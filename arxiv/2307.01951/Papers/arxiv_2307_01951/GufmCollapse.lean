module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vignesh Kothapalli, Tom Tirer, Joan Bruna,
   "A Neural Collapse Perspective on Feature Evolution in Graph Neural Networks",
   arXiv:2307.01951 (v2), https://arxiv.org/abs/2307.01951. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_01951.Defs
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse

import Mathlib.Topology.Order.Compact
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# gUFM Neural Collapse Analysis, Repaired Theorems, and Counterexamples

Formalization of Section 3.2 and Appendix D of Kothapalli, Tirer, and Bruna
(`arXiv:2307.01951v2`):
1. Appendix D Jensen lower bounds (`gufmRisk_jensen_lower_bound`,
   `gufmMultiRisk_jensen_lower_bound`, equality under **P1**/**P2**) and nuclear-norm equivalence
   (`nuclearNorm_le_reg_of_mul`, `gufmConvexRisk_le_gufmRisk`,
   `exists_gufmRisk_eq_gufmConvexRisk`, `gufmRisk_minimizer_gives_convex_minimizer`).
2. Repaired theorems: `graphNormAdj_comm_blockAvgProj_of_regular_condC`,
   `repaired_gufm_sufficiency`, `exists_collapsed_gufmRisk_minimizer`,
   `repaired_gufm_necessity_zero_reg`, and `repaired_higham_kim_qme_invariant`.
3. Disproofs: `thm_gufm_nc_sufficiency_disproof`, `thm_conj_gufm_cond_C_disproof` (`graphA8`),
   `thm_gufm_nc_necessity_zero_reg_disproof` (`graphA6`),
   `thm_gufm_nc_necessity_pos_reg_disproof` (`graph18`), `thm_lemma_gen_schur_A_hat_disproof`.
4. Non-vacuity: `gufm_standing_hypotheses_nonempty`.
-/

public section

namespace Papers.arxiv_2307_01951

open scoped BigOperators Matrix

/-! ### 1. Private Block-Projection and Frobenius Helpers -/

private lemma frobeniusSq_transpose {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    frobeniusSq Mᵀ = frobeniusSq M := by
  rw [frobeniusSq_def, frobeniusSq_def, Finset.sum_comm]; rfl
private lemma frobeniusSq_add_decomp {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℝ) :
    frobeniusSq (A + B) = frobeniusSq A + 2 * (A * Bᵀ).trace + frobeniusSq B := by
  simp only [frobeniusSq_eq_trace_mul_transpose, Matrix.transpose_add, Matrix.add_mul,
    Matrix.mul_add, Matrix.trace_add]
  rw [← Matrix.trace_transpose (B * Aᵀ), Matrix.transpose_mul, Matrix.transpose_transpose]; ring
private lemma targetMatrix_mul_blockAvgProj (C : ℕ) {n : ℕ} (hn : 0 < n) :
    targetMatrix C n * blockAvgProj C n = targetMatrix C n :=
  (isCollapsed_iff_mul_blockAvgProj hn _).mp
    ((isCollapsed_def _).mpr fun _ _ _ ↦ by ext r; simp only [hCol_apply, targetMatrix_apply])
private lemma frobeniusSq_eq_mul_blockAvgProj_add {m : Type*} [Fintype m] (C : ℕ) {n : ℕ}
    (hn : 0 < n) (M : Matrix m (Fin C × Fin n) ℝ) :
    frobeniusSq M =
      frobeniusSq (M * blockAvgProj C n) + frobeniusSq (M * (1 - blockAvgProj C n)) := by
  have htr : (M * blockAvgProj C n * (M * (1 - blockAvgProj C n))ᵀ).trace = 0 := by
    rw [Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_one, blockAvgProj_transpose,
      ← Matrix.mul_assoc, Matrix.mul_assoc M (blockAvgProj C n), Matrix.mul_sub, Matrix.mul_one,
      blockAvgProj_mul_self C hn, sub_self, Matrix.mul_zero, Matrix.zero_mul, Matrix.trace_zero]
  conv_lhs => rw [show M = M * blockAvgProj C n + M * (1 - blockAvgProj C n) by
    rw [← Matrix.mul_add, add_sub_cancel, Matrix.mul_one]]
  rw [frobeniusSq_add_decomp, htr]; ring
private lemma blockExpand_eq_mul_targetMatrix {d C n : ℕ} (M : Matrix (Fin d) (Fin C) ℝ) :
    blockExpand (n := n) M = M * targetMatrix C n := by
  ext r ⟨c, i⟩; simp only [blockExpand_apply, Matrix.mul_apply, targetMatrix_apply, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
private lemma mul_blockExpand {p d C n : ℕ} (W : Matrix (Fin p) (Fin d) ℝ)
    (M : Matrix (Fin d) (Fin C) ℝ) :
    W * blockExpand (n := n) M = blockExpand (n := n) (W * M) := by
  rw [blockExpand_eq_mul_targetMatrix, blockExpand_eq_mul_targetMatrix, Matrix.mul_assoc]
private lemma entry_sq_le_frobeniusSq {m p : Type*} [Fintype m] [Fintype p]
    (M : Matrix m p ℝ) (i : m) (j : p) : (M i j) ^ 2 ≤ frobeniusSq M :=
  frobeniusSq_def M ▸ (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))

/-! ### 2. Appendix D Jensen Lower Bounds & Convex Nuclear-Norm Equivalence -/

/-- Orthogonal block-projection decomposition of `gufmRisk` (`camera_ready.tex:1040-1050`). -/
theorem gufmRisk_decomp_blockAvgProj {d C n : ℕ} (hn : 0 < n)
    (Ahat : Matrix (Fin C × Fin n) (Fin C × Fin n) ℝ) (lamH lamW2 : ℝ)
    (W2 : Matrix (Fin C) (Fin d) ℝ) (H : Matrix (Fin d) (Fin C × Fin n) ℝ) :
    gufmRisk Ahat lamH lamW2 W2 H =
      ((2 * ((C * n : ℕ) : ℝ))⁻¹ * frobeniusSq (W2 * blockExpand (n := n)
          (classMeanMatrix (H * Ahat)) - targetMatrix C n) +
        (lamH / 2) * frobeniusSq (blockExpand (n := n) (classMeanMatrix H)) +
        (lamW2 / 2) * frobeniusSq W2) +
      ((2 * ((C * n : ℕ) : ℝ))⁻¹ * frobeniusSq ((W2 * H * Ahat) * (1 - blockAvgProj C n)) +
        (lamH / 2) * frobeniusSq (H * (1 - blockAvgProj C n))) := by
  rw [gufmRisk_def, frobeniusSq_eq_mul_blockAvgProj_add C hn (W2 * H * Ahat - targetMatrix C n),
    frobeniusSq_eq_mul_blockAvgProj_add C hn H, mul_blockAvgProj_eq_blockExpand_classMeanMatrix H,
    show (W2 * H * Ahat - targetMatrix C n) * blockAvgProj C n =
      W2 * blockExpand (n := n) (classMeanMatrix (H * Ahat)) - targetMatrix C n by
      rw [Matrix.sub_mul, targetMatrix_mul_blockAvgProj C hn, Matrix.mul_assoc W2 H Ahat,
        Matrix.mul_assoc W2 (H * Ahat), mul_blockAvgProj_eq_blockExpand_classMeanMatrix],
    show (W2 * H * Ahat - targetMatrix C n) * (1 - blockAvgProj C n) =
      (W2 * H * Ahat) * (1 - blockAvgProj C n) by
      rw [Matrix.sub_mul, Matrix.mul_sub (targetMatrix C n), Matrix.mul_one,
        targetMatrix_mul_blockAvgProj C hn, sub_self, sub_zero]]; ring

/-- Appendix D Jensen lower bound (`camera_ready.tex:1046`) for `K = 1` gUFM risk. -/
theorem gufmRisk_jensen_lower_bound {d C n : ℕ} (hn : 0 < n)
    (Ahat : Matrix (Fin C × Fin n) (Fin C × Fin n) ℝ) {lamH : ℝ} (hlamH : 0 ≤ lamH)
    (lamW2 : ℝ) (W2 : Matrix (Fin C) (Fin d) ℝ) (H : Matrix (Fin d) (Fin C × Fin n) ℝ) :
    (2 * ((C * n : ℕ) : ℝ))⁻¹ * frobeniusSq (W2 * blockExpand (n := n)
        (classMeanMatrix (H * Ahat)) - targetMatrix C n) +
      (lamH / 2) * frobeniusSq (blockExpand (n := n) (classMeanMatrix H)) +
      (lamW2 / 2) * frobeniusSq W2 ≤ gufmRisk Ahat lamH lamW2 W2 H := by
  rw [gufmRisk_decomp_blockAvgProj hn]
  linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (2 * ((C * n : ℕ) : ℝ))⁻¹)
      (frobeniusSq_nonneg ((W2 * H * Ahat) * (1 - blockAvgProj C n))),
    mul_nonneg (div_nonneg hlamH zero_le_two) (frobeniusSq_nonneg (H * (1 - blockAvgProj C n)))]

/-- Equality holds in `gufmRisk_jensen_lower_bound` under **P1** (`IsCollapsed H`) and **P2**
(`IsCollapsed (H * Ahat)`). -/
theorem gufmRisk_jensen_eq_of_isCollapsed {d C n : ℕ} (hn : 0 < n)
    (Ahat : Matrix (Fin C × Fin n) (Fin C × Fin n) ℝ) (lamH lamW2 : ℝ)
    (W2 : Matrix (Fin C) (Fin d) ℝ) (H : Matrix (Fin d) (Fin C × Fin n) ℝ)
    (hP1 : IsCollapsed H) (hP2 : IsCollapsed (H * Ahat)) :
    gufmRisk Ahat lamH lamW2 W2 H =
      (2 * ((C * n : ℕ) : ℝ))⁻¹ * frobeniusSq (W2 * blockExpand (n := n)
          (classMeanMatrix (H * Ahat)) - targetMatrix C n) +
        (lamH / 2) * frobeniusSq (blockExpand (n := n) (classMeanMatrix H)) +
        (lamW2 / 2) * frobeniusSq W2 := by
  rw [gufmRisk_decomp_blockAvgProj hn, show (W2 * H * Ahat) * (1 - blockAvgProj C n) = 0 by
      rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc W2 H Ahat,
        (isCollapsed_iff_mul_blockAvgProj hn _).mp (isCollapsed_mul_left W2 hP2), sub_self],
    show H * (1 - blockAvgProj C n) = 0 by
      rw [Matrix.mul_sub, Matrix.mul_one, (isCollapsed_iff_mul_blockAvgProj hn H).mp hP1,
        sub_self],
    frobeniusSq_zero, frobeniusSq_zero]; ring

/-- Appendix D Jensen lower bound (`camera_ready.tex:1036` footnote) for multi-graph (`K ≥ 1`)
gUFM risk. -/
theorem gufmMultiRisk_jensen_lower_bound {K d C n : ℕ} (hn : 0 < n)
    (As : Fin K → Matrix (Fin C × Fin n) (Fin C × Fin n) ℝ)
    {lamH : Fin K → ℝ} (hlamH : ∀ k, 0 ≤ lamH k) (lamW2 : ℝ)
    (W2 : Matrix (Fin C) (Fin d) ℝ) (Hs : Fin K → Matrix (Fin d) (Fin C × Fin n) ℝ) :
    (K : ℝ)⁻¹ * ∑ k : Fin K, ((2 * ((C * n : ℕ) : ℝ))⁻¹ * frobeniusSq (W2 * blockExpand (n := n)
          (classMeanMatrix (Hs k * As k)) - targetMatrix C n) +
        (lamH k / 2) * frobeniusSq (blockExpand (n := n) (classMeanMatrix (Hs k)))) +
      (lamW2 / 2) * frobeniusSq W2 ≤ gufmMultiRisk As lamH lamW2 W2 Hs := by
  rw [gufmMultiRisk_def]
  refine add_le_add_left (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_)
    (inv_nonneg.mpr (Nat.cast_nonneg _))) _
  simpa [gufmRisk_def] using gufmRisk_jensen_lower_bound hn (As k) (hlamH k) 0 W2 (Hs k)

/-- Equality holds in `gufmMultiRisk_jensen_lower_bound` when every graph satisfies **P1** and
**P2**. -/
theorem gufmMultiRisk_jensen_eq_of_isCollapsed {K d C n : ℕ} (hn : 0 < n)
    (As : Fin K → Matrix (Fin C × Fin n) (Fin C × Fin n) ℝ) (lamH : Fin K → ℝ) (lamW2 : ℝ)
    (W2 : Matrix (Fin C) (Fin d) ℝ) (Hs : Fin K → Matrix (Fin d) (Fin C × Fin n) ℝ)
    (hP1 : ∀ k, IsCollapsed (Hs k)) (hP2 : ∀ k, IsCollapsed (Hs k * As k)) :
    gufmMultiRisk As lamH lamW2 W2 Hs =
      (K : ℝ)⁻¹ * ∑ k : Fin K, ((2 * ((C * n : ℕ) : ℝ))⁻¹ * frobeniusSq (W2 * blockExpand (n := n)
            (classMeanMatrix (Hs k * As k)) - targetMatrix C n) +
          (lamH k / 2) * frobeniusSq (blockExpand (n := n) (classMeanMatrix (Hs k)))) +
        (lamW2 / 2) * frobeniusSq W2 := by
  rw [gufmMultiRisk_def]; congr 2; exact Finset.sum_congr rfl fun k _ ↦ by
    simpa [gufmRisk_def] using
      gufmRisk_jensen_eq_of_isCollapsed hn (As k) (lamH k) 0 W2 (Hs k) (hP1 k) (hP2 k)

/-- Nuclear-norm regularization inequality (`camera_ready.tex:1099`):
`√(λ_H λ_{W_2}) ‖W_2 H‖_* ≤ (λ_H / 2) ‖H‖_F^2 + (λ_{W_2} / 2) ‖W_2‖_F^2`. -/
theorem nuclearNorm_le_reg_of_mul {C d n : ℕ} {lamH lamW2 : ℝ}
    (hlamH : 0 < lamH) (hlamW2 : 0 < lamW2)
    (W2 : Matrix (Fin C) (Fin d) ℝ) (H : Matrix (Fin d) (Fin C × Fin n) ℝ) :
    Real.sqrt (lamH * lamW2) * Matrix.nuclearNorm (W2 * H) ≤
      (lamH / 2) * frobeniusSq H + (lamW2 / 2) * frobeniusSq W2 := by
  open scoped Matrix.Norms.Frobenius in
  let t : ℝ := Real.sqrt (Real.sqrt lamW2 / Real.sqrt lamH)
  have ht_pos : 0 < t := by positivity
  have hnn := Matrix.nuclearNorm_le_half_frobenius_sq_add_of_mul_transpose (by
    rw [Matrix.transpose_smul, Matrix.transpose_transpose, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, mul_inv_cancel₀ ht_pos.ne', one_smul] : (t • W2) * (t⁻¹ • Hᵀ)ᵀ = W2 * H)
  rw [← frobeniusSq_eq_norm_sq, ← frobeniusSq_eq_norm_sq, frobeniusSq_smul, frobeniusSq_smul,
    frobeniusSq_transpose] at hnn
  refine (mul_le_mul_of_nonneg_left hnn (Real.sqrt_nonneg _)).trans_eq ?_
  rw [Real.sqrt_mul hlamH.le, inv_pow,
    Real.sq_sqrt (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  field_simp [(Real.sqrt_pos.mpr hlamH).ne', (Real.sqrt_pos.mpr hlamW2).ne']
  rw [Real.sq_sqrt hlamH.le, Real.sq_sqrt hlamW2.le]; ring

/-- Convex nuclear-norm relaxation lower-bounds the gUFM empirical risk
(`camera_ready.tex:1097-1100`). -/
theorem gufmConvexRisk_le_gufmRisk {C d n : ℕ}
    (Ahat : Matrix (Fin C × Fin n) (Fin C × Fin n) ℝ) {lamH lamW2 : ℝ}
    (hlamH : 0 < lamH) (hlamW2 : 0 < lamW2)
    (W2 : Matrix (Fin C) (Fin d) ℝ) (H : Matrix (Fin d) (Fin C × Fin n) ℝ) :
    gufmConvexRisk Ahat (Real.sqrt (lamH * lamW2)) (W2 * H) ≤ gufmRisk Ahat lamH lamW2 W2 H := by
  rw [gufmConvexRisk_def, gufmRisk_def, Matrix.mul_assoc]
  linarith [nuclearNorm_le_reg_of_mul hlamH hlamW2 W2 H]

/-- Attainment of the convex nuclear-norm relaxation by a rank-sufficient factorization
(`C ≤ d`). -/
theorem exists_gufmRisk_eq_gufmConvexRisk {C d n : ℕ} (hd : C ≤ d)
    (Ahat : Matrix (Fin C × Fin n) (Fin C × Fin n) ℝ) {lamH lamW2 : ℝ}
    (hlamH : 0 < lamH) (hlamW2 : 0 < lamW2) (Z : Matrix (Fin C) (Fin C × Fin n) ℝ) :
    ∃ (W2 : Matrix (Fin C) (Fin d) ℝ) (H : Matrix (Fin d) (Fin C × Fin n) ℝ),
      W2 * H = Z ∧
      gufmRisk Ahat lamH lamW2 W2 H = gufmConvexRisk Ahat (Real.sqrt (lamH * lamW2)) Z := by
  open scoped Matrix.Norms.Frobenius in
  obtain ⟨L, R, hLR, hnorm⟩ := Matrix.exists_mul_transpose_half_frobenius_sq_eq_nuclearNorm Z
    ((Z.rank_le_card_height.trans (by simp)).trans hd)
  let t : ℝ := Real.sqrt (Real.sqrt lamW2 / Real.sqrt lamH)
  have ht_pos : 0 < t := by positivity
  have hmul : (t⁻¹ • L) * (t • Rᵀ) = Z := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ ht_pos.ne', one_smul, hLR]
  refine ⟨t⁻¹ • L, t • Rᵀ, hmul, ?_⟩
  rw [gufmRisk_def, gufmConvexRisk_def, hmul, frobeniusSq_smul, frobeniusSq_smul,
    frobeniusSq_transpose, frobeniusSq_eq_norm_sq L, frobeniusSq_eq_norm_sq R, ← hnorm, inv_pow,
    Real.sq_sqrt (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)), inv_div,
    Real.sqrt_mul hlamH.le,
    show lamH / 2 = Real.sqrt lamH * Real.sqrt lamH / 2 by rw [Real.mul_self_sqrt hlamH.le],
    show lamW2 / 2 = Real.sqrt lamW2 * Real.sqrt lamW2 / 2 by rw [Real.mul_self_sqrt hlamW2.le]]
  field_simp [(Real.sqrt_pos.mpr hlamH).ne', (Real.sqrt_pos.mpr hlamW2).ne']; ring

/-- Any global minimizer `(W2, H)` of `gufmRisk` (`C ≤ d`) induces a global minimizer `W2 * H` of
`gufmConvexRisk`. -/
theorem gufmRisk_minimizer_gives_convex_minimizer {C d n : ℕ} (hd : C ≤ d)
    (Ahat : Matrix (Fin C × Fin n) (Fin C × Fin n) ℝ) {lamH lamW2 : ℝ}
    (hlamH : 0 < lamH) (hlamW2 : 0 < lamW2)
    {W2 : Matrix (Fin C) (Fin d) ℝ} {H : Matrix (Fin d) (Fin C × Fin n) ℝ}
    (hmin : ∀ (W2' : Matrix (Fin C) (Fin d) ℝ) (H' : Matrix (Fin d) (Fin C × Fin n) ℝ),
      gufmRisk Ahat lamH lamW2 W2 H ≤ gufmRisk Ahat lamH lamW2 W2' H') :
    (∀ Z' : Matrix (Fin C) (Fin C × Fin n) ℝ,
      gufmConvexRisk Ahat (Real.sqrt (lamH * lamW2)) (W2 * H) ≤
        gufmConvexRisk Ahat (Real.sqrt (lamH * lamW2)) Z') ∧
      gufmRisk Ahat lamH lamW2 W2 H =
        gufmConvexRisk Ahat (Real.sqrt (lamH * lamW2)) (W2 * H) := by
  have hle := gufmConvexRisk_le_gufmRisk Ahat hlamH hlamW2 W2 H
  have hAtt (Z' : Matrix (Fin C) (Fin C × Fin n) ℝ) :
      gufmRisk Ahat lamH lamW2 W2 H ≤ gufmConvexRisk Ahat (Real.sqrt (lamH * lamW2)) Z' := by
    obtain ⟨W2', H', _, hEq⟩ := exists_gufmRisk_eq_gufmConvexRisk hd Ahat hlamH hlamW2 Z'
    exact (hmin W2' H').trans_eq hEq
  exact ⟨fun Z' ↦ hle.trans (hAtt Z'), le_antisymm (hAtt (W2 * H)) hle⟩

/-! ### 3. Repaired Sufficiency, Existence, and Zero-Regularization Necessity -/

/-- For a regular graph `G`, the degree-normalized adjacency matrix `graphNormAdj G` is symmetric.
-/
theorem graphNormAdj_transpose_of_regular {V : Type*} [Fintype V]
    {r : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj] (hreg : ∀ v, G.degree v = r) :
    (graphNormAdj G)ᵀ = graphNormAdj G := by
  ext u v; simp only [Matrix.transpose_apply, graphNormAdj_apply, colDeg_adjMatrix_eq_degree,
    hreg, SimpleGraph.adjMatrix_apply, SimpleGraph.adj_comm]

/-- If `G` is `r`-regular (`0 < r`) and satisfies Condition **C**, then `graphNormAdj G` commutes
with the class-averaging orthogonal projection `blockAvgProj C n`. -/
theorem graphNormAdj_comm_blockAvgProj_of_regular_condC {C n r : ℕ} (_hr : 0 < r)
    (G : SimpleGraph (Fin C × Fin n)) [DecidableRel G.Adj]
    (hreg : ∀ v, G.degree v = r) (hC : SatisfiesCondC G) :
    graphNormAdj G * blockAvgProj C n = blockAvgProj C n * graphNormAdj G := by
  cases n with
  | zero => ext ⟨_, j⟩ _; exact Fin.elim0 j
  | succ m =>
    let Y := targetMatrix C (m + 1); let A := graphNormAdj G
    obtain ⟨S, hYA⟩ := targetMatrix_mul_graphNormAdj_condC G hC
    have hAt : Aᵀ = A := graphNormAdj_transpose_of_regular G hreg
    have hYY : Y * Yᵀ = ((m + 1 : ℕ) : ℝ) • 1 := by
      ext c₁ c₂; simp only [Y, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.transpose_apply,
        targetMatrix_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      by_cases h : c₁ = c₂
      · subst h; simp
      · simp only [h, ↓reduceIte, mul_zero]
        exact Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
          split_ifs with h1 h2 <;> first | exact absurd (h1.trans h2.symm) h | simp
    have hnS : ((m + 1 : ℕ) : ℝ) • S = Y * A * Yᵀ := by
      rw [← Matrix.mul_one S, ← Matrix.mul_smul, ← hYY, ← Matrix.mul_assoc, hYA]
    have hSym : Sᵀ = S :=
      (smul_right_inj (Nat.cast_ne_zero (R := ℝ).mpr (Nat.succ_ne_zero m))).mp <| by
        rw [← Matrix.transpose_smul, hnS, Matrix.transpose_mul, Matrix.transpose_mul,
          Matrix.transpose_transpose, hAt, ← Matrix.mul_assoc, ← hnS]
    have hAY : A * Yᵀ = Yᵀ * S := by
      rw [← Matrix.transpose_transpose (A * Yᵀ), Matrix.transpose_mul, Matrix.transpose_transpose,
        hAt, hYA, Matrix.transpose_mul, hSym]
    rw [show A * blockAvgProj C (m + 1) = ((m + 1 : ℕ) : ℝ)⁻¹ • (A * (Yᵀ * Y)) by
        rw [blockAvgProj_eq_smul_targetMatrix, Matrix.mul_smul], ← Matrix.mul_assoc, hAY,
      Matrix.mul_assoc, ← hYA, ← Matrix.mul_assoc, blockAvgProj_eq_smul_targetMatrix,
      Matrix.smul_mul]

/-- **Repaired gUFM sufficiency**: whenever `Â` commutes with `blockAvgProj C n` and `0 < λ_H`,
projecting `H ↦ H * blockAvgProj C n` does not increase `gufmRisk`, and strictly decreases it
whenever `H` is not collapsed. Hence every global minimizer is collapsed. -/
theorem repaired_gufm_sufficiency {d C n : ℕ} (_hC : 0 < C) (hn : 0 < n)
    (Ahat : Matrix (Fin C × Fin n) (Fin C × Fin n) ℝ) {lamH : ℝ} (hlamH : 0 < lamH)
    (lamW2 : ℝ) (hcomm : Ahat * blockAvgProj C n = blockAvgProj C n * Ahat)
    (W2 : Matrix (Fin C) (Fin d) ℝ) (H : Matrix (Fin d) (Fin C × Fin n) ℝ) :
    gufmRisk Ahat lamH lamW2 W2 (H * blockAvgProj C n) ≤ gufmRisk Ahat lamH lamW2 W2 H ∧
      (¬ IsCollapsed H →
        gufmRisk Ahat lamH lamW2 W2 (H * blockAvgProj C n) < gufmRisk Ahat lamH lamW2 W2 H) := by
  let P := blockAvgProj C n
  have h1 : frobeniusSq (W2 * (H * P) * Ahat - targetMatrix C n) =
      frobeniusSq ((W2 * H * Ahat - targetMatrix C n) * P) := by
    congr 1; rw [Matrix.sub_mul, targetMatrix_mul_blockAvgProj C hn, Matrix.mul_assoc W2 H Ahat,
      Matrix.mul_assoc W2 (H * P) Ahat, Matrix.mul_assoc H P Ahat, ← hcomm,
      ← Matrix.mul_assoc H Ahat P, Matrix.mul_assoc W2 (H * Ahat) P]
  have hdiff : gufmRisk Ahat lamH lamW2 W2 H - gufmRisk Ahat lamH lamW2 W2 (H * P) =
      (2 * ((C * n : ℕ) : ℝ))⁻¹ * frobeniusSq ((W2 * H * Ahat - targetMatrix C n) * (1 - P)) +
        (lamH / 2) * frobeniusSq (H * (1 - P)) := by
    rw [gufmRisk_def, gufmRisk_def, h1,
      frobeniusSq_eq_mul_blockAvgProj_add C hn (W2 * H * Ahat - targetMatrix C n),
      frobeniusSq_eq_mul_blockAvgProj_add C hn H]; ring
  refine ⟨sub_nonneg.mp ?_, fun hnot ↦ sub_pos.mp ?_⟩
  · rw [hdiff]; exact add_nonneg (mul_nonneg (by positivity) (frobeniusSq_nonneg _))
      (mul_nonneg (div_nonneg hlamH.le zero_le_two) (frobeniusSq_nonneg _))
  · have hne : H * (1 - P) ≠ 0 := fun h0 ↦ hnot ((isCollapsed_iff_mul_blockAvgProj hn H).mpr
      (sub_eq_zero.mp (by simpa only [Matrix.mul_sub, Matrix.mul_one] using h0)).symm)
    rw [hdiff]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (by positivity) (frobeniusSq_nonneg _))
      (mul_pos (div_pos hlamH zero_lt_two) (lt_of_le_of_ne (frobeniusSq_nonneg _)
        (Ne.symm (mt (frobeniusSq_eq_zero_iff _).mp hne))))

/-- Every global minimizer of `gufmRisk` is collapsed when `Â` commutes with `blockAvgProj C n`
and `0 < λ_H`. -/
theorem repaired_gufm_minimizer_isCollapsed {d C n : ℕ} (hC : 0 < C) (hn : 0 < n)
    (Ahat : Matrix (Fin C × Fin n) (Fin C × Fin n) ℝ) {lamH : ℝ} (hlamH : 0 < lamH)
    (lamW2 : ℝ) (hcomm : Ahat * blockAvgProj C n = blockAvgProj C n * Ahat)
    {W2 : Matrix (Fin C) (Fin d) ℝ} {H : Matrix (Fin d) (Fin C × Fin n) ℝ}
    (hmin : ∀ (W2' : Matrix (Fin C) (Fin d) ℝ) (H' : Matrix (Fin d) (Fin C × Fin n) ℝ),
      gufmRisk Ahat lamH lamW2 W2 H ≤ gufmRisk Ahat lamH lamW2 W2' H') :
    IsCollapsed H := by_contra fun hnot ↦ by
  linarith [(repaired_gufm_sufficiency hC hn Ahat hlamH lamW2 hcomm W2 H).2 hnot,
    hmin W2 (H * blockAvgProj C n)]

private lemma reg_gt_of_not_mem_Icc {m p : Type*} [Fintype m] [Fintype p] {lam R0 : ℝ}
    (hlam : 0 < lam) (hR0 : 0 ≤ R0) {M : Matrix m p ℝ}
    (hnot : ¬ ∀ i j, M i j ∈ Set.Icc (-Real.sqrt (2 * R0 / lam)) (Real.sqrt (2 * R0 / lam))) :
    R0 < (lam / 2) * frobeniusSq M := by
  push Not at hnot; obtain ⟨i, j, hij⟩ := hnot
  have hsq : 2 * R0 / lam < frobeniusSq M := calc
    2 * R0 / lam = Real.sqrt (2 * R0 / lam) ^ 2 := (Real.sq_sqrt (by positivity)).symm
    _ < |M i j| ^ 2 := pow_lt_pow_left₀ (not_le.mp fun h ↦ hij (abs_le.mp h))
        (Real.sqrt_nonneg _) (by norm_num)
    _ ≤ frobeniusSq M := by rw [sq_abs]; exact entry_sq_le_frobeniusSq M i j
  have hlt2 := mul_lt_mul_of_pos_left hsq (div_pos hlam zero_lt_two)
  field_simp [hlam.ne'] at hlt2; linarith

/-- Existence of a collapsed global minimizer of `gufmRisk` for `0 < λ_H, 0 < λ_{W_2}` whenever
`Â` commutes with `blockAvgProj C n`. -/
theorem exists_collapsed_gufmRisk_minimizer {d C n : ℕ} (hC : 0 < C) (hn : 0 < n)
    (Ahat : Matrix (Fin C × Fin n) (Fin C × Fin n) ℝ) {lamH lamW2 : ℝ}
    (hlamH : 0 < lamH) (hlamW2 : 0 < lamW2)
    (hcomm : Ahat * blockAvgProj C n = blockAvgProj C n * Ahat) :
    ∃ (W2 : Matrix (Fin C) (Fin d) ℝ) (H : Matrix (Fin d) (Fin C × Fin n) ℝ),
      IsCollapsed H ∧
      ∀ (W2' : Matrix (Fin C) (Fin d) ℝ) (H' : Matrix (Fin d) (Fin C × Fin n) ℝ),
        gufmRisk Ahat lamH lamW2 W2 H ≤ gufmRisk Ahat lamH lamW2 W2' H' := by
  let R0 := gufmRisk Ahat lamH lamW2 (0 : Matrix (Fin C) (Fin d) ℝ) 0
  let BW := Real.sqrt (2 * R0 / lamW2); let BH := Real.sqrt (2 * R0 / lamH)
  let SW : Set (Matrix (Fin C) (Fin d) ℝ) := Set.univ.pi fun _ ↦ Set.univ.pi fun _ ↦
    Set.Icc (-BW) BW
  let SH : Set (Matrix (Fin d) (Fin C × Fin n) ℝ) := Set.univ.pi fun _ ↦ Set.univ.pi fun _ ↦
    Set.Icc (-BH) BH
  have hR0 : 0 ≤ R0 := by
    have := frobeniusSq_nonneg (0 - targetMatrix C n); dsimp only [R0]
    rw [gufmRisk_def, Matrix.zero_mul, Matrix.zero_mul, frobeniusSq_zero, frobeniusSq_zero]
    positivity
  have h0_mem : ((0 : Matrix (Fin C) (Fin d) ℝ), (0 : Matrix (Fin d) (Fin C × Fin n) ℝ)) ∈
      SW ×ˢ SH := ⟨fun _ _ _ _ ↦ ⟨neg_nonpos.mpr (Real.sqrt_nonneg _), Real.sqrt_nonneg _⟩,
        fun _ _ _ _ ↦ ⟨neg_nonpos.mpr (Real.sqrt_nonneg _), Real.sqrt_nonneg _⟩⟩
  have hcont : Continuous fun p : Matrix (Fin C) (Fin d) ℝ × Matrix (Fin d) (Fin C × Fin n) ℝ ↦
      gufmRisk Ahat lamH lamW2 p.1 p.2 := by
    simp_rw [gufmRisk_def, frobeniusSq_def, Matrix.sub_apply, Matrix.mul_apply]; fun_prop
  obtain ⟨⟨W2, H⟩, _, hminS⟩ :=
    ((isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
      (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc)).exists_isMinOn
      ⟨_, h0_mem⟩ hcont.continuousOn
  have hmin_all : ∀ (W2' : Matrix (Fin C) (Fin d) ℝ) (H' : Matrix (Fin d) (Fin C × Fin n) ℝ),
      gufmRisk Ahat lamH lamW2 W2 H ≤ gufmRisk Ahat lamH lamW2 W2' H' := fun W2' H' ↦ by
    by_cases hmem : (W2', H') ∈ SW ×ˢ SH
    · exact hminS hmem
    · refine (hminS h0_mem).trans (le_of_lt ?_); rw [gufmRisk_def]
      have := mul_nonneg (by positivity : (0 : ℝ) ≤ (2 * ((C * n : ℕ) : ℝ))⁻¹)
        (frobeniusSq_nonneg (W2' * H' * Ahat - targetMatrix C n))
      by_cases hW : ∀ i k, W2' i k ∈ Set.Icc (-BW) BW
      · linarith [reg_gt_of_not_mem_Icc hlamH hR0 fun hH ↦
            hmem ⟨fun i _ k _ ↦ hW i k, fun k _ j _ ↦ hH k j⟩,
          mul_nonneg (div_nonneg hlamW2.le zero_le_two) (frobeniusSq_nonneg W2')]
      · linarith [reg_gt_of_not_mem_Icc hlamW2 hR0 hW,
          mul_nonneg (div_nonneg hlamH.le zero_le_two) (frobeniusSq_nonneg H')]
  exact ⟨W2, H, repaired_gufm_minimizer_isCollapsed hC hn Ahat hlamH lamW2 hcomm hmin_all,
    hmin_all⟩

/-- Combined repaired sufficiency for regular positive-degree graphs satisfying Condition **C**:
a collapsed global minimizer exists, and every global minimizer is collapsed. -/
theorem repaired_gufm_sufficiency_regular {d C n r : ℕ} (hC : 0 < C) (hn : 0 < n) (hr : 0 < r)
    (G : SimpleGraph (Fin C × Fin n)) [DecidableRel G.Adj]
    (hreg : ∀ v, G.degree v = r) (hcond : SatisfiesCondC G)
    {lamH lamW2 : ℝ} (hlamH : 0 < lamH) (hlamW2 : 0 < lamW2) :
    (∃ (W2 : Matrix (Fin C) (Fin d) ℝ) (H : Matrix (Fin d) (Fin C × Fin n) ℝ),
      IsCollapsed H ∧
      ∀ (W2' : Matrix (Fin C) (Fin d) ℝ) (H' : Matrix (Fin d) (Fin C × Fin n) ℝ),
        gufmRisk (graphNormAdj G) lamH lamW2 W2 H ≤
          gufmRisk (graphNormAdj G) lamH lamW2 W2' H') ∧
      ∀ (W2 : Matrix (Fin C) (Fin d) ℝ) (H : Matrix (Fin d) (Fin C × Fin n) ℝ),
        (∀ (W2' : Matrix (Fin C) (Fin d) ℝ) (H' : Matrix (Fin d) (Fin C × Fin n) ℝ),
          gufmRisk (graphNormAdj G) lamH lamW2 W2 H ≤
            gufmRisk (graphNormAdj G) lamH lamW2 W2' H') →
        IsCollapsed H := by
  have hc := graphNormAdj_comm_blockAvgProj_of_regular_condC hr G hreg hcond
  exact ⟨exists_collapsed_gufmRisk_minimizer hC hn _ hlamH hlamW2 hc,
    fun _ _ ↦ repaired_gufm_minimizer_isCollapsed hC hn _ hlamH lamW2 hc⟩

/-- **Repaired zero-regularization necessity**: if zero MSE `W_2 * H * Â = Y` is attained by a
collapsed full-rank product `W_2 * H`, then `G` satisfies Condition **C**. -/
theorem repaired_gufm_necessity_zero_reg {d C n : ℕ} (hn : 0 < n)
    (G : SimpleGraph (Fin C × Fin n)) [DecidableRel G.Adj]
    {W2 : Matrix (Fin C) (Fin d) ℝ} {H : Matrix (Fin d) (Fin C × Fin n) ℝ}
    (hcoll : IsCollapsed H) (hfull : IsFullRankProduct (W2 * H))
    (hzero : W2 * H * graphNormAdj G = targetMatrix C n) : SatisfiesCondC G := by
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨Zbar, hZeq⟩ := (isCollapsed_iff_exists_blockExpand (W2 * H)).mp
    (isCollapsed_mul_left W2 hcoll)
  have hrank : Zbar.rank = C := le_antisymm (Zbar.rank_le_card_height.trans (by simp)) <| by
    calc C = (W2 * H).rank := ((isFullRankProduct_def (W2 * H)).mp hfull).symm
      _ = (Zbar * targetMatrix C n).rank := by rw [hZeq, blockExpand_eq_mul_targetMatrix]
      _ ≤ Zbar.rank := Matrix.rank_mul_le_left Zbar (targetMatrix C n)
  have hinj := (Matrix.rank_eq_card_iff_mulVec_injective Zbar).mp (by simpa using hrank)
  rw [satisfiesCondC_def]; intro c c' i j
  have hcol_eq : ∀ k : Fin n, Zbar *ᵥ (fun c'' : Fin C ↦ neighborFrac G c c'' k) =
      fun r : Fin C ↦ if r = c then 1 else 0 := fun k ↦ by
    ext r; have hcell := congrFun (congrFun hzero r) (c, k)
    simp only [hZeq, Matrix.mul_apply, Fintype.sum_prod_type, blockExpand_apply,
      targetMatrix_apply, Matrix.mulVec, dotProduct] at hcell ⊢
    rw [← hcell]
    exact Finset.sum_congr rfl fun c'' _ ↦ by rw [neighborFrac_eq_sum_col, Finset.mul_sum]
  exact congrFun (hinj ((hcol_eq i).trans (hcol_eq j).symm)) c'

/-! ### 4. Counterexample Helpers and Disproofs of Sufficiency, Conj C, and `λ_Z = 0` Necessity -/

private def mkSimpleGraph {V : Type*} (adj : V → V → Bool)
    (hsym : ∀ u v, adj u v = adj v u) (hirr : ∀ u, adj u u = false) : SimpleGraph V where
  Adj u v := adj u v = true
  symm := ⟨fun u v h ↦ by simpa only [hsym u v] using h⟩
  loopless := ⟨fun u h ↦ by simp only [hirr u, Bool.false_eq_true] at h⟩
private lemma degree_eq_card_filter {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) : G.degree v = (Finset.univ.filter fun u ↦ G.Adj v u).card := by
  rw [← G.card_neighborFinset_eq_degree]; congr 1; ext u; simp [G.mem_neighborFinset]
private lemma sum_adjMatrix_row_eq_card_filter {C n : ℕ} (G : SimpleGraph (Fin C × Fin n))
    [DecidableRel G.Adj] (c c' : Fin C) (i : Fin n) :
    (∑ j : Fin n, G.adjMatrix ℝ (c, i) (c', j)) =
      ((Finset.univ.filter fun j : Fin n ↦ G.Adj (c, i) (c', j)).card : ℝ) := by
  simp only [SimpleGraph.adjMatrix_apply, Finset.sum_boole]
private def frobeniusSqInt {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℤ) : ℤ :=
  ∑ i : m, ∑ j : n, (M i j) ^ 2
private def castIntMatrix {m n : Type*} (M : Matrix m n ℤ) : Matrix m n ℝ := M.map Int.cast
private lemma castIntMatrix_apply {m n : Type*} (M : Matrix m n ℤ) (i : m) (j : n) :
    castIntMatrix M i j = (M i j : ℝ) := rfl
private lemma castIntMatrix_mul {m n p : Type*} [Fintype n] (A : Matrix m n ℤ)
    (B : Matrix n p ℤ) : castIntMatrix A * castIntMatrix B = castIntMatrix (A * B) := by
  ext i j; simp [castIntMatrix, Matrix.mul_apply]
private lemma castIntMatrix_smul {m n : Type*} (k : ℤ) (A : Matrix m n ℤ) :
    (k : ℝ) • castIntMatrix A = castIntMatrix (k • A) := by ext i j; simp [castIntMatrix]
private lemma castIntMatrix_transpose {m n : Type*} (A : Matrix m n ℤ) :
    (castIntMatrix A)ᵀ = castIntMatrix Aᵀ := rfl
private lemma inv_smul_castInt_sub {m n : Type*} {k : ℝ} {z : ℤ}
    (hk : k = z) (hk0 : k ≠ 0) (A B : Matrix m n ℤ) :
    k⁻¹ • castIntMatrix A - castIntMatrix B = k⁻¹ • castIntMatrix (A - z • B) := by
  ext i j; simp [castIntMatrix_apply, ← hk]; field_simp [hk0]
private lemma frobeniusSq_smul_castIntMatrix {m n : Type*} [Fintype m] [Fintype n]
    (c : ℝ) (M : Matrix m n ℤ) :
    frobeniusSq (c • castIntMatrix M) = c ^ 2 * (frobeniusSqInt M : ℝ) := by
  rw [frobeniusSq_smul, frobeniusSq_def]; simp [frobeniusSqInt, castIntMatrix_apply]
private lemma graphNormAdj_eq_smul_castInt_of_regular {C n r : ℕ} {idx : Type*}
    (G : SimpleGraph (Fin C × Fin n)) [DecidableRel G.Adj] (hreg : ∀ v, G.degree v = r)
    (e : Fin C × Fin n ≃ idx) (M : Matrix idx idx ℤ)
    (hM : ∀ u v, M (e u) (e v) = if G.Adj u v then 1 else 0) :
    graphNormAdj G = (r : ℝ)⁻¹ • castIntMatrix (M.submatrix e e) := by
  ext u v; simp only [graphNormAdj_apply, colDeg_adjMatrix_eq_degree, hreg,
    SimpleGraph.adjMatrix_apply, Matrix.smul_apply, smul_eq_mul, castIntMatrix_apply,
    Matrix.submatrix_apply, hM u v, div_eq_inv_mul]; split_ifs <;> simp
private lemma not_condC_of_regular_ne_card {C n r : ℕ} (hr : 0 < r)
    (G : SimpleGraph (Fin C × Fin n)) [DecidableRel G.Adj] (hreg : ∀ v, G.degree v = r)
    (c c' : Fin C) (i j : Fin n)
    (hne : (Finset.univ.filter fun k : Fin n ↦ G.Adj (c, i) (c', k)).card ≠
      (Finset.univ.filter fun k : Fin n ↦ G.Adj (c, j) (c', k)).card) : ¬ SatisfiesCondC G := by
  rw [satisfiesCondC_def]; intro h; have h1 := h c c' i j
  simp only [neighborFrac_def, sum_adjMatrix_row_eq_card_filter, hreg] at h1
  exact hne (Nat.cast_injective (R := ℝ) ((div_left_inj₀ (Nat.cast_ne_zero.mpr hr.ne')).mp h1))
private lemma isFullRankProduct_blockExpand_of_mul_eq_one {C n : ℕ} (hn : 0 < n)
    {M N : Matrix (Fin C) (Fin C) ℝ} (hMN : M * N = 1) :
    IsFullRankProduct (blockExpand (n := n) M) := by
  rw [isFullRankProduct_def]
  refine le_antisymm ((blockExpand (n := n) M).rank_le_card_height.trans (by simp)) ?_
  let R : Matrix (Fin C × Fin n) (Fin C) ℝ :=
    Matrix.of fun (c, i) c' ↦ if i = ⟨0, hn⟩ then N c c' else 0
  have hMR : blockExpand (n := n) M * R = 1 := by
    ext r c'; simp only [Matrix.mul_apply, Fintype.sum_prod_type, blockExpand_apply, R,
      Matrix.of_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact congrFun (congrFun hMN r) c'
  simpa using (Matrix.rank_one (R := ℝ) (n := Fin C)).symm.trans_le
    (hMR ▸ Matrix.rank_mul_le_left _ _)
private lemma targetMatrix_eq_castInt (C n : ℕ) :
    targetMatrix C n = castIntMatrix (Matrix.of fun (c' : Fin C) (v : Fin C × Fin n) ↦
      if c' = v.1 then (1 : ℤ) else 0) := by
  ext c' ⟨c, i⟩; simp only [targetMatrix_apply, castIntMatrix_apply, Matrix.of_apply]
  split_ifs <;> simp

private def edgeListA8 : List (ℕ × ℕ) :=
  [(0, 1), (0, 2), (1, 3), (4, 5), (4, 6), (5, 7), (0, 4), (0, 5), (1, 4), (1, 6), (2, 5), (3, 7)]
private def adjA8Bool (u v : Fin 2 × Fin 4) : Bool :=
  let a := 4 * u.1.1 + u.2.1; let b := 4 * v.1.1 + v.2.1
  edgeListA8.any fun p ↦ (p.1 == a && p.2 == b) || (p.1 == b && p.2 == a)
private def graphA8 : SimpleGraph (Fin 2 × Fin 4) :=
  mkSimpleGraph adjA8Bool (fun _ _ ↦ by simp only [adjA8Bool, Bool.or_comm]) (by decide)
private local instance instDecidableRelGraphA8Adj : DecidableRel graphA8.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (adjA8Bool u v = true))
private lemma graphA8_connected : graphA8.Connected := by
  refine (SimpleGraph.connected_iff_exists_forall_reachable graphA8).mpr ⟨(0, 0), fun ⟨c, i⟩ ↦ ?_⟩
  have r1 : graphA8.Reachable (0, 0) (0, 1) := SimpleGraph.Adj.reachable (by decide)
  have r3 : graphA8.Reachable (0, 0) (0, 3) := r1.trans (SimpleGraph.Adj.reachable (by decide))
  fin_cases c <;> fin_cases i <;> first | exact .refl _ | exact r1 | exact r3 |
    exact SimpleGraph.Adj.reachable (by decide) |
    exact r1.trans (SimpleGraph.Adj.reachable (by decide)) |
    exact r3.trans (SimpleGraph.Adj.reachable (by decide))
private lemma graphA8_degree_eq (v : Fin 2 × Fin 4) :
    graphA8.degree v = if v.2.1 < 2 then 4 else 2 := by
  rw [degree_eq_card_filter]; revert v; decide
private lemma graphA8_degree_pos (v : Fin 2 × Fin 4) : 0 < graphA8.degree v := by
  rw [graphA8_degree_eq]; split_ifs <;> norm_num
private lemma graphA8_neighborFrac (c c' : Fin 2) (i : Fin 4) :
    neighborFrac graphA8 c c' i = 1 / 2 := by
  have hhalf : 2 * (Finset.univ.filter fun j : Fin 4 ↦ graphA8.Adj (c, i) (c', j)).card =
      graphA8.degree (c, i) := by rw [degree_eq_card_filter]; revert c c' i; decide
  rw [neighborFrac_def, sum_adjMatrix_row_eq_card_filter,
    div_eq_iff (Nat.cast_pos.mpr (graphA8_degree_pos (c, i))).ne']
  linarith [show (2 : ℝ) * ((Finset.univ.filter fun j : Fin 4 ↦
    graphA8.Adj (c, i) (c', j)).card : ℝ) = graphA8.degree (c, i) by exact_mod_cast hhalf]
private lemma graphA8_satisfiesCondC : SatisfiesCondC graphA8 := by
  rw [satisfiesCondC_def]; intro c c' _ _; rw [graphA8_neighborFrac, graphA8_neighborFrac]
private lemma graphA8_collapsed_lower_bound {d : ℕ}
    (W2 : Matrix (Fin 2) (Fin d) ℝ) (H : Matrix (Fin d) (Fin 2 × Fin 4) ℝ) (hH : IsCollapsed H) :
    (1 / 4 : ℝ) ≤ gufmRisk (graphNormAdj graphA8) (1 / 200) (1 / 200) W2 H := by
  obtain ⟨Zbar, hZbar⟩ := (isCollapsed_iff_exists_blockExpand _).mp (isCollapsed_mul_left W2 hH)
  let v : Fin 2 → ℝ := fun r ↦ (Zbar r 0 + Zbar r 1) / 2
  have hZA : ∀ r c j, (W2 * H * graphNormAdj graphA8) r (c, j) = v r := fun r c j ↦ by
    rw [hZbar, Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [blockExpand_apply, ← Finset.mul_sum, ← neighborFrac_eq_sum_col,
      graphA8_neighborFrac, Fin.sum_univ_two, v]; ring
  have hsum : frobeniusSq (W2 * H * graphNormAdj graphA8 - targetMatrix 2 4) =
      4 * ((v 0 - 1) ^ 2 + (v 0) ^ 2 + ((v 1) ^ 2 + (v 1 - 1) ^ 2)) := by
    rw [frobeniusSq_def]; simp only [Matrix.sub_apply, hZA, targetMatrix_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_four]; norm_num; ring
  rw [gufmRisk_def]
  linarith [show (1 / 4 : ℝ) ≤ (2 * ((2 * 4 : ℕ) : ℝ))⁻¹ *
      frobeniusSq (W2 * H * graphNormAdj graphA8 - targetMatrix 2 4) by
      rw [hsum]; norm_num; nlinarith [sq_nonneg (v 0 - 1 / 2), sq_nonneg (v 1 - 1 / 2)],
    mul_nonneg (by norm_num : (0 : ℝ) ≤ (1 / 200) / 2) (frobeniusSq_nonneg H),
    mul_nonneg (by norm_num : (0 : ℝ) ≤ (1 / 200) / 2) (frobeniusSq_nonneg W2)]
private def A8ScaledInt : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℤ :=
  Matrix.of fun u v ↦ if adjA8Bool u v then (if v.2.1 < 2 then 1 else 2) else 0
private def H8Int : Matrix (Fin 2) (Fin 2 × Fin 4) ℤ :=
  Matrix.of fun r (c, i) ↦
    if r = 0 then (if c = 0 then ![9, 5, 5, 1] i else ![1, 5, 5, 9] i)
    else (if c = 0 then ![1, 5, 5, 9] i else ![9, 5, 5, 1] i)
private lemma graphA8_normAdj_eq :
    graphNormAdj graphA8 = (4 : ℝ)⁻¹ • castIntMatrix A8ScaledInt := by
  ext u v; simp only [graphNormAdj_apply, colDeg_adjMatrix_eq_degree, graphA8_degree_eq,
    SimpleGraph.adjMatrix_apply, Matrix.smul_apply, smul_eq_mul, castIntMatrix_apply, A8ScaledInt,
    Matrix.of_apply]
  by_cases hadj : adjA8Bool u v = true <;> by_cases hv : v.2.1 < 2 <;>
    simp [graphA8, mkSimpleGraph, hadj, hv]; norm_num
private lemma graphA8_uncollapsed_witness :
    gufmRisk (graphNormAdj graphA8) (1 / 200) (1 / 200)
      (1 : Matrix (Fin 2) (Fin 2) ℝ) ((10 : ℝ)⁻¹ • castIntMatrix H8Int) = 152 / 625 := by
  let Y8Int : Matrix (Fin 2) (Fin 2 × Fin 4) ℤ := Matrix.of fun r (c, _) ↦ if r = c then 1 else 0
  have hD8 : (1 : Matrix (Fin 2) (Fin 2) ℝ) * ((10 : ℝ)⁻¹ • castIntMatrix H8Int) *
      graphNormAdj graphA8 - targetMatrix 2 4 =
      (40 : ℝ)⁻¹ • castIntMatrix (H8Int * A8ScaledInt - (40 : ℤ) • Y8Int) := by
    rw [Matrix.one_mul, graphA8_normAdj_eq, targetMatrix_eq_castInt 2 4, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, castIntMatrix_mul,
      show (10 : ℝ)⁻¹ * (4 : ℝ)⁻¹ = (40 : ℝ)⁻¹ by norm_num,
      inv_smul_castInt_sub (k := 40) (z := 40) (by norm_num) (by norm_num)]
  have hW : frobeniusSq (1 : Matrix (Fin 2) (Fin 2) ℝ) = 2 := by
    rw [frobeniusSq_def]; simp [Fin.sum_univ_two]; norm_num
  rw [gufmRisk_def, hD8, frobeniusSq_smul_castIntMatrix, frobeniusSq_smul_castIntMatrix,
    show frobeniusSqInt (H8Int * A8ScaledInt - (40 : ℤ) • Y8Int) = 5760 by decide,
    show frobeniusSqInt H8Int = 528 by decide, hW]; norm_num
private lemma graphA8_no_collapsed_min {W2 : Matrix (Fin 2) (Fin 2) ℝ}
    {H : Matrix (Fin 2) (Fin 2 × Fin 4) ℝ} (hcoll : IsCollapsed H)
    (hmin : ∀ (W2' : Matrix (Fin 2) (Fin 2) ℝ) (H' : Matrix (Fin 2) (Fin 2 × Fin 4) ℝ),
      gufmRisk (graphNormAdj graphA8) (1 / 200) (1 / 200) W2 H ≤
        gufmRisk (graphNormAdj graphA8) (1 / 200) (1 / 200) W2' H') : False := by
  have hle := hmin 1 ((10 : ℝ)⁻¹ • castIntMatrix H8Int)
  rw [graphA8_uncollapsed_witness] at hle; linarith [graphA8_collapsed_lower_bound W2 H hcoll]

/-- **Disproof of `thm:gufm_nc` sufficiency** (`camera_ready.tex:524-527`): `graphA8` satisfies
Condition **C** with positive degrees, yet no collapsed `(W2, H)` minimizes `gufmRisk`. -/
theorem thm_gufm_nc_sufficiency_disproof :
    ¬ (∀ {C n d : ℕ} (_hC : 2 ≤ C) (_hn : 2 ≤ n) (_hd : C ≤ d)
        (G : SimpleGraph (Fin C × Fin n)) [DecidableRel G.Adj]
        (_hconn : G.Connected) (_hdeg : ∀ v, 0 < G.degree v) (_hcond : SatisfiesCondC G)
        {lamH lamW2 : ℝ} (_hlamH : 0 < lamH) (_hlamW2 : 0 < lamW2),
        ∃ (W2 : Matrix (Fin C) (Fin d) ℝ) (H : Matrix (Fin d) (Fin C × Fin n) ℝ),
          IsCollapsed H ∧
          ∀ (W2' : Matrix (Fin C) (Fin d) ℝ) (H' : Matrix (Fin d) (Fin C × Fin n) ℝ),
            gufmRisk (graphNormAdj G) lamH lamW2 W2 H ≤
              gufmRisk (graphNormAdj G) lamH lamW2 W2' H') := by
  intro h; obtain ⟨_, _, hcoll, hmin⟩ := h (C := 2) (n := 4) (d := 2) le_rfl (by norm_num) le_rfl
    graphA8 graphA8_connected graphA8_degree_pos graphA8_satisfiesCondC
    (lamH := 1 / 200) (lamW2 := 1 / 200) (by norm_num) (by norm_num)
  exact graphA8_no_collapsed_min hcoll hmin

/-- **Disproof of `conj:gufm_cond_C`** (`camera_ready.tex:542-546`): `graphA8` obeys **C**,
yet an uncollapsed pair (`152 / 625 < 1 / 4`) strictly beats every collapsed pair. -/
theorem thm_conj_gufm_cond_C_disproof :
    ¬ (∀ {C n d : ℕ} (_hC : 2 ≤ C) (_hn : 2 ≤ n) (_hd : C ≤ d)
        (G : SimpleGraph (Fin C × Fin n)) [DecidableRel G.Adj]
        (_hconn : G.Connected) (_hdeg : ∀ v, 0 < G.degree v)
        {lamH lamW2 : ℝ} (_hlamH : 0 < lamH) (_hlamW2 : 0 < lamW2),
        (∃ (W2 : Matrix (Fin C) (Fin d) ℝ) (H : Matrix (Fin d) (Fin C × Fin n) ℝ),
          IsCollapsed H ∧
          ∀ (W2' : Matrix (Fin C) (Fin d) ℝ) (H' : Matrix (Fin d) (Fin C × Fin n) ℝ),
            gufmRisk (graphNormAdj G) lamH lamW2 W2 H ≤
              gufmRisk (graphNormAdj G) lamH lamW2 W2' H') ↔
        SatisfiesCondC G) := by
  intro h; obtain ⟨_, _, hcoll, hmin⟩ := (h (C := 2) (n := 4) (d := 2) le_rfl (by norm_num) le_rfl
    graphA8 graphA8_connected graphA8_degree_pos
    (lamH := 1 / 200) (lamW2 := 1 / 200) (by norm_num) (by norm_num)).mpr graphA8_satisfiesCondC
  exact graphA8_no_collapsed_min hcoll hmin

private def adjA6Bool (u v : Fin 2 × Fin 3) : Bool :=
  ((u.1 == 0 && u.2.1 < 2) || (u.1 == 1 && u.2 == 0)) !=
    ((v.1 == 0 && v.2.1 < 2) || (v.1 == 1 && v.2 == 0))
private def graphA6 : SimpleGraph (Fin 2 × Fin 3) :=
  mkSimpleGraph adjA6Bool
    (fun _ _ ↦ by simp [adjA6Bool, Bool.xor_comm]) (fun _ ↦ by simp [adjA6Bool])
private local instance instDecidableRelGraphA6Adj : DecidableRel graphA6.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (adjA6Bool u v = true))
private lemma graphA6_connected : graphA6.Connected := by
  refine (SimpleGraph.connected_iff_exists_forall_reachable graphA6).mpr ⟨(0, 0), fun ⟨c, i⟩ ↦ ?_⟩
  have r02 : graphA6.Reachable (0, 0) (0, 2) := SimpleGraph.Adj.reachable (by decide)
  fin_cases c <;> fin_cases i <;> first | exact .refl _ | exact r02 |
    exact SimpleGraph.Adj.reachable (by decide) |
    exact r02.trans (SimpleGraph.Adj.reachable (by decide))
private lemma graphA6_regular (v : Fin 2 × Fin 3) : graphA6.degree v = 3 := by
  rw [degree_eq_card_filter]; revert v; decide
private lemma graphA6_not_condC : ¬ SatisfiesCondC graphA6 :=
  not_condC_of_regular_ne_card (by norm_num) graphA6 graphA6_regular 0 0 0 2 (by decide)
private def A6Int : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℤ :=
  Matrix.of fun u v ↦ if adjA6Bool u v then 1 else 0
private lemma graphA6_normAdj_eq : graphNormAdj graphA6 = (3 : ℝ)⁻¹ • castIntMatrix A6Int :=
  graphNormAdj_eq_smul_castInt_of_regular graphA6 graphA6_regular (Equiv.refl _) A6Int
    fun u v ↦ by
      dsimp [A6Int]; by_cases h : adjA6Bool u v = true <;> simp [h, graphA6, mkSimpleGraph]

/-- **Disproof of `thm:gufm_nc` necessity at `√(λ_H λ_{W_2}) = 0`** (`camera_ready.tex:528`):
on `3`-regular `graphA6` (`K_{3,3}`), Condition **C** fails, yet `W_2 = 1`,
`H = blockExpand !![0, 1; 1, 0]` is a collapsed full-rank minimizer at `0, 0`. -/
theorem thm_gufm_nc_necessity_zero_reg_disproof :
    ¬ (∀ {C n d r : ℕ} (_hC : 2 ≤ C) (_hn : 2 ≤ n) (_hd : C ≤ d) (_hr : 0 < r)
        (G : SimpleGraph (Fin C × Fin n)) [DecidableRel G.Adj]
        (_hconn : G.Connected) (_hreg : ∀ v, G.degree v = r)
        {lamH lamW2 : ℝ} (_hlamH : 0 ≤ lamH) (_hlamW2 : 0 ≤ lamW2)
        (_hzero : Real.sqrt (lamH * lamW2) = 0)
        (W2 : Matrix (Fin C) (Fin d) ℝ) (H : Matrix (Fin d) (Fin C × Fin n) ℝ),
        IsCollapsed H → IsFullRankProduct (W2 * H) →
        (∀ (W2' : Matrix (Fin C) (Fin d) ℝ) (H' : Matrix (Fin d) (Fin C × Fin n) ℝ),
          gufmRisk (graphNormAdj G) lamH lamW2 W2 H ≤
            gufmRisk (graphNormAdj G) lamH lamW2 W2' H') →
        SatisfiesCondC G) := by
  intro h
  let M6 : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
  let W2 : Matrix (Fin 2) (Fin 2) ℝ := 1
  let H : Matrix (Fin 2) (Fin 2 × Fin 3) ℝ := blockExpand (n := 3) M6
  have hcoll : IsCollapsed H := (isCollapsed_iff_exists_blockExpand H).mpr ⟨M6, rfl⟩
  have hfull : IsFullRankProduct (W2 * H) := by
    rw [Matrix.one_mul]; exact isFullRankProduct_blockExpand_of_mul_eq_one (by norm_num) (N := M6)
      (by ext i j; fin_cases i <;> fin_cases j <;> simp [M6, Matrix.mul_apply, Fin.sum_univ_two])
  have hmin : ∀ (W2' : Matrix (Fin 2) (Fin 2) ℝ) (H' : Matrix (Fin 2) (Fin 2 × Fin 3) ℝ),
      gufmRisk (graphNormAdj graphA6) 0 0 W2 H ≤
        gufmRisk (graphNormAdj graphA6) 0 0 W2' H' := fun W2' H' ↦ by
    let Z6Int : Matrix (Fin 2) (Fin 2 × Fin 3) ℤ := Matrix.of fun r v ↦ if r = v.1 then 0 else 1
    let Y6Int : Matrix (Fin 2) (Fin 2 × Fin 3) ℤ := Matrix.of fun r v ↦ if r = v.1 then 1 else 0
    have hZ6 : W2 * H = castIntMatrix Z6Int := by
      rw [Matrix.one_mul]; ext r ⟨c, i⟩; fin_cases r <;> fin_cases c <;>
        simp [H, M6, Z6Int, castIntMatrix_apply]
    have hkkt : (W2 * H * graphNormAdj graphA6 - targetMatrix 2 3) * (graphNormAdj graphA6)ᵀ =
        0 := by
      rw [hZ6, graphA6_normAdj_eq, targetMatrix_eq_castInt 2 3, Matrix.mul_smul,
        castIntMatrix_mul, inv_smul_castInt_sub (k := 3) (z := 3) (by norm_num) (by norm_num),
        Matrix.transpose_smul, castIntMatrix_transpose, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, castIntMatrix_mul,
        show (Z6Int * A6Int - (3 : ℤ) • Y6Int) * A6Intᵀ = 0 by decide]; simp [castIntMatrix]
    let R0 := W2 * H * graphNormAdj graphA6 - targetMatrix 2 3
    have htr : (R0 * ((W2' * H' - W2 * H) * graphNormAdj graphA6)ᵀ).trace = 0 := by
      rw [Matrix.transpose_mul, ← Matrix.mul_assoc, hkkt, Matrix.zero_mul, Matrix.trace_zero]
    rw [gufmRisk_def, gufmRisk_def,
      show W2' * H' * graphNormAdj graphA6 - targetMatrix 2 3 =
        R0 + (W2' * H' - W2 * H) * graphNormAdj graphA6 by simp only [R0, Matrix.sub_mul]; abel,
      frobeniusSq_add_decomp, htr]
    nlinarith [frobeniusSq_nonneg ((W2' * H' - W2 * H) * graphNormAdj graphA6),
      (by positivity : (0 : ℝ) ≤ (2 * ((2 * 3 : ℕ) : ℝ))⁻¹)]
  exact graphA6_not_condC (h (C := 2) (n := 3) (d := 2) (r := 3) le_rfl (by norm_num) le_rfl
    (by norm_num) graphA6 graphA6_connected graphA6_regular (lamH := 0) (lamW2 := 0)
    le_rfl le_rfl (by simp) W2 H hcoll hfull hmin)

/-! ### 5. Disproof of `thm:gufm_nc` Necessity (`λ_Z > 0`, Regular Connected `graph18`) -/

private lemma smul_castInt_submatrix_mul {m n p m' n' p' : Type*} [Fintype n] [Fintype n']
    (c d : ℝ) (A : Matrix m n ℤ) (B : Matrix n p ℤ) (e1 : m' ≃ m) (e2 : n' ≃ n) (e3 : p' ≃ p) :
    (c • castIntMatrix (A.submatrix e1 e2)) * (d • castIntMatrix (B.submatrix e2 e3)) =
      (c * d) • castIntMatrix ((A * B).submatrix e1 e3) := by
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, castIntMatrix_mul,
    Matrix.submatrix_mul_equiv A B e1 e2 e3]
private lemma smul_castInt_submatrix_eq_one {m n m' n' : Type*} [Fintype n] [Fintype n']
    [DecidableEq m] [DecidableEq m'] (c d : ℝ) (k : ℤ) (A : Matrix m n ℤ) (B : Matrix n m ℤ)
    (e1 : m' ≃ m) (e2 : n' ≃ n) (hAB : A * B = k • 1) (hcdk : c * d * k = 1) :
    (c • castIntMatrix (A.submatrix e1 e2)) * (d • castIntMatrix (B.submatrix e2 e1)) = 1 := by
  rw [smul_castInt_submatrix_mul, hAB]; ext i j
  simp only [Matrix.smul_apply, smul_eq_mul, castIntMatrix_apply, Matrix.submatrix_apply,
    Matrix.one_apply, e1.apply_eq_iff_eq]
  split_ifs with h
  · simpa [h, ← mul_assoc] using hcdk
  · simp
private lemma gufmConvexRisk_subgrad_lb {C n : ℕ} (hC : 0 < C) (hn : 0 < n)
    (Ahat : Matrix (Fin C × Fin n) (Fin C × Fin n) ℝ) {lamZ : ℝ} (hlamZ : 0 ≤ lamZ)
    (Z Q : Matrix (Fin C) (Fin C × Fin n) ℝ)
    (hQ_norm : open scoped Matrix.Norms.L2Operator in ‖Q‖ ≤ 1)
    (hQ_tr : (Qᵀ * Z).trace = Matrix.nuclearNorm Z)
    (hkkt : ((C * n : ℕ) : ℝ)⁻¹ • ((Z * Ahat - targetMatrix C n) * Ahatᵀ) + lamZ • Q = 0)
    (Z' : Matrix (Fin C) (Fin C × Fin n) ℝ) :
    gufmConvexRisk Ahat lamZ Z + (2 * ((C * n : ℕ) : ℝ))⁻¹ * frobeniusSq ((Z' - Z) * Ahat) ≤
      gufmConvexRisk Ahat lamZ Z' := by
  let Δ := Z' - Z; let R0 := Z * Ahat - targetMatrix C n
  have hnn : Matrix.nuclearNorm Z + (Δᵀ * Q).trace ≤ Matrix.nuclearNorm Z' := by
    have h1 := (Matrix.mem_nuclearNormSubdiff_iff.mp
      (Matrix.mem_nuclearNormSubdiff_iff_opNorm_le_one_and_trace_eq.mpr ⟨hQ_norm, hQ_tr⟩)) Z'
    rwa [← Matrix.trace_transpose (Qᵀ * Δ), Matrix.transpose_mul,
      Matrix.transpose_transpose] at h1
  have hfrob : frobeniusSq (Z' * Ahat - targetMatrix C n) =
      frobeniusSq R0 + 2 * (Δᵀ * (R0 * Ahatᵀ)).trace + frobeniusSq (Δ * Ahat) := by
    rw [show Z' * Ahat - targetMatrix C n = R0 + Δ * Ahat by
        simp only [R0, Δ, Matrix.sub_mul]; abel,
      frobeniusSq_add_decomp, Matrix.transpose_mul, ← Matrix.mul_assoc, Matrix.trace_mul_comm]
  have hN0 : ((C * n : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.mul_pos hC hn).ne'
  have htr0 : (2 * ((C * n : ℕ) : ℝ))⁻¹ * (2 * (Δᵀ * (R0 * Ahatᵀ)).trace) +
      lamZ * (Δᵀ * Q).trace = 0 := calc
    _ = (Δᵀ * (((C * n : ℕ) : ℝ)⁻¹ • (R0 * Ahatᵀ) + lamZ • Q)).trace := by
      rw [Matrix.mul_add, Matrix.trace_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_smul,
        Matrix.trace_smul, smul_eq_mul, smul_eq_mul]; congr 1; field_simp [hN0]
    _ = 0 := by rw [hkkt, Matrix.mul_zero, Matrix.trace_zero]
  rw [gufmConvexRisk_def, gufmConvexRisk_def, hfrob]
  linarith [mul_le_mul_of_nonneg_left hnn hlamZ]
private def idx18Equiv : Fin 2 × Fin 9 ≃ Fin 18 where
  toFun v := ⟨9 * v.1.1 + v.2.1, by omega⟩
  invFun k := (⟨k.1 / 9, by omega⟩, ⟨k.1 % 9, by omega⟩)
  left_inv v := by ext <;> simp; omega
  right_inv k := by ext; simp; omega
private lemma idx18_lt_nine (c : Fin 2) (i : Fin 9) : (idx18Equiv (c, i)).1 < 9 ↔ c = 0 := by
  fin_cases c <;> simp [idx18Equiv]
private def adj18Half (a b : ℕ) : Bool :=
  if a < 3 then
    (b == 9 + a) || (b == 9 + (a + 1) % 3) || (b == 3 + 2 * a) || (b == 3 + 2 * a + 1)
  else if 9 ≤ a && a < 12 then (b == 12 + 2 * (a - 9)) || (b == 12 + 2 * (a - 9) + 1)
  else if 3 ≤ a && a < 9 then 12 ≤ b && b < 18 &&
    ((b - 12 == (a - 3) % 6) || (b - 12 == (a - 3 + 1) % 6) || (b - 12 == (a - 3 + 2) % 6))
  else false
private def adj18Bool (u v : Fin 2 × Fin 9) : Bool :=
  adj18Half (idx18Equiv u).1 (idx18Equiv v).1 || adj18Half (idx18Equiv v).1 (idx18Equiv u).1

/-- Connected `4`-regular `18`-vertex graph (`N = 18, C = 2, n = 9`) violating Condition **C**
while admitting a unique collapsed full-rank gUFM minimizer at positive regularization. -/
def graph18 : SimpleGraph (Fin 2 × Fin 9) :=
  mkSimpleGraph adj18Bool (fun _ _ ↦ by simp only [adj18Bool, Bool.or_comm]) (by decide)
private def A18Fin : Matrix (Fin 18) (Fin 18) ℤ :=
  Matrix.of fun a b ↦ if adj18Half a.1 b.1 || adj18Half b.1 a.1 then 1 else 0

section Graph18Eval
private local instance instDecidableRelGraph18AdjEval : DecidableRel graph18.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (adj18Bool u v = true))
private lemma graph18_connected : graph18.Connected := by
  refine (SimpleGraph.connected_iff_exists_forall_reachable graph18).mpr ⟨(0, 0), fun ⟨c, i⟩ ↦ ?_⟩
  let A {u v : Fin 2 × Fin 9} (h : graph18.Adj u v) := h.reachable
  have r9 : graph18.Reachable (0, 0) (1, 0) := A (by decide)
  have r2 : graph18.Reachable (0, 0) (0, 2) := r9.trans (A (by decide))
  have r10 : graph18.Reachable (0, 0) (1, 1) := A (by decide)
  have r1 : graph18.Reachable (0, 0) (0, 1) := r10.trans (A (by decide))
  have r11 : graph18.Reachable (0, 0) (1, 2) := r2.trans (A (by decide))
  fin_cases c <;> fin_cases i <;>
    first | exact .refl _ | exact r1 | exact r2 | exact r9 | exact r10 | exact r11 |
      exact A (by decide) | exact r1.trans (A (by decide)) | exact r2.trans (A (by decide)) |
      exact r9.trans (A (by decide)) | exact r10.trans (A (by decide)) |
      exact r11.trans (A (by decide))
private lemma graph18_regular_eval (v : Fin 2 × Fin 9) : graph18.degree v = 4 := by
  rw [degree_eq_card_filter]; revert v; decide
private lemma graph18_not_condC_eval : ¬ SatisfiesCondC graph18 :=
  not_condC_of_regular_ne_card (by norm_num) graph18 graph18_regular_eval 0 0 0 3 (by decide)
private lemma graph18_normAdj_eq_eval :
    graphNormAdj graph18 = (4 : ℝ)⁻¹ • castIntMatrix (A18Fin.submatrix idx18Equiv idx18Equiv) :=
  graphNormAdj_eq_smul_castInt_of_regular graph18 graph18_regular_eval idx18Equiv A18Fin
    fun u v ↦ by simp [A18Fin, graph18, mkSimpleGraph, adj18Bool]
end Graph18Eval

/-- Classical decidability instance for `graph18.Adj`. -/
noncomputable scoped instance instDecidableRelGraph18Adj : DecidableRel graph18.Adj :=
  Classical.decRel graph18.Adj
private lemma graph18_regular (v : Fin 2 × Fin 9) : graph18.degree v = 4 := by
  convert graph18_regular_eval v
private lemma graph18_not_condC : ¬ SatisfiesCondC graph18 := by convert graph18_not_condC_eval
private lemma graph18_normAdj_eq :
    graphNormAdj graph18 =
      (4 : ℝ)⁻¹ • castIntMatrix (A18Fin.submatrix idx18Equiv idx18Equiv) := by
  convert graph18_normAdj_eq_eval
private def A18Inv4Fin : Matrix (Fin 18) (Fin 18) ℤ :=
  !![0,0,0,1,1,-3,1,1,-3,1,1,1,0,0,0,0,0,0; 0,0,0,1,-3,1,1,-3,1,1,1,1,0,0,0,0,0,0;
     0,0,0,-3,1,1,-3,1,1,1,1,1,0,0,0,0,0,0; 1,1,-3,0,0,0,0,0,0,0,0,0,1,1,1,-3,1,1;
     1,-3,1,0,0,0,0,0,0,0,0,0,-3,1,1,1,1,1; -3,1,1,0,0,0,0,0,0,0,0,0,1,1,1,1,1,-3;
     1,1,-3,0,0,0,0,0,0,0,0,0,1,1,-3,1,1,1; 1,-3,1,0,0,0,0,0,0,0,0,0,1,-3,1,1,1,1;
     -3,1,1,0,0,0,0,0,0,0,0,0,1,1,1,1,-3,1; 1,1,1,0,0,0,0,0,0,0,0,0,1,1,-3,1,1,-3;
     1,1,1,0,0,0,0,0,0,0,0,0,1,-3,1,1,-3,1; 1,1,1,0,0,0,0,0,0,0,0,0,-3,1,1,-3,1,1;
     0,0,0,1,-3,1,1,1,1,1,1,-3,0,0,0,0,0,0; 0,0,0,1,1,1,1,-3,1,1,-3,1,0,0,0,0,0,0;
     0,0,0,1,1,1,-3,1,1,-3,1,1,0,0,0,0,0,0; 0,0,0,-3,1,1,1,1,1,1,1,-3,0,0,0,0,0,0;
     0,0,0,1,1,1,1,1,-3,1,-3,1,0,0,0,0,0,0; 0,0,0,1,1,-3,1,1,1,-3,1,1,0,0,0,0,0,0]
private def Z18_5Fin : Matrix (Fin 2) (Fin 18) ℤ :=
  Matrix.of fun r k ↦ if (r.1 == 0) != (k.1 < 9) then 4 else 0
private def Y18Fin : Matrix (Fin 2) (Fin 18) ℤ :=
  Matrix.of fun r k ↦ if (r.1 == 0) == (k.1 < 9) then 1 else 0
private def Q18_3Fin : Matrix (Fin 2) (Fin 18) ℤ :=
  Matrix.of fun r k ↦ if (r.1 == 0) != (k.1 < 9) then 1 else 0

/-- Optimal classifier weight matrix `W2_18` for the `graph18` counterexample. -/
noncomputable def W2_18 : Matrix (Fin 2) (Fin 2) ℝ := !![0, 4 / 5; 4 / 5, 0]

/-- Optimal collapsed feature matrix `H_18` for the `graph18` counterexample. -/
noncomputable def H_18 : Matrix (Fin 2) (Fin 2 × Fin 9) ℝ :=
  blockExpand (n := 9) (1 : Matrix (Fin 2) (Fin 2) ℝ)

private noncomputable def Q18 : Matrix (Fin 2) (Fin 2 × Fin 9) ℝ :=
  (3 : ℝ)⁻¹ • castIntMatrix (Q18_3Fin.submatrix (Equiv.refl _) idx18Equiv)
private lemma graph18_Z_eq :
    W2_18 * H_18 = (5 : ℝ)⁻¹ • castIntMatrix (Z18_5Fin.submatrix (Equiv.refl _) idx18Equiv) := by
  ext r ⟨c, i⟩; simp only [W2_18, H_18, mul_blockExpand, Matrix.mul_one, blockExpand_apply,
    Matrix.smul_apply, smul_eq_mul, castIntMatrix_apply, Matrix.submatrix_apply, Z18_5Fin,
    Matrix.of_apply, Equiv.refl_apply]
  fin_cases r <;> fin_cases c <;> simp [idx18_lt_nine] <;> norm_num
private lemma graph18_Q_svd :
    (open scoped Matrix.Norms.L2Operator in ‖Q18‖ ≤ 1) ∧
      (Q18ᵀ * (W2_18 * H_18)).trace = Matrix.nuclearNorm (W2_18 * H_18) ∧
      Matrix.nuclearNorm (W2_18 * H_18) = 24 / 5 := by
  have hQQ : (Q18ᵀ)ᵀ * Q18ᵀ = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [Matrix.transpose_transpose, Q18, Matrix.transpose_smul, castIntMatrix_transpose,
      Matrix.transpose_submatrix]
    exact smul_castInt_submatrix_eq_one _ _ 9 Q18_3Fin Q18_3Finᵀ _ idx18Equiv
      (by decide) (by norm_num)
  have h11 : (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * 1 = 1 := by simp
  have hSVD : W2_18 * H_18 = (1 : Matrix (Fin 2) (Fin 2) ℝ) *
      Matrix.diagonal (fun _ : Fin 2 ↦ (12 / 5 : ℝ)) * (Q18ᵀ)ᵀ := by
    rw [Matrix.one_mul, Matrix.transpose_transpose, Q18, Matrix.mul_smul, graph18_Z_eq]
    ext r ⟨c, i⟩; simp only [Matrix.smul_apply, smul_eq_mul, castIntMatrix_apply,
      Matrix.submatrix_apply, Z18_5Fin, Q18_3Fin, Matrix.of_apply, Equiv.refl_apply,
      Matrix.diagonal_mul]
    fin_cases r <;> fin_cases c <;> simp [idx18_lt_nine] <;> norm_num
  have hnorm : open scoped Matrix.Norms.L2Operator in ‖Q18‖ ≤ 1 := by
    simpa only [Matrix.one_mul, Matrix.transpose_transpose] using
      Matrix.l2_opNorm_mul_transpose_le_one_of_transpose_mul_self h11 hQQ
  refine ⟨hnorm, by simpa only [Matrix.one_mul, Matrix.transpose_transpose] using
    Matrix.trace_transpose_mul_of_svd h11 hQQ (fun _ ↦ by norm_num) hSVD, by
    rw [hSVD, Matrix.nuclearNorm_of_svd h11 hQQ (fun _ ↦ by norm_num), Fin.sum_univ_two]
    norm_num⟩
private lemma graph18_convex_min_and_unique (Z' : Matrix (Fin 2) (Fin 2 × Fin 9) ℝ) :
    gufmConvexRisk (graphNormAdj graph18) (1 / 30) (W2_18 * H_18) ≤
        gufmConvexRisk (graphNormAdj graph18) (1 / 30) Z' ∧
      (gufmConvexRisk (graphNormAdj graph18) (1 / 30) Z' ≤
          gufmConvexRisk (graphNormAdj graph18) (1 / 30) (W2_18 * H_18) → Z' = W2_18 * H_18) := by
  let e2 := Equiv.refl (Fin 2); let Z := W2_18 * H_18
  obtain ⟨hQ_norm, hQ_tr, _⟩ := graph18_Q_svd
  have hY18 : targetMatrix 2 9 = castIntMatrix (Y18Fin.submatrix e2 idx18Equiv) := by
    ext r ⟨c, i⟩; simp only [targetMatrix_apply, castIntMatrix_apply, Matrix.submatrix_apply,
      Y18Fin, Matrix.of_apply, e2, Equiv.refl_apply]
    fin_cases r <;> fin_cases c <;> simp [idx18_lt_nine]
  have hkkt : ((2 * 9 : ℕ) : ℝ)⁻¹ •
      ((Z * graphNormAdj graph18 - targetMatrix 2 9) * (graphNormAdj graph18)ᵀ) +
      (1 / 30 : ℝ) • Q18 = 0 := by
    have hkkt_fin :
        (Z18_5Fin * A18Fin - (20 : ℤ) • Y18Fin) * A18Finᵀ + (16 : ℤ) • Q18_3Fin = 0 := by decide
    rw [show Z = (5 : ℝ)⁻¹ • castIntMatrix (Z18_5Fin.submatrix e2 idx18Equiv) from graph18_Z_eq,
      graph18_normAdj_eq, hY18, smul_castInt_submatrix_mul,
      show (5 : ℝ)⁻¹ * (4 : ℝ)⁻¹ = (20 : ℝ)⁻¹ by norm_num,
      inv_smul_castInt_sub (k := 20) (z := 20) (by norm_num) (by norm_num),
      Matrix.transpose_smul, castIntMatrix_transpose, Matrix.transpose_submatrix,
      Matrix.smul_mul, Matrix.mul_smul, castIntMatrix_mul,
      show (Z18_5Fin * A18Fin).submatrix e2 idx18Equiv - (20 : ℤ) • Y18Fin.submatrix e2
        idx18Equiv = (Z18_5Fin * A18Fin - (20 : ℤ) • Y18Fin).submatrix e2 idx18Equiv from rfl,
      Matrix.submatrix_mul_equiv _ A18Finᵀ e2 idx18Equiv idx18Equiv, Q18]
    ext r v
    have hzr := congrArg (Int.cast (R := ℝ)) (congrFun (congrFun hkkt_fin r) (idx18Equiv v))
    simp only [Matrix.add_apply, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul,
      castIntMatrix_apply, Matrix.submatrix_apply, e2, Equiv.refl_apply] at hzr ⊢
    push_cast at hzr; linear_combination (1440 : ℝ)⁻¹ * hzr
  have hlb := gufmConvexRisk_subgrad_lb (by norm_num) (by norm_num) (graphNormAdj graph18)
    (by norm_num) Z Q18 hQ_norm hQ_tr hkkt Z'
  refine ⟨?_, fun hle ↦ ?_⟩
  · linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ (2 * ((2 * 9 : ℕ) : ℝ))⁻¹)
      (frobeniusSq_nonneg ((Z' - Z) * graphNormAdj graph18))]
  have hf0 : frobeniusSq ((Z' - Z) * graphNormAdj graph18) = 0 := by
    have := frobeniusSq_nonneg ((Z' - Z) * graphNormAdj graph18); nlinarith
  have hAinv := smul_castInt_submatrix_eq_one (4 : ℝ)⁻¹ 1 4 A18Fin A18Inv4Fin idx18Equiv
    idx18Equiv (by decide) (by norm_num)
  rw [one_smul, ← graph18_normAdj_eq] at hAinv
  exact sub_eq_zero.mp (by rw [← Matrix.mul_one (Z' - Z), ← hAinv, ← Matrix.mul_assoc,
    (frobeniusSq_eq_zero_iff _).mp hf0, Matrix.zero_mul])
private lemma sum_fin_lt_two {d' : ℕ} (hd' : 2 ≤ d') (f : Fin 2 → ℝ) :
    (∑ k : Fin d', if k.1 < 2 then f (Fin.ofNat 2 k.1) else 0) = ∑ j : Fin 2, f j := by
  rw [← Finset.sum_filter]; symm
  exact Finset.sum_bij (fun j _ ↦ (⟨j.1, lt_of_lt_of_le j.2 hd'⟩ : Fin d'))
    (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩)
    (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun k hk ↦ ⟨⟨k.1, (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    (fun j _ ↦ by congr 1; exact (Fin.ext (Nat.mod_eq_of_lt j.isLt)).symm)
private lemma graph18_risk_eq_convex :
    gufmRisk (graphNormAdj graph18) (2 / 225) (1 / 8) W2_18 H_18 =
      gufmConvexRisk (graphNormAdj graph18) (1 / 30) (W2_18 * H_18) := by
  have hW : frobeniusSq W2_18 = 32 / 25 := by rw [frobeniusSq_def]; simp [W2_18]; norm_num
  have hH : frobeniusSq H_18 = 18 := by
    rw [frobeniusSq_def]; simp [H_18, Fintype.sum_prod_type, Fin.sum_univ_two]; norm_num
  rw [gufmRisk_def, gufmConvexRisk_def, Matrix.mul_assoc, hW, hH, graph18_Q_svd.2.2]; ring
private lemma graph18_witness_props : IsCollapsed H_18 ∧ IsFullRankProduct (W2_18 * H_18) := by
  refine ⟨(isCollapsed_iff_exists_blockExpand H_18).mpr ⟨1, rfl⟩, ?_⟩
  rw [H_18, mul_blockExpand, Matrix.mul_one]
  refine isFullRankProduct_blockExpand_of_mul_eq_one (by norm_num) (N := (25 / 16 : ℝ) • W2_18) ?_
  ext i j; fin_cases i <;> fin_cases j <;> simp [W2_18, Matrix.mul_apply, Fin.sum_univ_two] <;>
    norm_num
private lemma graph18_le_implies_collapsed_full {d' : ℕ} (W2' : Matrix (Fin 2) (Fin d') ℝ)
    (H' : Matrix (Fin d') (Fin 2 × Fin 9) ℝ)
    (hle : gufmRisk (graphNormAdj graph18) (2 / 225) (1 / 8) W2' H' ≤
      gufmRisk (graphNormAdj graph18) (2 / 225) (1 / 8) W2_18 H_18) :
    W2' * H' = W2_18 * H_18 ∧ IsCollapsed H' ∧ IsFullRankProduct (W2' * H') := by
  have hlamZ : Real.sqrt ((2 / 225 : ℝ) * (1 / 8)) = 1 / 30 := by
    rw [show (2 / 225 : ℝ) * (1 / 8) = (1 / 30) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hcvx : gufmConvexRisk (graphNormAdj graph18) (1 / 30) (W2' * H') ≤
      gufmConvexRisk (graphNormAdj graph18) (1 / 30) (W2_18 * H_18) := by
    rw [← graph18_risk_eq_convex, ← hlamZ]
    exact (gufmConvexRisk_le_gufmRisk _ (by norm_num) (by norm_num) W2' H').trans hle
  have hZeq : W2' * H' = W2_18 * H_18 := (graph18_convex_min_and_unique (W2' * H')).2 hcvx
  let P := blockAvgProj 2 9
  have hnn_le := nuclearNorm_le_reg_of_mul (by norm_num : (0 : ℝ) < 2 / 225)
    (by norm_num : (0 : ℝ) < 1 / 8) W2' (H' * P)
  rw [hlamZ, show W2' * (H' * P) = W2_18 * H_18 by rw [← Matrix.mul_assoc, hZeq, Matrix.mul_assoc,
    (isCollapsed_iff_mul_blockAvgProj (by norm_num) H_18).mp graph18_witness_props.1]] at hnn_le
  have h1 := graph18_risk_eq_convex; rw [gufmRisk_def, gufmConvexRisk_def, Matrix.mul_assoc] at h1
  rw [gufmRisk_def, gufmRisk_def, hZeq, Matrix.mul_assoc] at hle
  have hperp0 : frobeniusSq (H' * (1 - P)) = 0 := le_antisymm (by
    linarith [frobeniusSq_eq_mul_blockAvgProj_add 2 (by norm_num) H']) (frobeniusSq_nonneg _)
  exact ⟨hZeq, (isCollapsed_iff_mul_blockAvgProj (by norm_num) H').mpr (sub_eq_zero.mp (by
    simpa [Matrix.mul_sub, Matrix.mul_one] using (frobeniusSq_eq_zero_iff _).mp hperp0)).symm,
    by rw [hZeq]; exact graph18_witness_props.2⟩

/-- Counterexample on connected `4`-regular `graph18` (`N = 18`): Condition **C** fails, yet at
`λ_H = 2 / 225, λ_{W_2} = 1 / 8` every global minimizer is collapsed with full-rank product. -/
theorem graph18_minimizer_unique :
    graph18.Connected ∧ (∀ v, graph18.degree v = 4) ∧
      (graphNormAdj graph18)ᵀ = graphNormAdj graph18 ∧ ¬ SatisfiesCondC graph18 ∧
      IsCollapsed H_18 ∧ IsFullRankProduct (W2_18 * H_18) ∧
      (∀ (d' : ℕ) (W2' : Matrix (Fin 2) (Fin d') ℝ) (H' : Matrix (Fin d') (Fin 2 × Fin 9) ℝ),
        gufmRisk (graphNormAdj graph18) (2 / 225) (1 / 8) W2_18 H_18 ≤
          gufmRisk (graphNormAdj graph18) (2 / 225) (1 / 8) W2' H') ∧
      (∀ (d' : ℕ) (W2' : Matrix (Fin 2) (Fin d') ℝ) (H' : Matrix (Fin d') (Fin 2 × Fin 9) ℝ),
        (∀ (d'' : ℕ) (W2'' : Matrix (Fin 2) (Fin d'') ℝ)
            (H'' : Matrix (Fin d'') (Fin 2 × Fin 9) ℝ),
          gufmRisk (graphNormAdj graph18) (2 / 225) (1 / 8) W2' H' ≤
            gufmRisk (graphNormAdj graph18) (2 / 225) (1 / 8) W2'' H'') →
        W2' * H' = W2_18 * H_18 ∧ IsCollapsed H' ∧ IsFullRankProduct (W2' * H')) ∧
      (∀ (d' : ℕ) (_hd' : 2 ≤ d') (W2' : Matrix (Fin 2) (Fin d') ℝ)
          (H' : Matrix (Fin d') (Fin 2 × Fin 9) ℝ),
        (∀ (W2'' : Matrix (Fin 2) (Fin d') ℝ) (H'' : Matrix (Fin d') (Fin 2 × Fin 9) ℝ),
          gufmRisk (graphNormAdj graph18) (2 / 225) (1 / 8) W2' H' ≤
            gufmRisk (graphNormAdj graph18) (2 / 225) (1 / 8) W2'' H'') →
        W2' * H' = W2_18 * H_18 ∧ IsCollapsed H' ∧ IsFullRankProduct (W2' * H')) := by
  obtain ⟨hH18, hfull18⟩ := graph18_witness_props
  have hlamZ : Real.sqrt ((2 / 225 : ℝ) * (1 / 8)) = 1 / 30 := by
    rw [show (2 / 225 : ℝ) * (1 / 8) = (1 / 30) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hmin_all : ∀ (d' : ℕ) (W2' : Matrix (Fin 2) (Fin d') ℝ)
      (H' : Matrix (Fin d') (Fin 2 × Fin 9) ℝ),
      gufmRisk (graphNormAdj graph18) (2 / 225) (1 / 8) W2_18 H_18 ≤
        gufmRisk (graphNormAdj graph18) (2 / 225) (1 / 8) W2' H' := fun d' W2' H' ↦ by
    rw [graph18_risk_eq_convex]
    exact (graph18_convex_min_and_unique (W2' * H')).1.trans
      (by rw [← hlamZ]; exact gufmConvexRisk_le_gufmRisk _ (by norm_num) (by norm_num) W2' H')
  refine ⟨graph18_connected, graph18_regular,
    graphNormAdj_transpose_of_regular graph18 graph18_regular, graph18_not_condC, hH18, hfull18,
    hmin_all, fun d' W2' H' hmin ↦ graph18_le_implies_collapsed_full W2' H' (hmin 2 W2_18 H_18),
    fun d' hd' W2' H' hmin ↦ ?_⟩
  let padW : Matrix (Fin 2) (Fin d') ℝ :=
    Matrix.of fun i k ↦ if k.1 < 2 then W2_18 i (Fin.ofNat 2 k.1) else 0
  let padH : Matrix (Fin d') (Fin 2 × Fin 9) ℝ :=
    Matrix.of fun k v ↦ if k.1 < 2 then H_18 (Fin.ofNat 2 k.1) v else 0
  have hmul : padW * padH = W2_18 * H_18 := by
    ext i v; rw [Matrix.mul_apply, Matrix.mul_apply, ← sum_fin_lt_two hd']
    exact Finset.sum_congr rfl fun k _ ↦ by
      simp only [padW, padH, Matrix.of_apply]; split_ifs <;> simp
  have hfW : frobeniusSq padW = frobeniusSq W2_18 := by
    rw [frobeniusSq_def, frobeniusSq_def]; exact Finset.sum_congr rfl fun i _ ↦ by
      simpa [padW] using sum_fin_lt_two hd' fun j ↦ (W2_18 i j) ^ 2
  have hfH : frobeniusSq padH = frobeniusSq H_18 := by
    rw [frobeniusSq_def, frobeniusSq_def, Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun v _ ↦ by
      simpa [padH] using sum_fin_lt_two hd' fun j ↦ (H_18 j v) ^ 2
  exact graph18_le_implies_collapsed_full W2' H'
    ((hmin padW padH).trans_eq (by rw [gufmRisk_def, gufmRisk_def, hmul, hfW, hfH]))

/-- **Disproof of `thm:gufm_nc` necessity at `√(λ_H λ_{W_2}) > 0` for regular graphs**
(`camera_ready.tex:528`): `graph18` fails Condition **C**, yet admits a collapsed full-rank
minimizer at `λ_H = 2 / 225, λ_{W_2} = 1 / 8`. -/
theorem thm_gufm_nc_necessity_pos_reg_disproof :
    ¬ (∀ {C n d r : ℕ} (_hC : 2 ≤ C) (_hn : 2 ≤ n) (_hd : C ≤ d) (_hr : 0 < r)
        (G : SimpleGraph (Fin C × Fin n)) [DecidableRel G.Adj]
        (_hconn : G.Connected) (_hreg : ∀ v, G.degree v = r)
        {lamH lamW2 : ℝ} (_hlamH : 0 < lamH) (_hlamW2 : 0 < lamW2)
        (W2 : Matrix (Fin C) (Fin d) ℝ) (H : Matrix (Fin d) (Fin C × Fin n) ℝ),
        IsCollapsed H → IsFullRankProduct (W2 * H) →
        (∀ (W2' : Matrix (Fin C) (Fin d) ℝ) (H' : Matrix (Fin d) (Fin C × Fin n) ℝ),
          gufmRisk (graphNormAdj G) lamH lamW2 W2 H ≤
            gufmRisk (graphNormAdj G) lamH lamW2 W2' H') →
        SatisfiesCondC G) := by
  intro h
  obtain ⟨hconn, hreg, _, hnotC, hcoll, hfull, hmin_all, _, _⟩ := graph18_minimizer_unique
  exact hnotC (h (C := 2) (n := 9) (d := 2) (r := 4) le_rfl (by norm_num) le_rfl (by norm_num)
    graph18 hconn hreg (lamH := 2 / 225) (lamW2 := 1 / 8) (by norm_num) (by norm_num)
    W2_18 H_18 hcoll hfull (hmin_all 2))

/-! ### 6. Higham–Kim QME Relation, `lemma:gen_schur_A_hat` Disproof, and Non-Vacuity -/

private lemma fromBlocks_mul_elim {n R : Type*} [CommRing R] [Fintype n]
    (A B C D X Y : Matrix n n R) :
    Matrix.fromBlocks A B C D * Matrix.of (Sum.elim X Y) =
      Matrix.of (Sum.elim (A * X + B * Y) (C * X + D * Y)) := by
  ext (i | i) j <;> simp only [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
    Matrix.of_apply] <;> rfl
private lemma elim_mul_right {n R : Type*} [CommRing R] [Fintype n] (X Y T : Matrix n n R) :
    Matrix.of (Sum.elim X Y) * T = Matrix.of (Sum.elim (X * T) (Y * T)) := by
  ext (i | i) j <;> simp only [Matrix.mul_apply, Matrix.of_apply] <;> rfl

/-- **Repaired Higham–Kim invariant-subspace characterization** for `S² - C₁ S - C₀ = 0`:
when `K₁₁ R⁻¹ = 1`, `F [K₁₁; K₂₁] = [K₁₁; K₂₁] T` characterizes `S = K₂₁ R⁻¹` with
`S K₁₁ = K₂₁` (not `K₁₁ S = K₂₁`) and `T = R⁻¹ K₂₁`. -/
theorem repaired_higham_kim_qme_invariant {n R : Type*} [CommRing R] [Fintype n] [DecidableEq n]
    (C0 C1 K11 K21 Rinv : Matrix n n R) (hK : K11 * Rinv = 1) :
    let F := Matrix.fromBlocks (0 : Matrix n n R) 1 C0 C1
    let X := Matrix.of (Sum.elim K11 K21)
    (∀ S : Matrix n n R, S * S - C1 * S - C0 = 0 ∧ K21 * Rinv = S →
      S * K11 = K21 ∧ F * X = X * (Rinv * K21)) ∧
    (∀ T : Matrix n n R, F * X = X * T →
      (K21 * Rinv) * (K21 * Rinv) - C1 * (K21 * Rinv) - C0 = 0 ∧
        (K21 * Rinv) * K11 = K21 ∧ T = Rinv * K21) := by
  intro F X
  have hRK : Rinv * K11 = 1 := (Matrix.mul_eq_one_comm_of_card_eq _ _ _ rfl).mp hK
  have hFX : F * X = Matrix.of (Sum.elim K21 (C0 * K11 + C1 * K21)) := by
    simp only [F, X, fromBlocks_mul_elim, Matrix.zero_mul, Matrix.one_mul, zero_add]
  refine ⟨fun S ⟨hS, hKS⟩ ↦ ?_, fun T hT ↦ ?_⟩
  · have hSK : S * K11 = K21 := by rw [← hKS, Matrix.mul_assoc, hRK, Matrix.mul_one]
    have hbot : C0 * K11 + C1 * K21 = K21 * (Rinv * K21) := by
      rw [← hSK, ← Matrix.mul_assoc C1, ← Matrix.add_mul, show C0 + C1 * S = S * S by
        rw [← sub_zero (S * S), ← hS]; abel, Matrix.mul_assoc, hSK, ← hKS, Matrix.mul_assoc]
    exact ⟨hSK, by rw [hFX, elim_mul_right, ← Matrix.mul_assoc K11, hK, Matrix.one_mul, ← hbot]⟩
  · rw [hFX, elim_mul_right] at hT
    have htop : K21 = K11 * T := by
      ext i j; exact congrArg (fun M : Matrix (n ⊕ n) n R ↦ M (Sum.inl i) j) hT
    have hbot : C0 * K11 + C1 * K21 = K21 * T := by
      ext i j; exact congrArg (fun M : Matrix (n ⊕ n) n R ↦ M (Sum.inr i) j) hT
    have hTR : T = Rinv * K21 := by rw [← Matrix.one_mul T, ← hRK, Matrix.mul_assoc, ← htop]
    have hq : C0 + C1 * (K21 * Rinv) = (K21 * Rinv) * (K21 * Rinv) := by
      rw [← Matrix.mul_one C0, ← hK, ← Matrix.mul_assoc C0, ← Matrix.mul_assoc C1,
        ← Matrix.add_mul, hbot, hTR]; simp only [Matrix.mul_assoc]
    exact ⟨by rw [← hq]; abel, by rw [Matrix.mul_assoc, hRK, Matrix.mul_one], hTR⟩

private def adjC4Bool (u v : Fin 2 × Fin 2) : Bool := u.1 != v.1
private def graphC4 : SimpleGraph (Fin 2 × Fin 2) :=
  mkSimpleGraph adjC4Bool (fun _ _ ↦ by simp [adjC4Bool, bne_comm]) (fun _ ↦ by simp [adjC4Bool])
private local instance instDecidableRelGraphC4Adj : DecidableRel graphC4.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (adjC4Bool u v = true))
private lemma graphC4_connected : graphC4.Connected := by
  refine (SimpleGraph.connected_iff_exists_forall_reachable graphC4).mpr ⟨(0, 0), fun ⟨c, i⟩ ↦ ?_⟩
  have r10 : graphC4.Reachable (0, 0) (1, 0) := SimpleGraph.Adj.reachable (by decide)
  fin_cases c <;> fin_cases i <;> first | exact .refl _ | exact r10 |
    exact SimpleGraph.Adj.reachable (by decide) |
    exact r10.trans (SimpleGraph.Adj.reachable (by decide))
private lemma graphC4_regular (v : Fin 2 × Fin 2) : graphC4.degree v = 2 := by
  rw [degree_eq_card_filter]; revert v; decide
private lemma graphC4_condC : SatisfiesCondC graphC4 := by
  rw [satisfiesCondC_def]; intro c c' i j
  simp only [neighborFrac_def, sum_adjMatrix_row_eq_card_filter, graphC4_regular]; congr 2
private def idx4Equiv : Fin 2 × Fin 2 ≃ Fin 4 where
  toFun v := ⟨2 * v.1.1 + v.2.1, by omega⟩
  invFun k := (⟨k.1 / 2, by omega⟩, ⟨k.1 % 2, by omega⟩)
  left_inv := fun ⟨c, i⟩ ↦ by fin_cases c <;> fin_cases i <;> rfl
  right_inv k := by fin_cases k <;> rfl
private def idx4SumEquiv : (Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2) ≃ Fin 8 where
  toFun | .inl v => Fin.castAdd 4 (idx4Equiv v) | .inr v => Fin.natAdd 4 (idx4Equiv v)
  invFun k := if h : k.1 < 4 then .inl (idx4Equiv.symm ⟨k.1, h⟩)
    else .inr (idx4Equiv.symm ⟨k.1 - 4, by omega⟩)
  left_inv x := by rcases x with ⟨c, i⟩ | ⟨c, i⟩ <;> fin_cases c <;> fin_cases i <;> rfl
  right_inv k := by fin_cases k <;> rfl
private def A4Fin : Matrix (Fin 4) (Fin 4) ℤ :=
  !![0, 0, 1, 1; 0, 0, 1, 1; 1, 1, 0, 0; 1, 1, 0, 0]
private def Z4_4Fin : Matrix (Fin 2) (Fin 4) ℤ := !![0, 0, 1, 1; 1, 1, 0, 0]
private def Z4Pinv4Fin : Matrix (Fin 4) (Fin 2) ℤ := !![0, 1; 0, 1; 1, 0; 1, 0]
private def Y4_4Fin : Matrix (Fin 2) (Fin 4) ℤ := !![1, 1, 0, 0; 0, 0, 1, 1]
private lemma graphC4_normAdj_eq :
    graphNormAdj graphC4 = (2 : ℝ)⁻¹ • castIntMatrix (A4Fin.submatrix idx4Equiv idx4Equiv) :=
  graphNormAdj_eq_smul_castInt_of_regular graphC4 graphC4_regular idx4Equiv A4Fin
    fun u v ↦ by revert u v; decide
private noncomputable def J4_swap : Matrix (Fin 2) (Fin 2 × Fin 2) ℝ :=
  blockExpand (n := 2) !![(0 : ℝ), 1; 1, 0]
private lemma J4_swap_eq :
    J4_swap = castIntMatrix (Z4_4Fin.submatrix (Equiv.refl _) idx4Equiv) := by
  ext r ⟨c, i⟩; fin_cases r <;> fin_cases c <;> fin_cases i <;>
    simp [J4_swap, castIntMatrix_apply, Z4_4Fin, idx4Equiv]
private lemma Y4_eq :
    targetMatrix 2 2 = castIntMatrix (Y4_4Fin.submatrix (Equiv.refl _) idx4Equiv) := by
  ext r ⟨c, i⟩; fin_cases r <;> fin_cases c <;> fin_cases i <;>
    simp [castIntMatrix_apply, Y4_4Fin, idx4Equiv]
private lemma graphC4_J_mul_normAdj : J4_swap * graphNormAdj graphC4 = targetMatrix 2 2 := by
  rw [J4_swap_eq, Y4_eq, graphC4_normAdj_eq, ← one_smul ℝ (castIntMatrix _),
    smul_castInt_submatrix_mul, show Z4_4Fin * A4Fin = (2 : ℤ) • Y4_4Fin by decide,
    show ((2 : ℤ) • Y4_4Fin).submatrix (Equiv.refl _) idx4Equiv =
      (2 : ℤ) • Y4_4Fin.submatrix (Equiv.refl _) idx4Equiv from rfl,
    ← castIntMatrix_smul, smul_smul]; norm_num
private lemma graphC4_target_mul_normAdj : targetMatrix 2 2 * graphNormAdj graphC4 = J4_swap := by
  rw [J4_swap_eq, Y4_eq, graphC4_normAdj_eq, ← one_smul ℝ (castIntMatrix _),
    smul_castInt_submatrix_mul, show Y4_4Fin * A4Fin = (2 : ℤ) • Z4_4Fin by decide,
    show ((2 : ℤ) • Z4_4Fin).submatrix (Equiv.refl _) idx4Equiv =
      (2 : ℤ) • Z4_4Fin.submatrix (Equiv.refl _) idx4Equiv from rfl,
    ← castIntMatrix_smul, smul_smul]; norm_num
private lemma graphC4_convex_min {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) :
    let lamZ := (1 - α) * Real.sqrt 2 / 4; let Z := α • J4_swap
    (∀ Z' : Matrix (Fin 2) (Fin 2 × Fin 2) ℝ,
      gufmConvexRisk (graphNormAdj graphC4) lamZ Z ≤
        gufmConvexRisk (graphNormAdj graphC4) lamZ Z') ∧
      Matrix.nuclearNorm Z = 2 * α * Real.sqrt 2 := by
  intro lamZ Z
  let Q : Matrix (Fin 2) (Fin 2 × Fin 2) ℝ := (Real.sqrt 2 / 2 : ℝ) • J4_swap
  have hQQ : (Qᵀ)ᵀ * Qᵀ = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [Matrix.transpose_transpose]; dsimp only [Q]
    rw [J4_swap_eq, Matrix.transpose_smul, castIntMatrix_transpose, Matrix.transpose_submatrix]
    exact smul_castInt_submatrix_eq_one _ _ 2 Z4_4Fin Z4_4Finᵀ _ _ (by decide)
      (by rw [← sq, div_pow, Real.sq_sqrt zero_le_two]; norm_num)
  have h11 : (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * 1 = 1 := by simp
  have hQ_norm : open scoped Matrix.Norms.L2Operator in ‖Q‖ ≤ 1 := by
    simpa only [Matrix.one_mul, Matrix.transpose_transpose] using
      Matrix.l2_opNorm_mul_transpose_le_one_of_transpose_mul_self h11 hQQ
  have hSVD : Z = (1 : Matrix (Fin 2) (Fin 2) ℝ) *
      Matrix.diagonal (fun _ : Fin 2 ↦ α * Real.sqrt 2) * (Qᵀ)ᵀ := by
    have hd : Matrix.diagonal (fun _ : Fin 2 ↦ α * Real.sqrt 2) = (α * Real.sqrt 2) • 1 := by
      ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
    rw [Matrix.one_mul, Matrix.transpose_transpose, hd, Matrix.smul_mul, Matrix.one_mul]
    dsimp only [Z, Q]; rw [smul_smul, show α * Real.sqrt 2 * (Real.sqrt 2 / 2) = α by
      rw [mul_div_assoc', mul_assoc, Real.mul_self_sqrt zero_le_two]; ring]
  have hQ_tr : (Qᵀ * Z).trace = Matrix.nuclearNorm Z := by
    simpa only [Matrix.one_mul, Matrix.transpose_transpose] using
      Matrix.trace_transpose_mul_of_svd h11 hQQ
        (fun _ ↦ mul_nonneg hα.le (Real.sqrt_nonneg _)) hSVD
  have hkkt : ((2 * 2 : ℕ) : ℝ)⁻¹ •
      ((Z * graphNormAdj graphC4 - targetMatrix 2 2) * (graphNormAdj graphC4)ᵀ) +
      lamZ • Q = 0 := by
    dsimp only [Z, Q]
    rw [Matrix.smul_mul, graphC4_J_mul_normAdj, Matrix.sub_mul, Matrix.smul_mul,
      graphNormAdj_transpose_of_regular graphC4 graphC4_regular, graphC4_target_mul_normAdj,
      show α • J4_swap - J4_swap = (α - 1) • J4_swap by rw [sub_smul, one_smul], smul_smul,
      smul_smul, ← add_smul, show ((2 * 2 : ℕ) : ℝ)⁻¹ * (α - 1) + lamZ * (Real.sqrt 2 / 2) = 0 by
        dsimp [lamZ]; have h2 := Real.mul_self_sqrt zero_le_two; norm_num
        linear_combination ((1 - α) / 8) * h2, zero_smul]
  refine ⟨fun Z' ↦ ?_, ?_⟩
  · linarith [gufmConvexRisk_subgrad_lb (by norm_num) (by norm_num) (graphNormAdj graphC4)
        (div_nonneg (mul_nonneg (sub_nonneg.mpr hα1) (Real.sqrt_nonneg _)) (by norm_num))
        Z Q hQ_norm hQ_tr hkkt Z',
      mul_nonneg (by norm_num : (0 : ℝ) ≤ (2 * ((2 * 2 : ℕ) : ℝ))⁻¹)
        (frobeniusSq_nonneg ((Z' - Z) * graphNormAdj graphC4))]
  · rw [hSVD, Matrix.nuclearNorm_of_svd h11 hQQ
      (fun _ ↦ mul_nonneg hα.le (Real.sqrt_nonneg _)), Fin.sum_univ_two]; ring
private def F4_8Fin : Matrix (Fin 8) (Fin 8) ℤ :=
  !![ 0, 0, 0, 0, 8, 0, 0, 0;  0, 0, 0, 0, 0, 8, 0, 0;
      0, 0, 0, 0, 0, 0, 8, 0;  0, 0, 0, 0, 0, 0, 0, 8;
     -3,-3, 0, 0, 0, 0, 7, 7; -3,-3, 0, 0, 0, 0, 7, 7;
      0, 0,-3,-3, 7, 7, 0, 0;  0, 0,-3,-3, 7, 7, 0, 0]
private def K_rat10Fin : Matrix (Fin 8) (Fin 8) ℤ :=
  !![ 5, 5, 0, 0, 4, 4,-3, 3; -5,-5, 0, 0, 4, 4,-3, 3;
      5,-5, 0, 0, 4,-4,-3,-3; -5, 5, 0, 0, 4,-4,-3,-3;
      0, 0, 5, 5, 3,-3, 4, 4;  0, 0,-5,-5, 3,-3, 4, 4;
      0, 0, 5,-5, 3, 3, 4,-4;  0, 0,-5, 5, 3, 3, 4,-4]
private def B_HKFin : Matrix (Fin 8) (Fin 8) ℤ :=
  !![-1,-2, 0, 1,-1, 0, 0,-1; -1, 2, 0, 1,-1, 0, 0,-1;
      1, 0,-2, 1, 1, 0, 0,-1;  1, 0, 2, 1, 1, 0, 0,-1;
      1, 0, 0, 1,-1,-2, 0, 1;  1, 0, 0, 1,-1, 2, 0, 1;
     -1, 0, 0, 1, 1, 0,-2, 1; -1, 0, 0, 1, 1, 0, 2, 1]
private def blk11 (M : Matrix (Fin 8) (Fin 8) ℤ) : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of fun i j ↦ M (Fin.castAdd 4 i) (Fin.castAdd 4 j)
private def blk21 (M : Matrix (Fin 8) (Fin 8) ℤ) : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of fun i j ↦ M (Fin.natAdd 4 i) (Fin.castAdd 4 j)
private lemma schur_orthog_and_upper (MFin : Matrix (Fin 8) (Fin 8) ℤ) (c : ℝ) (k : ℤ)
    (hck : c ^ 2 * (k : ℝ) = 1) (horth : MFinᵀ * MFin = k • 1)
    (hup : ∀ i j : Fin 8, j < i → (MFinᵀ * F4_8Fin * MFin) i j = 0) :
    let M := c • castIntMatrix (MFin.submatrix idx4SumEquiv idx4SumEquiv)
    Mᵀ * M = 1 ∧ M * Mᵀ = 1 ∧
      (∀ a b, idx4SumEquiv b < idx4SumEquiv a →
        (Mᵀ * ((8 : ℝ)⁻¹ • castIntMatrix (F4_8Fin.submatrix idx4SumEquiv idx4SumEquiv)) * M) a b =
          0 ∧ (Mᵀ * M) a b = 0) ∧
      M.toBlocks₁₁ = c • castIntMatrix ((blk11 MFin).submatrix idx4Equiv idx4Equiv) ∧
      M.toBlocks₂₁ = c • castIntMatrix ((blk21 MFin).submatrix idx4Equiv idx4Equiv) := by
  intro M
  have hMM : Mᵀ * M = 1 := by
    rw [Matrix.transpose_smul, castIntMatrix_transpose, Matrix.transpose_submatrix]
    exact smul_castInt_submatrix_eq_one c c k MFinᵀ MFin idx4SumEquiv idx4SumEquiv horth
      (by linear_combination hck)
  have hTM : Mᵀ * ((8 : ℝ)⁻¹ • castIntMatrix (F4_8Fin.submatrix idx4SumEquiv idx4SumEquiv)) * M =
      (c ^ 2 * (8 : ℝ)⁻¹) •
        castIntMatrix ((MFinᵀ * F4_8Fin * MFin).submatrix idx4SumEquiv idx4SumEquiv) := by
    rw [Matrix.transpose_smul, castIntMatrix_transpose, Matrix.transpose_submatrix,
      smul_castInt_submatrix_mul, smul_castInt_submatrix_mul]; congr 1; ring
  refine ⟨hMM, (Matrix.mul_eq_one_comm_of_card_eq _ _ _ rfl).mp hMM, fun a b hab ↦
    ⟨by rw [hTM]; simp [castIntMatrix_apply, hup _ _ hab],
     by rw [hMM, Matrix.one_apply_ne fun h ↦ by subst h; exact lt_irrefl _ hab]⟩,
    rfl, rfl⟩
private lemma blocks_mul_ne_of_int (left : Bool) {M11 M21 : Matrix (Fin 4) (Fin 4) ℤ} {c : ℝ}
    (hc : c ≠ 0) {i j : Fin 4}
    (hne : (if left then M11 * A4Fin else A4Fin * M11) i j ≠ (2 : ℤ) * M21 i j) :
    (if left then (c • castIntMatrix (M11.submatrix idx4Equiv idx4Equiv)) * graphNormAdj graphC4
      else graphNormAdj graphC4 * (c • castIntMatrix (M11.submatrix idx4Equiv idx4Equiv))) ≠
      c • castIntMatrix (M21.submatrix idx4Equiv idx4Equiv) := fun heq ↦ by
  have hcell := congrFun (congrFun heq (idx4Equiv.symm i)) (idx4Equiv.symm j)
  cases left <;>
    (simp only [Bool.false_eq_true, ↓reduceIte] at hne hcell
     rw [graphC4_normAdj_eq, smul_castInt_submatrix_mul] at hcell
     simp only [Matrix.smul_apply, smul_eq_mul, castIntMatrix_apply, Matrix.submatrix_apply,
       Equiv.apply_symm_apply] at hcell
     exact hne (Int.cast_injective (α := ℝ) (by
       push_cast; exact mul_left_cancel₀ hc (by linear_combination 2 * hcell))))

/-- Complete `C₄` witness for `lemma:gen_schur_A_hat`: Moore–Penrose `Z†`, QME solution,
rational Schur `K_rat` (violating both `K₁₁ Â = K₂₁` and `Â K₁₁ = K₂₁`), and Higham–Kim
`K_HK` (satisfying `Â K₁₁ = K₂₁` while violating `K₁₁ Â = K₂₁`). -/
theorem lemma_gen_schur_C4_witness :
    ∃ (G : SimpleGraph (Fin 2 × Fin 2)) (_ : DecidableRel G.Adj)
      (W2 : Matrix (Fin 2) (Fin 2) ℝ) (H : Matrix (Fin 2) (Fin 2 × Fin 2) ℝ)
      (Z_pinv : Matrix (Fin 2 × Fin 2) (Fin 2) ℝ)
      (K_rat K_HK : Matrix ((Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2))
        ((Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2)) ℝ),
      let Ahat := graphNormAdj G
      let Z := W2 * H
      let B := (Z * Ahat - targetMatrix 2 2) * Ahatᵀ
      let F := Matrix.fromBlocks (0 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) 1
        (Z.pinv * B) (Z.pinv * targetMatrix 2 2)
      let E : Matrix ((Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2))
        ((Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2)) ℝ := 1
      let upperTri := fun T : Matrix ((Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2))
          ((Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2)) ℝ ↦
        ∀ a b, (match b, a with
          | .inl _, .inr _ => True
          | .inl v, .inl u => v.1 < u.1 ∨ (v.1 = u.1 ∧ v.2 < u.2)
          | .inr v, .inr u => v.1 < u.1 ∨ (v.1 = u.1 ∧ v.2 < u.2)
          | .inr _, .inl _ => False) → T a b = 0
      G.Connected ∧ (∀ v, G.degree v = 2) ∧ SatisfiesCondC G ∧ Ahatᵀ = Ahat ∧
        IsCollapsed H ∧ IsFullRankProduct Z ∧
        (∀ (W2' : Matrix (Fin 2) (Fin 2) ℝ) (H' : Matrix (Fin 2) (Fin 2 × Fin 2) ℝ),
          gufmRisk Ahat (1 / 49) (9 / 8) W2 H ≤ gufmRisk Ahat (1 / 49) (9 / 8) W2' H') ∧
        Matrix.IsMoorePenroseInverse Z Z_pinv ∧ Z.pinv = Z_pinv ∧
        Ahat * Ahat - Z.pinv * targetMatrix 2 2 * Ahat - Z.pinv * B = 0 ∧
        (K_ratᵀ * K_rat = 1 ∧ K_rat * K_ratᵀ = 1 ∧
          upperTri (K_ratᵀ * F * K_rat) ∧ upperTri (K_ratᵀ * E * K_rat) ∧
          K_rat.toBlocks₁₁ * Ahat ≠ K_rat.toBlocks₂₁ ∧
          Ahat * K_rat.toBlocks₁₁ ≠ K_rat.toBlocks₂₁) ∧
        (K_HKᵀ * K_HK = 1 ∧ K_HK * K_HKᵀ = 1 ∧
          upperTri (K_HKᵀ * F * K_HK) ∧ upperTri (K_HKᵀ * E * K_HK) ∧
          Ahat * K_HK.toBlocks₁₁ = K_HK.toBlocks₂₁ ∧
          K_HK.toBlocks₁₁ * Ahat ≠ K_HK.toBlocks₂₁) := by
  let e2 := Equiv.refl (Fin 2)
  let Z4 := (4 / 7 : ℝ) • castIntMatrix (Z4_4Fin.submatrix e2 idx4Equiv)
  let Z4p := (7 / 8 : ℝ) • castIntMatrix (Z4Pinv4Fin.submatrix idx4Equiv e2)
  have hZ4_eq : Z4 = (4 / 7 : ℝ) • J4_swap := by rw [J4_swap_eq]
  have hlamZ : Real.sqrt ((1 / 49 : ℝ) * (9 / 8)) = (1 - 4 / 7 : ℝ) * Real.sqrt 2 / 4 := by
    rw [show (1 / 49 : ℝ) * (9 / 8) = (3 * Real.sqrt 2 / 28) ^ 2 by
        rw [div_pow, mul_pow, Real.sq_sqrt zero_le_two]; norm_num,
      Real.sqrt_sq (by positivity)]; ring
  obtain ⟨W2, H, hWH, hrisk⟩ := exists_gufmRisk_eq_gufmConvexRisk (le_rfl : 2 ≤ 2)
    (graphNormAdj graphC4) (by norm_num : (0 : ℝ) < 1 / 49) (by norm_num : (0 : ℝ) < 9 / 8) Z4
  have hmin : ∀ (W2' : Matrix (Fin 2) (Fin 2) ℝ) (H' : Matrix (Fin 2) (Fin 2 × Fin 2) ℝ),
      gufmRisk (graphNormAdj graphC4) (1 / 49) (9 / 8) W2 H ≤
        gufmRisk (graphNormAdj graphC4) (1 / 49) (9 / 8) W2' H' := fun W2' H' ↦ by
    rw [hrisk, hZ4_eq, hlamZ]
    exact ((graphC4_convex_min (α := 4 / 7) (by norm_num) (by norm_num)).1 (W2' * H')).trans
      (by rw [← hlamZ]; exact gufmConvexRisk_le_gufmRisk _ (by norm_num) (by norm_num) W2' H')
  have hcoll : IsCollapsed H := repaired_gufm_minimizer_isCollapsed (by norm_num) (by norm_num) _
    (by norm_num) _ (graphNormAdj_comm_blockAvgProj_of_regular_condC (by norm_num) graphC4
      graphC4_regular graphC4_condC) hmin
  have hZZp : Z4 * Z4p = 1 :=
    smul_castInt_submatrix_eq_one _ _ 2 Z4_4Fin Z4Pinv4Fin e2 idx4Equiv (by decide) (by norm_num)
  have hZpZ_sym : (Z4p * Z4)ᵀ = Z4p * Z4 := by
    have hsym : (Z4Pinv4Fin * Z4_4Fin)ᵀ = Z4Pinv4Fin * Z4_4Fin := by decide
    rw [smul_castInt_submatrix_mul, Matrix.transpose_smul, castIntMatrix_transpose,
      Matrix.transpose_submatrix, hsym]
  have hMP : Matrix.IsMoorePenroseInverse Z4 Z4p :=
    ⟨by rw [hZZp, Matrix.one_mul], by rw [Matrix.mul_assoc, hZZp, Matrix.mul_one],
      by rw [hZZp]; exact Matrix.isHermitian_one, Matrix.IsHermitian.ext fun u v ↦ by
        simpa only [star_trivial, Matrix.transpose_apply] using congrFun (congrFun hZpZ_sym u) v⟩
  have hZpinv : Z4.pinv = Z4p := Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr hMP
  have hfull : IsFullRankProduct Z4 := (isFullRankProduct_def Z4).mpr <| le_antisymm
    (Z4.rank_le_card_height.trans (by simp))
    ((Matrix.rank_one (R := ℝ) (n := Fin 2)).symm.trans_le (hZZp ▸ Matrix.rank_mul_le_left _ _))
  have hAt := graphNormAdj_transpose_of_regular graphC4 graphC4_regular
  have hB4 : (Z4 * graphNormAdj graphC4 - targetMatrix 2 2) * (graphNormAdj graphC4)ᵀ =
      (-3 / 7 : ℝ) • castIntMatrix (Z4_4Fin.submatrix e2 idx4Equiv) := by
    rw [hAt, hZ4_eq, Matrix.smul_mul, graphC4_J_mul_normAdj,
      show (4 / 7 : ℝ) • targetMatrix 2 2 - targetMatrix 2 2 = (-3 / 7 : ℝ) • targetMatrix 2 2 by
        ext i j; simp; ring,
      Matrix.smul_mul, graphC4_target_mul_normAdj, J4_swap_eq]
  have hZpB : Z4p * ((Z4 * graphNormAdj graphC4 - targetMatrix 2 2) * (graphNormAdj graphC4)ᵀ) =
      (-3 / 8 : ℝ) • castIntMatrix ((Z4Pinv4Fin * Z4_4Fin).submatrix idx4Equiv idx4Equiv) := by
    rw [hB4, smul_castInt_submatrix_mul]; congr 1; norm_num
  have hZpY : Z4p * targetMatrix 2 2 =
      (7 / 8 : ℝ) • castIntMatrix ((Z4Pinv4Fin * Y4_4Fin).submatrix idx4Equiv idx4Equiv) := by
    rw [Y4_eq, ← one_smul ℝ (castIntMatrix (Y4_4Fin.submatrix e2 idx4Equiv)),
      smul_castInt_submatrix_mul, mul_one]
  have hQME : graphNormAdj graphC4 * graphNormAdj graphC4 -
      Z4p * targetMatrix 2 2 * graphNormAdj graphC4 -
      Z4p * ((Z4 * graphNormAdj graphC4 - targetMatrix 2 2) * (graphNormAdj graphC4)ᵀ) = 0 := by
    have hqint : (4 : ℤ) • (A4Fin * A4Fin) - (7 : ℤ) • (Z4Pinv4Fin * Y4_4Fin * A4Fin) +
        (6 : ℤ) • (Z4Pinv4Fin * Z4_4Fin) = 0 := by decide
    rw [hZpB, hZpY, graphC4_normAdj_eq, smul_castInt_submatrix_mul, smul_castInt_submatrix_mul]
    ext u v
    have hzr := congrArg (Int.cast (R := ℝ))
      (congrFun (congrFun hqint (idx4Equiv u)) (idx4Equiv v))
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply, Matrix.smul_apply,
      smul_eq_mul, castIntMatrix_apply, Matrix.submatrix_apply] at hzr ⊢
    push_cast at hzr; linear_combination (16 : ℝ)⁻¹ * hzr
  have hF4 : Matrix.fromBlocks (0 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) 1
      (Z4.pinv * ((Z4 * graphNormAdj graphC4 - targetMatrix 2 2) * (graphNormAdj graphC4)ᵀ))
      (Z4.pinv * targetMatrix 2 2) =
      (8 : ℝ)⁻¹ • castIntMatrix (F4_8Fin.submatrix idx4SumEquiv idx4SumEquiv) := by
    have hb11 : ∀ i j : Fin 4, F4_8Fin (Fin.castAdd 4 i) (Fin.castAdd 4 j) = 0 := by decide
    have hb12 : ∀ i j : Fin 4,
        F4_8Fin (Fin.castAdd 4 i) (Fin.natAdd 4 j) = if i = j then 8 else 0 := by decide
    have hb21 : ∀ i j : Fin 4, F4_8Fin (Fin.natAdd 4 i) (Fin.castAdd 4 j) =
        (-3 : ℤ) * (Z4Pinv4Fin * Z4_4Fin) i j := by decide
    have hb22 : ∀ i j : Fin 4, F4_8Fin (Fin.natAdd 4 i) (Fin.natAdd 4 j) =
        (7 : ℤ) * (Z4Pinv4Fin * Y4_4Fin) i j := by decide
    rw [hZpinv, hZpB, hZpY]; ext (u | u) (v | v) <;>
      simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.one_apply, Matrix.smul_apply,
        smul_eq_mul, castIntMatrix_apply, Matrix.submatrix_apply, idx4SumEquiv, Equiv.coe_fn_mk,
        hb11, hb12, hb21, hb22, idx4Equiv.apply_eq_iff_eq] <;>
      (try split_ifs) <;> push_cast <;> ring
  have hlt_iff : ∀ a b, (match b, a with
      | .inl _, .inr _ => True
      | .inl v, .inl u => v.1 < u.1 ∨ (v.1 = u.1 ∧ v.2 < u.2)
      | .inr v, .inr u => v.1 < u.1 ∨ (v.1 = u.1 ∧ v.2 < u.2)
      | .inr _, .inl _ => False) → idx4SumEquiv b < idx4SumEquiv a := fun a b h ↦ by
    rcases a with ⟨⟨c₁, _⟩, ⟨i₁, _⟩⟩ | ⟨⟨c₁, _⟩, ⟨i₁, _⟩⟩ <;>
      rcases b with ⟨⟨c₂, _⟩, ⟨i₂, _⟩⟩ | ⟨⟨c₂, _⟩, ⟨i₂, _⟩⟩ <;>
      simp only [Fin.lt_def, Fin.ext_iff, idx4SumEquiv, idx4Equiv, Equiv.coe_fn_mk,
        Fin.val_castAdd, Fin.val_natAdd] at h ⊢ <;> omega
  obtain ⟨hK1, hK2, hK3, hK11, hK21⟩ := schur_orthog_and_upper K_rat10Fin (10 : ℝ)⁻¹ 100
    (by norm_num) (by decide) (by decide)
  obtain ⟨hHK1, hHK2, hHK3, hHK11, hHK21⟩ := schur_orthog_and_upper B_HKFin (Real.sqrt 8)⁻¹ 8
    (by rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num) (by decide) (by decide)
  have hHK_eq : graphNormAdj graphC4 * ((Real.sqrt 8)⁻¹ •
      castIntMatrix (B_HKFin.submatrix idx4SumEquiv idx4SumEquiv)).toBlocks₁₁ =
      ((Real.sqrt 8)⁻¹ •
        castIntMatrix (B_HKFin.submatrix idx4SumEquiv idx4SumEquiv)).toBlocks₂₁ := by
    have hZ : A4Fin * blk11 B_HKFin = (2 : ℤ) • blk21 B_HKFin := by decide
    rw [hHK11, hHK21, graphC4_normAdj_eq, smul_castInt_submatrix_mul, hZ,
      show ((2 : ℤ) • blk21 B_HKFin).submatrix idx4Equiv idx4Equiv =
        (2 : ℤ) • (blk21 B_HKFin).submatrix idx4Equiv idx4Equiv from rfl,
      ← castIntMatrix_smul, smul_smul]; congr 1; ring
  refine ⟨graphC4, instDecidableRelGraphC4Adj, W2, H, Z4p,
    (10 : ℝ)⁻¹ • castIntMatrix (K_rat10Fin.submatrix idx4SumEquiv idx4SumEquiv),
    (Real.sqrt 8)⁻¹ • castIntMatrix (B_HKFin.submatrix idx4SumEquiv idx4SumEquiv),
    graphC4_connected, graphC4_regular, graphC4_condC, hAt, hcoll, by rw [hWH]; exact hfull,
    hmin, by rw [hWH]; exact hMP, by rw [hWH, hZpinv], by rw [hWH, hZpinv]; exact hQME,
    ⟨hK1, hK2, fun a b hab ↦ by rw [hWH, hF4]; exact (hK3 a b (hlt_iff a b hab)).1,
      fun a b hab ↦ by rw [Matrix.mul_one]; exact (hK3 a b (hlt_iff a b hab)).2,
      by rw [hK11, hK21]; exact blocks_mul_ne_of_int true (by norm_num) (i := 2) (j := 2)
          (by decide),
      by rw [hK11, hK21]; exact blocks_mul_ne_of_int false (by norm_num) (i := 0) (j := 2)
          (by decide)⟩,
    ⟨hHK1, hHK2, fun a b hab ↦ by rw [hWH, hF4]; exact (hHK3 a b (hlt_iff a b hab)).1,
      fun a b hab ↦ by rw [Matrix.mul_one]; exact (hHK3 a b (hlt_iff a b hab)).2, hHK_eq,
      by rw [hHK11, hHK21]; exact blocks_mul_ne_of_int true (by positivity) (i := 0) (j := 0)
          (by decide)⟩⟩

/-- **Disproof of `lemma:gen_schur_A_hat`** (`camera_ready.tex:1211-1227`): under all standing gUFM
and QME hypotheses, a real orthogonal generalized Schur decomposition `Qᵀ F K = T`, `Qᵀ E K`
need not satisfy `K₁₁ Â = K₂₁` (witnessed by rational `K_rat` on `C₄`). -/
theorem thm_lemma_gen_schur_A_hat_disproof :
    ¬ (∀ {C n d r : ℕ} (_hC : 2 ≤ C) (_hn : 2 ≤ n) (_hd : C ≤ d) (_hr : 0 < r)
        (G : SimpleGraph (Fin C × Fin n)) [DecidableRel G.Adj]
        (_hconn : G.Connected) (_hreg : ∀ v, G.degree v = r)
        (_hcond : SatisfiesCondC G) (_hsym : (graphNormAdj G)ᵀ = graphNormAdj G)
        {lamH lamW2 : ℝ} (_hlamH : 0 < lamH) (_hlamW2 : 0 < lamW2)
        (W2 : Matrix (Fin C) (Fin d) ℝ) (H : Matrix (Fin d) (Fin C × Fin n) ℝ),
        IsCollapsed H → IsFullRankProduct (W2 * H) →
        (∀ (W2' : Matrix (Fin C) (Fin d) ℝ) (H' : Matrix (Fin d) (Fin C × Fin n) ℝ),
          gufmRisk (graphNormAdj G) lamH lamW2 W2 H ≤
            gufmRisk (graphNormAdj G) lamH lamW2 W2' H') →
        let Ahat := graphNormAdj G
        let Z := W2 * H
        let B := (Z * Ahat - targetMatrix C n) * Ahatᵀ
        let F := Matrix.fromBlocks (0 : Matrix (Fin C × Fin n) (Fin C × Fin n) ℝ) 1
          (Z.pinv * B) (Z.pinv * targetMatrix C n)
        let E : Matrix ((Fin C × Fin n) ⊕ (Fin C × Fin n))
          ((Fin C × Fin n) ⊕ (Fin C × Fin n)) ℝ := 1
        let upperTri := fun T : Matrix ((Fin C × Fin n) ⊕ (Fin C × Fin n))
            ((Fin C × Fin n) ⊕ (Fin C × Fin n)) ℝ ↦
          ∀ a b, (match b, a with
            | .inl _, .inr _ => True
            | .inl v, .inl u => v.1 < u.1 ∨ (v.1 = u.1 ∧ v.2 < u.2)
            | .inr v, .inr u => v.1 < u.1 ∨ (v.1 = u.1 ∧ v.2 < u.2)
            | .inr _, .inl _ => False) → T a b = 0
        Ahat * Ahat - Z.pinv * targetMatrix C n * Ahat - Z.pinv * B = 0 →
        ∀ (Q K : Matrix ((Fin C × Fin n) ⊕ (Fin C × Fin n))
          ((Fin C × Fin n) ⊕ (Fin C × Fin n)) ℝ),
          Qᵀ * Q = 1 → Q * Qᵀ = 1 → Kᵀ * K = 1 → K * Kᵀ = 1 →
          upperTri (Qᵀ * F * K) → upperTri (Qᵀ * E * K) →
          K.toBlocks₁₁ * Ahat = K.toBlocks₂₁) := by
  intro h
  obtain ⟨G, dG, W2, H, _, K, _, hco, hrg, hcd, hsy, hcl, hfl, hmn, _, _, hq,
    ⟨hK1, hK2, hK3, hK4, hK5, _⟩, _⟩ := lemma_gen_schur_C4_witness
  exact hK5 (@h 2 2 2 2 le_rfl le_rfl le_rfl (by norm_num) G dG hco hrg hcd hsy
    (1 / 49) (9 / 8) (by norm_num) (by norm_num) W2 H hcl hfl hmn hq K K hK1 hK2 hK1 hK2
    (fun a b hab ↦ hK3 a b (by rcases a with a | a <;> rcases b with b | b <;> exact hab))
    (fun a b hab ↦ hK4 a b (by rcases a with a | a <;> rcases b with b | b <;> exact hab)))

/-- **Disproof of the ordered Higham–Kim strengthening of `lemma:gen_schur_A_hat`**: even with
`Q = K` and `Â K₁₁ = K₂₁`, `K₁₁ Â = K₂₁` fails (witnessed by `K_HK` on `C₄`). -/
theorem thm_lemma_gen_schur_A_hat_higham_kim_disproof :
    ¬ (∀ {C n d r : ℕ} (_hC : 2 ≤ C) (_hn : 2 ≤ n) (_hd : C ≤ d) (_hr : 0 < r)
        (G : SimpleGraph (Fin C × Fin n)) [DecidableRel G.Adj]
        (_hconn : G.Connected) (_hreg : ∀ v, G.degree v = r)
        (_hcond : SatisfiesCondC G) (_hsym : (graphNormAdj G)ᵀ = graphNormAdj G)
        {lamH lamW2 : ℝ} (_hlamH : 0 < lamH) (_hlamW2 : 0 < lamW2)
        (W2 : Matrix (Fin C) (Fin d) ℝ) (H : Matrix (Fin d) (Fin C × Fin n) ℝ),
        IsCollapsed H → IsFullRankProduct (W2 * H) →
        (∀ (W2' : Matrix (Fin C) (Fin d) ℝ) (H' : Matrix (Fin d) (Fin C × Fin n) ℝ),
          gufmRisk (graphNormAdj G) lamH lamW2 W2 H ≤
            gufmRisk (graphNormAdj G) lamH lamW2 W2' H') →
        let Ahat := graphNormAdj G
        let Z := W2 * H
        let B := (Z * Ahat - targetMatrix C n) * Ahatᵀ
        let F := Matrix.fromBlocks (0 : Matrix (Fin C × Fin n) (Fin C × Fin n) ℝ) 1
          (Z.pinv * B) (Z.pinv * targetMatrix C n)
        let E : Matrix ((Fin C × Fin n) ⊕ (Fin C × Fin n))
          ((Fin C × Fin n) ⊕ (Fin C × Fin n)) ℝ := 1
        let upperTri := fun T : Matrix ((Fin C × Fin n) ⊕ (Fin C × Fin n))
            ((Fin C × Fin n) ⊕ (Fin C × Fin n)) ℝ ↦
          ∀ a b, (match b, a with
            | .inl _, .inr _ => True
            | .inl v, .inl u => v.1 < u.1 ∨ (v.1 = u.1 ∧ v.2 < u.2)
            | .inr v, .inr u => v.1 < u.1 ∨ (v.1 = u.1 ∧ v.2 < u.2)
            | .inr _, .inl _ => False) → T a b = 0
        Ahat * Ahat - Z.pinv * targetMatrix C n * Ahat - Z.pinv * B = 0 →
        ∀ (Q K : Matrix ((Fin C × Fin n) ⊕ (Fin C × Fin n))
          ((Fin C × Fin n) ⊕ (Fin C × Fin n)) ℝ),
          Q = K → Qᵀ * Q = 1 → Q * Qᵀ = 1 → Kᵀ * K = 1 → K * Kᵀ = 1 →
          upperTri (Qᵀ * F * K) → upperTri (Qᵀ * E * K) →
          Ahat * K.toBlocks₁₁ = K.toBlocks₂₁ → K.toBlocks₁₁ * Ahat = K.toBlocks₂₁) := by
  intro h
  obtain ⟨G, dG, W2, H, _, _, K, hco, hrg, hcd, hsy, hcl, hfl, hmn, _, _, hq,
    _, ⟨hK1, hK2, hK3, hK4, hK5, hK6⟩⟩ := lemma_gen_schur_C4_witness
  exact hK6 (@h 2 2 2 2 le_rfl le_rfl le_rfl (by norm_num) G dG hco hrg hcd hsy
    (1 / 49) (9 / 8) (by norm_num) (by norm_num) W2 H hcl hfl hmn hq K K rfl hK1 hK2 hK1 hK2
    (fun a b hab ↦ hK3 a b (by rcases a with a | a <;> rcases b with b | b <;> exact hab))
    (fun a b hab ↦ hK4 a b (by rcases a with a | a <;> rcases b with b | b <;> exact hab)) hK5)

/-- **Joint non-vacuity witness** for the standing gUFM and QME hypotheses on `C₄`
(`C = n = d = 2`). -/
theorem gufm_standing_hypotheses_nonempty :
    ∃ (C n d r : ℕ) (G : SimpleGraph (Fin C × Fin n)) (_ : DecidableRel G.Adj)
      (lamH lamW2 : ℝ) (W2 : Matrix (Fin C) (Fin d) ℝ) (H : Matrix (Fin d) (Fin C × Fin n) ℝ),
      2 ≤ C ∧ 2 ≤ n ∧ C ≤ d ∧ 0 < r ∧ G.Connected ∧ (∀ v, G.degree v = r) ∧
        SatisfiesCondC G ∧ (graphNormAdj G)ᵀ = graphNormAdj G ∧ 0 < lamH ∧ 0 < lamW2 ∧
        IsCollapsed H ∧ IsFullRankProduct (W2 * H) ∧
        (∀ (W2' : Matrix (Fin C) (Fin d) ℝ) (H' : Matrix (Fin d) (Fin C × Fin n) ℝ),
          gufmRisk (graphNormAdj G) lamH lamW2 W2 H ≤
            gufmRisk (graphNormAdj G) lamH lamW2 W2' H') ∧
        graphNormAdj G * graphNormAdj G -
            (W2 * H).pinv * targetMatrix C n * graphNormAdj G -
            (W2 * H).pinv * ((W2 * H * graphNormAdj G - targetMatrix C n) *
              (graphNormAdj G)ᵀ) = 0 := by
  obtain ⟨G, dG, W2, H, _, _, _, hco, hrg, hcd, hsy, hcl, hfl, hmn, _, _, hq, _⟩ :=
    lemma_gen_schur_C4_witness
  exact ⟨2, 2, 2, 2, G, dG, 1 / 49, 9 / 8, W2, H, le_rfl, le_rfl, le_rfl, by norm_num,
    hco, hrg, hcd, hsy, by norm_num, by norm_num, hcl, hfl, hmn, hq⟩

end Papers.arxiv_2307_01951
