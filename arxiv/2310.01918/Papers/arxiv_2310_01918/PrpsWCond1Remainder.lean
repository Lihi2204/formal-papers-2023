module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiming Jiang, Johann A. Gagnon-Bartsch,
   Terence P. Speed, "Building A Theoretical Foundation for Combining Negative Controls and
   Replicates", arXiv:2310.01918 (v2), https://arxiv.org/abs/2310.01918. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2310_01918.PrpsWCond1Tail
public import Papers.arxiv_2310_01918.Theorem5

import all Papers.arxiv_2310_01918.Model
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# PRPS Counterexample Hypotheses, Tail Bounds, and Remainder Order `o_P((q + 2)^33)`

Constructs a Rademacher stochastic PRPS model (`k₀ = 2`) satisfying every stated assumption of
`aism.tex` Section 4 (`Theorem 5`) and the repaired rate/PD conditions (`hms_r`, `hm0_rate`,
`hW_orth`, `hWr_cond1`, `hW_cond2`, `hξrc_pd`, `hadd_cond`), while `λ_M(W) / λ_{m,r} → ∞`.
Shows that `theorem5_prps_theorem2`, `theorem5_prps_theorem2_inf`, `theorem5_prps_corollary1`,
and `theorem5_prps_corollary1_ruvDimHat` all fail because non-replicated entries of `W` inflate
cross-projection noise so `frobNormSq (est 2) < frobNormSq (est 1)` with bounded positive
probability (`≥ (1/8) * (1 / 96)^16` eventually).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal Matrix MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace

namespace Papers.arxiv_2310_01918

section ModelAndProbAPI

private lemma onesCol_eq (m : ℕ) : onesCol m = Matrix.of fun _ _ ↦ (1 : ℝ) := rfl

private lemma repProj_eq {m s : ℕ} (M : Matrix (Fin m) (Fin s) ℝ) :
    repProj M = M * (Mᵀ * M)⁻¹ * Mᵀ := rfl

private lemma repPerp_eq {m s : ℕ} (M : Matrix (Fin m) (Fin s) ℝ) :
    repPerp M = 1 - repProj M := rfl

private lemma negCtrl_eq {m n nc : ℕ} (hnc : nc ≤ n) (Y : Matrix (Fin m) (Fin n) ℝ) :
    negControlSubmatrix hnc Y =
      Matrix.of fun i j ↦ Y i ⟨j.1, lt_of_lt_of_le j.2 hnc⟩ := rfl

private lemma prpsStack_add' {m_pa m_rr s_nr n : ℕ}
    (A_a : Matrix (Fin m_pa) (Fin (m_rr + s_nr)) ℝ)
    (Z₁ Z₂ : Matrix (Fin (m_rr + s_nr)) (Fin n) ℝ) :
    prpsStack A_a (Z₁ + Z₂) = prpsStack A_a Z₁ + prpsStack A_a Z₂ := by
  have h1 : stackRows (A_a * Z₁ + A_a * Z₂) (Z₁ + Z₂) =
      stackRows (A_a * Z₁) Z₁ + stackRows (A_a * Z₂) Z₂ := by
    ext i j; obtain ⟨r | r, rfl⟩ := finSumFinEquiv.surjective i <;> simp [stackRows_def]
  rw [prpsStack_def, prpsStack_def, prpsStack_def, Matrix.mul_add, h1]; ext i j; simp

private lemma prpsStack_mul' {m_pa m_rr s_nr q n : ℕ}
    (A_a : Matrix (Fin m_pa) (Fin (m_rr + s_nr)) ℝ)
    (Z₀ : Matrix (Fin (m_rr + s_nr)) (Fin q) ℝ) (B : Matrix (Fin q) (Fin n) ℝ) :
    prpsStack A_a (Z₀ * B) = prpsStack A_a Z₀ * B := by
  have hsm : stackRows (A_a * Z₀ * B) (Z₀ * B) = stackRows (A_a * Z₀) Z₀ * B := by
    ext i j; obtain ⟨r | r, rfl⟩ := finSumFinEquiv.surjective i <;>
      simp [stackRows_def, Matrix.mul_apply]
  rw [prpsStack_def, prpsStack_def, ← Matrix.mul_assoc, hsm]
  ext i j; simp [Matrix.mul_apply]

private lemma firstRows_add' {m₁ m₂ n : ℕ} (A B : Matrix (Fin (m₁ + m₂)) (Fin n) ℝ) :
    firstRows (A + B) = firstRows A + firstRows B := by ext i j; simp [firstRows_def]

private lemma firstRows_mul' {m₁ m₂ q n : ℕ} (A : Matrix (Fin (m₁ + m₂)) (Fin q) ℝ)
    (B : Matrix (Fin q) (Fin n) ℝ) : firstRows (A * B) = firstRows A * B := by
  ext i j; simp [firstRows_def, Matrix.mul_apply]

private lemma firstRows_negCtrl_eq {m₁ m₂ n nc : ℕ} (hnc : nc ≤ n)
    (Z : Matrix (Fin (m₁ + m₂)) (Fin n) ℝ) :
    firstRows (negControlSubmatrix hnc Z) = negControlSubmatrix hnc (firstRows Z) := by
  ext i j; simp [firstRows_def, negCtrl_eq]

private lemma extendZero_cast_lt' {m_r s_nr k : ℕ} (hk_r : k ≤ m_r) (d_r : Fin m_r → ℝ)
    (j : Fin k) :
    extendZero (s_nr := s_nr) d_r ⟨j.1, lt_of_lt_of_le j.2 (hk_r.trans
      (Nat.le_add_right m_r s_nr))⟩ = d_r ⟨j.1, lt_of_lt_of_le j.2 hk_r⟩ := by
  have hcast : (⟨j.1, lt_of_lt_of_le j.2 (hk_r.trans (Nat.le_add_right m_r s_nr))⟩ :
      Fin (m_r + s_nr)) = finSumFinEquiv (Sum.inl ⟨j.1, lt_of_lt_of_le j.2 hk_r⟩) :=
    Fin.ext (by simp)
  rw [extendZero_def, Function.comp_apply, hcast, Equiv.symm_apply_apply, Sum.elim_inl]

private lemma stackRows_zero_transpose_mul' {m₁ m₂ k q : ℕ} (A : Matrix (Fin m₁) (Fin k) ℝ)
    (Z : Matrix (Fin (m₁ + m₂)) (Fin q) ℝ) :
    (stackRows A (0 : Matrix (Fin m₂) (Fin k) ℝ))ᵀ * Z = Aᵀ * firstRows Z := by
  ext i j; simp [Matrix.mul_apply, stackRows_def, firstRows_def, Fin.sum_univ_add,
    ← finSumFinEquiv_apply_left, ← finSumFinEquiv_apply_right]

private lemma isRuvEigendecomp_diag_nn {m : ℕ} {S U : Matrix (Fin m) (Fin m) ℝ} {d : Fin m → ℝ}
    (hS : S.PosSemidef) (hU : IsRuvEigendecomp S U d) : ∀ i : Fin m, 0 ≤ d i :=
  fun i ↦ (hU.diag_eq_eigenvalues₀ hS.isHermitian i).symm ▸ hS.eigenvalues₀_nonneg ⟨i.1, by simp⟩

private lemma l2_opNorm_safeFirstCols_le_one' {m k : ℕ} {S U : Matrix (Fin m) (Fin m) ℝ}
    {d : Fin m → ℝ} (hU : IsRuvEigendecomp S U d) : ‖safeFirstCols U k‖ ≤ 1 := by
  by_cases hk : k ≤ m
  · rw [safeFirstCols_eq_of_le hk, ← Matrix.spectralNorm_eq_l2OpNorm]
    exact (hU.isOrthonormalCols_firstCols hk).spectralNorm_le_one
  · rw [safeFirstCols_def, dite_eq_right_iff.mpr (fun h ↦ absurd h hk), norm_zero]
    exact zero_le_one

private lemma frobNormSq_mul_le_card_inner' {m k n : ℕ} (A : Matrix (Fin m) (Fin k) ℝ)
    (C : Matrix (Fin k) (Fin n) ℝ) : frobNormSq (A * C) ≤ (k : ℝ) * (‖A‖ * ‖C‖) ^ 2 := by
  have hC := frobNormSq_le_card_rows_mul_sq_l2_opNorm C; rw [Fintype.card_fin] at hC
  exact (frobNormSq_mul_le_sq_l2_opNorm_mul A C).trans
    ((mul_le_mul_of_nonneg_left hC (sq_nonneg _)).trans_eq (by ring))

private lemma isUnit_one_add_and_inv_le' {k : ℕ} {X : Matrix (Fin k) (Fin k) ℝ}
    (hX : ‖X‖ ≤ 1 / 2) : IsUnit (1 + X).det ∧ ‖(1 + X)⁻¹‖ ≤ 2 ∧ ‖(1 + X)⁻¹ - 1‖ ≤ 2 * ‖X‖ := by
  have hdet : IsUnit (1 + X).det := by
    refine isUnit_iff_ne_zero.mpr (mt Matrix.exists_mulVec_eq_zero_iff.mpr ?_)
    rintro ⟨v, hv_ne, hv⟩
    have hXv : X *ᵥ v = -v := eq_neg_of_add_eq_zero_right (by simpa [Matrix.add_mulVec] using hv)
    let u : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 v
    have hlin : X.toEuclideanLin u = -u := by
      ext i; change (X *ᵥ v) i = -v i; rw [hXv, Pi.neg_apply]
    have hle : ‖u‖ ≤ ‖X‖ * ‖u‖ := by
      simpa [hlin, norm_neg, Matrix.spectralNorm_eq_l2OpNorm] using
        Matrix.norm_toEuclideanLin_le_spectralNorm X u
    exact hv_ne (funext fun i ↦ congrArg (fun z : EuclideanSpace ℝ (Fin k) ↦ z.ofLp i)
      (norm_eq_zero.mp (by nlinarith [norm_nonneg u])))
  have hinv_eq : (1 + X)⁻¹ = 1 - (1 + X)⁻¹ * X :=
    eq_sub_of_add_eq (by simpa [Matrix.mul_add] using Matrix.nonsing_inv_mul (1 + X) hdet)
  have htri : ‖(1 + X)⁻¹‖ ≤ 1 + ‖(1 + X)⁻¹‖ * ‖X‖ := by
    conv_lhs => rw [hinv_eq]
    exact (norm_sub_le _ _).trans (add_le_add Matrix.l2_opNorm_one_le (l2_opNorm_mul_le _ _))
  have hinv_le : ‖(1 + X)⁻¹‖ ≤ 2 := by nlinarith [norm_nonneg (1 + X)⁻¹]
  refine ⟨hdet, hinv_le, ?_⟩
  rw [show (1 + X)⁻¹ - 1 = -((1 + X)⁻¹ * X) by conv_lhs => rw [hinv_eq, sub_sub_cancel_left],
    norm_neg]
  exact (l2_opNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hinv_le (norm_nonneg X))

section ProbOps
variable {ι : Type*} {Ω : ι → Type*} [∀ q, MeasurableSpace (Ω q)] {μ : ∀ q, Measure (Ω q)}
  [∀ q, IsFiniteMeasure (μ q)] {l : Filter ι} {a b c : ι → ℕ}

private lemma isBigO_nn' {X Y : ∀ q, Ω q → ℝ} {r : ι → ℝ} (hX : IsBigOInProb μ l X r)
    (hYn : ∀ᶠ q in l, ∀ ω, 0 ≤ Y q ω) (hYX : ∀ᶠ q in l, ∀ ω, Y q ω ≤ X q ω) :
    IsBigOInProb μ l Y r :=
  hX.mono_le (C := 1) ((hYn.and hYX).mono fun _ ⟨h1, h2⟩ ω ↦ by
    rw [one_mul, abs_of_nonneg (h1 ω), abs_of_nonneg ((h1 ω).trans (h2 ω))]; exact h2 ω)

private lemma isLittleO_nn' {X Y : ∀ q, Ω q → ℝ} {r : ι → ℝ} (hX : IsLittleOInProb μ l X r)
    (hYn : ∀ᶠ q in l, ∀ ω, 0 ≤ Y q ω) (hYX : ∀ᶠ q in l, ∀ ω, Y q ω ≤ X q ω) :
    IsLittleOInProb μ l Y r :=
  hX.mono_le (C := 1) ((hYn.and hYX).mono fun _ ⟨h1, h2⟩ ω ↦ by
    rw [one_mul, abs_of_nonneg (h1 ω), abs_of_nonneg ((h1 ω).trans (h2 ω))]; exact h2 ω)

private lemma isBigO_of_wp_le' {C : ℝ} {X : ∀ q, Ω q → ℝ} {r : ι → ℝ}
    (h : WithProbTendstoOne μ l fun q ω ↦ |X q ω| ≤ C * |r q|) : IsBigOInProb μ l X r := by
  rw [isBigOInProb_def]; intro _ hε; refine ⟨max C 0 + 1, by positivity, ?_⟩
  filter_upwards [((withProbTendstoOne_def μ l _).mp h).eventually (gt_mem_nhds hε)] with q hq
  exact le_trans (measureReal_mono fun ω hω ↦ not_le_of_gt (lt_of_le_of_lt
    (mul_le_mul_of_nonneg_right ((le_max_left C 0).trans (by linarith)) (abs_nonneg _)) hω)) hq.le

private lemma isLittleO_of_le_wp' {X Y : ∀ q, Ω q → ℝ} {r : ι → ℝ}
    (hXY : WithProbTendstoOne μ l fun q ω ↦ |Y q ω| ≤ |X q ω|)
    (hX : IsLittleOInProb μ l X r) : IsLittleOInProb μ l Y r := by
  rw [isLittleOInProb_def] at hX ⊢; rw [withProbTendstoOne_def] at hXY; intro δ hδ
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg)
    (Eventually.of_forall fun q ↦ (measureReal_mono (μ := μ q) (fun ω hω ↦
      (em (|Y q ω| ≤ |X q ω|)).elim (fun hle ↦ Or.inl (lt_of_lt_of_le hω hle)) Or.inr)
      (measure_ne_top _ _)).trans (measureReal_union_le _ _))
    (by simpa only [zero_add] using (hX δ hδ).add hXY)

private lemma isBigO_norm_mul' {A : ∀ q, Ω q → Matrix (Fin (a q)) (Fin (b q)) ℝ}
    {B : ∀ q, Ω q → Matrix (Fin (b q)) (Fin (c q)) ℝ} {r s : ι → ℝ}
    (hA : IsBigOInProb μ l (fun q ω ↦ ‖A q ω‖) r) (hB : IsBigOInProb μ l (fun q ω ↦ ‖B q ω‖) s) :
    IsBigOInProb μ l (fun q ω ↦ ‖A q ω * B q ω‖) (fun q ↦ r q * s q) :=
  isBigO_nn' (hA.mul hB) (Eventually.of_forall fun _ _ ↦ norm_nonneg _)
    (Eventually.of_forall fun _ _ ↦ l2_opNorm_mul_le _ _)

private lemma isBigO_norm_add' {A B : ∀ q, Ω q → Matrix (Fin (a q)) (Fin (b q)) ℝ} {r : ι → ℝ}
    (hA : IsBigOInProb μ l (fun q ω ↦ ‖A q ω‖) r)
    (hB : IsBigOInProb μ l (fun q ω ↦ ‖B q ω‖) r) :
    IsBigOInProb μ l (fun q ω ↦ ‖A q ω + B q ω‖) r :=
  isBigO_nn' (hA.add hB) (Eventually.of_forall fun _ _ ↦ norm_nonneg _)
    (Eventually.of_forall fun _ _ ↦ norm_add_le _ _)

private lemma isBigO_sqrt_of_sq' {X : ∀ q, Ω q → ℝ} {r : ι → ℝ}
    (hXn : ∀ᶠ q in l, ∀ ω, 0 ≤ X q ω) (hrn : ∀ᶠ q in l, 0 ≤ r q)
    (hX : IsBigOInProb μ l X (fun q ↦ r q ^ 2)) :
    IsBigOInProb μ l (fun q ω ↦ Real.sqrt (X q ω)) r := by
  rw [isBigOInProb_def] at hX ⊢; intro ε hε
  obtain ⟨M, hM, htail⟩ := hX ε hε
  refine ⟨Real.sqrt M, Real.sqrt_pos.mpr hM, ?_⟩
  filter_upwards [htail, hXn, hrn] with q hq hqX hqr
  refine (measureReal_mono fun ω hω ↦ ?_).trans hq
  have h1 : Real.sqrt M * r q < Real.sqrt (X q ω) := by
    simpa [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg hqr] using hω
  have h2 := pow_lt_pow_left₀ h1 (mul_nonneg (Real.sqrt_nonneg _) hqr) (by norm_num : 2 ≠ 0)
  rw [mul_pow, Real.sq_sqrt hM.le, Real.sq_sqrt (hqX ω)] at h2
  simpa [abs_of_nonneg (hqX ω), abs_of_nonneg (sq_nonneg (r q))] using h2

end ProbOps

end ModelAndProbAPI

/-! ### 1. Verification of All Theorem 5 Hypotheses Except Full-`W` `hW_cond1` -/

section StatedHypotheses

/-- Every Theorem 5 hypothesis (including `hWr_cond1`, `hW_cond2`, `hm0_rate`, `hW_orth`,
`hξrc_pd`, and `hadd_cond`) holds for the `wCe*` model, while full-`W` `hW_cond1` fails. -/
theorem wCe_satisfies_stated_hypotheses :
    (0 < 2) ∧ (∀ q, wCeNc q ≤ wCeN q) ∧
    (∃ c_nc > 0, ∀ᶠ q in atTop, c_nc * (wCeN q : ℝ) ≤ (wCeNc q : ℝ)) ∧
    (∀ q, IsMappingMatrix (wCeMpr q)) ∧ (∀ q, IsMappingMatrix (wCeMrrMat q)) ∧
    (∀ᶠ q in atTop, IsAveragingMatrix 2 1 (wCeAa q)) ∧
    (∀ᶠ q in atTop,
      wCeAa q * (prpsM0 (wCeMrrMat q) (wCeSnr q) * onesCol (wCeSrr q + wCeSnr q)) =
        wCeMpr q * onesCol (wCeSpr q)) ∧
    Tendsto wCeN atTop atTop ∧
    Tendsto (fun q ↦ (wCeMpa q + wCeMrr q) - (wCeSpr q + wCeSrr q)) atTop atTop ∧
    Tendsto (fun q ↦ ((wCeMrr q + wCeSnr q : ℕ) : ℝ) /
      (lambdaMinWithin Nat.two_pos
        (isMappingMatrix_prpsMr (isMap_pairMap (wCeSpr q)) (isMap_pairMap (wCeSrr q)))
        (firstRows (wCeW q)) * (wCeN q : ℝ))) atTop (𝓝 0) ∧
    (∀ᶠ q in atTop, (onesCol ((wCeMpa q + wCeMrr q) + wCeSnr q))ᵀ * wCeW q = 0) ∧
    (∃ C_W > 0, ∀ᶠ q in atTop,
      lambdaMaxTotal Nat.two_pos (firstRows (wCeW q)) ≤
        C_W * lambdaMinWithin Nat.two_pos
          (isMappingMatrix_prpsMr (isMap_pairMap (wCeSpr q)) (isMap_pairMap (wCeSrr q)))
          (firstRows (wCeW q))) ∧
    Tendsto (fun q ↦ lambdaMinWithin Nat.two_pos
      (isMappingMatrix_prpsMr (isMap_pairMap (wCeSpr q)) (isMap_pairMap (wCeSrr q)))
      (firstRows (wCeW q))) atTop atTop ∧
    (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef ∧
    (∀ᶠ q in atTop, IsZeroMeanCovFourthMomentCols (wCeAlpha q) rademacherArrayMeasure 1 1) ∧
    (∀ᶠ q in atTop, IsIIDZeroMeanFourthMomentEntries rademacherArrayMeasure (wCeEps0 q)) ∧
    (∀ᶠ q in atTop, ∀ i j, IdentDistrib (fun ω ↦ wCeEps0 q ω i j) id
      rademacherArrayMeasure TauCeti.Probability.rademacherMeasure) ∧
    WithProbTendstoOne (fun _ ↦ rademacherArrayMeasure) atTop (fun q ω ↦
      let W_r := firstRows (wCeW q)
      let ε_rc := negControlSubmatrix (wCeNc_le_N q)
        (firstRows (prpsStack (wCeAa q) (wCeEps0 q ω)))
      let ξ_rc := W_r * negControlSubmatrix (wCeNc_le_N q) (wCeAlpha q ω) + ε_rc
      (ξ_rc * ξ_rcᵀ).PosDef) ∧
    IsBigOInProb (fun _ ↦ rademacherArrayMeasure) atTop (fun q ω ↦
      let W_r := firstRows (wCeW q)
      let ε_r := firstRows (prpsStack (wCeAa q) (wCeEps0 q ω))
      let ξ_rc := W_r * negControlSubmatrix (wCeNc_le_N q) (wCeAlpha q ω) +
        negControlSubmatrix (wCeNc_le_N q) ε_r
      let ξ_rd := W_r * nonControlSubmatrix (wCeNc_le_N q) (wCeAlpha q ω) +
        nonControlSubmatrix (wCeNc_le_N q) ε_r
      ‖(CFC.sqrt (ξ_rc * ξ_rcᵀ))⁻¹ * (ξ_rd * ξ_rdᵀ) * (CFC.sqrt (ξ_rc * ξ_rcᵀ))⁻¹‖)
      (fun _ ↦ 1) ∧
    ¬ (∃ C_W > 0, ∀ᶠ q in atTop,
      lambdaMaxTotal Nat.two_pos (wCeW q) ≤
        C_W * lambdaMinWithin Nat.two_pos
          (isMappingMatrix_prpsMr (isMap_pairMap (wCeSpr q)) (isMap_pairMap (wCeSrr q)))
          (firstRows (wCeW q))) := by
  have hα_eq : wCeAlpha = fun q ω ↦ rademacherMatrixSlice 0 2 (wCeN q) ω :=
    funext fun q ↦ funext (wCeAlpha_def q)
  have hε₀_eq : wCeEps0 = fun q ω ↦ rademacherMatrixSlice 1 (wCeMrr q + wCeSnr q) (wCeN q) ω :=
    funext fun q ↦ funext (wCeEps0_def q)
  have hAa_eq : wCeAa = fun q ↦ disjointPairAa (wCeMpa q) (wCeMrr q) (wCeSnr q) :=
    funext wCeAa_def
  have hnc_pos : ∃ c_nc > 0, ∀ᶠ q in atTop, c_nc * (wCeN q : ℝ) ≤ (wCeNc q : ℝ) :=
    ⟨1 / 2, by norm_num, Eventually.of_forall fun q ↦ by
      rw [wCeN_def, wCeNc_def, wCeNd_def]; push_cast; linarith⟩
  have hN_top : Tendsto wCeN atTop atTop :=
    tendsto_atTop_mono (fun q ↦ show q ≤ wCeN q by
      have h1 : q + 2 ≤ (q + 2) ^ 4 := le_self_pow₀ (by omega) (by omega)
      rw [wCeN_def, wCeNc_def, wCeNd_def]; omega) tendsto_id
  have hms_r : Tendsto (fun q ↦ (wCeMpa q + wCeMrr q) - (wCeSpr q + wCeSrr q)) atTop atTop :=
    tendsto_atTop_mono (fun q ↦ show q ≤ (wCeMpa q + wCeMrr q) - (wCeSpr q + wCeSrr q) by
      rw [wCeMpa_def, wCeMrr_def, wCeSpr_def, wCeSrr_def]; omega) tendsto_id
  have hinv_add : Tendsto (fun q : ℕ ↦ ((q : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
  have hm0_rate : Tendsto (fun q ↦ ((wCeMrr q + wCeSnr q : ℕ) : ℝ) /
      (lambdaMinWithin Nat.two_pos
        (isMappingMatrix_prpsMr (isMap_pairMap (wCeSpr q)) (isMap_pairMap (wCeSrr q)))
        (firstRows (wCeW q)) * (wCeN q : ℝ))) atTop (𝓝 0) := by
    have hle : ∀ q, ((wCeMrr q + wCeSnr q : ℕ) : ℝ) /
        (lambdaMinWithin Nat.two_pos
          (isMappingMatrix_prpsMr (isMap_pairMap (wCeSpr q)) (isMap_pairMap (wCeSrr q)))
          (firstRows (wCeW q)) * (wCeN q : ℝ)) ≤ (q + 2 : ℝ)⁻¹ := fun q ↦ by
      rw [(wCe_eigs q).1, wCeLam_def]
      have hq : (0 : ℝ) < q + 2 := by positivity
      have hq1 : (1 : ℝ) ≤ q + 2 := by linarith
      rw [wCeMrr_def, wCeSrr_def, wCeSnr_def, wCeN_def, wCeNc_def, wCeNd_def]; push_cast
      rw [div_le_iff₀ (by positivity)]
      calc 2 * (2 * (q + 2 : ℝ)) + 4 * (q + 2) = 8 * (q + 2) := by ring
        _ ≤ 32 * (q + 2 : ℝ) ^ 15 := by nlinarith [pow_le_pow_right₀ hq1 (show 1 ≤ 15 by omega)]
        _ = (q + 2 : ℝ)⁻¹ *
              ((q + 2 : ℝ) ^ 12 * (16 * (q + 2 : ℝ) ^ 4 + 16 * (q + 2 : ℝ) ^ 4)) := by
            field_simp [hq.ne']; ring
    exact squeeze_zero (fun q ↦ div_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (lambdaMinWithin_nonneg Nat.two_pos _ _) (Nat.cast_nonneg _))) hle hinv_add
  have hWr_cond1 : ∃ C_W > 0, ∀ᶠ q in atTop,
      lambdaMaxTotal Nat.two_pos (firstRows (wCeW q)) ≤
        C_W * lambdaMinWithin Nat.two_pos
          (isMappingMatrix_prpsMr (isMap_pairMap (wCeSpr q)) (isMap_pairMap (wCeSrr q)))
          (firstRows (wCeW q)) :=
    ⟨4, by norm_num, Eventually.of_forall fun q ↦ by rw [(wCe_eigs q).1, (wCe_eigs q).2.1]⟩
  have hW_cond2 : Tendsto (fun q ↦ lambdaMinWithin Nat.two_pos
      (isMappingMatrix_prpsMr (isMap_pairMap (wCeSpr q)) (isMap_pairMap (wCeSrr q)))
      (firstRows (wCeW q))) atTop atTop := by
    simp_rw [fun q ↦ (wCe_eigs q).1, wCeLam_def]
    exact tendsto_atTop_mono (fun q : ℕ ↦ show (q : ℝ) ≤ (q + 2 : ℝ) ^ 12 by
      have h1 : (q : ℝ) ≤ q + 2 := by linarith
      exact h1.trans (le_self_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) q]) (by omega)))
      tendsto_natCast_atTop_atTop
  have hmr_rate : Tendsto (fun q ↦ (wCeMpa q + wCeMrr q : ℝ) ^ 2 / (wCeNc q : ℝ)) atTop (𝓝 0) :=
    by
    refine squeeze_zero (fun q ↦ div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) (fun q ↦ ?_)
      (by simpa only [mul_zero] using hinv_add.const_mul (4 : ℝ))
    have hq : (0 : ℝ) < q + 2 := by positivity
    rw [wCeMpa_def, wCeSpr_def, wCeMrr_def, wCeSrr_def, wCeNc_def]; push_cast
    rw [div_le_iff₀ (by positivity)]
    calc (2 * (q + 2 : ℝ) + 2 * (2 * (q + 2))) ^ 2 = 36 * (q + 2 : ℝ) ^ 2 := by ring
      _ ≤ 64 * (q + 2 : ℝ) ^ 3 := by nlinarith
      _ = 4 * (q + 2 : ℝ)⁻¹ * (16 * (q + 2 : ℝ) ^ 4) := by field_simp [hq.ne']; ring
  have hmr_pos : ∀ᶠ q in atTop, 0 < wCeMpa q + wCeMrr q :=
    Eventually.of_forall fun q ↦ by
      rw [wCeMpa_def, wCeSpr_def, wCeMrr_def, wCeSrr_def]; omega
  have hnc_pos_nat : ∀ᶠ q in atTop, 0 < wCeNc q :=
    Eventually.of_forall fun q ↦ by rw [wCeNc_def]; positivity
  have hnc_top : Tendsto wCeNc atTop atTop :=
    tendsto_atTop_mono (fun q ↦ show q ≤ wCeNc q by
      have h1 : q + 2 ≤ (q + 2) ^ 4 := le_self_pow₀ (by omega) (by omega)
      rw [wCeNc_def]; omega) tendsto_id
  have hξrc_pd := (posDef_xi_rc_and_conj_bound_rademacher 0 1 2 Nat.two_pos (by omega)
    wCeMpa wCeMrr wCeSnr wCeN wCeNc wCeNc_le_N wCe_two_mpa_le_snr hmr_pos hnc_pos_nat hnc_top
    hmr_rate (fun q ↦ firstRows (wCeW q))).1
  have hadd_cond := hadd_cond_rademacher 0 1 2 Nat.two_pos (by omega)
    wCeMpa wCeMrr wCeSnr wCeN wCeNc wCeNc_le_N wCe_two_mpa_le_snr hmr_pos hnc_pos_nat hnc_top
    hmr_rate 2 (by norm_num) (Eventually.of_forall fun q ↦ by
      rw [wCeN_def, wCeNc_def, wCeNd_def]; push_cast; linarith) (fun q ↦ firstRows (wCeW q))
  have hnot_cond1 : ¬ (∃ C_W > 0, ∀ᶠ q in atTop,
      lambdaMaxTotal Nat.two_pos (wCeW q) ≤
        C_W * lambdaMinWithin Nat.two_pos
          (isMappingMatrix_prpsMr (isMap_pairMap (wCeSpr q)) (isMap_pairMap (wCeSrr q)))
          (firstRows (wCeW q))) := by
    rintro ⟨C_W, hCW, hle⟩
    obtain ⟨q, hq_le, hq_big⟩ := (hle.and (eventually_gt_atTop (Nat.ceil C_W))).exists
    rw [(wCe_eigs q).1, (wCe_eigs q).2.2, wCeLam_def, wCeH_def] at hq_le
    have hq1 : (1 : ℝ) ≤ q + 2 := by linarith [Nat.cast_nonneg (α := ℝ) q]
    have hC_lt : C_W < (q + 2 : ℝ) :=
      (Nat.le_ceil C_W).trans_lt (by exact_mod_cast (by omega : Nat.ceil C_W < q + 2))
    have hterm : C_W * (q + 2 : ℝ) ^ 12 < (q + 2 : ℝ) ^ 33 := by
      calc C_W * (q + 2 : ℝ) ^ 12 < (q + 2 : ℝ) * (q + 2 : ℝ) ^ 12 :=
            mul_lt_mul_of_pos_right hC_lt (by positivity)
        _ = (q + 2 : ℝ) ^ 13 := by ring
        _ ≤ (q + 2 : ℝ) ^ 33 := pow_le_pow_right₀ hq1 (by omega)
    have hsn : (wCeSnr q : ℝ) * ((q + 2 : ℝ) ^ 16) ^ 2 = 4 * (q + 2 : ℝ) ^ 33 := by
      rw [wCeSnr_def]; push_cast; ring
    rw [hsn] at hq_le; linarith [(by positivity : (0 : ℝ) ≤ 4 * (q + 2 : ℝ) ^ 12),
      (by positivity : (0 : ℝ) ≤ (q + 2 : ℝ) ^ 33)]
  refine ⟨Nat.two_pos, wCeNc_le_N, hnc_pos, fun q ↦ by rw [wCeMpr_def]; exact isMap_pairMap _,
    fun q ↦ by rw [wCeMrrMat_def]; exact isMap_pairMap _,
    Eventually.of_forall fun q ↦ by
      rw [wCeAa_def]; exact isAveragingMatrix_disjointPairAa (wCe_two_mpa_le_snr q),
    Eventually.of_forall fun q ↦ by
      rw [wCeAa_def, wCeMpr_def, wCeMrrMat_def]
      exact disjointPairAa_mul_prpsM0_onesCol (wCe_two_mpa_le_snr q)
        (isMap_pairMap (wCeSpr q)) (isMap_pairMap (wCeSrr q)),
    hN_top, hms_r, ?_, Eventually.of_forall onesCol_transpose_mul_wCeW,
    ?_, ?_, Matrix.PosDef.one,
    Eventually.of_forall fun q ↦ by
      simp only [hα_eq]; exact isZeroMeanCovFourthMomentCols_rademacher 0 2 (wCeN q),
    Eventually.of_forall fun q ↦ by
      simp only [hε₀_eq]; exact rademacherMatrixSlice_isIIDZeroMeanFourthMomentEntries 1 _ _,
    Eventually.of_forall fun q i j ↦ by
      simp only [hε₀_eq]; exact identDistrib_rademacherMatrixSlice_entry 1 _ _ i j,
    ?_, ?_, ?_⟩
  · simpa only [wCeMpr_def, wCeMrrMat_def] using hm0_rate
  · simpa only [wCeMpr_def, wCeMrrMat_def] using hWr_cond1
  · simpa only [wCeMpr_def, wCeMrrMat_def] using hW_cond2
  · simpa only [hα_eq, hε₀_eq, hAa_eq] using hξrc_pd
  · simpa only [hα_eq, hε₀_eq, hAa_eq] using hadd_cond
  · simpa only [wCeMpr_def, wCeMrrMat_def] using hnot_cond1

end StatedHypotheses

/-! ### 2. Good-Event Tail Bound and Sharp Remainder Order `o_P((q + 2)^33)` -/

section TailAndOrderBounds

/-- Constant-order positive-probability event where `-2 ≤ Z_c ≤ 0` and `2√3 ≤ Z_d ≤ 3 * 96^8`. -/
lemma wCe_good_event_tail_ge (q : ℕ) :
    (1 / 4 : ℝ) * (1 / 96 : ℝ) ^ 16 ≤
      rademacherArrayMeasure.real {ω | (-2 ≤ wCeZc q ω ∧ wCeZc q ω ≤ 0) ∧
        (2 * Real.sqrt 3 ≤ wCeZd q ω ∧ wCeZd q ω ≤ 3 * (96 : ℝ) ^ 8)} := by
  let C : ℝ := 3 * (96 : ℝ) ^ 8
  have hC : 0 < C := by positivity
  have hzd := wCe_zd_abs_gt_le q hC
  have hC2 : C⁻¹ ^ 2 = (1 / 9 : ℝ) * (1 / 96 : ℝ) ^ 16 := by dsimp [C]; ring
  rw [hC2] at hzd
  have hsub : {ω | (-2 ≤ wCeZc q ω ∧ wCeZc q ω ≤ 0) ∧ 2 * Real.sqrt 3 ≤ wCeZd q ω} ⊆
      {ω | (-2 ≤ wCeZc q ω ∧ wCeZc q ω ≤ 0) ∧ (2 * Real.sqrt 3 ≤ wCeZd q ω ∧ wCeZd q ω ≤ C)} ∪
      {ω | C < |wCeZd q ω|} := by
    rintro ω ⟨hzc, hzd_lb⟩
    by_cases hle : wCeZd q ω ≤ C
    · exact Or.inl ⟨hzc, hzd_lb, hle⟩
    · exact Or.inr (lt_of_lt_of_le (lt_of_not_ge hle) (le_abs_self _))
  have hjoint := (wCe_joint_tail_ge q).trans
    ((measureReal_mono hsub).trans (measureReal_union_le _ _))
  linarith

/-- Both full-`W` PRPS noise `ε = prpsStack A_a ε_0` and its replicated block `ε_r = firstRows ε`
satisfy `‖·‖ = O_P((q + 2)^2)`. -/
lemma wCe_eps_isBigO :
    IsBigOInProb (fun _ ↦ rademacherArrayMeasure) atTop
      (fun q ω ↦ ‖prpsStack (wCeAa q) (wCeEps0 q ω)‖) (fun q ↦ (q + 2 : ℝ) ^ 2) ∧
    IsBigOInProb (fun _ ↦ rademacherArrayMeasure) atTop
      (fun q ω ↦ ‖firstRows (prpsStack (wCeAa q) (wCeEps0 q ω))‖) (fun q ↦ (q + 2 : ℝ) ^ 2) := by
  have hε₀_eq : wCeEps0 = fun q ω ↦ rademacherMatrixSlice 1 (wCeMrr q + wCeSnr q) (wCeN q) ω :=
    funext fun q ↦ funext (wCeEps0_def q)
  have hEps0 : IsBigOInProb (fun _ ↦ rademacherArrayMeasure) atTop
      (fun q ω ↦ ‖wCeEps0 q ω‖) (fun q ↦ (q + 2 : ℝ) ^ 2) := by
    have h0 := l2_opNorm_iid_isBigOInProb_sqrt_add (μ := fun _ ↦ rademacherArrayMeasure)
      (l := atTop) (m := fun q ↦ wCeMrr q + wCeSnr q) (n := wCeN) (E := wCeEps0)
      (X₀ := (id : ℝ → ℝ)) measurable_id.aestronglyMeasurable
      TauCeti.Probability.integral_id_rademacherMeasure
      (TauCeti.Probability.integrable_pow_rademacherMeasure 4)
      (Eventually.of_forall fun q ↦ by
        rw [hε₀_eq]; exact rademacherMatrixSlice_isIIDZeroMeanFourthMomentEntries 1 _ _)
      (Eventually.of_forall fun q i j ↦ by
        simp only [hε₀_eq]; exact identDistrib_rademacherMatrixSlice_entry 1 _ _ i j)
    refine h0.mono (C := 6) (Eventually.of_forall fun q ↦ ?_)
    have hq : (1 : ℝ) ≤ q + 2 := by linarith [Nat.cast_nonneg (α := ℝ) q]
    rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (sq_nonneg _)]
    have hsum : ((wCeMrr q + wCeSnr q : ℕ) : ℝ) + (wCeN q : ℝ) ≤ (6 * (q + 2 : ℝ) ^ 2) ^ 2 := by
      rw [wCeMrr_def, wCeSrr_def, wCeSnr_def, wCeN_def, wCeNc_def, wCeNd_def]; push_cast
      nlinarith [pow_le_pow_right₀ hq (show 1 ≤ 3 by omega)]
    exact (Real.sqrt_le_sqrt hsum).trans_eq (Real.sqrt_sq (by positivity))
  have hEps : IsBigOInProb (fun _ ↦ rademacherArrayMeasure) atTop
      (fun q ω ↦ ‖prpsStack (wCeAa q) (wCeEps0 q ω)‖) (fun q ↦ (q + 2 : ℝ) ^ 2) := by
    refine hEps0.mono_le (C := Real.sqrt (2 * 1) / 2 + 1) (Eventually.of_forall fun q ω ↦ ?_)
    rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)]
    have hA : IsAveragingMatrix 2 1 (wCeAa q) := by
      rw [wCeAa_def]; exact isAveragingMatrix_disjointPairAa (wCe_two_mpa_le_snr q)
    simpa only [Nat.cast_ofNat, Nat.cast_one] using
      l2_opNorm_prpsStack_le_of_isAveragingMatrix hA (wCeEps0 q ω)
  exact ⟨hEps, hEps.mono_le (C := 1) (Eventually.of_forall fun q ω ↦ by
    rw [one_mul, abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)]
    exact l2_opNorm_firstRows_le _)⟩

theorem wCe_prps_bounds {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 2)
    (U_r : ∀ q, RademacherArraySpace →
      Matrix (Fin (wCeMpa q + wCeMrr q)) (Fin (wCeMpa q + wCeMrr q)) ℝ)
    (d_r : ∀ q, RademacherArraySpace → Fin (wCeMpa q + wCeMrr q) → ℝ)
    (hU_r : ∀ q ω, IsRuvEigendecomp
      (repPerp (prpsMr (wCeMpr q) (wCeMrrMat q)) *
        firstRows (prpsStack (wCeAa q) (wCeY0 q ω)) *
        (firstRows (prpsStack (wCeAa q) (wCeY0 q ω)))ᵀ *
        repPerp (prpsMr (wCeMpr q) (wCeMrrMat q)))
      (U_r q ω) (d_r q ω)) :
    let W_r := fun q ↦ firstRows (wCeW q)
    let U_rk := fun q ω ↦ safeFirstCols (U_r q ω) k
    let B_r := fun q ω ↦ (U_rk q ω)ᵀ * W_r q
    let α_c := fun q ω ↦ negControlSubmatrix (wCeNc_le_N q) (wCeAlpha q ω)
    let G_r := fun q ω ↦ B_r q ω * (α_c q ω * (α_c q ω)ᵀ) * (B_r q ω)ᵀ
    (WithProbTendstoOne (fun _ ↦ rademacherArrayMeasure) atTop fun q ω ↦
      ∃ hk_r : k ≤ wCeMpa q + wCeMrr q,
        (∀ j : Fin k, 0 < d_r q ω ⟨j.1, lt_of_lt_of_le j.2 hk_r⟩) ∧
        (B_r q ω * (1 : Matrix (Fin 2) (Fin 2) ℝ) * (B_r q ω)ᵀ).PosDef ∧
        (G_r q ω).PosDef) ∧
    IsBigOInProb (fun _ ↦ rademacherArrayMeasure) atTop
      (fun q ω ↦ ‖(G_r q ω)⁻¹‖) (fun q ↦ ((q + 2 : ℝ) ^ 16)⁻¹) := by
  have hk0 : 0 < 2 := Nat.two_pos
  have hst := wCe_satisfies_stated_hypotheses
  have hM_r : ∀ q, IsMappingMatrix (prpsMr (wCeMpr q) (wCeMrrMat q)) := fun q ↦
    isMappingMatrix_prpsMr (hst.2.2.2.1 q) (hst.2.2.2.2.1 q)
  have hε_o : IsLittleOInProb (fun _ ↦ rademacherArrayMeasure) atTop
      (fun q ω ↦ ‖prpsStack (wCeAa q) (wCeEps0 q ω)‖)
      (fun q ↦ Real.sqrt (lambdaMinWithin (lt_of_lt_of_le hk1 hk2) (hM_r q)
        (firstRows (wCeW q)) * (wCeN q : ℝ))) := by
    have hlamN : ∀ q, lambdaMinWithin (lt_of_lt_of_le hk1 hk2) (hM_r q)
        (firstRows (wCeW q)) * (wCeN q : ℝ) = 32 * (q + 2 : ℝ) ^ 16 := fun q ↦ by
      have heig : lambdaMinWithin (lt_of_lt_of_le hk1 hk2) (hM_r q) (firstRows (wCeW q)) =
          wCeLam q := by
        simpa only [wCeMpr_def, wCeMrrMat_def] using (wCe_eigs q).1
      rw [heig, wCeLam_def, wCeN_def, wCeNc_def, wCeNd_def]; push_cast; ring
    have ht0 : Tendsto (fun q : ℕ ↦ ((q + 2 : ℝ) ^ 6)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_mono (fun q : ℕ ↦ show (q : ℝ) ≤ (q + 2 : ℝ) ^ 6 by
        have h1 : (q : ℝ) ≤ q + 2 := by linarith
        exact h1.trans (le_self_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) q]) (by omega)))
        tendsto_natCast_atTop_atTop)
    refine IsBigOInProb.mul_tendsto_zero (a := fun q ↦ ((q + 2 : ℝ) ^ 6)⁻¹) ?_ ht0
    refine wCe_eps_isBigO.1.mono (C := 1) (Eventually.of_forall fun q ↦ ?_)
    rw [one_mul, hlamN q, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (mul_nonneg (inv_nonneg.mpr
      (pow_nonneg (by positivity) 6)) (Real.sqrt_nonneg _)),
      show (32 : ℝ) * (q + 2 : ℝ) ^ 16 = 32 * ((q + 2 : ℝ) ^ 8) ^ 2 by ring,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity)]
    have hsq32 : (1 : ℝ) ≤ Real.sqrt 32 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    have hq : (q + 2 : ℝ) ≠ 0 := by positivity
    calc (q + 2 : ℝ) ^ 2 = ((q + 2 : ℝ) ^ 6)⁻¹ * (1 * (q + 2 : ℝ) ^ 8) := by field_simp [hq]
      _ ≤ ((q + 2 : ℝ) ^ 6)⁻¹ * (Real.sqrt 32 * (q + 2 : ℝ) ^ 8) := by gcongr
  have hY : ∀ᶠ q in atTop, ∀ ω, prpsStack (wCeAa q) (wCeY0 q ω) =
      onesCol ((wCeMpa q + wCeMrr q) + wCeSnr q) *
        (0 : Matrix (Fin 1) (Fin (wCeN q)) ℝ) +
      blockDiag (prpsMr (wCeMpr q) (wCeMrrMat q))
        (1 : Matrix (Fin (wCeSnr q)) (Fin (wCeSnr q)) ℝ) *
        (0 : Matrix (Fin ((wCeSpr q + wCeSrr q) + wCeSnr q)) (Fin 0) ℝ) *
        (0 : Matrix (Fin 0) (Fin (wCeN q)) ℝ) +
      wCeW q * wCeAlpha q ω + prpsStack (wCeAa q) (wCeEps0 q ω) :=
    Eventually.of_forall fun q ω ↦ by
      simp only [Matrix.mul_zero, zero_add]
      rw [wCeY0_def, prpsStack_add', prpsStack_mul', wCeW_def]
  have hβ_nc : ∀ᶠ q in atTop,
      negControlSubmatrix (wCeNc_le_N q) (0 : Matrix (Fin 0) (Fin (wCeN q)) ℝ) = 0 :=
    Eventually.of_forall fun q ↦ by ext i; exact Fin.elim0 i
  obtain ⟨hwp, _, hG_inv, _, _, _⟩ := prps_k_le_k0_bounds_of_wr (k := k) (k₀ := 2)
    hk1 hk2 wCeNc_le_N hst.2.2.1 hM_r hst.2.2.2.2.2.2.2.1 hst.2.2.2.2.2.2.2.2.1
    hst.2.2.2.2.2.2.2.2.2.2.1
    (by simpa only [wCeMpr_def, wCeMrrMat_def] using hst.2.2.2.2.2.2.2.2.2.2.2.1)
    (by simpa only [wCeMpr_def, wCeMrrMat_def] using hst.2.2.2.2.2.2.2.2.2.2.2.2.1)
    hst.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hst.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hε_o hY hβ_nc (Eventually.of_forall hU_r)
  refine ⟨hwp.mono (Eventually.of_forall fun q ω ⟨hk_r, hd, hBSB, hG, _⟩ ↦
    ⟨hk_r, hd, hBSB, hG⟩), hG_inv.mono (C := 1 / 32) (Eventually.of_forall fun q ↦ ?_)⟩
  have heig : lambdaMinWithin (lt_of_lt_of_le hk1 hk2) (hM_r q) (firstRows (wCeW q)) =
      wCeLam q := by simpa only [wCeMpr_def, wCeMrrMat_def] using (wCe_eigs q).1
  rw [heig, wCeLam_def]
  have hlamN : ((q + 2 : ℝ) ^ 12 * (wCeN q : ℝ)) = 32 * (q + 2 : ℝ) ^ 16 := by
    rw [wCeN_def, wCeNc_def, wCeNd_def]; push_cast; ring
  rw [hlamN, abs_of_nonneg (inv_nonneg.mpr (by positivity)),
    abs_of_nonneg (inv_nonneg.mpr (by positivity)), mul_inv, one_div]

private lemma wCe_W_isBigO :
    IsBigOInProb (fun _ ↦ rademacherArrayMeasure) atTop
      (fun q _ ↦ ‖wCeW q‖) (fun q ↦ (q + 2 : ℝ) ^ 16 * Real.sqrt (q + 2 : ℝ)) :=
  isBigOInProb_of_le_const (C := Real.sqrt 8) (Eventually.of_forall fun q _ ↦ by
    have hlam : lambdaMaxTotal Nat.two_pos (wCeW q) = ‖wCeW q‖ ^ 2 :=
      lambdaMaxTotal_eq_sq_l2_opNorm Nat.two_pos _
    have heig := (wCe_eigs q).2.2
    rw [hlam, wCeLam_def, wCeH_def] at heig
    have hsq : ‖wCeW q‖ ^ 2 ≤ 8 * (q + 2 : ℝ) ^ 33 := by
      have hq1 : (1 : ℝ) ≤ (q + 2 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) q]
      have h12 : (q + 2 : ℝ) ^ 12 ≤ (q + 2 : ℝ) ^ 33 := pow_le_pow_right₀ hq1 (by omega)
      have hsn : (wCeSnr q : ℝ) * ((q + 2 : ℝ) ^ 16) ^ 2 = 4 * (q + 2 : ℝ) ^ 33 := by
        rw [wCeSnr_def]; push_cast; ring
      rw [heig, hsn]; linarith
    have hsW_sq : ((q + 2 : ℝ) ^ 16 * Real.sqrt (q + 2 : ℝ)) ^ 2 = (q + 2 : ℝ) ^ 33 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)]
    calc ‖wCeW q‖ = Real.sqrt (‖wCeW q‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (8 * ((q + 2 : ℝ) ^ 16 * Real.sqrt (q + 2 : ℝ)) ^ 2) :=
          Real.sqrt_le_sqrt (by rwa [hsW_sq])
      _ = Real.sqrt 8 * ((q + 2 : ℝ) ^ 16 * Real.sqrt (q + 2 : ℝ)) := by
          rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity)])

private lemma wCe_Wr_isBigO :
    IsBigOInProb (fun _ ↦ rademacherArrayMeasure) atTop
      (fun q _ ↦ ‖firstRows (wCeW q)‖) (fun q ↦ (q + 2 : ℝ) ^ 6) :=
  isBigOInProb_of_le_const (C := 2) (Eventually.of_forall fun q _ ↦ by
    have hsq : ‖firstRows (wCeW q)‖ ^ 2 = 4 * (q + 2 : ℝ) ^ 12 := by
      rw [← lambdaMaxTotal_eq_sq_l2_opNorm Nat.two_pos, (wCe_eigs q).2.1, wCeLam_def]
    rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)]
    have h4 : ‖firstRows (wCeW q)‖ ^ 2 = (2 * (q + 2 : ℝ) ^ 6) ^ 2 := by rw [hsq]; ring
    nlinarith [norm_nonneg (firstRows (wCeW q)), pow_nonneg (by positivity : (0 : ℝ) ≤ q + 2) 6])

private lemma wCe_alpha_isBigO :
    IsBigOInProb (fun _ ↦ rademacherArrayMeasure) atTop
      (fun q ω ↦ ‖wCeAlpha q ω‖) (fun q ↦ (q + 2 : ℝ) ^ 2) := by
  have h0 := norm_cols_isBigOInProb (μ := fun _ ↦ rademacherArrayMeasure) (l := atTop)
    wCe_satisfies_stated_hypotheses.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  exact h0.mono (C := 6) (Eventually.of_forall fun q ↦ by
    rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (by positivity)]
    have hle : (wCeN q : ℝ) ≤ (6 * (q + 2 : ℝ) ^ 2) ^ 2 := by
      rw [wCeN_def, wCeNc_def, wCeNd_def]; push_cast
      nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ q + 2) 4]
    exact (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq (by positivity)))

private lemma wCe_alpha_c_and_Ac_isBigO :
    IsBigOInProb (fun _ ↦ rademacherArrayMeasure) atTop
      (fun q ω ↦ ‖negControlSubmatrix (wCeNc_le_N q) (wCeAlpha q ω)‖)
      (fun q ↦ (q + 2 : ℝ) ^ 2) ∧
    IsBigOInProb (fun _ ↦ rademacherArrayMeasure) atTop
      (fun q ω ↦ ‖negControlSubmatrix (wCeNc_le_N q) (wCeAlpha q ω) *
        (negControlSubmatrix (wCeNc_le_N q) (wCeAlpha q ω))ᵀ‖)
      (fun q ↦ (q + 2 : ℝ) ^ 4) := by
  have hαc : IsBigOInProb (fun _ ↦ rademacherArrayMeasure) atTop
      (fun q ω ↦ ‖negControlSubmatrix (wCeNc_le_N q) (wCeAlpha q ω)‖)
      (fun q ↦ (q + 2 : ℝ) ^ 2) :=
    isBigO_nn' wCe_alpha_isBigO (Eventually.of_forall fun _ _ ↦ norm_nonneg _)
      (Eventually.of_forall fun q ω ↦ l2_opNorm_negControlSubmatrix_le (wCeNc_le_N q) _)
  have hAc : IsBigOInProb (fun _ ↦ rademacherArrayMeasure) atTop
      (fun q ω ↦ ‖negControlSubmatrix (wCeNc_le_N q) (wCeAlpha q ω) *
        (negControlSubmatrix (wCeNc_le_N q) (wCeAlpha q ω))ᵀ‖)
      (fun q ↦ (q + 2 : ℝ) ^ 4) :=
    ((hαc.pow 2).mono (C := 1) (Eventually.of_forall fun q ↦ by
      rw [one_mul, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (by positivity)]
      ring_nf; rfl)).congr_withProb
      (WithProbTendstoOne.eventually_forall (Eventually.of_forall fun _ _ ↦
        l2_opNorm_mul_transpose_self _))
  exact ⟨hαc, hAc⟩

private lemma wCe_B_r_isBigO {k : ℕ}
    (U_r : ∀ q, RademacherArraySpace →
      Matrix (Fin (wCeMpa q + wCeMrr q)) (Fin (wCeMpa q + wCeMrr q)) ℝ)
    (d_r : ∀ q, RademacherArraySpace → Fin (wCeMpa q + wCeMrr q) → ℝ)
    (hU_r : ∀ q ω, IsRuvEigendecomp
      (repPerp (prpsMr (wCeMpr q) (wCeMrrMat q)) *
        firstRows (prpsStack (wCeAa q) (wCeY0 q ω)) *
        (firstRows (prpsStack (wCeAa q) (wCeY0 q ω)))ᵀ *
        repPerp (prpsMr (wCeMpr q) (wCeMrrMat q)))
      (U_r q ω) (d_r q ω)) :
    IsBigOInProb (fun _ ↦ rademacherArrayMeasure) atTop
      (fun q ω ↦ ‖(safeFirstCols (U_r q ω) k)ᵀ‖) (fun _ ↦ 1) ∧
    IsBigOInProb (fun _ ↦ rademacherArrayMeasure) atTop
      (fun q ω ↦ ‖(safeFirstCols (U_r q ω) k)ᵀ * firstRows (wCeW q)‖)
      (fun q ↦ (q + 2 : ℝ) ^ 6) := by
  have hUkT : IsBigOInProb (fun _ ↦ rademacherArrayMeasure) atTop
      (fun q ω ↦ ‖(safeFirstCols (U_r q ω) k)ᵀ‖) (fun _ ↦ 1) := by
    simpa only [l2_opNorm_transpose] using isBigOInProb_of_le_const (C := 1)
      (Eventually.of_forall fun q ω ↦ by
        simpa [abs_of_nonneg (norm_nonneg _)] using l2_opNorm_safeFirstCols_le_one' (hU_r q ω))
  exact ⟨hUkT, by simpa only [one_mul] using isBigO_norm_mul' hUkT wCe_Wr_isBigO⟩

private lemma prps_remainder_decomp_gen
    {m_r s_r s_nr n n_c k₀ k : ℕ} (hnc : n_c ≤ n)
    {M_r : Matrix (Fin m_r) (Fin s_r) ℝ} (hM_r : IsMappingMatrix M_r)
    {W : Matrix (Fin (m_r + s_nr)) (Fin k₀) ℝ} (hW_orth : (onesCol (m_r + s_nr))ᵀ * W = 0)
    {Y ε : Matrix (Fin (m_r + s_nr)) (Fin n) ℝ} {α : Matrix (Fin k₀) (Fin n) ℝ}
    (hY : Y = W * α + ε)
    (U_r : Matrix (Fin m_r) (Fin m_r) ℝ) (d_r : Fin m_r → ℝ)
    (hU_r : IsRuvEigendecomp (repPerp M_r * firstRows Y * (firstRows Y)ᵀ * repPerp M_r) U_r d_r)
    (hk_r : k ≤ m_r) (hd_r : ∀ j : Fin k, 0 < d_r ⟨j.1, lt_of_lt_of_le j.2 hk_r⟩)
    (hG_pd : (let B_r := (safeFirstCols U_r k)ᵀ * firstRows W
      let α_c := negControlSubmatrix hnc α
      B_r * (α_c * α_cᵀ) * B_rᵀ).PosDef)
    (hQdet : (let B_r := (safeFirstCols U_r k)ᵀ * firstRows W
      let α_c := negControlSubmatrix hnc α
      let ε_rc := negControlSubmatrix hnc (firstRows ε)
      let ξ_rc := (safeFirstCols U_r k)ᵀ * ε_rc
      let Δ₁ := B_r * α_c * ξ_rcᵀ
      IsUnit (1 + (Δ₁ + Δ₁ᵀ + ξ_rc * ξ_rcᵀ) * (B_r * (α_c * α_cᵀ) * B_rᵀ)⁻¹).det)) :
    let U := blockDiag U_r (1 : Matrix (Fin s_nr) (Fin s_nr) ℝ)
    let B_r := (safeFirstCols U_r k)ᵀ * firstRows W
    let α_c := negControlSubmatrix hnc α
    let A_c := α_c * α_cᵀ
    let G_r := B_r * A_c * B_rᵀ
    let lead := W * A_c * B_rᵀ * G_r⁻¹ * B_r * α
    let ξ_r := (safeFirstCols U_r k)ᵀ * firstRows ε
    let ξ_rc := (safeFirstCols U_r k)ᵀ * negControlSubmatrix hnc (firstRows ε)
    let η_c := centeringPerp (m_r + s_nr) * negControlSubmatrix hnc ε
    let Δ₁ := B_r * α_c * ξ_rcᵀ
    let Q_r := (1 + (Δ₁ + Δ₁ᵀ + ξ_rc * ξ_rcᵀ) * G_r⁻¹)⁻¹
    let v₁ := (Q_r - 1) * (B_r * α) + Q_r * ξ_r
    let v₂ := Q_r * (B_r * α + ξ_r)
    let EW := A_c * B_rᵀ * G_r⁻¹ * v₁ + α_c * ξ_rcᵀ * G_r⁻¹ * v₂
    let Eη := (η_c * α_cᵀ * B_rᵀ + η_c * ξ_rcᵀ) * G_r⁻¹ * v₂
    ruvEstimate hnc U k Y - lead = W * EW + Eη := by
  dsimp only
  dsimp only at hG_pd hQdet
  let U := blockDiag U_r (1 : Matrix (Fin s_nr) (Fin s_nr) ℝ)
  let ε_c := negControlSubmatrix hnc ε
  have hS_psd : (repPerp M_r * firstRows Y * (firstRows Y)ᵀ * repPerp M_r).PosSemidef := by
    simpa only [Matrix.transpose_mul, repPerp_transpose, Matrix.mul_assoc] using
      posSemidef_mul_transpose (repPerp M_r * firstRows Y)
  have hred := prps_eigendecomp_and_estimator_reduction hnc hk_r hU_r
    (isRuvEigendecomp_diag_nn hS_psd hU_r) Y
  have hU_full : IsRuvEigendecomp
      (repPerp (blockDiag M_r (1 : Matrix (Fin s_nr) (Fin s_nr) ℝ)) * Y * Yᵀ *
      repPerp (blockDiag M_r (1 : Matrix (Fin s_nr) (Fin s_nr) ℝ)))
      U (extendZero (s_nr := s_nr) d_r) := by
    rw [(prps_repPerp_and_gram_eq_blockDiag hM_r Y).2]; exact hred.1
  have hk' : k ≤ m_r + s_nr := hk_r.trans (Nat.le_add_right _ _)
  have hd_full : ∀ j : Fin k, 0 < extendZero (s_nr := s_nr) d_r
      ⟨j.1, lt_of_lt_of_le j.2 hk'⟩ := fun j ↦ by
    rw [extendZero_cast_lt' hk_r]; exact hd_r j
  have hmul_Z : ∀ {p' : ℕ} (Z : Matrix (Fin (m_r + s_nr)) (Fin p') ℝ),
      (firstCols U hk')ᵀ * Z = (safeFirstCols U_r k)ᵀ * firstRows Z := fun Z ↦ by
    rw [hred.2.1, safeFirstCols_eq_of_le hk_r]; exact stackRows_zero_transpose_mul' _ Z
  have hY_eq : Y = onesCol (m_r + s_nr) * (0 : Matrix (Fin 1) (Fin n) ℝ) +
      blockDiag M_r (1 : Matrix (Fin s_nr) (Fin s_nr) ℝ) *
        (0 : Matrix (Fin (s_r + s_nr)) (Fin 0) ℝ) * (0 : Matrix (Fin 0) (Fin n) ℝ) +
      W * α + ε := by
    simp only [Matrix.mul_zero, zero_add, hY]
  have hYc_eq : negControlSubmatrix hnc Y =
      onesCol (m_r + s_nr) * (0 : Matrix (Fin 1) (Fin n_c) ℝ) +
      W * negControlSubmatrix hnc α + ε_c := by
    rw [Matrix.mul_zero, zero_add, hY]
    ext i j; simp [negCtrl_eq, ε_c, Matrix.mul_apply]
  have hdec := ruvWHat_mul_ruvAlphaHat_decomp hnc (hM_r.blockDiag (IsMappingMatrix.one s_nr))
    hW_orth hY_eq hYc_eq hU_full hk' hd_full
  dsimp only at hdec
  rw [hmul_Z W, hmul_Z ε, hmul_Z ε_c, firstRows_negCtrl_eq] at hdec
  rw [ruvEstimate_eq_of_le hk', hdec ((Matrix.isUnit_iff_isUnit_det _).mp hG_pd.isUnit) hQdet]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]; abel

private lemma wCe_remainder_decomp_wp {k : ℕ} {q : ℕ} {ω : RademacherArraySpace}
    (U_r : Matrix (Fin (wCeMpa q + wCeMrr q)) (Fin (wCeMpa q + wCeMrr q)) ℝ)
    (d_r : Fin (wCeMpa q + wCeMrr q) → ℝ)
    (hU_r : IsRuvEigendecomp
      (repPerp (prpsMr (wCeMpr q) (wCeMrrMat q)) *
        firstRows (prpsStack (wCeAa q) (wCeY0 q ω)) *
        (firstRows (prpsStack (wCeAa q) (wCeY0 q ω)))ᵀ *
        repPerp (prpsMr (wCeMpr q) (wCeMrrMat q)))
      U_r d_r)
    (hk_r : k ≤ wCeMpa q + wCeMrr q)
    (hd_r : ∀ j : Fin k, 0 < d_r ⟨j.1, lt_of_lt_of_le j.2 hk_r⟩)
    (hG_pd : (let B_r := (safeFirstCols U_r k)ᵀ * firstRows (wCeW q)
      let α_c := negControlSubmatrix (wCeNc_le_N q) (wCeAlpha q ω)
      B_r * (α_c * α_cᵀ) * B_rᵀ).PosDef)
    (hQdet : (let B_r := (safeFirstCols U_r k)ᵀ * firstRows (wCeW q)
      let α_c := negControlSubmatrix (wCeNc_le_N q) (wCeAlpha q ω)
      let ε_rc := negControlSubmatrix (wCeNc_le_N q) (firstRows (prpsStack (wCeAa q) (wCeEps0 q ω)))
      let ξ_rc := (safeFirstCols U_r k)ᵀ * ε_rc
      let Δ₁ := B_r * α_c * ξ_rcᵀ
      IsUnit (1 + (Δ₁ + Δ₁ᵀ + ξ_rc * ξ_rcᵀ) * (B_r * (α_c * α_cᵀ) * B_rᵀ)⁻¹).det)) :
    let U := blockDiag U_r (1 : Matrix (Fin (wCeSnr q)) (Fin (wCeSnr q)) ℝ)
    let W := wCeW q
    let W_r := firstRows W
    let Y := prpsStack (wCeAa q) (wCeY0 q ω)
    let ε := prpsStack (wCeAa q) (wCeEps0 q ω)
    let ε_r := firstRows ε
    let ε_c := negControlSubmatrix (wCeNc_le_N q) ε
    let ε_rc := negControlSubmatrix (wCeNc_le_N q) ε_r
    let B_r := (safeFirstCols U_r k)ᵀ * W_r
    let α_c := negControlSubmatrix (wCeNc_le_N q) (wCeAlpha q ω)
    let A_c := α_c * α_cᵀ
    let G_r := B_r * A_c * B_rᵀ
    let lead := W * A_c * B_rᵀ * G_r⁻¹ * B_r * wCeAlpha q ω
    let ξ_r := (safeFirstCols U_r k)ᵀ * ε_r
    let ξ_rc := (safeFirstCols U_r k)ᵀ * ε_rc
    let η_c := centeringPerp ((wCeMpa q + wCeMrr q) + wCeSnr q) * ε_c
    let Δ₁ := B_r * α_c * ξ_rcᵀ
    let Q_r := (1 + (Δ₁ + Δ₁ᵀ + ξ_rc * ξ_rcᵀ) * G_r⁻¹)⁻¹
    let v₁ := (Q_r - 1) * (B_r * wCeAlpha q ω) + Q_r * ξ_r
    let v₂ := Q_r * (B_r * wCeAlpha q ω + ξ_r)
    let EW := A_c * B_rᵀ * G_r⁻¹ * v₁ + α_c * ξ_rcᵀ * G_r⁻¹ * v₂
    let Eη := (η_c * α_cᵀ * B_rᵀ + η_c * ξ_rcᵀ) * G_r⁻¹ * v₂
    ruvEstimate (wCeNc_le_N q) U k Y - lead = W * EW + Eη := by
  have hM_r : IsMappingMatrix (prpsMr (wCeMpr q) (wCeMrrMat q)) :=
    isMappingMatrix_prpsMr (by rw [wCeMpr_def]; exact isMap_pairMap _)
      (by rw [wCeMrrMat_def]; exact isMap_pairMap _)
  have hY : prpsStack (wCeAa q) (wCeY0 q ω) =
      wCeW q * wCeAlpha q ω + prpsStack (wCeAa q) (wCeEps0 q ω) := by
    rw [wCeY0_def, prpsStack_add', prpsStack_mul', wCeW_def]
  simpa only [firstRows_negCtrl_eq] using
    prps_remainder_decomp_gen (wCeNc_le_N q) hM_r (onesCol_transpose_mul_wCeW q) hY
      U_r d_r hU_r hk_r hd_r hG_pd hQdet

private lemma wCe_E_frobNormSq_isBigO {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 2)
    (U_r : ∀ q, RademacherArraySpace →
      Matrix (Fin (wCeMpa q + wCeMrr q)) (Fin (wCeMpa q + wCeMrr q)) ℝ)
    (d_r : ∀ q, RademacherArraySpace → Fin (wCeMpa q + wCeMrr q) → ℝ)
    (hU_r : ∀ q ω, IsRuvEigendecomp
      (repPerp (prpsMr (wCeMpr q) (wCeMrrMat q)) *
        firstRows (prpsStack (wCeAa q) (wCeY0 q ω)) *
        (firstRows (prpsStack (wCeAa q) (wCeY0 q ω)))ᵀ *
        repPerp (prpsMr (wCeMpr q) (wCeMrrMat q)))
      (U_r q ω) (d_r q ω)) :
    let U := fun q ω ↦ blockDiag (U_r q ω) (1 : Matrix (Fin (wCeSnr q)) (Fin (wCeSnr q)) ℝ)
    let W := wCeW
    let Y := fun q ω ↦ prpsStack (wCeAa q) (wCeY0 q ω)
    let B_r := fun q ω ↦ (safeFirstCols (U_r q ω) k)ᵀ * firstRows (W q)
    let α_c := fun q ω ↦ negControlSubmatrix (wCeNc_le_N q) (wCeAlpha q ω)
    let A_c := fun q ω ↦ α_c q ω * (α_c q ω)ᵀ
    let G_r := fun q ω ↦ B_r q ω * A_c q ω * (B_r q ω)ᵀ
    let lead := fun q ω ↦ W q * A_c q ω * (B_r q ω)ᵀ * (G_r q ω)⁻¹ * B_r q ω * wCeAlpha q ω
    IsBigOInProb (fun _ ↦ rademacherArrayMeasure) atTop
      (fun q ω ↦ frobNormSq (ruvEstimate (wCeNc_le_N q) (U q ω) k (Y q ω) - lead q ω))
      (fun q ↦ (q + 2 : ℝ) ^ 25) := by
  dsimp only
  let W := wCeW; let W_r := fun q ↦ firstRows (W q)
  let Y := fun q ω ↦ prpsStack (wCeAa q) (wCeY0 q ω)
  let ε := fun q ω ↦ prpsStack (wCeAa q) (wCeEps0 q ω)
  let ε_r := fun q ω ↦ firstRows (ε q ω)
  let U := fun q ω ↦ blockDiag (U_r q ω) (1 : Matrix (Fin (wCeSnr q)) (Fin (wCeSnr q)) ℝ)
  let U_rk := fun q ω ↦ safeFirstCols (U_r q ω) k
  let B_r := fun q ω ↦ (U_rk q ω)ᵀ * W_r q
  let α_c := fun q ω ↦ negControlSubmatrix (wCeNc_le_N q) (wCeAlpha q ω)
  let ε_c := fun q ω ↦ negControlSubmatrix (wCeNc_le_N q) (ε q ω)
  let ε_rc := fun q ω ↦ negControlSubmatrix (wCeNc_le_N q) (ε_r q ω)
  let A_c := fun q ω ↦ α_c q ω * (α_c q ω)ᵀ
  let G_r := fun q ω ↦ B_r q ω * A_c q ω * (B_r q ω)ᵀ
  let lead := fun q ω ↦ W q * A_c q ω * (B_r q ω)ᵀ * (G_r q ω)⁻¹ * B_r q ω * wCeAlpha q ω
  let ξ_r := fun q ω ↦ (U_rk q ω)ᵀ * ε_r q ω
  let ξ_rc := fun q ω ↦ (U_rk q ω)ᵀ * ε_rc q ω
  let η_c := fun q ω ↦ centeringPerp ((wCeMpa q + wCeMrr q) + wCeSnr q) * ε_c q ω
  let Δ₁ := fun q ω ↦ B_r q ω * α_c q ω * (ξ_rc q ω)ᵀ
  let Δ := fun q ω ↦ Δ₁ q ω + (Δ₁ q ω)ᵀ + ξ_rc q ω * (ξ_rc q ω)ᵀ
  let Q_r := fun q ω ↦ (1 + Δ q ω * (G_r q ω)⁻¹)⁻¹
  let M₁ := fun q ω ↦ A_c q ω * (B_r q ω)ᵀ * (G_r q ω)⁻¹
  let v₁ := fun q ω ↦ (Q_r q ω - 1) * (B_r q ω * wCeAlpha q ω) + Q_r q ω * ξ_r q ω
  let M₂ := fun q ω ↦ α_c q ω * (ξ_rc q ω)ᵀ * (G_r q ω)⁻¹
  let v₂ := fun q ω ↦ Q_r q ω * (B_r q ω * wCeAlpha q ω + ξ_r q ω)
  let Mη := fun q ω ↦
    (η_c q ω * (α_c q ω)ᵀ * (B_r q ω)ᵀ + η_c q ω * (ξ_rc q ω)ᵀ) * (G_r q ω)⁻¹
  let EW := fun q ω ↦ M₁ q ω * v₁ q ω + M₂ q ω * v₂ q ω
  let Eη := fun q ω ↦ Mη q ω * v₂ q ω
  let E := fun q ω ↦ ruvEstimate (wCeNc_le_N q) (U q ω) k (Y q ω) - lead q ω
  obtain ⟨hwp_r, hG_inv⟩ := wCe_prps_bounds hk1 hk2 U_r d_r hU_r
  obtain ⟨hUkT_bigO, hB_bigO⟩ := wCe_B_r_isBigO U_r d_r hU_r
  have hBt_bigO : IsBigOInProb (fun _ ↦ rademacherArrayMeasure) atTop
      (fun q ω ↦ ‖(B_r q ω)ᵀ‖) (fun q ↦ (q + 2 : ℝ) ^ 6) := by
    simpa only [l2_opNorm_transpose] using hB_bigO
  obtain ⟨hαc_bigO, hAc_bigO⟩ := wCe_alpha_c_and_Ac_isBigO
  have hαct_bigO : IsBigOInProb (fun _ ↦ rademacherArrayMeasure) atTop
      (fun q ω ↦ ‖(α_c q ω)ᵀ‖) (fun q ↦ (q + 2 : ℝ) ^ 2) := by
    simpa only [l2_opNorm_transpose] using hαc_bigO
  have hεc_bigO : IsBigOInProb (fun _ ↦ rademacherArrayMeasure) atTop
      (fun q ω ↦ ‖ε_c q ω‖) (fun q ↦ (q + 2 : ℝ) ^ 2) :=
    isBigO_nn' wCe_eps_isBigO.1 (Eventually.of_forall fun _ _ ↦ norm_nonneg _)
      (Eventually.of_forall fun q ω ↦ l2_opNorm_negControlSubmatrix_le (wCeNc_le_N q) _)
  have hεrc_bigO : IsBigOInProb (fun _ ↦ rademacherArrayMeasure) atTop
      (fun q ω ↦ ‖ε_rc q ω‖) (fun q ↦ (q + 2 : ℝ) ^ 2) :=
    isBigO_nn' wCe_eps_isBigO.2 (Eventually.of_forall fun _ _ ↦ norm_nonneg _)
      (Eventually.of_forall fun q ω ↦ l2_opNorm_negControlSubmatrix_le (wCeNc_le_N q) _)
  have hξr_bigO : IsBigOInProb (fun _ ↦ rademacherArrayMeasure) atTop
      (fun q ω ↦ ‖ξ_r q ω‖) (fun q ↦ (q + 2 : ℝ) ^ 2) := by
    simpa only [one_mul] using isBigO_norm_mul' hUkT_bigO wCe_eps_isBigO.2
  have hξrc_bigO : IsBigOInProb (fun _ ↦ rademacherArrayMeasure) atTop
      (fun q ω ↦ ‖ξ_rc q ω‖) (fun q ↦ (q + 2 : ℝ) ^ 2) := by
    simpa only [one_mul] using isBigO_norm_mul' hUkT_bigO hεrc_bigO
  have hξrct_bigO : IsBigOInProb (fun _ ↦ rademacherArrayMeasure) atTop
      (fun q ω ↦ ‖(ξ_rc q ω)ᵀ‖) (fun q ↦ (q + 2 : ℝ) ^ 2) := by
    simpa only [l2_opNorm_transpose] using hξrc_bigO
  have hηc_bigO : IsBigOInProb (fun _ ↦ rademacherArrayMeasure) atTop
      (fun q ω ↦ ‖η_c q ω‖) (fun q ↦ (q + 2 : ℝ) ^ 2) :=
    isBigO_nn' hεc_bigO (Eventually.of_forall fun _ _ ↦ norm_nonneg _)
      (Eventually.of_forall fun q ω ↦ (l2_opNorm_mul_le _ _).trans
        (mul_le_of_le_one_left (norm_nonneg _) (l2_opNorm_centeringPerp_le_one (by
          rw [wCeMpa_def, wCeSpr_def, wCeMrr_def, wCeSrr_def, wCeSnr_def]; omega))))
  have hBα_bigO : IsBigOInProb (fun _ ↦ rademacherArrayMeasure) atTop
      (fun q ω ↦ ‖B_r q ω * wCeAlpha q ω‖) (fun q ↦ (q + 2 : ℝ) ^ 8) := by
    have hraw := isBigO_norm_mul' hB_bigO wCe_alpha_isBigO
    exact hraw.mono (C := 1) (Eventually.of_forall fun (q : ℕ) ↦ by
      rw [one_mul, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]; ring_nf; rfl)
  have hΔ_bigO : IsBigOInProb (fun _ ↦ rademacherArrayMeasure) atTop
      (fun q ω ↦ ‖Δ q ω‖) (fun q ↦ (q + 2 : ℝ) ^ 10) := by
    have hΔ1 : IsBigOInProb (fun _ ↦ rademacherArrayMeasure) atTop
        (fun q ω ↦ ‖Δ₁ q ω‖) (fun q ↦ (q + 2 : ℝ) ^ 10) := by
      have hraw := isBigO_norm_mul' (isBigO_norm_mul' hB_bigO hαc_bigO) hξrct_bigO
      exact hraw.mono (C := 1) (Eventually.of_forall fun (q : ℕ) ↦ by
        rw [one_mul, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]; ring_nf; rfl)
    have hΔ1t : IsBigOInProb (fun _ ↦ rademacherArrayMeasure) atTop
        (fun q ω ↦ ‖(Δ₁ q ω)ᵀ‖) (fun q ↦ (q + 2 : ℝ) ^ 10) := by
      simpa only [l2_opNorm_transpose] using hΔ1
    have hξ2 : IsBigOInProb (fun _ ↦ rademacherArrayMeasure) atTop
        (fun q ω ↦ ‖ξ_rc q ω * (ξ_rc q ω)ᵀ‖) (fun q ↦ (q + 2 : ℝ) ^ 10) := by
      have hraw := isBigO_norm_mul' hξrc_bigO hξrct_bigO
      exact hraw.mono (C := 1) (Eventually.of_forall fun (q : ℕ) ↦ by
        have h1 : (1 : ℝ) ≤ (q + 2 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) q]
        rw [one_mul, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
        calc (q + 2 : ℝ) ^ 2 * (q + 2 : ℝ) ^ 2 = (q + 2 : ℝ) ^ 4 := by ring
          _ ≤ (q + 2 : ℝ) ^ 10 := pow_le_pow_right₀ h1 (by omega))
    exact isBigO_norm_add' (isBigO_norm_add' hΔ1 hΔ1t) hξ2
  have hΔG_bigO : IsBigOInProb (fun _ ↦ rademacherArrayMeasure) atTop
      (fun q ω ↦ ‖Δ q ω * (G_r q ω)⁻¹‖) (fun q ↦ ((q + 2 : ℝ) ^ 6)⁻¹) := by
    have hraw := isBigO_norm_mul' hΔ_bigO hG_inv
    exact hraw.mono (C := 1) (Eventually.of_forall fun (q : ℕ) ↦ by
      have hq : (q + 2 : ℝ) ≠ 0 := by positivity
      rw [one_mul, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
      exact le_of_eq (by field_simp [hq]))
  have hinv_tend0 : Tendsto (fun q : ℕ ↦ ((q + 2 : ℝ) ^ 6)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_mono (fun q : ℕ ↦ show (q : ℝ) ≤ (q + 2 : ℝ) ^ 6 by
      have h1 : (q : ℝ) ≤ q + 2 := by linarith
      exact h1.trans (le_self_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) q]) (by omega)))
      tendsto_natCast_atTop_atTop)
  have hΔG_o : IsLittleOInProb (fun _ ↦ rademacherArrayMeasure) atTop
      (fun q ω ↦ ‖Δ q ω * (G_r q ω)⁻¹‖) (fun _ ↦ 1) := by
    have hraw : IsBigOInProb (fun _ ↦ rademacherArrayMeasure) atTop
        (fun q ω ↦ ‖Δ q ω * (G_r q ω)⁻¹‖) (fun q ↦ ((q + 2 : ℝ) ^ 6)⁻¹ * 1) := by
      simpa only [mul_one] using hΔG_bigO
    exact IsBigOInProb.mul_tendsto_zero (a := fun q ↦ ((q + 2 : ℝ) ^ 6)⁻¹) hraw hinv_tend0
  have hQ_good : WithProbTendstoOne (fun _ ↦ rademacherArrayMeasure) atTop fun q ω ↦
      ∃ hk_r : k ≤ wCeMpa q + wCeMrr q,
        (∀ j : Fin k, 0 < d_r q ω ⟨j.1, lt_of_lt_of_le j.2 hk_r⟩) ∧ (G_r q ω).PosDef ∧
        IsUnit (1 + Δ q ω * (G_r q ω)⁻¹).det ∧ ‖Q_r q ω‖ ≤ 2 ∧
        ‖Q_r q ω - 1‖ ≤ 2 * ‖Δ q ω * (G_r q ω)⁻¹‖ := by
    refine (hwp_r.and (hΔG_o.withProbTendstoOne_le (by norm_num : (0 : ℝ) < 1 / 2))).mono
      (Eventually.of_forall fun q ω ⟨⟨hk_r, hd, _, hG⟩, hΔle⟩ ↦ ?_)
    have hΔ' : ‖Δ q ω * (G_r q ω)⁻¹‖ ≤ 1 / 2 := by
      simpa [abs_of_nonneg (norm_nonneg _)] using hΔle
    obtain ⟨hQdet, hQ2, hQs⟩ := isUnit_one_add_and_inv_le' hΔ'
    exact ⟨hk_r, hd, hG, hQdet, hQ2, hQs⟩
  have hQ_bigO : IsBigOInProb (fun _ ↦ rademacherArrayMeasure) atTop
      (fun q ω ↦ ‖Q_r q ω‖) (fun _ ↦ 1) :=
    isBigO_of_wp_le' (hQ_good.mono (Eventually.of_forall fun _ _ ⟨_, _, _, _, hQ2, _⟩ ↦ by
      simpa [abs_of_nonneg (norm_nonneg _)] using hQ2))
  have hQsub_bigO : IsBigOInProb (fun _ ↦ rademacherArrayMeasure) atTop
      (fun q ω ↦ ‖Q_r q ω - 1‖) (fun q ↦ ((q + 2 : ℝ) ^ 6)⁻¹) :=
    isBigO_of_le_wp (hQ_good.mono (Eventually.of_forall fun _ _ ⟨_, _, _, _, _, hQs⟩ ↦ by
      rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)])) (hΔG_bigO.smul 2)
  have hM1_bigO : IsBigOInProb (fun _ ↦ rademacherArrayMeasure) atTop
      (fun q ω ↦ ‖M₁ q ω‖) (fun q ↦ ((q + 2 : ℝ) ^ 6)⁻¹) := by
    have hraw := isBigO_norm_mul' (isBigO_norm_mul' hAc_bigO hBt_bigO) hG_inv
    exact hraw.mono (C := 1) (Eventually.of_forall fun (q : ℕ) ↦ by
      have hq : (q + 2 : ℝ) ≠ 0 := by positivity
      rw [one_mul, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
      exact le_of_eq (by field_simp [hq]))
  have hv1_bigO : IsBigOInProb (fun _ ↦ rademacherArrayMeasure) atTop
      (fun q ω ↦ ‖v₁ q ω‖) (fun q ↦ (q + 2 : ℝ) ^ 2) := by
    have h1 : IsBigOInProb (fun _ ↦ rademacherArrayMeasure) atTop
        (fun q ω ↦ ‖(Q_r q ω - 1) * (B_r q ω * wCeAlpha q ω)‖) (fun q ↦ (q + 2 : ℝ) ^ 2) := by
      have hraw := isBigO_norm_mul' hQsub_bigO hBα_bigO
      exact hraw.mono (C := 1) (Eventually.of_forall fun (q : ℕ) ↦ by
        have hq : (q + 2 : ℝ) ≠ 0 := by positivity
        rw [one_mul, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
        exact le_of_eq (by field_simp [hq]))
    have h2 : IsBigOInProb (fun _ ↦ rademacherArrayMeasure) atTop
        (fun q ω ↦ ‖Q_r q ω * ξ_r q ω‖) (fun q ↦ (q + 2 : ℝ) ^ 2) := by
      simpa only [one_mul] using isBigO_norm_mul' hQ_bigO hξr_bigO
    exact isBigO_norm_add' h1 h2
  have hM2_bigO : IsBigOInProb (fun _ ↦ rademacherArrayMeasure) atTop
      (fun q ω ↦ ‖M₂ q ω‖) (fun q ↦ ((q + 2 : ℝ) ^ 12)⁻¹) := by
    have hraw := isBigO_norm_mul' (isBigO_norm_mul' hαc_bigO hξrct_bigO) hG_inv
    exact hraw.mono (C := 1) (Eventually.of_forall fun (q : ℕ) ↦ by
      have hq : (q + 2 : ℝ) ≠ 0 := by positivity
      rw [one_mul, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
      exact le_of_eq (by field_simp [hq]))
  have hv2_bigO : IsBigOInProb (fun _ ↦ rademacherArrayMeasure) atTop
      (fun q ω ↦ ‖v₂ q ω‖) (fun q ↦ (q + 2 : ℝ) ^ 8) := by
    have hξ8 : IsBigOInProb (fun _ ↦ rademacherArrayMeasure) atTop
        (fun q ω ↦ ‖ξ_r q ω‖) (fun q ↦ (q + 2 : ℝ) ^ 8) :=
      hξr_bigO.mono (C := 1) (Eventually.of_forall fun (q : ℕ) ↦ by
        have h1 : (1 : ℝ) ≤ (q + 2 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) q]
        rw [one_mul, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
        exact pow_le_pow_right₀ h1 (by omega))
    simpa only [one_mul] using isBigO_norm_mul' hQ_bigO (isBigO_norm_add' hBα_bigO hξ8)
  have hEW_bigO : IsBigOInProb (fun _ ↦ rademacherArrayMeasure) atTop
      (fun q ω ↦ ‖EW q ω‖) (fun q ↦ ((q + 2 : ℝ) ^ 4)⁻¹) := by
    have h1 : IsBigOInProb (fun _ ↦ rademacherArrayMeasure) atTop
        (fun q ω ↦ ‖M₁ q ω * v₁ q ω‖) (fun q ↦ ((q + 2 : ℝ) ^ 4)⁻¹) := by
      have hraw := isBigO_norm_mul' hM1_bigO hv1_bigO
      exact hraw.mono (C := 1) (Eventually.of_forall fun (q : ℕ) ↦ by
        have hq : (q + 2 : ℝ) ≠ 0 := by positivity
        rw [one_mul, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
        exact le_of_eq (by field_simp [hq]))
    have h2 : IsBigOInProb (fun _ ↦ rademacherArrayMeasure) atTop
        (fun q ω ↦ ‖M₂ q ω * v₂ q ω‖) (fun q ↦ ((q + 2 : ℝ) ^ 4)⁻¹) := by
      have hraw := isBigO_norm_mul' hM2_bigO hv2_bigO
      exact hraw.mono (C := 1) (Eventually.of_forall fun (q : ℕ) ↦ by
        have hq : (q + 2 : ℝ) ≠ 0 := by positivity
        rw [one_mul, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
        exact le_of_eq (by field_simp [hq]))
    exact isBigO_norm_add' h1 h2
  have hMη_bigO : IsBigOInProb (fun _ ↦ rademacherArrayMeasure) atTop
      (fun q ω ↦ ‖Mη q ω‖) (fun q ↦ ((q + 2 : ℝ) ^ 6)⁻¹) := by
    have h1 := isBigO_norm_mul' (isBigO_norm_mul' hηc_bigO hαct_bigO) hBt_bigO
    have h2 : IsBigOInProb (fun _ ↦ rademacherArrayMeasure) atTop
        (fun q ω ↦ ‖η_c q ω * (ξ_rc q ω)ᵀ‖)
        (fun q ↦ (q + 2 : ℝ) ^ 2 * (q + 2 : ℝ) ^ 2 * (q + 2 : ℝ) ^ 6) := by
      have hraw := isBigO_norm_mul' hηc_bigO hξrct_bigO
      exact hraw.mono (C := 1) (Eventually.of_forall fun (q : ℕ) ↦ by
        have h1 : (1 : ℝ) ≤ (q + 2 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) q]
        rw [one_mul, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
        calc (q + 2 : ℝ) ^ 2 * (q + 2 : ℝ) ^ 2 = (q + 2 : ℝ) ^ 4 := by ring
          _ ≤ (q + 2 : ℝ) ^ 2 * (q + 2 : ℝ) ^ 2 * (q + 2 : ℝ) ^ 6 := by
              nlinarith [pow_le_pow_right₀ h1 (show 0 ≤ 6 by omega),
                pow_pos (by positivity : (0 : ℝ) < q + 2) 4])
    have hraw := isBigO_norm_mul' (isBigO_norm_add' h1 h2) hG_inv
    exact hraw.mono (C := 1) (Eventually.of_forall fun (q : ℕ) ↦ by
      have hq : (q + 2 : ℝ) ≠ 0 := by positivity
      rw [one_mul, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
      exact le_of_eq (by field_simp [hq]))
  have hdecomp_wp : WithProbTendstoOne (fun _ ↦ rademacherArrayMeasure) atTop
      fun q ω ↦ E q ω = W q * EW q ω + Eη q ω :=
    hQ_good.mono (Eventually.of_forall fun q ω ⟨hk_r, hd_r, hG_pd, hQdet, _, _⟩ ↦ by
      dsimp only [E, EW, Eη, M₁, v₁, M₂, v₂, Mη]
      exact wCe_remainder_decomp_wp (U_r q ω) (d_r q ω) (hU_r q ω) hk_r hd_r hG_pd hQdet)
  have hWEW_sq : IsBigOInProb (fun _ ↦ rademacherArrayMeasure) atTop
      (fun q ω ↦ (4 : ℝ) * (‖W q‖ * ‖EW q ω‖) ^ 2) (fun q ↦ (q + 2 : ℝ) ^ 25) := by
    have hraw := ((wCe_W_isBigO.mul hEW_bigO).pow 2).smul (4 : ℝ)
    exact hraw.mono (C := 1) (Eventually.of_forall fun (q : ℕ) ↦ by
      have hq : (q + 2 : ℝ) ≠ 0 := by positivity
      rw [one_mul, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity), mul_pow,
        mul_pow, Real.sq_sqrt (by positivity)]
      exact le_of_eq (by field_simp [hq]))
  have hEη_sq : IsBigOInProb (fun _ ↦ rademacherArrayMeasure) atTop
      (fun q ω ↦ (2 * (k : ℝ)) * (‖Mη q ω‖ * ‖v₂ q ω‖) ^ 2) (fun q ↦ (q + 2 : ℝ) ^ 25) := by
    have hraw := ((hMη_bigO.mul hv2_bigO).pow 2).smul (2 * (k : ℝ))
    exact hraw.mono (C := 1) (Eventually.of_forall fun (q : ℕ) ↦ by
      have h1q : (1 : ℝ) ≤ (q + 2 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) q]
      have hq : (q + 2 : ℝ) ≠ 0 := by positivity
      rw [one_mul, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity), mul_pow]
      have h4 : (((q + 2 : ℝ) ^ 6)⁻¹) ^ 2 * ((q + 2 : ℝ) ^ 8) ^ 2 = (q + 2 : ℝ) ^ 4 := by
        field_simp [hq]
      rw [h4]; exact pow_le_pow_right₀ h1q (by omega))
  refine isBigO_of_le_wp (hdecomp_wp.mono (Eventually.of_forall fun q ω hE_eq ↦ ?_))
    (hWEW_sq.add hEη_sq)
  have hle : frobNormSq (E q ω) ≤
      (4 : ℝ) * (‖W q‖ * ‖EW q ω‖) ^ 2 + (2 * (k : ℝ)) * (‖Mη q ω‖ * ‖v₂ q ω‖) ^ 2 := by
    rw [hE_eq]
    have h1 : frobNormSq (W q * EW q ω) ≤ (2 : ℝ) * (‖W q‖ * ‖EW q ω‖) ^ 2 :=
      frobNormSq_mul_le_card_inner' _ _
    have h2 : frobNormSq (Mη q ω * v₂ q ω) ≤ (k : ℝ) * (‖Mη q ω‖ * ‖v₂ q ω‖) ^ 2 :=
      frobNormSq_mul_le_card_inner' _ _
    calc frobNormSq (W q * EW q ω + Eη q ω)
        ≤ 2 * frobNormSq (W q * EW q ω) + 2 * frobNormSq (Mη q ω * v₂ q ω) :=
          frobNormSq_add_le _ _
      _ ≤ 2 * ((2 : ℝ) * (‖W q‖ * ‖EW q ω‖) ^ 2) +
            2 * ((k : ℝ) * (‖Mη q ω‖ * ‖v₂ q ω‖) ^ 2) := by linarith
      _ = _ := by ring
  rw [abs_of_nonneg (frobNormSq_nonneg _), abs_of_nonneg (by positivity)]
  exact hle

/-- For `k ∈ {1, 2}`, the PRPS remainder `|frobNormSq (est k) - frobNormSq (lead k)|` is
`o_P((q + 2)^33)` (faster than `o_P(‖W‖² n) = o_P((q + 2)^37)`). -/
theorem wCe_frobNormSq_est_sub_lead_isLittleO {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 2)
    (U_r : ∀ q, RademacherArraySpace →
      Matrix (Fin (wCeMpa q + wCeMrr q)) (Fin (wCeMpa q + wCeMrr q)) ℝ)
    (d_r : ∀ q, RademacherArraySpace → Fin (wCeMpa q + wCeMrr q) → ℝ)
    (hU_r : ∀ q ω, IsRuvEigendecomp
      (repPerp (prpsMr (wCeMpr q) (wCeMrrMat q)) *
        firstRows (prpsStack (wCeAa q) (wCeY0 q ω)) *
        (firstRows (prpsStack (wCeAa q) (wCeY0 q ω)))ᵀ *
        repPerp (prpsMr (wCeMpr q) (wCeMrrMat q)))
      (U_r q ω) (d_r q ω)) :
    let U := fun q ω ↦ blockDiag (U_r q ω) (1 : Matrix (Fin (wCeSnr q)) (Fin (wCeSnr q)) ℝ)
    let W := wCeW
    let W_r := fun q ↦ firstRows (W q)
    let Y := fun q ω ↦ prpsStack (wCeAa q) (wCeY0 q ω)
    let B_r := fun q ω ↦ (safeFirstCols (U_r q ω) k)ᵀ * W_r q
    let α_c := fun q ω ↦ negControlSubmatrix (wCeNc_le_N q) (wCeAlpha q ω)
    let A_c := fun q ω ↦ α_c q ω * (α_c q ω)ᵀ
    let G_r := fun q ω ↦ B_r q ω * A_c q ω * (B_r q ω)ᵀ
    let H_full := fun q ω ↦ W q * A_c q ω * (B_r q ω)ᵀ
    let lead := fun q ω ↦ H_full q ω * (G_r q ω)⁻¹ * B_r q ω * wCeAlpha q ω
    IsLittleOInProb (fun _ ↦ rademacherArrayMeasure) atTop
      (fun q ω ↦ |frobNormSq (ruvEstimate (wCeNc_le_N q) (U q ω) k (Y q ω)) -
        frobNormSq (lead q ω)|)
      (fun q ↦ (q + 2 : ℝ) ^ 33) := by
  dsimp only
  let W := wCeW; let W_r := fun q ↦ firstRows (W q)
  let Y := fun q ω ↦ prpsStack (wCeAa q) (wCeY0 q ω)
  let U := fun q ω ↦ blockDiag (U_r q ω) (1 : Matrix (Fin (wCeSnr q)) (Fin (wCeSnr q)) ℝ)
  let B_r := fun q ω ↦ (safeFirstCols (U_r q ω) k)ᵀ * W_r q
  let α_c := fun q ω ↦ negControlSubmatrix (wCeNc_le_N q) (wCeAlpha q ω)
  let A_c := fun q ω ↦ α_c q ω * (α_c q ω)ᵀ
  let G_r := fun q ω ↦ B_r q ω * A_c q ω * (B_r q ω)ᵀ
  let lead := fun q ω ↦ W q * A_c q ω * (B_r q ω)ᵀ * (G_r q ω)⁻¹ * B_r q ω * wCeAlpha q ω
  let E := fun q ω ↦ ruvEstimate (wCeNc_le_N q) (U q ω) k (Y q ω) - lead q ω
  obtain ⟨_, hG_inv⟩ := wCe_prps_bounds hk1 hk2 U_r d_r hU_r
  obtain ⟨_, hB_bigO⟩ := wCe_B_r_isBigO U_r d_r hU_r
  have hBt_bigO : IsBigOInProb (fun _ ↦ rademacherArrayMeasure) atTop
      (fun q ω ↦ ‖(B_r q ω)ᵀ‖) (fun q ↦ (q + 2 : ℝ) ^ 6) := by
    simpa only [l2_opNorm_transpose] using hB_bigO
  obtain ⟨_, hAc_bigO⟩ := wCe_alpha_c_and_Ac_isBigO
  have hE_frob_sq : IsBigOInProb (fun _ ↦ rademacherArrayMeasure) atTop
      (fun q ω ↦ frobNormSq (E q ω)) (fun q ↦ (q + 2 : ℝ) ^ 25) :=
    wCe_E_frobNormSq_isBigO hk1 hk2 U_r d_r hU_r
  let K_lead := fun q ω ↦ A_c q ω * (B_r q ω)ᵀ * (G_r q ω)⁻¹ * B_r q ω * wCeAlpha q ω
  have hK_bigO : IsBigOInProb (fun _ ↦ rademacherArrayMeasure) atTop
      (fun q ω ↦ ‖K_lead q ω‖) (fun q ↦ (q + 2 : ℝ) ^ 2) := by
    have hraw := isBigO_norm_mul' (isBigO_norm_mul' (isBigO_norm_mul'
      (isBigO_norm_mul' hAc_bigO hBt_bigO) hG_inv) hB_bigO) wCe_alpha_isBigO
    exact hraw.mono (C := 1) (Eventually.of_forall fun (q : ℕ) ↦ by
      have hq : (q + 2 : ℝ) ≠ 0 := by positivity
      rw [one_mul, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
      exact le_of_eq (by field_simp [hq]))
  have hlead_frob_sq : IsBigOInProb (fun _ ↦ rademacherArrayMeasure) atTop
      (fun q ω ↦ frobNormSq (lead q ω)) (fun q ↦ (q + 2 : ℝ) ^ 37) := by
    have hWK_sq : IsBigOInProb (fun _ ↦ rademacherArrayMeasure) atTop
        (fun q ω ↦ (2 : ℝ) * (‖W q‖ * ‖K_lead q ω‖) ^ 2) (fun q ↦ (q + 2 : ℝ) ^ 37) := by
      have hraw := ((wCe_W_isBigO.mul hK_bigO).pow 2).smul (2 : ℝ)
      exact hraw.mono (C := 1) (Eventually.of_forall fun (q : ℕ) ↦ by
        rw [one_mul, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity),
          mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
        exact le_of_eq (by ring))
    refine hWK_sq.mono_le (C := 1) (Eventually.of_forall fun q ω ↦ ?_)
    rw [one_mul, abs_of_nonneg (frobNormSq_nonneg _), abs_of_nonneg (by positivity)]
    have hle : lead q ω = W q * K_lead q ω := by simp only [lead, K_lead, Matrix.mul_assoc]
    rw [hle]; exact frobNormSq_mul_le_card_inner' _ _
  have hlead_sqrt : IsBigOInProb (fun _ ↦ rademacherArrayMeasure) atTop
      (fun q ω ↦ Real.sqrt (frobNormSq (lead q ω)))
      (fun q ↦ (q + 2 : ℝ) ^ 18 * Real.sqrt (q + 2 : ℝ)) := by
    have hlead_sq : IsBigOInProb (fun _ ↦ rademacherArrayMeasure) atTop
        (fun q ω ↦ frobNormSq (lead q ω))
        (fun q ↦ ((q + 2 : ℝ) ^ 18 * Real.sqrt (q + 2 : ℝ)) ^ 2) :=
      hlead_frob_sq.mono (C := 1) (Eventually.of_forall fun (q : ℕ) ↦ by
        rw [one_mul, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity),
          mul_pow, Real.sq_sqrt (by positivity)]
        exact le_of_eq (by ring))
    exact isBigO_sqrt_of_sq' (Eventually.of_forall fun _ _ ↦ frobNormSq_nonneg _)
      (Eventually.of_forall fun q ↦ by positivity) hlead_sq
  have hE_sqrt : IsBigOInProb (fun _ ↦ rademacherArrayMeasure) atTop
      (fun q ω ↦ Real.sqrt (frobNormSq (E q ω)))
      (fun q ↦ (q + 2 : ℝ) ^ 12 * Real.sqrt (q + 2 : ℝ)) := by
    have hE_sq : IsBigOInProb (fun _ ↦ rademacherArrayMeasure) atTop
        (fun q ω ↦ frobNormSq (E q ω))
        (fun q ↦ ((q + 2 : ℝ) ^ 12 * Real.sqrt (q + 2 : ℝ)) ^ 2) :=
      hE_frob_sq.mono (C := 1) (Eventually.of_forall fun (q : ℕ) ↦ by
        rw [one_mul, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity),
          mul_pow, Real.sq_sqrt (by positivity)]
        exact le_of_eq (by ring))
    exact isBigO_sqrt_of_sq' (Eventually.of_forall fun _ _ ↦ frobNormSq_nonneg _)
      (Eventually.of_forall fun q ↦ by positivity) hE_sq
  have hcross_bigO : IsBigOInProb (fun _ ↦ rademacherArrayMeasure) atTop
      (fun q ω ↦ 2 * Real.sqrt (frobNormSq (lead q ω)) * Real.sqrt (frobNormSq (E q ω)))
      (fun q ↦ (q + 2 : ℝ) ^ 31) := by
    have hraw := ((hlead_sqrt.mul hE_sqrt).smul 2).congr_withProb
      (Y := fun q ω ↦ 2 * Real.sqrt (frobNormSq (lead q ω)) * Real.sqrt (frobNormSq (E q ω)))
      (WithProbTendstoOne.eventually_forall (Eventually.of_forall fun _ _ ↦ by ring))
    exact hraw.mono (C := 1) (Eventually.of_forall fun (q : ℕ) ↦ by
      rw [one_mul, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
      exact le_of_eq (calc
        ((q + 2 : ℝ) ^ 18 * Real.sqrt (q + 2 : ℝ)) *
            ((q + 2 : ℝ) ^ 12 * Real.sqrt (q + 2 : ℝ))
          = (q + 2 : ℝ) ^ 30 * (Real.sqrt (q + 2 : ℝ) * Real.sqrt (q + 2 : ℝ)) := by ring
        _ = (q + 2 : ℝ) ^ 30 * (q + 2 : ℝ) := by rw [Real.mul_self_sqrt (by positivity)]
        _ = (q + 2 : ℝ) ^ 31 := by ring))
  have hE_31 : IsBigOInProb (fun _ ↦ rademacherArrayMeasure) atTop
      (fun q ω ↦ frobNormSq (E q ω)) (fun q ↦ (q + 2 : ℝ) ^ 31) :=
    hE_frob_sq.mono (C := 1) (Eventually.of_forall fun (q : ℕ) ↦ by
      have h1 : (1 : ℝ) ≤ (q + 2 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) q]
      rw [one_mul, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
      exact pow_le_pow_right₀ h1 (by omega))
  have hinv2_tend0 : Tendsto (fun q : ℕ ↦ ((q + 2 : ℝ) ^ 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_mono (fun q : ℕ ↦ show (q : ℝ) ≤ (q + 2 : ℝ) ^ 2 by
      have h1 : (q : ℝ) ≤ q + 2 := by linarith
      exact h1.trans (le_self_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) q]) (by omega)))
      tendsto_natCast_atTop_atTop)
  have hbound_o : IsLittleOInProb (fun _ ↦ rademacherArrayMeasure) atTop
      (fun q ω ↦ 2 * Real.sqrt (frobNormSq (lead q ω)) * Real.sqrt (frobNormSq (E q ω)) +
        frobNormSq (E q ω)) (fun q ↦ (q + 2 : ℝ) ^ 33) := by
    have hraw : IsBigOInProb (fun _ ↦ rademacherArrayMeasure) atTop
        (fun q ω ↦ 2 * Real.sqrt (frobNormSq (lead q ω)) * Real.sqrt (frobNormSq (E q ω)) +
          frobNormSq (E q ω))
        (fun q ↦ ((q + 2 : ℝ) ^ 2)⁻¹ * (q + 2 : ℝ) ^ 33) :=
      (hcross_bigO.add hE_31).mono (C := 1) (Eventually.of_forall fun (q : ℕ) ↦ by
        have hq : (q + 2 : ℝ) ≠ 0 := by positivity
        rw [one_mul, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
        exact le_of_eq (by field_simp [hq]))
    exact IsBigOInProb.mul_tendsto_zero (a := fun q ↦ ((q + 2 : ℝ) ^ 2)⁻¹) hraw hinv2_tend0
  refine isLittleO_nn' hbound_o (Eventually.of_forall fun _ _ ↦ abs_nonneg _)
    (Eventually.of_forall fun q ω ↦ ?_)
  have hest : ruvEstimate (wCeNc_le_N q) (U q ω) k (Y q ω) = lead q ω + E q ω := by
    dsimp only [E]; abel
  rw [hest]; exact abs_frobNormSq_add_sub_le (lead q ω) (E q ω)

end TailAndOrderBounds

end Papers.arxiv_2310_01918
