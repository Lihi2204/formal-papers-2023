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

public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2310_01918.AlgebraicDecomp
public import Papers.arxiv_2310_01918.RandomMatrixOpNorm

import all Papers.arxiv_2310_01918.Model
import PaperLib.Probability.CentralLimitTheorem.MatrixSlutsky
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Theorem 1: Asymptotic RUV-III Consistency When `k = k₀` Is Known

Formalizes Section 2 (`Theorem 1` and heteroscedastic remark) and Section 6 (`Proof of Theorem 1`
and `1 ≤ k ≤ k₀` subspace, Gram, resolvent, and `T₁..T₄` bounds reused in Theorems 2–5) of
`aism.tex` (`arXiv:2310.01918v2`, repaired with `m / (λ_m n) → 0`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal Matrix MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2310_01918

section ModelAPI
private lemma negControlSubmatrix_eq {m n n_c : ℕ} (hnc : n_c ≤ n) (Y : Matrix (Fin m) (Fin n) ℝ) :
    negControlSubmatrix hnc Y = Matrix.of fun i j ↦ Y i ⟨j.1, lt_of_lt_of_le j.2 hnc⟩ := rfl
private lemma negControlSubmatrix_eq_submatrix {m n n_c : ℕ} (hnc : n_c ≤ n)
    (Y : Matrix (Fin m) (Fin n) ℝ) :
    negControlSubmatrix hnc Y =
      Y.submatrix id (fun j : Fin n_c ↦ ⟨j.1, lt_of_lt_of_le j.2 hnc⟩) := by
  ext; rfl
private lemma nonControlSubmatrix_eq {m n n_c : ℕ} (hnc : n_c ≤ n) (Y : Matrix (Fin m) (Fin n) ℝ) :
    nonControlSubmatrix hnc Y = Matrix.of fun i j ↦ Y i ⟨n_c + j.1, by omega⟩ := rfl
private lemma lambdaMinWithin_eq {m s k : ℕ} (hk : 0 < k) {M : Matrix (Fin m) (Fin s) ℝ}
    (hM : IsMappingMatrix M) (W : Matrix (Fin m) (Fin k) ℝ) : lambdaMinWithin hk hM W =
      let _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
      (posSemidef_transpose_mul_mul (repPerp_posSemidef hM) W).isHermitian.minEigenvalue := rfl
end ModelAPI

/-! ### 1. Estimator Wrappers and Ordered Eigenvalue Uniqueness -/
section WrappersAndUniqueness

/-- Totalized RUV-III unwanted-variation estimator `\hat{W}_{(k)} \hat{\alpha}_{(k)}` extended by
`0` when `k > m` so fixed-`k` and data-dependent `k̂` asymptotic results stay uniformly typed. -/
noncomputable def ruvEstimate {m n n_c : ℕ} (hnc : n_c ≤ n) (U : Matrix (Fin m) (Fin m) ℝ)
    (k : ℕ) (Y : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  if hk : k ≤ m then ruvWHat hnc U hk Y * ruvAlphaHat U hk Y else 0

theorem ruvEstimate_def {m n n_c : ℕ} (hnc : n_c ≤ n) (U : Matrix (Fin m) (Fin m) ℝ)
    (k : ℕ) (Y : Matrix (Fin m) (Fin n) ℝ) : ruvEstimate hnc U k Y =
      if hk : k ≤ m then ruvWHat hnc U hk Y * ruvAlphaHat U hk Y else 0 := by rfl

@[simp] theorem ruvEstimate_eq_of_le {m n n_c : ℕ} {hnc : n_c ≤ n} {U : Matrix (Fin m) (Fin m) ℝ}
    {k : ℕ} (hk : k ≤ m) {Y : Matrix (Fin m) (Fin n) ℝ} :
    ruvEstimate hnc U k Y = ruvWHat hnc U hk Y * ruvAlphaHat U hk Y := dite_eq_left hk

/-- Totalized leading-`k`-column submatrix `U_{(k)}`, matching `firstCols U hk` when `k ≤ m`. -/
def safeFirstCols {m : ℕ} (U : Matrix (Fin m) (Fin m) ℝ) (k : ℕ) :
    Matrix (Fin m) (Fin k) ℝ := if hk : k ≤ m then firstCols U hk else 0

theorem safeFirstCols_def {m : ℕ} (U : Matrix (Fin m) (Fin m) ℝ) (k : ℕ) :
    safeFirstCols U k = if hk : k ≤ m then firstCols U hk else 0 := by rfl

@[simp] theorem safeFirstCols_eq_of_le {m : ℕ} {U : Matrix (Fin m) (Fin m) ℝ} {k : ℕ}
    (hk : k ≤ m) : safeFirstCols U k = firstCols U hk := dite_eq_left hk

/-- Any ordered RUV eigendecomposition `IsRuvEigendecomp S U d` of a symmetric matrix `S` has
diagonal `d` equal to `hS.eigenvalues₀`. -/
theorem IsRuvEigendecomp.diag_eq_eigenvalues₀ {m : ℕ} {S U : Matrix (Fin m) (Fin m) ℝ}
    {d : Fin m → ℝ} (hS : S.IsHermitian) (hU : IsRuvEigendecomp S U d) :
    ∀ i : Fin m, d i = hS.eigenvalues₀ ⟨i.1, by simp⟩ := by
  have hchar : S.charpoly = (Matrix.diagonal d).charpoly := by
    rw [hU.2.2.2, Matrix.mul_assoc U, Matrix.charpoly_mul_comm, Matrix.mul_assoc,
      Matrix.isOrthonormalCols_iff.mp hU.1, Matrix.mul_one]
  have hroots : S.charpoly.roots = Multiset.map d Finset.univ.val := by
    rw [hchar, Matrix.charpoly_diagonal, Polynomial.roots_prod]
    · simp [Polynomial.roots_X_sub_C]
    · exact Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Polynomial.X_sub_C_ne_zero _
  have hsort : List.ofFn d = List.ofFn hS.eigenvalues₀ := by
    have h1 := hS.sort_roots_charpoly_eq_eigenvalues₀
    rw [hroots, Fin.univ_val_map, Multiset.map_coe, Multiset.coe_sort] at h1
    simp only [List.map_ofFn, Function.comp_def, RCLike.re_to_real] at h1
    rw [← h1]; symm; apply List.mergeSort_of_pairwise
    simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]; exact hU.2.2.1.sortedGE_ofFn
  intro i; have hget := congrArg (fun l : List ℝ ↦ l[i.1]?) hsort
  simp only [List.getElem?_ofFn, i.2, ↓reduceDIte, Fintype.card_fin, Option.some.injEq] at hget
  exact hget.trans (congrArg hS.eigenvalues₀ (Fin.ext rfl))

end WrappersAndUniqueness

section PrivateHelpers
private lemma l2_opNorm_safeFirstCols_le_one {m k : ℕ} {S U : Matrix (Fin m) (Fin m) ℝ}
    {d : Fin m → ℝ} (hU : IsRuvEigendecomp S U d) : ‖safeFirstCols U k‖ ≤ 1 := by
  by_cases hk : k ≤ m
  · rw [safeFirstCols_eq_of_le hk, ← Matrix.spectralNorm_eq_l2OpNorm]
    exact (hU.isOrthonormalCols_firstCols hk).spectralNorm_le_one
  · simp [safeFirstCols, hk]
private lemma l2_opNorm_mul_mul_transpose_le {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℝ)
    (X : Matrix (Fin b) (Fin b) ℝ) : ‖A * X * Aᵀ‖ ≤ ‖A‖ ^ 2 * ‖X‖ :=
  ((l2_opNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (l2_opNorm_mul_le _ _)
    (norm_nonneg _))).trans_eq (by rw [l2_opNorm_transpose]; ring)
private lemma l2_opNorm_conj_le_of_le_one {m k : ℕ} {U : Matrix (Fin m) (Fin k) ℝ}
    (hU : ‖U‖ ≤ 1) (A : Matrix (Fin m) (Fin m) ℝ) : ‖Uᵀ * A * U‖ ≤ ‖A‖ := by
  have h := l2_opNorm_mul_mul_transpose_le Uᵀ A
  rw [Matrix.transpose_transpose, l2_opNorm_transpose] at h
  exact h.trans (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hU))
private lemma isUnit_one_add_and_inv_norm_le {k : ℕ} {X : Matrix (Fin k) (Fin k) ℝ}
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
private lemma frobNormSq_mul_le_card_inner {m k n : ℕ} (A : Matrix (Fin m) (Fin k) ℝ)
    (C : Matrix (Fin k) (Fin n) ℝ) : frobNormSq (A * C) ≤ (k : ℝ) * (‖A‖ * ‖C‖) ^ 2 := by
  have hC := frobNormSq_le_card_rows_mul_sq_l2_opNorm C; rw [Fintype.card_fin] at hC
  exact (frobNormSq_mul_le_sq_l2_opNorm_mul A C).trans
    ((mul_le_mul_of_nonneg_left hC (sq_nonneg _)).trans_eq (by ring))
private lemma smul_inv_smul_sub_mul {a b c d : ℕ} {t : ℝ} (ht : t ≠ 0)
    (A : Matrix (Fin a) (Fin b) ℝ) (B C : Matrix (Fin b) (Fin c) ℝ) (D : Matrix (Fin c) (Fin d) ℝ) :
    t • (A * (t⁻¹ • B - C) * D) = A * B * D - t • (A * C * D) := by
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, smul_sub, smul_smul,
    mul_inv_cancel₀ ht, one_smul]
private lemma inv_smul_pos {k : ℕ} {c : ℝ} (hc : 0 < c) {A : Matrix (Fin k) (Fin k) ℝ}
    (hA : IsUnit A.det) : (c • A)⁻¹ = c⁻¹ • A⁻¹ := Matrix.inv_eq_left_inv (by
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hc.ne', one_smul,
    Matrix.nonsing_inv_mul _ hA])
private lemma negControlSubmatrix_Y_eq {m s p n n_c k₀ : ℕ} (hnc : n_c ≤ n)
    {Y ε : Matrix (Fin m) (Fin n) ℝ} {mu : Matrix (Fin 1) (Fin n) ℝ}
    {M : Matrix (Fin m) (Fin s) ℝ} {X : Matrix (Fin s) (Fin p) ℝ} {beta : Matrix (Fin p) (Fin n) ℝ}
    {W : Matrix (Fin m) (Fin k₀) ℝ} {α : Matrix (Fin k₀) (Fin n) ℝ}
    (hY : Y = onesCol m * mu + M * X * beta + W * α + ε)
    (hβ : negControlSubmatrix hnc beta = 0) : negControlSubmatrix hnc Y =
      onesCol m * negControlSubmatrix hnc mu + W * negControlSubmatrix hnc α +
        negControlSubmatrix hnc ε := by
  ext i j
  have hβj : ∀ r : Fin p, beta r ⟨j.1, lt_of_lt_of_le j.2 hnc⟩ = 0 := fun r ↦ by
    simpa [negControlSubmatrix_eq] using congrFun (congrFun hβ r) j
  simp [negControlSubmatrix_eq, hY, Matrix.mul_apply, hβj]

section ProbHelpers
variable {ι : Type*} {Ω : ι → Type*} [∀ q, MeasurableSpace (Ω q)]
  {μ : ∀ q, Measure (Ω q)} {l : Filter ι} {a b c : ι → ℕ}
section
variable [∀ q, IsFiniteMeasure (μ q)]
private lemma isBigO_of_wp_le {C : ℝ} {X : ∀ q, Ω q → ℝ} {r : ι → ℝ}
    (h : WithProbTendstoOne μ l fun q ω ↦ |X q ω| ≤ C * |r q|) : IsBigOInProb μ l X r := by
  rw [isBigOInProb_def]; intro _ε hε; refine ⟨max C 0 + 1, by positivity, ?_⟩
  filter_upwards [((withProbTendstoOne_def μ l _).mp h).eventually (gt_mem_nhds hε)] with q hq
  exact le_trans (measureReal_mono fun ω hω ↦ not_le_of_gt (lt_of_le_of_lt
    (mul_le_mul_of_nonneg_right ((le_max_left C 0).trans (by linarith)) (abs_nonneg _)) hω)) hq.le
private lemma isLittleO_of_le_wp {X Y : ∀ q, Ω q → ℝ} {r : ι → ℝ}
    (hXY : WithProbTendstoOne μ l fun q ω ↦ |Y q ω| ≤ |X q ω|)
    (hX : IsLittleOInProb μ l X r) : IsLittleOInProb μ l Y r := by
  rw [isLittleOInProb_def] at hX ⊢; rw [withProbTendstoOne_def] at hXY; intro δ hδ
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg)
    (Eventually.of_forall fun q ↦ (measureReal_mono (μ := μ q) (fun ω hω ↦
      (em (|Y q ω| ≤ |X q ω|)).elim (fun hle ↦ Or.inl (lt_of_lt_of_le hω hle)) Or.inr)
      (measure_ne_top _ _)).trans (measureReal_union_le _ _))
    (by simpa only [zero_add] using (hX δ hδ).add hXY)
private lemma isLittleO_sqrt_of_sq {X : ∀ q, Ω q → ℝ} {r : ι → ℝ}
    (hXn : ∀ᶠ q in l, ∀ ω, 0 ≤ X q ω) (hrn : ∀ᶠ q in l, 0 ≤ r q)
    (hX : IsLittleOInProb μ l X (fun q ↦ r q ^ 2)) :
    IsLittleOInProb μ l (fun q ω ↦ Real.sqrt (X q ω)) r := by
  rw [isLittleOInProb_def] at hX ⊢; intro δ hδ
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    (hX (δ ^ 2) (sq_pos_of_pos hδ))
  filter_upwards [hXn, hrn] with q hqX hqr; refine measureReal_mono fun ω hω ↦ ?_
  have h1 : δ * r q < Real.sqrt (X q ω) := by
    simpa [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg hqr] using hω
  have h2 := pow_lt_pow_left₀ h1 (mul_nonneg hδ.le hqr) (by norm_num : 2 ≠ 0)
  rw [mul_pow, Real.sq_sqrt (hqX ω)] at h2
  simpa [abs_of_nonneg (hqX ω), abs_of_nonneg (sq_nonneg (r q))] using h2
private lemma isBigO_nn {X Y : ∀ q, Ω q → ℝ} {r : ι → ℝ} (hX : IsBigOInProb μ l X r)
    (hYn : ∀ᶠ q in l, ∀ ω, 0 ≤ Y q ω) (hYX : ∀ᶠ q in l, ∀ ω, Y q ω ≤ X q ω) :
    IsBigOInProb μ l Y r := hX.mono_le (C := 1) (by
  filter_upwards [hYn, hYX] with q h1 h2 ω
  rw [one_mul, abs_of_nonneg (h1 ω), abs_of_nonneg ((h1 ω).trans (h2 ω))]; exact h2 ω)
private lemma isLittleO_nn {X Y : ∀ q, Ω q → ℝ} {r : ι → ℝ} (hX : IsLittleOInProb μ l X r)
    (hYn : ∀ᶠ q in l, ∀ ω, 0 ≤ Y q ω) (hYX : ∀ᶠ q in l, ∀ ω, Y q ω ≤ X q ω) :
    IsLittleOInProb μ l Y r := hX.mono_le (C := 1) (by
  filter_upwards [hYn, hYX] with q h1 h2 ω
  rw [one_mul, abs_of_nonneg (h1 ω), abs_of_nonneg ((h1 ω).trans (h2 ω))]; exact h2 ω)
private lemma isBigO_norm_mul {A : ∀ q, Ω q → Matrix (Fin (a q)) (Fin (b q)) ℝ}
    {B : ∀ q, Ω q → Matrix (Fin (b q)) (Fin (c q)) ℝ} {r s : ι → ℝ}
    (hA : IsBigOInProb μ l (fun q ω ↦ ‖A q ω‖) r) (hB : IsBigOInProb μ l (fun q ω ↦ ‖B q ω‖) s) :
    IsBigOInProb μ l (fun q ω ↦ ‖A q ω * B q ω‖) (fun q ↦ r q * s q) :=
  isBigO_nn (hA.mul hB) (Eventually.of_forall fun _ _ ↦ norm_nonneg _)
    (Eventually.of_forall fun _ _ ↦ l2_opNorm_mul_le _ _)
private lemma isBigO_norm_mul_littleO {A : ∀ q, Ω q → Matrix (Fin (a q)) (Fin (b q)) ℝ}
    {B : ∀ q, Ω q → Matrix (Fin (b q)) (Fin (c q)) ℝ} {r s : ι → ℝ}
    (hA : IsBigOInProb μ l (fun q ω ↦ ‖A q ω‖) r)
    (hB : IsLittleOInProb μ l (fun q ω ↦ ‖B q ω‖) s) :
    IsLittleOInProb μ l (fun q ω ↦ ‖A q ω * B q ω‖) (fun q ↦ r q * s q) :=
  isLittleO_nn (hA.mul_isLittleOInProb hB) (Eventually.of_forall fun _ _ ↦ norm_nonneg _)
    (Eventually.of_forall fun _ _ ↦ l2_opNorm_mul_le _ _)
private lemma isLittleO_norm_mul_bigO {A : ∀ q, Ω q → Matrix (Fin (a q)) (Fin (b q)) ℝ}
    {B : ∀ q, Ω q → Matrix (Fin (b q)) (Fin (c q)) ℝ} {r s : ι → ℝ}
    (hA : IsLittleOInProb μ l (fun q ω ↦ ‖A q ω‖) r)
    (hB : IsBigOInProb μ l (fun q ω ↦ ‖B q ω‖) s) :
    IsLittleOInProb μ l (fun q ω ↦ ‖A q ω * B q ω‖) (fun q ↦ r q * s q) :=
  isLittleO_nn (hA.mul_isBigOInProb hB) (Eventually.of_forall fun _ _ ↦ norm_nonneg _)
    (Eventually.of_forall fun _ _ ↦ l2_opNorm_mul_le _ _)
private lemma isBigO_norm_mul_sqrt {A : ∀ q, Ω q → Matrix (Fin (a q)) (Fin (b q)) ℝ}
    {B : ∀ q, Ω q → Matrix (Fin (b q)) (Fin (c q)) ℝ} {u v : ι → ℝ} (hu : ∀ᶠ q in l, 0 ≤ u q)
    (hA : IsBigOInProb μ l (fun q ω ↦ ‖A q ω‖) (fun q ↦ Real.sqrt (u q)))
    (hB : IsBigOInProb μ l (fun q ω ↦ ‖B q ω‖) (fun q ↦ Real.sqrt (v q))) :
    IsBigOInProb μ l (fun q ω ↦ ‖A q ω * B q ω‖) (fun q ↦ Real.sqrt (u q * v q)) :=
  (isBigO_norm_mul hA hB).mono (C := 1) (hu.mono fun _ hq ↦ by
    rw [one_mul, abs_of_nonneg (Real.sqrt_nonneg _),
      abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)), Real.sqrt_mul hq])
private lemma isLittleO_norm_mul_inv {A : ∀ q, Ω q → Matrix (Fin (a q)) (Fin (b q)) ℝ}
    {B : ∀ q, Ω q → Matrix (Fin (b q)) (Fin (c q)) ℝ} {r : ι → ℝ} (hr : ∀ᶠ q in l, r q ≠ 0)
    (hA : IsLittleOInProb μ l (fun q ω ↦ ‖A q ω‖) r)
    (hB : IsBigOInProb μ l (fun q ω ↦ ‖B q ω‖) (fun q ↦ (r q)⁻¹)) :
    IsLittleOInProb μ l (fun q ω ↦ ‖A q ω * B q ω‖) (fun _ ↦ 1) :=
  (isLittleO_norm_mul_bigO hA hB).mono (C := 1) (hr.mono fun _ hq ↦ by
    rw [one_mul, abs_mul, abs_inv, mul_inv_cancel₀ (abs_ne_zero.mpr hq), abs_one])
private lemma isLittleO_norm_add {A B : ∀ q, Ω q → Matrix (Fin (a q)) (Fin (b q)) ℝ} {r : ι → ℝ}
    (hA : IsLittleOInProb μ l (fun q ω ↦ ‖A q ω‖) r)
    (hB : IsLittleOInProb μ l (fun q ω ↦ ‖B q ω‖) r) :
    IsLittleOInProb μ l (fun q ω ↦ ‖A q ω + B q ω‖) r :=
  isLittleO_nn (hA.add hB) (Eventually.of_forall fun _ _ ↦ norm_nonneg _)
    (Eventually.of_forall fun _ _ ↦ norm_add_le _ _)
private lemma isLittleO_sqrt_sq {X : ∀ q, Ω q → ℝ} {r : ι → ℝ} (hr : ∀ᶠ q in l, 0 ≤ r q)
    (hX : IsLittleOInProb μ l X (fun q ↦ Real.sqrt (r q) * Real.sqrt (r q))) :
    IsLittleOInProb μ l X r := hX.mono (C := 1) (hr.mono fun _ hq ↦ by
  rw [one_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), Real.mul_self_sqrt hq,
    abs_of_nonneg hq])
private lemma norm_W_eventually_le_sqrt {k₀ : ℕ} (hk₀ : 0 < k₀) {m s : ι → ℕ}
    {M : ∀ q, Matrix (Fin (m q)) (Fin (s q)) ℝ} (hM : ∀ q, IsMappingMatrix (M q))
    {W : ∀ q, Matrix (Fin (m q)) (Fin k₀) ℝ} (hW_cond1 : ∃ C_W > 0, ∀ᶠ q in l,
      lambdaMaxTotal hk₀ (W q) ≤ C_W * lambdaMinWithin hk₀ (hM q) (W q)) :
    ∃ C_W > 0, ∀ᶠ q in l,
      ‖W q‖ ≤ Real.sqrt C_W * Real.sqrt (lambdaMinWithin hk₀ (hM q) (W q)) := by
  obtain ⟨C_W, hCW_pos, hCW⟩ := hW_cond1; refine ⟨C_W, hCW_pos, hCW.mono fun q hq ↦ ?_⟩
  rw [lambdaMaxTotal_eq_sq_l2_opNorm] at hq
  exact (Real.sqrt_sq (norm_nonneg _)).symm.le.trans
    ((Real.sqrt_le_sqrt hq).trans_eq (Real.sqrt_mul hCW_pos.le _))
end
private lemma sampleCov_sub_isLittleOInProb [∀ q, IsProbabilityMeasure (μ q)] {d : ℕ}
    {n : ι → ℕ} {α : ∀ q, Ω q → Matrix (Fin d) (Fin (n q)) ℝ} {Sigma : Matrix (Fin d) (Fin d) ℝ}
    {M₄ : ℝ} (hn : Tendsto n l atTop)
    (hα : ∀ᶠ q in l, IsZeroMeanCovFourthMomentCols (α q) (μ q) Sigma M₄) :
    IsLittleOInProb μ l (fun q ω ↦ ‖(n q : ℝ)⁻¹ • (α q ω * (α q ω)ᵀ) - Sigma‖) (fun _ ↦ 1) :=
  ((sampleCov_sub_isBigOInProb (hn.eventually (eventually_gt_atTop 0)) hα).mono (C := 1)
    (s := fun q ↦ (Real.sqrt (n q : ℝ))⁻¹ * 1) (Eventually.of_forall fun _ ↦ by simp))
    |>.mul_tendsto_zero (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
      (tendsto_natCast_atTop_atTop.comp hn)))
private lemma nc_tendsto {n n_c : ι → ℕ}
    (hnc_pos : ∃ c_nc > 0, ∀ᶠ q in l, c_nc * (n q : ℝ) ≤ (n_c q : ℝ))
    (hn : Tendsto n l atTop) : Tendsto n_c l atTop :=
  let ⟨c_nc, hcnc_pos, hcnc_ev⟩ := hnc_pos
  tendsto_atTop.mpr fun b ↦ by
    filter_upwards [hcnc_ev, hn.eventually (eventually_gt_atTop (Nat.ceil ((b : ℝ) / c_nc)))]
      with q hq1 hq2
    exact Nat.le_of_lt (Nat.cast_lt.mp (((div_lt_iff₀' hcnc_pos).mp
      ((Nat.le_ceil _).trans_lt (Nat.cast_lt.mpr hq2))).trans_le hq1))
end ProbHelpers
end PrivateHelpers

/-! ### 2. Signal Lower Bound and Noise Stochastic-Order Bridges -/
section SignalAndNoiseBounds

/-- Two-sided stochastic order for the signal `‖W α‖`: `‖W α‖ = O_P(√(λ_m n))` and
`√(λ_max(Σ) / 2) * √(λ_m n) ≤ ‖W α‖` with probability tending to `1`. -/
theorem opNorm_W_mul_alpha_bounds {ι : Type*} {Ω : ι → Type*} [∀ q, MeasurableSpace (Ω q)]
    {μ : ∀ q, Measure (Ω q)} [∀ q, IsProbabilityMeasure (μ q)] {l : Filter ι} {k₀ : ℕ}
    (hk₀ : 0 < k₀) {m s n : ι → ℕ} {M : ∀ q, Matrix (Fin (m q)) (Fin (s q)) ℝ}
    (hM : ∀ q, IsMappingMatrix (M q)) {W : ∀ q, Matrix (Fin (m q)) (Fin k₀) ℝ}
    {α : ∀ q, Ω q → Matrix (Fin k₀) (Fin (n q)) ℝ} {Sigma : Matrix (Fin k₀) (Fin k₀) ℝ}
    {M₄ : ℝ} (hn : Tendsto n l atTop) (hW_cond1 : ∃ C_W > 0, ∀ᶠ q in l,
      lambdaMaxTotal hk₀ (W q) ≤ C_W * lambdaMinWithin hk₀ (hM q) (W q))
    (hSigma : Sigma.PosDef) (hα : ∀ᶠ q in l, IsZeroMeanCovFourthMomentCols (α q) (μ q) Sigma M₄) :
    let _ : Nonempty (Fin k₀) := ⟨⟨0, hk₀⟩⟩
    IsBigOInProb μ l (fun q ω ↦ ‖W q * α q ω‖)
        (fun q ↦ Real.sqrt (lambdaMinWithin hk₀ (hM q) (W q) * (n q : ℝ))) ∧
      WithProbTendstoOne μ l fun q ω ↦ Real.sqrt (hSigma.isHermitian.maxEigenvalue / 2) *
        Real.sqrt (lambdaMinWithin hk₀ (hM q) (W q) * (n q : ℝ)) ≤ ‖W q * α q ω‖ := by
  let _ : Nonempty (Fin k₀) := ⟨⟨0, hk₀⟩⟩
  obtain ⟨C_W, hCW_pos, hW_ev⟩ := norm_W_eventually_le_sqrt hk₀ hM hW_cond1
  have hW_bigO : IsBigOInProb μ l (fun q _ ↦ ‖W q‖)
      (fun q ↦ Real.sqrt (lambdaMinWithin hk₀ (hM q) (W q))) :=
    isBigOInProb_of_le_const (C := Real.sqrt C_W) (hW_ev.mono fun q hq _ ↦ by
      simpa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)] using hq)
  have hS_max_pos : 0 < hSigma.isHermitian.maxEigenvalue :=
    lt_of_lt_of_le hSigma.minEigenvalue_pos hSigma.isHermitian.minEigenvalue_le_maxEigenvalue
  refine ⟨isBigO_norm_mul_sqrt
    (Eventually.of_forall fun q ↦ lambdaMinWithin_nonneg hk₀ (hM q) (W q))
    hW_bigO (norm_cols_isBigOInProb hα),
    ((sampleCov_sub_isLittleOInProb hn hα).withProbTendstoOne_le
    (div_pos hS_max_pos (by positivity : (0 : ℝ) < 2 * C_W))).mono ?_⟩
  filter_upwards [hn.eventually (eventually_gt_atTop 0), hW_ev] with q hnq hWq ω hcovq
  have hn_pos : (0 : ℝ) < n q := Nat.cast_pos.mpr hnq
  rcases Nat.eq_zero_or_pos (m q) with hm0 | hm_pos
  · have hW0 : W q = 0 := by ext i; exact Fin.elim0 (hm0 ▸ i)
    have hlam0 : lambdaMinWithin hk₀ (hM q) (W q) = 0 := by
      rw [lambdaMinWithin_eq, hW0]; simp [Matrix.zero_mul, Matrix.mul_zero]
    rw [hlam0, hW0]; simp
  · let _ : Nonempty (Fin (m q)) := ⟨⟨0, hm_pos⟩⟩
    let lam_m := lambdaMinWithin hk₀ (hM q) (W q)
    have hWSW_ge : lam_m * hSigma.isHermitian.maxEigenvalue ≤ ‖W q * Sigma * (W q)ᵀ‖ := by
      have h1 := minEigenvalue_repPerp_le_minEigenvalue hk₀ (hM q) (W q)
      have h2 := minEigenvalue_mul_maxEigenvalue_le_maxEigenvalue_mul_mul_transpose
        hm_pos hk₀ (W q) hSigma
      dsimp only at h1 h2
      rw [← (posSemidef_mul_mul_transpose hSigma.posSemidef (W q)).l2_opNorm_eq_maxEigenvalue]
        at h2
      exact (mul_le_mul_of_nonneg_right h1 hS_max_pos.le).trans h2
    have hW_sq : ‖W q‖ ^ 2 ≤ C_W * lam_m := (pow_le_pow_left₀ (norm_nonneg _) hWq 2).trans_eq
      (by rw [mul_pow, Real.sq_sqrt hCW_pos.le,
        Real.sq_sqrt (lambdaMinWithin_nonneg hk₀ (hM q) (W q))])
    have hcov' : ‖(n q : ℝ)⁻¹ • (α q ω * (α q ω)ᵀ) - Sigma‖ ≤
        hSigma.isHermitian.maxEigenvalue / (2 * C_W) := by
      simpa [abs_of_nonneg (norm_nonneg _)] using hcovq
    have hrem_le : ‖(n q : ℝ) • (W q * ((n q : ℝ)⁻¹ • (α q ω * (α q ω)ᵀ) - Sigma) * (W q)ᵀ)‖ ≤
        (n q : ℝ) * (lam_m * (hSigma.isHermitian.maxEigenvalue / 2)) := by
      have hlam_nn : 0 ≤ lam_m := lambdaMinWithin_nonneg hk₀ (hM q) (W q)
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hn_pos]
      exact (mul_le_mul_of_nonneg_left ((l2_opNorm_mul_mul_transpose_le _ _).trans
        (mul_le_mul hW_sq hcov' (norm_nonneg _) (by positivity))) hn_pos.le).trans_eq
        (by field_simp [hCW_pos.ne'])
    have hsq_ge : (hSigma.isHermitian.maxEigenvalue / 2) * (lam_m * (n q : ℝ)) ≤
        ‖W q * α q ω‖ ^ 2 := by
      rw [← l2_opNorm_mul_transpose_self, show W q * α q ω * (W q * α q ω)ᵀ =
        (n q : ℝ) • (W q * Sigma * (W q)ᵀ) + (n q : ℝ) • (W q *
          ((n q : ℝ)⁻¹ • (α q ω * (α q ω)ᵀ) - Sigma) * (W q)ᵀ) by
        rw [smul_inv_smul_sub_mul hn_pos.ne', Matrix.transpose_mul]; simp [Matrix.mul_assoc]]
      have htri := norm_sub_norm_le ((n q : ℝ) • (W q * Sigma * (W q)ᵀ))
        (-((n q : ℝ) • (W q * ((n q : ℝ)⁻¹ • (α q ω * (α q ω)ᵀ) - Sigma) * (W q)ᵀ)))
      rw [sub_neg_eq_add, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hn_pos] at htri
      linarith [mul_le_mul_of_nonneg_left hWSW_ge hn_pos.le]
    calc Real.sqrt (hSigma.isHermitian.maxEigenvalue / 2) * Real.sqrt (lam_m * (n q : ℝ))
        = Real.sqrt ((hSigma.isHermitian.maxEigenvalue / 2) * (lam_m * (n q : ℝ))) :=
          (Real.sqrt_mul (by positivity) _).symm
      _ ≤ Real.sqrt (‖W q * α q ω‖ ^ 2) := Real.sqrt_le_sqrt hsq_ge
      _ = ‖W q * α q ω‖ := Real.sqrt_sq (norm_nonneg _)

/-- General two-sided stochastic order for `‖W α‖` without assuming `λ_M(W) ≤ C_W λ_m(W)`:
`‖W α‖ = O_P(‖W‖ √n)` and `√(λ_min(Σ) / 2) * ‖W‖ √n ≤ ‖W α‖` w.p. → `1`. -/
theorem opNorm_W_mul_alpha_bounds_general {ι : Type*} {Ω : ι → Type*}
    [∀ q, MeasurableSpace (Ω q)] {μ : ∀ q, Measure (Ω q)} [∀ q, IsProbabilityMeasure (μ q)]
    {l : Filter ι} {k₀ : ℕ} (hk₀ : 0 < k₀) {m n : ι → ℕ}
    {W : ∀ q, Matrix (Fin (m q)) (Fin k₀) ℝ}
    {α : ∀ q, Ω q → Matrix (Fin k₀) (Fin (n q)) ℝ}
    {Sigma : Matrix (Fin k₀) (Fin k₀) ℝ} {M₄ : ℝ} (hn : Tendsto n l atTop)
    (hSigma : Sigma.PosDef)
    (hα : ∀ᶠ q in l, IsZeroMeanCovFourthMomentCols (α q) (μ q) Sigma M₄) :
    let _ : Nonempty (Fin k₀) := ⟨⟨0, hk₀⟩⟩
    IsBigOInProb μ l (fun q ω ↦ ‖W q * α q ω‖)
        (fun q ↦ ‖W q‖ * Real.sqrt (n q : ℝ)) ∧
      WithProbTendstoOne μ l fun q ω ↦ Real.sqrt (hSigma.isHermitian.minEigenvalue / 2) *
        (‖W q‖ * Real.sqrt (n q : ℝ)) ≤ ‖W q * α q ω‖ := by
  let _ : Nonempty (Fin k₀) := ⟨⟨0, hk₀⟩⟩
  let smin := hSigma.isHermitian.minEigenvalue
  have hsmin_pos : 0 < smin := hSigma.minEigenvalue_pos
  have hW_bigO : IsBigOInProb μ l (fun q _ ↦ ‖W q‖) (fun q ↦ ‖W q‖) :=
    isBigOInProb_of_le_const (C := 1) (Eventually.of_forall fun _ _ ↦ by rw [one_mul])
  refine ⟨isBigO_norm_mul hW_bigO (norm_cols_isBigOInProb hα),
    ((sampleCov_sub_isLittleOInProb hn hα).withProbTendstoOne_le (half_pos hsmin_pos)).mono ?_⟩
  filter_upwards [hn.eventually (eventually_gt_atTop 0)] with q hnq ω hcovq
  have hn_pos : (0 : ℝ) < n q := Nat.cast_pos.mpr hnq
  have hdiff_psd : (W q * Sigma * (W q)ᵀ - smin • (W q * (W q)ᵀ)).PosSemidef := by
    have hsub := posSemidef_mul_mul_transpose
      (posSemidef_sub_minEigenvalue_smul_one hSigma.isHermitian) (W q)
    simpa only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
      using hsub
  have hWSW_ge : smin * ‖W q‖ ^ 2 ≤ ‖W q * Sigma * (W q)ᵀ‖ := by
    have hle := l2_opNorm_le_of_posSemidef_sub
      ((posSemidef_mul_transpose (W q)).smul hsmin_pos.le) hdiff_psd
    rwa [norm_smul, Real.norm_eq_abs, abs_of_pos hsmin_pos, l2_opNorm_mul_transpose_self] at hle
  have hcov' : ‖(n q : ℝ)⁻¹ • (α q ω * (α q ω)ᵀ) - Sigma‖ ≤ smin / 2 := by
    simpa [abs_of_nonneg (norm_nonneg _)] using hcovq
  have hrem_le : ‖(n q : ℝ) • (W q * ((n q : ℝ)⁻¹ • (α q ω * (α q ω)ᵀ) - Sigma) * (W q)ᵀ)‖ ≤
      (n q : ℝ) * (‖W q‖ ^ 2 * (smin / 2)) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hn_pos]
    exact mul_le_mul_of_nonneg_left ((l2_opNorm_mul_mul_transpose_le _ _).trans
      (mul_le_mul_of_nonneg_left hcov' (sq_nonneg _))) hn_pos.le
  have hsq_ge : (smin / 2) * (‖W q‖ ^ 2 * (n q : ℝ)) ≤ ‖W q * α q ω‖ ^ 2 := by
    rw [← l2_opNorm_mul_transpose_self (W q * α q ω), show W q * α q ω * (W q * α q ω)ᵀ =
      (n q : ℝ) • (W q * Sigma * (W q)ᵀ) + (n q : ℝ) • (W q *
        ((n q : ℝ)⁻¹ • (α q ω * (α q ω)ᵀ) - Sigma) * (W q)ᵀ) by
      rw [smul_inv_smul_sub_mul hn_pos.ne', Matrix.transpose_mul]; simp [Matrix.mul_assoc]]
    have htri := norm_sub_norm_le ((n q : ℝ) • (W q * Sigma * (W q)ᵀ))
      (-((n q : ℝ) • (W q * ((n q : ℝ)⁻¹ • (α q ω * (α q ω)ᵀ) - Sigma) * (W q)ᵀ)))
    rw [sub_neg_eq_add, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hn_pos] at htri
    linarith [mul_le_mul_of_nonneg_left hWSW_ge hn_pos.le]
  calc Real.sqrt (smin / 2) * (‖W q‖ * Real.sqrt (n q : ℝ))
      = Real.sqrt ((smin / 2) * (‖W q‖ ^ 2 * (n q : ℝ))) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (sq_nonneg _),
          Real.sqrt_sq (norm_nonneg _)]
    _ ≤ Real.sqrt (‖W q * α q ω‖ ^ 2) := Real.sqrt_le_sqrt hsq_ge
    _ = ‖W q * α q ω‖ := Real.sqrt_sq (norm_nonneg _)

/-- Under Condition (III) with common mean-0 `L⁴` entry distribution `X₀`, `λ_m → ∞`, `n → ∞`,
and the repaired high-dimensional condition `m / (λ_m n) → 0`, `‖ε‖ = o_P(√(λ_m n))`. -/
theorem opNorm_eps_isLittleOInProb_of_iid {ι : Type*} {Ω : ι → Type*}
    [∀ q, MeasurableSpace (Ω q)] {μ : ∀ q, Measure (Ω q)} [∀ q, IsProbabilityMeasure (μ q)]
    {l : Filter ι} {k₀ : ℕ} (hk₀ : 0 < k₀) {m s n : ι → ℕ}
    {M : ∀ q, Matrix (Fin (m q)) (Fin (s q)) ℝ} (hM : ∀ q, IsMappingMatrix (M q))
    {W : ∀ q, Matrix (Fin (m q)) (Fin k₀) ℝ} {ε : ∀ q, Ω q → Matrix (Fin (m q)) (Fin (n q)) ℝ}
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ₀ : Measure Ω₀} [IsProbabilityMeasure μ₀]
    {X₀ : Ω₀ → ℝ} (hX₀_meas : AEStronglyMeasurable X₀ μ₀) (hX₀_mean : ∫ x, X₀ x ∂μ₀ = 0)
    (hX₀_int4 : Integrable (fun x ↦ (X₀ x) ^ 4) μ₀)
    (hε : ∀ᶠ q in l, IsIIDZeroMeanFourthMomentEntries (μ q) (ε q))
    (hε_id : ∀ᶠ q in l, ∀ i j, IdentDistrib (fun ω ↦ ε q ω i j) X₀ (μ q) μ₀)
    (hW_cond2 : Tendsto (fun q ↦ lambdaMinWithin hk₀ (hM q) (W q)) l atTop)
    (hn : Tendsto n l atTop) (hm_rate : Tendsto (fun q ↦ (m q : ℝ) /
      (lambdaMinWithin hk₀ (hM q) (W q) * (n q : ℝ))) l (𝓝 0)) :
    IsLittleOInProb μ l (fun q ω ↦ ‖ε q ω‖)
      (fun q ↦ Real.sqrt (lambdaMinWithin hk₀ (hM q) (W q) * (n q : ℝ))) := by
  have h0 := hm_rate.add (tendsto_inv_atTop_zero.comp hW_cond2); rw [add_zero] at h0
  refine IsBigOInProb.mul_tendsto_zero
    ((l2_opNorm_iid_isBigOInProb_sqrt_add hX₀_meas hX₀_mean hX₀_int4 hε hε_id).mono (C := 1) ?_)
    (by simpa only [Function.comp_def, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp h0)
  filter_upwards [hW_cond2.eventually (eventually_gt_atTop 0),
    hn.eventually (eventually_gt_atTop 0)] with q hlam hnq
  have hn_pos : (0 : ℝ) < n q := Nat.cast_pos.mpr hnq
  rw [one_mul, abs_of_nonneg (Real.sqrt_nonneg _),
    abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)),
    ← Real.sqrt_mul (by positivity)]
  exact Real.sqrt_le_sqrt (le_of_eq (by field_simp [hlam.ne', hn_pos.ne']))

/-- Heteroscedastic scaling preservation: if `‖ε‖ = o_P(r)` and `|τ q j| ≤ C_τ` eventually, then
`‖ε * diagonal τ‖ = o_P(r)` (`aism.tex` Section 2 unequal-variance remark). -/
theorem opNorm_eps_mul_diag_isLittleOInProb {ι : Type*} {Ω : ι → Type*}
    [∀ q, MeasurableSpace (Ω q)] {μ : ∀ q, Measure (Ω q)} [∀ q, IsFiniteMeasure (μ q)]
    {l : Filter ι} {m n : ι → ℕ} {ε : ∀ q, Ω q → Matrix (Fin (m q)) (Fin (n q)) ℝ}
    {τ : ∀ q, Fin (n q) → ℝ} {r : ι → ℝ} {C_τ : ℝ}
    (hε : IsLittleOInProb μ l (fun q ω ↦ ‖ε q ω‖) r) (hτ : ∀ᶠ q in l, ∀ j, |τ q j| ≤ C_τ) :
    IsLittleOInProb μ l (fun q ω ↦ ‖ε q ω * Matrix.diagonal (τ q)‖) r := by
  refine hε.mono_le (C := max C_τ 0) (hτ.mono fun q hq ω ↦ ?_)
  have hdiag : ‖Matrix.diagonal (τ q)‖ ≤ max C_τ 0 := by
    rw [Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg (le_max_right C_τ 0)).2 fun j ↦ (hq j).trans (le_max_left _ _)
  rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)]
  exact (l2_opNorm_mul_le _ _).trans ((mul_le_mul_of_nonneg_left hdiag (norm_nonneg _)).trans_eq
    (mul_comm _ _))

end SignalAndNoiseBounds

/-! ### 3. Eigenvalue, Subspace Gram, Resolvent, and `T₁..T₄` Bounds for `1 ≤ k ≤ k₀` -/
section CoreSubspaceBounds
variable {ι : Type*} {Ω : ι → Type*} [∀ q, MeasurableSpace (Ω q)] {μ : ∀ q, Measure (Ω q)}
  {l : Filter ι} {k₀ : ℕ} {m s p n n_c : ι → ℕ}
  {M : ∀ q, Matrix (Fin (m q)) (Fin (s q)) ℝ} {mu : ∀ q, Matrix (Fin 1) (Fin (n q)) ℝ}
  {X : ∀ q, Matrix (Fin (s q)) (Fin (p q)) ℝ} {beta : ∀ q, Matrix (Fin (p q)) (Fin (n q)) ℝ}
  {W : ∀ q, Matrix (Fin (m q)) (Fin k₀) ℝ} {α : ∀ q, Ω q → Matrix (Fin k₀) (Fin (n q)) ℝ}
  {ε Y : ∀ q, Ω q → Matrix (Fin (m q)) (Fin (n q)) ℝ}
  {U : ∀ q, Ω q → Matrix (Fin (m q)) (Fin (m q)) ℝ} {d : ∀ q, Ω q → Fin (m q) → ℝ}
  {Sigma : Matrix (Fin k₀) (Fin k₀) ℝ} {M₄ : ℝ}

private lemma repPerp_S_sub_nJ_isLittleOInProb [∀ q, IsProbabilityMeasure (μ q)] (hk₀ : 0 < k₀)
    (hM : ∀ q, IsMappingMatrix (M q)) (hn : Tendsto n l atTop) (hW_cond1 : ∃ C_W > 0, ∀ᶠ q in l,
      lambdaMaxTotal hk₀ (W q) ≤ C_W * lambdaMinWithin hk₀ (hM q) (W q))
    (hα : ∀ᶠ q in l, IsZeroMeanCovFourthMomentCols (α q) (μ q) Sigma M₄)
    (hε_op : IsLittleOInProb μ l (fun q ω ↦ ‖ε q ω‖)
      (fun q ↦ Real.sqrt (lambdaMinWithin hk₀ (hM q) (W q) * (n q : ℝ))))
    (hY : ∀ᶠ q in l, ∀ ω, Y q ω = onesCol (m q) * mu q + M q * X q * beta q + W q * α q ω + ε q ω) :
    IsLittleOInProb μ l (fun q ω ↦ ‖repPerp (M q) * Y q ω * (Y q ω)ᵀ * repPerp (M q) -
      (n q : ℝ) • (repPerp (M q) * W q * Sigma * (W q)ᵀ * repPerp (M q))‖)
      (fun q ↦ lambdaMinWithin hk₀ (hM q) (W q) * (n q : ℝ)) := by
  let r : ι → ℝ := fun q ↦ lambdaMinWithin hk₀ (hM q) (W q) * (n q : ℝ)
  let sr : ι → ℝ := fun q ↦ Real.sqrt (r q)
  have hr_nn : ∀ᶠ q in l, 0 ≤ r q := Eventually.of_forall fun q ↦
    mul_nonneg (lambdaMinWithin_nonneg hk₀ (hM q) (W q)) (Nat.cast_nonneg _)
  obtain ⟨C_W, hCW_pos, hW_ev⟩ := norm_W_eventually_le_sqrt hk₀ hM hW_cond1
  let A : ∀ q, Ω q → Matrix (Fin (m q)) (Fin (n q)) ℝ := fun q ω ↦ repPerp (M q) * W q * α q ω
  let E : ∀ q, Ω q → Matrix (Fin (m q)) (Fin (n q)) ℝ := fun q ω ↦ repPerp (M q) * ε q ω
  have hPW_le : ∀ᶠ q in l, ‖repPerp (M q) * W q‖ ≤
      Real.sqrt C_W * Real.sqrt (lambdaMinWithin hk₀ (hM q) (W q)) := hW_ev.mono fun q hq ↦
    ((l2_opNorm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _)
      (l2_opNorm_repPerp_le_one (hM q)))).trans hq
  have hPW_bigO : IsBigOInProb μ l (fun q _ ↦ ‖repPerp (M q) * W q‖)
      (fun q ↦ Real.sqrt (lambdaMinWithin hk₀ (hM q) (W q))) :=
    isBigOInProb_of_le_const (C := Real.sqrt C_W) (hPW_le.mono fun _ hq _ ↦ by
      simpa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)] using hq)
  have hA_bigO : IsBigOInProb μ l (fun q ω ↦ ‖A q ω‖) sr :=
    isBigO_norm_mul_sqrt (Eventually.of_forall fun q ↦ lambdaMinWithin_nonneg hk₀ (hM q) (W q))
      hPW_bigO (norm_cols_isBigOInProb hα)
  have hE_o : IsLittleOInProb μ l (fun q ω ↦ ‖E q ω‖) sr :=
    isLittleO_nn hε_op (Eventually.of_forall fun _ _ ↦ norm_nonneg _)
      (Eventually.of_forall fun q ω ↦ (l2_opNorm_mul_le _ _).trans
        (mul_le_of_le_one_left (norm_nonneg _) (l2_opNorm_repPerp_le_one (hM q))))
  have hFJ_o : IsLittleOInProb μ l (fun q ω ↦ ‖A q ω * (A q ω)ᵀ -
      (n q : ℝ) • (repPerp (M q) * W q * Sigma * (W q)ᵀ * repPerp (M q))‖) r := by
    have hPW2 : IsBigOInProb μ l (fun q _ ↦ (n q : ℝ) * ‖repPerp (M q) * W q‖ ^ 2) r :=
      isBigOInProb_of_le_const (C := C_W) (hPW_le.mono fun q hq _ ↦ by
        have h2 := (pow_le_pow_left₀ (norm_nonneg _) hq 2).trans_eq (by
          rw [mul_pow, Real.sq_sqrt hCW_pos.le, Real.sq_sqrt (lambdaMinWithin_nonneg hk₀ (hM q) _)])
        rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)),
          abs_of_nonneg (mul_nonneg (lambdaMinWithin_nonneg hk₀ (hM q) (W q)) (Nat.cast_nonneg _))]
        nlinarith [Nat.cast_nonneg (α := ℝ) (n q)])
    refine isLittleO_nn ((hPW2.mul_isLittleOInProb (sampleCov_sub_isLittleOInProb hn hα)).mono
      (C := 1) (Eventually.of_forall fun _ ↦ by simp [r]))
      (Eventually.of_forall fun _ _ ↦ norm_nonneg _) ?_
    filter_upwards [hn.eventually (eventually_gt_atTop 0)] with q hnq ω
    have hn_pos : (0 : ℝ) < n q := Nat.cast_pos.mpr hnq
    rw [show A q ω * (A q ω)ᵀ - (n q : ℝ) • (repPerp (M q) * W q * Sigma * (W q)ᵀ *
        repPerp (M q)) = (n q : ℝ) • ((repPerp (M q) * W q) *
          ((n q : ℝ)⁻¹ • (α q ω * (α q ω)ᵀ) - Sigma) * (repPerp (M q) * W q)ᵀ) by
        rw [smul_inv_smul_sub_mul hn_pos.ne']
        simp only [A, Matrix.transpose_mul, repPerp_transpose, Matrix.mul_assoc],
      norm_smul, Real.norm_eq_abs, abs_of_pos hn_pos, mul_assoc]
    exact mul_le_mul_of_nonneg_left (l2_opNorm_mul_mul_transpose_le _ _) hn_pos.le
  have hEt : IsLittleOInProb μ l (fun q ω ↦ ‖(E q ω)ᵀ‖) sr := by
    simpa only [l2_opNorm_transpose] using hE_o
  have hAt : IsBigOInProb μ l (fun q ω ↦ ‖(A q ω)ᵀ‖) sr := by
    simpa only [l2_opNorm_transpose] using hA_bigO
  refine (isLittleO_norm_add (isLittleO_norm_add (isLittleO_norm_add
    (isLittleO_sqrt_sq hr_nn (isBigO_norm_mul_littleO hA_bigO hEt))
    (isLittleO_sqrt_sq hr_nn (isLittleO_norm_mul_bigO hE_o hAt)))
    (isLittleO_sqrt_sq hr_nn (isLittleO_norm_mul_bigO hE_o hEt.to_isBigOInProb)))
    hFJ_o).congr_withProb (WithProbTendstoOne.eventually_forall ?_)
  filter_upwards [hY] with q hYq ω; refine congrArg norm ?_
  have hPY : repPerp (M q) * Y q ω = A q ω + E q ω := by
    rw [hYq ω]; simp only [A, E, Matrix.mul_add, ← Matrix.mul_assoc, repPerp_mul_onesCol (hM q),
      repPerp_mul_M (hM q), Matrix.zero_mul, zero_add]
  have h1 : repPerp (M q) * Y q ω * (Y q ω)ᵀ * repPerp (M q) =
      (repPerp (M q) * Y q ω) * (repPerp (M q) * Y q ω)ᵀ := by
    nth_rw 2 [← repPerp_transpose (M q)]; simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  rw [h1, hPY]; simp only [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add]; abel

/-- Eigenvalue lower bound (`aism.tex` Eq. `(37)` / `eq:ldk_lb1`): eventually `k₀ ≤ m q` and with
probability tending to `1`, the leading `k₀` eigenvalues of `P_{M⊥} Y Yᵀ P_{M⊥}` satisfy
`d_j ≥ (λ_min(Σ) / 2) * λ_m * n`. -/
theorem eigenvalues_lower_bound [∀ q, IsProbabilityMeasure (μ q)] (hk₀ : 0 < k₀)
    (hM : ∀ q, IsMappingMatrix (M q)) (hn : Tendsto n l atTop)
    (hms : Tendsto (fun q ↦ m q - s q) l atTop) (hW_cond1 : ∃ C_W > 0, ∀ᶠ q in l,
      lambdaMaxTotal hk₀ (W q) ≤ C_W * lambdaMinWithin hk₀ (hM q) (W q))
    (hSigma : Sigma.PosDef) (hα : ∀ᶠ q in l, IsZeroMeanCovFourthMomentCols (α q) (μ q) Sigma M₄)
    (hε_op : IsLittleOInProb μ l (fun q ω ↦ ‖ε q ω‖)
      (fun q ↦ Real.sqrt (lambdaMinWithin hk₀ (hM q) (W q) * (n q : ℝ))))
    (hY : ∀ᶠ q in l, ∀ ω, Y q ω = onesCol (m q) * mu q + M q * X q * beta q + W q * α q ω + ε q ω)
    (hU : ∀ᶠ q in l, ∀ ω, IsRuvEigendecomp
      (repPerp (M q) * Y q ω * (Y q ω)ᵀ * repPerp (M q)) (U q ω) (d q ω)) :
    let _ : Nonempty (Fin k₀) := ⟨⟨0, hk₀⟩⟩
    (∀ᶠ q in l, k₀ ≤ m q) ∧ WithProbTendstoOne μ l fun q ω ↦
      ∀ j : Fin k₀, (hSigma.isHermitian.minEigenvalue / 2) * lambdaMinWithin hk₀ (hM q) (W q) *
        (n q : ℝ) ≤ if hm : k₀ ≤ m q then d q ω ⟨j.1, lt_of_lt_of_le j.2 hm⟩ else 0 := by
  let _ : Nonempty (Fin k₀) := ⟨⟨0, hk₀⟩⟩
  have hm_ge : ∀ᶠ q in l, k₀ ≤ m q := hms.eventually (eventually_ge_atTop k₀) |>.mono fun _ ↦ by
    omega
  refine ⟨hm_ge, ((repPerp_S_sub_nJ_isLittleOInProb hk₀ hM hn hW_cond1 hα hε_op
    hY).withProbTendstoOne_le (half_pos hSigma.minEigenvalue_pos)).mono ?_⟩
  filter_upwards [hm_ge, hU] with q hm hUq ω hdiff j
  have hS_psd : (repPerp (M q) * Y q ω * (Y q ω)ᵀ * repPerp (M q)).PosSemidef := by
    simpa only [Matrix.transpose_mul, repPerp_transpose, Matrix.mul_assoc] using
      posSemidef_mul_transpose (repPerp (M q) * Y q ω)
  let R := CFC.sqrt Sigma
  have hR_symm : Rᵀ = R := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, hSigma.posDef_cfc_sqrt.isHermitian.eq]
  have hR_sq : R * R = Sigma := CFC.sqrt_mul_sqrt_self Sigma hSigma.posSemidef.nonneg
  let C_J : Matrix (Fin (m q)) (Fin k₀) ℝ := Real.sqrt (n q : ℝ) • (repPerp (M q) * W q * R)
  have hCJ_mul_t : C_J * C_Jᵀ =
      (n q : ℝ) • (repPerp (M q) * W q * Sigma * (W q)ᵀ * repPerp (M q)) := by
    rw [Matrix.smul_mul, Matrix.transpose_smul, Matrix.mul_smul, smul_smul,
      Real.mul_self_sqrt (Nat.cast_nonneg _), Matrix.transpose_mul, Matrix.transpose_mul,
      hR_symm, repPerp_transpose, Matrix.mul_assoc _ R (R * _), ← Matrix.mul_assoc R R, hR_sq]
    simp only [Matrix.mul_assoc]
  have hCJ_t_mul : C_Jᵀ * C_J =
      (n q : ℝ) • (R * ((repPerp (M q) * W q)ᵀ * (repPerp (M q) * W q)) * Rᵀ) := by
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Real.mul_self_sqrt (Nat.cast_nonneg _)]
    simp only [Matrix.transpose_mul, repPerp_transpose, hR_symm, Matrix.mul_assoc]
  let j' : Fin (Fintype.card (Fin (m q))) :=
    ⟨j.1, by simp only [Fintype.card_fin]; exact lt_of_lt_of_le j.2 hm⟩
  have heig_lb : lambdaMinWithin hk₀ (hM q) (W q) * hSigma.isHermitian.minEigenvalue *
      (n q : ℝ) ≤ (posSemidef_mul_transpose C_J).isHermitian.eigenvalues₀ j' := by
    have h1 := minEigenvalue_mul_le_minEigenvalue_sqrt_conj hk₀ (repPerp (M q) * W q) hSigma
    dsimp only at h1
    have hPW_eq : (repPerp (M q) * W q)ᵀ * (repPerp (M q) * W q) =
        (W q)ᵀ * repPerp (M q) * W q := by
      rw [Matrix.transpose_mul, repPerp_transpose, Matrix.mul_assoc, Matrix.mul_assoc,
        ← Matrix.mul_assoc (repPerp (M q)), repPerp_idempotent (hM q)]
    rw [show (posSemidef_transpose_mul (repPerp (M q) * W q)).isHermitian.minEigenvalue =
      lambdaMinWithin hk₀ (hM q) (W q) by
      rw [lambdaMinWithin_eq]; exact Matrix.IsHermitian.minEigenvalue_congr hPW_eq _ _] at h1
    have h2 : (n q : ℝ) * (lambdaMinWithin hk₀ (hM q) (W q) * hSigma.isHermitian.minEigenvalue) ≤
        (posSemidef_transpose_mul C_J).isHermitian.minEigenvalue := by
      refine le_minEigenvalue_of_forall_dotProduct _ fun x ↦ ?_
      have hx := (posSemidef_mul_mul_transpose (posSemidef_transpose_mul (repPerp (M q) * W q)) R)
        |>.isHermitian.minEigenvalue_mul_dotProduct_le x
      change x ⬝ᵥ (C_Jᵀ * C_J) *ᵥ x ≥ _
      rw [hCJ_t_mul, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      have hxx : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ mul_self_nonneg (x i)
      nlinarith [mul_le_mul_of_nonneg_right h1 hxx, Nat.cast_nonneg (α := ℝ) (n q)]
    linarith [minEigenvalue_transpose_mul_le_eigenvalues₀_mul_transpose hk₀ C_J j' j.2]
  have hweyl := lemma1_weyl hS_psd.isHermitian (posSemidef_mul_transpose C_J).isHermitian j'
  have hdiff' : ‖repPerp (M q) * Y q ω * (Y q ω)ᵀ * repPerp (M q) - C_J * C_Jᵀ‖ ≤
      (hSigma.isHermitian.minEigenvalue / 2) * (lambdaMinWithin hk₀ (hM q) (W q) * (n q : ℝ)) := by
    rw [hCJ_mul_t]; simpa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (mul_nonneg
      (lambdaMinWithin_nonneg hk₀ (hM q) (W q)) (Nat.cast_nonneg _))] using hdiff
  rw [dite_eq_left hm, (hUq ω).diag_eq_eigenvalues₀ hS_psd.isHermitian ⟨j.1, lt_of_lt_of_le j.2 hm⟩]
  linarith [(abs_le.mp (hweyl.trans hdiff')).1]

section PrivateSubspace
private abbrev subUk {m : ι → ℕ} (U : ∀ q, Ω q → Matrix (Fin (m q)) (Fin (m q)) ℝ)
    (k : ℕ) (q : ι) (ω : Ω q) := safeFirstCols (U q ω) k
private abbrev subB {m : ι → ℕ} {k₀ : ℕ} (U : ∀ q, Ω q → Matrix (Fin (m q)) (Fin (m q)) ℝ)
    (W : ∀ q, Matrix (Fin (m q)) (Fin k₀) ℝ) (k : ℕ) (q : ι) (ω : Ω q) := (subUk U k q ω)ᵀ * W q
private abbrev subAc {k₀ : ℕ} {n n_c : ι → ℕ} (hnc : ∀ q, n_c q ≤ n q)
    (α : ∀ q, Ω q → Matrix (Fin k₀) (Fin (n q)) ℝ) (q : ι) (ω : Ω q) :=
  negControlSubmatrix (hnc q) (α q ω) * (negControlSubmatrix (hnc q) (α q ω))ᵀ
private abbrev subG {m : ι → ℕ} {k₀ : ℕ} {n n_c : ι → ℕ} (hnc : ∀ q, n_c q ≤ n q)
    (U : ∀ q, Ω q → Matrix (Fin (m q)) (Fin (m q)) ℝ) (W : ∀ q, Matrix (Fin (m q)) (Fin k₀) ℝ)
    (α : ∀ q, Ω q → Matrix (Fin k₀) (Fin (n q)) ℝ) (k : ℕ) (q : ι) (ω : Ω q) :=
  subB U W k q ω * subAc hnc α q ω * (subB U W k q ω)ᵀ
private abbrev subH {m : ι → ℕ} {k₀ : ℕ} {n n_c : ι → ℕ} (hnc : ∀ q, n_c q ≤ n q)
    (U : ∀ q, Ω q → Matrix (Fin (m q)) (Fin (m q)) ℝ) (W : ∀ q, Matrix (Fin (m q)) (Fin k₀) ℝ)
    (α : ∀ q, Ω q → Matrix (Fin k₀) (Fin (n q)) ℝ) (k : ℕ) (q : ι) (ω : Ω q) :=
  W q * subAc hnc α q ω * (subB U W k q ω)ᵀ
private abbrev subDelta {m : ι → ℕ} {k₀ : ℕ} {n n_c : ι → ℕ} (hnc : ∀ q, n_c q ≤ n q)
    (U : ∀ q, Ω q → Matrix (Fin (m q)) (Fin (m q)) ℝ) (W : ∀ q, Matrix (Fin (m q)) (Fin k₀) ℝ)
    (α : ∀ q, Ω q → Matrix (Fin k₀) (Fin (n q)) ℝ)
    (ε : ∀ q, Ω q → Matrix (Fin (m q)) (Fin (n q)) ℝ) (k : ℕ) (q : ι) (ω : Ω q) :=
  let ξ := (subUk U k q ω)ᵀ * negControlSubmatrix (hnc q) (ε q ω)
  let d1 := subB U W k q ω * negControlSubmatrix (hnc q) (α q ω) * ξᵀ
  d1 + d1ᵀ + ξ * ξᵀ
private noncomputable abbrev subGamma {m : ι → ℕ} {k₀ : ℕ} {n n_c : ι → ℕ} (hnc : ∀ q, n_c q ≤ n q)
    (U : ∀ q, Ω q → Matrix (Fin (m q)) (Fin (m q)) ℝ) (W : ∀ q, Matrix (Fin (m q)) (Fin k₀) ℝ)
    (α : ∀ q, Ω q → Matrix (Fin k₀) (Fin (n q)) ℝ)
    (ε : ∀ q, Ω q → Matrix (Fin (m q)) (Fin (n q)) ℝ) (k : ℕ) (q : ι) (ω : Ω q) :=
  let ec := negControlSubmatrix (hnc q) (ε q ω); let ξ := (subUk U k q ω)ᵀ * ec
  let η := centeringPerp (m q) * ec
  W q * negControlSubmatrix (hnc q) (α q ω) * ξᵀ +
    η * (negControlSubmatrix (hnc q) (α q ω))ᵀ * (subB U W k q ω)ᵀ + η * ξᵀ

variable [∀ q, IsProbabilityMeasure (μ q)] (hk₀ : 0 < k₀) (hnc_le : ∀ q, n_c q ≤ n q)
  (hnc_pos : ∃ c_nc > 0, ∀ᶠ q in l, c_nc * (n q : ℝ) ≤ (n_c q : ℝ))
  (hM : ∀ q, IsMappingMatrix (M q)) (hn : Tendsto n l atTop)
  (hms : Tendsto (fun q ↦ m q - s q) l atTop) (hW_orth : ∀ᶠ q in l, (onesCol (m q))ᵀ * W q = 0)
  (hW_cond1 : ∃ C_W > 0, ∀ᶠ q in l,
    lambdaMaxTotal hk₀ (W q) ≤ C_W * lambdaMinWithin hk₀ (hM q) (W q))
  (hW_cond2 : Tendsto (fun q ↦ lambdaMinWithin hk₀ (hM q) (W q)) l atTop)
  (hSigma : Sigma.PosDef) (hα : ∀ᶠ q in l, IsZeroMeanCovFourthMomentCols (α q) (μ q) Sigma M₄)
  (hε_op : IsLittleOInProb μ l (fun q ω ↦ ‖ε q ω‖)
    (fun q ↦ Real.sqrt (lambdaMinWithin hk₀ (hM q) (W q) * (n q : ℝ))))
  (hY : ∀ᶠ q in l, ∀ ω, Y q ω = onesCol (m q) * mu q + M q * X q * beta q + W q * α q ω + ε q ω)
  (hβ_nc : ∀ᶠ q in l, negControlSubmatrix (hnc_le q) (beta q) = 0)
  (hU : ∀ᶠ q in l, ∀ ω, IsRuvEigendecomp
    (repPerp (M q) * Y q ω * (Y q ω)ᵀ * repPerp (M q)) (U q ω) (d q ω))

section
include hk₀ hM hn hms hW_cond1 hW_cond2 hSigma hα hε_op hY hU

private lemma subspace_B_Sigma_B_bounds {k : ℕ} (hk_pos : 1 ≤ k) (hk_k₀ : k ≤ k₀) :
    let _ : Nonempty (Fin k₀) := ⟨⟨0, hk₀⟩⟩; let _ : Nonempty (Fin k) := ⟨⟨0, hk_pos⟩⟩
    (WithProbTendstoOne μ l fun q ω ↦ ∃ hk : k ≤ m q,
      (∀ j : Fin k, 0 < d q ω ⟨j.1, lt_of_lt_of_le j.2 hk⟩) ∧
      (subB U W k q ω * Sigma * (subB U W k q ω)ᵀ).PosDef ∧
      (hSigma.isHermitian.minEigenvalue / 4) * lambdaMinWithin hk₀ (hM q) (W q) ≤
        (posSemidef_mul_mul_transpose hSigma.posSemidef
          (subB U W k q ω)).isHermitian.minEigenvalue) ∧
    IsBigOInProb μ l (fun q ω ↦ ‖(subB U W k q ω * Sigma * (subB U W k q ω)ᵀ)⁻¹‖)
      (fun q ↦ (lambdaMinWithin hk₀ (hM q) (W q))⁻¹) := by
  let _ : Nonempty (Fin k₀) := ⟨⟨0, hk₀⟩⟩; let _ : Nonempty (Fin k) := ⟨⟨0, hk_pos⟩⟩
  obtain ⟨hm_ge, hd_lb⟩ := eigenvalues_lower_bound hk₀ hM hn hms hW_cond1 hSigma hα hε_op hY hU
  have herr := (repPerp_S_sub_nJ_isLittleOInProb hk₀ hM hn hW_cond1 hα hε_op
    hY).withProbTendstoOne_le (div_pos hSigma.minEigenvalue_pos (by norm_num : (0 : ℝ) < 4))
  have hgood : WithProbTendstoOne μ l fun q ω ↦ ∃ hk : k ≤ m q,
      (∀ j : Fin k, 0 < d q ω ⟨j.1, lt_of_lt_of_le j.2 hk⟩) ∧
      (subB U W k q ω * Sigma * (subB U W k q ω)ᵀ).PosDef ∧
      (hSigma.isHermitian.minEigenvalue / 4) * lambdaMinWithin hk₀ (hM q) (W q) ≤
        (posSemidef_mul_mul_transpose hSigma.posSemidef
          (subB U W k q ω)).isHermitian.minEigenvalue := by
    refine (hd_lb.and herr).mono ?_
    filter_upwards [hm_ge, hU, hn.eventually (eventually_gt_atTop 0),
      hW_cond2.eventually (eventually_gt_atTop 0)] with q hm hUq hnq hlam ω ⟨hd_q, hdiff⟩
    have hk : k ≤ m q := le_trans hk_k₀ hm; have hn_pos : (0 : ℝ) < n q := Nat.cast_pos.mpr hnq
    have hd_pos : ∀ j : Fin k, 0 < d q ω ⟨j.1, lt_of_lt_of_le j.2 hk⟩ := fun j ↦ by
      have h1 := hd_q ⟨j.1, lt_of_lt_of_le j.2 hk_k₀⟩; rw [dite_eq_left hm] at h1
      exact lt_of_lt_of_le (by positivity [hSigma.minEigenvalue_pos]) h1
    let Uk := subUk U k q ω; have hUk_eq : Uk = firstCols (U q ω) hk := safeFirstCols_eq_of_le hk
    have hPUk : repPerp (M q) * Uk = Uk := by
      rw [hUk_eq]; exact ((hUq ω).repPerp_orthogonality (hM q) (Y q ω) hd_pos).1
    have hUkP : Ukᵀ * repPerp (M q) = Ukᵀ := by
      simpa [Matrix.transpose_mul, repPerp_transpose] using congrArg Matrix.transpose hPUk
    let B := subB U W k q ω; let S := repPerp (M q) * Y q ω * (Y q ω)ᵀ * repPerp (M q)
    let J := repPerp (M q) * W q * Sigma * (W q)ᵀ * repPerp (M q)
    have hB_eq : Ukᵀ * J * Uk = B * Sigma * Bᵀ := by
      calc Ukᵀ * J * Uk = (Ukᵀ * repPerp (M q)) * W q * Sigma * (W q)ᵀ * (repPerp (M q) * Uk) := by
            simp only [J, Matrix.mul_assoc]
        _ = B * Sigma * Bᵀ := by
            rw [hUkP, hPUk]; simp only [Uk, B, subB, Matrix.transpose_mul,
              Matrix.transpose_transpose, Matrix.mul_assoc]
    have hdiag_min : (hSigma.isHermitian.minEigenvalue / 2) * lambdaMinWithin hk₀ (hM q) (W q) *
        (n q : ℝ) ≤ (Matrix.isHermitian_diagonal_iff.mpr fun _ ↦ rfl :
          (Matrix.diagonal fun j : Fin k ↦ d q ω ⟨j.1, lt_of_lt_of_le j.2 hk⟩).IsHermitian
          ).minEigenvalue := by
      refine le_minEigenvalue_of_forall_dotProduct _ fun x ↦ ?_
      simp only [dotProduct, Matrix.mulVec_diagonal, Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ ↦ by
        have h1 := hd_q ⟨j.1, lt_of_lt_of_le j.2 hk_k₀⟩; rw [dite_eq_left hm] at h1
        nlinarith [sq_nonneg (x j), show x j * (d q ω ⟨j.1, lt_of_lt_of_le j.2 hk⟩ * x j) =
          (x j) ^ 2 * d q ω ⟨j.1, lt_of_lt_of_le j.2 hk⟩ by ring]
    have hdiag_eq : Ukᵀ * S * Uk =
        Matrix.diagonal fun j : Fin k ↦ d q ω ⟨j.1, lt_of_lt_of_le j.2 hk⟩ := by
      rw [hUk_eq]; exact (hUq ω).firstCols_transpose_mul_S_mul_firstCols hk
    have hnorm_conj : ‖Ukᵀ * S * Uk - (n q : ℝ) • (B * Sigma * Bᵀ)‖ ≤
        (hSigma.isHermitian.minEigenvalue / 4) *
          (lambdaMinWithin hk₀ (hM q) (W q) * (n q : ℝ)) := by
      rw [show Ukᵀ * S * Uk - (n q : ℝ) • (B * Sigma * Bᵀ) = Ukᵀ * (S - (n q : ℝ) • J) * Uk by
        rw [← hB_eq]; simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]]
      refine (l2_opNorm_conj_le_of_le_one (l2_opNorm_safeFirstCols_le_one (hUq ω)) _).trans ?_
      simpa [S, J, abs_of_nonneg (norm_nonneg _), abs_of_nonneg (mul_nonneg hlam.le hn_pos.le)]
        using hdiff
    have hnBSB_herm : ((n q : ℝ) • (B * Sigma * Bᵀ)).IsHermitian :=
      ((posSemidef_mul_mul_transpose hSigma.posSemidef B).smul hn_pos.le).isHermitian
    have hweyl := (abs_le.mp ((hnBSB_herm.abs_minEigenvalue_sub_le_l2_opNorm
      (Matrix.isHermitian_diagonal_iff.mpr fun _ ↦ rfl)).trans_eq
        (by rw [← hdiag_eq, norm_sub_rev]) |>.trans hnorm_conj)).1
    have hBSB_min : (hSigma.isHermitian.minEigenvalue / 4) * lambdaMinWithin hk₀ (hM q) (W q) ≤
        (posSemidef_mul_mul_transpose hSigma.posSemidef B).isHermitian.minEigenvalue := by
      refine le_minEigenvalue_of_forall_dotProduct _ fun x ↦ le_of_mul_le_mul_left ?_ hn_pos
      have hx := hnBSB_herm.minEigenvalue_mul_dotProduct_le x
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at hx
      have hxx : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ mul_self_nonneg (x i)
      nlinarith [mul_le_mul_of_nonneg_right (show (hSigma.isHermitian.minEigenvalue / 4) *
        lambdaMinWithin hk₀ (hM q) (W q) * (n q : ℝ) ≤ hnBSB_herm.minEigenvalue by linarith) hxx]
    exact ⟨hk, hd_pos, (posSemidef_mul_mul_transpose hSigma.posSemidef B).isHermitian
      |>.posDef_iff_minEigenvalue_pos.mpr
      (lt_of_lt_of_le (mul_pos (div_pos hSigma.minEigenvalue_pos (by norm_num)) hlam) hBSB_min),
      hBSB_min⟩
  refine ⟨hgood, isBigO_of_wp_le (C := 4 / hSigma.isHermitian.minEigenvalue) (hgood.mono ?_)⟩
  filter_upwards [hW_cond2.eventually (eventually_gt_atTop 0)] with q hlam ω ⟨_, _, hpd, hmin⟩
  rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (inv_nonneg.mpr hlam.le),
    hpd.l2_opNorm_inv_eq_inv_minEigenvalue]
  exact (inv_anti₀ (by positivity [hSigma.minEigenvalue_pos]) hmin).trans_eq
    (by field_simp [hSigma.minEigenvalue_pos.ne', hlam.ne'])
end

section
include hk₀ hnc_le hnc_pos hM hn hms hW_cond1 hW_cond2 hSigma hα hε_op hY hU

private lemma subspace_G_bounds {k : ℕ} (hk_pos : 1 ≤ k) (hk_k₀ : k ≤ k₀) :
    (WithProbTendstoOne μ l fun q ω ↦ ∃ hk : k ≤ m q,
      (∀ j : Fin k, 0 < d q ω ⟨j.1, lt_of_lt_of_le j.2 hk⟩) ∧
      (subB U W k q ω * Sigma * (subB U W k q ω)ᵀ).PosDef ∧ (subG hnc_le U W α k q ω).PosDef) ∧
    IsBigOInProb μ l (fun q ω ↦ ‖(subB U W k q ω * Sigma * (subB U W k q ω)ᵀ)⁻¹‖)
      (fun q ↦ (lambdaMinWithin hk₀ (hM q) (W q))⁻¹) ∧
    IsBigOInProb μ l (fun q ω ↦ ‖(subG hnc_le U W α k q ω)⁻¹‖)
      (fun q ↦ (lambdaMinWithin hk₀ (hM q) (W q) * (n q : ℝ))⁻¹) := by
  let _ : Nonempty (Fin k₀) := ⟨⟨0, hk₀⟩⟩; let _ : Nonempty (Fin k) := ⟨⟨0, hk_pos⟩⟩
  have hnc_tend := nc_tendsto hnc_pos hn
  obtain ⟨c_nc, hcnc_pos, hcnc_ev⟩ := hnc_pos
  obtain ⟨C_W, hCW_pos, hW_ev⟩ := norm_W_eventually_le_sqrt hk₀ hM hW_cond1
  have hα_c : ∀ᶠ q in l, IsZeroMeanCovFourthMomentCols
      (fun ω ↦ negControlSubmatrix (hnc_le q) (α q ω)) (μ q) Sigma M₄ :=
    hα.mono fun q hq ↦ by
      simpa only [negControlSubmatrix_eq_submatrix] using
        hq.submatrix_cols (e := fun j : Fin (n_c q) ↦ ⟨j.1, lt_of_lt_of_le j.2 (hnc_le q)⟩)
          fun _ _ hij ↦ Fin.ext (by simpa using congrArg Fin.val hij)
  have hcov_c := sampleCov_sub_isLittleOInProb hnc_tend hα_c
  obtain ⟨hBSB_wp, hBSB_inv_bigO⟩ := subspace_B_Sigma_B_bounds hk₀ hM hn hms hW_cond1 hW_cond2
    hSigma hα hε_op hY hU hk_pos hk_k₀
  have hB_sq_ev : ∀ᶠ q in l, ∀ ω,
      ‖subB U W k q ω‖ ^ 2 ≤ C_W * lambdaMinWithin hk₀ (hM q) (W q) := by
    filter_upwards [hW_ev, hW_cond2.eventually (eventually_gt_atTop 0), hU] with q hWq hlam hUq ω
    have hBle : ‖subB U W k q ω‖ ≤ ‖W q‖ := (l2_opNorm_mul_le _ _).trans (by
      rw [l2_opNorm_transpose]
      exact mul_le_of_le_one_left (norm_nonneg _) (l2_opNorm_safeFirstCols_le_one (hUq ω)))
    exact (pow_le_pow_left₀ (norm_nonneg _) (hBle.trans hWq) 2).trans_eq
      (by rw [mul_pow, Real.sq_sqrt hCW_pos.le, Real.sq_sqrt hlam.le])
  have hgood : WithProbTendstoOne μ l fun q ω ↦ ∃ hk : k ≤ m q,
      (∀ j : Fin k, 0 < d q ω ⟨j.1, lt_of_lt_of_le j.2 hk⟩) ∧
      (subB U W k q ω * Sigma * (subB U W k q ω)ᵀ).PosDef ∧ (subG hnc_le U W α k q ω).PosDef ∧
      ‖(subG hnc_le U W α k q ω)⁻¹‖ ≤ (8 / (c_nc * hSigma.isHermitian.minEigenvalue)) *
        (lambdaMinWithin hk₀ (hM q) (W q) * (n q : ℝ))⁻¹ := by
    refine (hBSB_wp.and (hcov_c.withProbTendstoOne_le
      (by positivity [hSigma.minEigenvalue_pos] : 0 < hSigma.isHermitian.minEigenvalue / (8 * C_W))
      )).mono ?_
    filter_upwards [hcnc_ev, hn.eventually (eventually_gt_atTop 0),
      hnc_tend.eventually (eventually_gt_atTop 0), hB_sq_ev,
      hW_cond2.eventually (eventually_gt_atTop 0)] with q hcnc hnq hncq hBsq hlam ω
      ⟨⟨hk, hd, hBSB_pd, hBSB_min⟩, hcov⟩
    have hn_pos : (0 : ℝ) < n q := Nat.cast_pos.mpr hnq
    have hnc_r : (0 : ℝ) < n_c q := Nat.cast_pos.mpr hncq
    let B := subB U W k q ω; let G_c := B * ((n_c q : ℝ) • Sigma) * Bᵀ
    have hGc_eq : G_c = (n_c q : ℝ) • (B * Sigma * Bᵀ) := by
      simp [G_c, Matrix.smul_mul, Matrix.mul_smul]
    have hGc_pd : G_c.PosDef := hGc_eq ▸ hBSB_pd.smul hnc_r
    have hGc_min : (n_c q : ℝ) * ((hSigma.isHermitian.minEigenvalue / 4) *
        lambdaMinWithin hk₀ (hM q) (W q)) ≤ hGc_pd.isHermitian.minEigenvalue := by
      refine le_minEigenvalue_of_forall_dotProduct _ fun x ↦ ?_
      have hx := hBSB_pd.isHermitian.minEigenvalue_mul_dotProduct_le x
      rw [hGc_eq, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      have hxx : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ mul_self_nonneg (x i)
      nlinarith [mul_le_mul_of_nonneg_right hBSB_min hxx]
    have hG_diff :
        ‖G_c - subG hnc_le U W α k q ω‖ ≤ (1 / 2) * hGc_pd.isHermitian.minEigenvalue := by
      rw [show G_c - subG hnc_le U W α k q ω = -(n_c q : ℝ) • (B * ((n_c q : ℝ)⁻¹ •
          subAc hnc_le α q ω - Sigma) * Bᵀ) by
        rw [neg_smul, smul_inv_smul_sub_mul hnc_r.ne']
        simp only [G_c, subG, Matrix.smul_mul, Matrix.mul_smul]; abel,
        neg_smul, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hnc_r]
      have hcov' : ‖(n_c q : ℝ)⁻¹ • subAc hnc_le α q ω - Sigma‖ ≤
          hSigma.isHermitian.minEigenvalue / (8 * C_W) := by
        simpa [abs_of_nonneg (norm_nonneg _), subAc] using hcov
      exact (mul_le_mul_of_nonneg_left ((l2_opNorm_mul_mul_transpose_le _ _).trans (mul_le_mul
        (hBsq ω) hcov' (norm_nonneg _) (by positivity))) hnc_r.le).trans
        ((le_of_eq (by field_simp [hCW_pos.ne']; ring)).trans
          (mul_le_mul_of_nonneg_left hGc_min (by norm_num)))
    have hGh : (subG hnc_le U W α k q ω).IsHermitian := by
      simpa only [B, subG, subAc, Matrix.transpose_mul, Matrix.mul_assoc] using
        (posSemidef_mul_transpose (B * negControlSubmatrix (hnc_le q) (α q ω))).isHermitian
    have hlow : (c_nc * hSigma.isHermitian.minEigenvalue / 8) *
        (lambdaMinWithin hk₀ (hM q) (W q) * (n q : ℝ)) ≤
        (1 - 1 / 2) * hGc_pd.isHermitian.minEigenvalue :=
      ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcnc
        (by positivity [hSigma.minEigenvalue_pos])) (by norm_num))).trans
        (mul_le_mul_of_nonneg_left hGc_min (by norm_num))
    exact ⟨hk, hd, hBSB_pd,
      hGc_pd.posDef_of_l2_opNorm_sub_le hGh (b := 1 / 2) (by norm_num) hG_diff,
      (hGc_pd.l2_opNorm_inv_le_of_l2_opNorm_sub_le hGh (b := 1 / 2) (by norm_num) hG_diff).trans
        ((inv_anti₀ (by positivity [hSigma.minEigenvalue_pos]) hlow).trans_eq (by
          field_simp [hcnc_pos.ne', hSigma.minEigenvalue_pos.ne', hlam.ne', hn_pos.ne']))⟩
  exact ⟨hgood.mono (Eventually.of_forall fun _ _ ⟨hk, hd, hBSB, hG, _⟩ ↦ ⟨hk, hd, hBSB, hG⟩),
    hBSB_inv_bigO, isBigO_of_wp_le (hgood.mono (Eventually.of_forall fun q ω ⟨_, _, _, _, hle⟩ ↦ by
      rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (inv_nonneg.mpr
        (mul_nonneg (lambdaMinWithin_nonneg hk₀ (hM q) (W q)) (Nat.cast_nonneg _)))]))⟩
end

section
include hk₀ hnc_le hnc_pos hM hn hW_cond1 hW_cond2 hα hU

private lemma subspace_G_inv_diff {k : ℕ}
    (hgood_G : WithProbTendstoOne μ l fun q ω ↦ ∃ hk : k ≤ m q,
      (∀ j : Fin k, 0 < d q ω ⟨j.1, lt_of_lt_of_le j.2 hk⟩) ∧
      (subB U W k q ω * Sigma * (subB U W k q ω)ᵀ).PosDef ∧ (subG hnc_le U W α k q ω).PosDef)
    (hBSB_inv_bigO : IsBigOInProb μ l
      (fun q ω ↦ ‖(subB U W k q ω * Sigma * (subB U W k q ω)ᵀ)⁻¹‖)
      (fun q ↦ (lambdaMinWithin hk₀ (hM q) (W q))⁻¹))
    (hG_inv_bigO : IsBigOInProb μ l (fun q ω ↦ ‖(subG hnc_le U W α k q ω)⁻¹‖)
      (fun q ↦ (lambdaMinWithin hk₀ (hM q) (W q) * (n q : ℝ))⁻¹)) :
    IsLittleOInProb μ l (fun q ω ↦
      ‖(subG hnc_le U W α k q ω)⁻¹ - (subB U W k q ω * ((n_c q : ℝ) • Sigma) *
        (subB U W k q ω)ᵀ)⁻¹‖) (fun q ↦ (lambdaMinWithin hk₀ (hM q) (W q) * (n q : ℝ))⁻¹) := by
  have hnc_tend := nc_tendsto hnc_pos hn
  obtain ⟨c_nc, hcnc_pos, hcnc_ev⟩ := hnc_pos
  obtain ⟨C_W, hCW_pos, hW_ev⟩ := norm_W_eventually_le_sqrt hk₀ hM hW_cond1
  have hα_c : ∀ᶠ q in l, IsZeroMeanCovFourthMomentCols
      (fun ω ↦ negControlSubmatrix (hnc_le q) (α q ω)) (μ q) Sigma M₄ :=
    hα.mono fun q hq ↦ by
      simpa only [negControlSubmatrix_eq_submatrix] using
        hq.submatrix_cols (e := fun j : Fin (n_c q) ↦ ⟨j.1, lt_of_lt_of_le j.2 (hnc_le q)⟩)
          fun _ _ hij ↦ Fin.ext (by simpa using congrArg Fin.val hij)
  have hcov_c := sampleCov_sub_isLittleOInProb hnc_tend hα_c
  have hnc_bigO : IsBigOInProb μ l (fun q _ ↦ (n_c q : ℝ)⁻¹) (fun q ↦ (n q : ℝ)⁻¹) :=
    isBigOInProb_of_le_const (C := c_nc⁻¹) (by
      filter_upwards [hcnc_ev, hn.eventually (eventually_gt_atTop 0)] with q hcnc hnq _
      rw [abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)),
        abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
      exact (inv_anti₀ (mul_pos hcnc_pos (Nat.cast_pos.mpr hnq)) hcnc).trans_eq (by ring))
  have hGc_inv_bigO : IsBigOInProb μ l
      (fun q ω ↦ ‖(subB U W k q ω * ((n_c q : ℝ) • Sigma) * (subB U W k q ω)ᵀ)⁻¹‖)
      (fun q ↦ (lambdaMinWithin hk₀ (hM q) (W q) * (n q : ℝ))⁻¹) :=
    ((hnc_bigO.mul hBSB_inv_bigO).congr_withProb (hgood_G.mono (by
      filter_upwards [hnc_tend.eventually (eventually_gt_atTop 0)] with q hncq ω ⟨_, _, hBSB_pd, _⟩
      have hnc_r : (0 : ℝ) < n_c q := Nat.cast_pos.mpr hncq
      rw [show subB U W k q ω * ((n_c q : ℝ) • Sigma) * (subB U W k q ω)ᵀ =
        (n_c q : ℝ) • (subB U W k q ω * Sigma * (subB U W k q ω)ᵀ) by
        simp [Matrix.mul_smul, Matrix.smul_mul],
        inv_smul_pos hnc_r ((Matrix.isUnit_iff_isUnit_det _).mp hBSB_pd.isUnit), norm_smul,
        Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnc_r)]))).mono (C := 1)
      (Eventually.of_forall fun q ↦ by
        rw [one_mul, abs_of_nonneg (inv_nonneg.mpr (mul_nonneg (lambdaMinWithin_nonneg hk₀ (hM q)
          (W q)) (Nat.cast_nonneg _))), abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)),
          abs_of_nonneg (inv_nonneg.mpr (lambdaMinWithin_nonneg hk₀ (hM q) (W q))), mul_comm,
          mul_inv])
  have hB2 : IsBigOInProb μ l (fun q ω ↦ (n_c q : ℝ) * ‖subB U W k q ω‖ ^ 2)
      (fun q ↦ lambdaMinWithin hk₀ (hM q) (W q) * (n q : ℝ)) :=
    isBigOInProb_of_le_const (C := C_W) (by
      filter_upwards [hW_ev, hW_cond2.eventually (eventually_gt_atTop 0), hU] with q hWq hlam hUq ω
      have hBle : ‖subB U W k q ω‖ ≤ ‖W q‖ := (l2_opNorm_mul_le _ _).trans (by
        rw [l2_opNorm_transpose]
        exact mul_le_of_le_one_left (norm_nonneg _) (l2_opNorm_safeFirstCols_le_one (hUq ω)))
      have hsq : ‖subB U W k q ω‖ ^ 2 ≤ C_W * lambdaMinWithin hk₀ (hM q) (W q) :=
        (pow_le_pow_left₀ (norm_nonneg _) (hBle.trans hWq) 2).trans_eq
          (by rw [mul_pow, Real.sq_sqrt hCW_pos.le, Real.sq_sqrt hlam.le])
      rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)),
        abs_of_nonneg (mul_nonneg hlam.le (Nat.cast_nonneg _))]
      exact (mul_le_mul (Nat.cast_le.mpr (hnc_le q)) hsq (sq_nonneg _)
        (Nat.cast_nonneg _)).trans_eq (by ring))
  have hres_diff : IsLittleOInProb μ l
      (fun q ω ↦ ‖subB U W k q ω * ((n_c q : ℝ) • Sigma) * (subB U W k q ω)ᵀ -
        subG hnc_le U W α k q ω‖) (fun q ↦ lambdaMinWithin hk₀ (hM q) (W q) * (n q : ℝ)) := by
    refine isLittleO_nn ((hB2.mul_isLittleOInProb hcov_c).mono (C := 1)
      (Eventually.of_forall fun _ ↦ by simp)) (Eventually.of_forall fun _ _ ↦ norm_nonneg _) ?_
    filter_upwards [hnc_tend.eventually (eventually_gt_atTop 0)] with q hncq ω
    have hnc_r : (0 : ℝ) < n_c q := Nat.cast_pos.mpr hncq
    rw [show subB U W k q ω * ((n_c q : ℝ) • Sigma) * (subB U W k q ω)ᵀ -
        subG hnc_le U W α k q ω = -(n_c q : ℝ) • (subB U W k q ω * ((n_c q : ℝ)⁻¹ •
          subAc hnc_le α q ω - Sigma) * (subB U W k q ω)ᵀ) by
      rw [neg_smul, smul_inv_smul_sub_mul hnc_r.ne']
      simp only [subG, Matrix.smul_mul, Matrix.mul_smul]; abel,
      neg_smul, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hnc_r, mul_assoc]
    exact mul_le_mul_of_nonneg_left (l2_opNorm_mul_mul_transpose_le _ _) hnc_r.le
  have hr_pos : ∀ᶠ q in l, lambdaMinWithin hk₀ (hM q) (W q) * (n q : ℝ) ≠ 0 := by
    filter_upwards [hW_cond2.eventually (eventually_gt_atTop 0),
      hn.eventually (eventually_gt_atTop 0)] with q hlam hnq
    exact (mul_pos hlam (Nat.cast_pos.mpr hnq)).ne'
  refine isLittleO_of_le_wp (hgood_G.mono (by
    filter_upwards [hnc_tend.eventually (eventually_gt_atTop 0)] with
      q hncq ω ⟨_, _, hBSB_pd, hG_pd⟩
    have hGc_pd := (show subB U W k q ω * ((n_c q : ℝ) • Sigma) * (subB U W k q ω)ᵀ =
      (n_c q : ℝ) • (subB U W k q ω * Sigma * (subB U W k q ω)ᵀ) by
      simp [Matrix.smul_mul, Matrix.mul_smul]) ▸ hBSB_pd.smul (Nat.cast_pos (α := ℝ).mpr hncq)
    rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)]
    exact Matrix.l2_opNorm_inv_sub_inv_le hGc_pd.isUnit hG_pd.isUnit))
    (((hG_inv_bigO.mul_isLittleOInProb hres_diff).mul_isBigOInProb hGc_inv_bigO).mono (C := 1)
      (s := fun q ↦ (lambdaMinWithin hk₀ (hM q) (W q) * (n q : ℝ))⁻¹) (hr_pos.mono fun q hq ↦ by
        rw [one_mul, abs_mul, abs_mul, abs_inv, inv_mul_cancel₀ (abs_ne_zero.mpr hq), one_mul]))
end

section
include hk₀ hnc_le hM hn hms hW_cond1 hW_cond2 hα hε_op hY hβ_nc hU

private lemma subspace_Q_bounds {k : ℕ}
    (hgood_G : WithProbTendstoOne μ l fun q ω ↦ ∃ hk : k ≤ m q,
      (∀ j : Fin k, 0 < d q ω ⟨j.1, lt_of_lt_of_le j.2 hk⟩) ∧ (subG hnc_le U W α k q ω).PosDef)
    (hG_inv_bigO : IsBigOInProb μ l (fun q ω ↦ ‖(subG hnc_le U W α k q ω)⁻¹‖)
      (fun q ↦ (lambdaMinWithin hk₀ (hM q) (W q) * (n q : ℝ))⁻¹)) :
    let sr := fun q ↦ Real.sqrt (lambdaMinWithin hk₀ (hM q) (W q) * (n q : ℝ))
    (WithProbTendstoOne μ l fun q ω ↦ ∃ hk : k ≤ m q,
      (∀ j : Fin k, 0 < d q ω ⟨j.1, lt_of_lt_of_le j.2 hk⟩) ∧ (subG hnc_le U W α k q ω).PosDef ∧
      IsUnit (1 + subDelta hnc_le U W α ε k q ω * (subG hnc_le U W α k q ω)⁻¹).det ∧
      ((subUk U k q ω)ᵀ * negControlSubmatrix (hnc_le q) (Y q ω) *
        (negControlSubmatrix (hnc_le q) (Y q ω))ᵀ * subUk U k q ω).PosDef) ∧
    IsBigOInProb μ l (fun q ω ↦ ‖subB U W k q ω * α q ω‖) sr ∧
    IsLittleOInProb μ l (fun q ω ↦ ‖(subUk U k q ω)ᵀ * ε q ω‖) sr ∧
    IsBigOInProb μ l (fun q ω ↦ ‖subH hnc_le U W α k q ω * (subG hnc_le U W α k q ω)⁻¹‖)
      (fun _ ↦ 1) ∧
    IsLittleOInProb μ l (fun q ω ↦ ‖subGamma hnc_le U W α ε k q ω * (subG hnc_le U W α k q ω)⁻¹‖)
      (fun _ ↦ 1) ∧
    IsBigOInProb μ l
      (fun q ω ↦ ‖(1 + subDelta hnc_le U W α ε k q ω * (subG hnc_le U W α k q ω)⁻¹)⁻¹‖)
      (fun _ ↦ 1) ∧
    IsLittleOInProb μ l
      (fun q ω ↦ ‖(1 + subDelta hnc_le U W α ε k q ω * (subG hnc_le U W α k q ω)⁻¹)⁻¹ - 1‖)
      (fun _ ↦ 1) := by
  let r : ι → ℝ := fun q ↦ lambdaMinWithin hk₀ (hM q) (W q) * (n q : ℝ)
  let sr : ι → ℝ := fun q ↦ Real.sqrt (r q)
  have hr_nn : ∀ᶠ q in l, 0 ≤ r q := Eventually.of_forall fun q ↦
    mul_nonneg (lambdaMinWithin_nonneg hk₀ (hM q) (W q)) (Nat.cast_nonneg _)
  have hr_pos : ∀ᶠ q in l, r q ≠ 0 := by
    filter_upwards [hW_cond2.eventually (eventually_gt_atTop 0),
      hn.eventually (eventually_gt_atTop 0)] with q hlam hnq
    exact (mul_pos hlam (Nat.cast_pos.mpr hnq)).ne'
  obtain ⟨C_W, _, hW_ev⟩ := norm_W_eventually_le_sqrt hk₀ hM hW_cond1
  have hW_bigO : IsBigOInProb μ l (fun q _ ↦ ‖W q‖)
      (fun q ↦ Real.sqrt (lambdaMinWithin hk₀ (hM q) (W q))) :=
    isBigOInProb_of_le_const (C := Real.sqrt C_W) (hW_ev.mono fun q hq _ ↦ by
      simpa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)] using hq)
  have hUkT_bigO : IsBigOInProb μ l (fun q ω ↦ ‖(subUk U k q ω)ᵀ‖) (fun _ ↦ 1) := by
    simpa only [l2_opNorm_transpose] using isBigOInProb_of_le_const (C := 1)
      (hU.mono fun q hUq ω ↦ by
        simpa [abs_of_nonneg (norm_nonneg _)] using l2_opNorm_safeFirstCols_le_one (hUq ω))
  have hα_bigO := norm_cols_isBigOInProb hα
  have hαc_bigO : IsBigOInProb μ l (fun q ω ↦ ‖negControlSubmatrix (hnc_le q) (α q ω)‖)
      (fun q ↦ Real.sqrt (n q : ℝ)) := isBigO_nn hα_bigO (Eventually.of_forall fun _ _ ↦
    norm_nonneg _) (Eventually.of_forall fun q ω ↦ l2_opNorm_negControlSubmatrix_le (hnc_le q) _)
  have hεc_o : IsLittleOInProb μ l (fun q ω ↦ ‖negControlSubmatrix (hnc_le q) (ε q ω)‖) sr :=
    isLittleO_nn hε_op (Eventually.of_forall fun _ _ ↦ norm_nonneg _)
      (Eventually.of_forall fun q ω ↦ l2_opNorm_negControlSubmatrix_le (hnc_le q) _)
  have hξ_o : IsLittleOInProb μ l (fun q ω ↦ ‖(subUk U k q ω)ᵀ * ε q ω‖) sr := by
    simpa only [one_mul] using isBigO_norm_mul_littleO hUkT_bigO hε_op
  have hξc_o : IsLittleOInProb μ l
      (fun q ω ↦ ‖(subUk U k q ω)ᵀ * negControlSubmatrix (hnc_le q) (ε q ω)‖) sr := by
    simpa only [one_mul] using isBigO_norm_mul_littleO hUkT_bigO hεc_o
  have hηc_o : IsLittleOInProb μ l
      (fun q ω ↦ ‖centeringPerp (m q) * negControlSubmatrix (hnc_le q) (ε q ω)‖) sr :=
    isLittleO_nn hεc_o (Eventually.of_forall fun _ _ ↦ norm_nonneg _) (by
      filter_upwards [hms.eventually (eventually_gt_atTop 0)] with q hm_pos ω
      exact (l2_opNorm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _)
        (l2_opNorm_centeringPerp_le_one (by omega))))
  have hB_bigO : IsBigOInProb μ l (fun q ω ↦ ‖subB U W k q ω‖)
      (fun q ↦ Real.sqrt (lambdaMinWithin hk₀ (hM q) (W q))) := by
    simpa only [one_mul] using isBigO_norm_mul hUkT_bigO hW_bigO
  have hlam_nn : ∀ᶠ q in l, 0 ≤ lambdaMinWithin hk₀ (hM q) (W q) :=
    Eventually.of_forall fun q ↦ lambdaMinWithin_nonneg hk₀ (hM q) (W q)
  have hBα_bigO := isBigO_norm_mul_sqrt hlam_nn hB_bigO hα_bigO
  have hBαc_bigO := isBigO_norm_mul_sqrt hlam_nn hB_bigO hαc_bigO
  have hWαc_bigO := isBigO_norm_mul_sqrt hlam_nn hW_bigO hαc_bigO
  have hξct : IsLittleOInProb μ l
      (fun q ω ↦ ‖((subUk U k q ω)ᵀ * negControlSubmatrix (hnc_le q) (ε q ω))ᵀ‖) sr := by
    simpa only [l2_opNorm_transpose] using hξc_o
  have hBαct : IsBigOInProb μ l
      (fun q ω ↦ ‖(subB U W k q ω * negControlSubmatrix (hnc_le q) (α q ω))ᵀ‖) sr := by
    simpa only [l2_opNorm_transpose] using hBαc_bigO
  have hΔ_o : IsLittleOInProb μ l (fun q ω ↦ ‖subDelta hnc_le U W α ε k q ω‖) r := by
    have hΔ1 : IsLittleOInProb μ l (fun q ω ↦ ‖subB U W k q ω *
        negControlSubmatrix (hnc_le q) (α q ω) *
        ((subUk U k q ω)ᵀ * negControlSubmatrix (hnc_le q) (ε q ω))ᵀ‖) r :=
      isLittleO_sqrt_sq hr_nn (isBigO_norm_mul_littleO hBαc_bigO hξct)
    exact isLittleO_norm_add
      (isLittleO_norm_add hΔ1 (by simpa only [l2_opNorm_transpose] using hΔ1))
      (isLittleO_sqrt_sq hr_nn (isLittleO_norm_mul_bigO hξc_o hξct.to_isBigOInProb))
  have hΔG_o := isLittleO_norm_mul_inv hr_pos hΔ_o hG_inv_bigO
  have hgood_all : WithProbTendstoOne μ l fun q ω ↦ ∃ hk : k ≤ m q,
      (∀ j : Fin k, 0 < d q ω ⟨j.1, lt_of_lt_of_le j.2 hk⟩) ∧ (subG hnc_le U W α k q ω).PosDef ∧
      IsUnit (1 + subDelta hnc_le U W α ε k q ω * (subG hnc_le U W α k q ω)⁻¹).det ∧
      ((subUk U k q ω)ᵀ * negControlSubmatrix (hnc_le q) (Y q ω) *
        (negControlSubmatrix (hnc_le q) (Y q ω))ᵀ * subUk U k q ω).PosDef ∧
      ‖(1 + subDelta hnc_le U W α ε k q ω * (subG hnc_le U W α k q ω)⁻¹)⁻¹‖ ≤ 2 ∧
      ‖(1 + subDelta hnc_le U W α ε k q ω * (subG hnc_le U W α k q ω)⁻¹)⁻¹ - 1‖ ≤
        2 * ‖subDelta hnc_le U W α ε k q ω * (subG hnc_le U W α k q ω)⁻¹‖ := by
    refine (hgood_G.and (hΔG_o.withProbTendstoOne_le (by norm_num : (0 : ℝ) < 1 / 2))).mono ?_
    filter_upwards [hY, hβ_nc, hU] with q hYq hβq hUq ω ⟨⟨hk, hd, hG⟩, hQ⟩
    obtain ⟨hQdet, hQinv, hQsub⟩ := isUnit_one_add_and_inv_norm_le
      (by simpa [abs_of_nonneg (norm_nonneg _)] using hQ)
    have hgram := gram_Yc_eq_add (hM q) (Y q ω) (hUq ω) hk hd
      (negControlSubmatrix_Y_eq (hnc_le q) (hYq ω) hβq)
    have hgram_eq : (subUk U k q ω)ᵀ * negControlSubmatrix (hnc_le q) (Y q ω) *
        (negControlSubmatrix (hnc_le q) (Y q ω))ᵀ * subUk U k q ω =
        (1 + subDelta hnc_le U W α ε k q ω * (subG hnc_le U W α k q ω)⁻¹) *
          subG hnc_le U W α k q ω := by
      rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc (subDelta hnc_le U W α ε k q ω),
        Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hG.isUnit), Matrix.mul_one]
      dsimp only [subG, subAc, subDelta, subB, subUk]; rw [safeFirstCols_eq_of_le hk]
      simpa only [Matrix.mul_assoc] using hgram
    have hgram_psd : ((subUk U k q ω)ᵀ * negControlSubmatrix (hnc_le q) (Y q ω) *
        (negControlSubmatrix (hnc_le q) (Y q ω))ᵀ * subUk U k q ω).PosSemidef := by
      simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc] using
        posSemidef_transpose_mul ((negControlSubmatrix (hnc_le q) (Y q ω))ᵀ * subUk U k q ω)
    exact ⟨hk, hd, hG, hQdet, hgram_psd.posDef_iff_det_ne_zero.mpr (by
      rw [hgram_eq, Matrix.det_mul]
      exact mul_ne_zero (isUnit_iff_ne_zero.mp hQdet) hG.det_pos.ne'),
      hQinv, hQsub⟩
  have hH_bigO : IsBigOInProb μ l (fun q ω ↦ ‖subH hnc_le U W α k q ω‖) r :=
    ((isBigO_norm_mul hWαc_bigO hBαct).mono (C := 1) (hr_nn.mono fun _ hq ↦ by
      rw [one_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), Real.mul_self_sqrt hq,
        abs_of_nonneg hq])).congr_withProb (WithProbTendstoOne.eventually_forall
      (Eventually.of_forall fun _ _ ↦ by
        simp [subH, subAc, subB, Matrix.transpose_mul, Matrix.mul_assoc]))
  have hHG_bigO : IsBigOInProb μ l
      (fun q ω ↦ ‖subH hnc_le U W α k q ω * (subG hnc_le U W α k q ω)⁻¹‖) (fun _ ↦ 1) :=
    (isBigO_norm_mul hH_bigO hG_inv_bigO).mono (C := 1) (hr_pos.mono fun _ hq ↦ by
      rw [one_mul, abs_mul, abs_inv, mul_inv_cancel₀ (abs_ne_zero.mpr hq), abs_one])
  have hΓ_o : IsLittleOInProb μ l (fun q ω ↦ ‖subGamma hnc_le U W α ε k q ω‖) r := by
    have h1 := isLittleO_sqrt_sq hr_nn (isBigO_norm_mul_littleO hWαc_bigO hξct)
    have h2 := isLittleO_sqrt_sq hr_nn (isLittleO_norm_mul_bigO hηc_o hBαct)
    have h3 := isLittleO_sqrt_sq hr_nn (isLittleO_norm_mul_bigO hηc_o hξct.to_isBigOInProb)
    simpa only [subGamma, Matrix.transpose_mul, Matrix.mul_assoc] using
      isLittleO_norm_add (isLittleO_norm_add h1 h2) h3
  exact ⟨hgood_all.mono (Eventually.of_forall fun _ _ ⟨hk, hd, hG, hQdet, hgp, _, _⟩ ↦
    ⟨hk, hd, hG, hQdet, hgp⟩), hBα_bigO, hξ_o, hHG_bigO,
    isLittleO_norm_mul_inv hr_pos hΓ_o hG_inv_bigO,
    isBigO_of_wp_le (C := 2) (hgood_all.mono (Eventually.of_forall fun _ _ ⟨_, _, _, _, _, hQi, _⟩ ↦
      by simpa [abs_of_nonneg (norm_nonneg _)] using hQi)),
    isLittleO_of_le_wp (hgood_all.mono (Eventually.of_forall fun _ _ ⟨_, _, _, _, _, _, hQs⟩ ↦
      by rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)])) (hΔG_o.smul 2)⟩
end

section
include hk₀ hnc_le hM hn hms hW_orth hW_cond1 hW_cond2 hα hε_op hY hβ_nc hU

private lemma subspace_T_bounds {k : ℕ}
    (hgood_G : WithProbTendstoOne μ l fun q ω ↦ ∃ hk : k ≤ m q,
      (∀ j : Fin k, 0 < d q ω ⟨j.1, lt_of_lt_of_le j.2 hk⟩) ∧ (subG hnc_le U W α k q ω).PosDef)
    (hG_inv_bigO : IsBigOInProb μ l (fun q ω ↦ ‖(subG hnc_le U W α k q ω)⁻¹‖)
      (fun q ↦ (lambdaMinWithin hk₀ (hM q) (W q) * (n q : ℝ))⁻¹)) :
    (WithProbTendstoOne μ l fun q ω ↦ ∃ hk : k ≤ m q,
      (∀ j : Fin k, 0 < d q ω ⟨j.1, lt_of_lt_of_le j.2 hk⟩) ∧ (subG hnc_le U W α k q ω).PosDef ∧
      IsUnit (1 + subDelta hnc_le U W α ε k q ω * (subG hnc_le U W α k q ω)⁻¹).det ∧
      ((subUk U k q ω)ᵀ * negControlSubmatrix (hnc_le q) (Y q ω) *
        (negControlSubmatrix (hnc_le q) (Y q ω))ᵀ * subUk U k q ω).PosDef) ∧
    IsLittleOInProb μ l (fun q ω ↦ ‖ruvEstimate (hnc_le q) (U q ω) k (Y q ω) -
        subH hnc_le U W α k q ω * (subG hnc_le U W α k q ω)⁻¹ * subB U W k q ω * α q ω‖)
      (fun q ↦ Real.sqrt (lambdaMinWithin hk₀ (hM q) (W q) * (n q : ℝ))) ∧
    IsLittleOInProb μ l (fun q ω ↦ |frobNormSq (ruvEstimate (hnc_le q) (U q ω) k (Y q ω)) -
        frobNormSq (subH hnc_le U W α k q ω * (subG hnc_le U W α k q ω)⁻¹ *
          subB U W k q ω * α q ω)|)
      (fun q ↦ lambdaMinWithin hk₀ (hM q) (W q) * (n q : ℝ)) := by
  let r : ι → ℝ := fun q ↦ lambdaMinWithin hk₀ (hM q) (W q) * (n q : ℝ)
  let sr : ι → ℝ := fun q ↦ Real.sqrt (r q)
  have hr_nn : ∀ᶠ q in l, 0 ≤ r q := Eventually.of_forall fun q ↦
    mul_nonneg (lambdaMinWithin_nonneg hk₀ (hM q) (W q)) (Nat.cast_nonneg _)
  obtain ⟨hgood_all, hBα_bigO, hξ_o, hHG_bigO, hΓG_o, hQ_bigO, hQsub_o⟩ :=
    subspace_Q_bounds hk₀ hnc_le hM hn hms hW_cond1 hW_cond2 hα hε_op hY hβ_nc hU
      hgood_G hG_inv_bigO
  have hA1_o : IsLittleOInProb μ l (fun q ω ↦ ‖subH hnc_le U W α k q ω *
      (subG hnc_le U W α k q ω)⁻¹ * ((1 + subDelta hnc_le U W α ε k q ω *
        (subG hnc_le U W α k q ω)⁻¹)⁻¹ - 1) + subGamma hnc_le U W α ε k q ω *
      (subG hnc_le U W α k q ω)⁻¹ * (1 + subDelta hnc_le U W α ε k q ω *
        (subG hnc_le U W α k q ω)⁻¹)⁻¹‖) (fun _ ↦ 1) := by
    simpa only [mul_one] using isLittleO_norm_add (isBigO_norm_mul_littleO hHG_bigO hQsub_o)
      (isLittleO_norm_mul_bigO hΓG_o hQ_bigO)
  have hA2_bigO : IsBigOInProb μ l (fun q ω ↦ ‖(subH hnc_le U W α k q ω *
      (subG hnc_le U W α k q ω)⁻¹ + subGamma hnc_le U W α ε k q ω *
        (subG hnc_le U W α k q ω)⁻¹) * (1 + subDelta hnc_le U W α ε k q ω *
        (subG hnc_le U W α k q ω)⁻¹)⁻¹‖) (fun _ ↦ 1) := by
    simpa only [mul_one] using isBigO_norm_mul (isBigO_nn (hHG_bigO.add hΓG_o.to_isBigOInProb)
      (Eventually.of_forall fun _ _ ↦ norm_nonneg _)
      (Eventually.of_forall fun _ _ ↦ norm_add_le _ _)) hQ_bigO
  have hE1_prod : IsLittleOInProb μ l (fun q ω ↦ ‖subH hnc_le U W α k q ω *
      (subG hnc_le U W α k q ω)⁻¹ * ((1 + subDelta hnc_le U W α ε k q ω *
        (subG hnc_le U W α k q ω)⁻¹)⁻¹ - 1) + subGamma hnc_le U W α ε k q ω *
      (subG hnc_le U W α k q ω)⁻¹ * (1 + subDelta hnc_le U W α ε k q ω *
        (subG hnc_le U W α k q ω)⁻¹)⁻¹‖ * ‖subB U W k q ω * α q ω‖) sr := by
    simpa only [one_mul] using hA1_o.mul_isBigOInProb hBα_bigO
  have hE2_prod : IsLittleOInProb μ l (fun q ω ↦ ‖(subH hnc_le U W α k q ω *
      (subG hnc_le U W α k q ω)⁻¹ + subGamma hnc_le U W α ε k q ω *
        (subG hnc_le U W α k q ω)⁻¹) * (1 + subDelta hnc_le U W α ε k q ω *
        (subG hnc_le U W α k q ω)⁻¹)⁻¹‖ * ‖(subUk U k q ω)ᵀ * ε q ω‖) sr := by
    simpa only [one_mul] using hA2_bigO.mul_isLittleOInProb hξ_o
  have hdecomp_wp : WithProbTendstoOne μ l fun q ω ↦
      ruvEstimate (hnc_le q) (U q ω) k (Y q ω) - subH hnc_le U W α k q ω *
        (subG hnc_le U W α k q ω)⁻¹ * subB U W k q ω * α q ω =
      (subH hnc_le U W α k q ω * (subG hnc_le U W α k q ω)⁻¹ *
          ((1 + subDelta hnc_le U W α ε k q ω * (subG hnc_le U W α k q ω)⁻¹)⁻¹ - 1) +
        subGamma hnc_le U W α ε k q ω * (subG hnc_le U W α k q ω)⁻¹ *
          (1 + subDelta hnc_le U W α ε k q ω * (subG hnc_le U W α k q ω)⁻¹)⁻¹) *
        (subB U W k q ω * α q ω) + (subH hnc_le U W α k q ω * (subG hnc_le U W α k q ω)⁻¹ +
        subGamma hnc_le U W α ε k q ω * (subG hnc_le U W α k q ω)⁻¹) *
        (1 + subDelta hnc_le U W α ε k q ω * (subG hnc_le U W α k q ω)⁻¹)⁻¹ *
        ((subUk U k q ω)ᵀ * ε q ω) := by
    refine hgood_all.mono ?_
    filter_upwards [hW_orth, hY, hβ_nc, hU] with q hWq hYq hβq hUq ω ⟨hk, hd, hG, hQdet, _⟩
    have hdec := ruvWHat_mul_ruvAlphaHat_decomp (hnc_le q) (hM q) hWq (hYq ω)
      (negControlSubmatrix_Y_eq (hnc_le q) (hYq ω) hβq) (hUq ω) hk hd
    dsimp only [subH, subG, subAc, subDelta, subGamma, subB, subUk] at hG hQdet ⊢
    rw [safeFirstCols_eq_of_le hk] at hG hQdet ⊢
    rw [ruvEstimate_eq_of_le hk, hdec ((Matrix.isUnit_iff_isUnit_det _).mp hG.isUnit) hQdet]
    simp only [Matrix.add_mul, Matrix.mul_assoc]; abel
  have herr_op : IsLittleOInProb μ l (fun q ω ↦ ‖ruvEstimate (hnc_le q) (U q ω) k (Y q ω) -
      subH hnc_le U W α k q ω * (subG hnc_le U W α k q ω)⁻¹ * subB U W k q ω * α q ω‖) sr :=
    isLittleO_of_le_wp (hdecomp_wp.mono (Eventually.of_forall fun q ω heq ↦ by
      rw [heq, abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)]
      exact (norm_add_le _ _).trans (add_le_add (l2_opNorm_mul_le _ _) (l2_opNorm_mul_le _ _))))
      (hE1_prod.add hE2_prod)
  have herr_frob_rem : IsLittleOInProb μ l (fun q ω ↦ frobNormSq
      (ruvEstimate (hnc_le q) (U q ω) k (Y q ω) - subH hnc_le U W α k q ω *
        (subG hnc_le U W α k q ω)⁻¹ * subB U W k q ω * α q ω)) r := by
    have h1 := ((hE1_prod.pow 2 (by norm_num)).add (hE2_prod.pow 2 (by norm_num))).smul
      (2 * (k : ℝ))
    refine isLittleO_of_le_wp (hdecomp_wp.mono (Eventually.of_forall fun q ω heq ↦ by
      rw [heq, abs_of_nonneg (frobNormSq_nonneg _), abs_of_nonneg (mul_nonneg (by positivity)
        (add_nonneg (sq_nonneg _) (sq_nonneg _)))]
      calc frobNormSq _ ≤ 2 * frobNormSq _ + 2 * frobNormSq _ := frobNormSq_add_le _ _
        _ ≤ 2 * ((k : ℝ) * _) + 2 * ((k : ℝ) * _) :=
            add_le_add (mul_le_mul_of_nonneg_left (frobNormSq_mul_le_card_inner _ _) (by norm_num))
              (mul_le_mul_of_nonneg_left (frobNormSq_mul_le_card_inner _ _) (by norm_num))
        _ = 2 * (k : ℝ) * (_ ^ 2 + _ ^ 2) := by ring))
      (h1.mono (C := 1) (hr_nn.mono fun q hq ↦ by rw [one_mul, Real.sq_sqrt hq]))
  have hlead_sqrt : IsBigOInProb μ l (fun q ω ↦ Real.sqrt (frobNormSq
      (subH hnc_le U W α k q ω * (subG hnc_le U W α k q ω)⁻¹ * subB U W k q ω * α q ω))) sr := by
    refine (((hHG_bigO.mul hBα_bigO).smul (Real.sqrt (k : ℝ))).mono_le (C := 1)
      (Eventually.of_forall fun q ω ↦ ?_)).mono (C := 1) (Eventually.of_forall fun _ ↦ by
        rw [one_mul, one_mul, abs_of_nonneg (Real.sqrt_nonneg _)])
    rw [one_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (mul_nonneg
      (Real.sqrt_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))),
      Matrix.mul_assoc (subH hnc_le U W α k q ω * (subG hnc_le U W α k q ω)⁻¹)]
    exact (Real.sqrt_le_sqrt (frobNormSq_mul_le_card_inner _ _)).trans_eq (by
      rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (mul_nonneg (norm_nonneg _)
        (norm_nonneg _))])
  have herr_sqrt := isLittleO_sqrt_of_sq (Eventually.of_forall fun _ _ ↦ frobNormSq_nonneg _)
    (Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _) (herr_frob_rem.mono (C := 1)
      (hr_nn.mono fun q hq ↦ by rw [one_mul, Real.sq_sqrt hq]))
  refine ⟨hgood_all, herr_op, ?_⟩
  have hcross := isLittleO_sqrt_sq hr_nn ((hlead_sqrt.mul_isLittleOInProb herr_sqrt).smul 2)
  refine (hcross.add herr_frob_rem).mono_le (C := 1) (Eventually.of_forall fun q ω ↦ ?_)
  rw [one_mul, abs_abs, abs_of_nonneg (add_nonneg (by positivity) (frobNormSq_nonneg _))]
  conv_lhs => rw [show ruvEstimate (hnc_le q) (U q ω) k (Y q ω) = subH hnc_le U W α k q ω *
    (subG hnc_le U W α k q ω)⁻¹ * subB U W k q ω * α q ω + (ruvEstimate (hnc_le q) (U q ω) k
      (Y q ω) - subH hnc_le U W α k q ω * (subG hnc_le U W α k q ω)⁻¹ * subB U W k q ω * α q ω)
    by abel]
  exact (abs_frobNormSq_add_sub_le _ _).trans_eq (by ring)
end
end PrivateSubspace

/-- Core `1 ≤ k ≤ k₀` subspace, Gram, inverse, resolvent, and `T₁..T₄` remainder bounds under
general `‖ε‖ = o_P(√(λ_m n))`, exported for Theorems 1–5. -/
theorem subspace_bounds_of_le_k0 [∀ q, IsProbabilityMeasure (μ q)] {k : ℕ}
    (hk_pos : 1 ≤ k) (hk_k₀ : k ≤ k₀) (hnc_le : ∀ q, n_c q ≤ n q)
    (hnc_pos : ∃ c_nc > 0, ∀ᶠ q in l, c_nc * (n q : ℝ) ≤ (n_c q : ℝ))
    (hM : ∀ q, IsMappingMatrix (M q)) (hn : Tendsto n l atTop)
    (hms : Tendsto (fun q ↦ m q - s q) l atTop)
    (hW_orth : ∀ᶠ q in l, (onesCol (m q))ᵀ * W q = 0)
    (hW_cond1 : ∃ C_W > 0, ∀ᶠ q in l, lambdaMaxTotal (lt_of_lt_of_le hk_pos hk_k₀) (W q) ≤
      C_W * lambdaMinWithin (lt_of_lt_of_le hk_pos hk_k₀) (hM q) (W q))
    (hW_cond2 : Tendsto (fun q ↦ lambdaMinWithin (lt_of_lt_of_le hk_pos hk_k₀) (hM q) (W q)) l
      atTop) (hSigma : Sigma.PosDef)
    (hα : ∀ᶠ q in l, IsZeroMeanCovFourthMomentCols (α q) (μ q) Sigma M₄)
    (hε_op : IsLittleOInProb μ l (fun q ω ↦ ‖ε q ω‖)
      (fun q ↦ Real.sqrt (lambdaMinWithin (lt_of_lt_of_le hk_pos hk_k₀) (hM q) (W q) * (n q : ℝ))))
    (hY : ∀ᶠ q in l, ∀ ω, Y q ω = onesCol (m q) * mu q + M q * X q * beta q + W q * α q ω + ε q ω)
    (hβ_nc : ∀ᶠ q in l, negControlSubmatrix (hnc_le q) (beta q) = 0)
    (hU : ∀ᶠ q in l, ∀ ω, IsRuvEigendecomp
      (repPerp (M q) * Y q ω * (Y q ω)ᵀ * repPerp (M q)) (U q ω) (d q ω)) :
    let hk₀ : 0 < k₀ := lt_of_lt_of_le hk_pos hk_k₀
    let U_k := fun q ω ↦ safeFirstCols (U q ω) k; let B := fun q ω ↦ (U_k q ω)ᵀ * W q
    let Y_c := fun q ω ↦ negControlSubmatrix (hnc_le q) (Y q ω)
    let α_c := fun q ω ↦ negControlSubmatrix (hnc_le q) (α q ω)
    let ε_c := fun q ω ↦ negControlSubmatrix (hnc_le q) (ε q ω)
    let A_c := fun q ω ↦ α_c q ω * (α_c q ω)ᵀ
    let G := fun q ω ↦ B q ω * A_c q ω * (B q ω)ᵀ
    let H := fun q ω ↦ W q * A_c q ω * (B q ω)ᵀ
    let ξ_c := fun q ω ↦ (U_k q ω)ᵀ * ε_c q ω
    let Δ₁ := fun q ω ↦ B q ω * α_c q ω * (ξ_c q ω)ᵀ
    let Δ := fun q ω ↦ Δ₁ q ω + (Δ₁ q ω)ᵀ + ξ_c q ω * (ξ_c q ω)ᵀ
    (WithProbTendstoOne μ l fun q ω ↦ ∃ hk : k ≤ m q,
      (∀ j : Fin k, 0 < d q ω ⟨j.1, lt_of_lt_of_le j.2 hk⟩) ∧
      (B q ω * Sigma * (B q ω)ᵀ).PosDef ∧ (G q ω).PosDef ∧
      IsUnit (1 + Δ q ω * (G q ω)⁻¹).det ∧ ((U_k q ω)ᵀ * Y_c q ω * (Y_c q ω)ᵀ * U_k q ω).PosDef) ∧
    IsBigOInProb μ l (fun q ω ↦ ‖(B q ω * Sigma * (B q ω)ᵀ)⁻¹‖)
      (fun q ↦ (lambdaMinWithin hk₀ (hM q) (W q))⁻¹) ∧
    IsBigOInProb μ l (fun q ω ↦ ‖(G q ω)⁻¹‖)
      (fun q ↦ (lambdaMinWithin hk₀ (hM q) (W q) * (n q : ℝ))⁻¹) ∧
    IsLittleOInProb μ l (fun q ω ↦ ‖(G q ω)⁻¹ - (B q ω * ((n_c q : ℝ) • Sigma) * (B q ω)ᵀ)⁻¹‖)
      (fun q ↦ (lambdaMinWithin hk₀ (hM q) (W q) * (n q : ℝ))⁻¹) ∧
    IsLittleOInProb μ l
      (fun q ω ↦ ‖ruvEstimate (hnc_le q) (U q ω) k (Y q ω) - H q ω * (G q ω)⁻¹ * B q ω * α q ω‖)
      (fun q ↦ Real.sqrt (lambdaMinWithin hk₀ (hM q) (W q) * (n q : ℝ))) ∧
    IsLittleOInProb μ l
      (fun q ω ↦ |frobNormSq (ruvEstimate (hnc_le q) (U q ω) k (Y q ω)) -
        frobNormSq (H q ω * (G q ω)⁻¹ * B q ω * α q ω)|)
      (fun q ↦ lambdaMinWithin hk₀ (hM q) (W q) * (n q : ℝ)) := by
  dsimp only
  let hk₀ : 0 < k₀ := lt_of_lt_of_le hk_pos hk_k₀
  obtain ⟨hgood_G, hBSB_inv, hG_inv⟩ := subspace_G_bounds hk₀ hnc_le hnc_pos hM hn hms hW_cond1
    hW_cond2 hSigma hα hε_op hY hU hk_pos hk_k₀
  have hres_inv := subspace_G_inv_diff hk₀ hnc_le hnc_pos hM hn hW_cond1 hW_cond2 hα hU
    hgood_G hBSB_inv hG_inv
  obtain ⟨hQ_wp, herr_op, herr_frob⟩ := subspace_T_bounds hk₀ hnc_le hM hn hms hW_orth hW_cond1
    hW_cond2 hα hε_op hY hβ_nc hU (hgood_G.mono (Eventually.of_forall fun _ _ ⟨hk, hd, _, hG⟩ ↦
      ⟨hk, hd, hG⟩)) hG_inv
  exact ⟨(hgood_G.and hQ_wp).mono (Eventually.of_forall fun _ _ ⟨⟨hk, hd, hBSB, hG⟩, _, _, _, hQ,
    hgp⟩ ↦ ⟨hk, hd, hBSB, hG, hQ, hgp⟩), hBSB_inv, hG_inv, hres_inv, herr_op, herr_frob⟩

/-- Core `1 ≤ k ≤ k₀` subspace, Gram, inverse, and resolvent bounds without requiring
`(onesCol (m q))ᵀ * W q = 0`, enabling reuse on the replicated block `(M_r, W_r, Y_r)` in PRPS. -/
theorem subspace_gram_bounds_of_le_k0 [∀ q, IsProbabilityMeasure (μ q)] {k : ℕ}
    (hk_pos : 1 ≤ k) (hk_k₀ : k ≤ k₀) (hnc_le : ∀ q, n_c q ≤ n q)
    (hnc_pos : ∃ c_nc > 0, ∀ᶠ q in l, c_nc * (n q : ℝ) ≤ (n_c q : ℝ))
    (hM : ∀ q, IsMappingMatrix (M q)) (hn : Tendsto n l atTop)
    (hms : Tendsto (fun q ↦ m q - s q) l atTop)
    (hW_cond1 : ∃ C_W > 0, ∀ᶠ q in l, lambdaMaxTotal (lt_of_lt_of_le hk_pos hk_k₀) (W q) ≤
      C_W * lambdaMinWithin (lt_of_lt_of_le hk_pos hk_k₀) (hM q) (W q))
    (hW_cond2 : Tendsto (fun q ↦ lambdaMinWithin (lt_of_lt_of_le hk_pos hk_k₀) (hM q) (W q)) l
      atTop) (hSigma : Sigma.PosDef)
    (hα : ∀ᶠ q in l, IsZeroMeanCovFourthMomentCols (α q) (μ q) Sigma M₄)
    (hε_op : IsLittleOInProb μ l (fun q ω ↦ ‖ε q ω‖)
      (fun q ↦ Real.sqrt (lambdaMinWithin (lt_of_lt_of_le hk_pos hk_k₀) (hM q) (W q) * (n q : ℝ))))
    (hY : ∀ᶠ q in l, ∀ ω, Y q ω = onesCol (m q) * mu q + M q * X q * beta q + W q * α q ω + ε q ω)
    (hβ_nc : ∀ᶠ q in l, negControlSubmatrix (hnc_le q) (beta q) = 0)
    (hU : ∀ᶠ q in l, ∀ ω, IsRuvEigendecomp
      (repPerp (M q) * Y q ω * (Y q ω)ᵀ * repPerp (M q)) (U q ω) (d q ω)) :
    let hk₀ : 0 < k₀ := lt_of_lt_of_le hk_pos hk_k₀
    let U_k := fun q ω ↦ safeFirstCols (U q ω) k; let B := fun q ω ↦ (U_k q ω)ᵀ * W q
    let Y_c := fun q ω ↦ negControlSubmatrix (hnc_le q) (Y q ω)
    let α_c := fun q ω ↦ negControlSubmatrix (hnc_le q) (α q ω)
    let ε_c := fun q ω ↦ negControlSubmatrix (hnc_le q) (ε q ω)
    let A_c := fun q ω ↦ α_c q ω * (α_c q ω)ᵀ
    let G := fun q ω ↦ B q ω * A_c q ω * (B q ω)ᵀ
    let ξ_c := fun q ω ↦ (U_k q ω)ᵀ * ε_c q ω
    let Δ₁ := fun q ω ↦ B q ω * α_c q ω * (ξ_c q ω)ᵀ
    let Δ := fun q ω ↦ Δ₁ q ω + (Δ₁ q ω)ᵀ + ξ_c q ω * (ξ_c q ω)ᵀ
    (WithProbTendstoOne μ l fun q ω ↦ ∃ hk : k ≤ m q,
      (∀ j : Fin k, 0 < d q ω ⟨j.1, lt_of_lt_of_le j.2 hk⟩) ∧
      (B q ω * Sigma * (B q ω)ᵀ).PosDef ∧ (G q ω).PosDef ∧
      IsUnit (1 + Δ q ω * (G q ω)⁻¹).det ∧ ((U_k q ω)ᵀ * Y_c q ω * (Y_c q ω)ᵀ * U_k q ω).PosDef) ∧
    IsBigOInProb μ l (fun q ω ↦ ‖(B q ω * Sigma * (B q ω)ᵀ)⁻¹‖)
      (fun q ↦ (lambdaMinWithin hk₀ (hM q) (W q))⁻¹) ∧
    IsBigOInProb μ l (fun q ω ↦ ‖(G q ω)⁻¹‖)
      (fun q ↦ (lambdaMinWithin hk₀ (hM q) (W q) * (n q : ℝ))⁻¹) ∧
    IsLittleOInProb μ l (fun q ω ↦ ‖(G q ω)⁻¹ - (B q ω * ((n_c q : ℝ) • Sigma) * (B q ω)ᵀ)⁻¹‖)
      (fun q ↦ (lambdaMinWithin hk₀ (hM q) (W q) * (n q : ℝ))⁻¹) ∧
    IsBigOInProb μ l (fun q ω ↦ ‖B q ω * α q ω‖)
      (fun q ↦ Real.sqrt (lambdaMinWithin hk₀ (hM q) (W q) * (n q : ℝ))) ∧
    IsLittleOInProb μ l (fun q ω ↦ ‖(U_k q ω)ᵀ * ε q ω‖)
      (fun q ↦ Real.sqrt (lambdaMinWithin hk₀ (hM q) (W q) * (n q : ℝ))) ∧
    IsBigOInProb μ l (fun q ω ↦ ‖(1 + Δ q ω * (G q ω)⁻¹)⁻¹‖) (fun _ ↦ 1) ∧
    IsLittleOInProb μ l (fun q ω ↦ ‖(1 + Δ q ω * (G q ω)⁻¹)⁻¹ - 1‖) (fun _ ↦ 1) := by
  dsimp only
  let hk₀ : 0 < k₀ := lt_of_lt_of_le hk_pos hk_k₀
  obtain ⟨hgood_G, hBSB_inv, hG_inv⟩ := subspace_G_bounds hk₀ hnc_le hnc_pos hM hn hms hW_cond1
    hW_cond2 hSigma hα hε_op hY hU hk_pos hk_k₀
  have hres_inv := subspace_G_inv_diff hk₀ hnc_le hnc_pos hM hn hW_cond1 hW_cond2 hα hU
    hgood_G hBSB_inv hG_inv
  obtain ⟨hQ_wp, hBα_bigO, hξ_o, _, _, hQ_bigO, hQsub_o⟩ := subspace_Q_bounds hk₀ hnc_le hM hn hms
    hW_cond1 hW_cond2 hα hε_op hY hβ_nc hU (hgood_G.mono (Eventually.of_forall
      fun _ _ ⟨hk, hd, _, hG⟩ ↦ ⟨hk, hd, hG⟩)) hG_inv
  exact ⟨(hgood_G.and hQ_wp).mono (Eventually.of_forall fun _ _ ⟨⟨hk, hd, hBSB, hG⟩, _, _, _, hQ,
    hgp⟩ ↦ ⟨hk, hd, hBSB, hG, hQ, hgp⟩), hBSB_inv, hG_inv, hres_inv, hBα_bigO, hξ_o, hQ_bigO,
    hQsub_o⟩

end CoreSubspaceBounds

/-! ### 4. Main Theorem 1 (`k = k₀`) and Submatrix Corollaries -/
section MainTheorem1
variable {ι : Type*} {Ω : ι → Type*} [∀ q, MeasurableSpace (Ω q)] {μ : ∀ q, Measure (Ω q)}
  {l : Filter ι} {k₀ : ℕ} {m s p n n_c : ι → ℕ}
  {M : ∀ q, Matrix (Fin (m q)) (Fin (s q)) ℝ} {mu : ∀ q, Matrix (Fin 1) (Fin (n q)) ℝ}
  {X : ∀ q, Matrix (Fin (s q)) (Fin (p q)) ℝ} {beta : ∀ q, Matrix (Fin (p q)) (Fin (n q)) ℝ}
  {W : ∀ q, Matrix (Fin (m q)) (Fin k₀) ℝ} {α : ∀ q, Ω q → Matrix (Fin k₀) (Fin (n q)) ℝ}
  {ε Y : ∀ q, Ω q → Matrix (Fin (m q)) (Fin (n q)) ℝ}
  {U : ∀ q, Ω q → Matrix (Fin (m q)) (Fin (m q)) ℝ} {d : ∀ q, Ω q → Fin (m q) → ℝ}
  {Sigma : Matrix (Fin k₀) (Fin k₀) ℝ} {M₄ : ℝ}
  (hk₀ : 0 < k₀) (hnc_le : ∀ q, n_c q ≤ n q)
  (hnc_pos : ∃ c_nc > 0, ∀ᶠ q in l, c_nc * (n q : ℝ) ≤ (n_c q : ℝ))
  (hM : ∀ q, IsMappingMatrix (M q)) (hn : Tendsto n l atTop)
  (hms : Tendsto (fun q ↦ m q - s q) l atTop) (hW_orth : ∀ᶠ q in l, (onesCol (m q))ᵀ * W q = 0)
  (hW_cond1 : ∃ C_W > 0, ∀ᶠ q in l,
    lambdaMaxTotal hk₀ (W q) ≤ C_W * lambdaMinWithin hk₀ (hM q) (W q))
  (hW_cond2 : Tendsto (fun q ↦ lambdaMinWithin hk₀ (hM q) (W q)) l atTop)
  (hSigma : Sigma.PosDef) (hα : ∀ᶠ q in l, IsZeroMeanCovFourthMomentCols (α q) (μ q) Sigma M₄)
  (hβ_nc : ∀ᶠ q in l, negControlSubmatrix (hnc_le q) (beta q) = 0)
  (hU : ∀ᶠ q in l, ∀ ω, IsRuvEigendecomp
    (repPerp (M q) * Y q ω * (Y q ω)ᵀ * repPerp (M q)) (U q ω) (d q ω))

section GeneralNoiseMain
variable (hε_op : IsLittleOInProb μ l (fun q ω ↦ ‖ε q ω‖)
    (fun q ↦ Real.sqrt (lambdaMinWithin hk₀ (hM q) (W q) * (n q : ℝ))))
  (hY : ∀ᶠ q in l, ∀ ω, Y q ω = onesCol (m q) * mu q + M q * X q * beta q + W q * α q ω + ε q ω)
include hk₀ hnc_le hnc_pos hM hn hms hW_orth hW_cond1 hW_cond2 hSigma hα hβ_nc hU hε_op hY

/-- At `k = k₀`, `ruvEstimate` approximates `W α` to order `o_P(√(λ_m n))` under general noise
`‖ε‖ = o_P(√(λ_m n))`. -/
theorem ruvEstimate_k0_sub_isLittleOInProb [∀ q, IsProbabilityMeasure (μ q)] :
    IsLittleOInProb μ l
      (fun q ω ↦ ‖ruvEstimate (hnc_le q) (U q ω) k₀ (Y q ω) - W q * α q ω‖)
      (fun q ↦ Real.sqrt (lambdaMinWithin hk₀ (hM q) (W q) * (n q : ℝ))) := by
  obtain ⟨hwp, _, _, _, herr_op, _⟩ := subspace_bounds_of_le_k0 hk₀ le_rfl hnc_le hnc_pos hM hn hms
    hW_orth hW_cond1 hW_cond2 hSigma hα hε_op hY hβ_nc hU
  refine isLittleO_of_le_wp (hwp.mono (Eventually.of_forall fun q ω ⟨_, _, _, hG, _, _⟩ ↦ ?_))
    herr_op
  have hdet := hG.det_pos; rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at hdet
  rw [leadingTerm_eq_W_mul_alpha (W q) (α q ω)
    (isUnit_iff_ne_zero.mpr fun h0 ↦ by simp [h0] at hdet)
    (isUnit_iff_ne_zero.mpr fun h0 ↦ by simp [h0] at hdet)]

/-- Negative-control submatrix specialization (`P_{1⊥} Y_c P₀ = W α_c + L₁`, `aism.tex`
`eq:P_res`) for `Theorem 3`. -/
theorem centeringPerp_Yc_P0_sub_isLittleOInProb [∀ q, IsProbabilityMeasure (μ q)] :
    let Y_c := fun q ω ↦ negControlSubmatrix (hnc_le q) (Y q ω)
    let α_c := fun q ω ↦ negControlSubmatrix (hnc_le q) (α q ω)
    let U_0 := fun q ω ↦ safeFirstCols (U q ω) k₀
    IsLittleOInProb μ l (fun q ω ↦
        ‖centeringPerp (m q) * Y_c q ω * projMat ((Y_c q ω)ᵀ * U_0 q ω) - W q * α_c q ω‖)
      (fun q ↦ Real.sqrt (lambdaMinWithin hk₀ (hM q) (W q) * (n q : ℝ))) := by
  refine (ruvEstimate_k0_sub_isLittleOInProb hk₀ hnc_le hnc_pos hM hn hms hW_orth hW_cond1
    hW_cond2 hSigma hα hβ_nc hU hε_op hY).mono_le (C := 1) ?_
  filter_upwards [hms.eventually (eventually_ge_atTop k₀)] with q hqm ω
  have hk : k₀ ≤ m q := by omega
  rw [one_mul, abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _),
    show centeringPerp (m q) * negControlSubmatrix (hnc_le q) (Y q ω) *
        projMat ((negControlSubmatrix (hnc_le q) (Y q ω))ᵀ * safeFirstCols (U q ω) k₀) =
      negControlSubmatrix (hnc_le q) (ruvEstimate (hnc_le q) (U q ω) k₀ (Y q ω)) by
      rw [ruvEstimate_eq_of_le hk, safeFirstCols_eq_of_le hk]
      exact (negControlSubmatrix_ruvWHat_mul_ruvAlphaHat (hnc_le q) (U q ω) hk (Y q ω)).symm,
    show negControlSubmatrix (hnc_le q) (ruvEstimate (hnc_le q) (U q ω) k₀ (Y q ω)) -
        W q * negControlSubmatrix (hnc_le q) (α q ω) =
      negControlSubmatrix (hnc_le q) (ruvEstimate (hnc_le q) (U q ω) k₀ (Y q ω) - W q * α q ω) by
      ext i j; simp [negControlSubmatrix_eq, Matrix.mul_apply]]
  exact l2_opNorm_negControlSubmatrix_le (hnc_le q) _

/-- Non-control submatrix specialization (`P_{1⊥} Y_c Q₀ = W α_d + L₁`, `aism.tex` `eq:res7`)
for `Theorem 3`. -/
theorem centeringPerp_Yc_Q0_sub_isLittleOInProb [∀ q, IsProbabilityMeasure (μ q)] :
    let Y_c := fun q ω ↦ negControlSubmatrix (hnc_le q) (Y q ω)
    let Y_d := fun q ω ↦ nonControlSubmatrix (hnc_le q) (Y q ω)
    let α_d := fun q ω ↦ nonControlSubmatrix (hnc_le q) (α q ω)
    let U_0 := fun q ω ↦ safeFirstCols (U q ω) k₀
    IsLittleOInProb μ l (fun q ω ↦
        ‖centeringPerp (m q) * Y_c q ω * crossProjMat (Y_c q ω) (Y_d q ω) (U_0 q ω) -
          W q * α_d q ω‖)
      (fun q ↦ Real.sqrt (lambdaMinWithin hk₀ (hM q) (W q) * (n q : ℝ))) := by
  refine (ruvEstimate_k0_sub_isLittleOInProb hk₀ hnc_le hnc_pos hM hn hms hW_orth hW_cond1
    hW_cond2 hSigma hα hβ_nc hU hε_op hY).mono_le (C := 1) ?_
  filter_upwards [hms.eventually (eventually_ge_atTop k₀)] with q hqm ω
  have hk : k₀ ≤ m q := by omega
  rw [one_mul, abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _),
    show centeringPerp (m q) * negControlSubmatrix (hnc_le q) (Y q ω) *
        crossProjMat (negControlSubmatrix (hnc_le q) (Y q ω))
          (nonControlSubmatrix (hnc_le q) (Y q ω)) (safeFirstCols (U q ω) k₀) =
      nonControlSubmatrix (hnc_le q) (ruvEstimate (hnc_le q) (U q ω) k₀ (Y q ω)) by
      rw [ruvEstimate_eq_of_le hk, safeFirstCols_eq_of_le hk]
      exact (nonControlSubmatrix_ruvWHat_mul_ruvAlphaHat (hnc_le q) (U q ω) hk (Y q ω)).symm,
    show nonControlSubmatrix (hnc_le q) (ruvEstimate (hnc_le q) (U q ω) k₀ (Y q ω)) -
        W q * nonControlSubmatrix (hnc_le q) (α q ω) =
      nonControlSubmatrix (hnc_le q) (ruvEstimate (hnc_le q) (U q ω) k₀ (Y q ω) - W q * α q ω) by
      ext i j; simp [nonControlSubmatrix_eq, Matrix.mul_apply]]
  exact l2_opNorm_nonControlSubmatrix_le (hnc_le q) _

/-- **General-noise Theorem 1**: under `‖ε‖ = o_P(√(λ_m n))` and conditions (I), (II), (IV),
`ruvEstimate` at `k = k₀` achieves `ApproxUnwantedVariation`. -/
theorem theorem1_general_noise [∀ q, IsProbabilityMeasure (μ q)] :
    ApproxUnwantedVariation μ l
      (fun q ω ↦ ruvEstimate (hnc_le q) (U q ω) k₀ (Y q ω)) (fun q ω ↦ W q * α q ω) := by
  let _ : Nonempty (Fin k₀) := ⟨⟨0, hk₀⟩⟩
  have hc : 0 < Real.sqrt (hSigma.isHermitian.maxEigenvalue / 2) :=
    Real.sqrt_pos.mpr (half_pos (lt_of_lt_of_le hSigma.minEigenvalue_pos
      hSigma.isHermitian.minEigenvalue_le_maxEigenvalue))
  exact approxUnwantedVariation_of_isLittleOInProb hc
    (Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _)
    (ruvEstimate_k0_sub_isLittleOInProb hk₀ hnc_le hnc_pos hM hn hms hW_orth hW_cond1 hW_cond2
      hSigma hα hβ_nc hU hε_op hY)
    (opNorm_W_mul_alpha_bounds hk₀ hM hn hW_cond1 hSigma hα).2

end GeneralNoiseMain

section KnownKMain
variable {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ₀ : Measure Ω₀} [IsProbabilityMeasure μ₀]
  {X₀ : Ω₀ → ℝ} (hm_rate : Tendsto (fun q ↦ (m q : ℝ) /
    (lambdaMinWithin hk₀ (hM q) (W q) * (n q : ℝ))) l (𝓝 0))
  (hX₀_meas : AEStronglyMeasurable X₀ μ₀) (hX₀_mean : ∫ x, X₀ x ∂μ₀ = 0)
  (hX₀_int4 : Integrable (fun x ↦ (X₀ x) ^ 4) μ₀)
  (hε : ∀ᶠ q in l, IsIIDZeroMeanFourthMomentEntries (μ q) (ε q))
  (hε_id : ∀ᶠ q in l, ∀ i j, IdentDistrib (fun ω ↦ ε q ω i j) X₀ (μ q) μ₀)
include hk₀ hnc_le hnc_pos hM hn hms hW_orth hW_cond1 hW_cond2 hSigma hα hβ_nc hU hm_rate
  hX₀_meas hX₀_mean hX₀_int4 hε hε_id

/-- **Theorem 1 (`aism.tex` Section 2, repaired with `m / (λ_m n) → 0`)**: when `k = k₀` is known,
under Conditions (I)–(IV) and `m / (λ_m n) → 0`, `ruvEstimate` satisfies
`ApproxUnwantedVariation μ l (ruvEstimate ...) (W * α)`. -/
theorem theorem1_known_k [∀ q, IsProbabilityMeasure (μ q)]
    (hY : ∀ᶠ q in l, ∀ ω, Y q ω = onesCol (m q) * mu q + M q * X q * beta q + W q * α q ω + ε q ω) :
    ApproxUnwantedVariation μ l
      (fun q ω ↦ ruvEstimate (hnc_le q) (U q ω) k₀ (Y q ω)) (fun q ω ↦ W q * α q ω) :=
  theorem1_general_noise hk₀ hnc_le hnc_pos hM hn hms hW_orth hW_cond1 hW_cond2 hSigma hα hβ_nc hU
    (opNorm_eps_isLittleOInProb_of_iid hk₀ hM hX₀_meas hX₀_mean hX₀_int4 hε hε_id hW_cond2 hn
      hm_rate) hY

/-- Direct `ruvWHat * ruvAlphaHat` formulation of Theorem 1 when `k₀ ≤ m q` everywhere. -/
theorem theorem1_known_k_ruvWHat [∀ q, IsProbabilityMeasure (μ q)]
    (hY : ∀ᶠ q in l, ∀ ω, Y q ω = onesCol (m q) * mu q + M q * X q * beta q + W q * α q ω + ε q ω)
    (hk₀_m : ∀ q, k₀ ≤ m q) : ApproxUnwantedVariation μ l
      (fun q ω ↦ ruvWHat (hnc_le q) (U q ω) (hk₀_m q) (Y q ω) *
        ruvAlphaHat (U q ω) (hk₀_m q) (Y q ω)) (fun q ω ↦ W q * α q ω) := by
  simpa only [ruvEstimate_eq_of_le (hk₀_m _)] using theorem1_known_k hk₀ hnc_le hnc_pos hM hn hms
    hW_orth hW_cond1 hW_cond2 hSigma hα hβ_nc hU hm_rate hX₀_meas hX₀_mean hX₀_int4 hε hε_id hY

/-- **Heteroscedastic Theorem 1 extension (`aism.tex` Section 2 remark)**: when the error matrix
takes the column-scaled form `ε * diagonal τ` with `ε` satisfying Condition (III) and `τ`
uniformly bounded, `ruvEstimate` still satisfies `ApproxUnwantedVariation`. -/
theorem theorem1_heteroscedastic [∀ q, IsProbabilityMeasure (μ q)] {τ : ∀ q, Fin (n q) → ℝ}
    (hτ : ∃ C_τ : ℝ, ∀ᶠ q in l, ∀ j, |τ q j| ≤ C_τ)
    (hY : ∀ᶠ q in l, ∀ ω, Y q ω = onesCol (m q) * mu q + M q * X q * beta q + W q * α q ω +
      ε q ω * Matrix.diagonal (τ q)) : ApproxUnwantedVariation μ l
      (fun q ω ↦ ruvEstimate (hnc_le q) (U q ω) k₀ (Y q ω)) (fun q ω ↦ W q * α q ω) := by
  obtain ⟨_, hCτ⟩ := hτ
  exact theorem1_general_noise hk₀ hnc_le hnc_pos hM hn hms hW_orth hW_cond1 hW_cond2 hSigma hα
    hβ_nc hU (opNorm_eps_mul_diag_isLittleOInProb (opNorm_eps_isLittleOInProb_of_iid hk₀ hM
      hX₀_meas hX₀_mean hX₀_int4 hε hε_id hW_cond2 hn hm_rate) hCτ) hY

end KnownKMain
end MainTheorem1

end Papers.arxiv_2310_01918
