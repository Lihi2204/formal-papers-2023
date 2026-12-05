module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giulia Ferrandi, Michiel E. Hochstenbach,
   "Limited memory gradient methods for unconstrained optimization", arXiv:2308.15145v1,
   https://arxiv.org/abs/2308.15145v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_15145.SecantPerturbation
public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.NumericalAnalysis.LinearAlgebra.PivotedQR
public import PaperLib.NumericalAnalysis.LinearAlgebra.TruncatedSVD

/-!
# Standard Rayleigh–Ritz Extraction, QR/SVD Projections, and Least-Squares Secant Equivalence

Formalization of Section 2.1 (`\label{sec:ritz}`, `lmsd2.tex:335-406`) and Proposition 3(i),(iii)
(`\label{prop:ls}`, `lmsd2.tex:556-567`) of Ferrandi and Hochstenbach: standard Rayleigh–Ritz
Galerkin, BB1 specialization, Cauchy interlacing, Fletcher's `T`, pivoted QR `B^QR`, truncated
SVD `B^SVD`, a non-Krylov non-tridiagonal witness (`lmsd2.tex:405`), and least-squares
secant characterization (`\label{prop:ls}` parts (i), (iii)).

## Formalization Notes

None in this module. All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2308_15145

open Matrix
open scoped MatrixOrder

/-! ### Private Algebraic Helpers -/

private lemma dotProduct_self_pos {n : ℕ} {v : Fin n → ℝ} (hv : v ≠ 0) : 0 < v ⬝ᵥ v :=
  lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _) fun h ↦ hv (funext fun i ↦
    mul_self_eq_zero.mp <| (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ mul_self_nonneg _).mp
      h.symm i (Finset.mem_univ i))

private lemma dotProduct_transpose_mulVec {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (u : Fin m → ℝ) (v : Fin n → ℝ) : (M *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (Mᵀ *ᵥ v) := by
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]

private lemma mulVec_injective_of_transpose_mul_self_eq_one {n m : ℕ}
    {Q : Matrix (Fin n) (Fin m) ℝ} (hQ : Qᵀ * Q = 1) : Function.Injective Q.mulVec :=
  fun _ _ hxy ↦ by
    simpa only [Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec] using congrArg (Qᵀ *ᵥ ·) hxy

private lemma range_mulVecLin_mul_of_isUnit_right {n m : ℕ} {B : Matrix (Fin n) (Fin m) ℝ}
    {M : Matrix (Fin m) (Fin m) ℝ} (hM : IsUnit M) :
    LinearMap.range (B * M).mulVecLin = LinearMap.range B.mulVecLin := by
  rw [Matrix.mulVecLin_mul, LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr
    fun y ↦ ⟨M⁻¹ *ᵥ y, by rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hM), Matrix.one_mulVec]⟩)]

private lemma submatrix_transpose_mul_mul_eq {n m s k : ℕ}
    {Q : Matrix (Fin n) (Fin m) ℝ} (hQ : Qᵀ * Q = 1) (hs : s ≤ m) (M : Matrix (Fin m) (Fin k) ℝ) :
    (Q.submatrix id (Fin.castLE hs))ᵀ * (Q * M) = M.submatrix (Fin.castLE hs) id := by
  rw [← Matrix.mul_assoc, show (Q.submatrix id (Fin.castLE hs))ᵀ * Q =
      Matrix.of fun (i : Fin s) (l : Fin m) ↦ if Fin.castLE hs i = l then (1 : ℝ) else 0 by
    ext i l; simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
      Matrix.one_apply, Matrix.of_apply] using congr_fun (congr_fun hQ (Fin.castLE hs i)) l]
  ext i j; simp [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.of_apply]

private lemma submatrix_transpose_mul_self_eq_one {n m s : ℕ}
    {Q : Matrix (Fin n) (Fin m) ℝ} (hQ : Qᵀ * Q = 1) (hs : s ≤ m) :
    (Q.submatrix id (Fin.castLE hs))ᵀ * Q.submatrix id (Fin.castLE hs) = 1 := by
  ext i j; simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
    Matrix.one_apply, Fin.castLE_inj] using
    congr_fun (congr_fun hQ (Fin.castLE hs i)) (Fin.castLE hs j)

private lemma isUnit_of_isUpperTriangular_diag_ne_zero {s : ℕ}
    {R : Matrix (Fin s) (Fin s) ℝ} (hRtri : R.IsUpperTriangular)
    (hdiag : ∀ j : Fin s, R j j ≠ 0) : IsUnit R := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_of_isUpperTriangular hRtri]
  exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ hdiag j

private lemma sum_castLE_eq_sum {m s : ℕ} (hs : s ≤ m) (f : Fin m → ℝ)
    (hzero : ∀ k : Fin m, s ≤ (k : ℕ) → f k = 0) :
    ∑ k : Fin m, f k = ∑ j : Fin s, f (Fin.castLE hs j) := by
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (Fin.castLE hs)))]
  · exact Finset.sum_image fun a _ b _ hab ↦ Fin.castLE_injective hs hab
  · exact fun k _ hk ↦ hzero k (Nat.le_of_not_lt fun hlt ↦
      hk (Finset.mem_image.mpr ⟨⟨k, hlt⟩, Finset.mem_univ _, rfl⟩))

private lemma proj_mul_eq_appendCol {n m s : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {g : Fin (m + 1) → Fin n → ℝ} {Q : Matrix (Fin n) (Fin s) ℝ}
    {V : Matrix (Fin m) (Fin s) ℝ} {R : Matrix (Fin s) (Fin s) ℝ}
    {G_top : Matrix (Fin s) (Fin m) ℝ} {α : Fin m → ℝ}
    (hGV : gradMatrix g * V = Q * R) (hR : IsUnit R) (hQG : Qᵀ * gradMatrix g = G_top)
    (hchain : IsQuadGradientChain A g fun j ↦ (α j)⁻¹) (hα : ∀ j, α j ≠ 0) :
    Qᵀ * A * Q = appendCol G_top (Qᵀ *ᵥ g (Fin.last m)) * fletcherMatrixJ α * V * R⁻¹ := by
  calc Qᵀ * A * Q = Qᵀ * A * (Q * (R * R⁻¹)) := by
        rw [Matrix.mul_nonsing_inv R ((Matrix.isUnit_iff_isUnit_det R).mp hR), Matrix.mul_one]
    _ = Qᵀ * (extendedGradMatrix g * fletcherMatrixJ α) * V * R⁻¹ := by
        rw [← Matrix.mul_assoc Q R, ← hGV,
          ← mul_gradMatrix_eq_extendedGradMatrix_mul_J hchain hα]; simp only [Matrix.mul_assoc]
    _ = appendCol G_top (Qᵀ *ᵥ g (Fin.last m)) * fletcherMatrixJ α * V * R⁻¹ := by
        rw [extendedGradMatrix_eq_appendCol, ← Matrix.mul_assoc Qᵀ, transpose_mul_appendCol, hQG]

/-! ### 1. Standard Rayleigh–Ritz Galerkin (`\label{eq:ritz}`, `lmsd2.tex:340-345`) -/

/-- **Standard Rayleigh–Ritz Galerkin**: when `Y = A * S`,
`A S c - θ S c ⊥ range S` holds iff `(θ, c)` solves the pencil `(Sᵀ * Y, Sᵀ * S)`. -/
theorem galerkinCondition_iff_pencil {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {S Y : Matrix (Fin n) (Fin m) ℝ} (hY : Y = A * S) (θ : ℝ) (c : Fin m → ℝ) :
    (∀ y ∈ LinearMap.range S.mulVecLin, y ⬝ᵥ (A *ᵥ (S *ᵥ c) - θ • (S *ᵥ c)) = 0) ↔
      (Sᵀ * Y) *ᵥ c = θ • ((Sᵀ * S) *ᵥ c) := by
  set w : Fin n → ℝ := A *ᵥ (S *ᵥ c) - θ • (S *ᵥ c)
  have hperp : (∀ y ∈ LinearMap.range S.mulVecLin, y ⬝ᵥ w = 0) ↔ Sᵀ *ᵥ w = 0 :=
    ⟨fun h ↦ by_contra fun hne ↦ by
      linarith [dotProduct_self_pos hne, show (Sᵀ *ᵥ w) ⬝ᵥ (Sᵀ *ᵥ w) = 0 by
        rw [← dotProduct_transpose_mulVec]; exact h _ ⟨Sᵀ *ᵥ w, rfl⟩],
     fun h _ ⟨u, hu⟩ ↦ by
      rw [← hu, Matrix.mulVecLin_apply, dotProduct_transpose_mulVec, h, dotProduct_zero]⟩
  rw [hperp, show Sᵀ *ᵥ w = (Sᵀ * Y) *ᵥ c - θ • ((Sᵀ * S) *ᵥ c) by
    simp only [w, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← hY], sub_eq_zero]

/-- When `S.mulVec` is injective, the pencil `(Sᵀ * Y, Sᵀ * S)` reduces to the eigenpair
equation for `S.pinv * Y = (Sᵀ * S)⁻¹ * (Sᵀ * Y)`. -/
theorem pencil_iff_pinv_mul_eigenpair {n m : ℕ} {S Y : Matrix (Fin n) (Fin m) ℝ}
    (hS : Function.Injective S.mulVec) (θ : ℝ) (c : Fin m → ℝ) :
    (Sᵀ * Y) *ᵥ c = θ • ((Sᵀ * S) *ᵥ c) ↔ (S.pinv * Y) *ᵥ c = θ • c := by
  have hpinv : S.pinv = (Sᵀ * S)⁻¹ * Sᵀ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.pinv_eq_of_mulVec_injective hS
  have hpd : (Sᵀ * S).PosDef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.PosDef.conjTranspose_mul_self S hS
  have hdet : IsUnit (Sᵀ * S).det := (Matrix.isUnit_iff_isUnit_det _).mp hpd.isUnit
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa only [hpinv, Matrix.mul_assoc, Matrix.mulVec_mulVec, Matrix.mulVec_smul,
      Matrix.nonsing_inv_mul (Sᵀ * S) hdet, Matrix.one_mulVec] using congrArg ((Sᵀ * S)⁻¹ *ᵥ ·) h
  · simpa only [hpinv, Matrix.mul_assoc, Matrix.mulVec_mulVec, Matrix.mulVec_smul,
      ← Matrix.mul_assoc, Matrix.mul_nonsing_inv (Sᵀ * S) hdet, Matrix.one_mul] using
      congrArg ((Sᵀ * S) *ᵥ ·) h

/-- When `S.mulVec` is injective and `Y = A * S`, Galerkin `\eqref{eq:ritz}` is equivalent to
`(θ, c)` solving `(S.pinv * Y) *ᵥ c = θ • c`. -/
theorem galerkinCondition_iff_ls_eigenpair {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {S Y : Matrix (Fin n) (Fin m) ℝ} (hS : Function.Injective S.mulVec) (hY : Y = A * S)
    (θ : ℝ) (c : Fin m → ℝ) :
    (∀ y ∈ LinearMap.range S.mulVecLin, y ⬝ᵥ (A *ᵥ (S *ᵥ c) - θ • (S *ᵥ c)) = 0) ↔
      (S.pinv * Y) *ᵥ c = θ • c :=
  (galerkinCondition_iff_pencil hY θ c).trans (pencil_iff_pinv_mul_eigenpair hS θ c)

/-- For `m = 1`, `c 0 ≠ 0`, nonzero column `s := fun i ↦ S i 0`, and `Y = A * S`, Galerkin and
the pencil `(Sᵀ * Y, Sᵀ * S)` reduce to `θ = secantBB1Inv s (A *ᵥ s)`. -/
theorem galerkinCondition_m_one_iff_bb1 {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {S Y : Matrix (Fin n) (Fin 1) ℝ} (hY : Y = A * S) {c : Fin 1 → ℝ} (hc : c 0 ≠ 0)
    (hs : (fun i ↦ S i 0) ≠ 0) (θ : ℝ) :
    ((∀ y ∈ LinearMap.range S.mulVecLin, y ⬝ᵥ (A *ᵥ (S *ᵥ c) - θ • (S *ᵥ c)) = 0) ↔
        θ = secantBB1Inv (fun i ↦ S i 0) (A *ᵥ fun i ↦ S i 0)) ∧
      ((Sᵀ * Y) *ᵥ c = θ • ((Sᵀ * S) *ᵥ c) ↔
        θ = secantBB1Inv (fun i ↦ S i 0) (A *ᵥ fun i ↦ S i 0)) := by
  let s : Fin n → ℝ := fun i ↦ S i 0
  have hss : s ⬝ᵥ s ≠ 0 := ne_of_gt (dotProduct_self_pos hs)
  have hSc : S *ᵥ c = c 0 • s := by ext i; simp [s, Matrix.mulVec, dotProduct, mul_comm]
  have hpen : (Sᵀ * Y) *ᵥ c = θ • ((Sᵀ * S) *ᵥ c) ↔ θ = secantBB1Inv s (A *ᵥ s) := by
    rw [funext_iff, Fin.forall_fin_one, show ((Sᵀ * Y) *ᵥ c) 0 = c 0 * (s ⬝ᵥ (A *ᵥ s)) by
        rw [hY, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hSc, Matrix.mulVec_smul,
          Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]; rfl,
      show (θ • ((Sᵀ * S) *ᵥ c)) 0 = c 0 * (θ * (s ⬝ᵥ s)) by
        rw [Pi.smul_apply, smul_eq_mul, ← Matrix.mulVec_mulVec, hSc, Matrix.mulVec_smul,
          Pi.smul_apply, smul_eq_mul]
        change θ * (c 0 * (s ⬝ᵥ s)) = _; ring,
      mul_right_inj' hc, secantBB1Inv_apply]
    exact ⟨fun h ↦ by field_simp [hss]; linarith, fun h ↦ by rw [h]; field_simp [hss]⟩
  exact ⟨(galerkinCondition_iff_pencil hY θ c).trans hpen, hpen⟩

/-- For `m = 1` and `S = stepMatrix g α` (`α 0 ≠ 0`, `g 0 ≠ 0`, `c 0 ≠ 0`), Galerkin reduces to
`θ = bb1InvStep A (g 0)` (`lmsd2.tex:344`). -/
theorem galerkinCondition_m_one_stepMatrix_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (g : Fin 2 → Fin n → ℝ) {α : Fin 1 → ℝ} (hα : α 0 ≠ 0) (hg : g 0 ≠ 0)
    {c : Fin 1 → ℝ} (hc : c 0 ≠ 0) (θ : ℝ) :
    (∀ y ∈ LinearMap.range (stepMatrix g α).mulVecLin,
        y ⬝ᵥ (A *ᵥ (stepMatrix g α *ᵥ c) - θ • (stepMatrix g α *ᵥ c)) = 0) ↔
      θ = bb1InvStep A (g 0) := by
  have hcol : (fun i ↦ stepMatrix g α i 0) = -(α 0)⁻¹ • g 0 := by
    ext i; rw [stepMatrix_apply_of_ne_zero g (Fin.forall_fin_one.mpr hα) i 0, Fin.castSucc_zero,
      Pi.smul_apply, smul_eq_mul]
  rw [(galerkinCondition_m_one_iff_bb1 rfl hc
      (hcol ▸ smul_ne_zero_iff.mpr ⟨neg_ne_zero.mpr (inv_ne_zero hα), hg⟩) θ).1,
    hcol, secantBB1Inv_quadratic A (g 0) (inv_ne_zero hα)]

/-- Every Ritz value `θ` with nonzero Ritz vector `S *ᵥ c` equals the Rayleigh quotient. -/
theorem ritz_eq_rayleighQuotient {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {S : Matrix (Fin n) (Fin m) ℝ} {θ : ℝ} {c : Fin m → ℝ}
    (hgal : ∀ y ∈ LinearMap.range S.mulVecLin, y ⬝ᵥ (A *ᵥ (S *ᵥ c) - θ • (S *ᵥ c)) = 0)
    (hSc : S *ᵥ c ≠ 0) : θ = Matrix.rayleighQuotient A (S *ᵥ c) := by
  have hdot := hgal (S *ᵥ c) ⟨c, rfl⟩
  simp only [dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_eq_zero] at hdot
  rw [Matrix.rayleighQuotient_def, eq_div_iff (ne_of_gt (dotProduct_self_pos hSc)), hdot]

/-- Pencil form of `ritz_eq_rayleighQuotient` when `Y = A * S`. -/
theorem ritz_eq_rayleighQuotient_of_pencil {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {S Y : Matrix (Fin n) (Fin m) ℝ} (hY : Y = A * S) {θ : ℝ} {c : Fin m → ℝ}
    (hpen : (Sᵀ * Y) *ᵥ c = θ • ((Sᵀ * S) *ᵥ c)) (hSc : S *ᵥ c ≠ 0) :
    θ = Matrix.rayleighQuotient A (S *ᵥ c) :=
  ritz_eq_rayleighQuotient ((galerkinCondition_iff_pencil hY θ c).mpr hpen) hSc

/-- For symmetric `A` (`[NeZero n]`), every Ritz value with `S *ᵥ c ≠ 0` lies in
`[λ₁(A), λₙ(A)]` (`lmsd2.tex:344`). -/
theorem ritz_mem_Icc_eigenvaluesInc {n m : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) {S : Matrix (Fin n) (Fin m) ℝ} {θ : ℝ} {c : Fin m → ℝ}
    (hgal : ∀ y ∈ LinearMap.range S.mulVecLin, y ⬝ᵥ (A *ᵥ (S *ᵥ c) - θ • (S *ᵥ c)) = 0)
    (hSc : S *ᵥ c ≠ 0) :
    let hH := Matrix.isHermitian_iff_isSymm.mpr hA
    θ ∈ Set.Icc (hH.eigenvaluesInc ⟨0, Fintype.card_pos⟩)
      (hH.eigenvaluesInc ⟨Fintype.card (Fin n) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) := by
  intro hH; rw [ritz_eq_rayleighQuotient hgal hSc]
  exact ⟨hH.eigenvaluesInc_zero_le_rayleighQuotient hSc,
    hH.rayleighQuotient_le_eigenvaluesInc_last hSc⟩

/-- **Cauchy/Poincaré interlacing**: for `Qᵀ * Q = 1` and symmetric `A`, `Qᵀ * A * Q` is
symmetric and interlaces `A` (`lmsd2.tex:344`). -/
theorem interlaces_orthonormal_proj {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    {Q : Matrix (Fin n) (Fin m) ℝ} (hQ : Qᵀ * Q = 1) :
    let hH := Matrix.isHermitian_iff_isSymm.mpr hA
    (Qᵀ * A * Q).IsSymm ∧
      Matrix.Interlaces (Matrix.isHermitian_conjTranspose_mul_mul Q hH) hH := by
  intro hH
  have hQ' : Qᴴ * Q = 1 := by rwa [Matrix.conjTranspose_eq_transpose_of_trivial]
  exact ⟨by rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hA.eq, Matrix.mul_assoc],
    Matrix.Interlaces.conjTranspose_mul_mul hH hQ'⟩

/-- Every eigenvalue of `Qᵀ * A * Q` (`Qᵀ * Q = 1`) lies in `[λ₁(A), λₙ(A)]`
(`lmsd2.tex:344`). -/
theorem orthonormal_proj_eigenvalues_mem_Icc {n m : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) {Q : Matrix (Fin n) (Fin m) ℝ}
    (hQ : Qᵀ * Q = 1) (i : Fin (Fintype.card (Fin m))) :
    let hH := Matrix.isHermitian_iff_isSymm.mpr hA
    let hHQ := Matrix.isHermitian_iff_isSymm.mpr (interlaces_orthonormal_proj hA hQ).1
    hHQ.eigenvaluesInc i ∈ Set.Icc (hH.eigenvaluesInc ⟨0, Fintype.card_pos⟩)
      (hH.eigenvaluesInc ⟨Fintype.card (Fin n) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) := by
  intro hH hHQ
  have hInt := (interlaces_orthonormal_proj hA hQ).2
  rw [← Matrix.IsHermitian.eigenvaluesInc_congr
    (by simp only [Matrix.conjTranspose_eq_transpose_of_trivial])
    (Matrix.isHermitian_conjTranspose_mul_mul Q hH) hHQ]
  have hhi : hH.eigenvaluesInc ⟨i.1 + (Fintype.card (Fin n) - Fintype.card (Fin m)), by
        have := i.2; have := hInt.card_le; omega⟩ ≤
      hH.eigenvaluesInc ⟨Fintype.card (Fin n) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ :=
    hH.eigenvaluesInc_mono (Fin.mk_le_mk.mpr (by have := i.2; have := hInt.card_le; omega))
  exact ⟨(hH.eigenvaluesInc_mono (Fin.zero_le (Fin.castLE hInt.card_le i))).trans
    (hInt.le_eigenvaluesInc i), (hInt.eigenvaluesInc_le i).trans hhi⟩

/-- Orthonormal projection `Qᵀ * A * Q` (`Qᵀ * Q = 1`) preserves positive definiteness. -/
theorem posDef_orthonormal_proj {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {Q : Matrix (Fin n) (Fin m) ℝ} (hQ : Qᵀ * Q = 1) : (Qᵀ * A * Q).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (interlaces_orthonormal_proj hA.isHermitian.isSymm hQ).1)
    fun x hx ↦ ?_
  rw [star_trivial, Matrix.mul_assoc Qᵀ A Q, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    ← dotProduct_transpose_mulVec]
  simpa only [star_trivial] using hA.dotProduct_mulVec_pos fun h0 ↦
    hx (mulVec_injective_of_transpose_mul_self_eq_one hQ (by rw [h0, Matrix.mulVec_zero]))

private lemma proj_posDef_and_eigenvalues_of_eq {n s : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) {Q : Matrix (Fin n) (Fin s) ℝ}
    (hQ : Qᵀ * Q = 1) {B : Matrix (Fin s) (Fin s) ℝ} (hB : Qᵀ * A * Q = B) :
    let hH := Matrix.isHermitian_iff_isSymm.mpr hA.isHermitian.isSymm
    B.IsSymm ∧ B.PosDef ∧ ∃ hBH : B.IsHermitian, Matrix.Interlaces hBH hH ∧
      ∀ i : Fin (Fintype.card (Fin s)),
        hBH.eigenvaluesInc i ∈ Set.Icc (hH.eigenvaluesInc ⟨0, Fintype.card_pos⟩)
          (hH.eigenvaluesInc ⟨Fintype.card (Fin n) - 1,
            Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) := by
  intro hH
  have hPos : B.PosDef := hB ▸ posDef_orthonormal_proj hA hQ
  let hBH : B.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hPos.isHermitian.isSymm
  rcases (interlaces_orthonormal_proj hA.isHermitian.isSymm hQ).2 with ⟨hcard, hbounds⟩
  have hc₁ := Matrix.IsHermitian.eigenvaluesInc_congr
    (by rw [Matrix.conjTranspose_eq_transpose_of_trivial, hB])
    (Matrix.isHermitian_conjTranspose_mul_mul Q hH) hBH
  have hc₂ := Matrix.IsHermitian.eigenvaluesInc_congr hB
    (Matrix.isHermitian_iff_isSymm.mpr (interlaces_orthonormal_proj hA.isHermitian.isSymm hQ).1)
    hBH
  exact ⟨hPos.isHermitian.isSymm, hPos, hBH, ⟨hcard, fun i ↦ hc₁ ▸ hbounds i⟩,
    fun i ↦ hc₂ ▸ orthonormal_proj_eigenvalues_mem_Icc hA.isHermitian.isSymm hQ i⟩

/-- When `S = Q * W` (`Qᵀ * Q = 1`, `IsUnit W`) and `Y = A * S`, Galerkin `\eqref{eq:ritz}` and
the pencil both hold iff `(θ, W *ᵥ c)` is an eigenpair of `Qᵀ * A * Q`. -/
theorem galerkinCondition_eq_orthonormal_eigenpair {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {S Y Q : Matrix (Fin n) (Fin m) ℝ} {W : Matrix (Fin m) (Fin m) ℝ} (hSW : S = Q * W)
    (hQ : Qᵀ * Q = 1) (hW : IsUnit W) (hY : Y = A * S) (θ : ℝ) (c : Fin m → ℝ) :
    ((∀ y ∈ LinearMap.range S.mulVecLin, y ⬝ᵥ (A *ᵥ (S *ᵥ c) - θ • (S *ᵥ c)) = 0) ↔
        (Qᵀ * A * Q) *ᵥ (W *ᵥ c) = θ • (W *ᵥ c)) ∧
      ((Sᵀ * Y) *ᵥ c = θ • ((Sᵀ * S) *ᵥ c) ↔
        (Qᵀ * A * Q) *ᵥ (W *ᵥ c) = θ • (W *ᵥ c)) := by
  have hgal : (∀ y ∈ LinearMap.range S.mulVecLin, y ⬝ᵥ (A *ᵥ (S *ᵥ c) - θ • (S *ᵥ c)) = 0) ↔
      (Qᵀ * A * Q) *ᵥ (W *ᵥ c) = θ • (W *ᵥ c) := by
    rw [hSW, range_mulVecLin_mul_of_isUnit_right hW,
      show (Q * W) *ᵥ c = Q *ᵥ (W *ᵥ c) by rw [Matrix.mulVec_mulVec],
      galerkinCondition_iff_pencil rfl θ (W *ᵥ c), ← Matrix.mul_assoc, hQ, Matrix.one_mulVec]
  exact ⟨hgal, (galerkinCondition_iff_pencil hY θ c).symm.trans hgal⟩

/-! ### 2. Fletcher's QR/Cholesky `T` (`\eqref{eq:yg}`, `\eqref{eq:fletcherT}`) -/

/-- Fletcher's projected matrix `T = [R  r] * J * R⁻¹` (`\eqref{eq:fletcherT}`). -/
noncomputable def fletcherProjectedT {m : ℕ} (R : Matrix (Fin m) (Fin m) ℝ) (r α : Fin m → ℝ) :
    Matrix (Fin m) (Fin m) ℝ := appendCol R r * fletcherMatrixJ α * R⁻¹
theorem fletcherProjectedT_def {m : ℕ} (R : Matrix (Fin m) (Fin m) ℝ) (r α : Fin m → ℝ) :
    fletcherProjectedT R r α = appendCol R r * fletcherMatrixJ α * R⁻¹ := by rfl

/-- **Equation `\eqref{eq:fletcherT}` (`lmsd2.tex:363-369`)**: given `G = Q * R` (`Qᵀ * Q = 1`,
`IsUnit R`) along `IsQuadGradientChain A g (fun j ↦ (α j)⁻¹)`, `Qᵀ * A * Q = T`,
`Gᵀ *ᵥ g_{m+1} = Rᵀ *ᵥ r`, and `Gᵀ * G = Rᵀ * R`. -/
theorem fletcherProjectedT_eq_transpose_mul_mul {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {g : Fin (m + 1) → Fin n → ℝ} {Q : Matrix (Fin n) (Fin m) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} {α : Fin m → ℝ} (hG : gradMatrix g = Q * R)
    (hQ : Qᵀ * Q = 1) (hR : IsUnit R) (hchain : IsQuadGradientChain A g fun j ↦ (α j)⁻¹)
    (hα : ∀ j, α j ≠ 0) :
    Qᵀ * A * Q = fletcherProjectedT R (Qᵀ *ᵥ g (Fin.last m)) α ∧
      (gradMatrix g)ᵀ *ᵥ g (Fin.last m) = Rᵀ *ᵥ (Qᵀ *ᵥ g (Fin.last m)) ∧
      (gradMatrix g)ᵀ * gradMatrix g = Rᵀ * R := by
  have hT := proj_mul_eq_appendCol (A := A) (V := 1) (by rw [Matrix.mul_one, hG]) hR
    (by rw [hG, ← Matrix.mul_assoc, hQ, Matrix.one_mul]) hchain hα
  rw [Matrix.mul_one] at hT
  exact ⟨hT, by rw [hG, Matrix.transpose_mul, Matrix.mulVec_mulVec],
    by rw [hG, Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Qᵀ Q R, hQ,
      Matrix.one_mul]⟩

/-- Any symmetric upper Hessenberg matrix is tridiagonal. -/
theorem isTridiagonal_of_isSymm_of_isUpperHessenberg {m : ℕ} {T : Matrix (Fin m) (Fin m) ℝ}
    (hsym : T.IsSymm) (hhess : T.IsUpperHessenberg) : T.IsTridiagonal := by
  rw [Matrix.isUpperHessenberg_fin_iff] at hhess; rw [Matrix.isTridiagonal_iff]
  rintro i j (hij | hij)
  · rw [← hsym.eq, Matrix.transpose_apply]; exact hhess j i hij
  · exact hhess i j hij

/-- When `A.PosDef` and `R.IsUpperTriangular`, Fletcher's `T` is symmetric, positive definite,
and tridiagonal (`lmsd2.tex:367`). -/
theorem fletcherProjectedT_isSymm_posDef_isTridiagonal {n m : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) {g : Fin (m + 1) → Fin n → ℝ}
    {Q : Matrix (Fin n) (Fin m) ℝ} {R : Matrix (Fin m) (Fin m) ℝ} {α : Fin m → ℝ}
    (hG : gradMatrix g = Q * R) (hQ : Qᵀ * Q = 1) (hR : IsUnit R) (hRtri : R.IsUpperTriangular)
    (hchain : IsQuadGradientChain A g fun j ↦ (α j)⁻¹) (hα : ∀ j, α j ≠ 0) :
    let T := fletcherProjectedT R (Qᵀ *ᵥ g (Fin.last m)) α
    T.IsSymm ∧ T.PosDef ∧ T.IsTridiagonal := by
  intro T
  have hPos : (fletcherProjectedT R (Qᵀ *ᵥ g (Fin.last m)) α).PosDef :=
    (fletcherProjectedT_eq_transpose_mul_mul hG hQ hR hchain hα).1 ▸ posDef_orthonormal_proj hA hQ
  exact ⟨hPos.isHermitian.isSymm, hPos, isTridiagonal_of_isSymm_of_isUpperHessenberg
    hPos.isHermitian.isSymm (isUpperHessenberg_fletcherMatrixT hRtri hR (Qᵀ *ᵥ g (Fin.last m)) α)⟩

/-! ### 3. Pivoted QR Projection `B^QR` (`\eqref{eq:Rpivo}`, `\eqref{eq:qrbb1}`) -/

/-- First `s` columns `Q_G = Q_hat[:, 1:s]` of the orthonormal QR factor `Q_hat`. -/
def qrBasisSub {n m s : ℕ} (Q_hat : Matrix (Fin n) (Fin m) ℝ) (hs : s ≤ m) :
    Matrix (Fin n) (Fin s) ℝ := Q_hat.submatrix id (Fin.castLE hs)
theorem qrBasisSub_def {n m s : ℕ} (Q_hat : Matrix (Fin n) (Fin m) ℝ) (hs : s ≤ m) :
    qrBasisSub Q_hat hs = Q_hat.submatrix id (Fin.castLE hs) := by rfl
@[simp] theorem qrBasisSub_apply {n m s : ℕ} (Q_hat : Matrix (Fin n) (Fin m) ℝ) (hs : s ≤ m)
    (i : Fin n) (j : Fin s) : qrBasisSub Q_hat hs i j = Q_hat i (Fin.castLE hs j) := by rfl

/-- First `s` columns `Π_G` of the column permutation matrix `(π⁻¹).permMatrix ℝ`. -/
def qrPermSub {m s : ℕ} (π : Equiv.Perm (Fin m)) (hs : s ≤ m) : Matrix (Fin m) (Fin s) ℝ :=
  ((π⁻¹).permMatrix ℝ).submatrix id (Fin.castLE hs)
theorem qrPermSub_def {m s : ℕ} (π : Equiv.Perm (Fin m)) (hs : s ≤ m) :
    qrPermSub π hs = ((π⁻¹).permMatrix ℝ).submatrix id (Fin.castLE hs) := by rfl
@[simp] theorem qrPermSub_apply {m s : ℕ} (π : Equiv.Perm (Fin m)) (hs : s ≤ m)
    (i : Fin m) (j : Fin s) :
    qrPermSub π hs i j = ((π⁻¹).permMatrix ℝ) i (Fin.castLE hs j) := by rfl

/-- Leading `s × s` upper-triangular block `R_G = R_hat[1:s, 1:s]` (`\eqref{eq:Rpivo}`). -/
def qrRBlock {m s : ℕ} (R_hat : Matrix (Fin m) (Fin m) ℝ) (hs : s ≤ m) :
    Matrix (Fin s) (Fin s) ℝ := R_hat.submatrix (Fin.castLE hs) (Fin.castLE hs)
theorem qrRBlock_def {m s : ℕ} (R_hat : Matrix (Fin m) (Fin m) ℝ) (hs : s ≤ m) :
    qrRBlock R_hat hs = R_hat.submatrix (Fin.castLE hs) (Fin.castLE hs) := by rfl
@[simp] theorem qrRBlock_apply {m s : ℕ} (R_hat : Matrix (Fin m) (Fin m) ℝ) (hs : s ≤ m)
    (i j : Fin s) : qrRBlock R_hat hs i j = R_hat (Fin.castLE hs i) (Fin.castLE hs j) := by rfl

/-- Top `s × m` block `[R_G  R_12] = R_hat[1:s, :]` (`\eqref{eq:Rpivo}`). -/
def qrRTop {m s : ℕ} (R_hat : Matrix (Fin m) (Fin m) ℝ) (hs : s ≤ m) :
    Matrix (Fin s) (Fin m) ℝ := R_hat.submatrix (Fin.castLE hs) id
theorem qrRTop_def {m s : ℕ} (R_hat : Matrix (Fin m) (Fin m) ℝ) (hs : s ≤ m) :
    qrRTop R_hat hs = R_hat.submatrix (Fin.castLE hs) id := by rfl
@[simp] theorem qrRTop_apply {m s : ℕ} (R_hat : Matrix (Fin m) (Fin m) ℝ) (hs : s ≤ m)
    (i : Fin s) (j : Fin m) : qrRTop R_hat hs i j = R_hat (Fin.castLE hs i) j := by rfl

/-- Truncated pivoted-QR projected matrix `B^QR` (`\eqref{eq:qrbb1}`, `lmsd2.tex:390`). -/
noncomputable def qrProjectedB {m s : ℕ} (R_hat : Matrix (Fin m) (Fin m) ℝ)
    (π : Equiv.Perm (Fin m)) (r : Fin s → ℝ) (α : Fin m → ℝ) (hs : s ≤ m) :
    Matrix (Fin s) (Fin s) ℝ :=
  appendCol (qrRTop R_hat hs * π.permMatrix ℝ) r * fletcherMatrixJ α *
    qrPermSub π hs * (qrRBlock R_hat hs)⁻¹
theorem qrProjectedB_def {m s : ℕ} (R_hat : Matrix (Fin m) (Fin m) ℝ) (π : Equiv.Perm (Fin m))
    (r : Fin s → ℝ) (α : Fin m → ℝ) (hs : s ≤ m) :
    qrProjectedB R_hat π r α hs = appendCol (qrRTop R_hat hs * π.permMatrix ℝ) r *
      fletcherMatrixJ α * qrPermSub π hs * (qrRBlock R_hat hs)⁻¹ := by rfl

/-- `qrBasisSub Q_hat hs` has orthonormal columns whenever `Q_hatᵀ * Q_hat = 1`. -/
theorem qrBasisSub_transpose_mul_self {n m s : ℕ} {Q_hat : Matrix (Fin n) (Fin m) ℝ}
    (hQ : Q_hatᵀ * Q_hat = 1) (hs : s ≤ m) : (qrBasisSub Q_hat hs)ᵀ * qrBasisSub Q_hat hs = 1 :=
  submatrix_transpose_mul_self_eq_one hQ hs

/-- Leading block identity `G * Π_G = Q_G * R_G` (`lmsd2.tex:379`). -/
theorem gradMatrix_mul_qrPermSub_eq {n m s : ℕ} {G Q_hat : Matrix (Fin n) (Fin m) ℝ}
    {R_hat : Matrix (Fin m) (Fin m) ℝ} {π : Equiv.Perm (Fin m)} (hs : s ≤ m)
    (hG : G.submatrix id π = Q_hat * R_hat) (hRtri : R_hat.IsUpperTriangular) :
    G * qrPermSub π hs = qrBasisSub Q_hat hs * qrRBlock R_hat hs := by
  have hGP : G * (π⁻¹).permMatrix ℝ = Q_hat * R_hat := by
    rwa [← Matrix.submatrix_id_perm_eq_mul_permMatrix]
  have h1 : G * qrPermSub π hs = Q_hat * R_hat.submatrix id (Fin.castLE hs) := by
    ext i j; simp only [qrPermSub_def, Matrix.mul_apply, Matrix.submatrix_apply, id_eq]
    simpa only [Matrix.mul_apply] using congr_fun (congr_fun hGP i) (Fin.castLE hs j)
  rw [h1]; ext i j; rw [Matrix.mul_apply, Matrix.mul_apply]
  exact sum_castLE_eq_sum hs _ fun k hsk ↦ by
    simp only [Matrix.submatrix_apply, id_eq]
    rw [hRtri (Fin.lt_def.mpr (lt_of_lt_of_le j.isLt hsk)), mul_zero]

/-- **Equation `\eqref{eq:qrbb1}` (`lmsd2.tex:389-390`)**: under `G * Π = Q_hat * R_hat` with
orthonormal `Q_hat`, upper-triangular `R_hat`, invertible `qrRBlock R_hat hs`, and
`IsQuadGradientChain A g (fun j ↦ (α j)⁻¹)`, `Q_Gᵀ * A * Q_G = qrProjectedB ...`. -/
theorem qrProjectedB_eq_transpose_mul_mul {n m s : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {g : Fin (m + 1) → Fin n → ℝ} {Q_hat : Matrix (Fin n) (Fin m) ℝ}
    {R_hat : Matrix (Fin m) (Fin m) ℝ} {π : Equiv.Perm (Fin m)} {α : Fin m → ℝ} (hs : s ≤ m)
    (hQ : Q_hatᵀ * Q_hat = 1) (hRtri : R_hat.IsUpperTriangular)
    (hG : gradMatrix g * (π⁻¹).permMatrix ℝ = Q_hat * R_hat) (hR : IsUnit (qrRBlock R_hat hs))
    (hchain : IsQuadGradientChain A g fun j ↦ (α j)⁻¹) (hα : ∀ j, α j ≠ 0) :
    let Q_G := qrBasisSub Q_hat hs
    Q_Gᵀ * A * Q_G = qrProjectedB R_hat π (Q_Gᵀ *ᵥ g (Fin.last m)) α hs := by
  intro Q_G
  refine proj_mul_eq_appendCol (gradMatrix_mul_qrPermSub_eq hs
    (by rwa [Matrix.submatrix_id_perm_eq_mul_permMatrix]) hRtri) hR ?_ hchain hα
  rw [show gradMatrix g = Q_hat * R_hat * π.permMatrix ℝ by
      rw [← Matrix.mul_one (gradMatrix g), ← (by rw [← Matrix.permMatrix_mul, mul_inv_cancel,
        Matrix.permMatrix_one] : (π⁻¹).permMatrix ℝ * π.permMatrix ℝ = 1),
        ← Matrix.mul_assoc, hG],
    ← Matrix.mul_assoc Q_Gᵀ (Q_hat * R_hat),
    show Q_Gᵀ * (Q_hat * R_hat) = qrRTop R_hat hs from submatrix_transpose_mul_mul_eq hQ hs R_hat]

/-- Specialization of `qrProjectedB` at `π = 1` and `s = m` recovers `fletcherProjectedT`
(`lmsd2.tex:395`). -/
theorem qrProjectedB_one_eq_fletcherProjectedT {m : ℕ} (R_hat : Matrix (Fin m) (Fin m) ℝ)
    (r α : Fin m → ℝ) : qrProjectedB R_hat 1 r α le_rfl = fletcherProjectedT R_hat r α := by
  rw [qrProjectedB_def, show qrRTop R_hat le_rfl = R_hat by ext i j; rfl, Matrix.permMatrix_one,
    Matrix.mul_one, show qrPermSub (1 : Equiv.Perm (Fin m)) le_rfl = 1 by
      ext i j; simp [qrPermSub_apply, Matrix.one_apply],
    Matrix.mul_one, show qrRBlock R_hat le_rfl = R_hat by ext i j; rfl, fletcherProjectedT_def]

/-- Symmetry of `qrProjectedB` whenever `A` is symmetric. -/
theorem qrProjectedB_isSymm {n m s : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    {g : Fin (m + 1) → Fin n → ℝ} {Q_hat : Matrix (Fin n) (Fin m) ℝ}
    {R_hat : Matrix (Fin m) (Fin m) ℝ} {π : Equiv.Perm (Fin m)} {α : Fin m → ℝ} (hs : s ≤ m)
    (hQ : Q_hatᵀ * Q_hat = 1) (hRtri : R_hat.IsUpperTriangular)
    (hG : gradMatrix g * (π⁻¹).permMatrix ℝ = Q_hat * R_hat) (hR : IsUnit (qrRBlock R_hat hs))
    (hchain : IsQuadGradientChain A g fun j ↦ (α j)⁻¹) (hα : ∀ j, α j ≠ 0) :
    (qrProjectedB R_hat π ((qrBasisSub Q_hat hs)ᵀ *ᵥ g (Fin.last m)) α hs).IsSymm := by
  rw [← qrProjectedB_eq_transpose_mul_mul hs hQ hRtri hG hR hchain hα]
  exact (interlaces_orthonormal_proj hA (qrBasisSub_transpose_mul_self hQ hs)).1

/-- Positive definiteness, interlacing, and spectral containment in `[λ₁(A), λₙ(A)]` for
`B^QR = qrProjectedB` when `A.PosDef` (`lmsd2.tex:344, 404`). -/
theorem qrProjectedB_posDef_and_eigenvalues {n m s : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) {g : Fin (m + 1) → Fin n → ℝ} {Q_hat : Matrix (Fin n) (Fin m) ℝ}
    {R_hat : Matrix (Fin m) (Fin m) ℝ} {π : Equiv.Perm (Fin m)} {α : Fin m → ℝ} (hs : s ≤ m)
    (hQ : Q_hatᵀ * Q_hat = 1) (hRtri : R_hat.IsUpperTriangular)
    (hG : gradMatrix g * (π⁻¹).permMatrix ℝ = Q_hat * R_hat) (hR : IsUnit (qrRBlock R_hat hs))
    (hchain : IsQuadGradientChain A g fun j ↦ (α j)⁻¹) (hα : ∀ j, α j ≠ 0) :
    let B := qrProjectedB R_hat π ((qrBasisSub Q_hat hs)ᵀ *ᵥ g (Fin.last m)) α hs
    let hH := Matrix.isHermitian_iff_isSymm.mpr hA.isHermitian.isSymm
    B.IsSymm ∧ B.PosDef ∧ ∃ hB : B.IsHermitian, Matrix.Interlaces hB hH ∧
      ∀ i : Fin (Fintype.card (Fin s)),
        hB.eigenvaluesInc i ∈ Set.Icc (hH.eigenvaluesInc ⟨0, Fintype.card_pos⟩)
          (hH.eigenvaluesInc ⟨Fintype.card (Fin n) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) :=
  proj_posDef_and_eigenvalues_of_eq hA (qrBasisSub_transpose_mul_self hQ hs)
    (qrProjectedB_eq_transpose_mul_mul hs hQ hRtri hG hR hchain hα)

/-- Any thin column-pivoted QR factor from `Matrix.exists_thin_colPivoted_qr` has antitone
diagonal entries in magnitude. -/
theorem abs_diag_antitone_of_thin_colPivoted_qr {m : ℕ} {R₁ : Matrix (Fin m) (Fin m) ℝ}
    (htail : ∀ j k : Fin m, (j : ℕ) ≤ (k : ℕ) →
      (∑ r ∈ Finset.univ.filter (fun r : Fin m ↦ (j : ℕ) ≤ (r : ℕ)), ‖R₁ r k‖ ^ 2) ≤
        ‖R₁ j j‖ ^ 2) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (hk₂ : k₂ < m) :
    |R₁ ⟨k₂, hk₂⟩ ⟨k₂, hk₂⟩| ≤
      |R₁ ⟨k₁, lt_of_le_of_lt hk hk₂⟩ ⟨k₁, lt_of_le_of_lt hk hk₂⟩| := by
  simpa only [Real.norm_eq_abs] using (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    ((Finset.single_le_sum (fun r _ ↦ sq_nonneg ‖R₁ r ⟨k₂, hk₂⟩‖)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩)).trans (htail _ _ hk))

/-- Threshold-cut invertibility (`lmsd2.tex:376`): retaining indices with
`|R_hat j j| > thresh * |R_hat 0 0|` (`0 ≤ thresh`) makes `qrRBlock R_hat hs` invertible. -/
theorem isUnit_qrRBlock_of_thresh {m s : ℕ} {R_hat : Matrix (Fin m) (Fin m) ℝ}
    (hRtri : R_hat.IsUpperTriangular) (hs : s ≤ m) {thresh : ℝ} (hthresh : 0 ≤ thresh)
    (hkeep : ∀ j : Fin s,
      thresh * |R_hat ⟨0, lt_of_le_of_lt (Nat.zero_le _) (lt_of_lt_of_le j.isLt hs)⟩
        ⟨0, lt_of_le_of_lt (Nat.zero_le _) (lt_of_lt_of_le j.isLt hs)⟩| <
        |R_hat (Fin.castLE hs j) (Fin.castLE hs j)|) : IsUnit (qrRBlock R_hat hs) :=
  isUnit_of_isUpperTriangular_diag_ne_zero (fun _ _ hji ↦ hRtri hji) fun j ↦
    qrRBlock_apply R_hat hs j j ▸
      abs_pos.mp (lt_of_le_of_lt (mul_nonneg hthresh (abs_nonneg _)) (hkeep j))

/-- Constructive existence of thin Golub column-pivoted QR for `G : Matrix (Fin n) (Fin m) ℝ`
(`m ≤ n`), combining `Matrix.exists_colPivoted_qr` with `abs_diag_antitone`,
`diag_pos_of_lt_rank`, and invertibility of `qrRBlock R_hat hs` for all `s ≤ G.rank`
(`lmsd2.tex:371-377`). -/
theorem colPivotedQR_exists_and_diag_antitone {n m : ℕ} (hmn : m ≤ n)
    (G : Matrix (Fin n) (Fin m) ℝ) :
    ∃ (π : Equiv.Perm (Fin m)) (Q_hat : Matrix (Fin n) (Fin m) ℝ)
      (R_hat : Matrix (Fin m) (Fin m) ℝ),
      Q_hatᵀ * Q_hat = 1 ∧ R_hat.IsUpperTriangular ∧ (∀ j : Fin m, 0 ≤ R_hat j j) ∧
      G.submatrix id π = Q_hat * R_hat ∧ G * (π⁻¹).permMatrix ℝ = Q_hat * R_hat ∧
      (∀ (k₁ k₂ : ℕ) (hk : k₁ ≤ k₂) (hk₂ : k₂ < m), |R_hat ⟨k₂, hk₂⟩ ⟨k₂, hk₂⟩| ≤
        |R_hat ⟨k₁, lt_of_le_of_lt hk hk₂⟩ ⟨k₁, lt_of_le_of_lt hk hk₂⟩|) ∧
      (∀ k : ℕ, k < G.rank → ∀ hk : k < m, 0 < R_hat ⟨k, hk⟩ ⟨k, hk⟩) ∧
      (∀ s ≤ G.rank, ∀ hs : s ≤ m, IsUnit (qrRBlock R_hat hs)) := by
  obtain ⟨π, Q, R, hQR⟩ := Matrix.exists_colPivoted_qr G
  let Q_hat : Matrix (Fin n) (Fin m) ℝ := Q.submatrix id (Fin.castLE hmn)
  let R_hat : Matrix (Fin m) (Fin m) ℝ := R.submatrix (Fin.castLE hmn) id
  have hRtri : R_hat.IsUpperTriangular := fun i j hji ↦
    Matrix.isUpperTrapezoidal_iff.mp hQR.isUpperTrapezoidal (Fin.castLE hmn i) j
      (by simpa using hji)
  have hsub : G.submatrix id π = Q_hat * R_hat := by
    rw [hQR.submatrix_eq]; ext i j; rw [Matrix.mul_apply, Matrix.mul_apply]
    exact sum_castLE_eq_sum hmn _ fun k hkn ↦ by
      rw [Matrix.isUpperTrapezoidal_iff.mp hQR.isUpperTrapezoidal k j (lt_of_lt_of_le j.isLt hkn),
        mul_zero]
  refine ⟨π, Q_hat, R_hat, submatrix_transpose_mul_self_eq_one (by
      simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.mem_unitaryGroup_iff'.mp hQR.unitary_mem) hmn,
    hRtri, fun j ↦ hQR.diag_nonneg (Fin.castLE hmn j) j rfl, hsub,
    by rwa [← Matrix.submatrix_id_perm_eq_mul_permMatrix],
    fun k₁ k₂ hk hk₂ ↦ hQR.abs_diag_antitone hk (lt_of_lt_of_le hk₂ hmn) hk₂,
    fun k hkr _ ↦ hQR.diag_pos_of_lt_rank hkr, fun s hsRank hs ↦
      isUnit_of_isUpperTriangular_diag_ne_zero (fun _ _ hji ↦ hRtri hji) fun j ↦
        qrRBlock_apply R_hat hs j j ▸
          ne_of_gt (hQR.diag_pos_of_lt_rank (lt_of_lt_of_le j.isLt hsRank))⟩

/-! ### 4. Truncated SVD Projection `B^SVD` (`\eqref{eq:svdbb1-g}`, `lmsd2.tex:397-405`) -/

/-- Truncated left singular matrix `U_G = D.U[:, 1:s]` (`lmsd2.tex:399`). -/
def svdBasisU {n m r s : ℕ} (D : Matrix.CompactSVD n m r) (hs : s ≤ r) :
    Matrix (Fin n) (Fin s) ℝ := D.U.submatrix id (Fin.castLE hs)
theorem svdBasisU_def {n m r s : ℕ} (D : Matrix.CompactSVD n m r) (hs : s ≤ r) :
    svdBasisU D hs = D.U.submatrix id (Fin.castLE hs) := by rfl
@[simp] theorem svdBasisU_apply {n m r s : ℕ} (D : Matrix.CompactSVD n m r) (hs : s ≤ r)
    (i : Fin n) (j : Fin s) : svdBasisU D hs i j = D.U i (Fin.castLE hs j) := by rfl

/-- Truncated right singular matrix `V_G = D.V[:, 1:s]` (`lmsd2.tex:399`). -/
def svdBasisV {n m r s : ℕ} (D : Matrix.CompactSVD n m r) (hs : s ≤ r) :
    Matrix (Fin m) (Fin s) ℝ := D.V.submatrix id (Fin.castLE hs)
theorem svdBasisV_def {n m r s : ℕ} (D : Matrix.CompactSVD n m r) (hs : s ≤ r) :
    svdBasisV D hs = D.V.submatrix id (Fin.castLE hs) := by rfl
@[simp] theorem svdBasisV_apply {n m r s : ℕ} (D : Matrix.CompactSVD n m r) (hs : s ≤ r)
    (i : Fin m) (j : Fin s) : svdBasisV D hs i j = D.V i (Fin.castLE hs j) := by rfl

/-- Truncated singular-value diagonal matrix `Σ_G = diag(σ₁, …, σ_s)` (`lmsd2.tex:399`). -/
def svdSigma {n m r s : ℕ} (D : Matrix.CompactSVD n m r) (hs : s ≤ r) :
    Matrix (Fin s) (Fin s) ℝ := Matrix.diagonal (D.s ∘ Fin.castLE hs)
theorem svdSigma_def {n m r s : ℕ} (D : Matrix.CompactSVD n m r) (hs : s ≤ r) :
    svdSigma D hs = Matrix.diagonal (D.s ∘ Fin.castLE hs) := by rfl
@[simp] theorem svdSigma_apply {n m r s : ℕ} (D : Matrix.CompactSVD n m r) (hs : s ≤ r)
    (i j : Fin s) : svdSigma D hs i j = if i = j then D.s (Fin.castLE hs i) else 0 := by
  rw [svdSigma_def, Matrix.diagonal_apply]; rfl

/-- Truncated rank-`s` SVD reconstruction `G₁ = U_G * Σ_G * V_Gᵀ` (`lmsd2.tex:399`). -/
def svdApproxG₁ {n m r s : ℕ} (D : Matrix.CompactSVD n m r) (hs : s ≤ r) :
    Matrix (Fin n) (Fin m) ℝ := svdBasisU D hs * svdSigma D hs * (svdBasisV D hs)ᵀ
theorem svdApproxG₁_def {n m r s : ℕ} (D : Matrix.CompactSVD n m r) (hs : s ≤ r) :
    svdApproxG₁ D hs = svdBasisU D hs * svdSigma D hs * (svdBasisV D hs)ᵀ := by rfl

/-- Truncated-SVD projected matrix `B^SVD` (`\eqref{eq:svdbb1-g}`, `lmsd2.tex:402`). -/
noncomputable def svdProjectedB {n m r s : ℕ} (D : Matrix.CompactSVD n m r) (r_vec : Fin s → ℝ)
    (α : Fin m → ℝ) (hs : s ≤ r) : Matrix (Fin s) (Fin s) ℝ :=
  appendCol (svdSigma D hs * (svdBasisV D hs)ᵀ) r_vec * fletcherMatrixJ α *
    svdBasisV D hs * (svdSigma D hs)⁻¹
theorem svdProjectedB_def {n m r s : ℕ} (D : Matrix.CompactSVD n m r) (r_vec : Fin s → ℝ)
    (α : Fin m → ℝ) (hs : s ≤ r) :
    svdProjectedB D r_vec α hs = appendCol (svdSigma D hs * (svdBasisV D hs)ᵀ) r_vec *
      fletcherMatrixJ α * svdBasisV D hs * (svdSigma D hs)⁻¹ := by rfl

/-- Orthonormality of `svdBasisU D hs` and `svdBasisV D hs` for a compact SVD of `G`. -/
theorem svdBasis_orthonormal {n m r s : ℕ} {D : Matrix.CompactSVD n m r}
    {G : Matrix (Fin n) (Fin m) ℝ} (hs : s ≤ r) (hD : D.IsCompactSVD G) :
    (svdBasisU D hs)ᵀ * svdBasisU D hs = 1 ∧ (svdBasisV D hs)ᵀ * svdBasisV D hs = 1 := by
  rcases (Matrix.CompactSVD.isCompactSVD_iff D G).mp hD with ⟨hU, hV, -, -⟩
  exact ⟨submatrix_transpose_mul_self_eq_one hU hs, submatrix_transpose_mul_self_eq_one hV hs⟩

/-- Truncated SVD identities `G₁ * V_G = G * V_G` and `U_G = G * V_G * Σ_G⁻¹`
(`lmsd2.tex:399`). -/
theorem svdApproxG₁_mul_V_eq {n m r s : ℕ} {D : Matrix.CompactSVD n m r}
    {G : Matrix (Fin n) (Fin m) ℝ} (hs : s ≤ r) (hD : D.IsCompactSVD G) :
    svdApproxG₁ D hs * svdBasisV D hs = G * svdBasisV D hs ∧
      ((∀ j : Fin s, 0 < D.s (Fin.castLE hs j)) →
        svdBasisU D hs = G * svdBasisV D hs * (svdSigma D hs)⁻¹) := by
  rcases (Matrix.CompactSVD.isCompactSVD_iff D G).mp hD with ⟨-, hV, -, hG⟩
  have hVtV : D.Vᵀ * svdBasisV D hs =
      Matrix.of fun (i : Fin r) (j : Fin s) ↦ if i = Fin.castLE hs j then (1 : ℝ) else 0 := by
    ext i j; simpa only [Matrix.mul_apply, Matrix.transpose_apply, svdBasisV_apply,
      Matrix.one_apply, Matrix.of_apply] using congr_fun (congr_fun hV i) (Fin.castLE hs j)
  have h2 : G * svdBasisV D hs = svdBasisU D hs * svdSigma D hs := by
    rw [hG, Matrix.CompactSVD.eval_def, Matrix.mul_assoc, Matrix.mul_assoc, hVtV]
    ext i j; simp [Matrix.mul_apply, Matrix.diagonal_apply]
  refine ⟨?_, fun hpos ↦ ?_⟩
  · rw [svdApproxG₁_def, Matrix.mul_assoc,
      show (svdBasisV D hs)ᵀ * svdBasisV D hs = 1 from submatrix_transpose_mul_self_eq_one hV hs,
      Matrix.mul_one, h2]
  · have hdet : IsUnit (svdSigma D hs).det := by
      rw [svdSigma_def, Matrix.det_diagonal, isUnit_iff_ne_zero]
      exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ ne_of_gt (hpos j)
    rw [h2, Matrix.mul_assoc, Matrix.mul_nonsing_inv (svdSigma D hs) hdet, Matrix.mul_one]

/-- **Equation `\eqref{eq:svdbb1-g}` (`lmsd2.tex:401-402`)**: for any compact SVD `D` of
`gradMatrix g` with `0 < D.s (Fin.castLE hs j)`,
`U_Gᵀ * A * U_G = svdProjectedB D (U_Gᵀ *ᵥ g (Fin.last m)) α hs`. -/
theorem svdProjectedB_eq_transpose_mul_mul {n m r s : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {g : Fin (m + 1) → Fin n → ℝ} {D : Matrix.CompactSVD n m r} {α : Fin m → ℝ} (hs : s ≤ r)
    (hD : D.IsCompactSVD (gradMatrix g)) (hpos : ∀ j : Fin s, 0 < D.s (Fin.castLE hs j))
    (hchain : IsQuadGradientChain A g fun j ↦ (α j)⁻¹) (hα : ∀ j, α j ≠ 0) :
    let U_G := svdBasisU D hs
    U_Gᵀ * A * U_G = svdProjectedB D (U_Gᵀ *ᵥ g (Fin.last m)) α hs := by
  intro U_G
  rcases (Matrix.CompactSVD.isCompactSVD_iff D (gradMatrix g)).mp hD with ⟨hU, -, -, hG⟩
  have hdet : IsUnit (svdSigma D hs).det := by
    rw [svdSigma_def, Matrix.det_diagonal, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ ne_of_gt (hpos j)
  refine proj_mul_eq_appendCol ?_ ((Matrix.isUnit_iff_isUnit_det _).mpr hdet) ?_ hchain hα
  · rw [show U_G = gradMatrix g * svdBasisV D hs * (svdSigma D hs)⁻¹ from
        (svdApproxG₁_mul_V_eq hs hD).2 hpos,
      Matrix.mul_assoc, Matrix.nonsing_inv_mul (svdSigma D hs) hdet, Matrix.mul_one]
  · rw [hG, Matrix.CompactSVD.eval_def, Matrix.mul_assoc D.U,
      show U_Gᵀ * (D.U * (Matrix.diagonal D.s * D.Vᵀ)) =
        (Matrix.diagonal D.s * D.Vᵀ).submatrix (Fin.castLE hs) id from
          submatrix_transpose_mul_mul_eq hU hs _]
    ext i j; simp [Matrix.mul_apply, Matrix.diagonal_apply]

/-- Threshold-cut identification `G.truncSvdTol tol = svdApproxG₁ D hs` for any compact SVD `D`
of `G` (`lmsd2.tex:399`). -/
theorem svdApproxG₁_eq_truncSvdTol {n m r s : ℕ} {D : Matrix.CompactSVD n m r}
    {G : Matrix (Fin n) (Fin m) ℝ} (hs : s ≤ r) (hD : D.IsCompactSVD G) (tol : ℝ)
    (hkeep : ∀ j : Fin s, 0 < D.s (Fin.castLE hs j) ∧ tol ≤ D.s (Fin.castLE hs j))
    (hdrop : ∀ k : Fin r, s ≤ (k : ℕ) → ¬ (0 < D.s k ∧ tol ≤ D.s k)) :
    G.truncSvdTol tol = svdApproxG₁ D hs := by
  rcases (Matrix.CompactSVD.isCompactSVD_iff D G).mp hD with ⟨hU, hV, hσ, hG⟩
  rw [Matrix.truncSvdTol_eq_of_svd
      (by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.CompactSVD.eval_def] using hG :
          G = D.U * Matrix.diagonal (fun k ↦ (D.s k : ℝ)) * D.Vᴴ)
      (by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hU)
      (by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hV) hσ tol,
    Matrix.conjTranspose_eq_transpose_of_trivial, svdApproxG₁_def, svdSigma_def]
  ext i j; rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Function.comp_apply, Matrix.transpose_apply, svdBasisU_apply,
    svdBasisV_apply]
  rw [sum_castLE_eq_sum hs _ fun k hsk ↦ by
    rw [ite_eq_right_iff.mpr fun h ↦ (hdrop k hsk h).elim, mul_zero, zero_mul]]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [ite_eq_left_iff.mpr fun h ↦ (h (hkeep k)).elim]; simp

/-- Every `G : Matrix (Fin n) (Fin m) ℝ` admits an ordered thin SVD `D` whose threshold
truncation `G.truncSvdTol tol` equals `svdApproxG₁ D hs` for the prefix `s` of positive
singular values `≥ tol` (`lmsd2.tex:399`). -/
theorem exists_orderedThinSVD_truncSvdTol_eq {n m : ℕ} (G : Matrix (Fin n) (Fin m) ℝ)
    (tol : ℝ) :
    ∃ (D : Matrix.CompactSVD n m (min n m)) (s : ℕ) (hs : s ≤ min n m),
      D.IsOrderedThinSVD G ∧ G.truncSvdTol tol = svdApproxG₁ D hs ∧
      (∀ j : Fin s, 0 < D.s (Fin.castLE hs j) ∧ tol ≤ D.s (Fin.castLE hs j)) ∧
      (∀ k : Fin (min n m), s ≤ (k : ℕ) → ¬ (0 < D.s k ∧ tol ≤ D.s k)) := by
  obtain ⟨D, hD⟩ := Matrix.exists_orderedThinSVD G
  let S := Finset.univ.filter fun k : Fin (min n m) ↦ 0 < D.s k ∧ tol ≤ D.s k
  let s := S.card
  have hs : s ≤ min n m := (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin _)
  have hdown : ∀ k₁ k₂ : Fin (min n m), k₁ ≤ k₂ → k₂ ∈ S → k₁ ∈ S := fun k₁ k₂ hk h2 ↦
    let h := (Finset.mem_filter.mp h2).2
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le h.1 (hD.2 hk), h.2.trans (hD.2 hk)⟩
  have hprefix : ∀ k : Fin (min n m), k ∈ S ↔ (k : ℕ) < s := fun k ↦
    ⟨fun hk ↦ Nat.lt_of_succ_le <| by
      simpa using Finset.card_le_card (show Finset.Iic k ⊆ S from
        fun i hi ↦ hdown i k (Finset.mem_Iic.mp hi) hk),
     fun hk ↦ by_contra fun hn ↦ (Nat.not_lt.mpr <| by
      simpa using Finset.card_le_card (show S ⊆ Finset.Iio k from fun i hi ↦
        Finset.mem_Iio.mpr <| by_contra fun hge ↦ hn (hdown k i (not_lt.mp hge) hi))) hk⟩
  have hkeep : ∀ j : Fin s, 0 < D.s (Fin.castLE hs j) ∧ tol ≤ D.s (Fin.castLE hs j) :=
    fun j ↦ (Finset.mem_filter.mp ((hprefix (Fin.castLE hs j)).mpr j.isLt)).2
  have hdrop : ∀ k : Fin (min n m), s ≤ (k : ℕ) → ¬ (0 < D.s k ∧ tol ≤ D.s k) := fun k hk hm ↦
    (Nat.not_lt.mpr hk) ((hprefix k).mp (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩))
  exact ⟨D, s, hs, hD, svdApproxG₁_eq_truncSvdTol hs hD.1 tol hkeep hdrop, hkeep, hdrop⟩

/-- Symmetry of `svdProjectedB` whenever `A` is symmetric. -/
theorem svdProjectedB_isSymm {n m r s : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    {g : Fin (m + 1) → Fin n → ℝ} {D : Matrix.CompactSVD n m r} {α : Fin m → ℝ} (hs : s ≤ r)
    (hD : D.IsCompactSVD (gradMatrix g)) (hpos : ∀ j : Fin s, 0 < D.s (Fin.castLE hs j))
    (hchain : IsQuadGradientChain A g fun j ↦ (α j)⁻¹) (hα : ∀ j, α j ≠ 0) :
    (svdProjectedB D ((svdBasisU D hs)ᵀ *ᵥ g (Fin.last m)) α hs).IsSymm := by
  rw [← svdProjectedB_eq_transpose_mul_mul hs hD hpos hchain hα]
  exact (interlaces_orthonormal_proj hA (svdBasis_orthonormal hs hD).1).1

/-- Positive definiteness, interlacing, and spectral containment in `[λ₁(A), λₙ(A)]` for
`B^SVD = svdProjectedB` when `A.PosDef` (`lmsd2.tex:344, 404`). -/
theorem svdProjectedB_posDef_and_eigenvalues {n m r s : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) {g : Fin (m + 1) → Fin n → ℝ}
    {D : Matrix.CompactSVD n m r} {α : Fin m → ℝ} (hs : s ≤ r)
    (hD : D.IsCompactSVD (gradMatrix g)) (hpos : ∀ j : Fin s, 0 < D.s (Fin.castLE hs j))
    (hchain : IsQuadGradientChain A g fun j ↦ (α j)⁻¹) (hα : ∀ j, α j ≠ 0) :
    let B := svdProjectedB D ((svdBasisU D hs)ᵀ *ᵥ g (Fin.last m)) α hs
    let hH := Matrix.isHermitian_iff_isSymm.mpr hA.isHermitian.isSymm
    B.IsSymm ∧ B.PosDef ∧ ∃ hB : B.IsHermitian, Matrix.Interlaces hB hH ∧
      ∀ i : Fin (Fintype.card (Fin s)),
        hB.eigenvaluesInc i ∈ Set.Icc (hH.eigenvaluesInc ⟨0, Fintype.card_pos⟩)
          (hH.eigenvaluesInc ⟨Fintype.card (Fin n) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) :=
  proj_posDef_and_eigenvalues_of_eq hA (svdBasis_orthonormal hs hD).1
    (svdProjectedB_eq_transpose_mul_mul hs hD hpos hchain hα)

/-! ### 5. Truncated Non-Krylov / Non-Tridiagonal Witness (`lmsd2.tex:405`) -/

/-- Every `2 × 2` matrix is trivially tridiagonal (showing `s ≥ 3` is needed for
non-tridiagonal projections). -/
theorem isTridiagonal_fin_two (M : Matrix (Fin 2) (Fin 2) ℝ) : M.IsTridiagonal := by
  rw [Matrix.isTridiagonal_iff]; intro i j hij; omega

/-- Concrete `n = 4, m = 4, s = 3` SPD witness (`lmsd2.tex:405`): `A` is diagonal SPD,
`g` satisfies `IsQuadGradientChain A g β`, and `Q_G` is an orthonormal basis of a 3D subspace
of `span(G)` distinct from `matrixKrylovSubspace A (g 0) 3` such that `Q_Gᵀ * A * Q_G` is not
tridiagonal. -/
theorem truncated_nonKrylov_nonTridiagonal_witness :
    let A : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![1, 2, 3, 4]
    let β : Fin 4 → ℝ := ![1, (1 / 2 : ℝ), (1 / 3 : ℝ), 1]
    let g : Fin 5 → Fin 4 → ℝ := fun k ↦ match k with
      | 0 => ![1, 1, 1, 1] | 1 => ![0, -1, -2, -3]
      | 2 => ![0, 0, 1, 3] | 3 => ![0, 0, 0, -1] | 4 => ![0, 0, 0, 3]
    let Q_G : Matrix (Fin 4) (Fin 3) ℝ :=
      (1 / 2 : ℝ) • Matrix.of ![![1, 1, 1], ![1, -1, 1], ![1, 1, -1], ![1, -1, -1]]
    A.PosDef ∧ IsQuadGradientChain A g β ∧ Q_Gᵀ * Q_G = 1 ∧
      Module.finrank ℝ (LinearMap.range Q_G.mulVecLin) = 3 ∧
      LinearMap.range Q_G.mulVecLin ≤ LinearMap.range (gradMatrix g).mulVecLin ∧
      LinearMap.range Q_G.mulVecLin ≠ matrixKrylovSubspace A (g 0) 3 ∧
      ¬ (Q_Gᵀ * A * Q_G).IsTridiagonal := by
  intro A β g Q_G
  have hPos : A.PosDef := Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hchain : IsQuadGradientChain A g β := by
    rw [isQuadGradientChain_iff]; intro j; fin_cases j <;> ext i <;> fin_cases i <;>
      simp [A, β, g, Matrix.mulVec_diagonal] <;> norm_num
  have hQ : Q_Gᵀ * Q_G = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Q_G, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
  have hfin : Module.finrank ℝ (LinearMap.range Q_G.mulVecLin) = 3 := by
    rw [LinearMap.finrank_range_of_inj (mulVec_injective_of_transpose_mul_self_eq_one hQ),
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hsub : LinearMap.range Q_G.mulVecLin ≤ LinearMap.range (gradMatrix g).mulVecLin :=
    fun y _ ↦ ⟨![y 0, y 0 - y 1, y 2 - 2 * y 1 + y 0, -y 3 + 3 * y 2 - 3 * y 1 + y 0], by
      ext i; fin_cases i <;>
        simp [gradMatrix_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four, g] <;> ring⟩
  have hneq : LinearMap.range Q_G.mulVecLin ≠ matrixKrylovSubspace A (g 0) 3 := by
    intro heq
    rcases (heq ▸ pow_mulVec_mem_matrixKrylovSubspace A (g 0) (by norm_num) :
        (A ^ 2) *ᵥ g 0 ∈ LinearMap.range Q_G.mulVecLin) with ⟨c, hc⟩
    rw [Matrix.mulVecLin_apply] at hc
    let q₃ : Fin 4 → ℝ := ![1, -1, -1, 1]
    have hqQ : q₃ ⬝ᵥ (Q_G *ᵥ c) = 0 := by
      rw [Matrix.dotProduct_mulVec, show q₃ ᵥ* Q_G = 0 by
        ext j; fin_cases j <;> simp [q₃, Q_G, Matrix.vecMul, dotProduct, Fin.sum_univ_four],
        zero_dotProduct]
    have hqA : q₃ ⬝ᵥ ((A ^ 2) *ᵥ g 0) = 4 := by
      simp [q₃, A, g, sq, Matrix.diagonal_mul_diagonal, Matrix.mulVec_diagonal,
        dotProduct, Fin.sum_univ_four]; norm_num
    rw [hc, hqA] at hqQ; norm_num at hqQ
  have hnotTri : ¬ (Q_Gᵀ * A * Q_G).IsTridiagonal := fun htri ↦ by
    have h02 := (Matrix.isTridiagonal_iff.mp htri) 0 2 (Or.inl (by decide))
    simp [Q_G, A, Matrix.mul_apply, Fin.sum_univ_four] at h02; norm_num at h02
  exact ⟨hPos, hchain, hQ, hfin, hsub, hneq, hnotTri⟩

/-! ### 6. Proposition 3(i),(iii) (`\label{prop:ls}`, `lmsd2.tex:556-567`) -/

section StandardLeastSquaresRitz
open scoped Matrix.Norms.Frobenius

/-- **Proposition 3(i) (`\label{prop:ls}`, `lmsd2.tex:560`)**: when `S.mulVec` is injective,
`B₀ = S.pinv * Y = (Sᵀ * S)⁻¹ * (Sᵀ * Y)` is the unique minimizer of `B ↦ ‖Y - S * B‖`. -/
theorem prop_ls_standard_unique_min {n m : ℕ} {S Y : Matrix (Fin n) (Fin m) ℝ}
    (hS : Function.Injective S.mulVec) :
    let B₀ := S.pinv * Y
    B₀ = (Sᵀ * S)⁻¹ * (Sᵀ * Y) ∧ S.IsFrobeniusLeastSquares Y B₀ ∧
      ∀ B : Matrix (Fin m) (Fin m) ℝ,
        ‖Y - S * B₀‖ ≤ ‖Y - S * B‖ ∧ (‖Y - S * B‖ = ‖Y - S * B₀‖ ↔ B = B₀) := by
  intro B₀
  have hpinv : S.pinv = (Sᵀ * S)⁻¹ * Sᵀ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.pinv_eq_of_mulVec_injective hS
  have hB₀ : B₀ = (Sᵀ * S)⁻¹ * (Sᵀ * Y) := by
    dsimp only [B₀]; rw [hpinv, Matrix.mul_assoc]
  have hls : S.IsFrobeniusLeastSquares Y B₀ := Matrix.isFrobeniusLeastSquares_pinv_mul S Y
  refine ⟨hB₀, hls, fun B ↦ ?_⟩
  have hle : ‖Y - S * B₀‖ ≤ ‖Y - S * B‖ := by
    rw [norm_sub_rev Y (S * B₀), norm_sub_rev Y (S * B)]; exact hls B
  refine ⟨hle, ⟨fun heq ↦ ?_, fun heq ↦ by rw [heq]⟩⟩
  have hBls : S.IsFrobeniusLeastSquares Y B := fun X ↦ by
    rw [norm_sub_rev (S * B) Y, heq, norm_sub_rev Y (S * B₀)]; exact hls X
  exact (Matrix.isFrobeniusLeastSquares_iff_eq_pinv_mul_of_mulVec_injective hS).mp hBls

end StandardLeastSquaresRitz

/-- **Proposition 3(iii) (`\label{prop:ls}`, `lmsd2.tex:562`)**: in the quadratic case
`Y = A * S` with `S.mulVec` injective, `(θ, c)` is an eigenpair of `S.pinv * Y` iff it
satisfies the pencil `(Sᵀ * Y, Sᵀ * S)` and the standard Rayleigh–Ritz Galerkin condition
`\eqref{eq:ritz}`. -/
theorem prop_ls_standard_eigen_ritz {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {S Y : Matrix (Fin n) (Fin m) ℝ} (hS : Function.Injective S.mulVec) (hY : Y = A * S)
    (θ : ℝ) (c : Fin m → ℝ) :
    ((S.pinv * Y) *ᵥ c = θ • c ↔ (Sᵀ * Y) *ᵥ c = θ • ((Sᵀ * S) *ᵥ c)) ∧
      ((Sᵀ * Y) *ᵥ c = θ • ((Sᵀ * S) *ᵥ c) ↔
        ∀ y ∈ LinearMap.range S.mulVecLin, y ⬝ᵥ (A *ᵥ (S *ᵥ c) - θ • (S *ᵥ c)) = 0) :=
  ⟨(pencil_iff_pinv_mul_eigenpair hS θ c).symm,
    (galerkinCondition_iff_pencil hY θ c).symm⟩

/-- **Proposition 3(iii), spectrum similarity (`lmsd2.tex:562, 566`)**: when `S = Q * W`
(`Qᵀ * Q = 1`, `IsUnit W`) and `Y = A * S`, `S.pinv * Y` equals
`W⁻¹ * (Qᵀ * A * Q) * W` and has the identical real spectrum `spectrum ℝ (Qᵀ * A * Q)`. -/
theorem prop_ls_standard_spectrum_eq {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {S Y Q : Matrix (Fin n) (Fin m) ℝ} {W : Matrix (Fin m) (Fin m) ℝ} (hSW : S = Q * W)
    (hQ : Qᵀ * Q = 1) (hW : IsUnit W) (hY : Y = A * S) :
    S.pinv * Y = W⁻¹ * (Qᵀ * A * Q) * W ∧
      spectrum ℝ (S.pinv * Y) = spectrum ℝ (Qᵀ * A * Q) := by
  have hS : Function.Injective S.mulVec := by
    rw [show S.mulVec = Q.mulVec ∘ W.mulVec by ext x; simp [hSW, Matrix.mulVec_mulVec]]
    exact (mulVec_injective_of_transpose_mul_self_eq_one hQ).comp
      (Matrix.mulVec_injective_of_isUnit hW)
  have hpinv : S.pinv = (Sᵀ * S)⁻¹ * Sᵀ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.pinv_eq_of_mulVec_injective hS
  have hdetW : IsUnit W.det := (Matrix.isUnit_iff_isUnit_det W).mp hW
  have hdetWt : IsUnit Wᵀ.det := (Matrix.det_transpose W).symm ▸ hdetW
  have hStSinv : (Sᵀ * S)⁻¹ = W⁻¹ * (Wᵀ)⁻¹ := by
    rw [hSW, Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Qᵀ Q W, hQ, Matrix.one_mul]
    exact Matrix.inv_eq_right_inv <| by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc W, Matrix.mul_nonsing_inv W hdetW, Matrix.one_mul,
        Matrix.mul_nonsing_inv Wᵀ hdetWt]
  have hB : S.pinv * Y = W⁻¹ * (Qᵀ * A * Q) * W := by
    rw [hpinv, Matrix.mul_assoc, hStSinv, hY, hSW, Matrix.transpose_mul]
    calc W⁻¹ * (Wᵀ)⁻¹ * (Wᵀ * Qᵀ * (A * (Q * W)))
        = W⁻¹ * (((Wᵀ)⁻¹ * Wᵀ) * (Qᵀ * A * Q * W)) := by simp only [Matrix.mul_assoc]
      _ = W⁻¹ * (Qᵀ * A * Q) * W := by
          rw [Matrix.nonsing_inv_mul Wᵀ hdetWt, Matrix.one_mul]; simp only [Matrix.mul_assoc]
  have hWinv : IsUnit W⁻¹ :=
    ⟨⟨W⁻¹, W, Matrix.nonsing_inv_mul W hdetW, Matrix.mul_nonsing_inv W hdetW⟩, rfl⟩
  refine ⟨hB, ?_⟩
  rw [hB]; ext μ; simp only [spectrum.mem_iff, not_iff_not]
  let M : Matrix (Fin m) (Fin m) ℝ := algebraMap ℝ (Matrix (Fin m) (Fin m) ℝ) μ - Qᵀ * A * Q
  rw [show algebraMap ℝ (Matrix (Fin m) (Fin m) ℝ) μ - W⁻¹ * (Qᵀ * A * Q) * W = W⁻¹ * M * W by
    dsimp only [M]
    nth_rw 1 [show algebraMap ℝ (Matrix (Fin m) (Fin m) ℝ) μ =
        W⁻¹ * algebraMap ℝ (Matrix (Fin m) (Fin m) ℝ) μ * W by
      rw [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        Matrix.nonsing_inv_mul W hdetW]]
    rw [← Matrix.sub_mul, ← Matrix.mul_sub]]
  refine ⟨fun hu ↦ ?_, fun hu ↦ (hWinv.mul hu).mul hW⟩
  have hu' := (hW.mul hu).mul hWinv
  rwa [show W * (W⁻¹ * M * W) * W⁻¹ = M by
    calc W * (W⁻¹ * M * W) * W⁻¹ = (W * W⁻¹) * M * (W * W⁻¹) := by simp only [Matrix.mul_assoc]
      _ = M := by rw [Matrix.mul_nonsing_inv W hdetW, Matrix.one_mul, Matrix.mul_one]] at hu'

end Papers.arxiv_2308_15145
