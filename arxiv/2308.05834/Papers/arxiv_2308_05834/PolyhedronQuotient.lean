module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debraj Chakrabarti, Isaac Cinzori, Ishani
   Gaidhane, Jonathan Gregory, Mary Wright, "Bergman kernels of monomial polyhedra",
   arXiv:2308.05834, https://arxiv.org/abs/2308.05834, DOI:
   https://doi.org/10.1016/j.jmaa.2023.127723. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
public import Papers.arxiv_2308_05834.MonomialCovering

/-!
# Monomial Polyhedra as Quotient Domains and Coordinate Deck Orders

Proper holomorphic product-disc quotient coverings of bounded monomial polyhedra
(Proposition 3.8), coordinate projection deck orders (Lemma 4.13), and the $\det B = -1$
row-swap counterexample illustrating why the standing $\det B > 0$ orientation assumption
(Eq. (2.7a)) is needed in Section 3.3.

## Main declarations

* `det_ne_zero_of_isMonomialPolyhedronMatrix`, `inv_nonneg_of_isMonomialPolyhedronMatrix`,
  `adjugate_nonneg_of_isMonomialPolyhedronMatrix`, `swapTwoMatrix`,
  `isMonomialPolyhedronMatrix_and_adjugate_neg_swapTwoMatrix`: $B^{-1} \ge 0$,
  $\mathrm{adj}\, B \ge 0$ ($\det B > 0$), and the $\det B = -1$ row-swap counterexample.
* `monomialAdjugateNat`, `monomialCoverFactor`, `monomialCoverDomain`,
  `preimage_monomialMap_monomialPolyhedron`, `isProperMap_monomialMap_monomialCoverDomain`,
  `surjOn_monomialMap_monomialCoverDomain`,
  `exists_product_covering_of_isMonomialPolyhedronMatrix`: $\phi_{\mathrm{adj}\, B}^{-1}
  (\mathcal{U}_B) = \Omega$, proper surjection $\Omega \to \mathcal{U}_B$, and regular
  covering on $\Omega \cap (\mathbb{C}^*)^n$.
* `natCard_monomialDeckProj_eq_natAbs_det`, `natCast_natCard_monomialDeckProj_eq_det`,
  `pow_natAbs_det_eq_one_of_mem_monomialDeckSubgroup`: exact order $|\Gamma_j| = \det B$ under
  unit row greatest common divisors.

## Source correspondence (`main.tex`)

* Proposition 3.8, Eqs. (3.9), (3.10): `isUnit_and_inv_nonneg_of_isMonomialPolyhedronMatrix`,
  `adjugate_nonneg_of_isMonomialPolyhedronMatrix`, `preimage_monomialMap_monomialPolyhedron`,
  `isProperMap_monomialMap_monomialCoverDomain`, `surjOn_monomialMap_monomialCoverDomain`,
  `isCoveringMap_monomialMap_monomialCoverDomain`, `monomialDeckMulEquivDeckCoverDomain`,
  `exists_product_covering_of_isMonomialPolyhedronMatrix`.
* Lemma 4.13, Eq. (4.14): `natCard_monomialDeckProj_eq_natAbs_det`,
  `natCast_natCard_monomialDeckProj_eq_det`, `pow_natAbs_det_eq_one_of_mem_monomialDeckSubgroup`.

## Formalization notes

* Proposition 3.8(2) (Eq. (3.9)) requires the standing orientation assumption $\det B > 0$
  (Eq. (2.7a)), witnessed by `isMonomialPolyhedronMatrix_and_adjugate_neg_swapTwoMatrix`
  (`swapTwoMatrix`) and included as `0 < B.det`; see `Papers/arxiv_2308_05834/README.md`.
-/

public section

open Complex Filter Function Metric Set
open scoped BigOperators ComplexConjugate Matrix Topology

namespace Papers.arxiv_2308_05834

/-! ### 3. Monomial polyhedra as quotient domains and the $\det B < 0$ counterexample -/
section PolyhedronQuotient

private lemma real_exp_zpow (r : ℝ) (m : ℤ) : Real.exp r ^ m = Real.exp (m * r) := by
  cases m with
  | ofNat d => simp [← Real.exp_nat_mul]
  | negSucc d => rw [zpow_negSucc, ← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; push_cast; ring

private lemma recession_nonpos_of_isMonomialPolyhedronMatrix {n : ℕ}
    {B : Matrix (Fin n) (Fin n) ℤ} (hB : IsMonomialPolyhedronMatrix B)
    {w : Fin n → ℝ} (hw : ∀ j : Fin n, ∑ k : Fin n, (B j k : ℝ) * w k ≤ 0) :
    ∀ k : Fin n, w k ≤ 0 := by
  obtain ⟨hopen, hconn, hbdd⟩ := isMonomialPolyhedronMatrix_iff.mp hB
  obtain ⟨z₁, hz₁_poly, hz₁_torus⟩ :=
    (dense_complexTorus n).inter_open_nonempty (monomialPolyhedron B) hopen hconn.nonempty
  rw [mem_complexTorus_iff] at hz₁_torus; rw [mem_monomialPolyhedron_iff] at hz₁_poly
  let x₀ : Fin n → ℝ := fun k ↦ Real.log ‖z₁ k‖
  have hx₀_neg : ∀ j : Fin n, ∑ k : Fin n, (B j k : ℝ) * x₀ k < 0 := fun j ↦ by
    have hj := hz₁_poly.2 j
    simp_rw [show ∀ k : Fin n, ‖z₁ k‖ = Real.exp (x₀ k) from
      fun k ↦ (Real.exp_log (norm_pos_iff.mpr (hz₁_torus k))).symm,
      real_exp_zpow, ← Real.exp_sum, Real.exp_lt_one_iff] at hj; exact hj
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hbdd
  let M : ℝ := max R 1; have hM_pos : 0 < M := lt_max_of_lt_right zero_lt_one
  have hray_bdd : ∀ (t : ℝ), 0 ≤ t → ∀ k : Fin n, x₀ k + t * w k ≤ Real.log M := fun t ht k ↦ by
    let zt : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 fun i ↦ (Real.exp (x₀ i + t * w i) : ℂ)
    have hzt_norm : ∀ i : Fin n, ‖zt i‖ = Real.exp (x₀ i + t * w i) := fun i ↦ by
      change ‖(Real.exp (x₀ i + t * w i) : ℂ)‖ = _
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hzt_mem : zt ∈ monomialPolyhedron B := mem_monomialPolyhedron_iff.mpr
      ⟨fun _ i _ ↦ Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _), fun j ↦ by
        simp_rw [hzt_norm, real_exp_zpow, ← Real.exp_sum, Real.exp_lt_one_iff]
        rw [show (∑ i : Fin n, (B j i : ℝ) * (x₀ i + t * w i)) =
            (∑ i : Fin n, (B j i : ℝ) * x₀ i) + t * (∑ i : Fin n, (B j i : ℝ) * w i) by
          simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
          exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ by ring)]
        nlinarith [hx₀_neg j, hw j]⟩
    have hzt_le_M : ‖zt‖ ≤ M := (mem_closedBall_zero_iff.mp (hR hzt_mem)).trans (le_max_left R 1)
    have hsq : ‖zt k‖ ^ 2 ≤ ‖zt‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖zt i‖) (Finset.mem_univ k)
    have hk_le : Real.exp (x₀ k + t * w k) ≤ ‖zt‖ := by
      rw [← hzt_norm k]; nlinarith [norm_nonneg (zt k), norm_nonneg zt]
    exact (Real.le_log_iff_exp_le hM_pos).mpr (hk_le.trans hzt_le_M)
  intro k; by_contra hwk; push Not at hwk
  have hle := hray_bdd ((|Real.log M - x₀ k| + 1) / w k) (by positivity) k
  rw [div_mul_cancel₀ _ hwk.ne'] at hle; linarith [le_abs_self (Real.log M - x₀ k)]

/-- Every defining matrix $B$ of a bounded monomial polyhedron has nonzero determinant. -/
theorem det_ne_zero_of_isMonomialPolyhedronMatrix {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ}
    (hB : IsMonomialPolyhedronMatrix B) : B.det ≠ 0 := fun hdet0 ↦ by
  let BR : Matrix (Fin n) (Fin n) ℝ := B.map (Int.cast : ℤ → ℝ)
  have hBR_det : BR.det = 0 := by
    rw [show BR = (Int.castRingHom ℝ).mapMatrix B by ext j k; simp [BR], ← RingHom.map_det,
      hdet0, map_zero]
  obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hBR_det
  have hv_le := recession_nonpos_of_isMonomialPolyhedronMatrix hB (w := v) fun j ↦ by
    simpa [BR, Matrix.mulVec, dotProduct] using (congr_fun hv0 j).le
  have hnv_le := recession_nonpos_of_isMonomialPolyhedronMatrix hB (w := -v) fun j ↦ by
    have hj : ∑ k : Fin n, (B j k : ℝ) * v k = 0 := by
      simpa [BR, Matrix.mulVec, dotProduct] using congr_fun hv0 j
    simp_rw [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, hj, neg_zero, le_refl]
  exact hv_ne (funext fun k ↦ le_antisymm (hv_le k) (neg_nonpos.mp (hnv_le k)))

/-- Every defining matrix $B$ of a bounded monomial polyhedron is invertible over $\mathbb{Q}$. -/
theorem isUnit_map_rat_of_isMonomialPolyhedronMatrix {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ}
    (hB : IsMonomialPolyhedronMatrix B) : IsUnit (B.map (Int.cast : ℤ → ℚ)) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
    show B.map (Int.cast : ℤ → ℚ) = (Int.castRingHom ℚ).mapMatrix B by ext j k; simp,
    ← RingHom.map_det]
  exact Int.cast_ne_zero.mpr (det_ne_zero_of_isMonomialPolyhedronMatrix hB)

/-- Every entry of $B^{-1} \in \mathbb{Q}^{n \times n}$ is nonnegative for a bounded monomial
polyhedron $\mathcal{U}_B$. -/
theorem inv_nonneg_of_isMonomialPolyhedronMatrix {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ}
    (hB : IsMonomialPolyhedronMatrix B) (j k : Fin n) : 0 ≤ (B.map (Int.cast : ℤ → ℚ))⁻¹ j k := by
  let BQ : Matrix (Fin n) (Fin n) ℚ := B.map (Int.cast : ℤ → ℚ)
  have hBQ_unit : IsUnit BQ.det :=
    (Matrix.isUnit_iff_isUnit_det BQ).mp (isUnit_map_rat_of_isMonomialPolyhedronMatrix hB)
  let w : Fin n → ℝ := fun m ↦ -((BQ⁻¹ m k : ℚ) : ℝ)
  have hj := recession_nonpos_of_isMonomialPolyhedronMatrix hB (w := w) (fun r ↦ by
    have hc := congrArg (Rat.cast : ℚ → ℝ)
      (congr_fun (congr_fun (Matrix.mul_nonsing_inv BQ hBQ_unit) r) k)
    simp only [Matrix.mul_apply, BQ, Matrix.map_apply, Rat.cast_sum, Rat.cast_mul,
      Rat.cast_intCast, Matrix.one_apply] at hc
    rw [show (∑ m : Fin n, (B r m : ℝ) * w m) =
        -(∑ m : Fin n, (B r m : ℝ) * ((BQ⁻¹ m k : ℚ) : ℝ)) by
      dsimp only [w]; simp_rw [mul_neg, Finset.sum_neg_distrib], hc]; split_ifs <;> norm_num) j
  exact Rat.cast_nonneg.mp (show (0 : ℝ) ≤ ((BQ⁻¹ j k : ℚ) : ℝ) by dsimp only [w] at hj; linarith)

/-- Combined invertibility and inverse-nonnegativity for bounded monomial polyhedra. -/
theorem isUnit_and_inv_nonneg_of_isMonomialPolyhedronMatrix {n : ℕ}
    {B : Matrix (Fin n) (Fin n) ℤ} (hB : IsMonomialPolyhedronMatrix B) :
    IsUnit (B.map (Int.cast : ℤ → ℚ)) ∧ ∀ j k : Fin n, 0 ≤ (B.map (Int.cast : ℤ → ℚ))⁻¹ j k :=
  ⟨isUnit_map_rat_of_isMonomialPolyhedronMatrix hB, inv_nonneg_of_isMonomialPolyhedronMatrix hB⟩

/-- When $B$ defines a bounded monomial polyhedron and $\det B > 0$, $\mathrm{adj}\, B \ge 0$. -/
theorem adjugate_nonneg_of_isMonomialPolyhedronMatrix {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ}
    (hB : IsMonomialPolyhedronMatrix B) (hdet : 0 < B.det) (j k : Fin n) :
    0 ≤ Matrix.adjugate B j k := by
  let BQ : Matrix (Fin n) (Fin n) ℚ := B.map (Int.cast : ℤ → ℚ)
  have hBQ_unit : IsUnit BQ.det :=
    (Matrix.isUnit_iff_isUnit_det BQ).mp (isUnit_map_rat_of_isMonomialPolyhedronMatrix hB)
  have hadj_Q : Matrix.adjugate BQ = BQ.det • BQ⁻¹ := by
    rw [← Matrix.one_mul (Matrix.adjugate BQ), ← Matrix.nonsing_inv_mul BQ hBQ_unit,
      Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one]
  have hmap : BQ = (Int.castRingHom ℚ).mapMatrix B := by ext r c; simp [BQ]
  have hmap_adj : ((Matrix.adjugate B j k : ℤ) : ℚ) = Matrix.adjugate BQ j k := by
    have h := congr_fun (congr_fun (RingHom.map_adjugate (Int.castRingHom ℚ) B) j) k
    rwa [← hmap] at h
  have hdet_Q : BQ.det = (B.det : ℚ) := by rw [hmap, ← RingHom.map_det]; rfl
  have hnn_Q : (0 : ℚ) ≤ ((Matrix.adjugate B j k : ℤ) : ℚ) := by
    rw [hmap_adj, hadj_Q, Matrix.smul_apply, hdet_Q, smul_eq_mul]
    exact mul_nonneg (by exact_mod_cast hdet.le) (inv_nonneg_of_isMonomialPolyhedronMatrix hB j k)
  exact_mod_cast hnn_Q

/-- The $2 \times 2$ row-swap permutation matrix $\begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$. -/
def swapTwoMatrix : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun j k ↦ if j = k then 0 else 1
theorem swapTwoMatrix_def : swapTwoMatrix = Matrix.of fun j k ↦ if j = k then 0 else 1 := by rfl

/-- Counterexample when $\det B < 0$: `swapTwoMatrix` defines $\mathbb{D}^2$ with unit row gcds,
yet $\det B = -1$ and $(\mathrm{adj}\, B)_{0,1} = -1 < 0$. -/
theorem isMonomialPolyhedronMatrix_and_adjugate_neg_swapTwoMatrix :
    IsMonomialPolyhedronMatrix swapTwoMatrix ∧ (∀ j : Fin 2, rowGcd swapTwoMatrix j = 1) ∧
      swapTwoMatrix.det = -1 ∧ Matrix.adjugate swapTwoMatrix 0 1 < 0 := by
  have hsub : swapTwoMatrix = (1 : Matrix (Fin 2) (Fin 2) ℤ).submatrix (Equiv.swap 0 1) id := by
    ext j k; fin_cases j <;> fin_cases k <;> decide
  refine ⟨?_, fun j ↦ ?_, by rw [Matrix.det_fin_two, swapTwoMatrix_def]; decide,
    by rw [Matrix.adjugate_apply, swapTwoMatrix_def]; decide⟩
  · rw [isMonomialPolyhedronMatrix_iff, hsub, monomialPolyhedron_submatrix_row,
      ← isMonomialPolyhedronMatrix_iff]
    exact isMonomialPolyhedronMatrix_one 2
  · rw [rowGcd_def, swapTwoMatrix_def]; fin_cases j <;> decide

/-- Entrywise nonnegative-integer adjugate matrix $A = |\mathrm{adj}\, B|$. -/
def monomialAdjugateNat {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℕ :=
  (Matrix.adjugate B).map Int.natAbs
theorem monomialAdjugateNat_def {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) :
    monomialAdjugateNat B = (Matrix.adjugate B).map Int.natAbs := by rfl
@[simp, grind =]
theorem monomialAdjugateNat_apply {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) (j k : Fin n) :
    monomialAdjugateNat B j k = (Matrix.adjugate B j k).natAbs := by rfl

/-- Constructive decidability of the coordinate-puncture condition for `monomialCoverFactor`. -/
scoped instance instDecidableForallNegAdjugateEqZero {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ)
    (m : Fin n) : Decidable (∀ i k : Fin n, B i k < 0 → Matrix.adjugate B k m = 0) :=
  have : DecidablePred fun i : Fin n ↦ ∀ k : Fin n, B i k < 0 → Matrix.adjugate B k m = 0 :=
    fun _ ↦ Fintype.decidableForallFintype
  Fintype.decidableForallFintype

/-- The $m$-th factor $U_m$ of $\Omega$: $\mathbb{D}$ if $(\mathrm{adj}\, B)_{k,m} = 0$ whenever
$B_{i,k} < 0$, and $\mathbb{D} \setminus \{0\}$ otherwise. -/
noncomputable def monomialCoverFactor {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) (m : Fin n) : Set ℂ :=
  if ∀ i k : Fin n, B i k < 0 → Matrix.adjugate B k m = 0 then Metric.ball (0 : ℂ) 1
  else Metric.ball (0 : ℂ) 1 \ {0}
theorem monomialCoverFactor_def {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) (m : Fin n) :
    monomialCoverFactor B m =
      if ∀ i k : Fin n, B i k < 0 → Matrix.adjugate B k m = 0 then Metric.ball (0 : ℂ) 1
      else Metric.ball (0 : ℂ) 1 \ {0} := by rfl

/-- Each factor `monomialCoverFactor B m` is either $\mathbb{D}$ or $\mathbb{D} \setminus \{0\}$. -/
theorem monomialCoverFactor_eq_ball_or_punctured {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ)
    (m : Fin n) :
    monomialCoverFactor B m = Metric.ball (0 : ℂ) 1 ∨
      monomialCoverFactor B m = Metric.ball (0 : ℂ) 1 \ {0} := by
  rw [monomialCoverFactor_def]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]

/-- Product covering domain $\Omega = \prod_m U_m \subseteq \mathbb{C}^n$. -/
noncomputable def monomialCoverDomain {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) :
    Set (EuclideanSpace ℂ (Fin n)) := {z | ∀ m : Fin n, z m ∈ monomialCoverFactor B m}
theorem monomialCoverDomain_def {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) :
    monomialCoverDomain B = {z | ∀ m : Fin n, z m ∈ monomialCoverFactor B m} := by rfl
@[simp, grind =]
theorem mem_monomialCoverDomain_iff {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ}
    {z : EuclideanSpace ℂ (Fin n)} :
    z ∈ monomialCoverDomain B ↔ ∀ m : Fin n, z m ∈ monomialCoverFactor B m := by rfl

/-- The product covering domain `monomialCoverDomain B` is open. -/
theorem isOpen_monomialCoverDomain {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) :
    IsOpen (monomialCoverDomain B) := by
  rw [show monomialCoverDomain B =
    ⋂ m : Fin n, (fun z : EuclideanSpace ℂ (Fin n) ↦ z m) ⁻¹' monomialCoverFactor B m by
      ext z; simp]
  refine isOpen_iInter_of_finite fun m ↦ IsOpen.preimage (PiLp.continuous_apply 2 _ m) ?_
  rcases monomialCoverFactor_eq_ball_or_punctured B m with hm | hm <;> rw [hm]
  · exact Metric.isOpen_ball
  · exact Metric.isOpen_ball.sdiff isClosed_singleton

private lemma exists_unique_adjugate_pos_of_no_neg {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ}
    (hdet : 0 < B.det) (hadj : ∀ j k : Fin n, 0 ≤ Matrix.adjugate B j k) {m : Fin n}
    (hm : ∀ i k : Fin n, B i k < 0 → Matrix.adjugate B k m = 0) :
    ∃ κ : Fin n, 0 < Matrix.adjugate B κ m ∧
      (∀ k : Fin n, k ≠ κ → Matrix.adjugate B k m = 0) ∧
      (∀ r : Fin n, r ≠ m → B r κ = 0) ∧ B m κ * Matrix.adjugate B κ m = B.det := by
  let A := Matrix.adjugate B
  have hBA : ∀ r c : Fin n, ∑ k : Fin n, B r k * A k c = if r = c then B.det else 0 := fun r c ↦ by
    simpa [A, Matrix.mul_apply, Matrix.one_apply] using
      congr_fun (congr_fun (Matrix.mul_adjugate B) r) c
  have hAB : ∀ r c : Fin n, ∑ k : Fin n, A r k * B k c = if r = c then B.det else 0 := fun r c ↦ by
    simpa [A, Matrix.mul_apply, Matrix.one_apply] using
      congr_fun (congr_fun (Matrix.adjugate_mul B) r) c
  have hcol_supp : ∀ k : Fin n, 0 < A k m → (∀ r : Fin n, r ≠ m → B r k = 0) ∧ 0 < B m k := by
    intro k hk_pos
    have hB_nn : ∀ r : Fin n, 0 ≤ B r k := fun r ↦ by
      by_contra hneg; push Not at hneg; exact hk_pos.ne' (hm r k hneg)
    have hr0 : ∀ r : Fin n, r ≠ m → B r k = 0 := fun r hrm ↦ by
      have hterm_nn : ∀ c ∈ (Finset.univ : Finset (Fin n)), 0 ≤ B r c * A c m := fun c _ ↦ by
        rcases eq_or_lt_of_le (hadj c m) with hc0 | hc_pos
        · rw [show A c m = 0 from hc0.symm, mul_zero]
        · exact mul_nonneg (by by_contra hn; push Not at hn; exact hc_pos.ne' (hm r c hn)) hc_pos.le
      rcases mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp
        (by simp [hBA r m, hrm]) k (Finset.mem_univ k)) with hBk0 | hAkm0
      · exact hBk0
      · exact (hk_pos.ne' hAkm0).elim
    refine ⟨hr0, ?_⟩
    rcases eq_or_lt_of_le (hB_nn m) with h0 | hpos
    · exact absurd (Matrix.det_eq_zero_of_column_eq_zero k fun r ↦
        if hrm : r = m then hrm ▸ h0.symm else hr0 r hrm) hdet.ne'
    · exact hpos
  obtain ⟨κ, hκ_pos⟩ : ∃ κ : Fin n, 0 < A κ m := by
    by_contra hall; push Not at hall
    have hall0 : ∀ k : Fin n, A k m = 0 := fun k ↦ le_antisymm (hall k) (hadj k m)
    have hmm := hBA m m; simp only [hall0, mul_zero, Finset.sum_const_zero, ↓reduceIte] at hmm
    exact hdet.ne hmm
  have huniq : ∀ k : Fin n, k ≠ κ → A k m = 0 := fun k hkκ ↦ by
    rcases eq_or_lt_of_le (hadj k m) with hk0 | hk_pos
    · exact hk0.symm
    · obtain ⟨hk_supp, hBmk_pos⟩ := hcol_supp k hk_pos
      have hAB0 : ∑ r : Fin n, A κ r * B r k = 0 := by simp [hAB κ k, hkκ.symm]
      rw [Finset.sum_eq_single m (fun r _ hrm ↦ by rw [hk_supp r hrm, mul_zero])
        (fun hm' ↦ (hm' (Finset.mem_univ m)).elim)] at hAB0
      exact ((mul_pos hκ_pos hBmk_pos).ne' hAB0).elim
  refine ⟨κ, hκ_pos, huniq, (hcol_supp κ hκ_pos).1, ?_⟩
  have hmm := hBA m m; simp only [↓reduceIte] at hmm
  rw [← hmm, Finset.sum_eq_single κ (fun k _ hkκ ↦ by rw [huniq k hkκ, mul_zero])
    (fun hκ ↦ (hκ (Finset.mem_univ κ)).elim)]

/-- Exact preimage identity under `0 < B.det` and nonnegative adjugate:
$\phi_{\mathrm{adj}\, B}^{-1}(\mathcal{U}_B) = \Omega$. -/
theorem preimage_monomialMap_monomialPolyhedron_of_adjugate_nonneg {n : ℕ}
    {B : Matrix (Fin n) (Fin n) ℤ} (hdet : 0 < B.det)
    (hadj : ∀ j k : Fin n, 0 ≤ Matrix.adjugate B j k) :
    monomialMap (monomialAdjugateNat B) ⁻¹' monomialPolyhedron B = monomialCoverDomain B := by
  let A := Matrix.adjugate B; let Anat := monomialAdjugateNat B
  have hAnat_cast : ∀ k m : Fin n, (Anat k m : ℤ) = A k m :=
    fun k m ↦ Int.natAbs_of_nonneg (hadj k m)
  let P : Fin n → Prop := fun m ↦ ∀ i k : Fin n, B i k < 0 → A k m = 0
  have hcover_iff : ∀ z : EuclideanSpace ℂ (Fin n), z ∈ monomialCoverDomain B ↔
      (∀ m : Fin n, ¬ P m → z m ≠ 0) ∧ ∀ m : Fin n, ‖z m‖ < 1 := fun z ↦ by
    rw [mem_monomialCoverDomain_iff]
    refine ⟨fun hz ↦ ⟨fun m hm ↦ ?_, fun m ↦ ?_⟩, fun ⟨hnz, hlt⟩ m ↦ ?_⟩
    · have hzm := hz m; rw [monomialCoverFactor_def] at hzm
      simp only [show ¬(∀ i k : Fin n, B i k < 0 → Matrix.adjugate B k m = 0) from hm,
        ↓reduceIte] at hzm; exact hzm.2
    · have hzm := hz m; rw [monomialCoverFactor_def] at hzm
      split_ifs at hzm <;> [exact mem_ball_zero_iff.mp hzm; exact mem_ball_zero_iff.mp hzm.1]
    · rw [monomialCoverFactor_def]; split_ifs with hp
      · exact mem_ball_zero_iff.mpr (hlt m)
      · exact ⟨mem_ball_zero_iff.mpr (hlt m), hnz m hp⟩
  ext z; rw [mem_preimage, mem_monomialPolyhedron_iff, hcover_iff]
  have hnz_iff : (∀ i k : Fin n, B i k < 0 → monomialMap Anat z k ≠ 0) ↔
      ∀ m : Fin n, ¬ P m → z m ≠ 0 :=
    ⟨fun hlhs m hm ↦ by
      dsimp only [P] at hm; push Not at hm; obtain ⟨i, k, hBik, hAkm⟩ := hm
      have hzm_pow := Finset.prod_ne_zero_iff.mp
        (by simpa only [monomialMap_apply] using hlhs i k hBik) m (Finset.mem_univ m)
      exact fun hzm0 ↦ hzm_pow (by
        rw [hzm0, zero_pow (fun h0 ↦ hAkm (by rw [← hAnat_cast k m, h0, Nat.cast_zero]))]),
     fun hrhs i k hBik ↦ by
      rw [monomialMap_apply]; refine Finset.prod_ne_zero_iff.mpr fun m _ ↦ ?_
      by_cases h0 : Anat k m = 0
      · rw [h0, pow_zero]; exact one_ne_zero
      · exact pow_ne_zero _ (hrhs m fun hp ↦ h0 (by
          have := hp i k hBik; have := hAnat_cast k m; omega))⟩
  have hnorm_iff : (∀ ℓ : Fin n, ¬ P ℓ → z ℓ ≠ 0) →
      ∀ i : Fin n, ((∏ k : Fin n, ‖monomialMap Anat z k‖ ^ (B i k)) < 1 ↔ ‖z i‖ < 1) := by
    intro hnz i
    have hprod_eq : (∏ k : Fin n, ‖monomialMap Anat z k‖ ^ (B i k)) = ‖z i‖ ^ B.det := by
      rw [show (∏ k : Fin n, ‖monomialMap Anat z k‖ ^ (B i k)) =
          ∏ ℓ : Fin n, ∏ k : Fin n, (‖z ℓ‖ ^ Anat k ℓ) ^ (B i k) by
        rw [← Finset.prod_comm]; refine Finset.prod_congr rfl fun k _ ↦ ?_
        rw [monomialMap_apply, Complex.norm_prod, Finset.prod_zpow]
        congr 1; exact Finset.prod_congr rfl fun ℓ _ ↦ norm_pow _ _]
      have hfactor : ∀ ℓ : Fin n, (∏ k : Fin n, (‖z ℓ‖ ^ Anat k ℓ) ^ (B i k)) =
            if ℓ = i then ‖z i‖ ^ B.det else 1 := fun ℓ ↦ by
        by_cases hzℓ : z ℓ = 0
        · obtain ⟨κ, hκ_pos, hκ_uniq, hB_supp, hdet_eq⟩ := exists_unique_adjugate_pos_of_no_neg
            hdet hadj (show P ℓ by by_contra hnot; exact hnz ℓ hnot hzℓ)
          have hAnat_κ : Anat κ ℓ ≠ 0 := by
            have hc : (Anat κ ℓ : ℤ) = Matrix.adjugate B κ ℓ := hAnat_cast κ ℓ; omega
          rw [Finset.prod_eq_single κ]
          · rw [hzℓ, norm_zero, zero_pow hAnat_κ]
            by_cases hℓi : ℓ = i
            · subst hℓi; have hB_pos : 0 < B ℓ κ := by nlinarith
              lift B ℓ κ to ℕ using hB_pos.le with bκ hbκ; have hbκ_ne : bκ ≠ 0 := by omega
              lift B.det to ℕ using hdet.le with dB hdB; have hdB_ne : dB ≠ 0 := by omega
              simp only [↓reduceIte, hzℓ, norm_zero, zpow_natCast, zero_pow hbκ_ne, zero_pow hdB_ne]
            · simp only [hℓi, ↓reduceIte, hB_supp i (Ne.symm hℓi), zpow_zero]
          · intro k _ hkκ
            have hA0 : Anat k ℓ = 0 := by
              have hc : (Anat k ℓ : ℤ) = Matrix.adjugate B k ℓ := hAnat_cast k ℓ
              have hu := hκ_uniq k hkκ; omega
            rw [hA0, pow_zero, one_zpow]
          · exact fun hκ ↦ (hκ (Finset.mem_univ κ)).elim
        · have hnorm_ne : ‖z ℓ‖ ≠ 0 := norm_ne_zero_iff.mpr hzℓ
          simp_rw [show ∀ k : Fin n, (‖z ℓ‖ ^ Anat k ℓ) ^ (B i k) = ‖z ℓ‖ ^ (B i k * A k ℓ) from
            fun k ↦ by rw [← zpow_natCast ‖z ℓ‖ (Anat k ℓ), hAnat_cast k ℓ, ← zpow_mul, mul_comm]]
          have hprod_zpow : ∀ s : Finset (Fin n),
              (∏ k ∈ s, ‖z ℓ‖ ^ (B i k * A k ℓ)) = ‖z ℓ‖ ^ (∑ k ∈ s, B i k * A k ℓ) := fun s ↦ by
            induction s using Finset.cons_induction with
            | empty => simp
            | cons k s _ ih => rw [Finset.prod_cons, Finset.sum_cons, ih, zpow_add₀ hnorm_ne]
          rw [hprod_zpow Finset.univ, show (∑ k : Fin n, B i k * A k ℓ) =
            if i = ℓ then B.det else 0 by
              simpa [A, Matrix.mul_apply, Matrix.one_apply] using
                congr_fun (congr_fun (Matrix.mul_adjugate B) i) ℓ]
          by_cases hℓi : ℓ = i
          · subst hℓi; simp
          · simp [Ne.symm hℓi, hℓi]
      simp_rw [hfactor]; simp
    rw [hprod_eq, show B.det = (B.det.natAbs : ℤ) from (Int.natAbs_of_nonneg hdet.le).symm,
      zpow_natCast]
    exact ⟨fun h ↦ lt_of_pow_lt_pow_left₀ _ zero_le_one (by simpa using h),
      fun h ↦ pow_lt_one₀ (norm_nonneg _) h (Int.natAbs_pos.mpr hdet.ne').ne'⟩
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨hnz_iff.mp h1, fun i ↦ (hnorm_iff (hnz_iff.mp h1) i).mp (h2 i)⟩,
    fun ⟨h1, h2⟩ ↦ ⟨hnz_iff.mpr h1, fun i ↦ (hnorm_iff h1 i).mpr (h2 i)⟩⟩

/-- Exact preimage theorem: $\phi_{\mathrm{adj}\, B}^{-1}(\mathcal{U}_B) = \Omega$. -/
theorem preimage_monomialMap_monomialPolyhedron {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ}
    (hB : IsMonomialPolyhedronMatrix B) (hdet : 0 < B.det) :
    monomialMap (monomialAdjugateNat B) ⁻¹' monomialPolyhedron B = monomialCoverDomain B :=
  preimage_monomialMap_monomialPolyhedron_of_adjugate_nonneg hdet
    (adjugate_nonneg_of_isMonomialPolyhedronMatrix hB hdet)
/-- Casting `monomialAdjugateNat B` to $\mathbb{Z}$ recovers `Matrix.adjugate B`. -/
theorem map_natCast_monomialAdjugateNat {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ}
    (hB : IsMonomialPolyhedronMatrix B) (hdet : 0 < B.det) :
    (monomialAdjugateNat B).map (Nat.cast : ℕ → ℤ) = Matrix.adjugate B := by
  ext j k; simp [Int.natAbs_of_nonneg (adjugate_nonneg_of_isMonomialPolyhedronMatrix hB hdet j k)]
/-- Determinant identity $\det(\mathrm{adj}\, B) = (\det B)^{n - 1}$. -/
theorem det_monomialAdjugateNat {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ}
    (hB : IsMonomialPolyhedronMatrix B) (hdet : 0 < B.det) :
    ((monomialAdjugateNat B).map (Nat.cast : ℕ → ℤ)).det = B.det ^ (n - 1) := by
  rw [map_natCast_monomialAdjugateNat hB hdet, Matrix.det_adjugate, Fintype.card_fin]
/-- $\phi_{\mathrm{adj}\, B}$ maps $\Omega$ into $\mathcal{U}_B$. -/
theorem mapsTo_monomialMap_monomialCoverDomain {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ}
    (hB : IsMonomialPolyhedronMatrix B) (hdet : 0 < B.det) :
    MapsTo (monomialMap (monomialAdjugateNat B)) (monomialCoverDomain B)
      (monomialPolyhedron B) := by
  rw [mapsTo_iff_subset_preimage, preimage_monomialMap_monomialPolyhedron hB hdet]

/-- The restricted monomial map $\phi_{\mathrm{adj}\, B} : \Omega \to \mathcal{U}_B$ is proper. -/
theorem isProperMap_monomialMap_monomialCoverDomain {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ}
    (hB : IsMonomialPolyhedronMatrix B) (hdet : 0 < B.det) :
    IsProperMap (mapsTo_monomialMap_monomialCoverDomain hB hdet).restrict := by
  let f := (mapsTo_monomialMap_monomialCoverDomain hB hdet).restrict
  refine isProperMap_iff_isCompact_preimage.mpr
    ⟨((differentiable_monomialMap _).continuous.continuousOn).mapsToRestrict _, fun K hK ↦ ?_⟩
  let S := monomialMap (monomialAdjugateNat B) ⁻¹' (Subtype.val '' K)
  have hS_sub : S ⊆ monomialCoverDomain B := by
    rw [← preimage_monomialMap_monomialPolyhedron hB hdet]
    exact preimage_mono (image_subset_iff.mpr fun y _ ↦ y.2)
  have hdom_bdd : Bornology.IsBounded (monomialCoverDomain B) :=
    (isMonomialPolyhedronMatrix_iff.mp (isMonomialPolyhedronMatrix_one n)).2.2.subset fun z hz ↦ by
      rw [monomialPolyhedron_one]; intro m; have hzm := mem_monomialCoverDomain_iff.mp hz m
      rcases monomialCoverFactor_eq_ball_or_punctured B m with hm | hm <;> rw [hm] at hzm
      · exact mem_ball_zero_iff.mp hzm
      · exact mem_ball_zero_iff.mp hzm.1
  have hS_cl : IsClosed S :=
    (hK.image continuous_subtype_val).isClosed.preimage (differentiable_monomialMap _).continuous
  have _ : CompactSpace S := isCompact_iff_compactSpace.mp
    (Metric.isCompact_of_isClosed_isBounded hS_cl (hdom_bdd.subset hS_sub))
  let ι : S → monomialCoverDomain B := fun x ↦ ⟨x.1, hS_sub x.2⟩
  have hrange : Set.range ι = f ⁻¹' K := by
    ext x; simp only [mem_range, Subtype.ext_iff, ι, mem_preimage]
    refine ⟨?_, fun hxK ↦ ⟨⟨x.1, ⟨f x, hxK, rfl⟩⟩, rfl⟩⟩
    rintro ⟨⟨_, ⟨y, hyK, hy_eq⟩⟩, rfl⟩; exact (show f x = y from Subtype.ext hy_eq.symm) ▸ hyK
  rw [← hrange]; exact isCompact_range (Continuous.subtype_mk continuous_subtype_val _)

/-- $\phi_{\mathrm{adj}\, B}$ maps $\Omega \cap (\mathbb{C}^*)^n$ into
$\mathcal{U}_B \cap (\mathbb{C}^*)^n$. -/
theorem mapsTo_monomialMap_monomialCoverDomain_inter_complexTorus {n : ℕ}
    {B : Matrix (Fin n) (Fin n) ℤ} (hB : IsMonomialPolyhedronMatrix B) (hdet : 0 < B.det) :
    MapsTo (monomialMap (monomialAdjugateNat B))
      (monomialCoverDomain B ∩ complexTorus n) (monomialPolyhedron B ∩ complexTorus n) :=
  fun _ hz ↦ ⟨mapsTo_monomialMap_monomialCoverDomain hB hdet hz.1,
    mapsTo_monomialMap_complexTorus _ hz.2⟩

/-- Surjectivity of $\phi_{\mathrm{adj}\, B}$ from $\Omega \cap (\mathbb{C}^*)^n$ onto
$\mathcal{U}_B \cap (\mathbb{C}^*)^n$. -/
theorem surjOn_monomialMap_monomialCoverDomain_inter_complexTorus {n : ℕ}
    {B : Matrix (Fin n) (Fin n) ℤ} (hB : IsMonomialPolyhedronMatrix B) (hdet : 0 < B.det) :
    SurjOn (monomialMap (monomialAdjugateNat B))
      (monomialCoverDomain B ∩ complexTorus n) (monomialPolyhedron B ∩ complexTorus n) := by
  rintro w ⟨hw_poly, hw_torus⟩
  obtain ⟨z, hz_torus, rfl⟩ := surjOn_monomialMap_complexTorus
    (by rw [det_monomialAdjugateNat hB hdet]; exact (pow_pos hdet (n - 1)).ne') hw_torus
  exact ⟨z, ⟨(preimage_monomialMap_monomialPolyhedron hB hdet).subset hw_poly, hz_torus⟩, rfl⟩

/-- Surjectivity of $\phi_{\mathrm{adj}\, B}$ from $\Omega$ onto $\mathcal{U}_B$. -/
theorem surjOn_monomialMap_monomialCoverDomain {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ}
    (hB : IsMonomialPolyhedronMatrix B) (hdet : 0 < B.det) :
    SurjOn (monomialMap (monomialAdjugateNat B)) (monomialCoverDomain B)
      (monomialPolyhedron B) := by
  refine (mapsTo_monomialMap_monomialCoverDomain hB hdet).restrict_surjective_iff.mp fun y ↦ ?_
  change y ∈ Set.range (mapsTo_monomialMap_monomialCoverDomain hB hdet).restrict
  rw [← (isProperMap_monomialMap_monomialCoverDomain hB hdet).isClosedMap.isClosed_range.closure_eq,
    _root_.mem_closure_iff]
  intro W hW_open hyW; obtain ⟨O, hO_open, rfl⟩ := isOpen_induced_iff.mp hW_open
  obtain ⟨w, hw_O_poly, hw_torus⟩ := (dense_complexTorus n).inter_open_nonempty
    (O ∩ monomialPolyhedron B) (hO_open.inter (isOpen_monomialPolyhedron B)) ⟨y.1, hyW, y.2⟩
  obtain ⟨z, ⟨hz_dom, _⟩, hzw⟩ :=
    surjOn_monomialMap_monomialCoverDomain_inter_complexTorus hB hdet ⟨hw_O_poly.2, hw_torus⟩
  exact ⟨⟨w, hw_O_poly.2⟩, hw_O_poly.1, ⟨z, hz_dom⟩, Subtype.ext hzw⟩

/-- The deck group `monomialDeckSubgroup (monomialAdjugateNat B)` preserves $\Omega$. -/
theorem mapsTo_smul_monomialCoverDomain {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ}
    (γ : monomialDeckSubgroup (monomialAdjugateNat B)) :
    MapsTo (γ • ·) (monomialCoverDomain B) (monomialCoverDomain B) := fun z hz ↦
  mem_monomialCoverDomain_iff.mpr fun m ↦ by
    dsimp only; have hzm := mem_monomialCoverDomain_iff.mp hz m
    have hsmul_m : (γ • z) m = (γ.1 m : ℂ) * z m := by
      rw [monomialDeckSubgroup_smul_def, hadamardProd_apply, circleToEuclidean_apply]
    have hnorm : ‖(γ • z) m‖ = ‖z m‖ := by rw [hsmul_m, norm_mul, Circle.norm_coe, one_mul]
    rcases monomialCoverFactor_eq_ball_or_punctured B m with hm | hm <;> rw [hm] at hzm ⊢
    · rw [mem_ball_zero_iff] at hzm ⊢; rwa [hnorm]
    · exact ⟨by rw [mem_ball_zero_iff, hnorm]; exact mem_ball_zero_iff.mp hzm.1, by
        rw [mem_singleton_iff, hsmul_m]; exact mul_ne_zero (Circle.coe_ne_zero (γ.1 m)) hzm.2⟩

/-- Induced coordinatewise action of $\Gamma$ on $\Omega \cap (\mathbb{C}^*)^n$. -/
noncomputable instance instMulActionMonomialDeckSubgroupCoverTorus {n : ℕ}
    (B : Matrix (Fin n) (Fin n) ℤ) :
    MulAction (monomialDeckSubgroup (monomialAdjugateNat B))
      ↥(monomialCoverDomain B ∩ complexTorus n) where
  smul γ z := ⟨γ • z.1, mapsTo_smul_monomialCoverDomain γ z.2.1, mapsTo_smul_complexTorus γ z.2.2⟩
  one_smul z := Subtype.ext (by
    change (1 : monomialDeckSubgroup (monomialAdjugateNat B)) • z.1 = z.1
    rw [monomialDeckSubgroup_smul_def]; simp)
  mul_smul α β z := Subtype.ext (by
    change (α * β) • z.1 = α • (β • z.1)
    simp only [monomialDeckSubgroup_smul_def, Subgroup.coe_mul, circleToEuclidean_mul,
      hadamardProd_assoc])
@[simp, grind =]
theorem coe_smul_monomialCoverDomain_inter_complexTorus {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ}
    (γ : monomialDeckSubgroup (monomialAdjugateNat B))
    (z : ↥(monomialCoverDomain B ∩ complexTorus n)) :
    ((γ • z : ↥(monomialCoverDomain B ∩ complexTorus n)) : EuclideanSpace ℂ (Fin n)) =
      γ • (z : EuclideanSpace ℂ (Fin n)) := rfl

/-- The punctured product $\Omega \cap (\mathbb{C}^*)^n$ is connected. -/
theorem isConnected_monomialCoverDomain_inter_complexTorus {n : ℕ}
    (B : Matrix (Fin n) (Fin n) ℤ) : IsConnected (monomialCoverDomain B ∩ complexTorus n) := by
  have heq : monomialCoverDomain B ∩ complexTorus n =
      {z : EuclideanSpace ℂ (Fin n) | ∀ m : Fin n, z m ∈ Metric.ball (0 : ℂ) 1 \ {0}} := by
    ext z; rw [mem_inter_iff, mem_monomialCoverDomain_iff, mem_complexTorus_iff, mem_ofPred_eq]
    refine ⟨fun ⟨h1, h2⟩ m ↦ ?_, fun h ↦ ⟨fun m ↦ ?_, fun m ↦ (h m).2⟩⟩
    · have hm1 := h1 m
      rcases monomialCoverFactor_eq_ball_or_punctured B m with hm | hm <;> rw [hm] at hm1
      · exact ⟨hm1, h2 m⟩
      · exact hm1
    · rcases monomialCoverFactor_eq_ball_or_punctured B m with hm | hm <;> rw [hm]
      · exact (h m).1
      · exact h m
  let ψ : ℝ × ℝ → ℂ := fun q ↦ (Real.exp q.1 : ℂ) * Complex.exp (q.2 * Complex.I)
  rw [heq]; refine isConnected_piLp_set fun _ ↦ ?_
  rw [show Metric.ball (0 : ℂ) 1 \ {0} = ψ '' (Iio (0 : ℝ) ×ˢ (univ : Set ℝ)) by
    ext w; simp only [mem_image, mem_prod, mem_Iio, mem_univ, and_true, Prod.exists,
      Set.mem_sdiff, mem_ball_zero_iff, mem_singleton_iff, ψ]
    refine ⟨fun ⟨hw1, hw0⟩ ↦ ?_, fun ⟨r, _, hr, h⟩ ↦ h ▸ ?_⟩
    · have hnw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      exact ⟨Real.log ‖w‖, Complex.arg w, Real.log_neg hnw_pos hw1, by
        rw [Real.exp_log hnw_pos]; exact Complex.norm_mul_exp_arg_mul_I w⟩
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos r).le,
        Complex.norm_exp_ofReal_mul_I, mul_one]
      exact ⟨Real.exp_lt_one_iff.mpr hr,
        mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero r)) (Complex.exp_ne_zero _)⟩]
  exact (isConnected_Iio.prod isConnected_univ).image ψ (by fun_prop : Continuous ψ).continuousOn

/-- Regular quotient covering $\phi_{\mathrm{adj}\, B}|_{\Omega \cap (\mathbb{C}^*)^n}$. -/
theorem isQuotientCoveringMap_monomialMap_monomialCoverDomain {n : ℕ}
    {B : Matrix (Fin n) (Fin n) ℤ} (hB : IsMonomialPolyhedronMatrix B) (hdet : 0 < B.det) :
    IsQuotientCoveringMap
      (mapsTo_monomialMap_monomialCoverDomain_inter_complexTorus hB hdet).restrict
      (monomialDeckSubgroup (monomialAdjugateNat B)) :=
  isQuotientCoveringMap_monomialMap_on
    (by rw [det_monomialAdjugateNat hB hdet]; exact (pow_pos hdet (n - 1)).ne')
    ((isOpen_monomialCoverDomain B).inter (isOpen_complexTorus n)) inter_subset_right
    (mapsTo_monomialMap_monomialCoverDomain_inter_complexTorus hB hdet)
    (surjOn_monomialMap_monomialCoverDomain_inter_complexTorus hB hdet)
    coe_smul_monomialCoverDomain_inter_complexTorus

/-- Covering map property of $\phi_{\mathrm{adj}\, B}|_{\Omega \cap (\mathbb{C}^*)^n}$. -/
theorem isCoveringMap_monomialMap_monomialCoverDomain {n : ℕ}
    {B : Matrix (Fin n) (Fin n) ℤ} (hB : IsMonomialPolyhedronMatrix B) (hdet : 0 < B.det) :
    IsCoveringMap
      (mapsTo_monomialMap_monomialCoverDomain_inter_complexTorus hB hdet).restrict :=
  (isQuotientCoveringMap_monomialMap_monomialCoverDomain hB hdet).isCoveringMap

/-- Canonical isomorphism $\Gamma \cong \mathrm{deck}(\phi_{\mathrm{adj}\, B}|_{\Omega \cap
(\mathbb{C}^*)^n})$. -/
noncomputable def monomialDeckMulEquivDeckCoverDomain {n : ℕ}
    {B : Matrix (Fin n) (Fin n) ℤ} (hB : IsMonomialPolyhedronMatrix B) (hdet : 0 < B.det) :
    monomialDeckSubgroup (monomialAdjugateNat B) ≃*
      deck (mapsTo_monomialMap_monomialCoverDomain_inter_complexTorus hB hdet).restrict :=
  monomialDeckMulEquivDeckOn
    (by rw [det_monomialAdjugateNat hB hdet]; exact (pow_pos hdet (n - 1)).ne')
    (isConnected_monomialCoverDomain_inter_complexTorus B) inter_subset_right
    (mapsTo_monomialMap_monomialCoverDomain_inter_complexTorus hB hdet)
    coe_smul_monomialCoverDomain_inter_complexTorus

/-- Product-domain quotient representation of a bounded monomial polyhedron with $\det B > 0$. -/
theorem exists_product_covering_of_isMonomialPolyhedronMatrix {n : ℕ}
    {B : Matrix (Fin n) (Fin n) ℤ} (hB : IsMonomialPolyhedronMatrix B) (hdet : 0 < B.det) :
    ∃ U : Fin n → Set ℂ,
      (∀ j : Fin n, U j = Metric.ball (0 : ℂ) 1 ∨ U j = Metric.ball (0 : ℂ) 1 \ {0}) ∧
      ∃ (hmaps : MapsTo (monomialMap (monomialAdjugateNat B))
          {z : EuclideanSpace ℂ (Fin n) | ∀ j, z j ∈ U j} (monomialPolyhedron B))
        (hmaps' : MapsTo (monomialMap (monomialAdjugateNat B))
          ({z : EuclideanSpace ℂ (Fin n) | ∀ j, z j ∈ U j} ∩ complexTorus n)
          (monomialPolyhedron B ∩ complexTorus n)),
        DifferentiableOn ℂ (monomialMap (monomialAdjugateNat B))
          {z : EuclideanSpace ℂ (Fin n) | ∀ j, z j ∈ U j} ∧ IsProperMap hmaps.restrict ∧
        SurjOn (monomialMap (monomialAdjugateNat B))
          {z : EuclideanSpace ℂ (Fin n) | ∀ j, z j ∈ U j} (monomialPolyhedron B) ∧
        IsCoveringMap hmaps'.restrict ∧
        SurjOn (monomialMap (monomialAdjugateNat B))
          ({z : EuclideanSpace ℂ (Fin n) | ∀ j, z j ∈ U j} ∩ complexTorus n)
          (monomialPolyhedron B ∩ complexTorus n) ∧
        (∀ γ : monomialDeckSubgroup (monomialAdjugateNat B),
          MapsTo (γ • ·) {z : EuclideanSpace ℂ (Fin n) | ∀ j, z j ∈ U j}
            {z : EuclideanSpace ℂ (Fin n) | ∀ j, z j ∈ U j}) ∧
        Nonempty (deck hmaps'.restrict ≃* monomialDeckSubgroup (monomialAdjugateNat B)) :=
  ⟨monomialCoverFactor B, monomialCoverFactor_eq_ball_or_punctured B,
    mapsTo_monomialMap_monomialCoverDomain hB hdet,
    mapsTo_monomialMap_monomialCoverDomain_inter_complexTorus hB hdet,
    (differentiable_monomialMap _).differentiableOn,
    isProperMap_monomialMap_monomialCoverDomain hB hdet,
    surjOn_monomialMap_monomialCoverDomain hB hdet,
    isCoveringMap_monomialMap_monomialCoverDomain hB hdet,
    surjOn_monomialMap_monomialCoverDomain_inter_complexTorus hB hdet,
    mapsTo_smul_monomialCoverDomain, ⟨(monomialDeckMulEquivDeckCoverDomain hB hdet).symm⟩⟩
end PolyhedronQuotient
/-! ### 4. Order of the coordinate projection groups $\Gamma_j$ -/
section DeckProjectionOrder

private lemma exists_sum_mul_eq_gcd {α : Type*} (s : Finset α) (f : α → ℤ) :
    ∃ c : α → ℤ, ∑ k ∈ s, f k * c k = ((s.gcd fun k ↦ (f k).natAbs : ℕ) : ℤ) := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨0, by simp⟩
  | insert a s ha ih =>
    obtain ⟨c₀, hc₀⟩ := ih
    let d₁ : ℕ := (f a).natAbs; let d₂ : ℕ := s.gcd fun k ↦ (f k).natAbs
    let sgn : ℤ := if 0 ≤ f a then 1 else -1
    have hsgn : f a * sgn = (d₁ : ℤ) := by dsimp only [sgn, d₁]; split_ifs <;> omega
    refine ⟨fun k ↦ if k = a then sgn * Nat.gcdA d₁ d₂ else c₀ k * Nat.gcdB d₁ d₂, ?_⟩
    rw [Finset.sum_insert ha]; dsimp only; simp only [↓reduceIte]
    rw [show (∑ k ∈ s, f k * (if k = a then sgn * Nat.gcdA d₁ d₂ else c₀ k * Nat.gcdB d₁ d₂)) =
        (∑ k ∈ s, f k * c₀ k) * Nat.gcdB d₁ d₂ by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun k hk ↦ by simp [ne_of_mem_of_not_mem hk ha, mul_assoc],
      hc₀, ← mul_assoc, hsgn, Finset.gcd_insert]
    exact (Nat.gcd_eq_gcd_ab d₁ d₂).symm

private lemma inv_map_rat_monomialAdjugateNat {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ}
    (hB : IsMonomialPolyhedronMatrix B) (hdet : 0 < B.det) :
    ((monomialAdjugateNat B).map (Nat.cast : ℕ → ℚ))⁻¹ =
      (B.det : ℚ)⁻¹ • B.map (Int.cast : ℤ → ℚ) := by
  let AQ : Matrix (Fin n) (Fin n) ℚ := (monomialAdjugateNat B).map (Nat.cast : ℕ → ℚ)
  let BQ : Matrix (Fin n) (Fin n) ℚ := B.map (Int.cast : ℤ → ℚ)
  have hAQ_unit : IsUnit AQ.det := isUnit_iff_ne_zero.mpr <| det_cast_ne_zero_of_int
    (by rw [det_monomialAdjugateNat hB hdet]; exact (pow_pos hdet (n - 1)).ne')
  have hmapB : BQ = (Int.castRingHom ℚ).mapMatrix B := by ext r c; simp [BQ]
  have hAQ_adj : AQ = Matrix.adjugate BQ := by
    have hZ := map_natCast_monomialAdjugateNat hB hdet; rw [hmapB, ← RingHom.map_adjugate]
    ext r c; simpa [AQ] using congrArg (Int.cast : ℤ → ℚ) (congr_fun (congr_fun hZ r) c)
  have hmul : AQ * ((B.det : ℚ)⁻¹ • BQ) = 1 := by
    rw [hAQ_adj, Matrix.mul_smul, Matrix.adjugate_mul,
      show BQ.det = (B.det : ℚ) by rw [hmapB, ← RingHom.map_det]; rfl, smul_smul,
      inv_mul_cancel₀ (Int.cast_ne_zero.mpr hdet.ne'), one_smul]
  rw [← Matrix.mul_one AQ⁻¹, ← hmul, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul AQ hAQ_unit,
    Matrix.one_mul]

/-- Every element $\gamma \in \Gamma$ satisfies $\gamma_j^{\det B} = 1$ in every coordinate $j$. -/
theorem pow_natAbs_det_eq_one_of_mem_monomialDeckSubgroup {n : ℕ}
    {B : Matrix (Fin n) (Fin n) ℤ} (hB : IsMonomialPolyhedronMatrix B) (hdet : 0 < B.det)
    (j : Fin n) {γ : Fin n → Circle} (hγ : γ ∈ monomialDeckSubgroup (monomialAdjugateNat B)) :
    (γ j : ℂ) ^ B.det.natAbs = 1 := by
  have hdetA : ((monomialAdjugateNat B).map (Nat.cast : ℕ → ℤ)).det ≠ 0 := by
    rw [det_monomialAdjugateNat hB hdet]; exact (pow_pos hdet (n - 1)).ne'
  obtain ⟨ν, hν⟩ := deckExpAddHom_surjective hdetA (Additive.ofMul ⟨γ, hγ⟩)
  have hγ_eq : (deckExpElem hdetA ν).1 = γ :=
    congrArg Subtype.val (by simpa [deckExpAddHom_apply] using hν)
  rw [← hγ_eq, deckExpElem_apply, inv_map_rat_monomialAdjugateNat hB hdet]
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Rat.cast_mul, Rat.cast_inv,
    Rat.cast_intCast]
  rw [← Circle.coe_pow, ← Circle.exp_natCast_mul, Circle.coe_exp]
  have hd_cast : ((B.det.natAbs : ℕ) : ℝ) = (B.det : ℝ) :=
    (Int.cast_natCast B.det.natAbs).symm.trans
      (congrArg (Int.cast : ℤ → ℝ) (Int.natAbs_of_nonneg hdet.le))
  have hB_ne : (B.det : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hdet.ne'
  rw [show ((B.det.natAbs : ℕ) : ℝ) *
      (2 * Real.pi * ∑ m : Fin n, (B.det : ℝ)⁻¹ * (B j m : ℝ) * (ν m : ℝ)) =
      ((∑ m : Fin n, B j m * ν m : ℤ) : ℝ) * (2 * Real.pi) by
    rw [hd_cast, show (∑ m : Fin n, (B.det : ℝ)⁻¹ * (B j m : ℝ) * (ν m : ℝ)) =
        (B.det : ℝ)⁻¹ * ∑ m : Fin n, (B j m : ℝ) * (ν m : ℝ) by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ ↦ by ring, Int.cast_sum]
    simp only [Int.cast_mul]; field_simp [hB_ne]]
  exact Complex.exp_eq_one_iff.mpr ⟨∑ m : Fin n, B j m * ν m, by push_cast; ring⟩

/-- Order of each coordinate projection $\Gamma_j$: $|\Gamma_j| = |\det B|$ under unit row gcds. -/
theorem natCard_monomialDeckProj_eq_natAbs_det {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ}
    (hB : IsMonomialPolyhedronMatrix B) (hdet : 0 < B.det)
    (hgcd : ∀ i : Fin n, rowGcd B i = 1) (j : Fin n) :
    Nat.card (monomialDeckProj (monomialAdjugateNat B) j) = B.det.natAbs := by
  have hdetA : ((monomialAdjugateNat B).map (Nat.cast : ℕ → ℤ)).det ≠ 0 := by
    rw [det_monomialAdjugateNat hB hdet]; exact (pow_pos hdet (n - 1)).ne'
  obtain ⟨ν₁, hν₁⟩ := exists_sum_mul_eq_gcd Finset.univ (fun m : Fin n ↦ B j m)
  rw [← rowGcd_def B j, hgcd j, Nat.cast_one] at hν₁
  have hmem_proj : ∀ r : ℤ,
      Circle.exp (2 * Real.pi * (r : ℝ) / (B.det : ℝ)) ∈
        monomialDeckProj (monomialAdjugateNat B) j := fun r ↦ mem_monomialDeckProj_iff.mpr <| by
    refine ⟨(deckExpElem hdetA (fun m ↦ r * ν₁ m)).1, (deckExpElem hdetA _).2, ?_⟩
    rw [deckExpElem_apply, inv_map_rat_monomialAdjugateNat hB hdet]
    simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Rat.cast_mul, Rat.cast_inv,
      Rat.cast_intCast, Int.cast_mul]; congr 1
    rw [show (∑ m : Fin n, (B.det : ℝ)⁻¹ * (B j m : ℝ) * ((r : ℝ) * (ν₁ m : ℝ))) =
        (B.det : ℝ)⁻¹ * (r : ℝ) * ∑ m : Fin n, (B j m : ℝ) * (ν₁ m : ℝ) by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ ↦ by ring,
      show (∑ m : Fin n, (B j m : ℝ) * (ν₁ m : ℝ)) = 1 by exact_mod_cast hν₁, mul_one]; ring
  let χ : ℤ →+ Additive (monomialDeckProj (monomialAdjugateNat B) j) :=
    { toFun := fun r ↦
        Additive.ofMul ⟨Circle.exp (2 * Real.pi * (r : ℝ) / (B.det : ℝ)), hmem_proj r⟩
      map_zero' := Additive.toMul.injective <| by ext; simp
      map_add' := fun a b ↦ Additive.toMul.injective <| by
        ext; simp only [toMul_add, toMul_ofMul, Subgroup.coe_mul, ← Circle.exp_add]
        congr 2; push_cast; ring }
  have hχ_surj : Function.Surjective χ := fun u ↦ by
    obtain ⟨γ, hγ, hγj⟩ := mem_monomialDeckProj_iff.mp (Additive.toMul u).2
    obtain ⟨ν, hν⟩ := deckExpAddHom_surjective hdetA (Additive.ofMul ⟨γ, hγ⟩)
    have hγ_eq : (deckExpElem hdetA ν).1 = γ :=
      congrArg Subtype.val (by simpa [deckExpAddHom_apply] using hν)
    refine ⟨∑ m : Fin n, B j m * ν m, Additive.toMul.injective ?_⟩; ext
    change (Circle.exp (2 * Real.pi * ((∑ m : Fin n, B j m * ν m : ℤ) : ℝ) / (B.det : ℝ)) : ℂ) =
      ((Additive.toMul u).1 : ℂ)
    rw [← hγj, ← hγ_eq, deckExpElem_apply, inv_map_rat_monomialAdjugateNat hB hdet]
    simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Rat.cast_mul, Rat.cast_inv,
      Rat.cast_intCast, Int.cast_sum, Int.cast_mul]; congr 2
    rw [div_eq_mul_inv, mul_assoc, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by ring
  have hχ_ker : χ.ker = AddSubgroup.zmultiples B.det := by
    have hB_ne : (B.det : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hdet.ne'
    ext r; rw [AddMonoidHom.mem_ker, Int.mem_zmultiples_iff]
    change Additive.ofMul (Subtype.mk _ _) = 0 ↔ B.det ∣ r
    rw [← Additive.toMul.injective.eq_iff, toMul_ofMul, toMul_zero, Subtype.ext_iff,
      ← Circle.coe_inj, Circle.coe_exp, Subgroup.coe_one, Circle.coe_one, Complex.exp_eq_one_iff]
    refine ⟨fun ⟨k, hk⟩ ↦ ⟨k, ?_⟩, fun ⟨k, hk⟩ ↦ ⟨k, ?_⟩⟩
    · rw [show (↑(2 * Real.pi * (r : ℝ) / (B.det : ℝ)) * Complex.I) =
          (((r : ℝ) / (B.det : ℝ) : ℝ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring] at hk
      have hc : (r : ℝ) / (B.det : ℝ) = (k : ℝ) :=
        Complex.ofReal_injective (by simpa using mul_right_cancel₀ two_pi_I_ne_zero hk)
      exact_mod_cast (show (r : ℝ) = (B.det : ℝ) * (k : ℝ) by rw [div_eq_iff hB_ne] at hc; linarith)
    · subst hk
      rw [show 2 * Real.pi * ((B.det * k : ℤ) : ℝ) / (B.det : ℝ) =
          2 * Real.pi * (((B.det * k : ℤ) : ℝ) / (B.det : ℝ)) by ring,
        show ((B.det * k : ℤ) : ℝ) / (B.det : ℝ) = (k : ℝ) by
          rw [Int.cast_mul, mul_div_cancel_left₀ _ hB_ne]]; push_cast; ring
  calc Nat.card (monomialDeckProj (monomialAdjugateNat B) j)
      = Nat.card (ℤ ⧸ χ.ker) :=
        (Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective χ hχ_surj).toEquiv).symm
    _ = Nat.card (ℤ ⧸ AddSubgroup.zmultiples B.det) :=
        Nat.card_congr (QuotientAddGroup.quotientAddEquivOfEq hχ_ker).toEquiv
    _ = Nat.card (ZMod B.det.natAbs) :=
        Nat.card_congr (Int.quotientZMultiplesEquivZMod B.det).toEquiv
    _ = B.det.natAbs := Nat.card_zmod B.det.natAbs

/-- Integer-valued form: $|\Gamma_j| = \det B$. -/
theorem natCast_natCard_monomialDeckProj_eq_det {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ}
    (hB : IsMonomialPolyhedronMatrix B) (hdet : 0 < B.det)
    (hgcd : ∀ i : Fin n, rowGcd B i = 1) (j : Fin n) :
    ((Nat.card (monomialDeckProj (monomialAdjugateNat B) j) : ℕ) : ℤ) = B.det := by
  rw [natCard_monomialDeckProj_eq_natAbs_det hB hdet hgcd j, Int.natAbs_of_nonneg hdet.le]
end DeckProjectionOrder

end Papers.arxiv_2308_05834
