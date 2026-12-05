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

public import Papers.arxiv_2308_05834.PolydiscBergman

import Papers.arxiv_2308_05834.BinomialIrreducibility

/-!
# Special Monomial Polyhedra and Explicit Kernel Identities

Geometric realizations, defining-matrix properties, and numerator/denominator identities for the
special families of monomial polyhedra in Sections 5.1–5.5 of
Chakrabarti–Cinzori–Gaidhane–Gregory–Wright: unimodular polyhedra ($\det B = 1$), Almughrabi's
$2 \times 2$ formula, $3 \times 3$ sign-pattern benchmarks, and signature-$1$ domains
$\mathcal{H}_k$.

## Main declarations

* `isConnected_monomialPolyhedron_of_nonempty`,
  `isMonomialPolyhedronMatrix_of_nonempty_of_subset_unitPolydisc`.
* `one_le_sum_matrixAbs_of_det_ne_zero`, `monomialKernelCoeff_of_det_eq_one`,
  `monomialNumeratorPoly_of_det_eq_one`, `aeval_monomialNumeratorPoly_of_det_eq_one`.
* `almughrabiZeta`, `monomialKernelCoeff_fin_two`, `hasSum_almughrabiNumerator`,
  `tsum_almughrabiNumerator`, `aeval_monomialDenominatorPoly_fin_two`.
* `signPatternMatrix₁`, `signPatternMatrix₂`, `det_signPatternMatrix₁`, `det_signPatternMatrix₂`,
  `isMonomialPolyhedronMatrix_signPatternMatrix₁`,
  `isMonomialPolyhedronMatrix_signPatternMatrix₂`,
  `signPatternMatrix₁_zero_two_lt_zero_and_signPatternMatrix₂_zero_two_pos`.
* `signatureOneDomain`, `signatureOneMatrix`, `signatureOneLcm`, `signatureOneDual`,
  `signatureOneCoeff`, `det_signatureOneMatrix`, `monomialPolyhedron_signatureOneMatrix`,
  `rowGcd_signatureOneMatrix`, `isMonomialPolyhedronMatrix_signatureOneMatrix`,
  `signatureOne_coeff_eq`, `aeval_monomialDenominatorPoly_signatureOneMatrix`,
  `hasSum_signatureOneCoeff`, `tsum_signatureOneCoeff`.

## Source correspondence

* Proposition 5.1, Eq. (5.2): unimodular numerator collapse ($\det B = 1$).
* Proposition 5.3, Eqs. (5.4), (5.5): $2 \times 2$ identities.
* Section 5.3: $3 \times 3$ sign-pattern benchmarks.
* Proposition 5.11, Eqs. (5.12), (5.15): signature-$1$ domains.
-/

public section

open Complex Filter Function Metric Set
open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2308_05834

private lemma pow_eq_mul_pow_pred {R : Type*} [Monoid R] (x : R) {n : ℕ} (hn : 0 < n) :
    x ^ n = x * x ^ (n - 1) := by rw [← pow_succ', Nat.sub_add_cancel hn]
private lemma prod_real_le_one {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) : (∏ i ∈ s, f i) ≤ 1 := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih =>
    rw [Finset.prod_cons]; have ha1 := h1 a (Finset.mem_cons_self a s)
    have hp0 := Finset.prod_nonneg fun i hi ↦ h0 i (Finset.mem_cons_of_mem hi)
    have hp1 := ih (fun i hi ↦ h0 i (Finset.mem_cons_of_mem hi))
      (fun i hi ↦ h1 i (Finset.mem_cons_of_mem hi))
    nlinarith
private lemma vecPow_eq_pow_single {n : ℕ} (t : EuclideanSpace ℂ (Fin n)) {v : Fin n → ℕ}
    (j : Fin n) (h : ∀ m : Fin n, m ≠ j → v m = 0) : vecPow t v = t j ^ v j := by
  rw [vecPow_def, Finset.prod_eq_single j]
  · intro m _ hmj; rw [h m hmj, pow_zero]
  · intro hmem; exact (hmem (Finset.mem_univ j)).elim
private lemma adjugate_eq_of_mul_eq_det {n : ℕ} {B A : Matrix (Fin n) (Fin n) ℤ}
    (hdet : B.det ≠ 0) (hmul : B * A = B.det • (1 : Matrix (Fin n) (Fin n) ℤ)) :
    Matrix.adjugate B = A := by
  have hadj : B.det • A = B.det • Matrix.adjugate B := by
    calc B.det • A = (B.det • (1 : Matrix (Fin n) (Fin n) ℤ)) * A := by
            rw [Matrix.smul_mul, Matrix.one_mul]
      _ = Matrix.adjugate B * (B * A) := by rw [← Matrix.adjugate_mul, Matrix.mul_assoc]
      _ = B.det • Matrix.adjugate B := by rw [hmul, Matrix.mul_smul, Matrix.mul_one]
  ext r c; have hentry := congrArg (fun M : Matrix (Fin n) (Fin n) ℤ ↦ M r c) hadj
  simp only [Matrix.smul_apply, smul_eq_mul] at hentry; exact (mul_left_cancel₀ hdet hentry).symm

/-! ### 0. Connectedness and defining-matrix criteria for monomial polyhedra -/

section Connectedness

private lemma dense_complexTorus (n : ℕ) : Dense (complexTorus n) := by
  rw [Metric.dense_iff]; intro z r hr; let δ : ℝ := r / ((n : ℝ) + 1)
  have hδ : 0 < δ := div_pos hr (by positivity)
  let w : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 fun k ↦ if z k = 0 then (δ : ℂ) else z k
  refine ⟨w, ?_, mem_complexTorus_iff.mpr fun k ↦ ?_⟩
  · rw [mem_ball, dist_eq_norm]
    have hcoord (k : Fin n) : ‖(w - z) k‖ ^ 2 ≤ δ ^ 2 := by
      change ‖(if z k = 0 then (δ : ℂ) else z k) - z k‖ ^ 2 ≤ δ ^ 2
      by_cases hzk : z k = 0 <;> simp [hzk, Complex.norm_real, Real.norm_of_nonneg hδ.le, sq_nonneg]
    have hn : (n : ℝ) < ((n : ℝ) + 1) ^ 2 := by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; nlinarith
    have hsq : ‖w - z‖ ^ 2 < r ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc (∑ k : Fin n, ‖(w - z) k‖ ^ 2) ≤ ∑ _k : Fin n, δ ^ 2 :=
            Finset.sum_le_sum fun k _ ↦ hcoord k
        _ = (n : ℝ) * δ ^ 2 := by simp
        _ < ((n : ℝ) + 1) ^ 2 * δ ^ 2 := by nlinarith [sq_pos_of_pos hδ]
        _ = r ^ 2 := by dsimp only [δ]; field_simp [show ((n : ℝ) + 1) ≠ 0 by positivity]
    nlinarith [norm_nonneg (w - z)]
  · change (if z k = 0 then (δ : ℂ) else z k) ≠ 0
    by_cases hzk : z k = 0 <;> simp [hzk, Complex.ofReal_ne_zero.mpr hδ.ne']
private lemma exp_zpow_eq_exp_mul (r : ℝ) (m : ℤ) : Real.exp r ^ m = Real.exp ((m : ℝ) * r) := by
  cases m with
  | ofNat d => simp [← Real.exp_nat_mul]
  | negSucc d => rw [zpow_negSucc, ← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; push_cast; ring
/-- Every nonempty monomial polyhedron $\mathcal{U}_B \subset \mathbb{C}^n$ is connected. -/
theorem isConnected_monomialPolyhedron_of_nonempty {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ}
    (hne : (monomialPolyhedron B).Nonempty) : IsConnected (monomialPolyhedron B) := by
  let T : Set (EuclideanSpace ℂ (Fin n)) := monomialPolyhedron B ∩ complexTorus n
  have hsub_cl : monomialPolyhedron B ⊆ closure T := fun z hz ↦
    Metric.mem_closure_iff.mpr fun ε hε ↦ by
      obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp (isOpen_monomialPolyhedron B) z hz
      obtain ⟨w, hw_ball, hw_tor⟩ :=
        Metric.dense_iff.mp (dense_complexTorus n) z (min ε r) (lt_min hε hr_pos)
      exact ⟨w, ⟨hr_sub ((mem_ball.mp hw_ball).trans_le (min_le_right _ _)), hw_tor⟩,
        dist_comm z w ▸ (mem_ball.mp hw_ball).trans_le (min_le_left _ _)⟩
  obtain ⟨z₀, hz₀⟩ := hne; have hT_ne : T.Nonempty := by
    by_contra hT_emp; have hcl := hsub_cl hz₀
    rwa [not_nonempty_iff_eq_empty.mp hT_emp, closure_empty] at hcl
  let C : Set (Fin n → ℝ) := {x | ∀ j : Fin n, ∑ k : Fin n, (B j k : ℝ) * x k < 0}
  let Φ : (Fin n → ℝ) × (Fin n → ℝ) → EuclideanSpace ℂ (Fin n) := fun p ↦
    WithLp.toLp 2 fun k ↦ (Real.exp (p.1 k) : ℂ) * Complex.exp ((p.2 k : ℂ) * Complex.I)
  have hΦ_cont : Continuous Φ := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ by fun_prop)
  have hΦ_img : Φ '' (C ×ˢ (univ : Set (Fin n → ℝ))) = T := by
    ext z; simp only [mem_image, mem_prod, mem_univ, and_true, Prod.exists, T, mem_inter_iff,
      mem_monomialPolyhedron_iff, mem_complexTorus_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨x, θ, hxC, rfl⟩
      have hnorm (k : Fin n) : ‖Φ (x, θ) k‖ = Real.exp (x k) := by
        change ‖(Real.exp (x k) : ℂ) * Complex.exp ((θ k : ℂ) * Complex.I)‖ = _
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      have hne_c (k : Fin n) : Φ (x, θ) k ≠ 0 := norm_pos_iff.mp (hnorm k ▸ Real.exp_pos (x k))
      refine ⟨⟨fun _ k _ ↦ hne_c k, fun j ↦ ?_⟩, hne_c⟩
      simp_rw [hnorm, exp_zpow_eq_exp_mul, ← Real.exp_sum, Real.exp_lt_one_iff]; exact hxC j
    · rintro ⟨⟨_, hzB⟩, hzT⟩
      have hpos (k : Fin n) : 0 < ‖z k‖ := norm_pos_iff.mpr (hzT k)
      refine ⟨fun k ↦ Real.log ‖z k‖, fun k ↦ Complex.arg (z k), fun j ↦ ?_, ?_⟩
      · have hj := hzB j
        have hrew (k : Fin n) : ‖z k‖ ^ (B j k) = Real.exp ((B j k : ℝ) * Real.log ‖z k‖) := by
          conv_lhs => rw [← Real.exp_log (hpos k), exp_zpow_eq_exp_mul]
        simp_rw [hrew, ← Real.exp_sum, Real.exp_lt_one_iff] at hj; exact hj
      · ext k; change (Real.exp (Real.log ‖z k‖) : ℂ) *
          Complex.exp ((Complex.arg (z k) : ℂ) * Complex.I) = z k
        rw [Real.exp_log (hpos k)]; exact Complex.norm_mul_exp_arg_mul_I (z k)
  have hC_ne : C.Nonempty := by
    obtain ⟨w, hw⟩ := hT_ne; rw [← hΦ_img] at hw; obtain ⟨⟨x, _⟩, hx, _⟩ := hw; exact ⟨x, hx.1⟩
  have hC_conv : Convex ℝ C := fun x hx y hy a b ha _ hab j ↦ by
    have heq : (∑ k : Fin n, (B j k : ℝ) * (a • x + b • y) k) =
        a * (∑ k : Fin n, (B j k : ℝ) * x k) + b * (∑ k : Fin n, (B j k : ℝ) * y k) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
        Finset.mul_sum]; congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [heq]; rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simp only [zero_mul, zero_add] at hab ⊢; subst hab; simpa using hy j
    · nlinarith [hx j, hy j]
  have hC_conn : IsConnected C := ⟨hC_ne, hC_conv.isPreconnected⟩
  exact (hΦ_img ▸ (hC_conn.prod isConnected_univ).image Φ hΦ_cont.continuousOn).subset_closure
    inter_subset_left hsub_cl
/-- Any integer matrix $B$ with nonempty $\mathcal{U}_B \subseteq \mathbb{D}^n$ defines a bounded
monomial polyhedron. -/
theorem isMonomialPolyhedronMatrix_of_nonempty_of_subset_unitPolydisc {n : ℕ}
    {B : Matrix (Fin n) (Fin n) ℤ} (hne : (monomialPolyhedron B).Nonempty)
    (hsub : monomialPolyhedron B ⊆ unitPolydisc n) : IsMonomialPolyhedronMatrix B := by
  rw [isMonomialPolyhedronMatrix_iff]
  refine ⟨isOpen_monomialPolyhedron B, isConnected_monomialPolyhedron_of_nonempty hne, ?_⟩
  have hbnd : Bornology.IsBounded (unitPolydisc n) := by
    rw [← monomialPolyhedron_one_eq_unitPolydisc n]
    exact (isMonomialPolyhedronMatrix_iff.mp (isMonomialPolyhedronMatrix_one n)).2.2
  exact hbnd.subset hsub

end Connectedness

/-! ### 1. Unimodular monomial polyhedra ($\det B = 1$) -/

section UnimodularNumerator

/-- Every column of a nonsingular integer matrix $B$ satisfies $\sum_k |b^k_j| \ge 1$. -/
theorem one_le_sum_matrixAbs_of_det_ne_zero {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ}
    (hdet : B.det ≠ 0) (j : Fin n) : 1 ≤ ∑ k : Fin n, matrixAbs B k j := by
  by_contra hlt; have hzero : ∑ k : Fin n, matrixAbs B k j = 0 := by omega
  refine hdet (Matrix.det_eq_zero_of_column_eq_zero j fun k ↦ ?_)
  have hk := Finset.sum_eq_zero_iff.mp hzero k (Finset.mem_univ k)
  rwa [matrixAbs_apply, Int.natAbs_eq_zero] at hk
/-- When $\det B = 1$, $C_B(\nu) = 1$ at $\nu = \mathbbm{1}|B| - \mathbbm{1}$ and $0$ otherwise. -/
theorem monomialKernelCoeff_of_det_eq_one {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ}
    (hdet : B.det = 1) (ν : Fin n → ℤ) :
    monomialKernelCoeff B ν =
      if ∀ j : Fin n, ν j = (∑ k : Fin n, (matrixAbs B k j : ℤ)) - 1 then 1 else 0 := by
  have hdet_pos : 0 < B.det := by omega
  have hxi (j : Fin n) : monomialSupportBound B j = ∑ k : Fin n, (matrixAbs B k j : ℤ) := by
    rw [monomialSupportBound_def, hdet, Int.cast_one, div_one, ← Nat.cast_sum, ← Int.cast_natCast,
      Int.ceil_intCast, Nat.cast_sum]
  split_ifs with hν
  · rw [monomialKernelCoeff_def]; refine Finset.prod_eq_one fun j _ ↦ ?_
    have hcol (k : Fin n) :
        ν k - 2 * (∑ i : Fin n, (matrixNegPart B i k : ℤ)) + 1 = ∑ i : Fin n, B i k := by
      rw [hν k, Finset.mul_sum, show (∑ i, (matrixAbs B i k : ℤ)) - 1 - (∑ i, 2 * _) + 1 =
        (∑ i, (matrixAbs B i k : ℤ)) - ∑ i, 2 * (matrixNegPart B i k : ℤ) by ring,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have habs : (matrixAbs B i k : ℤ) =
          (matrixPosPart B i k : ℤ) + (matrixNegPart B i k : ℤ) := by
        rw [matrixAbs_def, Matrix.add_apply, Nat.cast_add]
      have hsub := congrArg (fun X : Matrix (Fin n) (Fin n) ℤ ↦ X i k)
        (matrixPosPart_sub_matrixNegPart B)
      simp only [Matrix.sub_apply, Matrix.map_apply] at hsub; linarith
    have hprod_sum : (∑ k : Fin n, (ν k - 2 * (∑ i : Fin n, (matrixNegPart B i k : ℤ)) + 1) *
        Matrix.adjugate B k j) = 1 := by
      simp_rw [hcol, Finset.sum_mul]; rw [Finset.sum_comm]
      have hmul (i : Fin n) : (∑ k : Fin n, B i k * Matrix.adjugate B k j) =
          (B * Matrix.adjugate B) i j := rfl
      simp_rw [hmul, Matrix.mul_adjugate, hdet, one_smul]
      rw [Finset.sum_eq_single j] <;> simp +contextual
    rw [hdet, hprod_sum, sub_self, triangleWeight_one]; rfl
  · by_contra hne; refine hν fun j ↦ ?_
    have hb := bounds_of_monomialKernelCoeff_ne_zero hdet_pos hne j; rw [hxi j] at hb; omega
/-- When $\det B = 1$, `monomialNumeratorPoly B` collapses to
$\prod_j X_j^{(\sum_k |b^k_j|) - 1}$. -/
theorem monomialNumeratorPoly_of_det_eq_one {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ}
    (hdet : B.det = 1) : monomialNumeratorPoly B =
      ∏ j : Fin n, MvPolynomial.X j ^ ((∑ k : Fin n, matrixAbs B k j) - 1) := by
  classical
  have hdet_ne : B.det ≠ 0 := by omega
  let ν₀ : Fin n → ℕ := fun j ↦ (∑ k : Fin n, matrixAbs B k j) - 1
  have hν₀_cast (j : Fin n) : (ν₀ j : ℤ) = (∑ k : Fin n, (matrixAbs B k j : ℤ)) - 1 := by
    dsimp only [ν₀]
    rw [Nat.cast_sub (one_le_sum_matrixAbs_of_det_ne_zero hdet_ne j), Nat.cast_sum, Nat.cast_one]
  rw [monomialNumeratorPoly_def, Finset.sum_eq_single ν₀]
  · rw [monomialKernelCoeff_of_det_eq_one hdet]
    simp only [hν₀_cast, implies_true, ↓reduceIte]; simp [ν₀]
  · intro ν _ hne
    have hnot : ¬ ∀ j : Fin n, (ν j : ℤ) = (∑ k : Fin n, (matrixAbs B k j : ℤ)) - 1 := fun hall ↦
      hne (funext fun j ↦ Nat.cast_injective ((hall j).trans (hν₀_cast j).symm))
    rw [monomialKernelCoeff_of_det_eq_one hdet]; simp only [hnot, ↓reduceIte]; simp
  · intro hnotMem
    refine (hnotMem (Fintype.mem_piFinset.mpr fun j ↦ Finset.mem_range.mpr ?_)).elim
    have h1 := one_le_sum_matrixAbs_of_det_ne_zero hdet_ne j; dsimp only [ν₀]; omega
/-- Evaluation of `monomialNumeratorPoly B` at $t \in \mathbb{C}^n$ when $\det B = 1$. -/
theorem aeval_monomialNumeratorPoly_of_det_eq_one {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ}
    (hdet : B.det = 1) (t : EuclideanSpace ℂ (Fin n)) :
    MvPolynomial.aeval t (monomialNumeratorPoly B) =
      vecPow t (fun j ↦ (∑ k : Fin n, matrixAbs B k j) - 1) := by
  rw [monomialNumeratorPoly_of_det_eq_one hdet, vecPow_def, map_prod]; simp

end UnimodularNumerator

/-! ### 2. Almughrabi's $2 \times 2$ polynomial identities -/

section AlmughrabiDimensionTwo

/-- Linear index functional $\zeta_j(\nu)$ in Almughrabi's two-dimensional numerator formula. -/
def almughrabiZeta (A : Matrix (Fin 2) (Fin 2) ℤ) (j : Fin 2) (ν : Fin 2 → ℕ) : ℤ :=
  A 0 j * (ν 0 : ℤ) + A 1 j * (ν 1 : ℤ) - 2 * (A 1 0 * A 0 j + A 0 1 * A 1 j) + (A 0 j + A 1 j - 1)
theorem almughrabiZeta_def (A : Matrix (Fin 2) (Fin 2) ℤ) (j : Fin 2) (ν : Fin 2 → ℕ) :
    almughrabiZeta A j ν = A 0 j * (ν 0 : ℤ) + A 1 j * (ν 1 : ℤ) -
      2 * (A 1 0 * A 0 j + A 0 1 * A 1 j) + (A 0 j + A 1 j - 1) := by rfl
private lemma adjugate_fin_two_entries (B : Matrix (Fin 2) (Fin 2) ℤ) :
    Matrix.adjugate B 0 0 = B 1 1 ∧ Matrix.adjugate B 0 1 = -B 0 1 ∧
      Matrix.adjugate B 1 0 = -B 1 0 ∧ Matrix.adjugate B 1 1 = B 0 0 := by
  rw [Matrix.adjugate_fin_two]; exact ⟨rfl, rfl, rfl, rfl⟩
/-- For $B \in \mathbb{Z}^{2 \times 2}$ with $A = \mathrm{adj}\, B \succeq 0$,
$C_B(\nu) = \mathrm{D}_{\det A}(\zeta_1(\nu))\, \mathrm{D}_{\det A}(\zeta_2(\nu))$. -/
theorem monomialKernelCoeff_fin_two {B : Matrix (Fin 2) (Fin 2) ℤ}
    (hadj : ∀ i j : Fin 2, 0 ≤ Matrix.adjugate B i j) (ν : Fin 2 → ℕ) :
    monomialKernelCoeff B (fun i ↦ (ν i : ℤ)) =
      triangleWeight (Matrix.adjugate B).det (almughrabiZeta (Matrix.adjugate B) 0 ν) *
        triangleWeight (Matrix.adjugate B).det (almughrabiZeta (Matrix.adjugate B) 1 ν) := by
  obtain ⟨h00, h01, h10, h11⟩ := adjugate_fin_two_entries B
  have hb00 : 0 ≤ B 0 0 := h11 ▸ hadj 1 1; have hb11 : 0 ≤ B 1 1 := h00 ▸ hadj 0 0
  have hn00 : (matrixNegPart B 0 0 : ℤ) = 0 := by rw [natCast_matrixNegPart_apply]; omega
  have hn10 : (matrixNegPart B 1 0 : ℤ) = Matrix.adjugate B 1 0 := by
    rw [natCast_matrixNegPart_apply, h10]; have := hadj 1 0; omega
  have hn01 : (matrixNegPart B 0 1 : ℤ) = Matrix.adjugate B 0 1 := by
    rw [natCast_matrixNegPart_apply, h01]; have := hadj 0 1; omega
  have hn11 : (matrixNegPart B 1 1 : ℤ) = 0 := by rw [natCast_matrixNegPart_apply]; omega
  rw [monomialKernelCoeff_def, Fin.prod_univ_two, show (Matrix.adjugate B).det = B.det by
    simpa using Matrix.det_adjugate B]
  congr 1
  · congr 1; simp only [Fin.sum_univ_two, hn00, hn10, hn01, hn11, almughrabiZeta_def]; ring
  · congr 1; simp only [Fin.sum_univ_two, hn00, hn10, hn01, hn11, almughrabiZeta_def]; ring
/-- Finitely supported $\mathbb{N}^2$-series evaluation of Almughrabi's numerator polynomial. -/
theorem hasSum_almughrabiNumerator {B : Matrix (Fin 2) (Fin 2) ℤ} (hdet : 0 < B.det)
    (hadj : ∀ i j : Fin 2, 0 ≤ Matrix.adjugate B i j) (t : EuclideanSpace ℂ (Fin 2)) :
    HasSum (fun ν : Fin 2 → ℕ ↦
      ((triangleWeight (Matrix.adjugate B).det (almughrabiZeta (Matrix.adjugate B) 0 ν) *
          triangleWeight (Matrix.adjugate B).det (almughrabiZeta (Matrix.adjugate B) 1 ν) : ℤ) :
        ℂ) * (t 0 ^ ν 0 * t 1 ^ ν 1))
      (MvPolynomial.aeval t (monomialNumeratorPoly B)) :=
  (hasSum_monomialKernelCoeff_nat hdet t).congr_fun fun ν ↦ by
    rw [monomialKernelCoeff_fin_two hadj ν, vecPow_def, Fin.prod_univ_two]
/-- `tsum` form of Almughrabi's two-dimensional numerator formula. -/
theorem tsum_almughrabiNumerator {B : Matrix (Fin 2) (Fin 2) ℤ} (hdet : 0 < B.det)
    (hadj : ∀ i j : Fin 2, 0 ≤ Matrix.adjugate B i j) (t : EuclideanSpace ℂ (Fin 2)) :
    (∑' ν : Fin 2 → ℕ,
        ((triangleWeight (Matrix.adjugate B).det (almughrabiZeta (Matrix.adjugate B) 0 ν) *
            triangleWeight (Matrix.adjugate B).det (almughrabiZeta (Matrix.adjugate B) 1 ν) : ℤ) :
          ℂ) * (t 0 ^ ν 0 * t 1 ^ ν 1)) =
      MvPolynomial.aeval t (monomialNumeratorPoly B) :=
  (hasSum_almughrabiNumerator hdet hadj t).tsum_eq
/-- Denominator polynomial identity $(t_2^{a^1_2} - t_1^{a^2_2})^2 (t_1^{a^2_1} - t_2^{a^1_1})^2$
for $B \in \mathbb{Z}^{2 \times 2}$ with $\mathrm{adj}\, B \succeq 0$. -/
theorem aeval_monomialDenominatorPoly_fin_two {B : Matrix (Fin 2) (Fin 2) ℤ}
    (hadj : ∀ i j : Fin 2, 0 ≤ Matrix.adjugate B i j) (t : EuclideanSpace ℂ (Fin 2)) :
    MvPolynomial.aeval t (monomialDenominatorPoly B) =
      (t 1 ^ (Matrix.adjugate B 0 1).natAbs - t 0 ^ (Matrix.adjugate B 1 1).natAbs) ^ 2 *
        (t 0 ^ (Matrix.adjugate B 1 0).natAbs - t 1 ^ (Matrix.adjugate B 0 0).natAbs) ^ 2 := by
  obtain ⟨h00, h01, h10, h11⟩ := adjugate_fin_two_entries B
  have hb00 : 0 ≤ B 0 0 := h11 ▸ hadj 1 1; have hb11 : 0 ≤ B 1 1 := h00 ▸ hadj 0 0
  have hn00 : matrixNegPart B 0 0 = 0 := by rw [matrixNegPart_apply]; omega
  have hn01 : matrixNegPart B 0 1 = (Matrix.adjugate B 0 1).natAbs := by
    rw [matrixNegPart_apply, h01]; have := hadj 0 1; omega
  have hn10 : matrixNegPart B 1 0 = (Matrix.adjugate B 1 0).natAbs := by
    rw [matrixNegPart_apply, h10]; have := hadj 1 0; omega
  have hn11 : matrixNegPart B 1 1 = 0 := by rw [matrixNegPart_apply]; omega
  have hp00 : matrixPosPart B 0 0 = (Matrix.adjugate B 1 1).natAbs := by
    rw [matrixPosPart_apply, h11]; omega
  have hp01 : matrixPosPart B 0 1 = 0 := by rw [matrixPosPart_apply]; have := hadj 0 1; omega
  have hp10 : matrixPosPart B 1 0 = 0 := by rw [matrixPosPart_apply]; have := hadj 1 0; omega
  have hp11 : matrixPosPart B 1 1 = (Matrix.adjugate B 0 0).natAbs := by
    rw [matrixPosPart_apply, h00]; omega
  rw [aeval_monomialDenominatorPoly, Fin.prod_univ_two]; simp only [vecPow_def, Fin.prod_univ_two]
  rw [hn00, hn01, hn10, hn11, hp00, hp01, hp10, hp11]; simp

end AlmughrabiDimensionTwo

/-! ### 3. Three-dimensional sign-pattern benchmark matrices -/

section SignPatternBenchmarks

/-- First $3 \times 3$ unimodular monomial polyhedron benchmark matrix. -/
def signPatternMatrix₁ : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 2 then -1 else if i = j then 1 else 0
theorem signPatternMatrix₁_def : signPatternMatrix₁ =
    Matrix.of fun i j ↦ if i = 0 ∧ j = 2 then -1 else if i = j then 1 else 0 := by rfl
@[simp, grind =] theorem signPatternMatrix₁_apply (i j : Fin 3) :
    signPatternMatrix₁ i j = if i = 0 ∧ j = 2 then -1 else if i = j then 1 else 0 := by rfl
/-- Second $3 \times 3$ unimodular monomial polyhedron benchmark matrix. -/
def signPatternMatrix₂ : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of fun i j ↦ if i = j then 1
    else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) then -1 else if i = 0 ∧ j = 2 then 1 else 0
theorem signPatternMatrix₂_def : signPatternMatrix₂ = Matrix.of fun i j ↦ if i = j then 1
      else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) then -1 else if i = 0 ∧ j = 2 then 1 else 0 := by
  rfl
@[simp, grind =] theorem signPatternMatrix₂_apply (i j : Fin 3) : signPatternMatrix₂ i j =
    if i = j then 1 else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) then -1
    else if i = 0 ∧ j = 2 then 1 else 0 := by rfl
/-- `signPatternMatrix₁` has determinant $1$. -/
theorem det_signPatternMatrix₁ : signPatternMatrix₁.det = 1 := by
  have htri : signPatternMatrix₁.IsUpperTriangular := fun i j hji ↦ by
    fin_cases i <;> fin_cases j <;> simp_all
  rw [Matrix.det_of_isUpperTriangular htri]; decide
/-- `signPatternMatrix₂` has determinant $1$. -/
theorem det_signPatternMatrix₂ : signPatternMatrix₂.det = 1 := by
  have htri : signPatternMatrix₂.IsUpperTriangular := fun i j hji ↦ by
    fin_cases i <;> fin_cases j <;> simp_all
  rw [Matrix.det_of_isUpperTriangular htri]; decide
private noncomputable def signPatternWitness : EuclideanSpace ℂ (Fin 3) :=
  WithLp.toLp 2 fun k ↦ if k = 0 then (1 / 8 : ℂ) else if k = 1 then (1 / 4 : ℂ) else (1 / 2 : ℂ)
private lemma norm_signPatternWitness : ‖signPatternWitness 0‖ = 1 / 8 ∧
    ‖signPatternWitness 1‖ = 1 / 4 ∧ ‖signPatternWitness 2‖ = 1 / 2 := by
  refine ⟨?_, ?_, ?_⟩
  · change ‖(1 / 8 : ℂ)‖ = 1 / 8; norm_num
  · change ‖(1 / 4 : ℂ)‖ = 1 / 4; norm_num
  · change ‖(1 / 2 : ℂ)‖ = 1 / 2; norm_num
private lemma signPatternWitness_coord_ne_zero (k : Fin 3) : signPatternWitness k ≠ 0 := by
  obtain ⟨hw0, hw1, hw2⟩ := norm_signPatternWitness
  rw [← norm_pos_iff]; fin_cases k <;> (dsimp; linarith)
/-- `signPatternMatrix₁` defines a bounded three-dimensional monomial polyhedron. -/
theorem isMonomialPolyhedronMatrix_signPatternMatrix₁ :
    IsMonomialPolyhedronMatrix signPatternMatrix₁ := by
  obtain ⟨hw0, hw1, hw2⟩ := norm_signPatternWitness
  refine isMonomialPolyhedronMatrix_of_nonempty_of_subset_unitPolydisc ⟨signPatternWitness, ?_⟩ ?_
  · rw [mem_monomialPolyhedron_iff]
    refine ⟨fun _ k _ ↦ signPatternWitness_coord_ne_zero k, fun j ↦ ?_⟩
    fin_cases j <;> (rw [Fin.prod_univ_three, hw0, hw1, hw2]; norm_num)
  · intro z hz; rw [mem_monomialPolyhedron_iff] at hz; rw [mem_unitPolydisc_iff]
    have hz2_pos : 0 < ‖z 2‖ := norm_pos_iff.mpr (hz.1 0 2 (by decide))
    have hr0 : ‖z 0‖ * ‖z 2‖⁻¹ < 1 := by simpa [Fin.prod_univ_three] using hz.2 0
    have hr1 : ‖z 1‖ < 1 := by simpa [Fin.prod_univ_three] using hz.2 1
    have hr2 : ‖z 2‖ < 1 := by simpa [Fin.prod_univ_three] using hz.2 2
    have hz0_lt : ‖z 0‖ < ‖z 2‖ := by simpa using (mul_inv_lt_iff₀ hz2_pos).mp hr0
    intro k; fin_cases k; exacts [hz0_lt.trans hr2, hr1, hr2]
/-- `signPatternMatrix₂` defines a bounded three-dimensional monomial polyhedron. -/
theorem isMonomialPolyhedronMatrix_signPatternMatrix₂ :
    IsMonomialPolyhedronMatrix signPatternMatrix₂ := by
  obtain ⟨hw0, hw1, hw2⟩ := norm_signPatternWitness
  refine isMonomialPolyhedronMatrix_of_nonempty_of_subset_unitPolydisc ⟨signPatternWitness, ?_⟩ ?_
  · rw [mem_monomialPolyhedron_iff]
    refine ⟨fun _ k _ ↦ signPatternWitness_coord_ne_zero k, fun j ↦ ?_⟩
    fin_cases j <;> (rw [Fin.prod_univ_three, hw0, hw1, hw2]; norm_num)
  · intro z hz; rw [mem_monomialPolyhedron_iff] at hz; rw [mem_unitPolydisc_iff]
    have hz1_pos : 0 < ‖z 1‖ := norm_pos_iff.mpr (hz.1 0 1 (by decide))
    have hz2_pos : 0 < ‖z 2‖ := norm_pos_iff.mpr (hz.1 1 2 (by decide))
    have hr0 : ‖z 0‖ * ‖z 1‖⁻¹ * ‖z 2‖ < 1 := by simpa [Fin.prod_univ_three] using hz.2 0
    have hr1 : ‖z 1‖ * ‖z 2‖⁻¹ < 1 := by simpa [Fin.prod_univ_three] using hz.2 1
    have hr2 : ‖z 2‖ < 1 := by simpa [Fin.prod_univ_three] using hz.2 2
    have hz1_lt : ‖z 1‖ < ‖z 2‖ := by simpa using (mul_inv_lt_iff₀ hz2_pos).mp hr1
    have hz0_mul : ‖z 0‖ * ‖z 2‖ < ‖z 1‖ := by
      have h' : ‖z 0‖ * ‖z 2‖ * ‖z 1‖⁻¹ < 1 := by linarith
      simpa using (mul_inv_lt_iff₀ hz1_pos).mp h'
    have hz0_lt : ‖z 0‖ < 1 := by nlinarith
    intro k; fin_cases k; exacts [hz0_lt, hz1_lt.trans hr2, hr2]
/-- `signPatternMatrix₁` and `signPatternMatrix₂` have opposite strict signs in entry $(0, 2)$. -/
theorem signPatternMatrix₁_zero_two_lt_zero_and_signPatternMatrix₂_zero_two_pos :
    signPatternMatrix₁ 0 2 < 0 ∧ 0 < signPatternMatrix₂ 0 2 := by decide

end SignPatternBenchmarks

/-! ### 4. Signature-$1$ domains $\mathcal{H}_k$ -/

section SignatureOne

/-- The signature-$1$ domain
$\mathcal{H}_k = \{z \in \mathbb{D}^n : \|z_0\|^{k_0} < \prod_{j \neq 0} \|z_j\|^{k_j}\}$. -/
def signatureOneDomain {n : ℕ} [NeZero n] (k : Fin n → ℕ) : Set (EuclideanSpace ℂ (Fin n)) :=
  {z ∈ unitPolydisc n | ‖z 0‖ ^ k 0 < ∏ j ∈ Finset.univ.erase 0, ‖z j‖ ^ k j}
theorem signatureOneDomain_def {n : ℕ} [NeZero n] (k : Fin n → ℕ) : signatureOneDomain k =
    {z ∈ unitPolydisc n | ‖z 0‖ ^ k 0 < ∏ j ∈ Finset.univ.erase 0, ‖z j‖ ^ k j} := by rfl
@[simp, grind =] theorem mem_signatureOneDomain_iff {n : ℕ} [NeZero n] {k : Fin n → ℕ}
    {z : EuclideanSpace ℂ (Fin n)} : z ∈ signatureOneDomain k ↔
      z ∈ unitPolydisc n ∧ ‖z 0‖ ^ k 0 < ∏ j ∈ Finset.univ.erase 0, ‖z j‖ ^ k j := by rfl
/-- Defining matrix $B \in \mathbb{Z}^{n \times n}$ of $\mathcal{H}_k$. -/
def signatureOneMatrix {n : ℕ} [NeZero n] (k : Fin n → ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then (k 0 : ℤ) else -(k j : ℤ)) else (if i = j then 1 else 0)
theorem signatureOneMatrix_def {n : ℕ} [NeZero n] (k : Fin n → ℕ) : signatureOneMatrix k =
    Matrix.of fun i j ↦ if i = 0 then (if j = 0 then (k 0 : ℤ) else -(k j : ℤ))
      else (if i = j then 1 else 0) := by rfl
@[simp, grind =]
theorem signatureOneMatrix_apply {n : ℕ} [NeZero n] (k : Fin n → ℕ) (i j : Fin n) :
    signatureOneMatrix k i j = if i = 0 then (if j = 0 then (k 0 : ℤ) else -(k j : ℤ))
      else (if i = j then 1 else 0) := by rfl
/-- Least common multiple $K = \mathrm{lcm}(k_0, \dots, k_{n-1}) \in \mathbb{N}$. -/
def signatureOneLcm {n : ℕ} (k : Fin n → ℕ) : ℕ := Finset.univ.lcm k
theorem signatureOneLcm_def {n : ℕ} (k : Fin n → ℕ) : signatureOneLcm k = Finset.univ.lcm k := by
  rfl
/-- Dual exponent $\ell_a = K / k_a \in \mathbb{N}$ for $\mathcal{H}_k$. -/
def signatureOneDual {n : ℕ} (k : Fin n → ℕ) (a : Fin n) : ℕ := signatureOneLcm k / k a
theorem signatureOneDual_def {n : ℕ} (k : Fin n → ℕ) (a : Fin n) :
    signatureOneDual k a = signatureOneLcm k / k a := by rfl
/-- Numerator coefficient $E(\nu)$ for the signature-$1$ domain $\mathcal{H}_k$. -/
def signatureOneCoeff {n : ℕ} [NeZero n] (k : Fin n → ℕ) (ν : Fin n → ℕ) : ℤ :=
  triangleWeight (signatureOneLcm k : ℤ)
      (2 * (signatureOneLcm k : ℤ) - (signatureOneDual k 0 : ℤ) * ((ν 0 : ℤ) + 1) - 1) *
    ∏ j ∈ Finset.univ.erase 0, triangleWeight (signatureOneDual k j : ℤ)
      ((signatureOneDual k j : ℤ) * ((ν j : ℤ) + 1) +
        (signatureOneDual k 0 : ℤ) * ((ν 0 : ℤ) + 1) - 2 * (signatureOneLcm k : ℤ) - 1)
theorem signatureOneCoeff_def {n : ℕ} [NeZero n] (k : Fin n → ℕ) (ν : Fin n → ℕ) :
    signatureOneCoeff k ν = triangleWeight (signatureOneLcm k : ℤ)
        (2 * (signatureOneLcm k : ℤ) - (signatureOneDual k 0 : ℤ) * ((ν 0 : ℤ) + 1) - 1) *
      ∏ j ∈ Finset.univ.erase 0, triangleWeight (signatureOneDual k j : ℤ)
        ((signatureOneDual k j : ℤ) * ((ν j : ℤ) + 1) +
          (signatureOneDual k 0 : ℤ) * ((ν 0 : ℤ) + 1) - 2 * (signatureOneLcm k : ℤ) - 1) := by rfl
private lemma signatureOneLcm_pos {n : ℕ} {k : Fin n → ℕ} (hk_pos : ∀ j, 0 < k j) :
    0 < signatureOneLcm k :=
  Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr fun j _ ↦ (hk_pos j).ne')
private lemma signatureOneDual_mul_eq {n : ℕ} (k : Fin n → ℕ) (a : Fin n) :
    signatureOneDual k a * k a = signatureOneLcm k :=
  Nat.div_mul_cancel (Finset.dvd_lcm (Finset.mem_univ a))
/-- When all $k_j > 0$, every dual exponent $\ell_a = K / k_a$ is strictly positive. -/
theorem signatureOneDual_pos {n : ℕ} {k : Fin n → ℕ} (hk_pos : ∀ j, 0 < k j) (a : Fin n) :
    0 < signatureOneDual k a := by
  have hmul := signatureOneDual_mul_eq k a; have hK := signatureOneLcm_pos hk_pos
  by_contra h0; rw [Nat.eq_zero_of_not_pos h0, zero_mul] at hmul; omega
private lemma matrixNegPart_signatureOneMatrix {n : ℕ} [NeZero n] (k : Fin n → ℕ) (i j : Fin n) :
    matrixNegPart (signatureOneMatrix k) i j = if i = 0 ∧ j ≠ 0 then k j else 0 := by
  rw [matrixNegPart_apply, signatureOneMatrix_apply]
  by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> by_cases hij : i = j <;> simp [hi, hj, hij]
private lemma matrixPosPart_signatureOneMatrix {n : ℕ} [NeZero n] (k : Fin n → ℕ) (i j : Fin n) :
    matrixPosPart (signatureOneMatrix k) i j =
      if i = 0 then (if j = 0 then k 0 else 0) else (if i = j then 1 else 0) := by
  rw [matrixPosPart_apply, signatureOneMatrix_apply]
  by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> by_cases hij : i = j <;> simp [hi, hj, hij]
/-- For positive exponents $k_j > 0$, `monomialPolyhedron (signatureOneMatrix k)` is
`signatureOneDomain k`. -/
theorem monomialPolyhedron_signatureOneMatrix {n : ℕ} [NeZero n] {k : Fin n → ℕ}
    (hk_pos : ∀ j, 0 < k j) : monomialPolyhedron (signatureOneMatrix k) = signatureOneDomain k := by
  ext z; rw [mem_monomialPolyhedron_iff, mem_signatureOneDomain_iff, mem_unitPolydisc_iff]
  have hrow_ne_zero (i : Fin n) (hi : i ≠ 0) :
      (∏ m : Fin n, ‖z m‖ ^ (signatureOneMatrix k i m)) = ‖z i‖ := by
    rw [Finset.prod_eq_single i]
    · simp [signatureOneMatrix_apply, hi]
    · intro m _ hmi; simp [signatureOneMatrix_apply, hi, Ne.symm hmi]
    · intro hmem; exact (hmem (Finset.mem_univ i)).elim
  have hrow_zero : (∏ m : Fin n, ‖z m‖ ^ (signatureOneMatrix k 0 m)) =
      (‖z 0‖ ^ k 0) * (∏ j ∈ Finset.univ.erase 0, ‖z j‖ ^ k j)⁻¹ := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (0 : Fin n)),
      signatureOneMatrix_apply]
    simp only [↓reduceIte, zpow_natCast, ← Finset.prod_inv_distrib]
    congr 1; refine Finset.prod_congr rfl fun j hj ↦ ?_; rw [signatureOneMatrix_apply]
    simp only [Finset.ne_of_mem_erase hj, ↓reduceIte, zpow_neg, zpow_natCast]
  constructor
  · rintro ⟨hz_ne, hz_prod⟩
    have hprod_pos : 0 < ∏ j ∈ Finset.univ.erase 0, ‖z j‖ ^ k j :=
      Finset.prod_pos fun j hj ↦ pow_pos (norm_pos_iff.mpr (hz_ne 0 j
        (by simp [signatureOneMatrix_apply, Finset.ne_of_mem_erase hj, hk_pos j]))) (k j)
    have hineq0 : ‖z 0‖ ^ k 0 < ∏ j ∈ Finset.univ.erase 0, ‖z j‖ ^ k j := by
      have h0 := hz_prod 0; rw [hrow_zero] at h0; simpa using (mul_inv_lt_iff₀ hprod_pos).mp h0
    have hlt1_erase (j : Fin n) (hj : j ≠ 0) : ‖z j‖ < 1 := by
      have h := hz_prod j; rwa [hrow_ne_zero j hj] at h
    have hprod_le_one : (∏ j ∈ Finset.univ.erase 0, ‖z j‖ ^ k j) ≤ 1 :=
      prod_real_le_one _ (fun _ _ ↦ pow_nonneg (norm_nonneg _) _) fun j hj ↦
        pow_le_one₀ (norm_nonneg _) (hlt1_erase j (Finset.ne_of_mem_erase hj)).le
    refine ⟨fun j ↦ ?_, hineq0⟩; by_cases hj : j = 0
    · subst hj
      exact lt_of_pow_lt_pow_left₀ (k 0) zero_le_one (by simpa using hineq0.trans_le hprod_le_one)
    · exact hlt1_erase j hj
  · rintro ⟨hz_unit, hineq0⟩
    have hprod_pos : 0 < ∏ j ∈ Finset.univ.erase 0, ‖z j‖ ^ k j :=
      lt_of_le_of_lt (pow_nonneg (norm_nonneg _) _) hineq0
    refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · rw [signatureOneMatrix_apply] at hij
      split_ifs at hij with hi0 hj0 <;> [omega; skip; omega; omega]
      intro hzj; have hp0 : (∏ m ∈ Finset.univ.erase 0, ‖z m‖ ^ k m) = 0 :=
        Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hj0, Finset.mem_univ j⟩)
          (by rw [hzj, norm_zero, zero_pow (hk_pos j).ne'])
      linarith
    · by_cases hi : i = 0
      · subst hi; rw [hrow_zero]; exact (mul_inv_lt_iff₀ hprod_pos).mpr (by simpa using hineq0)
      · rw [hrow_ne_zero i hi]; exact hz_unit i
/-- The determinant of `signatureOneMatrix k` equals $k_0$. -/
theorem det_signatureOneMatrix {n : ℕ} [NeZero n] (k : Fin n → ℕ) :
    (signatureOneMatrix k).det = (k 0 : ℤ) := by
  have htri : (signatureOneMatrix k).IsUpperTriangular := fun i j hji ↦ by
    change j < i at hji
    simp [signatureOneMatrix_apply, (show i ≠ 0 from fun h ↦ by subst h; simp at hji), hji.ne']
  rw [Matrix.det_of_isUpperTriangular htri,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (0 : Fin n)),
    Finset.prod_eq_one fun i hi ↦ by simp [signatureOneMatrix_apply, Finset.ne_of_mem_erase hi]]
  simp
/-- When $\gcd(k_0, \dots, k_{n-1}) = 1$, every row of `signatureOneMatrix k` has coprime
entries. -/
theorem rowGcd_signatureOneMatrix {n : ℕ} [NeZero n] {k : Fin n → ℕ}
    (hk_gcd : Finset.univ.gcd k = 1) (j : Fin n) : rowGcd (signatureOneMatrix k) j = 1 := by
  rw [rowGcd_def]; by_cases hj : j = 0
  · subst hj
    have habs : (fun m : Fin n ↦ (signatureOneMatrix k 0 m).natAbs) = k := by
      ext m; by_cases hm : m = 0 <;> simp [signatureOneMatrix_apply, hm]
    rw [habs, hk_gcd]
  · simpa [signatureOneMatrix_apply, hj] using (Finset.gcd_dvd (Finset.mem_univ j) :
      (Finset.univ.gcd fun m : Fin n ↦ (signatureOneMatrix k j m).natAbs) ∣ _)
/-- When all $k_j > 0$, `signatureOneMatrix k` defines a bounded monomial polyhedron. -/
theorem isMonomialPolyhedronMatrix_signatureOneMatrix {n : ℕ} [NeZero n] {k : Fin n → ℕ}
    (hk_pos : ∀ j, 0 < k j) : IsMonomialPolyhedronMatrix (signatureOneMatrix k) := by
  refine isMonomialPolyhedronMatrix_of_nonempty_of_subset_unitPolydisc ?_ ?_
  · rw [monomialPolyhedron_signatureOneMatrix hk_pos]
    let z₀ : EuclideanSpace ℂ (Fin n) :=
      WithLp.toLp 2 fun j ↦ if j = 0 then (0 : ℂ) else (1 / 2 : ℂ)
    refine ⟨z₀, mem_unitPolydisc_iff.mpr fun j ↦ ?_, ?_⟩
    · change ‖if j = 0 then (0 : ℂ) else (1 / 2 : ℂ)‖ < 1; by_cases hj : j = 0
      · simp [hj]
      · simp [hj]; norm_num
    · have hz0 : ‖z₀ 0‖ ^ k 0 = 0 := by
        change ‖(0 : ℂ)‖ ^ k 0 = 0; rw [norm_zero, zero_pow (hk_pos 0).ne']
      rw [hz0]; refine Finset.prod_pos fun j hj ↦ pow_pos ?_ (k j)
      change 0 < ‖if j = 0 then (0 : ℂ) else (1 / 2 : ℂ)‖; simp [Finset.ne_of_mem_erase hj]
  · rw [monomialPolyhedron_signatureOneMatrix hk_pos]; exact fun _ hz ↦ hz.1
/-- Denominator polynomial identity for `signatureOneMatrix k`. -/
theorem aeval_monomialDenominatorPoly_signatureOneMatrix {n : ℕ} [NeZero n] (k : Fin n → ℕ)
    (t : EuclideanSpace ℂ (Fin n)) :
    MvPolynomial.aeval t (monomialDenominatorPoly (signatureOneMatrix k)) =
      (∏ j ∈ Finset.univ.erase 0, t j ^ k j - t 0 ^ k 0) ^ 2 *
        ∏ j ∈ Finset.univ.erase 0, (1 - t j) ^ 2 := by
  rw [aeval_monomialDenominatorPoly,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (0 : Fin n))]
  congr 1
  · congr 2
    · rw [vecPow_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (0 : Fin n)),
        matrixNegPart_signatureOneMatrix]
      simp only [ne_eq, not_true_eq_false, and_false, ↓reduceIte, pow_zero, one_mul]
      exact Finset.prod_congr rfl fun j hj ↦ by
        rw [matrixNegPart_signatureOneMatrix]; simp [Finset.ne_of_mem_erase hj]
    · rw [vecPow_eq_pow_single t 0 fun j hj0 ↦ by rw [matrixPosPart_signatureOneMatrix]; simp [hj0],
        matrixPosPart_signatureOneMatrix]; simp
  · refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hi0 : i ≠ 0 := Finset.ne_of_mem_erase hi; congr 2
    · rw [vecPow_def]
      exact Finset.prod_eq_one (f := fun m ↦ t m ^ matrixNegPart (signatureOneMatrix k) i m)
        fun m _ ↦ by rw [matrixNegPart_signatureOneMatrix]; simp [hi0]
    · rw [vecPow_eq_pow_single t i fun m hmi ↦ by
          rw [matrixPosPart_signatureOneMatrix]; simp [hi0, Ne.symm hmi],
        matrixPosPart_signatureOneMatrix]; simp [hi0]
private lemma adjugate_signatureOneMatrix {n : ℕ} [NeZero n] {k : Fin n → ℕ} (hk0 : 0 < k 0) :
    Matrix.adjugate (signatureOneMatrix k) = Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then 1 else (k j : ℤ)) else (if i = j then (k 0 : ℤ) else 0) := by
  refine adjugate_eq_of_mul_eq_det (by rw [det_signatureOneMatrix]; omega) ?_
  ext r c; rw [Matrix.mul_apply, det_signatureOneMatrix]; by_cases hr0 : r = 0
  · subst hr0; by_cases hc0 : c = 0
    · subst hc0; rw [Finset.sum_eq_single (0 : Fin n)]
      · simp
      · intro m _ hm0; simp [hm0]
      · intro hmem; exact (hmem (Finset.mem_univ 0)).elim
    · rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin n)),
        Finset.sum_eq_single c]
      · simp only [signatureOneMatrix_apply, Matrix.of_apply, ↓reduceIte, hc0, Matrix.smul_apply,
          Matrix.one_apply, Ne.symm hc0, smul_zero]; ring
      · intro m hm hmc; simp [Finset.ne_of_mem_erase hm, hmc]
      · intro hmem; exact (hmem (Finset.mem_erase.mpr ⟨hc0, Finset.mem_univ c⟩)).elim
  · rw [Finset.sum_eq_single r]
    · by_cases hrc : r = c
      · subst c; simp [signatureOneMatrix_apply, hr0]
      · simp [signatureOneMatrix_apply, hr0, hrc]
    · intro m _ hmr; simp [signatureOneMatrix_apply, hr0, Ne.symm hmr]
    · intro hmem; exact (hmem (Finset.mem_univ r)).elim
/-- Coefficient identity relating $C_B(\nu)$ and `signatureOneCoeff k ν`. -/
theorem signatureOne_coeff_eq {n : ℕ} [NeZero n] {k : Fin n → ℕ} (hk_pos : ∀ j, 0 < k j)
    (ν : Fin n → ℕ) : (∏ a : Fin n, (signatureOneDual k a : ℤ)) *
      monomialKernelCoeff (signatureOneMatrix k) (fun i ↦ (ν i : ℤ)) =
      (k 0 : ℤ) ^ (n - 1) * signatureOneCoeff k ν := by
  have hℓ_pos (a : Fin n) : 1 ≤ (signatureOneDual k a : ℤ) :=
    Nat.one_le_cast.mpr (signatureOneDual_pos hk_pos a)
  have hk_int_pos (a : Fin n) : 1 ≤ (k a : ℤ) := Nat.one_le_cast.mpr (hk_pos a)
  have hℓk (a : Fin n) : (signatureOneDual k a : ℤ) * (k a : ℤ) = (signatureOneLcm k : ℤ) := by
    exact_mod_cast signatureOneDual_mul_eq k a
  let colNeg : Fin n → ℤ := fun m ↦ ∑ i : Fin n, (matrixNegPart (signatureOneMatrix k) i m : ℤ)
  have hcol_neg (m : Fin n) : colNeg m = if m = 0 then 0 else (k m : ℤ) := by
    dsimp only [colNeg]; rw [Finset.sum_eq_single (0 : Fin n)]
    · rw [matrixNegPart_signatureOneMatrix]; by_cases hm0 : m = 0 <;> simp [hm0]
    · intro i _ hi0; rw [matrixNegPart_signatureOneMatrix]; simp [hi0]
    · intro hmem; exact (hmem (Finset.mem_univ 0)).elim
  have hadj := adjugate_signatureOneMatrix (hk_pos 0)
  let rawArg : Fin n → ℤ := fun j ↦
    ((ν 0 : ℤ) + 1) * (k j : ℤ) + ((ν j : ℤ) - 2 * (k j : ℤ) + 1) * (k 0 : ℤ) - 1
  let dualArg : Fin n → ℤ := fun j ↦ (signatureOneDual k j : ℤ) * ((ν j : ℤ) + 1) +
      (signatureOneDual k 0 : ℤ) * ((ν 0 : ℤ) + 1) - 2 * (signatureOneLcm k : ℤ) - 1
  have hCB : monomialKernelCoeff (signatureOneMatrix k) (fun i ↦ (ν i : ℤ)) =
      triangleWeight (k 0 : ℤ) (ν 0 : ℤ) *
        ∏ j ∈ Finset.univ.erase 0, triangleWeight (k 0 : ℤ) (rawArg j) := by
    rw [monomialKernelCoeff_def, det_signatureOneMatrix,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (0 : Fin n))]; congr 1
    · congr 1
      change (∑ m : Fin n, ((ν m : ℤ) - 2 * colNeg m + 1) *
        Matrix.adjugate (signatureOneMatrix k) m 0) - 1 = (ν 0 : ℤ)
      rw [Finset.sum_eq_single (0 : Fin n)]
      · rw [hcol_neg 0, hadj]; simp
      · intro m _ hm0; rw [hadj]; simp [hm0]
      · intro hmem; exact (hmem (Finset.mem_univ 0)).elim
    · refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hj0 : j ≠ 0 := Finset.ne_of_mem_erase hj; congr 1
      change (∑ m : Fin n, ((ν m : ℤ) - 2 * colNeg m + 1) *
        Matrix.adjugate (signatureOneMatrix k) m j) - 1 = rawArg j
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin n)),
        Finset.sum_eq_single_of_mem j hj fun m hm hmj ↦ by
          rw [hadj]; simp [Finset.ne_of_mem_erase hm, hmj],
        hcol_neg 0, hcol_neg j, hadj]; simp only [Matrix.of_apply, ↓reduceIte, hj0, rawArg]; ring
  have hfac0 : (signatureOneDual k 0 : ℤ) * triangleWeight (k 0 : ℤ) (ν 0 : ℤ) =
      triangleWeight (signatureOneLcm k : ℤ)
        (2 * (signatureOneLcm k : ℤ) - (signatureOneDual k 0 : ℤ) * ((ν 0 : ℤ) + 1) - 1) := by
    rw [← triangleWeight_mul (hk_int_pos 0) (hℓ_pos 0), mul_comm (k 0 : ℤ), hℓk 0,
      ← triangleWeight_two_mul_sub_two_sub (Nat.one_le_cast.mpr (signatureOneLcm_pos hk_pos))]
    congr 1; ring
  have hfac_erase (j : Fin n) : (signatureOneDual k 0 : ℤ) * triangleWeight (k 0 : ℤ) (rawArg j) =
      (k j : ℤ) * triangleWeight (signatureOneDual k j : ℤ) (dualArg j) := by
    rw [← triangleWeight_mul (hk_int_pos 0) (hℓ_pos 0), mul_comm (k 0 : ℤ), hℓk 0,
      ← triangleWeight_mul (hℓ_pos j) (hk_int_pos j), hℓk j]; congr 1; dsimp only [rawArg, dualArg]
    calc (signatureOneDual k 0 : ℤ) * (((ν 0 : ℤ) + 1) * (k j : ℤ) +
            ((ν j : ℤ) - 2 * (k j : ℤ) + 1) * (k 0 : ℤ) - 1 + 1) - 1
        = (signatureOneDual k 0 : ℤ) * (k j : ℤ) * ((ν 0 : ℤ) + 1) +
            ((signatureOneDual k 0 : ℤ) * (k 0 : ℤ)) * ((ν j : ℤ) + 1 - 2 * (k j : ℤ)) - 1 := by
            ring
      _ = (signatureOneDual k 0 : ℤ) * (k j : ℤ) * ((ν 0 : ℤ) + 1) +
            ((signatureOneLcm k : ℤ) * ((ν j : ℤ) + 1) -
              2 * (signatureOneLcm k : ℤ) * (k j : ℤ)) - 1 := by rw [hℓk 0]; ring
      _ = (k j : ℤ) * ((signatureOneDual k j : ℤ) * ((ν j : ℤ) + 1) +
            (signatureOneDual k 0 : ℤ) * ((ν 0 : ℤ) + 1) -
            2 * (signatureOneLcm k : ℤ) - 1 + 1) - 1 := by nth_rw 1 [← hℓk j]; ring
  have hconj : (signatureOneDual k 0 : ℤ) ^ n *
        monomialKernelCoeff (signatureOneMatrix k) (fun i ↦ (ν i : ℤ)) =
      (∏ j ∈ Finset.univ.erase 0, (k j : ℤ)) * signatureOneCoeff k ν := by
    have hprod_erase : (signatureOneDual k 0 : ℤ) ^ (n - 1) *
          (∏ j ∈ Finset.univ.erase 0, triangleWeight (k 0 : ℤ) (rawArg j)) =
        (∏ j ∈ Finset.univ.erase 0, (k j : ℤ)) *
          ∏ j ∈ Finset.univ.erase 0, triangleWeight (signatureOneDual k j : ℤ) (dualArg j) := by
      rw [show (signatureOneDual k 0 : ℤ) ^ (n - 1) =
          ∏ _j ∈ Finset.univ.erase (0 : Fin n), (signatureOneDual k 0 : ℤ) by
        rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_fin],
        ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j _ ↦ hfac_erase j
    rw [pow_eq_mul_pow_pred _ (NeZero.pos n), hCB,
      show ((signatureOneDual k 0 : ℤ) * (signatureOneDual k 0 : ℤ) ^ (n - 1)) *
          (triangleWeight (k 0 : ℤ) (ν 0 : ℤ) *
            ∏ j ∈ Finset.univ.erase 0, triangleWeight (k 0 : ℤ) (rawArg j)) =
        ((signatureOneDual k 0 : ℤ) * triangleWeight (k 0 : ℤ) (ν 0 : ℤ)) *
          ((signatureOneDual k 0 : ℤ) ^ (n - 1) *
            ∏ j ∈ Finset.univ.erase 0, triangleWeight (k 0 : ℤ) (rawArg j)) by ring,
      hfac0, hprod_erase, signatureOneCoeff_def]; dsimp only [dualArg]; ring
  have hL_rel : (∏ a : Fin n, (signatureOneDual k a : ℤ)) *
        (∏ j ∈ Finset.univ.erase 0, (k j : ℤ)) =
      (k 0 : ℤ) ^ (n - 1) * (signatureOneDual k 0 : ℤ) ^ n := by
    have hfull : (∏ a : Fin n, (signatureOneDual k a : ℤ)) * (∏ a : Fin n, (k a : ℤ)) =
        (signatureOneLcm k : ℤ) ^ n := by rw [← Finset.prod_mul_distrib]; simp_rw [hℓk]; simp
    rw [← Finset.mul_prod_erase Finset.univ (fun a : Fin n ↦ (k a : ℤ)) (Finset.mem_univ 0),
      ← hℓk 0, mul_pow, pow_eq_mul_pow_pred (k 0 : ℤ) (NeZero.pos n)] at hfull
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (hk_pos 0).ne') (by linarith)
  apply mul_left_cancel₀
    (Finset.prod_ne_zero_iff.mpr fun j _ ↦ Nat.cast_ne_zero.mpr (hk_pos j).ne')
  calc (∏ j ∈ Finset.univ.erase 0, (k j : ℤ)) * ((∏ a : Fin n, (signatureOneDual k a : ℤ)) *
          monomialKernelCoeff (signatureOneMatrix k) (fun i ↦ (ν i : ℤ)))
      = ((∏ a : Fin n, (signatureOneDual k a : ℤ)) * (∏ j ∈ Finset.univ.erase 0, (k j : ℤ))) *
          monomialKernelCoeff (signatureOneMatrix k) (fun i ↦ (ν i : ℤ)) := by ring
    _ = (k 0 : ℤ) ^ (n - 1) * ((signatureOneDual k 0 : ℤ) ^ n *
          monomialKernelCoeff (signatureOneMatrix k) (fun i ↦ (ν i : ℤ))) := by rw [hL_rel]; ring
    _ = (∏ j ∈ Finset.univ.erase 0, (k j : ℤ)) * ((k 0 : ℤ) ^ (n - 1) * signatureOneCoeff k ν) := by
          rw [hconj]; ring
/-- Finitely supported $\mathbb{N}^n$-series representation for `signatureOneMatrix k`. -/
theorem hasSum_signatureOneCoeff {n : ℕ} [NeZero n] {k : Fin n → ℕ}
    (hk_pos : ∀ j, 0 < k j) (t : EuclideanSpace ℂ (Fin n)) :
    HasSum (fun ν : Fin n → ℕ ↦ (signatureOneCoeff k ν : ℂ) * vecPow t ν)
      (((∏ a : Fin n, (signatureOneDual k a : ℂ)) / (k 0 : ℂ) ^ (n - 1)) *
        MvPolynomial.aeval t (monomialNumeratorPoly (signatureOneMatrix k))) := by
  have hdet_pos : 0 < (signatureOneMatrix k).det := by
    rw [det_signatureOneMatrix]; exact_mod_cast hk_pos 0
  have hk0_ne : (k 0 : ℂ) ^ (n - 1) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (hk_pos 0).ne')
  refine ((hasSum_monomialKernelCoeff_nat hdet_pos t).mul_left
    ((∏ a : Fin n, (signatureOneDual k a : ℂ)) / (k 0 : ℂ) ^ (n - 1))).congr_fun fun ν ↦ ?_
  have hcoeff : ((∏ a : Fin n, (signatureOneDual k a : ℂ)) *
      (monomialKernelCoeff (signatureOneMatrix k) (fun i ↦ (ν i : ℤ)) : ℂ)) =
      (k 0 : ℂ) ^ (n - 1) * (signatureOneCoeff k ν : ℂ) := by
    exact_mod_cast signatureOne_coeff_eq hk_pos ν
  symm
  calc ((∏ a : Fin n, (signatureOneDual k a : ℂ)) / (k 0 : ℂ) ^ (n - 1)) *
        ((monomialKernelCoeff (signatureOneMatrix k) (fun i ↦ (ν i : ℤ)) : ℂ) * vecPow t ν)
      = (((∏ a : Fin n, (signatureOneDual k a : ℂ)) *
          (monomialKernelCoeff (signatureOneMatrix k) (fun i ↦ (ν i : ℤ)) : ℂ)) /
          (k 0 : ℂ) ^ (n - 1)) * vecPow t ν := by ring
    _ = (signatureOneCoeff k ν : ℂ) * vecPow t ν := by rw [hcoeff, mul_div_cancel_left₀ _ hk0_ne]
/-- `tsum` form of the signature-$1$ numerator identity. -/
theorem tsum_signatureOneCoeff {n : ℕ} [NeZero n] {k : Fin n → ℕ}
    (hk_pos : ∀ j, 0 < k j) (t : EuclideanSpace ℂ (Fin n)) :
    (∑' ν : Fin n → ℕ, (signatureOneCoeff k ν : ℂ) * vecPow t ν) =
      ((∏ a : Fin n, (signatureOneDual k a : ℂ)) / (k 0 : ℂ) ^ (n - 1)) *
        MvPolynomial.aeval t (monomialNumeratorPoly (signatureOneMatrix k)) :=
  (hasSum_signatureOneCoeff hk_pos t).tsum_eq
end SignatureOne

end Papers.arxiv_2308_05834
