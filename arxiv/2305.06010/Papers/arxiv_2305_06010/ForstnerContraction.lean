/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jintao Sun, Michael Cantoni, "On
   receding-horizon approximation in time-varying optimal control", arXiv:2305.06010 (v2),
   https://arxiv.org/abs/2305.06010. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.ForstnerDistance
public import PaperLib.Analysis.Matrix.HermitianRayleigh
public import PaperLib.Optimization.Control.Riccati.Basic
public import Papers.arxiv_2305_06010.Prelims

import PaperLib.Analysis.Convex.Majorization
import PaperLib.Analysis.Matrix.Loewner.Basic
import PaperLib.Analysis.Matrix.Loewner.PowerConvexity
import PaperLib.Analysis.Matrix.SingularValueRearrangement
import PaperLib.Analysis.Matrix.WeightedGeometricMean
import PaperLib.Analysis.Convex.SchurConvex.Basic
import PaperLib.LinearAlgebra.Matrix.Woodbury
import PaperLib.Optimization.Conic.SymmFrobenius
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Förstner Metric Triangle Inequality, Shift Contraction, and Riccati Contraction

Proves the geometric foundations needed for Section 6 (`lemma:contraction`, `root.tex:1581-1594`)
and Sections 5–6 (`theorem:regret_T`):

1. `forstnerDist_triangle`: the triangle inequality
   `forstnerDist A C ≤ forstnerDist A B + forstnerDist B C` on `PosDef` real matrices,
   proved via singular-value log-majorization and Schur-convexity of `∑ i, (log λ_i)²`.
2. `forstnerDist_one_add_le` and `forstnerDist_add_posDef_le`: translation contraction along
   the matrix geometric mean geodesic:
   `forstnerDist (1 + X) (1 + Y) ≤ (c / (c + 1)) * forstnerDist X Y` when `0 < X, Y ≤ c • 1`.
3. `riccatiStep_forstnerDist_le`: general strict contraction of the discrete Riccati operator
   `riccatiStep A B Q R` with rate `ζ / (ζ + ε) < 1` (`lemma:contraction` in `root.tex:1581-1594`).
-/

public section

noncomputable section

open Filter
open scoped MatrixOrder Topology

namespace Papers.arxiv_2305_06010

open Matrix

section TriangleInequality

private lemma det_eq_prod_eigenvalues₀ {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    A.det = ∏ i : Fin (Fintype.card ι), hA.isHermitian.eigenvalues₀ i := by
  let U : Matrix ι ι ℝ := hA.isHermitian.eigenvectorUnitary
  let d : ι → ℝ := hA.isHermitian.eigenvalues
  have hspec : A = U * diagonal d * Uᴴ := by
    simpa [U, d, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using
      hA.isHermitian.spectral_theorem
  have hUU : (U * Uᴴ).det = 1 := by
    have h1 : U * Uᴴ = 1 := by
      simpa [U, star_eq_conjTranspose] using
        Unitary.coe_mul_star_self hA.isHermitian.eigenvectorUnitary
    rw [h1, det_one]
  have hdetA : A.det = ∏ i : ι, d i := by
    rw [hspec, det_mul, det_mul, mul_right_comm, ← det_mul, hUU, one_mul, det_diagonal]
  rw [hdetA]
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  refine (Fintype.prod_equiv e _ _ fun i ↦ ?_).symm
  exact (hA.isHermitian.eigenvalues_apply_equivOfCardEq i).symm

private lemma forstnerDistSq_inv_right_eq_sum_sq_log_eigenvalues₀ {ι : Type*} [Fintype ι]
    [DecidableEq ι] {P : Matrix ι ι ℝ} (hP : P.PosDef) :
    forstnerDistSq P 1 =
      ∑ i : Fin (Fintype.card ι), (Real.log (hP.isHermitian.eigenvalues₀ i)) ^ 2 := by
  rw [forstnerDistSq_comm hP PosDef.one, forstnerDistSq_eq_sum_sq_log_eigenvalues₀ PosDef.one hP]
  congr 1
  ext i
  simp only [forstnerMiddle_one_left]

private lemma forstnerDistSq_one_left_eq_sum_sq_log_eigenvalues₀ {ι : Type*} [Fintype ι]
    [DecidableEq ι] {Q : Matrix ι ι ℝ} (hQ : Q.PosDef) :
    forstnerDistSq 1 Q =
      ∑ i : Fin (Fintype.card ι), (Real.log (hQ.isHermitian.eigenvalues₀ i)) ^ 2 := by
  rw [forstnerDistSq_eq_sum_sq_log_eigenvalues₀ PosDef.one hQ]
  congr 1
  ext i
  simp only [forstnerMiddle_one_left]

/-- **Triangle inequality for the Förstner–Moonen Riemannian distance** on positive definite
real matrices: `forstnerDist A C ≤ forstnerDist A B + forstnerDist B C`. -/
theorem forstnerDist_triangle {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B C : Matrix ι ι ℝ} (hA : A.PosDef) (hB : B.PosDef) (hC : C.PosDef) :
    forstnerDist A C ≤ forstnerDist A B + forstnerDist B C := by
  by_cases hne : IsEmpty ι
  · have h0 : ∀ X Y : Matrix ι ι ℝ, X.PosDef → Y.PosDef → forstnerDist X Y = 0 := fun X Y hX hY ↦ by
      rw [forstnerDist_def, forstnerDistSq_eq_sum_sq_log_eigenvalues hX hY,
        Finset.univ_eq_empty, Finset.sum_empty, Real.sqrt_zero]
    rw [h0 A C hA hC, h0 A B hA hB, h0 B C hB hC, add_zero]
  rw [not_isEmpty_iff] at hne
  have hB_inv_sqrt_unit : IsUnit (CFC.sqrt B)⁻¹ :=
    Matrix.isUnit_nonsing_inv_iff.mpr (hB.isStrictlyPositive.isUnit_cfcSqrt B)
  have hB_inv_sqrt_herm : ((CFC.sqrt B)⁻¹).IsHermitian := by
    have hsq : (CFC.sqrt B).IsHermitian :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).isHermitian
    rw [IsHermitian, conjTranspose_nonsing_inv, hsq.eq]
  let P_inv : Matrix ι ι ℝ := forstnerMiddle B A
  let Q : Matrix ι ι ℝ := forstnerMiddle B C
  let P : Matrix ι ι ℝ := P_inv⁻¹
  have hP_inv : P_inv.PosDef := posDef_forstnerMiddle hB hA
  have hP : P.PosDef := hP_inv.inv
  have hQ : Q.PosDef := posDef_forstnerMiddle hB hC
  have hconj : ∀ X Y : Matrix ι ι ℝ, X.PosDef → Y.PosDef →
      forstnerDist (forstnerMiddle B X) (forstnerMiddle B Y) = forstnerDist X Y :=
    fun X Y hX hY ↦ by
      simpa only [forstnerMiddle_def, hB_inv_sqrt_herm.eq] using
        forstnerDist_conj_of_isUnit hX hY hB_inv_sqrt_unit
  have hAB : forstnerDist A B = forstnerDist P 1 := by
    rw [← hconj A B hA hB, forstnerMiddle_self hB]
    change forstnerDist P_inv 1 = forstnerDist P 1
    rw [← forstnerDist_inv hP_inv PosDef.one, inv_one]
  have hBC : forstnerDist B C = forstnerDist 1 Q := by
    rw [← hconj B C hB hC, forstnerMiddle_self hB]
  have hAC : forstnerDist A C = forstnerDist P⁻¹ Q := by
    rw [← hconj A C hA hC]
    have hPP : P⁻¹ = P_inv :=
      Matrix.nonsing_inv_nonsing_inv P_inv ((isUnit_iff_isUnit_det _).mp hP_inv.isUnit)
    rw [hPP]
  rw [hAC, hAB, hBC]
  let N := Fintype.card ι
  let G : Matrix ι ι ℝ := forstnerMiddle P⁻¹ Q
  have hG : G.PosDef := posDef_forstnerMiddle hP.inv hQ
  let M : Matrix ι ι ℝ := CFC.sqrt P * CFC.sqrt Q
  have hM_prod : M * Mᵀ = G := by
    have hQ_herm : (CFC.sqrt Q).IsHermitian :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Q)).isHermitian
    have hQ_tr : (CFC.sqrt Q)ᵀ = CFC.sqrt Q := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using hQ_herm.eq
    have hP_sqrt_inv : (CFC.sqrt P⁻¹)⁻¹ = CFC.sqrt P := by
      have hsqrt_inv : CFC.sqrt P⁻¹ = (CFC.sqrt P)⁻¹ := by
        refine (hP.posSemidef.inv_sqrt).symm
      rw [hsqrt_inv]
      exact Matrix.nonsing_inv_nonsing_inv _
        ((isUnit_iff_isUnit_det _).mp (hP.isStrictlyPositive.isUnit_cfcSqrt P))
    rw [show G = forstnerMiddle P⁻¹ Q from rfl, forstnerMiddle_def, hP_sqrt_inv]
    calc (CFC.sqrt P * CFC.sqrt Q) * (CFC.sqrt P * CFC.sqrt Q)ᵀ
        = CFC.sqrt P * (CFC.sqrt Q * CFC.sqrt Q) * CFC.sqrt P := by
            rw [transpose_mul, hQ_tr,
              show (CFC.sqrt P)ᵀ = CFC.sqrt P by
                simpa only [conjTranspose_eq_transpose_of_trivial] using
                  (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P)).isHermitian.eq]
            simp only [Matrix.mul_assoc]
      _ = CFC.sqrt P * Q * CFC.sqrt P := by
            rw [CFC.sqrt_mul_sqrt_self Q hQ.posSemidef.nonneg]
  let γ : Fin N → ℝ := hG.isHermitian.eigenvalues₀
  let p : Fin N → ℝ := hP.isHermitian.eigenvalues₀
  let q : Fin N → ℝ := hQ.isHermitian.eigenvalues₀
  have hγ_pos : ∀ i, 0 < γ i := fun i ↦ by
    dsimp only [γ]
    rw [← hG.isHermitian.eigenvalues_apply_equivOfCardEq]
    exact hG.eigenvalues_pos _
  have hp_pos : ∀ i, 0 < p i := fun i ↦ by
    dsimp only [p]
    rw [← hP.isHermitian.eigenvalues_apply_equivOfCardEq]
    exact hP.eigenvalues_pos _
  have hq_pos : ∀ i, 0 < q i := fun i ↦ by
    dsimp only [q]
    rw [← hQ.isHermitian.eigenvalues_apply_equivOfCardEq]
    exact hQ.eigenvalues_pos _
  have hlog_γ_anti : Antitone (Real.log ∘ γ) := fun i j hij ↦
    Real.log_le_log (hγ_pos j) (hG.isHermitian.eigenvalues₀_antitone hij)
  have hpq_anti : Antitone (fun i ↦ p i * q i) := fun i j hij ↦
    mul_le_mul (hP.isHermitian.eigenvalues₀_antitone hij)
      (hQ.isHermitian.eigenvalues₀_antitone hij) (hq_pos j).le (hp_pos i).le
  have hlog_pq_anti : Antitone (fun i ↦ Real.log (p i) + Real.log (q i)) := fun i j hij ↦ by
    dsimp only
    rw [← Real.log_mul (hp_pos i).ne' (hq_pos i).ne',
      ← Real.log_mul (hp_pos j).ne' (hq_pos j).ne']
    exact Real.log_le_log (mul_pos (hp_pos j) (hq_pos j)) (hpq_anti hij)
  have hM_logmaj := isLogMajorizedBy_singularValues_mul (CFC.sqrt P) (CFC.sqrt Q) N
  have hγ_eq_sv : ∀ i : Fin N, γ i = (toEuclideanLin M).singularValues (i : ℕ) ^ 2 := fun i ↦ by
    have h1 := hG.posSemidef.singularValues_toEuclideanLin_eq_eigenvalues₀ i
    have hG_eq : (toEuclideanLin G).singularValues (i : ℕ) =
        (toEuclideanLin (M * Mᵀ)).singularValues (i : ℕ) := by rw [hM_prod]
    have h2 : (toEuclideanLin (M * Mᵀ)).singularValues (i : ℕ) =
        (toEuclideanLin M).singularValues (i : ℕ) ^ 2 := by
      have hMT := singularValues_toEuclideanLin_transpose_mul_self Mᵀ i
      rw [transpose_transpose, singularValues_toEuclideanLin_transpose] at hMT
      exact hMT
    dsimp only [γ]
    rw [← h1, hG_eq, h2]
  have hp_eq_sv : ∀ i : Fin N, p i = (toEuclideanLin (CFC.sqrt P)).singularValues (i : ℕ) ^ 2 :=
    fun i ↦ by
      rw [hP.posSemidef.singularValues_cfcSqrt_sq i,
        hP.posSemidef.singularValues_toEuclideanLin_eq_eigenvalues₀ i]
  have hq_eq_sv : ∀ i : Fin N, q i = (toEuclideanLin (CFC.sqrt Q)).singularValues (i : ℕ) ^ 2 :=
    fun i ↦ by
      rw [hQ.posSemidef.singularValues_cfcSqrt_sq i,
        hQ.posSemidef.singularValues_toEuclideanLin_eq_eigenvalues₀ i]
  have hprod_le : ∀ k : ℕ,
      (∏ j : Fin N with j.val < k, γ j) ≤ ∏ j : Fin N with j.val < k, p j * q j := fun k ↦ by
    have hmk := hM_logmaj.prod_le k
    have hnn : 0 ≤ ∏ j : Fin N with j.val < k, (toEuclideanLin M).singularValues (j : ℕ) :=
      Finset.prod_nonneg fun j _ ↦ LinearMap.singularValues_nonneg _ _
    have hsq := pow_le_pow_left₀ hnn hmk 2
    rw [← Finset.prod_pow, ← Finset.prod_pow] at hsq
    refine le_trans ?_ (hsq.trans ?_)
    · exact le_of_eq (Finset.prod_congr rfl fun j _ ↦ hγ_eq_sv j)
    · refine le_of_eq (Finset.prod_congr rfl fun j _ ↦ ?_)
      rw [mul_pow, ← hp_eq_sv j, ← hq_eq_sv j]
  have hprod_all : (∏ i : Fin N, γ i) = ∏ i : Fin N, (p i * q i) := by
    rw [← det_eq_prod_eigenvalues₀ hG, Finset.prod_mul_distrib, ← det_eq_prod_eigenvalues₀ hP,
      ← det_eq_prod_eigenvalues₀ hQ]
    calc G.det = (M * Mᵀ).det := by rw [hM_prod]
      _ = M.det * Mᵀ.det := det_mul M Mᵀ
      _ = (CFC.sqrt P).det * (CFC.sqrt Q).det * ((CFC.sqrt P).det * (CFC.sqrt Q).det) := by
          rw [det_transpose, det_mul]
      _ = ((CFC.sqrt P).det * (CFC.sqrt P).det) * ((CFC.sqrt Q).det * (CFC.sqrt Q).det) := by
          ring
      _ = P.det * Q.det := by
          rw [← det_mul, CFC.sqrt_mul_sqrt_self P hP.posSemidef.nonneg, ← det_mul,
            CFC.sqrt_mul_sqrt_self Q hQ.posSemidef.nonneg]
  have hsubmaj : TauCeti.WeaklySubmajorizedBy (Real.log ∘ γ)
      (fun i ↦ Real.log (p i) + Real.log (q i)) := by
    rw [TauCeti.weaklySubmajorizedBy_iff]
    intro k
    rw [TauCeti.decSort_eq_self_of_antitone hlog_γ_anti,
      TauCeti.decSort_eq_self_of_antitone hlog_pq_anti,
      TauCeti.prefixSum_def, TauCeti.prefixSum_def]
    have hlog_prod := Real.log_le_log
      (Finset.prod_pos fun j _ ↦ hγ_pos j) (hprod_le k)
    rw [Real.log_prod fun j _ ↦ (hγ_pos j).ne',
      Real.log_prod fun j _ ↦ mul_ne_zero (hp_pos j).ne' (hq_pos j).ne'] at hlog_prod
    refine hlog_prod.trans_eq (Finset.sum_congr rfl fun j _ ↦ ?_)
    exact Real.log_mul (hp_pos j).ne' (hq_pos j).ne'
  have hsum_eq : ∑ i : Fin N, (Real.log ∘ γ) i =
      ∑ i : Fin N, (Real.log (p i) + Real.log (q i)) := by
    have hlog_all := congrArg Real.log hprod_all
    rw [Real.log_prod fun j _ ↦ (hγ_pos j).ne',
      Real.log_prod fun j _ ↦ mul_ne_zero (hp_pos j).ne' (hq_pos j).ne'] at hlog_all
    refine hlog_all.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
    exact Real.log_mul (hp_pos j).ne' (hq_pos j).ne'
  have hmaj : TauCeti.MajorizedBy (Real.log ∘ γ) (fun i ↦ Real.log (p i) + Real.log (q i)) :=
    TauCeti.majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq.mpr ⟨hsubmaj, hsum_eq⟩
  have hconv_sq : ConvexOn ℝ Set.univ (fun t : ℝ ↦ t ^ 2) :=
    ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
      have hdiff : a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2 = a * b * (x - y) ^ 2 := by
        calc a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2
            = (a + b) * (a * x ^ 2 + b * y ^ 2) - (a * x + b * y) ^ 2 := by rw [hab, one_mul]
          _ = a * b * (x - y) ^ 2 := by ring
      have hnn : 0 ≤ a * b * (x - y) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
      simpa only [smul_eq_mul] using sub_nonneg.mp (hdiff ▸ hnn)⟩
  have hschur := (PaperLib.SchurConvex.schurConvexOn_sum_comp_of_convexOn
    (n := N) (Ω := Set.univ) hconv_sq (fun _ _ _ ↦ Set.mem_univ _)).le
    (Set.mem_univ _) (Set.mem_univ _) hmaj
  have heucl :
      Real.sqrt (∑ i : Fin N, (Real.log (p i) + Real.log (q i)) ^ 2) ≤
        Real.sqrt (∑ i : Fin N, (Real.log (p i)) ^ 2) +
          Real.sqrt (∑ i : Fin N, (Real.log (q i)) ^ 2) := by
    let u : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (fun i ↦ Real.log (p i))
    let v : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (fun i ↦ Real.log (q i))
    have hnorm := norm_add_le u v
    have hnorm_eq : ∀ f : Fin N → ℝ,
        ‖WithLp.toLp 2 f‖ = Real.sqrt (∑ i : Fin N, f i ^ 2) := fun f ↦ by
      rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Real.norm_eq_abs]
    have huv : u + v = WithLp.toLp 2 (fun i ↦ Real.log (p i) + Real.log (q i)) := by
      ext i; rfl
    rw [huv, hnorm_eq, hnorm_eq, hnorm_eq] at hnorm
    exact hnorm
  have hsqrt_le : Real.sqrt (∑ i : Fin N, (Real.log (γ i)) ^ 2) ≤
      Real.sqrt (∑ i : Fin N, (Real.log (p i)) ^ 2) +
        Real.sqrt (∑ i : Fin N, (Real.log (q i)) ^ 2) :=
    (Real.sqrt_le_sqrt hschur).trans heucl
  rw [forstnerDist_def, forstnerDist_def, forstnerDist_def,
    forstnerDistSq_eq_sum_sq_log_eigenvalues₀ hP.inv hQ,
    forstnerDistSq_inv_right_eq_sum_sq_log_eigenvalues₀ hP,
    forstnerDistSq_one_left_eq_sum_sq_log_eigenvalues₀ hQ]
  exact hsqrt_le

end TriangleInequality

section Geodesic

open scoped Matrix.Norms.Frobenius

private lemma forstnerDist_weightedGeometricMean {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X Y : Matrix ι ι ℝ} (hX : X.PosDef) (hY : Y.PosDef) (s t : ℝ) :
    forstnerDist (weightedGeometricMean s X Y) (weightedGeometricMean t X Y) =
      |t - s| * forstnerDist X Y := by
  let C : Matrix ι ι ℝ := X ^ ((1 : ℝ) / 2)
  let C_neg : Matrix ι ι ℝ := X ^ (-(1 : ℝ) / 2)
  have hC : C.PosDef := hX.rpow_posDef ((1 : ℝ) / 2)
  have hC_neg : C_neg.PosDef := hX.rpow_posDef (-(1 : ℝ) / 2)
  let M : Matrix ι ι ℝ := C_neg * Y * C_neg
  have hC_neg_h : C_negᴴ = C_neg := hC_neg.isHermitian.eq
  have hM : M.PosDef := by
    have heq : M = C_negᴴ * Y * C_neg := by dsimp only [M]; rw [hC_neg_h]
    exact heq ▸ hY.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit hC_neg.isUnit)
  have hM_eq_mid : M = forstnerMiddle X Y := by
    dsimp only [M, C_neg]
    rw [forstnerMiddle_def, CFC.sqrt_eq_rpow (a := X), Matrix.nonsing_inv_eq_ringInverse,
      CFC.inverse_rpow X ((1 : ℝ) / 2) hX.isStrictlyPositive, neg_div]
  have hconj1 :
      forstnerDist (weightedGeometricMean s X Y) (weightedGeometricMean t X Y) =
        forstnerDist (M ^ s) (M ^ t) := by
    have hCh : Cᴴ = C := hC.isHermitian.eq
    have hs : weightedGeometricMean s X Y = C * (M ^ s) * Cᴴ := by
      rw [hCh, weightedGeometricMean_def]
    have ht : weightedGeometricMean t X Y = C * (M ^ t) * Cᴴ := by
      rw [hCh, weightedGeometricMean_def]
    rw [hs, ht]
    exact forstnerDist_conj_of_isUnit (hM.rpow_posDef s) (hM.rpow_posDef t) hC.isUnit
  let r : ℝ := t - s
  let N : Matrix ι ι ℝ := M ^ (-(s / 2))
  have hN : N.PosDef := hM.rpow_posDef (-(s / 2))
  have hconj2 : forstnerDist (M ^ s) (M ^ t) = forstnerDist 1 (M ^ r) := by
    have hNh : Nᴴ = N := hN.isHermitian.eq
    have hNs : N * (M ^ s) * Nᴴ = 1 := by
      rw [hNh]
      dsimp only [N]
      rw [← CFC.rpow_add hM.isUnit, ← CFC.rpow_add hM.isUnit,
        show -(s / 2) + s + -(s / 2) = 0 by ring, CFC.rpow_zero M hM.posSemidef.nonneg]
    have hNt : N * (M ^ t) * Nᴴ = M ^ r := by
      rw [hNh]
      dsimp only [N, r]
      rw [← CFC.rpow_add hM.isUnit, ← CFC.rpow_add hM.isUnit]
      congr 1
      ring
    rw [← hNs, ← hNt]
    exact (forstnerDist_conj_of_isUnit (hM.rpow_posDef s) (hM.rpow_posDef t) hN.isUnit).symm
  let U := hM.isHermitian.eigenvectorUnitary
  let d : ι → ℝ := hM.isHermitian.eigenvalues
  have hspec : M = (U : Matrix ι ι ℝ) * diagonal d * (U : Matrix ι ι ℝ)ᴴ := by
    simpa [U, d, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using
      hM.isHermitian.spectral_theorem
  have hd_pos : ∀ i, 0 < d i := fun i ↦ hM.eigenvalues_pos i
  have hMr_spec :
      M ^ r = (U : Matrix ι ι ℝ) * diagonal (fun i ↦ d i ^ r) * (U : Matrix ι ι ℝ)ᴴ := by
    conv_lhs => rw [hspec]
    rw [(PosSemidef.diagonal fun i ↦ (hd_pos i).le).rpow_unitary_conj U.2 r]
    congr 1; congr 1
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using
      (rpow_diagonal_ofReal (𝕜 := ℝ) (fun i ↦ (hd_pos i).le) r)
  have hlog_Mr :
      matLog (M ^ r) = r • matLog M := by
    rw [hMr_spec, matLog_unitary_conj_diagonal U (fun i ↦ Real.rpow_pos_of_pos (hd_pos i) r)]
    conv_rhs => rw [hspec, matLog_unitary_conj_diagonal U hd_pos]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← diagonal_smul]
    congr 2
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [Real.log_rpow (hd_pos i)]
    · simp [hij]
  rw [hconj1, hconj2, forstnerDist_comm PosDef.one (hM.rpow_posDef r),
    forstnerDist_eq_frobenius_norm_matLog (hM.rpow_posDef r) PosDef.one, forstnerMiddle_one_left,
    hlog_Mr, norm_smul, Real.norm_eq_abs, hM_eq_mid,
    ← forstnerDist_eq_frobenius_norm_matLog hY hX, forstnerDist_comm hY hX]

end Geodesic

section ShiftAndRiccatiContraction

open scoped Matrix.Norms.L2Operator

private lemma isUnit_transpose {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : IsUnit A) : IsUnit Aᵀ :=
  (Matrix.isUnit_iff_isUnit_det Aᵀ).mpr (by
    rw [Matrix.det_transpose]
    exact (Matrix.isUnit_iff_isUnit_det A).mp hA)

private lemma posDef_conj_left {n : Type*} [Fintype n] [DecidableEq n]
    {C X : Matrix n n ℝ} (hC : IsUnit C) (hX : X.PosDef) : (Cᵀ * X * C).PosDef := by
  have heq : Cᵀ * X * C = Cᴴ * X * C := by rw [conjTranspose_eq_transpose_of_trivial]
  exact heq ▸ hX.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit hC)

private lemma posDef_conj_right {n : Type*} [Fintype n] [DecidableEq n]
    {C X : Matrix n n ℝ} (hC : IsUnit C) (hX : X.PosDef) : (C * X * Cᵀ).PosDef := by
  have heq : C * X * Cᵀ = (Cᵀ)ᴴ * X * Cᵀ := by
    rw [conjTranspose_eq_transpose_of_trivial, transpose_transpose]
  exact heq ▸ hX.conjTranspose_mul_mul_same
    (Matrix.mulVec_injective_of_isUnit (isUnit_transpose hC))

private lemma posSemidef_le_l2_opNorm_smul_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.PosSemidef) :
    A ≤ ‖A‖ • (1 : Matrix ι ι ℝ) := by
  rw [Matrix.le_iff]
  have hherm : (‖A‖ • (1 : Matrix ι ι ℝ) - A).IsHermitian := by
    have hsm : (‖A‖ • (1 : Matrix ι ι ℝ)).IsHermitian := by
      rw [IsHermitian, conjTranspose_smul, conjTranspose_one, star_trivial]
    exact hsm.sub hA.isHermitian
  refine PosSemidef.of_dotProduct_mulVec_nonneg hherm fun x ↦ ?_
  rw [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul,
    smul_eq_mul, sub_nonneg, hA.l2_opNorm_eq_maxEigenvalue]
  simpa only [mul_comm (x ⬝ᵥ x)] using hA.isHermitian.dotProduct_le_maxEigenvalue_mul x

private lemma minEigenvalue_smul_one_le {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    hA.minEigenvalue • (1 : Matrix ι ι ℝ) ≤ A := by
  rw [Matrix.le_iff]
  have hherm : (A - hA.minEigenvalue • (1 : Matrix ι ι ℝ)).IsHermitian := by
    have hsm : (hA.minEigenvalue • (1 : Matrix ι ι ℝ)).IsHermitian := by
      rw [IsHermitian, conjTranspose_smul, conjTranspose_one, star_trivial]
    exact hA.sub hsm
  refine PosSemidef.of_dotProduct_mulVec_nonneg hherm fun x ↦ ?_
  rw [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul,
    smul_eq_mul, sub_nonneg]
  exact hA.minEigenvalue_mul_dotProduct_le x

private lemma smul_one_inv {ι : Type*} [Fintype ι] [DecidableEq ι] {a : ℝ} (ha : a ≠ 0) :
    (a • (1 : Matrix ι ι ℝ))⁻¹ = a⁻¹ • (1 : Matrix ι ι ℝ) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ ha, one_smul]

private lemma abs_exp_sub_one_le (u : ℝ) : |Real.exp u - 1| ≤ |u| * Real.exp |u| := by
  rcases le_total 0 u with hu | hu
  · rw [abs_of_nonneg hu, abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp hu))]
    have h1 : -u + 1 ≤ Real.exp (-u) := Real.add_one_le_exp (-u)
    rw [Real.exp_neg] at h1
    have h2 : 1 - (Real.exp u)⁻¹ ≤ u := by linarith
    have h3 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos u).le
    rw [sub_mul, one_mul, inv_mul_cancel₀ (Real.exp_pos u).ne'] at h3
    exact h3
  · rw [abs_of_nonpos hu, abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr hu)), neg_sub]
    have h1 : u + 1 ≤ Real.exp u := Real.add_one_le_exp u
    have h2 : 1 - Real.exp u ≤ -u := by linarith
    have h3 : -u ≤ -u * Real.exp (-u) :=
      le_mul_of_one_le_right (neg_nonneg.mpr hu) (Real.one_le_exp (neg_nonneg.mpr hu))
    exact h2.trans h3

private lemma forstnerDistSq_one_add_step_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} {c : ℝ} (hc : 0 < c) (hA : A.PosDef) (hB : B.PosDef)
    (hAc : A ≤ c • (1 : Matrix ι ι ℝ)) :
    forstnerDistSq (1 + A) (1 + B) ≤
      ((c / (c + 1)) * Real.exp (3 * forstnerDist A B / 2) * forstnerDist A B) ^ 2 := by
  let δ := forstnerDist A B
  change forstnerDistSq (1 + A) (1 + B) ≤ ((c / (c + 1)) * Real.exp (3 * δ / 2) * δ) ^ 2
  have h1A : (1 + A).PosDef := PosDef.one.add hA
  have h1B : (1 + B).PosDef := PosDef.one.add hB
  have htrace_bd := forstnerDistSq_le_re_trace_sub_mul_inv_sub h1A h1B
  rw [RCLike.re_to_real, show (1 + B) - (1 + A) = B - A by abel] at htrace_bd
  let S : Matrix ι ι ℝ := CFC.sqrt A
  have hS : S.PosDef := by
    simpa only [S, CFC.sqrt_eq_rpow] using hA.rpow_posDef ((1 : ℝ) / 2)
  have hSh : Sᴴ = S := hS.isHermitian.eq
  have hStr : Sᵀ = S := by simpa only [conjTranspose_eq_transpose_of_trivial] using hSh
  have hS_sq : S * S = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  have hS_unit : IsUnit S := hS.isUnit
  have hS_det : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS_unit
  have hS_inv_mul : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hS_det
  have hS_mul_inv : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hS_det
  have hS_inv_sq : S⁻¹ * S⁻¹ = A⁻¹ := by
    refine (Matrix.inv_eq_right_inv ?_).symm
    calc A * (S⁻¹ * S⁻¹) = S * (S * S⁻¹) * S⁻¹ := by
          nth_rw 1 [← hS_sq]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hS_mul_inv, Matrix.mul_one, hS_mul_inv]
  let M : Matrix ι ι ℝ := forstnerMiddle A B
  have hM : M.PosDef := posDef_forstnerMiddle hA hB
  have hSMS : S * M * S = B := by
    calc S * M * S = S * ((CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹) * S := by rfl
      _ = (S * S⁻¹) * B * (S⁻¹ * S) := by simp only [S, Matrix.mul_assoc]
      _ = B := by rw [hS_mul_inv, hS_inv_mul, Matrix.one_mul, Matrix.mul_one]
  have hBA_eq : B - A = S * (M - 1) * S := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hS_sq, hSMS]
  let K₁ : Matrix ι ι ℝ := S * (1 + A)⁻¹ * S
  let K₂ : Matrix ι ι ℝ := S * (1 + B)⁻¹ * S
  have hK₁ : K₁.PosDef := by simpa only [K₁, hStr] using posDef_conj_right hS_unit h1A.inv
  have hK₂ : K₂.PosDef := by simpa only [K₂, hStr] using posDef_conj_right hS_unit h1B.inv
  have htrace_eq :
      ((B - A) * (1 + A)⁻¹ * (B - A) * (1 + B)⁻¹).trace =
        ((M - 1) * K₁ * (M - 1) * K₂).trace := by
    rw [hBA_eq]
    calc ((S * (M - 1) * S) * (1 + A)⁻¹ * (S * (M - 1) * S) * (1 + B)⁻¹).trace
        = (S * ((M - 1) * K₁ * (M - 1) * S * (1 + B)⁻¹)).trace := by
            congr 1; simp only [K₁, Matrix.mul_assoc]
      _ = (((M - 1) * K₁ * (M - 1) * S * (1 + B)⁻¹) * S).trace :=
            trace_mul_comm _ _
      _ = ((M - 1) * K₁ * (M - 1) * K₂).trace := by
            congr 1; simp only [K₂, Matrix.mul_assoc]
  have hSAS : S⁻¹ * A * S⁻¹ = 1 := by
    calc S⁻¹ * A * S⁻¹ = (S⁻¹ * S) * (S * S⁻¹) := by
          nth_rw 1 [← hS_sq]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hS_inv_mul, hS_mul_inv, Matrix.mul_one]
  have hK₁_eq : K₁ = (A⁻¹ + 1)⁻¹ := by
    refine (Matrix.inv_eq_right_inv ?_).symm
    have hAinv_eq : A⁻¹ + 1 = S⁻¹ * (1 + A) * S⁻¹ := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hS_inv_sq, hSAS]
    rw [hAinv_eq]
    calc (S⁻¹ * (1 + A) * S⁻¹) * (S * (1 + A)⁻¹ * S)
        = S⁻¹ * ((1 + A) * ((S⁻¹ * S) * (1 + A)⁻¹)) * S := by simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [hS_inv_mul, Matrix.one_mul,
            Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp h1A.isUnit),
            Matrix.mul_one, hS_inv_mul]
  have hc_inv_le : c⁻¹ • (1 : Matrix ι ι ℝ) ≤ A⁻¹ := by
    rw [← smul_one_inv hc.ne']
    exact hA.inv_le_inv hAc
  have hK₁_le : K₁ ≤ (c / (c + 1)) • (1 : Matrix ι ι ℝ) := by
    have hsum : (c⁻¹ + 1) • (1 : Matrix ι ι ℝ) ≤ A⁻¹ + 1 := by
      rw [add_smul, one_smul]
      exact add_le_add hc_inv_le le_rfl
    have hinv := (PosDef.one.smul (by positivity : 0 < c⁻¹ + 1)).inv_le_inv hsum
    rw [← hK₁_eq, smul_one_inv (by positivity : c⁻¹ + 1 ≠ 0)] at hinv
    rwa [show (c⁻¹ + 1)⁻¹ = c / (c + 1) by field_simp; ring] at hinv
  let U := hM.isHermitian.eigenvectorUnitary
  let d : ι → ℝ := hM.isHermitian.eigenvalues
  have hd_pos : ∀ i, 0 < d i := fun i ↦ hM.eigenvalues_pos i
  have hM_spec : M = (U : Matrix ι ι ℝ) * diagonal d * (U : Matrix ι ι ℝ)ᴴ := by
    simpa [U, d, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using
      hM.isHermitian.spectral_theorem
  have hδ_sq : δ ^ 2 = ∑ i : ι, (Real.log (d i)) ^ 2 := by
    dsimp only [δ, d]
    rw [forstnerDist_sq, forstnerDistSq_eq_sum_sq_log_eigenvalues hA hB]
  have hlog_le_δ : ∀ i : ι, |Real.log (d i)| ≤ δ := fun i ↦ by
    have h1 : (Real.log (d i)) ^ 2 ≤ δ ^ 2 := by
      rw [hδ_sq]
      exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (Real.log (d j))) (Finset.mem_univ i)
    dsimp only [δ]
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (forstnerDist_nonneg A B)]
    exact Real.sqrt_le_sqrt h1
  have hM_ge_exp : Real.exp (-δ) • (1 : Matrix ι ι ℝ) ≤ M := by
    rw [Matrix.le_iff]
    have hUU : (U : Matrix ι ι ℝ) * (1 : Matrix ι ι ℝ) * (U : Matrix ι ι ℝ)ᴴ = 1 := by
      rw [Matrix.mul_one]
      simpa only [Unitary.coe_star, star_eq_conjTranspose] using Unitary.coe_mul_star_self U
    have hdiag_e : Real.exp (-δ) • (1 : Matrix ι ι ℝ) =
        (U : Matrix ι ι ℝ) * diagonal (fun _ ↦ Real.exp (-δ)) * (U : Matrix ι ι ℝ)ᴴ := by
      calc Real.exp (-δ) • (1 : Matrix ι ι ℝ)
          = Real.exp (-δ) • ((U : Matrix ι ι ℝ) * (1 : Matrix ι ι ℝ) *
              (U : Matrix ι ι ℝ)ᴴ) := by rw [hUU]
        _ = (U : Matrix ι ι ℝ) * (Real.exp (-δ) • (1 : Matrix ι ι ℝ)) *
              (U : Matrix ι ι ℝ)ᴴ := by
              simp only [Matrix.smul_mul, Matrix.mul_smul]
        _ = (U : Matrix ι ι ℝ) * diagonal (fun _ ↦ Real.exp (-δ)) *
              (U : Matrix ι ι ℝ)ᴴ := by
              congr 2; ext i j; by_cases hij : i = j <;> simp [hij]
    have hsub_spec : M - Real.exp (-δ) • (1 : Matrix ι ι ℝ) =
        (U : Matrix ι ι ℝ) * diagonal (fun i ↦ d i - Real.exp (-δ)) *
          (U : Matrix ι ι ℝ)ᴴ := by
      rw [hM_spec, hdiag_e, ← Matrix.sub_mul, ← Matrix.mul_sub]
      congr 2; ext i j; by_cases hij : i = j <;> simp [hij]
    have hdiag_psd : (diagonal (fun i ↦ d i - Real.exp (-δ))).PosSemidef := by
      refine PosSemidef.diagonal fun i ↦ ?_
      change (0 : ℝ) ≤ d i - Real.exp (-δ)
      have hle : -δ ≤ Real.log (d i) := (abs_le.mp (hlog_le_δ i)).1
      have h1 : Real.exp (-δ) ≤ d i := by
        simpa only [Real.exp_log (hd_pos i)] using Real.exp_le_exp.mpr hle
      exact sub_nonneg.mpr h1
    rw [hsub_spec]
    exact hdiag_psd.mul_mul_conjTranspose_same (U : Matrix ι ι ℝ)
  have hB_ge_expA : Real.exp (-δ) • A ≤ B := by
    have hS_conj_psd : (S * (M - Real.exp (-δ) • (1 : Matrix ι ι ℝ)) * S).PosSemidef := by
      simpa only [hSh] using (Matrix.le_iff.mp hM_ge_exp).mul_mul_conjTranspose_same S
    rw [Matrix.mul_sub, Matrix.sub_mul, hSMS, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      hS_sq] at hS_conj_psd
    exact Matrix.le_iff.mpr hS_conj_psd
  have hK₂_le : K₂ ≤ (c / (1 + c * Real.exp (-δ))) • (1 : Matrix ι ι ℝ) := by
    have h1eA_pos : (1 + Real.exp (-δ) • A).PosDef := PosDef.one.add (hA.smul (Real.exp_pos (-δ)))
    have hinv_le : (1 + B)⁻¹ ≤ (1 + Real.exp (-δ) • A)⁻¹ :=
      h1eA_pos.inv_le_inv (add_le_add le_rfl hB_ge_expA)
    have hK₂_mid : K₂ ≤ S * (1 + Real.exp (-δ) • A)⁻¹ * S := by
      have hdiff : S * (1 + Real.exp (-δ) • A)⁻¹ * S - K₂ =
          S * ((1 + Real.exp (-δ) • A)⁻¹ - (1 + B)⁻¹) * S := by
        dsimp only [K₂]; rw [Matrix.mul_sub, Matrix.sub_mul]
      rw [Matrix.le_iff, hdiff]
      simpa only [hSh] using (Matrix.le_iff.mp hinv_le).mul_mul_conjTranspose_same S
    have hK₂_eq : S * (1 + Real.exp (-δ) • A)⁻¹ * S = (A⁻¹ + Real.exp (-δ) • 1)⁻¹ := by
      refine (Matrix.inv_eq_right_inv ?_).symm
      have heq : A⁻¹ + Real.exp (-δ) • (1 : Matrix ι ι ℝ) =
          S⁻¹ * (1 + Real.exp (-δ) • A) * S⁻¹ := by
        rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hS_inv_sq, Matrix.mul_smul,
          Matrix.smul_mul, hSAS]
      rw [heq]
      calc (S⁻¹ * (1 + Real.exp (-δ) • A) * S⁻¹) * (S * (1 + Real.exp (-δ) • A)⁻¹ * S)
          = S⁻¹ * ((1 + Real.exp (-δ) • A) * ((S⁻¹ * S) * (1 + Real.exp (-δ) • A)⁻¹)) * S := by
            simp only [Matrix.mul_assoc]
        _ = 1 := by
            rw [hS_inv_mul, Matrix.one_mul,
              Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp h1eA_pos.isUnit),
              Matrix.mul_one, hS_inv_mul]
    have hsum : (c⁻¹ + Real.exp (-δ)) • (1 : Matrix ι ι ℝ) ≤ A⁻¹ + Real.exp (-δ) • 1 := by
      rw [add_smul]
      exact add_le_add hc_inv_le le_rfl
    have hinv2 := (PosDef.one.smul (by positivity : 0 < c⁻¹ + Real.exp (-δ))).inv_le_inv hsum
    rw [← hK₂_eq, smul_one_inv (by positivity : c⁻¹ + Real.exp (-δ) ≠ 0)] at hinv2
    have hconst : (c⁻¹ + Real.exp (-δ))⁻¹ = c / (1 + c * Real.exp (-δ)) := by
      field_simp
    rw [hconst] at hinv2
    exact hK₂_mid.trans hinv2
  let α₁ : ℝ := c / (c + 1)
  let α₂ : ℝ := c / (1 + c * Real.exp (-δ))
  let D : Matrix ι ι ℝ := M - 1
  have hD_herm : D.IsHermitian := hM.isHermitian.sub isHermitian_one
  have hDK₂D : (D * K₂ * D).PosSemidef := by
    have := hK₂.posSemidef.mul_mul_conjTranspose_same D
    rwa [hD_herm.eq] at this
  have hstep1 : ((M - 1) * K₁ * (M - 1) * K₂).trace ≤ α₁ * (D * K₂ * D).trace := by
    have h1 := (Matrix.le_iff.mp hK₁_le).trace_mul_nonneg hDK₂D
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, trace_sub, trace_smul, smul_eq_mul,
      sub_nonneg] at h1
    have hcyc : ((M - 1) * K₁ * (M - 1) * K₂).trace = (K₁ * (D * K₂ * D)).trace := by
      calc (D * K₁ * D * K₂).trace = (K₂ * (D * K₁ * D)).trace := trace_mul_comm _ _
        _ = ((K₂ * D) * (K₁ * D)).trace := by congr 1; simp only [Matrix.mul_assoc]
        _ = ((K₁ * D) * (K₂ * D)).trace := trace_mul_comm (K₂ * D) (K₁ * D)
        _ = (K₁ * (D * K₂ * D)).trace := by congr 1; simp only [Matrix.mul_assoc]
    linarith [h1, hcyc]
  have hDD_psd : (D * D).PosSemidef := by
    have := posSemidef_conjTranspose_mul_self D
    rwa [hD_herm.eq] at this
  have hstep2 : (D * K₂ * D).trace ≤ α₂ * (D * D).trace := by
    have h2 := (Matrix.le_iff.mp hK₂_le).trace_mul_nonneg hDD_psd
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, trace_sub, trace_smul, smul_eq_mul,
      sub_nonneg] at h2
    have hcyc : (D * K₂ * D).trace = (K₂ * (D * D)).trace := by
      calc (D * K₂ * D).trace = ((D * K₂) * D).trace := rfl
        _ = (D * (D * K₂)).trace := trace_mul_comm _ _
        _ = ((D * D) * K₂).trace := by congr 1; rw [Matrix.mul_assoc]
        _ = (K₂ * (D * D)).trace := trace_mul_comm _ _
    linarith [h2, hcyc]
  have hDD_trace : (D * D).trace ≤ Real.exp (2 * δ) * δ ^ 2 := by
    have hUU : (U : Matrix ι ι ℝ) * (1 : Matrix ι ι ℝ) * (U : Matrix ι ι ℝ)ᴴ = 1 := by
      rw [Matrix.mul_one]
      simpa only [Unitary.coe_star, star_eq_conjTranspose] using Unitary.coe_mul_star_self U
    have hUU' : (U : Matrix ι ι ℝ)ᴴ * (U : Matrix ι ι ℝ) = 1 := by
      simpa only [Unitary.coe_star, star_eq_conjTranspose] using Unitary.coe_star_mul_self U
    have hD_spec : D = (U : Matrix ι ι ℝ) * diagonal (fun i ↦ d i - 1) * (U : Matrix ι ι ℝ)ᴴ := by
      have hD1 : D = (U : Matrix ι ι ℝ) * diagonal d * (U : Matrix ι ι ℝ)ᴴ -
          (U : Matrix ι ι ℝ) * (1 : Matrix ι ι ℝ) * (U : Matrix ι ι ℝ)ᴴ := by
        dsimp only [D]
        rw [hM_spec]
        nth_rw 1 [← hUU]
      rw [hD1, ← Matrix.sub_mul, ← Matrix.mul_sub]
      congr 2; ext i j; by_cases hij : i = j <;> simp [hij]
    have hDD_spec :
        D * D = (U : Matrix ι ι ℝ) * diagonal (fun i ↦ (d i - 1) ^ 2) * (U : Matrix ι ι ℝ)ᴴ := by
      have hDD_lhs :
          D * D = (U : Matrix ι ι ℝ) * (diagonal (fun i ↦ d i - 1) *
              ((U : Matrix ι ι ℝ)ᴴ * (U : Matrix ι ι ℝ)) * diagonal (fun i ↦ d i - 1)) *
            (U : Matrix ι ι ℝ)ᴴ := by
        rw [hD_spec]
        simp only [Matrix.mul_assoc]
      rw [hDD_lhs, hUU', Matrix.mul_one, diagonal_mul_diagonal,
        show (fun i ↦ (d i - 1) * (d i - 1)) = (fun i ↦ (d i - 1) ^ 2) from
          funext fun i ↦ (sq (d i - 1)).symm]
    have htr_diag : (D * D).trace = ∑ i : ι, (d i - 1) ^ 2 := by
      rw [hDD_spec, trace_mul_comm, ← Matrix.mul_assoc, hUU', Matrix.one_mul, trace_diagonal]
    rw [htr_diag, hδ_sq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hlogi := hlog_le_δ i
    have hexpi : (d i - 1) ^ 2 = |Real.exp (Real.log (d i)) - 1| ^ 2 := by
      rw [sq_abs, Real.exp_log (hd_pos i)]
    have hbd1 : |Real.exp (Real.log (d i)) - 1| ^ 2 ≤
        (|Real.log (d i)| * Real.exp |Real.log (d i)|) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) (abs_exp_sub_one_le (Real.log (d i))) 2
    have hbd2 : (|Real.log (d i)| * Real.exp |Real.log (d i)|) ^ 2 =
        Real.exp (2 * |Real.log (d i)|) * (Real.log (d i)) ^ 2 := by
      rw [mul_pow, sq_abs, show (Real.exp |Real.log (d i)|) ^ 2 = Real.exp (2 * |Real.log (d i)|)
        by rw [two_mul, Real.exp_add, sq]]
      ring
    have hbd3 : Real.exp (2 * |Real.log (d i)|) ≤ Real.exp (2 * δ) :=
      Real.exp_le_exp.mpr (by linarith)
    exact (hexpi ▸ hbd1).trans (hbd2 ▸ mul_le_mul_of_nonneg_right hbd3 (sq_nonneg _))
  have hα₂_le : α₂ ≤ α₁ * Real.exp δ := by
    have hδ_nn : 0 ≤ δ := forstnerDist_nonneg A B
    have h1e : 1 ≤ Real.exp δ := Real.one_le_exp hδ_nn
    have hrew : α₂ = (c * Real.exp δ) / (Real.exp δ + c) := by
      dsimp only [α₂]
      have hene : Real.exp δ ≠ 0 := (Real.exp_pos δ).ne'
      rw [Real.exp_neg]
      field_simp [hene]
    rw [hrew]
    dsimp only [α₁]
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
  have hα₁_nn : 0 ≤ α₁ := by positivity
  have hDD_nn : 0 ≤ (D * D).trace :=
    Finset.sum_nonneg fun i _ ↦ hDD_psd.diag_nonneg (i := i)
  calc forstnerDistSq (1 + A) (1 + B)
      ≤ ((B - A) * (1 + A)⁻¹ * (B - A) * (1 + B)⁻¹).trace := htrace_bd
    _ = ((M - 1) * K₁ * (M - 1) * K₂).trace := htrace_eq
    _ ≤ α₁ * (D * K₂ * D).trace := hstep1
    _ ≤ α₁ * (α₂ * (D * D).trace) := mul_le_mul_of_nonneg_left hstep2 hα₁_nn
    _ ≤ α₁ * ((α₁ * Real.exp δ) * (D * D).trace) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hα₂_le hDD_nn) hα₁_nn
    _ ≤ α₁ * ((α₁ * Real.exp δ) * (Real.exp (2 * δ) * δ ^ 2)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hDD_trace (by positivity)) hα₁_nn
    _ = (α₁ * Real.exp (3 * δ / 2) * δ) ^ 2 := by
        have hexp : Real.exp δ * Real.exp (2 * δ) = (Real.exp (3 * δ / 2)) ^ 2 := by
          rw [← Real.exp_add, sq, ← Real.exp_add]
          congr 1; ring
        calc α₁ * ((α₁ * Real.exp δ) * (Real.exp (2 * δ) * δ ^ 2))
            = α₁ ^ 2 * (Real.exp δ * Real.exp (2 * δ)) * δ ^ 2 := by ring
          _ = (α₁ * Real.exp (3 * δ / 2) * δ) ^ 2 := by rw [hexp]; ring

/-- **Shift contraction on `(0, c • 1]`** for the Förstner–Moonen metric: if `0 < A, B ≤ c • 1`,
then `forstnerDist (1 + A) (1 + B) ≤ (c / (c + 1)) * forstnerDist A B`. -/
theorem forstnerDist_one_add_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} {c : ℝ} (hc : 0 < c) (hA : A.PosDef) (hB : B.PosDef)
    (hAc : A ≤ c • (1 : Matrix ι ι ℝ)) (hBc : B ≤ c • (1 : Matrix ι ι ℝ)) :
    forstnerDist (1 + A) (1 + B) ≤ (c / (c + 1)) * forstnerDist A B := by
  by_cases hne : IsEmpty ι
  · have h0 : ∀ X Y : Matrix ι ι ℝ, X.PosDef → Y.PosDef → forstnerDist X Y = 0 := fun X Y hX hY ↦ by
      rw [forstnerDist_def, forstnerDistSq_eq_sum_sq_log_eigenvalues hX hY,
        Finset.univ_eq_empty, Finset.sum_empty, Real.sqrt_zero]
    rw [h0 _ _ (PosDef.one.add hA) (PosDef.one.add hB), h0 A B hA hB, mul_zero]
  rw [not_isEmpty_iff] at hne
  let δ := forstnerDist A B
  have hδ_nn : 0 ≤ δ := forstnerDist_nonneg A B
  have hstep_N : ∀ N : ℕ, 0 < N →
      forstnerDist (1 + A) (1 + B) ≤ (c / (c + 1)) * Real.exp (3 * δ / (2 * N)) * δ := by
    intro N hN
    let G : ℕ → Matrix ι ι ℝ := fun k ↦ weightedGeometricMean ((k : ℝ) / N) A B
    have hG_pos : ∀ k, (G k).PosDef := fun k ↦ hA.weightedGeometricMean_posDef hB _
    have hG_le : ∀ k ≤ N, G k ≤ c • (1 : Matrix ι ι ℝ) := fun k hk ↦ by
      have hk0 : 0 ≤ (k : ℝ) / N := by positivity
      have hk1 : (k : ℝ) / N ≤ 1 := (div_le_one (by exact_mod_cast hN)).mpr (by exact_mod_cast hk)
      have hgm := hA.weightedGeometricMean_le_add ⟨hk0, hk1⟩ hB.posSemidef
      have hcomb : (1 - (k : ℝ) / N) • A + ((k : ℝ) / N) • B ≤ c • (1 : Matrix ι ι ℝ) := by
        calc (1 - (k : ℝ) / N) • A + ((k : ℝ) / N) • B
            ≤ (1 - (k : ℝ) / N) • (c • (1 : Matrix ι ι ℝ)) +
                ((k : ℝ) / N) • (c • (1 : Matrix ι ι ℝ)) :=
              add_le_add (smul_le_smul_of_nonneg_left hAc (sub_nonneg.mpr hk1))
                (smul_le_smul_of_nonneg_left hBc hk0)
          _ = c • (1 : Matrix ι ι ℝ) := by
              rw [smul_smul, smul_smul, ← add_smul]
              congr 1; ring
      exact hgm.trans hcomb
    have hG0 : G 0 = A := by
      dsimp only [G]
      rw [Nat.cast_zero, zero_div]
      exact hA.posSemidef.weightedGeometricMean_zero hB.posSemidef
    have hGN : G N = B := by
      dsimp only [G]
      rw [div_self (by exact_mod_cast hN.ne')]
      exact hA.weightedGeometricMean_one hB.posSemidef
    have htri : ∀ m : ℕ, m ≤ N →
        forstnerDist (1 + G 0) (1 + G m) ≤
          ∑ k ∈ Finset.range m, forstnerDist (1 + G k) (1 + G (k + 1)) := by
      intro m _
      induction m with
      | zero => simp [forstnerDist_self (PosDef.one.add (hG_pos 0))]
      | succ m ih =>
        rw [Finset.sum_range_succ]
        exact (forstnerDist_triangle (PosDef.one.add (hG_pos 0)) (PosDef.one.add (hG_pos m))
          (PosDef.one.add (hG_pos (m + 1)))).trans (add_le_add (ih (by omega)) le_rfl)
    have hsum_le :
        (∑ k ∈ Finset.range N, forstnerDist (1 + G k) (1 + G (k + 1))) ≤
          (c / (c + 1)) * Real.exp (3 * δ / (2 * N)) * δ := by
      have hterm : ∀ k ∈ Finset.range N,
          forstnerDist (1 + G k) (1 + G (k + 1)) ≤
            (c / (c + 1)) * Real.exp (3 * δ / (2 * N)) * (δ / N) := by
        intro k hk
        rw [Finset.mem_range] at hk
        have hdist_k : forstnerDist (G k) (G (k + 1)) = δ / N := by
          dsimp only [G]
          rw [forstnerDist_weightedGeometricMean hA hB ((k : ℝ) / N) (((k + 1 : ℕ) : ℝ) / N)]
          have hdiff : ((k + 1 : ℕ) : ℝ) / N - (k : ℝ) / N = 1 / N := by
            push_cast; rw [← sub_div, add_sub_cancel_left]
          rw [hdiff, abs_of_nonneg (by positivity), one_div, inv_mul_eq_div]
        have hstep_sq := forstnerDistSq_one_add_step_le hc (hG_pos k) (hG_pos (k + 1))
          (hG_le k hk.le)
        change forstnerDistSq (1 + G k) (1 + G (k + 1)) ≤
            ((c / (c + 1)) * Real.exp (3 * forstnerDist (G k) (G (k + 1)) / 2) *
              forstnerDist (G k) (G (k + 1))) ^ 2 at hstep_sq
        rw [hdist_k, show 3 * (δ / N) / 2 = 3 * δ / (2 * N) by ring] at hstep_sq
        have hrhs_nn : 0 ≤ (c / (c + 1)) * Real.exp (3 * δ / (2 * N)) * (δ / N) := by positivity
        rw [forstnerDist_def, ← Real.sqrt_sq hrhs_nn]
        exact Real.sqrt_le_sqrt hstep_sq
      calc ∑ k ∈ Finset.range N, forstnerDist (1 + G k) (1 + G (k + 1))
          ≤ ∑ _k ∈ Finset.range N, ((c / (c + 1)) * Real.exp (3 * δ / (2 * N)) * (δ / N)) :=
            Finset.sum_le_sum hterm
        _ = (N : ℝ) * ((c / (c + 1)) * Real.exp (3 * δ / (2 * N)) * (δ / N)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ = (c / (c + 1)) * Real.exp (3 * δ / (2 * N)) * δ := by
            have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
            field_simp [hNne]
    calc forstnerDist (1 + A) (1 + B) = forstnerDist (1 + G 0) (1 + G N) := by rw [hG0, hGN]
      _ ≤ ∑ k ∈ Finset.range N, forstnerDist (1 + G k) (1 + G (k + 1)) := htri N le_rfl
      _ ≤ (c / (c + 1)) * Real.exp (3 * δ / (2 * N)) * δ := hsum_le
  have htend :
      Tendsto (fun N : ℕ ↦ (c / (c + 1)) * Real.exp (3 * δ / (2 * N)) * δ) atTop
        (𝓝 ((c / (c + 1)) * δ)) := by
    have hdiv : Tendsto (fun N : ℕ ↦ 3 * δ / (2 * (N : ℝ))) atTop (𝓝 0) := by
      have h2N : Tendsto (fun N : ℕ ↦ 2 * (N : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.const_mul_atTop zero_lt_two
      exact tendsto_const_nhds.div_atTop h2N
    have hexp : Tendsto (fun N : ℕ ↦ Real.exp (3 * δ / (2 * (N : ℝ)))) atTop (𝓝 1) := by
      simpa only [Real.exp_zero, Function.comp_def] using (Real.continuous_exp.tendsto 0).comp hdiv
    simpa only [mul_one] using (tendsto_const_nhds.mul hexp).mul_const δ
  refine ge_of_tendsto htend ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  exact hstep_N N hN

/-- **General positive-definite shift contraction**: if `E, X, Y > 0` and `X, Y ≤ c • E`
for `c > 0`, then `forstnerDist (E + X) (E + Y) ≤ (c / (c + 1)) * forstnerDist X Y`. -/
theorem forstnerDist_add_posDef_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {E X Y : Matrix ι ι ℝ} {c : ℝ} (hc : 0 < c) (hE : E.PosDef) (hX : X.PosDef) (hY : Y.PosDef)
    (hXc : X ≤ c • E) (hYc : Y ≤ c • E) :
    forstnerDist (E + X) (E + Y) ≤ (c / (c + 1)) * forstnerDist X Y := by
  let Sinv : Matrix ι ι ℝ := E ^ (-(1 : ℝ) / 2)
  have hSinv : Sinv.PosDef := hE.rpow_posDef (-(1 : ℝ) / 2)
  have hSinv_h : Sinvᴴ = Sinv := hSinv.isHermitian.eq
  have hSES : Sinv * E * Sinv = 1 := by
    calc Sinv * E * Sinv = E ^ (-(1 : ℝ) / 2) * E ^ (1 : ℝ) * E ^ (-(1 : ℝ) / 2) := by
          rw [CFC.rpow_one E hE.posSemidef.nonneg]
      _ = 1 := by
          rw [← CFC.rpow_add hE.isUnit, ← CFC.rpow_add hE.isUnit,
            show -(1 : ℝ) / 2 + 1 + -(1 : ℝ) / 2 = 0 by ring,
            CFC.rpow_zero E hE.posSemidef.nonneg]
  have hconj_le : ∀ {M : Matrix ι ι ℝ}, M ≤ c • E → Sinv * M * Sinv ≤ c • (1 : Matrix ι ι ℝ) :=
    fun {M} hM ↦ by
      have hdiff : c • (1 : Matrix ι ι ℝ) - Sinv * M * Sinv = Sinv * (c • E - M) * Sinv := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hSES]
      rw [Matrix.le_iff, hdiff]
      simpa only [hSinv_h] using (Matrix.le_iff.mp hM).mul_mul_conjTranspose_same Sinv
  have hSinv_tr : Sinvᵀ = Sinv := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hSinv_h
  have hX' : (Sinv * X * Sinv).PosDef := by
    simpa only [hSinv_tr] using posDef_conj_left hSinv.isUnit hX
  have hY' : (Sinv * Y * Sinv).PosDef := by
    simpa only [hSinv_tr] using posDef_conj_left hSinv.isUnit hY
  have h1 := forstnerDist_one_add_le hc hX' hY' (hconj_le hXc) (hconj_le hYc)
  have hEX : Sinv * (E + X) * Sinvᴴ = 1 + Sinv * X * Sinv := by
    rw [hSinv_h, Matrix.mul_add, Matrix.add_mul, hSES]
  have hEY : Sinv * (E + Y) * Sinvᴴ = 1 + Sinv * Y * Sinv := by
    rw [hSinv_h, Matrix.mul_add, Matrix.add_mul, hSES]
  have hXeq : Sinv * X * Sinvᴴ = Sinv * X * Sinv := by rw [hSinv_h]
  have hYeq : Sinv * Y * Sinvᴴ = Sinv * Y * Sinv := by rw [hSinv_h]
  rw [← forstnerDist_conj_of_isUnit (hE.add hX) (hE.add hY) hSinv.isUnit, hEX, hEY,
    ← forstnerDist_conj_of_isUnit hX hY hSinv.isUnit, hXeq, hYeq]
  exact h1

/-- **Non-expansiveness of positive-definite translation**: for any `E, X, Y > 0`,
`forstnerDist (E + X) (E + Y) ≤ forstnerDist X Y`. -/
theorem forstnerDist_add_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {E X Y : Matrix ι ι ℝ} (hE : E.PosDef) (hX : X.PosDef) (hY : Y.PosDef) :
    forstnerDist (E + X) (E + Y) ≤ forstnerDist X Y := by
  by_cases hne : IsEmpty ι
  · have h0 : ∀ A B : Matrix ι ι ℝ, A.PosDef → B.PosDef → forstnerDist A B = 0 := fun A B hA hB ↦ by
      rw [forstnerDist_def, forstnerDistSq_eq_sum_sq_log_eigenvalues hA hB,
        Finset.univ_eq_empty, Finset.sum_empty, Real.sqrt_zero]
    rw [h0 _ _ (hE.add hX) (hE.add hY), h0 X Y hX hY]
  rw [not_isEmpty_iff] at hne
  let μ := hE.isHermitian.minEigenvalue
  have hμ_pos : 0 < μ := hE.minEigenvalue_pos
  let M : ℝ := max 1 (max ‖X‖ ‖Y‖)
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let c : ℝ := M / μ
  have hc_pos : 0 < c := div_pos hM_pos hμ_pos
  have hcE : M • (1 : Matrix ι ι ℝ) ≤ c • E := by
    have h1 := smul_le_smul_of_nonneg_left (minEigenvalue_smul_one_le hE.isHermitian) hc_pos.le
    rw [smul_smul, show c * μ = M by dsimp only [c]; exact div_mul_cancel₀ M hμ_pos.ne'] at h1
    exact h1
  have hXc : X ≤ c • E := (posSemidef_le_l2_opNorm_smul_one hX.posSemidef).trans
    ((smul_le_smul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _))
      (Matrix.PosSemidef.one.nonneg)).trans hcE)
  have hYc : Y ≤ c • E := (posSemidef_le_l2_opNorm_smul_one hY.posSemidef).trans
    ((smul_le_smul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _))
      (Matrix.PosSemidef.one.nonneg)).trans hcE)
  have hle := forstnerDist_add_posDef_le hc_pos hE hX hY hXc hYc
  have hc_lt : c / (c + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  exact hle.trans (mul_le_of_le_one_left (forstnerDist_nonneg X Y) hc_lt)

/-- If `Q.PosDef`, `R.PosDef`, and `P.PosSemidef`, then `riccatiStep A B Q R P` is positive
definite. -/
theorem posDef_riccatiStep {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {P : Matrix n n ℝ} (hQ : Q.PosDef) (hR : R.PosDef) (hP : P.PosSemidef) :
    (riccatiStep A B Q R P).PosDef := by
  classical
  rw [riccatiStep_eq_joseph A B hQ.posSemidef hR hP, _root_.add_assoc]
  have h1 : ((lqrGain A B R P)ᵀ * R * lqrGain A B R P).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      hR.posSemidef.conjTranspose_mul_mul_same (lqrGain A B R P)
  have h2 : ((A - B * lqrGain A B R P)ᵀ * P * (A - B * lqrGain A B R P)).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      hP.conjTranspose_mul_mul_same (A - B * lqrGain A B R P)
  exact hQ.add_posSemidef (h1.add h2)

/-- Exact Woodbury representation of `(riccatiStep A B Q R Y)⁻¹` for invertible `A` and
positive definite `Q, R, Y`. -/
theorem inv_riccatiStep_eq_add_woodbury
    {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {A : Matrix n n ℝ} (B : Matrix n m ℝ) {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {Y : Matrix n n ℝ} (hA : IsUnit A) (hQ : Q.PosDef) (hR : R.PosDef) (hY : Y.PosDef) :
    let F : Matrix n m ℝ := A⁻¹ * B
    let Mε : Matrix n n ℝ := F * (R + Fᵀ * Q * F)⁻¹ * Fᵀ
    let E : Matrix n n ℝ := (Q⁻¹ + F * R⁻¹ * Fᵀ)⁻¹
    let L : Matrix n n ℝ := E * Q⁻¹
    (riccatiStep A B Q R Y)⁻¹ = Mε + Lᵀ * (E + Aᵀ * Y * A)⁻¹ * L := by
  intro F Mε E L
  have hAdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hAF : A * F = B := by
    dsimp only [F]
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv A hAdet, Matrix.one_mul]
  have hFA : Fᵀ * Aᵀ = Bᵀ := by
    calc Fᵀ * Aᵀ = (A * F)ᵀ := (Matrix.transpose_mul A F).symm
      _ = Bᵀ := by rw [hAF]
  let P : Matrix n n ℝ := Aᵀ * Y * A
  have hP : P.PosDef := posDef_conj_left hA hY
  have hRic_eq : riccatiStep A B Q R Y = Q + (P⁻¹ + F * R⁻¹ * Fᵀ)⁻¹ := by
    have hw := PosDef.woodbury_inv_eq_sub' hP.inv hR.inv F
    have hPinv : (P⁻¹)⁻¹ = P := Matrix.nonsing_inv_nonsing_inv P
      ((Matrix.isUnit_iff_isUnit_det P).mp hP.isUnit)
    have hRinv : (R⁻¹)⁻¹ = R := Matrix.nonsing_inv_nonsing_inv R
      ((Matrix.isUnit_iff_isUnit_det R).mp hR.isUnit)
    simp only [conjTranspose_eq_transpose_of_trivial, hPinv, hRinv] at hw
    rw [hw, riccatiStep_def, lqrControlHessian_def]
    have hPF : P * F = Aᵀ * Y * B := by
      calc P * F = Aᵀ * Y * (A * F) := by simp only [P, Matrix.mul_assoc]
        _ = Aᵀ * Y * B := by rw [hAF]
    have hFP : Fᵀ * P = Bᵀ * Y * A := by
      calc Fᵀ * P = (Fᵀ * Aᵀ) * Y * A := by simp only [P, Matrix.mul_assoc]
        _ = Bᵀ * Y * A := by rw [hFA]
    have hFPF : Fᵀ * P * F = Bᵀ * Y * B := by
      calc Fᵀ * P * F = (Fᵀ * Aᵀ) * Y * (A * F) := by simp only [P, Matrix.mul_assoc]
        _ = Bᵀ * Y * B := by rw [hFA, hAF]
    have hterm : P * F * (R + Fᵀ * P * F)⁻¹ * Fᵀ * P =
        Aᵀ * Y * B * (R + Bᵀ * Y * B)⁻¹ * (Bᵀ * Y * A) := by
      calc P * F * (R + Fᵀ * P * F)⁻¹ * Fᵀ * P
          = (P * F) * (R + Fᵀ * P * F)⁻¹ * (Fᵀ * P) := by simp only [Matrix.mul_assoc]
        _ = (Aᵀ * Y * B) * (R + Bᵀ * Y * B)⁻¹ * (Bᵀ * Y * A) := by rw [hFPF, hPF, hFP]
    rw [hterm]
    abel
  let H : Matrix n n ℝ := P⁻¹ + F * R⁻¹ * Fᵀ
  have hFRF_psd : (F * R⁻¹ * Fᵀ).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      hR.inv.posSemidef.mul_mul_conjTranspose_same F
  have hH : H.PosDef := hP.inv.add_posSemidef hFRF_psd
  have hQFR_psd : (F * (R + Fᵀ * Q * F)⁻¹ * Fᵀ).PosSemidef := by
    have hden : (R + Fᵀ * Q * F).PosDef := by
      refine hR.add_posSemidef ?_
      simpa only [conjTranspose_eq_transpose_of_trivial] using
        hQ.posSemidef.conjTranspose_mul_mul_same F
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      hden.inv.posSemidef.mul_mul_conjTranspose_same F
  have hEinv_pos : (Q⁻¹ + F * R⁻¹ * Fᵀ).PosDef := hQ.inv.add_posSemidef hFRF_psd
  have hE : E.PosDef := hEinv_pos.inv
  have hE_wood : E = Q - Q * Mε * Q := by
    have hw := PosDef.woodbury_inv_eq_sub' hQ.inv hR.inv F
    have hQinv : (Q⁻¹)⁻¹ = Q := Matrix.nonsing_inv_nonsing_inv Q
      ((Matrix.isUnit_iff_isUnit_det Q).mp hQ.isUnit)
    have hRinv : (R⁻¹)⁻¹ = R := Matrix.nonsing_inv_nonsing_inv R
      ((Matrix.isUnit_iff_isUnit_det R).mp hR.isUnit)
    simp only [conjTranspose_eq_transpose_of_trivial, hQinv, hRinv] at hw
    calc E = Q - Q * F * (R + Fᵀ * Q * F)⁻¹ * Fᵀ * Q := hw
      _ = Q - Q * Mε * Q := by simp only [Mε, Matrix.mul_assoc]
  have hQ_det : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).mp hQ.isUnit
  have hQ_inv_mul : Q⁻¹ * Q = 1 := Matrix.nonsing_inv_mul Q hQ_det
  have hQ_mul_inv : Q * Q⁻¹ = 1 := Matrix.mul_nonsing_inv Q hQ_det
  have hQEQ : Q⁻¹ - Q⁻¹ * E * Q⁻¹ = Mε := by
    rw [hE_wood, Matrix.mul_sub, Matrix.sub_mul]
    simp only [Matrix.mul_assoc, hQ_mul_inv, Matrix.mul_one]
    rw [← Matrix.mul_assoc Q⁻¹ Q Mε, hQ_inv_mul, Matrix.one_mul, sub_sub_cancel]
  have hQH : (Q + H⁻¹)⁻¹ = Q⁻¹ - Q⁻¹ * (H + Q⁻¹)⁻¹ * Q⁻¹ := by
    have hw := PosDef.woodbury_inv_eq_sub' hQ hH.inv (1 : Matrix n n ℝ)
    have hHinv : (H⁻¹)⁻¹ = H := Matrix.nonsing_inv_nonsing_inv H
      ((Matrix.isUnit_iff_isUnit_det H).mp hH.isUnit)
    simpa only [conjTranspose_one, Matrix.mul_one, Matrix.one_mul, hHinv] using hw
  have hHQ_eq : H + Q⁻¹ = E⁻¹ + P⁻¹ := by
    have hEinv_eq : E⁻¹ = Q⁻¹ + F * R⁻¹ * Fᵀ := Matrix.nonsing_inv_nonsing_inv _
      ((Matrix.isUnit_iff_isUnit_det _).mp hEinv_pos.isUnit)
    dsimp only [H]
    rw [hEinv_eq]
    abel
  have hEP : (E⁻¹ + P⁻¹)⁻¹ = E - E * (E + P)⁻¹ * E := by
    have hw := PosDef.woodbury_inv_eq_sub' hE.inv hP.inv (1 : Matrix n n ℝ)
    have hEinv : (E⁻¹)⁻¹ = E := Matrix.nonsing_inv_nonsing_inv E
      ((Matrix.isUnit_iff_isUnit_det E).mp hE.isUnit)
    have hPinv : (P⁻¹)⁻¹ = P := Matrix.nonsing_inv_nonsing_inv P
      ((Matrix.isUnit_iff_isUnit_det P).mp hP.isUnit)
    simpa only [conjTranspose_one, Matrix.mul_one, Matrix.one_mul, hEinv, hPinv, add_comm P E] using
      hw
  have hL_tr : Lᵀ = Q⁻¹ * E := by
    have hQtr : (Q⁻¹)ᵀ = Q⁻¹ := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using hQ.inv.isHermitian.eq
    have hEtr : Eᵀ = E := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using hE.isHermitian.eq
    dsimp only [L]
    rw [Matrix.transpose_mul, hQtr, hEtr]
  rw [hRic_eq]
  change (Q + H⁻¹)⁻¹ = _
  rw [hQH, hHQ_eq, hEP, hL_tr]
  calc Q⁻¹ - Q⁻¹ * (E - E * (E + P)⁻¹ * E) * Q⁻¹
      = (Q⁻¹ - Q⁻¹ * E * Q⁻¹) + (Q⁻¹ * E) * (E + P)⁻¹ * (E * Q⁻¹) := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]; abel
    _ = Mε + (Q⁻¹ * E) * (E + P)⁻¹ * (E * Q⁻¹) := by rw [hQEQ]

/-- Positive definiteness of `Mε = F * (R + Fᵀ * Q * F)⁻¹ * Fᵀ` when `A` is invertible, `B` has
full row rank (`Function.Surjective B.mulVecLin`), and `Q, R` are positive definite. -/
theorem posDef_riccatiMε {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    (hA : IsUnit A) (hB : Function.Surjective B.mulVecLin) (hQ : Q.PosDef) (hR : R.PosDef) :
    let F : Matrix n m ℝ := A⁻¹ * B
    (F * (R + Fᵀ * Q * F)⁻¹ * Fᵀ).PosDef := by
  intro F
  have hmid : (R + Fᵀ * Q * F).PosDef := by
    refine hR.add_posSemidef ?_
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      hQ.posSemidef.conjTranspose_mul_mul_same F
  have hF_inj : Function.Injective Fᵀ.mulVec := by
    intro x y hxy
    let z : n → ℝ := x - y
    have hFz : Fᵀ *ᵥ z = 0 := by dsimp only [z]; rw [mulVec_sub, hxy, sub_self]
    have hF_tr : Fᵀ = Bᵀ * (A⁻¹)ᵀ := by dsimp only [F]; rw [Matrix.transpose_mul]
    let z' : n → ℝ := (A⁻¹)ᵀ *ᵥ z
    have hBz' : Bᵀ *ᵥ z' = 0 := by
      dsimp only [z']
      rw [mulVec_mulVec, ← hF_tr, hFz]
    obtain ⟨w, hw⟩ := hB z'
    have hdot : z' ⬝ᵥ z' = 0 := by
      change B *ᵥ w = z' at hw
      calc z' ⬝ᵥ z' = z' ⬝ᵥ (B *ᵥ w) := by rw [← hw]
        _ = (Bᵀ *ᵥ z') ⬝ᵥ w := by rw [dotProduct_mulVec, ← mulVec_transpose]
        _ = 0 := by rw [hBz', zero_dotProduct]
    have hz'_zero : z' = 0 := by
      ext i
      have hsum : ∑ j : n, z' j * z' j = 0 := hdot
      have hterm := Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ mul_self_nonneg (z' j)) |>.mp
        hsum i (Finset.mem_univ i)
      exact mul_self_eq_zero.mp hterm
    have hAdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
    have hz_zero : z = 0 := by
      calc z = 1 *ᵥ z := (one_mulVec z).symm
        _ = (Aᵀ * (A⁻¹)ᵀ) *ᵥ z := by
            rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul A hAdet, Matrix.transpose_one]
        _ = Aᵀ *ᵥ z' := (mulVec_mulVec z Aᵀ (A⁻¹)ᵀ).symm
        _ = 0 := by rw [hz'_zero, mulVec_zero]
    exact sub_eq_zero.mp hz_zero
  have hMε := hmid.inv.conjTranspose_mul_mul_same hF_inj
  simpa only [conjTranspose_eq_transpose_of_trivial, transpose_transpose] using hMε

/-- Positivity of the contraction parameters `ζ` and `ε` in `lemma:contraction`
(`root.tex:1586-1593`). -/
theorem riccatiStep_contraction_params
    {n m : Type*} [Fintype n] [DecidableEq n] [Nonempty n] [Fintype m] [DecidableEq m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    (hA : IsUnit A) (hB : Function.Surjective B.mulVecLin) (hQ : Q.PosDef) (hR : R.PosDef) :
    let F : Matrix n m ℝ := A⁻¹ * B
    let ζ : ℝ := ‖(Q + Q * F * R⁻¹ * Fᵀ * Q)⁻¹‖
    let ε : ℝ := (posDef_riccatiMε hA hB hQ hR).isHermitian.minEigenvalue
    0 < ζ ∧ 0 < ε ∧ ζ / (ζ + ε) < 1 := by
  intro F ζ ε
  have hZ_den : (Q + Q * F * R⁻¹ * Fᵀ * Q).PosDef := by
    have hFRF : (F * R⁻¹ * Fᵀ).PosSemidef := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using
        hR.inv.posSemidef.mul_mul_conjTranspose_same F
    have hQFRFQ : (Q * F * R⁻¹ * Fᵀ * Q).PosSemidef := by
      have hQtr : Qᴴ = Q := hQ.isHermitian.eq
      have heq : Q * F * R⁻¹ * Fᵀ * Q = Qᴴ * (F * R⁻¹ * Fᵀ) * Q := by
        rw [hQtr]; simp only [Matrix.mul_assoc]
      rw [heq]
      exact hFRF.conjTranspose_mul_mul_same Q
    exact hQ.add_posSemidef (by simpa only [Matrix.mul_assoc] using hQFRFQ)
  have hZ : (Q + Q * F * R⁻¹ * Fᵀ * Q)⁻¹.PosDef := hZ_den.inv
  have hζ : 0 < ζ := by
    dsimp only [ζ]
    rw [hZ.posSemidef.l2_opNorm_eq_maxEigenvalue]
    exact hZ.minEigenvalue_pos.trans_le hZ.isHermitian.minEigenvalue_le_maxEigenvalue
  have hε : 0 < ε := (posDef_riccatiMε hA hB hQ hR).minEigenvalue_pos
  exact ⟨hζ, hε, (div_lt_one (by linarith)).mpr (by linarith)⟩

/-- **`Lemma` (`lemma:contraction`, `root.tex:1581-1594`)**:
strict contraction of the discrete-time Riccati operator `riccatiStep A B Q R` in the
Förstner–Moonen Riemannian metric `forstnerDist` whenever `A` is invertible, `B` has full
row rank (`Function.Surjective B.mulVecLin`), and `Q, R ∈ 𝕊_{++}`. -/
theorem riccatiStep_forstnerDist_le
    {n m : Type*} [Fintype n] [DecidableEq n] [Nonempty n] [Fintype m] [DecidableEq m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    (hA : IsUnit A) (hB : Function.Surjective B.mulVecLin) (hQ : Q.PosDef) (hR : R.PosDef)
    {Y Z : Matrix n n ℝ} (hY : Y.PosDef) (hZ : Z.PosDef) :
    let F : Matrix n m ℝ := A⁻¹ * B
    let ζ : ℝ := ‖(Q + Q * F * R⁻¹ * Fᵀ * Q)⁻¹‖
    let ε : ℝ := (posDef_riccatiMε hA hB hQ hR).isHermitian.minEigenvalue
    forstnerDist (riccatiStep A B Q R Y) (riccatiStep A B Q R Z) ≤
      (ζ / (ζ + ε)) * forstnerDist Y Z := by
  intro F ζ ε
  have hparams := riccatiStep_contraction_params hA hB hQ hR
  obtain ⟨hζ_pos, hε_pos, _⟩ := hparams
  let Mε : Matrix n n ℝ := F * (R + Fᵀ * Q * F)⁻¹ * Fᵀ
  let E : Matrix n n ℝ := (Q⁻¹ + F * R⁻¹ * Fᵀ)⁻¹
  let L : Matrix n n ℝ := E * Q⁻¹
  have hMε : Mε.PosDef := posDef_riccatiMε hA hB hQ hR
  have hFRF_psd : (F * R⁻¹ * Fᵀ).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      hR.inv.posSemidef.mul_mul_conjTranspose_same F
  have hEinv_pos : (Q⁻¹ + F * R⁻¹ * Fᵀ).PosDef := hQ.inv.add_posSemidef hFRF_psd
  have hE : E.PosDef := hEinv_pos.inv
  have hEinv_eq : E⁻¹ = Q⁻¹ + F * R⁻¹ * Fᵀ :=
    Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hEinv_pos.isUnit)
  have hL_unit : IsUnit L := hE.isUnit.mul hQ.inv.isUnit
  have hLtr_unit : IsUnit Lᵀ := isUnit_transpose hL_unit
  have hRY : (riccatiStep A B Q R Y).PosDef := posDef_riccatiStep A B hQ hR hY.posSemidef
  have hRZ : (riccatiStep A B Q R Z).PosDef := posDef_riccatiStep A B hQ hR hZ.posSemidef
  have hA_conj_pos : ∀ {W : Matrix n n ℝ}, W.PosDef → (Aᵀ * W * A).PosDef :=
    fun {W} hW ↦ posDef_conj_left hA hW
  have hAY : (Aᵀ * Y * A).PosDef := hA_conj_pos hY
  have hAZ : (Aᵀ * Z * A).PosDef := hA_conj_pos hZ
  have hinv_conj_pos : ∀ {W : Matrix n n ℝ}, W.PosDef →
      (Lᵀ * (E + Aᵀ * W * A)⁻¹ * L).PosDef := fun {W} hW ↦
    posDef_conj_left hL_unit (hE.add (hA_conj_pos hW)).inv
  have hLY : (Lᵀ * (E + Aᵀ * Y * A)⁻¹ * L).PosDef := hinv_conj_pos hY
  have hLZ : (Lᵀ * (E + Aᵀ * Z * A)⁻¹ * L).PosDef := hinv_conj_pos hZ
  let Zmat : Matrix n n ℝ := (Q + Q * F * R⁻¹ * Fᵀ * Q)⁻¹
  have hZmat_eq : Zmat = Lᵀ * E⁻¹ * L := by
    have hQ_det : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).mp hQ.isUnit
    have hQ_mul_inv : Q * Q⁻¹ = 1 := Matrix.mul_nonsing_inv Q hQ_det
    have hQ_inv_mul : Q⁻¹ * Q = 1 := Matrix.nonsing_inv_mul Q hQ_det
    have hE_det : IsUnit E.det := (Matrix.isUnit_iff_isUnit_det E).mp hE.isUnit
    have hE_inv_mul : E⁻¹ * E = 1 := Matrix.nonsing_inv_mul E hE_det
    have hLtr_eq : Lᵀ = Q⁻¹ * E := by
      have hQtr : (Q⁻¹)ᵀ = Q⁻¹ := by
        simpa only [conjTranspose_eq_transpose_of_trivial] using hQ.inv.isHermitian.eq
      have hEtr : Eᵀ = E := by
        simpa only [conjTranspose_eq_transpose_of_trivial] using hE.isHermitian.eq
      dsimp only [L]
      rw [Matrix.transpose_mul, hQtr, hEtr]
    have hLEL : Lᵀ * E⁻¹ * L = Q⁻¹ * E * Q⁻¹ := by
      rw [hLtr_eq]
      calc (Q⁻¹ * E) * E⁻¹ * (E * Q⁻¹)
          = Q⁻¹ * (E * (E⁻¹ * E)) * Q⁻¹ := by simp only [Matrix.mul_assoc]
        _ = Q⁻¹ * E * Q⁻¹ := by rw [hE_inv_mul, Matrix.mul_one]
    have hden_eq : Q + Q * F * R⁻¹ * Fᵀ * Q = Q * E⁻¹ * Q := by
      rw [hEinv_eq, Matrix.mul_add, Matrix.add_mul, hQ_mul_inv, Matrix.one_mul]
      congr 1
      simp only [Matrix.mul_assoc]
    rw [hLEL]
    refine Matrix.inv_eq_right_inv ?_
    rw [hden_eq]
    calc (Q * E⁻¹ * Q) * (Q⁻¹ * E * Q⁻¹)
        = Q * (E⁻¹ * ((Q * Q⁻¹) * E)) * Q⁻¹ := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hQ_mul_inv, Matrix.one_mul, hE_inv_mul, Matrix.mul_one, hQ_mul_inv]
  have hZmat_pos : Zmat.PosDef := hZmat_eq ▸ posDef_conj_left hL_unit hE.inv
  let c : ℝ := ζ / ε
  have hc_pos : 0 < c := div_pos hζ_pos hε_pos
  have hbound : ∀ {W : Matrix n n ℝ}, W.PosDef →
      Lᵀ * (E + Aᵀ * W * A)⁻¹ * L ≤ c • Mε := fun {W} hW ↦ by
    have hE_le : E ≤ E + Aᵀ * W * A := le_add_of_nonneg_right (hA_conj_pos hW).posSemidef.nonneg
    have hinv_le : (E + Aᵀ * W * A)⁻¹ ≤ E⁻¹ := hE.inv_le_inv hE_le
    have hconj_le : Lᵀ * (E + Aᵀ * W * A)⁻¹ * L ≤ Lᵀ * E⁻¹ * L := by
      have hdiff : Lᵀ * E⁻¹ * L - Lᵀ * (E + Aᵀ * W * A)⁻¹ * L =
          Lᵀ * (E⁻¹ - (E + Aᵀ * W * A)⁻¹) * L := by
        rw [Matrix.mul_sub, Matrix.sub_mul]
      have hst : (Lᵀ)ᴴ = L := by rw [conjTranspose_eq_transpose_of_trivial, transpose_transpose]
      rw [Matrix.le_iff, hdiff]
      nth_rw 1 [← hst]
      exact (Matrix.le_iff.mp hinv_le).mul_mul_conjTranspose_same Lᵀ
    have hZ_le_ζ : Zmat ≤ ζ • (1 : Matrix n n ℝ) :=
      posSemidef_le_l2_opNorm_smul_one hZmat_pos.posSemidef
    have hζ_le_cM : ζ • (1 : Matrix n n ℝ) ≤ c • Mε := by
      have h1 := smul_le_smul_of_nonneg_left (minEigenvalue_smul_one_le hMε.isHermitian) hc_pos.le
      rw [smul_smul, show c * ε = ζ by dsimp only [c]; exact div_mul_cancel₀ ζ hε_pos.ne'] at h1
      exact h1
    exact hconj_le.trans (hZmat_eq ▸ hZ_le_ζ.trans hζ_le_cM)
  have hinv_Y := inv_riccatiStep_eq_add_woodbury B hA hQ hR hY
  have hinv_Z := inv_riccatiStep_eq_add_woodbury B hA hQ hR hZ
  have hshift := forstnerDist_add_posDef_le hc_pos hMε hLY hLZ (hbound hY) (hbound hZ)
  have hc_ratio : c / (c + 1) = ζ / (ζ + ε) := by
    dsimp only [c]
    rw [div_div, mul_add, mul_div_cancel₀ _ hε_pos.ne', mul_one]
  have hL_conj :
      forstnerDist (Lᵀ * (E + Aᵀ * Y * A)⁻¹ * L) (Lᵀ * (E + Aᵀ * Z * A)⁻¹ * L) =
        forstnerDist (E + Aᵀ * Y * A) (E + Aᵀ * Z * A) := by
    have hst : (Lᵀ)ᴴ = L := by rw [conjTranspose_eq_transpose_of_trivial, transpose_transpose]
    nth_rw 2 [← hst]
    nth_rw 4 [← hst]
    rw [forstnerDist_conj_of_isUnit (hE.add hAY).inv (hE.add hAZ).inv hLtr_unit,
      forstnerDist_inv (hE.add hAY) (hE.add hAZ)]
  have hadd_le :
      forstnerDist (E + Aᵀ * Y * A) (E + Aᵀ * Z * A) ≤
        forstnerDist (Aᵀ * Y * A) (Aᵀ * Z * A) :=
    forstnerDist_add_le hE hAY hAZ
  have hA_conj :
      forstnerDist (Aᵀ * Y * A) (Aᵀ * Z * A) = forstnerDist Y Z := by
    have hst : (Aᵀ)ᴴ = A := by rw [conjTranspose_eq_transpose_of_trivial, transpose_transpose]
    nth_rw 2 [← hst]
    nth_rw 4 [← hst]
    exact forstnerDist_conj_of_isUnit hY hZ (isUnit_transpose hA)
  rw [← forstnerDist_inv hRY hRZ, hinv_Y, hinv_Z]
  calc forstnerDist (Mε + Lᵀ * (E + Aᵀ * Y * A)⁻¹ * L) (Mε + Lᵀ * (E + Aᵀ * Z * A)⁻¹ * L)
      ≤ (c / (c + 1)) * forstnerDist (Lᵀ * (E + Aᵀ * Y * A)⁻¹ * L)
          (Lᵀ * (E + Aᵀ * Z * A)⁻¹ * L) := hshift
    _ = (ζ / (ζ + ε)) * forstnerDist (E + Aᵀ * Y * A) (E + Aᵀ * Z * A) := by
        rw [hc_ratio, hL_conj]
    _ ≤ (ζ / (ζ + ε)) * forstnerDist (Aᵀ * Y * A) (Aᵀ * Z * A) :=
        mul_le_mul_of_nonneg_left hadd_le (by positivity)
    _ = (ζ / (ζ + ε)) * forstnerDist Y Z := by rw [hA_conj]

end ShiftAndRiccatiContraction

end Papers.arxiv_2305_06010
