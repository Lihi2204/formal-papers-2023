module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mitchell Rimerman, Nate Strawn, "Numerical
   Approximation of Andrews Plots with Optimal Spatial-Spectral Smoothing", arXiv:2304.13239,
   https://arxiv.org/abs/2304.13239. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_13239.DataMatrixSVD

import Mathlib.Algebra.Order.Chebyshev

/-!
# Optimal Isometries from `ℝ^d` to Unbounded Eigenbases and `ℓ²(ℤ; ℂ)`

This module formalizes Section 2 (`Lemma 1` and `Theorem 1`) of Rimerman and Strawn,
*Numerical Approximation of Andrews Plots with Optimal Spatial-Spectral Smoothing*
(`arXiv:2304.13239`, `numericalAndrews.tex`), on top of `DataMatrixSVD`, using standard Lean axioms:

1. **Lemma 1 (`lemIsoFac`, `lemIsoFac_complex`, `isoOfBasis`)**: Factorization of real linear
   isometries `EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] H` through an orthonormal basis `u` of `ℝ^d`,
   complex-orthonormality under vanishing imaginary inner products, and construction of real linear
   isometries from orthonormal families.
2. **Theorem 1 (`thm1_complex_counterexample` and sharp repairs)**: Explicit counterexample showing
   that an unrestricted `ℝ`-linear isometry into complex `ℓ²(ℤ; ℂ)` can strictly beat the Ky Fan
   bound (`5 < 6`), together with the repaired sharp lower bound (`thm1_quadForm_lower_bound`,
   `thm1_lower_bound`, `thm1_lower_bound_of_isSelfAdjoint`), attainment (`thm1_attained`),
   uniqueness under distinct positive singular values (`thm1_quadForm_unique_minimizer`,
   `thm1_unique_minimizer`), and the Hermitian-symmetry `ℓ²(ℤ; ℂ)` specialization
   (`inner_im_zero_of_hermitian_l2Z`, `thm1_hermitian_l2Z`, `thm1_quadForm_hermitian_l2Z`).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Topology
open scoped InnerProductSpace LinearPMap Real Matrix ENNReal

namespace Papers.arxiv_2304_13239

/-- Local real inner-product space structure induced from a complex inner-product space. -/
local instance (priority := low) instIsometryOptimalityComplexToReal {G : Type*}
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] : InnerProductSpace ℝ G :=
  InnerProductSpace.complexToReal

/-! ### 2. Lemma 1: Isometric Factorization (`lemIsoFac`) -/

section Lemma1

/-- **Lemma 1 (`lemIsoFac`)**: Every real linear isometry `Φ : EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] H`
factors through any orthonormal basis `u` of `ℝ^d` via the orthonormal family
`φ i := Φ (u i)`. -/
theorem lemIsoFac {d : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Φ : EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] H)
    (u : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) :
    Orthonormal ℝ (fun i ↦ Φ (u i)) ∧ ∀ x, Φ x = ∑ i : Fin d, ⟪u i, x⟫_ℝ • Φ (u i) := by
  refine ⟨?_, fun x ↦ ?_⟩
  · rw [orthonormal_iff_ite]
    intro i j
    rw [Φ.inner_map_map, orthonormal_iff_ite.mp u.orthonormal i j]
  · conv_lhs => rw [← u.sum_repr' x]
    simp only [map_sum, map_smul]

/-- Complex-target specialization of Lemma 1: if `(⟪Φ x, Φ y⟫_ℂ).im = 0` for all `x, y`, then
`fun i ↦ Φ (u i)` is `ℂ`-orthonormal. -/
theorem lemIsoFac_complex {d : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Φ : EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] H)
    (u : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (him : ∀ x y : EuclideanSpace ℝ (Fin d), (⟪Φ x, Φ y⟫_ℂ).im = 0) :
    Orthonormal ℂ (fun i ↦ Φ (u i)) := by
  rw [orthonormal_iff_ite]
  intro i j
  refine Complex.ext ?_ (by rw [him]; split_ifs <;> simp)
  have hre : (⟪Φ (u i), Φ (u j)⟫_ℂ).re = ⟪Φ (u i), Φ (u j)⟫_ℝ := rfl
  rw [hre, Φ.inner_map_map, orthonormal_iff_ite.mp u.orthonormal i j]
  split_ifs <;> simp

/-- Construct a real linear isometry `EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] H` from an orthonormal
basis `u` of `ℝ^d` and an `ℝ`-orthonormal family `φ : Fin d → H`. -/
def isoOfBasis {d : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (φ : Fin d → H) (hφ : Orthonormal ℝ φ) :
    EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] H where
  toFun x := ∑ j : Fin d, ⟪u j, x⟫_ℝ • φ j
  map_add' x y := by
    simp only [inner_add_right, add_smul, Finset.sum_add_distrib]
  map_smul' r x := by
    simp only [inner_smul_right, RingHom.id_apply, smul_smul, Finset.smul_sum]
  norm_map' x := by
    refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
    rw [← real_inner_self_eq_norm_sq]
    change ⟪∑ j : Fin d, ⟪u j, x⟫_ℝ • φ j, ∑ l : Fin d, ⟪u l, x⟫_ℝ • φ l⟫_ℝ = ‖x‖ ^ 2
    rw [sum_inner]
    have hterm : ∀ j : Fin d,
        ⟪⟪u j, x⟫_ℝ • φ j, ∑ l : Fin d, ⟪u l, x⟫_ℝ • φ l⟫_ℝ = ⟪u j, x⟫_ℝ ^ 2 :=
      fun j ↦ by
        rw [inner_sum, Finset.sum_eq_single j]
        · rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
            hφ.1 j]; ring
        · intro l _ hlj
          rw [inner_smul_left, inner_smul_right, hφ.2 hlj.symm, mul_zero, mul_zero]
        · intro hj; exact absurd (Finset.mem_univ _) hj
    simp_rw [hterm]
    simpa only [Real.norm_eq_abs, sq_abs] using (u.sum_sq_norm_inner_right x)

/-- Definitional expansion of `isoOfBasis`. -/
theorem isoOfBasis_def {d : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (φ : Fin d → H) (hφ : Orthonormal ℝ φ) :
    (isoOfBasis u φ hφ : EuclideanSpace ℝ (Fin d) → H) =
      fun x ↦ ∑ j : Fin d, ⟪u j, x⟫_ℝ • φ j := by
  unfold isoOfBasis; rfl

/-- Pointwise evaluation of `isoOfBasis`. -/
@[simp]
theorem isoOfBasis_apply {d : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (φ : Fin d → H) (hφ : Orthonormal ℝ φ) (x : EuclideanSpace ℝ (Fin d)) :
    isoOfBasis u φ hφ x = ∑ j : Fin d, ⟪u j, x⟫_ℝ • φ j := by
  unfold isoOfBasis; rfl

/-- `isoOfBasis` maps each basis vector `u j` to `φ j`. -/
theorem isoOfBasis_basis {d : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (φ : Fin d → H) (hφ : Orthonormal ℝ φ) (j : Fin d) :
    isoOfBasis u φ hφ (u j) = φ j := by
  rw [isoOfBasis_apply, Finset.sum_eq_single j]
  · rw [orthonormal_iff_ite.mp u.orthonormal j j, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
      one_smul]
  · intro l _ hlj
    rw [orthonormal_iff_ite.mp u.orthonormal l j, ite_eq_right_iff.mpr (fun h ↦ absurd h hlj),
      zero_smul]
  · intro hj; exact absurd (Finset.mem_univ _) hj

/-- Every `ℂ`-orthonormal family is `ℝ`-orthonormal. -/
theorem orthonormal_real_of_complex {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {φ : ι → H} (hφ : Orthonormal ℂ φ) : Orthonormal ℝ φ := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  change (⟪φ i, φ j⟫_ℂ).re = _
  rw [orthonormal_iff_ite.mp hφ i j]
  split_ifs <;> simp

/-- An `isoOfBasis` built from a `ℂ`-orthonormal family has real inner products. -/
theorem inner_im_zero_isoOfBasis {d : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H]
    (u : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (φ : Fin d → H) (hφ : Orthonormal ℂ φ) (y z : EuclideanSpace ℝ (Fin d)) :
    (⟪isoOfBasis u φ (orthonormal_real_of_complex hφ) y,
      isoOfBasis u φ (orthonormal_real_of_complex hφ) z⟫_ℂ).im = 0 := by
  simp only [isoOfBasis_apply, ← Complex.coe_smul, sum_inner, inner_sum, inner_smul_left,
    inner_smul_right, Complex.conj_ofReal]
  have him : ∀ j l : Fin d, (⟪φ j, φ l⟫_ℂ).im = 0 := fun j l ↦ by
    rw [orthonormal_iff_ite.mp hφ j l]
    split_ifs <;> simp
  simp [Complex.im_sum, him]

end Lemma1

/-! ### 3. Theorem 1: Complex Counterexample and Sharp Repairs -/

section Theorem1

/-- **Theorem 1 complex counterexample**: an unrestricted `ℝ`-linear isometry from `ℝ²` into
complex `ℓ²(ℤ; ℂ)` can achieve objective `5 < 6 = ∑ λ_j(A) σ_j(X)²`, showing that Theorem 1
requires vanishing imaginary inner products (`(⟪Φ y, Φ z⟫_ℂ).im = 0`, e.g. Hermitian symmetry). -/
theorem thm1_complex_counterexample :
    let x : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![2, 0], WithLp.toLp 2 ![0, 1]]
    let A : lp (fun _ : ℤ ↦ ℂ) 2 →ₗ.[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 :=
      diagLpZOp (fun k : ℤ ↦ (k : ℝ) ^ 2 + 1)
    let Φ : EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] lp (fun _ : ℤ ↦ ℂ) 2 :=
      { toFun y := ((y 0 : ℂ) + Complex.I * (y 1 : ℂ)) • lpZBasis 0
        map_add' y z := by
          simp only [WithLp.ofLp_add, Pi.add_apply, Complex.ofReal_add, ← add_smul]
          congr 1; ring
        map_smul' r y := by
          ext k
          simp only [RingHom.id_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
            Complex.ofReal_mul, lp.coeFn_smul]
          change ((r : ℂ) * (y 0 : ℂ) + Complex.I * ((r : ℂ) * (y 1 : ℂ))) * lpZBasis 0 k =
            (r : ℂ) * (((y 0 : ℂ) + Complex.I * (y 1 : ℂ)) * lpZBasis 0 k)
          ring
        norm_map' y := by
          change ‖((y 0 : ℂ) + Complex.I * (y 1 : ℂ)) • lpZBasis 0‖ = ‖y‖
          rw [norm_smul, lpZBasis.orthonormal.1 0, mul_one]
          have h1 : ‖(y 0 : ℂ) + Complex.I * (y 1 : ℂ)‖ =
              Real.sqrt (y 0 ^ 2 + y 1 ^ 2) := by
            rw [Complex.norm_def, Complex.normSq_apply]
            simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
              Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, add_zero, Complex.add_im,
              Complex.mul_im, one_mul, zero_add]
            congr 1; ring
          have h2 : ‖y‖ = Real.sqrt (y 0 ^ 2 + y 1 ^ 2) := by
            rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
          rw [h1, h2] }
    IsSelfAdjoint A ∧ A.HasCompactResolvent ∧ A.HasLowerBound 1 ∧
      StrictAnti (sigmaPad (dataMatrix x)) ∧ (∀ j : Fin 2, 0 < sigmaPad (dataMatrix x) j) ∧
      ∃ hdom : ∀ i : Fin 2, Φ (x i) ∈ A.domain,
        (∑ i : Fin 2, RCLike.re ⟪A ⟨Φ (x i), hdom i⟩, Φ (x i)⟫_ℂ) = 5 ∧
        (∑ j : Fin 2, A.sortedEigenvalue j * sigmaPad (dataMatrix x) j ^ 2) = 6 := by
  intro x A Φ
  let ν : ℤ → ℝ := fun k ↦ (k : ℝ) ^ 2 + 1
  have hν_eval : ∀ m : ℕ, (ν ∘ intEquivNat.symm) m = (((m + 1) / 2 : ℕ) : ℝ) ^ 2 + 1 :=
    fun m ↦ by
      have hk_sq : (intEquivNat.symm m : ℝ) ^ 2 = ((intEquivNat.symm m).natAbs : ℝ) ^ 2 := by
        rw [← Int.cast_pow, ← Int.natAbs_sq, Int.cast_pow, Int.cast_natCast]
      simp only [Function.comp_apply, ν, hk_sq, natAbs_intEquivNat_symm]
  have hmono : Monotone (ν ∘ intEquivNat.symm) := fun a b hab ↦ by
    rw [hν_eval a, hν_eval b]
    have hdiv : ((a + 1) / 2 : ℕ) ≤ (b + 1) / 2 := Nat.div_le_div_right (Nat.add_le_add_right hab 1)
    have hcast : (((a + 1) / 2 : ℕ) : ℝ) ≤ ((b + 1) / 2 : ℕ) := Nat.cast_le.mpr hdiv
    nlinarith
  have htend : Tendsto (ν ∘ intEquivNat.symm) atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro B
    obtain ⟨K, hK⟩ := exists_nat_gt B
    refine ⟨2 * K, fun m hm ↦ ?_⟩
    rw [hν_eval m]
    have hdiv : K ≤ (m + 1) / 2 := by omega
    have hcast : (K : ℝ) ≤ ((m + 1) / 2 : ℕ) := Nat.cast_le.mpr hdiv
    nlinarith [sq_nonneg (((m + 1) / 2 : ℕ) : ℝ)]
  have hord := isOrderedEigenbasis_diagLpZOp_zigzag hmono htend
  have hadj := isFormalAdjoint_diagLpZOp ν
  have hsort := hord.sortedEigenvalue_eq hadj
  have hsa : IsSelfAdjoint A := isSelfAdjoint_diagLpZOp ν
  have hres : A.HasCompactResolvent := hasCompactResolvent_diagLpZOp_of_tendsto htend
  have hlb : A.HasLowerBound 1 := fun ψ ↦ by
    let ψ₀ : lp (fun _ : ℤ ↦ ℂ) 2 := ψ
    let Aψ₀ : lp (fun _ : ℤ ↦ ℂ) 2 := A ψ
    change 1 * ‖ψ₀‖ ^ 2 ≤ RCLike.re ⟪ψ₀, Aψ₀⟫_ℂ
    rw [one_mul, RCLike.re_to_complex, lp.inner_eq_tsum,
      Complex.re_tsum (lp.summable_inner ψ₀ Aψ₀), lp.norm_eq_tsum_rpow (by norm_num)]
    have hsq_sum :
        ((∑' k : ℤ, ‖ψ₀ k‖ ^ (2 : ℝ≥0∞).toReal) ^ ((1 : ℝ) / (2 : ℝ≥0∞).toReal)) ^ 2 =
          ∑' k : ℤ, ‖ψ₀ k‖ ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (tsum_nonneg fun _ ↦ by positivity)]
      simp [ENNReal.toReal_ofNat]
    rw [hsq_sum]
    have hsumm_ψ : Summable (fun k : ℤ ↦ ‖ψ₀ k‖ ^ 2) := by
      have h := (lp.hasSum_norm (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) ψ₀).summable
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using h
    have hsumm_re : Summable (fun k : ℤ ↦ (⟪ψ₀ k, Aψ₀ k⟫_ℂ).re) :=
      Complex.reCLM.summable (lp.summable_inner ψ₀ Aψ₀)
    refine Summable.tsum_le_tsum (fun k ↦ ?_) hsumm_ψ hsumm_re
    have hA_k : Aψ₀ k = (ν k : ℂ) * ψ₀ k := diagLpZOp_apply ν ψ k
    rw [hA_k, RCLike.inner_apply, mul_assoc, Complex.re_ofReal_mul]
    have hself : (ψ₀ k * (starRingEnd ℂ) (ψ₀ k)).re = ‖ψ₀ k‖ ^ 2 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    rw [hself]
    have hν1 : 1 ≤ ν k := by dsimp [ν]; linarith [sq_nonneg (k : ℝ)]
    exact le_mul_of_one_le_left (sq_nonneg _) hν1
  let D_ref0 : Matrix.CompactSVD 2 2 2 := ⟨1, ![2, 1], 1⟩
  let D_ref : Matrix.CompactSVD 2 2 (min 2 2) := D_ref0
  have hD_ref : D_ref.IsOrderedThinSVD (dataMatrix x) := by
    refine ⟨⟨show Matrix.IsOrthonormalCols D_ref0.U from Matrix.isOrthonormalCols_one,
      show Matrix.IsOrthonormalCols D_ref0.V from Matrix.isOrthonormalCols_one, fun i ↦ by
      fin_cases i <;> norm_num [D_ref, D_ref0], ?_⟩, fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp at hij <;> norm_num [D_ref, D_ref0]⟩
    have hsum2 : ∀ g : Fin (min 2 2) → ℝ,
        ∑ k : Fin (min 2 2), g k = g ⟨0, by decide⟩ + g ⟨1, by decide⟩ :=
      fun g ↦ Fin.sum_univ_two g
    ext r i
    fin_cases r <;> fin_cases i <;>
      simp only [dataMatrix_apply, Matrix.CompactSVD.eval_apply, D_ref, D_ref0] <;>
      rw [hsum2] <;> simp [x]
  have hs_eq : (Matrix.canonicalFullSVD (dataMatrix x)).toThin.s = D_ref.s :=
    (Matrix.isFullSVD_canonicalFullSVD (dataMatrix x)).toOrderedThinSVD.singularValues_unique hD_ref
  have hs0 : sigmaPad (dataMatrix x) 0 = 2 := by
    rw [sigmaPad_apply_lt _ (by decide)]
    exact congrFun hs_eq ⟨0, by decide⟩
  have hs1 : sigmaPad (dataMatrix x) 1 = 1 := by
    rw [sigmaPad_apply_lt _ (by decide)]
    exact congrFun hs_eq ⟨1, by decide⟩
  have hstrict : StrictAnti (sigmaPad (dataMatrix x)) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp only [Fin.mk_lt_mk] at hij
    · exact absurd hij (lt_irrefl _)
    · change sigmaPad (dataMatrix x) 1 < sigmaPad (dataMatrix x) 0
      rw [hs0, hs1]; norm_num
    · exact absurd hij (by decide)
    · exact absurd hij (lt_irrefl _)
  have hpos : ∀ j : Fin 2, 0 < sigmaPad (dataMatrix x) j := fun j ↦ by
    fin_cases j
    · change 0 < sigmaPad (dataMatrix x) 0; rw [hs0]; norm_num
    · change 0 < sigmaPad (dataMatrix x) 1; rw [hs1]; norm_num
  have h0_eq : lpZBasis 0 = lpZBasisZigzag 0 := by simp
  have hdom : ∀ i : Fin 2, Φ (x i) ∈ A.domain := fun i ↦ by
    have hx : Φ (x i) = ((x i 0 : ℂ) + Complex.I * (x i 1 : ℂ)) • lpZBasis 0 := rfl
    rw [hx, h0_eq]
    exact A.domain.smul_mem _ (hord.mem_domain 0)
  refine ⟨hsa, hres, hlb, hstrict, hpos, hdom, ?_, ?_⟩
  · have hΦ0 : Φ (x 0) = (2 : ℂ) • lpZBasis 0 := by simp [Φ, x]
    have hΦ1 : Φ (x 1) = Complex.I • lpZBasis 0 := by simp [Φ, x]
    have hA0 : A ⟨Φ (x 0), hdom 0⟩ = (2 : ℂ) • lpZBasis 0 := by
      have hsub : (⟨Φ (x 0), hdom 0⟩ : A.domain) =
          (2 : ℂ) • ⟨lpZBasisZigzag 0, hord.mem_domain 0⟩ := by
        apply Subtype.ext
        change Φ (x 0) = (2 : ℂ) • lpZBasisZigzag 0
        rw [hΦ0, h0_eq]
      rw [hsub, A.map_smul, hord.apply_eq 0, hν_eval 0]; simp
    have hA1 : A ⟨Φ (x 1), hdom 1⟩ = Complex.I • lpZBasis 0 := by
      have hsub : (⟨Φ (x 1), hdom 1⟩ : A.domain) =
          Complex.I • ⟨lpZBasisZigzag 0, hord.mem_domain 0⟩ := by
        apply Subtype.ext
        change Φ (x 1) = Complex.I • lpZBasisZigzag 0
        rw [hΦ1, h0_eq]
      rw [hsub, A.map_smul, hord.apply_eq 0, hν_eval 0]; simp
    rw [Fin.sum_univ_two, hA0, hA1, hΦ0, hΦ1]
    have h00 : ⟪lpZBasis 0, lpZBasis 0⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, lpZBasis.orthonormal.1 0]; simp
    rw [inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right, h00]
    simp; norm_num
  · rw [Fin.sum_univ_two, hsort]
    simp only [Fin.val_zero, Fin.val_one]
    rw [hν_eval 0, hν_eval 1, hs0, hs1]
    norm_num

private lemma summable_abs_mul_repr_sq_of_mem_domain {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {A : H →ₗ.[ℂ] H} (hA : A.IsFormalAdjoint A)
    {e : HilbertBasis ℕ ℂ H} {lam : ℕ → ℝ} (he : A.IsOrderedEigenbasis e lam)
    {ψ : H} (hψ : ψ ∈ A.domain) :
    Summable (fun m : ℕ ↦ |lam m| * ‖e.repr ψ m‖ ^ 2) := by
  have h1 : Summable (fun m : ℕ ↦ ‖e.repr ψ m‖ ^ 2) := by
    simpa [ENNReal.toReal_ofNat] using (memℓp_gen_iff (by norm_num)).mp (e.repr ψ).2
  have h2 : Summable (fun m : ℕ ↦ ‖e.repr (A ⟨ψ, hψ⟩) m‖ ^ 2) := by
    simpa [ENNReal.toReal_ofNat] using (memℓp_gen_iff (by norm_num)).mp (e.repr (A ⟨ψ, hψ⟩)).2
  refine ((h1.add h2).mul_left (1 / 2)).of_nonneg_of_le (fun _ ↦ by positivity) fun m ↦ ?_
  rw [he.repr_apply hA ⟨ψ, hψ⟩ m, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
  nlinarith [sq_nonneg (|lam m| - 1), sq_nonneg ‖e.repr ψ m‖]

private lemma norm_repr_linearComb_sum {n r : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (e : HilbertBasis ℕ ℂ H) (c : Fin n → Fin r → ℝ)
    (φ : Fin r → H) (x_img : Fin n → H) (hx : ∀ i, x_img i = ∑ j : Fin r, c i j • φ j)
    (w : Fin r → ℝ) (hw : ∀ j l : Fin r, ∑ i : Fin n, c i j * c i l = if j = l then w j else 0)
    (m : ℕ) :
    ∑ i : Fin n, ‖e.repr (x_img i) m‖ ^ 2 = ∑ j : Fin r, w j * ‖e.repr (φ j) m‖ ^ 2 := by
  have hrepr : ∀ i : Fin n, e.repr (x_img i) m = ∑ j : Fin r, (c i j : ℂ) * e.repr (φ j) m := by
    intro i
    rw [hx i, map_sum]
    simp only [lp.coeFn_sum, Finset.sum_apply, ← Complex.coe_smul, map_smul, lp.coeFn_smul,
      Pi.smul_apply, smul_eq_mul]
  have hsq : ∀ i : Fin n,
      ‖e.repr (x_img i) m‖ ^ 2 =
        ∑ j : Fin r, ∑ l : Fin r,
          (c i j * c i l) * (e.repr (φ j) m * star (e.repr (φ l) m)).re :=
    fun i ↦ by
      rw [hrepr i, ← Complex.ofReal_re (‖∑ j : Fin r, (c i j : ℂ) * e.repr (φ j) m‖ ^ 2)]
      have hns : ((‖∑ j : Fin r, (c i j : ℂ) * e.repr (φ j) m‖ ^ 2 : ℝ) : ℂ) =
          (∑ j : Fin r, (c i j : ℂ) * e.repr (φ j) m) *
            star (∑ l : Fin r, (c i l : ℂ) * e.repr (φ l) m) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hns, star_sum, Finset.sum_mul]
      simp only [Finset.mul_sum, Complex.re_sum, star_mul']
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      have hconj : star (c i l : ℂ) = (c i l : ℂ) := Complex.conj_ofReal _
      have hmul :
          ((c i j : ℂ) * e.repr (φ j) m) * (star (c i l : ℂ) * star (e.repr (φ l) m)) =
            ((c i j * c i l : ℝ) : ℂ) * (e.repr (φ j) m * star (e.repr (φ l) m)) := by
        rw [hconj]; push_cast; ring
      rw [hmul, Complex.re_ofReal_mul]
  simp_rw [hsq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, hw j, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ]
  simp only [↓reduceIte]
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

/-- **Repaired Theorem 1 (quadratic-form lower bound)**: holds for every `H^1`/quadratic-form
admissible isometry satisfying `(⟪Φ y, Φ z⟫_ℂ).im = 0`. -/
theorem thm1_quadForm_lower_bound {d n : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {A : H →ₗ.[ℂ] H} (hA : A.IsFormalAdjoint A)
    {e : HilbertBasis ℕ ℂ H} {lam : ℕ → ℝ} (he : A.IsOrderedEigenbasis e lam)
    (Φ : EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] H)
    (x : Fin n → EuclideanSpace ℝ (Fin d))
    (hsum : ∀ i : Fin n, Summable (fun m : ℕ ↦ |lam m| * ‖e.repr (Φ (x i)) m‖ ^ 2))
    (him : ∀ y z : EuclideanSpace ℝ (Fin d), (⟪Φ y, Φ z⟫_ℂ).im = 0) :
    ∑ j : Fin d, A.sortedEigenvalue j * sigmaPad (dataMatrix x) j ^ 2 ≤
      ∑ i : Fin n, A.spectralQuadForm (Φ (x i)) := by
  let X := dataMatrix x
  let u := leftSingularBasis X
  let r := X.rank
  have hr_le : r ≤ d :=
    le_trans (by simpa only [Fintype.card_fin] using X.rank_le_card_height) le_rfl
  let emb : Fin r → Fin d := fun j ↦ ⟨j.1, lt_of_lt_of_le j.2 hr_le⟩
  have hemb_inj : Function.Injective emb := fun _ _ h ↦ Fin.ext (Fin.mk.inj h)
  let φ : Fin r → H := fun j ↦ Φ (u (emb j))
  have hφ : Orthonormal ℂ φ :=
    (lemIsoFac_complex Φ u him).comp emb hemb_inj
  have hpos_r : ∀ j : Fin r, 0 < sigmaPad X (emb j) := fun j ↦
    (sigmaPad_pos_iff_lt_rank X (emb j)).mpr j.2
  have hzero_ge : ∀ j : Fin d, r ≤ j.1 → sigmaPad X j = 0 := fun j hj ↦ by
    by_contra hne
    have hpos := lt_of_le_of_ne (sigmaPad_nonneg X j) (Ne.symm hne)
    exact (Nat.not_lt_of_ge hj) ((sigmaPad_pos_iff_lt_rank X j).mp hpos)
  have hinner_zero : ∀ j : Fin d, r ≤ j.1 → ∀ i : Fin n, ⟪u j, x i⟫_ℝ = 0 := fun j hj i ↦ by
    have hsq := sum_inner_leftSingularVec_mul x j j
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hzero_ge j hj, zero_pow (by norm_num)] at hsq
    have hge : ∀ l : Fin n, 0 ≤ ⟪leftSingularVec X j, x l⟫_ℝ ^ 2 := fun _ ↦ sq_nonneg _
    have h_all : ∀ l ∈ Finset.univ, ⟪leftSingularVec X j, x l⟫_ℝ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun l _ ↦ hge l).mp (by simpa [sq] using hsq)
    have hz := sq_eq_zero_iff.mp (h_all i (Finset.mem_univ i))
    simpa [u, leftSingularBasis_apply] using hz
  have hΦx : ∀ i : Fin n, Φ (x i) = ∑ j : Fin r, ⟪u (emb j), x i⟫_ℝ • φ j := fun i ↦ by
    rw [(lemIsoFac Φ u).2 (x i)]
    symm
    refine Finset.sum_bij_ne_zero (fun j _ _ ↦ emb j) (fun _ _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ _ _ h ↦ hemb_inj h) (fun j _ hne ↦ ?_) (fun _ _ _ ↦ rfl)
    have hj_lt : j.1 < r := by
      by_contra! hj_ge
      rw [hinner_zero j hj_ge i, zero_smul] at hne
      exact hne rfl
    exact ⟨⟨j.1, hj_lt⟩, Finset.mem_univ _, hne, Fin.ext rfl⟩
  have hcoeff_prod : ∀ j l : Fin r,
      ∑ i : Fin n, ⟪u (emb j), x i⟫_ℝ * ⟪u (emb l), x i⟫_ℝ =
        if j = l then sigmaPad X (emb j) ^ 2 else 0 := fun j l ↦ by
    simpa [u, leftSingularBasis_apply, hemb_inj.eq_iff] using
      sum_inner_leftSingularVec_mul x (emb j) (emb l)
  have hD := Matrix.isFullSVD_canonicalFullSVD X
  have hThin := hD.toOrderedThinSVD.1
  have hφ_sum : ∀ j : Fin r, Summable (fun m : ℕ ↦ |lam m| * ‖e.repr (φ j) m‖ ^ 2) := by
    intro j
    have hj_lt : (emb j).1 < min d n := lt_of_lt_of_le j.2
      (le_min (by simpa using X.rank_le_card_height)
        (by simpa using X.rank_le_card_width))
    let j' : Fin (min d n) := ⟨j.1, hj_lt⟩
    have hmul := hThin.mulVec_col_V j'
    have hσ : (Matrix.canonicalFullSVD X).toThin.s j' = sigmaPad X (emb j) :=
      (sigmaPad_apply_lt X hj_lt).symm
    have hu_eq : u (emb j) = ∑ i : Fin n, ((sigmaPad X (emb j))⁻¹ *
        (Matrix.canonicalFullSVD X).toThin.V i j') • x i := by
      ext row
      have hr := congrFun hmul row
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, hσ,
        Matrix.FullSVD.toThin_U, Matrix.submatrix_apply, id_eq] at hr
      have hcast : Fin.castLE (min_le_left d n) j' = emb j := Fin.ext rfl
      rw [hcast, ← leftSingularVec_apply X (emb j) row, ← leftSingularBasis_apply] at hr
      have hsum_r :
          (∑ i : Fin n, ((sigmaPad X (emb j))⁻¹ *
              (Matrix.canonicalFullSVD X).toThin.V i j') • x i) row =
            (sigmaPad X (emb j))⁻¹ *
              ∑ i : Fin n, X row i * (Matrix.canonicalFullSVD X).toThin.V i j' := by
        simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
          smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [X, dataMatrix_apply]; ring
      rw [hsum_r, hr, inv_mul_cancel_left₀ (hpos_r j).ne']
    have hφ_eq : φ j = ∑ i : Fin n, ((sigmaPad X (emb j))⁻¹ *
        (Matrix.canonicalFullSVD X).toThin.V i j') • Φ (x i) := by
      simp only [φ, hu_eq, map_sum, map_smul]
    have hbound : Summable (fun m : ℕ ↦ (n : ℝ) * ∑ i : Fin n,
        (((sigmaPad X (emb j))⁻¹ * (Matrix.canonicalFullSVD X).toThin.V i j') ^ 2 *
          (|lam m| * ‖e.repr (Φ (x i)) m‖ ^ 2))) := by
      have h1 : ∀ i : Fin n, Summable (fun m : ℕ ↦
          ((sigmaPad X (emb j))⁻¹ * (Matrix.canonicalFullSVD X).toThin.V i j') ^ 2 *
            (|lam m| * ‖e.repr (Φ (x i)) m‖ ^ 2)) := fun i ↦ (hsum i).mul_left _
      exact ((summable_sum (s := Finset.univ) fun i _ ↦ h1 i).mul_left (n : ℝ)).congr
        fun m ↦ by simp [Finset.mul_sum]
    refine hbound.of_nonneg_of_le (fun _ ↦ by positivity) fun m ↦ ?_
    have hrepr : e.repr (φ j) m = ∑ i : Fin n,
        (((sigmaPad X (emb j))⁻¹ * (Matrix.canonicalFullSVD X).toThin.V i j' : ℝ) : ℂ) *
          e.repr (Φ (x i)) m := by
      rw [hφ_eq, map_sum]
      simp only [lp.coeFn_sum, Finset.sum_apply, ← Complex.coe_smul, map_smul, lp.coeFn_smul,
        Pi.smul_apply, smul_eq_mul]
    rw [hrepr]
    have hnorm_le : ‖∑ i : Fin n, (((sigmaPad X (emb j))⁻¹ *
        (Matrix.canonicalFullSVD X).toThin.V i j' : ℝ) : ℂ) * e.repr (Φ (x i)) m‖ ^ 2 ≤
        (n : ℝ) * ∑ i : Fin n, ((sigmaPad X (emb j))⁻¹ *
          (Matrix.canonicalFullSVD X).toThin.V i j') ^ 2 * ‖e.repr (Φ (x i)) m‖ ^ 2 := by
      have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i : Fin n ↦
        ‖(((sigmaPad X (emb j))⁻¹ * (Matrix.canonicalFullSVD X).toThin.V i j' : ℝ) : ℂ) *
          e.repr (Φ (x i)) m‖)
      have hn1 : ‖∑ i : Fin n, (((sigmaPad X (emb j))⁻¹ *
          (Matrix.canonicalFullSVD X).toThin.V i j' : ℝ) : ℂ) * e.repr (Φ (x i)) m‖ ^ 2 ≤
          (∑ i : Fin n, ‖(((sigmaPad X (emb j))⁻¹ *
            (Matrix.canonicalFullSVD X).toThin.V i j' : ℝ) : ℂ) * e.repr (Φ (x i)) m‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      refine hn1.trans (hcs.trans_eq ?_)
      simp only [Finset.card_univ, Fintype.card_fin, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        mul_pow, sq_abs]
    calc |lam m| * ‖∑ i : Fin n, _‖ ^ 2
        ≤ |lam m| * ((n : ℝ) * ∑ i : Fin n, _) := by gcongr
      _ = (n : ℝ) * ∑ i : Fin n, _ := by
          simp only [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
  have hφ_dom : ∀ j : Fin r, A.MemQuadFormDomain (φ j) := fun j ↦
    LinearPMap.memQuadFormDomain_of_isOrderedEigenbasis he (hφ_sum j)
  have hΦ_dom : ∀ i : Fin n, A.MemQuadFormDomain (Φ (x i)) := fun i ↦
    LinearPMap.memQuadFormDomain_of_isOrderedEigenbasis he (hsum i)
  have hsum_lhs :
      ∑ j : Fin d, A.sortedEigenvalue j * sigmaPad X j ^ 2 =
        ∑ j : Fin r, A.sortedEigenvalue j.1 * sigmaPad X (emb j) ^ 2 := by
    symm
    refine Finset.sum_bij_ne_zero (fun j _ _ ↦ emb j) (fun _ _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ _ _ h ↦ hemb_inj h) (fun j _ hne ↦ ?_) (fun _ _ _ ↦ rfl)
    have hj_lt : j.1 < r := by
      by_contra! hj_ge
      rw [hzero_ge j hj_ge, zero_pow two_ne_zero, mul_zero] at hne
      exact hne rfl
    exact ⟨⟨j.1, hj_lt⟩, Finset.mem_univ _, hne, Fin.ext rfl⟩
  have hsum_rhs :
      ∑ i : Fin n, A.spectralQuadForm (Φ (x i)) =
        ∑ j : Fin r, A.spectralQuadForm (φ j) * sigmaPad X (emb j) ^ 2 := by
    have hleft : ∀ i : Fin n, Summable (fun m : ℕ ↦ lam m * ‖e.repr (Φ (x i)) m‖ ^ 2) :=
      fun i ↦ Summable.of_norm (by simpa [Real.norm_eq_abs, abs_mul] using hsum i)
    have hright : ∀ j : Fin r, Summable (fun m : ℕ ↦ lam m * ‖e.repr (φ j) m‖ ^ 2) :=
      fun j ↦ Summable.of_norm (by simpa [Real.norm_eq_abs, abs_mul] using hφ_sum j)
    simp_rw [A.spectralQuadForm_eq_tsum_of_isOrderedEigenbasis hA he (hΦ_dom _),
      A.spectralQuadForm_eq_tsum_of_isOrderedEigenbasis hA he (hφ_dom _)]
    rw [← Summable.tsum_finsetSum (fun i _ ↦ hleft i)]
    have hterm_m : ∀ m : ℕ,
        ∑ i : Fin n, lam m * ‖e.repr (Φ (x i)) m‖ ^ 2 =
          ∑ j : Fin r, (sigmaPad X (emb j) ^ 2) * (lam m * ‖e.repr (φ j) m‖ ^ 2) := fun m ↦ by
      rw [← Finset.mul_sum,
        norm_repr_linearComb_sum e (fun i j ↦ ⟪u (emb j), x i⟫_ℝ) φ (fun i ↦ Φ (x i)) hΦx
          (fun j ↦ sigmaPad X (emb j) ^ 2) hcoeff_prod m,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
    simp_rw [hterm_m]
    rw [Summable.tsum_finsetSum (fun j _ ↦ (hright j).mul_left _)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [tsum_mul_left, mul_comm]
  rw [hsum_lhs, hsum_rhs]
  refine LinearPMap.weighted_sum_sortedEigenvalue_le hA he
    (fun a b hab ↦ pow_le_pow_left₀ (sigmaPad_nonneg X (emb b)) (sigmaPad_antitone X hab) 2)
    (fun _ ↦ sq_nonneg _) hφ hφ_dom

/-- **Repaired Theorem 1 (domain lower bound)**: for any `ℝ`-linear isometry `Φ` mapping the data
points into `A.domain` and satisfying `(⟪Φ y, Φ z⟫_ℂ).im = 0`. -/
theorem thm1_lower_bound {d n : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {A : H →ₗ.[ℂ] H} (hA : A.IsFormalAdjoint A)
    {e : HilbertBasis ℕ ℂ H} {lam : ℕ → ℝ} (he : A.IsOrderedEigenbasis e lam)
    (Φ : EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] H)
    (x : Fin n → EuclideanSpace ℝ (Fin d))
    (hdom : ∀ i : Fin n, Φ (x i) ∈ A.domain)
    (him : ∀ y z : EuclideanSpace ℝ (Fin d), (⟪Φ y, Φ z⟫_ℂ).im = 0) :
    ∑ j : Fin d, A.sortedEigenvalue j * sigmaPad (dataMatrix x) j ^ 2 ≤
      ∑ i : Fin n, RCLike.re ⟪A ⟨Φ (x i), hdom i⟩, Φ (x i)⟫_ℂ := by
  have hsum : ∀ i : Fin n, Summable (fun m : ℕ ↦ |lam m| * ‖e.repr (Φ (x i)) m‖ ^ 2) :=
    fun i ↦ summable_abs_mul_repr_sq_of_mem_domain hA he (hdom i)
  have hle := thm1_quadForm_lower_bound hA he Φ x hsum him
  refine hle.trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [A.spectralQuadForm_eq_re_inner hA he (hdom i),
    hA ⟨Φ (x i), hdom i⟩ ⟨Φ (x i), hdom i⟩]

/-- Version of `thm1_lower_bound` from self-adjointness, compact resolvent, and lower
semiboundedness on an infinite-dimensional complex Hilbert space. -/
theorem thm1_lower_bound_of_isSelfAdjoint {d n : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (hinf : ¬ FiniteDimensional ℂ H)
    {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) (hres : A.HasCompactResolvent)
    (hlb : A.HasLowerBound 0)
    (Φ : EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] H)
    (x : Fin n → EuclideanSpace ℝ (Fin d))
    (hdom : ∀ i : Fin n, Φ (x i) ∈ A.domain)
    (him : ∀ y z : EuclideanSpace ℝ (Fin d), (⟪Φ y, Φ z⟫_ℂ).im = 0) :
    ∑ j : Fin d, A.sortedEigenvalue j * sigmaPad (dataMatrix x) j ^ 2 ≤
      ∑ i : Fin n, RCLike.re ⟪A ⟨Φ (x i), hdom i⟩, Φ (x i)⟫_ℂ := by
  obtain ⟨e, lam, he⟩ := LinearPMap.exists_isOrderedEigenbasis hinf hA hres hlb
  exact thm1_lower_bound hA.isFormalAdjoint he Φ x hdom him

/-- **Theorem 1 attainment**: any `ℂ`-orthonormal tuple `(φ_j)` of lowest-eigenvalue eigenvectors of
`A` produces an optimal real linear isometry `Φ x := ∑ j, ⟪u_j, x⟫_ℝ • φ_j`. -/
theorem thm1_attained {d n : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {A : H →ₗ.[ℂ] H} (hA : A.IsFormalAdjoint A)
    {e : HilbertBasis ℕ ℂ H} {lam : ℕ → ℝ} (he : A.IsOrderedEigenbasis e lam)
    (x : Fin n → EuclideanSpace ℝ (Fin d))
    (φ : Fin d → H) (hφ : Orthonormal ℂ φ)
    (heig : ∀ j : Fin d, ∃ hj : φ j ∈ A.domain,
      A ⟨φ j, hj⟩ = (A.sortedEigenvalue j : ℂ) • φ j) :
    let u := leftSingularBasis (dataMatrix x)
    let Φ := isoOfBasis u φ (orthonormal_real_of_complex hφ)
    (∀ y z : EuclideanSpace ℝ (Fin d), (⟪Φ y, Φ z⟫_ℂ).im = 0) ∧
      ∃ hdom : ∀ i : Fin n, Φ (x i) ∈ A.domain,
        ∑ i : Fin n, RCLike.re ⟪A ⟨Φ (x i), hdom i⟩, Φ (x i)⟫_ℂ =
          ∑ j : Fin d, A.sortedEigenvalue j * sigmaPad (dataMatrix x) j ^ 2 := by
  intro u Φ
  have hlam_eq : A.sortedEigenvalue = lam := he.sortedEigenvalue_eq hA
  rw [hlam_eq] at heig ⊢
  have hdom : ∀ i : Fin n, Φ (x i) ∈ A.domain := fun i ↦ by
    rw [isoOfBasis_apply]
    refine Submodule.sum_mem A.domain fun j _ ↦ ?_
    rw [← Complex.coe_smul]
    exact A.domain.smul_mem _ (heig j).1
  refine ⟨inner_im_zero_isoOfBasis u φ hφ, hdom, ?_⟩
  have hAΦ : ∀ i : Fin n,
      A ⟨Φ (x i), hdom i⟩ =
        ∑ j : Fin d, (⟪u j, x i⟫_ℝ * lam j) • φ j := fun i ↦ by
    have hsum_dom : (⟨Φ (x i), hdom i⟩ : A.domain) =
        ∑ j : Fin d, (⟪u j, x i⟫_ℝ : ℂ) • ⟨φ j, (heig j).1⟩ := by
      ext1; simp [Φ, Complex.coe_smul]
    change A.toFun ⟨Φ (x i), hdom i⟩ = _
    rw [hsum_dom, map_sum]
    simp only [map_smul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change ((⟪u j, x i⟫_ℝ : ℂ) • (A ⟨φ j, (heig j).1⟩ : H)) = _
    rw [(heig j).2, smul_smul, ← Complex.ofReal_mul, mul_comm, Complex.coe_smul]
  have hterm : ∀ i : Fin n,
      RCLike.re ⟪A ⟨Φ (x i), hdom i⟩, Φ (x i)⟫_ℂ =
        ∑ j : Fin d, lam j * ⟪u j, x i⟫_ℝ ^ 2 := fun i ↦ by
    rw [hAΦ i]
    simp only [Φ, ← Complex.coe_smul, sum_inner, inner_smul_left, Complex.conj_ofReal]
    have hre : ∀ j : Fin d,
        RCLike.re (⟪φ j, isoOfBasis u φ (orthonormal_real_of_complex hφ) (x i)⟫_ℂ *
          ((⟪u j, x i⟫_ℝ * lam j : ℝ) : ℂ)) =
          lam j * ⟪u j, x i⟫_ℝ ^ 2 := fun j ↦ by
      rw [isoOfBasis_apply, inner_sum]
      simp only [← Complex.coe_smul, inner_smul_right]
      rw [Finset.sum_eq_single j]
      · rw [orthonormal_iff_ite.mp hφ j j, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
          mul_one, ← Complex.ofReal_mul]
        simp; ring
      · intro l _ hlj
        rw [orthonormal_iff_ite.mp hφ j l, ite_eq_right_iff.mpr (fun h ↦ absurd h hlj.symm),
          mul_zero]
      · intro hj; exact absurd (Finset.mem_univ _) hj
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simpa [mul_comm] using hre j
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.mul_sum]
  have hsq := sum_inner_leftSingularVec_mul x j j
  simp only [↓reduceIte, ← sq, ← leftSingularBasis_apply] at hsq
  rw [hsq]

/-- **Theorem 1 uniqueness (quadratic-form form)**: when singular values of `X` are strictly
decreasing and positive, equality holds iff each `Φ (u_j)` is an eigenvector of `A` with
eigenvalue `λ_j(A)`. -/
theorem thm1_quadForm_unique_minimizer {d n : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {A : H →ₗ.[ℂ] H} (hA : A.IsFormalAdjoint A)
    {e : HilbertBasis ℕ ℂ H} {lam : ℕ → ℝ} (he : A.IsOrderedEigenbasis e lam)
    (Φ : EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] H)
    (x : Fin n → EuclideanSpace ℝ (Fin d))
    (hsum : ∀ i : Fin n, Summable (fun m : ℕ ↦ |lam m| * ‖e.repr (Φ (x i)) m‖ ^ 2))
    (him : ∀ y z : EuclideanSpace ℝ (Fin d), (⟪Φ y, Φ z⟫_ℂ).im = 0)
    (hstrict : StrictAnti (sigmaPad (dataMatrix x)))
    (hpos : ∀ j : Fin d, 0 < sigmaPad (dataMatrix x) j) :
    (∑ i : Fin n, A.spectralQuadForm (Φ (x i)) =
        ∑ j : Fin d, A.sortedEigenvalue j * sigmaPad (dataMatrix x) j ^ 2) ↔
      ∀ j : Fin d, ∃ hj : Φ (leftSingularVec (dataMatrix x) j) ∈ A.domain,
        A ⟨Φ (leftSingularVec (dataMatrix x) j), hj⟩ =
          (A.sortedEigenvalue j : ℂ) • Φ (leftSingularVec (dataMatrix x) j) := by
  let X := dataMatrix x
  let u := leftSingularBasis X
  let φ : Fin d → H := fun j ↦ Φ (u j)
  have hφ : Orthonormal ℂ φ := lemIsoFac_complex Φ u him
  have hD := Matrix.isFullSVD_canonicalFullSVD X
  have hThin := hD.toOrderedThinSVD.1
  have hφ_sum : ∀ j : Fin d, Summable (fun m : ℕ ↦ |lam m| * ‖e.repr (φ j) m‖ ^ 2) :=
    fun j ↦ by
      have hj_lt : j.1 < min d n := by
        by_contra! hge
        have h0 := sigmaPad_apply_ge X hge
        linarith [hpos j]
      let j' : Fin (min d n) := ⟨j.1, hj_lt⟩
      have hmul := hThin.mulVec_col_V j'
      have hσ : (Matrix.canonicalFullSVD X).toThin.s j' = sigmaPad X j :=
        (sigmaPad_apply_lt X hj_lt).symm
      have hu_eq : u j = ∑ i : Fin n, ((sigmaPad X j)⁻¹ *
          (Matrix.canonicalFullSVD X).toThin.V i j') • x i := by
        ext row
        have hr := congrFun hmul row
        simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, hσ,
          Matrix.FullSVD.toThin_U, Matrix.submatrix_apply, id_eq] at hr
        have hcast : Fin.castLE (min_le_left d n) j' = j := Fin.ext rfl
        rw [hcast, ← leftSingularVec_apply X j row, ← leftSingularBasis_apply] at hr
        have hsum_r :
            (∑ i : Fin n, ((sigmaPad X j)⁻¹ *
                (Matrix.canonicalFullSVD X).toThin.V i j') • x i) row =
              (sigmaPad X j)⁻¹ *
                ∑ i : Fin n, X row i * (Matrix.canonicalFullSVD X).toThin.V i j' := by
          simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
            smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [X, dataMatrix_apply]; ring
        rw [hsum_r, hr, inv_mul_cancel_left₀ (hpos j).ne']
      have hφ_eq : φ j = ∑ i : Fin n, ((sigmaPad X j)⁻¹ *
          (Matrix.canonicalFullSVD X).toThin.V i j') • Φ (x i) := by
        simp only [φ, hu_eq, map_sum, map_smul]
      have hbound : Summable (fun m : ℕ ↦ (n : ℝ) * ∑ i : Fin n,
          (((sigmaPad X j)⁻¹ * (Matrix.canonicalFullSVD X).toThin.V i j') ^ 2 *
            (|lam m| * ‖e.repr (Φ (x i)) m‖ ^ 2))) := by
        have h1 : ∀ i : Fin n, Summable (fun m : ℕ ↦
            ((sigmaPad X j)⁻¹ * (Matrix.canonicalFullSVD X).toThin.V i j') ^ 2 *
              (|lam m| * ‖e.repr (Φ (x i)) m‖ ^ 2)) := fun i ↦ (hsum i).mul_left _
        exact ((summable_sum (s := Finset.univ) fun i _ ↦ h1 i).mul_left (n : ℝ)).congr
          fun m ↦ by simp [Finset.mul_sum]
      refine hbound.of_nonneg_of_le (fun _ ↦ by positivity) fun m ↦ ?_
      have hrepr : e.repr (φ j) m = ∑ i : Fin n,
          (((sigmaPad X j)⁻¹ * (Matrix.canonicalFullSVD X).toThin.V i j' : ℝ) : ℂ) *
            e.repr (Φ (x i)) m := by
        rw [hφ_eq, map_sum]
        simp only [lp.coeFn_sum, Finset.sum_apply, ← Complex.coe_smul, map_smul, lp.coeFn_smul,
          Pi.smul_apply, smul_eq_mul]
      rw [hrepr]
      have hnorm_le : ‖∑ i : Fin n, (((sigmaPad X j)⁻¹ *
          (Matrix.canonicalFullSVD X).toThin.V i j' : ℝ) : ℂ) * e.repr (Φ (x i)) m‖ ^ 2 ≤
          (n : ℝ) * ∑ i : Fin n, ((sigmaPad X j)⁻¹ *
            (Matrix.canonicalFullSVD X).toThin.V i j') ^ 2 * ‖e.repr (Φ (x i)) m‖ ^ 2 := by
        have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i : Fin n ↦
          ‖(((sigmaPad X j)⁻¹ * (Matrix.canonicalFullSVD X).toThin.V i j' : ℝ) : ℂ) *
            e.repr (Φ (x i)) m‖)
        have hn1 : ‖∑ i : Fin n, (((sigmaPad X j)⁻¹ *
            (Matrix.canonicalFullSVD X).toThin.V i j' : ℝ) : ℂ) * e.repr (Φ (x i)) m‖ ^ 2 ≤
            (∑ i : Fin n, ‖(((sigmaPad X j)⁻¹ *
              (Matrix.canonicalFullSVD X).toThin.V i j' : ℝ) : ℂ) * e.repr (Φ (x i)) m‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
        refine hn1.trans (hcs.trans_eq ?_)
        simp only [Finset.card_univ, Fintype.card_fin, norm_mul, Complex.norm_real,
          Real.norm_eq_abs, mul_pow, sq_abs]
      calc |lam m| * ‖∑ i : Fin n, _‖ ^ 2
          ≤ |lam m| * ((n : ℝ) * ∑ i : Fin n, _) := by gcongr
        _ = (n : ℝ) * ∑ i : Fin n, _ := by
            simp only [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
  have hφ_dom : ∀ j : Fin d, A.MemQuadFormDomain (φ j) := fun j ↦
    LinearPMap.memQuadFormDomain_of_isOrderedEigenbasis he (hφ_sum j)
  have hΦ_dom : ∀ i : Fin n, A.MemQuadFormDomain (Φ (x i)) := fun i ↦
    LinearPMap.memQuadFormDomain_of_isOrderedEigenbasis he (hsum i)
  have hsum_rhs :
      ∑ i : Fin n, A.spectralQuadForm (Φ (x i)) =
        ∑ j : Fin d, A.spectralQuadForm (φ j) * sigmaPad X j ^ 2 := by
    have hleft : ∀ i : Fin n, Summable (fun m : ℕ ↦ lam m * ‖e.repr (Φ (x i)) m‖ ^ 2) :=
      fun i ↦ Summable.of_norm (by simpa [Real.norm_eq_abs, abs_mul] using hsum i)
    have hright : ∀ j : Fin d, Summable (fun m : ℕ ↦ lam m * ‖e.repr (φ j) m‖ ^ 2) :=
      fun j ↦ Summable.of_norm (by simpa [Real.norm_eq_abs, abs_mul] using hφ_sum j)
    simp_rw [A.spectralQuadForm_eq_tsum_of_isOrderedEigenbasis hA he (hΦ_dom _),
      A.spectralQuadForm_eq_tsum_of_isOrderedEigenbasis hA he (hφ_dom _)]
    rw [← Summable.tsum_finsetSum (fun i _ ↦ hleft i)]
    have hterm_m : ∀ m : ℕ,
        ∑ i : Fin n, lam m * ‖e.repr (Φ (x i)) m‖ ^ 2 =
          ∑ j : Fin d, (sigmaPad X j ^ 2) * (lam m * ‖e.repr (φ j) m‖ ^ 2) := fun m ↦ by
      rw [← Finset.mul_sum,
        norm_repr_linearComb_sum e (fun i j ↦ ⟪u j, x i⟫_ℝ) φ (fun i ↦ Φ (x i))
          (fun i ↦ (lemIsoFac Φ u).2 (x i)) (fun j ↦ sigmaPad X j ^ 2)
          (fun j l ↦ by
            simpa [u, leftSingularBasis_apply] using sum_inner_leftSingularVec_mul x j l) m,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
    simp_rw [hterm_m]
    rw [Summable.tsum_finsetSum (fun j _ ↦ (hright j).mul_left _)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [tsum_mul_left, mul_comm]
  rw [hsum_rhs]
  have hw_strict : StrictAnti (fun j : Fin d ↦ sigmaPad X j ^ 2) := fun a b hab ↦
    pow_lt_pow_left₀ (hstrict hab) (sigmaPad_nonneg X b) two_ne_zero
  have hw_pos : ∀ j : Fin d, 0 < sigmaPad X j ^ 2 := fun j ↦ sq_pos_of_pos (hpos j)
  simpa [φ, u, leftSingularBasis_apply] using
    LinearPMap.weighted_sum_eq_iff_eigenvector_of_strictAnti hA he hw_strict hw_pos hφ hφ_dom

/-- **Theorem 1 uniqueness (domain form)**: under distinct positive singular values, a minimizer
`Φ` maps the left singular basis `u_j` to eigenvectors of `A` with eigenvalues `λ_j(A)`. -/
theorem thm1_unique_minimizer {d n : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {A : H →ₗ.[ℂ] H} (hA : A.IsFormalAdjoint A)
    {e : HilbertBasis ℕ ℂ H} {lam : ℕ → ℝ} (he : A.IsOrderedEigenbasis e lam)
    (Φ : EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] H)
    (x : Fin n → EuclideanSpace ℝ (Fin d))
    (hdom : ∀ i : Fin n, Φ (x i) ∈ A.domain)
    (him : ∀ y z : EuclideanSpace ℝ (Fin d), (⟪Φ y, Φ z⟫_ℂ).im = 0)
    (hstrict : StrictAnti (sigmaPad (dataMatrix x)))
    (hpos : ∀ j : Fin d, 0 < sigmaPad (dataMatrix x) j) :
    (∑ i : Fin n, RCLike.re ⟪A ⟨Φ (x i), hdom i⟩, Φ (x i)⟫_ℂ =
        ∑ j : Fin d, A.sortedEigenvalue j * sigmaPad (dataMatrix x) j ^ 2) ↔
      ∀ j : Fin d, ∃ hj : Φ (leftSingularVec (dataMatrix x) j) ∈ A.domain,
        A ⟨Φ (leftSingularVec (dataMatrix x) j), hj⟩ =
          (A.sortedEigenvalue j : ℂ) • Φ (leftSingularVec (dataMatrix x) j) := by
  have hsum : ∀ i : Fin n, Summable (fun m : ℕ ↦ |lam m| * ‖e.repr (Φ (x i)) m‖ ^ 2) :=
    fun i ↦ summable_abs_mul_repr_sq_of_mem_domain hA he (hdom i)
  have heq :
      ∑ i : Fin n, RCLike.re ⟪A ⟨Φ (x i), hdom i⟩, Φ (x i)⟫_ℂ =
        ∑ i : Fin n, A.spectralQuadForm (Φ (x i)) :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [A.spectralQuadForm_eq_re_inner hA he (hdom i),
        hA ⟨Φ (x i), hdom i⟩ ⟨Φ (x i), hdom i⟩]
  rw [heq]
  exact thm1_quadForm_unique_minimizer hA he Φ x hsum him hstrict hpos

/-- Hermitian symmetry in `ℓ²(ℤ; ℂ)` implies vanishing imaginary parts of inner products. -/
theorem inner_im_zero_of_hermitian_l2Z {d : ℕ}
    (Φ : EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] lp (fun _ : ℤ ↦ ℂ) 2)
    (hherm : ∀ (y : EuclideanSpace ℝ (Fin d)) (k : ℤ), Φ y (-k) = star (Φ y k))
    (y z : EuclideanSpace ℝ (Fin d)) :
    (⟪Φ y, Φ z⟫_ℂ).im = 0 := by
  have hconj : star ⟪Φ y, Φ z⟫_ℂ = ⟪Φ y, Φ z⟫_ℂ := by
    change Complex.conjCLE ⟪Φ y, Φ z⟫_ℂ = ⟪Φ y, Φ z⟫_ℂ
    rw [lp.inner_eq_tsum, Complex.conjCLE.map_tsum]
    have hcongr :
        (∑' k : ℤ, Complex.conjCLE ⟪Φ y k, Φ z k⟫_ℂ) =
          ∑' k : ℤ, ⟪Φ y (-k), Φ z (-k)⟫_ℂ := by
      refine tsum_congr fun k ↦ ?_
      rw [Complex.conjCLE_apply, ← RCLike.star_def, RCLike.inner_apply, RCLike.inner_apply,
        hherm y k, hherm z k, ← RCLike.star_def, star_mul', star_star, mul_comm]
    exact hcongr.trans ((Equiv.neg ℤ).tsum_eq fun k ↦ ⟪Φ y k, Φ z k⟫_ℂ)
  have him := congrArg Complex.im hconj
  simp only [RCLike.star_def, Complex.conj_im] at him
  linarith

/-- **Hermitian `ℓ²(ℤ; ℂ)` wrapper for Theorem 1 (domain form)**. -/
theorem thm1_hermitian_l2Z {d n : ℕ}
    {A : lp (fun _ : ℤ ↦ ℂ) 2 →ₗ.[ℂ] lp (fun _ : ℤ ↦ ℂ) 2} (hA : A.IsFormalAdjoint A)
    {e : HilbertBasis ℕ ℂ (lp (fun _ : ℤ ↦ ℂ) 2)} {lam : ℕ → ℝ}
    (he : A.IsOrderedEigenbasis e lam)
    (Φ : EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] lp (fun _ : ℤ ↦ ℂ) 2)
    (x : Fin n → EuclideanSpace ℝ (Fin d))
    (hdom : ∀ i : Fin n, Φ (x i) ∈ A.domain)
    (hherm : ∀ (y : EuclideanSpace ℝ (Fin d)) (k : ℤ), Φ y (-k) = star (Φ y k)) :
    ∑ j : Fin d, A.sortedEigenvalue j * sigmaPad (dataMatrix x) j ^ 2 ≤
      ∑ i : Fin n, RCLike.re ⟪A ⟨Φ (x i), hdom i⟩, Φ (x i)⟫_ℂ :=
  thm1_lower_bound hA he Φ x hdom (inner_im_zero_of_hermitian_l2Z Φ hherm)

/-- **Hermitian `ℓ²(ℤ; ℂ)` wrapper for Theorem 1 (quadratic-form form)**, used directly in
`corMMQV` and spatial-spectral minimization on `H^1`. -/
theorem thm1_quadForm_hermitian_l2Z {d n : ℕ}
    {A : lp (fun _ : ℤ ↦ ℂ) 2 →ₗ.[ℂ] lp (fun _ : ℤ ↦ ℂ) 2} (hA : A.IsFormalAdjoint A)
    {e : HilbertBasis ℕ ℂ (lp (fun _ : ℤ ↦ ℂ) 2)} {lam : ℕ → ℝ}
    (he : A.IsOrderedEigenbasis e lam)
    (Φ : EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] lp (fun _ : ℤ ↦ ℂ) 2)
    (x : Fin n → EuclideanSpace ℝ (Fin d))
    (hsum : ∀ i : Fin n, Summable (fun m : ℕ ↦ |lam m| * ‖e.repr (Φ (x i)) m‖ ^ 2))
    (hherm : ∀ (y : EuclideanSpace ℝ (Fin d)) (k : ℤ), Φ y (-k) = star (Φ y k)) :
    ∑ j : Fin d, A.sortedEigenvalue j * sigmaPad (dataMatrix x) j ^ 2 ≤
      ∑ i : Fin n, A.spectralQuadForm (Φ (x i)) :=
  thm1_quadForm_lower_bound hA he Φ x hsum (inner_im_zero_of_hermitian_l2Z Φ hherm)

end Theorem1

end Papers.arxiv_2304_13239
