module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emilian Bulgariu, Ionel-Dumitrel Ghiba,
   Hassam Khan, Patrizio Neff, "Rayleigh waves in isotropic elastic materials with micro-voids",
   arXiv:2309.16147 (v1), https://arxiv.org/abs/2309.16147. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_16147.Defs
public import Papers.arxiv_2309_16147.HalfSpaceAnsatz
public import Papers.arxiv_2309_16147.LimitingSpeed
public import Papers.arxiv_2309_16147.RiccatiAnalysis
public import Papers.arxiv_2309_16147.StaticImpedance

import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Section 7: Existence and Uniqueness of Rayleigh Waves

This module formalizes Section 7 (`\label{NSE}`–`\label{emr}`, `waves-voids.tex:1135–1213`) of
`arXiv:2309.16147v1` under standard Lean axioms:

1. **Subsonic impedance inertia, Cauchy–Schwarz, and Riccati quadratic identity**:
   Establishes `MicroVoidsMedium.voidImpedanceMatrix_posDef_iff`,
   `MicroVoidsMedium.voidImpedanceMatrix_posSemidef_iff`, and the real-vector Riccati identity
   `MicroVoidsMedium.voidImpedanceMatrix_riccati_quad_eq`.
2. **Transonic negativity (`exists_subsonic_voidImpedanceMatrix_det_re_neg`)**:
   For `M.IsWaveAdmissible`, `k ≠ 0`, and `M.β ≠ 0 ∨ M.shearSpeed ≤ M.coupledVoidSpeed k`,
   there exists a subsonic speed `v ∈ (0, v̂(k))` at which
   `(M.voidImpedanceMatrix k v).det.re < 0`, covering both the shear-limited (`v_t ≤ v_m(k)`) and
   coupled-void-limited (`v_m(k) < v_t ∧ β ≠ 0`) regimes.
3. **Sharp repaired Theorem 7.1 and 3D half-space wave reconstruction**:
   Proves `MicroVoidsMedium.existsUnique_subsonic_secular_root_iff`,
   `MicroVoidsMedium.existsUnique_subsonic_secular_root_of_static_nonneg`, the positive-energy
   existence and uniqueness theorems
   `MicroVoidsMedium.HasPositiveEnergy.existsUnique_subsonic_secular_root` and
   `MicroVoidsMedium.HasPositiveEnergy.existsUnique_rayleighWave`, the unconditional
   relaxed-micromorphic dislocation-positivity theorems
   `RelaxedMicromorphicMedium.HasDislocationPositivity.existsUnique_subsonic_secular_root` and
   `RelaxedMicromorphicMedium.HasDislocationPositivity.existsUnique_rayleighWave`, and Section 8
   Structural Steel S235 certification (`structuralSteelS235_existsUnique_subsonic_secular_root`,
   `structuralSteelS235_existsUnique_rayleighWave`).
4. **Counterexamples to unguarded Theorem 7.1**:
   Formalizes `theorem71_neg_static_det_counterexample` (negative static impedance determinant in
   the `E > 0, ν > 1`, `E < 0, ν < -1`, and relaxed-micromorphic regimes) and
   `theorem71_hasPositiveEnergy_zero_beta_no_root_counterexample` (`HasPositiveEnergy` with
   `β = 0` and `v_m(1) = √2 < 2 = v_t`, where `ℳ_v ≻ 0` everywhere on `[0, √2)`).
-/

public section

noncomputable section

namespace Papers.arxiv_2309_16147

open Matrix
open scoped ComplexOrder Matrix

private lemma isMatrixLimitingSpeed_void {M : MicroVoidsMedium} (hAdm : M.IsWaveAdmissible)
    {k : ℝ} (hk : k ≠ 0) :
    IsMatrixLimitingSpeed (M.voidT k) (M.voidQ k) (M.voidR k) k (M.limitingSpeed k) :=
  (isMatrixLimitingSpeed_iff _ _ _ _ _).mpr
    ⟨M.limitingSpeed_pos hAdm hk,
      fun _ hv ↦ (M.det_void_pencil_ne_zero_iff hAdm hk hv.1).mpr hv.2⟩

private lemma voidImpedanceMatrix_sub_posDef {M : MicroVoidsMedium} (hAdm : M.IsWaveAdmissible)
    {k : ℝ} (hk : k ≠ 0) {v₁ v₂ : ℝ} (hv₁ : v₁ ∈ Set.Ico 0 (M.limitingSpeed k))
    (hv₂ : v₂ ∈ Set.Ico 0 (M.limitingSpeed k)) (hlt : v₁ < v₂) :
    (M.voidImpedanceMatrix k v₁ - M.voidImpedanceMatrix k v₂).PosDef := by
  have hprop := fuMielke_item3_properties (M.voidT_posDef hAdm hk) (M.voidQ_posDef hAdm hk)
    (isMatrixLimitingSpeed_void hAdm hk)
  simpa only [MicroVoidsMedium.voidImpedanceMatrix_def] using hprop.2.1.2.2 hk hv₁ hv₂ hlt

private lemma voidImpedanceMatrix_diag_re_pos_zero {M : MicroVoidsMedium}
    (hAdm : M.IsWaveAdmissible) {k : ℝ} (hk : k ≠ 0) (i : Fin 3) :
    0 < ((M.voidImpedanceMatrix k 0) i i).re := by
  have hT := M.subsonic_strohFamilyT_posDef hAdm hk le_rfl (M.limitingSpeed_pos hAdm hk)
  have hre : ((M.voidImpedanceMatrix k 0).map Complex.re).PosDef := by
    rw [MicroVoidsMedium.voidImpedanceMatrix_def]
    exact Matrix.surfaceImpedanceMatrix_map_re_posDef hT
  have hne : (Pi.single i (1 : ℝ) : Fin 3 → ℝ) ≠ 0 := fun h0 ↦ by
    have h1 := congrFun h0 i
    simp at h1
  have hpos := hre.re_dotProduct_pos hne
  fin_cases i <;>
    simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_three] using hpos

private lemma complex_normSq_sub_le (p q : ℂ) :
    Complex.normSq (p - q) ≤ 2 * (Complex.normSq p + Complex.normSq q) := by
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  nlinarith [sq_nonneg (p.re + q.re), sq_nonneg (p.im + q.im)]

private lemma complex_normSq_add_le (p q : ℂ) :
    Complex.normSq (p + q) ≤ 2 * (Complex.normSq p + Complex.normSq q) := by
  simpa only [sub_neg_eq_add, Complex.normSq_neg] using complex_normSq_sub_le p (-q)

private lemma psd_cauchy_schwarz_fin3 {H : Matrix (Fin 3) (Fin 3) ℂ} (hH : H.PosSemidef)
    (x y : Fin 3 → ℂ) :
    Complex.normSq (star x ⬝ᵥ (H *ᵥ y)) ≤
      (star x ⬝ᵥ (H *ᵥ x)).re * (star y ⬝ᵥ (H *ᵥ y)).re := by
  set a : ℝ := (star x ⬝ᵥ (H *ᵥ x)).re
  set c : ℝ := (star y ⬝ᵥ (H *ᵥ y)).re
  set b : ℂ := star x ⬝ᵥ (H *ᵥ y)
  have ha_nn : 0 ≤ a := by simpa [a, RCLike.re_eq_complex_re] using hH.re_dotProduct_nonneg x
  have hc_nn : 0 ≤ c := by simpa [c, RCLike.re_eq_complex_re] using hH.re_dotProduct_nonneg y
  have hHerm := hH.isHermitian
  have hyHx : star y ⬝ᵥ (H *ᵥ x) = star b := by
    have hij : ∀ r s : Fin 3, star (H r s) = H s r := fun r s ↦ by
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hHerm.eq s) r
    simp only [b, dotProduct, Matrix.mulVec, Fin.sum_univ_three, Pi.star_apply, star_add, star_mul,
      star_star, hij]
    ring
  have hquad : ∀ z : ℂ, 0 ≤ a + 2 * (z * b).re + Complex.normSq z * c := by
    intro z
    have hnn : 0 ≤ (star (x + z • y) ⬝ᵥ (H *ᵥ (x + z • y))).re := by
      simpa [RCLike.re_eq_complex_re] using hH.re_dotProduct_nonneg (x + z • y)
    have hstar : star (x + z • y) = star x + star z • star y := by ext i; simp
    have hmul : H *ᵥ (x + z • y) = H *ᵥ x + z • (H *ᵥ y) := by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul]
    have hexp : star (x + z • y) ⬝ᵥ (H *ᵥ (x + z • y)) =
        star x ⬝ᵥ (H *ᵥ x) + (z * b + star z * star b) +
          (star z * z) * (star y ⬝ᵥ (H *ᵥ y)) := by
      rw [hstar, hmul, add_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct,
        dotProduct_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
        smul_eq_mul, smul_eq_mul, hyHx]
      dsimp only [b]; ring
    have hzb : (z * b + star z * star b).re = 2 * (z * b).re := by simp [Complex.mul_re]; ring
    have hzz : ((star z * z) * (star y ⬝ᵥ (H *ᵥ y))).re = Complex.normSq z * c := by
      have himy : (star y ⬝ᵥ (H *ᵥ y)).im = 0 := hHerm.im_star_dotProduct_mulVec_self y
      simp only [Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re,
        Complex.conj_im, Complex.normSq_apply, himy]
      dsimp only [c]; ring
    have hre : (star (x + z • y) ⬝ᵥ (H *ᵥ (x + z • y))).re =
        a + 2 * (z * b).re + Complex.normSq z * c := by
      rw [hexp, Complex.add_re, Complex.add_re, hzb, hzz]
    linarith
  rcases eq_or_lt_of_le hc_nn with hc0 | hc_pos
  · by_contra hgt; push Not at hgt
    rw [← hc0, mul_zero] at hgt
    set t : ℝ := (a + 1) / (2 * Complex.normSq b)
    have hbnz : 0 < Complex.normSq b := hgt
    have ht := hquad (-(t : ℂ) * star b)
    have hzb : ((-(t : ℂ) * star b) * b).re = -t * Complex.normSq b := by
      simp [Complex.mul_re, Complex.normSq_apply]; ring
    have hns : Complex.normSq (-(t : ℂ) * star b) * c = 0 := by rw [← hc0, mul_zero]
    rw [hzb, hns, add_zero] at ht
    have hcancel : 2 * (-t * Complex.normSq b) = -(a + 1) := by
      dsimp only [t]; field_simp [hbnz.ne']
    linarith
  · have hq := hquad (-((c⁻¹ : ℝ) : ℂ) * star b)
    have hzb : ((-((c⁻¹ : ℝ) : ℂ) * star b) * b).re = -(c⁻¹) * Complex.normSq b := by
      simp [Complex.mul_re, Complex.normSq_apply]; ring
    have hns : Complex.normSq (-((c⁻¹ : ℝ) : ℂ) * star b) = (c⁻¹) ^ 2 * Complex.normSq b := by
      simp [Complex.normSq_apply]; ring
    rw [hzb, hns] at hq
    have hle : Complex.normSq b * c⁻¹ ≤ a := by
      have h1 : c⁻¹ ^ 2 * Complex.normSq b * c = Complex.normSq b * c⁻¹ := by
        field_simp [hc_pos.ne']
      linarith
    exact (div_le_iff₀ hc_pos).mp (by simpa [div_eq_mul_inv] using hle)

private lemma psd_riccati_contradiction {H : Matrix (Fin 3) (Fin 3) ℂ} (hH : H.PosSemidef)
    (e u : Fin 3 → ℂ) {zi : ℂ} {c Me Cu Cz ε : ℝ}
    (hMe : (star e ⬝ᵥ (H *ᵥ e)).re ≤ Me)
    (hCu : ((star u ⬝ᵥ (H *ᵥ u)).re) ^ 2 ≤ Cu * ε)
    (hCz : Complex.normSq zi ≤ Cz * ε)
    (hzi : zi = star e ⬝ᵥ (H *ᵥ u) + Complex.I * (c : ℂ))
    (hb1 : 2 * Cz * ε < c ^ 2 / 2)
    (hb2 : 4 * Me ^ 2 * Cu * ε < (c ^ 2 / 2) ^ 2) : False := by
  have hu_nn : 0 ≤ (star u ⬝ᵥ (H *ᵥ u)).re := by
    simpa [RCLike.re_eq_complex_re] using hH.re_dotProduct_nonneg u
  have he_nn : 0 ≤ (star e ⬝ᵥ (H *ᵥ e)).re := by
    simpa [RCLike.re_eq_complex_re] using hH.re_dotProduct_nonneg e
  have hMe_nn : 0 ≤ Me := he_nn.trans hMe
  have hcs := psd_cauchy_schwarz_fin3 hH e u
  have hle : Complex.normSq (star e ⬝ᵥ (H *ᵥ u)) ≤ Me * (star u ⬝ᵥ (H *ᵥ u)).re :=
    hcs.trans (mul_le_mul_of_nonneg_right hMe hu_nn)
  have hsq1 : (2 * Complex.normSq (star e ⬝ᵥ (H *ᵥ u))) ^ 2 ≤
      (2 * Me * (star u ⬝ᵥ (H *ᵥ u)).re) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg zero_le_two (Complex.normSq_nonneg _)) (by linarith) 2
  have hsq2 : (2 * Me * (star u ⬝ᵥ (H *ᵥ u)).re) ^ 2 ≤ 4 * Me ^ 2 * (Cu * ε) := by
    rw [show (2 * Me * (star u ⬝ᵥ (H *ᵥ u)).re) ^ 2 =
      4 * Me ^ 2 * ((star u ⬝ᵥ (H *ᵥ u)).re) ^ 2 by ring]
    exact mul_le_mul_of_nonneg_left hCu (by positivity)
  have hsq3 : (2 * Complex.normSq (star e ⬝ᵥ (H *ᵥ u))) ^ 2 < (c ^ 2 / 2) ^ 2 :=
    lt_of_le_of_lt (hsq1.trans hsq2) (by linarith)
  have heu_b : 2 * Complex.normSq (star e ⬝ᵥ (H *ᵥ u)) < c ^ 2 / 2 :=
    lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq3
  have hc_sq : c ^ 2 = Complex.normSq (zi - star e ⬝ᵥ (H *ᵥ u)) := by
    rw [hzi, add_sub_cancel_left, Complex.normSq_mul, Complex.normSq_I, one_mul,
      Complex.normSq_ofReal, sq]
  have htri := complex_normSq_sub_le zi (star e ⬝ᵥ (H *ᵥ u))
  linarith

namespace MicroVoidsMedium

/-- Under `IsWaveAdmissible`, `k ≠ 0`, and `v ∈ [0, v̂(k))`, the surface impedance matrix
`M.voidImpedanceMatrix k v` is positive definite iff `(M.voidImpedanceMatrix k v).det.re > 0`. -/
theorem voidImpedanceMatrix_posDef_iff {M : MicroVoidsMedium} (hAdm : M.IsWaveAdmissible)
    {k : ℝ} (hk : k ≠ 0) {v : ℝ} (hv : v ∈ Set.Ico 0 (M.limitingSpeed k)) :
    (M.voidImpedanceMatrix k v).PosDef ↔ 0 < (M.voidImpedanceMatrix k v).det.re := by
  have hT := M.subsonic_strohFamilyT_posDef hAdm hk hv.1 hv.2
  rw [voidImpedanceMatrix_def]
  exact (Matrix.surfaceImpedanceMatrix_isHermitian hT).posDef_iff_det_re_pos_of_realPart_fin3
    (Matrix.surfaceImpedanceMatrix_map_re_posDef hT)

/-- Under `IsWaveAdmissible`, `k ≠ 0`, and `v ∈ [0, v̂(k))`, the surface impedance matrix
`M.voidImpedanceMatrix k v` is positive semidefinite iff
`0 ≤ (M.voidImpedanceMatrix k v).det.re`. -/
theorem voidImpedanceMatrix_posSemidef_iff {M : MicroVoidsMedium} (hAdm : M.IsWaveAdmissible)
    {k : ℝ} (hk : k ≠ 0) {v : ℝ} (hv : v ∈ Set.Ico 0 (M.limitingSpeed k)) :
    (M.voidImpedanceMatrix k v).PosSemidef ↔ 0 ≤ (M.voidImpedanceMatrix k v).det.re := by
  have hT := M.subsonic_strohFamilyT_posDef hAdm hk hv.1 hv.2
  rw [voidImpedanceMatrix_def]
  exact (Matrix.surfaceImpedanceMatrix_isHermitian
    hT).posSemidef_iff_det_re_nonneg_of_realPart_fin3
    (Matrix.surfaceImpedanceMatrix_map_re_posDef hT)

/-- Riccati quadratic-form identity for real vectors `w : Fin 3 → ℝ` at any subsonic speed
`v ∈ [0, v̂(k))`: with `z := (ℳ_v + i ℛᵀ) w`,
`∑ i, ((M.voidT k) i i)⁻¹ * Complex.normSq (z i) = w ⬝ᵥ ((M.voidQ k - (k² v²) • 1) *ᵥ w)`. -/
theorem voidImpedanceMatrix_riccati_quad_eq {M : MicroVoidsMedium} (hAdm : M.IsWaveAdmissible)
    {k : ℝ} (hk : k ≠ 0) {v : ℝ} (hv : v ∈ Set.Ico 0 (M.limitingSpeed k))
    (w : Fin 3 → ℝ) :
    let z : Fin 3 → ℂ :=
      (M.voidImpedanceMatrix k v + Complex.I • ((M.voidR k)ᵀ).map Complex.ofReal) *ᵥ
        (Complex.ofReal ∘ w)
    ∑ i : Fin 3, ((M.voidT k) i i)⁻¹ * Complex.normSq (z i) =
      w ⬝ᵥ ((M.voidQ k - (k ^ 2 * v ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ w) := by
  intro z
  have hT := M.subsonic_strohFamilyT_posDef hAdm hk hv.1 hv.2
  have hM_herm : (M.voidImpedanceMatrix k v).IsHermitian := by
    rw [voidImpedanceMatrix_def]
    exact Matrix.surfaceImpedanceMatrix_isHermitian hT
  have hRic :
      (M.voidImpedanceMatrix k v - Complex.I • (M.voidR k).map Complex.ofReal) *
          ((M.voidT k)⁻¹).map Complex.ofReal *
          (M.voidImpedanceMatrix k v + Complex.I • ((M.voidR k)ᵀ).map Complex.ofReal) =
        (M.voidQ k - (k ^ 2 * v ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ)).map Complex.ofReal := by
    rw [voidImpedanceMatrix_def]
    exact sub_eq_zero.mp (Matrix.surfaceImpedanceMatrix_riccati hT)
  have hT_diag : M.voidT k = Matrix.diagonal fun i ↦ (M.voidT k) i i := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [voidT_apply]
  have hT_diag_pos : ∀ i : Fin 3, 0 < (M.voidT k) i i := fun i ↦ by
    rcases M.isWaveAdmissible_iff.mp hAdm with ⟨hμ, hlam, hα, _⟩
    have hk2 : 0 < k ^ 2 := sq_pos_of_ne_zero hk
    have hlam' : 0 < 2 * M.μe + M.lamE := by linarith
    have := M.hρ₀; have := M.hϰ
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, voidT_apply,
        Matrix.diagonal_apply_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
      positivity
  have hT_inv : (M.voidT k)⁻¹ = Matrix.diagonal fun i ↦ ((M.voidT k) i i)⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    conv_lhs => rw [hT_diag]
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
      exact mul_inv_cancel₀ (hT_diag_pos i).ne'
    · simp [hij]
  set u : Fin 3 → ℂ := Complex.ofReal ∘ w
  have hu_star : star u = u := by ext i; simp [u]
  have hL_conj :
      (M.voidImpedanceMatrix k v + Complex.I • ((M.voidR k)ᵀ).map Complex.ofReal)ᴴ =
        M.voidImpedanceMatrix k v - Complex.I • (M.voidR k).map Complex.ofReal := by
    rw [Matrix.conjTranspose_add, hM_herm.eq, Matrix.conjTranspose_smul, Complex.star_def,
      Complex.conj_I, neg_smul, ← sub_eq_add_neg]
    congr 1; ext i j; simp [Matrix.conjTranspose_apply]
  have hz_star :
      star z = u ᵥ* (M.voidImpedanceMatrix k v - Complex.I • (M.voidR k).map Complex.ofReal) := by
    dsimp only [z]
    rw [← hu_star, Matrix.star_mulVec, hu_star, hL_conj]
  have hT_invℂ : ((M.voidT k)⁻¹).map Complex.ofReal =
      Matrix.diagonal fun i ↦ (((M.voidT k) i i)⁻¹ : ℂ) := by
    rw [hT_inv]; ext i j; by_cases hij : i = j <;> simp [hij]
  have hLHS :
      star u ⬝ᵥ (((M.voidImpedanceMatrix k v - Complex.I • (M.voidR k).map Complex.ofReal) *
          ((M.voidT k)⁻¹).map Complex.ofReal *
          (M.voidImpedanceMatrix k v + Complex.I • ((M.voidR k)ᵀ).map Complex.ofReal)) *ᵥ u) =
        ((∑ i : Fin 3, ((M.voidT k) i i)⁻¹ * Complex.normSq (z i) : ℝ) : ℂ) := by
    rw [hu_star, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← hz_star]
    change star z ⬝ᵥ ((((M.voidT k)⁻¹).map Complex.ofReal) *ᵥ z) = _
    rw [hT_invℂ]
    simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    apply Complex.ext <;> simp [Complex.normSq_apply] <;> ring
  have hRHS : star u ⬝ᵥ
      ((M.voidQ k - (k ^ 2 * v ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ)).map Complex.ofReal *ᵥ u) =
      ((w ⬝ᵥ ((M.voidQ k - (k ^ 2 * v ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ w) : ℝ) : ℂ) := by
    rw [hu_star]; simp [dotProduct, Matrix.mulVec, u]
  rw [hRic] at hLHS
  exact Complex.ofReal_inj.mp (hLHS.symm.trans hRHS)

private lemma case2_voidQ_sub_mulVec {M : MicroVoidsMedium} {k : ℝ} (hk : k ≠ 0) :
    let w : Fin 3 → ℝ := ![k * M.β / (M.ρ₀ * √M.ϰ), 0,
      -((2 * M.μe + M.lamE) / M.ρ₀ * k ^ 2 - k ^ 2 * M.coupledVoidSpeedSq k)]
    (M.voidQ k - (k ^ 2 * M.coupledVoidSpeedSq k) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ w = 0 := by
  intro w
  have hϰ : (√M.ϰ)⁻¹ ^ 2 = M.ϰ⁻¹ := by rw [inv_pow, Real.sq_sqrt M.hϰ.le]
  have hdet := M.det_planeWaveQ1Tilde_sub_sq hk (k ^ 2 * M.coupledVoidSpeedSq k)
  rw [sub_self, mul_zero, Matrix.det_fin_two] at hdet
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
    planeWaveQ1Tilde_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
    Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), mul_zero, sub_zero] at hdet
  ext i
  fin_cases i
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, voidQ_apply, w]; ring
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, voidQ_apply, w]
  · have h2 : ((M.voidQ k - (k ^ 2 * M.coupledVoidSpeedSq k) •
        (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ w) 2 =
        (M.β * k / (M.ρ₀ * √M.ϰ)) * (k * M.β / (M.ρ₀ * √M.ϰ)) -
          ((M.α * k ^ 2 + M.ξ) / (M.ρ₀ * M.ϰ) - k ^ 2 * M.coupledVoidSpeedSq k) *
            ((2 * M.μe + M.lamE) / M.ρ₀ * k ^ 2 - k ^ 2 * M.coupledVoidSpeedSq k) := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, voidQ_apply, w]; ring
    change ((M.voidQ k - (k ^ 2 * M.coupledVoidSpeedSq k) •
        (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ w) 2 = 0
    rw [h2]
    have hdet' :
        ((M.lamE + 2 * M.μe) * k ^ 2 / M.ρ₀ - k ^ 2 * M.coupledVoidSpeedSq k) *
            ((M.α * k ^ 2 + M.ξ) / (M.ρ₀ * M.ϰ) - k ^ 2 * M.coupledVoidSpeedSq k) -
          (M.β * k) ^ 2 * M.ρ₀⁻¹ ^ 2 * M.ϰ⁻¹ = 0 := by
      rw [← hdet, ← hϰ]; ring
    have hmul :
        (M.β * k / (M.ρ₀ * √M.ϰ)) * (k * M.β / (M.ρ₀ * √M.ϰ)) =
          (M.β * k) ^ 2 * M.ρ₀⁻¹ ^ 2 * M.ϰ⁻¹ := by
      rw [← hϰ]; ring
    rw [hmul]
    linear_combination -hdet'

private lemma case2_voidR_transpose_mulVec {M : MicroVoidsMedium} (k : ℝ) :
    let w : Fin 3 → ℝ := ![k * M.β / (M.ρ₀ * √M.ϰ), 0,
      -((2 * M.μe + M.lamE) / M.ρ₀ * k ^ 2 - k ^ 2 * M.coupledVoidSpeedSq k)]
    ((M.voidR k)ᵀ *ᵥ w) 0 = 0 ∧
      ((M.voidR k)ᵀ *ᵥ w) 1 =
        (k ^ 3 * M.β / (M.ρ₀ * √M.ϰ)) * (M.coupledVoidSpeedSq k - 2 * M.shearSpeedSq) ∧
      ((M.voidR k)ᵀ *ᵥ w) 2 = 0 ∧
      w ⬝ᵥ ((M.voidR k)ᵀ *ᵥ w) = 0 := by
  intro w
  have h0 : ((M.voidR k)ᵀ *ᵥ w) 0 = 0 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, voidR_apply, w]
  have h1 : ((M.voidR k)ᵀ *ᵥ w) 1 =
      (k ^ 3 * M.β / (M.ρ₀ * √M.ϰ)) * (M.coupledVoidSpeedSq k - 2 * M.shearSpeedSq) := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, voidR_apply, shearSpeedSq_def, w]; ring
  have h2 : ((M.voidR k)ᵀ *ᵥ w) 2 = 0 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, voidR_apply, w]
  have hdot : w ⬝ᵥ ((M.voidR k)ᵀ *ᵥ w) = 0 := by
    have hexp : w ⬝ᵥ ((M.voidR k)ᵀ *ᵥ w) =
        w 0 * ((M.voidR k)ᵀ *ᵥ w) 0 + w 1 * ((M.voidR k)ᵀ *ᵥ w) 1 +
          w 2 * ((M.voidR k)ᵀ *ᵥ w) 2 := by
      simp [dotProduct, Fin.sum_univ_three]
    rw [hexp, h0, h2]; simp [w]
  exact ⟨h0, h1, h2, hdot⟩

/-- **Transonic Negativity**: under `IsWaveAdmissible`, `k ≠ 0`, and either `M.β ≠ 0` or
`M.shearSpeed ≤ M.coupledVoidSpeed k`, there exists a subsonic speed `v ∈ (0, v̂(k))` at which
`(M.voidImpedanceMatrix k v).det.re < 0`. -/
theorem exists_subsonic_voidImpedanceMatrix_det_re_neg {M : MicroVoidsMedium}
    (hAdm : M.IsWaveAdmissible) {k : ℝ} (hk : k ≠ 0)
    (hcond : M.β ≠ 0 ∨ M.shearSpeed ≤ M.coupledVoidSpeed k) :
    ∃ v ∈ Set.Ioo 0 (M.limitingSpeed k), (M.voidImpedanceMatrix k v).det.re < 0 := by
  rcases M.isWaveAdmissible_iff.mp hAdm with ⟨hμ, hlam, hα, _⟩
  have hk2 : 0 < k ^ 2 := sq_pos_of_ne_zero hk
  have hlam' : 0 < 2 * M.μe + M.lamE := by linarith
  have hT₀₀_pos : 0 < (M.voidT k) 0 0 := by
    have := M.hρ₀
    simp only [voidT_apply, Matrix.diagonal_apply_eq, Matrix.cons_val_zero]
    positivity
  have hT₁₁_pos : 0 < (M.voidT k) 1 1 := by
    have := M.hρ₀
    simp only [voidT_apply, Matrix.diagonal_apply_eq, Matrix.cons_val_one, Matrix.cons_val_zero]
    positivity
  have hT₂₂_pos : 0 < (M.voidT k) 2 2 := by
    have := M.hρ₀; have := M.hϰ
    simp only [voidT_apply, Matrix.diagonal_apply_eq, Matrix.cons_val]
    positivity
  have hlim_pos : 0 < M.limitingSpeed k := M.limitingSpeed_pos hAdm hk
  by_contra hnot; push Not at hnot
  by_cases hvt : M.shearSpeed ≤ M.coupledVoidSpeed k
  · have hlim_eq : M.limitingSpeed k = M.shearSpeed := by rw [limitingSpeed_def, min_eq_left hvt]
    have hvtSq_pos : 0 < M.shearSpeedSq := by rw [shearSpeedSq_def]; exact div_pos hμ M.hρ₀
    set T₀₀ : ℝ := (M.voidT k) 0 0
    set T₁₁ : ℝ := (M.voidT k) 1 1
    set c₀ : ℝ := k ^ 2 * (M.μe / M.ρ₀)
    have hc₀_pos : 0 < c₀ := by have := M.hρ₀; dsimp only [c₀]; positivity
    have hc₀_sq_pos : 0 < c₀ ^ 2 := sq_pos_of_pos hc₀_pos
    set M₀₀ : ℝ := ((M.voidImpedanceMatrix k 0) 0 0).re
    have hM₀₀_pos : 0 < M₀₀ := voidImpedanceMatrix_diag_re_pos_zero hAdm hk 0
    set ε : ℝ := min (k ^ 2 * M.shearSpeedSq / 2)
      (min (c₀ ^ 2 / (8 * T₀₀)) ((c₀ ^ 2 / 2) ^ 2 / (8 * M₀₀ ^ 2 * T₁₁)))
    have hε_pos : 0 < ε := by positivity
    have hε_lt_kvt : ε < k ^ 2 * M.shearSpeedSq :=
      lt_of_le_of_lt (min_le_left _ _) (half_lt_self (by positivity))
    have hε_b1 : 2 * T₀₀ * ε < c₀ ^ 2 / 2 := by
      have h1 : ε ≤ c₀ ^ 2 / (8 * T₀₀) := (min_le_right _ _).trans (min_le_left _ _)
      have h2 : ε * (8 * T₀₀) ≤ c₀ ^ 2 := (le_div_iff₀ (by positivity : 0 < 8 * T₀₀)).mp h1
      have h3 : 2 * T₀₀ * ε = (1 / 4 : ℝ) * (ε * (8 * T₀₀)) := by ring
      linarith
    have hε_b2 : 4 * M₀₀ ^ 2 * T₁₁ * ε < (c₀ ^ 2 / 2) ^ 2 := by
      have h1 : ε ≤ (c₀ ^ 2 / 2) ^ 2 / (8 * M₀₀ ^ 2 * T₁₁) :=
        (min_le_right _ _).trans (min_le_right _ _)
      have h2 : ε * (8 * M₀₀ ^ 2 * T₁₁) ≤ (c₀ ^ 2 / 2) ^ 2 :=
        (le_div_iff₀ (by positivity : 0 < 8 * M₀₀ ^ 2 * T₁₁)).mp h1
      have h3 : 0 < (c₀ ^ 2 / 2) ^ 2 := by positivity
      linarith
    set v : ℝ := √(M.shearSpeedSq - ε / k ^ 2)
    have hvSq_pos : 0 < M.shearSpeedSq - ε / k ^ 2 := by rw [sub_pos, div_lt_iff₀ hk2]; linarith
    have hvSq_lt : M.shearSpeedSq - ε / k ^ 2 < M.shearSpeedSq := by
      linarith [div_pos hε_pos hk2]
    have hv_pos : 0 < v := Real.sqrt_pos.mpr hvSq_pos
    have hv_lt : v < M.limitingSpeed k := by
      rw [hlim_eq, shearSpeed_def]; exact Real.sqrt_lt_sqrt hvSq_pos.le hvSq_lt
    have hv_ico : v ∈ Set.Ico 0 (M.limitingSpeed k) := ⟨hv_pos.le, hv_lt⟩
    have hv_sq : v ^ 2 = M.shearSpeedSq - ε / k ^ 2 := Real.sq_sqrt hvSq_pos.le
    have hk_sub : k ^ 2 * (M.shearSpeedSq - v ^ 2) = ε := by
      rw [hv_sq]; field_simp [hk]; ring
    have hPSD : (M.voidImpedanceMatrix k v).PosSemidef :=
      (M.voidImpedanceMatrix_posSemidef_iff hAdm hk hv_ico).mpr (hnot v ⟨hv_pos, hv_lt⟩)
    set w : Fin 3 → ℝ := ![0, 1, 0]
    set e₀ : Fin 3 → ℂ := ![1, 0, 0]
    set u : Fin 3 → ℂ := Complex.ofReal ∘ w
    set z : Fin 3 → ℂ :=
      (M.voidImpedanceMatrix k v + Complex.I • ((M.voidR k)ᵀ).map Complex.ofReal) *ᵥ u
    have hquad_rhs :
        w ⬝ᵥ ((M.voidQ k - (k ^ 2 * v ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ w) = ε := by
      rw [← hk_sub]
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three, voidQ_apply, shearSpeedSq_def, w]
      ring
    have hric := M.voidImpedanceMatrix_riccati_quad_eq hAdm hk hv_ico w
    dsimp only at hric
    rw [hquad_rhs] at hric
    have hterm_nn : ∀ i : Fin 3, 0 ≤ ((M.voidT k) i i)⁻¹ * Complex.normSq (z i) := fun i ↦ by
      have hi : 0 < (M.voidT k) i i := by fin_cases i <;> assumption
      exact mul_nonneg (inv_nonneg.mpr hi.le) (Complex.normSq_nonneg _)
    have hz0_le : Complex.normSq (z 0) ≤ T₀₀ * ε :=
      (inv_mul_le_iff₀ hT₀₀_pos).mp (hric ▸ Finset.single_le_sum (fun i _ ↦ hterm_nn i)
        (Finset.mem_univ 0))
    have hz1_le : Complex.normSq (z 1) ≤ T₁₁ * ε :=
      (inv_mul_le_iff₀ hT₁₁_pos).mp (hric ▸ Finset.single_le_sum (fun i _ ↦ hterm_nn i)
        (Finset.mem_univ 1))
    have hz0_eq : z 0 = star e₀ ⬝ᵥ (M.voidImpedanceMatrix k v *ᵥ u) + Complex.I * (c₀ : ℂ) := by
      have he0 : star e₀ ⬝ᵥ (M.voidImpedanceMatrix k v *ᵥ u) =
          (M.voidImpedanceMatrix k v) 0 1 := by
        simp [e₀, u, w, dotProduct, Matrix.mulVec, Fin.sum_univ_three]
      rw [he0]
      simp [z, u, Matrix.mulVec, dotProduct, Fin.sum_univ_three, voidR_apply, w, c₀]; ring
    have hz1_eq : z 1 = (M.voidImpedanceMatrix k v) 1 1 := by
      simp [z, u, Matrix.mulVec, dotProduct, Fin.sum_univ_three, voidR_apply, w]
    have hM11_im : ((M.voidImpedanceMatrix k v) 1 1).im = 0 := by
      have h11 := congr_arg Complex.im (congrFun (congrFun hPSD.isHermitian.eq 1) 1)
      simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at h11
      linarith
    have huMu_sq : ((star u ⬝ᵥ (M.voidImpedanceMatrix k v *ᵥ u)).re) ^ 2 ≤ T₁₁ * ε := by
      have hu_eq :
          star u ⬝ᵥ (M.voidImpedanceMatrix k v *ᵥ u) = (M.voidImpedanceMatrix k v) 1 1 := by
        simp [u, w, dotProduct, Matrix.mulVec, Fin.sum_univ_three]
      have hns : Complex.normSq (z 1) = (((M.voidImpedanceMatrix k v) 1 1).re) ^ 2 := by
        rw [hz1_eq, Complex.normSq_apply, hM11_im]; ring
      rw [hu_eq]; linarith
    have hM00_le : (star e₀ ⬝ᵥ (M.voidImpedanceMatrix k v *ᵥ e₀)).re ≤ M₀₀ := by
      have hdiff := voidImpedanceMatrix_sub_posDef hAdm hk ⟨le_rfl, hlim_pos⟩ hv_ico hv_pos
      have hne : e₀ ≠ 0 := fun h0 ↦ by have h1 := congrFun h0 0; simp [e₀] at h1
      have hpos := hdiff.re_dotProduct_pos hne
      rw [RCLike.re_eq_complex_re] at hpos
      have hsimp :
          (star e₀ ⬝ᵥ ((M.voidImpedanceMatrix k 0 - M.voidImpedanceMatrix k v) *ᵥ e₀)).re =
            M₀₀ - (star e₀ ⬝ᵥ (M.voidImpedanceMatrix k v *ᵥ e₀)).re := by
        simp [e₀, M₀₀, dotProduct, Matrix.mulVec, Fin.sum_univ_three]
      linarith
    exact psd_riccati_contradiction hPSD e₀ u hM00_le huMu_sq hz0_le hz0_eq hε_b1 hε_b2
  · push Not at hvt
    have hβ : M.β ≠ 0 := hcond.resolve_right (not_le.mpr hvt)
    have hlim_eq : M.limitingSpeed k = M.coupledVoidSpeed k := by
      rw [limitingSpeed_def, min_eq_right hvt.le]
    have hvmSq_pos : 0 < M.coupledVoidSpeedSq k :=
      (M.coupledVoidSpeedSq_pos_and_le_fast hAdm hk).1
    have hvtSq_pos : 0 < M.shearSpeedSq := by rw [shearSpeedSq_def]; exact div_pos hμ M.hρ₀
    have hvmSq_lt_vtSq : M.coupledVoidSpeedSq k < M.shearSpeedSq := by
      have hvm_nn : 0 ≤ M.coupledVoidSpeed k := by
        rw [coupledVoidSpeed_def]; exact Real.sqrt_nonneg _
      have hsq : M.coupledVoidSpeed k ^ 2 < M.shearSpeed ^ 2 := by nlinarith
      rwa [coupledVoidSpeed_def, Real.sq_sqrt hvmSq_pos.le,
        shearSpeed_def, Real.sq_sqrt hvtSq_pos.le] at hsq
    set w : Fin 3 → ℝ := ![k * M.β / (M.ρ₀ * √M.ϰ), 0,
      -((2 * M.μe + M.lamE) / M.ρ₀ * k ^ 2 - k ^ 2 * M.coupledVoidSpeedSq k)]
    have hw0_ne : w 0 ≠ 0 := by
      have hϰpos : 0 < √M.ϰ := Real.sqrt_pos.mpr M.hϰ
      have := M.hρ₀
      exact div_ne_zero (mul_ne_zero hk hβ) (mul_ne_zero this.ne' hϰpos.ne')
    set W : ℝ := w ⬝ᵥ w
    have hW_pos : 0 < W := by
      have hW_eq : W = w 0 ^ 2 + w 2 ^ 2 := by simp [W, dotProduct, w]; ring
      rw [hW_eq]
      nlinarith [sq_pos_of_ne_zero hw0_ne, sq_nonneg (w 2)]
    obtain ⟨_, hRw1, _, hwRw⟩ := case2_voidR_transpose_mulVec (M := M) k
    set c₁ : ℝ := ((M.voidR k)ᵀ *ᵥ w) 1
    have hc₁_ne : c₁ ≠ 0 := by
      have h1 : k ^ 3 * M.β / (M.ρ₀ * √M.ϰ) ≠ 0 := by
        have hϰpos : 0 < √M.ϰ := Real.sqrt_pos.mpr M.hϰ
        have := M.hρ₀
        exact div_ne_zero (mul_ne_zero (pow_ne_zero 3 hk) hβ) (mul_ne_zero this.ne' hϰpos.ne')
      have h2 : M.coupledVoidSpeedSq k - 2 * M.shearSpeedSq < 0 := by linarith
      rw [show c₁ = _ from hRw1]
      exact mul_ne_zero h1 h2.ne
    have hc₁_sq_pos : 0 < c₁ ^ 2 := sq_pos_of_ne_zero hc₁_ne
    set T₀₀ : ℝ := (M.voidT k) 0 0
    set T₁₁ : ℝ := (M.voidT k) 1 1
    set T₂₂ : ℝ := (M.voidT k) 2 2
    set C₁ : ℝ := 2 * (w 0 ^ 2 * T₀₀ + w 2 ^ 2 * T₂₂)
    have hC₁_pos : 0 < C₁ := by
      have hw0_sq : 0 < w 0 ^ 2 := sq_pos_of_ne_zero hw0_ne
      have hw2_nn : 0 ≤ w 2 ^ 2 := sq_nonneg (w 2)
      dsimp only [C₁]; nlinarith
    set M₁₁ : ℝ := ((M.voidImpedanceMatrix k 0) 1 1).re
    have hM₁₁_pos : 0 < M₁₁ := voidImpedanceMatrix_diag_re_pos_zero hAdm hk 1
    set ε : ℝ := min (k ^ 2 * M.coupledVoidSpeedSq k * W / 2)
      (min (c₁ ^ 2 / (8 * T₁₁)) ((c₁ ^ 2 / 2) ^ 2 / (8 * M₁₁ ^ 2 * C₁)))
    have hε_pos : 0 < ε := by positivity
    have hε_lt : ε < k ^ 2 * M.coupledVoidSpeedSq k * W :=
      lt_of_le_of_lt (min_le_left _ _) (half_lt_self (by positivity))
    have hε_b1 : 2 * T₁₁ * ε < c₁ ^ 2 / 2 := by
      have h1 : ε ≤ c₁ ^ 2 / (8 * T₁₁) := (min_le_right _ _).trans (min_le_left _ _)
      have h2 : ε * (8 * T₁₁) ≤ c₁ ^ 2 := (le_div_iff₀ (by positivity : 0 < 8 * T₁₁)).mp h1
      have h3 : 2 * T₁₁ * ε = (1 / 4 : ℝ) * (ε * (8 * T₁₁)) := by ring
      linarith
    have hε_b2 : 4 * M₁₁ ^ 2 * C₁ * ε < (c₁ ^ 2 / 2) ^ 2 := by
      have h1 : ε ≤ (c₁ ^ 2 / 2) ^ 2 / (8 * M₁₁ ^ 2 * C₁) :=
        (min_le_right _ _).trans (min_le_right _ _)
      have h2 : ε * (8 * M₁₁ ^ 2 * C₁) ≤ (c₁ ^ 2 / 2) ^ 2 :=
        (le_div_iff₀ (by positivity : 0 < 8 * M₁₁ ^ 2 * C₁)).mp h1
      have h3 : 0 < (c₁ ^ 2 / 2) ^ 2 := by positivity
      linarith
    set v : ℝ := √(M.coupledVoidSpeedSq k - ε / (k ^ 2 * W))
    have hvSq_pos : 0 < M.coupledVoidSpeedSq k - ε / (k ^ 2 * W) := by
      rw [sub_pos, div_lt_iff₀ (mul_pos hk2 hW_pos)]; linarith
    have hvSq_lt : M.coupledVoidSpeedSq k - ε / (k ^ 2 * W) < M.coupledVoidSpeedSq k := by
      linarith [div_pos hε_pos (mul_pos hk2 hW_pos)]
    have hv_pos : 0 < v := Real.sqrt_pos.mpr hvSq_pos
    have hv_lt : v < M.limitingSpeed k := by
      rw [hlim_eq, coupledVoidSpeed_def]; exact Real.sqrt_lt_sqrt hvSq_pos.le hvSq_lt
    have hv_ico : v ∈ Set.Ico 0 (M.limitingSpeed k) := ⟨hv_pos.le, hv_lt⟩
    have hv_sq : v ^ 2 = M.coupledVoidSpeedSq k - ε / (k ^ 2 * W) := Real.sq_sqrt hvSq_pos.le
    have hk_sub : k ^ 2 * (M.coupledVoidSpeedSq k - v ^ 2) * W = ε := by
      rw [hv_sq]; field_simp [hk, hW_pos.ne']; ring
    have hPSD : (M.voidImpedanceMatrix k v).PosSemidef :=
      (M.voidImpedanceMatrix_posSemidef_iff hAdm hk hv_ico).mpr (hnot v ⟨hv_pos, hv_lt⟩)
    set u : Fin 3 → ℂ := Complex.ofReal ∘ w
    set e₁ : Fin 3 → ℂ := ![0, 1, 0]
    set z : Fin 3 → ℂ :=
      (M.voidImpedanceMatrix k v + Complex.I • ((M.voidR k)ᵀ).map Complex.ofReal) *ᵥ u
    have hQw0 := case2_voidQ_sub_mulVec (M := M) hk
    have hQv_eq : (M.voidQ k - (k ^ 2 * v ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ w =
        (k ^ 2 * (M.coupledVoidSpeedSq k - v ^ 2)) • w := by
      have hmat : M.voidQ k - (k ^ 2 * v ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) =
          (M.voidQ k - (k ^ 2 * M.coupledVoidSpeedSq k) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) +
            (k ^ 2 * (M.coupledVoidSpeedSq k - v ^ 2)) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
        ext i j
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
      rw [hmat, Matrix.add_mulVec, hQw0, zero_add, Matrix.smul_mulVec, Matrix.one_mulVec]
    have hquad_rhs :
        w ⬝ᵥ ((M.voidQ k - (k ^ 2 * v ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ w) = ε := by
      rw [hQv_eq, dotProduct_smul, smul_eq_mul]; exact hk_sub
    have hric := M.voidImpedanceMatrix_riccati_quad_eq hAdm hk hv_ico w
    dsimp only at hric
    rw [hquad_rhs] at hric
    have hterm_nn : ∀ i : Fin 3, 0 ≤ ((M.voidT k) i i)⁻¹ * Complex.normSq (z i) := fun i ↦ by
      have hi : 0 < (M.voidT k) i i := by fin_cases i <;> assumption
      exact mul_nonneg (inv_nonneg.mpr hi.le) (Complex.normSq_nonneg _)
    have hz0_le : Complex.normSq (z 0) ≤ T₀₀ * ε :=
      (inv_mul_le_iff₀ hT₀₀_pos).mp (hric ▸ Finset.single_le_sum (fun i _ ↦ hterm_nn i)
        (Finset.mem_univ 0))
    have hz1_le : Complex.normSq (z 1) ≤ T₁₁ * ε :=
      (inv_mul_le_iff₀ hT₁₁_pos).mp (hric ▸ Finset.single_le_sum (fun i _ ↦ hterm_nn i)
        (Finset.mem_univ 1))
    have hz2_le : Complex.normSq (z 2) ≤ T₂₂ * ε :=
      (inv_mul_le_iff₀ hT₂₂_pos).mp (hric ▸ Finset.single_le_sum (fun i _ ↦ hterm_nn i)
        (Finset.mem_univ 2))
    have hu_star : star u = u := by ext i; simp [u]
    have hu_z_eq : star u ⬝ᵥ z = star u ⬝ᵥ (M.voidImpedanceMatrix k v *ᵥ u) := by
      have hRt : (Complex.I • ((M.voidR k)ᵀ).map Complex.ofReal) *ᵥ u =
          fun i ↦ Complex.I * ((((M.voidR k)ᵀ *ᵥ w) i : ℝ) : ℂ) := by
        ext i; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, u]; ring
      have hdot0 : star u ⬝ᵥ ((Complex.I • ((M.voidR k)ᵀ).map Complex.ofReal) *ᵥ u) = 0 := by
        rw [hRt, hu_star]
        have hsum : star u ⬝ᵥ (fun i ↦ Complex.I * ((((M.voidR k)ᵀ *ᵥ w) i : ℝ) : ℂ)) =
            Complex.I * ((w ⬝ᵥ ((M.voidR k)ᵀ *ᵥ w) : ℝ) : ℂ) := by
          simp [dotProduct, Fin.sum_univ_three, u]; ring
        rw [hu_star] at hsum
        rw [hsum, hwRw, Complex.ofReal_zero, mul_zero]
      dsimp only [z]
      rw [Matrix.add_mulVec, dotProduct_add, hdot0, add_zero]
    have hu_z_two : star u ⬝ᵥ z = (w 0 : ℂ) * z 0 + (w 2 : ℂ) * z 2 := by
      rw [hu_star]; simp [dotProduct, Fin.sum_univ_three, u, w]
    have huMu_im : (star u ⬝ᵥ (M.voidImpedanceMatrix k v *ᵥ u)).im = 0 :=
      hPSD.isHermitian.im_star_dotProduct_mulVec_self u
    have huMu_sq : ((star u ⬝ᵥ (M.voidImpedanceMatrix k v *ᵥ u)).re) ^ 2 ≤ C₁ * ε := by
      have hns : ((star u ⬝ᵥ (M.voidImpedanceMatrix k v *ᵥ u)).re) ^ 2 =
          Complex.normSq (star u ⬝ᵥ z) := by
        rw [← hu_z_eq, Complex.normSq_apply]
        have him : (star u ⬝ᵥ z).im = 0 := hu_z_eq ▸ huMu_im
        rw [him]; ring
      rw [hns, hu_z_two]
      have htri := complex_normSq_add_le ((w 0 : ℂ) * z 0) ((w 2 : ℂ) * z 2)
      rw [Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_mul, Complex.normSq_ofReal]
        at htri
      have h0 : w 0 * w 0 * Complex.normSq (z 0) ≤ w 0 ^ 2 * (T₀₀ * ε) := by
        rw [← sq]; exact mul_le_mul_of_nonneg_left hz0_le (sq_nonneg _)
      have h2 : w 2 * w 2 * Complex.normSq (z 2) ≤ w 2 ^ 2 * (T₂₂ * ε) := by
        rw [← sq]; exact mul_le_mul_of_nonneg_left hz2_le (sq_nonneg _)
      have hC : 2 * (w 0 ^ 2 * (T₀₀ * ε) + w 2 ^ 2 * (T₂₂ * ε)) = C₁ * ε := by
        dsimp only [C₁]; ring
      linarith
    have hz1_eq : z 1 = star e₁ ⬝ᵥ (M.voidImpedanceMatrix k v *ᵥ u) + Complex.I * (c₁ : ℂ) := by
      have he1_dot : star e₁ ⬝ᵥ (M.voidImpedanceMatrix k v *ᵥ u) =
          (M.voidImpedanceMatrix k v *ᵥ u) 1 := by
        simp [e₁, dotProduct, Fin.sum_univ_three]
      rw [he1_dot]
      dsimp only [z, c₁]
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, u]; ring
    have hM11_le : (star e₁ ⬝ᵥ (M.voidImpedanceMatrix k v *ᵥ e₁)).re ≤ M₁₁ := by
      have hdiff := voidImpedanceMatrix_sub_posDef hAdm hk ⟨le_rfl, hlim_pos⟩ hv_ico hv_pos
      have hne : e₁ ≠ 0 := fun h0 ↦ by have h1 := congrFun h0 1; simp [e₁] at h1
      have hpos := hdiff.re_dotProduct_pos hne
      rw [RCLike.re_eq_complex_re] at hpos
      have hsimp :
          (star e₁ ⬝ᵥ ((M.voidImpedanceMatrix k 0 - M.voidImpedanceMatrix k v) *ᵥ e₁)).re =
            M₁₁ - (star e₁ ⬝ᵥ (M.voidImpedanceMatrix k v *ᵥ e₁)).re := by
        simp [e₁, M₁₁, dotProduct, Matrix.mulVec, Fin.sum_univ_three]
      linarith
    exact psd_riccati_contradiction hPSD e₁ u hM11_le huMu_sq hz1_le hz1_eq hε_b1 hε_b2

/-! ### 2. Sharp Repaired Theorem 7.1 -/

/-- **Sharp Repaired Theorem 7.1 — Necessary and Sufficient Criterion**:
under `IsWaveAdmissible` and `k ≠ 0`, `det (M.voidImpedanceMatrix k v) = 0` has a unique subsonic
root `v ∈ [0, v̂(k))` iff `0 ≤ (M.voidImpedanceMatrix k 0).det.re` and either
`(M.voidImpedanceMatrix k 0).det.re = 0` or `(M.voidImpedanceMatrix k v).det.re < 0` for some
`v ∈ (0, v̂(k))`. -/
theorem existsUnique_subsonic_secular_root_iff {M : MicroVoidsMedium} (hAdm : M.IsWaveAdmissible)
    {k : ℝ} (hk : k ≠ 0) :
    (∃! v, v ∈ Set.Ico 0 (M.limitingSpeed k) ∧ (M.voidImpedanceMatrix k v).det = 0) ↔
      0 ≤ (M.voidImpedanceMatrix k 0).det.re ∧
        ((M.voidImpedanceMatrix k 0).det.re = 0 ∨
          ∃ v ∈ Set.Ioo 0 (M.limitingSpeed k), (M.voidImpedanceMatrix k v).det.re < 0) := by
  have hiff := fuMielke_item4_secular_iff (M.voidT_posDef hAdm hk) (M.voidQ_posDef hAdm hk) hk
    (isMatrixLimitingSpeed_void hAdm hk)
  simpa only [voidImpedanceMatrix_def, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_smul,
    sub_zero] using hiff

/-- **Repaired Theorem 7.1 Under Nonnegative Static Determinant**: under `IsWaveAdmissible`,
`k ≠ 0`, `0 ≤ (M.voidImpedanceMatrix k 0).det.re`, and
`M.β ≠ 0 ∨ M.shearSpeed ≤ M.coupledVoidSpeed k`, there exists a unique subsonic secular root
`v ∈ [0, v̂(k))`, which is strictly positive whenever `0 < (M.voidImpedanceMatrix k 0).det.re`. -/
theorem existsUnique_subsonic_secular_root_of_static_nonneg {M : MicroVoidsMedium}
    (hAdm : M.IsWaveAdmissible) {k : ℝ} (hk : k ≠ 0)
    (h0 : 0 ≤ (M.voidImpedanceMatrix k 0).det.re)
    (hcond : M.β ≠ 0 ∨ M.shearSpeed ≤ M.coupledVoidSpeed k) :
    (∃! v, v ∈ Set.Ico 0 (M.limitingSpeed k) ∧ (M.voidImpedanceMatrix k v).det = 0) ∧
      (0 < (M.voidImpedanceMatrix k 0).det.re →
        ∀ v ∈ Set.Ico 0 (M.limitingSpeed k), (M.voidImpedanceMatrix k v).det = 0 → 0 < v) := by
  have hneg := M.exists_subsonic_voidImpedanceMatrix_det_re_neg hAdm hk hcond
  refine ⟨(M.existsUnique_subsonic_secular_root_iff hAdm hk).mpr ⟨h0, Or.inr hneg⟩, ?_⟩
  intro h0pos v hv hdet
  refine lt_of_le_of_ne hv.1 fun hv0 ↦ ?_
  subst hv0
  rw [hdet, Complex.zero_re] at h0pos
  exact lt_irrefl 0 h0pos

/-- **Unconditional Positive-Energy Rayleigh Wave Existence & Uniqueness**: under
`M.HasPositiveEnergy`, `k ≠ 0`, and `M.β ≠ 0 ∨ M.shearSpeed ≤ M.coupledVoidSpeed k`, there
exists a unique subsonic speed `v ∈ (0, v̂(k))` (unique across `[0, v̂(k))`) satisfying
`det (M.voidImpedanceMatrix k v) = 0`, together with a nontrivial amplitude vector
`y₀ ≠ 0` satisfying `M.voidImpedanceMatrix k v *ᵥ y₀ = 0`. -/
theorem HasPositiveEnergy.existsUnique_subsonic_secular_root {M : MicroVoidsMedium}
    (h : M.HasPositiveEnergy) {k : ℝ} (hk : k ≠ 0)
    (hcond : M.β ≠ 0 ∨ M.shearSpeed ≤ M.coupledVoidSpeed k) :
    (∃! v, v ∈ Set.Ioo 0 (M.limitingSpeed k) ∧ (M.voidImpedanceMatrix k v).det = 0) ∧
      (∃! v, v ∈ Set.Ico 0 (M.limitingSpeed k) ∧ (M.voidImpedanceMatrix k v).det = 0) ∧
      (∀ v ∈ Set.Ico 0 (M.limitingSpeed k), (M.voidImpedanceMatrix k v).det = 0 →
        ∃ y₀ : Fin 3 → ℂ, y₀ ≠ 0 ∧ M.voidImpedanceMatrix k v *ᵥ y₀ = 0) := by
  have hAdm := h.isWaveAdmissible
  have h0pos : 0 < (M.voidImpedanceMatrix k 0).det.re := h.voidImpedanceMatrix_zero_det_pos hk
  obtain ⟨⟨v, ⟨hv_ico, hv_det⟩, hv_uniq⟩, hpos_imp⟩ :=
    M.existsUnique_subsonic_secular_root_of_static_nonneg hAdm hk h0pos.le hcond
  have hv_pos : 0 < v := hpos_imp h0pos v hv_ico hv_det
  refine ⟨⟨v, ⟨⟨hv_pos, hv_ico.2⟩, hv_det⟩, fun w ⟨hw_ioo, hw_det⟩ ↦
      hv_uniq w ⟨⟨hw_ioo.1.le, hw_ioo.2⟩, hw_det⟩⟩,
    ⟨v, ⟨hv_ico, hv_det⟩, hv_uniq⟩,
    fun w _ hw_det ↦ Matrix.exists_mulVec_eq_zero_iff.mpr hw_det⟩

/-- **End-to-End 3D Half-Space Rayleigh Wave Existence & Uniqueness (`HasPositiveEnergy`)**:
under `M.HasPositiveEnergy`, `0 < k`, and `M.β ≠ 0 ∨ M.shearSpeed ≤ M.coupledVoidSpeed k`, there
exists a unique subsonic speed `v ∈ (0, v̂(k))` solving `det ℳ_v = 0` together with an explicit
nontrivial 3D half-space Rayleigh wave `(u, ζ)` solving the Cowin–Nunziato PDE, traction-free
boundary conditions on `x₂ = 0`, far-field decay as `x₂ → ∞`, and plane-strain `u₃ = 0`. -/
theorem HasPositiveEnergy.existsUnique_rayleighWave {M : MicroVoidsMedium}
    (h : M.HasPositiveEnergy) {k : ℝ} (hk : 0 < k)
    (hcond : M.β ≠ 0 ∨ M.shearSpeed ≤ M.coupledVoidSpeed k) :
    (∃! v, v ∈ Set.Ioo 0 (M.limitingSpeed k) ∧ (M.voidImpedanceMatrix k v).det = 0) ∧
      ∀ v ∈ Set.Ioo 0 (M.limitingSpeed k), (M.voidImpedanceMatrix k v).det = 0 →
        ∃ (u : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
          (ζ : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ),
          M.IsVoidPDESolution u ζ ∧ M.IsTractionFreeHalfSpaceBC u ζ ∧ M.IsHalfSpaceDecay u ζ ∧
            (∃ x ∈ halfSpace, u x 0 ≠ 0 ∨ ζ x 0 ≠ 0) ∧ ∀ x t, u x t 2 = 0 := by
  obtain ⟨huniq, _, hnull⟩ := h.existsUnique_subsonic_secular_root hk.ne' hcond
  refine ⟨huniq, fun v hv hdet ↦ ?_⟩
  obtain ⟨y₀, hy₀, hker⟩ := hnull v ⟨hv.1.le, hv.2⟩ hdet
  exact ⟨_, _, M.rayleighWave_of_secular_kernel h.isWaveAdmissible hk hv.1.le hv.2 hy₀ hker⟩

end MicroVoidsMedium

namespace RelaxedMicromorphicMedium

/-- **Unconditional Relaxed-Micromorphic Rayleigh Wave Existence & Uniqueness**: under
dislocation-form positivity `R.HasDislocationPositivity`,
`R.toMicroVoids.β = -(2 μ_e + 3 λ_e) < 0`, so for every `k ≠ 0` the reduced medium
`R.toMicroVoids` admits a unique subsonic secular root `v ∈ (0, R.toMicroVoids.limitingSpeed k)`
with nontrivial null vector `y₀ ≠ 0`. -/
theorem HasDislocationPositivity.existsUnique_subsonic_secular_root
    {R : RelaxedMicromorphicMedium} (h : R.HasDislocationPositivity) {k : ℝ} (hk : k ≠ 0) :
    (∃! v, v ∈ Set.Ioo 0 (R.toMicroVoids.limitingSpeed k) ∧
        (R.toMicroVoids.voidImpedanceMatrix k v).det = 0) ∧
      (∃! v, v ∈ Set.Ico 0 (R.toMicroVoids.limitingSpeed k) ∧
        (R.toMicroVoids.voidImpedanceMatrix k v).det = 0) ∧
      (∀ v ∈ Set.Ico 0 (R.toMicroVoids.limitingSpeed k),
        (R.toMicroVoids.voidImpedanceMatrix k v).det = 0 →
        ∃ y₀ : Fin 3 → ℂ, y₀ ≠ 0 ∧ R.toMicroVoids.voidImpedanceMatrix k v *ᵥ y₀ = 0) := by
  have hpe : R.toMicroVoids.HasPositiveEnergy :=
    (RelaxedMicromorphicMedium.toMicroVoids_hasPositiveEnergy_iff R).mpr h
  have hK : 0 < 2 * R.μe + 3 * R.lamE := (R.hasDislocationPositivity_iff.mp h).2.1
  have hβ : R.toMicroVoids.β ≠ 0 := by rw [R.toMicroVoids_β]; linarith
  exact hpe.existsUnique_subsonic_secular_root hk (Or.inl hβ)

/-- **End-to-End 3D Half-Space Rayleigh Wave Existence & Uniqueness (`HasDislocationPositivity`)**:
for any relaxed micromorphic medium satisfying dislocation-form positivity and any `k > 0`,
`R.toMicroVoids` admits a unique subsonic secular speed `v ∈ (0, v̂(k))` and a corresponding
nontrivial 3D half-space Rayleigh wave `(u, ζ)`. -/
theorem HasDislocationPositivity.existsUnique_rayleighWave
    {R : RelaxedMicromorphicMedium} (h : R.HasDislocationPositivity) {k : ℝ} (hk : 0 < k) :
    (∃! v, v ∈ Set.Ioo 0 (R.toMicroVoids.limitingSpeed k) ∧
        (R.toMicroVoids.voidImpedanceMatrix k v).det = 0) ∧
      ∀ v ∈ Set.Ioo 0 (R.toMicroVoids.limitingSpeed k),
        (R.toMicroVoids.voidImpedanceMatrix k v).det = 0 →
        ∃ (u : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
          (ζ : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ),
          R.toMicroVoids.IsVoidPDESolution u ζ ∧
            R.toMicroVoids.IsTractionFreeHalfSpaceBC u ζ ∧
            R.toMicroVoids.IsHalfSpaceDecay u ζ ∧
            (∃ x ∈ halfSpace, u x 0 ≠ 0 ∨ ζ x 0 ≠ 0) ∧ ∀ x t, u x t 2 = 0 := by
  have hpe : R.toMicroVoids.HasPositiveEnergy :=
    (RelaxedMicromorphicMedium.toMicroVoids_hasPositiveEnergy_iff R).mpr h
  have hK : 0 < 2 * R.μe + 3 * R.lamE := (R.hasDislocationPositivity_iff.mp h).2.1
  have hβ : R.toMicroVoids.β ≠ 0 := by rw [R.toMicroVoids_β]; linarith
  exact hpe.existsUnique_rayleighWave hk (Or.inl hβ)

end RelaxedMicromorphicMedium

/-- **Section 8 Structural Steel S235 Certification**: for every nonzero wave number `k ≠ 0`
(in particular `k = 1`), `structuralSteelS235` admits a unique subsonic Rayleigh wave speed
`v ∈ (0, structuralSteelS235.limitingSpeed k)` with nontrivial polarization `y₀ ≠ 0`. -/
theorem structuralSteelS235_existsUnique_subsonic_secular_root {k : ℝ} (hk : k ≠ 0) :
    (∃! v, v ∈ Set.Ioo 0 (structuralSteelS235.limitingSpeed k) ∧
        (structuralSteelS235.voidImpedanceMatrix k v).det = 0) ∧
      (∃ y₀ : Fin 3 → ℂ, y₀ ≠ 0 ∧
        ∀ v ∈ Set.Ico 0 (structuralSteelS235.limitingSpeed k),
          (structuralSteelS235.voidImpedanceMatrix k v).det = 0 →
          structuralSteelS235.voidImpedanceMatrix k v *ᵥ y₀ = 0) := by
  have hpe : structuralSteelS235Relaxed.toMicroVoids.HasPositiveEnergy := by
    simpa only [← structuralSteelS235_def] using structuralSteelS235_hasPositiveEnergy
  have hdis : structuralSteelS235Relaxed.HasDislocationPositivity :=
    (RelaxedMicromorphicMedium.toMicroVoids_hasPositiveEnergy_iff
      structuralSteelS235Relaxed).mp hpe
  have hres := hdis.existsUnique_subsonic_secular_root hk
  rw [← structuralSteelS235_def] at hres
  rcases hres with ⟨⟨v, ⟨hv_ioo, hv_det⟩, hv_uniq⟩, _, hnull⟩
  obtain ⟨y₀, hy₀, hMy₀⟩ := hnull v ⟨hv_ioo.1.le, hv_ioo.2⟩ hv_det
  refine ⟨⟨v, ⟨hv_ioo, hv_det⟩, hv_uniq⟩, ⟨y₀, hy₀, fun w hw_ico hw_det ↦ ?_⟩⟩
  have hw_eq : w = v := by
    by_cases hw0 : w = 0
    · subst hw0
      have h0pos := structuralSteelS235_hasPositiveEnergy.voidImpedanceMatrix_zero_det_pos hk
      rw [hw_det, Complex.zero_re] at h0pos
      exact absurd h0pos (lt_irrefl 0)
    · exact hv_uniq w ⟨⟨lt_of_le_of_ne hw_ico.1 (Ne.symm hw0), hw_ico.2⟩, hw_det⟩
  rw [hw_eq]; exact hMy₀

/-- **Section 8 Structural Steel S235 Full 3D Half-Space Rayleigh Wave Certification**: for every
positive wave number `k > 0` (in particular `k = 1`), `structuralSteelS235` admits a unique
subsonic Rayleigh speed `v ∈ (0, v̂(k))` and a nontrivial 3D half-space Rayleigh wave `(u, ζ)`. -/
theorem structuralSteelS235_existsUnique_rayleighWave {k : ℝ} (hk : 0 < k) :
    (∃! v, v ∈ Set.Ioo 0 (structuralSteelS235.limitingSpeed k) ∧
        (structuralSteelS235.voidImpedanceMatrix k v).det = 0) ∧
      ∀ v ∈ Set.Ioo 0 (structuralSteelS235.limitingSpeed k),
        (structuralSteelS235.voidImpedanceMatrix k v).det = 0 →
        ∃ (u : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
          (ζ : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ),
          structuralSteelS235.IsVoidPDESolution u ζ ∧
            structuralSteelS235.IsTractionFreeHalfSpaceBC u ζ ∧
            structuralSteelS235.IsHalfSpaceDecay u ζ ∧
            (∃ x ∈ halfSpace, u x 0 ≠ 0 ∨ ζ x 0 ≠ 0) ∧ ∀ x t, u x t 2 = 0 := by
  have hpe : structuralSteelS235Relaxed.toMicroVoids.HasPositiveEnergy := by
    simpa only [← structuralSteelS235_def] using structuralSteelS235_hasPositiveEnergy
  have hdis : structuralSteelS235Relaxed.HasDislocationPositivity :=
    (RelaxedMicromorphicMedium.toMicroVoids_hasPositiveEnergy_iff
      structuralSteelS235Relaxed).mp hpe
  simpa only [← structuralSteelS235_def] using hdis.existsUnique_rayleighWave hk

/-! ### 3. Two Compiling Counterexamples to Unguarded Theorem 7.1 -/

private lemma det_re_neg_and_no_subsonic_root_of_static_neg {M : MicroVoidsMedium}
    (hAdm : M.IsWaveAdmissible) (h0 : (M.voidImpedanceMatrix 1 0).det.re < 0) :
    (∀ v ∈ Set.Ico 0 (M.limitingSpeed 1), (M.voidImpedanceMatrix 1 v).det.re < 0) ∧
      ¬ ∃ v ∈ Set.Ico 0 (M.limitingSpeed 1), (M.voidImpedanceMatrix 1 v).det = 0 := by
  have hall : ∀ v ∈ Set.Ico 0 (M.limitingSpeed 1), (M.voidImpedanceMatrix 1 v).det.re < 0 := by
    intro v hv
    rcases eq_or_lt_of_le hv.1 with hv0 | hv_pos
    · subst hv0; exact h0
    · have hT := M.subsonic_strohFamilyT_posDef hAdm one_ne_zero hv.1 hv.2
      have hHerm : (M.voidImpedanceMatrix 1 v).IsHermitian := by
        rw [MicroVoidsMedium.voidImpedanceMatrix_def]
        exact Matrix.surfaceImpedanceMatrix_isHermitian hT
      have hre : ((M.voidImpedanceMatrix 1 v).map Complex.re).PosDef := by
        rw [MicroVoidsMedium.voidImpedanceMatrix_def]
        exact Matrix.surfaceImpedanceMatrix_map_re_posDef hT
      have hsub := voidImpedanceMatrix_sub_posDef hAdm one_ne_zero
        ⟨le_rfl, M.limitingSpeed_pos hAdm one_ne_zero⟩ hv hv_pos
      exact Matrix.det_re_neg_of_posDef_sub_of_det_re_nonpos_fin3 hHerm hre hsub h0.le
  refine ⟨hall, fun ⟨v, hv, hdet⟩ ↦ ?_⟩
  have hlt := hall v hv
  rw [hdet, Complex.zero_re] at hlt
  exact lt_irrefl 0 hlt

/-- **First Counterexample to Unguarded Theorem 7.1**: under `IsWaveAdmissible`
alone (without `HasPositiveEnergy` or `0 ≤ det ℳ_0`), `(ℳ_0).det.re < 0` propagates by strict
Loewner decrease to `(ℳ_v).det.re < 0` for every `v ∈ [0, v̂(1))`, leaving NO subsonic secular
root in the `E > 0, ν > 1` regime, the `E < 0, ν < -1` regime, and for a relaxed-micromorphic
medium `R.toMicroVoids` with positive micro-scale and curvature moduli. -/
theorem theorem71_neg_static_det_counterexample :
    (∃ M₁ : MicroVoidsMedium, M₁.IsWaveAdmissible ∧ 0 < M₁.youngModulus ∧ 1 < M₁.poissonRatio ∧
        (M₁.voidImpedanceMatrix 1 0).det.re < 0 ∧
        (∀ v ∈ Set.Ico 0 (M₁.limitingSpeed 1), (M₁.voidImpedanceMatrix 1 v).det.re < 0) ∧
        ¬ ∃ v ∈ Set.Ico 0 (M₁.limitingSpeed 1), (M₁.voidImpedanceMatrix 1 v).det = 0) ∧
      (∃ M₂ : MicroVoidsMedium, M₂.IsWaveAdmissible ∧ M₂.youngModulus < 0 ∧ M₂.poissonRatio < -1 ∧
        (M₂.voidImpedanceMatrix 1 0).det.re < 0 ∧
        (∀ v ∈ Set.Ico 0 (M₂.limitingSpeed 1), (M₂.voidImpedanceMatrix 1 v).det.re < 0) ∧
        ¬ ∃ v ∈ Set.Ico 0 (M₂.limitingSpeed 1), (M₂.voidImpedanceMatrix 1 v).det = 0) ∧
      (∃ R : RelaxedMicromorphicMedium,
        0 < R.μmicro ∧ 0 < 2 * R.μmicro + 3 * R.lamMicro ∧ 0 < R.a₁ ∧ 0 < R.a₂ ∧ 0 < R.a₃ ∧
        R.toMicroVoids.IsWaveAdmissible ∧ R.toMicroVoids.youngModulus < 0 ∧
        R.toMicroVoids.poissonRatio < -1 ∧
        (R.toMicroVoids.voidImpedanceMatrix 1 0).det.re < 0 ∧
        (∀ v ∈ Set.Ico 0 (R.toMicroVoids.limitingSpeed 1),
          (R.toMicroVoids.voidImpedanceMatrix 1 v).det.re < 0) ∧
        ¬ ∃ v ∈ Set.Ico 0 (R.toMicroVoids.limitingSpeed 1),
          (R.toMicroVoids.voidImpedanceMatrix 1 v).det = 0) := by
  obtain ⟨M₁, hAdm₁, hE₁, hν₁, h0₁, _⟩ :=
    staticImpedance_neg_det_positiveYoung_poissonGtOne_counterexample
  obtain ⟨M₂, hAdm₂, hE₂, hν₂, h0₂, _⟩ :=
    staticImpedance_neg_det_negativeYoung_poissonLtNegOne_counterexample
  obtain ⟨R, hμm, hKm, ha₁, ha₂, ha₃, hAdmR, hER, hνR, h0R, _⟩ :=
    relaxedMicromorphic_staticImpedance_neg_det_counterexample
  obtain ⟨hall₁, hno₁⟩ := det_re_neg_and_no_subsonic_root_of_static_neg hAdm₁ h0₁
  obtain ⟨hall₂, hno₂⟩ := det_re_neg_and_no_subsonic_root_of_static_neg hAdm₂ h0₂
  obtain ⟨hallR, hnoR⟩ := det_re_neg_and_no_subsonic_root_of_static_neg hAdmR h0R
  exact ⟨⟨M₁, hAdm₁, hE₁, hν₁, h0₁, hall₁, hno₁⟩,
    ⟨M₂, hAdm₂, hE₂, hν₂, h0₂, hall₂, hno₂⟩,
    ⟨R, hμm, hKm, ha₁, ha₂, ha₃, hAdmR, hER, hνR, h0R, hallR, hnoR⟩⟩

private lemma counterexample2_riccati_aux {a b d s₃ v : ℝ}
    (h00 : a ^ 2 / 4 + b ^ 2 / 8 = 8 - v ^ 2)
    (h01 : a * (b - 4) / 4 + b * d / 8 = 0)
    (h11 : (b - 4) ^ 2 / 4 + d ^ 2 / 8 = 4 - v ^ 2)
    (hs₃ : s₃ ^ 2 = 2 - v ^ 2) :
    let M₀ : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of
      ![![(a : ℂ), -Complex.I * (b : ℂ), 0], ![Complex.I * (b : ℂ), (d : ℂ), 0],
        ![0, 0, (s₃ : ℂ)]]
    (M₀ - Complex.I • Matrix.of ![![0, 0, 0], ![(4 : ℂ), 0, 0], ![0, 0, 0]]) *
        Matrix.diagonal ![(1 / 4 : ℂ), 1 / 8, 1] *
        (M₀ + Complex.I • Matrix.of ![![0, (4 : ℂ), 0], ![0, 0, 0], ![0, 0, 0]]) -
      Matrix.diagonal ![((8 - v ^ 2 : ℝ) : ℂ), ((4 - v ^ 2 : ℝ) : ℂ),
        ((2 - v ^ 2 : ℝ) : ℂ)] = 0 := by
  intro M₀
  have h00ℂ : (a : ℂ) ^ 2 / 4 + (b : ℂ) ^ 2 / 8 = 8 - (v : ℂ) ^ 2 := by exact_mod_cast h00
  have h01ℂ : (a : ℂ) * ((b : ℂ) - 4) / 4 + (b : ℂ) * (d : ℂ) / 8 = 0 := by exact_mod_cast h01
  have h11ℂ : ((b : ℂ) - 4) ^ 2 / 4 + (d : ℂ) ^ 2 / 8 = 4 - (v : ℂ) ^ 2 := by exact_mod_cast h11
  have hs₃ℂ : (s₃ : ℂ) ^ 2 = 2 - (v : ℂ) ^ 2 := by exact_mod_cast hs₃
  ext i j
  simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_three, Matrix.zero_apply]
  fin_cases i <;> fin_cases j <;> simp [M₀] <;> ring_nf <;> try simp only [Complex.I_sq]
  · linear_combination h00ℂ
  · linear_combination -Complex.I * h01ℂ
  · linear_combination Complex.I * h01ℂ
  · linear_combination h11ℂ
  · linear_combination hs₃ℂ

private lemma counterexample2_charpoly_aux {a b d s₁ s₂ s₃ : ℝ}
    (htr : a / 4 + d / 8 = s₁ + s₂) (hdet2 : (a * d - b * (b - 4)) / 32 = s₁ * s₂) (μ : ℂ) :
    (μ • (1 : Matrix (Fin 3) (Fin 3) ℂ) - Matrix.of
      ![![(a / 4 : ℂ), Complex.I * (((4 - b) / 4 : ℝ) : ℂ), 0],
        ![Complex.I * ((b / 8 : ℝ) : ℂ), (d / 8 : ℂ), 0], ![0, 0, (s₃ : ℂ)]]).det =
      (μ - (s₁ : ℂ)) * (μ - (s₂ : ℂ)) * (μ - (s₃ : ℂ)) := by
  rw [Matrix.det_fin_three]
  have htrℂ : (a : ℂ) / 4 + (d : ℂ) / 8 = (s₁ : ℂ) + (s₂ : ℂ) := by exact_mod_cast htr
  have hdet2ℂ : ((a : ℂ) * (d : ℂ) - (b : ℂ) * ((b : ℂ) - 4)) / 32 = (s₁ : ℂ) * (s₂ : ℂ) := by
    exact_mod_cast hdet2
  conv_lhs => simp
  ring_nf
  simp only [Complex.I_sq]
  linear_combination -((μ - (s₃ : ℂ)) * μ) * htrℂ + (μ - (s₃ : ℂ)) * hdet2ℂ

private lemma counterexample2_num_pos {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂)
    (h1 : 1 / 2 < s₁ ^ 2) (h2 : s₂ ^ 2 ≤ 1) (h12 : s₁ ^ 2 ≤ s₂ ^ 2) :
    0 < s₁ * (s₁ + s₂) ^ 2 - s₂ := by
  have hs₁_le_s₂ : s₁ ≤ s₂ := by nlinarith
  have hpow : (1 / 2 : ℝ) ^ 3 < (s₁ ^ 2) ^ 3 :=
    pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
  have hgt1 : s₂ ^ 2 < (4 * s₁ ^ 3) ^ 2 := by
    rw [show (4 * s₁ ^ 3) ^ 2 = 16 * (s₁ ^ 2) ^ 3 by ring]; linarith
  have h4s1_gt_s₂ : s₂ < 4 * s₁ ^ 3 := lt_of_pow_lt_pow_left₀ 2 (by positivity) hgt1
  have h2s : 2 * s₁ ≤ s₁ + s₂ := by linarith
  have hsq : (2 * s₁) ^ 2 ≤ (s₁ + s₂) ^ 2 := pow_le_pow_left₀ (by positivity) h2s 2
  have h4s1_le : 4 * s₁ ^ 3 ≤ s₁ * (s₁ + s₂) ^ 2 := by
    rw [show (4 * s₁ ^ 3 : ℝ) = s₁ * (2 * s₁) ^ 2 by ring]
    exact mul_le_mul_of_nonneg_left hsq hs₁.le
  linarith

/-- **Second Counterexample to Unguarded Theorem 7.1**: even under
`HasPositiveEnergy`, if `β = 0` and `v_m(k) < v_t`, a subsonic secular root need not exist.
Specifically, for `ρ₀ = ϰ = α = ξ = 1, μ_e = 4, λ_e = 0, β = 0` at `k = 1`, we have
`M.HasPositiveEnergy`, `v_m(1) = √2 < 2 = v_t = v_s`, `v̂(1) = √2`, and `ℳ_v ≻ 0` with
`0 < (ℳ_v).det.re` for every `v ∈ [0, √2)`, so `det ℳ_v ≠ 0` throughout `[0, v̂(1))`. -/
theorem theorem71_hasPositiveEnergy_zero_beta_no_root_counterexample :
    ∃ M : MicroVoidsMedium,
      M.HasPositiveEnergy ∧ M.IsWaveAdmissible ∧ M.β = 0 ∧
      M.coupledVoidSpeed 1 = √2 ∧ M.shearSpeed = 2 ∧
      M.coupledVoidSpeed 1 < M.shearSpeed ∧ M.limitingSpeed 1 = √2 ∧
      (∀ v ∈ Set.Ico 0 (M.limitingSpeed 1),
        let s₁ : ℝ := √(1 - v ^ 2 / 4)
        let s₂ : ℝ := √(1 - v ^ 2 / 8)
        let s₃ : ℝ := √(2 - v ^ 2)
        let q : ℝ := 32 * (1 + s₁ * s₂) / (12 - v ^ 2)
        M.voidImpedanceMatrix 1 v = Matrix.of
          ![![(q * s₂ : ℂ), -Complex.I * ((8 - q : ℝ) : ℂ), 0],
            ![Complex.I * ((8 - q : ℝ) : ℂ), (q * s₁ : ℂ), 0],
            ![0, 0, (s₃ : ℂ)]] ∧
        (M.voidImpedanceMatrix 1 v).PosDef ∧
        0 < (M.voidImpedanceMatrix 1 v).det.re) ∧
      ¬ ∃ v ∈ Set.Ico 0 (M.limitingSpeed 1), (M.voidImpedanceMatrix 1 v).det = 0 := by
  let M : MicroVoidsMedium :=
    { ρ₀ := 1, ϰ := 1, μe := 4, lamE := 0, α := 1, ξ := 1, β := 0,
      hρ₀ := by norm_num, hϰ := by norm_num }
  have hpe : M.HasPositiveEnergy := by norm_num [M, MicroVoidsMedium.hasPositiveEnergy_iff]
  have hAdm : M.IsWaveAdmissible := hpe.isWaveAdmissible
  have hsqrt36 : √(36 : ℝ) = 6 := by
    rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]; norm_num
  have hsqrt4 : √(4 : ℝ) = 2 := by
    rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]; norm_num
  have hvm : M.coupledVoidSpeed 1 = √2 := by
    rw [MicroVoidsMedium.coupledVoidSpeed_def, MicroVoidsMedium.coupledVoidSpeedSq_def]
    simp only [M]; norm_num [hsqrt36]
  have hvt : M.shearSpeed = 2 := by
    rw [MicroVoidsMedium.shearSpeed_def, MicroVoidsMedium.shearSpeedSq_def]
    simp only [M]; norm_num [hsqrt4]
  have hvm_lt_vt : M.coupledVoidSpeed 1 < M.shearSpeed := by
    rw [hvm, hvt]; exact Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  have hlim : M.limitingSpeed 1 = √2 := by
    rw [MicroVoidsMedium.limitingSpeed_def, min_eq_right hvm_lt_vt.le, hvm]
  have hformula : ∀ v ∈ Set.Ico 0 (M.limitingSpeed 1),
      let s₁ : ℝ := √(1 - v ^ 2 / 4)
      let s₂ : ℝ := √(1 - v ^ 2 / 8)
      let s₃ : ℝ := √(2 - v ^ 2)
      let q : ℝ := 32 * (1 + s₁ * s₂) / (12 - v ^ 2)
      M.voidImpedanceMatrix 1 v = Matrix.of
        ![![(q * s₂ : ℂ), -Complex.I * ((8 - q : ℝ) : ℂ), 0],
          ![Complex.I * ((8 - q : ℝ) : ℂ), (q * s₁ : ℂ), 0],
          ![0, 0, (s₃ : ℂ)]] ∧
      (M.voidImpedanceMatrix 1 v).PosDef ∧
      0 < (M.voidImpedanceMatrix 1 v).det.re := by
    intro v hv
    dsimp only
    rw [hlim] at hv
    have hv2_nn : 0 ≤ v ^ 2 := sq_nonneg v
    have hv2_lt : v ^ 2 < 2 := by
      have hsq : v ^ 2 < (√2) ^ 2 := pow_lt_pow_left₀ hv.2 hv.1 (by norm_num)
      rwa [Real.sq_sqrt (by norm_num)] at hsq
    set s₁ : ℝ := √(1 - v ^ 2 / 4)
    set s₂ : ℝ := √(1 - v ^ 2 / 8)
    set s₃ : ℝ := √(2 - v ^ 2)
    set q : ℝ := 32 * (1 + s₁ * s₂) / (12 - v ^ 2)
    have hs₁_sq : s₁ ^ 2 = 1 - v ^ 2 / 4 := Real.sq_sqrt (by linarith)
    have hs₂_sq : s₂ ^ 2 = 1 - v ^ 2 / 8 := Real.sq_sqrt (by linarith)
    have hs₃_sq : s₃ ^ 2 = 2 - v ^ 2 := Real.sq_sqrt (by linarith)
    have hs₁_pos : 0 < s₁ := Real.sqrt_pos.mpr (by linarith)
    have hs₂_pos : 0 < s₂ := Real.sqrt_pos.mpr (by linarith)
    have hs₃_pos : 0 < s₃ := Real.sqrt_pos.mpr (by linarith)
    have hden_pos : 0 < 12 - v ^ 2 := by linarith
    have hs12_pos : 0 < s₁ + 2 * s₂ := by linarith
    have hq_id : q * (s₁ + 2 * s₂) = 8 * (s₁ + s₂) := by
      dsimp only [q]
      rw [div_mul_eq_mul_div, div_eq_iff hden_pos.ne']
      linear_combination (32 * s₂) * hs₁_sq + (64 * s₁) * hs₂_sq
    have hsq_id : (s₁ + 2 * s₂) ^ 2 = 2 * (s₁ + s₂) ^ 2 + 1 := by
      linear_combination -hs₁_sq + 2 * hs₂_sq
    set a : ℝ := q * s₂
    set b : ℝ := 8 - q
    set d : ℝ := q * s₁
    have ha_id : a * (s₁ + 2 * s₂) = 8 * s₂ * (s₁ + s₂) := by
      calc a * (s₁ + 2 * s₂) = (q * (s₁ + 2 * s₂)) * s₂ := by dsimp only [a]; ring
        _ = 8 * s₂ * (s₁ + s₂) := by rw [hq_id]; ring
    have hd_id : d * (s₁ + 2 * s₂) = 8 * s₁ * (s₁ + s₂) := by
      calc d * (s₁ + 2 * s₂) = (q * (s₁ + 2 * s₂)) * s₁ := by dsimp only [d]; ring
        _ = 8 * s₁ * (s₁ + s₂) := by rw [hq_id]; ring
    have hb_id : b * (s₁ + 2 * s₂) = 8 * s₂ := by dsimp only [b]; linear_combination -hq_id
    have hb4_id : (b - 4) * (s₁ + 2 * s₂) = -4 * s₁ := by
      dsimp only [b]; linear_combination -hq_id
    let M₀ : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of
      ![![(a : ℂ), -Complex.I * (b : ℂ), 0], ![Complex.I * (b : ℂ), (d : ℂ), 0],
        ![0, 0, (s₃ : ℂ)]]
    have hT := M.subsonic_strohFamilyT_posDef hAdm one_ne_zero hv.1 (by rw [hlim]; exact hv.2)
    have hXinv : ((M.voidT 1)⁻¹).map Complex.ofReal =
        Matrix.diagonal ![(1 / 4 : ℂ), 1 / 8, 1] := by
      have hT1 : M.voidT 1 = Matrix.diagonal ![4, 8, 1] := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [M, MicroVoidsMedium.voidT_apply]; norm_num
      have hinv1 : (M.voidT 1)⁻¹ = Matrix.diagonal ![1 / 4, 1 / 8, 1] := by
        refine Matrix.inv_eq_right_inv ?_
        rw [hT1, Matrix.diagonal_mul_diagonal]
        ext i j; fin_cases i <;> fin_cases j <;> norm_num
      rw [hinv1]; ext i j; fin_cases i <;> fin_cases j <;> simp
    have hZ : (M.voidR 1).map Complex.ofReal =
        Matrix.of ![![0, 0, 0], ![(4 : ℂ), 0, 0], ![0, 0, 0]] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [M, MicroVoidsMedium.voidR_apply]
    have hZT : ((M.voidR 1)ᵀ).map Complex.ofReal =
        Matrix.of ![![0, (4 : ℂ), 0], ![0, 0, 0], ![0, 0, 0]] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [M, MicroVoidsMedium.voidR_apply]
    have hY : (M.voidQ 1 - (1 ^ 2 * v ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ)).map Complex.ofReal =
        Matrix.diagonal ![((8 - v ^ 2 : ℝ) : ℂ), ((4 - v ^ 2 : ℝ) : ℂ),
          ((2 - v ^ 2 : ℝ) : ℂ)] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [M, MicroVoidsMedium.voidQ_apply] <;> ring
    have heq00 : a ^ 2 / 4 + b ^ 2 / 8 = 8 - v ^ 2 := by
      have hmul : (a ^ 2 / 4 + b ^ 2 / 8) * (s₁ + 2 * s₂) ^ 2 =
          (8 - v ^ 2) * (s₁ + 2 * s₂) ^ 2 := by
        have h8 : 8 - v ^ 2 = 8 * s₂ ^ 2 := by linear_combination -8 * hs₂_sq
        rw [h8]
        calc (a ^ 2 / 4 + b ^ 2 / 8) * (s₁ + 2 * s₂) ^ 2
            = (a * (s₁ + 2 * s₂)) ^ 2 / 4 + (b * (s₁ + 2 * s₂)) ^ 2 / 8 := by ring
          _ = (8 * s₂ * (s₁ + s₂)) ^ 2 / 4 + (8 * s₂) ^ 2 / 8 := by rw [ha_id, hb_id]
          _ = 8 * s₂ ^ 2 * (2 * (s₁ + s₂) ^ 2 + 1) := by ring
          _ = 8 * s₂ ^ 2 * (s₁ + 2 * s₂) ^ 2 := by rw [hsq_id]
      exact mul_right_cancel₀ (pow_ne_zero 2 hs12_pos.ne') hmul
    have heq01 : a * (b - 4) / 4 + b * d / 8 = 0 := by
      have hmul : (a * (b - 4) / 4 + b * d / 8) * (s₁ + 2 * s₂) ^ 2 = 0 := by
        calc (a * (b - 4) / 4 + b * d / 8) * (s₁ + 2 * s₂) ^ 2
            = (a * (s₁ + 2 * s₂)) * ((b - 4) * (s₁ + 2 * s₂)) / 4 +
                (b * (s₁ + 2 * s₂)) * (d * (s₁ + 2 * s₂)) / 8 := by ring
          _ = (8 * s₂ * (s₁ + s₂)) * (-4 * s₁) / 4 +
                (8 * s₂) * (8 * s₁ * (s₁ + s₂)) / 8 := by rw [ha_id, hb4_id, hb_id, hd_id]
          _ = 0 := by ring
      exact (mul_eq_zero.mp hmul).resolve_right (pow_ne_zero 2 hs12_pos.ne')
    have heq11 : (b - 4) ^ 2 / 4 + d ^ 2 / 8 = 4 - v ^ 2 := by
      have hmul : ((b - 4) ^ 2 / 4 + d ^ 2 / 8) * (s₁ + 2 * s₂) ^ 2 =
          (4 - v ^ 2) * (s₁ + 2 * s₂) ^ 2 := by
        have h4 : 4 - v ^ 2 = 4 * s₁ ^ 2 := by linear_combination -4 * hs₁_sq
        rw [h4]
        calc ((b - 4) ^ 2 / 4 + d ^ 2 / 8) * (s₁ + 2 * s₂) ^ 2
            = ((b - 4) * (s₁ + 2 * s₂)) ^ 2 / 4 + (d * (s₁ + 2 * s₂)) ^ 2 / 8 := by ring
          _ = (-4 * s₁) ^ 2 / 4 + (8 * s₁ * (s₁ + s₂)) ^ 2 / 8 := by rw [hb4_id, hd_id]
          _ = 4 * s₁ ^ 2 * (2 * (s₁ + s₂) ^ 2 + 1) := by ring
          _ = 4 * s₁ ^ 2 * (s₁ + 2 * s₂) ^ 2 := by rw [hsq_id]
      exact mul_right_cancel₀ (pow_ne_zero 2 hs12_pos.ne') hmul
    have hRic : (M₀ - Complex.I • (M.voidR 1).map Complex.ofReal) *
          ((M.voidT 1)⁻¹).map Complex.ofReal *
          (M₀ + Complex.I • ((M.voidR 1)ᵀ).map Complex.ofReal) -
        (M.voidQ 1 - (1 ^ 2 * v ^ 2) •
          (1 : Matrix (Fin 3) (Fin 3) ℝ)).map Complex.ofReal = 0 := by
      rw [hXinv, hZ, hZT, hY]
      exact counterexample2_riccati_aux heq00 heq01 heq11 hs₃_sq
    have hSpec : ∀ μ ∈ spectrum ℂ
        (((M.voidT 1)⁻¹).map Complex.ofReal *
          (M₀ + Complex.I • ((M.voidR 1)ᵀ).map Complex.ofReal)), 0 < μ.re := by
      intro μ hμ
      set E₀ := ((M.voidT 1)⁻¹).map Complex.ofReal *
        (M₀ + Complex.I • ((M.voidR 1)ᵀ).map Complex.ofReal)
      have hdet0 : (μ • (1 : Matrix (Fin 3) (Fin 3) ℂ) - E₀).det = 0 := by
        have hnotu := spectrum.mem_iff.mp hμ
        rwa [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
          Algebra.algebraMap_eq_smul_one] at hnotu
      have htr : a / 4 + d / 8 = s₁ + s₂ := by
        have hmul : (a / 4 + d / 8) * (s₁ + 2 * s₂) = (s₁ + s₂) * (s₁ + 2 * s₂) := by
          calc (a / 4 + d / 8) * (s₁ + 2 * s₂)
              = (a * (s₁ + 2 * s₂)) / 4 + (d * (s₁ + 2 * s₂)) / 8 := by ring
            _ = (8 * s₂ * (s₁ + s₂)) / 4 + (8 * s₁ * (s₁ + s₂)) / 8 := by rw [ha_id, hd_id]
            _ = (s₁ + s₂) * (s₁ + 2 * s₂) := by ring
        exact mul_right_cancel₀ hs12_pos.ne' hmul
      have hdet2 : (a * d - b * (b - 4)) / 32 = s₁ * s₂ := by
        have hmul : ((a * d - b * (b - 4)) / 32) * (s₁ + 2 * s₂) ^ 2 =
            (s₁ * s₂) * (s₁ + 2 * s₂) ^ 2 := by
          calc ((a * d - b * (b - 4)) / 32) * (s₁ + 2 * s₂) ^ 2
              = ((a * (s₁ + 2 * s₂)) * (d * (s₁ + 2 * s₂)) -
                  (b * (s₁ + 2 * s₂)) * ((b - 4) * (s₁ + 2 * s₂))) / 32 := by ring
            _ = ((8 * s₂ * (s₁ + s₂)) * (8 * s₁ * (s₁ + s₂)) - (8 * s₂) * (-4 * s₁)) / 32 := by
                rw [ha_id, hd_id, hb_id, hb4_id]
            _ = (s₁ * s₂) * (2 * (s₁ + s₂) ^ 2 + 1) := by ring
            _ = (s₁ * s₂) * (s₁ + 2 * s₂) ^ 2 := by rw [hsq_id]
        exact mul_right_cancel₀ (pow_ne_zero 2 hs12_pos.ne') hmul
      have hE₀_eq : E₀ = Matrix.of
          ![![(a / 4 : ℂ), Complex.I * (((4 - b) / 4 : ℝ) : ℂ), 0],
            ![Complex.I * ((b / 8 : ℝ) : ℂ), (d / 8 : ℂ), 0],
            ![0, 0, (s₃ : ℂ)]] := by
        dsimp only [E₀]; rw [hXinv, hZT]
        ext i j
        simp only [Matrix.mul_apply, Fin.sum_univ_three]
        fin_cases i <;> fin_cases j <;> simp [M₀] <;> ring
      rw [hE₀_eq, counterexample2_charpoly_aux htr hdet2 μ, mul_eq_zero, mul_eq_zero,
        sub_eq_zero, sub_eq_zero, sub_eq_zero] at hdet0
      rcases hdet0 with (rfl | rfl) | rfl <;> simpa
    have hM_eq : M.voidImpedanceMatrix 1 v = M₀ := by
      rw [MicroVoidsMedium.voidImpedanceMatrix_def]
      exact (Matrix.surfaceImpedanceMatrix_unique hT hRic hSpec).symm
    have hdet_pos : 0 < (M.voidImpedanceMatrix 1 v).det.re := by
      have hdetM₀ : M₀.det = (((a * d - b ^ 2) * s₃ : ℝ) : ℂ) := by
        rw [Matrix.det_fin_three]; simp [M₀]; ring_nf; rw [Complex.I_sq]; ring
      have hnum_pos : 0 < s₁ * (s₁ + s₂) ^ 2 - s₂ :=
        counterexample2_num_pos hs₁_pos hs₂_pos (by rw [hs₁_sq]; linarith)
          (by rw [hs₂_sq]; linarith) (by rw [hs₁_sq, hs₂_sq]; linarith)
      have had_b2_pos : 0 < a * d - b ^ 2 := by
        have hmul : (a * d - b ^ 2) * (s₁ + 2 * s₂) ^ 2 =
            64 * s₂ * (s₁ * (s₁ + s₂) ^ 2 - s₂) := by
          calc (a * d - b ^ 2) * (s₁ + 2 * s₂) ^ 2
              = (a * (s₁ + 2 * s₂)) * (d * (s₁ + 2 * s₂)) - (b * (s₁ + 2 * s₂)) ^ 2 := by ring
            _ = (8 * s₂ * (s₁ + s₂)) * (8 * s₁ * (s₁ + s₂)) - (8 * s₂) ^ 2 := by
                rw [ha_id, hd_id, hb_id]
            _ = 64 * s₂ * (s₁ * (s₁ + s₂) ^ 2 - s₂) := by ring
        have hpos_rhs : 0 < 64 * s₂ * (s₁ * (s₁ + s₂) ^ 2 - s₂) := by positivity
        rw [← hmul] at hpos_rhs
        exact pos_of_mul_pos_left hpos_rhs (pow_nonneg hs12_pos.le 2)
      rw [hM_eq, hdetM₀, Complex.ofReal_re]
      exact mul_pos had_b2_pos hs₃_pos
    have hpd : (M.voidImpedanceMatrix 1 v).PosDef :=
      (M.voidImpedanceMatrix_posDef_iff hAdm one_ne_zero (by rwa [hlim])).mpr hdet_pos
    have hM_eq' : M.voidImpedanceMatrix 1 v = Matrix.of
        ![![(q * s₂ : ℂ), -Complex.I * ((8 - q : ℝ) : ℂ), 0],
          ![Complex.I * ((8 - q : ℝ) : ℂ), (q * s₁ : ℂ), 0],
          ![0, 0, (s₃ : ℂ)]] := by
      rw [hM_eq]; dsimp only [M₀, a, b, d]; push_cast; rfl
    exact ⟨hM_eq', hpd, hdet_pos⟩
  refine ⟨M, hpe, hAdm, rfl, hvm, hvt, hvm_lt_vt, hlim, hformula, ?_⟩
  rintro ⟨v, hv, hdet⟩
  have hpos := (hformula v hv).2.2
  rw [hdet, Complex.zero_re] at hpos
  exact lt_irrefl 0 hpos

end Papers.arxiv_2309_16147
end
