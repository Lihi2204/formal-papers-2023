module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seung-Hyeok Kye, "Exposedness of elementary
   positive maps between matrix algebras", arXiv:2301.05788 (v1),
   https://arxiv.org/abs/2301.05788. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_05788.Defs

import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Block-Positivity, Separability, and Positive-Superpositive Pairing

This module proves the Jamiołkowski block-positivity characterization of positive linear maps,
Hermiticity preservation of positive maps, the rank-one decomposition of superpositive maps,
and the first direction of cone duality between `ℙ₁[M_m, M_n]` and `𝕊ℙ₁[M_m, M_n]`
(Section 2 of Kye, `arXiv:2301.05788v1`).
-/

namespace Papers.arxiv_2301_05788

open scoped Matrix ComplexOrder

noncomputable section

public section

/-- Every complex square matrix is a `ℂ`-linear combination of four positive semidefinite
matrices. -/
lemma eq_linear_comb_posSemidef {m : ℕ} (a : Matrix (Fin m) (Fin m) ℂ) :
    ∃ a₁ a₂ a₃ a₄ : Matrix (Fin m) (Fin m) ℂ,
      a₁.PosSemidef ∧ a₂.PosSemidef ∧ a₃.PosSemidef ∧ a₄.PosSemidef ∧
      a = (a₁ - a₂) + Complex.I • (a₃ - a₄) := by
  have decomp_herm : ∀ h : Matrix (Fin m) (Fin m) ℂ, h.IsHermitian →
      ∃ p q : Matrix (Fin m) (Fin m) ℂ, p.PosSemidef ∧ q.PosSemidef ∧ h = p - q := by
    intro h hh
    let c : ℝ := 1 + ∑ i : Fin m, ∑ j : Fin m, ‖h i j‖
    have hc : 0 ≤ c := by positivity
    refine ⟨h + (c : ℂ) • 1, (c : ℂ) • 1, ?_, ?_, by abel⟩
    · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      have hc1 : ((c : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ)).IsHermitian := by
        change ((c : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ))ᴴ = _
        simp [Matrix.conjTranspose_smul]
      refine ⟨hh.add hc1, fun x ↦ ?_⟩
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
        dotProduct_smul, smul_eq_mul]
      have hreal : (star x ⬝ᵥ (h *ᵥ x)).im = 0 := by
        have hconj : star (star x ⬝ᵥ (h *ᵥ x)) = star x ⬝ᵥ (h *ᵥ x) := by
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, star_sum, star_mul', Pi.star_apply,
            star_star]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
          have hij : star (h i j) = h j i := by
            simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hh j) i
          rw [hij]; ring
        rw [Complex.star_def, Complex.conj_eq_iff_im] at hconj
        exact hconj
      have hnorm : star x ⬝ᵥ x = ((∑ i, ‖x i‖ ^ 2 : ℝ) : ℂ) := by
        simp [dotProduct, Complex.conj_mul']
      have hbound : ‖star x ⬝ᵥ (h *ᵥ x)‖ ≤ c * ∑ i : Fin m, ‖x i‖ ^ 2 := by
        calc ‖star x ⬝ᵥ (h *ᵥ x)‖
            = ‖∑ i, ∑ j, star (x i) * (h i j * x j)‖ := by
              simp [dotProduct, Matrix.mulVec, Finset.mul_sum]
          _ ≤ ∑ i, ∑ j, ‖star (x i) * (h i j * x j)‖ :=
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _)
          _ = ∑ i, ∑ j, ‖h i j‖ * (‖x i‖ * ‖x j‖) := by
              refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
              simp; ring
          _ ≤ ∑ i, ∑ j, ‖h i j‖ * (∑ k, ‖x k‖ ^ 2) := by
              refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
              gcongr
              have hsq : 2 * (‖x i‖ * ‖x j‖) ≤ ‖x i‖ ^ 2 + ‖x j‖ ^ 2 := by
                nlinarith [sq_nonneg (‖x i‖ - ‖x j‖)]
              have hi : ‖x i‖ ^ 2 ≤ ∑ k, ‖x k‖ ^ 2 :=
                Finset.single_le_sum (f := fun k ↦ ‖x k‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
                  (Finset.mem_univ i)
              have hj : ‖x j‖ ^ 2 ≤ ∑ k, ‖x k‖ ^ 2 :=
                Finset.single_le_sum (f := fun k ↦ ‖x k‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
                  (Finset.mem_univ j)
              linarith
          _ = (∑ i, ∑ j, ‖h i j‖) * (∑ k, ‖x k‖ ^ 2) := by
              simp [Finset.sum_mul]
          _ ≤ c * (∑ k, ‖x k‖ ^ 2) := by
              gcongr
              dsimp [c]; linarith
      rw [Complex.le_def]
      refine ⟨?_, ?_⟩
      · simp only [Complex.zero_re, Complex.add_re, hnorm, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, mul_zero, sub_zero]
        have hre : -(star x ⬝ᵥ (h *ᵥ x)).re ≤ ‖star x ⬝ᵥ (h *ᵥ x)‖ :=
          (neg_le_abs _).trans (Complex.abs_re_le_norm _)
        linarith
      · rw [Complex.zero_im, Complex.add_im, hreal, zero_add, hnorm,
          ← Complex.ofReal_mul, Complex.ofReal_im]
    · exact Matrix.PosSemidef.one.smul (by exact_mod_cast hc : (0 : ℂ) ≤ (c : ℂ))
  let h₁ : Matrix (Fin m) (Fin m) ℂ := ((2 : ℂ)⁻¹) • (a + aᴴ)
  let h₂ : Matrix (Fin m) (Fin m) ℂ := ((2 * Complex.I : ℂ)⁻¹) • (a - aᴴ)
  have hh₁ : h₁.IsHermitian := by
    change h₁ᴴ = h₁
    simp [h₁, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, add_comm]
  have hh₂ : h₂.IsHermitian := by
    change h₂ᴴ = h₂
    simp only [h₂, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_conjTranspose, star_inv₀, star_mul', star_ofNat, Complex.star_def,
      Complex.conj_I]
    ext i j
    simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    field_simp
    ring
  obtain ⟨a₁, a₂, ha₁, ha₂, heq₁⟩ := decomp_herm h₁ hh₁
  obtain ⟨a₃, a₄, ha₃, ha₄, heq₂⟩ := decomp_herm h₂ hh₂
  refine ⟨a₁, a₂, a₃, a₄, ha₁, ha₂, ha₃, ha₄, ?_⟩
  rw [← heq₁, ← heq₂]
  ext i j
  simp only [h₁, h₂, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  field_simp
  ring

lemma IsPositiveMap.isHermitianPreserving {m n : ℕ} {φ : MatMap m n}
    (hφ : IsPositiveMap φ) : IsHermitianPreserving φ := by
  rw [isHermitianPreserving_def]
  intro a
  obtain ⟨a₁, a₂, a₃, a₄, ha₁, ha₂, ha₃, ha₄, rfl⟩ := eq_linear_comb_posSemidef a
  have h1 : (φ a₁)ᴴ = φ a₁ := (hφ.apply ha₁).isHermitian
  have h2 : (φ a₂)ᴴ = φ a₂ := (hφ.apply ha₂).isHermitian
  have h3 : (φ a₃)ᴴ = φ a₃ := (hφ.apply ha₃).isHermitian
  have h4 : (φ a₄)ᴴ = φ a₄ := (hφ.apply ha₄).isHermitian
  have s1 : a₁ᴴ = a₁ := ha₁.isHermitian
  have s2 : a₂ᴴ = a₂ := ha₂.isHermitian
  have s3 : a₃ᴴ = a₃ := ha₃.isHermitian
  have s4 : a₄ᴴ = a₄ := ha₄.isHermitian
  simp [Matrix.conjTranspose_add, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
    s1, s2, s3, s4, h1, h2, h3, h4]

lemma IsPositiveMap.choiMatrix_isHermitian {m n : ℕ} {φ : MatMap m n}
    (hφ : IsPositiveMap φ) : (Matrix.choiMatrix φ).IsHermitian :=
  (isHermitianPreserving_iff_choiMatrix_isHermitian φ).mp hφ.isHermitianPreserving

/-- A positive semidefinite complex matrix is a nonnegative sum of rank-one outer products
`|v_k⟩⟨v_k|` (from the spectral theorem). -/
lemma posSemidef_eq_sum_vecProj {m : ℕ} {a : Matrix (Fin m) (Fin m) ℂ} (ha : a.PosSemidef) :
    ∃ (v : Fin m → Fin m → ℂ), a = ∑ k : Fin m, vecProj (v k) := by
  refine ⟨fun k i ↦ (Real.sqrt (ha.isHermitian.eigenvalues k) : ℂ) *
    ha.isHermitian.eigenvectorBasis k i, ?_⟩
  have hspec := ha.isHermitian.spectral_theorem
  ext i j
  have hij := congr_fun (congr_fun hspec i) j
  rw [hij]
  simp only [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Matrix.mul_apply,
    Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    Matrix.conjTranspose_apply, Matrix.sum_apply, vecProj_apply, Function.comp_apply,
    RCLike.ofReal_eq_complex_ofReal]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hu : (ha.isHermitian.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ) i k =
      ha.isHermitian.eigenvectorBasis k i :=
    Matrix.IsHermitian.eigenvectorUnitary_apply ha.isHermitian i k
  have hu' : (ha.isHermitian.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ) j k =
      ha.isHermitian.eigenvectorBasis k j :=
    Matrix.IsHermitian.eigenvectorUnitary_apply ha.isHermitian j k
  rw [hu, hu']
  have hsq : ((Real.sqrt (ha.isHermitian.eigenvalues k) : ℂ) *
      (Real.sqrt (ha.isHermitian.eigenvalues k) : ℂ)) =
      ((ha.isHermitian.eigenvalues k : ℝ) : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (ha.eigenvalues_nonneg k)
  simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
  calc ha.isHermitian.eigenvectorBasis k i * (ha.isHermitian.eigenvalues k : ℂ) *
        starRingEnd ℂ (ha.isHermitian.eigenvectorBasis k j)
      = ha.isHermitian.eigenvectorBasis k i *
          ((Real.sqrt (ha.isHermitian.eigenvalues k) : ℂ) *
            (Real.sqrt (ha.isHermitian.eigenvalues k) : ℂ)) *
          starRingEnd ℂ (ha.isHermitian.eigenvectorBasis k j) := by rw [hsq]
    _ = (Real.sqrt (ha.isHermitian.eigenvalues k) : ℂ) * ha.isHermitian.eigenvectorBasis k i *
          ((Real.sqrt (ha.isHermitian.eigenvalues k) : ℂ) *
            starRingEnd ℂ (ha.isHermitian.eigenvectorBasis k j)) := by ring

/-- Over `ℂ`, a matrix whose quadratic form `⟨v | M | v⟩` is real and nonnegative for all `v`
is positive semidefinite. -/
lemma posSemidef_of_forall_dotProduct_mulVec_nonneg {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    (hquad : ∀ η : Fin n → ℂ, 0 ≤ star η ⬝ᵥ (M *ᵥ η)) :
    M.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, hquad⟩
  ext i j
  have hreal : ∀ v : Fin n → ℂ, star (star v ⬝ᵥ (M *ᵥ v)) = star v ⬝ᵥ (M *ᵥ v) := by
    intro v
    have hv := hquad v
    rw [Complex.le_def] at hv
    rw [Complex.star_def, Complex.conj_eq_iff_im]
    exact hv.2.symm
  have hdiag : ∀ k : Fin n, star (M k k) = M k k := by
    intro k
    have hk := hreal (Pi.single k 1)
    simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using hk
  have expand : ∀ u v : Fin n → ℂ,
      star (u + v) ⬝ᵥ (M *ᵥ (u + v)) =
        star u ⬝ᵥ (M *ᵥ u) + star u ⬝ᵥ (M *ᵥ v) +
          star v ⬝ᵥ (M *ᵥ u) + star v ⬝ᵥ (M *ᵥ v) := by
    intro u v
    simp [Matrix.mulVec_add, dotProduct_add, add_dotProduct]
    ring
  have hplus := hreal (Pi.single i 1 + Pi.single j 1)
  have hI := hreal (Pi.single i 1 + Complex.I • Pi.single j 1)
  have h1 : star (M i j + M j i) = M i j + M j i := by
    rw [expand] at hplus
    have hsimp : ∀ x y : Fin n,
        star (Pi.single x (1 : ℂ)) ⬝ᵥ (M *ᵥ Pi.single y (1 : ℂ)) = M x y := by
      intro x y
      simp [dotProduct, Matrix.mulVec, Pi.single_apply]
    simp only [hsimp, star_add, hdiag] at hplus
    rw [star_add]
    linear_combination hplus
  have h2 : star (Complex.I * M i j - Complex.I * M j i) =
      Complex.I * M i j - Complex.I * M j i := by
    rw [expand] at hI
    have hsimp1 : star (Pi.single i (1 : ℂ)) ⬝ᵥ (M *ᵥ Pi.single i (1 : ℂ)) = M i i := by
      simp [dotProduct, Matrix.mulVec, Pi.single_apply]
    have hsimp2 : star (Pi.single i (1 : ℂ)) ⬝ᵥ (M *ᵥ (Complex.I • Pi.single j (1 : ℂ))) =
        Complex.I * M i j := by
      simp [dotProduct, Matrix.mulVec, Pi.single_apply, mul_comm]
    have hsimp3 : star (Complex.I • Pi.single j (1 : ℂ)) ⬝ᵥ (M *ᵥ Pi.single i (1 : ℂ)) =
        -Complex.I * M j i := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Pi.smul_apply, smul_eq_mul,
        Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte]
      rw [Finset.sum_eq_single j]
      · simp
      · intro x _ hx; simp [hx]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    have hsimp4 :
        star (Complex.I • Pi.single j (1 : ℂ)) ⬝ᵥ (M *ᵥ (Complex.I • Pi.single j (1 : ℂ))) =
          M j j := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Pi.smul_apply, smul_eq_mul,
        Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte]
      rw [Finset.sum_eq_single j]
      · simp [mul_left_comm]
      · intro x _ hx; simp [hx]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    rw [hsimp1, hsimp2, hsimp3, hsimp4] at hI
    simp only [star_add, hdiag] at hI
    rw [star_sub]
    have hneg : star (-Complex.I * M j i) = -star (Complex.I * M j i) := by
      rw [neg_mul, star_neg]
    rw [hneg] at hI
    linear_combination hI
  simp only [star_add, star_sub, star_mul', Complex.star_def, Complex.conj_I] at h1 h2
  simp only [Matrix.conjTranspose_apply, Complex.star_def]
  have h2' : star (M i j) - star (M j i) = M j i - M i j := by
    apply mul_left_cancel₀ Complex.I_ne_zero
    simp only [Complex.star_def]
    linear_combination -h2
  have h1' : star (M i j) + star (M j i) = M i j + M j i := h1
  simp only [Complex.star_def] at h1' h2'
  linear_combination (h1' - h2') / 2

/-- Characterization of positive maps via block-positivity of their Choi matrices (L214–217). -/
theorem isPositiveMap_iff_choiMatrix_isBlockPositive {m n : ℕ} (φ : MatMap m n) :
    IsPositiveMap φ ↔ IsBlockPositive (Matrix.choiMatrix φ) := by
  constructor
  · intro hφ
    rw [isBlockPositive_def]
    intro ξ η
    rw [dotProduct_mulVec_choiMatrix_kronVec]
    exact (hφ.apply (vecProj_posSemidef (star ξ))).dotProduct_mulVec_nonneg η
  · intro hbp
    rw [isBlockPositive_def] at hbp
    rw [isPositiveMap_def]
    intro a ha
    refine posSemidef_of_forall_dotProduct_mulVec_nonneg fun η ↦ ?_
    obtain ⟨v, rfl⟩ := posSemidef_eq_sum_vecProj ha
    rw [map_sum]
    simp only [Matrix.sum_mulVec, dotProduct_sum]
    refine Finset.sum_nonneg fun k _ ↦ ?_
    have hb := hbp (star (v k)) η
    rwa [dotProduct_mulVec_choiMatrix_kronVec, star_star] at hb

lemma IsBlockPositive.isHermitian {m n : ℕ}
    {ϱ : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ} (hϱ : IsBlockPositive ϱ) :
    ϱ.IsHermitian := by
  have hpos : IsPositiveMap (ofChoiMatrix ϱ) := by
    rw [isPositiveMap_iff_choiMatrix_isBlockPositive, choiMatrix_ofChoiMatrix]
    exact hϱ
  have hH := hpos.choiMatrix_isHermitian
  rwa [choiMatrix_ofChoiMatrix] at hH

lemma isPositiveMap_adjointMap {m n : ℕ} {φ : MatMap m n} (hφ : IsPositiveMap φ) :
    IsPositiveMap (adjointMap φ) := by
  rw [isPositiveMap_iff_choiMatrix_isBlockPositive, isBlockPositive_def] at hφ ⊢
  intro η ξ
  have h := hφ ξ η
  suffices hEq : star (kronVec η ξ) ⬝ᵥ (Matrix.choiMatrix (adjointMap φ) *ᵥ kronVec η ξ) =
      star (kronVec ξ η) ⬝ᵥ (Matrix.choiMatrix φ *ᵥ kronVec ξ η) by
    rwa [hEq]
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, kronVec_apply,
    choiMatrix_adjointMap]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  conv_lhs => arg 2; ext l; rw [Finset.mul_sum]
  conv_rhs => arg 2; ext j; rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  simp only [Pi.star_apply, kronVec_apply, star_mul']
  ring

/-- Rank-at-most-one matrices are precisely outer products `vecMulVec u v`. -/
lemma rank_le_one_iff_exists_vecMulVec {m n : ℕ} (s : Matrix (Fin m) (Fin n) ℂ) :
    s.rank ≤ 1 ↔ ∃ (u : Fin m → ℂ) (v : Fin n → ℂ), s = Matrix.vecMulVec u v := by
  constructor
  · intro hr
    by_cases hs : s = 0
    · refine ⟨0, 0, ?_⟩
      ext i j; simp [hs]
    · have hne : ∃ i j, s i j ≠ 0 := by
        by_contra h
        push Not at h
        exact hs (Matrix.ext h)
      obtain ⟨i₀, j₀, h0⟩ := hne
      let u : Fin m → ℂ := fun i ↦ s i j₀
      let v : Fin n → ℂ := fun j ↦ (s i₀ j₀)⁻¹ * s i₀ j
      refine ⟨u, v, ?_⟩
      ext i j
      simp only [Matrix.vecMulVec_apply, u, v]
      have hfin : Module.finrank ℂ (Submodule.span ℂ (Set.range s.col)) ≤ 1 := by
        rwa [← Matrix.rank_eq_finrank_span_cols]
      have hcol0 : s.col j₀ ≠ 0 := fun hc ↦ h0 (congr_fun hc i₀)
      have hspan : Submodule.span ℂ {s.col j₀} = Submodule.span ℂ (Set.range s.col) := by
        refine Submodule.eq_of_le_of_finrank_le ?_ ?_
        · exact Submodule.span_mono (Set.singleton_subset_iff.mpr ⟨j₀, rfl⟩)
        · rw [finrank_span_singleton hcol0]
          exact hfin
      have hmem : s.col j ∈ Submodule.span ℂ {s.col j₀} := by
        rw [hspan]
        exact Submodule.subset_span ⟨j, rfl⟩
      rw [Submodule.mem_span_singleton] at hmem
      obtain ⟨c, hc⟩ := hmem
      have hi₀ : c * s i₀ j₀ = s i₀ j := by
        simpa [Matrix.col_apply] using congr_fun hc i₀
      have hi : c * s i j₀ = s i j := by
        simpa [Matrix.col_apply] using congr_fun hc i
      have hc_eq : c = (s i₀ j₀)⁻¹ * s i₀ j := by
        rw [← hi₀]
        field_simp [h0]
      rw [← hi, hc_eq]
      ring
  · rintro ⟨u, v, rfl⟩
    rw [Matrix.rank_eq_finrank_span_cols]
    have hsub : Submodule.span ℂ (Set.range (Matrix.vecMulVec u v).col) ≤
        Submodule.span ℂ {u} := by
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_span_singleton]
      refine ⟨v j, ?_⟩
      ext i
      simp [Matrix.col_apply, Matrix.vecMulVec_apply, mul_comm]
    exact (Submodule.finrank_mono hsub).trans (finrank_span_le_card ({u} : Set (Fin m → ℂ)))

lemma adMap_mem_superpositiveMapCone_of_rank_le_one {m n : ℕ}
    {s : Matrix (Fin m) (Fin n) ℂ} (hs : s.rank ≤ 1) :
    adMap s ∈ superpositiveMapCone m n := by
  obtain ⟨u, v, rfl⟩ := (rank_le_one_iff_exists_vecMulVec s).mp hs
  rw [mem_superpositiveMapCone_iff, isSeparableMatrix_def]
  refine ⟨1, fun _ ↦ star u, fun _ ↦ star v, ?_⟩
  simpa using choiMatrix_adMap_vecMulVec (star u) (star v)

lemma zero_mem_superpositiveMapCone (m n : ℕ) :
    (0 : MatMap m n) ∈ superpositiveMapCone m n := by
  rw [mem_superpositiveMapCone_iff, isSeparableMatrix_def]
  exact ⟨0, Fin.elim0, Fin.elim0, by rw [choiMatrix_zero]; simp⟩

lemma zero_mem_positiveMapCone (m n : ℕ) :
    (0 : MatMap m n) ∈ positiveMapCone m n := by
  rw [mem_positiveMapCone_iff, isPositiveMap_def]
  exact fun _ _ ↦ Matrix.PosSemidef.zero

lemma IsSeparableMatrix.isHermitian {m n : ℕ}
    {ϱ : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ} (hϱ : IsSeparableMatrix ϱ) :
    ϱ.IsHermitian := by
  rw [isSeparableMatrix_def] at hϱ
  rcases hϱ with ⟨k, ξ, η, rfl⟩
  change (∑ r : Fin k, vecProj (kronVec (ξ r) (η r)))ᴴ = _
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun r _ ↦ (vecProj_posSemidef (kronVec (ξ r) (η r))).isHermitian

lemma mem_superpositiveMapCone_iff_sum_rank_one {m n : ℕ} {φ : MatMap m n} :
    φ ∈ superpositiveMapCone m n ↔
      ∃ (k : ℕ) (s : Fin k → Matrix (Fin m) (Fin n) ℂ),
        (∀ r, (s r).rank = 1) ∧ φ = ∑ r : Fin k, adMap (s r) := by
  constructor
  · intro hφ
    rw [mem_superpositiveMapCone_iff, isSeparableMatrix_def] at hφ
    rcases hφ with ⟨k, ξ, η, hφ⟩
    classical
    let active := Finset.univ.filter fun r : Fin k ↦ vecProj (kronVec (ξ r) (η r)) ≠ 0
    refine ⟨active.card, fun j ↦
      Matrix.vecMulVec (star (ξ (active.equivFin.symm j).1))
        (star (η (active.equivFin.symm j).1)), ?_, ?_⟩
    · intro j
      set r := (active.equivFin.symm j).1
      set M := Matrix.vecMulVec (star (ξ r)) (star (η r))
      have hr : vecProj (kronVec (ξ r) (η r)) ≠ 0 :=
        (Finset.mem_filter.mp (active.equivFin.symm j).2).2
      have hle : M.rank ≤ 1 := (rank_le_one_iff_exists_vecMulVec M).mpr ⟨_, _, rfl⟩
      have hne : M ≠ 0 := by
        intro h0
        apply hr
        rw [← choiMatrix_adMap_vecMulVec, show Matrix.vecMulVec (star (ξ r)) (star (η r)) = M
          from rfl, h0, adMap_zero, choiMatrix_zero]
      have hpos : 1 ≤ M.rank := by
        rw [Nat.one_le_iff_ne_zero]
        intro h0
        apply hne
        rw [Matrix.rank_eq_finrank_span_cols, Submodule.finrank_eq_zero,
          Submodule.span_eq_bot] at h0
        ext i l
        exact congr_fun (h0 _ ⟨l, rfl⟩) i
      exact le_antisymm hle hpos
    · apply choiMatrix_injective
      dsimp only
      rw [hφ, choiMatrix_sum]
      simp_rw [choiMatrix_adMap_vecMulVec]
      symm
      calc ∑ j : Fin active.card,
              vecProj (kronVec (ξ (active.equivFin.symm j).1) (η (active.equivFin.symm j).1))
          = ∑ x : active, vecProj (kronVec (ξ x.1) (η x.1)) :=
            Fintype.sum_equiv active.equivFin.symm _ _ fun _ ↦ rfl
        _ = ∑ r ∈ active, vecProj (kronVec (ξ r) (η r)) :=
            Finset.sum_coe_sort active (fun r ↦ vecProj (kronVec (ξ r) (η r)))
        _ = ∑ r : Fin k, vecProj (kronVec (ξ r) (η r)) := by
            refine Finset.sum_subset (Finset.filter_subset _ _) fun r _ hr ↦ ?_
            simp only [active, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hr
            exact hr
  · rintro ⟨k, s, hs, rfl⟩
    refine Finset.sum_induction (fun r ↦ adMap (s r))
      (fun x ↦ x ∈ superpositiveMapCone m n)
      (fun _ _ hx hy ↦ (superpositiveMapCone m n).add_mem hx hy)
      (zero_mem_superpositiveMapCone m n) ?_
    intro r _
    exact adMap_mem_superpositiveMapCone_of_rank_le_one (hs r).le

lemma mapPairing_adMap_vecMulVec {m n : ℕ} (ξ : Fin m → ℂ) (η : Fin n → ℂ) (φ : MatMap m n) :
    mapPairing (adMap (Matrix.vecMulVec (star ξ) (star η))) φ =
      star (kronVec (star ξ) (star η)) ⬝ᵥ (Matrix.choiMatrix φ *ᵥ kronVec (star ξ) (star η)) := by
  rw [mapPairing_def, choiMatrix_adMap_vecMulVec]
  have hstar : kronVec ξ η = star (kronVec (star ξ) (star η)) := by
    ext ⟨i, k⟩; simp [kronVec_apply]
  rw [hstar, matrixPairing_vecProj_star]

lemma mapPairing_nonneg_of_pos_superpos {m n : ℕ} {φ ψ : MatMap m n}
    (hφ : φ ∈ positiveMapCone m n) (hψ : ψ ∈ superpositiveMapCone m n) :
    0 ≤ mapPairing φ ψ := by
  rw [mem_positiveMapCone_iff] at hφ
  rw [mem_superpositiveMapCone_iff, isSeparableMatrix_def] at hψ
  rw [mapPairing_comm, mapPairing_def]
  rcases hψ with ⟨k, ξ, η, hψ⟩
  rw [hψ]
  have hbp : IsBlockPositive (Matrix.choiMatrix φ) :=
    (isPositiveMap_iff_choiMatrix_isBlockPositive φ).mp hφ
  rw [isBlockPositive_def] at hbp
  have hsum : matrixPairing (∑ r : Fin k, vecProj (kronVec (ξ r) (η r))) (Matrix.choiMatrix φ) =
      ∑ r : Fin k, matrixPairing (vecProj (kronVec (ξ r) (η r))) (Matrix.choiMatrix φ) := by
    simp only [matrixPairing_eq_sum, Matrix.sum_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext p; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [hsum]
  refine Finset.sum_nonneg fun r _ ↦ ?_
  have hstar : kronVec (ξ r) (η r) = star (kronVec (star (ξ r)) (star (η r))) := by
    ext ⟨i, l⟩; simp [kronVec_apply]
  rw [hstar, matrixPairing_vecProj_star]
  exact hbp (star (ξ r)) (star (η r))

/-- First half of cone duality: `φ ∈ ℙ₁` iff `⟨φ, ψ⟩ ≥ 0` for all `ψ ∈ 𝕊ℙ₁` (Section 2, L243). -/
theorem mem_positiveMapCone_iff_forall_superpositive_nonneg {m n : ℕ} (φ : MatMap m n) :
    φ ∈ positiveMapCone m n ↔ ∀ ψ ∈ superpositiveMapCone m n, 0 ≤ mapPairing φ ψ := by
  constructor
  · intro hφ ψ hψ
    exact mapPairing_nonneg_of_pos_superpos hφ hψ
  · intro h
    rw [mem_positiveMapCone_iff, isPositiveMap_iff_choiMatrix_isBlockPositive, isBlockPositive_def]
    intro ξ η
    have hmem : adMap (Matrix.vecMulVec ξ η) ∈ superpositiveMapCone m n :=
      adMap_mem_superpositiveMapCone_of_rank_le_one
        ((rank_le_one_iff_exists_vecMulVec _).mpr ⟨ξ, η, rfl⟩)
    have h0 := h _ hmem
    rw [mapPairing_comm] at h0
    have h1 := mapPairing_adMap_vecMulVec (star ξ) (star η) φ
    simp only [star_star] at h1
    rwa [h1] at h0

end

end

end Papers.arxiv_2301_05788
