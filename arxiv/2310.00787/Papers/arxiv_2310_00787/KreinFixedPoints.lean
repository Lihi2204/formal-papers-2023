module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael R. Pilla, "Linear Fractional
   Self-Maps of the Unit Ball in $\mathbb{C}^N$", arXiv:2310.00787,
   https://arxiv.org/abs/2310.00787v1, DOI: https://doi.org/10.4153/S0008439523000887. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_00787.SelfMaps

import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint

/-!
# Krein Contractions, Hermitian Block Criterion, and Fixed Points of Ball Self-Maps

This module completes the Section 6 theory of Michael R. Pilla, *Linear Fractional Self-Maps of the
Unit Ball in $\mathbb{C}^N$* (`arXiv:2310.00787`):

* Spectral complex S-lemma for affine ball maps, yielding a closed-form $(n + 1) \times (n + 1)$
  Hermitian positive-semidefiniteness characterization
  (`LinearFractionalMap.selfMap_ball_iff_exists_posSemidef_block`).
* Cowen–MacCluer's Krein contraction characterization (`kreinMatrix`, `kreinForm`,
  `LinearFractionalMap.selfMap_ball_iff_krein_contraction`), proved under standard Lean axioms.
* Fixed-point and boundary-contact consequences via Brouwer's fixed-point theorem
  (`LinearFractionalMap.exists_fixedPoint_closedBall_of_mapsTo_ball`,
  `LinearFractionalMap.exists_boundary_fixedPoint_of_no_interior_fixedPoint`,
  `LinearFractionalMap.exists_interior_fixedPoint_of_strict_bound`).

## Main declarations

* `kreinMatrix`, `kreinMatrix_def`, `kreinForm`, `kreinForm_def`, `kreinForm_sumElim`.
* `LinearFractionalMap.selfMap_ball_iff_exists_posSemidef_block`,
  `LinearFractionalMap.selfMap_ball_iff_krein_contraction`.
* `LinearFractionalMap.exists_fixedPoint_closedBall_of_mapsTo_ball`,
  `LinearFractionalMap.exists_boundary_fixedPoint_of_no_interior_fixedPoint`,
  `LinearFractionalMap.exists_interior_fixedPoint_of_strict_bound`.

## Source correspondence

* `main.tex` (`arXiv:2310.00787`, Section 6):
  * Cowen–MacCluer Krein contraction characterization: `kreinMatrix`, `kreinForm`,
    `LinearFractionalMap.selfMap_ball_iff_krein_contraction`.
  * Closed-form Hermitian block repair of the main self-map criterion:
    `LinearFractionalMap.selfMap_ball_iff_exists_posSemidef_block`.
  * Boundary fixed point when no interior fixed point exists (Richman / Denjoy–Wolff remark):
    `LinearFractionalMap.exists_fixedPoint_closedBall_of_mapsTo_ball`,
    `LinearFractionalMap.exists_boundary_fixedPoint_of_no_interior_fixedPoint`,
    `LinearFractionalMap.exists_interior_fixedPoint_of_strict_bound`.

## Formalization Notes

* See `README.md#formalization-notes` and `Papers/arxiv_2310_00787/ExampleAndErrata.lean` for
  the counterexample showing that achieving boundary contact / equality in the self-map criterion
  does not conversely rule out interior fixed points.
-/

public section

namespace Papers.arxiv_2310_00787

open Complex
open scoped ComplexOrder Matrix MatrixOrder

noncomputable section

/-! ### Complex S-Lemma, Closed-Form Matrix Criterion, and Cowen–MacCluer Krein Theorem -/

section KreinContraction

variable {n : ℕ}

private lemma star_dot_self_eq_norm_sq (α : EuclideanSpace ℂ (Fin n)) :
    star α.ofLp ⬝ᵥ α.ofLp = ((‖α‖ ^ 2 : ℝ) : ℂ) := by
  have h1 : inner ℂ α α = ((‖α‖ ^ 2 : ℝ) : ℂ) :=
    (inner_self_eq_norm_sq_to_K α).trans (Complex.ofReal_pow ‖α‖ 2).symm
  rw [EuclideanSpace.inner_eq_star_dotProduct] at h1
  rw [← h1]
  simp only [dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

private lemma norm_add_sq_law (x y : EuclideanSpace ℂ (Fin n)) :
    ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 + 2 * (inner ℂ x y).re := by
  have h := norm_add_sq (𝕜 := ℂ) x y
  rw [RCLike.re_to_complex] at h
  linarith [sq ‖x + y‖, sq ‖x‖, sq ‖y‖]

private lemma repr_sum_smul (b : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n)))
    (f : Fin n → ℂ) (k : Fin n) :
    b.repr (∑ j : Fin n, f j • b j) k = f k := by
  rw [b.repr_apply_apply, inner_sum]
  simp only [inner_smul_right, orthonormal_iff_ite.mp b.orthonormal]
  simp

/-- Krein signature matrix $J = \mathrm{diag}(I_n, -1)$ on `Fin n ⊕ Unit`. -/
def kreinMatrix (n : ℕ) : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℂ :=
  Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℂ) 0 0 (-1 : Matrix Unit Unit ℂ)

/-- Unfolded definition of `kreinMatrix`. -/
theorem kreinMatrix_def (n : ℕ) :
    kreinMatrix n =
      Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℂ) 0 0 (-1 : Matrix Unit Unit ℂ) := by rfl

/-- Krein quadratic form $[v, v]_J = \langle J v, v\rangle = \sum_i \|v_i\|^2 - \|v_*\|^2$. -/
def kreinForm (v : Fin n ⊕ Unit → ℂ) : ℝ :=
  (star v ⬝ᵥ kreinMatrix n *ᵥ v).re

/-- Unfolded definition of `kreinForm`. -/
theorem kreinForm_def (v : Fin n ⊕ Unit → ℂ) :
    kreinForm v = (star v ⬝ᵥ kreinMatrix n *ᵥ v).re := by rfl

/-- Coordinate expansion of `kreinForm` on a split vector `Sum.elim z.ofLp (fun _ ↦ t)`. -/
theorem kreinForm_sumElim (z : EuclideanSpace ℂ (Fin n)) (t : ℂ) :
    kreinForm (Sum.elim z.ofLp (fun _ ↦ t)) = ‖z‖ ^ 2 - ‖t‖ ^ 2 := by
  have hinner : (star z.ofLp ⬝ᵥ z.ofLp).re = ‖z‖ ^ 2 := by
    rw [star_dot_self_eq_norm_sq, Complex.ofReal_re]
  have ht : (star t * t).re = ‖t‖ ^ 2 := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have hunit : (Finset.univ : Finset Unit) = {()} := rfl
  rw [kreinForm_def, kreinMatrix_def, dotProduct, Fintype.sum_sum_type, hunit,
    Finset.sum_singleton]
  have h1 : ∑ i : Fin n, star (Sum.elim z.ofLp (fun _ : Unit ↦ t)) (Sum.inl i) *
      (Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℂ) 0 0 (-1 : Matrix Unit Unit ℂ) *ᵥ
        Sum.elim z.ofLp (fun _ : Unit ↦ t)) (Sum.inl i) = star z.ofLp ⬝ᵥ z.ofLp := by
    simp only [dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]
  have h2 : star (Sum.elim z.ofLp (fun _ : Unit ↦ t)) (Sum.inr ()) *
      (Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℂ) 0 0 (-1 : Matrix Unit Unit ℂ) *ᵥ
        Sum.elim z.ofLp (fun _ : Unit ↦ t)) (Sum.inr ()) = -(star t * t) := by
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  rw [h1, h2, Complex.add_re, Complex.neg_re, hinner, ht, sub_eq_add_neg]

private lemma spectral_quad_expansion {L : Matrix (Fin n) (Fin n) ℂ}
    {M : EuclideanSpace ℂ (Fin n)} (lam : ℝ) (u : EuclideanSpace ℂ (Fin n)) :
    let H : Matrix (Fin n) (Fin n) ℂ := Lᴴ * L
    let hH : H.IsHermitian := Matrix.isHermitian_conjTranspose_mul_self L
    let b := hH.eigenvectorBasis
    let p : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 (Lᴴ *ᵥ M.ofLp)
    lam * ‖u‖ ^ 2 - ‖WithLp.toLp 2 (L *ᵥ u.ofLp) + M‖ ^ 2 =
      ∑ k : Fin n, ((lam - hH.eigenvalues k) * ‖b.repr u k‖ ^ 2 -
        2 * (starRingEnd ℂ (b.repr u k) * b.repr p k).re) - ‖M‖ ^ 2 := by
  intro H hH b p
  have hnorm_u : ‖u‖ ^ 2 = ∑ k : Fin n, ‖b.repr u k‖ ^ 2 := by
    rw [← b.repr.norm_map u, PiLp.norm_sq_eq_of_L2]
  have hu_sum : u = ∑ k : Fin n, b.repr u k • b k := (b.sum_repr u).symm
  have hnorm_Lu : ‖WithLp.toLp 2 (L *ᵥ u.ofLp)‖ ^ 2 =
      ∑ k : Fin n, hH.eigenvalues k * ‖b.repr u k‖ ^ 2 := by
    have hinner1 : inner ℂ (WithLp.toLp 2 (L *ᵥ u.ofLp)) (WithLp.toLp 2 (L *ᵥ u.ofLp)) =
        inner ℂ u (Matrix.toEuclideanLin H u) := by
      have h := Matrix.inner_toEuclideanLin_toEuclideanLin L (1 : Matrix (Fin n) (Fin n) ℂ) u
      simpa [H, Matrix.mul_one, Matrix.toLpLin_apply] using h
    have hinner2 : inner ℂ u (Matrix.toEuclideanLin H u) =
        ∑ k : Fin n, (hH.eigenvalues k : ℂ) * (‖b.repr u k‖ : ℂ) ^ 2 := by
      conv_lhs => rw [hu_sum]
      exact hH.inner_toEuclideanLin_sum_smul_eigenvectorBasis (fun k ↦ b.repr u k)
    have hre : (inner ℂ (WithLp.toLp 2 (L *ᵥ u.ofLp)) (WithLp.toLp 2 (L *ᵥ u.ofLp))).re =
        ‖WithLp.toLp 2 (L *ᵥ u.ofLp)‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K]; norm_cast
    rw [← hre, hinner1, hinner2, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hcross : (inner ℂ (WithLp.toLp 2 (L *ᵥ u.ofLp)) M).re =
      ∑ k : Fin n, (starRingEnd ℂ (b.repr u k) * b.repr p k).re := by
    have hadj : inner ℂ (WithLp.toLp 2 (L *ᵥ u.ofLp)) M = inner ℂ u p := by
      have h := (LinearMap.adjoint_inner_right (Matrix.toEuclideanLin L) u M).symm
      rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint] at h
      exact h
    rw [hadj, ← b.repr.inner_map_map u p, PiLp.inner_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [mul_comm]
  rw [norm_add_sq_law, hnorm_u, hnorm_Lu, hcross, Finset.mul_sum, Finset.mul_sum]
  simp only [sub_mul, Finset.sum_sub_distrib]
  ring

private lemma complete_square_complex_term (a : ℝ) (ha : 0 < a) (x d : ℂ) :
    -(‖d‖ ^ 2 / a) ≤ a * ‖x‖ ^ 2 - 2 * (starRingEnd ℂ x * d).re := by
  have hnonneg : 0 ≤ a * ‖x - ((a : ℂ)⁻¹ * d)‖ ^ 2 := by positivity
  have hexp : a * ‖x - ((a : ℂ)⁻¹ * d)‖ ^ 2 =
      a * ‖x‖ ^ 2 - 2 * (starRingEnd ℂ x * d).re + ‖d‖ ^ 2 / a := by
    have ha_ne : a ≠ 0 := ha.ne'
    have hnorm : ‖x - ((a : ℂ)⁻¹ * d)‖ ^ 2 =
        ‖x‖ ^ 2 - 2 * (starRingEnd ℂ x * ((a : ℂ)⁻¹ * d)).re + ‖(a : ℂ)⁻¹ * d‖ ^ 2 := by
      rw [sub_eq_add_neg, ← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_neg]
      simp only [Complex.normSq_eq_norm_sq, Complex.mul_re, Complex.conj_re, Complex.conj_im,
        Complex.neg_re, Complex.neg_im]
      ring
    have hre_div : (starRingEnd ℂ x * ((a : ℂ)⁻¹ * d)).re = (starRingEnd ℂ x * d).re / a := by
      rw [mul_left_comm, ← div_eq_inv_mul, Complex.div_ofReal_re]
    have hnd : ‖(a : ℂ)⁻¹ * d‖ ^ 2 = ‖d‖ ^ 2 / a ^ 2 := by
      rw [norm_mul, norm_inv, Complex.norm_of_nonneg ha.le, mul_pow, inv_pow, inv_mul_eq_div]
    rw [hnorm, hre_div, hnd]
    field_simp [ha_ne]
  linarith

private lemma continuousOn_finset_sum_real {ι : Type*} (s : Finset ι) (S : Set ℝ)
    (g : ι → ℝ → ℝ) (hg : ∀ i ∈ s, ContinuousOn (g i) S) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, g i x) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma continuousAt_finset_sum_real {ι : Type*} (s : Finset ι) (x : ℝ)
    (g : ι → ℝ → ℝ) (hg : ∀ i ∈ s, ContinuousAt (g i) x) :
    ContinuousAt (fun t ↦ ∑ i ∈ s, g i t) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma exists_pos_affine_s_lemma {L : Matrix (Fin n) (Fin n) ℂ}
    {M : EuclideanSpace ℂ (Fin n)} (hM : ‖M‖ < 1)
    (hbound : ∀ w : EuclideanSpace ℂ (Fin n), ‖w‖ ≤ 1 →
      ‖WithLp.toLp 2 (L *ᵥ w.ofLp) + M‖ ≤ 1) :
    ∃ lam : ℝ, 0 < lam ∧ ∀ (w : EuclideanSpace ℂ (Fin n)) (t : ℂ),
      ‖WithLp.toLp 2 (L *ᵥ w.ofLp) + t • M‖ ^ 2 - ‖t‖ ^ 2 ≤ lam * (‖w‖ ^ 2 - ‖t‖ ^ 2) := by
  classical
  let H : Matrix (Fin n) (Fin n) ℂ := Lᴴ * L
  have hH_psd : H.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self L
  have hH : H.IsHermitian := hH_psd.isHermitian
  let b := hH.eigenvectorBasis
  let μ : Fin n → ℝ := hH.eigenvalues
  have hμ_nonneg : ∀ k, 0 ≤ μ k := hH_psd.eigenvalues_nonneg
  let p : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 (Lᴴ *ᵥ M.ofLp)
  let d : Fin n → ℂ := fun k ↦ b.repr p k
  let c : Fin n → ℝ := fun k ↦ ‖d k‖ ^ 2
  have hc_nonneg : ∀ k, 0 ≤ c k := fun k ↦ sq_nonneg _
  suffices hmain : ∃ lam : ℝ, 0 < lam ∧ (∀ k, μ k ≤ lam) ∧
      ∀ u : EuclideanSpace ℂ (Fin n),
        lam - 1 ≤ lam * ‖u‖ ^ 2 - ‖WithLp.toLp 2 (L *ᵥ u.ofLp) + M‖ ^ 2 by
    obtain ⟨lam, hlam_pos, hlam_ge, hquad⟩ := hmain
    refine ⟨lam, hlam_pos, fun w t ↦ ?_⟩
    by_cases ht : t = 0
    · subst ht
      simp only [zero_smul, add_zero, norm_zero, zero_pow two_ne_zero, sub_zero]
      have hnorm_Lw : ‖WithLp.toLp 2 (L *ᵥ w.ofLp)‖ ^ 2 =
          ∑ k : Fin n, μ k * ‖b.repr w k‖ ^ 2 := by
        have h1 := spectral_quad_expansion (L := L) (M := (0 : EuclideanSpace ℂ (Fin n))) 0 w
        have h2 : (WithLp.toLp 2 (Lᴴ *ᵥ (0 : EuclideanSpace ℂ (Fin n)).ofLp)) = 0 := by
          ext i; simp
        simpa [H, hH, b, μ, h2] using congrArg Neg.neg h1
      have hnorm_w : ‖w‖ ^ 2 = ∑ k : Fin n, ‖b.repr w k‖ ^ 2 := by
        rw [← b.repr.norm_map w, PiLp.norm_sq_eq_of_L2]
      rw [hnorm_Lw, hnorm_w, Finset.mul_sum]
      exact Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (hlam_ge k) (sq_nonneg _)
    · have hspec := hquad (t⁻¹ • w)
      have ht_pos : 0 < ‖t‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr ht)
      have hmul := mul_le_mul_of_nonneg_left hspec ht_pos.le
      have h1 : ‖t‖ ^ 2 * ‖WithLp.toLp 2 (L *ᵥ (t⁻¹ • w).ofLp) + M‖ ^ 2 =
          ‖WithLp.toLp 2 (L *ᵥ w.ofLp) + t • M‖ ^ 2 := by
        rw [← mul_pow, ← norm_smul]
        congr 2
        ext i
        have hsm : (t⁻¹ • w).ofLp = t⁻¹ • w.ofLp := rfl
        rw [hsm, Matrix.mulVec_smul]
        simp [mul_inv_cancel_left₀ ht]
      have h2 : ‖t‖ ^ 2 * ‖t⁻¹ • w‖ ^ 2 = ‖w‖ ^ 2 := by
        rw [norm_smul, norm_inv, mul_pow, inv_pow, ← mul_assoc,
          mul_inv_cancel₀ ht_pos.ne', one_mul]
      nlinarith
  by_cases hzero : ∀ k : Fin n, μ k = 0
  · refine ⟨1 - ‖M‖ ^ 2, by nlinarith [norm_nonneg M],
      fun k ↦ by rw [hzero k]; nlinarith [norm_nonneg M], fun u ↦ ?_⟩
    have hLu : WithLp.toLp 2 (L *ᵥ u.ofLp) = 0 := by
      have hsq : ‖WithLp.toLp 2 (L *ᵥ u.ofLp)‖ ^ 2 = 0 := by
        have h1 := spectral_quad_expansion (L := L) (M := (0 : EuclideanSpace ℂ (Fin n))) 0 u
        have h2 : (WithLp.toLp 2 (Lᴴ *ᵥ (0 : EuclideanSpace ℂ (Fin n)).ofLp)) = 0 := by
          ext i; simp
        have h3 : ‖WithLp.toLp 2 (L *ᵥ u.ofLp)‖ ^ 2 = ∑ k : Fin n, μ k * ‖b.repr u k‖ ^ 2 := by
          simpa [H, hH, b, μ, h2] using congrArg Neg.neg h1
        rw [h3]; exact Finset.sum_eq_zero fun k _ ↦ by simp [hzero k]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    rw [hLu, zero_add]
    have hprod_nn : 0 ≤ (1 - ‖M‖ ^ 2) * ‖u‖ ^ 2 :=
      mul_nonneg (by nlinarith [norm_nonneg M]) (sq_nonneg _)
    linarith
  · push Not at hzero
    obtain ⟨k₁, hk₁⟩ := hzero
    have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨k₁, Finset.mem_univ k₁⟩
    let σ : ℝ := Finset.univ.sup' hne μ
    have hμ_le_σ : ∀ k, μ k ≤ σ := fun k ↦ Finset.le_sup' μ (Finset.mem_univ k)
    have hσ_pos : 0 < σ := lt_of_lt_of_le (lt_of_le_of_ne (hμ_nonneg k₁) (Ne.symm hk₁)) (hμ_le_σ k₁)
    obtain ⟨k₀, -, hk₀⟩ := Finset.exists_mem_eq_sup' hne μ
    have hk₀_eq : μ k₀ = σ := hk₀.symm
    let Slt : Finset (Fin n) := Finset.univ.filter (fun k ↦ μ k < σ)
    by_cases hcase : (∃ k, μ k = σ ∧ d k ≠ 0) ∨ 1 < ∑ k ∈ Slt, c k / (σ - μ k) ^ 2
    · let f : ℝ → ℝ := fun lam ↦ ∑ k : Fin n, c k / (lam - μ k) ^ 2
      have hf_cont : ContinuousOn f (Set.Ioi σ) :=
        continuousOn_finset_sum_real Finset.univ (Set.Ioi σ) (fun k lam ↦ c k / (lam - μ k) ^ 2)
          fun k _ ↦ continuousOn_const.div
            (((continuous_id.sub continuous_const).pow 2).continuousOn)
            fun x hx ↦ pow_ne_zero 2 (sub_pos.mpr (lt_of_le_of_lt (hμ_le_σ k) hx)).ne'
      have hex_lo : ∃ lam_lo : ℝ, σ < lam_lo ∧ 1 < f lam_lo := by
        rcases hcase with ⟨k, hk_eq, hdk⟩ | hgt
        · have hck_pos : 0 < c k := sq_pos_of_pos (norm_pos_iff.mpr hdk)
          let δ : ℝ := Real.sqrt (c k / 2)
          have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (half_pos hck_pos)
          refine ⟨σ + δ, by linarith, ?_⟩
          have hterm : c k / (σ + δ - μ k) ^ 2 = 2 := by
            rw [hk_eq, add_sub_cancel_left, Real.sq_sqrt (half_pos hck_pos).le]
            field_simp [hck_pos.ne']
          have hle_sum : c k / (σ + δ - μ k) ^ 2 ≤ f (σ + δ) :=
            Finset.single_le_sum (f := fun j ↦ c j / (σ + δ - μ j) ^ 2)
              (fun j _ ↦ div_nonneg (hc_nonneg j) (sq_nonneg _)) (Finset.mem_univ k)
          linarith
        · let g : ℝ → ℝ := fun lam ↦ ∑ k ∈ Slt, c k / (lam - μ k) ^ 2
          have hg_cont : ContinuousAt g σ :=
            continuousAt_finset_sum_real Slt σ (fun k lam ↦ c k / (lam - μ k) ^ 2) fun k hk ↦
              continuousAt_const.div (((continuous_id.sub continuous_const).pow 2).continuousAt)
                (pow_ne_zero 2 (sub_pos.mpr (Finset.mem_filter.mp hk).2).ne')
          have hev : ∀ᶠ lam in nhds σ, 1 < g lam := hg_cont.eventually (Ioi_mem_nhds hgt)
          obtain ⟨ε, hε_pos, hε⟩ := Metric.eventually_nhds_iff.mp hev
          refine ⟨σ + ε / 2, by linarith, ?_⟩
          have hg_gt : 1 < g (σ + ε / 2) := hε (by
            rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε_pos)]; linarith)
          have hle : g (σ + ε / 2) ≤ f (σ + ε / 2) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun k _ _ ↦ div_nonneg (hc_nonneg k) (sq_nonneg _)
          linarith
      obtain ⟨lam_lo, hlo_gt, hf_lo⟩ := hex_lo
      let S_c : ℝ := ∑ k : Fin n, c k
      have hSc_nonneg : 0 ≤ S_c := Finset.sum_nonneg fun k _ ↦ hc_nonneg k
      let lam_hi : ℝ := max lam_lo (σ + 1 + S_c)
      have hlo_le_hi : lam_lo ≤ lam_hi := le_max_left _ _
      have hf_hi : f lam_hi ≤ 1 := by
        have hdenom : ∀ k, (1 + S_c) ^ 2 ≤ (lam_hi - μ k) ^ 2 := fun k ↦ by
          have h1 : 1 + S_c ≤ lam_hi - μ k := by
            have := le_max_right lam_lo (σ + 1 + S_c)
            linarith [hμ_le_σ k]
          nlinarith
        calc f lam_hi ≤ ∑ k : Fin n, c k / (1 + S_c) ^ 2 :=
              Finset.sum_le_sum fun k _ ↦
                div_le_div_of_nonneg_left (hc_nonneg k) (sq_pos_of_pos (by linarith)) (hdenom k)
          _ = S_c / (1 + S_c) ^ 2 := by rw [← Finset.sum_div]
          _ ≤ 1 := (div_le_one (sq_pos_of_pos (by linarith))).mpr (by nlinarith)
      have hsub : Set.Icc lam_lo lam_hi ⊆ Set.Ioi σ := fun x hx ↦ lt_of_lt_of_le hlo_gt hx.1
      have hmem_ivt : (1 : ℝ) ∈ Set.Icc (f lam_hi) (f lam_lo) := ⟨hf_hi, hf_lo.le⟩
      obtain ⟨lam, hlam_mem, hf_lam⟩ :=
        intermediate_value_Icc' hlo_le_hi (hf_cont.mono hsub) hmem_ivt
      have hlam_gt_σ : σ < lam := lt_of_lt_of_le hlo_gt hlam_mem.1
      have hlam_gt_μ : ∀ k, μ k < lam := fun k ↦ lt_of_le_of_lt (hμ_le_σ k) hlam_gt_σ
      refine ⟨lam, lt_trans hσ_pos hlam_gt_σ, fun k ↦ (hlam_gt_μ k).le, fun u ↦ ?_⟩
      let wstar : EuclideanSpace ℂ (Fin n) :=
        ∑ k : Fin n, (d k / ((lam - μ k : ℝ) : ℂ)) • b k
      have hwstar_repr : ∀ k, b.repr wstar k = d k / ((lam - μ k : ℝ) : ℂ) :=
        fun k ↦ repr_sum_smul b (fun j ↦ d j / ((lam - μ j : ℝ) : ℂ)) k
      have hwstar_norm_sq : ‖wstar‖ ^ 2 = 1 := by
        rw [← b.repr.norm_map wstar, PiLp.norm_sq_eq_of_L2]
        have hsum : ∑ k : Fin n, ‖b.repr wstar k‖ ^ 2 = f lam := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [hwstar_repr, norm_div, Complex.norm_of_nonneg (sub_pos.mpr (hlam_gt_μ k)).le, div_pow]
        rw [hsum, hf_lam]
      have hwstar_norm : ‖wstar‖ ≤ 1 := by nlinarith [norm_nonneg wstar]
      have hwstar_img : ‖WithLp.toLp 2 (L *ᵥ wstar.ofLp) + M‖ ^ 2 ≤ 1 := by
        have := hbound wstar hwstar_norm
        nlinarith [norm_nonneg (WithLp.toLp 2 (L *ᵥ wstar.ofLp) + M)]
      have hval_star : lam - ‖WithLp.toLp 2 (L *ᵥ wstar.ofLp) + M‖ ^ 2 =
          -(∑ k : Fin n, c k / (lam - μ k)) - ‖M‖ ^ 2 := by
        have hexp := spectral_quad_expansion (L := L) (M := M) lam wstar
        rw [hwstar_norm_sq, mul_one] at hexp
        rw [hexp, ← Finset.sum_neg_distrib]
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hpos : 0 < lam - μ k := sub_pos.mpr (hlam_gt_μ k)
        have hre : (starRingEnd ℂ (d k / ((lam - μ k : ℝ) : ℂ)) * d k).re = c k / (lam - μ k) := by
          rw [map_div₀, Complex.conj_ofReal, div_mul_eq_mul_div, Complex.div_ofReal_re,
            mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
        change (lam - μ k) * ‖b.repr wstar k‖ ^ 2 - 2 * (starRingEnd ℂ (b.repr wstar k) * d k).re =
          -(c k / (lam - μ k))
        rw [hwstar_repr, norm_div, Complex.norm_of_nonneg hpos.le, div_pow, hre]
        field_simp [hpos.ne']
        ring
      have hlow : ∀ k : Fin n, -(c k / (lam - μ k)) ≤
          (lam - μ k) * ‖b.repr u k‖ ^ 2 - 2 * (starRingEnd ℂ (b.repr u k) * d k).re := fun k ↦
        complete_square_complex_term (lam - μ k) (sub_pos.mpr (hlam_gt_μ k)) (b.repr u k) (d k)
      have hu_exp := spectral_quad_expansion (L := L) (M := M) lam u
      have hsum_ge : -(∑ k : Fin n, c k / (lam - μ k)) ≤
          ∑ k : Fin n, ((lam - μ k) * ‖b.repr u k‖ ^ 2 -
            2 * (starRingEnd ℂ (b.repr u k) * d k).re) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_le_sum fun k _ ↦ hlow k
      linarith
    · push Not at hcase
      obtain ⟨hd_zero, hSlt_le⟩ := hcase
      refine ⟨σ, hσ_pos, hμ_le_σ, fun u ↦ ?_⟩
      let w0 : EuclideanSpace ℂ (Fin n) :=
        ∑ k : Fin n, (if μ k < σ then d k / ((σ - μ k : ℝ) : ℂ) else 0) • b k
      have hw0_repr : ∀ k, b.repr w0 k = if μ k < σ then d k / ((σ - μ k : ℝ) : ℂ) else 0 :=
        fun k ↦ repr_sum_smul b (fun j ↦ if μ j < σ then d j / ((σ - μ j : ℝ) : ℂ) else 0) k
      have hw0_sq : ‖w0‖ ^ 2 = ∑ k ∈ Slt, c k / (σ - μ k) ^ 2 := by
        rw [← b.repr.norm_map w0, PiLp.norm_sq_eq_of_L2, Finset.sum_filter]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [hw0_repr]
        split_ifs with hlt
        · rw [norm_div, Complex.norm_of_nonneg (sub_pos.mpr hlt).le, div_pow]
        · simp
      let r : ℝ := Real.sqrt (1 - ‖w0‖ ^ 2)
      have hr_sq : r ^ 2 = 1 - ‖w0‖ ^ 2 := Real.sq_sqrt (by linarith)
      let v : EuclideanSpace ℂ (Fin n) := w0 + (r : ℂ) • b k₀
      have hk₀_nlt : ¬ μ k₀ < σ := by rw [hk₀_eq]; exact lt_irrefl _
      have hv_repr : ∀ k, b.repr v k =
          if k = k₀ then (r : ℂ) else if μ k < σ then d k / ((σ - μ k : ℝ) : ℂ) else 0 := by
        intro k
        have hsingle : b.repr (b k₀) k = if k = k₀ then 1 else 0 := by
          rw [b.repr_apply_apply, orthonormal_iff_ite.mp b.orthonormal k k₀]
        simp only [v, map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          hw0_repr, hsingle]
        by_cases hk : k = k₀
        · subst hk; simp [hk₀_nlt]
        · simp [hk]
      have hv_sq : ‖v‖ ^ 2 = 1 := by
        rw [← b.repr.norm_map v, PiLp.norm_sq_eq_of_L2]
        have hsplit : ∑ k : Fin n, ‖b.repr v k‖ ^ 2 =
            ‖b.repr v k₀‖ ^ 2 + ∑ k ∈ Finset.univ.erase k₀, ‖b.repr v k‖ ^ 2 :=
          (Finset.add_sum_erase _ _ (Finset.mem_univ k₀)).symm
        have hrest : ∑ k ∈ Finset.univ.erase k₀, ‖b.repr v k‖ ^ 2 = ‖w0‖ ^ 2 := by
          rw [← b.repr.norm_map w0, PiLp.norm_sq_eq_of_L2,
            ← Finset.add_sum_erase _ _ (Finset.mem_univ k₀)]
          have hw0_k0 : ‖b.repr w0 k₀‖ ^ 2 = 0 := by simp [hw0_repr, hk₀_nlt]
          rw [hw0_k0, zero_add]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          rw [hv_repr, ite_eq_right_iff.mpr (fun h ↦ absurd h (Finset.ne_of_mem_erase hk)),
            hw0_repr]
        rw [hsplit, hrest, hv_repr, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
          Complex.norm_of_nonneg (Real.sqrt_nonneg _), hr_sq]
        ring
      have hv_img : ‖WithLp.toLp 2 (L *ᵥ v.ofLp) + M‖ ^ 2 ≤ 1 := by
        have := hbound v (by nlinarith [norm_nonneg v])
        nlinarith [norm_nonneg (WithLp.toLp 2 (L *ᵥ v.ofLp) + M)]
      have hval_v : σ - ‖WithLp.toLp 2 (L *ᵥ v.ofLp) + M‖ ^ 2 =
          -(∑ k ∈ Slt, c k / (σ - μ k)) - ‖M‖ ^ 2 := by
        have hexp := spectral_quad_expansion (L := L) (M := M) σ v
        rw [hv_sq, mul_one] at hexp
        rw [hexp, ← Finset.sum_neg_distrib, Finset.sum_filter]
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        change (σ - μ k) * ‖b.repr v k‖ ^ 2 - 2 * (starRingEnd ℂ (b.repr v k) * d k).re =
          if μ k < σ then -(c k / (σ - μ k)) else 0
        by_cases hlt : μ k < σ
        · have hk_ne : k ≠ k₀ := fun h ↦ by subst h; exact hk₀_nlt hlt
          have hpos : 0 < σ - μ k := sub_pos.mpr hlt
          have hre : (starRingEnd ℂ (d k / ((σ - μ k : ℝ) : ℂ)) * d k).re = c k / (σ - μ k) := by
            rw [map_div₀, Complex.conj_ofReal, div_mul_eq_mul_div, Complex.div_ofReal_re,
              mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
          have hvk : b.repr v k = d k / ((σ - μ k : ℝ) : ℂ) := by simp [hv_repr, hk_ne, hlt]
          rw [hvk, ite_eq_left_iff.mpr (fun h ↦ absurd hlt h), norm_div,
            Complex.norm_of_nonneg hpos.le, div_pow, hre]
          field_simp [hpos.ne']
          ring
        · have heq : μ k = σ := le_antisymm (hμ_le_σ k) (not_lt.mp hlt)
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hlt), heq, sub_self, zero_mul,
            hd_zero k heq, mul_zero, Complex.zero_re, mul_zero, sub_zero]
      have hsum_ge : -(∑ k ∈ Slt, c k / (σ - μ k)) ≤
          ∑ k : Fin n, ((σ - μ k) * ‖b.repr u k‖ ^ 2 -
            2 * (starRingEnd ℂ (b.repr u k) * d k).re) := by
        rw [← Finset.sum_neg_distrib, Finset.sum_filter]
        refine Finset.sum_le_sum fun k _ ↦ ?_
        by_cases hlt : μ k < σ
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlt h)]
          exact complete_square_complex_term (σ - μ k) (sub_pos.mpr hlt) (b.repr u k) (d k)
        · have heq : μ k = σ := le_antisymm (hμ_le_σ k) (not_lt.mp hlt)
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hlt), heq, sub_self, zero_mul,
            hd_zero k heq, mul_zero, Complex.zero_re, mul_zero, sub_zero]
      have hu_exp := spectral_quad_expansion (L := L) (M := M) σ u
      linarith

private lemma quad_bound_iff_posSemidef_block (L : Matrix (Fin n) (Fin n) ℂ)
    (M : EuclideanSpace ℂ (Fin n)) (lam : ℝ) :
    (∀ (w : EuclideanSpace ℂ (Fin n)) (t : ℂ),
        ‖WithLp.toLp 2 (L *ᵥ w.ofLp) + t • M‖ ^ 2 - ‖t‖ ^ 2 ≤ lam * (‖w‖ ^ 2 - ‖t‖ ^ 2)) ↔
      (Matrix.fromBlocks
        ((lam : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - Lᴴ * L)
        (-(Matrix.replicateCol Unit (Lᴴ *ᵥ M.ofLp)))
        (-(Matrix.replicateRow Unit (star (Lᴴ *ᵥ M.ofLp))))
        (Matrix.of fun (_ _ : Unit) ↦ (((1 - ‖M‖ ^ 2 - lam : ℝ) : ℂ)))).PosSemidef := by
  let Q : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℂ :=
    Matrix.fromBlocks
      ((lam : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - Lᴴ * L)
      (-(Matrix.replicateCol Unit (Lᴴ *ᵥ M.ofLp)))
      (-(Matrix.replicateRow Unit (star (Lᴴ *ᵥ M.ofLp))))
      (Matrix.of fun (_ _ : Unit) ↦ (((1 - ‖M‖ ^ 2 - lam : ℝ) : ℂ)))
  have hQ_herm : Q.IsHermitian := by
    ext (i | ⟨⟩) (j | ⟨⟩)
    · simp only [Q, Matrix.conjTranspose_apply, Matrix.fromBlocks_apply₁₁, Matrix.sub_apply,
        Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, star_sub, star_mul',
        Complex.star_def, Complex.conj_ofReal]
      have h1 : (starRingEnd ℂ) ((Lᴴ * L) j i) = (Lᴴ * L) i j := by
        simpa [Matrix.conjTranspose_apply] using
          congr_fun (congr_fun (Matrix.isHermitian_conjTranspose_mul_self L).eq i) j
      rw [h1]
      by_cases hij : j = i
      · subst hij; simp
      · have hij' : i ≠ j := Ne.symm hij
        simp [hij, hij']
    · simp [Q, Matrix.conjTranspose_apply]
    · simp [Q, Matrix.conjTranspose_apply]
    · simp [Q, Matrix.conjTranspose_apply]
  have hform : ∀ (w : EuclideanSpace ℂ (Fin n)) (t : ℂ),
      let v : Fin n ⊕ Unit → ℂ := Sum.elim w.ofLp (fun _ ↦ t)
      (star v ⬝ᵥ Q *ᵥ v).re =
        lam * (‖w‖ ^ 2 - ‖t‖ ^ 2) - (‖WithLp.toLp 2 (L *ᵥ w.ofLp) + t • M‖ ^ 2 - ‖t‖ ^ 2) := by
    intro w t v
    have hnorm_w : (star w.ofLp ⬝ᵥ w.ofLp).re = ‖w‖ ^ 2 := by
      rw [star_dot_self_eq_norm_sq, Complex.ofReal_re]
    have hnorm_Lw : (star w.ofLp ⬝ᵥ (Lᴴ * L) *ᵥ w.ofLp).re = ‖WithLp.toLp 2 (L *ᵥ w.ofLp)‖ ^ 2 := by
      have h1 : star w.ofLp ⬝ᵥ (Lᴴ * L) *ᵥ w.ofLp =
          inner ℂ w (WithLp.toLp 2 ((Lᴴ * L) *ᵥ w.ofLp)) := by
        simp [dotProduct, PiLp.inner_apply, mul_comm]
      have h2 : inner ℂ (WithLp.toLp 2 (L *ᵥ w.ofLp)) (WithLp.toLp 2 (L *ᵥ w.ofLp)) =
          inner ℂ w (WithLp.toLp 2 ((Lᴴ * L) *ᵥ w.ofLp)) := by
        have h := Matrix.inner_toEuclideanLin_toEuclideanLin L (1 : Matrix (Fin n) (Fin n) ℂ) w
        simpa [Matrix.mul_one, Matrix.toLpLin_apply] using h
      rw [h1, ← h2, inner_self_eq_norm_sq_to_K]; norm_cast
    have hcross : (star w.ofLp ⬝ᵥ (t • (Lᴴ *ᵥ M.ofLp))).re =
        (inner ℂ (WithLp.toLp 2 (L *ᵥ w.ofLp)) (t • M)).re := by
      have h1 : star w.ofLp ⬝ᵥ (t • (Lᴴ *ᵥ M.ofLp)) =
          inner ℂ w (t • WithLp.toLp 2 (Lᴴ *ᵥ M.ofLp)) := by
        simp [dotProduct, PiLp.inner_apply, mul_comm]
      have hadj : inner ℂ (WithLp.toLp 2 (L *ᵥ w.ofLp)) (t • M) =
          inner ℂ w (t • WithLp.toLp 2 (Lᴴ *ᵥ M.ofLp)) := by
        rw [inner_smul_right, inner_smul_right]
        congr 1
        have h := (LinearMap.adjoint_inner_right (Matrix.toEuclideanLin L) w M).symm
        rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint] at h
        exact h
      rw [h1, ← hadj]
    have hcross2 : (star t * (star (Lᴴ *ᵥ M.ofLp) ⬝ᵥ w.ofLp)).re =
        (inner ℂ (WithLp.toLp 2 (L *ᵥ w.ofLp)) (t • M)).re := by
      have hconj : starRingEnd ℂ (star t * (star (Lᴴ *ᵥ M.ofLp) ⬝ᵥ w.ofLp)) =
          star w.ofLp ⬝ᵥ (t • (Lᴴ *ᵥ M.ofLp)) := by
        simp only [map_mul, Complex.star_def, RingHomCompTriple.comp_apply, RingHom.id_apply,
          dotProduct, map_sum, Pi.star_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [← Complex.conj_re, hconj, hcross]
    have hQv_inl : ∀ i, (Q *ᵥ v) (Sum.inl i) =
        ((lam : ℂ) • w.ofLp - (Lᴴ * L) *ᵥ w.ofLp - t • (Lᴴ *ᵥ M.ofLp)) i := fun i ↦ by
      simp only [Q, v, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Finset.univ_unique,
        PUnit.default_eq_unit, Finset.sum_singleton, Sum.elim_inl, Sum.elim_inr,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply, Matrix.neg_apply, Matrix.replicateCol_apply, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul]
      simp only [sub_mul, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, mul_comm t]
      ring
    have hQv_inr : (Q *ᵥ v) (Sum.inr ()) =
        -(star (Lᴴ *ᵥ M.ofLp) ⬝ᵥ w.ofLp) + ((1 - ‖M‖ ^ 2 - lam : ℝ) : ℂ) * t := by
      simp only [Q, v, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Finset.univ_unique,
        PUnit.default_eq_unit, Finset.sum_singleton, Sum.elim_inl, Sum.elim_inr,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.neg_apply,
        Matrix.replicateRow_apply, Matrix.of_apply, neg_mul, Finset.sum_neg_distrib]
    have ht_sq : (star t * (((1 - ‖M‖ ^ 2 - lam : ℝ) : ℂ) * t)).re =
        (1 - ‖M‖ ^ 2 - lam) * ‖t‖ ^ 2 := by
      rw [mul_left_comm, Complex.star_def, mul_comm (starRingEnd ℂ t) t, Complex.mul_conj,
        Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul, Complex.ofReal_re]
    have hunit : (Finset.univ : Finset Unit) = {()} := rfl
    rw [dotProduct, Fintype.sum_sum_type, hunit, Finset.sum_singleton]
    simp_rw [hQv_inl, hQv_inr]
    have h1 : (∑ i : Fin n, star (v (Sum.inl i)) *
        ((lam : ℂ) • w.ofLp - (Lᴴ * L) *ᵥ w.ofLp - t • (Lᴴ *ᵥ M.ofLp)) i).re =
        lam * ‖w‖ ^ 2 - ‖WithLp.toLp 2 (L *ᵥ w.ofLp)‖ ^ 2 -
          (inner ℂ (WithLp.toLp 2 (L *ᵥ w.ofLp)) (t • M)).re := by
      have hsplit : ∑ i : Fin n, star (w.ofLp i) *
          ((lam : ℂ) • w.ofLp - (Lᴴ * L) *ᵥ w.ofLp - t • (Lᴴ *ᵥ M.ofLp)) i =
          (lam : ℂ) * (star w.ofLp ⬝ᵥ w.ofLp) - (star w.ofLp ⬝ᵥ (Lᴴ * L) *ᵥ w.ofLp) -
            (star w.ofLp ⬝ᵥ (t • (Lᴴ *ᵥ M.ofLp))) := by
        simp only [dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub,
          Finset.sum_sub_distrib, Finset.mul_sum]
        congr 2
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        change star (w.ofLp i) * ((lam : ℂ) * w.ofLp i) = (lam : ℂ) * (star (w.ofLp i) * w.ofLp i)
        ring
      change (∑ i : Fin n, star (w.ofLp i) *
        ((lam : ℂ) • w.ofLp - (Lᴴ * L) *ᵥ w.ofLp - t • (Lᴴ *ᵥ M.ofLp)) i).re = _
      rw [hsplit, Complex.sub_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, hnorm_w, hnorm_Lw, hcross]
    have h2 : (star (v (Sum.inr ())) *
        (-(star (Lᴴ *ᵥ M.ofLp) ⬝ᵥ w.ofLp) + ((1 - ‖M‖ ^ 2 - lam : ℝ) : ℂ) * t)).re =
        -(inner ℂ (WithLp.toLp 2 (L *ᵥ w.ofLp)) (t • M)).re + (1 - ‖M‖ ^ 2 - lam) * ‖t‖ ^ 2 := by
      change (star t *
        (-(star (Lᴴ *ᵥ M.ofLp) ⬝ᵥ w.ofLp) + ((1 - ‖M‖ ^ 2 - lam : ℝ) : ℂ) * t)).re = _
      rw [mul_add, mul_neg, Complex.add_re, Complex.neg_re, hcross2, ht_sq]
    change (∑ i : Fin n, star (v (Sum.inl i)) *
        ((lam : ℂ) • w.ofLp - (Lᴴ * L) *ᵥ w.ofLp - t • (Lᴴ *ᵥ M.ofLp)) i +
      star (v (Sum.inr ())) *
        (-(star (Lᴴ *ᵥ M.ofLp) ⬝ᵥ w.ofLp) + ((1 - ‖M‖ ^ 2 - lam : ℝ) : ℂ) * t)).re = _
    rw [Complex.add_re, h1, h2, norm_add_sq_law, norm_smul, mul_pow]
    ring
  constructor
  · intro hbound
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hQ_herm, fun v ↦ ?_⟩
    let w : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 (fun i ↦ v (Sum.inl i))
    let t : ℂ := v (Sum.inr ())
    have hv : v = Sum.elim w.ofLp (fun _ ↦ t) := by ext (i | ⟨⟩) <;> rfl
    have him : (star v ⬝ᵥ Q *ᵥ v).im = 0 :=
      Complex.conj_eq_iff_im.mp
        (by simpa only [Complex.star_def] using hQ_herm.star_dotProduct_mulVec_comm v v)
    refine RCLike.nonneg_iff.mpr ⟨?_, him⟩
    rw [RCLike.re_to_complex, hv, hform w t]
    linarith [hbound w t]
  · intro hQ w t
    have hnn := hQ.re_dotProduct_nonneg (Sum.elim w.ofLp (fun _ ↦ t))
    rw [RCLike.re_to_complex, hform w t] at hnn
    linarith

/-- **Closed-Form Hermitian Matrix Self-Map Criterion**: an invertible linear fractional map `φ`
with `‖φ.C‖ < ‖φ.D‖` maps $\mathbb{B}^n$ into itself if and only if there exists $\lambda > 0$ such
that the $(n + 1) \times (n + 1)$ Hermitian block matrix
$$\begin{pmatrix} \lambda I - L_\phi^* L_\phi & -L_\phi^* M_\phi \\ -M_\phi^* L_\phi &
1 - \|M_\phi\|^2 - \lambda \end{pmatrix}$$
is positive semidefinite. -/
theorem LinearFractionalMap.selfMap_ball_iff_exists_posSemidef_block {φ : LinearFractionalMap n}
    (hφ : IsUnit φ.matrix) (hCD : ‖φ.C‖ < ‖φ.D‖) :
    Set.MapsTo φ.apply (Metric.ball 0 1) (Metric.ball 0 1) ↔
      ∃ lam : ℝ, 0 < lam ∧
        (Matrix.fromBlocks
          ((lam : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - φ.ellipsoidLinearᴴ * φ.ellipsoidLinear)
          (-(Matrix.replicateCol Unit (φ.ellipsoidLinearᴴ *ᵥ φ.ellipsoidCenter.ofLp)))
          (-(Matrix.replicateRow Unit (star (φ.ellipsoidLinearᴴ *ᵥ φ.ellipsoidCenter.ofLp))))
          (Matrix.of fun (_ _ : Unit) ↦
            (((1 - ‖φ.ellipsoidCenter‖ ^ 2 - lam : ℝ) : ℂ)))).PosSemidef := by
  have hα := φ.ballShift_mem_ball hCD
  constructor
  · intro hmap
    have hM_lt : ‖φ.ellipsoidCenter‖ < 1 := by
      have h0 : φ.apply φ.ballShift = φ.ellipsoidCenter := by
        have hcomp := φ.apply_comp_unitBallMobiusLFM_ballShift hCD
          (Metric.mem_closedBall_self zero_le_one)
        rw [unitBallMobiusLFM_apply_zero] at hcomp
        simpa using hcomp
      rw [← h0]
      exact mem_ball_zero_iff.mp (hmap hα)
    have hclosed : ∀ w : EuclideanSpace ℂ (Fin n), ‖w‖ ≤ 1 →
        ‖WithLp.toLp 2 (φ.ellipsoidLinear *ᵥ w.ofLp) + φ.ellipsoidCenter‖ ≤ 1 := by
      have hbound := (φ.selfMap_ball_iff_forall_closedBall hφ hCD).mp hmap
      have hΔ_pos : 0 < ‖φ.D‖ ^ 2 - ‖φ.C‖ ^ 2 := by nlinarith [norm_nonneg φ.C]
      have hD_pos : 0 < ‖φ.D‖ := lt_of_le_of_lt (norm_nonneg _) hCD
      let ζ : ℂ := starRingEnd ℂ φ.D / φ.D
      have hζ_norm : ‖ζ‖ = 1 := by
        dsimp only [ζ]; rw [norm_div, Complex.norm_conj, div_self hD_pos.ne']
      intro w hw
      rw [φ.ellipsoidLinear_mulVec_add_center_eq, norm_smul, norm_inv,
        Complex.norm_of_nonneg hΔ_pos.le, inv_mul_eq_div, div_le_one hΔ_pos]
      exact hbound (ζ • w) (by rwa [norm_smul, hζ_norm, one_mul])
    obtain ⟨lam, hlam_pos, hquad⟩ := exists_pos_affine_s_lemma hM_lt hclosed
    exact ⟨lam, hlam_pos, (quad_bound_iff_posSemidef_block _ _ lam).mp hquad⟩
  · rintro ⟨lam, hlam_pos, hpsd⟩ z hz
    have hquad := (quad_bound_iff_posSemidef_block _ _ lam).mpr hpsd
    let w : EuclideanSpace ℂ (Fin n) := (unitBallMobiusLFM φ.ballShift).apply z
    have hw : w ∈ Metric.ball 0 1 := mapsTo_ball_unitBallMobiusLFM hα hz
    rw [mem_ball_zero_iff] at hw ⊢
    rw [φ.apply_eq_ellipsoid_factorization hCD (Metric.ball_subset_closedBall hz)]
    have hspec := hquad w 1
    simp only [one_smul, norm_one, one_pow] at hspec
    have hlt : ‖WithLp.toLp 2 (φ.ellipsoidLinear *ᵥ w.ofLp) + φ.ellipsoidCenter‖ ^ 2 < 1 := by
      have : lam * (‖w‖ ^ 2 - 1) < 0 :=
        mul_neg_of_pos_of_neg hlam_pos (by nlinarith [norm_nonneg w])
      linarith
    nlinarith [norm_nonneg (WithLp.toLp 2 (φ.ellipsoidLinear *ᵥ w.ofLp) + φ.ellipsoidCenter)]

private lemma kreinForm_unitBallMobiusLFM {a : EuclideanSpace ℂ (Fin n)}
    (ha : a ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1) (v : Fin n ⊕ Unit → ℂ) :
    kreinForm ((unitBallMobiusLFM a).matrix *ᵥ v) = (1 - ‖a‖ ^ 2) * kreinForm v := by
  have h1 : (unitBallMobiusLFM a).matrixᴴ * kreinMatrix n * (unitBallMobiusLFM a).matrix =
      ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) • kreinMatrix n := by
    have hsq := unitBallMobiusLFM_matrix_mul_self a ha
    have hJmul : (unitBallMobiusLFM a).matrixᴴ * kreinMatrix n =
        kreinMatrix n * (unitBallMobiusLFM a).matrix := by
      have hAherm : (unitBallMobiusLFM a).Aᴴ = (unitBallMobiusLFM a).A := by
        ext i j
        simp only [unitBallMobiusLFM_def, Matrix.conjTranspose_apply, Matrix.neg_apply,
          Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.vecMulVec_apply,
          smul_eq_mul, star_neg, star_add, star_mul', Complex.star_def, Complex.conj_ofReal,
          Pi.star_apply, RingHomCompTriple.comp_apply, RingHom.id_apply]
        by_cases hij : j = i
        · subst hij; simp [mul_comm]
        · have hij' : i ≠ j := Ne.symm hij; simp [hij, hij', mul_comm]
      rw [LinearFractionalMap.matrix_def, kreinMatrix_def, Matrix.fromBlocks_conjTranspose,
        Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, hAherm]
      ext (i | ⟨⟩) (j | ⟨⟩) <;>
        simp [unitBallMobiusLFM_def, Matrix.conjTranspose_apply, Matrix.replicateCol_apply,
          Matrix.replicateRow_apply]
    rw [hJmul, Matrix.mul_assoc, hsq, Matrix.mul_smul, Matrix.mul_one]
  rw [kreinForm_def, kreinForm_def, Matrix.star_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_vecMul, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, h1,
    ← Matrix.dotProduct_mulVec, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- **Cowen–MacCluer Krein Contraction Characterization**: an invertible linear fractional map `φ`
is pole-free on $\mathbb{B}^n$ and maps $\mathbb{B}^n$ into itself if and only if there exists
$t > 0$ such that $t^2 [m_\phi v, m_\phi v]_J \le [v, v]_J$ for all $v \in \mathbb{C}^{n+1}$. -/
theorem LinearFractionalMap.selfMap_ball_iff_krein_contraction {φ : LinearFractionalMap n}
    (hφ : IsUnit φ.matrix) :
    (Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1 ⊆ φ.domain ∧
        Set.MapsTo φ.apply (Metric.ball 0 1) (Metric.ball 0 1)) ↔
      ∃ t : ℝ, 0 < t ∧ ∀ v : Fin n ⊕ Unit → ℂ,
        t ^ 2 * kreinForm (φ.matrix *ᵥ v) ≤ kreinForm v := by
  constructor
  · rintro ⟨_, hmap⟩
    have hCD : ‖φ.C‖ < ‖φ.D‖ := φ.norm_C_lt_norm_D_of_mapsTo_ball hφ hmap
    have hα := φ.ballShift_mem_ball hCD
    have hD_pos : 0 < ‖φ.D‖ := lt_of_le_of_lt (norm_nonneg _) hCD
    have hΔ_pos : 0 < ‖φ.D‖ ^ 2 - ‖φ.C‖ ^ 2 := by nlinarith [norm_nonneg φ.C]
    obtain ⟨lam, hlam_pos, hpsd⟩ :=
      (φ.selfMap_ball_iff_exists_posSemidef_block hφ hCD).mp hmap
    have hquad := (quad_bound_iff_posSemidef_block φ.ellipsoidLinear φ.ellipsoidCenter lam).mpr hpsd
    have hα_sub : 1 - ‖φ.ballShift‖ ^ 2 = (‖φ.D‖ ^ 2 - ‖φ.C‖ ^ 2) / ‖φ.D‖ ^ 2 := by
      have hnorm : ‖φ.ballShift‖ = ‖φ.C‖ / ‖φ.D‖ := by
        rw [LinearFractionalMap.ballShift_def, norm_smul, norm_neg, norm_inv, Complex.norm_conj,
          inv_mul_eq_div]
      rw [hnorm, div_pow]; field_simp [hD_pos.ne']
    let t : ℝ := (Real.sqrt (lam * (‖φ.D‖ ^ 2 - ‖φ.C‖ ^ 2)))⁻¹
    have ht_pos : 0 < t := inv_pos.mpr (Real.sqrt_pos.mpr (mul_pos hlam_pos hΔ_pos))
    have ht_sq : t ^ 2 = (lam * (‖φ.D‖ ^ 2 - ‖φ.C‖ ^ 2))⁻¹ := by
      dsimp only [t]; rw [inv_pow, Real.sq_sqrt (mul_pos hlam_pos hΔ_pos).le]
    refine ⟨t, ht_pos, fun v ↦ ?_⟩
    let Mα := (unitBallMobiusLFM φ.ballShift).matrix
    have hMα_sq : Mα * Mα = ((1 - ‖φ.ballShift‖ ^ 2 : ℝ) : ℂ) • 1 :=
      unitBallMobiusLFM_matrix_mul_self φ.ballShift hα
    let u : Fin n ⊕ Unit → ℂ := Mα *ᵥ v
    let w : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 (fun i ↦ u (Sum.inl i))
    let s : ℂ := u (Sum.inr ())
    have hu_eq : u = Sum.elim w.ofLp (fun _ ↦ s) := by ext (i | ⟨⟩) <;> rfl
    have hMαu : Mα *ᵥ u = ((1 - ‖φ.ballShift‖ ^ 2 : ℝ) : ℂ) • v := by
      dsimp only [u]; rw [Matrix.mulVec_mulVec, hMα_sq, Matrix.smul_mulVec, Matrix.one_mulVec]
    have hscale_krein : ∀ (γ : ℂ) (x : Fin n ⊕ Unit → ℂ),
        kreinForm (γ • x) = ‖γ‖ ^ 2 * kreinForm x := fun γ x ↦ by
      rw [kreinForm_def, kreinForm_def, Matrix.mulVec_smul, Pi.star_def]
      have hdot : (fun i ↦ star (γ * x i)) ⬝ᵥ γ • (kreinMatrix n *ᵥ x) =
          ((‖γ‖ ^ 2 : ℝ) : ℂ) * (star x ⬝ᵥ kreinMatrix n *ᵥ x) := by
        simp only [dotProduct, Pi.smul_apply, smul_eq_mul, star_mul', Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hγ : star γ * γ = ((‖γ‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
            Complex.ofReal_pow]
        calc star γ * star (x i) * (γ * (kreinMatrix n *ᵥ x) i) =
              (star γ * γ) * (star (x i) * (kreinMatrix n *ᵥ x) i) := by ring
          _ = ((‖γ‖ ^ 2 : ℝ) : ℂ) * (star (x i) * (kreinMatrix n *ᵥ x) i) := by rw [hγ]
      change ((fun i ↦ star (γ * x i)) ⬝ᵥ γ • (kreinMatrix n *ᵥ x)).re = _
      rw [hdot, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hLHS : kreinForm (φ.matrix *ᵥ (Mα *ᵥ u)) =
        ((‖φ.D‖ ^ 2 - ‖φ.C‖ ^ 2) ^ 2 / ‖φ.D‖ ^ 2) *
          (‖WithLp.toLp 2 (φ.ellipsoidLinear *ᵥ w.ofLp) + s • φ.ellipsoidCenter‖ ^ 2 -
            ‖s‖ ^ 2) := by
      rw [Matrix.mulVec_mulVec, φ.matrix_comp_unitBallMobiusLFM_ballShift hCD, Matrix.smul_mulVec,
        hscale_krein]
      have hcnorm : ‖((‖φ.D‖ ^ 2 - ‖φ.C‖ ^ 2 : ℝ) : ℂ) / starRingEnd ℂ φ.D‖ ^ 2 =
          (‖φ.D‖ ^ 2 - ‖φ.C‖ ^ 2) ^ 2 / ‖φ.D‖ ^ 2 := by
        rw [norm_div, Complex.norm_of_nonneg hΔ_pos.le, Complex.norm_conj, div_pow]
      have hblock_vec :
          Matrix.fromBlocks φ.ellipsoidLinear
            (Matrix.replicateCol Unit φ.ellipsoidCenter.ofLp)
            (0 : Matrix Unit (Fin n) ℂ) (1 : Matrix Unit Unit ℂ) *ᵥ u =
          Sum.elim (WithLp.toLp 2 (φ.ellipsoidLinear *ᵥ w.ofLp) + s • φ.ellipsoidCenter).ofLp
            (fun _ ↦ s) := by
        ext (i | ⟨⟩)
        · simp [hu_eq, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, mul_comm s]
        · simp [hu_eq, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
      rw [hcnorm, hblock_vec, kreinForm_sumElim]
    have hLHS2 : kreinForm (φ.matrix *ᵥ (Mα *ᵥ u)) =
        (1 - ‖φ.ballShift‖ ^ 2) ^ 2 * kreinForm (φ.matrix *ᵥ v) := by
      rw [hMαu, Matrix.mulVec_smul, hscale_krein,
        Complex.norm_of_nonneg (by rw [hα_sub]; exact div_nonneg hΔ_pos.le (sq_nonneg _))]
    have hu_krein : kreinForm u = (1 - ‖φ.ballShift‖ ^ 2) * kreinForm v :=
      kreinForm_unitBallMobiusLFM hα v
    have hu_sum : kreinForm u = ‖w‖ ^ 2 - ‖s‖ ^ 2 := by rw [hu_eq, kreinForm_sumElim]
    have hq := hquad w s
    rw [← hu_sum, hu_krein] at hq
    have h1_pos : 0 < 1 - ‖φ.ballShift‖ ^ 2 := by
      rw [hα_sub]; exact div_pos hΔ_pos (sq_pos_of_pos hD_pos)
    have hkey : (‖φ.D‖ ^ 2 - ‖φ.C‖ ^ 2) ^ 2 / ‖φ.D‖ ^ 2 *
        (‖WithLp.toLp 2 (φ.ellipsoidLinear *ᵥ w.ofLp) + s • φ.ellipsoidCenter‖ ^ 2 - ‖s‖ ^ 2) ≤
        ((‖φ.D‖ ^ 2 - ‖φ.C‖ ^ 2) ^ 2 / ‖φ.D‖ ^ 2) *
          (lam * ((1 - ‖φ.ballShift‖ ^ 2) * kreinForm v)) :=
      mul_le_mul_of_nonneg_left hq (div_nonneg (sq_nonneg _) (sq_nonneg _))
    rw [← hLHS, hLHS2] at hkey
    have hcoeff : (‖φ.D‖ ^ 2 - ‖φ.C‖ ^ 2) ^ 2 / ‖φ.D‖ ^ 2 * (lam * (1 - ‖φ.ballShift‖ ^ 2)) =
        (1 - ‖φ.ballShift‖ ^ 2) ^ 2 * (lam * (‖φ.D‖ ^ 2 - ‖φ.C‖ ^ 2)) := by
      rw [hα_sub]; field_simp [hD_pos.ne']
    have hcancel : kreinForm (φ.matrix *ᵥ v) ≤ lam * (‖φ.D‖ ^ 2 - ‖φ.C‖ ^ 2) * kreinForm v := by
      have hsq_pos : 0 < (1 - ‖φ.ballShift‖ ^ 2) ^ 2 := sq_pos_of_pos h1_pos
      have hkey' : (1 - ‖φ.ballShift‖ ^ 2) ^ 2 * kreinForm (φ.matrix *ᵥ v) ≤
          (1 - ‖φ.ballShift‖ ^ 2) ^ 2 * (lam * (‖φ.D‖ ^ 2 - ‖φ.C‖ ^ 2) * kreinForm v) := by
        calc (1 - ‖φ.ballShift‖ ^ 2) ^ 2 * kreinForm (φ.matrix *ᵥ v)
            ≤ ((‖φ.D‖ ^ 2 - ‖φ.C‖ ^ 2) ^ 2 / ‖φ.D‖ ^ 2) *
                (lam * ((1 - ‖φ.ballShift‖ ^ 2) * kreinForm v)) := hkey
          _ = ((‖φ.D‖ ^ 2 - ‖φ.C‖ ^ 2) ^ 2 / ‖φ.D‖ ^ 2 *
                (lam * (1 - ‖φ.ballShift‖ ^ 2))) * kreinForm v := by ring
          _ = (1 - ‖φ.ballShift‖ ^ 2) ^ 2 * (lam * (‖φ.D‖ ^ 2 - ‖φ.C‖ ^ 2) * kreinForm v) := by
              rw [hcoeff]; ring
      exact le_of_mul_le_mul_left hkey' hsq_pos
    rw [ht_sq]
    have hprod_pos : 0 < lam * (‖φ.D‖ ^ 2 - ‖φ.C‖ ^ 2) := mul_pos hlam_pos hΔ_pos
    calc (lam * (‖φ.D‖ ^ 2 - ‖φ.C‖ ^ 2))⁻¹ * kreinForm (φ.matrix *ᵥ v)
        ≤ (lam * (‖φ.D‖ ^ 2 - ‖φ.C‖ ^ 2))⁻¹ *
            (lam * (‖φ.D‖ ^ 2 - ‖φ.C‖ ^ 2) * kreinForm v) :=
          mul_le_mul_of_nonneg_left hcancel (inv_nonneg.mpr hprod_pos.le)
      _ = kreinForm v := by rw [← mul_assoc, inv_mul_cancel₀ hprod_pos.ne', one_mul]
  · rintro ⟨t, ht_pos, hkrein⟩
    have hstep : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1,
        ‖φ.num z‖ ^ 2 < ‖φ.denom z‖ ^ 2 := fun z hz ↦ by
      rw [mem_ball_zero_iff] at hz
      have hv := hkrein (Sum.elim z.ofLp (fun _ ↦ 1))
      have hmv : φ.matrix *ᵥ Sum.elim z.ofLp (fun _ ↦ 1) =
          Sum.elim (φ.num z).ofLp (fun _ ↦ φ.denom z) := by
        ext (i | ⟨⟩)
        · simp [LinearFractionalMap.matrix_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
        · simp [LinearFractionalMap.matrix_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
            PiLp.inner_apply, mul_comm]
      rw [hmv, kreinForm_sumElim, kreinForm_sumElim, norm_one, one_pow] at hv
      have hneg : ‖z‖ ^ 2 - 1 < 0 := by nlinarith [norm_nonneg z]
      have ht2 : 0 < t ^ 2 := sq_pos_of_pos ht_pos
      have hprod_neg : t ^ 2 * (‖φ.num z‖ ^ 2 - ‖φ.denom z‖ ^ 2) < 0 := lt_of_le_of_lt hv hneg
      nlinarith
    refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
    · rw [LinearFractionalMap.mem_domain_iff]
      have hlt := hstep z hz
      exact norm_ne_zero_iff.mp (by nlinarith [sq_nonneg ‖φ.num z‖, norm_nonneg (φ.denom z)])
    · have hlt := hstep z hz
      have hden_pos : 0 < ‖φ.denom z‖ := by
        nlinarith [sq_nonneg ‖φ.num z‖, norm_nonneg (φ.denom z)]
      rw [mem_ball_zero_iff, LinearFractionalMap.apply_def, norm_smul, norm_inv, inv_mul_eq_div,
        div_lt_one hden_pos]
      nlinarith [norm_nonneg (φ.num z)]

end KreinContraction

/-! ### Fixed Points and Boundary Contact via Brouwer's Theorem -/

namespace LinearFractionalMap

section FixedPoints

variable {n : ℕ}

/-- Every invertible linear fractional self-map of $\mathbb{B}^n$ extends continuously to
$\overline{\mathbb{B}^n}$ and has at least one fixed point in $\overline{\mathbb{B}^n}$. -/
theorem exists_fixedPoint_closedBall_of_mapsTo_ball {φ : LinearFractionalMap n}
    (hφ : IsUnit φ.matrix) (hmap : Set.MapsTo φ.apply (Metric.ball 0 1) (Metric.ball 0 1)) :
    ∃ z ∈ Metric.closedBall (0 : EuclideanSpace ℂ (Fin n)) 1, φ.apply z = z := by
  have hdom : Metric.closedBall (0 : EuclideanSpace ℂ (Fin n)) 1 ⊆ φ.domain :=
    φ.closedBall_subset_domain_of_mapsTo_ball hφ hmap
  have hcont : ContinuousOn φ.apply (Metric.closedBall 0 1) :=
    φ.continuousOn_apply_domain.mono hdom
  have hmaps_cl : Set.MapsTo φ.apply (Metric.closedBall 0 1) (Metric.closedBall 0 1) := by
    have hcl_ball : closure (Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1) =
        Metric.closedBall 0 1 := closure_ball 0 one_ne_zero
    have hcont' : ContinuousOn φ.apply (closure (Metric.ball 0 1)) := by rwa [hcl_ball]
    have hsub : φ.apply '' closure (Metric.ball 0 1) ⊆ Metric.closedBall 0 1 :=
      (hcont'.image_closure).trans <|
        (closure_mono hmap.image_subset).trans (by rw [hcl_ball])
    intro z hz
    rw [← hcl_ball] at hz
    exact hsub ⟨z, hz, rfl⟩
  let g : C(Metric.closedBall (0 : EuclideanSpace ℂ (Fin n)) 1,
      Metric.closedBall (0 : EuclideanSpace ℂ (Fin n)) 1) :=
    ⟨fun x ↦ ⟨φ.apply x.1, hmaps_cl x.2⟩,
      (continuousOn_iff_continuous_domRestrict.mp hcont).subtype_mk _⟩
  obtain ⟨y, hy⟩ :=
    TauCeti.brouwerFixedPoint_closedBall (0 : EuclideanSpace ℂ (Fin n)) zero_le_one g
  exact ⟨y.1, y.2, congrArg Subtype.val hy⟩

/-- If an invertible linear fractional self-map of $\mathbb{B}^n$ has no interior fixed point in
$\mathbb{B}^n$, then it has a fixed point on the unit sphere $\partial\mathbb{B}^n$ and attains
equality in the repaired self-map criterion. -/
theorem exists_boundary_fixedPoint_of_no_interior_fixedPoint {φ : LinearFractionalMap n}
    (hφ : IsUnit φ.matrix) (hmap : Set.MapsTo φ.apply (Metric.ball 0 1) (Metric.ball 0 1))
    (hno_int : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1, φ.apply z ≠ z) :
    (∃ z ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1, φ.apply z = z) ∧
      ∃ w : EuclideanSpace ℂ (Fin n), ‖w‖ = 1 ∧
        ‖φ.ellipsoidCenterNum + WithLp.toLp 2 (φ.ellipsoidLinearNum *ᵥ w.ofLp)‖ =
          ‖φ.D‖ ^ 2 - ‖φ.C‖ ^ 2 := by
  obtain ⟨z, hz_cl, hfix⟩ := φ.exists_fixedPoint_closedBall_of_mapsTo_ball hφ hmap
  have hz_not_ball : z ∉ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1 :=
    fun hb ↦ hno_int z hb hfix
  have hz_sph : z ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right] at hz_cl
    rw [Metric.mem_ball, dist_zero_right, not_lt] at hz_not_ball
    rw [Metric.mem_sphere, dist_zero_right]
    exact le_antisymm hz_cl hz_not_ball
  refine ⟨⟨z, hz_sph, hfix⟩, ?_⟩
  have hCD : ‖φ.C‖ < ‖φ.D‖ := φ.norm_C_lt_norm_D_of_mapsTo_ball hφ hmap
  have hα := φ.ballShift_mem_ball hCD
  have hΔ_pos : 0 < ‖φ.D‖ ^ 2 - ‖φ.C‖ ^ 2 := by nlinarith [norm_nonneg φ.C]
  have hD_pos : 0 < ‖φ.D‖ := lt_of_le_of_lt (norm_nonneg _) hCD
  let ζ : ℂ := starRingEnd ℂ φ.D / φ.D
  have hζ_norm : ‖ζ‖ = 1 := by
    dsimp only [ζ]; rw [norm_div, Complex.norm_conj, div_self hD_pos.ne']
  let u : EuclideanSpace ℂ (Fin n) := (unitBallMobiusLFM φ.ballShift).apply z
  have hu_norm : ‖u‖ = 1 := by
    have hu_eq : u = unitBallMobius φ.ballShift z :=
      unitBallMobiusLFM_apply_eq_unitBallMobius φ.ballShift hα z
    rw [hu_eq]
    exact mem_sphere_zero_iff_norm.mp
      (PaperLib.Complex.mapsTo_sphere_unitBallMobius hα hz_sph)
  refine ⟨ζ • u, by rw [norm_smul, hζ_norm, hu_norm, mul_one], ?_⟩
  have hfac := φ.apply_eq_ellipsoid_factorization hCD hz_cl
  rw [hfix, φ.ellipsoidLinear_mulVec_add_center_eq] at hfac
  have hnorm_z : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hz_sph
  have hnorm_eq : ‖z‖ =
      ‖φ.ellipsoidCenterNum + WithLp.toLp 2 (φ.ellipsoidLinearNum *ᵥ (ζ • u).ofLp)‖ /
        (‖φ.D‖ ^ 2 - ‖φ.C‖ ^ 2) := by
    rw [hfac, norm_smul, norm_inv, Complex.norm_of_nonneg hΔ_pos.le, inv_mul_eq_div]
  rw [hnorm_z] at hnorm_eq
  have := (div_eq_iff hΔ_pos.ne').mp hnorm_eq.symm
  linarith

/-- Conversely, if `φ` is pole-free on $\overline{\mathbb{B}^n}$ (`‖φ.C‖ < ‖φ.D‖`) and maps
$\overline{\mathbb{B}^n}$ into a closed ball of radius $r < 1$, then `φ` has an interior fixed
point in $\mathbb{B}^n$. -/
theorem exists_interior_fixedPoint_of_strict_bound {φ : LinearFractionalMap n}
    (hCD : ‖φ.C‖ < ‖φ.D‖) {r : ℝ} (hr : r < 1)
    (hbound : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℂ (Fin n)) 1, ‖φ.apply z‖ ≤ r) :
    ∃ z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1, φ.apply z = z := by
  have hdom : Metric.closedBall (0 : EuclideanSpace ℂ (Fin n)) 1 ⊆ φ.domain :=
    (φ.poleFree_closedBall_iff).mpr hCD
  have hcont : ContinuousOn φ.apply (Metric.closedBall 0 1) :=
    φ.continuousOn_apply_domain.mono hdom
  have hmaps : Set.MapsTo φ.apply (Metric.closedBall 0 1) (Metric.closedBall 0 1) := fun z hz ↦ by
    rw [mem_closedBall_zero_iff]
    exact (hbound z hz).trans hr.le
  let g : C(Metric.closedBall (0 : EuclideanSpace ℂ (Fin n)) 1,
      Metric.closedBall (0 : EuclideanSpace ℂ (Fin n)) 1) :=
    ⟨fun x ↦ ⟨φ.apply x.1, hmaps x.2⟩,
      (continuousOn_iff_continuous_domRestrict.mp hcont).subtype_mk _⟩
  obtain ⟨y, hy⟩ :=
    TauCeti.brouwerFixedPoint_closedBall (0 : EuclideanSpace ℂ (Fin n)) zero_le_one g
  have hfix : φ.apply y.1 = y.1 := congrArg Subtype.val hy
  refine ⟨y.1, ?_, hfix⟩
  rw [mem_ball_zero_iff, ← hfix]
  exact lt_of_le_of_lt (hbound y.1 y.2) hr

end FixedPoints

end LinearFractionalMap

end

end Papers.arxiv_2310_00787
