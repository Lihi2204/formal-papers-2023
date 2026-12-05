module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wolfdieter Lang, "Cantor's List of Real
   Algebraic Numbers of Heights 1 to 7", arXiv:2307.10645 (v1), https://arxiv.org/abs/2307.10645.
   Original paper copyright (c) 2023 Wolfdieter Lang, licensed under Creative Commons Attribution
   4.0 International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import Mathlib.NumberTheory.Real.GoldenRatio
public import Papers.arxiv_2307_10645.DegreeQuadratic

import TauCeti.Algebra.Polynomial.SpecificDegree

/-!
# Height-4 Quadratics and Upper Degree Bounds (Section 1, Remarks (d)(ii), (e), and (f))

Lean 4 formalization of the height-`4` golden-ratio example (`Φ(4, 2) = 8`) in Section 1,
Remark (d)(ii), and the upper degree bounds in Remarks (e) (`k = n`) and (f) (`k = n - 1`) of
Wolfdieter Lang, *Cantor's List of Real Algebraic Numbers of Heights 1 to 7* (`arXiv:2307.10645v1`,
`https://arxiv.org/abs/2307.10645`, `CantorAlgNr.tex`).

## Main declarations

* **Remark (d)(ii), `n = 4` example (`Φ(4, 2) = 8`)**:
  * `Papers.arxiv_2307_10645.quadCandPoly_one_one_one_pos_roots_eq_zero`,
    `Papers.arxiv_2307_10645.quadCandPoly_one_one_one_neg_roots`,
    `Papers.arxiv_2307_10645.cantorRealDegreeSet_four_two`,
    `Papers.arxiv_2307_10645.phiCount_four_two`.
* **Remark (e) (`k = n ≥ 1`, `K = 1`)**:
  * `Papers.arxiv_2307_10645.cantorPolySet_diag_of_two_le`,
    `Papers.arxiv_2307_10645.phiCount_diag_of_two_le`,
    `Papers.arxiv_2307_10645.natDegree_le_sub_one_of_cantorRealSet`.
* **Remark (f) (`k = n - 1`, `n ≥ 3`, `K = 2`)**:
  * `Papers.arxiv_2307_10645.X_pow_sub_one_eq_mul_geom_sum`,
    `Papers.arxiv_2307_10645.not_irreducible_X_pow_sub_one`,
    `Papers.arxiv_2307_10645.X_add_one_dvd_X_pow_add_one_of_even`,
    `Papers.arxiv_2307_10645.not_irreducible_X_pow_add_one_of_even`,
    `Papers.arxiv_2307_10645.roots_X_pow_add_one_of_even`,
    `Papers.arxiv_2307_10645.aeval_real_X_pow_add_one_ne_zero_of_odd`,
    `Papers.arxiv_2307_10645.aeval_complex_X_pow_add_one_eq_zero_of_odd`.
  * `Papers.arxiv_2307_10645.cantorRealDegreeSet_sub_one_of_three_le`,
    `Papers.arxiv_2307_10645.phiCount_sub_one_of_three_le`,
    `Papers.arxiv_2307_10645.natDegree_le_sub_two_of_cantorRealSet`.

## Source correspondence

From `CantorAlgNr.tex` (`arXiv:2307.10645v1`), Section 1:

* Remark (d)(ii) ($n = 4$ example with golden ratio $\varphi$ and $\Phi(4, 2) = 8$, lines 168--169):
  `Papers.arxiv_2307_10645.quadCandPoly_one_one_one_pos_roots_eq_zero`,
  `Papers.arxiv_2307_10645.quadCandPoly_one_one_one_neg_roots`,
  `Papers.arxiv_2307_10645.cantorRealDegreeSet_four_two`,
  `Papers.arxiv_2307_10645.phiCount_four_two`.
* Remark (e) ($k = n \ge 1$, $K = 1$, upper degree bound $k \le n - 1$ for $n \ge 2$,
  lines 171--172):
  `Papers.arxiv_2307_10645.cantorPolySet_diag_of_two_le`,
  `Papers.arxiv_2307_10645.phiCount_diag_of_two_le`,
  `Papers.arxiv_2307_10645.natDegree_le_sub_one_of_cantorRealSet`.
* Remark (f) ($k = n - 1$, $n \ge 3$, $K = 2$, upper degree bound $k \le n - 2$ for $n \ge 3$,
  lines 174--175):
  `Papers.arxiv_2307_10645.not_irreducible_X_pow_sub_one`,
  `Papers.arxiv_2307_10645.not_irreducible_X_pow_add_one_of_even`,
  `Papers.arxiv_2307_10645.aeval_real_X_pow_add_one_ne_zero_of_odd`,
  `Papers.arxiv_2307_10645.aeval_complex_X_pow_add_one_eq_zero_of_odd`,
  `Papers.arxiv_2307_10645.cantorRealDegreeSet_sub_one_of_three_le`,
  `Papers.arxiv_2307_10645.phiCount_sub_one_of_three_le`,
  `Papers.arxiv_2307_10645.natDegree_le_sub_two_of_cantorRealSet`.
-/

public section

namespace Papers.arxiv_2307_10645

open Polynomial

section Helpers

private lemma mem_roots_intCast_iff {P : ℤ[X]} (hP : P ≠ 0) {x : ℝ} :
    x ∈ (P.map (Int.castRingHom ℝ)).roots ↔ Polynomial.aeval x P = 0 := by
  rw [Polynomial.mem_roots ((Polynomial.map_ne_zero_iff (RingHom.injective_int _)).mpr hP),
    Polynomial.IsRoot.def, Polynomial.eval_map, ← algebraMap_int_eq, ← Polynomial.aeval_def]

private lemma not_irreducible_of_natDegree_eq_one_dvd {P Q : ℤ[X]}
    (hP : 2 ≤ P.natDegree) (hQ : Q.natDegree = 1) (hdvd : Q ∣ P) : ¬ Irreducible P := by
  intro hirr
  obtain ⟨R, hR⟩ := hdvd
  have hQ0 : Q ≠ 0 := Polynomial.ne_zero_of_natDegree_gt (n := 0) (by omega)
  have hP0 : P ≠ 0 := Polynomial.ne_zero_of_natDegree_gt (n := 0) (by omega)
  have hR0 : R ≠ 0 := right_ne_zero_of_mul (hR ▸ hP0)
  have hRdeg : R.natDegree = P.natDegree - 1 := by
    have := congrArg Polynomial.natDegree hR
    rw [Polynomial.natDegree_mul hQ0 hR0, hQ] at this
    omega
  rcases hirr.isUnit_or_isUnit hR with hu | hu <;>
    have := Polynomial.natDegree_eq_zero_of_isUnit hu <;> omega

private lemma not_irreducible_of_coeff_zero_eq_zero {P : ℤ[X]} (hdeg : 2 ≤ P.natDegree)
    (hc0 : P.coeff 0 = 0) : ¬ Irreducible P :=
  not_irreducible_of_natDegree_eq_one_dvd hdeg Polynomial.natDegree_X (Polynomial.X_dvd_iff.mpr hc0)

end Helpers

section HeightFourQuadratic

/-- Remark (d)(ii), `n = 4` example: for the composition `[1, 1, 1]` with `s₂ = 1`, the
discriminant is `-3` and there are no real roots. -/
theorem quadCandPoly_one_one_one_pos_roots_eq_zero {s₁ : ℤ} (hs₁ : s₁ ∈ ({1, -1} : Set ℤ)) :
    quadDiscrim 1 1 1 1 = -3 ∧
      ((quadCandPoly 1 1 1 s₁ 1).map (Int.castRingHom ℝ)).roots = 0 := by
  have hd : quadDiscrim 1 1 1 1 = -3 := by rw [quadDiscrim_def]; norm_num
  exact ⟨hd, quadCandPoly_roots_eq_zero_of_discrim_neg le_rfl hs₁ (by omega)⟩

/-- Remark (d)(ii), `n = 4` example: for the composition `[1, 1, 1]` with `s₂ = -1`, the
signed triples `[1, +1, -1]` and `[1, -1, -1]` have real root multisets `{-φ, φ - 1}` and
`{-(φ - 1), φ}`. -/
theorem quadCandPoly_one_one_one_neg_roots :
    ((quadCandPoly 1 1 1 1 (-1)).map (Int.castRingHom ℝ)).roots =
        {-Real.goldenRatio, Real.goldenRatio - 1} ∧
      ((quadCandPoly 1 1 1 (-1) (-1)).map (Int.castRingHom ℝ)).roots =
        {-(Real.goldenRatio - 1), Real.goldenRatio} := by
  have hd : quadDiscrim 1 1 1 (-1) = 5 := by rw [quadDiscrim_def]; norm_num
  have h1 := quadCandPoly_roots_eq_of_discrim_pos (q := 1) (a₁ := 1) (N := 1) (s₁ := 1) (s₂ := -1)
    le_rfl (by simp) (by omega : 0 < quadDiscrim 1 1 1 (-1))
  have h2 := quadCandPoly_roots_eq_of_discrim_pos (q := 1) (a₁ := 1) (N := 1) (s₁ := -1) (s₂ := -1)
    le_rfl (by simp) (by omega : 0 < quadDiscrim 1 1 1 (-1))
  rw [hd] at h1 h2
  constructor
  · rw [h1]
    have hx1 : -(1 / (2 * ((1 : ℕ) : ℝ))) * (((1 : ℤ) * (1 : ℕ) : ℤ) + Real.sqrt (5 : ℤ)) =
        -Real.goldenRatio := by rw [Real.goldenRatio]; push_cast; ring
    have hx2 : -(1 / (2 * ((1 : ℕ) : ℝ))) * (((1 : ℤ) * (1 : ℕ) : ℤ) - Real.sqrt (5 : ℤ)) =
        Real.goldenRatio - 1 := by rw [Real.goldenRatio]; push_cast; ring
    rw [hx1, hx2]
  · rw [h2]
    have hx1 : -(1 / (2 * ((1 : ℕ) : ℝ))) * (((-1 : ℤ) * (1 : ℕ) : ℤ) + Real.sqrt (5 : ℤ)) =
        -(Real.goldenRatio - 1) := by rw [Real.goldenRatio]; push_cast; ring
    have hx2 : -(1 / (2 * ((1 : ℕ) : ℝ))) * (((-1 : ℤ) * (1 : ℕ) : ℤ) - Real.sqrt (5 : ℤ)) =
        Real.goldenRatio := by rw [Real.goldenRatio]; push_cast; ring
    rw [hx1, hx2]

private lemma quadCandPoly_one_one_one_neg_mem {s₁ : ℤ} (hs₁ : s₁ ∈ ({1, -1} : Set ℤ)) :
    quadCandPoly 1 1 1 s₁ (-1) ∈ cantorPolySet 4 2 := by
  have hnot5 : ¬ ∃ c : ℤ, 0 ≤ c ∧ quadDiscrim 1 1 1 (-1) = c ^ 2 := by
    rintro ⟨c, hc0, hc5⟩
    rw [quadDiscrim_def] at hc5; norm_num at hc5
    have hc3 : c < 3 := by nlinarith
    interval_cases c <;> omega
  have hprim : (quadCandPoly 1 1 1 s₁ (-1)).IsPrimitive := by
    rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
    intro r hr
    rw [Polynomial.C_dvd_iff_dvd_coeff] at hr
    have hcoeff2 : (quadCandPoly 1 1 1 s₁ (-1)).coeff 2 = 1 := by
      rw [quadCandPoly_def, Polynomial.coeff_add, Polynomial.coeff_add,
        Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
      norm_num
    exact isUnit_of_dvd_one (hcoeff2 ▸ hr 2)
  have hirr : Irreducible (quadCandPoly 1 1 1 s₁ (-1)) := by
    by_contra hred
    exact hnot5 ((quadCandPoly_not_irreducible_iff_of_discrim_pos le_rfl hs₁
      (by rw [quadDiscrim_def]; norm_num) hprim).mp hred)
  have hdeg : (quadCandPoly 1 1 1 s₁ (-1)).natDegree = 2 := by
    rw [quadCandPoly_def]; exact Polynomial.natDegree_quadratic one_ne_zero
  rw [mem_cantorPolySet]
  refine ⟨hprim, ?_, hirr, hdeg, ?_⟩
  · have hlc : (quadCandPoly 1 1 1 s₁ (-1)).leadingCoeff = 1 := by
      have : quadCandPoly 1 1 1 s₁ (-1) = C (1 : ℤ) * X ^ 2 + C (s₁ * 1) * X + C (-1) := by
        simp [quadCandPoly_def]
      rw [this, Polynomial.leadingCoeff_quadratic one_ne_zero]
    omega
  · rw [cantorHeightPoly_def, hdeg, cantorK_def, hdeg, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one, quadCandPoly_def]
    rcases hs₁ with rfl | rfl <;>
      simp [Polynomial.coeff_one, Polynomial.coeff_X]

private lemma mem_cantorPolySet_four_two_cases {P : ℤ[X]} (hP : P ∈ cantorPolySet 4 2) :
    P = C 2 * X ^ 2 + 1 ∨ P = C 2 * X ^ 2 - 1 ∨ P = X ^ 2 + 2 ∨ P = X ^ 2 - 2 ∨
      P = quadCandPoly 1 1 1 1 1 ∨ P = quadCandPoly 1 1 1 (-1) 1 ∨
      P = quadCandPoly 1 1 1 1 (-1) ∨ P = quadCandPoly 1 1 1 (-1) (-1) := by
  rw [mem_cantorPolySet] at hP
  obtain ⟨_, hlc, hirr, hdeg, hht⟩ := hP
  have hk : cantorK P = 3 := by rw [cantorHeightPoly_def] at hht; omega
  have hc2_pos : 0 < P.coeff 2 := by simpa [Polynomial.leadingCoeff, hdeg] using hlc
  have hc0_ne : P.coeff 0 ≠ 0 := fun h0 ↦
    not_irreducible_of_coeff_zero_eq_zero (by omega) h0 hirr
  have hsum : (P.coeff 2).natAbs + (P.coeff 1).natAbs + (P.coeff 0).natAbs = 3 := by
    rw [cantorK_def, hdeg, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      at hk
    omega
  have hPeq : P = C (P.coeff 2) * X ^ 2 + C (P.coeff 1) * X + C (P.coeff 0) :=
    Polynomial.eq_quadratic_of_degree_le_two (Polynomial.degree_le_of_natDegree_le hdeg.le)
  have hcases : (P.coeff 2 = 2 ∧ P.coeff 1 = 0 ∧ (P.coeff 0 = 1 ∨ P.coeff 0 = -1)) ∨
      (P.coeff 2 = 1 ∧ P.coeff 1 = 0 ∧ (P.coeff 0 = 2 ∨ P.coeff 0 = -2)) ∨
      (P.coeff 2 = 1 ∧ (P.coeff 1 = 1 ∨ P.coeff 1 = -1) ∧
        (P.coeff 0 = 1 ∨ P.coeff 0 = -1)) := by omega
  rcases hcases with ⟨h2, h1, h0 | h0⟩ | ⟨h2, h1, h0 | h0⟩ | ⟨h2, h1 | h1, h0 | h0⟩
  · left; rw [hPeq, h2, h1, h0]; simp
  · right; left; rw [hPeq, h2, h1, h0]; simp [sub_eq_add_neg]
  · right; right; left; rw [hPeq, h2, h1, h0]; simp
  · right; right; right; left; rw [hPeq, h2, h1, h0]; simp [sub_eq_add_neg]
  · right; right; right; right; left; rw [hPeq, h2, h1, h0, quadCandPoly_def]; simp
  · right; right; right; right; right; right; left
    rw [hPeq, h2, h1, h0, quadCandPoly_def]; simp
  · right; right; right; right; right; left
    rw [hPeq, h2, h1, h0, quadCandPoly_def]; simp
  · right; right; right; right; right; right; right
    rw [hPeq, h2, h1, h0, quadCandPoly_def]; simp

private lemma roots_two_X_sq_sub_one :
    ((C (2 : ℤ) * X ^ 2 - 1).map (Int.castRingHom ℝ)).roots =
      {-(Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹} := by
  have hmap : (C (2 : ℤ) * X ^ 2 - 1).map (Int.castRingHom ℝ) =
      C (2 : ℝ) * X ^ 2 + C 0 * X + C (-1 : ℝ) := by
    rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
      Polynomial.map_X, Polynomial.map_one]
    simp [sub_eq_add_neg]
  rw [hmap, Polynomial.roots_quadratic_eq_pair_iff_of_ne_zero' (by norm_num)]
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hne : Real.sqrt 2 ≠ 0 := by positivity
  exact ⟨by ring, by field_simp; nlinarith⟩

private lemma roots_X_sq_sub_two :
    ((X ^ 2 - 2 : ℤ[X]).map (Int.castRingHom ℝ)).roots = {-Real.sqrt 2, Real.sqrt 2} := by
  have hmap : (X ^ 2 - 2 : ℤ[X]).map (Int.castRingHom ℝ) =
      C (1 : ℝ) * X ^ 2 + C 0 * X + C (-2 : ℝ) := by
    rw [← C_ofNat (n := 2), Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_C]
    simp [sub_eq_add_neg]
  rw [hmap, Polynomial.roots_quadratic_eq_pair_iff_of_ne_zero' (by norm_num)]
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  exact ⟨by ring, by linarith⟩

private lemma four_two_chain_lt :
    -Real.goldenRatio < -Real.sqrt 2 ∧ -Real.sqrt 2 < -(Real.sqrt 2)⁻¹ ∧
      -(Real.sqrt 2)⁻¹ < -(Real.goldenRatio - 1) ∧ -(Real.goldenRatio - 1) < Real.goldenRatio - 1 ∧
      Real.goldenRatio - 1 < (Real.sqrt 2)⁻¹ ∧ (Real.sqrt 2)⁻¹ < Real.sqrt 2 ∧
      Real.sqrt 2 < Real.goldenRatio := by
  have h1_lt_s2 : 1 < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h1_lt_s5 : 1 < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs2_pos : 0 < Real.sqrt 2 := by positivity
  have hs2_lt_phi : Real.sqrt 2 < Real.goldenRatio := by rw [Real.goldenRatio]; nlinarith
  have hinv_mul : (Real.sqrt 2)⁻¹ * Real.sqrt 2 = 1 := inv_mul_cancel₀ hs2_pos.ne'
  have hphi_sub_lt_inv : Real.goldenRatio - 1 < (Real.sqrt 2)⁻¹ := by
    have hmul : (Real.goldenRatio - 1) * Real.sqrt 2 < 1 := by
      have h2 : (Real.sqrt 5 - 1) ^ 2 * 2 < 4 := by nlinarith
      have hpos : 0 < (Real.sqrt 5 - 1) * Real.sqrt 2 := by positivity
      have hlt : (Real.sqrt 5 - 1) * Real.sqrt 2 < 2 := by nlinarith
      rw [Real.goldenRatio]; linarith
    exact lt_of_mul_lt_mul_right (hmul.trans_eq hinv_mul.symm) hs2_pos.le
  have hinv_lt_s2 : (Real.sqrt 2)⁻¹ < Real.sqrt 2 :=
    lt_of_mul_lt_mul_right (hinv_mul.symm ▸ by nlinarith : (Real.sqrt 2)⁻¹ * Real.sqrt 2 <
      Real.sqrt 2 * Real.sqrt 2) hs2_pos.le
  have hphi_sub_pos : 0 < Real.goldenRatio - 1 := sub_pos.mpr Real.one_lt_goldenRatio
  exact ⟨by linarith, by linarith, by linarith, by linarith, hphi_sub_lt_inv, hinv_lt_s2,
    hs2_lt_phi⟩

/-- The `8` real algebraic numbers of height `4` and degree `2` (combining Remarks (d)(i) and
(d)(ii)). -/
theorem cantorRealDegreeSet_four_two :
    cantorRealDegreeSet 4 2 =
      {-Real.goldenRatio, -Real.sqrt 2, -(Real.sqrt 2)⁻¹, -(Real.goldenRatio - 1),
        Real.goldenRatio - 1, (Real.sqrt 2)⁻¹, Real.sqrt 2, Real.goldenRatio} := by
  have hnot2 : ¬ IsSquare (2 : ℕ) := by
    rintro ⟨c, hc⟩
    have hc2 : c < 2 := by nlinarith
    interval_cases c <;> omega
  have hmem_2x2 : C (2 : ℤ) * X ^ 2 - 1 ∈ cantorPolySet 4 2 :=
    mem_cantorPolySet_quad_sub 2 1 4 (by omega) rfl (Nat.coprime_one_right _)
      (fun ⟨h, _⟩ ↦ hnot2 h) (by simp)
  have hmem_x2 : (X ^ 2 - 2 : ℤ[X]) ∈ cantorPolySet 4 2 :=
    mem_cantorPolySet_quad_sub 1 2 4 one_pos rfl (Nat.coprime_one_left _)
      (fun ⟨_, h⟩ ↦ hnot2 h) (by simp)
  have hmem_pos_phi : quadCandPoly 1 1 1 1 (-1) ∈ cantorPolySet 4 2 :=
    quadCandPoly_one_one_one_neg_mem (by simp)
  have hmem_neg_phi : quadCandPoly 1 1 1 (-1) (-1) ∈ cantorPolySet 4 2 :=
    quadCandPoly_one_one_one_neg_mem (by simp)
  have hr_2x2 := roots_two_X_sq_sub_one
  have hr_x2 := roots_X_sq_sub_two
  obtain ⟨hr_p, hr_m⟩ := quadCandPoly_one_one_one_neg_roots
  have hr_2x2_p : ((C (2 : ℤ) * X ^ 2 + 1).map (Int.castRingHom ℝ)).roots = 0 := by
    simpa using roots_C_mul_X_sq_add_C_eq_zero (a := 2) (b := 1) (by omega) one_pos
  have hr_x2_p : ((X ^ 2 + 2 : ℤ[X]).map (Int.castRingHom ℝ)).roots = 0 := by
    simpa using roots_C_mul_X_sq_add_C_eq_zero (a := 1) (b := 2) one_pos (by omega)
  have hr_c1 := (quadCandPoly_one_one_one_pos_roots_eq_zero (s₁ := 1) (by simp)).2
  have hr_c2 := (quadCandPoly_one_one_one_pos_roots_eq_zero (s₁ := -1) (by simp)).2
  rw [cantorRealDegreeSet_eq_biUnion_roots]
  ext x
  simp only [Set.mem_iUnion, Finset.mem_coe, Multiset.mem_toFinset, exists_prop,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨P, hP, hx⟩
    rcases mem_cantorPolySet_four_two_cases hP with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hr_2x2_p] at hx; simp at hx
    · rw [hr_2x2] at hx
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
      tauto
    · rw [hr_x2_p] at hx; simp at hx
    · rw [hr_x2] at hx
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
      tauto
    · rw [hr_c1] at hx; simp at hx
    · rw [hr_c2] at hx; simp at hx
    · rw [hr_p] at hx
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
      tauto
    · rw [hr_m] at hx
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
      tauto
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨quadCandPoly 1 1 1 1 (-1), hmem_pos_phi, by rw [hr_p]; simp⟩
    · exact ⟨X ^ 2 - 2, hmem_x2, by rw [hr_x2]; simp⟩
    · exact ⟨C 2 * X ^ 2 - 1, hmem_2x2, by rw [hr_2x2]; simp⟩
    · exact ⟨quadCandPoly 1 1 1 (-1) (-1), hmem_neg_phi, by rw [hr_m]; simp⟩
    · exact ⟨quadCandPoly 1 1 1 1 (-1), hmem_pos_phi, by rw [hr_p]; simp⟩
    · exact ⟨C 2 * X ^ 2 - 1, hmem_2x2, by rw [hr_2x2]; simp⟩
    · exact ⟨X ^ 2 - 2, hmem_x2, by rw [hr_x2]; simp⟩
    · exact ⟨quadCandPoly 1 1 1 (-1) (-1), hmem_neg_phi, by rw [hr_m]; simp⟩

private lemma ncard_eight_of_lt {a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ : ℝ}
    (h1 : a₁ < a₂) (h2 : a₂ < a₃) (h3 : a₃ < a₄) (h4 : a₄ < a₅)
    (h5 : a₅ < a₆) (h6 : a₆ < a₇) (h7 : a₇ < a₈) :
    ({a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈} : Set ℝ).ncard = 8 := by
  rw [Set.ncard_insert_of_notMem (by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> linarith),
    Set.ncard_insert_of_notMem (by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> linarith),
    Set.ncard_insert_of_notMem (by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        rintro (rfl | rfl | rfl | rfl | rfl) <;> linarith),
    Set.ncard_insert_of_notMem (by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        rintro (rfl | rfl | rfl | rfl) <;> linarith),
    Set.ncard_insert_of_notMem (by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        rintro (rfl | rfl | rfl) <;> linarith),
    Set.ncard_insert_of_notMem (by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        rintro (rfl | rfl) <;> linarith),
    Set.ncard_pair (by linarith)]

/-- The count `Φ(4, 2) = 8` (Remark (d)(ii)). -/
theorem phiCount_four_two : phiCount 4 2 = 8 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := four_two_chain_lt
  rw [phiCount_def, cantorRealDegreeSet_four_two]
  exact ncard_eight_of_lt h1 h2 h3 h4 h5 h6 h7

end HeightFourQuadratic

section RemarkE

/-- For `2 ≤ n`, the diagonal polynomial set `cantorPolySet n n` is empty because `K = 1` forces
`P = X^n`, which is reducible (Remark (e)). -/
theorem cantorPolySet_diag_of_two_le {n : ℕ} (hn : 2 ≤ n) : cantorPolySet n n = ∅ := by
  ext P
  simp only [mem_cantorPolySet, Set.mem_empty_iff_false, iff_false, not_and]
  intro _ hlc hirr hdeg hht
  have hk : cantorK P = 1 := by rw [cantorHeightPoly_def] at hht; omega
  have hsum : (∑ j ∈ Finset.range n, |P.coeff j|) + P.leadingCoeff = 1 := by
    have hk_eq := cantorK_eq_sum_range_add_leadingCoeff hlc.le
    rw [hdeg, hk] at hk_eq
    exact hk_eq.symm
  have hnonneg : 0 ≤ ∑ j ∈ Finset.range n, |P.coeff j| :=
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hsum0 : ∑ j ∈ Finset.range n, |P.coeff j| = 0 := by omega
  have hc0 : P.coeff 0 = 0 := by
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ abs_nonneg _)).mp hsum0 0
      (Finset.mem_range.mpr (by omega))
    exact abs_eq_zero.mp h0
  exact not_irreducible_of_coeff_zero_eq_zero (by omega) hc0 hirr

/-- For `2 ≤ n`, `Φ(n, n) = 0` (Remark (e)). -/
theorem phiCount_diag_of_two_le {n : ℕ} (hn : 2 ≤ n) : phiCount n n = 0 := by
  rw [phiCount_def, cantorRealDegreeSet_eq_biUnion_roots, cantorPolySet_diag_of_two_le hn]
  simp

/-- For `2 ≤ n`, every real algebraic number of Cantor height `n` has degree between `1` and
`n - 1` over `ℚ` (Remark (e)). -/
theorem natDegree_le_sub_one_of_cantorRealSet {n : ℕ} (hn : 2 ≤ n) {x : ℝ}
    (hx : x ∈ cantorRealSet n) :
    1 ≤ (minpoly ℚ x).natDegree ∧ (minpoly ℚ x).natDegree ≤ n - 1 := by
  rw [mem_cantorRealSet] at hx
  obtain ⟨hx_alg, hx_ht⟩ := hx
  have hpos : 1 ≤ (minpoly ℚ x).natDegree := minpoly.natDegree_pos hx_alg.isIntegral
  have hle : (minpoly ℚ x).natDegree ≤ n := by
    rw [← hx_ht, cantorHeight_of_isAlgebraic hx_alg, ← TauCeti.natDegree_primitiveMinpoly]
    exact natDegree_le_cantorHeightPoly _
  refine ⟨hpos, ?_⟩
  by_contra! hgt
  have hdeg_eq : (minpoly ℚ x).natDegree = n := by omega
  have hmem : x ∈ cantorRealDegreeSet n n := by
    rw [mem_cantorRealDegreeSet]
    exact ⟨hx_alg, hx_ht, hdeg_eq⟩
  rw [cantorRealDegreeSet_eq_biUnion_roots, cantorPolySet_diag_of_two_le hn] at hmem
  simp at hmem

end RemarkE

section RemarkF

/-- Geometric sum factorization `X^(n - 1) - 1 = (X - 1) * ∑_{j < n - 1} X^j` (Remark (f)). -/
theorem X_pow_sub_one_eq_mul_geom_sum (n : ℕ) :
    (X ^ (n - 1) - 1 : ℤ[X]) = (X - 1) * ∑ j ∈ Finset.range (n - 1), X ^ j :=
  (mul_geom_sum (X : ℤ[X]) (n - 1)).symm

/-- For `3 ≤ n`, `X^(n - 1) - 1` is reducible over `ℤ` (Remark (f)). -/
theorem not_irreducible_X_pow_sub_one {n : ℕ} (hn : 3 ≤ n) :
    ¬ Irreducible (X ^ (n - 1) - 1 : ℤ[X]) := by
  have hdegP : (X ^ (n - 1) - 1 : ℤ[X]).natDegree = n - 1 := by
    rw [← C_1, show (X ^ (n - 1) - C 1 : ℤ[X]) = X ^ (n - 1) + C (-1) by simp [sub_eq_add_neg]]
    compute_degree!
    omega
  exact not_irreducible_of_natDegree_eq_one_dvd (by omega)
    (by rw [← C_1, Polynomial.natDegree_X_sub_C])
    ⟨∑ j ∈ Finset.range (n - 1), X ^ j, X_pow_sub_one_eq_mul_geom_sum n⟩

/-- For even `n ≥ 1`, `X + 1` divides `X^(n - 1) + 1` in `ℤ[X]` (Remark (f)). -/
theorem X_add_one_dvd_X_pow_add_one_of_even {n : ℕ} (he : Even n) (hn : 1 ≤ n) :
    (X + 1 : ℤ[X]) ∣ (X ^ (n - 1) + 1 : ℤ[X]) := by
  have hodd : Odd (n - 1) := by
    rcases he with ⟨k, hk⟩
    exact ⟨k - 1, by omega⟩
  simpa using hodd.add_dvd_pow_add_pow (X : ℤ[X]) 1

/-- For even `n ≥ 3`, `X^(n - 1) + 1` is reducible over `ℤ` (Remark (f)). -/
theorem not_irreducible_X_pow_add_one_of_even {n : ℕ} (he : Even n) (hn : 3 ≤ n) :
    ¬ Irreducible (X ^ (n - 1) + 1 : ℤ[X]) := by
  have hdegP : (X ^ (n - 1) + 1 : ℤ[X]).natDegree = n - 1 := by
    rw [← C_1]
    compute_degree!
    omega
  have hdegQ : (X + 1 : ℤ[X]).natDegree = 1 := by compute_degree!
  exact not_irreducible_of_natDegree_eq_one_dvd (by omega) hdegQ
    (X_add_one_dvd_X_pow_add_one_of_even he (by omega))

/-- For even `n ≥ 1`, the real roots of `X^(n - 1) + 1` are the negations of the real roots of
`X^(n - 1) - 1` (Remark (f)). -/
theorem roots_X_pow_add_one_of_even {n : ℕ} (he : Even n) (hn : 1 ≤ n) :
    (X ^ (n - 1) + 1 : ℝ[X]).roots = (X ^ (n - 1) - 1 : ℝ[X]).roots.map Neg.neg ∧
      ∀ x : ℝ, Polynomial.aeval x (X ^ (n - 1) + 1 : ℤ[X]) = 0 ↔
        Polynomial.aeval (-x) (X ^ (n - 1) - 1 : ℤ[X]) = 0 := by
  have hodd : Odd (n - 1) := by
    rcases he with ⟨k, hk⟩
    exact ⟨k - 1, by omega⟩
  have hcomp : (X ^ (n - 1) - 1 : ℝ[X]).comp (-X) = -(X ^ (n - 1) + 1) := by
    simp only [Polynomial.sub_comp, Polynomial.pow_comp, Polynomial.X_comp, Polynomial.one_comp,
      hodd.neg_pow]
    ring
  constructor
  · have hrc := Polynomial.roots_comp_neg_X (X ^ (n - 1) - 1 : ℝ[X])
    rw [hcomp, Polynomial.roots_neg] at hrc
    rw [← hrc]
  · intro x
    simp only [map_add, map_sub, map_pow, map_one, aeval_X, hodd.neg_pow]
    constructor <;> intro h <;> linarith

/-- For odd `n = 2q + 1`, `X^(n - 1) + 1` has no real roots (Remark (f)). -/
theorem aeval_real_X_pow_add_one_ne_zero_of_odd {n q : ℕ} (hn : n = 2 * q + 1) (x : ℝ) :
    Polynomial.aeval x (X ^ (n - 1) + 1 : ℤ[X]) ≠ 0 := by
  have hsub : n - 1 = 2 * q := by omega
  rw [hsub]
  simp only [map_add, map_pow, map_one, aeval_X, mul_comm 2 q, pow_mul]
  positivity

/-- For odd `n = 2q + 1`, any complex root `z` of `X^(n - 1) + 1` satisfies `z^q = i` or
`z^q = -i` (Remark (f)). -/
theorem aeval_complex_X_pow_add_one_eq_zero_of_odd {n q : ℕ} (hn : n = 2 * q + 1) {z : ℂ}
    (hz : Polynomial.aeval z (X ^ (n - 1) + 1 : ℤ[X]) = 0) :
    z ^ q = Complex.I ∨ z ^ q = -Complex.I := by
  have hsub : n - 1 = 2 * q := by omega
  rw [hsub] at hz
  simp only [map_add, map_pow, map_one, aeval_X, mul_comm 2 q, pow_mul] at hz
  have hfac : (z ^ q - Complex.I) * (z ^ q + Complex.I) = 0 := by
    calc (z ^ q - Complex.I) * (z ^ q + Complex.I) = (z ^ q) ^ 2 - Complex.I ^ 2 := by ring
      _ = (z ^ q) ^ 2 + 1 := by rw [Complex.I_sq]; ring
      _ = 0 := hz
  rcases mul_eq_zero.mp hfac with h | h
  · exact Or.inl (sub_eq_zero.mp h)
  · exact Or.inr (add_eq_zero_iff_eq_neg.mp h)

private lemma mem_cantorPolySet_sub_one_cases {n : ℕ} (hn : 3 ≤ n) {P : ℤ[X]}
    (hP : P ∈ cantorPolySet n (n - 1)) :
    P = X ^ (n - 1) + 1 ∨ P = X ^ (n - 1) - 1 := by
  rw [mem_cantorPolySet] at hP
  obtain ⟨_, hlc, hirr, hdeg, hht⟩ := hP
  have hk : cantorK P = 2 := by rw [cantorHeightPoly_def] at hht; omega
  have hsum : (∑ j ∈ Finset.range (n - 1), |P.coeff j|) + P.leadingCoeff = 2 := by
    have hk_eq := cantorK_eq_sum_range_add_leadingCoeff hlc.le
    rw [hdeg, hk] at hk_eq
    exact hk_eq.symm
  have hc0_ne : P.coeff 0 ≠ 0 := fun h0 ↦
    not_irreducible_of_coeff_zero_eq_zero (by omega) h0 hirr
  have hc0_pos : 1 ≤ |P.coeff 0| := by
    have := abs_pos.mpr hc0_ne
    omega
  have hc0_le : |P.coeff 0| ≤ ∑ j ∈ Finset.range (n - 1), |P.coeff j| :=
    Finset.single_le_sum (f := fun j ↦ |P.coeff j|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_range.mpr (by omega))
  have hlc_one : P.leadingCoeff = 1 := by omega
  have hsum_one : ∑ j ∈ Finset.range (n - 1), |P.coeff j| = 1 := by omega
  have hc0_abs : |P.coeff 0| = 1 := by omega
  have hother : ∀ j ∈ Finset.range (n - 1), j ≠ 0 → P.coeff j = 0 := by
    intro j hj hj0
    have hsub : ({0, j} : Finset ℕ) ⊆ Finset.range (n - 1) := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl
      · exact Finset.mem_range.mpr (by omega)
      · exact hj
    have hs := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun i _ _ ↦ abs_nonneg (P.coeff i))
    rw [Finset.sum_pair hj0.symm] at hs
    have hnn : 0 ≤ |P.coeff j| := abs_nonneg _
    exact abs_eq_zero.mp (by omega)
  have hP_sum : P = X ^ (n - 1) + C (P.coeff 0) := by
    ext k
    rcases lt_trichotomy k (n - 1) with hk_lt | rfl | hk_gt
    · by_cases hk0 : k = 0
      · subst hk0
        rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C,
          ite_eq_right (by omega), ite_eq_left rfl, zero_add]
      · rw [hother k (Finset.mem_range.mpr hk_lt) hk0, Polynomial.coeff_add,
          Polynomial.coeff_X_pow, Polynomial.coeff_C, ite_eq_right hk_lt.ne,
          ite_eq_right hk0, add_zero]
    · have hc_lc : P.coeff (n - 1) = 1 := by
        rw [← hdeg, Polynomial.coeff_natDegree, hlc_one]
      rw [hc_lc, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C,
        ite_eq_left rfl, ite_eq_right (by omega), add_zero]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), Polynomial.coeff_add,
        Polynomial.coeff_X_pow, Polynomial.coeff_C, ite_eq_right hk_gt.ne',
        ite_eq_right (by omega), add_zero]
  rcases abs_eq (zero_le_one' ℤ) |>.mp hc0_abs with hc0 | hc0
  · left; rw [hP_sum, hc0, C_1]
  · right; rw [hP_sum, hc0, map_neg, C_1, sub_eq_add_neg]

/-- For `3 ≤ n`, no real algebraic number of Cantor height `n` has degree `n - 1` (Remark (f)). -/
theorem cantorRealDegreeSet_sub_one_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    cantorRealDegreeSet n (n - 1) = ∅ := by
  rw [cantorRealDegreeSet_eq_biUnion_roots]
  ext x
  simp only [Set.mem_iUnion, Finset.mem_coe, Multiset.mem_toFinset, exists_prop,
    Set.mem_empty_iff_false, iff_false, not_exists, not_and]
  intro P hP hx
  have hP_ne : P ≠ 0 := (mem_cantorPolySet.mp hP).2.2.1.ne_zero
  have hirr : Irreducible P := (mem_cantorPolySet.mp hP).2.2.1
  rw [mem_roots_intCast_iff hP_ne] at hx
  rcases mem_cantorPolySet_sub_one_cases hn hP with rfl | rfl
  · rcases Nat.even_or_odd n with he | ⟨q, rfl⟩
    · exact not_irreducible_X_pow_add_one_of_even he hn hirr
    · exact aeval_real_X_pow_add_one_ne_zero_of_odd rfl x hx
  · exact not_irreducible_X_pow_sub_one hn hirr

/-- For `3 ≤ n`, `Φ(n, n - 1) = 0` (Remark (f)). -/
theorem phiCount_sub_one_of_three_le {n : ℕ} (hn : 3 ≤ n) : phiCount n (n - 1) = 0 := by
  rw [phiCount_def, cantorRealDegreeSet_sub_one_of_three_le hn, Set.ncard_empty]

/-- For `3 ≤ n`, every real algebraic number of Cantor height `n` has degree between `1` and
`n - 2` over `ℚ` (Remark (f)). -/
theorem natDegree_le_sub_two_of_cantorRealSet {n : ℕ} (hn : 3 ≤ n) {x : ℝ}
    (hx : x ∈ cantorRealSet n) :
    1 ≤ (minpoly ℚ x).natDegree ∧ (minpoly ℚ x).natDegree ≤ n - 2 := by
  obtain ⟨hpos, hle⟩ := natDegree_le_sub_one_of_cantorRealSet (by omega) hx
  refine ⟨hpos, ?_⟩
  by_contra! hgt
  have hdeg_eq : (minpoly ℚ x).natDegree = n - 1 := by omega
  rw [mem_cantorRealSet] at hx
  have hmem : x ∈ cantorRealDegreeSet n (n - 1) := by
    rw [mem_cantorRealDegreeSet]
    exact ⟨hx.1, hx.2, hdeg_eq⟩
  rw [cantorRealDegreeSet_sub_one_of_three_le hn] at hmem
  exact Set.notMem_empty x hmem

end RemarkF

end Papers.arxiv_2307_10645
