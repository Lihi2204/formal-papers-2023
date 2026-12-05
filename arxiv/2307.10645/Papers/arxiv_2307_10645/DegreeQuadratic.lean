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

public import Mathlib.RingTheory.Radical.NatInt
public import Papers.arxiv_2307_10645.Height

import TauCeti.Algebra.Polynomial.SpecificDegree

/-!
# Linear and Quadratic Degree Analysis for Cantor's Height (Section 1, Remarks (c) and (d))

Lean 4 formalization of Section 1, Remarks (c), (d)(i), and the general quadratic theory of
Remark (d)(ii) (Eq. (4)) of Wolfdieter Lang, *Cantor's List of Real Algebraic Numbers of Heights
1 to 7* (`arXiv:2307.10645v1`, `https://arxiv.org/abs/2307.10645`,
`CantorAlgNr.tex`).

## Main declarations

* **Remark (c) (`k = 1`, `K = n`)**:
  * `Papers.arxiv_2307_10645.cantorPolySet_one_one`,
    `Papers.arxiv_2307_10645.cantorRealDegreeSet_one_one`,
    `Papers.arxiv_2307_10645.phiCount_one_one`.
  * `Papers.arxiv_2307_10645.mem_cantorPolySet_one_iff`,
    `Papers.arxiv_2307_10645.remarkC_degenerate_linear`.
  * `Papers.arxiv_2307_10645.cantorPolySet_two_one`,
    `Papers.arxiv_2307_10645.cantorRealDegreeSet_two_one`,
    `Papers.arxiv_2307_10645.phiCount_two_one`.
* **Remark (d)(i) (`k = 2`, `a₁ = 0`)**:
  * `Papers.arxiv_2307_10645.cantorPolySet_two_two`,
    `Papers.arxiv_2307_10645.phiCount_two_two`.
  * `Papers.arxiv_2307_10645.roots_C_mul_X_sq_add_C_eq_zero`,
    `Papers.arxiv_2307_10645.roots_C_mul_X_sq_sub_C_eq_of_pos`,
    `Papers.arxiv_2307_10645.isPrimitive_and_irreducible_C_mul_X_sq_sub_C_iff`,
    `Papers.arxiv_2307_10645.mem_cantorPolySet_quad_sub`.
  * `Papers.arxiv_2307_10645.coprime_sub_iff_coprime_sub_one`,
    `Papers.arxiv_2307_10645.coprime_sub_one_iff_coprime_radical`,
    `Papers.arxiv_2307_10645.sub_ne_sub_one_of_coprime`.
  * Example 1 (`q = 2`):
    `Papers.arxiv_2307_10645.isPrimitive_and_irreducible_C_sub_two_X_sq_sub_one_iff`,
    `Papers.arxiv_2307_10645.isPrimitive_and_irreducible_X_sq_sub_C_sub_two_iff`,
    `Papers.arxiv_2307_10645.example_d_i_q2_excluded`,
    `Papers.arxiv_2307_10645.example_d_i_q2_qualifying`.
  * Example 2 (`q = 13`):
    `Papers.arxiv_2307_10645.radical_twelve`,
    `Papers.arxiv_2307_10645.coprime_six_sub_one_iff`,
    `Papers.arxiv_2307_10645.coprime_six_sub_one_iff_even_mod_three`,
    `Papers.arxiv_2307_10645.example_d_i_q13_qualifying`.
* **Remark (d)(ii) (`k = 2`, `|a₁| ≥ 1`)**:
  * `Papers.arxiv_2307_10645.quadCandPoly`, `Papers.arxiv_2307_10645.quadCandPoly_def`,
    `Papers.arxiv_2307_10645.quadDiscrim`, `Papers.arxiv_2307_10645.quadDiscrim_def`,
    `Papers.arxiv_2307_10645.discrim_quadCandPoly_eq`.
  * `Papers.arxiv_2307_10645.quadCandPoly_roots_eq_zero_of_discrim_neg`,
    `Papers.arxiv_2307_10645.quadCandPoly_not_irreducible_of_discrim_eq_zero`,
    `Papers.arxiv_2307_10645.quadCandPoly_not_irreducible_iff_of_discrim_pos`,
    `Papers.arxiv_2307_10645.quadDiscrim_eq_sq_iff_lang_eq`,
    `Papers.arxiv_2307_10645.quadCandPoly_root_lt_root_of_discrim_pos`,
    `Papers.arxiv_2307_10645.quadCandPoly_roots_eq_of_discrim_pos`,
    `Papers.arxiv_2307_10645.quadCandPoly_setOf_aeval_eq_zero_of_discrim_pos`,
    `Papers.arxiv_2307_10645.quadCandPoly_roots_mem_cantorRealDegreeSet`.

## Source correspondence

From `CantorAlgNr.tex` (`arXiv:2307.10645v1`), Section 1:

* Remark (c) ($k = 1$, $n = 1$, $n \ge 2$, and $n = 2$ example):
  `Papers.arxiv_2307_10645.cantorPolySet_one_one`,
  `Papers.arxiv_2307_10645.cantorRealDegreeSet_one_one`,
  `Papers.arxiv_2307_10645.phiCount_one_one`,
  `Papers.arxiv_2307_10645.mem_cantorPolySet_one_iff`,
  `Papers.arxiv_2307_10645.remarkC_degenerate_linear`,
  `Papers.arxiv_2307_10645.cantorPolySet_two_one`,
  `Papers.arxiv_2307_10645.cantorRealDegreeSet_two_one`,
  `Papers.arxiv_2307_10645.phiCount_two_one`.
* Remark (d)(i) ($k = 2$, $a_1 = 0$, $n = 2$ impossibility, $n \ge 3$ signed/unsigned criteria,
  squarefree kernel $\overline{q - 1}$, Examples 1 and 2):
  `Papers.arxiv_2307_10645.cantorPolySet_two_two`,
  `Papers.arxiv_2307_10645.phiCount_two_two`,
  `Papers.arxiv_2307_10645.roots_C_mul_X_sq_add_C_eq_zero`,
  `Papers.arxiv_2307_10645.roots_C_mul_X_sq_sub_C_eq_of_pos`,
  `Papers.arxiv_2307_10645.isPrimitive_and_irreducible_C_mul_X_sq_sub_C_iff`,
  `Papers.arxiv_2307_10645.coprime_sub_iff_coprime_sub_one`,
  `Papers.arxiv_2307_10645.coprime_sub_one_iff_coprime_radical`,
  `Papers.arxiv_2307_10645.sub_ne_sub_one_of_coprime`,
  `Papers.arxiv_2307_10645.example_d_i_q2_excluded`,
  `Papers.arxiv_2307_10645.example_d_i_q2_qualifying`,
  `Papers.arxiv_2307_10645.radical_twelve`,
  `Papers.arxiv_2307_10645.coprime_six_sub_one_iff`,
  `Papers.arxiv_2307_10645.example_d_i_q13_qualifying`.
* Remark (d)(ii) ($k = 2$, $|a_1| \ge 1$, discriminant trichotomy, Lang's $A(c)$, Eq. (4) roots
  $x_+ < x_-$):
  `Papers.arxiv_2307_10645.quadCandPoly`, `Papers.arxiv_2307_10645.quadDiscrim`,
  `Papers.arxiv_2307_10645.quadCandPoly_roots_eq_zero_of_discrim_neg`,
  `Papers.arxiv_2307_10645.quadCandPoly_not_irreducible_of_discrim_eq_zero`,
  `Papers.arxiv_2307_10645.quadCandPoly_not_irreducible_iff_of_discrim_pos`,
  `Papers.arxiv_2307_10645.quadDiscrim_eq_sq_iff_lang_eq`,
  `Papers.arxiv_2307_10645.quadCandPoly_setOf_aeval_eq_zero_of_discrim_pos`.
-/

public section

namespace Papers.arxiv_2307_10645

open Polynomial

section Helpers

private lemma mem_roots_intCast_iff {P : ℤ[X]} (hP : P ≠ 0) {x : ℝ} :
    x ∈ (P.map (Int.castRingHom ℝ)).roots ↔ Polynomial.aeval x P = 0 := by
  rw [Polynomial.mem_roots ((Polynomial.map_ne_zero_iff (RingHom.injective_int _)).mpr hP),
    Polynomial.IsRoot.def, Polynomial.eval_map, ← algebraMap_int_eq, ← Polynomial.aeval_def]

private lemma isRelPrime_int_iff_coprime_natAbs (a b : ℤ) :
    IsRelPrime a b ↔ Nat.Coprime a.natAbs b.natAbs := by
  constructor
  · intro h
    rw [Nat.coprime_iff_gcd_eq_one, ← Nat.dvd_one]
    have hd : ((Nat.gcd a.natAbs b.natAbs : ℕ) : ℤ) ∣ a :=
      Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
    have hd' : ((Nat.gcd a.natAbs b.natAbs : ℕ) : ℤ) ∣ b :=
      Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
    exact Int.natCast_dvd_natCast.mp (Int.isUnit_iff_natAbs_eq.mp (h hd hd') ▸ dvd_rfl)
  · intro h d hda hdb
    have hd1 : d.natAbs ∣ a.natAbs := Int.natAbs_dvd_natAbs.mpr hda
    have hd2 : d.natAbs ∣ b.natAbs := Int.natAbs_dvd_natAbs.mpr hdb
    rw [Int.isUnit_iff_natAbs_eq]
    exact Nat.dvd_one.mp (h.gcd_eq_one ▸ Nat.dvd_gcd hd1 hd2)

private lemma not_irreducible_of_coeff_zero_eq_zero {P : ℤ[X]} (hdeg : 2 ≤ P.natDegree)
    (hc0 : P.coeff 0 = 0) : ¬ Irreducible P := by
  intro hirr
  obtain ⟨R, hR⟩ := Polynomial.X_dvd_iff.mpr hc0
  have hP0 : P ≠ 0 := Polynomial.ne_zero_of_natDegree_gt (n := 0) (by omega)
  have hR0 : R ≠ 0 := right_ne_zero_of_mul (hR ▸ hP0)
  have hRdeg : R.natDegree = P.natDegree - 1 := by
    have := congrArg Polynomial.natDegree hR
    rw [Polynomial.natDegree_mul X_ne_zero hR0, Polynomial.natDegree_X] at this
    omega
  rcases hirr.isUnit_or_isUnit hR with hu | hu
  · exact absurd (Polynomial.natDegree_eq_zero_of_isUnit hu) (by simp)
  · have := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega

private lemma cantorK_linear {a₁ a₀ : ℤ} (ha₁ : a₁ ≠ 0) :
    cantorK (C a₁ * X + C a₀) = a₁.natAbs + a₀.natAbs := by
  rw [cantorK_def, Polynomial.natDegree_linear ha₁, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
  norm_num
  omega

private lemma cantorK_quadratic {a₂ a₁ a₀ : ℤ} (ha₂ : a₂ ≠ 0) :
    cantorK (C a₂ * X ^ 2 + C a₁ * X + C a₀) = a₂.natAbs + a₁.natAbs + a₀.natAbs := by
  rw [cantorK_def, Polynomial.natDegree_quadratic ha₂, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X,
    Polynomial.coeff_C]
  norm_num
  omega

private lemma isPrimitive_C_mul_X_sq_sub_C_iff (a b : ℕ) :
    (C (a : ℤ) * X ^ 2 - C (b : ℤ)).IsPrimitive ↔ Nat.Coprime a b := by
  have heq : C (a : ℤ) * X ^ 2 - C (b : ℤ) = C (a : ℤ) * X ^ 2 + C 0 * X + C (-(b : ℤ)) := by
    simp [sub_eq_add_neg]
  rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
  constructor
  · intro h
    rw [Nat.coprime_iff_gcd_eq_one]
    set g := Nat.gcd a b
    obtain ⟨a', ha'⟩ := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left a b)
    obtain ⟨b', hb'⟩ := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right a b)
    have hdvd : C (g : ℤ) ∣ C (a : ℤ) * X ^ 2 - C (b : ℤ) :=
      ⟨C a' * X ^ 2 - C b', by rw [ha', hb', map_mul, map_mul]; ring⟩
    simpa [Int.natAbs_natCast] using Int.isUnit_iff_natAbs_eq.mp (h (g : ℤ) hdvd)
  · intro h r hr
    rw [Polynomial.C_dvd_iff_dvd_coeff] at hr
    have hna : r.natAbs ∣ a := by simpa [heq] using Int.natAbs_dvd_natAbs.mpr (hr 2)
    have hnb : r.natAbs ∣ b := by simpa [heq] using Int.natAbs_dvd_natAbs.mpr (hr 0)
    rw [Int.isUnit_iff_natAbs_eq]
    exact Nat.dvd_one.mp (h.gcd_eq_one ▸ Nat.dvd_gcd hna hnb)

private lemma not_irreducible_rat_quadratic_iff {a b c : ℚ} (ha : a ≠ 0) :
    ¬ Irreducible (C a * X ^ 2 + C b * X + C c) ↔
      ∃ x : ℚ, a * x ^ 2 + b * x + c = 0 := by
  have hdeg : (C a * X ^ 2 + C b * X + C c).natDegree = 2 := Polynomial.natDegree_quadratic ha
  have hne : C a * X ^ 2 + C b * X + C c ≠ 0 :=
    Polynomial.ne_zero_of_natDegree_gt (n := 0) (by omega)
  rw [Polynomial.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)]
  constructor
  · intro hne_roots
    obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hne_roots
    have hroot := (Polynomial.mem_roots hne).mp hx
    simp only [Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X] at hroot
    exact ⟨x, hroot⟩
  · rintro ⟨x, hx⟩ h0
    have hmem : x ∈ (C a * X ^ 2 + C b * X + C c).roots := by
      rw [Polynomial.mem_roots hne, Polynomial.IsRoot.def]
      simpa using hx
    simp [h0] at hmem

end Helpers

section RemarkC

/-- For `(n, k) = (1, 1)`, the only polynomial in `cantorPolySet 1 1` is `X` (Remark (c)(i)). -/
theorem cantorPolySet_one_one : cantorPolySet 1 1 = {X} := by
  ext P
  rw [mem_cantorPolySet, Set.mem_singleton_iff]
  constructor
  · rintro ⟨_, hlc, _, hdeg, hht⟩
    have hk : cantorK P = 1 := by rw [cantorHeightPoly_def] at hht; omega
    have hPeq := Polynomial.eq_X_add_C_of_natDegree_le_one hdeg.le
    have hc1_pos : 0 < P.coeff 1 := by simpa [Polynomial.leadingCoeff, hdeg] using hlc
    have hsum : (P.coeff 1).natAbs + (P.coeff 0).natAbs = 1 := by
      rw [cantorK_def, hdeg, Finset.sum_range_succ, Finset.sum_range_one] at hk
      omega
    have hc1 : P.coeff 1 = 1 := by omega
    have hc0 : P.coeff 0 = 0 := by omega
    rw [hPeq, hc1, hc0, C_1, C_0, one_mul, add_zero]
  · rintro rfl
    refine ⟨Polynomial.monic_X.isPrimitive, by simp, Polynomial.irreducible_X,
      Polynomial.natDegree_X, ?_⟩
    rw [cantorHeightPoly_def, cantorK_def, Polynomial.natDegree_X,
      Finset.sum_range_succ, Finset.sum_range_one]
    simp

/-- For `(n, k) = (1, 1)`, the unique real algebraic number is `ω(1) = 0` (Remark (c)(i)). -/
theorem cantorRealDegreeSet_one_one : cantorRealDegreeSet 1 1 = {0} := by
  rw [cantorRealDegreeSet_eq_biUnion_roots, cantorPolySet_one_one]
  ext x
  simp

/-- The count `Φ(1, 1) = 1` (Remark (c)(i)). -/
theorem phiCount_one_one : phiCount 1 1 = 1 := by
  rw [phiCount_def, cantorRealDegreeSet_one_one, Set.ncard_singleton]

/-- Characterization of `cantorPolySet n 1` for `2 ≤ n`: primitive linear polynomials
`a₁ X + a₀` with `a₁ > 0`, `a₀ ≠ 0`, `gcd(a₁, |a₀|) = 1`, and `a₁ + |a₀| = n` (Remark (c)(ii)). -/
theorem mem_cantorPolySet_one_iff {n : ℕ} (hn : 2 ≤ n) {P : ℤ[X]} :
    P ∈ cantorPolySet n 1 ↔
      ∃ a₁ a₀ : ℤ, 0 < a₁ ∧ a₀ ≠ 0 ∧ Nat.Coprime a₁.natAbs a₀.natAbs ∧
        a₁.natAbs + a₀.natAbs = n ∧ P = C a₁ * X + C a₀ := by
  rw [mem_cantorPolySet]
  constructor
  · rintro ⟨hprim, hlc, _, hdeg, hht⟩
    have hk : cantorK P = n := by rw [cantorHeightPoly_def] at hht; omega
    have hPeq := Polynomial.eq_X_add_C_of_natDegree_le_one hdeg.le
    have ha₁ : 0 < P.coeff 1 := by simpa [Polynomial.leadingCoeff, hdeg] using hlc
    have hsum : (P.coeff 1).natAbs + (P.coeff 0).natAbs = n := by
      rw [cantorK_def, hdeg, Finset.sum_range_succ, Finset.sum_range_one] at hk
      omega
    have ha₀ : P.coeff 0 ≠ 0 := by
      intro h0
      have hP1 : P = C (P.coeff 1) * X := by simpa [h0] using hPeq
      have hu := Int.isUnit_iff_natAbs_eq.mp (hprim _ ⟨X, hP1⟩)
      omega
    have hcop : Nat.Coprime (P.coeff 1).natAbs (P.coeff 0).natAbs := by
      rw [← isRelPrime_int_iff_coprime_natAbs]
      intro d hd1 hd0
      apply hprim d
      rw [hPeq]
      exact dvd_add (dvd_mul_of_dvd_left (map_dvd C hd1) X) (map_dvd C hd0)
    exact ⟨P.coeff 1, P.coeff 0, ha₁, ha₀, hcop, hsum, hPeq⟩
  · rintro ⟨a₁, a₀, ha₁, _, hcop, hsum, rfl⟩
    have ha₁_ne : a₁ ≠ 0 := ha₁.ne'
    have hirr : Irreducible (C a₁ * X + C a₀) :=
      Polynomial.irreducible_C_mul_X_add_C ha₁_ne
        ((isRelPrime_int_iff_coprime_natAbs a₁ a₀).mpr hcop)
    have hdeg : (C a₁ * X + C a₀).natDegree = 1 := Polynomial.natDegree_linear ha₁_ne
    refine ⟨hirr.isPrimitive (by omega), ?_, hirr, hdeg, ?_⟩
    · rw [Polynomial.leadingCoeff_linear ha₁_ne]; exact ha₁
    · rw [cantorHeightPoly_def, hdeg, cantorK_linear ha₁_ne, hsum]
      omega

/-- For `2 ≤ n`, the degenerate linear polynomial `n X` has `gcd(n, 0) = n ≠ 1`, is not
primitive (hence not in `cantorPolySet n 1`), and merely repeats the root
`0 ∈ cantorRealDegreeSet 1 1` already counted at height `1` (Remark (c)(ii)). -/
theorem remarkC_degenerate_linear {n : ℕ} (hn : 2 ≤ n) :
    Int.gcd (n : ℤ) ((C (n : ℤ) * X).coeff 0) = n ∧ n ≠ 1 ∧
      ¬ (C (n : ℤ) * X).IsPrimitive ∧ C (n : ℤ) * X ∉ cantorPolySet n 1 ∧
      Polynomial.aeval (0 : ℝ) (C (n : ℤ) * X) = 0 ∧ (0 : ℝ) ∈ cantorRealDegreeSet 1 1 := by
  have hnotprim : ¬ (C (n : ℤ) * X).IsPrimitive := by
    intro hp
    have hu := Int.isUnit_iff_natAbs_eq.mp (hp (n : ℤ) ⟨X, rfl⟩)
    simp at hu
    omega
  refine ⟨by simp, by omega, hnotprim, fun hm ↦ hnotprim ((mem_cantorPolySet.mp hm).1),
    by simp, ?_⟩
  rw [cantorRealDegreeSet_one_one, Set.mem_singleton_iff]

/-- For `(n, k) = (2, 1)`, `cantorPolySet 2 1 = {X + 1, X - 1}` (Remark (c) example). -/
theorem cantorPolySet_two_one : cantorPolySet 2 1 = {X + 1, X - 1} := by
  ext P
  rw [mem_cantorPolySet_one_iff (by omega), Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨a₁, a₀, ha₁, ha₀, _, hsum, rfl⟩
    have ha₁_1 : a₁ = 1 := by omega
    have ha₀_cases : a₀ = 1 ∨ a₀ = -1 := by omega
    rcases ha₀_cases with rfl | rfl <;> simp [ha₁_1, sub_eq_add_neg]
  · rintro (rfl | rfl)
    · exact ⟨1, 1, by omega, by omega, by decide, by decide, by simp⟩
    · exact ⟨1, -1, by omega, by omega, by decide, by decide, by simp [sub_eq_add_neg]⟩

/-- For `(n, k) = (2, 1)`, the real algebraic numbers are `{-1, 1}` (Remark (c) example). -/
theorem cantorRealDegreeSet_two_one : cantorRealDegreeSet 2 1 = {-1, 1} := by
  rw [cantorRealDegreeSet_eq_biUnion_roots, cantorPolySet_two_one]
  have hp1 : (X + 1 : ℤ[X]) ≠ 0 := by rw [← C_1]; exact Polynomial.X_add_C_ne_zero 1
  have hm1 : (X - 1 : ℤ[X]) ≠ 0 := by rw [← C_1]; exact Polynomial.X_sub_C_ne_zero 1
  ext x
  simp only [Set.mem_iUnion, Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_coe,
    Multiset.mem_toFinset, exists_prop]
  constructor
  · rintro ⟨P, rfl | rfl, hx⟩
    · rw [mem_roots_intCast_iff hp1] at hx
      left; simp at hx; linarith
    · rw [mem_roots_intCast_iff hm1] at hx
      right; simp at hx; linarith
  · rintro (rfl | rfl)
    · exact ⟨X + 1, Or.inl rfl, (mem_roots_intCast_iff hp1).mpr (by simp)⟩
    · exact ⟨X - 1, Or.inr rfl, (mem_roots_intCast_iff hm1).mpr (by simp)⟩

/-- The count `Φ(2, 1) = 2` (Remark (c) example). -/
theorem phiCount_two_one : phiCount 2 1 = 2 := by
  rw [phiCount_def, cantorRealDegreeSet_two_one, Set.ncard_pair (by norm_num)]

end RemarkC

section RemarkDI

/-- There are no irreducible quadratic integer polynomials of Cantor height `2`, so
`cantorPolySet 2 2 = ∅` (Remark (d)(i)). -/
theorem cantorPolySet_two_two : cantorPolySet 2 2 = ∅ := by
  ext P
  simp only [mem_cantorPolySet, Set.mem_empty_iff_false, iff_false, not_and]
  intro _ hlc hirr hdeg hht
  have hk : cantorK P = 1 := by rw [cantorHeightPoly_def] at hht; omega
  have hc2_pos : 0 < P.coeff 2 := by simpa [Polynomial.leadingCoeff, hdeg] using hlc
  have hsum : (P.coeff 0).natAbs + (P.coeff 1).natAbs + (P.coeff 2).natAbs = 1 := by
    rw [cantorK_def, hdeg, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      at hk
    omega
  exact not_irreducible_of_coeff_zero_eq_zero (by omega) (by omega) hirr

/-- The count `Φ(2, 2) = 0` (Remark (d)(i)). -/
theorem phiCount_two_two : phiCount 2 2 = 0 := by
  rw [phiCount_def, cantorRealDegreeSet_eq_biUnion_roots, cantorPolySet_two_two]
  simp

/-- The unsigned quadratic `a X² + b` with `0 < a` and `0 < b` has no real roots (Remark (d)(i)). -/
theorem roots_C_mul_X_sq_add_C_eq_zero {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    ((C (a : ℤ) * X ^ 2 + C (b : ℤ)).map (Int.castRingHom ℝ)).roots = 0 := by
  have hmap : (C (a : ℤ) * X ^ 2 + C (b : ℤ)).map (Int.castRingHom ℝ) =
      C (a : ℝ) * X ^ 2 + C 0 * X + C (b : ℝ) := by
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
      Polynomial.map_X, Int.coe_castRingHom, Int.cast_natCast, C_0, zero_mul, add_zero]
  have ha0 : (a : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
  have hne : C (a : ℝ) * X ^ 2 + C 0 * X + C (b : ℝ) ≠ 0 :=
    Polynomial.ne_zero_of_natDegree_gt (n := 0)
      (by rw [Polynomial.natDegree_quadratic ha0]; norm_num)
  rw [hmap, Multiset.eq_zero_iff_forall_notMem]
  intro x hx
  have hev := (Polynomial.mem_roots hne).mp hx
  simp only [Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, zero_mul, add_zero] at hev
  have hpos : (0 : ℝ) < (a : ℝ) * x ^ 2 + (b : ℝ) := by positivity
  linarith

/-- For `0 < a` and `0 < b`, the signed quadratic `a X² - b` has two distinct real roots
`-√(b / a) < √(b / a)` (Remark (d)(i)). -/
theorem roots_C_mul_X_sq_sub_C_eq_of_pos {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    ((C (a : ℤ) * X ^ 2 - C (b : ℤ)).map (Int.castRingHom ℝ)).roots =
        {-Real.sqrt ((b : ℝ) / a), Real.sqrt ((b : ℝ) / a)} ∧
      -Real.sqrt ((b : ℝ) / a) < Real.sqrt ((b : ℝ) / a) := by
  have hmap : (C (a : ℤ) * X ^ 2 - C (b : ℤ)).map (Int.castRingHom ℝ) =
      C (a : ℝ) * X ^ 2 + C 0 * X + C (-(b : ℝ)) := by
    rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
      Polynomial.map_X]
    simp [sub_eq_add_neg]
  have ha0 : (a : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
  have ha_pos : (0 : ℝ) < a := by exact_mod_cast ha
  have hb_pos : (0 : ℝ) < b := by exact_mod_cast hb
  have hdiv_pos : (0 : ℝ) < (b : ℝ) / a := div_pos hb_pos ha_pos
  have hsq : Real.sqrt ((b : ℝ) / a) * Real.sqrt ((b : ℝ) / a) = (b : ℝ) / a :=
    Real.mul_self_sqrt hdiv_pos.le
  constructor
  · rw [hmap, Polynomial.roots_quadratic_eq_pair_iff_of_ne_zero' ha0]
    refine ⟨by ring, ?_⟩
    rw [neg_mul, hsq]
    ring
  · have hrt_pos : 0 < Real.sqrt ((b : ℝ) / a) := Real.sqrt_pos.mpr hdiv_pos
    linarith

/-- For `0 < a`, the signed quadratic `a X² - b` is primitive and irreducible over `ℤ`
if and only if `Nat.Coprime a b` and not both `a` and `b` are squares (Remark (d)(i)). -/
theorem isPrimitive_and_irreducible_C_mul_X_sq_sub_C_iff {a b : ℕ} (ha : 0 < a) :
    (C (a : ℤ) * X ^ 2 - C (b : ℤ)).IsPrimitive ∧
      Irreducible (C (a : ℤ) * X ^ 2 - C (b : ℤ)) ↔
        Nat.Coprime a b ∧ ¬ (IsSquare a ∧ IsSquare b) := by
  set P : ℤ[X] := C (a : ℤ) * X ^ 2 - C (b : ℤ)
  have ha_ne : (a : ℤ) ≠ 0 := by omega
  constructor
  · rintro ⟨hprim, hirr⟩
    refine ⟨(isPrimitive_C_mul_X_sq_sub_C_iff a b).mp hprim, ?_⟩
    rintro ⟨⟨s, hs⟩, ⟨r, hr⟩⟩
    have hs0 : (s : ℤ) ≠ 0 := by
      intro h; have : s = 0 := by omega
      rw [this, mul_zero] at hs; omega
    have hfac : P = (C (s : ℤ) * X - C (r : ℤ)) * (C (s : ℤ) * X + C (r : ℤ)) := by
      have ha_eq : (a : ℤ) = (s : ℤ) * (s : ℤ) := by exact_mod_cast hs
      have hb_eq : (b : ℤ) = (r : ℤ) * (r : ℤ) := by exact_mod_cast hr
      rw [show P = C (a : ℤ) * X ^ 2 - C (b : ℤ) from rfl, ha_eq, hb_eq]
      simp only [map_mul]; ring
    have hnu1 : ¬ IsUnit (C (s : ℤ) * X - C (r : ℤ)) := fun hu ↦ by
      have hd := Polynomial.natDegree_eq_zero_of_isUnit hu
      rw [sub_eq_add_neg, ← C_neg, Polynomial.natDegree_linear hs0] at hd; omega
    have hnu2 : ¬ IsUnit (C (s : ℤ) * X + C (r : ℤ)) := fun hu ↦ by
      have hd := Polynomial.natDegree_eq_zero_of_isUnit hu
      rw [Polynomial.natDegree_linear hs0] at hd; omega
    exact (hirr.isUnit_or_isUnit hfac).elim hnu1 hnu2
  · rintro ⟨hcop, hnsq⟩
    have hprim : P.IsPrimitive := (isPrimitive_C_mul_X_sq_sub_C_iff a b).mpr hcop
    refine ⟨hprim, (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hprim).mpr ?_⟩
    have hPq : P.map (Int.castRingHom ℚ) =
        C (a : ℚ) * X ^ 2 + C 0 * X + C (-(b : ℚ)) := by
      simp [P, sub_eq_add_neg]
    have haq : (a : ℚ) ≠ 0 := by exact_mod_cast ha_ne
    rw [hPq]
    by_contra hred
    obtain ⟨x, hx⟩ := (not_irreducible_rat_quadratic_iff haq).mp hred
    set r := x.num.natAbs
    set s := x.den
    have hs0 : s ≠ 0 := x.den_nz
    have hx_eq : x ^ 2 = ((r : ℚ) ^ 2) / ((s : ℚ) ^ 2) := by
      have hdiv : x = (x.num : ℚ) / (s : ℚ) := (Rat.num_div_den x).symm
      rw [hdiv, div_pow, show (x.num : ℚ) ^ 2 = (r : ℚ) ^ 2 by
        rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, sq_abs]]
    have hmul_q : (a : ℚ) * (r : ℚ) ^ 2 = (b : ℚ) * (s : ℚ) ^ 2 := by
      have hs0q : (s : ℚ) ^ 2 ≠ 0 := pow_ne_zero 2 (by exact_mod_cast hs0)
      rw [hx_eq] at hx
      field_simp at hx
      linarith
    have hmul_nat : a * r ^ 2 = b * s ^ 2 := by exact_mod_cast hmul_q
    have hcop_rs : Nat.Coprime r s := x.reduced
    have ha_eq_s2 : a = s ^ 2 := Nat.dvd_antisymm
      (hcop.dvd_of_dvd_mul_left ⟨r ^ 2, hmul_nat.symm⟩)
      ((hcop_rs.symm.pow 2 2).dvd_of_dvd_mul_right ⟨b, by rw [mul_comm (s ^ 2) b]; exact hmul_nat⟩)
    have hb_eq_r2 : b = r ^ 2 := by
      rw [ha_eq_s2, mul_comm (s ^ 2) (r ^ 2)] at hmul_nat
      exact Nat.mul_right_cancel (pow_pos (Nat.pos_of_ne_zero hs0) 2) hmul_nat.symm
    exact hnsq ⟨⟨s, by rw [ha_eq_s2, sq]⟩, ⟨r, by rw [hb_eq_r2, sq]⟩⟩

/-- Criterion placing a signed quadratic binomial `a X² - b` into `cantorPolySet n 2`. -/
theorem mem_cantorPolySet_quad_sub (a b n : ℕ) (ha : 0 < a)
    (hn : a + b + 1 = n) (hcop : Nat.Coprime a b) (hnsq : ¬ (IsSquare a ∧ IsSquare b))
    {P : ℤ[X]} (hP : P = C (a : ℤ) * X ^ 2 - C (b : ℤ)) : P ∈ cantorPolySet n 2 := by
  subst hP hn
  have heq : C (a : ℤ) * X ^ 2 - C (b : ℤ) =
      C (a : ℤ) * X ^ 2 + C 0 * X + C (-(b : ℤ)) := by simp [sub_eq_add_neg]
  have ha_ne : (a : ℤ) ≠ 0 := by omega
  obtain ⟨hprim, hirr⟩ := (isPrimitive_and_irreducible_C_mul_X_sq_sub_C_iff ha).mpr ⟨hcop, hnsq⟩
  rw [mem_cantorPolySet]
  refine ⟨hprim, ?_, hirr, by rw [heq]; exact Polynomial.natDegree_quadratic ha_ne, ?_⟩
  · rw [heq, Polynomial.leadingCoeff_quadratic ha_ne]; omega
  · rw [cantorHeightPoly_def, heq, cantorK_quadratic ha_ne, Polynomial.natDegree_quadratic ha_ne]
    simp

/-- Coprimality identity `gcd(n - q, q - 1) = gcd(q - 1, n - 1)` for `2 ≤ q` and `q + 1 ≤ n`
(Remark (d)(i)). -/
theorem coprime_sub_iff_coprime_sub_one {q n : ℕ} (hq : 2 ≤ q) (hn : q + 1 ≤ n) :
    Nat.Coprime (n - q) (q - 1) ↔ Nat.Coprime (q - 1) (n - 1) := by
  have hadd : (n - q) + (q - 1) = n - 1 := by omega
  rw [Nat.coprime_comm, ← hadd, Nat.coprime_add_self_right]

/-- Coprimality with `q - 1` reduces to coprimality with its squarefree kernel
`UniqueFactorizationMonoid.radical (q - 1)` for `2 ≤ q` (Remark (d)(i)). -/
theorem coprime_sub_one_iff_coprime_radical {q n : ℕ} (hq : 2 ≤ q) :
    Nat.Coprime (q - 1) (n - 1) ↔
      Nat.Coprime (UniqueFactorizationMonoid.radical (q - 1)) (n - 1) := by
  constructor
  · exact Nat.Coprime.coprime_dvd_left UniqueFactorizationMonoid.radical_dvd_self
  · intro h
    have hne : q - 1 ≠ 0 := by omega
    exact (h.pow_left (q - 1)).coprime_dvd_left (Nat.dvd_radical_pow_self hne)

/-- If `Nat.Coprime (n - q) (q - 1)` and not both `q - 1` and `n - q` are squares, then
`n - q ≠ q - 1` (Remark (d)(i)). -/
theorem sub_ne_sub_one_of_coprime {q n : ℕ} (hcop : Nat.Coprime (n - q) (q - 1))
    (hnsq : ¬ (IsSquare (q - 1) ∧ IsSquare (n - q))) : n - q ≠ q - 1 := by
  intro heq
  rw [heq, Nat.coprime_self] at hcop
  have hsq1 : IsSquare (1 : ℕ) := ⟨1, rfl⟩
  have h1 : IsSquare (q - 1) := by rw [hcop]; exact hsq1
  have h2 : IsSquare (n - q) := by rw [heq, hcop]; exact hsq1
  exact hnsq ⟨h1, h2⟩

/-- Remark (d)(i), Example 1 (`q = 2`): for `3 ≤ n`, `(n - 2) X² - 1` is primitive and irreducible
over `ℤ` if and only if `n ≠ c² + 2` for every `c : ℕ`. -/
theorem isPrimitive_and_irreducible_C_sub_two_X_sq_sub_one_iff {n : ℕ} (hn : 3 ≤ n) :
    (C ((n : ℤ) - 2) * X ^ 2 - 1).IsPrimitive ∧
      Irreducible (C ((n : ℤ) - 2) * X ^ 2 - 1) ↔ ∀ c : ℕ, n ≠ c ^ 2 + 2 := by
  have hcast : ((n - 2 : ℕ) : ℤ) = (n : ℤ) - 2 := by omega
  rw [← hcast, ← C_1, show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl,
    isPrimitive_and_irreducible_C_mul_X_sq_sub_C_iff (by omega),
    iff_true_intro (Nat.coprime_one_right _), true_and]
  simp only [IsSquare.one, and_true]
  exact ⟨fun hnsq c hnc ↦ hnsq ⟨c, by rw [← sq]; omega⟩,
    fun h ⟨c, hc⟩ ↦ h c (by rw [sq]; omega)⟩

/-- Remark (d)(i), Example 1 (`q = 2`, reversed coefficients): for `3 ≤ n`, `X² - (n - 2)` is
primitive and irreducible over `ℤ` if and only if `n ≠ c² + 2` for every `c : ℕ`. -/
theorem isPrimitive_and_irreducible_X_sq_sub_C_sub_two_iff {n : ℕ} (hn : 3 ≤ n) :
    (X ^ 2 - C ((n : ℤ) - 2)).IsPrimitive ∧
      Irreducible (X ^ 2 - C ((n : ℤ) - 2)) ↔ ∀ c : ℕ, n ≠ c ^ 2 + 2 := by
  have hcast : ((n - 2 : ℕ) : ℤ) = (n : ℤ) - 2 := by omega
  rw [← hcast, show (X ^ 2 : ℤ[X]) = C ((1 : ℕ) : ℤ) * X ^ 2 from by simp,
    isPrimitive_and_irreducible_C_mul_X_sq_sub_C_iff one_pos,
    iff_true_intro (Nat.coprime_one_left _), true_and]
  simp only [IsSquare.one, true_and]
  exact ⟨fun hnsq c hnc ↦ hnsq ⟨c, by rw [← sq]; omega⟩,
    fun h ⟨c, hc⟩ ↦ h c (by rw [sq]; omega)⟩

/-- Remark (d)(i), Example 1 (`q = 2`): the heights `n = 3, 6, 11, 18` fail irreducibility because
`n - 2` is a square. -/
theorem example_d_i_q2_excluded :
    ∀ n ∈ ({3, 6, 11, 18} : Finset ℕ),
      ¬ ((C ((n : ℤ) - 2) * X ^ 2 - 1).IsPrimitive ∧
          Irreducible (C ((n : ℤ) - 2) * X ^ 2 - 1)) ∧
        ¬ ((X ^ 2 - C ((n : ℤ) - 2)).IsPrimitive ∧
          Irreducible (X ^ 2 - C ((n : ℤ) - 2))) := by
  intro n hn
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl <;>
    rw [isPrimitive_and_irreducible_C_sub_two_X_sq_sub_one_iff (by omega),
      isPrimitive_and_irreducible_X_sq_sub_C_sub_two_iff (by omega)] <;> push Not
  · exact ⟨⟨1, by norm_num⟩, ⟨1, by norm_num⟩⟩
  · exact ⟨⟨2, by norm_num⟩, ⟨2, by norm_num⟩⟩
  · exact ⟨⟨3, by norm_num⟩, ⟨3, by norm_num⟩⟩
  · exact ⟨⟨4, by norm_num⟩, ⟨4, by norm_num⟩⟩

/-- Remark (d)(i), Example 1 (`q = 2`): the heights `n = 4, 5, 7, 8, 9, 10, 12` yield qualifying
polynomials `(n - 2) X² - 1` and `X² - (n - 2)` in `cantorPolySet n 2`. -/
theorem example_d_i_q2_qualifying :
    ∀ n ∈ ({4, 5, 7, 8, 9, 10, 12} : Finset ℕ),
      (C ((n : ℤ) - 2) * X ^ 2 - 1) ∈ cantorPolySet n 2 ∧
        (X ^ 2 - C ((n : ℤ) - 2)) ∈ cantorPolySet n 2 := by
  intro n hn
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  have hn3 : 3 ≤ n := by omega
  have hcast : ((n - 2 : ℕ) : ℤ) = (n : ℤ) - 2 := by omega
  have hnsq : ∀ c : ℕ, n ≠ c ^ 2 + 2 := by
    intro c hnc
    have hc : c < 4 := by nlinarith [show n ≤ 12 by omega]
    interval_cases c <;> omega
  constructor
  · exact mem_cantorPolySet_quad_sub (n - 2) 1 n (by omega) (by omega)
      (Nat.coprime_one_right _) (fun ⟨⟨c, hc⟩, _⟩ ↦ hnsq c (by rw [sq]; omega))
      (by rw [hcast]; simp)
  · exact mem_cantorPolySet_quad_sub 1 (n - 2) n one_pos (by omega)
      (Nat.coprime_one_left _) (fun ⟨_, ⟨c, hc⟩⟩ ↦ hnsq c (by rw [sq]; omega))
      (by rw [hcast]; simp)

/-- The squarefree kernel of `12` is `6` (Remark (d)(i), Example 2). -/
theorem radical_twelve : UniqueFactorizationMonoid.radical (12 : ℕ) = 6 := by
  rw [Nat.radical_eq_prod_primeFactors]
  have hpf : (12 : ℕ).primeFactors = {2, 3} := by
    rw [show (12 : ℕ) = 2 ^ 2 * 3 from rfl,
      Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.primeFactors_pow 2 (by norm_num),
      Nat.Prime.primeFactors Nat.prime_two,
      Nat.Prime.primeFactors Nat.prime_three]
    rfl
  rw [hpf, Finset.prod_pair (by norm_num)]
  norm_num

/-- For `14 ≤ n`, `Nat.Coprime 6 (n - 1)` holds iff `n ≡ 0` or `n ≡ 2 (mod 6)`
(Remark (d)(i), Example 2). -/
theorem coprime_six_sub_one_iff {n : ℕ} (hn : 14 ≤ n) :
    Nat.Coprime 6 (n - 1) ↔ n % 6 = 0 ∨ n % 6 = 2 := by
  rw [show (6 : ℕ) = 2 * 3 from rfl, Nat.coprime_mul_iff_left,
    Nat.Prime.coprime_iff_not_dvd Nat.prime_two,
    Nat.Prime.coprime_iff_not_dvd Nat.prime_three,
    Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero]
  omega

/-- Equivalently, for `14 ≤ n`, `Nat.Coprime 6 (n - 1)` holds iff `n` is even and
`n ≡ 0` or `n ≡ 2 (mod 3)` (Remark (d)(i), Example 2). -/
theorem coprime_six_sub_one_iff_even_mod_three {n : ℕ} (hn : 14 ≤ n) :
    Nat.Coprime 6 (n - 1) ↔ Even n ∧ (n % 3 = 0 ∨ n % 3 = 2) := by
  rw [coprime_six_sub_one_iff hn, Nat.even_iff]
  omega

/-- Remark (d)(i), Example 2 (`q = 13`): qualifying polynomials `12 X² - 1`, `X² - 12` (`n = 14`),
`5 X² - 12` (`n = 18`), `7 X² - 12` (`n = 20`), and `11 X² - 12` (`n = 24`) in `cantorPolySet n 2`.
-/
theorem example_d_i_q13_qualifying :
    (C (12 : ℤ) * X ^ 2 - 1) ∈ cantorPolySet 14 2 ∧
      (X ^ 2 - C (12 : ℤ)) ∈ cantorPolySet 14 2 ∧
      (C (5 : ℤ) * X ^ 2 - C (12 : ℤ)) ∈ cantorPolySet 18 2 ∧
      (C (7 : ℤ) * X ^ 2 - C (12 : ℤ)) ∈ cantorPolySet 20 2 ∧
      (C (11 : ℤ) * X ^ 2 - C (12 : ℤ)) ∈ cantorPolySet 24 2 := by
  have h12 : ¬ IsSquare (12 : ℕ) := by
    rintro ⟨c, hc⟩
    have hc4 : c < 4 := by nlinarith
    interval_cases c <;> omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact mem_cantorPolySet_quad_sub 12 1 14 (by omega) rfl (by decide)
      (fun ⟨h, _⟩ ↦ h12 h) (by simp)
  · exact mem_cantorPolySet_quad_sub 1 12 14 one_pos rfl (by decide)
      (fun ⟨_, h⟩ ↦ h12 h) (by simp)
  · exact mem_cantorPolySet_quad_sub 5 12 18 (by omega) rfl (by decide)
      (fun ⟨_, h⟩ ↦ h12 h) (by simp)
  · exact mem_cantorPolySet_quad_sub 7 12 20 (by omega) rfl (by decide)
      (fun ⟨_, h⟩ ↦ h12 h) (by simp)
  · exact mem_cantorPolySet_quad_sub 11 12 24 (by omega) rfl (by decide)
      (fun ⟨_, h⟩ ↦ h12 h) (by simp)

end RemarkDI

section RemarkDII

/-- Candidate quadratic polynomial `q X² + s₁ a₁ X + s₂ N` from Section 1, Remark (d)(ii). -/
noncomputable def quadCandPoly (q a₁ N : ℕ) (s₁ s₂ : ℤ) : ℤ[X] :=
  C (q : ℤ) * X ^ 2 + C (s₁ * a₁) * X + C (s₂ * N)

/-- Unfolding lemma for `quadCandPoly`. -/
theorem quadCandPoly_def (q a₁ N : ℕ) (s₁ s₂ : ℤ) :
    quadCandPoly q a₁ N s₁ s₂ = C (q : ℤ) * X ^ 2 + C (s₁ * a₁) * X + C (s₂ * N) := by rfl

/-- Discriminant `a₁² - 4 s₂ q N` of `quadCandPoly q a₁ N s₁ s₂` for `s₁ ∈ {1, -1}`
(Remark (d)(ii)). -/
def quadDiscrim (q a₁ N : ℕ) (s₂ : ℤ) : ℤ :=
  (a₁ : ℤ) ^ 2 - 4 * s₂ * q * N

/-- Unfolding lemma for `quadDiscrim`. -/
theorem quadDiscrim_def (q a₁ N : ℕ) (s₂ : ℤ) :
    quadDiscrim q a₁ N s₂ = (a₁ : ℤ) ^ 2 - 4 * s₂ * q * N := by rfl

/-- For `s₁ ∈ {1, -1}`, `discrim q (s₁ * a₁) (s₂ * N)` equals `quadDiscrim q a₁ N s₂`. -/
theorem discrim_quadCandPoly_eq {q a₁ N : ℕ} {s₁ s₂ : ℤ} (hs₁ : s₁ ∈ ({1, -1} : Set ℤ)) :
    discrim (q : ℤ) (s₁ * a₁) (s₂ * N) = quadDiscrim q a₁ N s₂ := by
  rw [discrim, quadDiscrim_def]
  rcases hs₁ with rfl | rfl <;> ring

private lemma quadCandPoly_natDegree {q a₁ N : ℕ} (hq : 1 ≤ q) (s₁ s₂ : ℤ) :
    (quadCandPoly q a₁ N s₁ s₂).natDegree = 2 := by
  rw [quadCandPoly_def]
  exact Polynomial.natDegree_quadratic (by omega)

private lemma quadCandPoly_cantorHeightPoly {q a₁ N : ℕ} (hq : 1 ≤ q) {s₁ s₂ : ℤ}
    (hs₁ : s₁ ∈ ({1, -1} : Set ℤ)) (hs₂ : s₂ ∈ ({1, -1} : Set ℤ)) :
    cantorHeightPoly (quadCandPoly q a₁ N s₁ s₂) = q + a₁ + N + 1 := by
  rw [cantorHeightPoly_def, quadCandPoly_natDegree hq, quadCandPoly_def,
    cantorK_quadratic (by omega)]
  have h1 : (s₁ * a₁).natAbs = a₁ := by rcases hs₁ with rfl | rfl <;> simp
  have h2 : (s₂ * N).natAbs = N := by rcases hs₂ with rfl | rfl <;> simp
  rw [h1, h2, Int.natAbs_natCast]
  omega

/-- If `quadDiscrim q a₁ N s₂ < 0`, then `quadCandPoly q a₁ N s₁ s₂` has no real roots
(Remark (d)(ii)). -/
theorem quadCandPoly_roots_eq_zero_of_discrim_neg {q a₁ N : ℕ} (hq : 1 ≤ q) {s₁ s₂ : ℤ}
    (hs₁ : s₁ ∈ ({1, -1} : Set ℤ)) (hneg : quadDiscrim q a₁ N s₂ < 0) :
    ((quadCandPoly q a₁ N s₁ s₂).map (Int.castRingHom ℝ)).roots = 0 := by
  have hdisc : discrim (q : ℝ) ((s₁ * a₁ : ℤ) : ℝ) ((s₂ * N : ℤ) : ℝ) < 0 := by
    have hcast : discrim (q : ℝ) ((s₁ * a₁ : ℤ) : ℝ) ((s₂ * N : ℤ) : ℝ) =
        (quadDiscrim q a₁ N s₂ : ℝ) := by
      rw [← discrim_quadCandPoly_eq hs₁]; simp [discrim]
    rw [hcast]
    exact_mod_cast hneg
  have hmap : (quadCandPoly q a₁ N s₁ s₂).map (Int.castRingHom ℝ) =
      C (q : ℝ) * X ^ 2 + C ((s₁ * a₁ : ℤ) : ℝ) * X + C ((s₂ * N : ℤ) : ℝ) := by
    simp [quadCandPoly_def]
  rw [Multiset.eq_zero_iff_forall_notMem, hmap]
  intro x hx
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  have hne0 : C (q : ℝ) * X ^ 2 + C ((s₁ * a₁ : ℤ) : ℝ) * X + C ((s₂ * N : ℤ) : ℝ) ≠ 0 :=
    Polynomial.ne_zero_of_natDegree_gt (n := 0)
      (by rw [Polynomial.natDegree_quadratic hq0]; norm_num)
  have hev : (C (q : ℝ) * X ^ 2 + C ((s₁ * a₁ : ℤ) : ℝ) * X +
      C ((s₂ * N : ℤ) : ℝ)).eval x = 0 := (Polynomial.mem_roots hne0).mp hx
  have hpos : 0 < (C (q : ℝ) * X ^ 2 + C ((s₁ * a₁ : ℤ) : ℝ) * X + C ((s₂ * N : ℤ) : ℝ)).eval x :=
    (TauCeti.quadratic_pos_iff_of_discrim_neg hdisc x).mpr (by exact_mod_cast hq)
  linarith

/-- If `quadDiscrim q a₁ N s₂ = 0`, then a primitive `quadCandPoly q a₁ N s₁ s₂` is reducible
over `ℤ` (Remark (d)(ii)). -/
theorem quadCandPoly_not_irreducible_of_discrim_eq_zero {q a₁ N : ℕ} (hq : 1 ≤ q) {s₁ s₂ : ℤ}
    (hs₁ : s₁ ∈ ({1, -1} : Set ℤ)) (hzero : quadDiscrim q a₁ N s₂ = 0)
    (hprim : (quadCandPoly q a₁ N s₁ s₂).IsPrimitive) :
    ¬ Irreducible (quadCandPoly q a₁ N s₁ s₂) := by
  rw [Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hprim]
  have hmap : (quadCandPoly q a₁ N s₁ s₂).map (Int.castRingHom ℚ) =
      C (q : ℚ) * X ^ 2 + C ((s₁ * a₁ : ℤ) : ℚ) * X + C ((s₂ * N : ℤ) : ℚ) := by
    simp [quadCandPoly_def]
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  have hdisc : discrim (q : ℚ) ((s₁ * a₁ : ℤ) : ℚ) ((s₂ * N : ℤ) : ℚ) = 0 := by
    have hcast : discrim (q : ℚ) ((s₁ * a₁ : ℤ) : ℚ) ((s₂ * N : ℤ) : ℚ) =
        (quadDiscrim q a₁ N s₂ : ℚ) := by
      rw [← discrim_quadCandPoly_eq hs₁]; simp [discrim]
    rw [hcast, hzero, Int.cast_zero]
  have hspl := Polynomial.splits_quadratic_of_discrim_eq_zero hdisc
  have hex : ∃ x : ℚ, (q : ℚ) * x ^ 2 + ((s₁ * a₁ : ℤ) : ℚ) * x + ((s₂ * N : ℤ) : ℚ) = 0 :=
    (Polynomial.splits_quadratic_iff_exists_root hq0).mp hspl
  rw [hmap, not_irreducible_rat_quadratic_iff hq0]
  exact hex

/-- If `0 < quadDiscrim q a₁ N s₂` and `quadCandPoly q a₁ N s₁ s₂` is primitive with `1 ≤ q` and
`s₁ ∈ {1, -1}`, then it fails to be irreducible over `ℤ` iff `quadDiscrim q a₁ N s₂ = c²` for
some `c ≥ 0` (Remark (d)(ii)). -/
theorem quadCandPoly_not_irreducible_iff_of_discrim_pos {q a₁ N : ℕ} (hq : 1 ≤ q) {s₁ s₂ : ℤ}
    (hs₁ : s₁ ∈ ({1, -1} : Set ℤ)) (_ : 0 < quadDiscrim q a₁ N s₂)
    (hprim : (quadCandPoly q a₁ N s₁ s₂).IsPrimitive) :
    ¬ Irreducible (quadCandPoly q a₁ N s₁ s₂) ↔
      ∃ c : ℤ, 0 ≤ c ∧ quadDiscrim q a₁ N s₂ = c ^ 2 := by
  rw [Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hprim]
  have hmap : (quadCandPoly q a₁ N s₁ s₂).map (Int.castRingHom ℚ) =
      C (q : ℚ) * X ^ 2 + C ((s₁ * a₁ : ℤ) : ℚ) * X + C ((s₂ * N : ℤ) : ℚ) := by
    simp [quadCandPoly_def]
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  rw [hmap, not_irreducible_rat_quadratic_iff hq0,
    ← Polynomial.splits_quadratic_iff_exists_root hq0, Polynomial.splits_quadratic_iff_isSquare]
  have hcast : discrim (q : ℚ) ((s₁ * a₁ : ℤ) : ℚ) ((s₂ * N : ℤ) : ℚ) =
      (quadDiscrim q a₁ N s₂ : ℚ) := by
    rw [← discrim_quadCandPoly_eq hs₁]; simp [discrim]
  rw [hcast]
  constructor
  · rintro ⟨x, hx⟩
    have hint : IsIntegral ℤ x := by
      refine ⟨X ^ 2 - C (quadDiscrim q a₁ N s₂), by monicity!, ?_⟩
      simp only [eval₂_sub, eval₂_X_pow, eval₂_C]
      rw [algebraMap_int_eq, eq_intCast, sq, ← hx, sub_self]
    obtain ⟨c, hc⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
    rw [algebraMap_int_eq, eq_intCast] at hc
    have hq_eq : (quadDiscrim q a₁ N s₂ : ℚ) = (|c| : ℚ) ^ 2 := by
      rw [hx, ← hc, ← sq, sq_abs]
    exact ⟨|c|, abs_nonneg c, by exact_mod_cast hq_eq⟩
  · rintro ⟨c, _, hc⟩
    exact ⟨(c : ℚ), by exact_mod_cast (by rw [hc, sq] : quadDiscrim q a₁ N s₂ = c * c)⟩

/-- Equivalence between `quadDiscrim q a₁ N s₂ = c²` and Lang's integrality condition
`A(c) = (a₁² - c²) / (4 s₂ q) = N` (Remark (d)(ii)). -/
theorem quadDiscrim_eq_sq_iff_lang_eq {q a₁ N : ℕ} (hq : 1 ≤ q) {s₂ : ℤ}
    (hs₂ : s₂ ∈ ({1, -1} : Set ℤ)) (c : ℤ) :
    quadDiscrim q a₁ N s₂ = c ^ 2 ↔
      ((a₁ : ℚ) ^ 2 - (c : ℚ) ^ 2) / (4 * (s₂ : ℚ) * (q : ℚ)) = (N : ℚ) := by
  have hs₂0 : (s₂ : ℚ) ≠ 0 := by rcases hs₂ with rfl | rfl <;> norm_num
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  rw [quadDiscrim_def]
  constructor
  · intro h
    have hq_eq : ((a₁ : ℚ) ^ 2 - 4 * (s₂ : ℚ) * (q : ℚ) * (N : ℚ)) = (c : ℚ) ^ 2 := by
      exact_mod_cast h
    field_simp
    linarith
  · intro h
    field_simp at h
    have hq_eq : ((a₁ : ℚ) ^ 2 - 4 * (s₂ : ℚ) * (q : ℚ) * (N : ℚ)) = (c : ℚ) ^ 2 := by linarith
    exact_mod_cast hq_eq

/-- When `0 < quadDiscrim q a₁ N s₂` and `1 ≤ q`, the two quadratic roots satisfy `x₊ < x₋`
(Eq. (4) of Section 1, Remark (d)(ii)). -/
theorem quadCandPoly_root_lt_root_of_discrim_pos {q a₁ N : ℕ} (hq : 1 ≤ q) (s₁ : ℤ) {s₂ : ℤ}
    (hpos : 0 < quadDiscrim q a₁ N s₂) :
    -(1 / (2 * (q : ℝ))) * ((s₁ * a₁ : ℤ) + Real.sqrt (quadDiscrim q a₁ N s₂)) <
      -(1 / (2 * (q : ℝ))) * ((s₁ * a₁ : ℤ) - Real.sqrt (quadDiscrim q a₁ N s₂)) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hd_pos : (0 : ℝ) < (quadDiscrim q a₁ N s₂ : ℝ) := by exact_mod_cast hpos
  have hsqrt_pos : 0 < Real.sqrt (quadDiscrim q a₁ N s₂) := Real.sqrt_pos.mpr hd_pos
  have hc_pos : 0 < 1 / (2 * (q : ℝ)) := by positivity
  nlinarith

/-- When `0 < quadDiscrim q a₁ N s₂`, `1 ≤ q`, and `s₁ ∈ {1, -1}`, the real root multiset of
`quadCandPoly q a₁ N s₁ s₂` is `{x₊, x₋}` (Eq. (4) of Section 1, Remark (d)(ii)). -/
theorem quadCandPoly_roots_eq_of_discrim_pos {q a₁ N : ℕ} (hq : 1 ≤ q) {s₁ s₂ : ℤ}
    (hs₁ : s₁ ∈ ({1, -1} : Set ℤ)) (hpos : 0 < quadDiscrim q a₁ N s₂) :
    ((quadCandPoly q a₁ N s₁ s₂).map (Int.castRingHom ℝ)).roots =
      {-(1 / (2 * (q : ℝ))) * ((s₁ * a₁ : ℤ) + Real.sqrt (quadDiscrim q a₁ N s₂)),
       -(1 / (2 * (q : ℝ))) * ((s₁ * a₁ : ℤ) - Real.sqrt (quadDiscrim q a₁ N s₂))} := by
  have hmap : (quadCandPoly q a₁ N s₁ s₂).map (Int.castRingHom ℝ) =
      C (q : ℝ) * X ^ 2 + C ((s₁ * a₁ : ℤ) : ℝ) * X + C ((s₂ * N : ℤ) : ℝ) := by
    simp [quadCandPoly_def]
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  have hd_nonneg : (0 : ℝ) ≤ (quadDiscrim q a₁ N s₂ : ℝ) := by exact_mod_cast hpos.le
  have hsq : Real.sqrt (quadDiscrim q a₁ N s₂) ^ 2 = (quadDiscrim q a₁ N s₂ : ℝ) :=
    Real.sq_sqrt hd_nonneg
  rw [hmap, Polynomial.roots_quadratic_eq_pair_iff_of_ne_zero' hq0]
  constructor
  · field_simp
    ring
  · field_simp
    rw [show ((s₁ * a₁ : ℤ) + Real.sqrt (quadDiscrim q a₁ N s₂)) *
        ((s₁ * a₁ : ℤ) - Real.sqrt (quadDiscrim q a₁ N s₂)) =
        ((s₁ * a₁ : ℤ) : ℝ) ^ 2 - Real.sqrt (quadDiscrim q a₁ N s₂) ^ 2 by ring]
    rw [hsq, quadDiscrim_def]
    push_cast
    rcases hs₁ with rfl | rfl <;> ring

/-- Exact set of real roots `{x₊, x₋}` of `quadCandPoly q a₁ N s₁ s₂` when
`0 < quadDiscrim q a₁ N s₂`, `1 ≤ q`, and `s₁ ∈ {1, -1}` (Eq. (4) of Section 1, Remark (d)(ii)). -/
theorem quadCandPoly_setOf_aeval_eq_zero_of_discrim_pos {q a₁ N : ℕ} (hq : 1 ≤ q) {s₁ s₂ : ℤ}
    (hs₁ : s₁ ∈ ({1, -1} : Set ℤ)) (hpos : 0 < quadDiscrim q a₁ N s₂) :
    {x : ℝ | Polynomial.aeval x (quadCandPoly q a₁ N s₁ s₂) = 0} =
      {-(1 / (2 * (q : ℝ))) * ((s₁ * a₁ : ℤ) + Real.sqrt (quadDiscrim q a₁ N s₂)),
       -(1 / (2 * (q : ℝ))) * ((s₁ * a₁ : ℤ) - Real.sqrt (quadDiscrim q a₁ N s₂))} := by
  have hP : quadCandPoly q a₁ N s₁ s₂ ≠ 0 :=
    Polynomial.ne_zero_of_natDegree_gt (n := 0) (by rw [quadCandPoly_natDegree hq]; norm_num)
  ext x
  rw [Set.mem_ofPred_eq, ← mem_roots_intCast_iff hP,
    quadCandPoly_roots_eq_of_discrim_pos hq hs₁ hpos]
  simp

/-- When `quadCandPoly q a₁ N s₁ s₂` is primitive and irreducible with `1 ≤ q`, `s₁, s₂ ∈ {1, -1}`,
and `0 < quadDiscrim q a₁ N s₂`, both real roots `x₊` and `x₋` belong to
`cantorRealDegreeSet (q + a₁ + N + 1) 2` (Remark (d)(ii)). -/
theorem quadCandPoly_roots_mem_cantorRealDegreeSet {q a₁ N : ℕ} (hq : 1 ≤ q) {s₁ s₂ : ℤ}
    (hs₁ : s₁ ∈ ({1, -1} : Set ℤ)) (hs₂ : s₂ ∈ ({1, -1} : Set ℤ))
    (hpos : 0 < quadDiscrim q a₁ N s₂) (hprim : (quadCandPoly q a₁ N s₁ s₂).IsPrimitive)
    (hirr : Irreducible (quadCandPoly q a₁ N s₁ s₂)) :
    -(1 / (2 * (q : ℝ))) * ((s₁ * a₁ : ℤ) + Real.sqrt (quadDiscrim q a₁ N s₂)) ∈
        cantorRealDegreeSet (q + a₁ + N + 1) 2 ∧
      -(1 / (2 * (q : ℝ))) * ((s₁ * a₁ : ℤ) - Real.sqrt (quadDiscrim q a₁ N s₂)) ∈
        cantorRealDegreeSet (q + a₁ + N + 1) 2 := by
  have hmem : quadCandPoly q a₁ N s₁ s₂ ∈ cantorPolySet (q + a₁ + N + 1) 2 := by
    rw [mem_cantorPolySet]
    refine ⟨hprim, ?_, hirr, quadCandPoly_natDegree hq s₁ s₂,
      quadCandPoly_cantorHeightPoly hq hs₁ hs₂⟩
    rw [quadCandPoly_def, Polynomial.leadingCoeff_quadratic (by omega)]
    omega
  have hroots := quadCandPoly_roots_eq_of_discrim_pos hq hs₁ hpos
  rw [cantorRealDegreeSet_eq_biUnion_roots]
  constructor <;> exact Set.mem_biUnion hmem (by simp [hroots])

end RemarkDII

end Papers.arxiv_2307_10645
