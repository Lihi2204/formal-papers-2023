module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghurumuruhan Ganesan, "Linear Codes with
   Prescribed Hull Dimension and Minimum Distance", arXiv:2305.07140 (v1),
   https://arxiv.org/abs/2305.07140v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_07140.HullConstruction
public import Papers.arxiv_2305_07140.OrthogonalBasis
public import Mathlib.Algebra.Field.ZMod

/-!
# Theorem 1: Linear Codes with Prescribed Hull Dimension and Minimum Distance

This module formalizes Theorem 1 (`\label{thm_main}`, Section 2, lines 302–310) and its
binomial-unimodality, asymptotic rate-threshold, LCD, and self-orthogonal corollaries from
Ghurumuruhan Ganesan, *"Linear Codes with Prescribed Hull Dimension and Minimum Distance"*
(`arXiv:2305.07140v1`), stated directly on canonical `TauCeti.LinearCode`, `Module.finrank`,
`Submodule.hullDim`, `Submodule.IsLCD`, `Submodule.IsSelfOrthogonal`, `Set.hammingMinDist`,
and `Real.qaryEntropyBase`:

1. **Parameter bounds and prime-power classification (`ParameterBounds`, lines 292, 302–309)**:
   * `dist_le_of_one_add_hullTheta_lt` and `le_and_dist_le_of_one_add_hullTheta_lt`: for $q \ge 2$,
     $k \ge 1$, and $d \ge 1$, Equation (`\ref{q_cond}`) automatically implies $k \le m$ and
     $d \le m$.
   * `card_isPrimePow` and `card_even_or_mod_four_eq_one_or_three`: finite field cardinality $q$
     is a prime power and satisfies either $q$ even, $q \equiv 1 \pmod 4$, or $q \equiv 3 \pmod 4$.
2. **Main Result — Theorem 1 (`MainTheorem`, lines 302–310)**:
   * Case (i) (`exists_code_hullDim_minDist_of_even`): even $q$, $[m + k, k]_q$-code with hull
     dimension $t$ and `Set.hammingMinDist` at least $d$.
   * Case (ii) (`exists_code_hullDim_minDist_of_mod_four_eq_one`): $q \equiv 1 \pmod 4$,
     $[2m + k, k]_q$-code with hull dimension $t$ and `Set.hammingMinDist` at least $2d$.
   * Case (iii) (`exists_code_hullDim_minDist_of_mod_four_eq_three`): $q \equiv 3 \pmod 4$,
     $[3m + k, k]_q$-code with hull dimension $t$ and `Set.hammingMinDist` at least $3d$.
   * Combined statement (`exists_code_hullDim_minDist_main`) and prime-power cardinality
     formulation (`exists_code_hullDim_minDist_of_isPrimePow`).
3. **Corollaries (`Corollaries`, lines 295–296, 323–330)**:
   * Binomial-unimodality sufficient condition (`\ref{q_cond_inf}`):
     `exists_code_hullDim_minDist_of_choose_lt_even`,
     `exists_code_hullDim_minDist_of_choose_lt_mod_four_eq_one`, and
     `exists_code_hullDim_minDist_of_choose_lt_mod_four_eq_three`.
   * Asymptotic rate-threshold existence for $\epsilon < \epsilon_0(\delta, q)$ (lines 328–330):
     `hullRateThreshold_lt_one`, `exists_code_hullDim_minDist_asymptotic_even`, and
     `exists_code_hullDim_minDist_asymptotic_even_of_rpow_lt`.
   * Complementary dual ($t = 0$, LCD) and self-orthogonal ($t = k$) specializations.
4. **Concrete non-degenerate witnesses (`ConcreteWitnesses`)**:
   * Binary $[13, 2]_2$ codes (`ZMod 2`, even $q$), quinary $[14, 2]_5$ codes (`ZMod 5`,
     $q \equiv 1 \pmod 4$), non-prime $[12, 2]_9$ codes (`GaloisField 3 2`, $q = 9 \equiv 1 \pmod 4$
     with $p = 3 \not\equiv 1 \pmod 4$), and ternary $[23, 2]_3$ codes (`ZMod 3`,
     $q \equiv 3 \pmod 4$).

## Main declarations

* `Papers.arxiv_2305_07140.dist_le_of_one_add_hullTheta_lt`,
  `Papers.arxiv_2305_07140.le_and_dist_le_of_one_add_hullTheta_lt`,
  `Papers.arxiv_2305_07140.card_isPrimePow`,
  `Papers.arxiv_2305_07140.card_even_or_mod_four_eq_one_or_three`.
* `Papers.arxiv_2305_07140.exists_code_hullDim_minDist_of_even`,
  `Papers.arxiv_2305_07140.exists_code_hullDim_minDist_of_mod_four_eq_one`,
  `Papers.arxiv_2305_07140.exists_code_hullDim_minDist_of_mod_four_eq_three`,
  `Papers.arxiv_2305_07140.exists_code_hullDim_minDist_main`,
  `Papers.arxiv_2305_07140.exists_code_hullDim_minDist_of_isPrimePow`.
* `Papers.arxiv_2305_07140.exists_code_hullDim_minDist_of_choose_lt_even`,
  `Papers.arxiv_2305_07140.exists_code_hullDim_minDist_of_choose_lt_mod_four_eq_one`,
  `Papers.arxiv_2305_07140.exists_code_hullDim_minDist_of_choose_lt_mod_four_eq_three`,
  `Papers.arxiv_2305_07140.hullRateThreshold_lt_one`,
  `Papers.arxiv_2305_07140.exists_code_hullDim_minDist_asymptotic_even`,
  `Papers.arxiv_2305_07140.exists_code_hullDim_minDist_asymptotic_even_of_rpow_lt`,
  `Papers.arxiv_2305_07140.exists_isLCD_code_minDist_of_even`,
  `Papers.arxiv_2305_07140.exists_isLCD_code_minDist_of_mod_four_eq_one`,
  `Papers.arxiv_2305_07140.exists_isLCD_code_minDist_of_mod_four_eq_three`,
  `Papers.arxiv_2305_07140.exists_isSelfOrthogonal_code_minDist_of_even`,
  `Papers.arxiv_2305_07140.exists_isSelfOrthogonal_code_minDist_of_mod_four_eq_one`,
  `Papers.arxiv_2305_07140.exists_isSelfOrthogonal_code_minDist_of_mod_four_eq_three`.
* `Papers.arxiv_2305_07140.exists_code_zmod_two_hullDim_minDist`,
  `Papers.arxiv_2305_07140.exists_code_zmod_two_of_choose_lt`,
  `Papers.arxiv_2305_07140.exists_code_zmod_five_hullDim_minDist`,
  `Papers.arxiv_2305_07140.exists_code_galoisField_three_two_hullDim_minDist`,
  `Papers.arxiv_2305_07140.exists_code_zmod_three_hullDim_minDist`.

## Source correspondence

* `main.tex` (`arXiv:2305.07140v1`), Section 2:
  * Lines 295–296 (LCD $t = 0$ and self-orthogonal $t = k$):
    `Papers.arxiv_2305_07140.exists_isLCD_code_minDist_of_even`,
    `Papers.arxiv_2305_07140.exists_isLCD_code_minDist_of_mod_four_eq_one`,
    `Papers.arxiv_2305_07140.exists_isLCD_code_minDist_of_mod_four_eq_three`,
    `Papers.arxiv_2305_07140.exists_isSelfOrthogonal_code_minDist_of_even`,
    `Papers.arxiv_2305_07140.exists_isSelfOrthogonal_code_minDist_of_mod_four_eq_one`,
    `Papers.arxiv_2305_07140.exists_isSelfOrthogonal_code_minDist_of_mod_four_eq_three`.
  * Lines 302–310 (Theorem 1, `\label{thm_main}` and `\label{q_cond}`):
    `Papers.arxiv_2305_07140.dist_le_of_one_add_hullTheta_lt`,
    `Papers.arxiv_2305_07140.le_and_dist_le_of_one_add_hullTheta_lt`,
    `Papers.arxiv_2305_07140.exists_code_hullDim_minDist_of_even`,
    `Papers.arxiv_2305_07140.exists_code_hullDim_minDist_of_mod_four_eq_one`,
    `Papers.arxiv_2305_07140.exists_code_hullDim_minDist_of_mod_four_eq_three`,
    `Papers.arxiv_2305_07140.exists_code_hullDim_minDist_main`,
    `Papers.arxiv_2305_07140.exists_code_hullDim_minDist_of_isPrimePow`.
  * Lines 323–330 (`\label{q_cond_inf}` and asymptotic threshold
    $\epsilon < \epsilon_0(\delta, q)$):
    `Papers.arxiv_2305_07140.exists_code_hullDim_minDist_of_choose_lt_even`,
    `Papers.arxiv_2305_07140.exists_code_hullDim_minDist_of_choose_lt_mod_four_eq_one`,
    `Papers.arxiv_2305_07140.exists_code_hullDim_minDist_of_choose_lt_mod_four_eq_three`,
    `Papers.arxiv_2305_07140.exists_code_hullDim_minDist_asymptotic_even`,
    `Papers.arxiv_2305_07140.exists_code_hullDim_minDist_asymptotic_even_of_rpow_lt`.

## Formalization Notes

* Line 412 claims $q = p^r \equiv 1 \pmod 4$ yields $p \equiv 1 \pmod 4$ and
  $a^2 \equiv -1 \pmod p$, which fails for non-prime $q = 9 = 3^2$ (`GaloisField 3 2`); the
  formalization resolves this in `HullConstruction.lean` directly in $\mathbb{F}_q$ and
  instantiates Case (ii) over `GaloisField 3 2` in
  `exists_code_galoisField_three_two_hullDim_minDist`.
-/

public section

noncomputable section

open Finset Function Matrix Module Set

namespace Papers.arxiv_2305_07140

/-! ### Part 1: Parameter bounds and prime-power classification -/

section ParameterBounds

/-- The inequality `1 + hullTheta q m d < q ^ (m + 2 - 2 * k)` with `2 ≤ q`, `1 ≤ k`, and
`1 ≤ d` implies `d ≤ m`. -/
theorem dist_le_of_one_add_hullTheta_lt {q m k d : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k) (hd : 1 ≤ d)
    (hcond : 1 + hullTheta q m d < q ^ (m + 2 - 2 * k)) :
    d ≤ m := by
  by_contra hlt
  have hsub : Finset.range (m + 1) ⊆ Finset.range (d - 1 + 1) :=
    Finset.range_subset_range.mpr (by omega)
  have hvol : q ^ m ≤ TauCeti.hammingBallVolume q m (d - 1) := by
    rw [← TauCeti.hammingBallVolume_self (Nat.le_of_succ_le hq) m,
      TauCeti.hammingBallVolume_def, TauCeti.hammingBallVolume_def]
    exact Finset.sum_le_sum_of_subset hsub
  have htheta : q ^ m ≤ hullTheta q m d := by
    rw [hullTheta_eq_mul_hammingBallVolume hd]
    calc q ^ m = 1 * q ^ m := (one_mul _).symm
      _ ≤ (q - 1) * TauCeti.hammingBallVolume q m (d - 1) :=
        Nat.mul_le_mul (Nat.sub_pos_of_lt hq) hvol
  have hexp : m + 2 - 2 * k ≤ m :=
    Nat.sub_le_of_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hk) m)
  have hpow : q ^ (m + 2 - 2 * k) ≤ q ^ m :=
    Nat.pow_le_pow_right (Nat.zero_lt_of_lt hq) hexp
  exact (hpow.trans (htheta.trans (Nat.le_add_left _ 1))).not_gt hcond

/-- The inequality `1 + hullTheta q m d < q ^ (m + 2 - 2 * k)` with `2 ≤ q`, `1 ≤ k`, and
`1 ≤ d` implies both `k ≤ m` and `d ≤ m`. -/
theorem le_and_dist_le_of_one_add_hullTheta_lt {q m k d : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k)
    (hd : 1 ≤ d) (hcond : 1 + hullTheta q m d < q ^ (m + 2 - 2 * k)) :
    k ≤ m ∧ d ≤ m := by
  have h2k : 2 * k ≤ m := two_mul_le_of_one_add_hullTheta_lt hq hd hcond
  exact ⟨(Nat.le_mul_of_pos_left k two_pos).trans h2k,
    dist_le_of_one_add_hullTheta_lt hq hk hd hcond⟩

/-- The cardinality of a finite field `F` is a prime power. -/
theorem card_isPrimePow (F : Type*) [Field F] [Fintype F] :
    IsPrimePow (Fintype.card F) := by
  obtain ⟨p, -, n, hp, hn⟩ := FiniteField.card' F
  exact hn ▸ hp.isPrimePow.pow n.ne_zero

/-- Exhaustive parity and residue-modulo-`4` classification of the cardinality of a finite field.
-/
theorem card_even_or_mod_four_eq_one_or_three (F : Type*) [Fintype F] :
    Even (Fintype.card F) ∨ Fintype.card F % 4 = 1 ∨ Fintype.card F % 4 = 3 := by
  rcases Nat.even_or_odd (Fintype.card F) with heven | hodd
  · exact Or.inl heven
  · have hmod2 : Fintype.card F % 2 = 1 := Nat.odd_iff.mp hodd
    omega

end ParameterBounds

/-! ### Part 2: Main Existence Theorems -/

section MainTheorem

/-- **Even-cardinality code existence**: over a finite field `F` of even cardinality `q`, if
`1 ≤ k`, `1 ≤ d`, `t ≤ k`, and `1 + hullTheta q m d < q ^ (m + 2 - 2 * k)`, there exists an
`[m + k, k]_q`-code `C₁` with dimension `k`, hull dimension `t`, and `Set.hammingMinDist` at
least `d`. -/
theorem exists_code_hullDim_minDist_of_even {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m k d t : ℕ} (hk : 1 ≤ k) (hd : 1 ≤ d) (ht : t ≤ k)
    (hcond : 1 + hullTheta (Fintype.card F) m d < Fintype.card F ^ (m + 2 - 2 * k))
    (heven : Even (Fintype.card F)) :
    ∃ C₁ : TauCeti.LinearCode F (Fin (m + k)),
      Module.finrank F C₁ = k ∧ C₁.hullDim = t ∧
        d ≤ (C₁ : Set (Fin (m + k) → F)).hammingMinDist := by
  obtain ⟨B, hli, horth, -, hdist⟩ := exists_mutuallyOrthogonal_matrix_minDist hk hd hcond
  exact exists_code_hullDim_minDist_of_basis_even hk ht heven hli horth hdist

/-- **Code existence for `q ≡ 1 (mod 4)`**: over a finite field `F` with
`Fintype.card F % 4 = 1`, if `1 ≤ k`, `1 ≤ d`, `t ≤ k`, and
`1 + hullTheta q m d < q ^ (m + 2 - 2 * k)`, there exists a `[2m + k, k]_q`-code `C₂` with
dimension `k`, hull dimension `t`, and `Set.hammingMinDist` at least `2 * d`. -/
theorem exists_code_hullDim_minDist_of_mod_four_eq_one {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {m k d t : ℕ} (hk : 1 ≤ k) (hd : 1 ≤ d) (ht : t ≤ k)
    (hcond : 1 + hullTheta (Fintype.card F) m d < Fintype.card F ^ (m + 2 - 2 * k))
    (hmod : Fintype.card F % 4 = 1) :
    ∃ C₂ : TauCeti.LinearCode F (Fin (2 * m + k)),
      Module.finrank F C₂ = k ∧ C₂.hullDim = t ∧
        2 * d ≤ (C₂ : Set (Fin (2 * m + k) → F)).hammingMinDist := by
  obtain ⟨B, hli, horth, -, hdist⟩ := exists_mutuallyOrthogonal_matrix_minDist hk hd hcond
  exact exists_code_hullDim_minDist_of_basis_mod_four_eq_one hk ht hmod hli horth hdist

/-- **Code existence for `q ≡ 3 (mod 4)`**: over a finite field `F` with
`Fintype.card F % 4 = 3`, if `1 ≤ k`, `1 ≤ d`, `t ≤ k`, and
`1 + hullTheta q m d < q ^ (m + 2 - 2 * k)`, there exists a `[3m + k, k]_q`-code `C₃` with
dimension `k`, hull dimension `t`, and `Set.hammingMinDist` at least `3 * d`. -/
theorem exists_code_hullDim_minDist_of_mod_four_eq_three {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {m k d t : ℕ} (hk : 1 ≤ k) (hd : 1 ≤ d) (ht : t ≤ k)
    (hcond : 1 + hullTheta (Fintype.card F) m d < Fintype.card F ^ (m + 2 - 2 * k))
    (hmod : Fintype.card F % 4 = 3) :
    ∃ C₃ : TauCeti.LinearCode F (Fin (3 * m + k)),
      Module.finrank F C₃ = k ∧ C₃.hullDim = t ∧
        3 * d ≤ (C₃ : Set (Fin (3 * m + k) → F)).hammingMinDist := by
  obtain ⟨B, hli, horth, -, hdist⟩ := exists_mutuallyOrthogonal_matrix_minDist hk hd hcond
  exact exists_code_hullDim_minDist_of_basis_mod_four_eq_three hk ht hmod hli horth hdist

/-- **Combined code existence across all parity and residue-modulo-`4` regimes**: under `1 ≤ k`,
`1 ≤ d`, `t ≤ k`, and `1 + hullTheta q m d < q ^ (m + 2 - 2 * k)`:
* if `Even q`, there exists an `[m + k, k]_q`-code `C₁` with hull dimension `t` and minimum
  distance at least `d`;
* if `q % 4 = 1`, there exists a `[2m + k, k]_q`-code `C₂` with hull dimension `t` and minimum
  distance at least `2 * d`;
* if `q % 4 = 3`, there exists a `[3m + k, k]_q`-code `C₃` with hull dimension `t` and minimum
  distance at least `3 * d`. -/
theorem exists_code_hullDim_minDist_main {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m k d t : ℕ} (hk : 1 ≤ k) (hd : 1 ≤ d) (ht : t ≤ k)
    (hcond : 1 + hullTheta (Fintype.card F) m d < Fintype.card F ^ (m + 2 - 2 * k)) :
    (Even (Fintype.card F) →
      ∃ C₁ : TauCeti.LinearCode F (Fin (m + k)),
        Module.finrank F C₁ = k ∧ C₁.hullDim = t ∧
          d ≤ (C₁ : Set (Fin (m + k) → F)).hammingMinDist) ∧
    (Fintype.card F % 4 = 1 →
      ∃ C₂ : TauCeti.LinearCode F (Fin (2 * m + k)),
        Module.finrank F C₂ = k ∧ C₂.hullDim = t ∧
          2 * d ≤ (C₂ : Set (Fin (2 * m + k) → F)).hammingMinDist) ∧
    (Fintype.card F % 4 = 3 →
      ∃ C₃ : TauCeti.LinearCode F (Fin (3 * m + k)),
        Module.finrank F C₃ = k ∧ C₃.hullDim = t ∧
          3 * d ≤ (C₃ : Set (Fin (3 * m + k) → F)).hammingMinDist) :=
  ⟨exists_code_hullDim_minDist_of_even hk hd ht hcond,
   exists_code_hullDim_minDist_of_mod_four_eq_one hk hd ht hcond,
   exists_code_hullDim_minDist_of_mod_four_eq_three hk hd ht hcond⟩

/-- **Prime-power `q` existence**: for any prime power `q` and integers `m, k, d, t` with `1 ≤ k`,
`1 ≤ d`, `t ≤ k`, and `1 + hullTheta q m d < q ^ (m + 2 - 2 * k)`, there exists a finite field `F`
of cardinality `q` satisfying all three parity/residue-modulo-`4` existence statements. -/
theorem exists_code_hullDim_minDist_of_isPrimePow {q m k d t : ℕ} (hq : IsPrimePow q)
    (hk : 1 ≤ k) (hd : 1 ≤ d) (ht : t ≤ k)
    (hcond : 1 + hullTheta q m d < q ^ (m + 2 - 2 * k)) :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : DecidableEq F),
      Fintype.card F = q ∧
      (Even q →
        ∃ C₁ : TauCeti.LinearCode F (Fin (m + k)),
          Module.finrank F C₁ = k ∧ C₁.hullDim = t ∧
            d ≤ (C₁ : Set (Fin (m + k) → F)).hammingMinDist) ∧
      (q % 4 = 1 →
        ∃ C₂ : TauCeti.LinearCode F (Fin (2 * m + k)),
          Module.finrank F C₂ = k ∧ C₂.hullDim = t ∧
            2 * d ≤ (C₂ : Set (Fin (2 * m + k) → F)).hammingMinDist) ∧
      (q % 4 = 3 →
        ∃ C₃ : TauCeti.LinearCode F (Fin (3 * m + k)),
          Module.finrank F C₃ = k ∧ C₃.hullDim = t ∧
            3 * d ≤ (C₃ : Set (Fin (3 * m + k) → F)).hammingMinDist) := by
  classical
  rw [isPrimePow_nat_iff] at hq
  obtain ⟨p, r, hp, hr, rfl⟩ := hq
  have : Fact p.Prime := ⟨hp⟩
  let : Fintype (GaloisField p r) := Fintype.ofFinite _
  have hcard : Fintype.card (GaloisField p r) = p ^ r := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p r hr.ne']
  have hmain := exists_code_hullDim_minDist_main (F := GaloisField p r) hk hd ht
    (hcard.symm ▸ hcond)
  refine ⟨GaloisField p r, inferInstance, inferInstance, inferInstance, hcard, ?_, ?_, ?_⟩
  · intro heven; exact hmain.1 (hcard.symm ▸ heven)
  · intro hmod; exact hmain.2.1 (hcard.symm ▸ hmod)
  · intro hmod; exact hmain.2.2 (hcard.symm ▸ hmod)

end MainTheorem

/-! ### Part 3: Binomial unimodality, asymptotic rate, LCD & self-orthogonal corollaries -/

section Corollaries

/-- **Existence under the binomial unimodality bound (even `q`)**: for `1 ≤ k`, `1 ≤ d`,
`2 * (d - 1) ≤ m`, `t ≤ k`, and even `q`, if `(d + 1) * m.choose (d - 1) < q ^ (m + 2 - 2 * k - d)`,
there exists an `[m + k, k]_q`-code `C₁` with hull dimension `t` and minimum distance at least `d`.
-/
theorem exists_code_hullDim_minDist_of_choose_lt_even {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {m k d t : ℕ} (hk : 1 ≤ k) (hd : 1 ≤ d) (hm : 2 * (d - 1) ≤ m) (ht : t ≤ k)
    (hlt : (d + 1) * m.choose (d - 1) < Fintype.card F ^ (m + 2 - 2 * k - d))
    (heven : Even (Fintype.card F)) :
    ∃ C₁ : TauCeti.LinearCode F (Fin (m + k)),
      Module.finrank F C₁ = k ∧ C₁.hullDim = t ∧
        d ≤ (C₁ : Set (Fin (m + k) → F)).hammingMinDist :=
  exists_code_hullDim_minDist_of_even hk hd ht
    (one_add_hullTheta_lt_of_choose_lt Fintype.one_lt_card hd hm hlt) heven

/-- **Existence under the binomial unimodality bound (`q ≡ 1 (mod 4)`)**: for `1 ≤ k`, `1 ≤ d`,
`2 * (d - 1) ≤ m`, `t ≤ k`, and `q % 4 = 1`, if
`(d + 1) * m.choose (d - 1) < q ^ (m + 2 - 2 * k - d)`, there exists a `[2m + k, k]_q`-code `C₂`
with hull dimension `t` and minimum distance at least `2 * d`. -/
theorem exists_code_hullDim_minDist_of_choose_lt_mod_four_eq_one {F : Type*} [Field F]
    [Fintype F] [DecidableEq F] {m k d t : ℕ} (hk : 1 ≤ k) (hd : 1 ≤ d)
    (hm : 2 * (d - 1) ≤ m) (ht : t ≤ k)
    (hlt : (d + 1) * m.choose (d - 1) < Fintype.card F ^ (m + 2 - 2 * k - d))
    (hmod : Fintype.card F % 4 = 1) :
    ∃ C₂ : TauCeti.LinearCode F (Fin (2 * m + k)),
      Module.finrank F C₂ = k ∧ C₂.hullDim = t ∧
        2 * d ≤ (C₂ : Set (Fin (2 * m + k) → F)).hammingMinDist :=
  exists_code_hullDim_minDist_of_mod_four_eq_one hk hd ht
    (one_add_hullTheta_lt_of_choose_lt Fintype.one_lt_card hd hm hlt) hmod

/-- **Existence under the binomial unimodality bound (`q ≡ 3 (mod 4)`)**: for `1 ≤ k`, `1 ≤ d`,
`2 * (d - 1) ≤ m`, `t ≤ k`, and `q % 4 = 3`, if
`(d + 1) * m.choose (d - 1) < q ^ (m + 2 - 2 * k - d)`, there exists a `[3m + k, k]_q`-code `C₃`
with hull dimension `t` and minimum distance at least `3 * d`. -/
theorem exists_code_hullDim_minDist_of_choose_lt_mod_four_eq_three {F : Type*} [Field F]
    [Fintype F] [DecidableEq F] {m k d t : ℕ} (hk : 1 ≤ k) (hd : 1 ≤ d)
    (hm : 2 * (d - 1) ≤ m) (ht : t ≤ k)
    (hlt : (d + 1) * m.choose (d - 1) < Fintype.card F ^ (m + 2 - 2 * k - d))
    (hmod : Fintype.card F % 4 = 3) :
    ∃ C₃ : TauCeti.LinearCode F (Fin (3 * m + k)),
      Module.finrank F C₃ = k ∧ C₃.hullDim = t ∧
        3 * d ≤ (C₃ : Set (Fin (3 * m + k) → F)).hammingMinDist :=
  exists_code_hullDim_minDist_of_mod_four_eq_three hk hd ht
    (one_add_hullTheta_lt_of_choose_lt Fintype.one_lt_card hd hm hlt) hmod

/-- For $q > 1$ and $0 < \delta < 1$, the rate threshold satisfies
$\epsilon_0(\delta, q) < 1$ (indeed $< 1/2$, so any $\epsilon < \epsilon_0(\delta, q)$
satisfies $\epsilon < 1$). -/
theorem hullRateThreshold_lt_one {q : ℝ} (hq : 1 < q) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    hullRateThreshold δ q < 1 := by
  have hlog_pos : 0 < Real.logb 2 q := Real.logb_pos (by norm_num) hq
  have hent_pos : 0 < Real.qaryEntropyBase 2 δ :=
    Real.qaryEntropyBase_pos (by decide : 2 ≤ 2) hδ0 hδ1
  have hdiv_pos : 0 < Real.qaryEntropyBase 2 δ / Real.logb 2 q := div_pos hent_pos hlog_pos
  rw [hullRateThreshold_def]
  linarith

/-- **Asymptotic code existence under $\epsilon < \epsilon_0(\delta, q)$**: for even finite-field
cardinality $q$, $0 < \delta < 1/2$, and $0 < \gamma < \epsilon < \epsilon_0(\delta, q)$, for all
sufficiently large $m$ there exists an
$[m + \lfloor \epsilon m \rfloor, \lfloor \epsilon m \rfloor]_q$-code $\mathcal{C}_1$ with hull
dimension $\lfloor \gamma m \rfloor$ and minimum distance at least $\lfloor \delta m \rfloor$. -/
theorem exists_code_hullDim_minDist_asymptotic_even {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {δ ε γ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hγ0 : 0 < γ) (hγε : γ < ε)
    (hε : ε < hullRateThreshold δ (Fintype.card F))
    (heven : Even (Fintype.card F)) :
    ∃ M : ℕ, ∀ m ≥ M,
      ∃ C₁ : TauCeti.LinearCode F (Fin (m + ⌊ε * m⌋₊)),
        Module.finrank F C₁ = ⌊ε * m⌋₊ ∧ C₁.hullDim = ⌊γ * m⌋₊ ∧
          ⌊δ * m⌋₊ ≤ (C₁ : Set (Fin (m + ⌊ε * m⌋₊) → F)).hammingMinDist := by
  have hε0 : 0 < ε := hγ0.trans hγε
  obtain ⟨M₁, hM₁⟩ := eventually_choose_lt_of_lt_hullRateThreshold (q := Fintype.card F)
    Fintype.one_lt_card hδ0 hδ1 hε0.le hε
  refine ⟨max M₁ ⌈1 / ε⌉₊, fun m hm ↦ ?_⟩
  have hm₁ : M₁ ≤ m := le_trans (le_max_left _ _) hm
  have hm_ceil : ⌈1 / ε⌉₊ ≤ m := le_trans (le_max_right _ _) hm
  obtain ⟨hd, h2d, -, hchoose⟩ := hM₁ m hm₁
  have hk : 1 ≤ ⌊ε * m⌋₊ := (Nat.le_floor_iff (by positivity)).mpr (by
    simpa using (div_le_iff₀' hε0).mp ((Nat.le_ceil _).trans (by exact_mod_cast hm_ceil)))
  have ht : ⌊γ * m⌋₊ ≤ ⌊ε * m⌋₊ :=
    Nat.floor_mono (mul_le_mul_of_nonneg_right hγε.le (Nat.cast_nonneg m))
  exact exists_code_hullDim_minDist_of_choose_lt_even hk hd h2d ht hchoose heven

/-- **Asymptotic code existence in terms of $2^{H(\delta)} < q^{1 - 2\epsilon - \delta}$**: for
even finite-field cardinality $q$, $0 < \delta < 1/2$, $0 < \gamma < \epsilon$, and
$2^{H(\delta)} < q^{1 - 2\epsilon - \delta}$, for all sufficiently large $m$ there exists an
$[m + \lfloor \epsilon m \rfloor, \lfloor \epsilon m \rfloor]_q$-code with hull dimension
$\lfloor \gamma m \rfloor$ and minimum distance at least $\lfloor \delta m \rfloor$. -/
theorem exists_code_hullDim_minDist_asymptotic_even_of_rpow_lt {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {δ ε γ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hγ0 : 0 < γ) (hγε : γ < ε)
    (hpow : (2 : ℝ) ^ Real.qaryEntropyBase 2 δ < (Fintype.card F : ℝ) ^ (1 - 2 * ε - δ))
    (heven : Even (Fintype.card F)) :
    ∃ M : ℕ, ∀ m ≥ M,
      ∃ C₁ : TauCeti.LinearCode F (Fin (m + ⌊ε * m⌋₊)),
        Module.finrank F C₁ = ⌊ε * m⌋₊ ∧ C₁.hullDim = ⌊γ * m⌋₊ ∧
          ⌊δ * m⌋₊ ≤ (C₁ : Set (Fin (m + ⌊ε * m⌋₊) → F)).hammingMinDist := by
  have hq1 : (1 : ℝ) < Fintype.card F :=
    by exact_mod_cast (Fintype.one_lt_card : 1 < Fintype.card F)
  exact exists_code_hullDim_minDist_asymptotic_even hδ0 hδ1 hγ0 hγε
    ((rpow_qaryEntropyBase_lt_iff_lt_hullRateThreshold hq1 δ ε).mp hpow) heven

/-- **Complementary dual (LCD, $t = 0$) existence (even $q$)**: when $q$ is even, $k \ge 1$,
$d \ge 1$, and $1 + \theta(q, m, d) < q^{m + 2 - 2k}$, there exists an $[m + k, k]_q$-LCD code
$\mathcal{C}_1$ with minimum distance at least $d$. -/
theorem exists_isLCD_code_minDist_of_even {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m k d : ℕ} (hk : 1 ≤ k) (hd : 1 ≤ d)
    (hcond : 1 + hullTheta (Fintype.card F) m d < Fintype.card F ^ (m + 2 - 2 * k))
    (heven : Even (Fintype.card F)) :
    ∃ C₁ : TauCeti.LinearCode F (Fin (m + k)),
      Module.finrank F C₁ = k ∧ C₁.IsLCD ∧
        d ≤ (C₁ : Set (Fin (m + k) → F)).hammingMinDist := by
  obtain ⟨C₁, hdim, hhull, hdist⟩ :=
    exists_code_hullDim_minDist_of_even hk hd (Nat.zero_le k) hcond heven
  exact ⟨C₁, hdim, (hullDim_eq_zero_iff_isLCD C₁).mp hhull, hdist⟩

/-- **Complementary dual (LCD, $t = 0$) existence ($q \equiv 1 \pmod 4$)**: when
$q \equiv 1 \pmod 4$, $k \ge 1$, $d \ge 1$, and $1 + \theta(q, m, d) < q^{m + 2 - 2k}$, there
exists a $[2m + k, k]_q$-LCD code $\mathcal{C}_2$ with minimum distance at least $2d$. -/
theorem exists_isLCD_code_minDist_of_mod_four_eq_one {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {m k d : ℕ} (hk : 1 ≤ k) (hd : 1 ≤ d)
    (hcond : 1 + hullTheta (Fintype.card F) m d < Fintype.card F ^ (m + 2 - 2 * k))
    (hmod : Fintype.card F % 4 = 1) :
    ∃ C₂ : TauCeti.LinearCode F (Fin (2 * m + k)),
      Module.finrank F C₂ = k ∧ C₂.IsLCD ∧
        2 * d ≤ (C₂ : Set (Fin (2 * m + k) → F)).hammingMinDist := by
  obtain ⟨C₂, hdim, hhull, hdist⟩ :=
    exists_code_hullDim_minDist_of_mod_four_eq_one hk hd (Nat.zero_le k) hcond hmod
  exact ⟨C₂, hdim, (hullDim_eq_zero_iff_isLCD C₂).mp hhull, hdist⟩

/-- **Complementary dual (LCD, $t = 0$) existence ($q \equiv 3 \pmod 4$)**: when
$q \equiv 3 \pmod 4$, $k \ge 1$, $d \ge 1$, and $1 + \theta(q, m, d) < q^{m + 2 - 2k}$, there
exists a $[3m + k, k]_q$-LCD code $\mathcal{C}_3$ with minimum distance at least $3d$. -/
theorem exists_isLCD_code_minDist_of_mod_four_eq_three {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {m k d : ℕ} (hk : 1 ≤ k) (hd : 1 ≤ d)
    (hcond : 1 + hullTheta (Fintype.card F) m d < Fintype.card F ^ (m + 2 - 2 * k))
    (hmod : Fintype.card F % 4 = 3) :
    ∃ C₃ : TauCeti.LinearCode F (Fin (3 * m + k)),
      Module.finrank F C₃ = k ∧ C₃.IsLCD ∧
        3 * d ≤ (C₃ : Set (Fin (3 * m + k) → F)).hammingMinDist := by
  obtain ⟨C₃, hdim, hhull, hdist⟩ :=
    exists_code_hullDim_minDist_of_mod_four_eq_three hk hd (Nat.zero_le k) hcond hmod
  exact ⟨C₃, hdim, (hullDim_eq_zero_iff_isLCD C₃).mp hhull, hdist⟩

/-- **Self-orthogonal ($t = k$) existence (even $q$)**: when $q$ is even, $k \ge 1$, $d \ge 1$,
and $1 + \theta(q, m, d) < q^{m + 2 - 2k}$, there exists an $[m + k, k]_q$ self-orthogonal code
$\mathcal{C}_1$ with minimum distance at least $d$. -/
theorem exists_isSelfOrthogonal_code_minDist_of_even {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {m k d : ℕ} (hk : 1 ≤ k) (hd : 1 ≤ d)
    (hcond : 1 + hullTheta (Fintype.card F) m d < Fintype.card F ^ (m + 2 - 2 * k))
    (heven : Even (Fintype.card F)) :
    ∃ C₁ : TauCeti.LinearCode F (Fin (m + k)),
      Module.finrank F C₁ = k ∧ C₁.IsSelfOrthogonal ∧
        d ≤ (C₁ : Set (Fin (m + k) → F)).hammingMinDist := by
  obtain ⟨C₁, hdim, hhull, hdist⟩ :=
    exists_code_hullDim_minDist_of_even hk hd le_rfl hcond heven
  exact ⟨C₁, hdim, (hullDim_eq_finrank_iff_isSelfOrthogonal C₁).mp (hhull.trans hdim.symm), hdist⟩

/-- **Self-orthogonal ($t = k$) existence ($q \equiv 1 \pmod 4$)**: when $q \equiv 1 \pmod 4$,
$k \ge 1$, $d \ge 1$, and $1 + \theta(q, m, d) < q^{m + 2 - 2k}$, there exists a $[2m + k, k]_q$
self-orthogonal code $\mathcal{C}_2$ with minimum distance at least $2d$. -/
theorem exists_isSelfOrthogonal_code_minDist_of_mod_four_eq_one {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {m k d : ℕ} (hk : 1 ≤ k) (hd : 1 ≤ d)
    (hcond : 1 + hullTheta (Fintype.card F) m d < Fintype.card F ^ (m + 2 - 2 * k))
    (hmod : Fintype.card F % 4 = 1) :
    ∃ C₂ : TauCeti.LinearCode F (Fin (2 * m + k)),
      Module.finrank F C₂ = k ∧ C₂.IsSelfOrthogonal ∧
        2 * d ≤ (C₂ : Set (Fin (2 * m + k) → F)).hammingMinDist := by
  obtain ⟨C₂, hdim, hhull, hdist⟩ :=
    exists_code_hullDim_minDist_of_mod_four_eq_one hk hd le_rfl hcond hmod
  exact ⟨C₂, hdim, (hullDim_eq_finrank_iff_isSelfOrthogonal C₂).mp (hhull.trans hdim.symm), hdist⟩

/-- **Self-orthogonal ($t = k$) existence ($q \equiv 3 \pmod 4$)**: when $q \equiv 3 \pmod 4$,
$k \ge 1$, $d \ge 1$, and $1 + \theta(q, m, d) < q^{m + 2 - 2k}$, there exists a $[3m + k, k]_q$
self-orthogonal code $\mathcal{C}_3$ with minimum distance at least $3d$. -/
theorem exists_isSelfOrthogonal_code_minDist_of_mod_four_eq_three {F : Type*} [Field F]
    [Fintype F] [DecidableEq F] {m k d : ℕ} (hk : 1 ≤ k) (hd : 1 ≤ d)
    (hcond : 1 + hullTheta (Fintype.card F) m d < Fintype.card F ^ (m + 2 - 2 * k))
    (hmod : Fintype.card F % 4 = 3) :
    ∃ C₃ : TauCeti.LinearCode F (Fin (3 * m + k)),
      Module.finrank F C₃ = k ∧ C₃.IsSelfOrthogonal ∧
        3 * d ≤ (C₃ : Set (Fin (3 * m + k) → F)).hammingMinDist := by
  obtain ⟨C₃, hdim, hhull, hdist⟩ :=
    exists_code_hullDim_minDist_of_mod_four_eq_three hk hd le_rfl hcond hmod
  exact ⟨C₃, hdim, (hullDim_eq_finrank_iff_isSelfOrthogonal C₃).mp (hhull.trans hdim.symm), hdist⟩

end Corollaries

/-! ### Part 4: Concrete non-degenerate witnesses across all three field parity regimes -/

section ConcreteWitnesses

private local instance instFactPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
private local instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩
private local instance instFintypeGaloisFieldThreeTwoMain : Fintype (GaloisField 3 2) :=
  Fintype.ofFinite _
/-- Local `DecidableEq` instance for `GaloisField 3 2` used in the $\mathbb{F}_9$ code witness. -/
local instance instDecidableEqGaloisFieldThreeTwo : DecidableEq (GaloisField 3 2) :=
  Classical.decEq _

/-- **Concrete binary witness ($q = 2$, even)**: with $m = 11$, $k = 2$, and $d = 2$
($1 + \theta(2, 11, 2) = 13 < 2^9 = 512$), for every hull dimension $t \in \{0, 1, 2\}$ (covering
LCD $t = 0$, intermediate hull $t = 1$, and self-orthogonal $t = 2$) there exists a binary
$[13, 2]_2$-code $\mathcal{C}_1 \subseteq \mathbb{F}_2^{13}$ with dimension $2$, hull dimension
$t$, and `Set.hammingMinDist` at least $2$. -/
theorem exists_code_zmod_two_hullDim_minDist {t : ℕ} (ht : t ≤ 2) :
    ∃ C₁ : TauCeti.LinearCode (ZMod 2) (Fin 13),
      Module.finrank (ZMod 2) C₁ = 2 ∧ C₁.hullDim = t ∧
        2 ≤ (C₁ : Set (Fin 13 → ZMod 2)).hammingMinDist := by
  have hcond :
      1 + hullTheta (Fintype.card (ZMod 2)) 11 2 <
        Fintype.card (ZMod 2) ^ (11 + 2 - 2 * 2) := by
    rw [ZMod.card, hullTheta_def]; decide
  have heven : Even (Fintype.card (ZMod 2)) := by
    rw [ZMod.card]; exact even_two
  exact exists_code_hullDim_minDist_of_even (m := 11) (k := 2) (d := 2)
    (by decide) (by decide) ht hcond heven

/-- **Concrete binary witness under the binomial unimodality bound ($q = 2$, even)**: with
$m = 11$, $k = 2$, and $d = 2$ ($(2 + 1) \binom{11}{1} = 33 < 2^7 = 128$), for every $t \le 2$ there
exists a binary $[13, 2]_2$-code $\mathcal{C}_1 \subseteq \mathbb{F}_2^{13}$ with dimension $2$,
hull dimension $t$, and `Set.hammingMinDist` at least $2$. -/
theorem exists_code_zmod_two_of_choose_lt {t : ℕ} (ht : t ≤ 2) :
    ∃ C₁ : TauCeti.LinearCode (ZMod 2) (Fin 13),
      Module.finrank (ZMod 2) C₁ = 2 ∧ C₁.hullDim = t ∧
        2 ≤ (C₁ : Set (Fin 13 → ZMod 2)).hammingMinDist := by
  have hlt :
      (2 + 1) * Nat.choose 11 (2 - 1) <
        Fintype.card (ZMod 2) ^ (11 + 2 - 2 * 2 - 2) := by
    rw [ZMod.card]; decide
  have heven : Even (Fintype.card (ZMod 2)) := by
    rw [ZMod.card]; exact even_two
  exact exists_code_hullDim_minDist_of_choose_lt_even (m := 11) (k := 2) (d := 2)
    (by decide) (by decide) (by decide) ht hlt heven

/-- **Concrete quinary witness ($q = 5 \equiv 1 \pmod 4$)**: with $m = 6$, $k = 2$, and $d = 2$
($1 + \theta(5, 6, 2) = 101 < 5^4 = 625$), for every hull dimension $t \in \{0, 1, 2\}$ there
exists a quinary $[14, 2]_5$-code $\mathcal{C}_2 \subseteq \mathbb{F}_5^{14}$ with dimension $2$,
hull dimension $t$, and `Set.hammingMinDist` at least $2d = 4$. -/
theorem exists_code_zmod_five_hullDim_minDist {t : ℕ} (ht : t ≤ 2) :
    ∃ C₂ : TauCeti.LinearCode (ZMod 5) (Fin 14),
      Module.finrank (ZMod 5) C₂ = 2 ∧ C₂.hullDim = t ∧
        4 ≤ (C₂ : Set (Fin 14 → ZMod 5)).hammingMinDist := by
  have hcond :
      1 + hullTheta (Fintype.card (ZMod 5)) 6 2 <
        Fintype.card (ZMod 5) ^ (6 + 2 - 2 * 2) := by
    rw [ZMod.card, hullTheta_def]; decide
  have hmod : Fintype.card (ZMod 5) % 4 = 1 := by rw [ZMod.card]
  exact exists_code_hullDim_minDist_of_mod_four_eq_one (m := 6) (k := 2) (d := 2)
    (by decide) (by decide) ht hcond hmod

/-- **Non-prime witness over $\mathbb{F}_9 = \mathrm{GaloisField}\,3\,2$ ($q = 9 \equiv 1 \pmod 4$
with characteristic $p = 3 \not\equiv 1 \pmod 4$)**: with $m = 5$, $k = 2$, and $d = 2$
($1 + \theta(9, 5, 2) = 329 < 9^3 = 729$), for every hull dimension $t \in \{0, 1, 2\}$ there
exists a $[12, 2]_9$-code over `GaloisField 3 2` with dimension $2$, hull dimension $t$, and
`Set.hammingMinDist` at least $2d = 4$. -/
theorem exists_code_galoisField_three_two_hullDim_minDist {t : ℕ} (ht : t ≤ 2) :
    ∃ C₂ : TauCeti.LinearCode (GaloisField 3 2) (Fin 12),
      Module.finrank (GaloisField 3 2) C₂ = 2 ∧ C₂.hullDim = t ∧
        4 ≤ (C₂ : Set (Fin 12 → GaloisField 3 2)).hammingMinDist := by
  have hcard : Fintype.card (GaloisField 3 2) = 9 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 3 2 (by decide)]; norm_num
  have hcond :
      1 + hullTheta (Fintype.card (GaloisField 3 2)) 5 2 <
        Fintype.card (GaloisField 3 2) ^ (5 + 2 - 2 * 2) := by
    rw [hcard, hullTheta_def]; decide
  have hmod : Fintype.card (GaloisField 3 2) % 4 = 1 := by rw [hcard]
  exact exists_code_hullDim_minDist_of_mod_four_eq_one (m := 5) (k := 2) (d := 2)
    (by decide) (by decide) ht hcond hmod

/-- **Concrete ternary witness ($q = 3 \equiv 3 \pmod 4$)**: with $m = 7$, $k = 2$, and $d = 2$
($1 + \theta(3, 7, 2) = 31 < 3^5 = 243$), for every hull dimension $t \in \{0, 1, 2\}$ there exists
a ternary $[23, 2]_3$-code $\mathcal{C}_3 \subseteq \mathbb{F}_3^{23}$ with dimension $2$, hull
dimension $t$, and `Set.hammingMinDist` at least $3d = 6$. -/
theorem exists_code_zmod_three_hullDim_minDist {t : ℕ} (ht : t ≤ 2) :
    ∃ C₃ : TauCeti.LinearCode (ZMod 3) (Fin 23),
      Module.finrank (ZMod 3) C₃ = 2 ∧ C₃.hullDim = t ∧
        6 ≤ (C₃ : Set (Fin 23 → ZMod 3)).hammingMinDist := by
  have hcond :
      1 + hullTheta (Fintype.card (ZMod 3)) 7 2 <
        Fintype.card (ZMod 3) ^ (7 + 2 - 2 * 2) := by
    rw [ZMod.card, hullTheta_def]; decide
  have hmod : Fintype.card (ZMod 3) % 4 = 3 := by rw [ZMod.card]
  exact exists_code_hullDim_minDist_of_mod_four_eq_three (m := 7) (k := 2) (d := 2)
    (by decide) (by decide) ht hcond hmod

end ConcreteWitnesses

end Papers.arxiv_2305_07140
