module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Om Prakash, Shikha Patel, Habibul Islam,
   "$\mathbb{F}_q\mathcal{R}$-skew cyclic codes and their application to quantum codes",
   arXiv:2305.10404 (v1), https://arxiv.org/abs/2305.10404. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_10404.FiniteFieldCheckers

/-!
# Table 1 Ternary Codes ($q = 9$): Rows 1, 3, and 4

Formalization of the ternary ($q = 9$) codes in Table 1 (`\label{tab2}`, lines 476–528) of Om
Prakash, Shikha Patel, and Habibul Islam, *"$\mathbb{F}_q\mathcal{R}$-skew cyclic codes and their
application to quantum codes"* (`arXiv:2305.10404v1`), over $\mathbb{F}_9$ (`F9`) with Frobenius
automorphism $\Theta = \text{frobF9}$ and Gray matrix $M = \text{benchmarkMatrix } \mathbb{F}_9$,
under standard Lean axioms. (Table 1 Row 2 is Section 5 Example 2, formalized in
`Section5Example2.lean`.)

1. **Row 1 (`(9, 49, 40)`, line 494)**: factorizations $x^7 - 1 = q_{\mathrm{wt2}} f$,
   $f f^* \mid x^7 - 1 \mid x^{49} - 1$, $x^{40} - 1 = h_i g_i$, and $h_i^\dagger h_i = q_{i}
   (x^{40} - 1)$; exact parameters $[129, 124, 2]_9$ (`hasCodeParameters_mixedGrayCode_codeRow1`)
   and $[[129, 119, 2]]_9$ (`hasQuantumParameters_cssCode_codeRow1`); refutations of the claimed
   distance $3$ and the comparison against Edel's $[[129, 118, 3]]_9$ code. Note also the line 528
   prose typo writing $x^3 + w x + w^7 x + 2$ for the decreasing-order vector $1 w w^7 2$
   ($x^3 + w x^2 + w^7 x + 2$).
2. **Row 3 (`(9, 75, 30)`, line 498)**: length/dimension discrepancy
   (`table1_row3_length_erratum`), $g_1(0) = 0$ hence $g_1 \nmid_R x^{30} - 1$
   (`not_exists_mul_g1Row3_eq_X_pow_30_sub_one`), together with verification of the valid
   components ($f \mid x^5 - 1 \mid x^{75} - 1$, $f f^* \mid x^{15} - 1 \mid x^{75} - 1$,
   $h_2 g_2 = x^{30} - 1$, $h_2^\dagger h_2 = q_2 (x^{30} - 1)$, and the weight-$2$ codeword from
   $x^5 - 1$ in $\mathcal{C}' \setminus (\mathcal{C}')^\perp$).
3. **Row 4 (`(9, 729, 20)`, line 500)**: exact algebraic proofs of $f = (x - 1)^4 \mid x^9 - 1 \mid
   x^{729} - 1$ and $f f^* = (x - 1)^8 \mid x^9 - 1 \mid x^{729} - 1$, classical code parameters
   $[769, 762, 2]_9$ (`hasCodeParameters_mixedGrayCode_codeRow4`, refuting $d = 3$), and exact
   non-zero remainder refutations showing that neither $h_1^\dagger h_1$ nor $h_2^\dagger h_2$ is
   right-divisible by $x^{20} - 1$, so neither $\mathcal{C}_1$, $\mathcal{C}_2$, $\mathcal{C}$,
   nor $\varphi_M(\mathcal{C})$ is dual-containing
   (`not_euclideanDual_le_mixedGrayCode_codeRow4`, `not_isMixedDualContaining_codeRow4`), alongside
   `cssMinDist ≤ 2`.

## Main declarations

* `Papers.«arxiv-2305.10404».table1F9Basis`,
  `Papers.«arxiv-2305.10404».codeRow1`,
  `Papers.«arxiv-2305.10404».hasCodeParameters_mixedGrayCode_codeRow1`,
  `Papers.«arxiv-2305.10404».hasQuantumParameters_cssCode_codeRow1`,
  `Papers.«arxiv-2305.10404».not_hasCodeParameters_mixedGrayCode_codeRow1_three`,
  `Papers.«arxiv-2305.10404».not_hasQuantumParameters_cssCode_codeRow1_three`,
  `Papers.«arxiv-2305.10404».not_isBetterQuantumCode_codeRow1_vs_edel`.
* `Papers.«arxiv-2305.10404».table1_row3_length_erratum`,
  `Papers.«arxiv-2305.10404».not_exists_mul_g1Row3_eq_X_pow_30_sub_one`,
  `Papers.«arxiv-2305.10404».fRow3_mul_fRow3_reverse_dvd`,
  `Papers.«arxiv-2305.10404».weightTwo_wordRow3Alpha_props`.
* `Papers.«arxiv-2305.10404».codeRow4`,
  `Papers.«arxiv-2305.10404».hasCodeParameters_mixedGrayCode_codeRow4`,
  `Papers.«arxiv-2305.10404».not_hasCodeParameters_mixedGrayCode_codeRow4_three`,
  `Papers.«arxiv-2305.10404».not_exists_mul_X_pow_20_sub_one_dagger_h1Row4`,
  `Papers.«arxiv-2305.10404».not_exists_mul_X_pow_20_sub_one_dagger_h2Row4`,
  `Papers.«arxiv-2305.10404».not_euclideanDual_le_codeRow4Beta1`,
  `Papers.«arxiv-2305.10404».not_euclideanDual_le_codeRow4Beta2`,
  `Papers.«arxiv-2305.10404».not_euclideanDual_le_mixedGrayCode_codeRow4`,
  `Papers.«arxiv-2305.10404».not_isMixedDualContaining_codeRow4`.

## Source correspondence & errata

* `Quantum_codes_from_FqR-skew_cyclic_codes.tex`:
  Table 1 (`\label{tab2}`, lines 476–528), Rows 1, 3, and 4.
* Errata: Row 1 has true parameters $[129, 124, 2]_9$ and $[[129, 119, 2]]_9$ (not distance $3$);
  Row 3 has length $75 + 2 \cdot 30 = 135 \ne 285$ and $g_1(x)$ has constant term $0$, so
  $g_1 \nmid_R x^{30} - 1$; Row 4 fails the dual-containing condition on both $\mathcal{C}_1$ and
  $\mathcal{C}_2$ and has weight-$2$ codeword from $x^9 - 1$ (so classical code is $[769, 762, 2]_9$
  and $\varphi_M(\mathcal{C})$ is not dual-containing).
-/

public section

open Matrix TauCeti TauCeti.OreExtension
open scoped Polynomial Papers.arxiv_2305_10404

namespace Papers.arxiv_2305_10404

/-- Canonical $\mathbb{F}_3$-basis $\{1, w\}$ of $\mathbb{F}_9$ for Table 1 ternary CSS codes. -/
noncomputable def table1F9Basis : Module.Basis (Fin 2) (ZMod 3) F9 :=
  QuadraticAlgebra.basis (1 : ZMod 3) 1

/-- Definitional expansion of `table1F9Basis`. -/
theorem table1F9Basis_def :
    table1F9Basis = QuadraticAlgebra.basis (1 : ZMod 3) 1 := by rfl

section PrivateHelpers

private lemma frobF9_iterate_even {n : ℕ} (hn : n % 2 = 0) :
    (frobF9.toRingHom : F9 →+* F9)^[n] = RingHom.id F9 :=
  funext fun a ↦ by
    rw [frobF9_iterate, hn, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), RingHom.id_apply]

private lemma coeff_polyOfCoeff {F : Type*} [Field F] {p : F[X]} {D : ℕ} {c : ℕ → F}
    (hp : p = polyOfCoeff D c) (hc : ∀ k, D + 1 ≤ k → c k = 0) (k : ℕ) :
    p.coeff k = c k := by
  rw [hp, polyOfCoeff_def, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_monomial]
  by_cases hk : k < D + 1
  · exact (Finset.sum_eq_single k (fun i _ hi ↦ by simp [hi])
      (fun hm ↦ absurd (Finset.mem_range.mpr hk) hm)).trans (by simp)
  · rw [Finset.sum_eq_zero fun i hi ↦ by
      have := Finset.mem_range.mp hi; simp [show i ≠ k by omega]]
    exact (hc k (by omega)).symm

private lemma polyOfCoeff_two (c : ℕ → F9) :
    polyOfCoeff 2 c =
      Polynomial.C (c 2) * Polynomial.X ^ 2 + Polynomial.C (c 1) * Polynomial.X +
        Polynomial.C (c 0) := by
  rw [polyOfCoeff_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [← Polynomial.C_mul_X_pow_eq_monomial, pow_one]
  ring

private lemma polyOfCoeff_three (c : ℕ → F9) :
    polyOfCoeff 3 c =
      Polynomial.C (c 3) * Polynomial.X ^ 3 + Polynomial.C (c 2) * Polynomial.X ^ 2 +
        Polynomial.C (c 1) * Polynomial.X + Polynomial.C (c 0) := by
  rw [polyOfCoeff_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  simp only [← Polynomial.C_mul_X_pow_eq_monomial, pow_one]
  ring

private lemma polyOfCoeff_four (c : ℕ → F9) :
    polyOfCoeff 4 c =
      Polynomial.C (c 4) * Polynomial.X ^ 4 + Polynomial.C (c 3) * Polynomial.X ^ 3 +
        Polynomial.C (c 2) * Polynomial.X ^ 2 + Polynomial.C (c 1) * Polynomial.X +
        Polynomial.C (c 0) := by
  rw [polyOfCoeff_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one]
  simp only [← Polynomial.C_mul_X_pow_eq_monomial, pow_one]
  ring

private lemma C_mul_X_skew_eq_monomial (a : F9) :
    (OreExtension.C a : SkewPoly F9 frobF9.toRingHom) * OreExtension.X =
      OreExtension.monomial 1 a := by
  rw [← pow_one (OreExtension.X : SkewPoly F9 frobF9.toRingHom), C_mul_X_pow_eq_monomial]

private lemma skewPolyOfCoeff_one (c : ℕ → F9) :
    skewPolyOfCoeff frobF9.toRingHom 1 c =
      OreExtension.C (c 1) * OreExtension.X + OreExtension.C (c 0) := by
  rw [skewPolyOfCoeff_def, Finset.sum_range_succ, Finset.sum_range_one,
    monomial_zero_left, ← C_mul_X_skew_eq_monomial, add_comm]

private lemma skewPolyOfCoeff_two (c : ℕ → F9) :
    skewPolyOfCoeff frobF9.toRingHom 2 c =
      OreExtension.C (c 2) * OreExtension.X ^ 2 + OreExtension.C (c 1) * OreExtension.X +
        OreExtension.C (c 0) := by
  rw [skewPolyOfCoeff_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    monomial_zero_left, ← C_mul_X_skew_eq_monomial, ← C_mul_X_pow_eq_monomial]
  abel

private lemma sum_range_two_mul {M : Type*} [AddCommMonoid M] (N : ℕ) (g : ℕ → M) :
    (∑ j ∈ Finset.range (2 * N), g j) =
      ∑ t ∈ Finset.range N, (g (2 * t) + g (2 * t + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, add_assoc]

private lemma period2_skewDagger_hcheck {N : ℕ} (hN : 1 ≤ N) {a b q0 : F9}
    (hodd : b * b + frobF9 a * frobF9 a = 0)
    (heven : b * a + frobF9 a * frobF9 b = 0)
    (hq0 : q0 = frobF9 a * frobF9 b) :
    let hc : ℕ → F9 := fun k ↦ if k < 2 * N then (if k % 2 = 0 then a else b) else 0
    let qc : ℕ → F9 := fun k ↦ if k < 2 * N - 1 then (if k % 2 = 0 then q0 else 0) else 0
    ∀ k : Fin (2 * (2 * N) + 1),
      (∑ j ∈ Finset.range (2 * N - 1 + 1),
          if j ≤ (k : ℕ) ∧ (k : ℕ) - j ≤ 2 * N - 1 then
            (if ((k : ℕ) - j) % 2 = 0 then hc (2 * N - 1 - ((k : ℕ) - j))
              else frobF9 (hc (2 * N - 1 - ((k : ℕ) - j)))) *
              (if ((k : ℕ) - j) % 2 = 0 then hc j else frobF9 (hc j))
          else 0) =
        (if 2 * N ≤ (k : ℕ) then qc ((k : ℕ) - 2 * N) else 0) -
          (if (k : ℕ) ≤ 2 * N - 2 then qc (k : ℕ) else 0) := by
  intro hc qc ⟨k, hk⟩
  dsimp only
  rw [show 2 * N - 1 + 1 = 2 * N by omega, sum_range_two_mul]
  let S : ℕ → F9 := fun j ↦
    if j ≤ k ∧ k - j ≤ 2 * N - 1 then
      (if (k - j) % 2 = 0 then hc (2 * N - 1 - (k - j))
        else frobF9 (hc (2 * N - 1 - (k - j)))) *
        (if (k - j) % 2 = 0 then hc j else frobF9 (hc j))
    else 0
  change (∑ t ∈ Finset.range N, (S (2 * t) + S (2 * t + 1))) = _
  rcases Nat.mod_two_eq_zero_or_one k with hk0 | hk1
  · have hm_le : k / 2 ≤ 2 * N := by omega
    set m := k / 2
    have hk2 : k = 2 * m := by omega
    have hS0 : ∀ t, t < N → S (2 * t) = if t ≤ m ∧ m + 1 ≤ N + t then b * a else 0 := by
      intro t ht
      dsimp only [S]
      by_cases hcond : 2 * t ≤ k ∧ k - 2 * t ≤ 2 * N - 1
      · have htm : t ≤ m ∧ m + 1 ≤ N + t := by omega
        rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hcond hn),
          ite_eq_left_iff.mpr (fun hn ↦ absurd htm hn)]
        have h1 : (k - 2 * t) % 2 = 0 := by omega
        have h2 : 2 * N - 1 - (k - 2 * t) < 2 * N := by omega
        have h3 : (2 * N - 1 - (k - 2 * t)) % 2 = 1 := by omega
        have h4 : 2 * t < 2 * N := by omega
        have h5 : (2 * t) % 2 = 0 := by omega
        simp [hc, h1, h2, h3, h4, h5]
      · have htm : ¬ (t ≤ m ∧ m + 1 ≤ N + t) := by omega
        rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hcond),
          ite_eq_right_iff.mpr (fun hp ↦ absurd hp htm)]
    have hS1 : ∀ t, t < N →
        S (2 * t + 1) = if t < m ∧ m ≤ N + t then frobF9 a * frobF9 b else 0 := by
      intro t ht
      dsimp only [S]
      by_cases hcond : 2 * t + 1 ≤ k ∧ k - (2 * t + 1) ≤ 2 * N - 1
      · have htm : t < m ∧ m ≤ N + t := by omega
        rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hcond hn),
          ite_eq_left_iff.mpr (fun hn ↦ absurd htm hn)]
        have h1 : (k - (2 * t + 1)) % 2 = 1 := by omega
        have h2 : 2 * N - 1 - (k - (2 * t + 1)) < 2 * N := by omega
        have h3 : (2 * N - 1 - (k - (2 * t + 1))) % 2 = 0 := by omega
        have h4 : 2 * t + 1 < 2 * N := by omega
        have h5 : (2 * t + 1) % 2 = 1 := by omega
        simp [hc, h1, h2, h3, h4, h5]
      · have htm : ¬ (t < m ∧ m ≤ N + t) := by omega
        rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hcond),
          ite_eq_right_iff.mpr (fun hp ↦ absurd hp htm)]
    rcases lt_trichotomy m N with hmN | hm_eq | hNm
    · have hlhs : (∑ t ∈ Finset.range N, (S (2 * t) + S (2 * t + 1))) = b * a := by
        rw [Finset.sum_eq_single m]
        · rw [hS0 m hmN, hS1 m hmN,
            ite_eq_left_iff.mpr (fun hn ↦ absurd ⟨le_rfl, by omega⟩ hn),
            ite_eq_right_iff.mpr (fun hp ↦ by omega), add_zero]
        · intro t ht htm
          have htN : t < N := Finset.mem_range.mp ht
          rw [hS0 t htN, hS1 t htN]
          by_cases hlt : t < m
          · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd ⟨hlt.le, by omega⟩ hn),
              ite_eq_left_iff.mpr (fun hn ↦ absurd ⟨hlt, by omega⟩ hn), heven]
          · rw [ite_eq_right_iff.mpr (fun hp ↦ by omega),
              ite_eq_right_iff.mpr (fun hp ↦ by omega), add_zero]
        · intro hm; exact absurd (Finset.mem_range.mpr hmN) hm
      have hba : b * a = -q0 := by rw [hq0]; exact eq_neg_of_add_eq_zero_left heven
      rw [hlhs, hba, ite_eq_right_iff.mpr (fun hp ↦ by omega),
        ite_eq_left_iff.mpr (fun hn ↦ by omega)]
      simp [qc, show k < 2 * N - 1 by omega, hk0]
    · have hlhs : (∑ t ∈ Finset.range N, (S (2 * t) + S (2 * t + 1))) = q0 := by
        rw [Finset.sum_eq_single 0]
        · rw [hS0 0 hN, hS1 0 hN, ite_eq_right_iff.mpr (fun hp ↦ by omega),
            ite_eq_left_iff.mpr (fun hn ↦ absurd ⟨by omega, by omega⟩ hn), zero_add, hq0]
        · intro t ht ht0
          have htN : t < N := Finset.mem_range.mp ht
          rw [hS0 t htN, hS1 t htN,
            ite_eq_left_iff.mpr (fun hn ↦ absurd ⟨by omega, by omega⟩ hn),
            ite_eq_left_iff.mpr (fun hn ↦ absurd ⟨by omega, by omega⟩ hn), heven]
        · intro h0; exact absurd (Finset.mem_range.mpr hN) h0
      rw [hlhs, ite_eq_left_iff.mpr (fun hn ↦ by omega),
        ite_eq_right_iff.mpr (fun hp ↦ by omega)]
      simp [qc, show k - 2 * N < 2 * N - 1 by omega, show (k - 2 * N) % 2 = 0 by omega]
    · by_cases hm2N : m < 2 * N
      · have hlhs : (∑ t ∈ Finset.range N, (S (2 * t) + S (2 * t + 1))) = q0 := by
          rw [Finset.sum_eq_single (m - N)]
          · rw [hS0 (m - N) (by omega), hS1 (m - N) (by omega),
              ite_eq_right_iff.mpr (fun hp ↦ by omega),
              ite_eq_left_iff.mpr (fun hn ↦ absurd ⟨by omega, by omega⟩ hn), zero_add, hq0]
          · intro t ht htm
            have htN : t < N := Finset.mem_range.mp ht
            rw [hS0 t htN, hS1 t htN]
            by_cases hgt : m - N < t
            · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd ⟨by omega, by omega⟩ hn),
                ite_eq_left_iff.mpr (fun hn ↦ absurd ⟨by omega, by omega⟩ hn), heven]
            · rw [ite_eq_right_iff.mpr (fun hp ↦ by omega),
                ite_eq_right_iff.mpr (fun hp ↦ by omega), add_zero]
          · intro hm; exact absurd (Finset.mem_range.mpr (by omega)) hm
        rw [hlhs, ite_eq_left_iff.mpr (fun hn ↦ by omega),
          ite_eq_right_iff.mpr (fun hp ↦ by omega)]
        simp [qc, show k - 2 * N < 2 * N - 1 by omega, show (k - 2 * N) % 2 = 0 by omega]
      · have hm_eq : m = 2 * N := by omega
        have hlhs : (∑ t ∈ Finset.range N, (S (2 * t) + S (2 * t + 1))) = 0 := by
          refine Finset.sum_eq_zero fun t ht ↦ ?_
          have htN : t < N := Finset.mem_range.mp ht
          rw [hS0 t htN, hS1 t htN,
            ite_eq_right_iff.mpr (fun hp ↦ by omega),
            ite_eq_right_iff.mpr (fun hp ↦ by omega), add_zero]
        rw [hlhs, ite_eq_left_iff.mpr (fun hn ↦ by omega),
          ite_eq_right_iff.mpr (fun hp ↦ by omega)]
        simp [qc, show ¬ (k - 2 * N < 2 * N - 1) by omega]
  · have hlhs : (∑ t ∈ Finset.range N, (S (2 * t) + S (2 * t + 1))) = 0 := by
      refine Finset.sum_eq_zero fun t ht ↦ ?_
      have htN : t < N := Finset.mem_range.mp ht
      dsimp only [S]
      have hiff : (2 * t ≤ k ∧ k - 2 * t ≤ 2 * N - 1) ↔
          (2 * t + 1 ≤ k ∧ k - (2 * t + 1) ≤ 2 * N - 1) := by omega
      by_cases hcond : 2 * t ≤ k ∧ k - 2 * t ≤ 2 * N - 1
      · have hcond1 := hiff.mp hcond
        rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hcond hn),
          ite_eq_left_iff.mpr (fun hn ↦ absurd hcond1 hn)]
        have h1 : (k - 2 * t) % 2 = 1 := by omega
        have h2 : 2 * N - 1 - (k - 2 * t) < 2 * N := by omega
        have h3 : (2 * N - 1 - (k - 2 * t)) % 2 = 0 := by omega
        have h4 : 2 * t < 2 * N := by omega
        have h5 : (2 * t) % 2 = 0 := by omega
        have h6 : (k - (2 * t + 1)) % 2 = 0 := by omega
        have h7 : 2 * N - 1 - (k - (2 * t + 1)) < 2 * N := by omega
        have h8 : (2 * N - 1 - (k - (2 * t + 1))) % 2 = 1 := by omega
        have h9 : 2 * t + 1 < 2 * N := by omega
        have h10 : (2 * t + 1) % 2 = 1 := by omega
        simp only [hc, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, ↓reduceIte, Nat.one_ne_zero]
        rw [add_comm]; exact hodd
      · have hcond1 : ¬ (2 * t + 1 ≤ k ∧ k - (2 * t + 1) ≤ 2 * N - 1) := mt hiff.mpr hcond
        rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hcond),
          ite_eq_right_iff.mpr (fun hp ↦ absurd hp hcond1), add_zero]
    rw [hlhs]
    have hq1 : (if 2 * N ≤ k then qc (k - 2 * N) else 0) = 0 := by
      split_ifs with hkM
      · simp [qc, show (k - 2 * N) % 2 ≠ 0 by omega]
      · rfl
    have hq2 : (if k ≤ 2 * N - 2 then qc k else 0) = 0 := by
      split_ifs with hkDq
      · simp [qc, show k % 2 ≠ 0 by omega]
      · rfl
    rw [hq1, hq2, sub_self]

end PrivateHelpers

/-! ### 1. Table 1 Row 1 (`(q = 9, α = 49, β = 40)`, line 494) -/

section Row1

/-- Cyclic component generator $f(x) = x^3 + w x^2 + w^7 x + 2 \in \mathbb{F}_9[x]$
(Table 1 Row 1, line 494; note the line 528 prose typo $x^3 + w x + w^7 x + 2$ for `1ww^72`). -/
noncomputable def fRow1 : F9[X] :=
  Polynomial.X ^ 3 + Polynomial.C F9.w * Polynomial.X ^ 2 +
    Polynomial.C (F9.w ^ 7) * Polynomial.X + Polynomial.C 2

/-- Definitional expansion of `fRow1`. -/
theorem fRow1_def :
    fRow1 = Polynomial.X ^ 3 + Polynomial.C F9.w * Polynomial.X ^ 2 +
      Polynomial.C (F9.w ^ 7) * Polynomial.X + Polynomial.C 2 := by rfl

/-- First skew component generator $g_1(x) = w^6 x + 1 \in \mathbb{F}_9[x; \Theta]$
(Table 1 Row 1, line 494). -/
noncomputable def g1Row1 : SkewPoly F9 frobF9.toRingHom :=
  OreExtension.C (F9.w ^ 6) * OreExtension.X + 1

/-- Definitional expansion of `g1Row1`. -/
theorem g1Row1_def :
    g1Row1 = OreExtension.C (F9.w ^ 6) * OreExtension.X + 1 := by rfl

/-- Second skew component generator $g_2(x) = x + w^2 \in \mathbb{F}_9[x; \Theta]$
(Table 1 Row 1, line 494). -/
noncomputable def g2Row1 : SkewPoly F9 frobF9.toRingHom :=
  OreExtension.X + OreExtension.C (F9.w ^ 2)

/-- Definitional expansion of `g2Row1`. -/
theorem g2Row1_def :
    g2Row1 = OreExtension.X + OreExtension.C (F9.w ^ 2) := by rfl

/-- Cofactor $q_{\mathrm{wt2}}(x) = x^4 + w^5 x^3 + 2 x^2 + w^7 x + 1 \in \mathbb{F}_9[x]$
witnessing $f_{\mathrm{Row1}} \mid x^7 - 1$. -/
noncomputable def qwt2Row1 : F9[X] :=
  Polynomial.X ^ 4 + Polynomial.C (F9.w ^ 5) * Polynomial.X ^ 3 +
    Polynomial.C 2 * Polynomial.X ^ 2 + Polynomial.C (F9.w ^ 7) * Polynomial.X + 1

/-- Definitional expansion of `qwt2Row1`. -/
theorem qwt2Row1_def :
    qwt2Row1 = Polynomial.X ^ 4 + Polynomial.C (F9.w ^ 5) * Polynomial.X ^ 3 +
      Polynomial.C 2 * Polynomial.X ^ 2 + Polynomial.C (F9.w ^ 7) * Polynomial.X + 1 := by rfl

/-- Left quotient $h_1(x) \in \mathbb{F}_9[x; \Theta]$ of $x^{40} - 1$ by $g_1(x)$ (degree $39$). -/
noncomputable def h1Row1 : SkewPoly F9 frobF9.toRingHom :=
  skewPolyOfCoeff frobF9.toRingHom 39
    fun k ↦ if k < 40 then (if k % 2 = 0 then (2 : F9) else F9.w ^ 6) else 0

/-- Definitional expansion of `h1Row1`. -/
theorem h1Row1_def :
    h1Row1 = skewPolyOfCoeff frobF9.toRingHom 39
      fun k ↦ if k < 40 then (if k % 2 = 0 then (2 : F9) else F9.w ^ 6) else 0 := by rfl

/-- Left quotient $h_2(x) \in \mathbb{F}_9[x; \Theta]$ of $x^{40} - 1$ by $g_2(x)$ (degree $39$). -/
noncomputable def h2Row1 : SkewPoly F9 frobF9.toRingHom :=
  skewPolyOfCoeff frobF9.toRingHom 39
    fun k ↦ if k < 40 then (if k % 2 = 0 then F9.w ^ 2 else 1) else 0

/-- Definitional expansion of `h2Row1`. -/
theorem h2Row1_def :
    h2Row1 = skewPolyOfCoeff frobF9.toRingHom 39
      fun k ↦ if k < 40 then (if k % 2 = 0 then F9.w ^ 2 else 1) else 0 := by rfl

/-- Left cofactor $q_{1}^\dagger(x)$ witnessing $x^{40} - 1 \mid_R h_1^\dagger h_1$ (degree $38$).
-/
noncomputable def qd1Row1 : SkewPoly F9 frobF9.toRingHom :=
  skewPolyOfCoeff frobF9.toRingHom 38
    fun k ↦ if k < 39 then (if k % 2 = 0 then F9.w ^ 6 else 0) else 0

/-- Definitional expansion of `qd1Row1`. -/
theorem qd1Row1_def :
    qd1Row1 = skewPolyOfCoeff frobF9.toRingHom 38
      fun k ↦ if k < 39 then (if k % 2 = 0 then F9.w ^ 6 else 0) else 0 := by rfl

/-- Left cofactor $q_{2}^\dagger(x)$ witnessing $x^{40} - 1 \mid_R h_2^\dagger h_2$ (degree $38$).
-/
noncomputable def qd2Row1 : SkewPoly F9 frobF9.toRingHom :=
  skewPolyOfCoeff frobF9.toRingHom 38
    fun k ↦ if k < 39 then (if k % 2 = 0 then F9.w ^ 6 else 0) else 0

/-- Definitional expansion of `qd2Row1`. -/
theorem qd2Row1_def :
    qd2Row1 = skewPolyOfCoeff frobF9.toRingHom 38
      fun k ↦ if k < 39 then (if k % 2 = 0 then F9.w ^ 6 else 0) else 0 := by rfl

/-- Cyclic component code $\mathcal{C}' = \langle f_{\mathrm{Row1}}(x) \rangle$ of length $49$
over $\mathbb{F}_9$. -/
noncomputable def codeRow1Alpha : LinearCode F9 (Fin 49) :=
  TauCeti.cyclicCodeOfGenPoly 49 fRow1

/-- Definitional expansion of `codeRow1Alpha`. -/
theorem codeRow1Alpha_def : codeRow1Alpha = TauCeti.cyclicCodeOfGenPoly 49 fRow1 := by rfl

/-- First skew cyclic component $\mathcal{C}_1 = \langle g_{1,\mathrm{Row1}}(x) \rangle$ of
length $40$ over $\mathbb{F}_9$. -/
noncomputable def codeRow1Beta1 : LinearCode F9 (Fin 40) :=
  skewCyclicCodeOfGenPoly frobF9.toRingHom 40 g1Row1

/-- Definitional expansion of `codeRow1Beta1`. -/
theorem codeRow1Beta1_def :
    codeRow1Beta1 = skewCyclicCodeOfGenPoly frobF9.toRingHom 40 g1Row1 := by rfl

/-- Second skew cyclic component $\mathcal{C}_2 = \langle g_{2,\mathrm{Row1}}(x) \rangle$ of
length $40$ over $\mathbb{F}_9$. -/
noncomputable def codeRow1Beta2 : LinearCode F9 (Fin 40) :=
  skewCyclicCodeOfGenPoly frobF9.toRingHom 40 g2Row1

/-- Definitional expansion of `codeRow1Beta2`. -/
theorem codeRow1Beta2_def :
    codeRow1Beta2 = skewCyclicCodeOfGenPoly frobF9.toRingHom 40 g2Row1 := by rfl

/-- Skew cyclic $\mathcal{R}$-code $\mathscr{C} = \xi_1 \mathcal{C}_1 \oplus \xi_2 \mathcal{C}_2$
of length $40$ for Row 1. -/
noncomputable def codeRow1Beta : LinearCode (IdempRing F9) (Fin 40) :=
  ringCodeFromComps codeRow1Beta1 codeRow1Beta2

/-- Definitional expansion of `codeRow1Beta`. -/
theorem codeRow1Beta_def : codeRow1Beta = ringCodeFromComps codeRow1Beta1 codeRow1Beta2 := by rfl

/-- The separable $\mathbb{F}_9\mathcal{R}$-skew cyclic code of length $(49, 40)$ in Table 1
Row 1. -/
noncomputable def codeRow1 : MixedLinearCode F9 49 40 :=
  mixedCodeProd codeRow1Alpha codeRow1Beta

/-- Definitional expansion of `codeRow1`. -/
theorem codeRow1_def : codeRow1 = mixedCodeProd codeRow1Alpha codeRow1Beta := by rfl

private lemma fRow1_eq_polyOfCoeff :
    fRow1 = polyOfCoeff 3
      fun k ↦ if k < 4 then match k with | 3 => 1 | 2 => F9.w | 1 => F9.w ^ 7 | _ => (2 : F9)
      else 0 := by
  rw [polyOfCoeff_three, fRow1_def]; simp

private lemma qwt2Row1_eq_polyOfCoeff :
    qwt2Row1 = polyOfCoeff 4
      fun k ↦ if k < 5 then
        match k with | 4 => 1 | 3 => F9.w ^ 5 | 2 => (2 : F9) | 1 => F9.w ^ 7 | _ => 1
      else 0 := by
  rw [polyOfCoeff_four, qwt2Row1_def]; simp

private lemma g1Row1_eq_skewPolyOfCoeff :
    g1Row1 = skewPolyOfCoeff frobF9.toRingHom 1
      fun k ↦ if k < 2 then (if k = 1 then F9.w ^ 6 else 1) else 0 := by
  rw [skewPolyOfCoeff_one, g1Row1_def]
  simp only [Nat.reduceLT, Nat.reduceEqDiff, ↓reduceIte, C_one]

private lemma g2Row1_eq_skewPolyOfCoeff :
    g2Row1 = skewPolyOfCoeff frobF9.toRingHom 1
      fun k ↦ if k < 2 then (if k = 1 then 1 else F9.w ^ 2) else 0 := by
  rw [skewPolyOfCoeff_one, g2Row1_def]
  simp only [Nat.reduceLT, Nat.reduceEqDiff, ↓reduceIte, C_one, one_mul]

/-- Natural degree of `fRow1` is `3`. -/
theorem natDegree_fRow1 : fRow1.natDegree = 3 :=
  natDegree_polyOfCoeff_eq fRow1_eq_polyOfCoeff
    (fun k hk ↦ by simp [show ¬ k < 4 by omega]) (by decide)

/-- Natural degree of `g1Row1` is `1`. -/
theorem natDegree_g1Row1 : g1Row1.natDegree = 1 :=
  natDegree_skewPolyOfCoeff_eq g1Row1_eq_skewPolyOfCoeff
    (fun k hk ↦ by simp [show ¬ k < 2 by omega]) (by decide)

/-- Natural degree of `g2Row1` is `1`. -/
theorem natDegree_g2Row1 : g2Row1.natDegree = 1 :=
  natDegree_skewPolyOfCoeff_eq g2Row1_eq_skewPolyOfCoeff
    (fun k hk ↦ by simp [show ¬ k < 2 by omega]) (by decide)

/-- Natural degree of `h1Row1` is `39`. -/
theorem natDegree_h1Row1 : h1Row1.natDegree = 39 :=
  natDegree_skewPolyOfCoeff_eq h1Row1_def
    (fun k hk ↦ by simp [show ¬ k < 40 by omega]) (by decide)

/-- Natural degree of `h2Row1` is `39`. -/
theorem natDegree_h2Row1 : h2Row1.natDegree = 39 :=
  natDegree_skewPolyOfCoeff_eq h2Row1_def
    (fun k hk ↦ by simp [show ¬ k < 40 by omega]) (by decide)

/-- Explicit factorization $q_{\mathrm{wt2,Row1}}(x) f_{\mathrm{Row1}}(x) = x^7 - 1$ in
$\mathbb{F}_9[x]$. -/
theorem qwt2Row1_mul_fRow1 : qwt2Row1 * fRow1 = Polynomial.X ^ 7 - 1 :=
  commPoly_mul_eq_X_pow_sub_one (M := 7) (Dp := 4) (Dq := 3)
    qwt2Row1_eq_polyOfCoeff (fun k hk ↦ by simp [show ¬ k < 5 by omega])
    fRow1_eq_polyOfCoeff (fun k hk ↦ by simp [show ¬ k < 4 by omega]) (by decide) (by decide)

/-- `fRow1` divides $x^7 - 1$ in $\mathbb{F}_9[x]$. -/
theorem fRow1_dvd_X_pow_7_sub_one : fRow1 ∣ Polynomial.X ^ 7 - 1 :=
  ⟨qwt2Row1, by rw [mul_comm]; exact qwt2Row1_mul_fRow1.symm⟩

/-- `fRow1` divides $x^{49} - 1$ in $\mathbb{F}_9[x]$. -/
theorem fRow1_dvd_X_pow_49_sub_one : fRow1 ∣ Polynomial.X ^ 49 - 1 :=
  fRow1_dvd_X_pow_7_sub_one.trans (X_pow_sub_one_dvd_of_dvd (show 7 ∣ 49 by decide))

/-- Explicit formula for the reciprocal polynomial `fRow1.reverse`. -/
theorem fRow1_reverse_eq :
    fRow1.reverse =
      Polynomial.C 2 * (Polynomial.X ^ 3 + Polynomial.C (F9.w ^ 3) * Polynomial.X ^ 2 +
        Polynomial.C (F9.w ^ 5) * Polynomial.X + Polynomial.C 2) := by
  let c : ℕ → F9 := fun k ↦
    if k < 4 then match k with | 3 => 1 | 2 => F9.w ^ 3 | 1 => F9.w ^ 5 | _ => (2 : F9) else 0
  have hq : Polynomial.X ^ 3 + Polynomial.C (F9.w ^ 3) * Polynomial.X ^ 2 +
      Polynomial.C (F9.w ^ 5) * Polynomial.X + Polynomial.C 2 = polyOfCoeff 3 c := by
    rw [polyOfCoeff_three]; simp [c]
  have hfc := coeff_polyOfCoeff fRow1_eq_polyOfCoeff (fun k hk ↦ by simp [show ¬ k < 4 by omega])
  have hqc := coeff_polyOfCoeff hq (fun k hk ↦ by simp [c, show ¬ k < 4 by omega])
  refine AddMonoidAlgebra.ext (Finsupp.ext fun k ↦ ?_)
  rw [Polynomial.coeff_reverse, natDegree_fRow1, Polynomial.coeff_C_mul]
  rcases k with _ | _ | _ | _ | k
  · rw [Polynomial.revAt_zero, hfc 3, hqc 0]; decide
  · rw [show Polynomial.revAt 3 1 = 2 by decide, hfc 2, hqc 1]; decide
  · rw [show Polynomial.revAt 3 2 = 1 by decide, hfc 1, hqc 2]; decide
  · rw [show Polynomial.revAt 3 3 = 0 by decide, hfc 0, hqc 3]; decide
  · rw [Polynomial.revAt_eq_self_of_lt (by omega), hfc (k + 4), hqc (k + 4)]
    simp [c, show ¬ k + 4 < 4 by omega]

/-- Factorization `(X + C 2) * (X^3 + C (F9.w^3) * X^2 + C (F9.w^5) * X + C 2) = qwt2Row1`. -/
theorem X_add_2_mul_fRow1_reverse_factor :
    (Polynomial.X + Polynomial.C 2) *
        (Polynomial.X ^ 3 + Polynomial.C (F9.w ^ 3) * Polynomial.X ^ 2 +
          Polynomial.C (F9.w ^ 5) * Polynomial.X + Polynomial.C 2) =
      qwt2Row1 := by
  have h1 : F9.w ^ 3 + (2 : F9) = F9.w ^ 5 := by decide
  have h2 : F9.w ^ 5 + 2 * F9.w ^ 3 = (2 : F9) := by decide
  have h3 : (2 : F9) + 2 * F9.w ^ 5 = F9.w ^ 7 := by decide
  have h4 : (2 : F9) * 2 = 1 := by decide
  calc (Polynomial.X + Polynomial.C 2) *
        (Polynomial.X ^ 3 + Polynomial.C (F9.w ^ 3) * Polynomial.X ^ 2 +
          Polynomial.C (F9.w ^ 5) * Polynomial.X + Polynomial.C 2)
      = Polynomial.X ^ 4 + Polynomial.C (F9.w ^ 3 + 2) * Polynomial.X ^ 3 +
          Polynomial.C (F9.w ^ 5 + 2 * F9.w ^ 3) * Polynomial.X ^ 2 +
          Polynomial.C (2 + 2 * F9.w ^ 5) * Polynomial.X + Polynomial.C (2 * 2) := by
        simp only [Polynomial.C_add, Polynomial.C_mul, Polynomial.C_ofNat]; ring
    _ = qwt2Row1 := by
        rw [h1, h2, h3, h4, map_one, qwt2Row1_def]

/-- Self-reciprocal divisibility $f_{\mathrm{Row1}}(x) f_{\mathrm{Row1}}^*(x) \mid x^{49} - 1$. -/
theorem fRow1_mul_fRow1_reverse_dvd :
    fRow1 * fRow1.reverse ∣ Polynomial.X ^ 49 - 1 := by
  have hdvd7 : fRow1 * fRow1.reverse ∣ Polynomial.X ^ 7 - 1 := by
    refine ⟨Polynomial.C 2 * (Polynomial.X + Polynomial.C 2), ?_⟩
    have h22 : (Polynomial.C (2 : F9) : F9[X]) * Polynomial.C 2 = 1 := by
      rw [← Polynomial.C_mul, show (2 : F9) * 2 = 1 by decide, map_one]
    symm
    calc (fRow1 * fRow1.reverse) * (Polynomial.C 2 * (Polynomial.X + Polynomial.C 2))
        = (Polynomial.C 2 * Polynomial.C 2) *
            (((Polynomial.X + Polynomial.C 2) *
              (Polynomial.X ^ 3 + Polynomial.C (F9.w ^ 3) * Polynomial.X ^ 2 +
                Polynomial.C (F9.w ^ 5) * Polynomial.X + Polynomial.C 2)) * fRow1) := by
          rw [fRow1_reverse_eq]; ring
      _ = qwt2Row1 * fRow1 := by rw [h22, one_mul, X_add_2_mul_fRow1_reverse_factor]
      _ = Polynomial.X ^ 7 - 1 := qwt2Row1_mul_fRow1
  exact hdvd7.trans (X_pow_sub_one_dvd_of_dvd (show 7 ∣ 49 by decide))

/-- Explicit factorization $h_1(x) g_1(x) = x^{40} - 1$ in $\mathbb{F}_9[x; \Theta]$ for Row 1. -/
theorem h1Row1_mul_g1Row1 : h1Row1 * g1Row1 = OreExtension.X ^ 40 - 1 :=
  skewPoly_mul_eq_X_pow_sub_one (θ := fun x : F9 ↦ frobF9 x) frobF9_iterate
    (M := 40) (Dp := 39) (Dq := 1)
    h1Row1_def (fun k hk ↦ by simp [show ¬ k < 40 by omega])
    g1Row1_eq_skewPolyOfCoeff (fun k hk ↦ by simp [show ¬ k < 2 by omega])
    (by decide) (by decide)

/-- Explicit factorization $h_2(x) g_2(x) = x^{40} - 1$ in $\mathbb{F}_9[x; \Theta]$ for Row 1. -/
theorem h2Row1_mul_g2Row1 : h2Row1 * g2Row1 = OreExtension.X ^ 40 - 1 :=
  skewPoly_mul_eq_X_pow_sub_one (θ := fun x : F9 ↦ frobF9 x) frobF9_iterate
    (M := 40) (Dp := 39) (Dq := 1)
    h2Row1_def (fun k hk ↦ by simp [show ¬ k < 40 by omega])
    g2Row1_eq_skewPolyOfCoeff (fun k hk ↦ by simp [show ¬ k < 2 by omega])
    (by decide) (by decide)

/-- Skew adjoint divisibility $h_1^\dagger(x) h_1(x) = q_{d1}(x) (x^{40} - 1)$ for Row 1. -/
theorem skewDagger_h1Row1_mul_h1Row1 :
    skewDagger frobF9.toRingHom h1Row1 * h1Row1 = qd1Row1 * (OreExtension.X ^ 40 - 1) :=
  skewDagger_mul_eq_mul_X_pow_sub_one (θ := fun x : F9 ↦ frobF9 x) frobF9_iterate
    (M := 40) (Dh := 39) (Dq := 38)
    h1Row1_def (fun k hk ↦ by simp [show ¬ k < 40 by omega]) natDegree_h1Row1
    qd1Row1_def (fun k hk ↦ by simp [show ¬ k < 39 by omega])
    (by decide)
    (period2_skewDagger_hcheck (N := 20) (by decide) (a := (2 : F9)) (b := F9.w ^ 6)
      (q0 := F9.w ^ 6) (by decide) (by decide) (by decide))

/-- Skew adjoint divisibility $h_2^\dagger(x) h_2(x) = q_{d2}(x) (x^{40} - 1)$ for Row 1. -/
theorem skewDagger_h2Row1_mul_h2Row1 :
    skewDagger frobF9.toRingHom h2Row1 * h2Row1 = qd2Row1 * (OreExtension.X ^ 40 - 1) :=
  skewDagger_mul_eq_mul_X_pow_sub_one (θ := fun x : F9 ↦ frobF9 x) frobF9_iterate
    (M := 40) (Dh := 39) (Dq := 38)
    h2Row1_def (fun k hk ↦ by simp [show ¬ k < 40 by omega]) natDegree_h2Row1
    qd2Row1_def (fun k hk ↦ by simp [show ¬ k < 39 by omega])
    (by decide)
    (period2_skewDagger_hcheck (N := 20) (by decide) (a := F9.w ^ 2) (b := (1 : F9))
      (q0 := F9.w ^ 6) (by decide) (by decide) (by decide))

private lemma fRow1_coeff_7_sub_coeff_0_ne_zero : fRow1.coeff 7 - 1 * fRow1.coeff 0 ≠ 0 := by
  have hfc := coeff_polyOfCoeff fRow1_eq_polyOfCoeff (fun k hk ↦ by simp [show ¬ k < 4 by omega])
  rw [hfc 7, hfc 0]; decide

/-- Exact classical linear-code parameters `[129, 124, 2]_9` for `mixedGrayCode` of `codeRow1`. -/
theorem hasCodeParameters_mixedGrayCode_codeRow1 :
    HasCodeParameters (mixedGrayCode (benchmarkMatrix F9) codeRow1) 124 2 := by
  have h := hasCodeParameters_mixedGrayCode_cyclic_skew_of_weightTwo two_ne_zero_F9
    fRow1_dvd_X_pow_49_sub_one (by rw [natDegree_fRow1]; decide)
    (by rw [natDegree_fRow1]; decide)
    ⟨h1Row1, h1Row1_mul_g1Row1⟩ (by rw [natDegree_g1Row1])
    ⟨h2Row1, h2Row1_mul_g2Row1⟩ (by rw [natDegree_g2Row1])
    (m := 7) (by decide) (by decide) (c := (1 : F9)) one_ne_zero
    (by simpa only [map_one] using fRow1_dvd_X_pow_7_sub_one)
    (by simpa only [one_mul] using fRow1_coeff_7_sub_coeff_0_ne_zero)
  dsimp only at h
  rw [natDegree_fRow1, natDegree_g1Row1, natDegree_g2Row1] at h
  rw [show (49 - 3) + (40 - 1) + (40 - 1) = 124 by rfl] at h
  rw [codeRow1_def, codeRow1Alpha_def, codeRow1Beta_def, codeRow1Beta1_def, codeRow1Beta2_def]
  exact h

/-- Refutation of the `[129, 124, 3]_9` distance claim in Table 1 Row 1 of `arXiv:2305.10404v1`.
-/
theorem not_hasCodeParameters_mixedGrayCode_codeRow1_three :
    ¬ HasCodeParameters (mixedGrayCode (benchmarkMatrix F9) codeRow1) 124 3 := by
  intro h
  have hd := hasCodeParameters_mixedGrayCode_codeRow1.2
  rw [h.2] at hd
  omega

/-- Exact CSS quantum-code parameters `[[129, 119, 2]]_9` for `cssCode` of `codeRow1`. -/
theorem hasQuantumParameters_cssCode_codeRow1 :
    cssMinDist (mixedGrayCode (benchmarkMatrix F9) codeRow1)
        (mixedGrayCode (benchmarkMatrix F9) codeRow1) = 2 ∧
      HasQuantumParameters
        (cssCode table1F9Basis
          (mixedGrayCode (benchmarkMatrix F9) codeRow1)
          (mixedGrayCode (benchmarkMatrix F9) codeRow1))
        table1F9Basis (FiniteField.traceDualBasis 3 table1F9Basis) 119 2 := by
  have h := hasQuantumParameters_cssCode_cyclic_skew_of_weightTwo
    (FiniteField.isTraceDualBasis_traceDualBasis 3 table1F9Basis) two_ne_zero_F9 frobF9
    (frobF9_iterate_even (show 40 % 2 = 0 by decide))
    fRow1_dvd_X_pow_49_sub_one (by rw [natDegree_fRow1]; decide)
    (by rw [natDegree_fRow1]; decide)
    fRow1_mul_fRow1_reverse_dvd h1Row1_mul_g1Row1 (by rw [natDegree_g1Row1])
    h2Row1_mul_g2Row1 (by rw [natDegree_g2Row1])
    ⟨qd1Row1, skewDagger_h1Row1_mul_h1Row1.symm⟩ ⟨qd2Row1, skewDagger_h2Row1_mul_h2Row1.symm⟩
    (m := 7) (by decide) (by decide) (c := (1 : F9)) one_ne_zero
    (by simpa only [map_one] using fRow1_dvd_X_pow_7_sub_one)
    (by simpa only [one_mul] using fRow1_coeff_7_sub_coeff_0_ne_zero)
    (by rw [natDegree_fRow1, natDegree_g1Row1, natDegree_g2Row1]; decide)
  dsimp only at h
  rw [natDegree_fRow1, natDegree_g1Row1, natDegree_g2Row1] at h
  rw [show 2 * ((49 - 3) + (40 - 1) + (40 - 1)) - (49 + 2 * 40) = 119 by rfl] at h
  rw [codeRow1_def, codeRow1Alpha_def, codeRow1Beta_def, codeRow1Beta1_def, codeRow1Beta2_def]
  exact h

/-- Refutation of the `[[129, 119, 3]]_9` distance claim in Table 1 Row 1 of
`arXiv:2305.10404v1`. -/
theorem not_hasQuantumParameters_cssCode_codeRow1_three :
    ¬ HasQuantumParameters
        (cssCode table1F9Basis
          (mixedGrayCode (benchmarkMatrix F9) codeRow1)
          (mixedGrayCode (benchmarkMatrix F9) codeRow1))
        table1F9Basis (FiniteField.traceDualBasis 3 table1F9Basis) 119 3 := by
  intro h
  have hd := hasQuantumParameters_cssCode_codeRow1.2.2
  rw [h.2] at hd
  omega

/-- Because the actual CSS code has distance $2 < 3$, it does not outperform Edel's
$[[129, 118, 3]]_9$ code under `IsBetterQuantumCode`. -/
theorem not_isBetterQuantumCode_codeRow1_vs_edel :
    ¬ IsBetterQuantumCode 129 119 2 129 118 3 := by
  rintro ⟨_, _, ⟨_, h⟩ | ⟨h, _⟩⟩ <;> omega

end Row1

/-! ### 2. Table 1 Row 3 (`(q = 9, α = 75, β = 30)`, line 498) -/

section Row3

/-- Cyclic component generator $f(x) = x^2 + w^3 x + 1 \in \mathbb{F}_9[x]$ (Table 1 Row 3,
line 498). -/
noncomputable def fRow3 : F9[X] :=
  Polynomial.X ^ 2 + Polynomial.C (F9.w ^ 3) * Polynomial.X + 1

/-- Definitional expansion of `fRow3`. -/
theorem fRow3_def :
    fRow3 = Polynomial.X ^ 2 + Polynomial.C (F9.w ^ 3) * Polynomial.X + 1 := by rfl

/-- First skew component polynomial $g_1(x) = w^7 x^2 + w^3 x \in \mathbb{F}_9[x; \Theta]$
(Table 1 Row 3, line 498). -/
noncomputable def g1Row3 : SkewPoly F9 frobF9.toRingHom :=
  OreExtension.C (F9.w ^ 7) * OreExtension.X ^ 2 + OreExtension.C (F9.w ^ 3) * OreExtension.X

/-- Definitional expansion of `g1Row3`. -/
theorem g1Row3_def :
    g1Row3 =
      OreExtension.C (F9.w ^ 7) * OreExtension.X ^ 2 +
        OreExtension.C (F9.w ^ 3) * OreExtension.X := by rfl

/-- Second skew component generator $g_2(x) = w^6 x + 1 \in \mathbb{F}_9[x; \Theta]$ (Table 1
Row 3, line 498). -/
noncomputable def g2Row3 : SkewPoly F9 frobF9.toRingHom :=
  OreExtension.C (F9.w ^ 6) * OreExtension.X + 1

/-- Definitional expansion of `g2Row3`. -/
theorem g2Row3_def :
    g2Row3 = OreExtension.C (F9.w ^ 6) * OreExtension.X + 1 := by rfl

/-- Cofactor $q_{\mathrm{wt2}}(x) = x^3 + w^7 x^2 + w^3 x + 2 \in \mathbb{F}_9[x]$ witnessing
$f_{\mathrm{Row3}} \mid x^5 - 1$. -/
noncomputable def qwt2Row3 : F9[X] :=
  Polynomial.X ^ 3 + Polynomial.C (F9.w ^ 7) * Polynomial.X ^ 2 +
    Polynomial.C (F9.w ^ 3) * Polynomial.X + Polynomial.C 2

/-- Definitional expansion of `qwt2Row3`. -/
theorem qwt2Row3_def :
    qwt2Row3 = Polynomial.X ^ 3 + Polynomial.C (F9.w ^ 7) * Polynomial.X ^ 2 +
      Polynomial.C (F9.w ^ 3) * Polynomial.X + Polynomial.C 2 := by rfl

/-- Left quotient $h_2(x) \in \mathbb{F}_9[x; \Theta]$ of $x^{30} - 1$ by $g_2(x)$ (degree $29$). -/
noncomputable def h2Row3 : SkewPoly F9 frobF9.toRingHom :=
  skewPolyOfCoeff frobF9.toRingHom 29
    fun k ↦ if k < 30 then (if k % 2 = 0 then (2 : F9) else F9.w ^ 6) else 0

/-- Definitional expansion of `h2Row3`. -/
theorem h2Row3_def :
    h2Row3 = skewPolyOfCoeff frobF9.toRingHom 29
      fun k ↦ if k < 30 then (if k % 2 = 0 then (2 : F9) else F9.w ^ 6) else 0 := by rfl

/-- Left cofactor $q_{2}^\dagger(x)$ witnessing $x^{30} - 1 \mid_R h_2^\dagger h_2$ (degree $28$).
-/
noncomputable def qd2Row3 : SkewPoly F9 frobF9.toRingHom :=
  skewPolyOfCoeff frobF9.toRingHom 28
    fun k ↦ if k < 29 then (if k % 2 = 0 then F9.w ^ 6 else 0) else 0

/-- Definitional expansion of `qd2Row3`. -/
theorem qd2Row3_def :
    qd2Row3 = skewPolyOfCoeff frobF9.toRingHom 28
      fun k ↦ if k < 29 then (if k % 2 = 0 then F9.w ^ 6 else 0) else 0 := by rfl

/-- Length and dimension arithmetic erratum in Table 1 Row 3 (`\label{tab2}`, line 498): for
`(α, β) = (75, 30)`, the Gray-image length is `75 + 2 * 30 = 135 ≠ 285` and the nominal
quantum dimension is `2 * 130 - 135 = 125 ≠ 275`. -/
theorem table1_row3_length_erratum :
    75 + 2 * 30 ≠ 285 ∧ 75 + 2 * 30 = 135 ∧
      2 * ((75 - 2) + (30 - 2) + (30 - 1)) - (75 + 2 * 30) ≠ 275 := by
  decide

/-- The constant coefficient of `g1Row3` vanishes (`g_1(x) = w^7 x^2 + w^3 x`). -/
theorem coeff_zero_g1Row3 : g1Row3.coeff 0 = 0 := by
  rw [g1Row3_def, OreExtension.coeff_add, C_mul_X_pow_eq_monomial, C_mul_X_skew_eq_monomial,
    OreExtension.coeff_monomial, OreExtension.coeff_monomial]
  decide

/-- Refutation of right-divisibility in Table 1 Row 3 (`arXiv:2305.10404v1`, line 498):
$g_1(x) = w^7 x^2 + w^3 x$ has $g_1(0) = 0$ and hence does not right-divide $x^{30} - 1$. -/
theorem not_exists_mul_g1Row3_eq_X_pow_30_sub_one :
    ¬ ∃ h₁ : SkewPoly F9 frobF9.toRingHom, h₁ * g1Row3 = OreExtension.X ^ 30 - 1 :=
  not_exists_mul_eq_X_pow_sub_one_of_coeff_zero_eq_zero coeff_zero_g1Row3

private lemma fRow3_eq_polyOfCoeff :
    fRow3 = polyOfCoeff 2
      fun k ↦ if k < 3 then match k with | 2 => 1 | 1 => F9.w ^ 3 | _ => 1 else 0 := by
  rw [polyOfCoeff_two, fRow3_def]; simp

private lemma qwt2Row3_eq_polyOfCoeff :
    qwt2Row3 = polyOfCoeff 3
      fun k ↦ if k < 4 then
        match k with | 3 => 1 | 2 => F9.w ^ 7 | 1 => F9.w ^ 3 | _ => (2 : F9)
      else 0 := by
  rw [polyOfCoeff_three, qwt2Row3_def]; simp

private lemma g2Row3_eq_skewPolyOfCoeff :
    g2Row3 = skewPolyOfCoeff frobF9.toRingHom 1
      fun k ↦ if k < 2 then (if k = 1 then F9.w ^ 6 else 1) else 0 := by
  rw [skewPolyOfCoeff_one, g2Row3_def]
  simp only [Nat.reduceLT, Nat.reduceEqDiff, ↓reduceIte, C_one]

/-- Natural degree of `fRow3` is `2`. -/
theorem natDegree_fRow3 : fRow3.natDegree = 2 :=
  natDegree_polyOfCoeff_eq fRow3_eq_polyOfCoeff
    (fun k hk ↦ by simp [show ¬ k < 3 by omega]) (by decide)

/-- Natural degree of `g2Row3` is `1`. -/
theorem natDegree_g2Row3 : g2Row3.natDegree = 1 :=
  natDegree_skewPolyOfCoeff_eq g2Row3_eq_skewPolyOfCoeff
    (fun k hk ↦ by simp [show ¬ k < 2 by omega]) (by decide)

/-- Natural degree of `h2Row3` is `29`. -/
theorem natDegree_h2Row3 : h2Row3.natDegree = 29 :=
  natDegree_skewPolyOfCoeff_eq h2Row3_def
    (fun k hk ↦ by simp [show ¬ k < 30 by omega]) (by decide)

/-- Factorization $q_{\mathrm{wt2,Row3}}(x) f_{\mathrm{Row3}}(x) = x^5 - 1$ in $\mathbb{F}_9[x]$.
-/
theorem qwt2Row3_mul_fRow3 : qwt2Row3 * fRow3 = Polynomial.X ^ 5 - 1 :=
  commPoly_mul_eq_X_pow_sub_one (M := 5) (Dp := 3) (Dq := 2)
    qwt2Row3_eq_polyOfCoeff (fun k hk ↦ by simp [show ¬ k < 4 by omega])
    fRow3_eq_polyOfCoeff (fun k hk ↦ by simp [show ¬ k < 3 by omega]) (by decide) (by decide)

/-- `fRow3` divides $x^5 - 1$ in $\mathbb{F}_9[x]$. -/
theorem fRow3_dvd_X_pow_5_sub_one : fRow3 ∣ Polynomial.X ^ 5 - 1 :=
  ⟨qwt2Row3, by rw [mul_comm]; exact qwt2Row3_mul_fRow3.symm⟩

/-- `fRow3` divides $x^{75} - 1$ in $\mathbb{F}_9[x]$. -/
theorem fRow3_dvd_X_pow_75_sub_one : fRow3 ∣ Polynomial.X ^ 75 - 1 :=
  fRow3_dvd_X_pow_5_sub_one.trans (X_pow_sub_one_dvd_of_dvd (show 5 ∣ 75 by decide))

/-- `fRow3` is self-reciprocal: `fRow3.reverse = fRow3`. -/
theorem reverse_fRow3 : fRow3.reverse = fRow3 := by
  have hfc := coeff_polyOfCoeff fRow3_eq_polyOfCoeff (fun k hk ↦ by simp [show ¬ k < 3 by omega])
  refine AddMonoidAlgebra.ext (Finsupp.ext fun k ↦ ?_)
  rw [Polynomial.coeff_reverse, natDegree_fRow3]
  rcases k with _ | _ | _ | k
  · rw [Polynomial.revAt_zero, hfc 2, hfc 0]; rfl
  · rw [show Polynomial.revAt 2 1 = 1 by decide]
  · rw [show Polynomial.revAt 2 2 = 0 by decide, hfc 0, hfc 2]; rfl
  · rw [Polynomial.revAt_eq_self_of_lt (by omega)]

/-- In $\mathbb{F}_9[x]$ (characteristic $3$), $(x^5 - 1)^3 = x^{15} - 1$. -/
theorem X_pow_5_sub_one_cube :
    (Polynomial.X ^ 5 - 1 : F9[X]) ^ 3 = Polynomial.X ^ 15 - 1 := by
  simpa using X_pow_sub_one_pow_char_pow (F := F9) (p := 3) 5 1

/-- Self-reciprocal divisibility $f_{\mathrm{Row3}}(x) f_{\mathrm{Row3}}^*(x) \mid x^{75} - 1$. -/
theorem fRow3_mul_fRow3_reverse_dvd :
    fRow3 * fRow3.reverse ∣ Polynomial.X ^ 75 - 1 := by
  have hdvd15 : fRow3 * fRow3.reverse ∣ Polynomial.X ^ 15 - 1 := by
    rw [reverse_fRow3, ← sq, ← X_pow_5_sub_one_cube]
    exact (pow_dvd_pow_of_dvd fRow3_dvd_X_pow_5_sub_one 2).trans
      (pow_dvd_pow (Polynomial.X ^ 5 - 1 : F9[X]) (by decide))
  exact hdvd15.trans (X_pow_sub_one_dvd_of_dvd (show 15 ∣ 75 by decide))

/-- Explicit factorization $h_2(x) g_2(x) = x^{30} - 1$ in $\mathbb{F}_9[x; \Theta]$ for Row 3. -/
theorem h2Row3_mul_g2Row3 : h2Row3 * g2Row3 = OreExtension.X ^ 30 - 1 :=
  skewPoly_mul_eq_X_pow_sub_one (θ := fun x : F9 ↦ frobF9 x) frobF9_iterate
    (M := 30) (Dp := 29) (Dq := 1)
    h2Row3_def (fun k hk ↦ by simp [show ¬ k < 30 by omega])
    g2Row3_eq_skewPolyOfCoeff (fun k hk ↦ by simp [show ¬ k < 2 by omega])
    (by decide) (by decide)

/-- Skew adjoint divisibility $h_2^\dagger(x) h_2(x) = q_{d2}(x) (x^{30} - 1)$ for Row 3. -/
theorem skewDagger_h2Row3_mul_h2Row3 :
    skewDagger frobF9.toRingHom h2Row3 * h2Row3 = qd2Row3 * (OreExtension.X ^ 30 - 1) :=
  skewDagger_mul_eq_mul_X_pow_sub_one (θ := fun x : F9 ↦ frobF9 x) frobF9_iterate
    (M := 30) (Dh := 29) (Dq := 28)
    h2Row3_def (fun k hk ↦ by simp [show ¬ k < 30 by omega]) natDegree_h2Row3
    qd2Row3_def (fun k hk ↦ by simp [show ¬ k < 29 by omega])
    (by decide)
    (period2_skewDagger_hcheck (N := 15) (by decide) (a := (2 : F9)) (b := F9.w ^ 6)
      (q0 := F9.w ^ 6) (by decide) (by decide) (by decide))

private lemma fRow3_coeff_5_sub_coeff_0_ne_zero : fRow3.coeff 5 - 1 * fRow3.coeff 0 ≠ 0 := by
  have hfc := coeff_polyOfCoeff fRow3_eq_polyOfCoeff (fun k hk ↦ by simp [show ¬ k < 3 by omega])
  rw [hfc 5, hfc 0]; decide

/-- The polynomial $x^5 - 1$ yields a weight-$2$ codeword in `TauCeti.cyclicCodeOfGenPoly 75
fRow3` outside its Euclidean dual, bounding the Hamming and CSS distances above by `2`. -/
theorem weightTwo_wordRow3Alpha_props :
    let w : Fin 75 → F9 := TauCeti.polyToCodeword 75 (Polynomial.X ^ 5 - 1)
    let C' := TauCeti.cyclicCodeOfGenPoly 75 fRow3
    w ∈ C' ∧ w ∉ C'.euclideanDual ∧ hammingNorm w = 2 ∧
      (C' : Set (Fin 75 → F9)).hammingMinDist ≤ 2 ∧
      cssMinDist C' C' ≤ 2 := by
  intro w C'
  have hw_deg : (Polynomial.X ^ 5 - 1 : F9[X]).natDegree < 75 := by
    refine (Polynomial.natDegree_sub_le _ _).trans_lt ?_
    rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_one]; decide
  have hw_mem : w ∈ C' := by
    rw [TauCeti.mem_cyclicCodeOfGenPoly,
      TauCeti.codewordToPoly_polyToCodeword_of_natDegree_lt hw_deg]
    exact fRow3_dvd_X_pow_5_sub_one
  have hw_apply : ∀ i : Fin 75,
      w i = if (i : ℕ) = 5 then 1 else if (i : ℕ) = 0 then -1 else 0 := fun i ↦ by
    simp only [w, TauCeti.polyToCodeword_apply, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
      Polynomial.coeff_one]
    split_ifs <;> first | omega | rfl
  have hw_norm : hammingNorm w = 2 := by
    have hfilter :
        ({i : Fin 75 | w i ≠ 0} : Finset (Fin 75)) = {⟨0, by decide⟩, ⟨5, by decide⟩} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, hw_apply, Fin.ext_iff]
      by_cases hi5 : (i : ℕ) = 5
      · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hi5 hn)]
        exact ⟨fun _ ↦ Or.inr hi5, fun _ ↦ one_ne_zero⟩
      · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hi5)]
        by_cases hi0 : (i : ℕ) = 0
        · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hi0 hn)]
          exact ⟨fun _ ↦ Or.inl hi0, fun _ ↦ neg_ne_zero.mpr one_ne_zero⟩
        · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hi0)]
          exact ⟨fun h ↦ absurd rfl h, by rintro (h | h) <;> contradiction⟩
    rw [hammingNorm, hfilter, Finset.card_pair
      (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
  have hw0 : w ≠ 0 := hammingNorm_pos_iff.mp (by rw [hw_norm]; decide)
  let u : Fin 75 → F9 := TauCeti.polyToCodeword 75 fRow3
  have hu_mem : u ∈ C' := by
    rw [TauCeti.mem_cyclicCodeOfGenPoly,
      TauCeti.codewordToPoly_polyToCodeword_of_natDegree_lt (by rw [natDegree_fRow3]; decide)]
  have hdot : w ⬝ᵥ u ≠ 0 := by
    rw [dotProduct]
    have h0_mem : (⟨0, by decide⟩ : Fin 75) ∈ Finset.univ := Finset.mem_univ _
    have h5_mem : (⟨5, by decide⟩ : Fin 75) ∈
        (Finset.univ : Finset (Fin 75)).erase ⟨0, by decide⟩ :=
      Finset.mem_erase.mpr ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega,
        Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase Finset.univ _ h0_mem, ← Finset.add_sum_erase _ _ h5_mem]
    have hrest : (∑ x ∈ ((Finset.univ : Finset (Fin 75)).erase ⟨0, by decide⟩).erase
        ⟨5, by decide⟩, w x * u x) = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hx1 := Finset.mem_erase.mp hx
      have hx2 := Finset.mem_erase.mp hx1.2
      rw [hw_apply, ite_eq_right_iff.mpr (fun hp ↦ absurd (Fin.ext hp) hx1.1),
        ite_eq_right_iff.mpr (fun hp ↦ absurd (Fin.ext hp) hx2.1), zero_mul]
    rw [hrest, add_zero, hw_apply, ite_eq_right_iff.mpr (by decide),
      ite_eq_left_iff.mpr (fun hn ↦ absurd rfl hn), hw_apply,
      ite_eq_left_iff.mpr (fun hn ↦ absurd rfl hn)]
    dsimp only [u]
    rw [TauCeti.polyToCodeword_apply, TauCeti.polyToCodeword_apply]
    intro hz
    apply fRow3_coeff_5_sub_coeff_0_ne_zero
    linear_combination hz
  have hw_not_dual : w ∉ C'.euclideanDual := by
    rw [Submodule.mem_euclideanDual]; intro hd
    exact hdot (by rw [dotProduct_comm]; exact hd u hu_mem)
  have hmin_le : (C' : Set (Fin 75 → F9)).hammingMinDist ≤ 2 :=
    (Set.hammingMinDist_le_hammingNorm C'.zero_mem hw_mem hw0).trans_eq hw_norm
  have hcss_le : cssMinDist C' C' ≤ 2 := by
    rw [cssMinDist_self]
    have hmem_set : hammingNorm w ∈ {k : ℕ | ∃ v : Fin 75 → F9,
        v ∈ C' ∧ v ∉ C'.euclideanDual ∧ hammingNorm v = k} :=
      ⟨w, hw_mem, hw_not_dual, rfl⟩
    exact (Nat.sInf_le hmem_set).trans_eq hw_norm
  exact ⟨hw_mem, hw_not_dual, hw_norm, hmin_le, hcss_le⟩

/-- Weight-`2` Gray-image codeword from $(x^5 - 1, 0)$ for the Row 3 mixed code
(showing the Gray and CSS distances cannot exceed $2$ even in the cyclic block). -/
theorem weightTwo_grayCodeword_codeRow3_props :
    let code := mixedCodeProd (TauCeti.cyclicCodeOfGenPoly 75 fRow3)
      (ringCodeFromComps (skewCyclicCodeOfGenPoly frobF9.toRingHom 30 g1Row3)
        (skewCyclicCodeOfGenPoly frobF9.toRingHom 30 g2Row3))
    let y := mixedGrayMap (benchmarkMatrix F9)
      (TauCeti.polyToCodeword (R := F9) 75 (Polynomial.X ^ 5 - 1), 0)
    y ∈ mixedGrayCode (benchmarkMatrix F9) code ∧
      y ∉ (mixedGrayCode (benchmarkMatrix F9) code).euclideanDual ∧
      hammingNorm y = 2 ∧
      (mixedGrayCode (benchmarkMatrix F9) code : Set (Fin (75 + 2 * 30) → F9)).hammingMinDist
        ≤ 2 ∧
      cssMinDist (mixedGrayCode (benchmarkMatrix F9) code)
        (mixedGrayCode (benchmarkMatrix F9) code) ≤ 2 := by
  simpa only [map_one] using weightTwo_grayCodeword_props (Θ := frobF9.toRingHom)
    (α := 75) (β := 30) (g₁ := g1Row3) (g₂ := g2Row3) (by rw [natDegree_fRow3]; decide)
    (m := 5) (by decide) (by decide) (c := (1 : F9)) one_ne_zero
    (by simpa only [map_one] using fRow3_dvd_X_pow_5_sub_one)
    (by simpa only [one_mul] using fRow3_coeff_5_sub_coeff_0_ne_zero)

end Row3

/-! ### 3. Table 1 Row 4 (`(q = 9, α = 729, β = 20)`, line 500) -/

section Row4

/-- Cyclic component generator $f(x) = x^4 + 2 x^3 + 2 x + 1 \in \mathbb{F}_9[x]$ (Table 1 Row 4,
line 500). -/
noncomputable def fRow4 : F9[X] :=
  Polynomial.X ^ 4 + Polynomial.C 2 * Polynomial.X ^ 3 + Polynomial.C 2 * Polynomial.X + 1

/-- Definitional expansion of `fRow4`. -/
theorem fRow4_def :
    fRow4 = Polynomial.X ^ 4 + Polynomial.C 2 * Polynomial.X ^ 3 +
      Polynomial.C 2 * Polynomial.X + 1 := by rfl

/-- First skew component generator $g_1(x) = w x + 1 \in \mathbb{F}_9[x; \Theta]$ (Table 1 Row 4,
line 500). -/
noncomputable def g1Row4 : SkewPoly F9 frobF9.toRingHom :=
  OreExtension.C F9.w * OreExtension.X + 1

/-- Definitional expansion of `g1Row4`. -/
theorem g1Row4_def :
    g1Row4 = OreExtension.C F9.w * OreExtension.X + 1 := by rfl

/-- Second skew component generator $g_2(x) = w^5 x^2 + w^3 x + 1 \in \mathbb{F}_9[x; \Theta]$
(Table 1 Row 4, line 500). -/
noncomputable def g2Row4 : SkewPoly F9 frobF9.toRingHom :=
  OreExtension.C (F9.w ^ 5) * OreExtension.X ^ 2 +
    OreExtension.C (F9.w ^ 3) * OreExtension.X + 1

/-- Definitional expansion of `g2Row4`. -/
theorem g2Row4_def :
    g2Row4 = OreExtension.C (F9.w ^ 5) * OreExtension.X ^ 2 +
      OreExtension.C (F9.w ^ 3) * OreExtension.X + 1 := by rfl

/-- Left quotient $h_1(x) \in \mathbb{F}_9[x; \Theta]$ of $x^{20} - 1$ by $g_1(x)$ (degree $19$). -/
noncomputable def h1Row4 : SkewPoly F9 frobF9.toRingHom :=
  skewPolyOfCoeff frobF9.toRingHom 19
    fun k ↦ if k < 20 then
      match k % 4 with
      | 0 => (2 : F9)
      | 1 => F9.w
      | 2 => 1
      | _ => F9.w ^ 5
    else 0

/-- Definitional expansion of `h1Row4`. -/
theorem h1Row4_def :
    h1Row4 = skewPolyOfCoeff frobF9.toRingHom 19
      fun k ↦ if k < 20 then
        match k % 4 with
        | 0 => (2 : F9)
        | 1 => F9.w
        | 2 => 1
        | _ => F9.w ^ 5
      else 0 := by rfl

/-- Left quotient $h_2(x) \in \mathbb{F}_9[x; \Theta]$ of $x^{20} - 1$ by $g_2(x)$ (degree $18$). -/
noncomputable def h2Row4 : SkewPoly F9 frobF9.toRingHom :=
  skewPolyOfCoeff frobF9.toRingHom 18
    fun k ↦ if k < 19 then
      match k % 4 with
      | 0 => (2 : F9)
      | 1 => F9.w ^ 3
      | 2 => F9.w ^ 3
      | _ => 0
    else 0

/-- Definitional expansion of `h2Row4`. -/
theorem h2Row4_def :
    h2Row4 = skewPolyOfCoeff frobF9.toRingHom 18
      fun k ↦ if k < 19 then
        match k % 4 with
        | 0 => (2 : F9)
        | 1 => F9.w ^ 3
        | 2 => F9.w ^ 3
        | _ => 0
      else 0 := by rfl

/-- Quotient $q_{d1}(x)$ in the right Euclidean division of $h_1^\dagger(x) h_1(x)$ by
$x^{20} - 1$ (degree $18$). -/
noncomputable def qd1Row4 : SkewPoly F9 frobF9.toRingHom :=
  skewPolyOfCoeff frobF9.toRingHom 18
    fun k ↦ match k with
      | 0 => F9.w ^ 7 | 1 => 0 | 2 => F9.w | 3 => F9.w ^ 3 | 4 => 1
      | 5 => F9.w ^ 3 | 6 => F9.w ^ 3 | 7 => 0 | 8 => F9.w ^ 5 | 9 => F9.w ^ 7
      | 10 => (2 : F9) | 11 => F9.w ^ 7 | 12 => F9.w ^ 7 | 13 => 0 | 14 => F9.w
      | 15 => F9.w ^ 3 | 16 => 1 | 17 => F9.w ^ 3 | 18 => F9.w ^ 3 | _ => 0

/-- Definitional expansion of `qd1Row4`. -/
theorem qd1Row4_def :
    qd1Row4 = skewPolyOfCoeff frobF9.toRingHom 18
      fun k ↦ match k with
        | 0 => F9.w ^ 7 | 1 => 0 | 2 => F9.w | 3 => F9.w ^ 3 | 4 => 1
        | 5 => F9.w ^ 3 | 6 => F9.w ^ 3 | 7 => 0 | 8 => F9.w ^ 5 | 9 => F9.w ^ 7
        | 10 => (2 : F9) | 11 => F9.w ^ 7 | 12 => F9.w ^ 7 | 13 => 0 | 14 => F9.w
        | 15 => F9.w ^ 3 | 16 => 1 | 17 => F9.w ^ 3 | 18 => F9.w ^ 3 | _ => 0 := by rfl

/-- Nonzero remainder $r_{d1}(x)$ of degree $19 < 20$ from right-dividing $h_1^\dagger(x) h_1(x)$
by $x^{20} - 1$. -/
noncomputable def rd1Row4 : SkewPoly F9 frobF9.toRingHom :=
  skewPolyOfCoeff frobF9.toRingHom 19
    fun k ↦ if k < 20 then
      match k % 4 with
      | 0 => F9.w ^ 6
      | 1 => F9.w ^ 3
      | 2 => F9.w ^ 2
      | _ => F9.w ^ 7
    else 0

/-- Definitional expansion of `rd1Row4`. -/
theorem rd1Row4_def :
    rd1Row4 = skewPolyOfCoeff frobF9.toRingHom 19
      fun k ↦ if k < 20 then
        match k % 4 with
        | 0 => F9.w ^ 6
        | 1 => F9.w ^ 3
        | 2 => F9.w ^ 2
        | _ => F9.w ^ 7
      else 0 := by rfl

/-- Quotient $q_{d2}(x)$ in the right Euclidean division of $h_2^\dagger(x) h_2(x)$ by
$x^{20} - 1$ (degree $16$). -/
noncomputable def qd2Row4 : SkewPoly F9 frobF9.toRingHom :=
  skewPolyOfCoeff frobF9.toRingHom 16
    fun k ↦ match k with
      | 0 => 0 | 1 => F9.w ^ 7 | 2 => 1 | 3 => F9.w ^ 5 | 4 => F9.w ^ 7
      | 5 => 0 | 6 => 0 | 7 => 0 | 8 => F9.w ^ 3 | 9 => F9.w ^ 3
      | 10 => (2 : F9) | 11 => F9.w | 12 => 0 | 13 => F9.w ^ 7 | 14 => 1
      | 15 => F9.w ^ 5 | 16 => F9.w ^ 7 | _ => 0

/-- Definitional expansion of `qd2Row4`. -/
theorem qd2Row4_def :
    qd2Row4 = skewPolyOfCoeff frobF9.toRingHom 16
      fun k ↦ match k with
        | 0 => 0 | 1 => F9.w ^ 7 | 2 => 1 | 3 => F9.w ^ 5 | 4 => F9.w ^ 7
        | 5 => 0 | 6 => 0 | 7 => 0 | 8 => F9.w ^ 3 | 9 => F9.w ^ 3
        | 10 => (2 : F9) | 11 => F9.w | 12 => 0 | 13 => F9.w ^ 7 | 14 => 1
        | 15 => F9.w ^ 5 | 16 => F9.w ^ 7 | _ => 0 := by rfl

/-- Nonzero remainder $r_{d2}(x)$ of degree $19 < 20$ from right-dividing $h_2^\dagger(x) h_2(x)$
by $x^{20} - 1$. -/
noncomputable def rd2Row4 : SkewPoly F9 frobF9.toRingHom :=
  skewPolyOfCoeff frobF9.toRingHom 19
    fun k ↦ if k < 20 then
      match k % 4 with
      | 0 => F9.w ^ 7
      | 1 => F9.w ^ 3
      | 2 => (2 : F9)
      | _ => F9.w
    else 0

/-- Definitional expansion of `rd2Row4`. -/
theorem rd2Row4_def :
    rd2Row4 = skewPolyOfCoeff frobF9.toRingHom 19
      fun k ↦ if k < 20 then
        match k % 4 with
        | 0 => F9.w ^ 7
        | 1 => F9.w ^ 3
        | 2 => (2 : F9)
        | _ => F9.w
      else 0 := by rfl

/-- Cyclic component code $\mathcal{C}' = \langle f_{\mathrm{Row4}}(x) \rangle$ of length $729$
over $\mathbb{F}_9$. -/
noncomputable def codeRow4Alpha : LinearCode F9 (Fin 729) :=
  TauCeti.cyclicCodeOfGenPoly 729 fRow4

/-- Definitional expansion of `codeRow4Alpha`. -/
theorem codeRow4Alpha_def : codeRow4Alpha = TauCeti.cyclicCodeOfGenPoly 729 fRow4 := by rfl

/-- First skew cyclic component $\mathcal{C}_1 = \langle g_{1,\mathrm{Row4}}(x) \rangle$ of
length $20$ over $\mathbb{F}_9$. -/
noncomputable def codeRow4Beta1 : LinearCode F9 (Fin 20) :=
  skewCyclicCodeOfGenPoly frobF9.toRingHom 20 g1Row4

/-- Definitional expansion of `codeRow4Beta1`. -/
theorem codeRow4Beta1_def :
    codeRow4Beta1 = skewCyclicCodeOfGenPoly frobF9.toRingHom 20 g1Row4 := by rfl

/-- Second skew cyclic component $\mathcal{C}_2 = \langle g_{2,\mathrm{Row4}}(x) \rangle$ of
length $20$ over $\mathbb{F}_9$. -/
noncomputable def codeRow4Beta2 : LinearCode F9 (Fin 20) :=
  skewCyclicCodeOfGenPoly frobF9.toRingHom 20 g2Row4

/-- Definitional expansion of `codeRow4Beta2`. -/
theorem codeRow4Beta2_def :
    codeRow4Beta2 = skewCyclicCodeOfGenPoly frobF9.toRingHom 20 g2Row4 := by rfl

/-- Skew cyclic $\mathcal{R}$-code $\mathscr{C} = \xi_1 \mathcal{C}_1 \oplus \xi_2 \mathcal{C}_2$
of length $20$ for Row 4. -/
noncomputable def codeRow4Beta : LinearCode (IdempRing F9) (Fin 20) :=
  ringCodeFromComps codeRow4Beta1 codeRow4Beta2

/-- Definitional expansion of `codeRow4Beta`. -/
theorem codeRow4Beta_def : codeRow4Beta = ringCodeFromComps codeRow4Beta1 codeRow4Beta2 := by rfl

/-- The separable $\mathbb{F}_9\mathcal{R}$-skew cyclic code of length $(729, 20)$ in Table 1
Row 4. -/
noncomputable def codeRow4 : MixedLinearCode F9 729 20 :=
  mixedCodeProd codeRow4Alpha codeRow4Beta

/-- Definitional expansion of `codeRow4`. -/
theorem codeRow4_def : codeRow4 = mixedCodeProd codeRow4Alpha codeRow4Beta := by rfl

private lemma fRow4_eq_polyOfCoeff :
    fRow4 = polyOfCoeff 4
      fun k ↦ if k < 5 then
        match k with | 4 => 1 | 3 => (2 : F9) | 2 => 0 | 1 => (2 : F9) | _ => 1
      else 0 := by
  rw [polyOfCoeff_four, fRow4_def]; simp

private lemma g1Row4_eq_skewPolyOfCoeff :
    g1Row4 = skewPolyOfCoeff frobF9.toRingHom 1
      fun k ↦ if k < 2 then (if k = 1 then F9.w else 1) else 0 := by
  rw [skewPolyOfCoeff_one, g1Row4_def]
  simp only [Nat.reduceLT, Nat.reduceEqDiff, ↓reduceIte, C_one]

private lemma g2Row4_eq_skewPolyOfCoeff :
    g2Row4 = skewPolyOfCoeff frobF9.toRingHom 2
      fun k ↦ if k < 3 then match k with | 2 => F9.w ^ 5 | 1 => F9.w ^ 3 | _ => 1 else 0 := by
  rw [skewPolyOfCoeff_two, g2Row4_def]
  simp only [Nat.reduceLT, ↓reduceIte, C_one]

/-- Natural degree of `fRow4` is `4`. -/
theorem natDegree_fRow4 : fRow4.natDegree = 4 :=
  natDegree_polyOfCoeff_eq fRow4_eq_polyOfCoeff
    (fun k hk ↦ by simp [show ¬ k < 5 by omega]) (by decide)

/-- Natural degree of `g1Row4` is `1`. -/
theorem natDegree_g1Row4 : g1Row4.natDegree = 1 :=
  natDegree_skewPolyOfCoeff_eq g1Row4_eq_skewPolyOfCoeff
    (fun k hk ↦ by simp [show ¬ k < 2 by omega]) (by decide)

/-- Natural degree of `g2Row4` is `2`. -/
theorem natDegree_g2Row4 : g2Row4.natDegree = 2 :=
  natDegree_skewPolyOfCoeff_eq g2Row4_eq_skewPolyOfCoeff
    (fun k hk ↦ by simp [show ¬ k < 3 by omega]) (by decide)

/-- Natural degree of `h1Row4` is `19`. -/
theorem natDegree_h1Row4 : h1Row4.natDegree = 19 :=
  natDegree_skewPolyOfCoeff_eq h1Row4_def
    (fun k hk ↦ by simp [show ¬ k < 20 by omega]) (by decide)

/-- Natural degree of `h2Row4` is `18`. -/
theorem natDegree_h2Row4 : h2Row4.natDegree = 18 :=
  natDegree_skewPolyOfCoeff_eq h2Row4_def
    (fun k hk ↦ by simp [show ¬ k < 19 by omega]) (by decide)

/-- Over $\mathbb{F}_9$ (characteristic $3$), `fRow4 = (X - 1) ^ 4`. -/
theorem fRow4_eq_X_sub_one_pow_four : fRow4 = (Polynomial.X - 1 : F9[X]) ^ 4 := by
  have h3 : (Polynomial.C (3 : F9) : F9[X]) = 0 := by
    rw [show (3 : F9) = 0 by decide, map_zero]
  have hdiff : fRow4 - (Polynomial.X - 1 : F9[X]) ^ 4 =
      Polynomial.C (3 : F9) *
        (2 * Polynomial.X ^ 3 - 2 * Polynomial.X ^ 2 + 2 * Polynomial.X) := by
    simp only [fRow4_def, Polynomial.C_ofNat]
    ring
  rw [h3, zero_mul] at hdiff
  exact sub_eq_zero.mp hdiff

/-- `fRow4` is self-reciprocal: `fRow4.reverse = fRow4`. -/
theorem reverse_fRow4 : fRow4.reverse = fRow4 := by
  have hfc := coeff_polyOfCoeff fRow4_eq_polyOfCoeff (fun k hk ↦ by simp [show ¬ k < 5 by omega])
  refine AddMonoidAlgebra.ext (Finsupp.ext fun k ↦ ?_)
  rw [Polynomial.coeff_reverse, natDegree_fRow4]
  rcases k with _ | _ | _ | _ | _ | k
  · rw [Polynomial.revAt_zero, hfc 4, hfc 0]; decide
  · rw [show Polynomial.revAt 4 1 = 3 by decide, hfc 3, hfc 1]; decide
  · rw [show Polynomial.revAt 4 2 = 2 by decide]
  · rw [show Polynomial.revAt 4 3 = 1 by decide, hfc 1, hfc 3]; decide
  · rw [show Polynomial.revAt 4 4 = 0 by decide, hfc 0, hfc 4]; decide
  · rw [Polynomial.revAt_eq_self_of_lt (by omega)]

/-- Over $\mathbb{F}_9$ (characteristic $3$), $(x - 1)^9 = x^9 - 1$. -/
theorem X_sub_one_pow_nine : (Polynomial.X - 1 : F9[X]) ^ 9 = Polynomial.X ^ 9 - 1 := by
  simpa using X_pow_sub_one_pow_char_pow (F := F9) (p := 3) 1 2

/-- `fRow4` divides $x^9 - 1$ in $\mathbb{F}_9[x]$. -/
theorem fRow4_dvd_X_pow_9_sub_one : fRow4 ∣ Polynomial.X ^ 9 - 1 := by
  rw [fRow4_eq_X_sub_one_pow_four, ← X_sub_one_pow_nine]
  exact pow_dvd_pow (Polynomial.X - 1 : F9[X]) (by decide)

/-- `fRow4` divides $x^{729} - 1$ in $\mathbb{F}_9[x]$. -/
theorem fRow4_dvd_X_pow_729_sub_one : fRow4 ∣ Polynomial.X ^ 729 - 1 :=
  fRow4_dvd_X_pow_9_sub_one.trans (X_pow_sub_one_dvd_of_dvd (show 9 ∣ 729 by decide))

/-- Self-reciprocal divisibility $f_{\mathrm{Row4}}(x) f_{\mathrm{Row4}}^*(x) \mid x^{729} - 1$. -/
theorem fRow4_mul_fRow4_reverse_dvd :
    fRow4 * fRow4.reverse ∣ Polynomial.X ^ 729 - 1 := by
  have hdvd9 : fRow4 * fRow4.reverse ∣ Polynomial.X ^ 9 - 1 := by
    rw [reverse_fRow4, fRow4_eq_X_sub_one_pow_four, ← pow_add, ← X_sub_one_pow_nine]
    exact pow_dvd_pow (Polynomial.X - 1 : F9[X]) (by decide)
  exact hdvd9.trans (X_pow_sub_one_dvd_of_dvd (show 9 ∣ 729 by decide))

/-- Non-orthogonality coefficient condition `fRow4.coeff 9 - 1 * fRow4.coeff 0 ≠ 0`. -/
theorem fRow4_coeff_9_sub_coeff_0_ne_zero : fRow4.coeff 9 - 1 * fRow4.coeff 0 ≠ 0 := by
  have hfc := coeff_polyOfCoeff fRow4_eq_polyOfCoeff (fun k hk ↦ by simp [show ¬ k < 5 by omega])
  rw [hfc 9, hfc 0]; decide

/-- Explicit factorization $h_1(x) g_1(x) = x^{20} - 1$ in $\mathbb{F}_9[x; \Theta]$ for Row 4. -/
theorem h1Row4_mul_g1Row4 : h1Row4 * g1Row4 = OreExtension.X ^ 20 - 1 :=
  skewPoly_mul_eq_X_pow_sub_one (θ := fun x : F9 ↦ frobF9 x) frobF9_iterate
    (M := 20) (Dp := 19) (Dq := 1)
    h1Row4_def (fun k hk ↦ by simp [show ¬ k < 20 by omega])
    g1Row4_eq_skewPolyOfCoeff (fun k hk ↦ by simp [show ¬ k < 2 by omega])
    (by decide) (by decide)

/-- Explicit factorization $h_2(x) g_2(x) = x^{20} - 1$ in $\mathbb{F}_9[x; \Theta]$ for Row 4. -/
theorem h2Row4_mul_g2Row4 : h2Row4 * g2Row4 = OreExtension.X ^ 20 - 1 :=
  skewPoly_mul_eq_X_pow_sub_one (θ := fun x : F9 ↦ frobF9 x) frobF9_iterate
    (M := 20) (Dp := 18) (Dq := 2)
    h2Row4_def (fun k hk ↦ by simp [show ¬ k < 19 by omega])
    g2Row4_eq_skewPolyOfCoeff (fun k hk ↦ by simp [show ¬ k < 3 by omega])
    (by decide) (by decide)

/-- Exact classical linear-code parameters `[769, 762, 2]_9` for `mixedGrayCode` of `codeRow4`. -/
theorem hasCodeParameters_mixedGrayCode_codeRow4 :
    HasCodeParameters (mixedGrayCode (benchmarkMatrix F9) codeRow4) 762 2 := by
  have h := hasCodeParameters_mixedGrayCode_cyclic_skew_of_weightTwo two_ne_zero_F9
    fRow4_dvd_X_pow_729_sub_one
    (by rw [natDegree_fRow4]; decide) (by rw [natDegree_fRow4]; decide)
    ⟨h1Row4, h1Row4_mul_g1Row4⟩ (by rw [natDegree_g1Row4])
    ⟨h2Row4, h2Row4_mul_g2Row4⟩ (by rw [natDegree_g2Row4]; decide)
    (m := 9) (by decide) (by decide) (c := (1 : F9)) one_ne_zero
    (by simpa only [map_one] using fRow4_dvd_X_pow_9_sub_one)
    (by simpa only [one_mul] using fRow4_coeff_9_sub_coeff_0_ne_zero)
  dsimp only at h
  rw [natDegree_fRow4, natDegree_g1Row4, natDegree_g2Row4] at h
  rw [show (729 - 4) + (20 - 1) + (20 - 2) = 762 by rfl] at h
  rw [codeRow4_def, codeRow4Alpha_def, codeRow4Beta_def, codeRow4Beta1_def, codeRow4Beta2_def]
  exact h

/-- Refutation of the `[769, 762, 3]_9` distance claim in Table 1 Row 4 of `arXiv:2305.10404v1`.
-/
theorem not_hasCodeParameters_mixedGrayCode_codeRow4_three :
    ¬ HasCodeParameters (mixedGrayCode (benchmarkMatrix F9) codeRow4) 762 3 := by
  intro h
  have hd := hasCodeParameters_mixedGrayCode_codeRow4.2
  rw [h.2] at hd
  omega

/-- Right Euclidean division identity $h_1^\dagger(x) h_1(x) = q_{d1}(x)(x^{20} - 1) + r_{d1}(x)$
in $\mathbb{F}_9[x; \Theta]$ for Row 4. -/
theorem skewDagger_h1Row4_mul_h1Row4_eq :
    skewDagger frobF9.toRingHom h1Row4 * h1Row4 = qd1Row4 * (OreExtension.X ^ 20 - 1) + rd1Row4 :=
  skewDagger_mul_eq_mul_X_pow_sub_one_add (θ := fun x : F9 ↦ frobF9 x) frobF9_iterate
    (M := 20) (Dh := 19) (Dq := 18) (Dr := 19) (K := 40)
    h1Row4_def (fun k hk ↦ by simp [show ¬ k < 20 by omega]) natDegree_h1Row4
    qd1Row4_def (fun k hk ↦ by match k with | k' + 19 => rfl)
    rd1Row4_def (fun k hk ↦ by simp [show ¬ k < 20 by omega])
    (by decide) (by decide)

/-- Right Euclidean division identity $h_2^\dagger(x) h_2(x) = q_{d2}(x)(x^{20} - 1) + r_{d2}(x)$
in $\mathbb{F}_9[x; \Theta]$ for Row 4. -/
theorem skewDagger_h2Row4_mul_h2Row4_eq :
    skewDagger frobF9.toRingHom h2Row4 * h2Row4 = qd2Row4 * (OreExtension.X ^ 20 - 1) + rd2Row4 :=
  skewDagger_mul_eq_mul_X_pow_sub_one_add (θ := fun x : F9 ↦ frobF9 x) frobF9_iterate
    (M := 20) (Dh := 18) (Dq := 16) (Dr := 19) (K := 40)
    h2Row4_def (fun k hk ↦ by simp [show ¬ k < 19 by omega]) natDegree_h2Row4
    qd2Row4_def (fun k hk ↦ by match k with | k' + 17 => rfl)
    rd2Row4_def (fun k hk ↦ by simp [show ¬ k < 20 by omega])
    (by decide) (by decide)

/-- Exact degree `natDegree rd1Row4 = 19`. -/
theorem natDegree_rd1Row4 : rd1Row4.natDegree = 19 :=
  natDegree_skewPolyOfCoeff_eq rd1Row4_def
    (fun k hk ↦ by simp [show ¬ k < 20 by omega]) (by decide)

/-- Exact degree `natDegree rd2Row4 = 19`. -/
theorem natDegree_rd2Row4 : rd2Row4.natDegree = 19 :=
  natDegree_skewPolyOfCoeff_eq rd2Row4_def
    (fun k hk ↦ by simp [show ¬ k < 20 by omega]) (by decide)

/-- The remainder `rd1Row4` is nonzero. -/
theorem rd1Row4_ne_zero : rd1Row4 ≠ 0 := by
  intro h0
  have hdeg := congrArg OreExtension.natDegree h0
  rw [natDegree_rd1Row4, natDegree_zero] at hdeg
  omega

/-- The remainder `rd2Row4` is nonzero. -/
theorem rd2Row4_ne_zero : rd2Row4 ≠ 0 := by
  intro h0
  have hdeg := congrArg OreExtension.natDegree h0
  rw [natDegree_rd2Row4, natDegree_zero] at hdeg
  omega

/-- Refutation: $x^{20} - 1$ does not right-divide $h_1^\dagger(x) h_1(x)$ in Table 1 Row 4. -/
theorem not_exists_mul_X_pow_20_sub_one_dagger_h1Row4 :
    ¬ ∃ q : SkewPoly F9 frobF9.toRingHom,
      q * (OreExtension.X ^ 20 - 1) = skewDagger frobF9.toRingHom h1Row4 * h1Row4 :=
  not_exists_mul_X_pow_sub_one_of_eq_mul_add skewDagger_h1Row4_mul_h1Row4_eq
    rd1Row4_ne_zero (by rw [natDegree_rd1Row4]; decide)

/-- Refutation: $x^{20} - 1$ does not right-divide $h_2^\dagger(x) h_2(x)$ in Table 1 Row 4. -/
theorem not_exists_mul_X_pow_20_sub_one_dagger_h2Row4 :
    ¬ ∃ q : SkewPoly F9 frobF9.toRingHom,
      q * (OreExtension.X ^ 20 - 1) = skewDagger frobF9.toRingHom h2Row4 * h2Row4 :=
  not_exists_mul_X_pow_sub_one_of_eq_mul_add skewDagger_h2Row4_mul_h2Row4_eq
    rd2Row4_ne_zero (by rw [natDegree_rd2Row4]; decide)

/-- Refutation: the first skew component code `codeRow4Beta1` is not dual-containing. -/
theorem not_euclideanDual_le_codeRow4Beta1 :
    ¬ (codeRow4Beta1.euclideanDual ≤ codeRow4Beta1) := by
  rw [codeRow4Beta1_def, skewCyclicCodeOfGenPoly_dual_le_iff frobF9
    (frobF9_iterate_even (show 20 % 2 = 0 by decide)) h1Row4_mul_g1Row4]
  exact not_exists_mul_X_pow_20_sub_one_dagger_h1Row4

/-- Refutation: the second skew component code `codeRow4Beta2` is not dual-containing. -/
theorem not_euclideanDual_le_codeRow4Beta2 :
    ¬ (codeRow4Beta2.euclideanDual ≤ codeRow4Beta2) := by
  rw [codeRow4Beta2_def, skewCyclicCodeOfGenPoly_dual_le_iff frobF9
    (frobF9_iterate_even (show 20 % 2 = 0 by decide)) h2Row4_mul_g2Row4]
  exact not_exists_mul_X_pow_20_sub_one_dagger_h2Row4

/-- Refutation: the mixed code `codeRow4` of Table 1 Row 4 is not dual-containing. -/
theorem not_isMixedDualContaining_codeRow4 : ¬ IsMixedDualContaining codeRow4 := by
  change ¬ mixedDual codeRow4 ≤ codeRow4
  rw [codeRow4_def, codeRow4Beta_def, ← mixedDual_le_mixedCodeProd_iff,
    euclideanDual_ringCodeFromComps, ringCodeFromComps_le_ringCodeFromComps_iff]
  rintro ⟨_, h1, _⟩
  exact not_euclideanDual_le_codeRow4Beta1 h1

/-- Refutation: the Gray image `mixedGrayCode (benchmarkMatrix F9) codeRow4` is not
dual-containing (hence does not define a symmetric CSS quantum code as claimed in Table 1 Row 4).
-/
theorem not_euclideanDual_le_mixedGrayCode_codeRow4 :
    ¬ ((mixedGrayCode (benchmarkMatrix F9) codeRow4).euclideanDual ≤
        mixedGrayCode (benchmarkMatrix F9) codeRow4) := by
  rw [← isMixedDualContaining_iff_euclideanDual_le_mixedGrayCode two_ne_zero_F9
    benchmarkMatrix_mul_transpose
    (by rw [codeRow4_def]; exact isSeparableMixedCode_mixedCodeProd _ _)]
  exact not_isMixedDualContaining_codeRow4

/-- Weight-`2` Gray-image codeword from $(x^9 - 1, 0)$ for Row 4, showing `cssMinDist ≤ 2` as well.
-/
theorem cssMinDist_mixedGrayCode_codeRow4_le :
    cssMinDist (mixedGrayCode (benchmarkMatrix F9) codeRow4)
      (mixedGrayCode (benchmarkMatrix F9) codeRow4) ≤ 2 := by
  have h := weightTwo_grayCodeword_props (Θ := frobF9.toRingHom) (α := 729) (β := 20)
    (g₁ := g1Row4) (g₂ := g2Row4) (by rw [natDegree_fRow4]; decide)
    (m := 9) (by decide) (by decide) (c := (1 : F9)) one_ne_zero
    (by simpa only [map_one] using fRow4_dvd_X_pow_9_sub_one)
    (by simpa only [one_mul] using fRow4_coeff_9_sub_coeff_0_ne_zero)
  dsimp only at h
  rw [codeRow4_def, codeRow4Alpha_def, codeRow4Beta_def, codeRow4Beta1_def, codeRow4Beta2_def]
  exact h.2.2.2.2

end Row4

end Papers.arxiv_2305_10404
