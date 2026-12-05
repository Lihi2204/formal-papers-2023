module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feihu Liu, "On quotients of numerical
   semigroups for almost arithmetic progressions", arXiv:2312.06096,
   https://arxiv.org/abs/2312.06096, DOI: https://doi.org/10.1142/S0218196725500341. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2312_06096.InitialGaps

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Counterexamples, Worked Examples, and Specializations for Initial-Gap Progressions

Formalization of the counterexamples showing why `K < a` is needed in the `p ≤ K` branch of
Theorem , standing-hypothesis non-vacuity witnesses, Section 3 worked
examples (`lines 395–398`), Liu–Xin (`p = 1`) and Komatsu (`p = h = 1`) specializations
(`line 400`), and the `K = a - 1` sharpness witness of Feihu Liu,
*On quotients of numerical semigroups for almost arithmetic progressions*, `arXiv:2312.06096`
(`main.tex`).

## Main declarations

- `Papers.arxiv_2312_06096.not_initialGaps_without_lt_two`,
  `Papers.arxiv_2312_06096.not_initialGaps_without_lt_four`,
  `Papers.arxiv_2312_06096.not_initialGaps_without_lt_four_p_two`,
  `Papers.arxiv_2312_06096.not_forall_initialGaps_frobenius_without_lt`,
  `Papers.arxiv_2312_06096.not_forall_initialGaps_genus_without_lt`: concrete counterexamples
  and universal negations demonstrating failure of the `p ≤ K` formulas without `K < a`.
- `Papers.arxiv_2312_06096.exists_initialGaps_standing_hypotheses_gt`,
  `Papers.arxiv_2312_06096.exists_initialGaps_standing_hypotheses_le`: joint non-vacuity checks
  for both branches of the repaired theorem.
- `Papers.arxiv_2312_06096.numericalQuotient_initialGaps_example_gt`,
  `Papers.arxiv_2312_06096.numericalQuotient_initialGaps_example_le`: worked examples
  (`a = 86, p = 43` and `a = 300, p = 5`, `lines 395–398`).
- `Papers.arxiv_2312_06096.numericalFrobenius_initialGaps`,
  `Papers.arxiv_2312_06096.numericalGenus_initialGaps`,
  `Papers.arxiv_2312_06096.numericalFrobenius_initialGaps_one`,
  `Papers.arxiv_2312_06096.numericalGenus_initialGaps_one`: Liu–Xin (`p = 1`) and Komatsu
  (`p = h = 1`) specializations (`line 400`, repaired with `K < a`).

## Source correspondence

Specification file: `main.tex` (`arXiv:2312.06096`).

- Sections 1 and 3 (, `lines 176–193`, `375–391`):
  `Papers.arxiv_2312_06096.not_initialGaps_without_lt_two`,
  `Papers.arxiv_2312_06096.not_initialGaps_without_lt_four`,
  `Papers.arxiv_2312_06096.not_initialGaps_without_lt_four_p_two`,
  `Papers.arxiv_2312_06096.not_forall_initialGaps_frobenius_without_lt`,
  `Papers.arxiv_2312_06096.not_forall_initialGaps_genus_without_lt`.
- Section 3 Example (`lines 395–398`):
  `Papers.arxiv_2312_06096.numericalQuotient_initialGaps_example_gt`,
  `Papers.arxiv_2312_06096.numericalQuotient_initialGaps_example_le`.
- Section 3 Specialization Remarks (`line 400`):
  `Papers.arxiv_2312_06096.numericalFrobenius_initialGaps`,
  `Papers.arxiv_2312_06096.numericalGenus_initialGaps`,
  `Papers.arxiv_2312_06096.numericalFrobenius_initialGaps_one`,
  `Papers.arxiv_2312_06096.numericalGenus_initialGaps_one`.

## Formalization Notes

Documents and refutes the unguarded `p ≤ K` branch of Theorem
(`main.tex`, lines 176–193 and 375–391) without `K < a`, and pairs the Liu–Xin (`p = 1`) and
Komatsu (`p = h = 1`) specializations (`line 400`) with the repaired hypothesis `K < a`.
-/

public section

namespace Papers.arxiv_2312_06096

open AddSubmonoid

section ErratumCounterexamples

private lemma initialGaps_without_lt_values {a : ℕ} (ha : 2 ≤ a) :
    let g : Fin ((2 * a + 1) - a) → ℕ := fun i ↦ 1 * a + 1 * (a + 1 + i.1)
    Nat.setGcd (insert a (Set.range g)) = 1 ∧
      (numericalQuotient (AddSubmonoid.closure (insert a (Set.range g))) 1).numericalFrobenius =
        2 * (a : ℤ) - 1 ∧
      (numericalQuotient (AddSubmonoid.closure (insert a (Set.range g))) 1).numericalGenus =
        2 * (a - 1) := by
  intro g
  have hgcd : Nat.setGcd (insert a (Set.range g)) = 1 :=
    setGcd_initialGaps_eq_one_of_coprime (by omega) (by omega) (Nat.coprime_one_right a)
  let S : AddSubmonoid ℕ := AddSubmonoid.closure (insert a (Set.range g))
  have hS : S.IsNumericalSemigroup := (isNumericalSemigroup_closure_iff _).mpr hgcd
  have ha_pos : 0 < a := by omega
  have ha_mem : a ∈ S := subset_closure (Set.mem_insert a _)
  have hap : ∀ r : ℕ, 1 ≤ r → r < a → aperyElem S a r = 2 * a + r := by
    intro r hr1 hra
    apply aperyElem_eq_of_isLeast
    refine ⟨⟨?_, ?_⟩, fun t ⟨htS, htmod⟩ ↦ ?_⟩
    · have hr_lt : r - 1 < (2 * a + 1) - a := by omega
      have hg_eq : g ⟨r - 1, hr_lt⟩ = 2 * a + r := by
        dsimp [g]
        omega
      rw [← hg_eq]
      exact subset_closure
        (Set.mem_insert_of_mem a (Set.mem_range_self (⟨r - 1, hr_lt⟩ : Fin ((2 * a + 1) - a))))
    · rw [Nat.ModEq, show 2 * a + r = r + a * 2 by ring, Nat.add_mul_mod_self_left]
    · obtain ⟨u, x, hux⟩ := mem_closure_insert_range_iff.mp htS
      by_cases hx0 : ∀ i, x i = 0
      · have ht_eq : t = u * a := by
          rw [hux]
          simp [hx0]
        rw [Nat.ModEq, ht_eq, Nat.mul_mod_left, Nat.mod_eq_of_lt hra] at htmod
        omega
      · push Not at hx0
        obtain ⟨i₀, hi₀⟩ := hx0
        have ht_ge : 2 * a + 1 ≤ t := by
          have hg_ge : 2 * a + 1 ≤ g i₀ := by
            dsimp [g]
            omega
          have hmul : g i₀ ≤ x i₀ * g i₀ := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hi₀)
          have hsum : x i₀ * g i₀ ≤ ∑ i, x i * g i :=
            Finset.single_le_sum (f := fun i ↦ x i * g i) (fun _ _ ↦ Nat.zero_le _)
              (Finset.mem_univ i₀)
          omega
        have hmod_r : t % a = r := by
          rw [Nat.ModEq, Nat.mod_eq_of_lt hra] at htmod
          exact htmod
        have hdiv_ge : 2 ≤ t / a := by
          by_contra hlt
          have hle1 : t / a ≤ 1 := by omega
          have hde := Nat.div_add_mod t a
          have hmul : a * (t / a) ≤ a * 1 := Nat.mul_le_mul_left a hle1
          omega
        have hde := Nat.div_add_mod t a
        have hmul : 2 * a ≤ a * (t / a) := by
          rw [mul_comm a (t / a)]
          exact Nat.mul_le_mul_right a hdiv_ge
        omega
  refine ⟨hgcd, ?_, ?_⟩
  · rw [numericalQuotient_one,
      numericalFrobenius_eq_sup_aperyElem_mul hS ha_mem ha_pos (Nat.coprime_one_right a)]
    have hsup : (Finset.range a).sup (fun r ↦ aperyElem S a (1 * r)) = 2 * a + (a - 1) := by
      apply le_antisymm
      · refine Finset.sup_le fun r hr ↦ ?_
        rw [Finset.mem_range] at hr
        rcases Nat.eq_zero_or_pos r with rfl | hr_pos
        · simp
        · rw [one_mul, hap r hr_pos hr]
          omega
      · have hm : a - 1 ∈ Finset.range a := Finset.mem_range.mpr (by omega)
        have hle := Finset.le_sup (f := fun r ↦ aperyElem S a (1 * r)) hm
        rwa [one_mul, hap (a - 1) (by omega) (by omega)] at hle
    rw [hsup]
    omega
  · rw [numericalQuotient_one,
      numericalGenus_eq_sum_aperyElem_mul_div hS ha_mem ha_pos (Nat.coprime_one_right a),
      ← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot ha_pos]
    have h0 : aperyElem S a (1 * 0) / a = 0 := by simp
    have hsum : ∑ r ∈ Finset.Ico 1 a, aperyElem S a (1 * r) / a =
        ∑ r ∈ Finset.Ico 1 a, 2 := by
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [Finset.mem_Ico] at hr
      rw [one_mul, hap r hr.1 hr.2, Nat.add_div_of_dvd_right (by simp),
        Nat.mul_div_cancel _ ha_pos, Nat.div_eq_of_lt hr.2, add_zero]
    rw [h0, zero_add, hsum, Finset.sum_const, Nat.card_Ico, smul_eq_mul]
    ring

/-- Counterexample (`a = K = 2`, `p = 1`): all printed hypotheses of Theorem
hold for `A = (2, 5, 6, 7)`, yet `F(⟨A⟩ / 1) = 3 ≠ 4` and `g(⟨A⟩ / 1) = 2 ≠ 4`. -/
theorem not_initialGaps_without_lt_two :
    let g : Fin (5 - 2) → ℕ := fun i ↦ 1 * 2 + 1 * (2 + 1 + i.1)
    (2 ≤ 2 ∧ 0 < 1 ∧ 0 < 2 ∧ 0 < 5 ∧ 2 ≤ (5 - 1) / 2 ∧ 1 ∣ 2 ∧ 1 ≤ 2) ∧
      Nat.setGcd (insert 2 (Set.range g)) = 1 ∧
      (numericalQuotient (AddSubmonoid.closure (insert 2 (Set.range g))) 1).numericalFrobenius =
        3 ∧
      (numericalQuotient (AddSubmonoid.closure (insert 2 (Set.range g))) 1).numericalFrobenius ≠
        (((2 + (2 / 1) * 1 + 5 - 1) / 5 : ℕ) : ℤ) * ((1 * 2 / 1 : ℕ) : ℤ) +
          ((2 * (1 - 1) / 1 : ℕ) : ℤ) + ((2 / 1 : ℕ) : ℤ) * (1 : ℤ) ∧
      (numericalQuotient (AddSubmonoid.closure (insert 2 (Set.range g))) 1).numericalGenus = 2 ∧
      (numericalQuotient (AddSubmonoid.closure (insert 2 (Set.range g))) 1).numericalGenus ≠
        1 * (∑ r ∈ Finset.Ico 1 (2 / 1 + 1), (2 + r * 1 + 5 - 1) / 5 +
          ∑ r ∈ Finset.Ico (2 / 1 + 1) (2 / 1), (r * 1 + 5 - 1) / 5) +
          (2 - 1) * (1 - 1) / (2 * 1) + (2 / 1) * 1 := by
  intro g
  obtain ⟨hgcd, hF, hg⟩ := initialGaps_without_lt_values (a := 2) (by decide)
  refine ⟨by decide, hgcd, by simpa [g] using hF, ?_, by simpa [g] using hg, ?_⟩
  · rw [show (numericalQuotient
        (AddSubmonoid.closure (insert 2 (Set.range g))) 1).numericalFrobenius = 3 from
      by simpa [g] using hF]
    norm_num
  · rw [show (numericalQuotient
        (AddSubmonoid.closure (insert 2 (Set.range g))) 1).numericalGenus = 2 from
      by simpa [g] using hg]
    decide

/-- Counterexample (`a = K = 4`, `p = 1`): all printed hypotheses of Theorem
hold for `A = (4, 9, 10, 11, 12, 13)`, yet `F(⟨A⟩ / 1) = 7 ≠ 8` and `g(⟨A⟩ / 1) = 6 ≠ 8`. -/
theorem not_initialGaps_without_lt_four :
    let g : Fin (9 - 4) → ℕ := fun i ↦ 1 * 4 + 1 * (4 + 1 + i.1)
    (2 ≤ 4 ∧ 0 < 1 ∧ 0 < 4 ∧ 0 < 9 ∧ 4 ≤ (9 - 1) / 2 ∧ 1 ∣ 4 ∧ 1 ≤ 4) ∧
      Nat.setGcd (insert 4 (Set.range g)) = 1 ∧
      (numericalQuotient (AddSubmonoid.closure (insert 4 (Set.range g))) 1).numericalFrobenius =
        7 ∧
      (numericalQuotient (AddSubmonoid.closure (insert 4 (Set.range g))) 1).numericalFrobenius ≠
        (((4 + (4 / 1) * 1 + 9 - 1) / 9 : ℕ) : ℤ) * ((1 * 4 / 1 : ℕ) : ℤ) +
          ((4 * (1 - 1) / 1 : ℕ) : ℤ) + ((4 / 1 : ℕ) : ℤ) * (1 : ℤ) ∧
      (numericalQuotient (AddSubmonoid.closure (insert 4 (Set.range g))) 1).numericalGenus = 6 ∧
      (numericalQuotient (AddSubmonoid.closure (insert 4 (Set.range g))) 1).numericalGenus ≠
        1 * (∑ r ∈ Finset.Ico 1 (4 / 1 + 1), (4 + r * 1 + 9 - 1) / 9 +
          ∑ r ∈ Finset.Ico (4 / 1 + 1) (4 / 1), (r * 1 + 9 - 1) / 9) +
          (4 - 1) * (1 - 1) / (2 * 1) + (4 / 1) * 1 := by
  intro g
  obtain ⟨hgcd, hF, hg⟩ := initialGaps_without_lt_values (a := 4) (by decide)
  refine ⟨by decide, hgcd, by simpa [g] using hF, ?_, by simpa [g] using hg, ?_⟩
  · rw [show (numericalQuotient
        (AddSubmonoid.closure (insert 4 (Set.range g))) 1).numericalFrobenius = 7 from
      by simpa [g] using hF]
    norm_num
  · rw [show (numericalQuotient
        (AddSubmonoid.closure (insert 4 (Set.range g))) 1).numericalGenus = 6 from
      by simpa [g] using hg]
    decide

/-- Counterexample with `1 < p ≤ K` (`a = K = 4`, `p = 2`): all printed hypotheses of Theorem
 hold for `A = (4, 9, 10, 11, 12, 13)`, yet
`⟨A⟩ / 2 = ⟨2, 5⟩` has `F(⟨A⟩ / 2) = 3 ≠ 4` and `g(⟨A⟩ / 2) = 2 ≠ 4`. -/
theorem not_initialGaps_without_lt_four_p_two :
    let g : Fin (9 - 4) → ℕ := fun i ↦ 1 * 4 + 1 * (4 + 1 + i.1)
    (2 ≤ 4 ∧ 0 < 1 ∧ 0 < 4 ∧ 0 < 9 ∧ 4 ≤ (9 - 1) / 2 ∧ 0 < 2 ∧ 2 ∣ 4 ∧ 2 ≤ 4) ∧
      Nat.setGcd (insert 4 (Set.range g)) = 1 ∧
      (numericalQuotient (AddSubmonoid.closure (insert 4 (Set.range g))) 2).numericalFrobenius =
        3 ∧
      (numericalQuotient (AddSubmonoid.closure (insert 4 (Set.range g))) 2).numericalFrobenius ≠
        (((4 + (4 / 2) * 2 + 9 - 1) / 9 : ℕ) : ℤ) * ((1 * 4 / 2 : ℕ) : ℤ) +
          ((4 * (1 - 1) / 2 : ℕ) : ℤ) + ((4 / 2 : ℕ) : ℤ) * (1 : ℤ) ∧
      (numericalQuotient (AddSubmonoid.closure (insert 4 (Set.range g))) 2).numericalGenus = 2 ∧
      (numericalQuotient (AddSubmonoid.closure (insert 4 (Set.range g))) 2).numericalGenus ≠
        1 * (∑ r ∈ Finset.Ico 1 (4 / 2 + 1), (4 + r * 2 + 9 - 1) / 9 +
          ∑ r ∈ Finset.Ico (4 / 2 + 1) (4 / 2), (r * 2 + 9 - 1) / 9) +
          (4 - 2) * (1 - 1) / (2 * 2) + (4 / 2) * 1 := by
  intro g
  have hgcd : Nat.setGcd (insert 4 (Set.range g)) = 1 :=
    setGcd_initialGaps_eq_one_of_coprime (by omega) (by omega) (Nat.coprime_one_right 4)
  let Q : AddSubmonoid ℕ := numericalQuotient (AddSubmonoid.closure (insert 4 (Set.range g))) 2
  have hQ_eq : Q = AddSubmonoid.closure ({2, 5} : Set ℕ) := by
    ext n
    rw [mem_numericalQuotient_iff, mem_closure_insert_range_iff, mem_closure_pair]
    simp only [smul_eq_mul]
    constructor
    · rintro ⟨u, x, hx⟩
      have hg0 : g 0 = 9 := rfl
      have hg1 : g 1 = 10 := rfl
      have hg2 : g 2 = 11 := rfl
      have hg3 : g 3 = 12 := rfl
      have hg4 : g 4 = 13 := rfl
      rw [Fin.sum_univ_five, hg0, hg1, hg2, hg3, hg4] at hx
      have hne : n ≠ 1 ∧ n ≠ 3 := by
        rcases Nat.eq_zero_or_pos (x 0 + x 1 + x 2 + x 3 + x 4) with hs0 | hs_pos
        · have hx0 : x 0 = 0 := by omega
          have hx1 : x 1 = 0 := by omega
          have hx2 : x 2 = 0 := by omega
          have hx3 : x 3 = 0 := by omega
          have hx4 : x 4 = 0 := by omega
          rw [hx0, hx1, hx2, hx3, hx4] at hx
          omega
        · have h9 : 9 * 1 ≤ 9 * (x 0 + x 1 + x 2 + x 3 + x 4) := Nat.mul_le_mul_left 9 hs_pos
          have h0 : 9 * x 0 ≤ x 0 * 9 := by omega
          have h1 : 9 * x 1 ≤ x 1 * 10 := by omega
          have h2 : 9 * x 2 ≤ x 2 * 11 := by omega
          have h3 : 9 * x 3 ≤ x 3 * 12 := by omega
          have h4 : 9 * x 4 ≤ x 4 * 13 := by omega
          omega
      have hrec : ∀ m : ℕ, m ≠ 1 → m ≠ 3 → ∃ a b : ℕ, a * 2 + b * 5 = m := by
        intro m hm1 hm3
        rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · exact ⟨k, 0, by ring⟩
        · have hk2 : 2 ≤ k := by omega
          exact ⟨k - 2, 1, by omega⟩
      exact hrec n hne.1 hne.2
    · rintro ⟨a, b, rfl⟩
      refine ⟨a, ![0, b, 0, 0, 0], ?_⟩
      rw [Fin.sum_univ_five]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_mul, add_zero,
        zero_add]
      have hg1_val : g 1 = 10 := rfl
      rw [hg1_val]
      ring
  have hF : Q.numericalFrobenius = 3 := by
    rw [hQ_eq, numericalFrobenius_closure_pair (by decide) (by decide) (by decide)]
    norm_num
  have hg : Q.numericalGenus = 2 := by
    rw [hQ_eq, numericalGenus_closure_pair (by decide) (by decide) (by decide)]
  refine ⟨by decide, hgcd, hF, ?_, hg, ?_⟩
  · change Q.numericalFrobenius ≠ _
    rw [hF]
    norm_num
  · change Q.numericalGenus ≠ _
    rw [hg]
    decide

/-- Universal negation of the unguarded `p ≤ K` Frobenius formula in :
it is false that every tuple `(a, h, d, K, k, p)` satisfying all printed hypotheses satisfies
the `p ≤ K` Frobenius formula without `K < a`. -/
theorem not_forall_initialGaps_frobenius_without_lt :
    ¬ ∀ (a h d K k p : ℕ),
      2 ≤ a → 0 < h → 0 < d → 0 < K → 0 < k → K ≤ (k - 1) / 2 → 0 < p → p ∣ a → p ≤ K →
      Nat.setGcd (insert a (Set.range fun i : Fin (k - K) ↦ h * a + d * (K + 1 + i.1))) = 1 →
      (numericalQuotient (AddSubmonoid.closure (insert a (Set.range fun i : Fin (k - K) ↦
          h * a + d * (K + 1 + i.1)))) p).numericalFrobenius =
        (((a + (K / p) * p + k - 1) / k : ℕ) : ℤ) * ((h * a / p : ℕ) : ℤ) +
          ((a * (d - 1) / p : ℕ) : ℤ) + ((K / p : ℕ) : ℤ) * (d : ℤ) := by
  intro hfor
  have h2 := hfor 2 1 1 2 5 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  obtain ⟨_, hgcd, _, hne, _, _⟩ := not_initialGaps_without_lt_two
  exact hne (h2 hgcd)

/-- Universal negation of the unguarded `p ≤ K` genus formula in :
it is false that every tuple `(a, h, d, K, k, p)` satisfying all printed hypotheses satisfies
the `p ≤ K` genus formula without `K < a`. -/
theorem not_forall_initialGaps_genus_without_lt :
    ¬ ∀ (a h d K k p : ℕ),
      2 ≤ a → 0 < h → 0 < d → 0 < K → 0 < k → K ≤ (k - 1) / 2 → 0 < p → p ∣ a → p ≤ K →
      Nat.setGcd (insert a (Set.range fun i : Fin (k - K) ↦ h * a + d * (K + 1 + i.1))) = 1 →
      (numericalQuotient (AddSubmonoid.closure (insert a (Set.range fun i : Fin (k - K) ↦
          h * a + d * (K + 1 + i.1)))) p).numericalGenus =
        h * (∑ r ∈ Finset.Ico 1 (K / p + 1), (a + r * p + k - 1) / k +
            ∑ r ∈ Finset.Ico (K / p + 1) (a / p), (r * p + k - 1) / k) +
          (a - p) * (d - 1) / (2 * p) + (K / p) * d := by
  intro hfor
  have h2 := hfor 2 1 1 2 5 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  obtain ⟨_, hgcd, _, _, _, hne⟩ := not_initialGaps_without_lt_two
  exact hne (h2 hgcd)

end ErratumCounterexamples

section ExamplesAndSpecializations

/-- Joint non-vacuity witness for the `p > K` hypotheses of  (with
`a = 86, h = 5, d = 9, K = 2, k = 6, p = 43`). -/
theorem exists_initialGaps_standing_hypotheses_gt :
    ∃ a h d K k p : ℕ,
      2 ≤ a ∧ 0 < h ∧ 0 < d ∧ 0 < k ∧ K ≤ (k - 1) / 2 ∧ 0 < p ∧ p ∣ a ∧ K < p ∧ K < a ∧
      Nat.setGcd (insert a (Set.range fun i : Fin (k - K) ↦ h * a + d * (K + 1 + i.1))) = 1 :=
  ⟨86, 5, 9, 2, 6, 43, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide,
    setGcd_initialGaps_eq_one_of_coprime (by decide) (by decide) (by decide)⟩

/-- Joint non-vacuity witness for the repaired `p ≤ K` hypotheses of
(with `a = 300, h = 4, d = 7, K = 6, k = 13, p = 5`, including `K < a`). -/
theorem exists_initialGaps_standing_hypotheses_le :
    ∃ a h d K k p : ℕ,
      2 ≤ a ∧ 0 < h ∧ 0 < d ∧ 0 < k ∧ K ≤ (k - 1) / 2 ∧ 0 < p ∧ p ∣ a ∧ p ≤ K ∧ K < a ∧
      Nat.setGcd (insert a (Set.range fun i : Fin (k - K) ↦ h * a + d * (K + 1 + i.1))) = 1 :=
  ⟨300, 4, 7, 6, 13, 5, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide,
    setGcd_initialGaps_eq_one_of_coprime (by decide) (by decide) (by decide)⟩

/-- Section 3 Example (`p > K`, lines 395–396):
for `a = 86, h = 5, d = 9, K = 2, k = 6, p = 43` (`A = (86, 457, 466, 475, 484)`),
`F(⟨A⟩ / 43) = 87` and `g(⟨A⟩ / 43) = 44`. -/
theorem numericalQuotient_initialGaps_example_gt :
    let g : Fin (6 - 2) → ℕ := fun i ↦ 5 * 86 + 9 * (2 + 1 + i.1)
    (numericalQuotient (AddSubmonoid.closure (insert 86 (Set.range g))) 43).numericalFrobenius =
        87 ∧
      (numericalQuotient (AddSubmonoid.closure (insert 86 (Set.range g))) 43).numericalGenus =
        44 := by
  intro g
  have hgcd : Nat.setGcd (insert 86 (Set.range g)) = 1 :=
    setGcd_initialGaps_eq_one_of_coprime (by decide) (by decide) (by decide)
  refine ⟨?_, ?_⟩
  · rw [numericalFrobenius_numericalQuotient_initialGaps_gt (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) hgcd]
    norm_num
  · rw [numericalGenus_numericalQuotient_initialGaps_gt (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) hgcd]
    decide

/-- Section 3 Example (`p ≤ K`, lines 396–397):
for `a = 300, h = 4, d = 7, K = 6, k = 13, p = 5`
(`A = (300, 1249, 1256, 1263, 1270, 1277, 1284, 1291)`),
`F(⟨A⟩ / 5) = 6127` and `g(⟨A⟩ / 5) = 3108`. -/
theorem numericalQuotient_initialGaps_example_le :
    let g : Fin (13 - 6) → ℕ := fun i ↦ 4 * 300 + 7 * (6 + 1 + i.1)
    (numericalQuotient (AddSubmonoid.closure (insert 300 (Set.range g))) 5).numericalFrobenius =
        6127 ∧
      (numericalQuotient (AddSubmonoid.closure (insert 300 (Set.range g))) 5).numericalGenus =
        3108 := by
  intro g
  have hgcd : Nat.setGcd (insert 300 (Set.range g)) = 1 :=
    setGcd_initialGaps_eq_one_of_coprime (by decide) (by decide) (by decide)
  refine ⟨?_, ?_⟩
  · rw [numericalFrobenius_numericalQuotient_initialGaps_le (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hgcd]
    norm_num
  · rw [numericalGenus_numericalQuotient_initialGaps_le (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hgcd]
    decide

/-- Liu–Xin `p = 1` specialization (`line 400`) of the Frobenius formula for
`A = (a, h a + (K + 1) d, …, h a + k d)` when `K < a`. -/
theorem numericalFrobenius_initialGaps {a h d K k : ℕ}
    (ha : 2 ≤ a) (hh : 0 < h) (hd : 0 < d) (hK : 0 < K) (hk : 0 < k)
    (hKk : K ≤ (k - 1) / 2) (hKa : K < a)
    (hgcd :
      Nat.setGcd (insert a (Set.range fun i : Fin (k - K) ↦ h * a + d * (K + 1 + i.1))) = 1) :
    (AddSubmonoid.closure (insert a (Set.range fun i : Fin (k - K) ↦
        h * a + d * (K + 1 + i.1)))).numericalFrobenius =
      (((a + K + k - 1) / k : ℕ) : ℤ) * ((h * a : ℕ) : ℤ) +
        ((a * (d - 1) : ℕ) : ℤ) + (K : ℤ) * (d : ℤ) := by
  have hF := numericalFrobenius_numericalQuotient_initialGaps_le ha hh hd hk hKk one_pos
    (one_dvd a) hK hKa hgcd
  simpa [numericalQuotient_one] using hF

/-- Liu–Xin `p = 1` specialization (`line 400`) of the genus formula for
`A = (a, h a + (K + 1) d, …, h a + k d)` when `K < a`. -/
theorem numericalGenus_initialGaps {a h d K k : ℕ}
    (ha : 2 ≤ a) (hh : 0 < h) (hd : 0 < d) (hK : 0 < K) (hk : 0 < k)
    (hKk : K ≤ (k - 1) / 2) (hKa : K < a)
    (hgcd :
      Nat.setGcd (insert a (Set.range fun i : Fin (k - K) ↦ h * a + d * (K + 1 + i.1))) = 1) :
    (AddSubmonoid.closure (insert a (Set.range fun i : Fin (k - K) ↦
        h * a + d * (K + 1 + i.1)))).numericalGenus =
      h * (∑ r ∈ Finset.Ico 1 (K + 1), (a + r + k - 1) / k +
          ∑ r ∈ Finset.Ico (K + 1) a, (r + k - 1) / k) +
        (a - 1) * (d - 1) / 2 + K * d := by
  have hg := numericalGenus_numericalQuotient_initialGaps_le ha hh hd hk hKk one_pos
    (one_dvd a) hK hKa hgcd
  simpa [numericalQuotient_one] using hg

/-- Komatsu `p = h = 1` specialization (`line 400`) of the Frobenius formula for
`A = (a, a + (K + 1) d, …, a + k d)` when `K < a`. -/
theorem numericalFrobenius_initialGaps_one {a d K k : ℕ}
    (ha : 2 ≤ a) (hd : 0 < d) (hK : 0 < K) (hk : 0 < k)
    (hKk : K ≤ (k - 1) / 2) (hKa : K < a)
    (hgcd :
      Nat.setGcd (insert a (Set.range fun i : Fin (k - K) ↦ a + d * (K + 1 + i.1))) = 1) :
    (AddSubmonoid.closure (insert a (Set.range fun i : Fin (k - K) ↦
        a + d * (K + 1 + i.1)))).numericalFrobenius =
      (((a + K + k - 1) / k : ℕ) : ℤ) * (a : ℤ) +
        ((a * (d - 1) : ℕ) : ℤ) + (K : ℤ) * (d : ℤ) := by
  have hgcd' : Nat.setGcd (insert a (Set.range fun i : Fin (k - K) ↦
      1 * a + d * (K + 1 + i.1))) = 1 := by
    simpa [one_mul] using hgcd
  have hF := numericalFrobenius_initialGaps ha one_pos hd hK hk hKk hKa hgcd'
  simpa [one_mul] using hF

/-- Komatsu `p = h = 1` specialization (`line 400`) of the genus formula for
`A = (a, a + (K + 1) d, …, a + k d)` when `K < a`. -/
theorem numericalGenus_initialGaps_one {a d K k : ℕ}
    (ha : 2 ≤ a) (hd : 0 < d) (hK : 0 < K) (hk : 0 < k)
    (hKk : K ≤ (k - 1) / 2) (hKa : K < a)
    (hgcd :
      Nat.setGcd (insert a (Set.range fun i : Fin (k - K) ↦ a + d * (K + 1 + i.1))) = 1) :
    (AddSubmonoid.closure (insert a (Set.range fun i : Fin (k - K) ↦
        a + d * (K + 1 + i.1)))).numericalGenus =
      ∑ r ∈ Finset.Ico 1 (K + 1), (a + r + k - 1) / k +
        ∑ r ∈ Finset.Ico (K + 1) a, (r + k - 1) / k +
        (a - 1) * (d - 1) / 2 + K * d := by
  have hgcd' : Nat.setGcd (insert a (Set.range fun i : Fin (k - K) ↦
      1 * a + d * (K + 1 + i.1))) = 1 := by
    simpa [one_mul] using hgcd
  have hg := numericalGenus_initialGaps ha one_pos hd hK hk hKk hKa hgcd'
  simpa [one_mul] using hg

/-- Sharpness witness (`K = a - 1`, `p = h = 1`): for `a = 3, d = 1, K = 2, k = 5`,
`A = (3, 6, 7, 8)` satisfies `K < a` and has `F(A) = 5` and `g(A) = 4`. -/
theorem sharpness_initialGaps_le_K_eq_sub_one :
    let g : Fin (5 - 2) → ℕ := fun i ↦ 3 + 1 * (2 + 1 + i.1)
    (AddSubmonoid.closure (insert 3 (Set.range g))).numericalFrobenius = 5 ∧
      (AddSubmonoid.closure (insert 3 (Set.range g))).numericalGenus = 4 := by
  intro g
  have hgcd : Nat.setGcd (insert 3 (Set.range g)) = 1 := by
    have h := setGcd_initialGaps_eq_one_of_coprime (a := 3) (h := 1) (d := 1) (K := 2) (k := 5)
      (by decide) (by decide) (by decide)
    simpa [g, one_mul] using h
  refine ⟨?_, ?_⟩
  · rw [numericalFrobenius_initialGaps_one (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) hgcd]
    norm_num
  · rw [numericalGenus_initialGaps_one (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) hgcd]
    decide

end ExamplesAndSpecializations

end Papers.arxiv_2312_06096
