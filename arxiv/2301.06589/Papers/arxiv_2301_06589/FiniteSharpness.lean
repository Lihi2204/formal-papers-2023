module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Kadets, O. Zavarzina, "Plastic pairs of
   metric spaces", arXiv:2301.06589, https://arxiv.org/abs/2301.06589v1, DOI:
   https://doi.org/10.1016/j.jmaa.2023.127435. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Topology.MetricSpace.Plasticity
import Mathlib.Data.Nat.ModEq
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith
import TauCeti.GroupTheory.Perm.Basic

/-!
# Sharp Quantitative Plasticity Estimates on Finite Metric Spaces

This module formalizes Section 2.2 of V. Kadets and O. Zavarzina, *Plastic pairs of metric spaces*
(`arXiv:2301.06589v1`), establishing the optimal lower bound on `Metric.plasticityModulus X X ε`
for finite metric spaces of cardinality at most `N` via the maximal two-orbit period `M(N)`, along
with matching `N`-point sharpness constructions for all `N ≥ 3`. All results are proved under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2301_06589.maxOrbitPeriod`: the piecewise orbit-period bound `M(N)` and its
  `@[simp]` evaluations across all residue classes and small values.
- `Papers.arxiv_2301_06589.maxPairLcm`, `Papers.arxiv_2301_06589.maxOrbitPeriod_eq_max_lcm`,
  `Papers.arxiv_2301_06589.maxOrbitPeriod_eq_max_sSup_lcm`: least common multiple identities for
  `M(N)`.
- `Papers.arxiv_2301_06589.isAdmissiblePlasticityDefect_div_maxOrbitPeriod_sub_one`,
  `Papers.arxiv_2301_06589.ofReal_div_maxOrbitPeriod_sub_one_le_plasticityModulus`: orbit-period
  lower bound `ε / (M(N) - 1) ≤ δ_{X, X}(ε)` when `|X| ≤ N` and `2 ≤ N`.
- `Papers.arxiv_2301_06589.exists_sharpFiniteMetricSpace`,
  `Papers.arxiv_2301_06589.exists_card_eq_plasticityModulus_lt`,
  `Papers.arxiv_2301_06589.iInf_plasticityModulus_fin_eq`: explicit `N`-point sharpness for
  `3 ≤ N`.
- `Papers.arxiv_2301_06589.isAdmissiblePlasticityDefect_two_mul_of_card_le_two`,
  `Papers.arxiv_2301_06589.iInf_plasticityModulus_fin_two_eq_top`: `N ≤ 2` boundary regime.

## Source correspondence

- `main.tex`, Subsection 2.2 (lines 236–367):
  - Display definition of `M(N)` (lines 243–250): `maxOrbitPeriod`
  - Lemma 2.5 (lines 252–274): `maxPairLcm`, `maxOrbitPeriod_eq_max_lcm`,
    `maxOrbitPeriod_eq_max_sSup_lcm`
  - Theorem 2.6 (lines 276–299):
    `isAdmissiblePlasticityDefect_div_maxOrbitPeriod_sub_one`,
    `ofReal_div_maxOrbitPeriod_sub_one_le_plasticityModulus`
  - Theorem 2.7 (lines 300–366): `exists_sharpFiniteMetricSpace`,
    `exists_card_eq_plasticityModulus_lt`, `iInf_plasticityModulus_fin_eq`

## Formalization Notes

- Theorem 2.6 (`main.tex`, `arXiv:2301.06589v1`, line 276) requires `2 ≤ N` for positivity
  of the denominator `M(N) - 1`; for `N ≤ 1` (`|X| ≤ 1`), every self-bijection is an isometry and
  `Metric.plasticityModulus X X ε = ⊤` (`plasticityModulus_self_eq_top_of_card_le_one`), giving
  uniform EC-plasticity for all `N : ℕ` (`isUniformlyECPlasticSpace_of_card_le`).
- Theorem 2.7 (`main.tex`, `arXiv:2301.06589v1`, line 300) requires `3 ≤ N`: when
  `|X| ≤ 2`, every self-bijection is an isometry and `Metric.plasticityModulus X X ε = ⊤`, whereas
  `ε / (M(2) - 1) = ε < 2 * ε` (`isAdmissiblePlasticityDefect_two_mul_of_card_le_two`,
  `iInf_plasticityModulus_fin_two_eq_top`), and for `N ≤ 1`, `M(N) - 1 ≤ 0`
  (`iInf_plasticityModulus_fin_le_one_eq_top`). Moreover, in Case 1 of Theorem 2.7 (line 345), the
  two cycles already have total size `i + j = N`, so no extra fixed points at distance `2a` are
  needed.
-/

public section

namespace Papers.arxiv_2301_06589

open Function Set
open scoped ENNReal

/-! ### Maximal two-orbit period `M(N)` -/

/-- The maximal joint period `M(N)` of two elements under a permutation of at most `N` points. -/
def maxOrbitPeriod (N : ℕ) : ℕ :=
  if 5 ≤ N ∧ N % 2 = 1 then (N / 2) * (N / 2 + 1)
  else if 8 ≤ N ∧ N % 4 = 0 then (N / 2 - 1) * (N / 2 + 1)
  else if 10 ≤ N ∧ N % 4 = 2 then (N / 2 - 2) * (N / 2 + 2)
  else N

/-- Unfolding equation for `maxOrbitPeriod`. -/
theorem maxOrbitPeriod_def (N : ℕ) :
    maxOrbitPeriod N =
      if 5 ≤ N ∧ N % 2 = 1 then (N / 2) * (N / 2 + 1)
      else if 8 ≤ N ∧ N % 4 = 0 then (N / 2 - 1) * (N / 2 + 1)
      else if 10 ≤ N ∧ N % 4 = 2 then (N / 2 - 2) * (N / 2 + 2)
      else N := by rfl

/-- Evaluation of `maxOrbitPeriod` on odd integers `2 * k + 1` with `2 ≤ k`. -/
@[simp] theorem maxOrbitPeriod_two_mul_add_one {k : ℕ} (hk : 2 ≤ k) :
    maxOrbitPeriod (2 * k + 1) = k * (k + 1) := by
  have hdiv : (2 * k + 1) / 2 = k := by omega
  unfold maxOrbitPeriod; split_ifs <;> first | omega | rw [hdiv]

/-- Evaluation of `maxOrbitPeriod` on `2 * n + 5`. -/
@[simp] theorem maxOrbitPeriod_two_mul_add_five (n : ℕ) :
    maxOrbitPeriod (2 * n + 5) = (n + 2) * (n + 3) := by
  rw [show 2 * n + 5 = 2 * (n + 2) + 1 by omega, maxOrbitPeriod_two_mul_add_one (by omega)]

/-- Evaluation of `maxOrbitPeriod` on multiples of `4`, `4 * k` with `2 ≤ k`. -/
@[simp] theorem maxOrbitPeriod_four_mul {k : ℕ} (hk : 2 ≤ k) :
    maxOrbitPeriod (4 * k) = (2 * k - 1) * (2 * k + 1) := by
  have hdiv : (4 * k) / 2 = 2 * k := by omega
  unfold maxOrbitPeriod; split_ifs <;> first | omega | rw [hdiv]

/-- Evaluation of `maxOrbitPeriod` on integers `4 * k + 2` with `2 ≤ k`. -/
@[simp] theorem maxOrbitPeriod_four_mul_add_two {k : ℕ} (hk : 2 ≤ k) :
    maxOrbitPeriod (4 * k + 2) = (2 * k - 1) * (2 * k + 3) := by
  have hdiv : (4 * k + 2) / 2 = 2 * k + 1 := by omega
  unfold maxOrbitPeriod
  split_ifs
  · omega
  · omega
  · rw [hdiv, show 2 * k + 1 - 2 = 2 * k - 1 by omega]
  · omega

/-- `maxOrbitPeriod 0 = 0`. -/
@[simp] theorem maxOrbitPeriod_zero : maxOrbitPeriod 0 = 0 := by decide

/-- `maxOrbitPeriod 1 = 1`. -/
@[simp] theorem maxOrbitPeriod_one : maxOrbitPeriod 1 = 1 := by decide

/-- `maxOrbitPeriod 2 = 2`. -/
@[simp] theorem maxOrbitPeriod_two : maxOrbitPeriod 2 = 2 := by decide

/-- `maxOrbitPeriod 3 = 3`. -/
@[simp] theorem maxOrbitPeriod_three : maxOrbitPeriod 3 = 3 := by decide

/-- `maxOrbitPeriod 4 = 4`. -/
@[simp] theorem maxOrbitPeriod_four : maxOrbitPeriod 4 = 4 := by decide

/-- `maxOrbitPeriod 5 = 6`. -/
@[simp] theorem maxOrbitPeriod_five : maxOrbitPeriod 5 = 6 := by decide

/-- `maxOrbitPeriod 6 = 6`. -/
@[simp] theorem maxOrbitPeriod_six : maxOrbitPeriod 6 = 6 := by decide

/-- In the small base cases `N ∈ {0, 1, 2, 3, 4, 6}`, `maxOrbitPeriod N = N`. -/
theorem maxOrbitPeriod_eq_self {N : ℕ}
    (h : N = 0 ∨ N = 1 ∨ N = 2 ∨ N = 3 ∨ N = 4 ∨ N = 6) :
    maxOrbitPeriod N = N := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- For every natural number `N`, `N ≤ maxOrbitPeriod N`. -/
theorem le_maxOrbitPeriod (N : ℕ) : N ≤ maxOrbitPeriod N := by
  rw [maxOrbitPeriod_def]
  split_ifs with h1 h2 h3
  · obtain ⟨r, hr⟩ : ∃ r, N / 2 = r + 2 := ⟨N / 2 - 2, by omega⟩
    rw [hr, show N = 2 * r + 5 by omega]; nlinarith
  · obtain ⟨r, hr⟩ : ∃ r, N / 2 = r + 4 := ⟨N / 2 - 4, by omega⟩
    rw [hr, show r + 4 - 1 = r + 3 by omega, show N = 2 * r + 8 by omega]; nlinarith
  · obtain ⟨r, hr⟩ : ∃ r, N / 2 = r + 5 := ⟨N / 2 - 5, by omega⟩
    rw [hr, show r + 5 - 2 = r + 3 by omega, show N = 2 * r + 10 by omega]; nlinarith
  · exact le_rfl

/-- When `2 ≤ N`, the real denominator `(maxOrbitPeriod N : ℝ) - 1` is strictly positive. -/
theorem maxOrbitPeriod_cast_sub_one_pos {N : ℕ} (hN : 2 ≤ N) :
    0 < (maxOrbitPeriod N : ℝ) - 1 := by
  have hcast : (2 : ℝ) ≤ (maxOrbitPeriod N : ℝ) := by
    exact_mod_cast hN.trans (le_maxOrbitPeriod N)
  linarith

/-! ### Least common multiple characterization of `M(N)` -/

/-- The maximum of `Nat.lcm l m` over all positive integer pairs `(l, m)` with `l + m ≤ N`. -/
def maxPairLcm (N : ℕ) : ℕ :=
  ((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p ↦ p.1 + p.2 ≤ N)).sup
    (fun p ↦ Nat.lcm p.1 p.2)

/-- Unfolding equation for `maxPairLcm`. -/
theorem maxPairLcm_def (N : ℕ) :
    maxPairLcm N =
      ((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p ↦ p.1 + p.2 ≤ N)).sup
        (fun p ↦ Nat.lcm p.1 p.2) := by rfl

/-- Any positive integers `l, m` with `l + m ≤ N` satisfy `Nat.lcm l m ≤ maxPairLcm N`. -/
theorem lcm_le_maxPairLcm {l m N : ℕ} (hl : 1 ≤ l) (hm : 1 ≤ m) (hlm : l + m ≤ N) :
    Nat.lcm l m ≤ maxPairLcm N := by
  rw [maxPairLcm_def]
  refine Finset.le_sup (f := fun p : ℕ × ℕ ↦ Nat.lcm p.1 p.2) (b := (l, m)) ?_
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  exact ⟨⟨⟨hl, by omega⟩, ⟨hm, by omega⟩⟩, hlm⟩

private lemma lcm_le_mul (l m : ℕ) : Nat.lcm l m ≤ l * m := by
  rcases eq_or_ne l 0 with rfl | hl
  · simp
  · rcases eq_or_ne m 0 with rfl | hm
    · simp
    · exact (one_mul (Nat.lcm l m)).symm.le.trans
        ((Nat.mul_le_mul_right _ (Nat.gcd_pos_of_pos_left m (Nat.pos_of_ne_zero hl))).trans_eq
          (Nat.gcd_mul_lcm l m))

private lemma mul_le_of_add_le_add {l m a b : ℕ} (hab : a ≤ b) (hsum : l + m ≤ a + b)
    (hmin : l ≤ a ∨ m ≤ a) : l * m ≤ a * b := by
  rcases hmin with hl | hm
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hl
    exact (Nat.mul_le_mul_left l (by omega : m ≤ b + d)).trans (by nlinarith)
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    exact (Nat.mul_le_mul_right m (by omega : l ≤ b + d)).trans (by nlinarith)

private lemma coprime_two_mul_sub_one_add_one {k : ℕ} (hk : 1 ≤ k) :
    Nat.Coprime (2 * k - 1) (2 * k + 1) := by
  rw [show 2 * k + 1 = (2 * k - 1) + 2 by omega, Nat.coprime_self_add_right,
    Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, show (2 * k - 1) % 2 = 1 by omega]
  rfl

private lemma coprime_two_mul_sub_one_add_three {k : ℕ} (hk : 1 ≤ k) :
    Nat.Coprime (2 * k - 1) (2 * k + 3) := by
  rw [show 2 * k + 3 = (2 * k - 1) + 4 by omega, Nat.coprime_self_add_right]
  have hcop2 : Nat.Coprime (2 * k - 1) 2 := by
    rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, show (2 * k - 1) % 2 = 1 by omega]; rfl
  simpa using hcop2.pow_right 2

private lemma lcm_le_of_add_le_four_mul {l m k : ℕ} (hk : 2 ≤ k) (h : l + m ≤ 4 * k) :
    Nat.lcm l m ≤ (2 * k - 1) * (2 * k + 1) := by
  by_cases heq : l = 2 * k ∧ m = 2 * k
  · rcases heq with ⟨rfl, rfl⟩
    obtain ⟨r, rfl⟩ : ∃ r, k = r + 2 := ⟨k - 2, by omega⟩
    rw [Nat.lcm_self, show 2 * (r + 2) - 1 = 2 * r + 3 by omega]; nlinarith
  · exact (lcm_le_mul l m).trans (mul_le_of_add_le_add (by omega) (by omega) (by omega))

private lemma lcm_le_of_add_le_four_mul_add_two {l m k : ℕ} (hk : 2 ≤ k)
    (h : l + m ≤ 4 * k + 2) :
    Nat.lcm l m ≤ (2 * k - 1) * (2 * k + 3) := by
  obtain ⟨r, rfl⟩ : ∃ r, k = r + 2 := ⟨k - 2, by omega⟩
  rw [show 2 * (r + 2) - 1 = 2 * r + 3 by omega]
  by_cases hlt : l + m ≤ 4 * (r + 2) + 1
  · exact (lcm_le_mul l m).trans
      ((mul_le_of_add_le_add (a := 2 * r + 4) (b := 2 * r + 5) (by omega) (by omega)
        (by omega)).trans (by nlinarith))
  · by_cases hmid : l = 2 * r + 5 ∧ m = 2 * r + 5
    · rcases hmid with ⟨rfl, rfl⟩; rw [Nat.lcm_self]; nlinarith
    · by_cases heven : (l = 2 * r + 4 ∧ m = 2 * r + 6) ∨ (l = 2 * r + 6 ∧ m = 2 * r + 4)
      · have hgcd2 : 2 ≤ Nat.gcd l m :=
          Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (by omega)) (Nat.dvd_gcd (by omega) (by omega))
        have hprod : 2 * Nat.lcm l m ≤ l * m :=
          (Nat.mul_le_mul_right _ hgcd2).trans_eq (Nat.gcd_mul_lcm l m)
        have hlm_prod : l * m = (2 * r + 4) * (2 * r + 6) := by
          rcases heven with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> ring
        nlinarith
      · exact (lcm_le_mul l m).trans (mul_le_of_add_le_add (by omega) (by omega) (by omega))

/-- `maxOrbitPeriod N` equals `max (maxPairLcm N) N` for every natural number `N`. -/
theorem maxOrbitPeriod_eq_max_lcm (N : ℕ) :
    maxOrbitPeriod N = max (maxPairLcm N) N := by
  by_cases hsmall : N < 10
  · revert N; decide
  · rcases (by omega : N % 2 = 1 ∨ N % 4 = 0 ∨ N % 4 = 2) with hodd | h4 | h42
    · obtain ⟨k, rfl⟩ : ∃ k, N = 2 * k + 1 := ⟨N / 2, by omega⟩
      have hk : 2 ≤ k := by omega
      rw [maxOrbitPeriod_two_mul_add_one hk]
      refine le_antisymm ?_ (max_le ?_ (by nlinarith))
      · have hlcm : k * (k + 1) = Nat.lcm k (k + 1) :=
          (show Nat.Coprime k (k + 1) by simp).lcm_eq_mul.symm
        exact (hlcm ▸ lcm_le_maxPairLcm (by omega) (by omega) (by omega)).trans (le_max_left _ _)
      · rw [maxPairLcm_def]
        refine Finset.sup_le fun p hp ↦ (lcm_le_mul p.1 p.2).trans ?_
        have hsum : p.1 + p.2 ≤ k + (k + 1) := by simp only [Finset.mem_filter] at hp; omega
        exact mul_le_of_add_le_add (by omega) hsum (by omega)
    · obtain ⟨k, rfl⟩ : ∃ k, N = 4 * k := ⟨N / 4, by omega⟩
      have hk : 2 ≤ k := by omega
      have hNle : 4 * k ≤ (2 * k - 1) * (2 * k + 1) := by
        simpa [maxOrbitPeriod_four_mul hk] using le_maxOrbitPeriod (4 * k)
      rw [maxOrbitPeriod_four_mul hk]
      refine le_antisymm ?_ (max_le ?_ hNle)
      · have hlcm : (2 * k - 1) * (2 * k + 1) = Nat.lcm (2 * k - 1) (2 * k + 1) :=
          (coprime_two_mul_sub_one_add_one (by omega)).lcm_eq_mul.symm
        exact (hlcm ▸ lcm_le_maxPairLcm (by omega) (by omega) (by omega)).trans (le_max_left _ _)
      · rw [maxPairLcm_def]
        refine Finset.sup_le fun p hp ↦ ?_
        simp only [Finset.mem_filter] at hp; exact lcm_le_of_add_le_four_mul hk hp.2
    · obtain ⟨k, rfl⟩ : ∃ k, N = 4 * k + 2 := ⟨N / 4, by omega⟩
      have hk : 2 ≤ k := by omega
      have hNle : 4 * k + 2 ≤ (2 * k - 1) * (2 * k + 3) := by
        simpa [maxOrbitPeriod_four_mul_add_two hk] using le_maxOrbitPeriod (4 * k + 2)
      rw [maxOrbitPeriod_four_mul_add_two hk]
      refine le_antisymm ?_ (max_le ?_ hNle)
      · have hlcm : (2 * k - 1) * (2 * k + 3) = Nat.lcm (2 * k - 1) (2 * k + 3) :=
          (coprime_two_mul_sub_one_add_three (by omega)).lcm_eq_mul.symm
        exact (hlcm ▸ lcm_le_maxPairLcm (by omega) (by omega) (by omega)).trans (le_max_left _ _)
      · rw [maxPairLcm_def]
        refine Finset.sup_le fun p hp ↦ ?_
        simp only [Finset.mem_filter] at hp; exact lcm_le_of_add_le_four_mul_add_two hk hp.2

/-- Set-supremum formulation of `maxOrbitPeriod_eq_max_lcm` over all positive pairs `(l, m)` with
`l + m ≤ N`. -/
theorem maxOrbitPeriod_eq_max_sSup_lcm (N : ℕ) :
    maxOrbitPeriod N =
      max (sSup {c : ℕ | ∃ l m : ℕ, 1 ≤ l ∧ 1 ≤ m ∧ l + m ≤ N ∧ c = Nat.lcm l m}) N := by
  rw [maxOrbitPeriod_eq_max_lcm]; congr 1
  by_cases hN : N ≤ 1
  · have hS : {c : ℕ | ∃ l m : ℕ, 1 ≤ l ∧ 1 ≤ m ∧ l + m ≤ N ∧ c = Nat.lcm l m} = ∅ := by
      ext c; exact ⟨fun ⟨_, _, hl, hm, hlm, _⟩ ↦ by omega, False.elim⟩
    have hM : maxPairLcm N = 0 := by rcases (by omega : N = 0 ∨ N = 1) with rfl | rfl <;> decide
    rw [hS, hM]; simp
  · let S : Set ℕ := {c : ℕ | ∃ l m : ℕ, 1 ≤ l ∧ 1 ≤ m ∧ l + m ≤ N ∧ c = Nat.lcm l m}
    have hbdd : BddAbove S := ⟨maxPairLcm N, fun _ ⟨l, m, hl, hm, hlm, hc⟩ ↦
      hc ▸ lcm_le_maxPairLcm hl hm hlm⟩
    have h1 : (1, 1) ∈ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p ↦ p.1 + p.2 ≤ N) := by
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]; omega
    refine le_antisymm ?_ (csSup_le ⟨1, 1, 1, le_rfl, le_rfl, by omega, rfl⟩
      fun _ ⟨l, m, hl, hm, hlm, hc⟩ ↦ hc ▸ lcm_le_maxPairLcm hl hm hlm)
    obtain ⟨p, hp, hsup⟩ :=
      Finset.exists_mem_eq_sup _ ⟨(1, 1), h1⟩ (fun p : ℕ × ℕ ↦ Nat.lcm p.1 p.2)
    rw [maxPairLcm_def, hsup]
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
    exact le_csSup hbdd ⟨p.1, p.2, hp.1.1.1, hp.1.2.1, hp.2, rfl⟩

/-! ### Orbit-period lower bound on the modulus of plasticity -/

private lemma dist_iterate_ge_of_forall_sub_le {X : Type*} [PseudoMetricSpace X]
    {f : X → X} {δ : ℝ} (hcontr : ∀ a b : X, dist a b - δ ≤ dist (f a) (f b)) (x y : X) :
    ∀ m : ℕ, dist (f x) (f y) - (m : ℝ) * δ ≤ dist (f^[m + 1] x) (f^[m + 1] y)
  | 0 => by simp
  | m + 1 => by
    have ih := dist_iterate_ge_of_forall_sub_le hcontr x y m
    have hstep := hcontr (f^[m + 1] x) (f^[m + 1] y)
    rw [Function.iterate_succ_apply' f (m + 1) x, Function.iterate_succ_apply' f (m + 1) y]
    push_cast; linarith

/-- On any finite metric space `X` of cardinality at most `N` (`2 ≤ N`), `ε / (M(N) - 1)` is an
admissible `ε`-plasticity defect for `(X, X)` for every `ε > 0`. -/
theorem isAdmissiblePlasticityDefect_div_maxOrbitPeriod_sub_one {X : Type*} [MetricSpace X]
    [Fintype X] {N : ℕ} (hcard : Fintype.card X ≤ N) (hN : 2 ≤ N) {ε : ℝ} (hε : 0 < ε) :
    Metric.IsAdmissiblePlasticityDefect X X ε (ε / ((maxOrbitPeriod N : ℝ) - 1)) := by
  have hMpos : 0 < (maxOrbitPeriod N : ℝ) - 1 := maxOrbitPeriod_cast_sub_one_pos hN
  rw [Metric.isAdmissiblePlasticityDefect_iff]
  refine ⟨div_nonneg hε.le hMpos.le, fun f hf ⟨x, y, hxy⟩ ↦ ?_⟩
  by_contra! hcontr
  let σ : Equiv.Perm X := Equiv.ofBijective f hf
  have hσ : (σ : X → X) = f := rfl
  let i : ℕ := Function.minimalPeriod σ x
  let j : ℕ := Function.minimalPeriod σ y
  let D : ℕ := Nat.lcm i j
  have hi_eq : i = {z : X | σ.SameCycle x z}.ncard :=
    (Equiv.Perm.ncard_setOf_sameCycle (σ := σ) x).symm
  have hj_eq : j = {z : X | σ.SameCycle y z}.ncard :=
    (Equiv.Perm.ncard_setOf_sameCycle (σ := σ) y).symm
  have hi_pos : 1 ≤ i := by
    rw [hi_eq]; exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨x, Eq.sameCycle rfl σ⟩
  have hj_pos : 1 ≤ j := by
    rw [hj_eq]; exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨y, Eq.sameCycle rfl σ⟩
  have hDx : f^[D] x = x := by
    simpa [hσ] using
      ((Function.isPeriodicPt_minimalPeriod (σ : X → X) x).trans_dvd
        (Nat.dvd_lcm_left i j)).isFixedPt.eq
  have hDy : f^[D] y = y := by
    simpa [hσ] using
      ((Function.isPeriodicPt_minimalPeriod (σ : X → X) y).trans_dvd
        (Nat.dvd_lcm_right i j)).isFixedPt.eq
  have hD_ge : 2 ≤ D := by
    have hD_pos : 1 ≤ D := Nat.lcm_pos hi_pos hj_pos
    by_contra! hlt
    have hD1 : D = 1 := by omega
    have hfx : f x = x := by simpa [hD1] using hDx
    have hfy : f y = y := by simpa [hD1] using hDy
    linarith [show dist (f x) (f y) = dist x y by rw [hfx, hfy]]
  have hD_le : D ≤ maxOrbitPeriod N := by
    rw [maxOrbitPeriod_eq_max_lcm]
    by_cases hsc : σ.SameCycle x y
    · have hij : i = j := Equiv.Perm.SameCycle.minimalPeriod_eq hsc
      have hi_le : i ≤ N := hi_eq ▸ (Set.ncard_le_ncard (Set.subset_univ _)).trans
        (by simpa [Nat.card_eq_fintype_card] using hcard)
      exact ((show D = i by simp [D, hij]) ▸ hi_le).trans (le_max_right _ _)
    · have hdisj : Disjoint {z : X | σ.SameCycle x z} {z : X | σ.SameCycle y z} :=
        Set.disjoint_left.mpr fun z hxz hyz ↦ hsc (hxz.trans hyz.symm)
      have hij_le : i + j ≤ N := by
        rw [hi_eq, hj_eq, ← Set.ncard_union_eq hdisj]
        exact (Set.ncard_le_ncard (Set.subset_univ _)).trans
          (by simpa [Nat.card_eq_fintype_card] using hcard)
      exact (lcm_le_maxPairLcm hi_pos hj_pos hij_le).trans (le_max_left _ _)
  have hD1_pos : 0 < (D : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD_ge
    linarith
  have hdiv_le : ε / ((maxOrbitPeriod N : ℝ) - 1) ≤ ε / ((D : ℝ) - 1) := by
    refine div_le_div_of_nonneg_left hε.le hD1_pos ?_
    have : (D : ℝ) ≤ (maxOrbitPeriod N : ℝ) := by exact_mod_cast hD_le
    linarith
  have hstep : ∀ a b : X, dist a b - ε / ((D : ℝ) - 1) ≤ dist (f a) (f b) :=
    fun a b ↦ (sub_le_sub_left hdiv_le _).trans (hcontr a b)
  have hiter := dist_iterate_ge_of_forall_sub_le hstep x y (D - 1)
  rw [show D - 1 + 1 = D by omega, hDx, hDy, Nat.cast_sub (by omega : 1 ≤ D), Nat.cast_one,
    mul_div_cancel₀ _ hD1_pos.ne'] at hiter
  linarith

/-- For every finite metric space `X` with `|X| ≤ N` (`2 ≤ N`) and every `ε > 0`,
`ENNReal.ofReal (ε / (maxOrbitPeriod N - 1)) ≤ Metric.plasticityModulus X X ε`. -/
theorem ofReal_div_maxOrbitPeriod_sub_one_le_plasticityModulus {X : Type*} [MetricSpace X]
    [Fintype X] {N : ℕ} (hcard : Fintype.card X ≤ N) (hN : 2 ≤ N) {ε : ℝ} (hε : 0 < ε) :
    ENNReal.ofReal (ε / ((maxOrbitPeriod N : ℝ) - 1)) ≤ Metric.plasticityModulus X X ε :=
  (isAdmissiblePlasticityDefect_div_maxOrbitPeriod_sub_one hcard hN
    hε).ofReal_le_plasticityModulus

/-- When `|X| ≤ N ≤ 1`, `Metric.plasticityModulus X X ε = ⊤` for every `ε ≥ 0`. -/
theorem plasticityModulus_self_eq_top_of_card_le_one {X : Type*} [MetricSpace X] [Fintype X]
    {N : ℕ} (hcard : Fintype.card X ≤ N) (hN : N ≤ 1) {ε : ℝ} (hε : 0 ≤ ε) :
    Metric.plasticityModulus X X ε = ⊤ :=
  Metric.plasticityModulus_self_eq_top_of_card_le_two (hcard.trans (by omega)) hε

/-- Every finite metric space `X` with `Fintype.card X ≤ N` is uniformly EC-plastic (combining
Theorem 2.6 for `2 ≤ N` with the `N ≤ 1` boundary case). -/
theorem isUniformlyECPlasticSpace_of_card_le {X : Type*} [MetricSpace X] [Fintype X] {N : ℕ}
    (hcard : Fintype.card X ≤ N) : Metric.IsUniformlyECPlasticSpace X := by
  rw [Metric.isUniformlyECPlasticSpace_iff]
  intro ε hε
  by_cases hN : 2 ≤ N
  · have hpos : 0 < ε / ((maxOrbitPeriod N : ℝ) - 1) :=
      div_pos hε (maxOrbitPeriod_cast_sub_one_pos hN)
    exact (ENNReal.ofReal_pos.mpr hpos).trans_le
      (ofReal_div_maxOrbitPeriod_sub_one_le_plasticityModulus hcard hN hε)
  · simp [plasticityModulus_self_eq_top_of_card_le_one hcard (by omega) hε.le]

/-! ### Explicit sharp finite metric space constructions -/

@[instance_reducible]
private noncomputable def metricSpaceOfIcc {α : Type*} (d : α → α → ℝ) {a ε : ℝ}
    (hε : 0 < ε) (ha : ε ≤ a) (hself : ∀ x, d x x = 0) (hcomm : ∀ x y, d x y = d y x)
    (hIcc : ∀ x y, x ≠ y → d x y ∈ Set.Icc a (a + ε)) : MetricSpace α where
  dist := d
  dist_self := hself
  dist_comm := hcomm
  dist_triangle x y z := by
    have hnonneg : ∀ u v, 0 ≤ d u v := fun u v ↦ by
      by_cases h : u = v
      · simp [h, hself]
      · exact (by linarith : 0 ≤ a).trans (hIcc u v h).1
    by_cases hxz : x = z
    · subst hxz; linarith [hself x, hnonneg x y, hnonneg y x]
    · by_cases hxy : x = y
      · subst hxy; simp [hself]
      · by_cases hyz : y = z
        · subst hyz; simp [hself]
        · linarith [(hIcc x z hxz).2, (hIcc x y hxy).1, (hIcc y z hyz).1]
  eq_of_dist_eq_zero {x y} h := by by_contra hne; linarith [(hIcc x y hne).1]

private noncomputable def sharpRamp (M : ℕ) (a ε : ℝ) (r : ℕ) : ℝ :=
  if r = 0 then a else a + ε - ((r : ℝ) - 1) * (ε / ((M : ℝ) - 1))

private lemma sharpRamp_zero (M : ℕ) (a ε : ℝ) : sharpRamp M a ε 0 = a := by simp [sharpRamp]

private lemma sharpRamp_one (M : ℕ) (a ε : ℝ) : sharpRamp M a ε 1 = a + ε := by simp [sharpRamp]

private lemma sharpRamp_mem_Icc {M r : ℕ} (hM : 2 ≤ M) (hr : r < M) {a ε : ℝ} (hε : 0 < ε) :
    sharpRamp M a ε r ∈ Set.Icc a (a + ε) := by
  unfold sharpRamp; split_ifs with hr0
  · exact ⟨le_rfl, by linarith⟩
  · have hM1 : 0 < (M : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      linarith
    have hr1_nonneg : 0 ≤ (r : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hr0
      linarith
    have hr1_le : (r : ℝ) - 1 ≤ (M : ℝ) - 1 := by
      have : (r : ℝ) ≤ (M : ℝ) := by exact_mod_cast hr.le
      linarith
    have h0 := mul_nonneg hr1_nonneg (div_nonneg hε.le hM1.le)
    have h1 := (mul_le_mul_of_nonneg_right hr1_le (div_nonneg hε.le hM1.le)).trans_eq
      (mul_div_cancel₀ _ hM1.ne')
    exact ⟨by linarith, by linarith⟩

private lemma sharpRamp_step_le {M r : ℕ} (hM : 2 ≤ M) (hr : r < M) {a ε : ℝ} (hε : 0 < ε) :
    sharpRamp M a ε r - ε / ((M : ℝ) - 1) ≤ sharpRamp M a ε ((r + 1) % M) := by
  have hM1 : 0 < (M : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    linarith
  have hdiv_nonneg : 0 ≤ ε / ((M : ℝ) - 1) := div_nonneg hε.le hM1.le
  rcases eq_or_ne r 0 with rfl | hr0
  · rw [Nat.mod_eq_of_lt (by omega : 0 + 1 < M), sharpRamp_zero, sharpRamp_one]; linarith
  · by_cases hlast : r + 1 = M
    · rw [hlast, Nat.mod_self, sharpRamp_zero]
      have hr_val : sharpRamp M a ε r = a + ε - ((r : ℝ) - 1) * (ε / ((M : ℝ) - 1)) := by
        simp [sharpRamp, hr0]
      have hr_eq : (r : ℝ) = (M : ℝ) - 1 := by
        have : (r : ℝ) + 1 = (M : ℝ) := by exact_mod_cast hlast
        linarith
      have hcalc : (((r : ℝ) - 1) + 1) * (ε / ((M : ℝ) - 1)) = ε := by
        rw [hr_eq, sub_add_cancel, mul_div_cancel₀ _ hM1.ne']
      linarith
    · rw [Nat.mod_eq_of_lt (by omega : r + 1 < M)]
      have h1 : sharpRamp M a ε r = a + ε - ((r : ℝ) - 1) * (ε / ((M : ℝ) - 1)) := by
        simp [sharpRamp, hr0]
      have h2 : sharpRamp M a ε (r + 1) =
          a + ε - (((r + 1 : ℕ) : ℝ) - 1) * (ε / ((M : ℝ) - 1)) := by simp [sharpRamp]
      rw [h1, h2]; push_cast; linarith

private lemma exists_sharpSingleCycle {N : ℕ} (hN : 3 ≤ N) {ε a : ℝ} (hε : 0 < ε) (ha : ε ≤ a) :
    ∃ (m : MetricSpace (Fin N)) (f : Fin N → Fin N),
      Bijective f ∧
      (∀ u v : Fin N, u ≠ v → @dist (Fin N) m.toDist u v ∈ Set.Icc a (a + ε)) ∧
      (∃ x₁ y₁ : Fin N,
        @dist (Fin N) m.toDist (f x₁) (f y₁) = @dist (Fin N) m.toDist x₁ y₁ + ε) ∧
      (∀ u v : Fin N,
        @dist (Fin N) m.toDist u v - ε / ((N : ℝ) - 1) ≤
          @dist (Fin N) m.toDist (f u) (f v)) := by
  classical
  have : NeZero N := ⟨by omega⟩
  let one : Fin N := ⟨1, by omega⟩
  let f : Fin N ≃ Fin N := Equiv.addRight one
  have hf_val : ∀ u : Fin N, (f u).1 = (u.1 + 1) % N := fun u ↦ Fin.val_add u one
  have hmod_succ : ∀ k < N, (k + 1) % N = if k + 1 < N then k + 1 else 0 := fun k hk ↦ by
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · rw [show k + 1 = N by omega, Nat.mod_self]
  have hf_ne : ∀ u : Fin N, f u ≠ u := fun u h ↦ by
    have hv := congrArg Fin.val h; rw [hf_val, hmod_succ _ u.2] at hv
    have := u.2; split_ifs at hv <;> omega
  have hf_asymm : ∀ {u v : Fin N}, v = f u → u = f v → False := fun {u v} h1 h2 ↦ by
    have hv := congrArg Fin.val h1; have hu := congrArg Fin.val h2
    rw [hf_val, hmod_succ _ u.2] at hv; rw [hf_val, hmod_succ _ v.2] at hu
    have := u.2; have := v.2; split_ifs at hv hu <;> omega
  let d : Fin N → Fin N → ℝ := fun u v ↦
    if u = v then 0 else if v = f u then sharpRamp N a ε u.1
    else if u = f v then sharpRamp N a ε v.1 else a
  have hd_adj : ∀ u, d u (f u) = sharpRamp N a ε u.1 := fun u ↦ by
    change (if u = f u then 0 else if f u = f u then _ else _) = _
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h.symm (hf_ne u),
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  have hd_adj' : ∀ v, d (f v) v = sharpRamp N a ε v.1 := fun v ↦ by
    change (if f v = v then 0 else if v = f (f v) then _ else if f v = f v then _ else _) = _
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (hf_ne v),
      ite_eq_right_iff.mpr fun h ↦ False.elim (hf_asymm h rfl),
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  have hd_other : ∀ u v, u ≠ v → v ≠ f u → u ≠ f v → d u v = a := fun u v h0 h1 h2 ↦ by
    dsimp [d]; split_ifs <;> first | contradiction | rfl
  have hself : ∀ u, d u u = 0 := fun u ↦ by simp [d]
  have hcomm : ∀ u v, d u v = d v u := fun u v ↦ by
    by_cases huv : u = v
    · subst huv; rfl
    · by_cases h1 : v = f u
      · subst h1; rw [hd_adj, hd_adj']
      · by_cases h2 : u = f v
        · subst h2; rw [hd_adj', hd_adj]
        · rw [hd_other u v huv h1 h2, hd_other v u (Ne.symm huv) h2 h1]
  have hIcc : ∀ u v, u ≠ v → d u v ∈ Set.Icc a (a + ε) := fun u v huv ↦ by
    dsimp [d]; split_ifs
    · contradiction
    · exact sharpRamp_mem_Icc (by omega) u.2 hε
    · exact sharpRamp_mem_Icc (by omega) v.2 hε
    · exact ⟨le_rfl, by linarith⟩
  let m : MetricSpace (Fin N) := metricSpaceOfIcc d hε ha hself hcomm hIcc
  have hdist : ∀ u v, @dist (Fin N) m.toDist u v = d u v := fun _ _ ↦ rfl
  refine ⟨m, f, f.bijective, hIcc, ?_, ?_⟩
  · let x₁ : Fin N := ⟨0, by omega⟩
    refine ⟨x₁, f x₁, ?_⟩
    rw [hdist, hdist, hd_adj, hd_adj, hf_val, show x₁.1 = 0 from rfl,
      Nat.mod_eq_of_lt (by omega : 0 + 1 < N), sharpRamp_zero, sharpRamp_one]
  · intro u v; rw [hdist, hdist]
    have hN1 : 0 < (N : ℝ) - 1 := by
      have : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    have hdiv_nonneg : 0 ≤ ε / ((N : ℝ) - 1) := div_nonneg hε.le hN1.le
    by_cases huv : u = v
    · subst huv; simp [hself, hdiv_nonneg]
    · by_cases h1 : v = f u
      · subst h1; rw [hd_adj, hd_adj, hf_val]; exact sharpRamp_step_le (by omega) u.2 hε
      · by_cases h2 : u = f v
        · subst h2; rw [hd_adj', hd_adj', hf_val]; exact sharpRamp_step_le (by omega) v.2 hε
        · rw [hd_other u v huv h1 h2,
            hd_other (f u) (f v) (f.injective.ne huv) (f.injective.ne h1) (f.injective.ne h2)]
          linarith

private lemma crtIdx_unique {i j r₁ r₂ : ℕ} (hcop : Nat.Coprime i j)
    (hr₁ : r₁ < i * j) (hr₂ : r₂ < i * j)
    (hi : r₁ ≡ r₂ [MOD i]) (hj : r₁ ≡ r₂ [MOD j]) : r₁ = r₂ :=
  ((Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hi, hj⟩).eq_of_lt_of_lt hr₁ hr₂

private lemma exists_sharpTwoCycles {i j N : ℕ} (hi : 2 ≤ i) (hj : 2 ≤ j) (hsum : i + j = N)
    (hcop : Nat.Coprime i j) {ε a : ℝ} (hε : 0 < ε) (ha : ε ≤ a) :
    ∃ (m : MetricSpace (Fin N)) (f : Fin N → Fin N),
      Bijective f ∧
      (∀ u v : Fin N, u ≠ v → @dist (Fin N) m.toDist u v ∈ Set.Icc a (a + ε)) ∧
      (∃ x₁ y₁ : Fin N,
        @dist (Fin N) m.toDist (f x₁) (f y₁) = @dist (Fin N) m.toDist x₁ y₁ + ε) ∧
      (∀ u v : Fin N,
        @dist (Fin N) m.toDist u v - ε / (((i * j : ℕ) : ℝ) - 1) ≤
          @dist (Fin N) m.toDist (f u) (f v)) := by
  classical
  have : NeZero i := ⟨by omega⟩
  have : NeZero j := ⟨by omega⟩
  let one_i : Fin i := ⟨1, by omega⟩
  let one_j : Fin j := ⟨1, by omega⟩
  let fi : Fin i ≃ Fin i := Equiv.addRight one_i
  let fj : Fin j ≃ Fin j := Equiv.addRight one_j
  let fS : Fin i ⊕ Fin j ≃ Fin i ⊕ Fin j := Equiv.sumCongr fi fj
  let idx : Fin i → Fin j → ℕ := fun u v ↦ (Nat.chineseRemainder hcop u.1 v.1).1
  have hidx_lt : ∀ u v, idx u v < i * j := fun u v ↦
    Nat.chineseRemainder_lt_mul hcop u.1 v.1 (by omega) (by omega)
  have hidx_zero : idx 0 0 = 0 :=
    crtIdx_unique hcop (hidx_lt 0 0) (by nlinarith)
      (Nat.chineseRemainder hcop (0 : Fin i).1 (0 : Fin j).1).2.1
      (Nat.chineseRemainder hcop (0 : Fin i).1 (0 : Fin j).1).2.2
  have hidx_step : ∀ u v, idx (fi u) (fj v) = (idx u v + 1) % (i * j) := fun u v ↦ by
    refine crtIdx_unique hcop (hidx_lt (fi u) (fj v)) (Nat.mod_lt _ (by nlinarith)) ?_ ?_
    · have h1 := (Nat.chineseRemainder hcop (fi u).1 (fj v).1).2.1
      have h2 := (Nat.chineseRemainder hcop u.1 v.1).2.1.add_right 1
      have hfi : (fi u).1 ≡ u.1 + 1 [MOD i] := Fin.val_add u one_i ▸ Nat.mod_modEq (u.1 + 1) i
      have hmod := (Nat.mod_modEq (idx u v + 1) (i * j)).of_dvd (dvd_mul_right i j)
      exact h1.trans (hfi.trans (h2.symm.trans hmod.symm))
    · have h1 := (Nat.chineseRemainder hcop (fi u).1 (fj v).1).2.2
      have h2 := (Nat.chineseRemainder hcop u.1 v.1).2.2.add_right 1
      have hfj : (fj v).1 ≡ v.1 + 1 [MOD j] := Fin.val_add v one_j ▸ Nat.mod_modEq (v.1 + 1) j
      have hmod := (Nat.mod_modEq (idx u v + 1) (i * j)).of_dvd (dvd_mul_left j i)
      exact h1.trans (hfj.trans (h2.symm.trans hmod.symm))
  let d : Fin i ⊕ Fin j → Fin i ⊕ Fin j → ℝ := fun p q ↦
    match p, q with
    | Sum.inl u₁, Sum.inl u₂ => if u₁ = u₂ then 0 else a
    | Sum.inr v₁, Sum.inr v₂ => if v₁ = v₂ then 0 else a
    | Sum.inl u, Sum.inr v => sharpRamp (i * j) a ε (idx u v)
    | Sum.inr v, Sum.inl u => sharpRamp (i * j) a ε (idx u v)
  have hM2 : 2 ≤ i * j := by nlinarith
  have hself : ∀ p, d p p = 0 := by rintro (u | v) <;> simp [d]
  have hcomm : ∀ p q, d p q = d q p := by rintro (u₁ | v₁) (u₂ | v₂) <;> simp [d, eq_comm]
  have hIcc : ∀ p q, p ≠ q → d p q ∈ Set.Icc a (a + ε) := by
    rintro (u₁ | v₁) (u₂ | v₂) hpq
    · simp [d, show u₁ ≠ u₂ from fun h ↦ hpq (congrArg Sum.inl h), show a ≤ a + ε by linarith]
    · exact sharpRamp_mem_Icc hM2 (hidx_lt u₁ v₂) hε
    · exact sharpRamp_mem_Icc hM2 (hidx_lt u₂ v₁) hε
    · simp [d, show v₁ ≠ v₂ from fun h ↦ hpq (congrArg Sum.inr h), show a ≤ a + ε by linarith]
  let mS : MetricSpace (Fin i ⊕ Fin j) := metricSpaceOfIcc d hε ha hself hcomm hIcc
  let e : Fin i ⊕ Fin j ≃ Fin N := finSumFinEquiv.trans (Fin.castOrderIso hsum).toEquiv
  let mN : MetricSpace (Fin N) := MetricSpace.induced e.symm e.symm.injective mS
  let fN : Fin N → Fin N := e ∘ fS ∘ e.symm
  have hdist : ∀ x y : Fin N, @dist (Fin N) mN.toDist x y = d (e.symm x) (e.symm y) :=
    fun _ _ ↦ rfl
  refine ⟨mN, fN, e.bijective.comp (fS.bijective.comp e.symm.bijective),
    fun x y hxy ↦ hIcc _ _ (e.symm.injective.ne hxy), ?_, ?_⟩
  · refine ⟨e (Sum.inl 0), e (Sum.inr 0), ?_⟩
    simp only [hdist, fN, Function.comp_apply, Equiv.symm_apply_apply, fS, Equiv.sumCongr_apply,
      Sum.map_inl, Sum.map_inr, d, hidx_step, hidx_zero]
    rw [Nat.mod_eq_of_lt (by nlinarith : 0 + 1 < i * j), sharpRamp_zero, sharpRamp_one]
  · intro x y
    simp only [hdist, fN, Function.comp_apply, Equiv.symm_apply_apply]
    have hM1 : 0 < ((i * j : ℕ) : ℝ) - 1 := by
      have : (2 : ℝ) ≤ ((i * j : ℕ) : ℝ) := by exact_mod_cast hM2
      linarith
    have hdiv_nonneg : 0 ≤ ε / (((i * j : ℕ) : ℝ) - 1) := div_nonneg hε.le hM1.le
    rcases e.symm x with u₁ | v₁ <;> rcases e.symm y with u₂ | v₂
    · simp only [fS, Equiv.sumCongr_apply, Sum.map_inl, d, fi.injective.eq_iff]; linarith
    · simp only [fS, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, d, hidx_step]
      exact sharpRamp_step_le hM2 (hidx_lt u₁ v₂) hε
    · simp only [fS, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, d, hidx_step]
      exact sharpRamp_step_le hM2 (hidx_lt u₂ v₁) hε
    · simp only [fS, Equiv.sumCongr_apply, Sum.map_inr, d, fj.injective.eq_iff]; linarith

/-- For every `N ≥ 3`, `ε > 0`, and `a ≥ ε`, there exist a metric space structure on `Fin N` with
all off-diagonal distances in `[a, a + ε]` and a self-bijection `f : Fin N → Fin N` that expands
some pairwise distance by exactly `ε` while contracting every pairwise distance by at most
`ε / (maxOrbitPeriod N - 1)`. -/
theorem exists_sharpFiniteMetricSpace {N : ℕ} (hN : 3 ≤ N) {ε a : ℝ} (hε : 0 < ε) (ha : ε ≤ a) :
    ∃ (m : MetricSpace (Fin N)) (f : Fin N → Fin N),
      Bijective f ∧
      (∀ u v : Fin N, u ≠ v → @dist (Fin N) m.toDist u v ∈ Set.Icc a (a + ε)) ∧
      (∃ x₁ y₁ : Fin N,
        @dist (Fin N) m.toDist (f x₁) (f y₁) = @dist (Fin N) m.toDist x₁ y₁ + ε) ∧
      (∀ u v : Fin N,
        @dist (Fin N) m.toDist u v - ε / ((maxOrbitPeriod N : ℝ) - 1) ≤
          @dist (Fin N) m.toDist (f u) (f v)) := by
  by_cases hbase : N = 3 ∨ N = 4 ∨ N = 6
  · rcases hbase with rfl | rfl | rfl <;> simpa using exists_sharpSingleCycle hN hε ha
  · rcases (by omega : N % 2 = 1 ∨ N % 4 = 0 ∨ N % 4 = 2) with hodd | h4 | h42
    · obtain ⟨k, rfl⟩ : ∃ k, N = 2 * k + 1 := ⟨N / 2, by omega⟩
      have hk : 2 ≤ k := by omega
      rw [maxOrbitPeriod_two_mul_add_one hk]
      exact exists_sharpTwoCycles hk (by omega) (by omega) (by simp) hε ha
    · obtain ⟨k, rfl⟩ : ∃ k, N = 4 * k := ⟨N / 4, by omega⟩
      have hk : 2 ≤ k := by omega
      rw [maxOrbitPeriod_four_mul hk]
      exact exists_sharpTwoCycles (by omega) (by omega) (by omega)
        (coprime_two_mul_sub_one_add_one (by omega)) hε ha
    · obtain ⟨k, rfl⟩ : ∃ k, N = 4 * k + 2 := ⟨N / 4, by omega⟩
      have hk : 2 ≤ k := by omega
      rw [maxOrbitPeriod_four_mul_add_two hk]
      exact exists_sharpTwoCycles (by omega) (by omega) (by omega)
        (coprime_two_mul_sub_one_add_three (by omega)) hε ha

/-- For every `N ≥ 3`, `ε > 0`, and `δ > ε / (maxOrbitPeriod N - 1)`, there exists a metric space
structure on `Fin N` whose self-plasticity modulus at `ε` is strictly less than
`ENNReal.ofReal δ`. -/
theorem exists_card_eq_plasticityModulus_lt {N : ℕ} (hN : 3 ≤ N) {ε δ : ℝ} (hε : 0 < ε)
    (hδ : ε / ((maxOrbitPeriod N : ℝ) - 1) < δ) :
    ∃ m : MetricSpace (Fin N),
      @Metric.plasticityModulus (Fin N) (Fin N) m.toPseudoMetricSpace m.toPseudoMetricSpace ε <
        ENNReal.ofReal δ := by
  let M : ℝ := (maxOrbitPeriod N : ℝ) - 1
  have hM : 0 < M := maxOrbitPeriod_cast_sub_one_pos (by omega)
  have hεM : ε < δ * M := (div_lt_iff₀ hM).mp hδ
  let ε' : ℝ := (ε + δ * M) / 2
  have hε_lt : ε < ε' := by dsimp [ε']; linarith
  obtain ⟨m, f, hf_bij, -, ⟨x₁, y₁, hexp⟩, hcontr⟩ :=
    exists_sharpFiniteMetricSpace hN (hε.trans hε_lt) le_rfl
  have hmod_le :
      @Metric.plasticityModulus (Fin N) (Fin N) m.toPseudoMetricSpace m.toPseudoMetricSpace ε ≤
        ENNReal.ofReal (ε' / M) :=
    @Metric.plasticityModulus_le_of_exists_bijective (Fin N) (Fin N)
      m.toPseudoMetricSpace m.toPseudoMetricSpace f ε (ε' / M) hf_bij ⟨x₁, y₁, by linarith⟩ hcontr
  have hδ_pos : 0 < δ := (div_pos hε hM).trans hδ
  have hlt : ε' / M < δ := by rw [div_lt_iff₀ hM]; dsimp [ε']; linarith
  exact ⟨m, hmod_le.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hδ_pos).mpr hlt)⟩

/-- Exact sharpness of the finite self-plasticity bound: for every `N ≥ 3` and `ε > 0`, the
infimum of `Metric.plasticityModulus (Fin N) (Fin N) ε` over all metric structures on `Fin N`
equals `ENNReal.ofReal (ε / (maxOrbitPeriod N - 1))`. -/
theorem iInf_plasticityModulus_fin_eq {N : ℕ} (hN : 3 ≤ N) {ε : ℝ} (hε : 0 < ε) :
    (⨅ m : MetricSpace (Fin N),
      @Metric.plasticityModulus (Fin N) (Fin N) m.toPseudoMetricSpace m.toPseudoMetricSpace ε) =
      ENNReal.ofReal (ε / ((maxOrbitPeriod N : ℝ) - 1)) := by
  let F : MetricSpace (Fin N) → ℝ≥0∞ := fun m ↦
    @Metric.plasticityModulus (Fin N) (Fin N) m.toPseudoMetricSpace m.toPseudoMetricSpace ε
  change (⨅ m, F m) = ENNReal.ofReal (ε / ((maxOrbitPeriod N : ℝ) - 1))
  refine le_antisymm ?_ (le_iInf fun m ↦
    @ofReal_div_maxOrbitPeriod_sub_one_le_plasticityModulus (Fin N) m _ N (by simp) (by omega)
      ε hε)
  set r₀ : ℝ := ε / ((maxOrbitPeriod N : ℝ) - 1)
  have hr₀_pos : 0 < r₀ := div_pos hε (maxOrbitPeriod_cast_sub_one_pos (by omega))
  by_contra! hgt
  by_cases htop : (⨅ m, F m) = ⊤
  · obtain ⟨m, hm⟩ : ∃ m, F m < ENNReal.ofReal (r₀ + 1) :=
      exists_card_eq_plasticityModulus_lt hN hε (lt_add_one r₀)
    exact not_top_lt ((eq_top_mono (iInf_le F m) htop) ▸ hm)
  · set y : ℝ := (⨅ m, F m).toReal
    have hL_eq : ENNReal.ofReal y = ⨅ m, F m := ENNReal.ofReal_toReal htop
    have hr_lt : r₀ < y :=
      (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr₀_pos.le).mp (hL_eq.symm ▸ hgt)
    obtain ⟨m, hm⟩ : ∃ m, F m < ENNReal.ofReal ((r₀ + y) / 2) :=
      exists_card_eq_plasticityModulus_lt hN hε (by linarith)
    have hmid : ENNReal.ofReal ((r₀ + y) / 2) < ⨅ m, F m :=
      hL_eq ▸ (ENNReal.ofReal_lt_ofReal_iff (hr₀_pos.trans hr_lt)).mpr (by linarith)
    exact ((iInf_le F m).trans_lt (hm.trans hmid)).false

/-! ### Degenerate `N ≤ 2` counterexample -/

/-- On any finite metric space `X` with `Fintype.card X ≤ 2` and `0 < ε`, every self-bijection is
an isometry, so `2 * ε` is an admissible `ε`-plasticity defect (`plasticityModulus X X ε = ⊤`)
even though `ε / (maxOrbitPeriod 2 - 1) = ε < 2 * ε`. -/
theorem isAdmissiblePlasticityDefect_two_mul_of_card_le_two {X : Type*} [MetricSpace X]
    [Fintype X] (hcard : Fintype.card X ≤ 2) {ε : ℝ} (hε : 0 < ε) :
    Metric.IsAdmissiblePlasticityDefect X X ε (2 * ε) ∧
      ε / ((maxOrbitPeriod 2 : ℝ) - 1) < 2 * ε ∧
      Metric.plasticityModulus X X ε = ⊤ := by
  have htop := Metric.plasticityModulus_self_eq_top_of_card_le_two (X := X) hcard hε.le
  have hlt : ENNReal.ofReal (2 * ε) < Metric.plasticityModulus X X ε :=
    htop ▸ ENNReal.ofReal_lt_top
  rw [Metric.plasticityModulus_def, lt_sSup_iff] at hlt
  obtain ⟨_, ⟨δ, hδ, rfl⟩, hlt_δ⟩ := hlt
  have h2ε_lt : 2 * ε < δ :=
    (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by linarith)).mp hlt_δ
  rw [Metric.isAdmissiblePlasticityDefect_iff] at hδ ⊢
  refine ⟨⟨by linarith, fun f hf hexp ↦ ?_⟩, ?_, htop⟩
  · obtain ⟨x', y', hcontr⟩ := hδ.2 f hf hexp
    exact ⟨x', y', by linarith⟩
  · simp only [maxOrbitPeriod_two, Nat.cast_ofNat]; linarith

/-- On `Fin 2`, the infimum of `Metric.plasticityModulus (Fin 2) (Fin 2) ε` over all metric space
structures equals `⊤` for every `ε ≥ 0`, contrasting with `iInf_plasticityModulus_fin_eq` for
`3 ≤ N`. -/
theorem iInf_plasticityModulus_fin_two_eq_top {ε : ℝ} (hε : 0 ≤ ε) :
    (⨅ m : MetricSpace (Fin 2),
      @Metric.plasticityModulus (Fin 2) (Fin 2) m.toPseudoMetricSpace m.toPseudoMetricSpace ε) =
      ⊤ :=
  iInf_eq_top.mpr fun m ↦
    @Metric.plasticityModulus_self_eq_top_of_card_le_two (Fin 2) m.toPseudoMetricSpace _
      (by simp) ε hε

/-- On `Fin N` with `N ≤ 1`, the infimum of `Metric.plasticityModulus (Fin N) (Fin N) ε` over all
metric space structures equals `⊤` for every `ε ≥ 0` (and `maxOrbitPeriod N - 1 ≤ 0`). -/
theorem iInf_plasticityModulus_fin_le_one_eq_top {N : ℕ} (hN : N ≤ 1) {ε : ℝ} (hε : 0 ≤ ε) :
    (⨅ m : MetricSpace (Fin N),
      @Metric.plasticityModulus (Fin N) (Fin N) m.toPseudoMetricSpace m.toPseudoMetricSpace ε) =
      ⊤ :=
  iInf_eq_top.mpr fun m ↦
    @Metric.plasticityModulus_self_eq_top_of_card_le_two (Fin N) m.toPseudoMetricSpace _
      (by simp; omega) ε hε

end Papers.arxiv_2301_06589
