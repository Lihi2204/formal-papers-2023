

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sho Kubota, Hiroto Sekido, Kiyoto Yoshino,
   "Regular graphs to induce even periodic Grover walks", arXiv:2307.13227,
   https://arxiv.org/abs/2307.13227. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_13227.MainTheorem
public import Papers.arxiv_2307_13227.PeriodSix

/-!
# Concrete Witnesses and Sharpness Counterexamples (arXiv:2307.13227)

Formalizes concrete benchmarks, hypothesis-sharpness counterexamples, and source-equation
refutations for Kubota, Sekido, and Yoshino (*Regular graphs to induce even periodic Grover
walks*, arXiv:2307.13227, `main.tex`), complementing
`Preliminaries.lean`, `PeriodSix.lean`, `MainTheorem.lean`, and `KroneckerBlowUp.lean`.

## Main declarations

- `SimpleGraph.cycleGraph_six_spec_witness`, `SimpleGraph.cycleGraph_ten_witness`,
  `SimpleGraph.minFac_threshold_witnesses`
- `SimpleGraph.not_naive_card_orbit_formula_cycleGraph_six`,
  `SimpleGraph.not_naive_second_moment_orbit_formula_cycleGraph_six`
- `SimpleGraph.not_existsTwoMulPeriodicCubicGraph_zero`,
  `SimpleGraph.not_existsTwoMulPeriodicCubicGraph_one`,
  `SimpleGraph.not_existsTwoMulPeriodicCubicGraph_three`,
  `SimpleGraph.not_existsTwoMulPeriodicCubicGraph_of_odd_of_not_three_dvd`
- `SimpleGraph.groverMatrix_sum_pow_eq_one_iff`, `SimpleGraph.IsGroverPeriodicWith.sum`,
  `SimpleGraph.IsGroverPeriodicWith.sum_self`,
  `SimpleGraph.not_connected_sum_cycleGraph_six_witness`,
  `SimpleGraph.not_connected_sum_cycleGraph_ten_witness`
- `SimpleGraph.connected_completeBipartiteGraph`,
  `SimpleGraph.degree_completeBipartiteGraph_inl`,
  `SimpleGraph.degree_completeBipartiteGraph_inr`,
  `SimpleGraph.isRegularOfDegree_completeBipartiteGraph_fin`,
  `SimpleGraph.symNormAdjMatrix_completeBipartiteGraph_cube`,
  `SimpleGraph.isGroverPeriodicWith_completeBipartiteGraph_four`,
  `SimpleGraph.not_isGroverPeriodicWith_four_completeBipartiteGraph_fin_one`,
  `SimpleGraph.completeBipartiteGraph_fin_three_witness`,
  `SimpleGraph.existsTwoMulPeriodicCubicGraph_two`,
  `SimpleGraph.completeBipartiteGraph_fin_one_two_witness`,
  `SimpleGraph.cycleGraph_three_pow_six_sharpness`,
  `SimpleGraph.cycleGraph_two_pow_two_mul_sharpness`
- `SimpleGraph.not_isRegular_pathGraph_four`,
  `SimpleGraph.charpoly_symNormAdjMatrix_pathGraph_four`,
  `SimpleGraph.isGroverPeriodicWith_pathGraph_four`,
  `SimpleGraph.not_regular_pathGraph_four_witness`

## Source correspondence

- Sections 3–4 (Theorem 3.1, Theorem 1.1, Theorem 4.10, Equations (6), (7), and (8)–(9)):
  `cycleGraph_six_spec_witness`, `not_naive_card_orbit_formula_cycleGraph_six`,
  `not_naive_second_moment_orbit_formula_cycleGraph_six`, `cycleGraph_ten_witness`,
  `minFac_threshold_witnesses`, and sharpness witnesses (`P_4`, `K_2`, `K_3`, disjoint sums).
- Section 5 open question & `4`-periodic remark (lines 808–821, 841): `not_exists*`,
  `completeBipartiteGraph_fin_three_witness`, `existsTwoMulPeriodicCubicGraph_two`,
  `isGroverPeriodicWith_completeBipartiteGraph_four`,
  `not_isGroverPeriodicWith_four_completeBipartiteGraph_fin_one`,
  `completeBipartiteGraph_fin_one_two_witness`.

## Formalization notes

See `README.md#formalization-notes` for Equation (6) (`5 ≠ 6` via
`not_naive_card_orbit_formula_cycleGraph_six`), Equation (7) (`2 ≠ 3` via
`not_naive_second_moment_orbit_formula_cycleGraph_six`), and `K_{1,1}` (`2`-periodic vs `4` via
`not_isGroverPeriodicWith_four_completeBipartiteGraph_fin_one`).
-/

@[expose] public section

open scoped Finset Matrix Polynomial
open Matrix Polynomial

namespace Papers.arxiv_2307_13227

namespace SimpleGraph

open _root_.SimpleGraph

/-! ### 0. Private Helpers -/

private lemma exp_I_mul_arccos_zero :
    Complex.exp (Complex.I * Real.arccos (0 : ℝ)) = Complex.I := by
  rw [Real.arccos_zero,
    show Complex.I * ↑(Real.pi / 2) = (↑(Real.pi / 2) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I]
  simp [Real.cos_pi_div_two, Real.sin_pi_div_two]

private lemma exp_neg_I_mul_arccos_zero :
    Complex.exp (-Complex.I * Real.arccos (0 : ℝ)) = -Complex.I := by
  rw [Real.arccos_zero,
    show -Complex.I * ↑(Real.pi / 2) = (↑(-(Real.pi / 2)) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I]
  simp [Real.cos_pi_div_two, Real.sin_pi_div_two]

/-! ### 1. Concrete Classification, Orbit-Equation, and Cubic Open-Question Witnesses -/

section ClassificationWitnesses

open scoped ArithmeticFunction.Moebius

private lemma isBipartite_cycleGraph_even {l : ℕ} :
    (cycleGraph (2 * l)).IsBipartite := by
  refine ⟨⟨fun v ↦ ⟨v.val % 2, Nat.mod_lt _ (by decide)⟩, fun {u v} hadj heq ↦ ?_⟩⟩
  rw [cycleGraph_adj'] at hadj
  have hmod : u.val % 2 = v.val % 2 := congrArg Fin.val heq
  rcases hadj with h | h
  · have hmod1 : (u - v).val % 2 = 1 % 2 := congrArg (· % 2) h
    rw [Fin.val_sub, Nat.mod_mod_of_dvd _ (dvd_mul_right 2 l)] at hmod1
    have hvlt := v.isLt
    omega
  · have hmod1 : (v - u).val % 2 = 1 % 2 := congrArg (· % 2) h
    rw [Fin.val_sub, Nat.mod_mod_of_dvd _ (dvd_mul_right 2 l)] at hmod1
    have hult := u.isLt
    omega

/-- Concrete benchmark witness on `cycleGraph 6`: `C₆` is connected, `2`-regular, bipartite, and
`6`-periodic, with cosine spectrum multiplicities `(1, 2, 2, 1)`, rational root witness `1 / 2`
satisfying `2 * (1 / 2 : ℚ) = (1 : ℤ)`, and isomorphism witness to `cycleGraph 6`. -/
theorem cycleGraph_six_spec_witness :
    (cycleGraph 6).Connected ∧
      (cycleGraph 6).IsRegularOfDegree 2 ∧
      (cycleGraph 6).IsBipartite ∧
      (cycleGraph 6).IsGroverPeriodicWith 6 ∧
      (cycleGraph 6).symNormAdjMatrix.charpoly.roots.count (Complex.cyclotomicCos 6 0) = 1 ∧
      (cycleGraph 6).symNormAdjMatrix.charpoly.roots.count (Complex.cyclotomicCos 6 1) = 2 ∧
      (cycleGraph 6).symNormAdjMatrix.charpoly.roots.count (Complex.cyclotomicCos 6 2) = 2 ∧
      (cycleGraph 6).symNormAdjMatrix.charpoly.roots.count (Complex.cyclotomicCos 6 3) = 1 ∧
      (((1 / 2 : ℚ) : ℝ) ∈ (cycleGraph 6).symNormAdjMatrix.charpoly.roots ∧
        (2 : ℚ) * (1 / 2 : ℚ) = ((1 : ℤ) : ℚ)) ∧
      Nonempty (cycleGraph 6 ≃g cycleGraph 6) := by
  let G := cycleGraph 6
  have hconn : G.Connected := connected_cycleGraph_add_one
  have hreg : G.IsRegularOfDegree 2 := fun _ ↦ cycleGraph_degree_three_le
  have hbip : G.IsBipartite := isBipartite_cycleGraph_even (l := 3)
  have hper : G.IsGroverPeriodicWith 6 := isGroverPeriodicWith_cycleGraph (by decide)
  have hper' : G.IsGroverPeriodicWith (2 * 3) := hper
  obtain ⟨a, ha0, -, ha_bip, ha_count, -, ha_sum, -⟩ :=
    Connected.exists_cosine_spectrum_of_isGroverPeriodicWith hconn hper'
  have ha3 : a 3 = 1 := ha_bip.mp hbip
  have hcnt : ∀ j : ℕ, j ≤ 3 →
      G.symNormAdjMatrix.charpoly.roots.count (Complex.cyclotomicCos 6 (j : ℤ)) = a j := by
    intro j hj
    rw [show Complex.cyclotomicCos 6 (j : ℤ) = Complex.cyclotomicCos (2 * 3) (j : ℤ) from rfl]
    exact (ha_count j hj).symm
  have hc0 : G.symNormAdjMatrix.charpoly.roots.count (Complex.cyclotomicCos 6 0) = 1 := by
    rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) by rfl, hcnt 0 (by decide), ha0]
  have hc3 : G.symNormAdjMatrix.charpoly.roots.count (Complex.cyclotomicCos 6 3) = 1 := by
    rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) by rfl, hcnt 3 (by decide), ha3]
  have ha12 : a 2 = a 1 := by
    have hsym := IsBipartite.count_roots_symNormAdjMatrix_cyclotomicCos_sub hbip (l := 3) (j := 1)
      (by decide) (by decide)
    rw [show ((3 - 1 : ℕ) : ℤ) = ((2 : ℕ) : ℤ) by decide, ← ha_count 2 (by decide),
      ← ha_count 1 (by decide)] at hsym
    exact hsym
  have hcard : a 0 + a 1 + a 2 + a 3 = 6 := by
    have h := ha_sum
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Fintype.card_fin] at h
    exact h
  have hc1 : G.symNormAdjMatrix.charpoly.roots.count (Complex.cyclotomicCos 6 1) = 2 := by
    rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) by rfl, hcnt 1 (by decide)]; omega
  have hc2 : G.symNormAdjMatrix.charpoly.roots.count (Complex.cyclotomicCos 6 2) = 2 := by
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, hcnt 2 (by decide)]; omega
  have hcos1 : Complex.cyclotomicCos 6 1 = ((1 / 2 : ℚ) : ℝ) := by
    rw [Complex.cyclotomicCos_def,
      show 2 * Real.pi * ((1 : ℤ) : ℝ) / (6 : ℕ) = Real.pi / 3 by norm_num; ring,
      Real.cos_pi_div_three]
    norm_num
  have hmem_half : ((1 / 2 : ℚ) : ℝ) ∈ G.symNormAdjMatrix.charpoly.roots := by
    rw [← hcos1]
    exact Multiset.count_pos.mp (by omega)
  have hiso : Nonempty (G ≃g cycleGraph 6) :=
    Connected.nonempty_iso_cycleGraph_six_of_isRegular_of_isGroverPeriodicWith_six
      hconn ⟨2, hreg⟩ hper
  exact ⟨hconn, hreg, hbip, hper, hc0, hc1, hc2, hc3, ⟨hmem_half, by norm_num⟩, hiso⟩

/-- Boundary-case counterexample for the naive vertex-count orbit sum (Equation (6)): applying
`|G_n α_1^{(m)}| = φ(m) / 2` unconditionally at `d' = l` gives `1 / 2 * (8 + 2) = 5 ≠ 6 = |V|` on
`C₆` (`l = 3`), showing that `d' = l` must be split into `l.divisors.erase l` as in
`SimpleGraph.card_two_mul_eq_sum_totient_orbit`. -/
theorem not_naive_card_orbit_formula_cycleGraph_six :
    (cycleGraph 6).Connected ∧
      (cycleGraph 6).IsRegularOfDegree 2 ∧
      Odd 3 ∧
      (cycleGraph 6).IsGroverPeriodicWith (2 * 3) ∧
      (1 / 2 : ℝ) * ∑ d' ∈ (3 : ℕ).divisors, ((3 / d').totient : ℝ) *
        (((cycleGraph 6).symNormAdjMatrix.charpoly.roots.count
            (Complex.cyclotomicCos (2 * 3) d') : ℝ) +
          ((cycleGraph 6).symNormAdjMatrix.charpoly.roots.count
            (Complex.cyclotomicCos (2 * 3) (2 * d')) : ℝ)) ≠
        (Fintype.card (Fin 6) : ℝ) := by
  obtain ⟨hconn, hreg, _, hper, _, hc1, hc2, hc3, _, _⟩ := cycleGraph_six_spec_witness
  refine ⟨hconn, hreg, by decide, hper, ?_⟩
  have hdiv3 : (3 : ℕ).divisors = {1, 3} := Nat.Prime.divisors (by decide)
  have hc6 :
      (cycleGraph 6).symNormAdjMatrix.charpoly.roots.count (Complex.cyclotomicCos 6 (2 * 3)) =
        1 := by
    rwa [show (2 * 3 : ℤ) = ((6 : ℕ) : ℤ) from rfl, Complex.cyclotomicCos_self,
      ← Complex.cyclotomicCos_zero_right 6]
  have ht3 : (3 : ℕ).totient = 2 := Nat.totient_prime (by decide)
  rw [hdiv3, Finset.sum_pair (by decide)]
  simp only [Nat.div_one, Nat.div_self (by decide : 0 < 3), ht3, Nat.totient_one,
    show (2 * 3 : ℕ) = 6 from rfl, Nat.cast_one, mul_one, Nat.cast_ofNat]
  rw [hc1, hc2, hc3, hc6]
  norm_num

/-- Boundary-case counterexample for the naive second-moment orbit sum (Equation (7)): applying the
degree-`≥ 3` second-moment formula unconditionally at `d' = l` gives
`1 / 4 * (4 + 4) = 2 ≠ 3 = tr(T(C₆)^2)` on `C₆` (`l = 3`), showing that `d' = l` must be split
into `l.divisors.erase l` as in `SimpleGraph.four_mul_trace_symNormAdjMatrix_sq_eq`. -/
theorem not_naive_second_moment_orbit_formula_cycleGraph_six :
    (cycleGraph 6).Connected ∧
      (cycleGraph 6).IsRegularOfDegree 2 ∧
      Odd 3 ∧
      (cycleGraph 6).IsGroverPeriodicWith (2 * 3) ∧
      (1 / 4 : ℝ) * ∑ d' ∈ (3 : ℕ).divisors,
        ((μ (3 / d') : ℝ) + ((3 / d').totient : ℝ)) *
        (((cycleGraph 6).symNormAdjMatrix.charpoly.roots.count
            (Complex.cyclotomicCos (2 * 3) d') : ℝ) +
          ((cycleGraph 6).symNormAdjMatrix.charpoly.roots.count
            (Complex.cyclotomicCos (2 * 3) (2 * d')) : ℝ)) ≠
        ((cycleGraph 6).symNormAdjMatrix ^ 2).trace := by
  obtain ⟨hconn, hreg, _, hper, _, hc1, hc2, hc3, _, _⟩ := cycleGraph_six_spec_witness
  refine ⟨hconn, hreg, by decide, hper, ?_⟩
  have htr : ((cycleGraph 6).symNormAdjMatrix ^ 2).trace = 3 := by
    have h := (cycleGraph 6).trace_symNormAdjMatrix_sq_of_regular hreg (by decide : 0 < 2)
    simpa [Fintype.card_fin] using h.trans (by norm_num)
  have hdiv3 : (3 : ℕ).divisors = {1, 3} := Nat.Prime.divisors (by decide)
  have hc6 :
      (cycleGraph 6).symNormAdjMatrix.charpoly.roots.count (Complex.cyclotomicCos 6 (2 * 3)) =
        1 := by
    rwa [show (2 * 3 : ℤ) = ((6 : ℕ) : ℤ) from rfl, Complex.cyclotomicCos_self,
      ← Complex.cyclotomicCos_zero_right 6]
  have ht3 : (3 : ℕ).totient = 2 := Nat.totient_prime (by decide)
  have hmu3 : μ 3 = -1 := ArithmeticFunction.moebius_apply_prime (by decide)
  have hmu1 : μ 1 = 1 := by simp
  rw [htr, hdiv3, Finset.sum_pair (by decide)]
  simp only [Nat.div_one, Nat.div_self (by decide : 0 < 3), hmu3, hmu1, ht3, Nat.totient_one,
    show (2 * 3 : ℕ) = 6 from rfl, Nat.cast_one, mul_one, Nat.cast_ofNat]
  rw [hc1, hc2, hc3, hc6]
  norm_num

/-- Concrete benchmark witness on `cycleGraph 10` (`2 * 5` with `Odd 5` and `¬ 3 ∣ 5`): `C₁₀` is
connected, `2`-regular, and `10`-periodic, witnessing the non-`3`-divisible regime of the main
classification theorem. -/
theorem cycleGraph_ten_witness :
    (cycleGraph 10).Connected ∧
      (cycleGraph 10).IsRegularOfDegree 2 ∧
      Odd 5 ∧
      ¬ 3 ∣ 5 ∧
      (cycleGraph 10).IsGroverPeriodicWith (2 * 5) ∧
      Nonempty (cycleGraph 10 ≃g cycleGraph (2 * 5)) := by
  have hconn : (cycleGraph 10).Connected := connected_cycleGraph_add_one
  have hreg : (cycleGraph 10).IsRegularOfDegree 2 := fun _ ↦ cycleGraph_degree_three_le
  have hl : Odd 5 := by decide
  have hndvd : ¬ 3 ∣ 5 := by decide
  have hper : (cycleGraph 10).IsGroverPeriodicWith (2 * 5) :=
    isGroverPeriodicWith_cycleGraph (by decide)
  exact ⟨hconn, hreg, hl, hndvd, hper,
    Connected.nonempty_iso_cycleGraph_of_isGroverPeriodicWith_two_mul_of_not_three_dvd
      hconn hreg hl hndvd hper⟩

/-- Concrete evaluation of the smallest-prime-factor threshold `contraposition_iff_ge_minFac` at
`l = 3, 5, 9`. -/
theorem minFac_threshold_witnesses :
    (¬ ∀ d' ∈ (3 : ℕ).divisors.erase 3,
        (0 : ℝ) ≤ (3 : ℝ) * ((μ (3 / d') : ℝ) + ((3 / d').totient : ℝ)) -
          2 * ((3 / d').totient : ℝ)) ∧
      (∀ d' ∈ (3 : ℕ).divisors.erase 3,
        (0 : ℝ) ≤ (4 : ℝ) * ((μ (3 / d') : ℝ) + ((3 / d').totient : ℝ)) -
          2 * ((3 / d').totient : ℝ)) ∧
      (∀ d' ∈ (5 : ℕ).divisors.erase 5,
        (0 : ℝ) ≤ (3 : ℝ) * ((μ (5 / d') : ℝ) + ((5 / d').totient : ℝ)) -
          2 * ((5 / d').totient : ℝ)) ∧
      (¬ ∀ d' ∈ (5 : ℕ).divisors.erase 5,
        (0 : ℝ) ≤ (2 : ℝ) * ((μ (5 / d') : ℝ) + ((5 / d').totient : ℝ)) -
          2 * ((5 / d').totient : ℝ)) ∧
      (¬ ∀ d' ∈ (9 : ℕ).divisors.erase 9,
        (0 : ℝ) ≤ (3 : ℝ) * ((μ (9 / d') : ℝ) + ((9 / d').totient : ℝ)) -
          2 * ((9 / d').totient : ℝ)) := by
  have hm3 : Nat.minFac 3 = 3 := (by decide : Nat.Prime 3).minFac_eq
  have hm5 : Nat.minFac 5 = 5 := (by decide : Nat.Prime 5).minFac_eq
  have hm9 : Nat.minFac 9 = 3 := by
    have hp := Nat.minFac_prime (by decide : 9 ≠ 1)
    have hd := Nat.minFac_dvd 9
    have hle := Nat.minFac_le_of_dvd (by decide) (by decide : 3 ∣ 9)
    have h2 := hp.two_le
    interval_cases p : Nat.minFac 9 <;> simp_all
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa using (contraposition_iff_ge_minFac (k := 3) (l := 3) (by decide) (by decide)).not.mpr
      (by rw [hm3]; norm_num)
  · simpa using (contraposition_iff_ge_minFac (k := 4) (l := 3) (by decide) (by decide)).mpr
      (by rw [hm3]; norm_num)
  · simpa using (contraposition_iff_ge_minFac (k := 3) (l := 5) (by decide) (by decide)).mpr
      (by rw [hm5]; norm_num)
  · simpa using (contraposition_iff_ge_minFac (k := 2) (l := 5) (by decide) (by decide)).not.mpr
      (by rw [hm5]; norm_num)
  · simpa using (contraposition_iff_ge_minFac (k := 3) (l := 9) (by decide) (by decide)).not.mpr
      (by rw [hm9]; norm_num)

/-- No finite connected `3`-regular graph has minimal Grover period `0`. -/
theorem not_existsTwoMulPeriodicCubicGraph_zero : ¬ ExistsTwoMulPeriodicCubicGraph 0 := by
  rintro ⟨_, _, _, _, _, _, _, hper⟩
  have hpos := hper.pos
  omega

/-- No finite connected `3`-regular graph has minimal Grover period `6 = 2 * 3`. -/
theorem not_existsTwoMulPeriodicCubicGraph_three : ¬ ExistsTwoMulPeriodicCubicGraph 3 := by
  rintro ⟨V, hfin, hdec, G, hadj, hconn, hreg, hper⟩
  obtain ⟨e⟩ :=
    Connected.nonempty_iso_cycleGraph_six_of_isRegularOfDegree_period_six hconn hreg hper
  have hdeg0 := e.degree_eq (e.symm 0)
  rw [e.apply_symm_apply, hreg.degree_eq _, cycleGraph_degree_three_le] at hdeg0
  omega

/-- For any odd natural number `l` not divisible by `3`, no finite connected `3`-regular graph
has minimal Grover period `2 * l`. -/
theorem not_existsTwoMulPeriodicCubicGraph_of_odd_of_not_three_dvd {l : ℕ} (hl : Odd l)
    (hndvd : ¬ 3 ∣ l) : ¬ ExistsTwoMulPeriodicCubicGraph l := by
  rintro ⟨V, hfin, hdec, G, hadj, hconn, hreg, hper⟩
  obtain ⟨e⟩ :=
    Connected.nonempty_iso_cycleGraph_of_isGroverPeriodicWith_two_mul_of_not_three_dvd
      hconn hreg hl hndvd hper
  rcases eq_or_ne l 1 with rfl | hl_ne1
  · have hcard : Fintype.card V = 2 := by simpa using Fintype.card_congr e.toEquiv
    have hreg1 := Connected.isRegularOfDegree_one_of_card_eq_two hconn hcard
    obtain ⟨v₀⟩ := hconn.nonempty
    have h1 := hreg1.degree_eq v₀
    have h3 := hreg.degree_eq v₀
    omega
  · have hl3 : 3 ≤ l := by obtain ⟨t, rfl⟩ := hl; omega
    obtain ⟨m, hm⟩ : ∃ m, 2 * l = m + 3 := ⟨2 * l - 3, by omega⟩
    let z : Fin (2 * l) := ⟨0, by omega⟩
    have hdeg0 := e.degree_eq (e.symm z)
    rw [e.apply_symm_apply] at hdeg0
    have hreg_cyc : (cycleGraph (2 * l)).IsRegularOfDegree 2 := by
      rw [hm]; exact fun _ ↦ cycleGraph_degree_three_le
    rw [hreg.degree_eq _, hreg_cyc.degree_eq z] at hdeg0
    omega

/-- No finite connected `3`-regular graph has minimal Grover period `2 = 2 * 1`. -/
theorem not_existsTwoMulPeriodicCubicGraph_one : ¬ ExistsTwoMulPeriodicCubicGraph 1 :=
  not_existsTwoMulPeriodicCubicGraph_of_odd_of_not_three_dvd (by decide) (by decide)

end ClassificationWitnesses

/-! ### 2. Disjoint-Union Grover Periodicity and Connectedness Sharpness -/

section DisjointUnionPeriodicity

private def sumDartEquiv {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) :
    (G ⊕g H).Dart ≃ G.Dart ⊕ H.Dart where
  toFun
    | ⟨(.inl u, .inl v), hadj⟩ => .inl ⟨(u, v), hadj⟩
    | ⟨(.inr u, .inr v), hadj⟩ => .inr ⟨(u, v), hadj⟩
    | ⟨(.inl _, .inr _), hadj⟩ => False.elim (by simp at hadj)
    | ⟨(.inr _, .inl _), hadj⟩ => False.elim (by simp at hadj)
  invFun
    | .inl d => ⟨(.inl d.fst, .inl d.snd), d.adj⟩
    | .inr d => ⟨(.inr d.fst, .inr d.snd), d.adj⟩
  left_inv := by
    rintro ⟨⟨u | u, v | v⟩, hadj⟩
    · rfl
    · simp at hadj
    · simp at hadj
    · rfl
  right_inv := by rintro (d | d) <;> rfl

private lemma degree_sum_inl_eq {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel (G ⊕g H).Adj]
    (v : V) : (G ⊕g H).degree (.inl v) = G.degree v := by
  have hset : (G ⊕g H).neighborFinset (.inl v) =
      (G.neighborFinset v).map ⟨Sum.inl, Sum.inl_injective⟩ := by
    ext (x | w) <;> simp [mem_neighborFinset]
  rw [← card_neighborFinset_eq_degree, hset, Finset.card_map, G.card_neighborFinset_eq_degree]

private lemma degree_sum_inr_eq {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel H.Adj] [DecidableRel (G ⊕g H).Adj]
    (w : W) : (G ⊕g H).degree (.inr w) = H.degree w := by
  have hset : (G ⊕g H).neighborFinset (.inr w) =
      (H.neighborFinset w).map ⟨Sum.inr, Sum.inr_injective⟩ := by
    ext (v | y) <;> simp [mem_neighborFinset]
  rw [← card_neighborFinset_eq_degree, hset, Finset.card_map, H.card_neighborFinset_eq_degree]

private lemma groverMatrix_sum_reindex {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G ⊕g H).Adj] :
    (G ⊕g H).groverMatrix.reindex (sumDartEquiv G H) (sumDartEquiv G H) =
      Matrix.fromBlocks G.groverMatrix 0 0 H.groverMatrix := by
  ext x y
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, groverMatrix_apply, groverRealMatrix_apply]
  cases x with
  | inl a =>
    cases y with
    | inl b =>
      simp only [Matrix.fromBlocks_apply₁₁, groverMatrix_apply, groverRealMatrix_apply]
      have hsymm : (sumDartEquiv G H).symm (.inl a) = ((sumDartEquiv G H).symm (.inl b)).symm ↔
          a = b.symm :=
        ⟨fun h ↦ Dart.ext _ _ (Prod.ext (Sum.inl.inj (congrArg (·.fst) h))
          (Sum.inl.inj (congrArg (·.snd) h))),
         fun h ↦ Dart.ext _ _ (Prod.ext (congrArg Sum.inl (congrArg (·.fst) h))
          (congrArg Sum.inl (congrArg (·.snd) h)))⟩
      have hdeg : ∀ inst₁ inst₂,
          @SimpleGraph.degree (V ⊕ W) (G ⊕g H) ((sumDartEquiv G H).symm (.inl b)).snd inst₁ =
            @SimpleGraph.degree V G b.snd inst₂ := fun inst₁ inst₂ ↦ by
        dsimp [sumDartEquiv]; rw [Subsingleton.elim inst₁ _, Subsingleton.elim inst₂ _]
        exact degree_sum_inl_eq G H b.snd
      simp only [hsymm, show ((sumDartEquiv G H).symm (.inl b)).snd =
        ((sumDartEquiv G H).symm (.inl a)).fst ↔ b.snd = a.fst from ⟨Sum.inl.inj, congrArg Sum.inl⟩,
        hdeg _ _]
    | inr b =>
      simp [show (sumDartEquiv G H).symm (.inl a) ≠ ((sumDartEquiv G H).symm (.inr b)).symm from
        fun h ↦ by have hf := congrArg (·.fst) h; simp [sumDartEquiv] at hf,
        show ((sumDartEquiv G H).symm (.inr b)).snd ≠ ((sumDartEquiv G H).symm (.inl a)).fst from
        fun h ↦ by simp [sumDartEquiv] at h]
  | inr a =>
    cases y with
    | inl b =>
      simp [show (sumDartEquiv G H).symm (.inr a) ≠ ((sumDartEquiv G H).symm (.inl b)).symm from
        fun h ↦ by have hf := congrArg (·.fst) h; simp [sumDartEquiv] at hf,
        show ((sumDartEquiv G H).symm (.inl b)).snd ≠ ((sumDartEquiv G H).symm (.inr a)).fst from
        fun h ↦ by simp [sumDartEquiv] at h]
    | inr b =>
      simp only [Matrix.fromBlocks_apply₂₂, groverMatrix_apply, groverRealMatrix_apply]
      have hsymm : (sumDartEquiv G H).symm (.inr a) = ((sumDartEquiv G H).symm (.inr b)).symm ↔
          a = b.symm :=
        ⟨fun h ↦ Dart.ext _ _ (Prod.ext (Sum.inr.inj (congrArg (·.fst) h))
          (Sum.inr.inj (congrArg (·.snd) h))),
         fun h ↦ Dart.ext _ _ (Prod.ext (congrArg Sum.inr (congrArg (·.fst) h))
          (congrArg Sum.inr (congrArg (·.snd) h)))⟩
      have hdeg : ∀ inst₁ inst₂,
          @SimpleGraph.degree (V ⊕ W) (G ⊕g H) ((sumDartEquiv G H).symm (.inr b)).snd inst₁ =
            @SimpleGraph.degree W H b.snd inst₂ := fun inst₁ inst₂ ↦ by
        dsimp [sumDartEquiv]; rw [Subsingleton.elim inst₁ _, Subsingleton.elim inst₂ _]
        exact degree_sum_inr_eq G H b.snd
      simp only [hsymm, show ((sumDartEquiv G H).symm (.inr b)).snd =
        ((sumDartEquiv G H).symm (.inr a)).fst ↔ b.snd = a.fst from ⟨Sum.inr.inj, congrArg Sum.inr⟩,
        hdeg _ _]

/-- For finite graphs `G` and `H` and any time `t : ℕ`, `(G ⊕g H).groverMatrix ^ t = 1` if and
only if both `G.groverMatrix ^ t = 1` and `H.groverMatrix ^ t = 1`. -/
theorem groverMatrix_sum_pow_eq_one_iff {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G ⊕g H).Adj] (t : ℕ) :
    (G ⊕g H).groverMatrix ^ t = 1 ↔ G.groverMatrix ^ t = 1 ∧ H.groverMatrix ^ t = 1 := by
  let Φ := Matrix.reindexAlgEquiv ℂ ℂ (sumDartEquiv G H)
  have hre : Φ ((G ⊕g H).groverMatrix ^ t) =
      Matrix.fromBlocks (G.groverMatrix ^ t) 0 0 (H.groverMatrix ^ t) := by
    rw [map_pow]
    change ((G ⊕g H).groverMatrix.reindex (sumDartEquiv G H) (sumDartEquiv G H)) ^ t = _
    rw [groverMatrix_sum_reindex, Matrix.fromBlocks_diagonal_pow]
  have h1 : (Φ 1 : Matrix (G.Dart ⊕ H.Dart) (G.Dart ⊕ H.Dart) ℂ) =
      Matrix.fromBlocks (1 : Matrix G.Dart G.Dart ℂ) 0 0 (1 : Matrix H.Dart H.Dart ℂ) := by
    rw [map_one]
    ext (a | a) (b | b) <;> simp [Matrix.one_apply]
  rw [← Φ.injective.eq_iff, hre, h1]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · ext a b; simpa using congrFun (congrFun h (.inl a)) (.inl b)
    · ext a b; simpa using congrFun (congrFun h (.inr a)) (.inr b)
  · rintro ⟨hG, hH⟩; rw [hG, hH]

/-- The minimal Grover period of the disjoint sum `G ⊕g H` is `Nat.lcm τ₁ τ₂` whenever `G` has
minimal period `τ₁` and `H` has minimal period `τ₂`. -/
theorem IsGroverPeriodicWith.sum {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G ⊕g H).Adj]
    {τ₁ τ₂ : ℕ} (hG : G.IsGroverPeriodicWith τ₁) (hH : H.IsGroverPeriodicWith τ₂) :
    (G ⊕g H).IsGroverPeriodicWith (Nat.lcm τ₁ τ₂) := by
  refine ⟨Nat.lcm_pos hG.pos hH.pos, ?_, fun t ht hpow ↦ ?_⟩
  · rw [groverMatrix_sum_pow_eq_one_iff]
    obtain ⟨q₁, hq₁⟩ := Nat.dvd_lcm_left τ₁ τ₂
    obtain ⟨q₂, hq₂⟩ := Nat.dvd_lcm_right τ₁ τ₂
    exact ⟨by rw [hq₁, pow_mul, hG.pow_eq_one, one_pow],
      by rw [hq₂, pow_mul, hH.pow_eq_one, one_pow]⟩
  · rw [groverMatrix_sum_pow_eq_one_iff] at hpow
    exact Nat.le_of_dvd ht (Nat.lcm_dvd (hG.dvd_of_pow_eq_one hpow.1)
      (hH.dvd_of_pow_eq_one hpow.2))

/-- The disjoint sum `G ⊕g G` has the same minimal Grover period `τ` as `G`. -/
theorem IsGroverPeriodicWith.sum_self {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel (G ⊕g G).Adj]
    {τ : ℕ} (hG : G.IsGroverPeriodicWith τ) :
    (G ⊕g G).IsGroverPeriodicWith τ := by
  simpa using IsGroverPeriodicWith.sum hG hG

/-- Sharpness witness for connectedness in the `6`-periodic classification: `C₆ ⊕g C₆` is
`2`-regular and has minimal Grover period `6`, yet is disconnected and not isomorphic to
`cycleGraph 6`. -/
theorem not_connected_sum_cycleGraph_six_witness
    [DecidableRel (cycleGraph 6 ⊕g cycleGraph 6).Adj] :
    (cycleGraph 6 ⊕g cycleGraph 6).IsRegularOfDegree 2 ∧
      (cycleGraph 6 ⊕g cycleGraph 6).IsGroverPeriodicWith 6 ∧
      ¬ (cycleGraph 6 ⊕g cycleGraph 6).Connected ∧
      ¬ Nonempty ((cycleGraph 6 ⊕g cycleGraph 6) ≃g cycleGraph 6) := by
  refine ⟨?_, IsGroverPeriodicWith.sum_self (isGroverPeriodicWith_cycleGraph (by decide)),
    not_connected_sum, ?_⟩
  · rintro (v | v)
    · convert degree_sum_inl_eq (cycleGraph 6) (cycleGraph 6) v
      exact cycleGraph_degree_three_le.symm
    · convert degree_sum_inr_eq (cycleGraph 6) (cycleGraph 6) v
      exact cycleGraph_degree_three_le.symm
  · rintro ⟨e⟩; have hcard := Fintype.card_congr e.toEquiv; simp at hcard

/-- Sharpness witness for connectedness in the general main classification theorem (even under
`Odd 5` and `¬ 3 ∣ 5`): `C₁₀ ⊕g C₁₀` is `2`-regular and has minimal Grover period `2 * 5`, yet is
disconnected and not isomorphic to `cycleGraph 10`. -/
theorem not_connected_sum_cycleGraph_ten_witness
    [DecidableRel (cycleGraph 10 ⊕g cycleGraph 10).Adj] :
    (cycleGraph 10 ⊕g cycleGraph 10).IsRegularOfDegree 2 ∧
      (cycleGraph 10 ⊕g cycleGraph 10).IsGroverPeriodicWith (2 * 5) ∧
      ¬ (cycleGraph 10 ⊕g cycleGraph 10).Connected ∧
      ¬ Nonempty ((cycleGraph 10 ⊕g cycleGraph 10) ≃g cycleGraph 10) := by
  refine ⟨?_, IsGroverPeriodicWith.sum_self (isGroverPeriodicWith_cycleGraph (by decide)),
    not_connected_sum, ?_⟩
  · rintro (v | v)
    · convert degree_sum_inl_eq (cycleGraph 10) (cycleGraph 10) v
      exact cycleGraph_degree_three_le.symm
    · convert degree_sum_inr_eq (cycleGraph 10) (cycleGraph 10) v
      exact cycleGraph_degree_three_le.symm
  · rintro ⟨e⟩; have hcard := Fintype.card_congr e.toEquiv; simp at hcard

end DisjointUnionPeriodicity

/-! ### 3. Complete Bipartite Graphs, $K_{3,3}$, `Odd l` Sharpness, and Minimal-Period Sharpness -/

section CompleteBipartitePeriodicity

/-- Any complete bipartite graph `completeBipartiteGraph V W` with both parts nonempty is
connected. -/
theorem connected_completeBipartiteGraph {V W : Type*} [Nonempty V] [Nonempty W] :
    (completeBipartiteGraph V W).Connected := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  obtain ⟨w₀⟩ := ‹Nonempty W›
  refine Connected.mk fun x y ↦ ?_
  rcases x with v | w <;> rcases y with v' | w'
  · exact (Adj.reachable (by simp : (completeBipartiteGraph V W).Adj (.inl v) (.inr w₀))).trans
      (Adj.reachable (by simp : (completeBipartiteGraph V W).Adj (.inr w₀) (.inl v')))
  · exact Adj.reachable (by simp : (completeBipartiteGraph V W).Adj (.inl v) (.inr w'))
  · exact Adj.reachable (by simp : (completeBipartiteGraph V W).Adj (.inr w) (.inl v'))
  · exact (Adj.reachable (by simp : (completeBipartiteGraph V W).Adj (.inr w) (.inl v₀))).trans
      (Adj.reachable (by simp : (completeBipartiteGraph V W).Adj (.inl v₀) (.inr w')))

/-- Degree of a left-part vertex in `completeBipartiteGraph V W`. -/
theorem degree_completeBipartiteGraph_inl {V W : Type*} [Fintype V] [Fintype W]
    [DecidableRel (completeBipartiteGraph V W).Adj] (v : V) :
    (completeBipartiteGraph V W).degree (.inl v) = Fintype.card W := by
  have hset : (completeBipartiteGraph V W).neighborFinset (.inl v) =
      Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ := by
    ext (x | w) <;> simp [mem_neighborFinset]
  rw [← card_neighborFinset_eq_degree, hset, Finset.card_map, Finset.card_univ]

/-- Degree of a right-part vertex in `completeBipartiteGraph V W`. -/
theorem degree_completeBipartiteGraph_inr {V W : Type*} [Fintype V] [Fintype W]
    [DecidableRel (completeBipartiteGraph V W).Adj] (w : W) :
    (completeBipartiteGraph V W).degree (.inr w) = Fintype.card V := by
  have hset : (completeBipartiteGraph V W).neighborFinset (.inr w) =
      Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ := by
    ext (v | y) <;> simp [mem_neighborFinset]
  rw [← card_neighborFinset_eq_degree, hset, Finset.card_map, Finset.card_univ]

/-- `completeBipartiteGraph (Fin n) (Fin n)` is `n`-regular. -/
theorem isRegularOfDegree_completeBipartiteGraph_fin (n : ℕ)
    [DecidableRel (completeBipartiteGraph (Fin n) (Fin n)).Adj] :
    (completeBipartiteGraph (Fin n) (Fin n)).IsRegularOfDegree n := by
  rintro (v | w)
  · simp [degree_completeBipartiteGraph_inl]
  · simp [degree_completeBipartiteGraph_inr]

/-- For nonempty finite types `V` and `W`, the symmetric normalized adjacency matrix of
`completeBipartiteGraph V W` satisfies `T ^ 3 = T`. -/
theorem symNormAdjMatrix_completeBipartiteGraph_cube {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] [Nonempty V] [Nonempty W]
    [DecidableRel (completeBipartiteGraph V W).Adj] :
    (completeBipartiteGraph V W).symNormAdjMatrix ^ 3 =
      (completeBipartiteGraph V W).symNormAdjMatrix := by
  let a : ℝ := (Fintype.card V : ℝ)
  let b : ℝ := (Fintype.card W : ℝ)
  have ha_pos : 0 < a := Nat.cast_pos.mpr Fintype.card_pos
  have hb_pos : 0 < b := Nat.cast_pos.mpr Fintype.card_pos
  have ha_ne : Real.sqrt a ≠ 0 := Real.sqrt_ne_zero'.mpr ha_pos
  have hb_ne : Real.sqrt b ≠ 0 := Real.sqrt_ne_zero'.mpr hb_pos
  have hT_ll (v v' : V) : (completeBipartiteGraph V W).symNormAdjMatrix (.inl v) (.inl v') = 0 := by
    simp [symNormAdjMatrix_apply]
  have hT_rr (w w' : W) : (completeBipartiteGraph V W).symNormAdjMatrix (.inr w) (.inr w') = 0 := by
    simp [symNormAdjMatrix_apply]
  have hT_lr (v : V) (w : W) : (completeBipartiteGraph V W).symNormAdjMatrix (.inl v) (.inr w) =
      (Real.sqrt b * Real.sqrt a)⁻¹ := by
    simp [symNormAdjMatrix_apply, degree_completeBipartiteGraph_inl,
      degree_completeBipartiteGraph_inr, a, b]
  have hT_rl (w : W) (v : V) : (completeBipartiteGraph V W).symNormAdjMatrix (.inr w) (.inl v) =
      (Real.sqrt a * Real.sqrt b)⁻¹ := by
    simp [symNormAdjMatrix_apply, degree_completeBipartiteGraph_inl,
      degree_completeBipartiteGraph_inr, a, b]
  have hT2 (x y : V ⊕ W) :
      ((completeBipartiteGraph V W).symNormAdjMatrix *
        (completeBipartiteGraph V W).symNormAdjMatrix) x y =
        match x, y with | .inl _, .inl _ => a⁻¹ | .inr _, .inr _ => b⁻¹ | _, _ => 0 := by
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    rcases x with v | w <;> rcases y with v' | w'
    · simp only [hT_ll, hT_lr, hT_rl, mul_zero, Finset.sum_const_zero, zero_add,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [show (Fintype.card W : ℝ) = b from rfl]
      field_simp [ha_ne, hb_ne]
      rw [Real.sq_sqrt hb_pos.le, Real.sq_sqrt ha_pos.le, mul_comm]
    · simp
    · simp
    · simp only [hT_rr, hT_lr, hT_rl, mul_zero, Finset.sum_const_zero, add_zero,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [show (Fintype.card V : ℝ) = a from rfl]
      field_simp [ha_ne, hb_ne]
      rw [Real.sq_sqrt ha_pos.le, Real.sq_sqrt hb_pos.le, mul_comm]
  rw [pow_three]
  ext x y
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  rcases x with v | w <;> rcases y with v' | w'
  · simp [hT2]
  · simp only [hT2, hT_lr, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_zero, zero_add]
    rw [show (Fintype.card W : ℝ) = b from rfl, mul_comm b, mul_assoc, inv_mul_cancel₀ hb_pos.ne',
      mul_one]
  · simp only [hT2, hT_rl, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_zero, add_zero]
    rw [show (Fintype.card V : ℝ) = a from rfl, mul_comm a, mul_assoc, inv_mul_cancel₀ ha_pos.ne',
      mul_one]
  · simp [hT2]

/-- Every complete bipartite graph `completeBipartiteGraph V W` with `Nonempty V`, `Nonempty W`,
and `3 ≤ Fintype.card V + Fintype.card W` has minimal Grover period `4`. -/
theorem isGroverPeriodicWith_completeBipartiteGraph_four {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] [Nonempty V] [Nonempty W]
    [DecidableRel (completeBipartiteGraph V W).Adj]
    (h3 : 3 ≤ Fintype.card V + Fintype.card W) :
    (completeBipartiteGraph V W).IsGroverPeriodicWith 4 := by
  let G := completeBipartiteGraph V W
  have hconn : G.Connected := connected_completeBipartiteGraph
  have h2 : 2 ≤ Fintype.card (V ⊕ W) := by rw [Fintype.card_sum]; omega
  have hbip : G.IsBipartite := IsBipartite.completeBipartiteGraph V W
  let hT := G.isHermitian_symNormAdjMatrix
  have hroot_cases : ∀ t ∈ G.symNormAdjMatrix.charpoly.roots, t = 0 ∨ t = 1 ∨ t = -1 := by
    intro t ht
    rw [hT.roots_charpoly_eq_eigenvalues] at ht
    rcases Multiset.mem_map.mp ht with ⟨v, _, rfl⟩
    have hv := hT.mulVec_eigenvectorBasis v
    have hv3 : G.symNormAdjMatrix ^ 3 *ᵥ ⇑(hT.eigenvectorBasis v) =
        (hT.eigenvalues v ^ 3) • ⇑(hT.eigenvectorBasis v) := by
      rw [pow_three, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      simp [hv, Matrix.mulVec_smul, smul_smul, pow_three, mul_assoc]
    rw [symNormAdjMatrix_completeBipartiteGraph_cube, hv] at hv3
    have hne0 : ⇑(hT.eigenvectorBasis v) ≠ (0 : V ⊕ W → ℝ) := fun h0 ↦
      hT.eigenvectorBasis.orthonormal.ne_zero v (PiLp.ext fun i ↦ congrFun h0 i)
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hne0
    have hcoord := congrFun hv3 i₀
    simp only [Pi.smul_apply, smul_eq_mul] at hcoord
    have heig3 : hT.eigenvalues v ^ 3 = hT.eigenvalues v := mul_right_cancel₀ hi₀ hcoord.symm
    have hfac : hT.eigenvalues v * (hT.eigenvalues v - 1) * (hT.eigenvalues v + 1) = 0 := by
      linear_combination heig3
    rcases mul_eq_zero.mp hfac with h01 | hneg1
    · rcases mul_eq_zero.mp h01 with h0 | h1
      · exact Or.inl h0
      · exact Or.inr (Or.inl (sub_eq_zero.mp h1))
    · exact Or.inr (Or.inr (add_eq_zero_iff_eq_neg.mp hneg1))
  have hpow4 : G.groverMatrix ^ 4 = 1 := by
    rw [G.groverMatrix_pow_eq_one_iff_forall_roots 4]
    intro z hz
    rw [hconn.roots_charpoly_groverMatrix h2, Multiset.mem_add, Multiset.mem_add,
      Multiset.mem_bind] at hz
    rcases hz with (⟨t, ht, hzt⟩ | hz1) | hzn1
    · rcases hroot_cases t ht with rfl | rfl | rfl
      · rw [mem_groverOrbitMultiset_iff, exp_I_mul_arccos_zero,
          exp_neg_I_mul_arccos_zero] at hzt
        rcases hzt with rfl | rfl <;> [exact Complex.I_pow_four; norm_num [pow_succ]]
      · rw [groverOrbitMultiset_one, Multiset.mem_singleton] at hzt; rw [hzt, one_pow]
      · rw [groverOrbitMultiset_neg_one, Multiset.mem_singleton] at hzt; rw [hzt]; norm_num
    · rw [(Multiset.mem_replicate.mp hz1).2, one_pow]
    · rw [(Multiset.mem_replicate.mp hzn1).2]; norm_num
  have h0_mem : (0 : ℝ) ∈ G.symNormAdjMatrix.charpoly.roots := by
    by_contra h0_not
    have hfilt : ∀ s : Multiset ℝ, (∀ x ∈ s, x = 1 ∨ x = -1) →
        s.card ≤ s.count 1 + s.count (-1) := fun s hs ↦ by
      induction s using Multiset.induction with
      | empty => simp
      | cons a s ih =>
        have hs' := ih fun x hx ↦ hs x (Multiset.mem_cons_of_mem hx)
        have h1n : (1 : ℝ) ≠ -1 := by norm_num
        have hn1 : (-1 : ℝ) ≠ 1 := by norm_num
        rcases hs a (Multiset.mem_cons_self a s) with rfl | rfl
        · rw [Multiset.card_cons, Multiset.count_cons_self, Multiset.count_cons_of_ne hn1]; omega
        · rw [Multiset.card_cons, Multiset.count_cons_of_ne h1n, Multiset.count_cons_self]; omega
    have hsub := hfilt G.symNormAdjMatrix.charpoly.roots fun x hx ↦
      (hroot_cases x hx).elim (fun h0 ↦ absurd (h0 ▸ hx) h0_not) id
    have hcard : G.symNormAdjMatrix.charpoly.roots.card = Fintype.card V + Fintype.card W := by
      rw [hT.roots_charpoly_eq_eigenvalues, Multiset.card_map, ← Finset.card_def, Finset.card_univ,
        Fintype.card_sum]
    have hc1 := hconn.count_roots_charpoly_symNormAdjMatrix_one_eq_one h2
    have hc_neg1 : G.symNormAdjMatrix.charpoly.roots.count (-1) = 1 := by
      classical
      have h := hconn.count_roots_charpoly_symNormAdjMatrix_neg_one h2
      simpa [hbip] using h
    omega
  have hI_mem : Complex.I ∈ G.groverMatrix.charpoly.roots := by
    have h := hconn.exp_I_mul_arccos_mem_roots_charpoly_groverMatrix h2 h0_mem
    rwa [exp_I_mul_arccos_zero] at h
  refine ⟨by decide, hpow4, fun t ht hpowt ↦ ?_⟩
  have hIt : Complex.I ^ t = 1 :=
    (G.groverMatrix_pow_eq_one_iff_forall_roots t).mp hpowt Complex.I hI_mem
  have h4_dvd : 4 ∣ t := by
    have hrem : Complex.I ^ (t % 4) = 1 := by
      have hpow_mul : Complex.I ^ (4 * (t / 4)) * Complex.I ^ (t % 4) = Complex.I ^ t := by
        rw [← pow_add, Nat.div_add_mod t 4]
      rw [pow_mul, Complex.I_pow_four, one_pow, one_mul] at hpow_mul
      exact hpow_mul.trans hIt
    have hlt4 : t % 4 < 4 := Nat.mod_lt t (by decide)
    interval_cases h : t % 4
    · exact Nat.dvd_of_mod_eq_zero h
    · simp only [pow_one, Complex.ext_iff, Complex.I_re, Complex.one_re, Complex.I_im] at hrem
      norm_num at hrem
    · norm_num at hrem
    · simp only [pow_succ, Complex.ext_iff] at hrem; norm_num at hrem
  exact Nat.le_of_dvd ht h4_dvd

/-- Sharpness witness for `3 ≤ Fintype.card V + Fintype.card W` among complete bipartite graphs:
`K_{1,1} = completeBipartiteGraph (Fin 1) (Fin 1)` (isomorphic to `K₂`) is connected and
`1`-regular, yet has minimal Grover period `2` rather than `4`. -/
theorem not_isGroverPeriodicWith_four_completeBipartiteGraph_fin_one
    [DecidableRel (completeBipartiteGraph (Fin 1) (Fin 1)).Adj] :
    (completeBipartiteGraph (Fin 1) (Fin 1)).Connected ∧
      (completeBipartiteGraph (Fin 1) (Fin 1)).IsRegularOfDegree 1 ∧
      (completeBipartiteGraph (Fin 1) (Fin 1)).IsGroverPeriodicWith 2 ∧
      ¬ (completeBipartiteGraph (Fin 1) (Fin 1)).IsGroverPeriodicWith 4 := by
  have hconn : (completeBipartiteGraph (Fin 1) (Fin 1)).Connected :=
    connected_completeBipartiteGraph
  have hper2 : (completeBipartiteGraph (Fin 1) (Fin 1)).IsGroverPeriodicWith 2 :=
    Connected.isGroverPeriodicWith_two_of_card_eq_two hconn (by simp)
  exact ⟨hconn, isRegularOfDegree_completeBipartiteGraph_fin 1, hper2,
    fun hper4 ↦ absurd (hper2.unique hper4) (by decide)⟩

/-- Cubic graph witness and `Odd l` sharpness counterexample: `K_{3,3}` is connected, `3`-regular,
bipartite, and `4`-periodic (`2 * 2`), yet neither isomorphic to `cycleGraph 4` nor satisfies
`3 ∣ 2`. -/
theorem completeBipartiteGraph_fin_three_witness
    [DecidableRel (completeBipartiteGraph (Fin 3) (Fin 3)).Adj] :
    (completeBipartiteGraph (Fin 3) (Fin 3)).Connected ∧
      (completeBipartiteGraph (Fin 3) (Fin 3)).IsRegularOfDegree 3 ∧
      (completeBipartiteGraph (Fin 3) (Fin 3)).IsBipartite ∧
      (completeBipartiteGraph (Fin 3) (Fin 3)).IsGroverPeriodicWith (2 * 2) ∧
      ¬ Nonempty (completeBipartiteGraph (Fin 3) (Fin 3) ≃g cycleGraph 4) ∧
      ¬ 3 ∣ 2 := by
  refine ⟨connected_completeBipartiteGraph, isRegularOfDegree_completeBipartiteGraph_fin 3,
    IsBipartite.completeBipartiteGraph (Fin 3) (Fin 3),
    isGroverPeriodicWith_completeBipartiteGraph_four (by decide), ?_, by decide⟩
  rintro ⟨e⟩; have hcard := Fintype.card_congr e.toEquiv; simp at hcard

/-- At `l = 2` (even), a connected `3`-regular graph with minimal Grover period `2 * 2` exists
(witnessed by `K_{3,3}`), showing `Odd l` is essential for `ExistsTwoMulPeriodicCubicGraph l`. -/
theorem existsTwoMulPeriodicCubicGraph_two : ExistsTwoMulPeriodicCubicGraph 2 := by
  let dec : DecidableRel (completeBipartiteGraph (Fin 3) (Fin 3)).Adj :=
    fun u v ↦ inferInstanceAs (Decidable (u.isLeft ∧ v.isRight ∨ u.isRight ∧ v.isLeft))
  obtain ⟨hconn, hreg, _, hper, -⟩ := @completeBipartiteGraph_fin_three_witness dec
  exact ⟨Fin 3 ⊕ Fin 3, inferInstance, inferInstance, completeBipartiteGraph (Fin 3) (Fin 3),
    dec, hconn, hreg, hper⟩

/-- Non-regular `4`-periodic witness: `K_{1,2}` is connected and `4`-periodic yet non-regular. -/
theorem completeBipartiteGraph_fin_one_two_witness
    [DecidableRel (completeBipartiteGraph (Fin 1) (Fin 2)).Adj] :
    (completeBipartiteGraph (Fin 1) (Fin 2)).Connected ∧
      ¬ (∃ k, (completeBipartiteGraph (Fin 1) (Fin 2)).IsRegularOfDegree k) ∧
      (completeBipartiteGraph (Fin 1) (Fin 2)).IsGroverPeriodicWith 4 := by
  refine ⟨connected_completeBipartiteGraph, ?_,
    isGroverPeriodicWith_completeBipartiteGraph_four (by decide)⟩
  rintro ⟨k, hk⟩
  have hl := hk.degree_eq (.inl 0); have hr := hk.degree_eq (.inr 0)
  rw [degree_completeBipartiteGraph_inl, Fintype.card_fin] at hl
  rw [degree_completeBipartiteGraph_inr, Fintype.card_fin] at hr
  omega

/-- Minimal-period sharpness witness (`K₃ = cycleGraph 3`): `K₃` is connected, `2`-regular, and
satisfies `(cycleGraph 3).groverMatrix ^ 6 = 1`, yet is neither `6`-periodic nor isomorphic to
`cycleGraph 6`. -/
theorem cycleGraph_three_pow_six_sharpness :
    (cycleGraph 3).Connected ∧
      (cycleGraph 3).IsRegularOfDegree 2 ∧
      (cycleGraph 3).groverMatrix ^ 6 = 1 ∧
      ¬ (cycleGraph 3).IsGroverPeriodicWith 6 ∧
      ¬ Nonempty (cycleGraph 3 ≃g cycleGraph 6) := by
  have hper3 : (cycleGraph 3).IsGroverPeriodicWith 3 := isGroverPeriodicWith_cycleGraph (by decide)
  refine ⟨connected_cycleGraph_add_one, fun _ ↦ cycleGraph_degree_three_le, ?_, ?_, ?_⟩
  · rw [show (6 : ℕ) = 3 * 2 by decide, pow_mul, hper3.pow_eq_one, one_pow]
  · intro hper6; have heq := hper3.unique hper6; omega
  · rintro ⟨e⟩; have hcard := Fintype.card_congr e.toEquiv; simp at hcard

/-- Minimal-period sharpness witness (`K₂ = cycleGraph 2`): for every `2 ≤ l`, `K₂` is connected,
`1`-regular, and satisfies `(cycleGraph 2).groverMatrix ^ (2 * l) = 1`, yet is neither
`(2 * l)`-periodic nor isomorphic to `cycleGraph (2 * l)`. -/
theorem cycleGraph_two_pow_two_mul_sharpness {l : ℕ} (hl : 2 ≤ l) :
    (cycleGraph 2).Connected ∧
      (cycleGraph 2).IsRegularOfDegree 1 ∧
      (cycleGraph 2).groverMatrix ^ (2 * l) = 1 ∧
      ¬ (cycleGraph 2).IsGroverPeriodicWith (2 * l) ∧
      ¬ Nonempty (cycleGraph 2 ≃g cycleGraph (2 * l)) := by
  have hconn : (cycleGraph 2).Connected := connected_cycleGraph_add_one
  have hreg1 : (cycleGraph 2).IsRegularOfDegree 1 :=
    Connected.isRegularOfDegree_one_of_card_eq_two hconn (Fintype.card_fin 2)
  have hper2 : (cycleGraph 2).IsGroverPeriodicWith 2 := isGroverPeriodicWith_cycleGraph_two
  refine ⟨hconn, hreg1, ?_, ?_, ?_⟩
  · rw [pow_mul, hper2.pow_eq_one, one_pow]
  · intro hper; have heq := hper2.unique hper; omega
  · rintro ⟨e⟩; have hcard := Fintype.card_congr e.toEquiv; simp only [Fintype.card_fin] at hcard
    omega

end CompleteBipartitePeriodicity

/-! ### 4. Non-Regular `6`-Periodic Witness (`pathGraph 4`) — Sharpness of Regularity -/

section PathGraphFourWitness

private lemma degree_pathGraph_four (i : Fin 4) :
    (pathGraph 4).degree i = if i = 0 ∨ i = 3 then 1 else 2 := by
  rw [← card_neighborFinset_eq_degree]
  fin_cases i <;> decide

/-- `pathGraph 4` is not regular (`degree 0 = 1 ≠ 2 = degree 1`). -/
theorem not_isRegular_pathGraph_four : ¬ ∃ k, (pathGraph 4).IsRegularOfDegree k := by
  rintro ⟨k, hk⟩
  have h0 := hk.degree_eq 0; have h1 := hk.degree_eq 1
  rw [degree_pathGraph_four] at h0 h1; norm_num at h0 h1; omega

/-- Exact characteristic polynomial of `(pathGraph 4).symNormAdjMatrix`:
`(X - 1) * (X + 1) * (X - C (1 / 2)) * (X + C (1 / 2))`. -/
theorem charpoly_symNormAdjMatrix_pathGraph_four :
    (pathGraph 4).symNormAdjMatrix.charpoly =
      (Polynomial.X - 1) * (Polynomial.X + 1) *
        (Polynomial.X - Polynomial.C (1 / 2 : ℝ)) * (Polynomial.X + Polynomial.C (1 / 2 : ℝ)) := by
  let G := pathGraph 4
  let c : Fin 4 → Fin 4 → ℝ := fun k ↦
    match k with
    | 0 => ![1, 1, 1, 1]
    | 1 => ![1, -1, 1, -1]
    | 2 => ![2, 1, -1, -2]
    | 3 => ![2, -1, -1, 2]
  let μ : Fin 4 → ℝ := fun k ↦
    match k with
    | 0 => 1
    | 1 => -1
    | 2 => 1 / 2
    | 3 => -1 / 2
  let s : Fin 4 → ℝ := fun i ↦ Real.sqrt (G.degree i)
  have hs_pos : ∀ i : Fin 4, 0 < s i := fun i ↦ by
    dsimp only [s]; rw [degree_pathGraph_four]; fin_cases i <;> norm_num
  let u : Fin 4 → (Fin 4 → ℝ) := fun k i ↦ s i * c k i
  have hlin : LinearIndependent ℝ u := by
    rw [Fintype.linearIndependent_iff]
    intro a ha k
    have hcoord (i : Fin 4) : ∑ k' : Fin 4, a k' * c k' i = 0 := by
      have hi := congrFun ha i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, u] at hi
      have hfactor : s i * ∑ k' : Fin 4, a k' * c k' i = 0 := by
        calc s i * ∑ k' : Fin 4, a k' * c k' i
            = ∑ k' : Fin 4, a k' * (s i * c k' i) := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
          _ = 0 := hi
      exact (mul_eq_zero.mp hfactor).resolve_left (hs_pos i).ne'
    have h0 := hcoord 0; have h1 := hcoord 1; have h2 := hcoord 2; have h3 := hcoord 3
    simp only [Fin.sum_univ_four, c, Fin.isValue] at h0 h1 h2 h3
    norm_num at h0 h1 h2 h3
    have ha0 : a 0 = 0 := by linarith
    have ha1 : a 1 = 0 := by linarith
    have ha2 : a 2 = 0 := by linarith
    have ha3 : a 3 = 0 := by linarith
    fin_cases k <;> assumption
  let B : Module.Basis (Fin 4) ℝ (Fin 4 → ℝ) :=
    basisOfLinearIndependentOfCardEqFinrank hlin (Module.finrank_fin_fun ℝ).symm
  have hB : ⇑B = u := coe_basisOfLinearIndependentOfCardEqFinrank hlin _
  have heig : ∀ k : Fin 4, Matrix.toLin' G.symNormAdjMatrix (B k) = μ k • B k := by
    intro k
    rw [hB]
    ext i
    simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, u]
    have hterm (j : Fin 4) :
        G.symNormAdjMatrix i j * (s j * c k j) =
          (if G.Adj i j then (s i)⁻¹ * c k j else 0) := by
      by_cases hij : G.Adj i j
      · simp only [hij, ↓reduceIte, symNormAdjMatrix_apply]
        change (s i * s j)⁻¹ * (s j * c k j) = (s i)⁻¹ * c k j
        rw [mul_inv, mul_assoc, ← mul_assoc (s j)⁻¹, inv_mul_cancel₀ (hs_pos j).ne', one_mul]
      · simp [hij, symNormAdjMatrix_apply]
    simp_rw [hterm]
    have hs_eq : ∀ i : Fin 4, s i = if i = 0 ∨ i = 3 then 1 else Real.sqrt 2 := fun i ↦ by
      dsimp only [s]; rw [degree_pathGraph_four]; split_ifs <;> norm_num
    have hrt : (Real.sqrt 2)⁻¹ = Real.sqrt 2 / 2 := by
      rw [inv_eq_one_div, div_eq_iff (Real.sqrt_ne_zero'.mpr (by norm_num))]
      linarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    rw [Fin.sum_univ_four]
    simp_rw [hs_eq]
    ((fin_cases i <;> fin_cases k) <;>
      (dsimp only [G, c, μ]; simp_rw [pathGraph_adj]; norm_num [Fin.isValue, hrt])) <;> ring
  have htoMat : LinearMap.toMatrix B B (Matrix.toLin' G.symNormAdjMatrix) = Matrix.diagonal μ := by
    ext i j
    rw [LinearMap.toMatrix_apply, heig j, map_smul, B.repr_self, Finsupp.smul_single,
      smul_eq_mul, mul_one, Finsupp.single_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  rw [← Matrix.charpoly_toLin', ← LinearMap.charpoly_toMatrix (Matrix.toLin' G.symNormAdjMatrix) B,
    htoMat, Matrix.charpoly_diagonal, Fin.prod_univ_four]
  dsimp only [μ]
  simp only [map_one, map_neg, sub_neg_eq_add]
  rw [show (Polynomial.C (-1 / 2 : ℝ)) = -Polynomial.C (1 / 2 : ℝ) by rw [← map_neg]; norm_num]
  ring

/-- `pathGraph 4` has minimal Grover period `6`. -/
theorem isGroverPeriodicWith_pathGraph_four : (pathGraph 4).IsGroverPeriodicWith 6 := by
  let G := pathGraph 4
  have hconn : G.Connected := connected_pathGraph.mpr (by decide)
  have h2 : 2 ≤ Fintype.card (Fin 4) := by decide
  have hroots : G.symNormAdjMatrix.charpoly.roots = {(1 : ℝ), -1, 1 / 2, -1 / 2} := by
    rw [charpoly_symNormAdjMatrix_pathGraph_four]
    have hne : ∀ a : ℝ, (Polynomial.X - Polynomial.C a) ≠ 0 := Polynomial.X_sub_C_ne_zero
    have hX1 : (Polynomial.X - (1 : ℝ[X])) = Polynomial.X - Polynomial.C 1 := by simp
    have hXp1 : (Polynomial.X + (1 : ℝ[X])) = Polynomial.X - Polynomial.C (-1 : ℝ) := by
      simp [sub_neg_eq_add]
    have hXp2 : (Polynomial.X + Polynomial.C (1 / 2 : ℝ)) =
        Polynomial.X - Polynomial.C (-1 / 2 : ℝ) := by
      rw [← sub_neg_eq_add, ← map_neg]; norm_num
    rw [hX1, hXp1, hXp2,
      Polynomial.roots_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero (hne _) (hne _)) (hne _))
        (hne _)),
      Polynomial.roots_mul (mul_ne_zero (mul_ne_zero (hne _) (hne _)) (hne _)),
      Polynomial.roots_mul (mul_ne_zero (hne _) (hne _)),
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C,
      Polynomial.roots_X_sub_C]
    simp [Multiset.insert_eq_cons]
  have hexp6 : ∀ z : ℤ,
      Complex.exp ((z : ℂ) * Complex.I * ↑(Real.pi / 3)) ^ 6 = 1 := fun z ↦ by
    rw [← Complex.exp_nat_mul, show (6 : ℕ) * ((z : ℂ) * Complex.I * ↑(Real.pi / 3)) =
        z * (2 * ↑Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_int_mul_two_pi_mul_I]
  have hpow6 : G.groverMatrix ^ 6 = 1 := by
    rw [G.groverMatrix_pow_eq_one_iff_forall_roots 6]
    intro z hz
    rw [hconn.roots_charpoly_groverMatrix h2, Multiset.mem_add, Multiset.mem_add,
      Multiset.mem_bind] at hz
    rcases hz with (⟨t, ht, hzt⟩ | hz1) | hzn1
    · rw [hroots] at ht
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · rw [groverOrbitMultiset_one, Multiset.mem_singleton] at hzt; rw [hzt, one_pow]
      · rw [groverOrbitMultiset_neg_one, Multiset.mem_singleton] at hzt; rw [hzt]; norm_num
      · rw [mem_groverOrbitMultiset_iff,
          show (1 / 2 : ℝ) = Real.cos (Real.pi / 3) from Real.cos_pi_div_three.symm,
          Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])] at hzt
        rcases hzt with rfl | rfl
        · simpa using hexp6 1
        · simpa [neg_mul] using hexp6 (-1)
      · rw [mem_groverOrbitMultiset_iff,
          show (-1 / 2 : ℝ) = Real.cos (2 * Real.pi / 3) by
            rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
              Real.cos_pi_div_three]; ring,
          Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])] at hzt
        rcases hzt with rfl | rfl
        · rw [show Complex.I * ↑(2 * Real.pi / 3) =
            ((2 : ℤ) : ℂ) * Complex.I * ↑(Real.pi / 3) by push_cast; ring]; exact hexp6 2
        · rw [show -Complex.I * ↑(2 * Real.pi / 3) =
            ((-2 : ℤ) : ℂ) * Complex.I * ↑(Real.pi / 3) by push_cast; ring]; exact hexp6 (-2)
    · rw [(Multiset.mem_replicate.mp hz1).2, one_pow]
    · rw [(Multiset.mem_replicate.mp hzn1).2]; norm_num
  have hmem_half : (1 / 2 : ℝ) ∈ G.symNormAdjMatrix.charpoly.roots := by rw [hroots]; simp
  have hzeta_mem : Complex.exp (Complex.I * ↑(Real.pi / 3)) ∈ G.groverMatrix.charpoly.roots := by
    have h := hconn.exp_I_mul_arccos_mem_roots_charpoly_groverMatrix h2 hmem_half
    rwa [show (1 / 2 : ℝ) = Real.cos (Real.pi / 3) from Real.cos_pi_div_three.symm,
      Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])] at h
  refine ⟨by decide, hpow6, fun t ht hpowt ↦ ?_⟩
  have hz := (G.groverMatrix_pow_eq_one_iff_forall_roots t).mp hpowt _ hzeta_mem
  rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff] at hz
  obtain ⟨k, hk⟩ := hz
  have him := congrArg Complex.im hk
  rw [show (t : ℂ) * (Complex.I * ↑(Real.pi / 3)) =
      (((t : ℝ) * (Real.pi / 3) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    show (k : ℂ) * (2 * ↑Real.pi * Complex.I) =
      ((2 * Real.pi * k : ℝ) : ℂ) * Complex.I by push_cast; ring] at him
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_one, mul_zero] at him
  have htk : (t : ℤ) = 6 * k := by
    refine Int.cast_injective (α := ℝ) ?_; push_cast
    exact mul_right_cancel₀ Real.pi_pos.ne' (by linarith)
  exact Nat.le_of_dvd ht (Int.natCast_dvd_natCast.mp ⟨k, htk⟩)

/-- Sharpness witness for regularity in both `PeriodSix` and `MainTheorem`: `pathGraph 4` is
connected and has minimal Grover period `6 = 2 * 3` (`Odd 3`), yet is non-regular and not
isomorphic to `cycleGraph 6`. -/
theorem not_regular_pathGraph_four_witness :
    (pathGraph 4).Connected ∧
      (pathGraph 4).IsGroverPeriodicWith (2 * 3) ∧
      ¬ (∃ k, (pathGraph 4).IsRegularOfDegree k) ∧
      ¬ Nonempty (pathGraph 4 ≃g cycleGraph 6) := by
  refine ⟨connected_pathGraph.mpr (by decide), isGroverPeriodicWith_pathGraph_four,
    not_isRegular_pathGraph_four, ?_⟩
  rintro ⟨e⟩; have hcard := Fintype.card_congr e.toEquiv; simp at hcard

end PathGraphFourWitness

end SimpleGraph

end Papers.arxiv_2307_13227
