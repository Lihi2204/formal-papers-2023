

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

public import Papers.arxiv_2307_13227.Preliminaries

/-!
# Classification of 6-Periodic Connected Regular Graphs (arXiv:2307.13227)

Formalizes Section 3 of Kubota, Sekido, and Yoshino (*Regular graphs to induce
even periodic Grover walks*, arXiv:2307.13227, `main.tex`), proving
under standard Lean axioms that every connected regular finite graph with minimal Grover period `6`
is isomorphic
to `cycleGraph 6`.

## Main declarations

- `IsRegularOfDegree.mul_ratCast_mem_range_intCast_of_mem_roots_symNormAdjMatrix`
- `Connected.nonempty_iso_cycleGraph_six_of_isRegularOfDegree_period_six`
- `Connected.nonempty_iso_cycleGraph_six_of_isRegular_of_isGroverPeriodicWith_six`

## Source correspondence

Corresponds to Section 3 (`$6$-periodic regular graphs`) of
`main.tex`:
- Section 3 Theorem (`main.tex` lines 315–317):
  `Connected.nonempty_iso_cycleGraph_six_of_isRegular_of_isGroverPeriodicWith_six`
  (via `Connected.nonempty_iso_cycleGraph_six_of_isRegularOfDegree_period_six`
  and `IsRegularOfDegree.mul_ratCast_mem_range_intCast_of_mem_roots_symNormAdjMatrix`).
-/

@[expose] public section

open Finset Matrix Polynomial

namespace Papers.arxiv_2307_13227

namespace SimpleGraph

open _root_.SimpleGraph

section PeriodSixHelpers

private lemma cyclotomicCos_six_zero : Complex.cyclotomicCos 6 0 = 1 :=
  Complex.cyclotomicCos_zero_right 6

private lemma cyclotomicCos_six_one : Complex.cyclotomicCos 6 1 = 1 / 2 := by
  rw [Complex.cyclotomicCos_def]
  rw [show 2 * Real.pi * ((1 : ℤ) : ℝ) / (6 : ℕ) = Real.pi / 3 by norm_num; ring,
    Real.cos_pi_div_three]

private lemma cyclotomicCos_six_two : Complex.cyclotomicCos 6 2 = -1 / 2 := by
  have h := Complex.cyclotomicCos_two_mul_sub_nat (l := 3) (j := 1) (by decide) (by decide)
  norm_num [cyclotomicCos_six_one] at h ⊢
  linarith

private lemma cyclotomicCos_six_three : Complex.cyclotomicCos 6 3 = -1 := by
  have h := Complex.cyclotomicCos_two_mul_sub_nat (l := 3) (j := 0) (by decide) (by decide)
  norm_num [cyclotomicCos_six_zero] at h ⊢
  exact h

end PeriodSixHelpers

section PeriodSixClassification

/-- For any `k`-regular finite graph `G` (`0 < k`), every rational root `(q : ℝ)` of
`G.symNormAdjMatrix.charpoly` satisfies `(k : ℚ) * q = z` for some `z : ℤ`. -/
theorem IsRegularOfDegree.mul_ratCast_mem_range_intCast_of_mem_roots_symNormAdjMatrix
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (hreg : G.IsRegularOfDegree k) (hk : 0 < k) {q : ℚ}
    (hq : (q : ℝ) ∈ G.symNormAdjMatrix.charpoly.roots) : ∃ z : ℤ, (k : ℚ) * q = z := by
  have hk_ne : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  rw [G.charpoly_symNormAdjMatrix_of_regular hreg] at hq
  have hne : (((k : ℚ)⁻¹ • G.adjMatrix ℚ).charpoly.map (algebraMap ℚ ℝ)) ≠ 0 :=
    ((Matrix.charpoly_monic _).map (algebraMap ℚ ℝ)).ne_zero
  have hrootR :
      (((k : ℚ)⁻¹ • G.adjMatrix ℚ).charpoly.map (algebraMap ℚ ℝ)).IsRoot (algebraMap ℚ ℝ q) := by
    simpa [Polynomial.mem_roots hne] using hq
  have hrootQ : ((k : ℚ)⁻¹ • G.adjMatrix ℚ).charpoly.IsRoot q :=
    (Polynomial.isRoot_map_iff (algebraMap ℚ ℝ).injective).mp hrootR
  have hdet0 : (Matrix.scalar V q - (k : ℚ)⁻¹ • G.adjMatrix ℚ).det = 0 := by
    rw [← Matrix.eval_charpoly]
    exact hrootQ
  have hmat :
      (k : ℚ) • (Matrix.scalar V q - (k : ℚ)⁻¹ • G.adjMatrix ℚ) =
        Matrix.scalar V ((k : ℚ) * q) - G.adjMatrix ℚ := by
    ext u v
    by_cases huv : u = v <;> simp [huv, hk_ne]
  have hdetK : (Matrix.scalar V ((k : ℚ) * q) - G.adjMatrix ℚ).det = 0 := by
    rw [← hmat, Matrix.det_smul, hdet0, mul_zero]
  have hevalQ : (G.adjMatrix ℚ).charpoly.eval ((k : ℚ) * q) = 0 := by
    rw [Matrix.eval_charpoly]
    exact hdetK
  have hadj_map : G.adjMatrix ℚ = (G.adjMatrix ℤ).map (algebraMap ℤ ℚ) := by
    ext u v
    by_cases huv : G.Adj u v <;> simp [huv]
  have haeval : (G.adjMatrix ℤ).charpoly.aeval ((k : ℚ) * q) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, ← Matrix.charpoly_map, ← hadj_map]
    exact hevalQ
  obtain ⟨z, hz, -⟩ := exists_integer_of_is_root_of_monic (Matrix.charpoly_monic _) haeval
  exact ⟨z, by simpa using hz⟩

/-- Every connected `k`-regular finite graph with minimal Grover period `6` is isomorphic to
`cycleGraph 6`. -/
theorem Connected.nonempty_iso_cycleGraph_six_of_isRegularOfDegree_period_six
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) {k : ℕ} (hreg : G.IsRegularOfDegree k)
    (hper : G.IsGroverPeriodicWith 6) : Nonempty (G ≃g cycleGraph 6) := by
  have hk2 : 2 ≤ k :=
    Connected.two_le_degree_of_isGroverPeriodicWith_of_two_lt hconn hreg hper (by decide)
  have h2 : 2 ≤ Fintype.card V :=
    Connected.two_le_card_of_isGroverPeriodicWith_two_mul hconn (l := 3) hper
  obtain ⟨a, ha0, ha3, -, ha_count, -, ha_sum, ha_cos⟩ :=
    Connected.exists_cosine_spectrum_of_isGroverPeriodicWith hconn (l := 3) (by simpa using hper)
  have hcard : Fintype.card V = a 0 + a 1 + a 2 + a 3 := by
    have h := ha_sum.symm
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at h
    exact h
  have ha_cos_eq :
      (a 0 : ℝ) * 1 + (a 1 : ℝ) * (1 / 2) + (a 2 : ℝ) * (-1 / 2) + (a 3 : ℝ) * (-1) = 0 := by
    have h := ha_cos
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      show 2 * 3 = 6 from rfl] at h
    simpa [cyclotomicCos_six_zero, cyclotomicCos_six_one, cyclotomicCos_six_two,
      cyclotomicCos_six_three] using h
  have ha2_int : (a 2 : ℤ) = 2 + (a 1 : ℤ) - 2 * (a 3 : ℤ) := by
    refine Int.cast_injective (α := ℝ) ?_
    have ha0R : (a 0 : ℝ) = 1 := by exact_mod_cast ha0
    push_cast
    linarith
  by_cases ha1 : a 1 = 0
  · rcases (by omega : a 3 = 0 ∨ a 3 = 1) with ha3_0 | ha3_1
    · have hcard3 : Fintype.card V = 3 := by omega
      obtain ⟨v₀⟩ := hconn.nonempty
      have hdeg_lt := G.degree_lt_card_verts v₀
      rw [hreg.degree_eq v₀, hcard3] at hdeg_lt
      have hk_eq : k = 2 := by omega
      subst hk_eq
      obtain ⟨-, ⟨e⟩⟩ :=
        Connected.nonempty_iso_cycleGraph_of_two_regular_of_isGroverPeriodicWith hconn hreg hper
      have hcard_eq := Fintype.card_congr e.toEquiv
      rw [hcard3, Fintype.card_fin] at hcard_eq
      omega
    · have hcard2 : Fintype.card V = 2 := by omega
      have hper2 := Connected.isGroverPeriodicWith_two_of_card_eq_two hconn hcard2
      exact absurd (hper.unique hper2) (by decide)
  · have hcount1 : G.symNormAdjMatrix.charpoly.roots.count ((1 / 2 : ℚ) : ℝ) = a 1 := by
      have h := (ha_count 1 (by decide)).symm
      norm_num [cyclotomicCos_six_one] at h ⊢
      exact h
    have hmem_half : ((1 / 2 : ℚ) : ℝ) ∈ G.symNormAdjMatrix.charpoly.roots :=
      Multiset.count_pos.mp (by omega)
    obtain ⟨z, hz⟩ :=
      IsRegularOfDegree.mul_ratCast_mem_range_intCast_of_mem_roots_symNormAdjMatrix
        hreg (by omega) hmem_half
    have hk_even : (k : ℤ) = 2 * z := by
      refine Int.cast_injective (α := ℚ) ?_
      push_cast
      linarith
    have hsq := Connected.sum_count_cyclotomicCos_mul_sq_of_regular hconn h2 hreg (by omega)
      (l := 3) (by decide) (by simpa using hper.pow_eq_one)
    have hc0 : G.symNormAdjMatrix.charpoly.roots.count (Complex.cyclotomicCos 6 0) = a 0 :=
      (ha_count 0 (by decide)).symm
    have hc1 : G.symNormAdjMatrix.charpoly.roots.count (Complex.cyclotomicCos 6 1) = a 1 :=
      (ha_count 1 (by decide)).symm
    have hc2 : G.symNormAdjMatrix.charpoly.roots.count (Complex.cyclotomicCos 6 2) = a 2 :=
      (ha_count 2 (by decide)).symm
    have hc3 : G.symNormAdjMatrix.charpoly.roots.count (Complex.cyclotomicCos 6 3) = a 3 :=
      (ha_count 3 (by decide)).symm
    have hsq_eq :
        (a 0 : ℝ) * 1 ^ 2 + (a 1 : ℝ) * (1 / 2) ^ 2 +
          (a 2 : ℝ) * (-1 / 2) ^ 2 + (a 3 : ℝ) * (-1) ^ 2 =
          (Fintype.card V : ℝ) / (k : ℝ) := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        show 2 * 3 = 6 from rfl, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at hsq
      rw [hc0, hc1, hc2, hc3, cyclotomicCos_six_zero, cyclotomicCos_six_one,
        cyclotomicCos_six_two, cyclotomicCos_six_three] at hsq
      exact hsq
    have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hmul_k :
        (k : ℝ) * ((a 0 : ℝ) * 1 ^ 2 + (a 1 : ℝ) * (1 / 2) ^ 2 +
            (a 2 : ℝ) * (-1 / 2) ^ 2 + (a 3 : ℝ) * (-1) ^ 2) =
          (Fintype.card V : ℝ) := by
      rw [hsq_eq, mul_div_cancel₀ _ hkR]
    have hquad_int :
        (k : ℤ) * (4 + (a 1 : ℤ) + (a 2 : ℤ) + 4 * (a 3 : ℤ)) =
          4 * (1 + (a 1 : ℤ) + (a 2 : ℤ) + (a 3 : ℤ)) := by
      refine Int.cast_injective (α := ℝ) ?_
      have hcardR : (Fintype.card V : ℝ) = (a 0 : ℝ) + (a 1 : ℝ) + (a 2 : ℝ) + (a 3 : ℝ) := by
        exact_mod_cast hcard
      have ha0R : (a 0 : ℝ) = 1 := by exact_mod_cast ha0
      push_cast
      rw [hcardR, ha0R] at hmul_k
      linear_combination 4 * hmul_k
    rw [ha2_int] at hquad_int
    have hrel2 :
        2 * ((k : ℤ) * (3 + (a 1 : ℤ) + (a 3 : ℤ))) =
          2 * (2 * (3 + 2 * (a 1 : ℤ) - (a 3 : ℤ))) := by
      linear_combination hquad_int
    have hrel : (k : ℤ) * (3 + (a 1 : ℤ) + (a 3 : ℤ)) = 2 * (3 + 2 * (a 1 : ℤ) - (a 3 : ℤ)) := by
      omega
    have hk_eq : k = 2 := by
      by_contra hne
      have hk4 : (4 : ℤ) ≤ k := by omega
      have ha1_nn : (0 : ℤ) ≤ a 1 := Int.natCast_nonneg _
      have ha3_nn : (0 : ℤ) ≤ a 3 := Int.natCast_nonneg _
      nlinarith
    subst hk_eq
    exact (Connected.nonempty_iso_cycleGraph_of_two_regular_of_isGroverPeriodicWith
      hconn hreg hper).2

/-- Every connected regular finite graph with minimal Grover period `6` is isomorphic to
`cycleGraph 6`. -/
theorem Connected.nonempty_iso_cycleGraph_six_of_isRegular_of_isGroverPeriodicWith_six
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hreg : ∃ k, G.IsRegularOfDegree k)
    (hper : G.IsGroverPeriodicWith 6) : Nonempty (G ≃g cycleGraph 6) := by
  obtain ⟨k, hk⟩ := hreg
  exact Connected.nonempty_iso_cycleGraph_six_of_isRegularOfDegree_period_six hconn hk hper

end PeriodSixClassification

end SimpleGraph

end Papers.arxiv_2307_13227
