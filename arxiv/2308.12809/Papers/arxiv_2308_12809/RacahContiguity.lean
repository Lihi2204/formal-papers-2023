module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Crampé, Julien Gaboriaud, Loïc
   Poulain d’Andecy, Luc Vinet, "Matrix elements of SO(3) in sl3 representations as bispectral
   multivariate functions", arXiv:2308.12809, https://arxiv.org/abs/2308.12809, DOI:
   https://doi.org/10.1063/5.0173787. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_12809.Defs

/-!
# Hypergeometric and Racah Contiguity Identities (`arXiv:2308.12809v2`, Section 5)

This module proves the hypergeometric and univariate Racah polynomial identities used in Section 5
of Crampé–Gaboriaud–Poulain d'Andecy–Vinet (`rotation-su3_v2.tex`, lines 694–927) and for the
explicit inverse formula (`eq:ttaui`, lines 1003–1008):

* Self-duality of `racahTilde` under `n ↔ x` (`racahTilde_swap_nx`) and its Gelfand–Tsetlin
  parameter specialization (`racahTilde_gt_symm`),
* Counterexample to the printed sign in the footnote `₄F₃` contiguity relation (lines 841–845)
  (`footnote_4F3_contiguity_paper_counterexample`) and the corrected terminating `₄F₃` contiguity
  identity (`footnote_4F3_contiguity`),
* Four-term Racah contiguity relation `eq:quatre_racah` (`racahTilde_four_term_contiguity`,
  lines 848–856),
* Wilson's Racah contiguity relation `(4.13)` (`racahTilde_wilson_4_13`, lines 812–820) including
  the boundary case `n = -γ` arising at Gelfand–Tsetlin pattern boundaries,
* Terminating Chu–Vandermonde (`terminating_2F1_chuVandermonde`), Thomae's terminating `₃F₂(1)`
  transformation (`terminating_3F2_thomae`, lines 915–917), Pfaff–Saalschütz
  (`terminating_3F2_pfaffSaalschutz`), boundary vanishing lemmas for `racahTilde`, and the
  symmetric-representation evaluation (`eq:int2`, lines 910–925).
-/

namespace Papers.arxiv_2308_12809

open scoped BigOperators
open Finset Hypergeometric

public section
noncomputable section

/-! ### Pochhammer and `generalizedCoeff` Helpers -/

private theorem ascPochhammer_eval_succ_left {R : Type*} [CommSemiring R] (n : ℕ) (a : R) :
    (ascPochhammer R (n + 1)).eval a = a * (ascPochhammer R n).eval (a + 1) := by
  rw [ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]

private theorem ascPochhammer_eval_succ_right {R : Type*} [CommSemiring R] (n : ℕ) (a : R) :
    (ascPochhammer R (n + 1)).eval a = (ascPochhammer R n).eval a * (a + n) := by
  rw [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_natCast]

private theorem ascPochhammer_eval_add {R : Type*} [CommSemiring R] (m n : ℕ) (a : R) :
    (ascPochhammer R (m + n)).eval a =
      (ascPochhammer R m).eval a * (ascPochhammer R n).eval (a + m) := by
  rw [← ascPochhammer_mul, Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_natCast]

private theorem ascPochhammer_eval_one_sub_sub_nat {R : Type*} [CommRing R] (n : ℕ) (a : R) :
    (ascPochhammer R n).eval (1 - a - n) = (-1 : R) ^ n * (ascPochhammer R n).eval a := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_eval_succ_left, ascPochhammer_eval_succ_right]
    have h1 : 1 - a - ((n + 1 : ℕ) : R) + 1 = 1 - a - (n : R) := by push_cast; ring
    rw [h1, ih a]; push_cast; ring

private theorem ascPochhammer_eval_ne_zero_of_le {R : Type*} [CommSemiring R] {m n : ℕ} {a : R}
    (hmn : m ≤ n) (hn : (ascPochhammer R n).eval a ≠ 0) :
    (ascPochhammer R m).eval a ≠ 0 := by
  intro hm; apply hn; rw [← Nat.add_sub_of_le hmn, ascPochhammer_eval_add, hm, zero_mul]

private theorem ascPochhammer_eval_shift_ne_zero_of_le {R : Type*} [CommSemiring R] {m n : ℕ}
    {a : R} (hmn : m ≤ n) (hn : (ascPochhammer R n).eval a ≠ 0) :
    (ascPochhammer R (n - m)).eval (a + m) ≠ 0 := by
  intro h; apply hn; rw [← Nat.add_sub_of_le hmn, ascPochhammer_eval_add, h, mul_zero]

private theorem ascPochhammer_eval_ne_zero_of_pos {a : ℝ} (ha : 0 < a) (n : ℕ) :
    (ascPochhammer ℝ n).eval a ≠ 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_eval_succ_right]
    exact mul_ne_zero ih (by linarith [Nat.cast_nonneg (α := ℝ) n])

/-- If `(n : ℝ) ≤ -b`, every factor `b + j` (`0 ≤ j < n`) is negative, so `(b)_n ≠ 0`. -/
theorem ascPochhammer_eval_ne_zero_of_le_neg {n : ℕ} {b : ℝ} (hb : (n : ℝ) ≤ -b) :
    (ascPochhammer ℝ n).eval b ≠ 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_eval_succ_right]
    push_cast at hb
    exact mul_ne_zero (ih (by linarith)) (by linarith)

private theorem ascPochhammer_eval_neg_natCast_eq_zero_of_lt {R : Type*} [CommRing R] {m n : ℕ}
    (hmn : m < n) : (ascPochhammer R n).eval (-(m : R)) = 0 := by
  have h : m + 1 ≤ n := hmn
  rw [← Nat.add_sub_of_le h, ascPochhammer_eval_add, ascPochhammer_eval_succ_right]; simp

private theorem ascPochhammer_eval_neg_natCast_div_factorial {K : Type*} [Field K] [CharZero K]
    (m k : ℕ) :
    (ascPochhammer K k).eval (-(m : K)) / (k.factorial : K) = (-1 : K) ^ k * (m.choose k : K) := by
  induction k generalizing m with
  | zero => simp
  | succ k ih =>
    cases m with
    | zero =>
      rw [Nat.cast_zero, neg_zero, ascPochhammer_eval_zero,
        ite_eq_right_iff.mpr (fun h => absurd h (Nat.succ_ne_zero k)), zero_div,
        Nat.choose_zero_succ, Nat.cast_zero, mul_zero]
    | succ m =>
      rw [ascPochhammer_eval_succ_left]
      have h1 : -((m + 1 : ℕ) : K) + 1 = -(m : K) := by push_cast; ring
      have hfac : ((k + 1).factorial : K) = ((k + 1 : ℕ) : K) * (k.factorial : K) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hch : ((m + 1 : ℕ) : K) * (m.choose k : K) =
          ((k + 1 : ℕ) : K) * ((m + 1).choose (k + 1) : K) := by
        exact_mod_cast (Nat.add_one_mul_choose_eq m k).trans (mul_comm _ _)
      have hk1 : ((k + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      have hfk : (k.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      rw [h1, hfac, mul_div_mul_comm, ih m, pow_succ]
      rw [div_mul_eq_mul_div, div_eq_iff hk1]
      linear_combination (-1 : K) ^ k * (-hch)

private theorem ascPochhammer_eval_neg_natCast_eq_factorial_div {M n : ℕ} (hn : n ≤ M) :
    (ascPochhammer ℝ n).eval (-(M : ℝ)) =
      (-1 : ℝ) ^ n * (M.factorial : ℝ) / ((M - n).factorial : ℝ) := by
  have hfn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hfmn : ((M - n).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (M - n))
  have hch : (M.choose n : ℝ) * (n.factorial : ℝ) * ((M - n).factorial : ℝ) = (M.factorial : ℝ) :=
    by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hn
  have h2 := congrArg (· * (n.factorial : ℝ))
    (ascPochhammer_eval_neg_natCast_div_factorial (K := ℝ) M n)
  rw [div_mul_cancel₀ _ hfn] at h2
  rw [h2, eq_div_iff hfmn]
  linear_combination (-1 : ℝ) ^ n * hch

private theorem generalizedCoeff_two_one {K : Type*} [Field K] (a₀ a₁ b₀ : K) (k : ℕ) :
    generalizedCoeff ![a₀, a₁] ![b₀] 1 k =
      ((ascPochhammer K k).eval a₀ * (ascPochhammer K k).eval a₁) /
        ((k.factorial : K) * (ascPochhammer K k).eval b₀) := by
  simp [generalizedCoeff_def, Fin.prod_univ_two]

private theorem generalizedCoeff_three_two {K : Type*} [Field K] (a₀ a₁ a₂ b₀ b₁ : K) (k : ℕ) :
    generalizedCoeff ![a₀, a₁, a₂] ![b₀, b₁] 1 k =
      ((ascPochhammer K k).eval a₀ * (ascPochhammer K k).eval a₁ *
        (ascPochhammer K k).eval a₂) /
        ((k.factorial : K) * (ascPochhammer K k).eval b₀ * (ascPochhammer K k).eval b₁) := by
  simp [generalizedCoeff_def, Fin.prod_univ_three, Fin.prod_univ_two, mul_assoc]

private theorem generalizedCoeff_four_three {K : Type*} [Field K]
    (a₀ a₁ a₂ a₃ b₀ b₁ b₂ z : K) (k : ℕ) :
    generalizedCoeff ![a₀, a₁, a₂, a₃] ![b₀, b₁, b₂] z k =
      ((ascPochhammer K k).eval a₀ * (ascPochhammer K k).eval a₁ *
        (ascPochhammer K k).eval a₂ * (ascPochhammer K k).eval a₃) * z ^ k /
        ((k.factorial : K) * (ascPochhammer K k).eval b₀ *
          (ascPochhammer K k).eval b₁ * (ascPochhammer K k).eval b₂) := by
  simp [generalizedCoeff_def, Fin.prod_univ_four, Fin.prod_univ_three, mul_assoc]

/-- On the truncation box `0 ≤ n, x ≤ min(-α - 1, -β - δ - 1, -γ - 1)`, `racahTilde` equals
`Hypergeometric.terminating4F3One`. -/
theorem racahTilde_eq_terminating4F3One {n x : ℕ} {α β γ δ : ℝ}
    (hn : (n : ℝ) ≤ min (min (-α - 1) (-β - δ - 1)) (-γ - 1))
    (hx : (x : ℝ) ≤ min (min (-α - 1) (-β - δ - 1)) (-γ - 1)) :
    racahTilde (n : ℤ) (x : ℤ) α β γ δ =
      terminating4F3One n ((n : ℝ) + α + β + 1) (-(x : ℝ)) ((x : ℝ) + γ + δ + 1)
        (α + 1) (β + δ + 1) (γ + 1) := by
  rw [racahTilde_def, ite_eq_left_iff.mpr (fun h => absurd
    ⟨Int.natCast_nonneg n, Int.natCast_nonneg x, by simpa using hn, by simpa using hx⟩ h),
    Int.toNat_natCast]
  simp [racahPolynomial_eval_lattice]

/-- Every pair of GT patterns with equal `λ₁₁` lies inside the truncation box of `racahTilde`. -/
theorem racahTilde_gt_eq_terminating4F3One (w : Sl3Weight) (Λ Λ' : Sl3GTPattern w)
    (h1 : Λ'.k22 + Λ'.k11 = Λ.k22 + Λ.k11) :
    racahTilde (Λ.d31_21 : ℤ) (Λ'.d31_21 : ℤ)
        (w.l32 - w.l31 - 1) (Λ.l21 + Λ.l22 + w.l33 - 1)
        (Λ.l11 - w.l31 - 1) (-(Λ.l21 + Λ.l22) - w.l31 - 1) =
      terminating4F3One Λ.d31_21
        ((Λ.d31_21 : ℝ) + (w.l32 - w.l31 - 1) + (Λ.l21 + Λ.l22 + w.l33 - 1) + 1)
        (-(Λ'.d31_21 : ℝ))
        ((Λ'.d31_21 : ℝ) + (Λ.l11 - w.l31 - 1) + (-(Λ.l21 + Λ.l22) - w.l31 - 1) + 1)
        ((w.l32 - w.l31 - 1) + 1)
        ((Λ.l21 + Λ.l22 + w.l33 - 1) + (-(Λ.l21 + Λ.l22) - w.l31 - 1) + 1)
        ((Λ.l11 - w.l31 - 1) + 1) := by
  have hα : -(w.l32 - w.l31 - 1) - 1 = (w.a : ℝ) := by
    simp only [Sl3Weight.l31_def, Sl3Weight.l32_def]; push_cast; ring
  have hβδ : -(Λ.l21 + Λ.l22 + w.l33 - 1) - (-(Λ.l21 + Λ.l22) - w.l31 - 1) - 1 =
      (w.a : ℝ) + (w.b : ℝ) + 1 := by
    simp only [Sl3Weight.l31_def, Sl3Weight.l33_def]; push_cast; ring
  have hγ : -(Λ.l11 - w.l31 - 1) - 1 =
      (w.a : ℝ) + (w.b : ℝ) - ((Λ.k22 : ℝ) + (Λ.k11 : ℝ)) := by
    simp only [Sl3GTPattern.l11_def, Sl3GTPattern.l22_def, Sl3Weight.l31_def, Sl3Weight.l33_def]
    push_cast; ring
  have hbound : ∀ (P : Sl3GTPattern w), P.k22 + P.k11 = Λ.k22 + Λ.k11 →
      (P.d31_21 : ℝ) ≤ (w.a : ℝ) ∧ (P.d31_21 : ℝ) ≤ (w.a : ℝ) + (w.b : ℝ) + 1 ∧
      (P.d31_21 : ℝ) ≤ (w.a : ℝ) + (w.b : ℝ) - ((Λ.k22 : ℝ) + (Λ.k11 : ℝ)) := by
    intro P hP
    have hnat1 : P.d31_21 ≤ w.a := Nat.sub_le w.a P.k21
    have hnat3 : P.d31_21 + (Λ.k22 + Λ.k11) ≤ w.a + w.b := by
      have := P.hk21; have := P.hk22; have := P.hk11
      change (w.a - P.k21) + (Λ.k22 + Λ.k11) ≤ w.a + w.b; omega
    have hr1 : (P.d31_21 : ℝ) ≤ (w.a : ℝ) := by exact_mod_cast hnat1
    have hr3 : (P.d31_21 : ℝ) + ((Λ.k22 : ℝ) + (Λ.k11 : ℝ)) ≤ (w.a : ℝ) + (w.b : ℝ) := by
      exact_mod_cast hnat3
    exact ⟨hr1, by linarith [Nat.cast_nonneg (α := ℝ) w.b], by linarith⟩
  obtain ⟨hn1, hn2, hn3⟩ := hbound Λ rfl
  obtain ⟨hx1, hx2, hx3⟩ := hbound Λ' h1
  apply racahTilde_eq_terminating4F3One
  · rw [hα, hβδ, hγ]; exact le_min (le_min hn1 hn2) hn3
  · rw [hα, hβδ, hγ]; exact le_min (le_min hx1 hx2) hx3

/-! ### 1. Self-Duality of `racahTilde` Under `n ↔ x` -/

private def swapPairsFin4 : Equiv.Perm (Fin 4) where
  toFun := ![2, 3, 0, 1]
  invFun := ![2, 3, 0, 1]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- General `n ↔ x` self-duality of `racahTilde`: swapping `n` and `x` exchanges
`(α + β + 1)` and `(γ + δ + 1)` while fixing `α`, `γ`, and `β + δ`. -/
theorem racahTilde_swap_nx (n x : ℤ) (α β γ δ : ℝ) :
    racahTilde n x α β γ δ = racahTilde x n α (γ + δ - α) γ (α + β - γ) := by
  have hβδ' : -(γ + δ - α) - (α + β - γ) - 1 = -β - δ - 1 := by ring
  rw [racahTilde_def, racahTilde_def]
  have hcond :
      (0 ≤ n ∧ 0 ≤ x ∧
          (n : ℝ) ≤ min (min (-α - 1) (-β - δ - 1)) (-γ - 1) ∧
          (x : ℝ) ≤ min (min (-α - 1) (-β - δ - 1)) (-γ - 1)) ↔
      (0 ≤ x ∧ 0 ≤ n ∧
          (x : ℝ) ≤ min (min (-α - 1) (-(γ + δ - α) - (α + β - γ) - 1)) (-γ - 1) ∧
          (n : ℝ) ≤ min (min (-α - 1) (-(γ + δ - α) - (α + β - γ) - 1)) (-γ - 1)) := by
    rw [hβδ']; tauto
  by_cases hc :
      0 ≤ n ∧ 0 ≤ x ∧
        (n : ℝ) ≤ min (min (-α - 1) (-β - δ - 1)) (-γ - 1) ∧
        (x : ℝ) ≤ min (min (-α - 1) (-β - δ - 1)) (-γ - 1)
  · rw [ite_eq_left_iff.mpr (fun h => absurd hc h),
      ite_eq_left_iff.mpr (fun h => absurd (hcond.mp hc) h)]
    rcases hc with ⟨hn0, hx0, _, _⟩
    have hn_cast : ((n.toNat : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hn0
    have hx_cast : ((x.toNat : ℕ) : ℝ) = (x : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hx0
    rw [racahPolynomial_eval_lattice, racahPolynomial_eval_lattice,
      terminating4F3One_def, terminating4F3One_def]
    set M := max n.toNat x.toNat
    rw [terminatingGeneralized_eq_sum_range_of_le (M := M) ![α + 1, β + δ + 1, γ + 1] 1
        (i₀ := 0) rfl (le_max_left _ _),
      terminatingGeneralized_eq_sum_range_of_le (M := M)
        ![α + 1, (γ + δ - α) + (α + β - γ) + 1, γ + 1] 1 (i₀ := 0) rfl (le_max_right _ _)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← generalizedCoeff_comp_perm_upper _ _ _ _ swapPairsFin4]
    have ha :
        (![-(n.toNat : ℝ), (n.toNat : ℝ) + α + β + 1, -(x : ℝ), (x : ℝ) + γ + δ + 1] ∘
          swapPairsFin4) =
        ![-(x.toNat : ℝ), (x.toNat : ℝ) + α + (γ + δ - α) + 1, -(n : ℝ),
          (n : ℝ) + γ + (α + β - γ) + 1] := by
      ext i; fin_cases i <;> simp [swapPairsFin4, hn_cast, hx_cast] <;> ring
    have hb : ![α + 1, β + δ + 1, γ + 1] = ![α + 1, (γ + δ - α) + (α + β - γ) + 1, γ + 1] := by
      ext j; fin_cases j <;> simp; ring
    rw [ha, hb]
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hc),
      ite_eq_right_iff.mpr (fun h => absurd (hcond.mpr h) hc)]

/-- Gelfand–Tsetlin symmetry of `racahTilde` under `Λ ↔ Λ'` on the support of `tauMat`,
used to obtain the explicit formula `eq:ttaui` for `τ⁻¹`. -/
theorem racahTilde_gt_symm (w : Sl3Weight) (Λ Λ' : Sl3GTPattern w)
    (h1 : Λ'.k22 + Λ'.k11 = Λ.k22 + Λ.k11)
    (h2 : Λ.k21 + Λ.k22 + Λ'.k21 = Λ'.k11 + w.a) :
    racahTilde (Λ.d31_21 : ℤ) (Λ'.d31_21 : ℤ)
        (w.l32 - w.l31 - 1) (Λ.l21 + Λ.l22 + w.l33 - 1)
        (Λ.l11 - w.l31 - 1) (-(Λ.l21 + Λ.l22) - w.l31 - 1) =
      racahTilde (Λ'.d31_21 : ℤ) (Λ.d31_21 : ℤ)
        (w.l32 - w.l31 - 1) (Λ'.l21 + Λ'.l22 + w.l33 - 1)
        (Λ'.l11 - w.l31 - 1) (-(Λ'.l21 + Λ'.l22) - w.l31 - 1) := by
  rw [racahTilde_swap_nx]
  have h1r : (Λ'.k22 : ℝ) + (Λ'.k11 : ℝ) = (Λ.k22 : ℝ) + (Λ.k11 : ℝ) := by exact_mod_cast h1
  have h2r : (Λ.k21 : ℝ) + (Λ.k22 : ℝ) + (Λ'.k21 : ℝ) = (Λ'.k11 : ℝ) + (w.a : ℝ) := by
    exact_mod_cast h2
  have hl11 : Λ'.l11 = Λ.l11 := by
    simp only [Sl3GTPattern.l11_def, Sl3GTPattern.l22_def]; linarith
  have hsum2 : Λ.l21 + Λ.l22 + (Λ'.l21 + Λ'.l22) = Λ'.l11 := by
    simp only [Sl3GTPattern.l21_def, Sl3GTPattern.l22_def, Sl3GTPattern.l11_def,
      Sl3Weight.l32_def, Sl3Weight.l33_def]; push_cast; linarith
  have hw0 : w.l31 + w.l32 + w.l33 = 0 := by
    simp only [Sl3Weight.l31_def, Sl3Weight.l32_def, Sl3Weight.l33_def]; push_cast; ring
  have hβ : (Λ.l11 - w.l31 - 1) + (-(Λ.l21 + Λ.l22) - w.l31 - 1) - (w.l32 - w.l31 - 1) =
      Λ'.l21 + Λ'.l22 + w.l33 - 1 := by linarith
  have hδ : (w.l32 - w.l31 - 1) + (Λ.l21 + Λ.l22 + w.l33 - 1) - (Λ.l11 - w.l31 - 1) =
      -(Λ'.l21 + Λ'.l22) - w.l31 - 1 := by linarith
  rw [hβ, hl11, hδ]

/-! ### 2. Footnote `₄F₃` Contiguity: Printed-Sign Counterexample and Corrected Identity -/

/-- Counterexample refuting the printed sign in the footnote `₄F₃` contiguity relation
(`rotation-su3_v2.tex`, lines 841–845): at the terminating point
`(α₁, α₂, α₃, α₄; β₁, β₂, β₃; z) = (-1, 1, 1, 1; 2, 1, 1; 1)` with positive denominators, the
printed left-hand side equals `-1/2` while the right-hand side equals `1/2`. -/
theorem footnote_4F3_contiguity_paper_counterexample :
    ∃ (α₁ α₂ α₃ α₄ β₁ β₂ β₃ z : ℝ), α₁ ≠ α₂ ∧
      (α₁ / (α₂ - α₁)) *
          generalized ![α₁ + 1, α₂, α₃, α₄] ![β₁, β₂, β₃] z -
        (α₂ / (α₂ - α₁)) *
          generalized ![α₁, α₂ + 1, α₃, α₄] ![β₁, β₂, β₃] z ≠
        generalized ![α₁, α₂, α₃, α₄] ![β₁, β₂, β₃] z := by
  refine ⟨-1, 1, 1, 1, 2, 1, 1, 1, by norm_num, ?_⟩
  have h0 : generalized ![(-1 : ℝ) + 1, 1, 1, 1] ![2, 1, 1] 1 = 1 := by
    rw [← terminatingGeneralized_eq_generalized (m := 0) ![2, 1, 1] 1 (i₀ := 0) (by norm_num)]
    exact terminatingGeneralized_zero _ _ _
  have h1 : generalized ![(-1 : ℝ), 1 + 1, 1, 1] ![2, 1, 1] 1 = 0 := by
    rw [← terminatingGeneralized_eq_generalized (m := 1) ![2, 1, 1] 1 (i₀ := 0) (by norm_num),
      terminatingGeneralized_def, Finset.sum_range_succ, Finset.sum_range_one,
      generalizedCoeff_zero, generalizedCoeff_four_three]
    norm_num
  have h2 : generalized ![(-1 : ℝ), 1, 1, 1] ![2, 1, 1] 1 = 1 / 2 := by
    rw [← terminatingGeneralized_eq_generalized (m := 1) ![2, 1, 1] 1 (i₀ := 0) (by norm_num),
      terminatingGeneralized_def, Finset.sum_range_succ, Finset.sum_range_one,
      generalizedCoeff_zero, generalizedCoeff_four_three]
    norm_num
  rw [h0, h1, h2]; norm_num

/-- Corrected terminating `₄F₃` contiguity relation (`LHS = -RHS` relative to the footnote at
lines 841–845): valid term-by-term for any field `K`, truncation `m : ℕ`, and `α₁ ≠ α₂`. -/
theorem footnote_4F3_contiguity {K : Type*} [Field K] (m : ℕ)
    {α₁ α₂ : K} (hα : α₁ ≠ α₂) (α₃ α₄ β₁ β₂ β₃ z : K) :
    (α₂ / (α₂ - α₁)) *
        terminatingGeneralized m ![α₁, α₂ + 1, α₃, α₄] ![β₁, β₂, β₃] z -
      (α₁ / (α₂ - α₁)) *
        terminatingGeneralized m ![α₁ + 1, α₂, α₃, α₄] ![β₁, β₂, β₃] z =
      terminatingGeneralized m ![α₁, α₂, α₃, α₄] ![β₁, β₂, β₃] z := by
  have hsub : α₂ - α₁ ≠ 0 := sub_ne_zero.mpr hα.symm
  simp only [terminatingGeneralized_def, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [generalizedCoeff_four_three]
  have hp1 : α₁ * (ascPochhammer K k).eval (α₁ + 1) = (ascPochhammer K k).eval α₁ * (α₁ + k) := by
    rw [← ascPochhammer_eval_succ_left, ascPochhammer_eval_succ_right]
  have hp2 : α₂ * (ascPochhammer K k).eval (α₂ + 1) = (ascPochhammer K k).eval α₂ * (α₂ + k) := by
    rw [← ascPochhammer_eval_succ_left, ascPochhammer_eval_succ_right]
  set P1 := (ascPochhammer K k).eval α₁
  set P2 := (ascPochhammer K k).eval α₂
  set R := (ascPochhammer K k).eval α₃ * (ascPochhammer K k).eval α₄ * z ^ k /
    ((k.factorial : K) * (ascPochhammer K k).eval β₁ *
      (ascPochhammer K k).eval β₂ * (ascPochhammer K k).eval β₃)
  have hnum :
      α₂ * (P1 * (ascPochhammer K k).eval (α₂ + 1)) -
        α₁ * ((ascPochhammer K k).eval (α₁ + 1) * P2) = (α₂ - α₁) * (P1 * P2) := by
    linear_combination P1 * hp2 - P2 * hp1
  calc
    _ = (α₂ * (P1 * (ascPochhammer K k).eval (α₂ + 1)) -
          α₁ * ((ascPochhammer K k).eval (α₁ + 1) * P2)) / (α₂ - α₁) * R := by ring
    _ = ((α₂ - α₁) * (P1 * P2)) / (α₂ - α₁) * R := by rw [hnum]
    _ = P1 * P2 * R := by rw [mul_div_cancel_left₀ _ hsub]
    _ = _ := by ring

/-! ### 3. Four-Term Racah Contiguity `eq:quatre_racah` (Lines 848–856) -/

/-- Four-term Racah polynomial contiguity relation `eq:quatre_racah` (lines 848–856), valid across
the entire truncation box including the boundaries `n = 0` and `x = 0`. -/
theorem racahTilde_four_term_contiguity (n x : ℕ) {α β γ δ : ℝ}
    (hn : (n : ℝ) ≤ min (min (-α - 1) (-β - δ - 1)) (-γ - 1))
    (hx : (x : ℝ) ≤ min (min (-α - 1) (-β - δ - 1)) (-γ - 1))
    (hdn : 2 * (n : ℝ) + α + β ≠ 0)
    (hdx : 2 * (x : ℝ) + γ + δ + 1 ≠ 0) :
    ((n : ℝ) / (2 * (n : ℝ) + α + β)) * racahTilde ((n : ℤ) - 1) (x : ℤ) α β γ δ +
      (((n : ℝ) + α + β) / (2 * (n : ℝ) + α + β)) * racahTilde (n : ℤ) (x : ℤ) α β γ δ -
      ((x : ℝ) / (2 * (x : ℝ) + γ + δ + 1)) *
        racahTilde (n : ℤ) ((x : ℤ) - 1) α (β - 1) γ (δ + 1) -
      (((x : ℝ) + γ + δ + 1) / (2 * (x : ℝ) + γ + δ + 1)) *
        racahTilde (n : ℤ) (x : ℤ) α (β - 1) γ (δ + 1) = 0 := by
  have hN_eq : min (min (-α - 1) (-(β - 1) - (δ + 1) - 1)) (-γ - 1) =
      min (min (-α - 1) (-β - δ - 1)) (-γ - 1) := by ring_nf
  set M := max n x
  have hfn1 := footnote_4F3_contiguity (K := ℝ) M (α₁ := -(n : ℝ)) (α₂ := (n : ℝ) + α + β)
    (by intro h; apply hdn; linarith) (-(x : ℝ)) ((x : ℝ) + γ + δ + 1)
    (α + 1) (β + δ + 1) (γ + 1) 1
  have hfn2 := footnote_4F3_contiguity (K := ℝ) M (α₁ := -(x : ℝ)) (α₂ := (x : ℝ) + γ + δ + 1)
    (by intro h; apply hdx; linarith) (-(n : ℝ)) ((n : ℝ) + α + β)
    (α + 1) (β + δ + 1) (γ + 1) 1
  have hmid :
      terminatingGeneralized M ![-(n : ℝ), (n : ℝ) + α + β, -(x : ℝ), (x : ℝ) + γ + δ + 1]
        ![α + 1, β + δ + 1, γ + 1] 1 =
      terminatingGeneralized M ![-(x : ℝ), (x : ℝ) + γ + δ + 1, -(n : ℝ), (n : ℝ) + α + β]
        ![α + 1, β + δ + 1, γ + 1] 1 := by
    rw [← terminatingGeneralized_comp_perm_upper _ _ _ _ swapPairsFin4]
    congr 1; ext i; fin_cases i <;> rfl
  have hR_nx : racahTilde (n : ℤ) (x : ℤ) α β γ δ =
      terminatingGeneralized M ![-(n : ℝ), (n : ℝ) + α + β + 1, -(x : ℝ), (x : ℝ) + γ + δ + 1]
        ![α + 1, β + δ + 1, γ + 1] 1 := by
    rw [racahTilde_eq_terminating4F3One hn hx, terminating4F3One_def,
      terminatingGeneralized_eq_sum_range_of_le (M := M) ![α + 1, β + δ + 1, γ + 1] 1
        (i₀ := 0) rfl (le_max_left n x), ← terminatingGeneralized_def]
  have hR_nx_shift : racahTilde (n : ℤ) (x : ℤ) α (β - 1) γ (δ + 1) =
      terminatingGeneralized M
        ![-(x : ℝ), (x : ℝ) + γ + δ + 1 + 1, -(n : ℝ), (n : ℝ) + α + β]
        ![α + 1, β + δ + 1, γ + 1] 1 := by
    rw [racahTilde_eq_terminating4F3One (by rwa [hN_eq]) (by rwa [hN_eq]),
      terminating4F3One_def,
      terminatingGeneralized_eq_sum_range_of_le (M := M)
        ![α + 1, (β - 1) + (δ + 1) + 1, γ + 1] 1 (i₀ := 0) rfl (le_max_left n x),
      ← terminatingGeneralized_def,
      ← terminatingGeneralized_comp_perm_upper _ _ _ _ swapPairsFin4]
    congr 1
    · ext i; fin_cases i <;> simp [swapPairsFin4] <;> ring
    · ext j; fin_cases j <;> simp
  have hterm1 :
      ((n : ℝ) / (2 * (n : ℝ) + α + β)) * racahTilde ((n : ℤ) - 1) (x : ℤ) α β γ δ =
      ((n : ℝ) / (2 * (n : ℝ) + α + β)) *
        terminatingGeneralized M ![-(n : ℝ) + 1, (n : ℝ) + α + β, -(x : ℝ), (x : ℝ) + γ + δ + 1]
          ![α + 1, β + δ + 1, γ + 1] 1 := by
    cases n with
    | zero => simp
    | succ m =>
      have hm : (m : ℝ) ≤ min (min (-α - 1) (-β - δ - 1)) (-γ - 1) := by
        push_cast at hn; linarith
      have hsub_int : (((m + 1 : ℕ) : ℤ) - 1) = (m : ℤ) := by omega
      rw [hsub_int, racahTilde_eq_terminating4F3One hm hx, terminating4F3One_def,
        terminatingGeneralized_eq_sum_range_of_le (m := m) (M := M) ![α + 1, β + δ + 1, γ + 1] 1
          (i₀ := 0) rfl (le_trans (Nat.le_succ m) (le_max_left (m + 1) x)),
        ← terminatingGeneralized_def]
      congr 2; ext i; fin_cases i <;> simp; ring
  have hterm3 :
      ((x : ℝ) / (2 * (x : ℝ) + γ + δ + 1)) *
        racahTilde (n : ℤ) ((x : ℤ) - 1) α (β - 1) γ (δ + 1) =
      ((x : ℝ) / (2 * (x : ℝ) + γ + δ + 1)) *
        terminatingGeneralized M ![-(x : ℝ) + 1, (x : ℝ) + γ + δ + 1, -(n : ℝ), (n : ℝ) + α + β]
          ![α + 1, β + δ + 1, γ + 1] 1 := by
    cases x with
    | zero => simp
    | succ y =>
      have hy : (y : ℝ) ≤ min (min (-α - 1) (-(β - 1) - (δ + 1) - 1)) (-γ - 1) := by
        rw [hN_eq]; push_cast at hx; linarith
      have hsub_int : (((y + 1 : ℕ) : ℤ) - 1) = (y : ℤ) := by omega
      rw [hsub_int, racahTilde_eq_terminating4F3One (by rwa [hN_eq]) hy, terminating4F3One_def,
        terminatingGeneralized_eq_sum_range_of_le (M := M)
          ![α + 1, (β - 1) + (δ + 1) + 1, γ + 1] 1 (i₀ := 0) rfl (le_max_left n (y + 1)),
        ← terminatingGeneralized_def,
        ← terminatingGeneralized_comp_perm_upper _ _ _ _ swapPairsFin4]
      congr 2
      · ext i; fin_cases i <;> simp [swapPairsFin4] <;> ring
      · ext j; fin_cases j <;> simp
  have hden1 : (n : ℝ) + α + β - -(n : ℝ) = 2 * (n : ℝ) + α + β := by ring
  have hden2 : (x : ℝ) + γ + δ + 1 - -(x : ℝ) = 2 * (x : ℝ) + γ + δ + 1 := by ring
  rw [hden1] at hfn1
  rw [hden2] at hfn2
  rw [hterm1, hR_nx, hterm3, hR_nx_shift]
  have hfn1' :
      ((n : ℝ) + α + β) / (2 * (n : ℝ) + α + β) *
        terminatingGeneralized M ![-(n : ℝ), (n : ℝ) + α + β + 1, -(x : ℝ), (x : ℝ) + γ + δ + 1]
          ![α + 1, β + δ + 1, γ + 1] 1 +
      (n : ℝ) / (2 * (n : ℝ) + α + β) *
        terminatingGeneralized M ![-(n : ℝ) + 1, (n : ℝ) + α + β, -(x : ℝ), (x : ℝ) + γ + δ + 1]
          ![α + 1, β + δ + 1, γ + 1] 1 =
      terminatingGeneralized M ![-(n : ℝ), (n : ℝ) + α + β, -(x : ℝ), (x : ℝ) + γ + δ + 1]
        ![α + 1, β + δ + 1, γ + 1] 1 := by
    linear_combination hfn1
  have hfn2' :
      ((x : ℝ) + γ + δ + 1) / (2 * (x : ℝ) + γ + δ + 1) *
        terminatingGeneralized M ![-(x : ℝ), (x : ℝ) + γ + δ + 1 + 1, -(n : ℝ), (n : ℝ) + α + β]
          ![α + 1, β + δ + 1, γ + 1] 1 +
      (x : ℝ) / (2 * (x : ℝ) + γ + δ + 1) *
        terminatingGeneralized M ![-(x : ℝ) + 1, (x : ℝ) + γ + δ + 1, -(n : ℝ), (n : ℝ) + α + β]
          ![α + 1, β + δ + 1, γ + 1] 1 =
      terminatingGeneralized M ![-(x : ℝ), (x : ℝ) + γ + δ + 1, -(n : ℝ), (n : ℝ) + α + β]
        ![α + 1, β + δ + 1, γ + 1] 1 := by
    linear_combination hfn2
  linarith [hfn1', hfn2', hmid]

/-! ### 4. Wilson's Racah Contiguity Relation `(4.13)` (Lines 812–820) -/

private theorem wilson_4_13_terminating (n x : ℕ) {α β γ δ : ℝ}
    (hα : (ascPochhammer ℝ n).eval (α + 1) ≠ 0)
    (hβδ : (ascPochhammer ℝ n).eval (β + δ + 1) ≠ 0)
    (hγ : (ascPochhammer ℝ n).eval γ ≠ 0)
    (hγ1 : ∀ k < n, (ascPochhammer ℝ (k + 1)).eval γ ≠ 0)
    (hboundary : (ascPochhammer ℝ n).eval (γ + 1) ≠ 0 ∨ (n : ℝ) + γ = 0 ∧ x < n) :
    (2 * (x : ℝ) + γ + δ + 1) * ((n : ℝ) + γ) * ((n : ℝ) - γ + α + β + 1) *
        (if (n : ℝ) + γ = 0 then 0 else
          terminating4F3One n ((n : ℝ) + α + β + 1) (-(x : ℝ)) ((x : ℝ) + γ + δ + 1)
            (α + 1) (β + δ + 1) (γ + 1)) =
      γ * ((x + α + 1) * (x + β + δ + 1) *
          terminating4F3One n ((n : ℝ) + α + β + 1) (-((x + 1 : ℕ) : ℝ))
            (((x + 1 : ℕ) : ℝ) + (γ - 1) + δ + 1) (α + 1) (β + δ + 1) γ -
        (x - α + γ + δ) * (x - β + γ) *
          terminating4F3One n ((n : ℝ) + α + β + 1) (-(x : ℝ))
            ((x : ℝ) + (γ - 1) + δ + 1) (α + 1) (β + δ + 1) γ) := by
  by_cases hγ0 : γ = 0
  · subst hγ0
    cases n with
    | zero => simp
    | succ m =>
      exfalso; exact hγ1 0 (Nat.zero_lt_succ m) (by simp)
  let S := 2 * (x : ℝ) + γ + δ + 1
  let D : ℕ → ℝ := fun k =>
    generalizedCoeff ![-(n : ℝ), (n : ℝ) + α + β + 1, -(x : ℝ), (x : ℝ) + γ + δ + 1]
      ![α + 1, β + δ + 1, γ] 1 k
  let A : ℕ → ℝ := fun k => γ * S * (α + β + 1 - γ + (k : ℝ)) * D k
  let B : ℕ → ℝ := fun k =>
    -γ * S * ((ascPochhammer ℝ (k + 1)).eval (-(n : ℝ)) *
      (ascPochhammer ℝ (k + 1)).eval ((n : ℝ) + α + β + 1) *
      (ascPochhammer ℝ k).eval (-(x : ℝ)) * (ascPochhammer ℝ k).eval ((x : ℝ) + γ + δ + 1)) /
    ((k.factorial : ℝ) * (ascPochhammer ℝ k).eval (α + 1) *
      (ascPochhammer ℝ k).eval (β + δ + 1) * (ascPochhammer ℝ (k + 1)).eval γ)
  let R : ℕ → ℝ := fun k =>
    γ * ((x + α + 1) * (x + β + δ + 1) *
        generalizedCoeff ![-(n : ℝ), (n : ℝ) + α + β + 1, -((x + 1 : ℕ) : ℝ),
          ((x + 1 : ℕ) : ℝ) + (γ - 1) + δ + 1] ![α + 1, β + δ + 1, γ] 1 k -
      (x - α + γ + δ) * (x - β + γ) *
        generalizedCoeff ![-(n : ℝ), (n : ℝ) + α + β + 1, -(x : ℝ),
          (x : ℝ) + (γ - 1) + δ + 1] ![α + 1, β + δ + 1, γ] 1 k)
  have hR_sum :
      γ * ((x + α + 1) * (x + β + δ + 1) *
          terminating4F3One n ((n : ℝ) + α + β + 1) (-((x + 1 : ℕ) : ℝ))
            (((x + 1 : ℕ) : ℝ) + (γ - 1) + δ + 1) (α + 1) (β + δ + 1) γ -
        (x - α + γ + δ) * (x - β + γ) *
          terminating4F3One n ((n : ℝ) + α + β + 1) (-(x : ℝ))
            ((x : ℝ) + (γ - 1) + δ + 1) (α + 1) (β + δ + 1) γ) =
      ∑ k ∈ range (n + 1), R k := by
    simp only [R, terminating4F3One_def, terminatingGeneralized_def, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
  have hR0 : R 0 = A 0 := by
    simp only [R, A, D, S, generalizedCoeff_zero]; push_cast; ring
  have hRsucc : ∀ k < n, R (k + 1) = A (k + 1) + B k := by
    intro k hk
    have hfk : ((k + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hfk0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hαk1 : (ascPochhammer ℝ (k + 1)).eval (α + 1) ≠ 0 :=
      ascPochhammer_eval_ne_zero_of_le hk hα
    have hβδk1 : (ascPochhammer ℝ (k + 1)).eval (β + δ + 1) ≠ 0 :=
      ascPochhammer_eval_ne_zero_of_le hk hβδ
    have hγk1 : (ascPochhammer ℝ (k + 1)).eval γ ≠ 0 := hγ1 k hk
    have hαk : (ascPochhammer ℝ k).eval (α + 1) ≠ 0 :=
      ascPochhammer_eval_ne_zero_of_le (Nat.le_of_lt hk) hα
    have hβδk : (ascPochhammer ℝ k).eval (β + δ + 1) ≠ 0 :=
      ascPochhammer_eval_ne_zero_of_le (Nat.le_of_lt hk) hβδ
    simp only [R, A, B, D, S, generalizedCoeff_four_three, one_pow, mul_one]
    have h1 : ((x + 1 : ℕ) : ℝ) + (γ - 1) + δ + 1 = (x : ℝ) + γ + δ + 1 := by push_cast; ring
    have h2 : (x : ℝ) + (γ - 1) + δ + 1 = (x : ℝ) + γ + δ := by ring
    have h3 : -((x + 1 : ℕ) : ℝ) = -(x : ℝ) - 1 := by push_cast; ring
    have hpx1 : (ascPochhammer ℝ (k + 1)).eval (-(x : ℝ) - 1) =
        (-(x : ℝ) - 1) * (ascPochhammer ℝ k).eval (-(x : ℝ)) := by
      rw [ascPochhammer_eval_succ_left]; ring_nf
    have hpg2 : (ascPochhammer ℝ (k + 1)).eval ((x : ℝ) + γ + δ) =
        ((x : ℝ) + γ + δ) * (ascPochhammer ℝ k).eval ((x : ℝ) + γ + δ + 1) :=
      ascPochhammer_eval_succ_left k ((x : ℝ) + γ + δ)
    have hfac : ((k + 1).factorial : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    set D0 := (k.factorial : ℝ) * (ascPochhammer ℝ k).eval (α + 1) *
      (ascPochhammer ℝ k).eval (β + δ + 1) * (ascPochhammer ℝ (k + 1)).eval γ
    set st := ((k + 1 : ℕ) : ℝ) * (α + 1 + (k : ℝ)) * (β + δ + 1 + (k : ℝ))
    have hden_eq :
        ((k + 1).factorial : ℝ) * (ascPochhammer ℝ (k + 1)).eval (α + 1) *
          (ascPochhammer ℝ (k + 1)).eval (β + δ + 1) * (ascPochhammer ℝ (k + 1)).eval γ =
        st * D0 := by
      simp only [st, D0]
      rw [hfac, ascPochhammer_eval_succ_right k (α + 1),
        ascPochhammer_eval_succ_right k (β + δ + 1)]; ring
    have hden1 : st * D0 ≠ 0 :=
      hden_eq ▸ mul_ne_zero (mul_ne_zero (mul_ne_zero hfk hαk1) hβδk1) hγk1
    have hden0 : D0 ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hfk0 hαk) hβδk) hγk1
    have hstep : st ≠ 0 := left_ne_zero_of_mul hden1
    rw [h1, h2, h3, hpx1, hpg2, ascPochhammer_eval_succ_right k (-(x : ℝ)),
      ascPochhammer_eval_succ_right k ((x : ℝ) + γ + δ + 1), hden_eq]
    have hdiv : ∀ a b : ℝ, a / (st * D0) + b / D0 = (a + b * st) / (st * D0) := fun a b => by
      rw [← mul_div_mul_right b D0 hstep]; ring
    have hsub : ∀ c₁ c₂ a b : ℝ, c₁ * (a / (st * D0)) - c₂ * (b / (st * D0)) =
        (c₁ * a - c₂ * b) / (st * D0) := fun _ _ _ _ => by ring
    rw [hsub, ← mul_div_assoc, ← mul_div_assoc, hdiv]
    congr 1
    simp only [st]; push_cast; ring
  have htel : ∑ k ∈ range (n + 1), R k = (∑ k ∈ range n, (A k + B k)) + A n := by
    rw [Finset.sum_range_succ', hR0,
      Finset.sum_congr rfl fun k hk => hRsucc k (Finset.mem_range.mp hk),
      Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hshift : (∑ k ∈ range n, A (k + 1)) + A 0 = (∑ k ∈ range n, A k) + A n := by
      rw [← Finset.sum_range_succ', Finset.sum_range_succ]
    linarith
  have hBn : B n = 0 := by
    simp only [B, ascPochhammer_eval_neg_natCast_eq_zero_of_lt (Nat.lt_succ_self n), zero_mul,
      mul_zero, zero_div]
  have hAB : ∀ k ≤ n, (ascPochhammer ℝ k).eval (γ + 1) ≠ 0 →
      A k + B k = S * ((n : ℝ) + γ) * ((n : ℝ) - γ + α + β + 1) *
        generalizedCoeff ![-(n : ℝ), (n : ℝ) + α + β + 1, -(x : ℝ), (x : ℝ) + γ + δ + 1]
          ![α + 1, β + δ + 1, γ + 1] 1 k := by
    intro k hk hγ1k
    have hfk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hαk : (ascPochhammer ℝ k).eval (α + 1) ≠ 0 := ascPochhammer_eval_ne_zero_of_le hk hα
    have hβδk : (ascPochhammer ℝ k).eval (β + δ + 1) ≠ 0 := ascPochhammer_eval_ne_zero_of_le hk hβδ
    have hγk : (ascPochhammer ℝ k).eval γ ≠ 0 := ascPochhammer_eval_ne_zero_of_le hk hγ
    have hpγ1 := ascPochhammer_eval_succ_left k γ
    have hpγ2 := ascPochhammer_eval_succ_right k γ
    simp only [A, B, D, generalizedCoeff_four_three, one_pow, mul_one]
    rw [ascPochhammer_eval_succ_right k (-(n : ℝ)),
      ascPochhammer_eval_succ_right k ((n : ℝ) + α + β + 1), hpγ1]
    field_simp [hfk, hαk, hβδk, hγk, hγ1k, hγ0]
    have hmul : γ * (ascPochhammer ℝ k).eval (γ + 1) =
        (ascPochhammer ℝ k).eval γ * (γ + (k : ℝ)) := by linarith [hpγ1, hpγ2]
    linear_combination
      S * (α + β + 1 - γ + (k : ℝ)) *
        ((ascPochhammer ℝ k).eval (-(n : ℝ)) *
          (ascPochhammer ℝ k).eval ((n : ℝ) + α + β + 1) *
          (ascPochhammer ℝ k).eval (-(x : ℝ)) *
          (ascPochhammer ℝ k).eval ((x : ℝ) + γ + δ + 1)) * hmul
  rw [hR_sum, htel]
  split_ifs with hng
  · simp only [hng, mul_zero, zero_mul]
    have hAn : A n = 0 := by
      cases n with
      | zero =>
        have hγ0 : γ = 0 := by simpa using hng
        simp [A, hγ0]
      | succ m =>
        have hxn : x < m + 1 := by
          rcases hboundary with hγ1n | ⟨_, hlt⟩
          · exfalso; apply hγ1n
            have hγm : γ + 1 = -(m : ℝ) := by push_cast at hng; linarith
            rw [hγm]; exact ascPochhammer_eval_neg_natCast_eq_zero_of_lt (Nat.lt_succ_self m)
          · exact hlt
        simp only [A, D, generalizedCoeff_four_three,
          ascPochhammer_eval_neg_natCast_eq_zero_of_lt hxn, mul_zero, zero_mul, zero_div]
    have hsum0 : ∑ k ∈ range n, (A k + B k) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      have hkn : k < n := Finset.mem_range.mp hk
      have hγ1k : (ascPochhammer ℝ k).eval (γ + 1) ≠ 0 := by
        intro h0; apply hγ1 k hkn; rw [ascPochhammer_eval_succ_left, h0, mul_zero]
      rw [hAB k (Nat.le_of_lt hkn) hγ1k, hng]; ring
    rw [hsum0, hAn, add_zero]
  · have hγ1n : (ascPochhammer ℝ n).eval (γ + 1) ≠ 0 := by
      rcases hboundary with h | ⟨h0, _⟩
      · exact h
      · exact absurd h0 hng
    rw [terminating4F3One_def, terminatingGeneralized_def, Finset.mul_sum, Finset.sum_range_succ]
    have hsum_eq :
        ∑ k ∈ range n, (A k + B k) =
        ∑ k ∈ range n, S * ((n : ℝ) + γ) * ((n : ℝ) - γ + α + β + 1) *
          generalizedCoeff ![-(n : ℝ), (n : ℝ) + α + β + 1, -(x : ℝ), (x : ℝ) + γ + δ + 1]
            ![α + 1, β + δ + 1, γ + 1] 1 k :=
      Finset.sum_congr rfl fun k hk =>
        hAB k (Nat.le_of_lt (Finset.mem_range.mp hk))
          (ascPochhammer_eval_ne_zero_of_le (Nat.le_of_lt (Finset.mem_range.mp hk)) hγ1n)
    have hAn_eq := hAB n le_rfl hγ1n
    rw [hBn, add_zero] at hAn_eq
    rw [hsum_eq, hAn_eq]

/-- Wilson's Racah polynomial contiguity relation `(4.13)` (`rotation-su3_v2.tex`, lines 812–820),
handling both the interior case `n ≤ -γ - 1` and the Gelfand–Tsetlin boundary case `n = -γ`
(where `n + γ = 0` kills the left-hand side), as well as `x = -α - 1` and `x = -β - δ - 1`. -/
theorem racahTilde_wilson_4_13 (n x : ℕ) {α β γ δ : ℝ}
    (hn_α : (n : ℝ) ≤ -α - 1)
    (hn_βδ : (n : ℝ) ≤ -β - δ - 1)
    (hn_γ : (n : ℝ) ≤ -γ - 1 ∨ (n : ℝ) = -γ)
    (hx_α : (x : ℝ) ≤ -α - 1)
    (hx_βδ : (x : ℝ) ≤ -β - δ - 1)
    (hx_γ : (x : ℝ) ≤ -γ - 1)
    (hx1_α : (x : ℝ) + 1 ≤ -α - 1 ∨ (x : ℝ) = -α - 1)
    (hx1_βδ : (x : ℝ) + 1 ≤ -β - δ - 1 ∨ (x : ℝ) = -β - δ - 1)
    (hdx : 2 * (x : ℝ) + γ + δ + 1 ≠ 0) :
    ((n : ℝ) + γ) * ((n : ℝ) - γ + α + β + 1) * racahTilde (n : ℤ) (x : ℤ) α β γ δ =
      (γ / (2 * (x : ℝ) + γ + δ + 1)) *
        (((x : ℝ) + α + 1) * ((x : ℝ) + β + δ + 1) *
            racahTilde (n : ℤ) ((x : ℤ) + 1) α β (γ - 1) δ -
          ((x : ℝ) - α + γ + δ) * ((x : ℝ) - β + γ) *
            racahTilde (n : ℤ) (x : ℤ) α β (γ - 1) δ) := by
  have hα : (ascPochhammer ℝ n).eval (α + 1) ≠ 0 :=
    ascPochhammer_eval_ne_zero_of_le_neg (by linarith)
  have hβδ : (ascPochhammer ℝ n).eval (β + δ + 1) ≠ 0 :=
    ascPochhammer_eval_ne_zero_of_le_neg (by linarith)
  have hn_negγ : (n : ℝ) ≤ -γ := by rcases hn_γ with h | h <;> linarith
  have hγ : (ascPochhammer ℝ n).eval γ ≠ 0 := ascPochhammer_eval_ne_zero_of_le_neg hn_negγ
  have hγ1 : ∀ k < n, (ascPochhammer ℝ (k + 1)).eval γ ≠ 0 := fun k hk =>
    ascPochhammer_eval_ne_zero_of_le hk hγ
  have hboundary : (ascPochhammer ℝ n).eval (γ + 1) ≠ 0 ∨ (n : ℝ) + γ = 0 ∧ x < n := by
    rcases hn_γ with h | h
    · exact Or.inl (ascPochhammer_eval_ne_zero_of_le_neg (by linarith))
    · exact Or.inr ⟨by linarith, by exact_mod_cast (by linarith : (x : ℝ) < (n : ℝ))⟩
  have hcore := wilson_4_13_terminating n x hα hβδ hγ hγ1 hboundary
  have hn' : (n : ℝ) ≤ min (min (-α - 1) (-β - δ - 1)) (-(γ - 1) - 1) :=
    le_min (le_min hn_α hn_βδ) (by linarith)
  have hx' : (x : ℝ) ≤ min (min (-α - 1) (-β - δ - 1)) (-(γ - 1) - 1) :=
    le_min (le_min hx_α hx_βδ) (by linarith)
  have hRx : racahTilde (n : ℤ) (x : ℤ) α β (γ - 1) δ =
      terminating4F3One n ((n : ℝ) + α + β + 1) (-(x : ℝ)) ((x : ℝ) + (γ - 1) + δ + 1)
        (α + 1) (β + δ + 1) γ := by
    simpa [sub_add_cancel] using racahTilde_eq_terminating4F3One hn' hx'
  have hRx1 :
      ((x : ℝ) + α + 1) * ((x : ℝ) + β + δ + 1) *
        racahTilde (n : ℤ) ((x : ℤ) + 1) α β (γ - 1) δ =
      ((x : ℝ) + α + 1) * ((x : ℝ) + β + δ + 1) *
        terminating4F3One n ((n : ℝ) + α + β + 1) (-((x + 1 : ℕ) : ℝ))
          (((x + 1 : ℕ) : ℝ) + (γ - 1) + δ + 1) (α + 1) (β + δ + 1) γ := by
    rcases hx1_α with h1 | h1
    · rcases hx1_βδ with h2 | h2
      · have hx1' : ((x + 1 : ℕ) : ℝ) ≤ min (min (-α - 1) (-β - δ - 1)) (-(γ - 1) - 1) := by
          push_cast; exact le_min (le_min h1 h2) (by linarith)
        have hcast : ((x : ℤ) + 1) = ((x + 1 : ℕ) : ℤ) := by omega
        rw [hcast, racahTilde_eq_terminating4F3One hn' hx1']; simp [sub_add_cancel]
      · have h0 : (x : ℝ) + β + δ + 1 = 0 := by linarith
        simp [h0]
    · have h0 : (x : ℝ) + α + 1 = 0 := by linarith
      simp [h0]
  have hLHS :
      ((n : ℝ) + γ) * ((n : ℝ) - γ + α + β + 1) * racahTilde (n : ℤ) (x : ℤ) α β γ δ =
      ((n : ℝ) + γ) * ((n : ℝ) - γ + α + β + 1) *
        (if (n : ℝ) + γ = 0 then 0 else
          terminating4F3One n ((n : ℝ) + α + β + 1) (-(x : ℝ)) ((x : ℝ) + γ + δ + 1)
            (α + 1) (β + δ + 1) (γ + 1)) := by
    split_ifs with hng
    · simp [hng]
    · have hn_le : (n : ℝ) ≤ -γ - 1 := by
        rcases hn_γ with h | h
        · exact h
        · exact absurd (by linarith) hng
      rw [racahTilde_eq_terminating4F3One (le_min (le_min hn_α hn_βδ) hn_le)
        (le_min (le_min hx_α hx_βδ) hx_γ)]
  rw [hLHS, hRx, hRx1, div_mul_eq_mul_div, eq_div_iff hdx]
  linear_combination hcore

/-! ### 5. Chu–Vandermonde, Thomae `₃F₂(1)`, Pfaff–Saalschütz, and Symmetric Evaluation -/

private theorem chuVandermonde_poly {R : Type*} [CommRing R] (n : ℕ) (b c : R) :
    ∑ k ∈ range (n + 1), (-1 : R) ^ k * (n.choose k : R) *
        (ascPochhammer R k).eval b * (ascPochhammer R (n - k)).eval (c + k) =
      (ascPochhammer R n).eval (c - b) := by
  induction n generalizing b c with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, pow_zero, Nat.cast_one, one_mul, ascPochhammer_zero,
      Polynomial.eval_one, Nat.sub_zero, Nat.cast_zero, add_zero]
    have hsplit :
        ∑ k ∈ range (n + 1),
            (-1 : R) ^ (k + 1) * ((n + 1).choose (k + 1) : R) *
              (ascPochhammer R (k + 1)).eval b *
              (ascPochhammer R (n + 1 - (k + 1))).eval (c + ((k + 1 : ℕ) : R)) =
        (∑ k ∈ range (n + 1),
            (-1 : R) ^ (k + 1) * (n.choose (k + 1) : R) *
              (ascPochhammer R (k + 1)).eval b *
              (ascPochhammer R (n - k)).eval (c + (k : R) + 1)) +
        (∑ k ∈ range (n + 1),
            (-1 : R) ^ (k + 1) * (n.choose k : R) *
              (ascPochhammer R (k + 1)).eval b *
              (ascPochhammer R (n - k)).eval (c + (k : R) + 1)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      have harg : c + ((k + 1 : ℕ) : R) = c + (k : R) + 1 := by push_cast; ring
      rw [harg, Nat.choose_succ_succ, Nat.succ_eq_add_one, Nat.add_sub_add_right, Nat.cast_add]
      ring
    have hpart2 :
        ∑ k ∈ range (n + 1),
            (-1 : R) ^ (k + 1) * (n.choose k : R) *
              (ascPochhammer R (k + 1)).eval b *
              (ascPochhammer R (n - k)).eval (c + (k : R) + 1) =
        -b * (ascPochhammer R n).eval (c - b) := by
      have hcb : (c + 1) - (b + 1) = c - b := by ring
      rw [← hcb, ← ih (b + 1) (c + 1), Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [ascPochhammer_eval_succ_left, pow_succ]
      have harg : c + 1 + (k : R) = c + (k : R) + 1 := by ring
      rw [harg]; ring
    have hpart1 :
        (∑ k ∈ range (n + 1),
            (-1 : R) ^ (k + 1) * (n.choose (k + 1) : R) *
              (ascPochhammer R (k + 1)).eval b *
              (ascPochhammer R (n - k)).eval (c + (k : R) + 1)) +
          (ascPochhammer R (n + 1)).eval c =
        (c + (n : R)) * (ascPochhammer R n).eval (c - b) := by
      rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n),
        Nat.cast_zero, mul_zero, zero_mul, zero_mul, add_zero]
      rw [← ih b c, Finset.mul_sum, Finset.sum_range_succ']
      simp only [Nat.choose_zero_right, pow_zero, Nat.cast_one, one_mul, ascPochhammer_zero,
        Polynomial.eval_one, Nat.sub_zero, Nat.cast_zero, add_zero]
      rw [ascPochhammer_eval_succ_right n c]
      have hsum :
          ∑ k ∈ range n,
              (-1 : R) ^ (k + 1) * (n.choose (k + 1) : R) *
                (ascPochhammer R (k + 1)).eval b *
                (ascPochhammer R (n - k)).eval (c + (k : R) + 1) =
          ∑ k ∈ range n,
              (c + (n : R)) *
                ((-1 : R) ^ (k + 1) * (n.choose (k + 1) : R) *
                  (ascPochhammer R (k + 1)).eval b *
                  (ascPochhammer R (n - (k + 1))).eval (c + ((k + 1 : ℕ) : R))) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkn : k < n := Finset.mem_range.mp hk
        have hsub : n - k = (n - (k + 1)) + 1 := by omega
        have hnat : k + 1 + (n - (k + 1)) = n := by omega
        have hcast : ((k + 1 : ℕ) : R) + ((n - (k + 1) : ℕ) : R) = (n : R) := by
          rw [← Nat.cast_add, hnat]
        have harg : c + (k : R) + 1 + ((n - (k + 1) : ℕ) : R) = c + (n : R) := by
          push_cast at hcast; linear_combination hcast
        have harg2 : c + ((k + 1 : ℕ) : R) = c + (k : R) + 1 := by push_cast; ring
        have hp : (ascPochhammer R (n - k)).eval (c + (k : R) + 1) =
            (ascPochhammer R (n - (k + 1))).eval (c + (k : R) + 1) * (c + (n : R)) := by
          rw [hsub, ascPochhammer_eval_succ_right, harg]
        rw [hp, harg2]; ring
      rw [hsum]; ring
    rw [hsplit, ascPochhammer_eval_succ_right n (c - b)]
    linear_combination hpart1 + hpart2

/-- Terminating Chu–Vandermonde summation `₂F₁(-n, b; c; 1) = (c - b)_n / (c)_n`. -/
theorem terminating_2F1_chuVandermonde {K : Type*} [Field K] [CharZero K]
    (n : ℕ) (b c : K) (hc : (ascPochhammer K n).eval c ≠ 0) :
    terminatingGeneralized n ![-(n : K), b] ![c] 1 =
      (ascPochhammer K n).eval (c - b) / (ascPochhammer K n).eval c := by
  rw [eq_div_iff hc, terminatingGeneralized_def, Finset.sum_mul, ← chuVandermonde_poly n b c]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  have hck : (ascPochhammer K k).eval c ≠ 0 := ascPochhammer_eval_ne_zero_of_le hkn hc
  have hfk : (k.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hsplit : (ascPochhammer K n).eval c =
      (ascPochhammer K k).eval c * (ascPochhammer K (n - k)).eval (c + k) := by
    rw [← ascPochhammer_eval_add, Nat.add_sub_of_le hkn]
  rw [generalizedCoeff_two_one, hsplit, ← ascPochhammer_eval_neg_natCast_div_factorial n k]
  field_simp [hfk, hck]

/-- Thomae's transformation formula for terminating `₃F₂(1)` (`rotation-su3_v2.tex`,
lines 915–917). -/
theorem terminating_3F2_thomae {K : Type*} [Field K] [CharZero K]
    (n : ℕ) (a b c d : K)
    (hc : (ascPochhammer K n).eval c ≠ 0)
    (hd : (ascPochhammer K n).eval d ≠ 0)
    (hdb : (ascPochhammer K n).eval (d - b) ≠ 0) :
    terminatingGeneralized n ![-(n : K), a, b] ![c, d] 1 =
      ((ascPochhammer K n).eval (d - b) / (ascPochhammer K n).eval d) *
        terminatingGeneralized n ![-(n : K), c - a, b] ![c, 1 + b - d - n] 1 := by
  have he : (ascPochhammer K n).eval (1 + b - d - n) ≠ 0 := by
    have h1 : 1 + b - d - (n : K) = 1 - (d - b) - (n : K) := by ring
    rw [h1, ascPochhammer_eval_one_sub_sub_nat]
    exact mul_ne_zero (pow_ne_zero n (by norm_num)) hdb
  symm
  rw [terminatingGeneralized_def, Finset.mul_sum]
  have hstep1 :
      ∑ k ∈ range (n + 1),
          ((ascPochhammer K n).eval (d - b) / (ascPochhammer K n).eval d) *
            generalizedCoeff ![-(n : K), c - a, b] ![c, 1 + b - d - n] 1 k =
      ∑ k ∈ range (n + 1), ∑ j ∈ range (k + 1),
          ((ascPochhammer K n).eval (d - b) / (ascPochhammer K n).eval d) *
            (((-1 : K) ^ k * (n.choose k : K) * (ascPochhammer K k).eval b /
              (ascPochhammer K k).eval (1 + b - d - n)) *
              ((-1 : K) ^ j * (k.choose j : K) * (ascPochhammer K j).eval a /
                (ascPochhammer K j).eval c)) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    have hck : (ascPochhammer K k).eval c ≠ 0 := ascPochhammer_eval_ne_zero_of_le hkn hc
    have hfk : (k.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hcv := terminating_2F1_chuVandermonde k a c hck
    rw [terminatingGeneralized_def] at hcv
    rw [generalizedCoeff_three_two]
    have hfrac :
        (ascPochhammer K k).eval (-(n : K)) * (ascPochhammer K k).eval (c - a) *
            (ascPochhammer K k).eval b /
          ((k.factorial : K) * (ascPochhammer K k).eval c *
            (ascPochhammer K k).eval (1 + b - d - n)) =
        ((-1 : K) ^ k * (n.choose k : K) * (ascPochhammer K k).eval b /
          (ascPochhammer K k).eval (1 + b - d - n)) *
          ((ascPochhammer K k).eval (c - a) / (ascPochhammer K k).eval c) := by
      rw [← ascPochhammer_eval_neg_natCast_div_factorial n k]; field_simp [hfk, hck]
    rw [hfrac, ← hcv, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hfj : (j.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    rw [generalizedCoeff_two_one, ← ascPochhammer_eval_neg_natCast_div_factorial k j]
    field_simp [hfj]
  have hswap :
      ∀ (f : ℕ → ℕ → K),
        ∑ k ∈ range (n + 1), ∑ j ∈ range (k + 1), f k j =
        ∑ j ∈ range (n + 1), ∑ r ∈ range (n - j + 1), f (j + r) j := by
    intro f
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ => ⟨p.2, p.1 - p.2⟩) ?_ ?_ ?_ ?_
    · intro p hp; simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢; omega
    · rintro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ h
      simp only [Finset.mem_sigma, Finset.mem_range, Sigma.mk.inj_iff, heq_eq_eq] at hp₁ hp₂ h
      have h1 : b₁ = b₂ := h.1
      have h2 : a₁ = a₂ := by omega
      subst h1; subst h2; rfl
    · intro q hq
      simp only [Finset.mem_sigma, Finset.mem_range] at hq
      exact ⟨⟨q.1 + q.2, q.1⟩, by simp only [Finset.mem_sigma, Finset.mem_range]; omega,
        by ext <;> simp⟩
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_range] at hp
      have hadd : p.2 + (p.1 - p.2) = p.1 := by omega
      simp [hadd]
  rw [hstep1, hswap, terminatingGeneralized_def]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjn : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have her : (ascPochhammer K (n - j)).eval (1 + b - d - n + j) ≠ 0 :=
    ascPochhammer_eval_shift_ne_zero_of_le hjn he
  have hcv2 := terminating_2F1_chuVandermonde (n - j) (b + j) (1 + b - d - n + j) her
  rw [terminatingGeneralized_def] at hcv2
  have hfactor :
      ∑ r ∈ range (n - j + 1),
          ((ascPochhammer K n).eval (d - b) / (ascPochhammer K n).eval d) *
            (((-1 : K) ^ (j + r) * (n.choose (j + r) : K) * (ascPochhammer K (j + r)).eval b /
              (ascPochhammer K (j + r)).eval (1 + b - d - n)) *
              ((-1 : K) ^ j * ((j + r).choose j : K) * (ascPochhammer K j).eval a /
                (ascPochhammer K j).eval c)) =
      (((ascPochhammer K n).eval (d - b) / (ascPochhammer K n).eval d) *
          ((n.choose j : K) * (ascPochhammer K j).eval a * (ascPochhammer K j).eval b /
            ((ascPochhammer K j).eval c * (ascPochhammer K j).eval (1 + b - d - n)))) *
        (∑ r ∈ range (n - j + 1),
          generalizedCoeff ![-((n - j : ℕ) : K), b + j] ![1 + b - d - n + j] 1 r) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hch_mul : (n.choose (j + r) : K) * ((j + r).choose j : K) =
        (n.choose j : K) * ((n - j).choose r : K) := by
      have hnat : n.choose (j + r) * (j + r).choose j = n.choose j * (n - j).choose r := by
        simpa [Nat.add_sub_cancel_left] using Nat.choose_mul (n := n) (Nat.le_add_right j r)
      exact_mod_cast hnat
    have hfr : (r.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
    have hsign : (-1 : K) ^ (j + r) * (-1 : K) ^ j = (-1 : K) ^ r := by
      rw [pow_add]
      have : (-1 : K) ^ j * (-1 : K) ^ j = 1 := by rw [← mul_pow]; norm_num
      linear_combination (-1 : K) ^ r * this
    rw [generalizedCoeff_two_one, ascPochhammer_eval_add j r b,
      ascPochhammer_eval_add j r (1 + b - d - n)]
    have hterm_r :
        (ascPochhammer K r).eval (-((n - j : ℕ) : K)) * (ascPochhammer K r).eval (b + j) /
          ((r.factorial : K) * (ascPochhammer K r).eval (1 + b - d - n + j)) =
        (-1 : K) ^ r * ((n - j).choose r : K) * (ascPochhammer K r).eval (b + j) /
          (ascPochhammer K r).eval (1 + b - d - n + j) := by
      rw [← ascPochhammer_eval_neg_natCast_div_factorial (n - j) r]; field_simp [hfr]
    rw [hterm_r]
    calc
      _ = ((ascPochhammer K n).eval (d - b) / (ascPochhammer K n).eval d) *
            (((-1 : K) ^ (j + r) * (-1 : K) ^ j) *
              ((n.choose (j + r) : K) * ((j + r).choose j : K)) *
              (ascPochhammer K j).eval a * (ascPochhammer K j).eval b *
              (ascPochhammer K r).eval (b + j) /
              ((ascPochhammer K j).eval c * (ascPochhammer K j).eval (1 + b - d - n) *
                (ascPochhammer K r).eval (1 + b - d - n + j))) := by ring
      _ = _ := by rw [hsign, hch_mul]; ring
  rw [hfactor, hcv2, generalizedCoeff_three_two]
  have he_prod :
      (ascPochhammer K j).eval (1 + b - d - n) *
        (ascPochhammer K (n - j)).eval (1 + b - d - n + j) =
      (-1 : K) ^ n * (ascPochhammer K n).eval (d - b) := by
    rw [← ascPochhammer_eval_add, Nat.add_sub_of_le hjn]
    have h1 : 1 + b - d - (n : K) = 1 - (d - b) - (n : K) := by ring
    rw [h1, ascPochhammer_eval_one_sub_sub_nat]
  have hd_flip :
      (ascPochhammer K (n - j)).eval (1 + b - d - n + j - (b + j)) =
      (-1 : K) ^ (n - j) * (ascPochhammer K (n - j)).eval (d + j) := by
    have h1 : 1 + b - d - (n : K) + (j : K) - (b + (j : K)) =
        1 - (d + (j : K)) - ((n - j : ℕ) : K) := by
      have : (j : K) + ((n - j : ℕ) : K) = (n : K) := by exact_mod_cast Nat.add_sub_of_le hjn
      linear_combination this
    rw [h1, ascPochhammer_eval_one_sub_sub_nat]
  have hd_prod :
      (ascPochhammer K n).eval d =
      (ascPochhammer K j).eval d * (ascPochhammer K (n - j)).eval (d + j) := by
    rw [← ascPochhammer_eval_add, Nat.add_sub_of_le hjn]
  have hdj : (ascPochhammer K j).eval d ≠ 0 := ascPochhammer_eval_ne_zero_of_le hjn hd
  have hdr : (ascPochhammer K (n - j)).eval (d + j) ≠ 0 :=
    ascPochhammer_eval_shift_ne_zero_of_le hjn hd
  have hfj : (j.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hsign2 : (-1 : K) ^ (n - j) / (-1 : K) ^ n = (-1 : K) ^ j := by
    have hpow : (-1 : K) ^ n = (-1 : K) ^ j * (-1 : K) ^ (n - j) := by
      rw [← pow_add, Nat.add_sub_of_le hjn]
    have h1 : (-1 : K) ^ j * (-1 : K) ^ j = 1 := by rw [← mul_pow]; norm_num
    rw [hpow, div_eq_iff (mul_ne_zero (pow_ne_zero j (by norm_num))
      (pow_ne_zero (n - j) (by norm_num)))]
    linear_combination (-1 : K) ^ (n - j) * h1.symm
  have hcancel_e :
      (ascPochhammer K n).eval (d - b) /
        ((ascPochhammer K j).eval (1 + b - d - n) *
          (ascPochhammer K (n - j)).eval (1 + b - d - n + j)) =
      1 / (-1 : K) ^ n := by
    rw [he_prod, div_eq_div_iff (mul_ne_zero (pow_ne_zero n (by norm_num)) hdb)
      (pow_ne_zero n (by norm_num))]; ring
  have hcancel_d :
      (ascPochhammer K (n - j)).eval (d + j) / (ascPochhammer K n).eval d =
      1 / (ascPochhammer K j).eval d := by
    rw [hd_prod, div_eq_div_iff (mul_ne_zero hdj hdr) hdj]; ring
  rw [hd_flip]
  calc
    _ = ((ascPochhammer K n).eval (d - b) /
            ((ascPochhammer K j).eval (1 + b - d - n) *
              (ascPochhammer K (n - j)).eval (1 + b - d - n + j))) *
          (-1 : K) ^ (n - j) *
          ((ascPochhammer K (n - j)).eval (d + j) / (ascPochhammer K n).eval d) *
          ((n.choose j : K) * (ascPochhammer K j).eval a * (ascPochhammer K j).eval b /
            (ascPochhammer K j).eval c) := by ring
    _ = ((-1 : K) ^ (n - j) / (-1 : K) ^ n) *
          ((n.choose j : K) * (ascPochhammer K j).eval a * (ascPochhammer K j).eval b /
            ((ascPochhammer K j).eval c * (ascPochhammer K j).eval d)) := by
          rw [hcancel_e, hcancel_d]; ring
    _ = ((-1 : K) ^ j * (n.choose j : K)) *
          ((ascPochhammer K j).eval a * (ascPochhammer K j).eval b /
            ((ascPochhammer K j).eval c * (ascPochhammer K j).eval d)) := by
          rw [hsign2]; ring
    _ = _ := by rw [← ascPochhammer_eval_neg_natCast_div_factorial n j]; field_simp [hfj]

/-- Terminating 1-balanced Pfaff–Saalschütz summation on `ℝ`, valid without requiring
`(c - a)_n ≠ 0` (obtained from Thomae's transformation by polynomial continuation in `a`). -/
theorem terminating_3F2_pfaffSaalschutz (n : ℕ) (a b c : ℝ)
    (hc : (ascPochhammer ℝ n).eval c ≠ 0)
    (hcab : (ascPochhammer ℝ n).eval (c - a - b) ≠ 0) :
    terminatingGeneralized n ![-(n : ℝ), a, b] ![c, 1 + a + b - c - n] 1 =
      (ascPochhammer ℝ n).eval (c - a) * (ascPochhammer ℝ n).eval (c - b) /
        ((ascPochhammer ℝ n).eval c * (ascPochhammer ℝ n).eval (c - a - b)) := by
  have hbal_eq : ∀ t : ℝ,
      (ascPochhammer ℝ n).eval (1 + t + b - c - n) =
        (-1 : ℝ) ^ n * (ascPochhammer ℝ n).eval (c - t - b) := fun t => by
    have h1 : 1 + t + b - c - (n : ℝ) = 1 - (c - t - b) - (n : ℝ) := by ring
    rw [h1, ascPochhammer_eval_one_sub_sub_nat]
  let P : Polynomial ℝ :=
    ∑ k ∈ range (n + 1),
      Polynomial.C (((ascPochhammer ℝ k).eval (-(n : ℝ)) * (ascPochhammer ℝ k).eval b) /
        ((k.factorial : ℝ) * (ascPochhammer ℝ k).eval c)) *
      ascPochhammer ℝ k *
      (ascPochhammer ℝ (n - k)).comp (Polynomial.X + Polynomial.C (1 + b - c - (n : ℝ) + k))
  let Q : Polynomial ℝ :=
    Polynomial.C ((-1 : ℝ) ^ n * (ascPochhammer ℝ n).eval (c - b) / (ascPochhammer ℝ n).eval c) *
    (ascPochhammer ℝ n).comp (Polynomial.C c - Polynomial.X)
  have hP_eval : ∀ t : ℝ, (ascPochhammer ℝ n).eval (c - t - b) ≠ 0 →
      P.eval t = (ascPochhammer ℝ n).eval (1 + t + b - c - n) *
        terminatingGeneralized n ![-(n : ℝ), t, b] ![c, 1 + t + b - c - n] 1 := by
    intro t ht
    have hd : (ascPochhammer ℝ n).eval (1 + t + b - c - n) ≠ 0 := by
      rw [hbal_eq]; exact mul_ne_zero (pow_ne_zero n (by norm_num)) ht
    change Polynomial.evalRingHom t P = _
    rw [map_sum, terminatingGeneralized_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    have hdk : (ascPochhammer ℝ k).eval (1 + t + b - c - n) ≠ 0 :=
      ascPochhammer_eval_ne_zero_of_le hkn hd
    have hsplit : (ascPochhammer ℝ n).eval (1 + t + b - c - n) =
        (ascPochhammer ℝ k).eval (1 + t + b - c - n) *
          (ascPochhammer ℝ (n - k)).eval (1 + t + b - c - n + k) := by
      rw [← ascPochhammer_eval_add, Nat.add_sub_of_le hkn]
    have harg : t + (1 + b - c - (n : ℝ) + (k : ℝ)) = 1 + t + b - c - (n : ℝ) + (k : ℝ) := by
      ring
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, generalizedCoeff_three_two,
      harg, hsplit]
    field_simp [hdk]
  have hPQ_good : ∀ t : ℝ,
      (ascPochhammer ℝ n).eval (c - t) ≠ 0 → (ascPochhammer ℝ n).eval (c - t - b) ≠ 0 →
      P.eval t = Q.eval t := by
    intro t hct hctb
    have hd : (ascPochhammer ℝ n).eval (1 + t + b - c - n) ≠ 0 := by
      rw [hbal_eq]; exact mul_ne_zero (pow_ne_zero n (by norm_num)) hctb
    have hdb : (ascPochhammer ℝ n).eval ((1 + t + b - c - n) - b) ≠ 0 := by
      have h1 : (1 + t + b - c - (n : ℝ)) - b = 1 - (c - t) - (n : ℝ) := by ring
      rw [h1, ascPochhammer_eval_one_sub_sub_nat]
      exact mul_ne_zero (pow_ne_zero n (by norm_num)) hct
    have hcancel :
        terminatingGeneralized n ![-(n : ℝ), c - t, b]
          ![c, 1 + b - (1 + t + b - c - n) - n] 1 =
        terminatingGeneralized n ![-(n : ℝ), b] ![c] 1 := by
      simp only [terminatingGeneralized_def]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hctk : (ascPochhammer ℝ k).eval (c - t) ≠ 0 :=
        ascPochhammer_eval_ne_zero_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) hct
      have harg : 1 + b - (1 + t + b - c - (n : ℝ)) - (n : ℝ) = c - t := by ring
      rw [generalizedCoeff_three_two, generalizedCoeff_two_one, harg]
      field_simp [hctk]
    rw [hP_eval t hctb, terminating_3F2_thomae n t b c (1 + t + b - c - n) hc hd hdb, hcancel,
      terminating_2F1_chuVandermonde n b c hc]
    have hnum : (ascPochhammer ℝ n).eval ((1 + t + b - c - n) - b) =
        (-1 : ℝ) ^ n * (ascPochhammer ℝ n).eval (c - t) := by
      have h1 : (1 + t + b - c - (n : ℝ)) - b = 1 - (c - t) - (n : ℝ) := by ring
      rw [h1, ascPochhammer_eval_one_sub_sub_nat]
    simp only [Q, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_sub,
      Polynomial.eval_X, hnum]
    field_simp [hd, hc]
  have hPQ : P = Q := by
    apply sub_eq_zero.mp
    apply Polynomial.eq_zero_of_infinite_isRoot
    let f : ℕ → ℝ := fun m => min c (c - b) - 1 - (m : ℝ)
    have hf_inj : Function.Injective f := fun m₁ m₂ h => by
      exact_mod_cast (by simp only [f] at h; linarith : (m₁ : ℝ) = (m₂ : ℝ))
    refine (Set.infinite_range_of_injective hf_inj).mono ?_
    rintro _ ⟨m, rfl⟩
    simp only [Set.mem_ofPred_eq, Polynomial.IsRoot, Polynomial.eval_sub, sub_eq_zero]
    exact hPQ_good (f m)
      (ascPochhammer_eval_ne_zero_of_pos
        (by have := min_le_left c (c - b); simp only [f]; linarith [Nat.cast_nonneg (α := ℝ) m]) n)
      (ascPochhammer_eval_ne_zero_of_pos
        (by have := min_le_right c (c - b); simp only [f]; linarith [Nat.cast_nonneg (α := ℝ) m]) n)
  have heval := congrArg (Polynomial.eval a) hPQ
  rw [hP_eval a hcab, hbal_eq a] at heval
  simp only [Q, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_sub,
    Polynomial.eval_X] at heval
  rw [eq_div_iff (mul_ne_zero hc hcab)]
  have hmul := congrArg (· * (ascPochhammer ℝ n).eval c) heval
  field_simp [hc] at hmul
  linear_combination hmul

private theorem terminating4F3One_eq_zero_of_cancel {n k : ℕ} {a₁ a₂ a₃ b₁ b₂ b₃ : ℝ}
    (ha3 : a₃ = b₃)
    (hbal : b₁ + b₂ = 1 - (n : ℝ) + a₁ + a₂)
    (hb1 : (ascPochhammer ℝ n).eval b₁ ≠ 0)
    (hb2 : (ascPochhammer ℝ n).eval b₂ ≠ 0)
    (hb3 : (ascPochhammer ℝ n).eval b₃ ≠ 0)
    (hdiff : b₁ - a₂ = -(k : ℝ))
    (hkn : k < n) :
    terminating4F3One n a₁ a₂ a₃ b₁ b₂ b₃ = 0 := by
  have hred :
      terminating4F3One n a₁ a₂ a₃ b₁ b₂ b₃ =
        terminatingGeneralized n ![-(n : ℝ), a₁, a₂] ![b₁, 1 + a₁ + a₂ - b₁ - n] 1 := by
    rw [terminating4F3One_def, terminatingGeneralized_def, terminatingGeneralized_def]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hb3j : (ascPochhammer ℝ j).eval b₃ ≠ 0 :=
      ascPochhammer_eval_ne_zero_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) hb3
    have hb2' : 1 + a₁ + a₂ - b₁ - (n : ℝ) = b₂ := by linarith
    rw [generalizedCoeff_four_three, generalizedCoeff_three_two, ha3, hb2', one_pow, mul_one]
    field_simp [hb3j]
  have hcab : (ascPochhammer ℝ n).eval (b₁ - a₁ - a₂) ≠ 0 := by
    intro h0; apply hb2
    have h1 : b₂ = 1 - (b₁ - a₁ - a₂) - (n : ℝ) := by linarith
    rw [h1, ascPochhammer_eval_one_sub_sub_nat, h0, mul_zero]
  rw [hred, terminating_3F2_pfaffSaalschutz n a₁ a₂ b₁ hb1 hcab, hdiff,
    ascPochhammer_eval_neg_natCast_eq_zero_of_lt hkn, mul_zero, zero_div]

/-- Boundary vanishing for `racahTilde` when `n + β = 0` (canceling `n + α + β + 1 = α + 1`) and
`γ + 1 + x = -k` with `k < n` (used at the GT boundary `Λ.k22 = w.b` in `eq:quatre_racah`). -/
theorem racahTilde_eq_zero_of_cancel_alpha {n x k : ℕ} {α β γ δ : ℝ}
    (hn : (n : ℝ) ≤ min (min (-α - 1) (-β - δ - 1)) (-γ - 1))
    (hx : (x : ℝ) ≤ min (min (-α - 1) (-β - δ - 1)) (-γ - 1))
    (hnb : (n : ℝ) + β = 0) (hγx : γ + 1 + (x : ℝ) = -(k : ℝ)) (hkn : k < n) :
    racahTilde (n : ℤ) (x : ℤ) α β γ δ = 0 := by
  rw [racahTilde_eq_terminating4F3One hn hx]
  have hperm :
      terminating4F3One n ((n : ℝ) + α + β + 1) (-(x : ℝ)) ((x : ℝ) + γ + δ + 1)
        (α + 1) (β + δ + 1) (γ + 1) =
      terminating4F3One n ((x : ℝ) + γ + δ + 1) (-(x : ℝ)) ((n : ℝ) + α + β + 1)
        (γ + 1) (β + δ + 1) (α + 1) := by
    simp only [terminating4F3One_def, terminatingGeneralized_def]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [generalizedCoeff_four_three]; ring
  rw [hperm]
  exact terminating4F3One_eq_zero_of_cancel (by linarith) (by linarith)
    (ascPochhammer_eval_ne_zero_of_le_neg (by linarith [le_trans hn (min_le_right _ _)]))
    (ascPochhammer_eval_ne_zero_of_le_neg
      (by linarith [le_trans hn (le_trans (min_le_left _ _) (min_le_right _ _))]))
    (ascPochhammer_eval_ne_zero_of_le_neg
      (by linarith [le_trans hn (le_trans (min_le_left _ _) (min_le_left _ _))]))
    (by linarith) hkn

/-- Boundary vanishing for `racahTilde` when `n + α + β = γ` (canceling `n + α + β + 1 = γ + 1`)
and `α + 1 + x = -k` with `k < n` (used at the GT boundary `Λ.k11 = 0` in `eq:quatre_racah`). -/
theorem racahTilde_eq_zero_of_cancel_gamma {n x k : ℕ} {α β γ δ : ℝ}
    (hn : (n : ℝ) ≤ min (min (-α - 1) (-β - δ - 1)) (-γ - 1))
    (hx : (x : ℝ) ≤ min (min (-α - 1) (-β - δ - 1)) (-γ - 1))
    (hnγ : (n : ℝ) + α + β = γ) (hαx : α + 1 + (x : ℝ) = -(k : ℝ)) (hkn : k < n) :
    racahTilde (n : ℤ) (x : ℤ) α β γ δ = 0 := by
  rw [racahTilde_eq_terminating4F3One hn hx]
  have hperm :
      terminating4F3One n ((n : ℝ) + α + β + 1) (-(x : ℝ)) ((x : ℝ) + γ + δ + 1)
        (α + 1) (β + δ + 1) (γ + 1) =
      terminating4F3One n ((x : ℝ) + γ + δ + 1) (-(x : ℝ)) ((n : ℝ) + α + β + 1)
        (α + 1) (β + δ + 1) (γ + 1) := by
    simp only [terminating4F3One_def, terminatingGeneralized_def]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [generalizedCoeff_four_three]; ring
  rw [hperm]
  exact terminating4F3One_eq_zero_of_cancel (by linarith) (by linarith)
    (ascPochhammer_eval_ne_zero_of_le_neg
      (by linarith [le_trans hn (le_trans (min_le_left _ _) (min_le_left _ _))]))
    (ascPochhammer_eval_ne_zero_of_le_neg
      (by linarith [le_trans hn (le_trans (min_le_left _ _) (min_le_right _ _))]))
    (ascPochhammer_eval_ne_zero_of_le_neg (by linarith [le_trans hn (min_le_right _ _)]))
    (by linarith) hkn

/-- Boundary vanishing for `racahTilde` when `x + δ = 0` (canceling `x + γ + δ + 1 = γ + 1`) and
`α + 1 + x = -k` with `k < n` (used at the GT boundary `Λ'.k11 = 0` in Wilson `(4.13)`). -/
theorem racahTilde_eq_zero_of_cancel_x_gamma {n x k : ℕ} {α β γ δ : ℝ}
    (hn : (n : ℝ) ≤ min (min (-α - 1) (-β - δ - 1)) (-γ - 1))
    (hx : (x : ℝ) ≤ min (min (-α - 1) (-β - δ - 1)) (-γ - 1))
    (hxδ : (x : ℝ) + δ = 0) (hαx : α + 1 + (x : ℝ) = -(k : ℝ)) (hkn : k < n) :
    racahTilde (n : ℤ) (x : ℤ) α β γ δ = 0 := by
  rw [racahTilde_eq_terminating4F3One hn hx]
  exact terminating4F3One_eq_zero_of_cancel (by linarith) (by linarith)
    (ascPochhammer_eval_ne_zero_of_le_neg
      (by linarith [le_trans hn (le_trans (min_le_left _ _) (min_le_left _ _))]))
    (ascPochhammer_eval_ne_zero_of_le_neg
      (by linarith [le_trans hn (le_trans (min_le_left _ _) (min_le_right _ _))]))
    (ascPochhammer_eval_ne_zero_of_le_neg (by linarith [le_trans hn (min_le_right _ _)]))
    (by linarith) hkn

/-- Reduction of the Racah polynomial in `tauMat` to the terminating `₃F₂(1)` series `eq:int2`
(`rotation-su3_v2.tex`, line 911) for symmetric representations (`w.b = 0`). -/
theorem racahTilde_symmetric_eq_3F2 (w : Sl3Weight) (hw : w.IsSymmetric)
    (Λ Λ' : Sl3GTPattern w)
    (h1 : Λ'.k22 + Λ'.k11 = Λ.k22 + Λ.k11)
    (h2 : Λ.k21 + Λ.k22 + Λ'.k21 = Λ'.k11 + w.a) :
    racahTilde (Λ.d31_21 : ℤ) (Λ'.d31_21 : ℤ)
        (w.l32 - w.l31 - 1) (Λ.l21 + Λ.l22 + w.l33 - 1)
        (Λ.l11 - w.l31 - 1) (-(Λ.l21 + Λ.l22) - w.l31 - 1) =
      terminatingGeneralized Λ.d31_21
        ![-(Λ.d31_21 : ℝ), 3 * w.l32 - 1, Λ.l11 - Λ.l21]
        ![Λ.l11 + 2 * w.l32, 3 * w.l32] 1 := by
  rw [racahTilde_gt_eq_terminating4F3One w Λ Λ' h1, terminating4F3One_def]
  have hb0 : w.b = 0 := (Sl3Weight.isSymmetric_iff w).mp hw
  have hk22 : Λ.k22 = 0 := Nat.eq_zero_of_le_zero (hb0 ▸ Λ.hk22)
  have hk22' : Λ'.k22 = 0 := Nat.eq_zero_of_le_zero (hb0 ▸ Λ'.hk22)
  have hnd_r : (Λ.d31_21 : ℝ) + (Λ.k21 : ℝ) = (w.a : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel Λ.hk21
  have hxd_r : (Λ'.d31_21 : ℝ) + (Λ.k11 : ℝ) = (Λ.k21 : ℝ) := by
    have := Λ.hk21; have := Λ'.hk21
    exact_mod_cast (by change (w.a - Λ'.k21) + Λ.k11 = Λ.k21; omega : Λ'.d31_21 + Λ.k11 = Λ.k21)
  have hβδ_ne : (ascPochhammer ℝ Λ.d31_21).eval
      ((Λ.l21 + Λ.l22 + w.l33 - 1) + (-(Λ.l21 + Λ.l22) - w.l31 - 1) + 1) ≠ 0 :=
    ascPochhammer_eval_ne_zero_of_le_neg (by
      simp only [Sl3Weight.l31_def, Sl3Weight.l33_def, hb0]; push_cast
      linarith [Nat.cast_nonneg (α := ℝ) Λ.k21])
  have ha1 : (Λ.d31_21 : ℝ) + (w.l32 - w.l31 - 1) + (Λ.l21 + Λ.l22 + w.l33 - 1) + 1 =
      3 * w.l32 - 1 := by
    simp only [Sl3GTPattern.l21_def, Sl3GTPattern.l22_def, Sl3Weight.l31_def, Sl3Weight.l32_def,
      Sl3Weight.l33_def, hb0, hk22]; push_cast; linarith
  have ha2 : -(Λ'.d31_21 : ℝ) = Λ.l11 - Λ.l21 := by
    simp only [Sl3GTPattern.l11_def, Sl3GTPattern.l21_def, Sl3GTPattern.l22_def,
      Sl3Weight.l32_def, Sl3Weight.l33_def, hb0, hk22]; push_cast; linarith
  have ha3 : (Λ'.d31_21 : ℝ) + (Λ.l11 - w.l31 - 1) + (-(Λ.l21 + Λ.l22) - w.l31 - 1) + 1 =
      (Λ.l21 + Λ.l22 + w.l33 - 1) + (-(Λ.l21 + Λ.l22) - w.l31 - 1) + 1 := by
    simp only [Sl3GTPattern.l11_def, Sl3GTPattern.l21_def, Sl3GTPattern.l22_def,
      Sl3Weight.l31_def, Sl3Weight.l32_def, Sl3Weight.l33_def, hb0, hk22]; push_cast; linarith
  have hb1 : (w.l32 - w.l31 - 1) + 1 = 3 * w.l32 := by
    simp only [Sl3Weight.l31_def, Sl3Weight.l32_def, hb0]; push_cast; ring
  have hb3 : (Λ.l11 - w.l31 - 1) + 1 = Λ.l11 + 2 * w.l32 := by
    simp only [Sl3Weight.l31_def, Sl3Weight.l32_def, hb0]; push_cast; ring
  simp only [terminatingGeneralized_def]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hβδk : (ascPochhammer ℝ k).eval
      ((Λ.l21 + Λ.l22 + w.l33 - 1) + (-(Λ.l21 + Λ.l22) - w.l31 - 1) + 1) ≠ 0 :=
    ascPochhammer_eval_ne_zero_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) hβδ_ne
  rw [generalizedCoeff_four_three, generalizedCoeff_three_two, ha1, ha2, ha3, hb1, hb3, one_pow,
    mul_one]
  field_simp [hβδk]

/-- Explicit Pochhammer evaluation of the symmetric-representation Racah polynomial
(`rotation-su3_v2.tex`, lines 920–924), proved via Thomae's transformation and Chu–Vandermonde. -/
theorem racahTilde_symmetric_eval (w : Sl3Weight) (hw : w.IsSymmetric)
    (Λ Λ' : Sl3GTPattern w)
    (h1 : Λ'.k22 + Λ'.k11 = Λ.k22 + Λ.k11)
    (h2 : Λ.k21 + Λ.k22 + Λ'.k21 = Λ'.k11 + w.a) :
    racahTilde (Λ.d31_21 : ℤ) (Λ'.d31_21 : ℤ)
        (w.l32 - w.l31 - 1) (Λ.l21 + Λ.l22 + w.l33 - 1)
        (Λ.l11 - w.l31 - 1) (-(Λ.l21 + Λ.l22) - w.l31 - 1) =
      ((ascPochhammer ℝ Λ.d31_21).eval (3 * w.l32 - Λ.l11 + Λ.l21) *
          (ascPochhammer ℝ Λ.d31_21).eval (2 * w.l32 + Λ.l21)) /
        ((ascPochhammer ℝ Λ.d31_21).eval (3 * w.l32) *
          (ascPochhammer ℝ Λ.d31_21).eval (Λ.l11 + 2 * w.l32)) := by
  rw [racahTilde_symmetric_eq_3F2 w hw Λ Λ' h1 h2]
  have hb0 : w.b = 0 := (Sl3Weight.isSymmetric_iff w).mp hw
  have hk22 : Λ.k22 = 0 := Nat.eq_zero_of_le_zero (hb0 ▸ Λ.hk22)
  have hk11_le : (Λ.k11 : ℝ) ≤ (Λ.k21 : ℝ) := by
    have := Λ.hk11; exact_mod_cast (by omega : Λ.k11 ≤ Λ.k21)
  have hnd : (Λ.d31_21 : ℝ) + (Λ.k21 : ℝ) = (w.a : ℝ) := by exact_mod_cast Nat.sub_add_cancel Λ.hk21
  have hc_val : Λ.l11 + 2 * w.l32 = (Λ.k11 : ℝ) - (w.a : ℝ) := by
    simp only [Sl3GTPattern.l11_def, Sl3GTPattern.l22_def, Sl3Weight.l32_def, Sl3Weight.l33_def,
      hb0, hk22]; push_cast; ring
  have hd_val : 3 * w.l32 = -(w.a : ℝ) := by simp only [Sl3Weight.l32_def, hb0]; push_cast; ring
  have hb_val : Λ.l11 - Λ.l21 = (Λ.k11 : ℝ) - (Λ.k21 : ℝ) := by
    simp only [Sl3GTPattern.l11_def, Sl3GTPattern.l21_def, Sl3GTPattern.l22_def,
      Sl3Weight.l32_def, Sl3Weight.l33_def, hb0, hk22]; push_cast; ring
  have hc : (ascPochhammer ℝ Λ.d31_21).eval (Λ.l11 + 2 * w.l32) ≠ 0 :=
    ascPochhammer_eval_ne_zero_of_le_neg (by linarith)
  have hd : (ascPochhammer ℝ Λ.d31_21).eval (3 * w.l32) ≠ 0 :=
    ascPochhammer_eval_ne_zero_of_le_neg (by linarith [Nat.cast_nonneg (α := ℝ) Λ.k21])
  have hdb : (ascPochhammer ℝ Λ.d31_21).eval (3 * w.l32 - (Λ.l11 - Λ.l21)) ≠ 0 :=
    ascPochhammer_eval_ne_zero_of_le_neg (by linarith [Nat.cast_nonneg (α := ℝ) Λ.k11])
  rw [terminating_3F2_thomae Λ.d31_21 (3 * w.l32 - 1) (Λ.l11 - Λ.l21)
    (Λ.l11 + 2 * w.l32) (3 * w.l32) hc hd hdb]
  have heq_cancel :
      1 + (Λ.l11 - Λ.l21) - 3 * w.l32 - (Λ.d31_21 : ℝ) = (Λ.l11 + 2 * w.l32) - (3 * w.l32 - 1) := by
    linarith
  have hca_ne : (ascPochhammer ℝ Λ.d31_21).eval ((Λ.l11 + 2 * w.l32) - (3 * w.l32 - 1)) ≠ 0 :=
    ascPochhammer_eval_ne_zero_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) Λ.k11]) _
  have h2F1 :
      terminatingGeneralized Λ.d31_21
        ![-(Λ.d31_21 : ℝ), (Λ.l11 + 2 * w.l32) - (3 * w.l32 - 1), Λ.l11 - Λ.l21]
        ![Λ.l11 + 2 * w.l32, 1 + (Λ.l11 - Λ.l21) - 3 * w.l32 - (Λ.d31_21 : ℝ)] 1 =
      terminatingGeneralized Λ.d31_21
        ![-(Λ.d31_21 : ℝ), Λ.l11 - Λ.l21] ![Λ.l11 + 2 * w.l32] 1 := by
    simp only [terminatingGeneralized_def]
    refine Finset.sum_congr rfl fun k hk => ?_
    set C := (ascPochhammer ℝ k).eval ((Λ.l11 + 2 * w.l32) - (3 * w.l32 - 1))
    have hcak : C ≠ 0 :=
      ascPochhammer_eval_ne_zero_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) hca_ne
    rw [generalizedCoeff_three_two, generalizedCoeff_two_one, heq_cancel]
    change _ * C * _ / (_ * _ * C) = _
    field_simp [hcak]
  rw [h2F1, terminating_2F1_chuVandermonde Λ.d31_21 (Λ.l11 - Λ.l21) (Λ.l11 + 2 * w.l32) hc]
  have harg1 : 3 * w.l32 - (Λ.l11 - Λ.l21) = 3 * w.l32 - Λ.l11 + Λ.l21 := by ring
  have harg2 : (Λ.l11 + 2 * w.l32) - (Λ.l11 - Λ.l21) = 2 * w.l32 + Λ.l21 := by ring
  rw [harg1, harg2]; ring

/-- Factorial evaluation of the symmetric-representation Racah polynomial (`w.b = 0`), directly
yielding `eq:1row` once multiplied by `tFactor`. -/
theorem racahTilde_symmetric_eval_factorial (w : Sl3Weight) (hw : w.IsSymmetric)
    (Λ Λ' : Sl3GTPattern w)
    (h1 : Λ'.k22 + Λ'.k11 = Λ.k22 + Λ.k11)
    (h2 : Λ.k21 + Λ.k22 + Λ'.k21 = Λ'.k11 + w.a) :
    racahTilde (Λ.d31_21 : ℤ) (Λ'.d31_21 : ℤ)
        (w.l32 - w.l31 - 1) (Λ.l21 + Λ.l22 + w.l33 - 1)
        (Λ.l11 - w.l31 - 1) (-(Λ.l21 + Λ.l22) - w.l31 - 1) =
      (((w.a - Λ.k21 + Λ.k11).factorial : ℝ) * ((w.a - Λ.k21).factorial : ℝ) *
          (Λ.k21.factorial : ℝ) * ((Λ.k21 - Λ.k11).factorial : ℝ)) /
        ((Λ.k11.factorial : ℝ) * (w.a.factorial : ℝ) * ((w.a - Λ.k11).factorial : ℝ)) := by
  rw [racahTilde_symmetric_eval w hw Λ Λ' h1 h2]
  have hb0 : w.b = 0 := (Sl3Weight.isSymmetric_iff w).mp hw
  have hk22 : Λ.k22 = 0 := Nat.eq_zero_of_le_zero (hb0 ▸ Λ.hk22)
  have hk21 : Λ.k21 ≤ w.a := Λ.hk21
  have hk11 : Λ.k11 ≤ Λ.k21 := by have := Λ.hk11; omega
  have hnd : Λ.d31_21 = w.a - Λ.k21 := rfl
  have hc1 : ((w.a - Λ.k21 + Λ.k11 : ℕ) : ℝ) + (Λ.k21 : ℝ) = (w.a : ℝ) + (Λ.k11 : ℝ) := by
    exact_mod_cast (by omega : (w.a - Λ.k21 + Λ.k11) + Λ.k21 = w.a + Λ.k11)
  have hc2 : ((w.a - Λ.k21 : ℕ) : ℝ) + (Λ.k21 : ℝ) = (w.a : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel hk21
  have hc3 : ((w.a - Λ.k11 : ℕ) : ℝ) + (Λ.k11 : ℝ) = (w.a : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel (le_trans hk11 hk21)
  have ha1 : 3 * w.l32 - Λ.l11 + Λ.l21 = -((w.a - Λ.k21 + Λ.k11 : ℕ) : ℝ) := by
    simp only [Sl3GTPattern.l11_def, Sl3GTPattern.l21_def, Sl3GTPattern.l22_def,
      Sl3Weight.l32_def, Sl3Weight.l33_def, hb0, hk22]; push_cast; linarith
  have ha2 : 2 * w.l32 + Λ.l21 = -((w.a - Λ.k21 : ℕ) : ℝ) := by
    simp only [Sl3GTPattern.l21_def, Sl3Weight.l32_def, hb0]; push_cast; linarith
  have hb1 : 3 * w.l32 = -(w.a : ℝ) := by simp only [Sl3Weight.l32_def, hb0]; push_cast; ring
  have hb2 : Λ.l11 + 2 * w.l32 = -((w.a - Λ.k11 : ℕ) : ℝ) := by
    simp only [Sl3GTPattern.l11_def, Sl3GTPattern.l22_def, Sl3Weight.l32_def, Sl3Weight.l33_def,
      hb0, hk22]; push_cast; linarith
  rw [hnd, ha1, ha2, hb1, hb2,
    ascPochhammer_eval_neg_natCast_eq_factorial_div (by omega : w.a - Λ.k21 ≤ w.a - Λ.k21 + Λ.k11),
    ascPochhammer_eval_neg_natCast_eq_factorial_div (le_rfl : w.a - Λ.k21 ≤ w.a - Λ.k21),
    ascPochhammer_eval_neg_natCast_eq_factorial_div (Nat.sub_le w.a Λ.k21),
    ascPochhammer_eval_neg_natCast_eq_factorial_div (by omega : w.a - Λ.k21 ≤ w.a - Λ.k11)]
  have hs1 : w.a - Λ.k21 + Λ.k11 - (w.a - Λ.k21) = Λ.k11 := by omega
  have hs2 : w.a - Λ.k21 - (w.a - Λ.k21) = 0 := Nat.sub_self _
  have hs3 : w.a - (w.a - Λ.k21) = Λ.k21 := by omega
  have hs4 : w.a - Λ.k11 - (w.a - Λ.k21) = Λ.k21 - Λ.k11 := by omega
  rw [hs1, hs2, hs3, hs4, Nat.factorial_zero, Nat.cast_one]
  have hpow : (-1 : ℝ) ^ (w.a - Λ.k21) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hf1 : (Λ.k11.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf2 : (w.a.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf3 : ((w.a - Λ.k11).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf4 : (Λ.k21.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf5 : ((Λ.k21 - Λ.k11).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [hpow, hf1, hf2, hf3, hf4, hf5]

end
end

end Papers.arxiv_2308_12809
