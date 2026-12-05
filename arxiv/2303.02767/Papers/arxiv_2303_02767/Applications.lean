module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiongyan Wang, Xiao Yao, "Difference
   independence of the Euler gamma function", arXiv:2303.02767v1,
   https://arxiv.org/abs/2303.02767. Original paper copyright (c) 2023 Qiongyan Wang, Xiao Yao,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.RingTheory.Ideal.Span
public import Papers.arxiv_2303_02767.DifferenceIndependence

import Mathlib.Tactic.FinCases

/-!
# Arithmetic-Progression Corollary, Worked Examples, and Sharpness Witnesses

This module formalizes the applications and worked examples accompanying the main difference
independence theorem in Qiongyan Wang and Xiao Yao, "Difference independence of the Euler gamma
function" (`arXiv:2303.02767`):

1. **Arithmetic-progression corollary**: algebraic difference independence of `Γ` along shifts
   `k * α` for `α ∈ ℂ \ ℚ` (`difference_independence_gamma_arithmetic`) and for irrational real
   `α` (`difference_independence_gamma_irrational`).
2. **Two-shift dichotomy and divisor**: for two shifts `(a_0, a_1)`, either `a_1 - a_0 ∉ ℤ` and
   every vanishing polynomial in `ℂ[X, Y, Z]` is zero (`example1_not_int_sub`), or `a_1 - a_0 ∈ ℤ`
   with `a_0.re < a_1.re` and every vanishing polynomial is divisible by
   `Z - (X + a_0)⋯(X + a_1 - 1) Y` (`example1_int_sub_dvd`).
3. **Three-shift worked relation and sharpness**: explicit ideal membership and vanishing of
   `Y W - Z^2 - Y Z` along `(s, Γ(s), Γ(s + 1), Γ(s + 2))`, nonemptiness of `nonIntDiffSet n`,
   and a sharpness witness showing that restricting to `nonIntDiffSet n` is necessary.

## Main declarations
- `Papers.arxiv_2303_02767.difference_independence_gamma_arithmetic`,
  `Papers.arxiv_2303_02767.difference_independence_gamma_irrational`: arithmetic-progression
  corollary.
- `Papers.arxiv_2303_02767.example1Divisor`,
  `Papers.arxiv_2303_02767.example1Divisor_def`,
  `Papers.arxiv_2303_02767.evalGamma_example1Divisor`,
  `Papers.arxiv_2303_02767.example1_not_int_sub`,
  `Papers.arxiv_2303_02767.example1_int_sub_dvd_of_add_nat`,
  `Papers.arxiv_2303_02767.example1_int_sub_dvd`: two-shift dichotomy and divisibility.
- `Papers.arxiv_2303_02767.example2Poly`, `Papers.arxiv_2303_02767.example2Gen1`,
  `Papers.arxiv_2303_02767.example2Gen2`, `Papers.arxiv_2303_02767.example2_identity`,
  `Papers.arxiv_2303_02767.example2_mem_ideal`,
  `Papers.arxiv_2303_02767.example2_vanishing`: explicit relation for shifts `(0, 1, 2)`.
- `Papers.arxiv_2303_02767.nonIntDiffSet_nonempty`,
  `Papers.arxiv_2303_02767.sharpness_unit_shift`: non-vacuity and sharpness witnesses.

## Source correspondence
- `arXiv:2303.02767` (`main.tex`), Section 1: arithmetic-progression corollary, sharpness remark,
  and the two worked examples.
-/

public section

namespace Papers.arxiv_2303_02767

/-! ### Arithmetic-Progression Corollary -/

/-- Algebraic difference independence of `Γ` along arithmetic progressions `k * α` with
`α ∈ ℂ \ ℚ`. -/
theorem difference_independence_gamma_arithmetic {n : ℕ} {α : ℂ}
    (hα : α ∉ Set.range (Rat.cast : ℚ → ℂ)) (P : MvPolynomial (Fin (n + 1)) ℂ)
    (hvan : ∀ s ∈ poleFreeSet (fun k : Fin n => (k : ℂ) * α),
      MvPolynomial.eval
        (Fin.cons s (fun k : Fin n => Complex.Gamma (s + (k : ℂ) * α))) P = 0) :
    P = 0 := by
  refine difference_independence_gamma ?_ P hvan
  rw [mem_nonIntDiffSet_iff]
  intro i j hij m heq
  apply hα
  have hd : (i : ℤ) - (j : ℤ) ≠ 0 := by omega
  have hdC : (((i : ℤ) - (j : ℤ) : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hd
  refine ⟨((m : ℤ) : ℚ) / (((i : ℤ) - (j : ℤ) : ℤ) : ℚ), ?_⟩
  rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast, div_eq_iff hdC]
  rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, mul_sub, mul_comm α _, mul_comm α _, ← heq]

/-- Algebraic difference independence of `Γ` along arithmetic progressions `k * α` for an
irrational real number `α`. -/
theorem difference_independence_gamma_irrational {n : ℕ} {α : ℝ} (hα : Irrational α)
    (P : MvPolynomial (Fin (n + 1)) ℂ)
    (hvan : ∀ s ∈ poleFreeSet (fun k : Fin n => (k : ℂ) * (α : ℂ)),
      MvPolynomial.eval
        (Fin.cons s (fun k : Fin n => Complex.Gamma (s + (k : ℂ) * (α : ℂ)))) P = 0) :
    P = 0 := by
  refine difference_independence_gamma_arithmetic ?_ P hvan
  rintro ⟨q, hq⟩
  apply hα
  refine ⟨q, Complex.ofReal_inj.mp ?_⟩
  simpa [Complex.ofReal_ratCast] using hq

/-! ### Two-Shift Dichotomy and Explicit Divisor -/

/-- The canonical divisor `Z - (X + a_0)(X + a_0 + 1)⋯(X + a_0 + k - 1) Y` in `ℂ[X, Y, Z]`
annihilated by `(s, Γ(s + a_0), Γ(s + a_0 + k))`. -/
noncomputable def example1Divisor (a₀ : ℂ) (k : ℕ) : MvPolynomial (Fin 3) ℂ :=
  MvPolynomial.X 2 -
    (∏ j ∈ Finset.range k, (MvPolynomial.X 0 + MvPolynomial.C (a₀ + (j : ℂ)))) *
      MvPolynomial.X 1

/-- Unfolding characterization of `example1Divisor`. -/
theorem example1Divisor_def (a₀ : ℂ) (k : ℕ) :
    example1Divisor a₀ k =
      MvPolynomial.X 2 -
        (∏ j ∈ Finset.range k, (MvPolynomial.X 0 + MvPolynomial.C (a₀ + (j : ℂ)))) *
          MvPolynomial.X 1 := by
  rfl

/-- Two-variable difference independence: if `a_1 - a_0 ∉ ℤ`, any polynomial `P ∈ ℂ[X, Y, Z]`
vanishing at `(s, Γ(s + a_0), Γ(s + a_1))` on `poleFreeSet ![a_0, a_1]` is zero. -/
theorem example1_not_int_sub {a₀ a₁ : ℂ} (hdiff : ∀ m : ℤ, a₁ - a₀ ≠ (m : ℂ))
    (P : MvPolynomial (Fin 3) ℂ)
    (hvan : ∀ s ∈ poleFreeSet ![a₀, a₁], evalGamma ![a₀, a₁] P s = 0) :
    P = 0 := by
  have ha : ![a₀, a₁] ∈ nonIntDiffSet 2 := by
    rw [mem_nonIntDiffSet_iff]
    intro i j hij m heq
    fin_cases i <;> fin_cases j
    · exact absurd hij (lt_irrefl _)
    · change a₀ - a₁ = (m : ℂ) at heq
      apply hdiff (-m)
      rw [Int.cast_neg, ← heq, neg_sub]
    · exact absurd hij (by decide)
    · exact absurd hij (lt_irrefl _)
  exact difference_independence_gamma ha P fun s hs => (evalGamma_def ![a₀, a₁] P s) ▸ hvan s hs

private lemma gamma_add_nat_eq_prod {z : ℂ} (hz : ∀ m : ℕ, z ≠ -(m : ℂ)) (k : ℕ) :
    Complex.Gamma (z + (k : ℂ)) = (∏ j ∈ Finset.range k, (z + (j : ℂ))) * Complex.Gamma z := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hzk : z + (k : ℂ) ≠ 0 := by
      intro heq
      apply hz k
      exact eq_neg_of_add_eq_zero_left heq
    rw [Finset.prod_range_succ, Nat.cast_succ, ← add_assoc, Complex.Gamma_add_one _ hzk, ih]
    ring

/-- The divisor `example1Divisor a_0 k` vanishes along `(s, Γ(s + a_0), Γ(s + a_0 + k))` on
`poleFreeSet ![a_0, a_0 + k]`. -/
theorem evalGamma_example1Divisor {a₀ : ℂ} (k : ℕ) {s : ℂ}
    (hs : s ∈ poleFreeSet ![a₀, a₀ + (k : ℂ)]) :
    evalGamma ![a₀, a₀ + (k : ℂ)] (example1Divisor a₀ k) s = 0 := by
  have h1 : (1 : Fin 3) = (0 : Fin 2).succ := rfl
  have h2 : (2 : Fin 3) = (1 : Fin 2).succ := rfl
  rw [example1Divisor, evalGamma_sub, evalGamma_mul, h1, h2, evalGamma_X_succ, evalGamma_X_succ]
  have hprod : ∀ m : ℕ, evalGamma ![a₀, a₀ + (k : ℂ)]
      (∏ j ∈ Finset.range m, (MvPolynomial.X 0 + MvPolynomial.C (a₀ + (j : ℂ)))) s =
      ∏ j ∈ Finset.range m, ((s + a₀) + (j : ℂ)) := by
    intro m
    induction m with
    | zero =>
      rw [Finset.prod_range_zero, Finset.prod_range_zero, evalGamma_one]
    | succ m ih =>
      rw [Finset.prod_range_succ, evalGamma_mul, Finset.prod_range_succ, ih,
        evalGamma_add, evalGamma_X_zero, evalGamma_C, add_assoc]
  rw [hprod k]
  have ha0 : (![a₀, a₀ + (k : ℂ)] : Fin 2 → ℂ) 0 = a₀ := rfl
  have ha1 : (![a₀, a₀ + (k : ℂ)] : Fin 2 → ℂ) 1 = a₀ + (k : ℂ) := rfl
  have hs0 : ∀ m : ℕ, s + a₀ ≠ -(m : ℂ) := by
    simpa [ha0] using (mem_poleFreeSet_iff ![a₀, a₀ + (k : ℂ)] s).1 hs 0
  rw [ha0, ha1, show s + (a₀ + (k : ℂ)) = (s + a₀) + (k : ℂ) by ring,
    gamma_add_nat_eq_prod hs0 k, sub_self]

/-- For a nonnegative integer shift `a_1 = a_0 + k`, any polynomial `P ∈ ℂ[X, Y, Z]` vanishing at
`(s, Γ(s + a_0), Γ(s + a_0 + k))` is divisible by `example1Divisor a_0 k`. -/
theorem example1_int_sub_dvd_of_add_nat {a₀ : ℂ} (k : ℕ)
    (P : MvPolynomial (Fin 3) ℂ)
    (hvan : ∀ s ∈ poleFreeSet ![a₀, a₀ + (k : ℂ)],
      evalGamma ![a₀, a₀ + (k : ℂ)] P s = 0) :
    example1Divisor a₀ k ∣ P := by
  let τ : Fin 3 ≃ Fin 3 :=
    { toFun := ![1, 2, 0]
      invFun := ![2, 0, 1]
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun i => by fin_cases i <;> rfl }
  let e : MvPolynomial (Fin 3) ℂ ≃ₐ[ℂ] Polynomial (MvPolynomial (Fin 2) ℂ) :=
    (MvPolynomial.renameEquiv ℂ τ).trans (MvPolynomial.finSuccEquiv ℂ 2)
  have h1 : (1 : Fin 3) = (0 : Fin 2).succ := rfl
  have heX0 : e (MvPolynomial.X 0) = Polynomial.C (MvPolynomial.X 0) := by
    simp only [e, AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X]
    change (MvPolynomial.finSuccEquiv ℂ 2) (MvPolynomial.X (τ 0)) = Polynomial.C (MvPolynomial.X 0)
    have hτ0 : τ 0 = (0 : Fin 2).succ := rfl
    rw [hτ0, MvPolynomial.finSuccEquiv_X_succ]
  have heX1 : e (MvPolynomial.X 1) = Polynomial.C (MvPolynomial.X 1) := by
    simp only [e, AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X]
    change (MvPolynomial.finSuccEquiv ℂ 2) (MvPolynomial.X (τ 1)) = Polynomial.C (MvPolynomial.X 1)
    have hτ1 : τ 1 = (1 : Fin 2).succ := rfl
    rw [hτ1, MvPolynomial.finSuccEquiv_X_succ]
  have heX2 : e (MvPolynomial.X 2) = Polynomial.X := by
    simp only [e, AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X]
    change (MvPolynomial.finSuccEquiv ℂ 2) (MvPolynomial.X (τ 2)) = Polynomial.X
    have hτ2 : τ 2 = 0 := rfl
    rw [hτ2, MvPolynomial.finSuccEquiv_X_zero]
  have heC : ∀ c : ℂ, e (MvPolynomial.C c) = Polynomial.C (MvPolynomial.C c) := fun c => by
    rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]
    rfl
  have hef_all : ∀ m : ℕ,
      e (∏ j ∈ Finset.range m, (MvPolynomial.X 0 + MvPolynomial.C (a₀ + (j : ℂ)))) =
        Polynomial.C
          (∏ j ∈ Finset.range m, (MvPolynomial.X 0 + MvPolynomial.C (a₀ + (j : ℂ)))) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_range_succ, map_mul, ih, map_add, heX0, heC, ← Polynomial.C_add,
        ← Polynomial.C_mul, Finset.prod_range_succ]
  set f : MvPolynomial (Fin 2) ℂ :=
    ∏ j ∈ Finset.range k, (MvPolynomial.X 0 + MvPolynomial.C (a₀ + (j : ℂ)))
  have heD : e (example1Divisor a₀ k) = Polynomial.X - Polynomial.C (f * MvPolynomial.X 1) := by
    rw [example1Divisor, map_sub, map_mul, heX2, hef_all k, heX1, ← Polynomial.C_mul]
  set d : Polynomial (MvPolynomial (Fin 2) ℂ) := e (example1Divisor a₀ k)
  have hd_monic : d.Monic := by
    rw [heD]
    exact Polynomial.monic_X_sub_C _
  have hdiv : e P %ₘ d + d * (e P /ₘ d) = e P := Polynomial.modByMonic_add_div (e P) d
  have hdeg_lt : (e P %ₘ d).degree < ((1 : ℕ) : WithBot ℕ) := by
    have hlt := Polynomial.degree_modByMonic_lt (e P) hd_monic
    have hdeg_d : d.degree = 1 := by
      rw [heD]
      exact Polynomial.degree_X_sub_C _
    rwa [hdeg_d] at hlt
  set r : MvPolynomial (Fin 2) ℂ := (e P %ₘ d).coeff 0
  have hr : e P %ₘ d = Polynomial.C r := by
    by_cases hrem0 : e P %ₘ d = 0
    · simp [r, hrem0]
    · rw [Polynomial.degree_eq_natDegree hrem0] at hdeg_lt
      exact Polynomial.eq_C_of_natDegree_eq_zero (Nat.lt_one_iff.mp (Nat.cast_lt.mp hdeg_lt))
  have hP_decomp : P = e.symm (Polynomial.C r) + example1Divisor a₀ k * e.symm (e P /ₘ d) := by
    have hrem := congrArg e.symm hdiv
    rw [map_add, map_mul, hr, AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply] at hrem
    exact hrem.symm
  have heval_symm : ∀ (q : MvPolynomial (Fin 2) ℂ) (s : ℂ),
      evalGamma ![a₀, a₀ + (k : ℂ)] (e.symm (Polynomial.C q)) s = evalGamma ![a₀] q s := by
    intro q s
    induction q using MvPolynomial.induction_on with
    | C c =>
      have hc : e.symm (Polynomial.C (MvPolynomial.C c)) = MvPolynomial.C c := by
        rw [← heC, AlgEquiv.symm_apply_apply]
      rw [hc, evalGamma_C, evalGamma_C]
    | add q₁ q₂ h₁ h₂ => simp only [map_add, evalGamma_add, h₁, h₂]
    | mul_X q₁ i hq₁ =>
      rw [map_mul, map_mul, evalGamma_mul, evalGamma_mul, hq₁]
      congr 1
      refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => Fin.elim0 k) j) i
      · have h0 : e.symm (Polynomial.C (MvPolynomial.X 0)) = MvPolynomial.X 0 := by
          rw [← heX0, AlgEquiv.symm_apply_apply]
        rw [h0, evalGamma_X_zero, evalGamma_X_zero]
      · have hx1 : e.symm (Polynomial.C (MvPolynomial.X 1)) = MvPolynomial.X 1 := by
          rw [← heX1, AlgEquiv.symm_apply_apply]
        have hidx2 : (1 : Fin 2) = (0 : Fin 1).succ := rfl
        rw [← hidx2, hx1, h1, evalGamma_X_succ, hidx2, evalGamma_X_succ]
        rfl
  have hr_van : ∀ s ∈ poleFreeSet ![a₀, a₀ + (k : ℂ)], s ∈ poleFreeSet ![a₀] →
      MvPolynomial.eval (Fin.cons s (fun i => Complex.Gamma (s + ![a₀] i))) r = 0 := by
    intro s hs _
    have hP0 := hvan s hs
    have hD0 := evalGamma_example1Divisor k hs
    conv_lhs at hP0 => rw [hP_decomp]
    rw [evalGamma_add, evalGamma_mul, hD0, zero_mul, add_zero, heval_symm, evalGamma_def] at hP0
    exact hP0
  have ha₀ : ![a₀] ∈ nonIntDiffSet 1 := by
    rw [mem_nonIntDiffSet_iff]
    intro i j hij
    omega
  have hr0 : r = 0 :=
    difference_independence_gamma_of_isOpen ha₀ r (isOpen_poleFreeSet ![a₀, a₀ + (k : ℂ)])
      (infinite_poleFreeSet ![a₀, a₀ + (k : ℂ)]).nonempty hr_van
  rw [hr0, map_zero, map_zero, zero_add] at hP_decomp
  exact ⟨e.symm (e P /ₘ d), hP_decomp⟩

/-- If `a_1 - a_0 ∈ ℤ` and `a_0.re < a_1.re`, then `a_1 = a_0 + k` for some `k > 0` and
`example1Divisor a_0 k` divides any polynomial `P ∈ ℂ[X, Y, Z]` vanishing at
`(s, Γ(s + a_0), Γ(s + a_1))`. -/
theorem example1_int_sub_dvd {a₀ a₁ : ℂ} (hm : ∃ m : ℤ, a₁ - a₀ = (m : ℂ))
    (hre : a₀.re < a₁.re) (P : MvPolynomial (Fin 3) ℂ)
    (hvan : ∀ s ∈ poleFreeSet ![a₀, a₁], evalGamma ![a₀, a₁] P s = 0) :
    ∃ k : ℕ, 0 < k ∧ a₁ = a₀ + (k : ℂ) ∧ example1Divisor a₀ k ∣ P := by
  obtain ⟨m, hm⟩ := hm
  have hm_re : a₁.re - a₀.re = (m : ℝ) := by
    have h := congrArg Complex.re hm
    simpa using h
  have hm_real : (0 : ℝ) < (m : ℝ) := by linarith
  have hm_pos : (0 : ℤ) < m := Int.cast_pos.mp hm_real
  set k : ℕ := m.toNat
  have hk_pos : 0 < k := Int.lt_toNat.mpr hm_pos
  have hk_cast : (k : ℂ) = (m : ℂ) := by
    have hkZ : (k : ℤ) = m := Int.toNat_of_nonneg (le_of_lt hm_pos)
    exact_mod_cast hkZ
  have ha₁ : a₁ = a₀ + (k : ℂ) := by
    rw [hk_cast]
    exact eq_add_of_sub_eq' hm
  subst ha₁
  exact ⟨k, hk_pos, rfl, example1_int_sub_dvd_of_add_nat k P hvan⟩

/-! ### Three-Shift Worked Relation and Sharpness Witnesses -/

/-- The polynomial `Y W - Z^2 - Y Z` in `ℂ[X, Y, Z, W]`. -/
noncomputable def example2Poly : MvPolynomial (Fin 4) ℂ :=
  MvPolynomial.X 1 * MvPolynomial.X 3 - MvPolynomial.X 2 ^ 2 - MvPolynomial.X 1 * MvPolynomial.X 2

/-- The first difference generator `W - (X + 1) Z` in `ℂ[X, Y, Z, W]`. -/
noncomputable def example2Gen1 : MvPolynomial (Fin 4) ℂ :=
  MvPolynomial.X 3 - (MvPolynomial.X 0 + 1) * MvPolynomial.X 2

/-- The second difference generator `Z - X Y` in `ℂ[X, Y, Z, W]`. -/
noncomputable def example2Gen2 : MvPolynomial (Fin 4) ℂ :=
  MvPolynomial.X 2 - MvPolynomial.X 0 * MvPolynomial.X 1

/-- Explicit algebraic decomposition of `example2Poly` in terms of the shift generators. -/
theorem example2_identity :
    example2Poly =
      MvPolynomial.X 1 * example2Gen1 +
        MvPolynomial.X 2 * (MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.X 2) := by
  unfold example2Poly example2Gen1
  ring

/-- Membership of `example2Poly` in the ideal generated by `example2Gen1` and `example2Gen2`. -/
theorem example2_mem_ideal :
    example2Poly ∈
      Ideal.span ({example2Gen1, example2Gen2} : Set (MvPolynomial (Fin 4) ℂ)) := by
  have h1 : example2Gen1 ∈
      Ideal.span ({example2Gen1, example2Gen2} : Set (MvPolynomial (Fin 4) ℂ)) :=
    Ideal.subset_span (Set.mem_insert _ _)
  have h2 : example2Gen2 ∈
      Ideal.span ({example2Gen1, example2Gen2} : Set (MvPolynomial (Fin 4) ℂ)) :=
    Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hid : example2Poly =
      MvPolynomial.X 1 * example2Gen1 + (-MvPolynomial.X 2) * example2Gen2 := by
    rw [example2_identity, example2Gen2]
    ring
  rw [hid]
  exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ h1) (Ideal.mul_mem_left _ _ h2)

/-- Vanishing of `example2Poly` along `(s, Γ(s), Γ(s + 1), Γ(s + 2))` on
`poleFreeSet ![0, 1, 2]`. -/
theorem example2_vanishing :
    ∀ s ∈ poleFreeSet ![0, 1, 2], evalGamma ![0, 1, 2] example2Poly s = 0 := by
  intro s hs
  have ha0 : (![0, 1, 2] : Fin 3 → ℂ) 0 = 0 := rfl
  have ha1 : (![0, 1, 2] : Fin 3 → ℂ) 1 = 1 := rfl
  have ha2 : (![0, 1, 2] : Fin 3 → ℂ) 2 = 2 := rfl
  have hs0 : s ≠ 0 := by
    simpa [ha0] using (mem_poleFreeSet_iff ![0, 1, 2] s).1 hs 0 0
  have hs1 : s + 1 ≠ 0 := by
    simpa [ha1] using (mem_poleFreeSet_iff ![0, 1, 2] s).1 hs 1 0
  have hg1 : Complex.Gamma (s + 1) = s * Complex.Gamma s := Complex.Gamma_add_one s hs0
  have hg2 : Complex.Gamma (s + 2) = (s + 1) * Complex.Gamma (s + 1) := by
    rw [show s + 2 = (s + 1) + 1 by ring]
    exact Complex.Gamma_add_one (s + 1) hs1
  have hidx1 : (1 : Fin 4) = (0 : Fin 3).succ := rfl
  have hidx2 : (2 : Fin 4) = (1 : Fin 3).succ := rfl
  have hidx3 : (3 : Fin 4) = (2 : Fin 3).succ := rfl
  rw [example2Poly, evalGamma_sub, evalGamma_sub, evalGamma_mul, sq, evalGamma_mul, evalGamma_mul]
  rw [hidx1, hidx2, hidx3, evalGamma_X_succ, evalGamma_X_succ, evalGamma_X_succ]
  rw [ha0, ha1, ha2, add_zero, hg2, hg1]
  ring

/-- Nonemptiness of `nonIntDiffSet n` for every `n : ℕ`. -/
theorem nonIntDiffSet_nonempty (n : ℕ) : (nonIntDiffSet n).Nonempty := by
  refine ⟨fun k : Fin n => (k : ℂ) * Complex.I, ?_⟩
  rw [mem_nonIntDiffSet_iff]
  intro i j hij m heq
  have him : ((i : ℂ) * Complex.I - (j : ℂ) * Complex.I).im = ((m : ℂ)).im :=
    congrArg Complex.im heq
  simp only [Complex.sub_im, Complex.mul_im, Complex.natCast_re, Complex.I_im, mul_one,
    Complex.natCast_im, Complex.I_re, mul_zero, add_zero, Complex.intCast_im] at him
  have hij_eq : i = j := Fin.ext (Nat.cast_injective (sub_eq_zero.mp him))
  exact hij.ne hij_eq

/-- Sharpness witness for unit shift `a = ![0, 1]`: `a ∉ nonIntDiffSet 2` and `Z - X Y` is
nonzero yet vanishes along `(s, Γ(s), Γ(s + 1))` on `poleFreeSet ![0, 1]`. -/
theorem sharpness_unit_shift :
    ∃ (a : Fin 2 → ℂ) (P : MvPolynomial (Fin 3) ℂ),
      a ∉ nonIntDiffSet 2 ∧ P ≠ 0 ∧ (∀ s ∈ poleFreeSet a, evalGamma a P s = 0) := by
  let P : MvPolynomial (Fin 3) ℂ :=
    MvPolynomial.X 2 - MvPolynomial.X 0 * MvPolynomial.X 1
  refine ⟨![0, 1], P, ?_, ?_, ?_⟩
  · intro hmem
    rw [mem_nonIntDiffSet_iff] at hmem
    apply hmem 0 1 (by decide) (-1)
    simp
  · intro h0
    have hev := congrArg (MvPolynomial.eval ![0, 0, (1 : ℂ)]) h0
    simp [P] at hev
  · intro s hs
    have ha0 : (![0, 1] : Fin 2 → ℂ) 0 = 0 := rfl
    have ha1 : (![0, 1] : Fin 2 → ℂ) 1 = 1 := rfl
    have hs0 : s ≠ 0 := by
      simpa [ha0] using (mem_poleFreeSet_iff ![0, 1] s).1 hs 0 0
    have hidx1 : (1 : Fin 3) = (0 : Fin 2).succ := rfl
    have hidx2 : (2 : Fin 3) = (1 : Fin 2).succ := rfl
    rw [evalGamma_sub, evalGamma_mul, evalGamma_X_zero, hidx1, hidx2,
      evalGamma_X_succ, evalGamma_X_succ, ha0, ha1, add_zero, Complex.Gamma_add_one s hs0,
      sub_self]

end Papers.arxiv_2303_02767
end
