module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert A. Hearn, William Kretschmer, Tomas
   Rokicki, Benjamin Streeter, Eric Vergo, "Two-Disk Compound Symmetry Groups",
   arXiv:2302.12950, https://arxiv.org/abs/2302.12950. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.NumberTheory.Real.GoldenRatio

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# Algebraic Critical-Radius Expressions, Minimal Polynomials, and Irrationality

Exact algebraic critical-radius formulas from the geometric constructions for
$n \in \{5, 8, 10, 12\}$ together with their monic quartic minimal polynomials over $\mathbb{Q}$ and
irrationality:

* **Closed-form algebraic radii**: `algRadiusFive` ($\sqrt{3 + \varphi}$), `algRadiusEight`
  ($\sqrt{5(2 - \sqrt{2})}$), `algRadiusTen` ($\sqrt{4 - \varphi}$), and `algRadiusTwelve`
  ($\sqrt{2(20 - 11\sqrt{3})}$), together with strict positivity and squaring identities.
* **Exact minimal polynomials over $\mathbb{Q}$**: `minpoly_algRadiusFive` ($X^4 - 7X^2 + 11$),
  `minpoly_algRadiusEight` ($X^4 - 20X^2 + 50$), `minpoly_algRadiusTen` ($X^4 - 7X^2 + 11$), and
  `minpoly_algRadiusTwelve` ($X^4 - 80X^2 + 148$).
* **Irrationality**: `irrational_algRadiusFive`, `irrational_algRadiusEight`,
  `irrational_algRadiusTen`, and `irrational_algRadiusTwelve`.

## Main declarations

* `Papers.arxiv_2302_12950.algRadiusFive`, `Papers.arxiv_2302_12950.algRadiusEight`,
  `Papers.arxiv_2302_12950.algRadiusTen`, `Papers.arxiv_2302_12950.algRadiusTwelve`.
* `Papers.arxiv_2302_12950.minpoly_algRadiusFive`,
  `Papers.arxiv_2302_12950.minpoly_algRadiusEight`,
  `Papers.arxiv_2302_12950.minpoly_algRadiusTen`,
  `Papers.arxiv_2302_12950.minpoly_algRadiusTwelve`.
* `Papers.arxiv_2302_12950.irrational_algRadiusFive`,
  `Papers.arxiv_2302_12950.irrational_algRadiusEight`,
  `Papers.arxiv_2302_12950.irrational_algRadiusTen`,
  `Papers.arxiv_2302_12950.irrational_algRadiusTwelve`.

## Source correspondence

* Section "Geometric Constructions": `algRadiusFive`, `algRadiusTen`, `algRadiusEight`,
  `algRadiusTwelve`.
* Section "Critical Radii": `minpoly_algRadiusFive`,
  `minpoly_algRadiusEight`, `minpoly_algRadiusTen`, `minpoly_algRadiusTwelve`,
  `irrational_algRadiusFive`, `irrational_algRadiusEight`, `irrational_algRadiusTen`,
  `irrational_algRadiusTwelve`.

## Formalization Notes

None.
-/

public section

open scoped Polynomial Real

namespace Papers.arxiv_2302_12950

section AlgebraicRadii

/-- Algebraic critical-radius expression $\sqrt{3 + \varphi}$ for the pentagonal two-disk family
$GG_5$, where $\varphi$ is the golden ratio. -/
noncomputable def algRadiusFive : ℝ :=
  Real.sqrt (3 + Real.goldenRatio)

/-- Definitional unfolding of `algRadiusFive`. -/
theorem algRadiusFive_def : algRadiusFive = Real.sqrt (3 + Real.goldenRatio) := by
  rfl

/-- Algebraic critical-radius expression $\sqrt{5(2 - \sqrt{2})}$ from the octagonal geometric
construction for $GG_8$. -/
noncomputable def algRadiusEight : ℝ :=
  Real.sqrt (5 * (2 - Real.sqrt 2))

/-- Definitional unfolding of `algRadiusEight`. -/
theorem algRadiusEight_def : algRadiusEight = Real.sqrt (5 * (2 - Real.sqrt 2)) := by
  rfl

/-- Algebraic critical-radius expression $\sqrt{4 - \varphi}$ from the decagonal geometric
construction for $GG_{10}$, where $\varphi$ is the golden ratio. -/
noncomputable def algRadiusTen : ℝ :=
  Real.sqrt (4 - Real.goldenRatio)

/-- Definitional unfolding of `algRadiusTen`. -/
theorem algRadiusTen_def : algRadiusTen = Real.sqrt (4 - Real.goldenRatio) := by
  rfl

/-- Algebraic critical-radius expression $\sqrt{2(20 - 11\sqrt{3})}$ from the dodecagonal geometric
construction for $GG_{12}$. -/
noncomputable def algRadiusTwelve : ℝ :=
  Real.sqrt (2 * (20 - 11 * Real.sqrt 3))

/-- Definitional unfolding of `algRadiusTwelve`. -/
theorem algRadiusTwelve_def : algRadiusTwelve = Real.sqrt (2 * (20 - 11 * Real.sqrt 3)) := by
  rfl

/-- `algRadiusFive` is strictly positive. -/
theorem algRadiusFive_pos : 0 < algRadiusFive := by
  rw [algRadiusFive_def]
  exact Real.sqrt_pos.mpr (by linarith [Real.goldenRatio_pos])

private lemma two_sub_sqrt_two_pos : 0 < 2 - Real.sqrt 2 := by
  have h : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt'] <;> norm_num
  linarith

/-- `algRadiusEight` is strictly positive. -/
theorem algRadiusEight_pos : 0 < algRadiusEight := by
  rw [algRadiusEight_def]
  exact Real.sqrt_pos.mpr (mul_pos (by norm_num) two_sub_sqrt_two_pos)

/-- `algRadiusTen` is strictly positive. -/
theorem algRadiusTen_pos : 0 < algRadiusTen := by
  rw [algRadiusTen_def]
  exact Real.sqrt_pos.mpr (by linarith [Real.goldenRatio_lt_two])

private lemma twenty_sub_eleven_sqrt_three_pos : 0 < 20 - 11 * Real.sqrt 3 := by
  have hsq : (11 * Real.sqrt 3) ^ 2 < 20 ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hlt : 11 * Real.sqrt 3 < 20 := by
    nlinarith [Real.sqrt_nonneg 3]
  linarith

/-- `algRadiusTwelve` is strictly positive. -/
theorem algRadiusTwelve_pos : 0 < algRadiusTwelve := by
  rw [algRadiusTwelve_def]
  exact Real.sqrt_pos.mpr (mul_pos (by norm_num) twenty_sub_eleven_sqrt_three_pos)

/-- Square of `algRadiusFive`: `algRadiusFive ^ 2 = 3 + φ`. -/
theorem sq_algRadiusFive : algRadiusFive ^ 2 = 3 + Real.goldenRatio := by
  rw [algRadiusFive_def, Real.sq_sqrt (by linarith [Real.goldenRatio_pos])]

/-- Square of `algRadiusEight`: `algRadiusEight ^ 2 = 5 * (2 - √2)`. -/
theorem sq_algRadiusEight : algRadiusEight ^ 2 = 5 * (2 - Real.sqrt 2) := by
  rw [algRadiusEight_def, Real.sq_sqrt (mul_pos (by norm_num) two_sub_sqrt_two_pos).le]

/-- Square of `algRadiusTen`: `algRadiusTen ^ 2 = 4 - φ`. -/
theorem sq_algRadiusTen : algRadiusTen ^ 2 = 4 - Real.goldenRatio := by
  rw [algRadiusTen_def, Real.sq_sqrt (by linarith [Real.goldenRatio_lt_two])]

/-- Square of `algRadiusTwelve`: `algRadiusTwelve ^ 2 = 2 * (20 - 11 * √3)`. -/
theorem sq_algRadiusTwelve : algRadiusTwelve ^ 2 = 2 * (20 - 11 * Real.sqrt 3) := by
  rw [algRadiusTwelve_def,
    Real.sq_sqrt (mul_pos (by norm_num) twenty_sub_eleven_sqrt_three_pos).le]

private lemma biquadratic_degree {R : Type*} [CommRing R] [Nontrivial R] (a b : R) :
    (Polynomial.X ^ 4 + Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b).degree =
      ((4 : ℕ) : WithBot ℕ) := by
  have h1 : (Polynomial.C a * Polynomial.X ^ 2).degree < (Polynomial.X ^ 4 : R[X]).degree := by
    refine lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le 2 a) ?_
    rw [Polynomial.degree_X_pow]
    decide
  have hdeg1 : (Polynomial.X ^ 4 + Polynomial.C a * Polynomial.X ^ 2).degree =
      ((4 : ℕ) : WithBot ℕ) := by
    rw [Polynomial.degree_add_eq_left_of_degree_lt h1, Polynomial.degree_X_pow]
  have h2 : (Polynomial.C b).degree <
      (Polynomial.X ^ 4 + Polynomial.C a * Polynomial.X ^ 2).degree := by
    refine lt_of_le_of_lt Polynomial.degree_C_le ?_
    rw [hdeg1]
    decide
  rw [Polynomial.degree_add_eq_left_of_degree_lt h2, hdeg1]

private lemma biquadratic_natDegree {R : Type*} [CommRing R] [Nontrivial R] (a b : R) :
    (Polynomial.X ^ 4 + Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b).natDegree = 4 := by
  exact Polynomial.natDegree_eq_of_degree_eq_some (biquadratic_degree a b)

private lemma biquadratic_monic {R : Type*} [CommRing R] (a b : R) :
    (Polynomial.X ^ 4 + Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b).Monic := by
  cases subsingleton_or_nontrivial R
  · exact Subsingleton.elim _ _
  · rw [Polynomial.Monic, Polynomial.leadingCoeff, biquadratic_natDegree]
    simp [Polynomial.coeff_X_pow]

private lemma monic_deg_one_eq {K : Type*} [CommRing K] {g : K[X]} (hg : g.Monic)
    (hd : g.natDegree = 1) :
    g = Polynomial.X + Polynomial.C (g.coeff 0) := by
  ext i
  rcases i with _ | _ | i
  · simp
  · simp [show g.coeff 1 = 1 by rw [← hd]; exact hg.coeff_natDegree]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    have hX : (Polynomial.X : K[X]).coeff (i + 2) = 0 := by
      rw [Polynomial.coeff_X, ite_eq_right_iff.mpr fun h ↦ by omega]
    simp [hX]

private lemma monic_deg_two_eq {K : Type*} [CommRing K] {g : K[X]} (hg : g.Monic)
    (hd : g.natDegree = 2) :
    g = Polynomial.X ^ 2 + Polynomial.C (g.coeff 1) * Polynomial.X + Polynomial.C (g.coeff 0) := by
  ext i
  rcases i with _ | _ | _ | i
  · simp
  · simp
  · simp [show g.coeff 2 = 1 by rw [← hd]; exact hg.coeff_natDegree]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    have hX2 : (Polynomial.X ^ 2 : K[X]).coeff (i + 3) = 0 := by
      rw [Polynomial.coeff_X_pow, ite_eq_right_iff.mpr fun h ↦ by omega]
    have hCX : (Polynomial.C (g.coeff 1) * Polynomial.X).coeff (i + 3) = 0 := by
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X, ite_eq_right_iff.mpr fun h ↦ by omega,
        mul_zero]
    simp [hX2, hCX]

private lemma irreducible_biquadratic_of_field {K : Type*} [Field K] (a b : K)
    (hroot : ∀ x : K, x ^ 4 + a * x ^ 2 + b ≠ 0)
    (hquad : ∀ u v w : K, ¬ (v + w - u ^ 2 = a ∧ u * (w - v) = 0 ∧ v * w = b)) :
    Irreducible (Polynomial.X ^ 4 + Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b) := by
  set p : K[X] := Polynomial.X ^ 4 + Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b
  have hm : p.Monic := biquadratic_monic a b
  have hd : p.natDegree = 4 := biquadratic_natDegree a b
  have hp1 : p ≠ 1 := by
    intro h1
    have h0 := congrArg Polynomial.natDegree h1
    simp [hd] at h0
  rw [hm.irreducible_iff_natDegree']
  refine ⟨hp1, fun f g hf hg hfg hgd ↦ ?_⟩
  rw [hd, Finset.mem_Ioc] at hgd
  have hmul_deg : f.natDegree + g.natDegree = 4 := by
    rw [← hf.natDegree_mul hg, hfg, hd]
  have hgd_cases : g.natDegree = 1 ∨ g.natDegree = 2 := by omega
  rcases hgd_cases with hgd1 | hgd2
  · set c := g.coeff 0
    have hg_eq : g = Polynomial.X + Polynomial.C c := monic_deg_one_eq hg hgd1
    have heval := congrArg (Polynomial.eval (-c)) hfg
    rw [hg_eq] at heval
    simp only [p, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C, neg_add_cancel, mul_zero] at heval
    exact hroot (-c) heval.symm
  · have hfd2 : f.natDegree = 2 := by omega
    set u := f.coeff 1
    set v := f.coeff 0
    set u' := g.coeff 1
    set w := g.coeff 0
    have hf_eq : f = Polynomial.X ^ 2 + Polynomial.C u * Polynomial.X + Polynomial.C v :=
      monic_deg_two_eq hf hfd2
    have hg_eq : g = Polynomial.X ^ 2 + Polynomial.C u' * Polynomial.X + Polynomial.C w :=
      monic_deg_two_eq hg hgd2
    have hexpand : f * g =
        Polynomial.X ^ 4 + Polynomial.C (u + u') * Polynomial.X ^ 3 +
          Polynomial.C (v + w + u * u') * Polynomial.X ^ 2 +
          Polynomial.C (u * w + v * u') * Polynomial.X + Polynomial.C (v * w) := by
      rw [hf_eq, hg_eq]
      have hring : (Polynomial.X ^ 2 + Polynomial.C u * Polynomial.X + Polynomial.C v) *
          (Polynomial.X ^ 2 + Polynomial.C u' * Polynomial.X + Polynomial.C w) =
          Polynomial.X ^ 4 + (Polynomial.C u + Polynomial.C u') * Polynomial.X ^ 3 +
            (Polynomial.C v + Polynomial.C w + Polynomial.C u * Polynomial.C u') *
              Polynomial.X ^ 2 +
            (Polynomial.C u * Polynomial.C w + Polynomial.C v * Polynomial.C u') * Polynomial.X +
            Polynomial.C v * Polynomial.C w := by ring
      rw [hring]
      simp [map_add, map_mul]
    have hc3 : u + u' = 0 := by
      have h := congrArg (fun q ↦ q.coeff 3) (hexpand.symm.trans hfg)
      simp only [p, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
        Polynomial.coeff_X, Polynomial.coeff_C] at h
      norm_num at h
      exact h
    have hu' : u' = -u := eq_neg_of_add_eq_zero_right hc3
    have hc2 : v + w - u ^ 2 = a := by
      have h := congrArg (fun q ↦ q.coeff 2) (hexpand.symm.trans hfg)
      simp only [p, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
        Polynomial.coeff_X, Polynomial.coeff_C] at h
      norm_num at h
      rw [hu'] at h
      linear_combination h
    have hc1 : u * (w - v) = 0 := by
      have h := congrArg (fun q ↦ q.coeff 1) (hexpand.symm.trans hfg)
      simp only [p, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
        Polynomial.coeff_X, Polynomial.coeff_C] at h
      norm_num at h
      rw [hu'] at h
      linear_combination h
    have hc0 : v * w = b := by
      have h := congrArg (fun q ↦ q.coeff 0) (hexpand.symm.trans hfg)
      simpa [p, Polynomial.coeff_X_pow] using h
    exact hquad u v w ⟨hc2, hc1, hc0⟩

private lemma minpoly_eq_biquadratic_of_mod_prime (p : ℕ) [Fact p.Prime] (a b : ℤ) {α : ℝ}
    (hroot_mod : ∀ x : ZMod p, x ^ 4 + (a : ZMod p) * x ^ 2 + (b : ZMod p) ≠ 0)
    (hquad_mod : ∀ u v w : ZMod p,
      ¬ (v + w - u ^ 2 = (a : ZMod p) ∧ u * (w - v) = 0 ∧ v * w = (b : ZMod p)))
    (haeval : α ^ 4 + (a : ℝ) * α ^ 2 + (b : ℝ) = 0) :
    minpoly ℚ α = Polynomial.X ^ 4 + Polynomial.C (a : ℚ) * Polynomial.X ^ 2 +
      Polynomial.C (b : ℚ) := by
  let Pℤ : ℤ[X] := Polynomial.X ^ 4 + Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b
  have hmℤ : Pℤ.Monic := biquadratic_monic a b
  have hmap_zmod : Pℤ.map (Int.castRingHom (ZMod p)) =
      Polynomial.X ^ 4 + Polynomial.C (a : ZMod p) * Polynomial.X ^ 2 +
        Polynomial.C (b : ZMod p) := by
    simp [Pℤ]
  have hirr_zmod : Irreducible (Pℤ.map (Int.castRingHom (ZMod p))) := by
    rw [hmap_zmod]
    exact irreducible_biquadratic_of_field (a : ZMod p) (b : ZMod p) hroot_mod hquad_mod
  have hirrℤ : Irreducible Pℤ :=
    hmℤ.irreducible_of_irreducible_map (Int.castRingHom (ZMod p)) Pℤ hirr_zmod
  have hirrℚ : Irreducible (Pℤ.map (Int.castRingHom ℚ)) :=
    (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hmℤ.isPrimitive).mp hirrℤ
  have hmap_rat : Pℤ.map (Int.castRingHom ℚ) =
      Polynomial.X ^ 4 + Polynomial.C (a : ℚ) * Polynomial.X ^ 2 + Polynomial.C (b : ℚ) := by
    simp [Pℤ]
  rw [hmap_rat] at hirrℚ
  symm
  refine minpoly.eq_of_irreducible_of_monic hirrℚ ?_ (biquadratic_monic (a : ℚ) (b : ℚ))
  simpa using haeval

private lemma irrational_of_minpoly_biquadratic {α : ℝ} {a b : ℚ}
    (hmin : minpoly ℚ α =
      Polynomial.X ^ 4 + Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b) :
    Irrational α := by
  rintro ⟨q, rfl⟩
  have hdeg : (minpoly ℚ (q : ℝ)).natDegree = 4 := by
    rw [hmin]
    exact biquadratic_natDegree a b
  have hdvd : minpoly ℚ (q : ℝ) ∣ Polynomial.X - Polynomial.C q := by
    refine minpoly.dvd ℚ (q : ℝ) ?_
    simp
  have hle : (minpoly ℚ (q : ℝ)).natDegree ≤ (Polynomial.X - Polynomial.C q).natDegree :=
    Polynomial.natDegree_le_of_dvd hdvd (Polynomial.X_sub_C_ne_zero q)
  rw [Polynomial.natDegree_X_sub_C, hdeg] at hle
  omega

private lemma mod3_neg7_11_root :
    ∀ x : ZMod 3, x ^ 4 + ((-7 : ℤ) : ZMod 3) * x ^ 2 + ((11 : ℤ) : ZMod 3) ≠ 0 := by
  decide

private lemma mod3_neg7_11_quad :
    ∀ u v w : ZMod 3,
      ¬ (v + w - u ^ 2 = ((-7 : ℤ) : ZMod 3) ∧ u * (w - v) = 0 ∧
        v * w = ((11 : ℤ) : ZMod 3)) := by
  decide

private lemma mod3_neg20_50_root :
    ∀ x : ZMod 3, x ^ 4 + ((-20 : ℤ) : ZMod 3) * x ^ 2 + ((50 : ℤ) : ZMod 3) ≠ 0 := by
  decide

private lemma mod3_neg20_50_quad :
    ∀ u v w : ZMod 3,
      ¬ (v + w - u ^ 2 = ((-20 : ℤ) : ZMod 3) ∧ u * (w - v) = 0 ∧
        v * w = ((50 : ℤ) : ZMod 3)) := by
  decide

private lemma mod5_neg80_148_root :
    ∀ x : ZMod 5, x ^ 4 + ((-80 : ℤ) : ZMod 5) * x ^ 2 + ((148 : ℤ) : ZMod 5) ≠ 0 := by
  decide

private lemma mod5_neg80_148_quad :
    ∀ u v w : ZMod 5,
      ¬ (v + w - u ^ 2 = ((-80 : ℤ) : ZMod 5) ∧ u * (w - v) = 0 ∧
        v * w = ((148 : ℤ) : ZMod 5)) := by
  decide

/-- Minimal polynomial of `algRadiusFive = √(3 + φ)` over `ℚ`: `X ^ 4 - 7 * X ^ 2 + 11`. -/
theorem minpoly_algRadiusFive :
    minpoly ℚ algRadiusFive = Polynomial.X ^ 4 - 7 * Polynomial.X ^ 2 + 11 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have haeval : algRadiusFive ^ 4 + ((-7 : ℤ) : ℝ) * algRadiusFive ^ 2 + ((11 : ℤ) : ℝ) = 0 := by
    have hsq := sq_algRadiusFive
    have hphi := Real.goldenRatio_sq
    calc algRadiusFive ^ 4 + ((-7 : ℤ) : ℝ) * algRadiusFive ^ 2 + ((11 : ℤ) : ℝ)
        = (algRadiusFive ^ 2) ^ 2 - 7 * algRadiusFive ^ 2 + 11 := by push_cast; ring
      _ = (3 + Real.goldenRatio) ^ 2 - 7 * (3 + Real.goldenRatio) + 11 := by rw [hsq]
      _ = Real.goldenRatio ^ 2 - Real.goldenRatio - 1 := by ring
      _ = 0 := by linarith
  have h := minpoly_eq_biquadratic_of_mod_prime 3 (-7) 11
    mod3_neg7_11_root mod3_neg7_11_quad haeval
  rw [h]
  simp only [Int.cast_neg, Int.cast_ofNat, map_neg, map_ofNat]
  ring

/-- Minimal polynomial of `algRadiusTen = √(4 - φ)` over `ℚ`: `X ^ 4 - 7 * X ^ 2 + 11` (identical
to `minpoly ℚ algRadiusFive`, since `3 + φ` and `4 - φ = 3 - ψ` are Galois conjugates). -/
theorem minpoly_algRadiusTen :
    minpoly ℚ algRadiusTen = Polynomial.X ^ 4 - 7 * Polynomial.X ^ 2 + 11 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have haeval : algRadiusTen ^ 4 + ((-7 : ℤ) : ℝ) * algRadiusTen ^ 2 + ((11 : ℤ) : ℝ) = 0 := by
    have hsq := sq_algRadiusTen
    have hphi := Real.goldenRatio_sq
    calc algRadiusTen ^ 4 + ((-7 : ℤ) : ℝ) * algRadiusTen ^ 2 + ((11 : ℤ) : ℝ)
        = (algRadiusTen ^ 2) ^ 2 - 7 * algRadiusTen ^ 2 + 11 := by push_cast; ring
      _ = (4 - Real.goldenRatio) ^ 2 - 7 * (4 - Real.goldenRatio) + 11 := by rw [hsq]
      _ = Real.goldenRatio ^ 2 - Real.goldenRatio - 1 := by ring
      _ = 0 := by linarith
  have h := minpoly_eq_biquadratic_of_mod_prime 3 (-7) 11
    mod3_neg7_11_root mod3_neg7_11_quad haeval
  rw [h]
  simp only [Int.cast_neg, Int.cast_ofNat, map_neg, map_ofNat]
  ring

/-- Minimal polynomial of `algRadiusEight = √(5(2 - √2))` over `ℚ`: `X ^ 4 - 20 * X ^ 2 + 50`. -/
theorem minpoly_algRadiusEight :
    minpoly ℚ algRadiusEight = Polynomial.X ^ 4 - 20 * Polynomial.X ^ 2 + 50 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have haeval :
      algRadiusEight ^ 4 + ((-20 : ℤ) : ℝ) * algRadiusEight ^ 2 + ((50 : ℤ) : ℝ) = 0 := by
    have hsq := sq_algRadiusEight
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    calc algRadiusEight ^ 4 + ((-20 : ℤ) : ℝ) * algRadiusEight ^ 2 + ((50 : ℤ) : ℝ)
        = (algRadiusEight ^ 2) ^ 2 - 20 * algRadiusEight ^ 2 + 50 := by push_cast; ring
      _ = (5 * (2 - Real.sqrt 2)) ^ 2 - 20 * (5 * (2 - Real.sqrt 2)) + 50 := by rw [hsq]
      _ = 25 * (Real.sqrt 2 ^ 2 - 2) := by ring
      _ = 0 := by rw [hs2]; ring
  have h := minpoly_eq_biquadratic_of_mod_prime 3 (-20) 50
    mod3_neg20_50_root mod3_neg20_50_quad haeval
  rw [h]
  simp only [Int.cast_neg, Int.cast_ofNat, map_neg, map_ofNat]
  ring

/-- Minimal polynomial of `algRadiusTwelve = √(2(20 - 11√3))` over `ℚ`:
`X ^ 4 - 80 * X ^ 2 + 148`. -/
theorem minpoly_algRadiusTwelve :
    minpoly ℚ algRadiusTwelve = Polynomial.X ^ 4 - 80 * Polynomial.X ^ 2 + 148 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have haeval :
      algRadiusTwelve ^ 4 + ((-80 : ℤ) : ℝ) * algRadiusTwelve ^ 2 + ((148 : ℤ) : ℝ) = 0 := by
    have hsq := sq_algRadiusTwelve
    have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    calc algRadiusTwelve ^ 4 + ((-80 : ℤ) : ℝ) * algRadiusTwelve ^ 2 + ((148 : ℤ) : ℝ)
        = (algRadiusTwelve ^ 2) ^ 2 - 80 * algRadiusTwelve ^ 2 + 148 := by push_cast; ring
      _ = (2 * (20 - 11 * Real.sqrt 3)) ^ 2 - 80 * (2 * (20 - 11 * Real.sqrt 3)) + 148 := by
          rw [hsq]
      _ = 484 * (Real.sqrt 3 ^ 2 - 3) := by ring
      _ = 0 := by rw [hs3]; ring
  have h := minpoly_eq_biquadratic_of_mod_prime 5 (-80) 148
    mod5_neg80_148_root mod5_neg80_148_quad haeval
  rw [h]
  simp only [Int.cast_neg, Int.cast_ofNat, map_neg, map_ofNat]
  ring

/-- `algRadiusFive` is irrational. -/
theorem irrational_algRadiusFive : Irrational algRadiusFive := by
  refine irrational_of_minpoly_biquadratic (a := -7) (b := 11) ?_
  rw [minpoly_algRadiusFive]
  simp only [map_neg, map_ofNat]
  ring

/-- `algRadiusEight` is irrational. -/
theorem irrational_algRadiusEight : Irrational algRadiusEight := by
  refine irrational_of_minpoly_biquadratic (a := -20) (b := 50) ?_
  rw [minpoly_algRadiusEight]
  simp only [map_neg, map_ofNat]
  ring

/-- `algRadiusTen` is irrational. -/
theorem irrational_algRadiusTen : Irrational algRadiusTen := by
  refine irrational_of_minpoly_biquadratic (a := -7) (b := 11) ?_
  rw [minpoly_algRadiusTen]
  simp only [map_neg, map_ofNat]
  ring

/-- `algRadiusTwelve` is irrational. -/
theorem irrational_algRadiusTwelve : Irrational algRadiusTwelve := by
  refine irrational_of_minpoly_biquadratic (a := -80) (b := 148) ?_
  rw [minpoly_algRadiusTwelve]
  simp only [map_neg, map_ofNat]
  ring

end AlgebraicRadii

end Papers.arxiv_2302_12950
