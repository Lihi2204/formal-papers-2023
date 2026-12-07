module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James H. Davenport, Matthew England, Scott
   McCallum, Ali K. Uncu, "Iterated Resultants and Rational Functions in Real Quantifier
   Elimination", arXiv:2312.16210 (v2), https://arxiv.org/abs/2312.16210, DOI:
   https://doi.org/10.1007/s11786-025-00606-4. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.RingTheory.MvPolynomial.InertiaForm
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Papers.arxiv_2312_16210.EquationalConstraints
public import TauCeti.Algebra.MvPolynomial.Equiv

import Papers.arxiv_2312_16210.BezoutNonvanishing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.Polynomial.Resultant.Basic

/-!
# Equational Projection Complexity, Worked System, and Bézout Detection

Formalization of Subsections 4.2, 4.4, 4.6, and 4.7 of Davenport, England,
McCallum, and Uncu, *Iterated Resultants and Rational Functions in Real Quantifier Elimination*
(`arXiv:2312.16210v2`), strictly under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Formalization Notes (`arXiv:2312.16210v2`)

* Equation (4.4) (line 346) writes `8(d^4 - d^2)` instead of `8d^4 - 4d^2`
  (counterexample `eqSetting3_discr_counterexample`, repair `eqSetting3_stage2_bounds`).
* Equations (4.5) and (4.6) (lines 350 and 462) write
  `128(d^8 - d^4)` instead of `128d^8 - 16d^4` (counterexamples `eqSetting4_discr_counterexample`
  and `eqSetting_stage3_and_iter_gap`, repair `eqSetting4_and_5_stage3_bounds`).
* Lines 352 and 458 write `\mathcal{O}((2d) d^{2^k})` for `2^{2^k - 1} d^{2^k}`
  (counterexamples `eqProjIter_deg_counterexample` and `eqSetting_stage3_and_iter_gap`, closed
  form `degIter_eq`, `two_mul_degIter_eq`).
-/

public section

namespace Papers.arxiv_2312_16210

open MvPolynomial

private lemma totalDegree_map_le' {σ R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (p : MvPolynomial σ R) : (MvPolynomial.map φ p).totalDegree ≤ p.totalDegree := by
  classical
  refine Finset.sup_le fun m hm ↦ MvPolynomial.le_totalDegree ?_
  rw [mem_support_iff, coeff_map] at hm
  exact mem_support_iff.mpr fun h ↦ hm (by rw [h, map_zero])

private lemma natDegree_aeval_le_totalDegree {n : ℕ} (v : Fin n → Polynomial ℤ)
    (hv : ∀ i, (v i).natDegree ≤ 1) (p : MvPolynomial (Fin n) ℤ) :
    (MvPolynomial.aeval v p).natDegree ≤ p.totalDegree := by
  conv_lhs => rw [p.as_sum, map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm ↦ ?_
  rw [MvPolynomial.monomial_eq, map_mul, aeval_C, Polynomial.algebraMap_eq, Finsupp.prod, map_prod]
  refine (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_prod_le _ _).trans ?_)
  calc ∑ i ∈ m.support, (aeval v (X i ^ m i)).natDegree
      ≤ ∑ i ∈ m.support, m i := Finset.sum_le_sum fun i _ ↦ by
        rw [map_pow, aeval_X]
        exact Polynomial.natDegree_pow_le.trans
          ((Nat.mul_le_mul_left (m i) (hv i)).trans (mul_one _).le)
    _ ≤ p.totalDegree := by simpa [Finsupp.sum] using MvPolynomial.le_totalDegree hm

private lemma totalDegree_fin1_le_degreeOf {R : Type*} [CommSemiring R]
    (p : MvPolynomial (Fin 1) R) : p.totalDegree ≤ p.degreeOf 0 :=
  Finset.sup_le fun m hm ↦ by
    simpa [Finsupp.sum_fintype] using MvPolynomial.le_degreeOf_of_mem_support 0 hm

private lemma td_add {σ R : Type*} [CommSemiring R] {a b : MvPolynomial σ R} {m n : ℕ}
    (ha : a.totalDegree ≤ m) (hb : b.totalDegree ≤ n) : (a + b).totalDegree ≤ max m n :=
  (MvPolynomial.totalDegree_add a b).trans (max_le_max ha hb)
private lemma td_sub {σ R : Type*} [CommRing R] {a b : MvPolynomial σ R} {m n : ℕ}
    (ha : a.totalDegree ≤ m) (hb : b.totalDegree ≤ n) : (a - b).totalDegree ≤ max m n :=
  (MvPolynomial.totalDegree_sub a b).trans (max_le_max ha hb)
private lemma td_mul {σ R : Type*} [CommSemiring R] {a b : MvPolynomial σ R} {m n : ℕ}
    (ha : a.totalDegree ≤ m) (hb : b.totalDegree ≤ n) : (a * b).totalDegree ≤ m + n :=
  (MvPolynomial.totalDegree_mul a b).trans (Nat.add_le_add ha hb)
private lemma td_pow {σ R : Type*} [CommSemiring R] {a : MvPolynomial σ R} {m k : ℕ}
    (ha : a.totalDegree ≤ m) : (a ^ k).totalDegree ≤ k * m :=
  (MvPolynomial.totalDegree_pow a k).trans (Nat.mul_le_mul_left k ha)
private lemma td_neg {σ R : Type*} [CommRing R] {a : MvPolynomial σ R} {m : ℕ}
    (ha : a.totalDegree ≤ m) : (-a).totalDegree ≤ m := by simpa using ha
private lemma td_ofNat {σ R : Type*} [CommSemiring R] (k : ℕ) [k.AtLeastTwo] :
    (OfNat.ofNat k : MvPolynomial σ R).totalDegree ≤ 0 := by
  rw [← map_ofNat (C : R →+* MvPolynomial σ R) k]; simp

private lemma natDegree_linear_eq_one {A : Type*} [CommRing A] {a b : A} (ha : a ≠ 0) :
    (Polynomial.C a * Polynomial.X + Polynomial.C b).natDegree = 1 :=
  Polynomial.natDegree_eq_of_le_of_coeff_ne_zero (by compute_degree!) (by simp [ha])

private lemma natDegree_cubic_eq_three {A : Type*} [CommRing A] {c₃ c₂ c₁ c₀ : A} (hc₃ : c₃ ≠ 0) :
    (Polynomial.C c₃ * Polynomial.X ^ 3 + Polynomial.C c₂ * Polynomial.X ^ 2 +
      Polynomial.C c₁ * Polynomial.X + Polynomial.C c₀).natDegree = 3 :=
  Polynomial.natDegree_eq_of_le_of_coeff_ne_zero (by compute_degree!) (by simp [hc₃])

/-! ### 1. Degree-Growth Recurrences and Stage Bounds (Subsections 4.2 & 4.6) -/

/-- One equational CAD projection step (`m` polynomials `↦ 2 * m - 1` polynomials). -/
noncomputable def eqProjStep {S : Type*} [CommRing S] {n m : ℕ} (hm : 1 ≤ m)
    (P : Fin m → MvPolynomial (Fin (n + 1)) S) : Fin (2 * m - 1) → MvPolynomial (Fin n) S :=
  fun i ↦
    if h : i.1 < m - 1 then mvResLast (P ⟨0, hm⟩) (P ⟨i.1 + 1, by omega⟩)
    else mvDiscLast (P ⟨i.1 - (m - 1), by omega⟩)

private lemma two_mul_mul_pred (a : ℕ) : 2 * a * (a - 1) = 2 * a ^ 2 - 2 * a := by
  cases a with | zero => simp | succ a' =>
    zify [show 1 ≤ a' + 1 by omega, show 2 * (a' + 1) ≤ 2 * (a' + 1) ^ 2 by nlinarith]; ring

/-- **Stage 1 (Equation 4.3)**: eliminating one variable from `m ≥ 2`
polynomials of degree `≤ d` gives `m - 1` resultants (`≤ 2 d^2`) and `m` discriminants
(`≤ 2 d (d - 1)`). -/
theorem eqSetting2_stage1_bounds {S : Type*} [CommRing S] {n m d : ℕ} (hm : 2 ≤ m)
    (P : Fin m → MvPolynomial (Fin (n + 1)) S) (hP : ∀ i w, (P i).degreeOf w ≤ d) :
    (∀ (k : Fin (m - 1)) (v : Fin n),
      (mvResLast (P ⟨0, by omega⟩) (P ⟨k.1 + 1, by omega⟩)).degreeOf v ≤ 2 * d ^ 2) ∧
    (∀ (j : Fin m) (v : Fin n), (mvDiscLast (P j)).degreeOf v ≤ 2 * d * (d - 1)) ∧
    (∀ (i : Fin (2 * m - 1)) (v : Fin n),
      (eqProjStep (by omega : 1 ≤ m) P i).degreeOf v ≤ 2 * d ^ 2) := by
  refine ⟨fun k v ↦ degreeOf_mvResLast_le_two_mul_sq (hP _) (hP _) v,
    fun j v ↦ degreeOf_mvDiscLast_le_two_mul_pred (hP j) v, fun i v ↦ ?_⟩
  rw [eqProjStep]; split_ifs
  · exact degreeOf_mvResLast_le_two_mul_sq (hP _) (hP _) v
  · exact (degreeOf_mvDiscLast_le_two_mul_pred (hP _) v).trans
      ((Nat.mul_le_mul_left _ (Nat.sub_le d 1)).trans (le_of_eq (by ring)))

/-- **Stage 2 (Equation 4.4)**: eliminating a second variable yields `2m - 2`
resultants (`≤ 8 d^4`) and `2m - 1` discriminants (`≤ 8 d^4 - 4 d^2`). -/
theorem eqSetting3_stage2_bounds {S : Type*} [CommRing S] {n m d : ℕ} (hm : 2 ≤ m)
    (P : Fin m → MvPolynomial (Fin (n + 2)) S) (hP : ∀ i w, (P i).degreeOf w ≤ d) :
    let G := eqProjStep (by omega : 1 ≤ m) P
    (∀ (k : Fin (2 * m - 2)) (v : Fin n),
      (mvResLast (G ⟨0, by omega⟩) (G ⟨k.1 + 1, by omega⟩)).degreeOf v ≤ 8 * d ^ 4) ∧
    (∀ (j : Fin (2 * m - 1)) (v : Fin n),
      (mvDiscLast (G j)).degreeOf v ≤ 8 * d ^ 4 - 4 * d ^ 2) ∧
    (∀ (i : Fin (4 * m - 3)) (v : Fin n),
      (eqProjStep (by omega : 1 ≤ 2 * m - 1) G
        (Fin.cast (by omega : 4 * m - 3 = 2 * (2 * m - 1) - 1) i)).degreeOf v ≤ 8 * d ^ 4) := by
  intro G
  have hG : ∀ j v, (G j).degreeOf v ≤ 2 * d ^ 2 := (eqSetting2_stage1_bounds hm P hP).2.2
  have hdiscr : ∀ (j : Fin (2 * m - 1)) (v : Fin n),
      (mvDiscLast (G j)).degreeOf v ≤ 8 * d ^ 4 - 4 * d ^ 2 := fun j v ↦
    (degreeOf_mvDiscLast_le_two_mul_pred (hG j) v).trans
      (by rw [two_mul_mul_pred]; exact le_of_eq (by congr 1 <;> ring))
  refine ⟨fun k v ↦ (degreeOf_mvResLast_le_two_mul_sq (hG _) (hG _) v).trans (le_of_eq (by ring)),
    hdiscr, fun i v ↦ ?_⟩
  rw [eqProjStep]; split_ifs
  · exact (degreeOf_mvResLast_le_two_mul_sq (hG _) (hG _) v).trans (le_of_eq (by ring))
  · exact (hdiscr _ v).trans (Nat.sub_le _ _)

/-- **Explicit counterexample at `d = 1` to the `8(d^4 - d^2)` typo in Equation (4.4)**:
`f₁ = (x + 1)z + xy + 1`, `f₂ = (y + 1)z + xy + 2` in `ℤ[x, y, z]` have variable degrees `≤ 1`,
yet `disc_y(res_z(f₁, f₂)) = x^4 + 6 x^2 + 4 x + 1` has `x`-degree `4 > 0`. -/
theorem eqSetting3_discr_counterexample :
    let f₁ : MvPolynomial (Fin 3) ℤ := (X 0 + 1) * X 2 + (X 0 * X 1 + 1)
    let f₂ : MvPolynomial (Fin 3) ℤ := (X 1 + 1) * X 2 + (X 0 * X 1 + 2)
    (∀ w, f₁.degreeOf w ≤ 1) ∧ (∀ w, f₂.degreeOf w ≤ 1) ∧
      (∀ v, (mvResLast f₁ f₂).degreeOf v ≤ 2 * 1 ^ 2) ∧
      (mvDiscLast (mvResLast f₁ f₂)).degreeOf 0 = 4 ∧
      8 * (1 ^ 4 - 1 ^ 2) < (mvDiscLast (mvResLast f₁ f₂)).degreeOf 0 ∧
      (mvDiscLast (mvResLast f₁ f₂)).degreeOf 0 ≤ 8 * 1 ^ 4 - 4 * 1 ^ 2 := by
  intro f₁ f₂
  have ⟨hx0, hx1, hx2⟩ : (0 : Fin 3) = Fin.castSucc 0 ∧ (1 : Fin 3) = Fin.castSucc 1 ∧
      (2 : Fin 3) = Fin.last 2 := ⟨rfl, rfl, rfl⟩
  have ⟨h2, hc2⟩ : elimLast (2 : MvPolynomial (Fin 3) ℤ) = 2 ∧
      Polynomial.C (2 : MvPolynomial (Fin 2) ℤ) = 2 :=
    ⟨by rw [elimLast_def, map_ofNat], map_ofNat _ 2⟩
  have helim1 : elimLast f₁ = Polynomial.C (X 0 + 1) * Polynomial.X +
      Polynomial.C (X 0 * X 1 + 1) := by
    simp only [f₁, hx0, hx1, hx2, elimLast_add, elimLast_mul, elimLast_one, elimLast_X_castSucc,
      elimLast_X_last, Polynomial.C_add, Polynomial.C_mul, Polynomial.C_1]
  have helim2 : elimLast f₂ = Polynomial.C (X 1 + 1) * Polynomial.X +
      Polynomial.C (X 0 * X 1 + 2) := by
    simp only [f₂, hx0, hx1, hx2, elimLast_add, elimLast_mul, elimLast_one, elimLast_X_castSucc,
      elimLast_X_last, h2, Polynomial.C_add, Polynomial.C_mul, Polynomial.C_1, hc2]
  have hdeg1 : (elimLast f₁).natDegree = 1 := helim1 ▸ natDegree_linear_eq_one fun h ↦ by
    have := congrArg (MvPolynomial.eval ![0, 0]) h; norm_num at this
  have hdeg2 : (elimLast f₂).natDegree = 1 := helim2 ▸ natDegree_linear_eq_one fun h ↦ by
    have := congrArg (MvPolynomial.eval ![0, 0]) h; norm_num at this
  have hg1 : mvResLast f₁ f₂ = -X 0 * X 1 ^ 2 + (X 0 ^ 2 - 1) * X 1 + (2 * X 0 + 1) := by
    rw [mvResLast_def, Polynomial.resultant.eq_def, hdeg1, hdeg2, ← Polynomial.resultant.eq_def,
      helim1, helim2, Polynomial.resultant]
    have hsyl : (Polynomial.C (X 0 + 1 : MvPolynomial (Fin 2) ℤ) * Polynomial.X +
        Polynomial.C (X 0 * X 1 + 1)).sylvester
        (Polynomial.C (X 1 + 1) * Polynomial.X + Polynomial.C (X 0 * X 1 + 2)) 1 1 =
        !![X 0 * X 1 + 2, X 0 * X 1 + 1; X 1 + 1, X 0 + 1] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Polynomial.sylvester, Fin.addCases, Polynomial.coeff_X, Polynomial.coeff_one]
    rw [hsyl, Matrix.det_fin_two]; dsimp; ring
  have helim_g1 : elimLast (mvResLast f₁ f₂) =
      Polynomial.C (-X 0 : MvPolynomial (Fin 1) ℤ) * Polynomial.X ^ 2 +
        Polynomial.C (X 0 ^ 2 - 1) * Polynomial.X + Polynomial.C (2 * X 0 + 1) := by
    have ⟨hy0, hy1⟩ : (0 : Fin 2) = Fin.castSucc 0 ∧ (1 : Fin 2) = Fin.last 1 := ⟨rfl, rfl⟩
    have ⟨h2', hc2'⟩ : elimLast (2 : MvPolynomial (Fin 2) ℤ) = 2 ∧
        Polynomial.C (2 : MvPolynomial (Fin 1) ℤ) = 2 :=
      ⟨by rw [elimLast_def, map_ofNat], map_ofNat _ 2⟩
    rw [hg1]; simp only [hy0, hy1, elimLast_add, elimLast_sub, elimLast_neg, elimLast_mul,
      elimLast_pow, elimLast_one, elimLast_X_castSucc, elimLast_X_last, h2', Polynomial.C_add,
      Polynomial.C_sub, Polynomial.C_neg, Polynomial.C_mul, Polynomial.C_pow, Polynomial.C_1, hc2']
  have hdeg_g1 : (elimLast (mvResLast f₁ f₂)).degree = 2 := by
    rw [helim_g1, Polynomial.degree_quadratic]
    intro h; have := congrArg (MvPolynomial.eval ![1]) h; norm_num at this
  have hdisc : mvDiscLast (mvResLast f₁ f₂) = X 0 ^ 4 + 6 * X 0 ^ 2 + 4 * X 0 + 1 := by
    rw [mvDiscLast_def, Polynomial.discr_of_degree_eq_two hdeg_g1, helim_g1]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C]; norm_num; ring
  have hdx : ∀ i w : Fin 3, (X i : MvPolynomial (Fin 3) ℤ).degreeOf w ≤
      if w = i then 1 else 0 := fun i w ↦ by rw [MvPolynomial.degreeOf_X]
  have hadd : ∀ {p q : MvPolynomial (Fin 3) ℤ} {w a b}, p.degreeOf w ≤ a → q.degreeOf w ≤ b →
      (p + q).degreeOf w ≤ max a b := fun ha hb ↦ (degreeOf_add_le _ _ _).trans (max_le_max ha hb)
  have hmul : ∀ {p q : MvPolynomial (Fin 3) ℤ} {w a b}, p.degreeOf w ≤ a → q.degreeOf w ≤ b →
      (p * q).degreeOf w ≤ a + b := fun ha hb ↦ (degreeOf_mul_le _ _ _).trans (Nat.add_le_add ha hb)
  have h1d : ∀ w : Fin 3, (1 : MvPolynomial (Fin 3) ℤ).degreeOf w ≤ 0 := fun w ↦ by
    rw [← map_one C, MvPolynomial.degreeOf_C]
  have h2d : ∀ w : Fin 3, (2 : MvPolynomial (Fin 3) ℤ).degreeOf w ≤ 0 := fun w ↦ by
    rw [← map_ofNat C 2, MvPolynomial.degreeOf_C]
  have hf1_deg : ∀ w, f₁.degreeOf w ≤ 1 := fun w ↦ (hadd (hmul (hadd (hdx 0 w) (h1d w))
    (hdx 2 w)) (hadd (hmul (hdx 0 w) (hdx 1 w)) (h1d w))).trans (by fin_cases w <;> decide)
  have hf2_deg : ∀ w, f₂.degreeOf w ≤ 1 := fun w ↦ (hadd (hmul (hadd (hdx 1 w) (h1d w))
    (hdx 2 w)) (hadd (hmul (hdx 0 w) (hdx 1 w)) (h2d w))).trans (by fin_cases w <;> decide)
  have hdisc_deg : (mvDiscLast (mvResLast f₁ f₂)).degreeOf 0 = 4 := by
    have hx0 : (X 0 : MvPolynomial (Fin 1) ℤ).totalDegree ≤ 1 := by simp
    have h10 : (1 : MvPolynomial (Fin 1) ℤ).totalDegree ≤ 0 := by simp
    rw [hdisc]; refine le_antisymm ((MvPolynomial.degreeOf_le_totalDegree _ 0).trans <|
      (td_add (td_add (td_add (td_pow hx0) (td_mul (td_ofNat 6) (td_pow hx0)))
        (td_mul (td_ofNat 4) hx0)) h10).trans (by decide)) ?_
    refine (Polynomial.le_natDegree_of_ne_zero (n := 4) ?_).trans
      ((natDegree_aeval_le_totalDegree ![Polynomial.X] (fun i ↦ by fin_cases i; simp) _).trans
        (totalDegree_fin1_le_degreeOf _))
    rw [show MvPolynomial.aeval (![Polynomial.X] : Fin 1 → Polynomial ℤ)
        (X 0 ^ 4 + 6 * X 0 ^ 2 + 4 * X 0 + 1) =
        Polynomial.X ^ 4 + 6 * Polynomial.X ^ 2 + 4 * Polynomial.X + 1 by simp,
      ← map_ofNat Polynomial.C 6, ← map_ofNat Polynomial.C 4]
    simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]
  exact ⟨hf1_deg, hf2_deg, fun v ↦ degreeOf_mvResLast_le_two_mul_sq hf1_deg hf2_deg v,
    hdisc_deg, by omega, by omega⟩

/-- **Stage 3 traditional vs multivariate-resultant pivot (Equations 4.5 & 4.6)**:
traditional elimination yields degree `≤ 128 d^8` resultants and `≤ 128 d^8 - 16 d^4`
discriminants; Dixon pivot `h` (`≤ 6 d^3`) reduces `res(h, h_j)` to `≤ 96 d^7`. -/
theorem eqSetting4_and_5_stage3_bounds {S : Type*} [CommRing S] {n m d : ℕ} (hm : 2 ≤ m)
    (P : Fin m → MvPolynomial (Fin (n + 3)) S) (hP : ∀ i w, (P i).degreeOf w ≤ d)
    (h_mult : MvPolynomial (Fin (n + 1)) S) (hh_mult : ∀ w, h_mult.degreeOf w ≤ 6 * d ^ 3) :
    let G := eqProjStep (by omega : 1 ≤ m) P
    let H := eqProjStep (by omega : 1 ≤ 2 * m - 1) G
    (∀ (k : Fin (4 * m - 4)) (v : Fin n),
      (mvResLast (H ⟨0, by omega⟩) (H ⟨k.1 + 1, by omega⟩)).degreeOf v ≤ 128 * d ^ 8) ∧
    (∀ (j : Fin (4 * m - 3)) (v : Fin n),
      (mvDiscLast (H ⟨j.1, by omega⟩)).degreeOf v ≤ 128 * d ^ 8 - 16 * d ^ 4) ∧
    (∀ (j : Fin (4 * m - 3)) (v : Fin n),
      (mvResLast h_mult (H ⟨j.1, by omega⟩)).degreeOf v ≤ 96 * d ^ 7) := by
  intro G H
  have hH : ∀ j v, (H j).degreeOf v ≤ 8 * d ^ 4 := fun j v ↦
    (eqSetting3_stage2_bounds hm P hP).2.2 ⟨j.1, by omega⟩ v
  refine ⟨fun k v ↦ (degreeOf_mvResLast_le_two_mul_sq (hH _) (hH _) v).trans (le_of_eq (by ring)),
    fun j v ↦ (degreeOf_mvDiscLast_le_two_mul_pred (hH _) v).trans
      (by rw [two_mul_mul_pred]; exact le_of_eq (by congr 1 <;> ring)),
    fun j v ↦ (degreeOf_mvResLast_le h_mult (H ⟨j.1, by omega⟩) v).trans
      ((Nat.add_le_add (Nat.mul_le_mul (hh_mult _) (hH _ _))
        (Nat.mul_le_mul (hH _ _) (hh_mult _))).trans_eq (by ring))⟩

/-- Doubly exponential degree-growth recurrence `D(0) = d`, `D(k + 1) = 2 * D(k)^2`. -/
def degIter (d : ℕ) : ℕ → ℕ | 0 => d | k + 1 => 2 * (degIter d k) ^ 2
@[simp] theorem degIter_zero (d : ℕ) : degIter d 0 = d := by rfl
@[simp] theorem degIter_succ (d k : ℕ) : degIter d (k + 1) = 2 * (degIter d k) ^ 2 := by rfl

/-- Closed form `D(k) = 2 ^ (2^k - 1) * d ^ (2^k)`. -/
theorem degIter_eq (d k : ℕ) : degIter d k = 2 ^ (2 ^ k - 1) * d ^ (2 ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by omega)
    rw [degIter_succ, ih, mul_pow, ← pow_mul, ← pow_mul, ← mul_assoc, mul_comm (2 ^ k - 1) 2,
      ← pow_succ']; congr 2; rw [pow_succ]; omega

theorem two_mul_degIter_eq (d k : ℕ) : 2 * degIter d k = (2 * d) ^ (2 ^ k) := by
  rw [degIter_eq, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel (Nat.one_le_pow _ _ (by omega)),
    mul_pow]

/-- Polynomial count recurrence `M(0) = m`, `M(k + 1) = 2 * M(k) - 1`. -/
def countIter (m : ℕ) : ℕ → ℕ | 0 => m | k + 1 => 2 * countIter m k - 1
@[simp] theorem countIter_zero (m : ℕ) : countIter m 0 = m := by rfl
@[simp] theorem countIter_succ (m k : ℕ) : countIter m (k + 1) = 2 * countIter m k - 1 := by rfl

/-- Closed form `M(k) = 2^k * (m - 1) + 1` for `m ≥ 1`. -/
theorem countIter_eq {m : ℕ} (hm : 1 ≤ m) (k : ℕ) : countIter m k = 2 ^ k * (m - 1) + 1 := by
  induction k with | zero => simp; omega | succ k ih =>
    rw [countIter_succ, ih, pow_succ]
    zify [show 1 ≤ 2 * (2 ^ k * (m - 1) + 1) by omega, hm]; ring

theorem countIter_two_mul_sub_one {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    countIter (2 * m - 1) k = countIter m (k + 1) := by
  rw [countIter_eq (by omega), countIter_eq hm, pow_succ, show 2 * m - 1 - 1 = 2 * (m - 1) by omega]
  ring

theorem degIter_two_mul_sq (d k : ℕ) : degIter (2 * d ^ 2) k = degIter d (k + 1) := by
  induction k with | zero => simp | succ k ih => rw [degIter_succ, degIter_succ, ih]

/-- Iterated `k`-step equational CAD projection eliminating the last `k` variables. -/
noncomputable def eqProjIter {S : Type*} [CommRing S] :
    ∀ {n m : ℕ}, 1 ≤ m → ∀ k : ℕ, (Fin m → MvPolynomial (Fin (n + k)) S) →
      (Fin (countIter m k) → MvPolynomial (Fin n) S)
  | _, _, _, 0, P => P
  | n, m, hm, k + 1, P =>
    let R := eqProjIter (n := n) (m := 2 * m - 1) (by omega) k (eqProjStep hm P)
    fun i ↦ R (Fin.cast (countIter_two_mul_sub_one hm k).symm i)

/-- **General `k`-step doubly exponential degree bound**: every polynomial after `k` steps has
variable degree `≤ degIter d k = 2 ^ (2^k - 1) * d ^ (2^k)`. -/
theorem degreeOf_eqProjIter_le {S : Type*} [CommRing S] :
    ∀ {n m d : ℕ} (hm : 1 ≤ m) (k : ℕ) (P : Fin m → MvPolynomial (Fin (n + k)) S),
      (∀ i w, (P i).degreeOf w ≤ d) →
      ∀ (i : Fin (countIter m k)) (v : Fin n), (eqProjIter hm k P i).degreeOf v ≤ degIter d k
  | _, _, _, _, 0, _, hP, i, v => hP i v
  | n, m, d, hm, k + 1, P, hP, i, v => by
    have hQ : ∀ j w, (eqProjStep hm P j).degreeOf w ≤ 2 * d ^ 2 := fun j w ↦ by
      rw [eqProjStep]; split_ifs
      · exact degreeOf_mvResLast_le_two_mul_sq (hP _) (hP _) w
      · exact (degreeOf_mvDiscLast_le_two_mul_pred (hP _) w).trans
          ((Nat.mul_le_mul_left _ (Nat.sub_le d 1)).trans (le_of_eq (by ring)))
    rw [← degIter_two_mul_sq d k]
    exact degreeOf_eqProjIter_le (n := n) (m := 2 * m - 1) (d := 2 * d ^ 2)
      (by omega) k (eqProjStep hm P) hQ _ v

/-- **Asymptotic comparison (Subsection 4.6, line 458)**: for `k ≥ 2` and `d ≥ 1`, both the
Bézout bound `d^k` and Dixon bound `k! * d^k` are strictly below `degIter d k`. -/
theorem bezout_and_dixon_lt_degIter {d k : ℕ} (hd : 1 ≤ d) (hk : 2 ≤ k) :
    d ^ k ≤ k.factorial * d ^ k ∧ k.factorial * d ^ k < degIter d k := by
  have hk1 : ∀ m, 2 ≤ m → m + 1 < 2 ^ m := fun m hm ↦ by
    induction m, hm using Nat.le_induction with
    | base => norm_num | succ m hm ih => rw [pow_succ]; omega
  have hfact_lt : k.factorial < 2 ^ (2 ^ k - 1) := by
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      have hpow : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by omega)
      rw [Nat.factorial_succ]
      calc (k + 1) * k.factorial
          < 2 ^ (2 ^ k) * k.factorial := Nat.mul_lt_mul_of_pos_right
            ((hk1 k hk).trans Nat.lt_two_pow_self) (Nat.factorial_pos k)
        _ < 2 ^ (2 ^ k) * 2 ^ (2 ^ k - 1) := Nat.mul_lt_mul_of_pos_left ih (by positivity)
        _ = 2 ^ (2 ^ (k + 1) - 1) := by
            rw [← pow_add, show 2 ^ k + (2 ^ k - 1) = 2 ^ (k + 1) - 1 by rw [pow_succ]; omega]
  refine ⟨Nat.le_mul_of_pos_left _ (Nat.factorial_pos k), ?_⟩
  rw [degIter_eq]
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hd Nat.lt_two_pow_self.le)).trans_lt
    (Nat.mul_lt_mul_of_pos_right hfact_lt (Nat.pow_pos hd))

theorem stage3_dixon_lt_traditional {d : ℕ} (hd : 1 ≤ d) : 96 * d ^ 7 < 128 * d ^ 8 := by
  have h7 : d ^ 7 ≤ d ^ 8 := Nat.pow_le_pow_right hd (by omega)
  have hpos : 0 < d ^ 8 := Nat.pow_pos hd; linarith

/-- Numerical gap at `d = 1` for the Eqs. (4.5)/(4.6) discriminant formula `128(d^8 - d^4)`
(vs `128 d^8 - 16 d^4 = 112`) and lines 352/458 iterated-degree expression `(2d) d^{2^k}`
(vs `2^{2^k - 1} d^{2^k}`). -/
theorem eqSetting_stage3_and_iter_gap :
    128 * (1 ^ 8 - 1 ^ 4) < 128 * 1 ^ 8 - 16 * 1 ^ 4 ∧
      ∀ k ≥ 2, (2 * 1) * 1 ^ (2 ^ k) < degIter 1 k := by
  refine ⟨by norm_num, fun k hk ↦ ?_⟩
  have h2 : (2 * 1) * 1 ^ (2 ^ k) ≤ k.factorial * 1 ^ k := by
    have hfac : 2 ≤ k.factorial := by
      induction k, hk using Nat.le_induction with
      | base => norm_num | succ k hk ih => rw [Nat.factorial_succ]; nlinarith
    simpa using hfac
  exact h2.trans_lt (bezout_and_dixon_lt_degIter le_rfl hk).2

private lemma resultant_linear_linear {R : Type*} [CommRing R] (a₁ b₁ a₂ b₂ : R) :
    (Polynomial.C a₁ * Polynomial.X + Polynomial.C b₁).resultant
      (Polynomial.C a₂ * Polynomial.X + Polynomial.C b₂) 1 1 = a₁ * b₂ - b₁ * a₂ := by
  rw [Polynomial.resultant]
  have hsyl : (Polynomial.C a₁ * Polynomial.X + Polynomial.C b₁).sylvester
      (Polynomial.C a₂ * Polynomial.X + Polynomial.C b₂) 1 1 = !![b₂, b₁; a₂, a₁] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Polynomial.sylvester, Fin.addCases, Polynomial.coeff_X]
  rw [hsyl, Matrix.det_fin_two]; dsimp; ring

private lemma resultant_quad_linear {R : Type*} [CommRing R] (c₂ c₁ c₀ a b : R) :
    (Polynomial.C c₂ * Polynomial.X ^ 2 + Polynomial.C c₁ * Polynomial.X +
      Polynomial.C c₀).resultant (Polynomial.C a * Polynomial.X + Polynomial.C b) 2 1 =
      c₂ * b ^ 2 - c₁ * a * b + c₀ * a ^ 2 := by
  rw [Polynomial.resultant]
  have hsyl : (Polynomial.C c₂ * Polynomial.X ^ 2 + Polynomial.C c₁ * Polynomial.X +
      Polynomial.C c₀).sylvester (Polynomial.C a * Polynomial.X + Polynomial.C b) 2 1 =
      !![b, 0, c₀; a, b, c₁; 0, a, c₂] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Polynomial.sylvester, Fin.addCases, Polynomial.coeff_X_pow, Polynomial.coeff_X]
  rw [hsyl]; simp [Matrix.det_fin_three]; ring

private lemma natDegree_quad_eq_two {A : Type*} [CommRing A] {c₂ c₁ c₀ : A} (hc₂ : c₂ ≠ 0) :
    (Polynomial.C c₂ * Polynomial.X ^ 2 + Polynomial.C c₁ * Polynomial.X +
      Polynomial.C c₀).natDegree = 2 :=
  Polynomial.natDegree_eq_of_le_of_coeff_ne_zero (by compute_degree!) (by simp [hc₂])

/-- **Explicit polynomial counterexample at `d = 1` to `128(d^8 - d^4)` in Eqs. (4.5)/(4.6)**:
`p₀ = (x₁ + 1) x₃ + x₂`, `p₁ = x₂ x₃ + x₀ x₁ + 1` in `ℤ[x₀, x₁, x₂, x₃]` have all variable degrees
`≤ 1`, yet the Stage-3 discriminant `disc_{x₁}(H₂) = 16 x₀^2 - 32 x₀ + 16` (`H₂ = disc_{x₂}(G₀)`)
has `x₀`-degree `2 > 0 = 128(1^8 - 1^4)`. -/
theorem eqSetting4_discr_counterexample :
    let p₀ : MvPolynomial (Fin 4) ℤ := (X 1 + 1) * X 3 + X 2
    let p₁ : MvPolynomial (Fin 4) ℤ := X 2 * X 3 + (X 0 * X 1 + 1)
    let P : Fin 2 → MvPolynomial (Fin 4) ℤ := ![p₀, p₁]
    let G := eqProjStep (by decide : 1 ≤ 2) P
    let H := eqProjStep (by decide : 1 ≤ 3) G
    (∀ i w, (P i).degreeOf w ≤ 1) ∧
      (mvDiscLast (H ⟨2, by decide⟩)).degreeOf 0 = 2 ∧
      128 * (1 ^ 8 - 1 ^ 4) < (mvDiscLast (H ⟨2, by decide⟩)).degreeOf 0 ∧
      (mvDiscLast (H ⟨2, by decide⟩)).degreeOf 0 ≤ 128 * 1 ^ 8 - 16 * 1 ^ 4 := by
  intro p₀ p₁ P G H
  have hdx : ∀ i w : Fin 4, (X i : MvPolynomial (Fin 4) ℤ).degreeOf w ≤
      if w = i then 1 else 0 := fun i w ↦ by rw [MvPolynomial.degreeOf_X]
  have hadd : ∀ {p q : MvPolynomial (Fin 4) ℤ} {w a b}, p.degreeOf w ≤ a → q.degreeOf w ≤ b →
      (p + q).degreeOf w ≤ max a b := fun ha hb ↦ (degreeOf_add_le _ _ _).trans (max_le_max ha hb)
  have hmul : ∀ {p q : MvPolynomial (Fin 4) ℤ} {w a b}, p.degreeOf w ≤ a → q.degreeOf w ≤ b →
      (p * q).degreeOf w ≤ a + b := fun ha hb ↦ (degreeOf_mul_le _ _ _).trans (Nat.add_le_add ha hb)
  have h1d : ∀ w : Fin 4, (1 : MvPolynomial (Fin 4) ℤ).degreeOf w ≤ 0 := fun w ↦ by
    rw [← map_one C, MvPolynomial.degreeOf_C]
  have hP_deg : ∀ i w, (P i).degreeOf w ≤ 1 := fun i w ↦ by
    fin_cases i
    · exact (hadd (hmul (hadd (hdx 1 w) (h1d w)) (hdx 3 w)) (hdx 2 w)).trans
        (by fin_cases w <;> decide)
    · exact (hadd (hmul (hdx 2 w) (hdx 3 w)) (hadd (hmul (hdx 0 w) (hdx 1 w)) (h1d w))).trans
        (by fin_cases w <;> decide)
  have ⟨hx0, hx1, hx2, hx3⟩ : (0 : Fin 4) = Fin.castSucc 0 ∧ (1 : Fin 4) = Fin.castSucc 1 ∧
      (2 : Fin 4) = Fin.castSucc 2 ∧ (3 : Fin 4) = Fin.last 3 := ⟨rfl, rfl, rfl, rfl⟩
  have helim0 : elimLast p₀ = Polynomial.C (X 1 + 1) * Polynomial.X + Polynomial.C (X 2) := by
    simp only [p₀, hx1, hx2, hx3, elimLast_add, elimLast_mul, elimLast_one, elimLast_X_castSucc,
      elimLast_X_last, Polynomial.C_add, Polynomial.C_1]
  have helim1 : elimLast p₁ =
      Polynomial.C (X 2) * Polynomial.X + Polynomial.C (X 0 * X 1 + 1) := by
    simp only [p₁, hx0, hx1, hx2, hx3, elimLast_add, elimLast_mul, elimLast_one,
      elimLast_X_castSucc, elimLast_X_last, Polynomial.C_add, Polynomial.C_mul, Polynomial.C_1]
  have hd0 : (elimLast p₀).natDegree = 1 := helim0 ▸ natDegree_linear_eq_one fun h ↦ by
    have := congrArg (MvPolynomial.eval ![0, 0, 0]) h; norm_num at this
  have hd1 : (elimLast p₁).natDegree = 1 := helim1 ▸ natDegree_linear_eq_one fun h ↦ by
    have := congrArg (MvPolynomial.eval ![0, 0, 1]) h; norm_num at this
  have hG0 : G 0 = -X 2 ^ 2 + (X 0 * X 1 ^ 2 + (X 0 + 1) * X 1 + 1) := by
    change mvResLast p₀ p₁ = _
    rw [mvResLast_def, Polynomial.resultant.eq_def, hd0, hd1, ← Polynomial.resultant.eq_def,
      helim0, helim1, resultant_linear_linear]; ring
  have ⟨hy0, hy1, hy2⟩ : (0 : Fin 3) = Fin.castSucc 0 ∧ (1 : Fin 3) = Fin.castSucc 1 ∧
      (2 : Fin 3) = Fin.last 2 := ⟨rfl, rfl, rfl⟩
  have helimG0 : elimLast (G 0) =
      Polynomial.C (-1 : MvPolynomial (Fin 2) ℤ) * Polynomial.X ^ 2 +
        Polynomial.C 0 * Polynomial.X +
        Polynomial.C (X 0 * X 1 ^ 2 + (X 0 + 1) * X 1 + 1) := by
    rw [hG0]; simp only [hy0, hy1, hy2, elimLast_add, elimLast_neg, elimLast_mul, elimLast_pow,
      elimLast_one, elimLast_X_castSucc, elimLast_X_last, Polynomial.C_add, Polynomial.C_mul,
      Polynomial.C_pow, Polynomial.C_1, Polynomial.C_neg, Polynomial.C_0]; ring
  have hdG0 : (elimLast (G 0)).degree = 2 := by
    rw [helimG0, Polynomial.degree_quadratic]; norm_num
  have hH2 : H ⟨2, by decide⟩ = 4 * X 0 * X 1 ^ 2 + 4 * (X 0 + 1) * X 1 + 4 := by
    change mvDiscLast (G 0) = _
    rw [mvDiscLast_def, Polynomial.discr_of_degree_eq_two hdG0, helimG0]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C]; norm_num; ring
  have ⟨hz0, hz1⟩ : (0 : Fin 2) = Fin.castSucc 0 ∧ (1 : Fin 2) = Fin.last 1 := ⟨rfl, rfl⟩
  have ⟨h4, hc4⟩ : elimLast (4 : MvPolynomial (Fin 2) ℤ) = 4 ∧
      Polynomial.C (4 : MvPolynomial (Fin 1) ℤ) = 4 :=
    ⟨by rw [elimLast_def, map_ofNat], map_ofNat _ 4⟩
  have helimH2 : elimLast (H ⟨2, by decide⟩) =
      Polynomial.C (4 * X 0 : MvPolynomial (Fin 1) ℤ) * Polynomial.X ^ 2 +
        Polynomial.C (4 * (X 0 + 1)) * Polynomial.X + Polynomial.C 4 := by
    rw [hH2]; simp only [hz0, hz1, elimLast_add, elimLast_mul, elimLast_pow, elimLast_one,
      elimLast_X_castSucc, elimLast_X_last, h4, Polynomial.C_add, Polynomial.C_mul,
      Polynomial.C_1, hc4]
  have hdH2 : (elimLast (H ⟨2, by decide⟩)).degree = 2 := by
    rw [helimH2, Polynomial.degree_quadratic]
    intro h; have := congrArg (MvPolynomial.eval ![1]) h; norm_num at this
  have hdisc : mvDiscLast (H ⟨2, by decide⟩) = 16 * X 0 ^ 2 - 32 * X 0 + 16 := by
    rw [mvDiscLast_def, Polynomial.discr_of_degree_eq_two hdH2, helimH2]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C]; norm_num; ring
  have hdisc_deg : (mvDiscLast (H ⟨2, by decide⟩)).degreeOf 0 = 2 := by
    have hx : (X 0 : MvPolynomial (Fin 1) ℤ).totalDegree ≤ 1 := by simp
    rw [hdisc]; refine le_antisymm ((MvPolynomial.degreeOf_le_totalDegree _ 0).trans <|
      (td_add (td_sub (td_mul (td_ofNat 16) (td_pow hx)) (td_mul (td_ofNat 32) hx))
        (td_ofNat 16)).trans (by decide)) ?_
    refine (Polynomial.le_natDegree_of_ne_zero (n := 2) ?_).trans
      ((natDegree_aeval_le_totalDegree ![Polynomial.X] (fun i ↦ by fin_cases i; simp) _).trans
        (totalDegree_fin1_le_degreeOf _))
    have haev : MvPolynomial.aeval (R := ℤ) (![Polynomial.X] : Fin 1 → Polynomial ℤ)
        (16 * X 0 ^ 2 - 32 * X 0 + 16) = 16 * Polynomial.X ^ 2 - 32 * Polynomial.X + 16 := by
      simp [map_sub, map_ofNat]
    rw [haev, ← map_ofNat Polynomial.C 16, ← map_ofNat Polynomial.C 32]
    simp [Polynomial.coeff_X_pow, Polynomial.coeff_X]
  exact ⟨hP_deg, hdisc_deg, by omega, by omega⟩

/-- **Explicit polynomial counterexample at `d = 1, k = 2` to `(2d) d^{2^k}` on lines 352 & 458**:
`q₀ = x₂ + x₀ x₁`, `q₁ = x₁ x₂ + x₀`, `q₂ = x₀ x₂ + 1` in `ℤ[x₀, x₁, x₂]` have all variable degrees
`≤ 1`, yet the 2-step iterated resultant `res_{x₁}(res_{x₂}(q₀, q₁), res_{x₂}(q₀, q₂)) = x₀^5 - x₀`
has `x₀`-degree `5 > 2 = (2 * 1) * 1 ^ (2 ^ 2)`. -/
theorem eqProjIter_deg_counterexample :
    let q₀ : MvPolynomial (Fin 3) ℤ := X 2 + X 0 * X 1
    let q₁ : MvPolynomial (Fin 3) ℤ := X 1 * X 2 + X 0
    let q₂ : MvPolynomial (Fin 3) ℤ := X 0 * X 2 + 1
    let Q : Fin 3 → MvPolynomial (Fin 3) ℤ := ![q₀, q₁, q₂]
    (∀ i w, (Q i).degreeOf w ≤ 1) ∧
      (eqProjIter (by decide : 1 ≤ 3) 2 Q ⟨0, by decide⟩).degreeOf 0 = 5 ∧
      (2 * 1) * 1 ^ (2 ^ 2) < (eqProjIter (by decide : 1 ≤ 3) 2 Q ⟨0, by decide⟩).degreeOf 0 ∧
      (eqProjIter (by decide : 1 ≤ 3) 2 Q ⟨0, by decide⟩).degreeOf 0 ≤ degIter 1 2 := by
  intro q₀ q₁ q₂ Q
  have hdx : ∀ i w : Fin 3, (X i : MvPolynomial (Fin 3) ℤ).degreeOf w ≤
      if w = i then 1 else 0 := fun i w ↦ by rw [MvPolynomial.degreeOf_X]
  have hadd : ∀ {p q : MvPolynomial (Fin 3) ℤ} {w a b}, p.degreeOf w ≤ a → q.degreeOf w ≤ b →
      (p + q).degreeOf w ≤ max a b := fun ha hb ↦ (degreeOf_add_le _ _ _).trans (max_le_max ha hb)
  have hmul : ∀ {p q : MvPolynomial (Fin 3) ℤ} {w a b}, p.degreeOf w ≤ a → q.degreeOf w ≤ b →
      (p * q).degreeOf w ≤ a + b := fun ha hb ↦ (degreeOf_mul_le _ _ _).trans (Nat.add_le_add ha hb)
  have h1d : ∀ w : Fin 3, (1 : MvPolynomial (Fin 3) ℤ).degreeOf w ≤ 0 := fun w ↦ by
    rw [← map_one C, MvPolynomial.degreeOf_C]
  have hQ_deg : ∀ i w, (Q i).degreeOf w ≤ 1 := fun i w ↦ by
    fin_cases i
    · exact (hadd (hdx 2 w) (hmul (hdx 0 w) (hdx 1 w))).trans (by fin_cases w <;> decide)
    · exact (hadd (hmul (hdx 1 w) (hdx 2 w)) (hdx 0 w)).trans (by fin_cases w <;> decide)
    · exact (hadd (hmul (hdx 0 w) (hdx 2 w)) (h1d w)).trans (by fin_cases w <;> decide)
  have ⟨hx0, hx1, hx2⟩ : (0 : Fin 3) = Fin.castSucc 0 ∧ (1 : Fin 3) = Fin.castSucc 1 ∧
      (2 : Fin 3) = Fin.last 2 := ⟨rfl, rfl, rfl⟩
  have heq0 : elimLast q₀ = Polynomial.C 1 * Polynomial.X + Polynomial.C (X 0 * X 1) := by
    simp only [q₀, hx0, hx1, hx2, elimLast_add, elimLast_mul, elimLast_X_castSucc,
      elimLast_X_last, Polynomial.C_mul, Polynomial.C_1, one_mul]
  have heq1 : elimLast q₁ = Polynomial.C (X 1) * Polynomial.X + Polynomial.C (X 0) := by
    simp only [q₁, hx0, hx1, hx2, elimLast_add, elimLast_mul, elimLast_X_castSucc,
      elimLast_X_last]
  have heq2 : elimLast q₂ = Polynomial.C (X 0) * Polynomial.X + Polynomial.C 1 := by
    simp only [q₂, hx0, hx2, elimLast_add, elimLast_mul, elimLast_one, elimLast_X_castSucc,
      elimLast_X_last, Polynomial.C_1]
  have hd0 : (elimLast q₀).natDegree = 1 := heq0 ▸ natDegree_linear_eq_one one_ne_zero
  have hd1 : (elimLast q₁).natDegree = 1 := heq1 ▸ natDegree_linear_eq_one fun h ↦ by
    have := congrArg (MvPolynomial.eval ![0, 1]) h; norm_num at this
  have hd2 : (elimLast q₂).natDegree = 1 := heq2 ▸ natDegree_linear_eq_one fun h ↦ by
    have := congrArg (MvPolynomial.eval ![1, 0]) h; norm_num at this
  have hG0 : mvResLast q₀ q₁ = -X 0 * X 1 ^ 2 + X 0 := by
    rw [mvResLast_def, Polynomial.resultant.eq_def, hd0, hd1, ← Polynomial.resultant.eq_def,
      heq0, heq1, resultant_linear_linear]; ring
  have hG1 : mvResLast q₀ q₂ = -X 0 ^ 2 * X 1 + 1 := by
    rw [mvResLast_def, Polynomial.resultant.eq_def, hd0, hd2, ← Polynomial.resultant.eq_def,
      heq0, heq2, resultant_linear_linear]; ring
  have ⟨hy0, hy1⟩ : (0 : Fin 2) = Fin.castSucc 0 ∧ (1 : Fin 2) = Fin.last 1 := ⟨rfl, rfl⟩
  have helG0 : elimLast (mvResLast q₀ q₁) =
      Polynomial.C (-X 0 : MvPolynomial (Fin 1) ℤ) * Polynomial.X ^ 2 +
        Polynomial.C 0 * Polynomial.X + Polynomial.C (X 0) := by
    rw [hG0]; simp only [hy0, hy1, elimLast_add, elimLast_neg, elimLast_mul, elimLast_pow,
      elimLast_X_castSucc, elimLast_X_last, Polynomial.C_neg, Polynomial.C_0]; ring
  have helG1 : elimLast (mvResLast q₀ q₂) =
      Polynomial.C (-X 0 ^ 2 : MvPolynomial (Fin 1) ℤ) * Polynomial.X + Polynomial.C 1 := by
    rw [hG1]; simp only [hy0, hy1, elimLast_add, elimLast_neg, elimLast_mul, elimLast_pow,
      elimLast_one, elimLast_X_castSucc, elimLast_X_last, Polynomial.C_neg, Polynomial.C_pow,
      Polynomial.C_1]
  have hdG0 : (elimLast (mvResLast q₀ q₁)).natDegree = 2 :=
    helG0 ▸ natDegree_quad_eq_two fun h ↦ by
      have := congrArg (MvPolynomial.eval ![1]) h; norm_num at this
  have hdG1 : (elimLast (mvResLast q₀ q₂)).natDegree = 1 :=
    helG1 ▸ natDegree_linear_eq_one fun h ↦ by
      have := congrArg (MvPolynomial.eval ![1]) h; norm_num at this
  have hiter : eqProjIter (by decide : 1 ≤ 3) 2 Q ⟨0, by decide⟩ = X 0 ^ 5 - X 0 := by
    change mvResLast (mvResLast q₀ q₁) (mvResLast q₀ q₂) = _
    rw [mvResLast_def, Polynomial.resultant.eq_def, hdG0, hdG1, ← Polynomial.resultant.eq_def,
      helG0, helG1, resultant_quad_linear]; ring
  have hdeg5 : (eqProjIter (by decide : 1 ≤ 3) 2 Q ⟨0, by decide⟩).degreeOf 0 = 5 := by
    have hx : (X 0 : MvPolynomial (Fin 1) ℤ).totalDegree ≤ 1 := by simp
    rw [hiter]; refine le_antisymm ((MvPolynomial.degreeOf_le_totalDegree _ 0).trans <|
      (td_sub (td_pow hx) hx).trans (by decide)) ?_
    refine (Polynomial.le_natDegree_of_ne_zero (n := 5) ?_).trans
      ((natDegree_aeval_le_totalDegree ![Polynomial.X] (fun i ↦ by fin_cases i; simp) _).trans
        (totalDegree_fin1_le_degreeOf _))
    have haev : MvPolynomial.aeval (R := ℤ) (![Polynomial.X] : Fin 1 → Polynomial ℤ)
        (X 0 ^ 5 - X 0) = Polynomial.X ^ 5 - Polynomial.X := by
      simp [map_sub]
    rw [haev]
    simp [Polynomial.coeff_X_pow, Polynomial.coeff_X]
  exact ⟨hQ_deg, hdeg5, by omega, by simp [degIter, hdeg5]⟩

/-! ### 2. Subsection 4.4: Worked 4-Variable System -/

/-- First polynomial `f₁ = (z - y)^3 + (x - w)^3 - (x - 1) y + z w` in `ℤ[x, y, z, w]`. -/
noncomputable def sec4Poly1 : MvPolynomial (Fin 4) ℤ :=
  (X 2 - X 1) ^ 3 + (X 0 - X 3) ^ 3 - (X 0 - 1) * X 1 + X 2 * X 3
/-- Second polynomial `f₂ = x^3 + y^3 + z(y - 1) + w x` in `ℤ[x, y, z, w]`. -/
noncomputable def sec4Poly2 : MvPolynomial (Fin 4) ℤ :=
  X 0 ^ 3 + X 1 ^ 3 + X 2 * (X 1 - 1) + X 3 * X 0
/-- Third polynomial `f₃ = w^3 + z^3 + w y + z x` in `ℤ[x, y, z, w]`. -/
noncomputable def sec4Poly3 : MvPolynomial (Fin 4) ℤ :=
  X 3 ^ 3 + X 2 ^ 3 + X 3 * X 1 + X 2 * X 0
/-- Fourth polynomial `f₄ = (z + x)^3 + (w + y)^3 - z x + w y` in `ℤ[x, y, z, w]`. -/
noncomputable def sec4Poly4 : MvPolynomial (Fin 4) ℤ :=
  (X 2 + X 0) ^ 3 + (X 3 + X 1) ^ 3 - X 2 * X 0 + X 3 * X 1

theorem sec4Poly1_def :
    sec4Poly1 = (X 2 - X 1) ^ 3 + (X 0 - X 3) ^ 3 - (X 0 - 1) * X 1 + X 2 * X 3 := by rfl
theorem sec4Poly2_def : sec4Poly2 = X 0 ^ 3 + X 1 ^ 3 + X 2 * (X 1 - 1) + X 3 * X 0 := by rfl
theorem sec4Poly3_def : sec4Poly3 = X 3 ^ 3 + X 2 ^ 3 + X 3 * X 1 + X 2 * X 0 := by rfl
theorem sec4Poly4_def :
    sec4Poly4 = (X 2 + X 0) ^ 3 + (X 3 + X 1) ^ 3 - X 2 * X 0 + X 3 * X 1 := by rfl

@[simp] theorem aeval_sec4Poly1 {A : Type*} [CommRing A] [Algebra ℤ A] (v : Fin 4 → A) :
    aeval v sec4Poly1 = (v 2 - v 1) ^ 3 + (v 0 - v 3) ^ 3 - (v 0 - 1) * v 1 + v 2 * v 3 := by
  simp [sec4Poly1]
@[simp] theorem aeval_sec4Poly2 {A : Type*} [CommRing A] [Algebra ℤ A] (v : Fin 4 → A) :
    aeval v sec4Poly2 = v 0 ^ 3 + v 1 ^ 3 + v 2 * (v 1 - 1) + v 3 * v 0 := by simp [sec4Poly2]
@[simp] theorem aeval_sec4Poly3 {A : Type*} [CommRing A] [Algebra ℤ A] (v : Fin 4 → A) :
    aeval v sec4Poly3 = v 3 ^ 3 + v 2 ^ 3 + v 3 * v 1 + v 2 * v 0 := by simp [sec4Poly3]
@[simp] theorem aeval_sec4Poly4 {A : Type*} [CommRing A] [Algebra ℤ A] (v : Fin 4 → A) :
    aeval v sec4Poly4 = (v 2 + v 0) ^ 3 + (v 3 + v 1) ^ 3 - v 2 * v 0 + v 3 * v 1 := by
  simp [sec4Poly4]

private lemma sec4_ge_three (p : MvPolynomial (Fin 4) ℤ) (k : Fin 4)
    (hev : MvPolynomial.aeval (Pi.single k (Polynomial.X : Polynomial ℤ)) p =
      Polynomial.X ^ 3) : 3 ≤ p.totalDegree := by
  have h := natDegree_aeval_le_totalDegree (Pi.single k (Polynomial.X : Polynomial ℤ))
    (fun i ↦ by by_cases hi : i = k <;> simp [hi]) p
  rwa [hev, Polynomial.natDegree_X_pow] at h

/-- All four Subsection 4.4 benchmark polynomials have exact total degree `3`. -/
theorem sec4Polys_totalDegree :
    sec4Poly1.totalDegree = 3 ∧ sec4Poly2.totalDegree = 3 ∧
      sec4Poly3.totalDegree = 3 ∧ sec4Poly4.totalDegree = 3 := by
  have hx : ∀ i : Fin 4, (X i : MvPolynomial (Fin 4) ℤ).totalDegree ≤ 1 := fun _ ↦ by simp
  have h1 : (1 : MvPolynomial (Fin 4) ℤ).totalDegree ≤ 0 := by simp
  have h1_le : sec4Poly1.totalDegree ≤ 3 := (td_add (td_sub (td_add (td_pow (td_sub (hx 2)
    (hx 1))) (td_pow (td_sub (hx 0) (hx 3)))) (td_mul (td_sub (hx 0) h1) (hx 1)))
    (td_mul (hx 2) (hx 3))).trans (by decide)
  have h2_le : sec4Poly2.totalDegree ≤ 3 := (td_add (td_add (td_add (td_pow (hx 0))
    (td_pow (hx 1))) (td_mul (hx 2) (td_sub (hx 1) h1))) (td_mul (hx 3) (hx 0))).trans (by decide)
  have h3_le : sec4Poly3.totalDegree ≤ 3 := (td_add (td_add (td_add (td_pow (hx 3))
    (td_pow (hx 2))) (td_mul (hx 3) (hx 1))) (td_mul (hx 2) (hx 0))).trans (by decide)
  have h4_le : sec4Poly4.totalDegree ≤ 3 := (td_add (td_sub (td_add (td_pow (td_add (hx 2)
    (hx 0))) (td_pow (td_add (hx 3) (hx 1)))) (td_mul (hx 2) (hx 0)))
    (td_mul (hx 3) (hx 1))).trans (by decide)
  exact ⟨le_antisymm h1_le (sec4_ge_three _ 2 (by simp [Fin.ext_iff])),
    le_antisymm h2_le (sec4_ge_three _ 0 (by simp [Fin.ext_iff])),
    le_antisymm h3_le (sec4_ge_three _ 3 (by simp [Fin.ext_iff])),
    le_antisymm h4_le (sec4_ge_three _ 2 (by simp [Fin.ext_iff]))⟩

/-- First Stage-1 projection resultant `g₁ = res_w(f₁, f₂) ∈ ℤ[x, y, z]`. -/
noncomputable def sec4G1 : MvPolynomial (Fin 3) ℤ := mvResLast sec4Poly1 sec4Poly2
theorem sec4G1_def : sec4G1 = mvResLast sec4Poly1 sec4Poly2 := by rfl
/-- Second Stage-1 resultant `g₂ = res_w(f₁, f₃) ∈ ℤ[x, y, z]`. -/
noncomputable def sec4G2 : MvPolynomial (Fin 3) ℤ := mvResLast sec4Poly1 sec4Poly3
/-- Third Stage-1 resultant `g₃ = res_w(f₁, f₄) ∈ ℤ[x, y, z]`. -/
noncomputable def sec4G3 : MvPolynomial (Fin 3) ℤ := mvResLast sec4Poly1 sec4Poly4
/-- Traditional Stage-2 pivot `h₁ = res_z(g₁, g₂) ∈ ℤ[x, y]`. -/
noncomputable def sec4H1 : MvPolynomial (Fin 2) ℤ := mvResLast sec4G1 sec4G2
/-- Multivariate-resultant Stage-2 pivot `ĥ₁ = res_{w, z}(f₁, f₂, f₃) ∈ ℤ[x, y]`. -/
noncomputable def sec4H1Hat : MvPolynomial (Fin 2) ℤ :=
  mvMultiResLast (s := 2) (r := 2) ![3, 1, 3] (by decide) ![sec4Poly1, sec4Poly2, sec4Poly3]

private lemma resultant_cubic_linear {R : Type*} [CommRing R] (c₃ c₂ c₁ c₀ a b : R) :
    (Polynomial.C c₃ * Polynomial.X ^ 3 + Polynomial.C c₂ * Polynomial.X ^ 2 +
      Polynomial.C c₁ * Polynomial.X + Polynomial.C c₀).resultant
      (Polynomial.C a * Polynomial.X + Polynomial.C b) 3 1 =
      c₃ * b ^ 3 - c₂ * a * b ^ 2 + c₁ * a ^ 2 * b - c₀ * a ^ 3 := by
  rw [Polynomial.resultant]
  have hsyl : (Polynomial.C c₃ * Polynomial.X ^ 3 + Polynomial.C c₂ * Polynomial.X ^ 2 +
      Polynomial.C c₁ * Polynomial.X + Polynomial.C c₀).sylvester
      (Polynomial.C a * Polynomial.X + Polynomial.C b) 3 1 =
      !![b, 0, 0, c₀; a, b, 0, c₁; 0, a, b, c₂; 0, 0, a, c₃] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Polynomial.sylvester, Fin.addCases, Polynomial.coeff_X_pow, Polynomial.coeff_X]
  rw [hsyl, Matrix.det_succ_row_zero (n := 3)]
  simp [Fin.succAbove, Matrix.det_fin_three, Fin.sum_univ_four]; ring

private lemma elimLast_sec4Poly1 : elimLast sec4Poly1 =
    Polynomial.C (-1 : MvPolynomial (Fin 3) ℤ) * Polynomial.X ^ 3 +
      Polynomial.C (3 * X 0) * Polynomial.X ^ 2 + Polynomial.C (X 2 - 3 * X 0 ^ 2) * Polynomial.X +
      Polynomial.C ((X 2 - X 1) ^ 3 + X 0 ^ 3 - (X 0 - 1) * X 1) := by
  have ⟨h0, h1, h2, h3⟩ : (0 : Fin 4) = Fin.castSucc 0 ∧ (1 : Fin 4) = Fin.castSucc 1 ∧
      (2 : Fin 4) = Fin.castSucc 2 ∧ (3 : Fin 4) = Fin.last 3 := ⟨rfl, rfl, rfl, rfl⟩
  have hc3 : Polynomial.C (3 : MvPolynomial (Fin 3) ℤ) = 3 := map_ofNat _ 3
  simp only [sec4Poly1, h0, h1, h2, h3, elimLast_add, elimLast_sub, elimLast_mul, elimLast_pow,
    elimLast_one, elimLast_X_castSucc, elimLast_X_last, Polynomial.C_add, Polynomial.C_sub,
    Polynomial.C_neg, Polynomial.C_mul, Polynomial.C_pow, Polynomial.C_1, hc3]; ring

private lemma elimLast_sec4Poly2 : elimLast sec4Poly2 =
    Polynomial.C (X 0 : MvPolynomial (Fin 3) ℤ) * Polynomial.X +
      Polynomial.C (X 0 ^ 3 + X 1 ^ 3 + X 2 * (X 1 - 1)) := by
  have ⟨h0, h1, h2, h3⟩ : (0 : Fin 4) = Fin.castSucc 0 ∧ (1 : Fin 4) = Fin.castSucc 1 ∧
      (2 : Fin 4) = Fin.castSucc 2 ∧ (3 : Fin 4) = Fin.last 3 := ⟨rfl, rfl, rfl, rfl⟩
  simp only [sec4Poly2, h0, h1, h2, h3, elimLast_add, elimLast_sub, elimLast_mul, elimLast_pow,
    elimLast_one, elimLast_X_castSucc, elimLast_X_last, Polynomial.C_add, Polynomial.C_sub,
    Polynomial.C_mul, Polynomial.C_pow, Polynomial.C_1]; ring

/-- Exact closed form of `g₁ = res_w(f₁, f₂)` in `ℤ[x, y, z]`. -/
theorem sec4G1_eq :
    let b : MvPolynomial (Fin 3) ℤ := X 0 ^ 3 + X 1 ^ 3 + X 2 * (X 1 - 1)
    sec4G1 = -b ^ 3 - 3 * X 0 ^ 2 * b ^ 2 + (X 2 - 3 * X 0 ^ 2) * X 0 ^ 2 * b -
      ((X 2 - X 1) ^ 3 + X 0 ^ 3 - (X 0 - 1) * X 1) * X 0 ^ 3 := by
  intro b
  have hdeg1 : (elimLast sec4Poly1).natDegree = 3 :=
    elimLast_sec4Poly1 ▸ natDegree_cubic_eq_three (by norm_num)
  have hdeg2 : (elimLast sec4Poly2).natDegree = 1 :=
    elimLast_sec4Poly2 ▸ natDegree_linear_eq_one (by simp)
  rw [sec4G1_def, mvResLast_def, Polynomial.resultant.eq_def, hdeg1, hdeg2,
    ← Polynomial.resultant.eq_def, elimLast_sec4Poly1, elimLast_sec4Poly2, resultant_cubic_linear]
  dsimp only [b]; ring

private noncomputable def exp3 (a b c : ℕ) : Fin 3 →₀ ℕ :=
  a • Finsupp.single 0 1 + b • Finsupp.single 1 1 + c • Finsupp.single 2 1

private lemma exp3_inj {a₁ b₁ c₁ a₂ b₂ c₂ : ℕ}
    (h : exp3 a₁ b₁ c₁ = exp3 a₂ b₂ c₂) : a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ :=
  ⟨by simpa [exp3] using congrArg (· 0) h, by simpa [exp3] using congrArg (· 1) h,
    by simpa [exp3] using congrArg (· 2) h⟩

private lemma exp3_sum (a b c : ℕ) : (exp3 a b c).sum (fun _ e ↦ e) = a + b + c := by
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_three]; simp [exp3]

private lemma monomial_exp3_eq (a b c : ℕ) (r : ℤ) :
    monomial (exp3 a b c) r = C r * X 0 ^ a * X 1 ^ b * X 2 ^ c := by
  simp only [exp3, X_pow_eq_monomial, C_mul_monomial, mul_one, monomial_mul_monomial, add_assoc,
    Finsupp.smul_single, smul_eq_mul]

private def sec4G1Terms : List (ℕ × ℕ × ℕ × ℤ) :=
  [ (9,0,0,-1), (8,0,0,-3), (7,0,0,-3), (6,3,0,-3), (6,1,1,-3), (6,0,1,3), (6,0,0,-1), (5,3,0,-6),
    (5,1,1,-6), (5,0,1,7), (4,3,0,-3), (4,1,1,-3), (4,1,0,1), (4,0,1,3), (3,6,0,-3), (3,4,1,-6),
    (3,3,1,6), (3,3,0,1), (3,2,2,-3), (3,2,1,-3), (3,1,2,9), (3,1,0,-1), (3,0,3,-1), (3,0,2,-3),
    (2,6,0,-3), (2,4,1,-6), (2,3,1,7), (2,2,2,-3), (2,1,2,7), (2,0,2,-4), (0,9,0,-1), (0,7,1,-3),
    (0,6,1,3), (0,5,2,-3), (0,4,2,6), (0,3,3,-1), (0,3,2,-3), (0,2,3,3), (0,1,3,-3), (0,0,3,1) ]

private lemma support_sum_monomial_list {σ : Type*} [DecidableEq σ] :
    ∀ (l : List ((σ →₀ ℕ) × ℤ)), (l.map Prod.fst).Nodup → (∀ p ∈ l, p.2 ≠ 0) →
      ((l.map fun p ↦ monomial p.1 p.2).sum).support = (l.map Prod.fst).toFinset ∧
        ∀ p ∈ l, ((l.map fun p ↦ monomial p.1 p.2).sum).coeff p.1 = p.2
  | [], _, _ => by simp
  | hd :: tl, hn, hnz => by
    rw [List.map_cons, List.nodup_cons] at hn
    have ih := support_sum_monomial_list tl hn.2 (fun q hq ↦ hnz q (by simp [hq]))
    have hnot : hd.1 ∉ ((tl.map fun p ↦ monomial p.1 p.2).sum).support := by
      rw [ih.1, List.mem_toFinset]; exact hn.1
    refine ⟨?_, fun q hq ↦ ?_⟩
    · ext m; simp only [List.map_cons, List.sum_cons, List.toFinset_cons, Finset.mem_insert,
        mem_support_iff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_monomial]
      split_ifs with h
      · subst h; simp [MvPolynomial.notMem_support_iff.1 hnot, hnz hd (by simp)]
      · simp [← mem_support_iff, ih.1, Ne.symm h]
    · simp only [List.map_cons, List.sum_cons, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
      rcases List.mem_cons.1 hq with rfl | hqtl
      · simp [MvPolynomial.notMem_support_iff.1 hnot]
      · have hne : hd.1 ≠ q.1 := fun heq ↦ hn.1 (heq ▸ List.mem_map.2 ⟨q, hqtl, rfl⟩)
        rw [MvPolynomial.coeff_monomial, ite_eq_right hne, zero_add]; exact ih.2 q hqtl

/-- **Worked Example `g₁ = res_w(f₁, f₂)` (lines 408–410)**: `sec4G1` equals its 40-term
expansion, has total degree `D = 9`, leading term `-x^9`, and exact term count `40`. -/
theorem sec4G1_degree_and_terms :
    sec4G1.totalDegree = 9 ∧ sec4G1.coeff (Finsupp.single 0 9) = -1 ∧ sec4G1.support.card = 40 := by
  let raw : List ((Fin 3 →₀ ℕ) × ℤ) := sec4G1Terms.map fun t ↦ (exp3 t.1 t.2.1 t.2.2.1, t.2.2.2)
  have hnodup : (raw.map Prod.fst).Nodup := by
    rw [show raw.map Prod.fst = (sec4G1Terms.map fun t ↦ (t.1, t.2.1, t.2.2.1)).map
      (fun u ↦ exp3 u.1 u.2.1 u.2.2) by simp [raw, Function.comp_def]]
    exact List.Nodup.map (fun _ _ h ↦ by rcases exp3_inj h with ⟨h1, h2, h3⟩; ext <;> assumption)
      (by decide)
  have hsum : sec4G1 = (raw.map fun p ↦ monomial p.1 p.2).sum := by
    rw [show (raw.map fun p ↦ monomial p.1 p.2).sum = (sec4G1Terms.map fun t ↦
      C t.2.2.2 * X 0 ^ t.1 * X 1 ^ t.2.1 * X 2 ^ t.2.2.1).sum by
      simp only [raw, List.map_map, Function.comp_def, monomial_exp3_eq], sec4G1_eq]
    dsimp only [sec4G1Terms]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, map_neg, map_one, map_ofNat]; ring
  obtain ⟨hsupp, hcoeff⟩ := support_sum_monomial_list raw hnodup fun p hp ↦ by
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hp
    exact (by decide : ∀ t ∈ sec4G1Terms, t.2.2.2 ≠ 0) t ht
  rw [hsum]
  have hlead : ((raw.map fun p ↦ monomial p.1 p.2).sum).coeff (Finsupp.single 0 9) = -1 := by
    rw [show Finsupp.single 0 9 = exp3 9 0 0 by ext i; fin_cases i <;> simp [exp3]]
    exact hcoeff _ (List.mem_map.2 ⟨(9, 0, 0, -1), by simp [sec4G1Terms], rfl⟩)
  have hdeg_le : ((raw.map fun p ↦ monomial p.1 p.2).sum).totalDegree ≤ 9 :=
    Finset.sup_le fun m hm ↦ by
      rw [hsupp, List.mem_toFinset, List.mem_map] at hm
      obtain ⟨p, hp, rfl⟩ := hm; obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hp; rw [exp3_sum]
      exact (by decide : ∀ u ∈ sec4G1Terms, u.1 + u.2.1 + u.2.2.1 ≤ 9) t ht
  have hdeg_ge : 9 ≤ ((raw.map fun p ↦ monomial p.1 p.2).sum).totalDegree := by
    rw [show (9 : ℕ) = (Finsupp.single (0 : Fin 3) 9).sum fun _ e ↦ e by simp]
    exact MvPolynomial.le_totalDegree (mem_support_iff.2 (by rw [hlead]; norm_num))
  exact ⟨by omega, hlead, by
    rw [hsupp, List.toFinset_card_of_nodup hnodup, List.length_map, List.length_map]; decide⟩

private lemma totalDegree_splitLastEquiv_le {s r : ℕ} (f : MvPolynomial (Fin (s + r)) ℝ) :
    (splitLastEquiv ℝ s r f).totalDegree ≤ f.totalDegree := by
  conv_lhs => rw [f.as_sum, map_sum]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm ↦ ?_)
  rw [MvPolynomial.monomial_eq, Finsupp.prod, map_mul, splitLastEquiv_C, map_prod]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_; rw [MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun i _ ↦ ?_).trans
    (by simpa [Finsupp.sum] using MvPolynomial.le_totalDegree hm))
  rw [map_pow]; refine (MvPolynomial.totalDegree_pow _ _).trans ?_
  have hxi : (splitLastEquiv ℝ s r (X i)).totalDegree ≤ 1 := by
    induction i using Fin.addCases with
    | left _ => rw [splitLastEquiv_X_castAdd, MvPolynomial.totalDegree_C]; omega
    | right _ => rw [splitLastEquiv_X_natAdd]; simp
  exact (Nat.mul_le_mul_left (m i) hxi).trans (mul_one _).le

private lemma splitLastEquiv_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (s r : ℕ) (p : MvPolynomial (Fin (s + r)) R) :
    splitLastEquiv S s r (MvPolynomial.map φ p) =
      MvPolynomial.map (MvPolynomial.map φ) (splitLastEquiv R s r p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp | add a b ha hb => simp [ha, hb]
  | mul_X p k hp =>
    rw [map_mul, map_mul, map_mul, hp, map_mul, map_X]
    congr 1; induction k using Fin.addCases <;> simp

private lemma degreeOf_last_pos_of_eval_ne {n : ℕ} {f : MvPolynomial (Fin (n + 1)) ℝ}
    (x' : Fin n → ℝ) {t₁ t₂ : ℝ} (hne : eval (Fin.snoc x' t₁) f ≠ eval (Fin.snoc x' t₂) f) :
    0 < f.degreeOf (Fin.last n) := Nat.pos_of_ne_zero fun h0 ↦ hne <| by
  obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.1 ((natDegree_elimLast f).trans h0)
  rw [← eval_elimLast_map x' t₁ f, ← eval_elimLast_map x' t₂ f, ← hc, Polynomial.map_C,
    Polynomial.eval_C, Polynomial.eval_C]

/-- Over `ℝ`, `sec4G1`, `sec4G2`, `sec4H1`, and `sec4H1Hat` are all implicit equational
constraints of `{f₁ = 0 ∧ f₂ = 0 ∧ f₃ = 0}` under successive variable elimination. -/
theorem sec4_equationalConstraints :
    let mapR {m : ℕ} (p : MvPolynomial (Fin m) ℤ) : MvPolynomial (Fin m) ℝ :=
      MvPolynomial.map (Int.castRingHom ℝ) p
    let Φ₄ : (Fin 4 → ℝ) → Prop := fun v ↦
      eval v (mapR sec4Poly1) = 0 ∧ eval v (mapR sec4Poly2) = 0 ∧ eval v (mapR sec4Poly3) = 0
    let Φ₃ : (Fin 3 → ℝ) → Prop := fun v' ↦ ∃ w : ℝ, Φ₄ (Fin.snoc v' w)
    let Φ₂ : (Fin 2 → ℝ) → Prop := fun v'' ↦ ∃ z : ℝ, Φ₃ (Fin.snoc v'' z)
    IsEquationalConstraint Φ₃ (mapR sec4G1) ∧ IsEquationalConstraint Φ₃ (mapR sec4G2) ∧
      IsEquationalConstraint Φ₂ (mapR sec4H1) ∧ IsEquationalConstraint Φ₂ (mapR sec4H1Hat) := by
  intro mapR Φ₄ Φ₃ Φ₂
  have hf1 : IsEquationalConstraint Φ₄ (mapR sec4Poly1) :=
    (isEquationalConstraint_iff _ _).2 fun _ h ↦ h.1
  have hf2 : IsEquationalConstraint Φ₄ (mapR sec4Poly2) :=
    (isEquationalConstraint_iff _ _).2 fun _ h ↦ h.2.1
  have hf3 : IsEquationalConstraint Φ₄ (mapR sec4Poly3) :=
    (isEquationalConstraint_iff _ _).2 fun _ h ↦ h.2.2
  have hmap_res : ∀ {m : ℕ} (p q : MvPolynomial (Fin (m + 1)) ℤ),
      mapR (mvResLast p q) = mvResLast (mapR p) (mapR q) := fun {m} p q ↦ by
    let φ : MvPolynomial (Fin m) ℤ →+* MvPolynomial (Fin m) ℝ :=
      MvPolynomial.map (Int.castRingHom ℝ)
    have hinj : Function.Injective φ := MvPolynomial.map_injective _ Int.cast_injective
    have he : ∀ r : MvPolynomial (Fin (m + 1)) ℤ, elimLast (mapR r) = (elimLast r).map φ :=
      fun r ↦ by
        rw [elimLast_def, elimLast_def]
        exact MvPolynomial.finSuccEquiv'_map (Int.castRingHom ℝ) (Fin.last _) r
    rw [mvResLast_def, mvResLast_def, he p, he q, Polynomial.natDegree_map_eq_of_injective hinj,
      Polynomial.natDegree_map_eq_of_injective hinj, Polynomial.resultant_map_map]
  have hd1 : 0 < (mapR sec4Poly1).degreeOf (Fin.last 3) :=
    degreeOf_last_pos_of_eval_ne ![0, 0, 0] (t₁ := 0) (t₂ := 1)
      (by simp [mapR, sec4Poly1]; norm_num)
  have hg1_ec : IsEquationalConstraint Φ₃ (mapR sec4G1) := (hmap_res sec4Poly1 sec4Poly2) ▸
    isEquationalConstraint_mvResLast hf1 hf2 (Or.inl hd1)
  have hg2_ec : IsEquationalConstraint Φ₃ (mapR sec4G2) := (hmap_res sec4Poly1 sec4Poly3) ▸
    isEquationalConstraint_mvResLast hf1 hf3 (Or.inl hd1)
  have hh1_ec : IsEquationalConstraint Φ₂ (mapR sec4H1) := (hmap_res sec4G1 sec4G2) ▸
    isEquationalConstraint_mvResLast hg1_ec hg2_ec (Or.inl <|
      degreeOf_last_pos_of_eval_ne ![0, 0] (t₁ := 0) (t₂ := 1)
        (by simp only [mapR, eval_map]; rw [sec4G1_eq]; simp))
  have hh1hat_ec : IsEquationalConstraint Φ₂ (mapR sec4H1Hat) := by
    have hmap_multi : mapR sec4H1Hat = mvMultiResLast (s := 2) (r := 2) ![3, 1, 3] (by decide)
        ![mapR sec4Poly1, mapR sec4Poly2, mapR sec4Poly3] := by
      rw [sec4H1Hat, mvMultiResLast_def, mvMultiResLast_def]
      change MvPolynomial.map (Int.castRingHom ℝ)
        (MvPolynomial.affineMultivariateResultant _ _ _) = _
      rw [MvPolynomial.map_affineMultivariateResultant]
      congr 1; funext k; fin_cases k <;> exact (splitLastEquiv_map _ 2 2 _).symm
    have ⟨h1, _, h3, _⟩ := sec4Polys_totalDegree
    have h2_split : (splitLastEquiv ℝ 2 2 (mapR sec4Poly2)).totalDegree ≤ 1 := by
      have hx0 : (0 : Fin 4) = Fin.castAdd 2 (0 : Fin 2) := by decide
      have hx1 : (1 : Fin 4) = Fin.castAdd 2 (1 : Fin 2) := by decide
      have hx2 : (2 : Fin 4) = Fin.natAdd 2 (0 : Fin 2) := by decide
      have hx3 : (3 : Fin 4) = Fin.natAdd 2 (1 : Fin 2) := by decide
      have hsplit : splitLastEquiv ℝ 2 2 (mapR sec4Poly2) =
          C (X 0 ^ 3 + X 1 ^ 3) + X 0 * C (X 1 - 1) + X 1 * C (X 0) := by
        simp only [mapR, sec4Poly2, map_add, map_sub, map_mul, map_pow, map_one,
          MvPolynomial.map_X, hx0, hx1, hx2, hx3, splitLastEquiv_X_castAdd,
          splitLastEquiv_X_natAdd]
      have hx' : ∀ i : Fin 2,
          (X i : MvPolynomial (Fin 2) (MvPolynomial (Fin 2) ℝ)).totalDegree ≤ 1 :=
        fun _ ↦ by simp
      have hc' : ∀ p : MvPolynomial (Fin 2) ℝ,
          (C p : MvPolynomial (Fin 2) (MvPolynomial (Fin 2) ℝ)).totalDegree ≤ 0 :=
        fun _ ↦ by simp
      rw [hsplit]
      exact (td_add (td_add (hc' _) (td_mul (hx' 0) (hc' _)))
        (td_mul (hx' 1) (hc' _))).trans (by decide)
    have hm := isEquationalConstraint_mvMultiResLast (s := 2) (r := 2) (Φ := Φ₄) (d := ![3, 1, 3])
      (by decide) (f := ![mapR sec4Poly1, mapR sec4Poly2, mapR sec4Poly3])
      (fun k ↦ by fin_cases k <;> [exact hf1; exact hf2; exact hf3])
      (fun k ↦ by
        fin_cases k
        · exact (totalDegree_splitLastEquiv_le _).trans ((totalDegree_map_le' _ _).trans h1.le)
        · exact h2_split
        · exact (totalDegree_splitLastEquiv_le _).trans ((totalDegree_map_le' _ _).trans h3.le))
    rw [hmap_multi, isEquationalConstraint_iff]; intro x'' ⟨z, w, hw⟩
    refine (isEquationalConstraint_iff _ _).1 hm x'' ⟨![z, w], ?_⟩
    rwa [show Fin.append x'' ![z, w] = Fin.snoc (Fin.snoc x'' z) w by ext i; fin_cases i <;> rfl]
  exact ⟨hg1_ec, hg2_ec, hh1_ec, hh1hat_ec⟩

/-! ### 3. Subsection 4.7: Detecting Spurious Factors via Bézout -/

/-- **Bézout criterion (line 477)**: if `B ≠ 0` (`B.natDegree ≤ D`), no `p` with `D < p.natDegree`
divides `B`. -/
theorem not_dvd_of_bezout_bound {R : Type*} [CommRing R] [IsDomain R] {B p : Polynomial R}
    {D_bezout : ℕ} (hB0 : B ≠ 0) (hBdeg : B.natDegree ≤ D_bezout)
    (hpdeg : D_bezout < p.natDegree) : ¬ p ∣ B :=
  fun hpB ↦ absurd (Polynomial.natDegree_le_of_dvd hpB hB0) (by omega)

/-- Over a field `K`, an irreducible `p` with `D_bezout < p.natDegree` is coprime to `B`. -/
theorem isCoprime_of_bezout_bound {K : Type*} [Field K] {B p : Polynomial K}
    {D_bezout : ℕ} (hB0 : B ≠ 0) (hBdeg : B.natDegree ≤ D_bezout)
    (hp_irr : Irreducible p) (hpdeg : D_bezout < p.natDegree) : IsCoprime p B :=
  hp_irr.coprime_iff_not_dvd.2 (not_dvd_of_bezout_bound hB0 hBdeg hpdeg)

/-- **Iterative tightening (line 489)**: given pairwise relatively prime factors `g` of `B`,
no `p` coprime to each `g i` with `D - ∑ i ∈ s, (g i).natDegree < p.natDegree` divides `B`. -/
theorem not_dvd_of_bezout_bound_tightened {K ι : Type*} [Field K] {s : Finset ι}
    {g : ι → Polynomial K} {B p : Polynomial K} {D_bezout : ℕ} (hB0 : B ≠ 0)
    (hBdeg : B.natDegree ≤ D_bezout) (hpair : (s : Set ι).Pairwise (Function.onFun IsRelPrime g))
    (hgB : ∀ i ∈ s, g i ∣ B) (hp_rel : ∀ i ∈ s, IsRelPrime p (g i))
    (hpdeg : D_bezout - ∑ i ∈ s, (g i).natDegree < p.natDegree) : ¬ p ∣ B := fun hpB ↦ by
  have hmul := (IsRelPrime.prod_right hp_rel).mul_dvd hpB (Finset.prod_dvd_of_isRelPrime hpair hgB)
  have hne := ne_zero_of_dvd_ne_zero hB0 hmul
  have hdeg := Polynomial.natDegree_le_of_dvd hmul hB0
  rw [Polynomial.natDegree_mul (left_ne_zero_of_mul hne) (right_ne_zero_of_mul hne),
    Polynomial.natDegree_prod s g (fun i hi ↦ ne_zero_of_dvd_ne_zero hB0 (hgB i hi))] at hdeg
  omega

/-- First Subsection 4.7 degree-5 polynomial `f` (line 482). -/
noncomputable def sec4DetectF : MvPolynomial (Fin 3) ℤ := -34 * X 0 ^ 2 * X 2 ^ 3 - 20 * X 1 ^ 5 +
  7 * X 0 ^ 2 * X 1 ^ 2 - 43 * X 1 ^ 3 * X 2 + 63 * X 0 + 16 * X 2
/-- Second Subsection 4.7 degree-5 polynomial `g` (line 483). -/
noncomputable def sec4DetectG : MvPolynomial (Fin 3) ℤ :=
  13 * X 0 * X 2 ^ 4 - 27 * X 2 ^ 4 - 21 * X 0 * X 1 ^ 2 + 30 * X 1 * X 2 - 42 * X 0 - 81
/-- Third Subsection 4.7 degree-5 polynomial `h` (line 484). -/
noncomputable def sec4DetectH : MvPolynomial (Fin 3) ℤ := -65 * X 0 * X 2 ^ 4 + 13 * X 2 ^ 5 +
  30 * X 0 ^ 3 * X 2 + 17 * X 0 * X 1 ^ 3 + 25 * X 1 * X 2 + 78

/-- Iterated resultant `res_y(res_z(f, g), res_z(f, h)) ∈ ℤ[x]` for the Subsection 4.7 example. -/
noncomputable def sec4DetectIterRes : MvPolynomial (Fin 1) ℤ :=
  mvResLast (mvResLast sec4DetectF sec4DetectG) (mvResLast sec4DetectF sec4DetectH)

/-- Multivariate resultant `res_{y, z}(f, g, h) ∈ ℤ[x]` for the Subsection 4.7 example. -/
noncomputable def sec4DetectMultiRes : MvPolynomial (Fin 1) ℤ :=
  mvMultiResLast (s := 1) (r := 2) ![5, 4, 5] (by decide)
    ![sec4DetectF, sec4DetectG, sec4DetectH]

theorem sec4DetectF_def : sec4DetectF = -34 * X 0 ^ 2 * X 2 ^ 3 - 20 * X 1 ^ 5 +
    7 * X 0 ^ 2 * X 1 ^ 2 - 43 * X 1 ^ 3 * X 2 + 63 * X 0 + 16 * X 2 := by rfl
theorem sec4DetectG_def : sec4DetectG = 13 * X 0 * X 2 ^ 4 - 27 * X 2 ^ 4 -
    21 * X 0 * X 1 ^ 2 + 30 * X 1 * X 2 - 42 * X 0 - 81 := by rfl
theorem sec4DetectH_def : sec4DetectH = -65 * X 0 * X 2 ^ 4 + 13 * X 2 ^ 5 +
    30 * X 0 ^ 3 * X 2 + 17 * X 0 * X 1 ^ 3 + 25 * X 1 * X 2 + 78 := by rfl
theorem sec4DetectIterRes_def : sec4DetectIterRes =
    mvResLast (mvResLast sec4DetectF sec4DetectG) (mvResLast sec4DetectF sec4DetectH) := by rfl
theorem sec4DetectMultiRes_def : sec4DetectMultiRes =
    mvMultiResLast (s := 1) (r := 2) ![5, 4, 5] (by decide)
      ![sec4DetectF, sec4DetectG, sec4DetectH] := by rfl

private lemma sec4Detect_nonvanishing_aux :
    sec4DetectIterRes ≠ 0 ∧ sec4DetectMultiRes ≠ 0 ∧
      (elimLast (mvResLast sec4DetectF sec4DetectG)).natDegree = 20 :=
  sec4Detect_nonvanishing_of_eq sec4DetectF sec4DetectG sec4DetectH rfl rfl rfl

/-- Both the iterated resultant `sec4DetectIterRes` and the multivariate resultant
`sec4DetectMultiRes` of `(sec4DetectF, sec4DetectG, sec4DetectH)` are unconditionally nonzero in
`ℤ[x]`. -/
theorem sec4Detect_nonvanishing : sec4DetectIterRes ≠ 0 ∧ sec4DetectMultiRes ≠ 0 :=
  ⟨sec4Detect_nonvanishing_aux.1, sec4Detect_nonvanishing_aux.2.1⟩

private lemma sec4Detect_totalDegrees :
    sec4DetectF.totalDegree = 5 ∧ sec4DetectG.totalDegree = 5 ∧ sec4DetectH.totalDegree = 5 := by
  have hx : ∀ i : Fin 3, (X i : MvPolynomial (Fin 3) ℤ).totalDegree ≤ 1 := fun _ ↦ by simp
  have hF_le : sec4DetectF.totalDegree ≤ 5 := (td_add (td_add (td_sub (td_add (td_sub
    (td_mul (td_mul (td_neg (td_ofNat 34)) (td_pow (hx 0))) (td_pow (hx 2)))
    (td_mul (td_ofNat 20) (td_pow (hx 1)))) (td_mul (td_mul (td_ofNat 7) (td_pow (hx 0)))
    (td_pow (hx 1)))) (td_mul (td_mul (td_ofNat 43) (td_pow (hx 1))) (hx 2)))
    (td_mul (td_ofNat 63) (hx 0))) (td_mul (td_ofNat 16) (hx 2))).trans (by decide)
  have hG_le : sec4DetectG.totalDegree ≤ 5 := (td_sub (td_sub (td_add (td_sub (td_sub
    (td_mul (td_mul (td_ofNat 13) (hx 0)) (td_pow (hx 2))) (td_mul (td_ofNat 27) (td_pow (hx 2))))
    (td_mul (td_mul (td_ofNat 21) (hx 0)) (td_pow (hx 1)))) (td_mul (td_mul (td_ofNat 30) (hx 1))
    (hx 2))) (td_mul (td_ofNat 42) (hx 0))) (td_ofNat 81)).trans (by decide)
  have hH_le : sec4DetectH.totalDegree ≤ 5 := (td_add (td_add (td_add (td_add (td_add
    (td_mul (td_mul (td_neg (td_ofNat 65)) (hx 0)) (td_pow (hx 2)))
    (td_mul (td_ofNat 13) (td_pow (hx 2)))) (td_mul (td_mul (td_ofNat 30) (td_pow (hx 0)))
    (hx 2))) (td_mul (td_mul (td_ofNat 17) (hx 0)) (td_pow (hx 1))))
    (td_mul (td_mul (td_ofNat 25) (hx 1)) (hx 2))) (td_ofNat 78)).trans (by decide)
  have h5_ge : ∀ (p : MvPolynomial (Fin 3) ℤ) (v : Fin 3 → Polynomial ℤ),
      (∀ i, (v i).natDegree ≤ 1) → (MvPolynomial.aeval v p).coeff 5 ≠ 0 → 5 ≤ p.totalDegree :=
    fun p v hv hc ↦
      (Polynomial.le_natDegree_of_ne_zero hc).trans (natDegree_aeval_le_totalDegree v hv p)
  have hF_ge : 5 ≤ sec4DetectF.totalDegree := h5_ge sec4DetectF ![0, Polynomial.X, 0]
    (fun i ↦ by fin_cases i <;> simp) (by
      rw [show MvPolynomial.aeval (![0, Polynomial.X, 0] : Fin 3 → Polynomial ℤ) sec4DetectF =
        -(20 * Polynomial.X ^ 5) by simp [sec4DetectF], ← map_ofNat Polynomial.C 20]; simp)
  have hG_ge : 5 ≤ sec4DetectG.totalDegree := h5_ge sec4DetectG ![Polynomial.X, 0, Polynomial.X]
    (fun i ↦ by fin_cases i <;> simp) (by
      rw [show MvPolynomial.aeval (![Polynomial.X, 0, Polynomial.X] : Fin 3 → Polynomial ℤ)
          sec4DetectG = 13 * Polynomial.X ^ 5 - 27 * Polynomial.X ^ 4 - 42 * Polynomial.X - 81 by
          simp [sec4DetectG]; ring, ← map_ofNat Polynomial.C 13, ← map_ofNat Polynomial.C 27,
        ← map_ofNat Polynomial.C 42, ← map_ofNat Polynomial.C 81]
      simp [Polynomial.coeff_X_pow, Polynomial.coeff_X])
  have hH_ge : 5 ≤ sec4DetectH.totalDegree := h5_ge sec4DetectH ![0, 0, Polynomial.X]
    (fun i ↦ by fin_cases i <;> simp) (by
      rw [show MvPolynomial.aeval (![0, 0, Polynomial.X] : Fin 3 → Polynomial ℤ) sec4DetectH =
          13 * Polynomial.X ^ 5 + 78 by simp [sec4DetectH],
        ← map_ofNat Polynomial.C 13, ← map_ofNat Polynomial.C 78]
      simp [Polynomial.coeff_X_pow])
  exact ⟨le_antisymm hF_le hF_ge, le_antisymm hG_le hG_ge, le_antisymm hH_le hH_ge⟩

/-- Both the iterated resultant `sec4DetectIterRes` and the multivariate resultant
`sec4DetectMultiRes` of `(sec4DetectF, sec4DetectG, sec4DetectH)` are implicit equational
constraints of `{f = 0 ∧ g = 0 ∧ h = 0}` after eliminating `z` and `y`. -/
theorem sec4Detect_equationalConstraints :
    let mapR {m : ℕ} (p : MvPolynomial (Fin m) ℤ) : MvPolynomial (Fin m) ℝ :=
      MvPolynomial.map (Int.castRingHom ℝ) p
    let Φ₃ : (Fin 3 → ℝ) → Prop := fun v ↦
      eval v (mapR sec4DetectF) = 0 ∧ eval v (mapR sec4DetectG) = 0 ∧
        eval v (mapR sec4DetectH) = 0
    let Φ₁ : (Fin 1 → ℝ) → Prop := fun x ↦ ∃ y z : ℝ, Φ₃ ![x 0, y, z]
    IsEquationalConstraint Φ₁ (mapR sec4DetectIterRes) ∧
      IsEquationalConstraint Φ₁ (mapR sec4DetectMultiRes) := by
  intro mapR Φ₃ Φ₁
  have hf : IsEquationalConstraint Φ₃ (mapR sec4DetectF) :=
    (isEquationalConstraint_iff _ _).2 fun _ h ↦ h.1
  have hg : IsEquationalConstraint Φ₃ (mapR sec4DetectG) :=
    (isEquationalConstraint_iff _ _).2 fun _ h ↦ h.2.1
  have hh : IsEquationalConstraint Φ₃ (mapR sec4DetectH) :=
    (isEquationalConstraint_iff _ _).2 fun _ h ↦ h.2.2
  have hmap_res : ∀ {m : ℕ} (p q : MvPolynomial (Fin (m + 1)) ℤ),
      mapR (mvResLast p q) = mvResLast (mapR p) (mapR q) := fun {m} p q ↦ by
    let φ : MvPolynomial (Fin m) ℤ →+* MvPolynomial (Fin m) ℝ :=
      MvPolynomial.map (Int.castRingHom ℝ)
    have hinj : Function.Injective φ := MvPolynomial.map_injective _ Int.cast_injective
    have he : ∀ r : MvPolynomial (Fin (m + 1)) ℤ, elimLast (mapR r) = (elimLast r).map φ :=
      fun r ↦ by
        rw [elimLast_def, elimLast_def]
        exact MvPolynomial.finSuccEquiv'_map (Int.castRingHom ℝ) (Fin.last _) r
    rw [mvResLast_def, mvResLast_def, he p, he q, Polynomial.natDegree_map_eq_of_injective hinj,
      Polynomial.natDegree_map_eq_of_injective hinj, Polynomial.resultant_map_map]
  have hd_f : 0 < (mapR sec4DetectF).degreeOf (Fin.last 2) :=
    degreeOf_last_pos_of_eval_ne ![0, 0] (t₁ := 0) (t₂ := 1) (by simp [mapR, sec4DetectF])
  let Φ₂ : (Fin 2 → ℝ) → Prop := fun v' ↦ ∃ z : ℝ, Φ₃ (Fin.snoc v' z)
  have hfg_ec : IsEquationalConstraint Φ₂ (mapR (mvResLast sec4DetectF sec4DetectG)) :=
    (hmap_res sec4DetectF sec4DetectG) ▸ isEquationalConstraint_mvResLast hf hg (Or.inl hd_f)
  have hfh_ec : IsEquationalConstraint Φ₂ (mapR (mvResLast sec4DetectF sec4DetectH)) :=
    (hmap_res sec4DetectF sec4DetectH) ▸ isEquationalConstraint_mvResLast hf hh (Or.inl hd_f)
  have hfg_deg : 0 < (mapR (mvResLast sec4DetectF sec4DetectG)).degreeOf (Fin.last 1) := by
    rw [← natDegree_elimLast, elimLast_def, MvPolynomial.finSuccEquiv'_map,
      Polynomial.natDegree_map_eq_of_injective (MvPolynomial.map_injective _ Int.cast_injective),
      ← elimLast_def, sec4Detect_nonvanishing_aux.2.2]
    decide
  have hiter_ec : IsEquationalConstraint Φ₁ (mapR sec4DetectIterRes) := by
    have hm := (hmap_res (mvResLast sec4DetectF sec4DetectG) (mvResLast sec4DetectF sec4DetectH)) ▸
      isEquationalConstraint_mvResLast hfg_ec hfh_ec (Or.inl hfg_deg)
    rw [isEquationalConstraint_iff]; intro x ⟨y, z, hyz⟩
    refine (isEquationalConstraint_iff _ _).1 hm x ⟨y, z, ?_⟩
    rwa [show Fin.snoc (Fin.snoc x y) z = ![x 0, y, z] by ext i; fin_cases i <;> rfl]
  have hmulti_ec : IsEquationalConstraint Φ₁ (mapR sec4DetectMultiRes) := by
    have hmap_multi : mapR sec4DetectMultiRes =
        mvMultiResLast (s := 1) (r := 2) ![5, 4, 5] (by decide)
          ![mapR sec4DetectF, mapR sec4DetectG, mapR sec4DetectH] := by
      rw [sec4DetectMultiRes, mvMultiResLast_def, mvMultiResLast_def]
      change MvPolynomial.map (Int.castRingHom ℝ)
        (MvPolynomial.affineMultivariateResultant _ _ _) = _
      rw [MvPolynomial.map_affineMultivariateResultant]
      congr 1; funext k; fin_cases k <;> exact (splitLastEquiv_map _ 1 2 _).symm
    obtain ⟨hF_eq, _, hH_eq⟩ := sec4Detect_totalDegrees
    have hG_split : (splitLastEquiv ℝ 1 2 (mapR sec4DetectG)).totalDegree ≤ 4 := by
      have hx0 : (0 : Fin 3) = Fin.castAdd 2 (0 : Fin 1) := by decide
      have hx1 : (1 : Fin 3) = Fin.natAdd 1 (0 : Fin 2) := by decide
      have hx2 : (2 : Fin 3) = Fin.natAdd 1 (1 : Fin 2) := by decide
      have hsplit : splitLastEquiv ℝ 1 2 (mapR sec4DetectG) =
          C (13 * X 0 - 27) * X 1 ^ 4 - C (21 * X 0) * X 0 ^ 2 +
            C 30 * X 0 * X 1 - C (42 * X 0 + 81) := by
        simp only [mapR, sec4DetectG, map_add, map_sub, map_mul, map_pow, map_ofNat,
          MvPolynomial.map_X, hx0, hx1, hx2, splitLastEquiv_X_castAdd, splitLastEquiv_X_natAdd]
        ring
      have hx' : ∀ i : Fin 2,
          (X i : MvPolynomial (Fin 2) (MvPolynomial (Fin 1) ℝ)).totalDegree ≤ 1 := fun _ ↦ by simp
      have hc' : ∀ p : MvPolynomial (Fin 1) ℝ,
          (C p : MvPolynomial (Fin 2) (MvPolynomial (Fin 1) ℝ)).totalDegree ≤ 0 := fun _ ↦ by simp
      rw [hsplit]
      exact (td_sub (td_add (td_sub (td_mul (hc' _) (td_pow (hx' 1)))
        (td_mul (hc' _) (td_pow (hx' 0)))) (td_mul (td_mul (hc' _) (hx' 0)) (hx' 1)))
        (hc' _)).trans (by decide)
    have hm := isEquationalConstraint_mvMultiResLast (s := 1) (r := 2) (Φ := Φ₃) (d := ![5, 4, 5])
      (by decide) (f := ![mapR sec4DetectF, mapR sec4DetectG, mapR sec4DetectH])
      (fun k ↦ by fin_cases k <;> [exact hf; exact hg; exact hh])
      (fun k ↦ by
        fin_cases k
        · exact (totalDegree_splitLastEquiv_le _).trans ((totalDegree_map_le' _ _).trans hF_eq.le)
        · exact hG_split
        · exact (totalDegree_splitLastEquiv_le _).trans ((totalDegree_map_le' _ _).trans hH_eq.le))
    rw [hmap_multi, isEquationalConstraint_iff]; intro x ⟨y, z, hyz⟩
    refine (isEquationalConstraint_iff _ _).1 hm x ⟨![y, z], ?_⟩
    rwa [show Fin.append x ![y, z] = ![x 0, y, z] by ext i; fin_cases i <;> rfl]
  exact ⟨hiter_ec, hmulti_ec⟩

/-- `sec4DetectF`, `sec4DetectG`, `sec4DetectH` each have total degree `5` (Bézout bound `125`),
so for any polynomial `A` and nonzero genuine resultant `B` (`B.natDegree ≤ 125`), a degree-`378`
factor `p` of `A` is certified spurious (`¬ p ∣ B`) while a degree-`89` factor `q` falls below
`125`. (The Maple CAS factorization of `sec4DetectIterRes` into degree-`378` and degree-`89`
irreducible factors is taken as input hypotheses `(p ∣ A, q ∣ A, p.natDegree = 378,
q.natDegree = 89)`.) -/
theorem sec4Detect_example :
    sec4DetectF.totalDegree = 5 ∧ sec4DetectG.totalDegree = 5 ∧ sec4DetectH.totalDegree = 5 ∧
      sec4DetectF.totalDegree * sec4DetectG.totalDegree * sec4DetectH.totalDegree = 125 ∧
      ∀ {K : Type*} [Field K] {A B p q : Polynomial K},
        B ≠ 0 → B.natDegree ≤ 125 → p ∣ A → q ∣ A → p.natDegree = 378 → q.natDegree = 89 →
        (p ∣ A ∧ ¬ p ∣ B) ∧ (q ∣ A ∧ q.natDegree ≤ 125) := by
  obtain ⟨hF, hG, hH⟩ := sec4Detect_totalDegrees
  exact ⟨hF, hG, hH, by rw [hF, hG, hH], fun hB0 hBdeg hpA hqA _ _ ↦
    ⟨⟨hpA, not_dvd_of_bezout_bound hB0 hBdeg (by omega)⟩, ⟨hqA, by omega⟩⟩⟩

/-- Specialization of `sec4Detect_example` directly to the actual Subsection 4.7 iterated
resultant `A = sec4DetectIterRes` and multivariate resultant `B = sec4DetectMultiRes` embedded in
`K[x]` (`[Field K] [CharZero K]`): `A ≠ 0` and `B ≠ 0` are proved unconditionally from
`sec4Detect_nonvanishing`, and together with `hBdeg : B.natDegree ≤ 125` and the Maple CAS
factorization hypotheses `(hpA, hqA, hpdeg, hqdeg)` this certifies `¬ p ∣ B` and
`q.natDegree ≤ 125`. -/
theorem sec4Detect_example_iterRes {K : Type*} [Field K] [CharZero K] {p q : Polynomial K}
    (hBdeg : (MvPolynomial.eval₂Hom (Polynomial.C.comp (Int.castRingHom K))
      (fun _ ↦ Polynomial.X) sec4DetectMultiRes).natDegree ≤ 125)
    (hpA : p ∣ MvPolynomial.eval₂Hom (Polynomial.C.comp (Int.castRingHom K))
      (fun _ ↦ Polynomial.X) sec4DetectIterRes)
    (hqA : q ∣ MvPolynomial.eval₂Hom (Polynomial.C.comp (Int.castRingHom K))
      (fun _ ↦ Polynomial.X) sec4DetectIterRes)
    (hpdeg : p.natDegree = 378) (hqdeg : q.natDegree = 89) :
    let toPoly : MvPolynomial (Fin 1) ℤ →+* Polynomial K :=
      MvPolynomial.eval₂Hom (Polynomial.C.comp (Int.castRingHom K)) (fun _ ↦ Polynomial.X)
    let A : Polynomial K := toPoly sec4DetectIterRes
    let B : Polynomial K := toPoly sec4DetectMultiRes
    A ≠ 0 ∧ B ≠ 0 ∧ (p ∣ A ∧ ¬ p ∣ B) ∧ (q ∣ A ∧ q.natDegree ≤ 125) := by
  intro toPoly A B
  have hinj : Function.Injective toPoly := by
    let e : MvPolynomial (Fin 1) ℤ →+* Polynomial ℤ :=
      MvPolynomial.eval₂Hom Polynomial.C (fun _ ↦ Polynomial.X)
    have hcomp : ∀ r : MvPolynomial (Fin 1) ℤ, toPoly r = (e r).map (Int.castRingHom K) := by
      intro r; induction r using MvPolynomial.induction_on with
      | C z => simp [toPoly, e]
      | add r₁ r₂ ih₁ ih₂ => rw [map_add, map_add, Polynomial.map_add, ih₁, ih₂]
      | mul_X r₁ i ih => rw [map_mul, map_mul, Polynomial.map_mul, ih]; simp [toPoly, e]
    intro r₁ r₂ h
    have h1 : (e r₁).map (Int.castRingHom K) = (e r₂).map (Int.castRingHom K) := by
      simpa [← hcomp] using h
    have h2 : e r₁ = e r₂ := Polynomial.map_injective (Int.castRingHom K) Int.cast_injective h1
    let back : Polynomial ℤ →+* MvPolynomial (Fin 1) ℤ :=
      Polynomial.eval₂RingHom (MvPolynomial.C : ℤ →+* MvPolynomial (Fin 1) ℤ) (X 0)
    have hid : ∀ r : MvPolynomial (Fin 1) ℤ, back (e r) = r := by
      intro r; induction r using MvPolynomial.induction_on with
      | C z => simp [e, back]
      | add r₁ r₂ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂]
      | mul_X r₁ i ih => rw [map_mul, map_mul, ih]; simp [e, back, Fin.eq_zero i]
    calc r₁ = back (e r₁) := (hid r₁).symm
      _ = back (e r₂) := congrArg back h2
      _ = r₂ := hid r₂
  have hA0 : A ≠ 0 := fun h ↦ sec4Detect_nonvanishing.1 (hinj (h.trans (map_zero toPoly).symm))
  have hB0 : B ≠ 0 := fun h ↦ sec4Detect_nonvanishing.2 (hinj (h.trans (map_zero toPoly).symm))
  exact ⟨hA0, hB0, (sec4Detect_example.2.2.2.2 hB0 hBdeg hpA hqA hpdeg hqdeg).1,
    (sec4Detect_example.2.2.2.2 hB0 hBdeg hpA hqA hpdeg hqdeg).2⟩

end Papers.arxiv_2312_16210
