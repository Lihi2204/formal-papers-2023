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

public import Mathlib.RingTheory.MvPolynomial.Basic
public import Papers.arxiv_2312_16210.EquationalConstraints

import PaperLib.RingTheory.MvPolynomial.InertiaForm
import PaperLib.RingTheory.Polynomial.ModularResultant
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.Polynomial.Resultant.Basic

/-!
# Unconditional Nonvanishing of Subsection 4.7 Bézout Resultants

Supporting modular-reduction (`ZMod 7` at `x = 0`) and weighted-Sylvester degree proof establishing
that both `res_y(res_z(f, g), res_z(f, h))` and `res_{y, z}(f, g, h)` for the Subsection 4.7
degree-5 polynomials (`sec4DetectF`, `sec4DetectG`, `sec4DetectH`) are unconditionally nonzero in
`ℤ[x]`, strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2312_16210

open MvPolynomial

private lemma td_add' {σ R : Type*} [CommSemiring R] {a b : MvPolynomial σ R} {m n : ℕ}
    (ha : a.totalDegree ≤ m) (hb : b.totalDegree ≤ n) : (a + b).totalDegree ≤ max m n :=
  (MvPolynomial.totalDegree_add a b).trans (max_le_max ha hb)
private lemma td_mul' {σ R : Type*} [CommSemiring R] {a b : MvPolynomial σ R} {m n : ℕ}
    (ha : a.totalDegree ≤ m) (hb : b.totalDegree ≤ n) : (a * b).totalDegree ≤ m + n :=
  (MvPolynomial.totalDegree_mul a b).trans (Nat.add_le_add ha hb)
private lemma td_pow' {σ R : Type*} [CommSemiring R] {a : MvPolynomial σ R} {m k : ℕ}
    (ha : a.totalDegree ≤ m) : (a ^ k).totalDegree ≤ k * m :=
  (MvPolynomial.totalDegree_pow a k).trans (Nat.mul_le_mul_left k ha)
private lemma td_neg' {σ R : Type*} [CommRing R] {a : MvPolynomial σ R} {m : ℕ}
    (ha : a.totalDegree ≤ m) : (-a).totalDegree ≤ m := by simpa using ha
private lemma td_ofNat' {σ R : Type*} [CommSemiring R] (k : ℕ) [k.AtLeastTwo] :
    (OfNat.ofNat k : MvPolynomial σ R).totalDegree ≤ 0 := by
  rw [← map_ofNat (C : R →+* MvPolynomial σ R) k]; simp

private lemma deg_weighted_sylvester {A : Type*} [CommRing A]
    {f g : Polynomial (Polynomial A)} {m n w Wf Wg : ℕ} (hw : 0 < w)
    (hf : ∀ d ≤ m, w * (f.coeff d).natDegree + 5 * d ≤ Wf)
    (hg : ∀ d ≤ n, w * (g.coeff d).natDegree + 5 * d ≤ Wg) :
    w * (f.resultant g m n).natDegree + 5 * (m * n) ≤ m * Wg + n * Wf := by
  have h5mn : 5 * (m * n) ≤ m * Wg + n * Wf := by
    have hgn := hg n le_rfl
    calc 5 * (m * n) = m * (5 * n) := by ring
      _ ≤ m * Wg := Nat.mul_le_mul_left m (by omega)
      _ ≤ m * Wg + n * Wf := Nat.le_add_right _ _
  rw [Polynomial.resultant, Matrix.det_apply]
  have hterm : ∀ τ : Equiv.Perm (Fin (m + n)),
      ((Equiv.Perm.sign τ : ℤ) • ∏ j, f.sylvester g m n (τ j) j).natDegree ≤
        (m * Wg + n * Wf - 5 * (m * n)) / w := by
    intro τ; rw [Nat.le_div_iff_mul_le hw]
    suffices h : w * ((Equiv.Perm.sign τ : ℤ) • ∏ j, f.sylvester g m n (τ j) j).natDegree +
        5 * (m * n) ≤ m * Wg + n * Wf by rw [Nat.mul_comm]; exact Nat.le_sub_of_add_le h
    by_cases hprod : (∏ j, f.sylvester g m n (τ j) j) = 0
    · rw [hprod, smul_zero, Polynomial.natDegree_zero, mul_zero, zero_add]; exact h5mn
    · have hjne : ∀ j, f.sylvester g m n (τ j) j ≠ 0 :=
        fun j hj ↦ hprod (Finset.prod_eq_zero (Finset.mem_univ j) hj)
      have hdeg_le : ((Equiv.Perm.sign τ : ℤ) • ∏ j, f.sylvester g m n (τ j) j).natDegree ≤
          ∑ j, (f.sylvester g m n (τ j) j).natDegree := by
        rw [zsmul_eq_mul]; refine (Polynomial.natDegree_mul_le).trans ?_
        rw [Polynomial.natDegree_intCast, zero_add]; exact Polynomial.natDegree_prod_le _ _
      have hcol : ∀ j : Fin (m + n), w * (f.sylvester g m n (τ j) j).natDegree + 5 * (τ j : ℕ) ≤
          j.addCases (fun j₁ ↦ Wg + 5 * (j₁ : ℕ)) (fun j₁ ↦ Wf + 5 * (j₁ : ℕ)) := by
        intro j; induction j using Fin.addCases with
        | left j₁ =>
          have hne := hjne (Fin.castAdd n j₁)
          simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left, Set.mem_Icc] at hne
          split_ifs at hne with hmem
          · simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left, Set.mem_Icc,
              hmem, and_self, ↓reduceIte]
            have hbound := hg ((τ (Fin.castAdd n j₁) : ℕ) - j₁) (by omega); omega
          · exact absurd rfl hne
        | right j₁ =>
          have hne := hjne (Fin.natAdd m j₁)
          simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right, Set.mem_Icc] at hne
          split_ifs at hne with hmem
          · simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right, Set.mem_Icc,
              hmem, and_self, ↓reduceIte]
            have hbound := hf ((τ (Fin.natAdd m j₁) : ℕ) - j₁) (by omega); omega
          · exact absurd rfl hne
      have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hcol j
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
      have hτ : ∑ j : Fin (m + n), (τ j : ℕ) = ∑ j : Fin (m + n), (j : ℕ) :=
        Equiv.sum_comp τ (fun j : Fin (m + n) ↦ (j : ℕ))
      have hfin : ∑ j : Fin (m + n), (j : ℕ) =
          (∑ j₁ : Fin m, (j₁ : ℕ)) + m * n + (∑ j₁ : Fin n, (j₁ : ℕ)) := by
        rw [Fin.sum_univ_add]; simp only [Fin.val_castAdd, Fin.val_natAdd, Finset.sum_add_distrib,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring
      have hrhs : ∑ j : Fin (m + n),
          j.addCases (fun j₁ ↦ Wg + 5 * (j₁ : ℕ)) (fun j₁ ↦ Wf + 5 * (j₁ : ℕ)) =
          m * Wg + 5 * (∑ j₁ : Fin m, (j₁ : ℕ)) + n * Wf + 5 * (∑ j₁ : Fin n, (j₁ : ℕ)) := by
        rw [Fin.sum_univ_add]; simp only [Fin.addCases_left, Fin.addCases_right,
          Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul, ← Finset.mul_sum]; ring
      rw [hτ, hfin, hrhs] at hsum
      have hmul := Nat.mul_le_mul_left w hdeg_le; linarith
  have hsum_deg := Polynomial.natDegree_sum_le_of_forall_le
    (Finset.univ : Finset (Equiv.Perm (Fin (m + n))))
    (fun τ ↦ ((Equiv.Perm.sign τ : ℤ) • ∏ j, f.sylvester g m n (τ j) j))
    (n := (m * Wg + n * Wf - 5 * (m * n)) / w) fun τ _ ↦ hterm τ
  exact Nat.add_le_of_le_sub h5mn
    ((Nat.mul_le_mul_left w hsum_deg).trans (Nat.mul_div_le (m * Wg + n * Wf - 5 * (m * n)) w))

section ZMod7Prime
local instance fact_prime_7 : Fact (Nat.Prime 7) := ⟨by decide⟩

private noncomputable def toPoly7 : List (ZMod 7) → Polynomial (ZMod 7)
  | [] => 0
  | x :: xs => Polynomial.C x + Polynomial.X * toPoly7 xs

private def listAdd7 : List (ZMod 7) → List (ZMod 7) → List (ZMod 7)
  | [], ys => ys | xs, [] => xs | x :: xs, y :: ys => (x + y) :: listAdd7 xs ys
private def listScale7 (c : ZMod 7) : List (ZMod 7) → List (ZMod 7)
  | [] => [] | x :: xs => (c * x) :: listScale7 c xs
private def listMul7 : List (ZMod 7) → List (ZMod 7) → List (ZMod 7)
  | [], _ => [] | x :: xs, ys => listAdd7 (listScale7 x ys) (0 :: listMul7 xs ys)

private lemma toPoly7_listAdd7 (xs ys : List (ZMod 7)) :
    toPoly7 (listAdd7 xs ys) = toPoly7 xs + toPoly7 ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [listAdd7, toPoly7]
  | cons x xs ih => cases ys with
    | nil => simp [listAdd7, toPoly7]
    | cons y ys => simp only [listAdd7, toPoly7, ih, map_add]; ring

private lemma toPoly7_listScale7 (c : ZMod 7) (xs : List (ZMod 7)) :
    toPoly7 (listScale7 c xs) = Polynomial.C c * toPoly7 xs := by
  induction xs with
  | nil => simp [listScale7, toPoly7]
  | cons x xs ih => simp only [listScale7, toPoly7, ih, map_mul]; ring

private lemma toPoly7_listMul7 (xs ys : List (ZMod 7)) :
    toPoly7 (listMul7 xs ys) = toPoly7 xs * toPoly7 ys := by
  induction xs with
  | nil => simp [listMul7, toPoly7]
  | cons x xs ih =>
    simp only [listMul7, toPoly7_listAdd7, toPoly7_listScale7, toPoly7, ih, map_zero, zero_add]
    ring

private lemma toPoly7_replicate_zero (n : ℕ) : toPoly7 (List.replicate n 0) = 0 := by
  induction n with | zero => rfl | succ n ih => simp [List.replicate_succ, toPoly7, ih]

private def listP1 : List (ZMod 7) :=
  [6, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 2, 0, 0, 0, 0, 1]
private def listP2 : List (ZMod 7) :=
  [4, 0, 0, 4, 0, 0, 2, 0, 0, 4, 0, 0, 5, 0, 0, 3, 0, 0, 3, 0, 0, 0, 0, 0, 0, 1]
private def listU : List (ZMod 7) :=
  [1, 5, 0, 2, 6, 3, 5, 2, 1, 4, 0, 4, 6, 3, 0, 3, 2, 2, 1, 3, 1, 4, 2, 2]
private def listV : List (ZMod 7) :=
  [4, 3, 0, 3, 3, 6, 4, 0, 5, 3, 5, 3, 1, 2, 4, 6, 3, 5, 5]

private lemma bezout_poly7 :
    toPoly7 listU * toPoly7 listP1 + toPoly7 listV * toPoly7 listP2 = 1 := by
  have hlist : listAdd7 (listMul7 listU listP1) (listMul7 listV listP2) =
      1 :: List.replicate 43 0 := by decide
  have hp := congrArg toPoly7 hlist
  rw [toPoly7_listAdd7, toPoly7_listMul7, toPoly7_listMul7, toPoly7,
    toPoly7_replicate_zero, mul_zero, add_zero, map_one] at hp
  exact hp

private lemma toPoly7_listP1 : toPoly7 listP1 =
    6 + 2 * Polynomial.X ^ 3 + 5 * Polynomial.X ^ 12 + 2 * Polynomial.X ^ 15 +
      Polynomial.X ^ 20 := by
  dsimp only [listP1, toPoly7]
  simp only [map_zero, map_one, map_ofNat, mul_zero, add_zero, zero_add]; ring

private lemma toPoly7_listP2 : toPoly7 listP2 =
    4 + 4 * Polynomial.X ^ 3 + 2 * Polynomial.X ^ 6 + 4 * Polynomial.X ^ 9 +
      5 * Polynomial.X ^ 12 + 3 * Polynomial.X ^ 15 + 3 * Polynomial.X ^ 18 +
      Polynomial.X ^ 25 := by
  dsimp only [listP2, toPoly7]
  simp only [map_zero, map_one, map_ofNat, mul_zero, add_zero, zero_add]; ring

private lemma res_lin_eq {n : ℕ} (hn : 2 ≤ n) (a b : Polynomial (ZMod 7)) (ha0 : a ≠ 0)
    (lc : ZMod 7) (c₁ c₀ : Polynomial (ZMod 7)) :
    let g : Polynomial (Polynomial (ZMod 7)) :=
      Polynomial.C (Polynomial.C lc) * Polynomial.X ^ n + Polynomial.C c₁ * Polynomial.X +
        Polynomial.C c₀
    (Polynomial.C a * Polynomial.X + Polynomial.C b).resultant g 1 n =
      Polynomial.C lc * (-b) ^ n - a ^ (n - 1) * c₁ * b + a ^ n * c₀ := by
  intro g; let R := Polynomial (ZMod 7); let K := FractionRing R; let ι : R →+* K := algebraMap R K
  have hinj : Function.Injective ι := IsFractionRing.injective R K
  have haK : ι a ≠ 0 := fun h ↦ ha0 (hinj (h.trans (map_zero ι).symm))
  have hlin : (Polynomial.C a * Polynomial.X + Polynomial.C b).map ι =
      Polynomial.C (ι a) * (Polynomial.X + Polynomial.C (ι b / ι a)) := by
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X]
    rw [mul_add, ← Polynomial.C_mul, mul_div_cancel₀ _ haK]
  have hg_deg : (g.map ι).natDegree ≤ n := by
    dsimp only [g]; simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_C, Polynomial.map_X]
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ((Polynomial.natDegree_add_le _ _).trans
      (max_le ((Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_pow_le n))
      (((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le).trans (by omega))))
      ((Polynomial.natDegree_C _).le.trans (Nat.zero_le _)))
  apply hinj
  rw [← Polynomial.resultant_map_map (f := Polynomial.C a * Polynomial.X + Polynomial.C b)
    (g := g) (m := 1) (n := n) ι, hlin, Polynomial.resultant_C_mul_left,
    Polynomial.resultant_X_add_C_left _ _ _ hg_deg]
  have hpow : ι a ^ n = ι a ^ (n - 1) * ι a := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
  have hev : (g.map ι).eval (-(ι b / ι a)) =
      ι (Polynomial.C lc) * (-(ι b / ι a)) ^ n + ι c₁ * (-(ι b / ι a)) + ι c₀ := by
    dsimp only [g]; simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_C, Polynomial.map_X, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
  rw [hev, mul_add, mul_add]
  have t1 : ι a ^ n * (ι (Polynomial.C lc) * (-(ι b / ι a)) ^ n) =
      ι (Polynomial.C lc * (-b) ^ n) := by
    calc ι a ^ n * (ι (Polynomial.C lc) * (-(ι b / ι a)) ^ n)
        = ι (Polynomial.C lc) * (ι a ^ n * ((-ι b) ^ n / ι a ^ n)) := by
          rw [← neg_div, div_pow]; ring
      _ = ι (Polynomial.C lc) * (-ι b) ^ n := by rw [mul_div_cancel₀ _ (pow_ne_zero n haK)]
      _ = ι (Polynomial.C lc * (-b) ^ n) := by simp
  have t2 : ι a ^ n * (ι c₁ * (-(ι b / ι a))) = -ι (a ^ (n - 1) * c₁ * b) := by
    rw [hpow]
    calc (ι a ^ (n - 1) * ι a) * (ι c₁ * (-(ι b / ι a)))
        = -(ι a ^ (n - 1) * ι c₁ * (ι a * (ι b / ι a))) := by ring
      _ = -(ι a ^ (n - 1) * ι c₁ * ι b) := by rw [mul_div_cancel₀ _ haK]
      _ = -ι (a ^ (n - 1) * c₁ * b) := by simp [map_mul, map_pow]
  rw [t1, t2]; simp only [map_sub, map_add, map_mul, map_pow]; ring

private noncomputable def φ₇ : MvPolynomial (Fin 1) ℤ →+* ZMod 7 :=
  MvPolynomial.eval₂Hom (Int.castRingHom (ZMod 7)) fun _ ↦ 0
private noncomputable def η₇ : MvPolynomial (Fin 2) ℤ →+* Polynomial (ZMod 7) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp (Int.castRingHom (ZMod 7))) ![0, Polynomial.X]

private lemma η₇_X0 : η₇ (X 0) = 0 := by simp [η₇]
private lemma η₇_X1 : η₇ (X 1) = Polynomial.X := by simp [η₇]

private lemma map_elimLast_φ₇ (r : MvPolynomial (Fin 2) ℤ) : (elimLast r).map φ₇ = η₇ r := by
  induction r using MvPolynomial.induction_on with
  | C z => rw [elimLast_C, Polynomial.map_C]; simp [φ₇, η₇]
  | add a b iha ihb => rw [elimLast_add, Polynomial.map_add, iha, ihb, map_add]
  | mul_X a i ih =>
    fin_cases i
    · change (elimLast (a * X (Fin.castSucc (0 : Fin 1)))).map φ₇ = η₇ (a * X 0)
      rw [elimLast_mul, elimLast_X_castSucc, Polynomial.map_mul, Polynomial.map_C, ih, map_mul,
        η₇_X0]
      simp [φ₇]
    · change (elimLast (a * X (Fin.last 1))).map φ₇ = η₇ (a * X 1)
      rw [elimLast_mul, elimLast_X_last, Polynomial.map_mul, Polynomial.map_X, ih, map_mul, η₇_X1]

private lemma listP1_P2_natDegree :
    (toPoly7 listP1).natDegree = 20 ∧ (toPoly7 listP2).natDegree = 25 ∧
      toPoly7 listP1 ≠ 0 ∧ toPoly7 listP2 ≠ 0 := by
  have h1 : (toPoly7 listP1).natDegree = 20 := by
    rw [toPoly7_listP1]
    refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero (by compute_degree!) ?_
    have hc : (6 + 2 * (Polynomial.X : Polynomial (ZMod 7)) ^ 3 + 5 * Polynomial.X ^ 12 +
        2 * Polynomial.X ^ 15 + Polynomial.X ^ 20).coeff 20 = 1 := by
      simp only [Polynomial.coeff_add, Polynomial.coeff_ofNat_mul, Polynomial.coeff_X_pow]; norm_num
    rw [hc]; decide
  have h2 : (toPoly7 listP2).natDegree = 25 := by
    rw [toPoly7_listP2]
    refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero (by compute_degree!) ?_
    have hc : (4 + 4 * (Polynomial.X : Polynomial (ZMod 7)) ^ 3 + 2 * Polynomial.X ^ 6 +
        4 * Polynomial.X ^ 9 + 5 * Polynomial.X ^ 12 + 3 * Polynomial.X ^ 15 +
        3 * Polynomial.X ^ 18 + Polynomial.X ^ 25).coeff 25 = 1 := by
      simp only [Polynomial.coeff_add, Polynomial.coeff_ofNat_mul, Polynomial.coeff_X_pow]; norm_num
    rw [hc]; decide
  exact ⟨h1, h2, fun h ↦ by rw [h, Polynomial.natDegree_zero] at h1; omega,
    fun h ↦ by rw [h, Polynomial.natDegree_zero] at h2; omega⟩

/-- Unconditional nonvanishing in `ℤ[x]` of both `res_y(res_z(f, g), res_z(f, h))` and
`res_{y, z}(f, g, h)` for the Subsection 4.7 polynomials `(sec4DetectF, sec4DetectG, sec4DetectH)`,
together with `(elimLast (mvResLast f g)).natDegree = 20`. -/
theorem sec4Detect_nonvanishing_of_eq (f g h : MvPolynomial (Fin 3) ℤ)
    (hf : f = -34 * X 0 ^ 2 * X 2 ^ 3 - 20 * X 1 ^ 5 + 7 * X 0 ^ 2 * X 1 ^ 2 -
      43 * X 1 ^ 3 * X 2 + 63 * X 0 + 16 * X 2)
    (hg : g = 13 * X 0 * X 2 ^ 4 - 27 * X 2 ^ 4 - 21 * X 0 * X 1 ^ 2 +
      30 * X 1 * X 2 - 42 * X 0 - 81)
    (hh : h = -65 * X 0 * X 2 ^ 4 + 13 * X 2 ^ 5 + 30 * X 0 ^ 3 * X 2 +
      17 * X 0 * X 1 ^ 3 + 25 * X 1 * X 2 + 78) :
    mvResLast (mvResLast f g) (mvResLast f h) ≠ 0 ∧
      mvMultiResLast (s := 1) (r := 2) ![5, 4, 5] (by decide) ![f, g, h] ≠ 0 ∧
      (elimLast (mvResLast f g)).natDegree = 20 := by
  subst hf; subst hg; subst hh
  let F₀ : MvPolynomial (Fin 3) ℤ := -34 * X 0 ^ 2 * X 2 ^ 3 - 20 * X 1 ^ 5 +
    7 * X 0 ^ 2 * X 1 ^ 2 - 43 * X 1 ^ 3 * X 2 + 63 * X 0 + 16 * X 2
  let G₀ : MvPolynomial (Fin 3) ℤ := 13 * X 0 * X 2 ^ 4 - 27 * X 2 ^ 4 -
    21 * X 0 * X 1 ^ 2 + 30 * X 1 * X 2 - 42 * X 0 - 81
  let H₀ : MvPolynomial (Fin 3) ℤ := -65 * X 0 * X 2 ^ 4 + 13 * X 2 ^ 5 +
    30 * X 0 ^ 3 * X 2 + 17 * X 0 * X 1 ^ 3 + 25 * X 1 * X 2 + 78
  change mvResLast (mvResLast F₀ G₀) (mvResLast F₀ H₀) ≠ 0 ∧
    mvMultiResLast (s := 1) (r := 2) ![5, 4, 5] (by decide) ![F₀, G₀, H₀] ≠ 0 ∧
    (elimLast (mvResLast F₀ G₀)).natDegree = 20
  have hx0 : (0 : Fin 3) = Fin.castSucc (0 : Fin 2) := by decide
  have hx1 : (1 : Fin 3) = Fin.castSucc (1 : Fin 2) := by decide
  have hx2 : (2 : Fin 3) = Fin.last 2 := by decide
  have helF : elimLast F₀ =
      Polynomial.C (-34 * (X 0 : MvPolynomial (Fin 2) ℤ) ^ 2) * Polynomial.X ^ 3 +
        Polynomial.C (-43 * X 1 ^ 3 + 16) * Polynomial.X +
        Polynomial.C (-20 * X 1 ^ 5 + 7 * X 0 ^ 2 * X 1 ^ 2 + 63 * X 0) := by
    dsimp only [F₀]; rw [elimLast_def]
    simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat, hx0, hx1,
      hx2, ← elimLast_def, elimLast_X_castSucc, elimLast_X_last]; ring
  have helG : elimLast G₀ =
      Polynomial.C (13 * (X 0 : MvPolynomial (Fin 2) ℤ) - 27) * Polynomial.X ^ 4 +
        Polynomial.C (30 * X 1) * Polynomial.X +
        Polynomial.C (-21 * X 0 * X 1 ^ 2 - 42 * X 0 - 81) := by
    dsimp only [G₀]; rw [elimLast_def]
    simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat, hx0, hx1,
      hx2, ← elimLast_def, elimLast_X_castSucc, elimLast_X_last]; ring
  have helH : elimLast H₀ =
      Polynomial.C (13 : MvPolynomial (Fin 2) ℤ) * Polynomial.X ^ 5 +
        Polynomial.C (-65 * X 0) * Polynomial.X ^ 4 +
        Polynomial.C (30 * X 0 ^ 3 + 25 * X 1) * Polynomial.X +
        Polynomial.C (17 * X 0 * X 1 ^ 3 + 78) := by
    dsimp only [H₀]; rw [elimLast_def]
    simp only [map_add, map_mul, map_neg, map_pow, map_ofNat, hx0, hx1, hx2,
      ← elimLast_def, elimLast_X_castSucc, elimLast_X_last]; ring
  have hdegF : (elimLast F₀).natDegree = 3 := by
    rw [helF]; refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero (by compute_degree!) ?_
    have hc : (Polynomial.C (-34 * (X 0 : MvPolynomial (Fin 2) ℤ) ^ 2) * Polynomial.X ^ 3 +
        Polynomial.C (-43 * X 1 ^ 3 + 16) * Polynomial.X +
        Polynomial.C (-20 * X 1 ^ 5 + 7 * X 0 ^ 2 * X 1 ^ 2 + 63 * X 0)).coeff 3 =
        -34 * X 0 ^ 2 := by
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C]; norm_num
    rw [hc]; intro h0; have h1 := congrArg (MvPolynomial.eval ![1, 0]) h0; simp at h1
  have hdegG : (elimLast G₀).natDegree = 4 := by
    rw [helG]; refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero (by compute_degree!) ?_
    have hc : (Polynomial.C (13 * (X 0 : MvPolynomial (Fin 2) ℤ) - 27) * Polynomial.X ^ 4 +
        Polynomial.C (30 * X 1) * Polynomial.X +
        Polynomial.C (-21 * X 0 * X 1 ^ 2 - 42 * X 0 - 81)).coeff 4 = 13 * X 0 - 27 := by
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C]; norm_num
    rw [hc]; intro h0; have h1 := congrArg (MvPolynomial.eval ![0, 0]) h0; simp at h1
  have hdegH : (elimLast H₀).natDegree = 5 := by
    rw [helH]; refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero (by compute_degree!) ?_
    have hc : (Polynomial.C (13 : MvPolynomial (Fin 2) ℤ) * Polynomial.X ^ 5 +
        Polynomial.C (-65 * X 0) * Polynomial.X ^ 4 +
        Polynomial.C (30 * X 0 ^ 3 + 25 * X 1) * Polynomial.X +
        Polynomial.C (17 * X 0 * X 1 ^ 3 + 78)).coeff 5 = 13 := by
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C]; norm_num
    rw [hc]; intro h0; have h1 := congrArg (MvPolynomial.eval ![0, 0]) h0; simp at h1
  have h7 : (7 : Polynomial (ZMod 7)) = 0 := by
    rw [← map_ofNat Polynomial.C 7, show (7 : ZMod 7) = 0 from by decide, map_zero]
  have h7p : (7 : Polynomial (Polynomial (ZMod 7))) = 0 := by
    rw [← map_ofNat Polynomial.C 7, h7, map_zero]
  have hf₇ : (elimLast F₀).map η₇ =
      Polynomial.C (-(Polynomial.X ^ 3 - 2)) * Polynomial.X + Polynomial.C (Polynomial.X ^ 5) := by
    rw [helF]; simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_C, Polynomial.map_X, Polynomial.map_neg, Polynomial.map_ofNat, map_add,
      map_sub, map_mul, map_neg, map_pow, map_ofNat, η₇_X0, η₇_X1, Polynomial.C_0]
    linear_combination ((-6 * Polynomial.C Polynomial.X ^ 3 + 2) * Polynomial.X -
      3 * Polynomial.C Polynomial.X ^ 5) * h7p
  have hg₇ : (elimLast G₀).map η₇ =
      Polynomial.C (Polynomial.C 1) * Polynomial.X ^ 4 +
        Polynomial.C (2 * Polynomial.X) * Polynomial.X + Polynomial.C 3 := by
    rw [helG]; simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_C, Polynomial.map_X, Polynomial.map_neg, Polynomial.map_sub,
      Polynomial.map_ofNat, map_sub, map_mul, map_neg, map_pow, map_ofNat, η₇_X0, η₇_X1,
      Polynomial.C_0, Polynomial.C_1]
    linear_combination (-4 * Polynomial.X ^ 4 + 4 * Polynomial.C Polynomial.X * Polynomial.X - 12) *
      h7p
  have hh₇ : (elimLast H₀).map η₇ =
      Polynomial.C (Polynomial.C (-1)) * Polynomial.X ^ 5 +
        Polynomial.C (4 * Polynomial.X) * Polynomial.X + Polynomial.C 1 := by
    rw [helH]; simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_C, Polynomial.map_X, Polynomial.map_neg, Polynomial.map_ofNat, map_add,
      map_mul, map_neg, map_pow, map_ofNat, η₇_X0, η₇_X1, Polynomial.C_0, Polynomial.C_1]
    linear_combination (2 * Polynomial.X ^ 5 + 3 * Polynomial.C Polynomial.X * Polynomial.X + 11) *
      h7p
  have ha0 : -(Polynomial.X ^ 3 - 2 : Polynomial (ZMod 7)) ≠ 0 := by
    intro h0
    have h3 : (-(Polynomial.X ^ 3 - 2 : Polynomial (ZMod 7))).coeff 3 = 0 := by rw [h0]; rfl
    simp at h3
  have hr1 : ((elimLast F₀).map η₇).resultant ((elimLast G₀).map η₇) 1 4 = toPoly7 listP1 := by
    rw [hf₇, hg₇, res_lin_eq (n := 4) (by decide) _ _ ha0 1 (2 * Polynomial.X) 3,
      toPoly7_listP1, Polynomial.C_1]
    linear_combination (6 - 14 * Polynomial.X ^ 3 + 8 * Polynomial.X ^ 6 - 2 * Polynomial.X ^ 12) *
      h7
  have hr2 : ((elimLast F₀).map η₇).resultant ((elimLast H₀).map η₇) 1 5 = toPoly7 listP2 := by
    rw [hf₇, hh₇, res_lin_eq (n := 5) (by decide) _ _ ha0 (-1) (4 * Polynomial.X) 1,
      toPoly7_listP2, Polynomial.C_neg, Polynomial.C_1]
    linear_combination (4 - 12 * Polynomial.X ^ 3 + 2 * Polynomial.X ^ 6 + 12 * Polynomial.X ^ 9 -
      13 * Polynomial.X ^ 12 + 4 * Polynomial.X ^ 15 - Polynomial.X ^ 18) * h7
  obtain ⟨hd1, hd2, hne1, _⟩ := listP1_P2_natDegree
  have hf₇_deg : ((elimLast F₀).map η₇).natDegree = 1 := by
    rw [hf₇]; refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero (by compute_degree!) ?_
    have hc : (Polynomial.C (-(Polynomial.X ^ 3 - 2 : Polynomial (ZMod 7))) * Polynomial.X +
        Polynomial.C (Polynomial.X ^ 5)).coeff 1 = -(Polynomial.X ^ 3 - 2) := by
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X,
        Polynomial.coeff_C]
      norm_num
    rw [hc]; exact ha0
  have hη_p1 : η₇ (mvResLast F₀ G₀) = toPoly7 listP1 := by
    rw [mvResLast_def, hdegF, hdegG,
      ← Polynomial.resultant_map_map (elimLast F₀) (elimLast G₀) 3 4 η₇,
      show (3 : ℕ) = 1 + 2 by decide, ← hf₇_deg,
      Polynomial.resultant_add_left_deg _ _ _ _ _ le_rfl, hf₇_deg]
    have hc4 : ((elimLast G₀).map η₇).coeff 4 = 1 := by
      rw [hg₇]; simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C]; norm_num
    rw [hc4, show ((-1 : Polynomial (ZMod 7)) ^ (4 * 2) * 1 ^ 2) = 1 from by norm_num, one_mul]
    exact hr1
  have hη_p2 : η₇ (mvResLast F₀ H₀) = toPoly7 listP2 := by
    rw [mvResLast_def, hdegF, hdegH,
      ← Polynomial.resultant_map_map (elimLast F₀) (elimLast H₀) 3 5 η₇,
      show (3 : ℕ) = 1 + 2 by decide, ← hf₇_deg,
      Polynomial.resultant_add_left_deg _ _ _ _ _ le_rfl, hf₇_deg]
    have hc5 : ((elimLast H₀).map η₇).coeff 5 = -1 := by
      rw [hh₇]; simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C]; norm_num
    rw [hc5, show ((-1 : Polynomial (ZMod 7)) ^ (5 * 2) * (-1) ^ 2) = 1 from by norm_num, one_mul]
    exact hr2
  have hge1 : 20 ≤ (elimLast (mvResLast F₀ G₀)).natDegree := by
    rw [← hd1, ← hη_p1, ← map_elimLast_φ₇]; exact Polynomial.natDegree_map_le
  have hge2 : 25 ≤ (elimLast (mvResLast F₀ H₀)).natDegree := by
    rw [← hd2, ← hη_p2, ← map_elimLast_φ₇]; exact Polynomial.natDegree_map_le
  let e : MvPolynomial (Fin 2) ℤ →+* Polynomial (MvPolynomial (Fin 1) ℤ) :=
    MvPolynomial.finSuccEquiv' ℤ (Fin.last 1)
  have he : ∀ p : MvPolynomial (Fin 2) ℤ, elimLast p = e p := fun p ↦ elimLast_def p
  have hstep : ∀ {p : Polynomial (MvPolynomial (Fin 1) ℤ)} {k d B : ℕ},
      p.natDegree ≤ k → 3 * k + 5 * d ≤ B → 3 * p.natDegree + 5 * d ≤ B := by
    intro _ _ _ _ hp hk; omega
  have hel_nat : ∀ (k : ℕ) [k.AtLeastTwo],
      e (OfNat.ofNat k : MvPolynomial (Fin 2) ℤ) = OfNat.ofNat k :=
    fun k _ ↦ by rw [← map_ofNat e k]
  have he0 : e (X 0) = Polynomial.C (X 0) := by rw [← he]; exact elimLast_X_castSucc 0
  have he1 : e (X 1) = Polynomial.X := by rw [← he]; exact elimLast_X_last
  have hwF : ∀ d ≤ 3, 3 * (e ((elimLast F₀).coeff d)).natDegree + 5 * d ≤ 15 := by
    intro d hd; rw [helF]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C, mul_ite, mul_one, mul_zero]
    rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3) with rfl | rfl | rfl | rfl
    · refine hstep (k := 5) ?_ (by decide)
      norm_num; simp only [hel_nat 20, hel_nat 7, hel_nat 63, he0, he1]; compute_degree!
    · refine hstep (k := 3) ?_ (by decide)
      norm_num; simp only [hel_nat 43, hel_nat 16, he1]; compute_degree!
    · norm_num
    · refine hstep (k := 0) ?_ (by decide)
      norm_num; simp only [hel_nat 34, he0]; compute_degree!
  have hwG : ∀ d ≤ 4, 3 * (e ((elimLast G₀).coeff d)).natDegree + 5 * d ≤ 20 := by
    intro d hd; rw [helG]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C, mul_ite, mul_one, mul_zero]
    rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4) with rfl | rfl | rfl | rfl | rfl
    · refine hstep (k := 2) ?_ (by decide)
      norm_num; simp only [hel_nat 21, hel_nat 42, hel_nat 81, he0, he1]; compute_degree!
    · refine hstep (k := 1) ?_ (by decide)
      norm_num; simp only [hel_nat 30, he1]; compute_degree!
    · norm_num
    · norm_num
    · refine hstep (k := 0) ?_ (by decide)
      norm_num; simp only [hel_nat 13, hel_nat 27, he0]; compute_degree!
      intro h0; have h1 := congrArg (MvPolynomial.eval ![0]) h0; simp at h1
  have hwH : ∀ d ≤ 5, 3 * (e ((elimLast H₀).coeff d)).natDegree + 5 * d ≤ 25 := by
    intro d hd; rw [helH]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C, mul_ite, mul_one, mul_zero]
    rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5) with
      rfl | rfl | rfl | rfl | rfl | rfl
    · refine hstep (k := 3) ?_ (by decide)
      norm_num; simp only [hel_nat 17, hel_nat 78, he0, he1]; compute_degree!
    · refine hstep (k := 1) ?_ (by decide)
      norm_num; simp only [hel_nat 30, hel_nat 25, he0, he1]; compute_degree!
    · norm_num
    · norm_num
    · refine hstep (k := 0) ?_ (by decide)
      norm_num; simp only [hel_nat 65, he0]; compute_degree!
    · norm_num; rw [hel_nat 13]; simp only [Polynomial.natDegree_ofNat]
  have hle1 : (elimLast (mvResLast F₀ G₀)).natDegree ≤ 20 := by
    rw [he, mvResLast_def, hdegF, hdegG,
      ← Polynomial.resultant_map_map (elimLast F₀) (elimLast G₀) 3 4 e]
    have hws := deg_weighted_sylvester (f := (elimLast F₀).map e) (g := (elimLast G₀).map e)
      (m := 3) (n := 4) (w := 3) (Wf := 15) (Wg := 20) (by decide)
      (fun d hd ↦ by simpa using hwF d hd) (fun d hd ↦ by simpa using hwG d hd)
    omega
  have hle2 : (elimLast (mvResLast F₀ H₀)).natDegree ≤ 25 := by
    rw [he, mvResLast_def, hdegF, hdegH,
      ← Polynomial.resultant_map_map (elimLast F₀) (elimLast H₀) 3 5 e]
    have hws := deg_weighted_sylvester (f := (elimLast F₀).map e) (g := (elimLast H₀).map e)
      (m := 3) (n := 5) (w := 3) (Wf := 15) (Wg := 25) (by decide)
      (fun d hd ↦ by simpa using hwF d hd) (fun d hd ↦ by simpa using hwH d hd)
    omega
  have hdeg_p1 : (elimLast (mvResLast F₀ G₀)).natDegree = 20 := le_antisymm hle1 hge1
  have hdeg_p2 : (elimLast (mvResLast F₀ H₀)).natDegree = 25 := le_antisymm hle2 hge2
  have hiter_ne : mvResLast (mvResLast F₀ G₀) (mvResLast F₀ H₀) ≠ 0 := by
    intro h0; have hφ : φ₇ (mvResLast (mvResLast F₀ G₀) (mvResLast F₀ H₀)) = 0 := by
      rw [h0, map_zero]
    have hmap1 : ((elimLast (mvResLast F₀ G₀)).map φ₇).natDegree =
        (elimLast (mvResLast F₀ G₀)).natDegree := by rw [map_elimLast_φ₇, hη_p1, hd1, hdeg_p1]
    have hmap2 : ((elimLast (mvResLast F₀ H₀)).map φ₇).natDegree =
        (elimLast (mvResLast F₀ H₀)).natDegree := by rw [map_elimLast_φ₇, hη_p2, hd2, hdeg_p2]
    rw [mvResLast_def, ← Polynomial.resultant_map_of_natDegree_eq φ₇ hmap1 hmap2,
      map_elimLast_φ₇, map_elimLast_φ₇, hη_p1, hη_p2] at hφ
    obtain ⟨α, hα1, hα2⟩ :=
      (Polynomial.resultant_eq_zero_iff_exists_aeval_eq_zero (Or.inl hne1)).1 hφ
    have hb := congrArg (Polynomial.aeval α) bezout_poly7
    rw [map_add, map_mul, map_mul, hα1, hα2, mul_zero, mul_zero, add_zero, map_one] at hb
    exact zero_ne_one hb
  have hmulti_ne : mvMultiResLast (s := 1) (r := 2) ![5, 4, 5] (by decide) ![F₀, G₀, H₀] ≠ 0 := by
    intro h0; let ψ : MvPolynomial (Fin 1) ℤ →+* ZMod 7 := φ₇
    have hφ : affineMultivariateResultant ![5, 4, 5] (by decide)
        (fun k ↦ MvPolynomial.map ψ (splitLastEquiv ℤ 1 2 (![F₀, G₀, H₀] k))) = 0 := by
      have h0' := congrArg ψ h0
      rwa [mvMultiResLast_def, MvPolynomial.map_affineMultivariateResultant, map_zero] at h0'
    let f₀ : MvPolynomial (Fin 2) (ZMod 7) := -X 0 ^ 3 * X 1 + 2 * X 1 + X 0 ^ 5
    let g₀ : MvPolynomial (Fin 2) (ZMod 7) := X 1 ^ 4 + 2 * X 0 * X 1 + 3
    let h₀ : MvPolynomial (Fin 2) (ZMod 7) := -X 1 ^ 5 + 4 * X 0 * X 1 + 1
    have hsx0 : splitLastEquiv ℤ 1 2 (X 0) = C (X 0) :=
      splitLastEquiv_X_castAdd (R := ℤ) (s := 1) (r := 2) 0
    have hsx1 : splitLastEquiv ℤ 1 2 (X 1) = X 0 :=
      splitLastEquiv_X_natAdd (R := ℤ) (s := 1) (r := 2) 0
    have hsx2 : splitLastEquiv ℤ 1 2 (X 2) = X 1 :=
      splitLastEquiv_X_natAdd (R := ℤ) (s := 1) (r := 2) 1
    have hψx0 : ψ (X 0) = 0 := by simp [ψ, φ₇]
    have h7m : (7 : MvPolynomial (Fin 2) (ZMod 7)) = 0 := by
      rw [← map_ofNat (C : ZMod 7 →+* _) 7, show (7 : ZMod 7) = 0 from by decide, map_zero]
    have hf_eq : MvPolynomial.map ψ (splitLastEquiv ℤ 1 2 F₀) = f₀ := by
      dsimp only [F₀, f₀]; simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat,
        hsx0, hsx1, hsx2, MvPolynomial.map_C, MvPolynomial.map_X, hψx0, map_zero,
        zero_pow (by decide : 2 ≠ 0), zero_mul, mul_zero]
      linear_combination (-6 * X 0 ^ 3 * X 1 + 2 * X 1 - 3 * X 0 ^ 5) * h7m
    have hg_eq : MvPolynomial.map ψ (splitLastEquiv ℤ 1 2 G₀) = g₀ := by
      dsimp only [G₀, g₀]; simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, hsx0, hsx1,
        hsx2, MvPolynomial.map_C, MvPolynomial.map_X, hψx0, map_zero, zero_mul, mul_zero]
      linear_combination (-4 * X 1 ^ 4 + 4 * X 0 * X 1 - 12) * h7m
    have hh_eq : MvPolynomial.map ψ (splitLastEquiv ℤ 1 2 H₀) = h₀ := by
      dsimp only [H₀, h₀]; simp only [map_add, map_mul, map_neg, map_pow, map_ofNat, hsx0,
        hsx1, hsx2, MvPolynomial.map_C, MvPolynomial.map_X, hψx0, map_zero,
        zero_pow (by decide : 3 ≠ 0), zero_mul, mul_zero]
      linear_combination (2 * X 1 ^ 5 + 3 * X 0 * X 1 + 11) * h7m
    have hfn : (fun k : Fin 3 ↦ MvPolynomial.map ψ (splitLastEquiv ℤ 1 2 (![F₀, G₀, H₀] k))) =
        ![f₀, g₀, h₀] := by funext k; fin_cases k <;> [exact hf_eq; exact hg_eq; exact hh_eq]
    rw [hfn] at hφ
    have hx : ∀ i : Fin 2, (X i : MvPolynomial (Fin 2) (ZMod 7)).totalDegree ≤ 1 := fun _ ↦ by simp
    have htd : ∀ k : Fin 3, (![f₀, g₀, h₀] k).totalDegree ≤ ![5, 4, 5] k := by
      intro k; fin_cases k
      · exact (td_add' (td_add' (td_mul' (td_neg' (td_pow' (hx 0))) (hx 1))
          (td_mul' (td_ofNat' 2) (hx 1))) (td_pow' (hx 0))).trans (by decide)
      · exact (td_add' (td_add' (td_pow' (hx 1)) (td_mul' (td_mul' (td_ofNat' 2) (hx 0)) (hx 1)))
          (td_ofNat' 3)).trans (by decide)
      · exact (td_add' (td_add' (td_neg' (td_pow' (hx 1)))
          (td_mul' (td_mul' (td_ofNat' 4) (hx 0)) (hx 1)))
          (by simp : (1 : MvPolynomial (Fin 2) (ZMod 7)).totalDegree ≤ 0)).trans (by decide)
    rcases (affineMultivariateResultant_eq_zero_iff (K := ZMod 7) (L := AlgebraicClosure (ZMod 7))
      (m := 2) (d := ![5, 4, 5]) (by decide) htd).1 hφ with ⟨x, hxne, hx0'⟩ | ⟨x, hx0'⟩
    · have ht1 : (-X 0 ^ 3 * X 1 : MvPolynomial (Fin 2) (ZMod 7)).totalDegree < 5 :=
        (td_mul' (td_neg' (td_pow' (hx 0))) (hx 1)).trans_lt (by decide)
      have ht2 : (2 * X 1 : MvPolynomial (Fin 2) (ZMod 7)).totalDegree < 5 :=
        (td_mul' (td_ofNat' 2) (hx 1)).trans_lt (by decide)
      have ht3 : (2 * X 0 * X 1 : MvPolynomial (Fin 2) (ZMod 7)).totalDegree < 4 :=
        (td_mul' (td_mul' (td_ofNat' 2) (hx 0)) (hx 1)).trans_lt (by decide)
      have ht4 : (3 : MvPolynomial (Fin 2) (ZMod 7)).totalDegree < 4 :=
        (td_ofNat' 3).trans_lt (by decide)
      have hlf0 : leadingForm 5 f₀ = X 0 ^ 5 := by
        rw [leadingForm_def]; dsimp only [f₀]
        simp only [map_add, homogeneousComponent_eq_zero 5 _ ht1,
          homogeneousComponent_eq_zero 5 _ ht2, add_zero, zero_add]
        exact homogeneousComponent_eq_self (isHomogeneous_X_pow 0 5)
      have hlg0 : leadingForm 4 g₀ = X 1 ^ 4 := by
        rw [leadingForm_def]; dsimp only [g₀]
        simp only [map_add, homogeneousComponent_eq_zero 4 _ ht3,
          homogeneousComponent_eq_zero 4 _ ht4, add_zero]
        exact homogeneousComponent_eq_self (isHomogeneous_X_pow 1 4)
      have hxa := hx0' 0; have hxb := hx0' 1
      dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at hxa hxb
      rw [hlf0, map_pow, aeval_X] at hxa; rw [hlg0, map_pow, aeval_X] at hxb
      apply hxne; ext i; fin_cases i
      · exact (pow_eq_zero_iff (by decide : 5 ≠ 0)).1 hxa
      · exact (pow_eq_zero_iff (by decide : 4 ≠ 0)).1 hxb
    · let α : AlgebraicClosure (ZMod 7) := x 0; let β : AlgebraicClosure (ZMod 7) := x 1
      have h0 := hx0' 0; have h1 := hx0' 1; have h2 := hx0' 2
      dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h0 h1 h2
      let evα : Polynomial (ZMod 7) →+* AlgebraicClosure (ZMod 7) := (Polynomial.aeval α).toRingHom
      have hrf : (Polynomial.map evα ((elimLast F₀).map η₇)).eval β = 0 := by
        rw [hf₇, Polynomial.eval_map, Polynomial.eval₂_add, Polynomial.eval₂_mul,
          Polynomial.eval₂_C, Polynomial.eval₂_C, Polynomial.eval₂_X]
        have h0' : -(α ^ 3 * β) + 2 * β + α ^ 5 = 0 := by
          simpa [f₀, map_add, map_mul, map_neg, map_pow, aeval_X, α, β] using h0
        simp only [evα, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_neg, map_sub, map_pow,
          Polynomial.aeval_X, map_ofNat]; linear_combination h0'
      have hrg : (Polynomial.map evα ((elimLast G₀).map η₇)).eval β = 0 := by
        rw [hg₇, Polynomial.eval_map, Polynomial.eval₂_add, Polynomial.eval₂_add,
          Polynomial.eval₂_mul, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_C,
          Polynomial.eval₂_C, Polynomial.eval₂_pow, Polynomial.eval₂_X]
        have h1' : β ^ 4 + 2 * α * β + 3 = 0 := by
          simpa [g₀, map_add, map_mul, map_pow, aeval_X, α, β] using h1
        simp only [evα, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, map_ofNat, map_one,
          Polynomial.aeval_X]; linear_combination h1'
      have hrh : (Polynomial.map evα ((elimLast H₀).map η₇)).eval β = 0 := by
        rw [hh₇, Polynomial.eval_map, Polynomial.eval₂_add, Polynomial.eval₂_add,
          Polynomial.eval₂_mul, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_C,
          Polynomial.eval₂_C, Polynomial.eval₂_pow, Polynomial.eval₂_X]
        have h2' : -(β ^ 5) + 4 * α * β + 1 = 0 := by
          simpa [h₀, map_add, map_mul, map_neg, map_pow, aeval_X, α, β] using h2
        simp only [evα, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_neg, map_one, map_mul,
          map_ofNat, Polynomial.aeval_X]; linear_combination h2'
      have hdeg_g : ((elimLast G₀).map η₇).natDegree = 4 := by
        rw [hg₇]; refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero (by compute_degree!) ?_
        have hc : (Polynomial.C (Polynomial.C (1 : ZMod 7)) * Polynomial.X ^ 4 +
            Polynomial.C (2 * Polynomial.X) * Polynomial.X + Polynomial.C 3).coeff 4 = 1 := by
          simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
            Polynomial.coeff_X, Polynomial.coeff_C]; norm_num
        rw [hc]; exact one_ne_zero
      have hdeg_h : ((elimLast H₀).map η₇).natDegree = 5 := by
        rw [hh₇]; refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero (by compute_degree!) ?_
        have hc : (Polynomial.C (Polynomial.C (-1 : ZMod 7)) * Polynomial.X ^ 5 +
            Polynomial.C (4 * Polynomial.X) * Polynomial.X + Polynomial.C 1).coeff 5 = -1 := by
          simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
            Polynomial.coeff_X, Polynomial.coeff_C]; norm_num
        rw [hc]; exact neg_ne_zero.mpr one_ne_zero
      have hr_1 : Polynomial.aeval α (toPoly7 listP1) = 0 := by
        change evα (toPoly7 listP1) = 0; rw [← hr1, ← hf₇_deg, ← hdeg_g]
        exact Polynomial.map_resultant_eq_zero_of_common_root
          (F := AlgebraicClosure (ZMod 7)) (K := AlgebraicClosure (ZMod 7)) evα
          (Or.inl (hf₇_deg ▸ Nat.zero_lt_one)) (α := β)
          (by simpa [Polynomial.aeval_def] using hrf) (by simpa [Polynomial.aeval_def] using hrg)
      have hr_2 : Polynomial.aeval α (toPoly7 listP2) = 0 := by
        change evα (toPoly7 listP2) = 0; rw [← hr2, ← hf₇_deg, ← hdeg_h]
        exact Polynomial.map_resultant_eq_zero_of_common_root
          (F := AlgebraicClosure (ZMod 7)) (K := AlgebraicClosure (ZMod 7)) evα
          (Or.inl (hf₇_deg ▸ Nat.zero_lt_one)) (α := β)
          (by simpa [Polynomial.aeval_def] using hrf) (by simpa [Polynomial.aeval_def] using hrh)
      have hb := congrArg (Polynomial.aeval α) bezout_poly7
      rw [map_add, map_mul, map_mul, hr_1, hr_2, mul_zero, mul_zero, add_zero, map_one] at hb
      exact zero_ne_one hb
  exact ⟨hiter_ne, hmulti_ne, hdeg_p1⟩

end ZMod7Prime

end Papers.arxiv_2312_16210
