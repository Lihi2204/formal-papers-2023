module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Louis Gaillard, Gorav Jindal, "On the Order
   of Power Series and the Sum of Square Roots Problem", arXiv:2304.13605,
   https://arxiv.org/abs/2304.13605. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_13605.Defs

import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

/-!
# Order of the Wronskian Determinant of Formal Power Series

Formalizes Section 1.2 (Proposition 1, Theorem 3, Theorem 4) and Section 2 (`sec:wronskian`:
Lemmas 4–6, Theorem 7, and the tightness example for monomials $1, x, \dots, x^{n-1}$) of
Louis Gaillard and Gorav Jindal, *On the Order of Power Series and the Sum of Square Roots
Problem* (`arXiv:2304.13605`), all proved unconditionally under standard Lean axioms.

## Main results

- `wronskian_monomials` (`lemma:wronmonom`, `arxiv.tex:269-271`): Wronskian of monomials.
- `exists_invertible_distinct_orders` (`lemma:distinctorder`, `arxiv.tex:273-276`):
  existence of an invertible scalar basis change yielding distinct orders.
- `wronskian_order_of_distinct_orders` (`lemma:ord_wr_dist_order`, `arxiv.tex:278-286`):
  exact Wronskian order for families with mutually distinct orders.
- `wronskian_order_basis_independent` and `wronskianOrder` (`prop:ord_Wr_subspace`,
  `arxiv.tex:186-192`): basis independence of $\mathrm{ord}(W(f_1, \dots, f_n))$.
- `wronskianOrder_eq_sum_distinct_orders_sub_choose` (`thm:lowbdtight_wronS`,
  `arxiv.tex:289-293`): tight formula $W_{\mathrm{ord}}(\mathcal{F}) = \sum d_i - \binom{n}{2}$.
- `wronskianOrder_le_mul_maxOrder_sub_choose` (`thm:lowbd_wronS`, `arxiv.tex:199-201, 295-296`):
  $W_{\mathrm{ord}}(\mathcal{F}) \le n \cdot \mathcal{O}(\mathcal{F}) - \binom{n}{2}$.
- `maxOrder_le_wronskianOrder_add_sub_one` (`thm:upbd_wronS`, `arxiv.tex:194-196`):
  $\mathcal{O}(\mathcal{F}) \le W_{\mathrm{ord}}(\mathcal{F}) + n - 1$
  (Voorhoeve–Van der Poorten).
- `monomial_subspace_tightness` (`arxiv.tex:299`): tightness witness for
  $\mathcal{G} = \mathrm{span}(1, x, \dots, x^{n-1})$.
-/

public section

namespace Papers.arxiv_2304_13605

open PowerSeries
open scoped BigOperators Matrix

/-! ### Helper lemmas for derivatives, falling factorials, and Vandermonde matrices -/

private lemma ascFactorial_eq_descFactorial (k r : ℕ) :
    (k + 1).ascFactorial r = (k + r).descFactorial r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.ascFactorial_succ, ih, show k + (r + 1) = (k + r) + 1 by omega,
      Nat.succ_descFactorial_succ]
    ring

private lemma coeff_X_pow_mul_apply {R : Type*} [CommSemiring R] (f : R⟦X⟧) (r m : ℕ) :
    PowerSeries.coeff m (X ^ r * f) = if r ≤ m then PowerSeries.coeff (m - r) f else 0 := by
  rw [PowerSeries.coeff_mul]
  by_cases hr : r ≤ m
  · simp only [hr, ↓reduceIte]
    rw [Finset.sum_eq_single (r, m - r)]
    · simp [PowerSeries.coeff_X_pow]
    · intro p hp hne
      have h1 : p.1 ≠ r := by
        intro heq
        apply hne
        ext
        · exact heq
        · have hsum := Finset.mem_antidiagonal.mp hp
          omega
      simp [PowerSeries.coeff_X_pow, h1]
    · intro hnot
      exfalso
      exact hnot (Finset.mem_antidiagonal.mpr (Nat.add_sub_of_le hr))
  · simp only [hr, ↓reduceIte]
    refine Finset.sum_eq_zero fun p hp => ?_
    have hsum := Finset.mem_antidiagonal.mp hp
    have h1 : p.1 ≠ r := by omega
    simp [PowerSeries.coeff_X_pow, h1]

private lemma coeff_X_pow_mul_iterate_derivative {R : Type*} [CommSemiring R]
    (f : R⟦X⟧) (r m : ℕ) :
    PowerSeries.coeff m
        (X ^ r * (PowerSeries.derivative (R := R) : R⟦X⟧ → R⟦X⟧)^[r] f) =
      (m.descFactorial r : R) * PowerSeries.coeff m f := by
  rw [coeff_X_pow_mul_apply]
  split_ifs with hr
  · rw [PowerSeries.coeff_iterate_derivative, ascFactorial_eq_descFactorial,
      Nat.sub_add_cancel hr]
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_of_not_ge hr), Nat.cast_zero, zero_mul]

private lemma det_descFactorial_eq_vandermonde_int {n : ℕ} (d : Fin n → ℕ) :
    Matrix.det (Matrix.of fun i j : Fin n ↦ ((d j).descFactorial i.val : ℤ)) =
      vandermondeDet (fun j ↦ (d j : ℤ)) := by
  let p : Fin n → Polynomial ℤ := fun j ↦ descPochhammer ℤ j.val
  have he : (Matrix.of fun i j : Fin n ↦ ((d j).descFactorial i.val : ℤ)) =
      (Matrix.of fun i j : Fin n ↦ (p j).eval (d i : ℤ)).transpose :=
    Matrix.ext fun i j ↦ by simp [p, descPochhammer_eval_eq_descFactorial]
  rw [he, Matrix.det_transpose]
  exact vandermondeDet_eq_det_eval_monic (fun j : Fin n ↦ (d j : ℤ)) p
    (fun j ↦ by simp [p]) (fun j ↦ monic_descPochhammer ℤ j.val)

private lemma det_descFactorial_eq_vandermonde {K : Type*} [CommRing K] {n : ℕ}
    (d : Fin n → ℕ) :
    Matrix.det (Matrix.of fun i j : Fin n ↦ ((d j).descFactorial i.val : K)) =
      vandermondeDet (fun j ↦ (d j : K)) := by
  have hmap1 : (Matrix.of fun i j : Fin n ↦ ((d j).descFactorial i.val : K)) =
      (Int.castRingHom K).mapMatrix
        (Matrix.of fun i j : Fin n ↦ ((d j).descFactorial i.val : ℤ)) := by
    ext i j; simp
  rw [hmap1, ← RingHom.map_det, det_descFactorial_eq_vandermonde_int, map_vandermondeDet]
  simp

private lemma sum_fin_val_eq_choose_two (n : ℕ) :
    ∑ i : Fin n, i.val = n.choose 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

private lemma choose_two_le_finset_sum {s : Finset ℕ} :
    s.card.choose 2 ≤ ∑ x ∈ s, x := by
  induction hcard : s.card generalizing s with
  | zero => simp
  | succ n ih =>
    have hne : s.Nonempty := Finset.card_pos.mp (by omega)
    let m := s.max' hne
    have hm : m ∈ s := Finset.max'_mem s hne
    let s' := s.erase m
    have hcard' : s'.card = n := by
      rw [Finset.card_erase_of_mem hm, hcard]
      omega
    have hih := ih hcard'
    have hsub : s' ⊆ Finset.range m := by
      intro x hx
      rw [Finset.mem_range]
      have hx' := Finset.mem_erase.mp hx
      exact lt_of_le_of_ne (Finset.le_max' s x hx'.2) hx'.1
    have hmlt : n ≤ m := by
      have := Finset.card_le_card hsub
      rw [Finset.card_range, hcard'] at this
      exact this
    have hsum : ∑ x ∈ s, x = m + ∑ x ∈ s', x := (Finset.add_sum_erase s id hm).symm
    rw [hsum, Nat.choose_succ_succ, Nat.choose_one_right]
    change n + n.choose 2 ≤ m + ∑ x ∈ s', x
    omega

private lemma choose_two_le_sum_of_injective {n : ℕ} {d : Fin n → ℕ}
    (hd : Function.Injective d) : n.choose 2 ≤ ∑ j : Fin n, d j := by
  have hcard : (Finset.univ.image d).card = n := by
    rw [Finset.card_image_of_injective _ hd, Finset.card_fin]
  have hsum : ∑ x ∈ Finset.univ.image d, x = ∑ j : Fin n, d j :=
    Finset.sum_image (fun _ _ _ _ h ↦ hd h)
  calc n.choose 2 = (Finset.univ.image d).card.choose 2 := by rw [hcard]
    _ ≤ ∑ x ∈ Finset.univ.image d, x := choose_two_le_finset_sum
    _ = ∑ j : Fin n, d j := hsum

private lemma X_pow_mul_cancel {R : Type*} [CommSemiring R] {k : ℕ} {f g : R⟦X⟧}
    (h : X ^ k * f = X ^ k * g) : f = g := by
  ext m
  have hm := congrArg (PowerSeries.coeff (m + k)) h
  simp only [coeff_X_pow_mul_apply, Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel] at hm
  exact hm

private lemma order_mul_of_field {K : Type*} [Field K] (f g : K⟦X⟧) :
    (f * g).order = f.order + g.order := by
  by_cases hf : f = 0
  · subst hf; simp
  · by_cases hg : g = 0
    · subst hg; simp
    · apply le_antisymm _ (PowerSeries.le_order_mul f g)
      have hcoeff : PowerSeries.coeff (f.order.toNat + g.order.toNat) (f * g) =
          PowerSeries.coeff f.order.toNat f * PowerSeries.coeff g.order.toNat g := by
        rw [PowerSeries.coeff_mul, Finset.sum_eq_single (f.order.toNat, g.order.toNat)]
        · intro p hp hne
          have hsum := Finset.mem_antidiagonal.mp hp
          by_cases hp1 : p.1 < f.order.toNat
          · rw [PowerSeries.coeff_of_lt_order_toNat p.1 hp1, zero_mul]
          · have hp2 : p.2 < g.order.toNat := by
              by_contra hge
              apply hne
              ext <;> omega
            rw [PowerSeries.coeff_of_lt_order_toNat p.2 hp2, mul_zero]
        · intro hnot
          exact absurd (Finset.mem_antidiagonal.mpr (rfl : f.order.toNat + g.order.toNat = _)) hnot
      have hne0 : PowerSeries.coeff (f.order.toNat + g.order.toNat) (f * g) ≠ 0 := by
        rw [hcoeff]
        exact mul_ne_zero (PowerSeries.coeff_order hf) (PowerSeries.coeff_order hg)
      have hle := PowerSeries.order_le (f.order.toNat + g.order.toNat) hne0
      rwa [Nat.cast_add, PowerSeries.coe_toNat_order hf, PowerSeries.coe_toNat_order hg] at hle

private lemma order_C_of_ne_zero {K : Type*} [CommSemiring K] {c : K} (hc : c ≠ 0) :
    (PowerSeries.C c).order = 0 := by
  apply le_antisymm _ bot_le
  exact PowerSeries.order_le 0 (by simpa using hc)

private lemma order_X_pow {K : Type*} [Field K] (k : ℕ) :
    ((X : K⟦X⟧) ^ k).order = k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, order_mul_of_field, ih, PowerSeries.order_X]
    norm_cast

private lemma order_smul_of_ne_zero {K : Type*} [Field K] {c : K} (hc : c ≠ 0) (f : K⟦X⟧) :
    (c • f).order = f.order := by
  rw [show c • f = PowerSeries.C c * f by ext n; simp, order_mul_of_field,
    order_C_of_ne_zero hc, zero_add]

/-! ### Lemma 4 (`lemma:wronmonom`): Wronskian of monomials -/

/-- **Lemma 4 (`lemma:wronmonom`, `arxiv.tex:269-271`)**: The Wronskian of the monomials
$a_1 x^{d_1}, \dots, a_n x^{d_n}$ equals
$V(d_1, \dots, d_n) \left(\prod_{i=1}^n a_i\right) x^{\sum_{i=1}^n d_i - \binom{n}{2}}$. -/
theorem wronskian_monomials {K : Type*} [CommRing K] {n : ℕ}
    (a : Fin n → K) (d : Fin n → ℕ) :
    psWronskian (fun j ↦ PowerSeries.monomial (d j) (a j)) =
      PowerSeries.monomial (∑ j : Fin n, d j - n.choose 2)
        (vandermondeDet (fun j ↦ (d j : K)) * ∏ j : Fin n, a j) := by
  by_cases hd : Function.Injective d
  · have hle : n.choose 2 ≤ ∑ j : Fin n, d j := choose_two_le_sum_of_injective hd
    apply X_pow_mul_cancel (k := n.choose 2)
    have hscale :
        X ^ n.choose 2 * psWronskian (fun j ↦ PowerSeries.monomial (d j) (a j)) =
          Matrix.det (Matrix.of fun i j : Fin n ↦
            X ^ i.val * (PowerSeries.derivative (R := K) : K⟦X⟧ → K⟦X⟧)^[i.val]
              (PowerSeries.monomial (d j) (a j))) := by
      rw [psWronskian_eq_det, ← sum_fin_val_eq_choose_two, ← Finset.prod_pow_eq_pow_sum,
        ← Matrix.det_mul_column]
      rfl
    rw [hscale]
    have hentry : ∀ i j : Fin n,
        X ^ i.val * (PowerSeries.derivative (R := K) : K⟦X⟧ → K⟦X⟧)^[i.val]
          (PowerSeries.monomial (d j) (a j)) =
        (PowerSeries.C (a j) * X ^ (d j)) *
          PowerSeries.C ((d j).descFactorial i.val : K) := by
      intro i j
      ext m
      rw [coeff_X_pow_mul_iterate_derivative, PowerSeries.coeff_monomial]
      rw [mul_comm (PowerSeries.C (a j) * X ^ (d j)), ← mul_assoc, ← map_mul,
        ← PowerSeries.monomial_eq_C_mul_X_pow, PowerSeries.coeff_monomial]
      split_ifs with h <;> simp [h, mul_comm]
    have hmat :
        (Matrix.of fun i j : Fin n ↦
          X ^ i.val * (PowerSeries.derivative (R := K) : K⟦X⟧ → K⟦X⟧)^[i.val]
            (PowerSeries.monomial (d j) (a j))) =
        Matrix.of fun i j : Fin n ↦
          (PowerSeries.C (a j) * X ^ (d j)) *
            PowerSeries.C ((d j).descFactorial i.val : K) :=
      Matrix.ext hentry
    rw [hmat]
    have hdet_row :
        Matrix.det (Matrix.of fun i j : Fin n ↦
          (PowerSeries.C (a j) * X ^ (d j)) *
            PowerSeries.C ((d j).descFactorial i.val : K)) =
        (∏ j : Fin n, PowerSeries.C (a j) * X ^ (d j)) *
          Matrix.det (Matrix.of fun i j : Fin n ↦
            PowerSeries.C ((d j).descFactorial i.val : K)) :=
      Matrix.det_mul_row (fun j ↦ PowerSeries.C (a j) * X ^ (d j))
        (Matrix.of fun i j ↦ PowerSeries.C ((d j).descFactorial i.val : K))
    rw [hdet_row, Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum]
    have hdetC :
        Matrix.det (Matrix.of fun i j : Fin n ↦
          PowerSeries.C ((d j).descFactorial i.val : K)) =
        PowerSeries.C (vandermondeDet (fun j ↦ (d j : K))) := by
      have hmap :
          (Matrix.of fun i j : Fin n ↦ PowerSeries.C ((d j).descFactorial i.val : K)) =
          (PowerSeries.C (R := K)).mapMatrix
            (Matrix.of fun i j : Fin n ↦ ((d j).descFactorial i.val : K)) := by
        ext i j; rfl
      rw [hmap, ← RingHom.map_det, det_descFactorial_eq_vandermonde]
    rw [hdetC, PowerSeries.monomial_eq_C_mul_X_pow, map_mul]
    calc (PowerSeries.C (∏ j, a j) * X ^ ∑ j, d j) *
            PowerSeries.C (vandermondeDet fun j ↦ (d j : K))
        = PowerSeries.C (vandermondeDet fun j ↦ (d j : K)) *
            PowerSeries.C (∏ j, a j) * (X ^ n.choose 2 * X ^ (∑ j, d j - n.choose 2)) := by
          rw [← pow_add, Nat.add_sub_of_le hle]; ring
      _ = X ^ n.choose 2 * (PowerSeries.C (vandermondeDet fun j ↦ (d j : K)) *
            PowerSeries.C (∏ j, a j) * X ^ (∑ j, d j - n.choose 2)) := by ring
  · have hpair : ∃ j₁ j₂ : Fin n, d j₁ = d j₂ ∧ j₁ ≠ j₂ := by
      simpa [Function.Injective] using hd
    obtain ⟨j₁, j₂, heq, hne⟩ := hpair
    have hV : vandermondeDet (fun j ↦ (d j : K)) = 0 := by
      rw [vandermondeDet_eq_prod]
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · refine Finset.prod_eq_zero (Finset.mem_univ j₁) ?_
        refine Finset.prod_eq_zero (Finset.mem_Ioi.mpr hlt) ?_
        simp [heq]
      · refine Finset.prod_eq_zero (Finset.mem_univ j₂) ?_
        refine Finset.prod_eq_zero (Finset.mem_Ioi.mpr hgt) ?_
        simp [heq]
    rw [hV, zero_mul, map_zero, psWronskian_eq_det]
    have hfac :
        (Matrix.of fun i j : Fin n ↦
          (PowerSeries.derivative (R := K) : K⟦X⟧ → K⟦X⟧)^[i.val]
            (PowerSeries.monomial (d j) (a j))) =
        Matrix.of fun i j : Fin n ↦
          PowerSeries.C (a j) *
            (PowerSeries.derivative (R := K) : K⟦X⟧ → K⟦X⟧)^[i.val] (X ^ (d j)) := by
      refine Matrix.ext fun i j ↦ ?_
      dsimp only [Matrix.of_apply]
      rw [PowerSeries.monomial_eq_C_mul_X_pow]
      have hsmul : PowerSeries.C (a j) * (X : K⟦X⟧) ^ (d j) = a j • (X : K⟦X⟧) ^ (d j) := by
        ext m; simp
      have hiter_smul : ∀ (k : ℕ) (f : K⟦X⟧),
          (PowerSeries.derivative (R := K) : K⟦X⟧ → K⟦X⟧)^[k] (a j • f) =
            a j • (PowerSeries.derivative (R := K) : K⟦X⟧ → K⟦X⟧)^[k] f := by
        intro k f
        induction k with
        | zero => rfl
        | succ k ih =>
          rw [Function.iterate_succ_apply', ih, Derivation.map_smul, Function.iterate_succ_apply']
      rw [hsmul, hiter_smul]
      ext m; simp
    rw [hfac]
    have hdet_row :
        Matrix.det (Matrix.of fun i j : Fin n ↦
          PowerSeries.C (a j) *
            (PowerSeries.derivative (R := K) : K⟦X⟧ → K⟦X⟧)^[i.val] (X ^ (d j))) =
        (∏ j : Fin n, PowerSeries.C (a j)) *
          Matrix.det (Matrix.of fun i j : Fin n ↦
            (PowerSeries.derivative (R := K) : K⟦X⟧ → K⟦X⟧)^[i.val] (X ^ (d j))) :=
      Matrix.det_mul_row (fun j ↦ PowerSeries.C (a j))
        (Matrix.of fun i j ↦
          (PowerSeries.derivative (R := K) : K⟦X⟧ → K⟦X⟧)^[i.val] (X ^ (d j)))
    rw [hdet_row]
    have hzero :
        Matrix.det (Matrix.of fun i j : Fin n ↦
          (PowerSeries.derivative (R := K) : K⟦X⟧ → K⟦X⟧)^[i.val] (X ^ (d j))) = 0 :=
      Matrix.det_zero_of_column_eq hne (fun i ↦ by simp [heq])
    rw [hzero, mul_zero]

/-! ### Lemma 5 (`lemma:distinctorder`): Invertible basis change to distinct orders -/

private lemma matrix_mul_apply_sum_smul {K : Type*} [CommRing K] {n : ℕ}
    (f : Fin n → K⟦X⟧) (A B : Matrix (Fin n) (Fin n) K) (j : Fin n) :
    ∑ k, B k j • (∑ i, A i k • f i) = ∑ i, (A * B) i j • f i := by
  simp_rw [Finset.smul_sum, smul_smul, mul_comm (B _ j)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mul_apply, Finset.sum_smul]

private lemma linearIndependent_sum_smul_of_isUnit_det {K : Type*} [Field K] {n : ℕ}
    {f : Fin n → K⟦X⟧} (hf : LinearIndependent K f) {A : Matrix (Fin n) (Fin n) K}
    (hA : IsUnit A.det) :
    LinearIndependent K (fun j ↦ ∑ i, A i j • f i) := by
  rw [Fintype.linearIndependent_iff] at hf ⊢
  intro c hc
  have hsum : ∑ i : Fin n, (∑ j : Fin n, A i j * c j) • f i = 0 := by
    calc ∑ i : Fin n, (∑ j : Fin n, A i j * c j) • f i
        = ∑ i : Fin n, ∑ j : Fin n, (c j * A i j) • f i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_smul]
          refine Finset.sum_congr rfl fun j _ ↦ by rw [mul_comm]
      _ = ∑ j : Fin n, ∑ i : Fin n, c j • (A i j • f i) := by
          rw [Finset.sum_comm]
          simp_rw [smul_smul]
      _ = ∑ j : Fin n, c j • ∑ i : Fin n, A i j • f i := by
          simp_rw [Finset.smul_sum]
      _ = 0 := hc
  have hmulVec : A *ᵥ c = 0 := funext fun i ↦ hf _ hsum i
  exact fun j ↦ congrFun (Matrix.eq_zero_of_mulVec_eq_zero (isUnit_iff_ne_zero.mp hA) hmulVec) j

private lemma exists_invertible_strictMono_orders {K : Type*} [Field K] :
    ∀ {n : ℕ} (f : Fin n → K⟦X⟧), LinearIndependent K f →
      ∃ A : Matrix (Fin n) (Fin n) K, IsUnit A.det ∧
        (∀ j, (∑ i, A i j • f i) ≠ 0) ∧
        StrictMono (fun j ↦ (∑ i, A i j • f i).order)
  | 0, _, _ => ⟨1, by simp, fun j ↦ Fin.elim0 j, fun i ↦ Fin.elim0 i⟩
  | n + 1, f, hf => by
    classical
    have hne : ∀ j, f j ≠ 0 := hf.ne_zero
    let orders : Finset ℕ := Finset.univ.image fun j : Fin (n + 1) ↦ (f j).order.toNat
    have horders_ne : orders.Nonempty :=
      ⟨(f 0).order.toNat, Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩
    let d₀ : ℕ := orders.min' horders_ne
    obtain ⟨j₀, -, hj₀⟩ := Finset.mem_image.mp (Finset.min'_mem orders horders_ne)
    have hmin : ∀ j, d₀ ≤ (f j).order.toNat := fun j ↦
      Finset.min'_le orders _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
    -- Step 1: swap column 0 and column j₀
    let σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 j₀
    let P : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
      Matrix.of fun i j ↦ if i = σ j then 1 else 0
    have hP_det : IsUnit P.det := by
      have hP_perm : P.det = (Equiv.Perm.sign σ : K) := by
        have h1 : P = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) K).submatrix id σ := by
          ext i j
          simp [P, Matrix.one_apply]
        rw [h1, Matrix.det_permute', Matrix.det_one, mul_one]
      rw [hP_perm]
      exact (Equiv.Perm.sign σ).isUnit.map (Int.castRingHom K)
    let f₁ : Fin (n + 1) → K⟦X⟧ := fun j ↦ ∑ i, P i j • f i
    have hf₁_eq : ∀ j, f₁ j = f (σ j) := fun j ↦ by
      simp [f₁, P]
    have hf₁_li : LinearIndependent K f₁ := linearIndependent_sum_smul_of_isUnit_det hf hP_det
    have hf₁0_ord : (f₁ 0).order.toNat = d₀ := by
      dsimp only [d₀]
      rw [hf₁_eq 0]; simp [σ, hj₀]
    have hf₁_min : ∀ j, d₀ ≤ (f₁ j).order.toNat := fun j ↦ by
      rw [hf₁_eq]; exact hmin (σ j)
    have hc₀ : PowerSeries.coeff d₀ (f₁ 0) ≠ 0 := by
      rw [← hf₁0_ord]
      exact PowerSeries.coeff_order (hf₁_li.ne_zero 0)
    -- Step 2: eliminate the `d₀`-th coefficient from columns `1, ..., n`
    let c : Fin (n + 1) → K := fun j ↦
      if j = 0 then 0 else -(PowerSeries.coeff d₀ (f₁ j) / PowerSeries.coeff d₀ (f₁ 0))
    let E : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
      Matrix.of fun i j ↦ (if i = j then 1 else 0) + (if i = 0 then c j else 0)
    have hE_tri : E.BlockTriangular id := by
      intro i j hij
      have hne_ij : i ≠ j := ne_of_gt hij
      have hi0 : i ≠ 0 := by
        intro h0
        subst h0
        exact Nat.not_lt_zero j.val hij
      simp [E, hne_ij, hi0]
    have hE_det : IsUnit E.det := by
      rw [Matrix.det_of_isUpperTriangular hE_tri]
      have hdiag : ∀ i : Fin (n + 1), E i i = 1 := fun i ↦ by
        by_cases hi : i = 0
        · subst hi; simp [E, c]
        · simp [E, hi]
      simp [hdiag]
    let f₂ : Fin (n + 1) → K⟦X⟧ := fun j ↦ ∑ i, E i j • f₁ i
    have hf₂0 : f₂ 0 = f₁ 0 := by
      simp [f₂, E, c]
    have hf₂_succ : ∀ j : Fin n, f₂ j.succ = f₁ j.succ + c j.succ • f₁ 0 := by
      intro j
      simp only [f₂, E, Matrix.of_apply, add_smul, Finset.sum_add_distrib]
      have h1 : ∑ i : Fin (n + 1), (if i = j.succ then (1 : K) else 0) • f₁ i = f₁ j.succ := by
        simp
      have h2 : ∑ i : Fin (n + 1), (if i = 0 then c j.succ else 0) • f₁ i = c j.succ • f₁ 0 := by
        simp
      rw [h1, h2]
    have hf₂_gt : ∀ j : Fin n, (d₀ : ℕ∞) < (f₂ j.succ).order := by
      intro j
      have hle : ((d₀ + 1 : ℕ) : ℕ∞) ≤ (f₂ j.succ).order := by
        refine PowerSeries.nat_le_order _ _ fun k hk ↦ ?_
        rw [hf₂_succ, map_add, map_smul, smul_eq_mul]
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hlt | rfl
        · have h1 : PowerSeries.coeff k (f₁ j.succ) = 0 :=
            PowerSeries.coeff_of_lt_order_toNat k (lt_of_lt_of_le hlt (hf₁_min j.succ))
          have h2 : PowerSeries.coeff k (f₁ 0) = 0 :=
            PowerSeries.coeff_of_lt_order_toNat k (by omega)
          rw [h1, h2, mul_zero, add_zero]
        · simp [c, div_mul_cancel₀ _ hc₀]
      exact lt_of_lt_of_le (by norm_cast; omega) hle
    have hf₂_li : LinearIndependent K f₂ := linearIndependent_sum_smul_of_isUnit_det hf₁_li hE_det
    -- Step 3: apply IH to the tail `f₂ ∘ Fin.succ`
    obtain ⟨A', hA'_det, hA'_ne, hA'_mono⟩ :=
      exists_invertible_strictMono_orders (fun j : Fin n ↦ f₂ j.succ)
        (hf₂_li.comp Fin.succ (Fin.succ_injective n))
    let B : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
      Matrix.of fun i j ↦
        Fin.cases (Fin.cases (1 : K) (fun _ ↦ 0) j)
          (fun i' ↦ Fin.cases (0 : K) (fun j' ↦ A' i' j') j) i
    have hB_det : IsUnit B.det := by
      have hdet : B.det = A'.det := by
        rw [Matrix.det_succ_row_zero]
        rw [Finset.sum_eq_single 0]
        · simp only [Fin.val_zero, pow_zero, one_mul]
          have h00 : B 0 0 = 1 := by simp [B]
          have hsub : B.submatrix Fin.succ (Fin.succAbove 0) = A' := by
            ext i j; simp [B, Fin.succAbove_zero]
          rw [h00, one_mul, hsub]
        · intro j _ hj
          obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.mpr hj
          simp [B]
        · intro h; exact absurd (Finset.mem_univ 0) h
      rwa [hdet]
    refine ⟨P * E * B, ?_, ?_, ?_⟩
    · rw [Matrix.det_mul, Matrix.det_mul]
      exact (hP_det.mul hE_det).mul hB_det
    · intro j
      have hcol : ∑ i, (P * E * B) i j • f i = ∑ k, B k j • f₂ k := by
        calc ∑ i, (P * E * B) i j • f i
            = ∑ k, B k j • ∑ i, (P * E) i k • f i := (matrix_mul_apply_sum_smul f (P * E) B j).symm
          _ = ∑ k, B k j • f₂ k := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [← matrix_mul_apply_sum_smul f P E k]
      rw [hcol]
      refine Fin.cases ?_ (fun j' ↦ ?_) j
      · have h0 : ∑ k : Fin (n + 1), B k 0 • f₂ k = f₂ 0 := by
          rw [Fin.sum_univ_succ]
          simp [B]
        rw [h0, hf₂0]
        exact hf₁_li.ne_zero 0
      · have hs : ∑ k : Fin (n + 1), B k j'.succ • f₂ k = ∑ i' : Fin n, A' i' j' • f₂ i'.succ := by
          rw [Fin.sum_univ_succ]
          simp [B]
        rw [hs]
        exact hA'_ne j'
    · have hcol : ∀ j, ∑ i, (P * E * B) i j • f i = ∑ k, B k j • f₂ k := fun j ↦ by
        calc ∑ i, (P * E * B) i j • f i
            = ∑ k, B k j • ∑ i, (P * E) i k • f i := (matrix_mul_apply_sum_smul f (P * E) B j).symm
          _ = ∑ k, B k j • f₂ k := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [← matrix_mul_apply_sum_smul f P E k]
      intro a b hab
      dsimp only
      rw [hcol a, hcol b]
      refine Fin.cases (fun h0b ↦ ?_) (fun a' ha'b ↦ ?_) a hab
      · obtain ⟨b', rfl⟩ := Fin.exists_succ_eq.mpr (ne_of_gt h0b)
        have h0 : ∑ k : Fin (n + 1), B k 0 • f₂ k = f₂ 0 := by
          rw [Fin.sum_univ_succ]; simp [B]
        have hb : ∑ k : Fin (n + 1), B k b'.succ • f₂ k = ∑ i' : Fin n, A' i' b' • f₂ i'.succ := by
          rw [Fin.sum_univ_succ]; simp [B]
        rw [h0, hb, hf₂0, ← PowerSeries.coe_toNat_order (hf₁_li.ne_zero 0), hf₁0_ord]
        have hle : ((d₀ + 1 : ℕ) : ℕ∞) ≤ (∑ i' : Fin n, A' i' b' • f₂ i'.succ).order := by
          refine PowerSeries.nat_le_order _ _ fun k hk ↦ ?_
          rw [map_sum]
          refine Finset.sum_eq_zero fun i' _ ↦ ?_
          rw [map_smul, smul_eq_mul]
          have hki : (k : ℕ∞) < (f₂ i'.succ).order :=
            lt_of_le_of_lt (by norm_cast; omega) (hf₂_gt i')
          rw [PowerSeries.coeff_of_lt_order k hki, mul_zero]
        exact lt_of_lt_of_le (by norm_cast; omega) hle
      · obtain ⟨b', rfl⟩ := Fin.exists_succ_eq.mpr
          (ne_of_gt (lt_of_le_of_lt (Fin.zero_le a'.succ) ha'b))
        have ha : ∑ k : Fin (n + 1), B k a'.succ • f₂ k = ∑ i' : Fin n, A' i' a' • f₂ i'.succ := by
          rw [Fin.sum_univ_succ]; simp [B]
        have hb : ∑ k : Fin (n + 1), B k b'.succ • f₂ k = ∑ i' : Fin n, A' i' b' • f₂ i'.succ := by
          rw [Fin.sum_univ_succ]; simp [B]
        rw [ha, hb]
        exact hA'_mono (Fin.succ_lt_succ_iff.mp ha'b)

/-- **Lemma 5 (`lemma:distinctorder`, `arxiv.tex:273-276`)**: For any linearly independent family
$f_1, \dots, f_n \in K\llbracket X \rrbracket$, there exists an invertible $n \times n$ matrix $A$
over $K$ such that the transformed power series $g_j = \sum_i A_{i,j} f_i$ are all nonzero and
have mutually distinct orders. -/
theorem exists_invertible_distinct_orders {K : Type*} [Field K] {n : ℕ}
    {f : Fin n → K⟦X⟧} (hf : LinearIndependent K f) :
    ∃ A : Matrix (Fin n) (Fin n) K, IsUnit A.det ∧
      (∀ j, (∑ i, A i j • f i) ≠ 0) ∧
      Function.Injective (fun j ↦ (∑ i, A i j • f i).order) := by
  obtain ⟨A, hA, hne, hmono⟩ := exists_invertible_strictMono_orders f hf
  exact ⟨A, hA, hne, hmono.injective⟩

/-! ### Lemma 6 (`lemma:ord_wr_dist_order`): Wronskian order of distinct-order series -/

/-- **Lemma 6 (`lemma:ord_wr_dist_order`, `arxiv.tex:278-286`)**: If nonzero formal power series
$g_1, \dots, g_n \in K\llbracket X \rrbracket$ ($\mathrm{char}(K) = 0$) have mutually
distinct orders $d_1, \dots, d_n$, then $W(g_1, \dots, g_n) \neq 0$ and
$\mathrm{ord}(W(g_1, \dots, g_n)) = \sum_{i=1}^n d_i - \binom{n}{2}$. -/
theorem wronskian_order_of_distinct_orders {K : Type*} [Field K] [CharZero K] {n : ℕ}
    {g : Fin n → K⟦X⟧} (hg : ∀ j, g j ≠ 0)
    (hd : Function.Injective (fun j ↦ (g j).order)) :
    psWronskian g ≠ 0 ∧
      (psWronskian g).order = ↑(∑ j : Fin n, (g j).order.toNat - n.choose 2) := by
  let d : Fin n → ℕ := fun j ↦ (g j).order.toNat
  have hd_coe : ∀ j, (d j : ℕ∞) = (g j).order := fun j ↦ PowerSeries.coe_toNat_order (hg j)
  have hd_inj : Function.Injective d := fun j₁ j₂ h ↦
    hd (by dsimp only; rw [← hd_coe j₁, ← hd_coe j₂, h])
  have hle : n.choose 2 ≤ ∑ j : Fin n, d j := choose_two_le_sum_of_injective hd_inj
  let A : Matrix (Fin n) (Fin n) K⟦X⟧ :=
    Matrix.of fun i j ↦
      X ^ i.val * (PowerSeries.derivative (R := K) : K⟦X⟧ → K⟦X⟧)^[i.val] (g j)
  let B : Matrix (Fin n) (Fin n) K⟦X⟧ :=
    Matrix.of fun i j ↦ PowerSeries.mk fun k ↦ PowerSeries.coeff (k + d j) (A i j)
  have hAB : ∀ i j, A i j = X ^ (d j) * B i j := by
    intro i j
    ext m
    rw [coeff_X_pow_mul_apply]
    split_ifs with hm
    · simp [B, Nat.sub_add_cancel hm]
    · simp only [A, Matrix.of_apply, coeff_X_pow_mul_iterate_derivative]
      rw [PowerSeries.coeff_of_lt_order_toNat m (Nat.lt_of_not_ge hm), mul_zero]
  have hAdet_eq : A.det = X ^ (∑ j : Fin n, d j) * B.det := by
    have hA_eq : A = Matrix.of fun i j ↦ X ^ (d j) * B i j := Matrix.ext hAB
    rw [hA_eq, Matrix.det_mul_row, Finset.prod_pow_eq_pow_sum]
  have hscale : A.det = X ^ n.choose 2 * psWronskian g := by
    rw [psWronskian_eq_det, ← sum_fin_val_eq_choose_two, ← Finset.prod_pow_eq_pow_sum,
      ← Matrix.det_mul_column]
    rfl
  have hB0 : PowerSeries.constantCoeff B.det ≠ 0 := by
    have hdet_map : PowerSeries.constantCoeff B.det =
        ((PowerSeries.constantCoeff (R := K)).mapMatrix B).det :=
      (PowerSeries.constantCoeff (R := K)).map_det B
    rw [hdet_map]
    have hmap :
        (PowerSeries.constantCoeff (R := K)).mapMatrix B =
        Matrix.of fun i j : Fin n ↦
          PowerSeries.coeff (d j) (g j) * ((d j).descFactorial i.val : K) := by
      ext i j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, B, Matrix.of_apply,
        PowerSeries.constantCoeff_mk, zero_add, A, coeff_X_pow_mul_iterate_derivative]
      ring
    have hdet_row :
        Matrix.det (Matrix.of fun i j : Fin n ↦
          PowerSeries.coeff (d j) (g j) * ((d j).descFactorial i.val : K)) =
        (∏ j : Fin n, PowerSeries.coeff (d j) (g j)) *
          Matrix.det (Matrix.of fun i j : Fin n ↦ ((d j).descFactorial i.val : K)) :=
      Matrix.det_mul_row (fun j ↦ PowerSeries.coeff (d j) (g j))
        (Matrix.of fun i j ↦ ((d j).descFactorial i.val : K))
    rw [hmap, hdet_row, det_descFactorial_eq_vandermonde]
    refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ ↦ PowerSeries.coeff_order (hg j)) ?_
    rw [vandermondeDet_ne_zero_iff]
    exact (Nat.cast_injective (R := K)).comp hd_inj
  have hB_ne : B.det ≠ 0 := fun h ↦ hB0 (by rw [h, map_zero])
  have hB_ord : B.det.order = 0 := by
    apply le_antisymm _ bot_le
    exact PowerSeries.order_le 0 (by simpa using hB0)
  have hW_ne : psWronskian g ≠ 0 := by
    intro h0
    have hA0 : A.det = 0 := by rw [hscale, h0, mul_zero]
    rw [hAdet_eq] at hA0
    exact mul_ne_zero (pow_ne_zero _ PowerSeries.X_ne_zero) hB_ne hA0
  refine ⟨hW_ne, ?_⟩
  have hord := congrArg PowerSeries.order (hscale.symm.trans hAdet_eq)
  rw [order_mul_of_field, order_mul_of_field, order_X_pow, order_X_pow, hB_ord, add_zero] at hord
  rw [← PowerSeries.coe_toNat_order hW_ne] at hord ⊢
  norm_cast at hord ⊢
  dsimp only [d] at hord hle
  omega

/-! ### Proposition 1 (`prop:ord_Wr_subspace`): Basis independence of Wronskian order -/

/-- **Proposition 1 (`prop:ord_Wr_subspace`, `arxiv.tex:186-192`)**: For any two bases
$(f_1, \dots, f_n)$ and $(g_1, \dots, g_n)$ of an $n$-dimensional linear subspace
$\mathcal{F} \subseteq K\llbracket X \rrbracket$, the Wronskian order does not depend on the
choice of basis. -/
theorem wronskian_order_basis_independent {K : Type*} [Field K] {n : ℕ}
    {F : Submodule K K⟦X⟧} (b₁ b₂ : Module.Basis (Fin n) K F) :
    (psWronskian (fun j ↦ (b₁ j : K⟦X⟧))).order =
      (psWronskian (fun j ↦ (b₂ j : K⟦X⟧))).order := by
  let A : Matrix (Fin n) (Fin n) K := Matrix.of fun i j ↦ b₁.repr (b₂ j) i
  have hA_eq : ∀ j : Fin n, (b₂ j : K⟦X⟧) = ∑ i : Fin n, A i j • (b₁ i : K⟦X⟧) := by
    intro j
    have h := b₁.sum_repr (b₂ j)
    have hcoe := congrArg (Subtype.val : F → K⟦X⟧) h
    simpa only [Submodule.coe_sum, SetLike.val_smul, A, Matrix.of_apply] using hcoe.symm
  let B : Matrix (Fin n) (Fin n) K := Matrix.of fun i j ↦ b₂.repr (b₁ j) i
  have hAB : A * B = 1 := by
    ext i k
    have hk := b₂.sum_repr (b₁ k)
    have h1 := congrArg (fun x ↦ b₁.repr x i) hk
    simp only [map_sum, map_smul, Module.Basis.repr_self, Finsupp.single_apply] at h1
    rw [Matrix.mul_apply, Matrix.one_apply]
    simpa [A, B, mul_comm, eq_comm] using h1
  have hdet_ne : A.det ≠ 0 := by
    intro h0
    have h1 := congrArg Matrix.det hAB
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1
    exact zero_ne_one h1
  have hW : psWronskian (fun j ↦ (b₂ j : K⟦X⟧)) =
      psWronskian (fun j ↦ (b₁ j : K⟦X⟧)) * PowerSeries.C A.det := by
    have hfun : (fun j ↦ (b₂ j : K⟦X⟧)) = (fun j ↦ ∑ i, A i j • (b₁ i : K⟦X⟧)) :=
      funext hA_eq
    rw [hfun]
    exact (PowerSeries.derivative (R := K)).wronskian_sum_smul (fun j ↦ (b₁ j : K⟦X⟧)) A
  rw [hW, order_mul_of_field, order_C_of_ne_zero hdet_ne, add_zero]

/-- The Wronskian order $W_{\mathrm{ord}}(\mathcal{F})$ of a finite-dimensional linear subspace
$\mathcal{F} \subseteq K\llbracket X \rrbracket$, defined as the order of the Wronskian of any
basis of $\mathcal{F}$ (`arxiv.tex:186-187`). -/
noncomputable def wronskianOrder {K : Type*} [Field K]
    (F : Submodule K K⟦X⟧) [Module.Finite K F] : ℕ∞ :=
  (psWronskian (fun j : Fin (Module.finrank K F) ↦ ((Module.finBasis K F) j : K⟦X⟧))).order

/-- For any basis `b : Module.Basis (Fin n) K F`, `wronskianOrder F` equals the order of
`psWronskian` of `b`. -/
theorem wronskianOrder_eq_of_basis {K : Type*} [Field K] {n : ℕ}
    {F : Submodule K K⟦X⟧} [Module.Finite K F] (b : Module.Basis (Fin n) K F) :
    wronskianOrder F = (psWronskian (fun j ↦ (b j : K⟦X⟧))).order := by
  have hdim : Module.finrank K F = n := (Module.finrank_eq_card_basis b).trans (Fintype.card_fin n)
  let b' : Module.Basis (Fin n) K F := (Module.finBasis K F).reindex (finCongr hdim)
  have hrew : (psWronskian (fun j : Fin (Module.finrank K F) ↦
      ((Module.finBasis K F) j : K⟦X⟧))).order =
      (psWronskian (fun j : Fin n ↦ (b' j : K⟦X⟧))).order := by
    subst hdim
    congr 1
    congr 1
    funext j
    simp [b']
  rw [wronskianOrder, hrew]
  exact wronskian_order_basis_independent b' b

/-! ### Theorems 7, 4, and 3 (`thm:lowbdtight_wronS`, `thm:lowbd_wronS`, `thm:upbd_wronS`) -/

private lemma order_sum_smul_of_strictMono {K : Type*} [Field K] {n : ℕ}
    {g : Fin n → K⟦X⟧} (hg_ne : ∀ j, g j ≠ 0) (hg_mono : StrictMono (fun j ↦ (g j).order))
    (c : Fin n → K) (hc : ∃ j, c j ≠ 0) :
    ∃ j : Fin n, c j ≠ 0 ∧ (∑ i, c i • g i).order = (g j).order := by
  classical
  let s : Finset (Fin n) := Finset.univ.filter fun j ↦ c j ≠ 0
  have hs_ne : s.Nonempty := by
    obtain ⟨j, hj⟩ := hc
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  let j₀ : Fin n := s.min' hs_ne
  have hj₀_mem : j₀ ∈ s := Finset.min'_mem s hs_ne
  have hc₀ : c j₀ ≠ 0 := (Finset.mem_filter.mp hj₀_mem).2
  refine ⟨j₀, hc₀, ?_⟩
  have hsplit : ∑ i : Fin n, c i • g i =
      c j₀ • g j₀ + ∑ i ∈ Finset.univ.erase j₀, c i • g i :=
    (Finset.add_sum_erase Finset.univ (fun i ↦ c i • g i) (Finset.mem_univ j₀)).symm
  rw [hsplit]
  have hd₀ : ((g j₀).order.toNat : ℕ∞) = (g j₀).order := PowerSeries.coe_toNat_order (hg_ne j₀)
  have hrest_ge : (((g j₀).order.toNat + 1 : ℕ) : ℕ∞) ≤
      (∑ i ∈ Finset.univ.erase j₀, c i • g i).order := by
    refine PowerSeries.nat_le_order _ _ fun k hk ↦ ?_
    rw [map_sum]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [map_smul, smul_eq_mul]
    by_cases hci : c i = 0
    · simp [hci]
    · have hi_s : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hci⟩
      have hlt : j₀ < i := lt_of_le_of_ne (Finset.min'_le s i hi_s)
        (Ne.symm (Finset.mem_erase.mp hi).1)
      have hord : (g j₀).order < (g i).order := hg_mono hlt
      have hki : (k : ℕ∞) < (g i).order := by
        calc (k : ℕ∞) ≤ ((g j₀).order.toNat : ℕ∞) := by norm_cast; omega
          _ = (g j₀).order := hd₀
          _ < (g i).order := hord
      rw [PowerSeries.coeff_of_lt_order k hki, mul_zero]
  have hlt : (c j₀ • g j₀).order < (∑ i ∈ Finset.univ.erase j₀, c i • g i).order := by
    rw [order_smul_of_ne_zero hc₀, ← hd₀]
    exact lt_of_lt_of_le (by norm_cast; omega) hrest_ge
  rw [PowerSeries.order_add_of_order_ne _ _ (ne_of_lt hlt), min_eq_left (le_of_lt hlt),
    order_smul_of_ne_zero hc₀]

private lemma exists_distinct_order_basis {K : Type*} [Field K] {n : ℕ}
    (F : Submodule K K⟦X⟧) [Module.Finite K F] (hdim : Module.finrank K F = n) :
    ∃ g : Fin n → K⟦X⟧,
      (∀ j, g j ∈ F) ∧
      LinearIndependent K g ∧
      Submodule.span K (Set.range g) = F ∧
      (∀ j, g j ≠ 0) ∧
      StrictMono (fun j ↦ (g j).order) ∧
      wronskianOrder F = (psWronskian g).order := by
  let b : Module.Basis (Fin n) K F := Module.finBasisOfFinrankEq K F hdim
  let f : Fin n → K⟦X⟧ := fun j ↦ (b j : K⟦X⟧)
  have hf_li : LinearIndependent K f := b.linearIndependent.map' F.subtype (Submodule.ker_subtype F)
  obtain ⟨A, hA_det, hg_ne, hg_mono⟩ := exists_invertible_strictMono_orders f hf_li
  let g : Fin n → K⟦X⟧ := fun j ↦ ∑ i, A i j • f i
  have hg_mem : ∀ j, g j ∈ F := fun j ↦ F.sum_mem fun i _ ↦ F.smul_mem (A i j) (b i).2
  have hg_li : LinearIndependent K g := linearIndependent_sum_smul_of_isUnit_det hf_li hA_det
  have hg_span : Submodule.span K (Set.range g) = F := by
    have hle : Submodule.span K (Set.range g) ≤ F :=
      Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact hg_mem j)
    have hfin : Module.finrank K (Submodule.span K (Set.range g)) = Module.finrank K F := by
      rw [finrank_span_eq_card hg_li, Fintype.card_fin, hdim]
    exact Submodule.eq_of_le_of_finrank_eq hle hfin
  have hW_ord : wronskianOrder F = (psWronskian g).order := by
    rw [wronskianOrder_eq_of_basis b]
    have hW : psWronskian g = psWronskian f * PowerSeries.C A.det :=
      (PowerSeries.derivative (R := K)).wronskian_sum_smul f A
    rw [hW, order_mul_of_field, order_C_of_ne_zero (isUnit_iff_ne_zero.mp hA_det), add_zero]
  exact ⟨g, hg_mem, hg_li, hg_span, hg_ne, hg_mono, hW_ord⟩

/-- **Theorem 7 (`thm:lowbdtight_wronS`, `arxiv.tex:289-293`)**: Let $\mathcal{F}$ be an
$n$-dimensional linear subspace of $K\llbracket X \rrbracket$ ($\mathrm{char}(K) = 0$).
If $d_1, \dots, d_n$ are the distinct orders of nonzero power series occurring in $\mathcal{F}$,
then $W_{\mathrm{ord}}(\mathcal{F}) = \sum_{i=1}^n d_i - \binom{n}{2}$. -/
theorem wronskianOrder_eq_sum_distinct_orders_sub_choose {K : Type*} [Field K] [CharZero K]
    {n : ℕ} (F : Submodule K K⟦X⟧) [Module.Finite K F] (hdim : Module.finrank K F = n)
    (d : Fin n → ℕ) (hd_inj : Function.Injective d)
    (hd_range : Set.range (fun j ↦ (d j : ℕ∞)) = {m : ℕ∞ | ∃ f ∈ F, f ≠ 0 ∧ f.order = m}) :
    wronskianOrder F = ↑(∑ j : Fin n, d j - n.choose 2) := by
  obtain ⟨g, hg_mem, _, hg_span, hg_ne, hg_mono, hW_ord⟩ := exists_distinct_order_basis F hdim
  have hg_set : Set.range (fun j ↦ (g j).order) = {m : ℕ∞ | ∃ f ∈ F, f ≠ 0 ∧ f.order = m} := by
    ext m
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨g j, hg_mem j, hg_ne j, rfl⟩
    · rintro ⟨f, hfF, hf0, rfl⟩
      rw [← hg_span, Submodule.mem_span_range_iff_exists_fun] at hfF
      obtain ⟨c, rfl⟩ := hfF
      have hc : ∃ j, c j ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hf0 (by simp [hall])
      obtain ⟨j, _, hj⟩ := order_sum_smul_of_strictMono hg_ne hg_mono c hc
      exact ⟨j, hj.symm⟩
  have hrange_eq : Set.range (fun j ↦ (g j).order.toNat) = Set.range d := by
    ext k
    have hmem : (k : ℕ∞) ∈ Set.range (fun j ↦ (g j).order) ↔
        (k : ℕ∞) ∈ Set.range (fun j ↦ (d j : ℕ∞)) := by
      rw [hg_set, hd_range]
    constructor
    · rintro ⟨j, rfl⟩
      have hj : ((g j).order.toNat : ℕ∞) ∈ Set.range (fun i ↦ (d i : ℕ∞)) :=
        hmem.mp ⟨j, (PowerSeries.coe_toNat_order (hg_ne j)).symm⟩
      obtain ⟨i, hi⟩ := hj
      exact ⟨i, Nat.cast_injective hi⟩
    · rintro ⟨i, rfl⟩
      have hi : (d i : ℕ∞) ∈ Set.range (fun j ↦ (g j).order) := hmem.mpr ⟨i, rfl⟩
      obtain ⟨j, hj⟩ := hi
      dsimp only at hj
      exact ⟨j, by dsimp only; rw [hj]; simp⟩
  have hfin_eq : Finset.univ.image (fun j : Fin n ↦ (g j).order.toNat) =
      Finset.univ.image d := by
    ext k
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact Set.ext_iff.mp hrange_eq k
  have hg_toNat_inj : Function.Injective (fun j ↦ (g j).order.toNat) := fun i j h ↦ by
    dsimp only at h
    exact hg_mono.injective (by
      rw [← PowerSeries.coe_toNat_order (hg_ne i), ← PowerSeries.coe_toNat_order (hg_ne j), h])
  have hsum_eq : ∑ j : Fin n, (g j).order.toNat = ∑ j : Fin n, d j := by
    have h1 : ∑ x ∈ Finset.univ.image (fun j : Fin n ↦ (g j).order.toNat), x =
        ∑ j : Fin n, (g j).order.toNat := Finset.sum_image (fun _ _ _ _ h ↦ hg_toNat_inj h)
    have h2 : ∑ x ∈ Finset.univ.image d, x = ∑ j : Fin n, d j :=
      Finset.sum_image (fun _ _ _ _ h ↦ hd_inj h)
    rw [← h1, ← h2, hfin_eq]
  rw [hW_ord, (wronskian_order_of_distinct_orders hg_ne hg_mono.injective).2, hsum_eq]

/-- **Theorem 4 (`thm:lowbd_wronS`, `arxiv.tex:199-201, 295-296`)**: Let $\mathcal{F}$ be an
$n$-dimensional linear subspace of $K\llbracket X \rrbracket$ ($\mathrm{char}(K) = 0$).
Then $W_{\mathrm{ord}}(\mathcal{F}) + \binom{n}{2} \le n \cdot \mathcal{O}(\mathcal{F})$,
and when $n \ge 1$ both quantities are finite with
$W_{\mathrm{ord}}(\mathcal{F}) \le n \cdot \mathcal{O}(\mathcal{F}) - \binom{n}{2}$. -/
theorem wronskianOrder_add_choose_le_mul_maxOrder {K : Type*} [Field K] [CharZero K]
    {n : ℕ} (F : Submodule K K⟦X⟧) [Module.Finite K F] (hdim : Module.finrank K F = n) :
    wronskianOrder F + ↑(n.choose 2) ≤ ↑n * maxOrder F := by
  obtain ⟨g, hg_mem, _, _, hg_ne, hg_mono, hW_ord⟩ := exists_distinct_order_basis F hdim
  have hW := (wronskian_order_of_distinct_orders hg_ne hg_mono.injective).2
  have hle_choose : n.choose 2 ≤ ∑ j : Fin n, (g j).order.toNat :=
    choose_two_le_sum_of_injective (fun i j h ↦
      hg_mono.injective (by
        rw [← PowerSeries.coe_toNat_order (hg_ne i), ← PowerSeries.coe_toNat_order (hg_ne j), h]))
  rw [hW_ord, hW, ← Nat.cast_add, Nat.sub_add_cancel hle_choose, Nat.cast_sum]
  calc ∑ j : Fin n, ((g j).order.toNat : ℕ∞)
      = ∑ j : Fin n, (g j).order :=
        Finset.sum_congr rfl fun j _ ↦ PowerSeries.coe_toNat_order (hg_ne j)
    _ ≤ ∑ _j : Fin n, maxOrder F :=
        Finset.sum_le_sum fun j _ ↦ order_le_maxOrder (hg_mem j) (hg_ne j)
    _ = ↑n * maxOrder F := by simp

/-- Natural-number form of **Theorem 4 (`thm:lowbd_wronS`, `arxiv.tex:199-201`)**:
$W_{\mathrm{ord}}(\mathcal{F}) \le n \cdot \mathcal{O}(\mathcal{F}) - \binom{n}{2}$. -/
theorem wronskianOrder_le_mul_maxOrder_sub_choose {K : Type*} [Field K] [CharZero K]
    {n : ℕ} (F : Submodule K K⟦X⟧) [Module.Finite K F] (hdim : Module.finrank K F = n) :
    (wronskianOrder F).toNat ≤ n * (maxOrder F).toNat - n.choose 2 := by
  obtain ⟨g, hg_mem, _, hg_span, hg_ne, hg_mono, hW_ord⟩ := exists_distinct_order_basis F hdim
  have hW := (wronskian_order_of_distinct_orders hg_ne hg_mono.injective).2
  have hW_toNat : (wronskianOrder F).toNat = ∑ j : Fin n, (g j).order.toNat - n.choose 2 := by
    rw [hW_ord, hW, ENat.toNat_natCast]
  rw [hW_toNat]
  have hmax_fin : maxOrder F ≠ ⊤ := by
    have hbd : maxOrder F ≤ ↑(∑ j : Fin n, (g j).order.toNat) := by
      rw [maxOrder_le_iff]
      intro f hfF hf0
      rw [← hg_span, Submodule.mem_span_range_iff_exists_fun] at hfF
      obtain ⟨c, rfl⟩ := hfF
      have hc : ∃ j, c j ≠ 0 := by
        by_contra hall; push Not at hall; exact hf0 (by simp [hall])
      obtain ⟨j, _, hj⟩ := order_sum_smul_of_strictMono hg_ne hg_mono c hc
      rw [hj, ← PowerSeries.coe_toNat_order (hg_ne j)]
      exact_mod_cast (Finset.single_le_sum (f := fun j : Fin n ↦ (g j).order.toNat)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j))
    exact ne_top_of_le_ne_top (WithTop.coe_ne_top) hbd
  have hle : ∑ j : Fin n, (g j).order.toNat ≤ n * (maxOrder F).toNat := by
    have h1 : ∀ j : Fin n, (g j).order.toNat ≤ (maxOrder F).toNat := fun j ↦ by
      have hord := order_le_maxOrder (hg_mem j) (hg_ne j)
      rw [← PowerSeries.coe_toNat_order (hg_ne j), ← ENat.natCast_toNat hmax_fin] at hord
      exact_mod_cast hord
    calc ∑ j : Fin n, (g j).order.toNat
        ≤ ∑ _j : Fin n, (maxOrder F).toNat := Finset.sum_le_sum fun j _ ↦ h1 j
      _ = n * (maxOrder F).toNat := by simp
  omega

/-- **Theorem 3 (`thm:upbd_wronS`, `arxiv.tex:194-196`; Voorhoeve–Van der Poorten 1975,
Theorem 1)**: For every nonzero power series $f$ in an $n$-dimensional linear subspace
$\mathcal{F} \subseteq K\llbracket X \rrbracket$ ($\mathrm{char}(K) = 0$),
$\mathrm{ord}(f) \le W_{\mathrm{ord}}(\mathcal{F}) + n - 1$. -/
theorem order_le_wronskianOrder_add_sub_one {K : Type*} [Field K] [CharZero K]
    {n : ℕ} (F : Submodule K K⟦X⟧) [Module.Finite K F] (hdim : Module.finrank K F = n)
    {f : K⟦X⟧} (hf : f ∈ F) (hf0 : f ≠ 0) :
    f.order ≤ wronskianOrder F + ↑(n - 1) := by
  obtain ⟨g, _, _, hg_span, hg_ne, hg_mono, hW_ord⟩ := exists_distinct_order_basis F hdim
  have hW := (wronskian_order_of_distinct_orders hg_ne hg_mono.injective).2
  rw [← hg_span, Submodule.mem_span_range_iff_exists_fun] at hf
  obtain ⟨c, rfl⟩ := hf
  have hc : ∃ j, c j ≠ 0 := by
    by_contra hall; push Not at hall; exact hf0 (by simp [hall])
  obtain ⟨j₀, _, hj₀⟩ := order_sum_smul_of_strictMono hg_ne hg_mono c hc
  rw [hj₀, hW_ord, hW, ← PowerSeries.coe_toNat_order (hg_ne j₀), ← Nat.cast_add]
  have hd_inj : Function.Injective (fun j : Fin n ↦ (g j).order.toNat) := fun i j h ↦ by
    dsimp only at h
    exact hg_mono.injective (by
      rw [← PowerSeries.coe_toNat_order (hg_ne i), ← PowerSeries.coe_toNat_order (hg_ne j), h])
  have hcard : ((Finset.univ.erase j₀).image (fun j : Fin n ↦ (g j).order.toNat)).card = n - 1 := by
    rw [Finset.card_image_of_injective _ hd_inj, Finset.card_erase_of_mem (Finset.mem_univ j₀),
      Finset.card_fin]
  have hrest : (n - 1).choose 2 ≤ ∑ j ∈ Finset.univ.erase j₀, (g j).order.toNat := by
    have hsum : ∑ x ∈ (Finset.univ.erase j₀).image (fun j : Fin n ↦ (g j).order.toNat), x =
        ∑ j ∈ Finset.univ.erase j₀, (g j).order.toNat :=
      Finset.sum_image (fun _ _ _ _ h ↦ hd_inj h)
    calc (n - 1).choose 2
        = ((Finset.univ.erase j₀).image (fun j : Fin n ↦ (g j).order.toNat)).card.choose 2 := by
          rw [hcard]
      _ ≤ ∑ x ∈ (Finset.univ.erase j₀).image (fun j : Fin n ↦ (g j).order.toNat), x :=
          choose_two_le_finset_sum
      _ = ∑ j ∈ Finset.univ.erase j₀, (g j).order.toNat := hsum
  have hsplit : ∑ j : Fin n, (g j).order.toNat =
      (g j₀).order.toNat + ∑ j ∈ Finset.univ.erase j₀, (g j).order.toNat :=
    (Finset.add_sum_erase Finset.univ (fun j : Fin n ↦ (g j).order.toNat) (Finset.mem_univ j₀)).symm
  have hchoose_id : n.choose 2 = (n - 1).choose 2 + (n - 1) := by
    have hn : 1 ≤ n := Nat.pos_of_ne_zero (Fin.pos j₀ |>.ne')
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
    simp only [Nat.add_sub_cancel, Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
  norm_cast
  omega

/-- Subspace form of **Theorem 3 (`thm:upbd_wronS`, `arxiv.tex:194-196`)**: for any
$n$-dimensional linear subspace $\mathcal{F} \subseteq K\llbracket X \rrbracket$ with
$\mathrm{char}(K) = 0$,
$\mathcal{O}(\mathcal{F}) \le W_{\mathrm{ord}}(\mathcal{F}) + n - 1$. -/
theorem maxOrder_le_wronskianOrder_add_sub_one {K : Type*} [Field K] [CharZero K]
    {n : ℕ} (F : Submodule K K⟦X⟧) [Module.Finite K F] (hdim : Module.finrank K F = n) :
    maxOrder F ≤ wronskianOrder F + ↑(n - 1) :=
  maxOrder_le_iff.mpr fun _ hf hf0 ↦ order_le_wronskianOrder_add_sub_one F hdim hf hf0

/-! ### Tightness example (`arxiv.tex:299`) and non-vacuity witness -/

private lemma vandermondeDet_fin_val {K : Type*} [CommRing K] (n : ℕ) :
    vandermondeDet (fun j : Fin n ↦ (j.val : K)) = ∏ i : Fin n, ((i.val.factorial : ℕ) : K) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [vandermondeDet_eq_prod, Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
    have hIoi_last : Finset.Ioi (Fin.last n) = ∅ := by
      ext j
      simp [not_lt.mpr (Fin.le_last j)]
    rw [hIoi_last, Finset.prod_empty, mul_one]
    have hstep : ∀ i : Fin n,
        ∏ j ∈ Finset.Ioi i.castSucc, ((j.val : K) - (i.castSucc.val : K)) =
          (∏ j ∈ Finset.Ioi i, ((j.val : K) - (i.val : K))) * ((n : K) - (i.val : K)) := by
      intro i
      have hset : Finset.Ioi i.castSucc =
          insert (Fin.last n) ((Finset.Ioi i).map Fin.castSuccEmb) := by
        ext j
        simp only [Finset.mem_Ioi, Finset.mem_insert, Finset.mem_map, Fin.castSuccEmb_apply]
        refine Fin.lastCases ?_ (fun j' ↦ ?_) j
        · simp [Fin.castSucc_lt_last]
        · constructor
          · intro hlt
            exact Or.inr ⟨j', Fin.castSucc_lt_castSucc_iff.mp hlt, rfl⟩
          · rintro (habs | ⟨k, hk, hkj⟩)
            · exact absurd habs (Fin.castSucc_ne_last j')
            · rw [← Fin.castSucc_inj.mp hkj]; exact Fin.castSucc_lt_castSucc_iff.mpr hk
      have hnotmem : Fin.last n ∉ (Finset.Ioi i).map Fin.castSuccEmb := by
        simp
      rw [hset, Finset.prod_insert hnotmem, Finset.prod_map, mul_comm]
      simp
    simp_rw [hstep, Finset.prod_mul_distrib, ← vandermondeDet_eq_prod, ih]
    congr 1
    have hfac : ∏ i : Fin n, ((n : K) - (i.val : K)) = ((n.factorial : ℕ) : K) := by
      have hrev : ∏ i : Fin n, ((n : K) - (i.val : K)) = ∏ i : Fin n, ((i.val + 1 : ℕ) : K) := by
        let e : Fin n ≃ Fin n := Fin.revPerm
        rw [← Equiv.prod_comp e]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        simp only [e, Fin.revPerm_apply, Fin.val_rev]
        have hle : i.val + 1 ≤ n := i.isLt
        have hcast : ((n - (i.val + 1) : ℕ) : K) = (n : K) - ((i.val + 1 : ℕ) : K) :=
          Nat.cast_sub hle
        rw [hcast]
        push_cast
        ring
      rw [hrev]
      clear hrev ih hstep hIoi_last
      induction n with
      | zero => simp
      | succ m ihm =>
        rw [Fin.prod_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [ihm, Nat.factorial_succ]
        push_cast
        ring
    simpa [Fin.val_last] using hfac

/-- **Tightness example (`arxiv.tex:299`)**: For $\mathcal{G} = \mathrm{span}_K(1, x,
\dots, x^{n-1}) \subseteq K\llbracket X \rrbracket$ ($\mathrm{char}(K) = 0$, $n \ge 1$),
$W(1, x, \dots, x^{n-1}) = \prod_{i=0}^{n-1} i!$, $W_{\mathrm{ord}}(\mathcal{G}) = 0$, and
$\mathcal{O}(\mathcal{G}) = n - 1$, showing equality in Theorem 3 (`thm:upbd_wronS`). -/
theorem monomial_subspace_tightness {K : Type*} [Field K] [CharZero K] {n : ℕ} (hn : 1 ≤ n) :
    let g : Fin n → K⟦X⟧ := fun i ↦ X ^ i.val
    let G : Submodule K K⟦X⟧ := Submodule.span K (Set.range g)
    psWronskian g = PowerSeries.C (∏ i : Fin n, ((i.val.factorial : ℕ) : K)) ∧
      (∀ [Module.Finite K G], Module.finrank K G = n ∧
        wronskianOrder G = 0 ∧ maxOrder G = ↑(n - 1)) := by
  intro g G
  have hg_mono : ∀ i : Fin n, g i = PowerSeries.monomial i.val (1 : K) := fun i ↦ by
    simp [g, PowerSeries.monomial_eq_C_mul_X_pow]
  have hW : psWronskian g = PowerSeries.C (∏ i : Fin n, ((i.val.factorial : ℕ) : K)) := by
    have hfun : g = fun i : Fin n ↦ PowerSeries.monomial i.val (1 : K) := funext hg_mono
    rw [hfun, wronskian_monomials, sum_fin_val_eq_choose_two, Nat.sub_self,
      Finset.prod_const_one, mul_one, vandermondeDet_fin_val, PowerSeries.monomial_zero_eq_C_apply]
  have hprod_ne : (∏ i : Fin n, ((i.val.factorial : ℕ) : K)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i.val)
  have hW_ne : psWronskian g ≠ 0 := by
    rw [hW]
    intro h0
    exact hprod_ne (by simpa using congrArg PowerSeries.constantCoeff h0)
  have hg_li : LinearIndependent K g :=
    (PowerSeries.derivative (R := K)).linearIndependent_of_wronskian_ne_zero hW_ne
  refine ⟨hW, ?_⟩
  intro _
  have hdim : Module.finrank K G = n := by
    rw [finrank_span_eq_card hg_li, Fintype.card_fin]
  let hG_b : Module.Basis (Fin n) K G :=
    Module.Basis.span hg_li
  have hW_ord : wronskianOrder G = 0 := by
    rw [wronskianOrder_eq_of_basis hG_b]
    have hfun : (fun j : Fin n ↦ (hG_b j : K⟦X⟧)) = g := funext fun j ↦ by
      exact congrArg Subtype.val (Module.Basis.span_apply hg_li j)
    rw [hfun, hW, order_C_of_ne_zero hprod_ne]
  have hmax : maxOrder G = ↑(n - 1) := by
    apply le_antisymm
    · simpa [hW_ord] using maxOrder_le_wronskianOrder_add_sub_one G hdim
    · let lastIdx : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
      have hmem : g lastIdx ∈ G := Submodule.subset_span ⟨lastIdx, rfl⟩
      have hne : g lastIdx ≠ 0 := pow_ne_zero _ PowerSeries.X_ne_zero
      have hord : (g lastIdx).order = ↑(n - 1) := order_X_pow (n - 1)
      rw [← hord]
      exact order_le_maxOrder hmem hne
  exact ⟨hdim, hW_ord, hmax⟩

end Papers.arxiv_2304_13605

