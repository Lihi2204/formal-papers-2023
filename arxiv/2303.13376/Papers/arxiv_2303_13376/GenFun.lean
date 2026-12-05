module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yudhisthira Jamudulia, "Congruence
   properties on the parity of the numbers of $(a,b,m)$-copartitions of $n$", arXiv:2303.13376,
   https://arxiv.org/abs/2303.13376. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import Mathlib.RingTheory.MvPowerSeries.PiTopology
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Papers.arxiv_2303_13376.Basic
public import Papers.arxiv_2303_13376.Dissection

import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Trivariate and Univariate Generating Functions for $(a, b, m)$-Copartitions

Formalization of Theorem 1.2 (`\label{1.0}`, `main.tex` lines
`88-95`) and its $x = y = 1$ specialization (`\label{c1}`, lines `202-207` and
`271-276`) from Yudhisthira Jamudulia, *"Congruence properties on the parity of the numbers of
$(a,b,m)$-copartitions of $n$"* (`arXiv:2303.13376v1`), under standard Lean axioms. On line 92 of
`main.tex`, $cp_{a,b,m} x^s y^w q^n$ abbreviates $cp_{a,b,m}(w, s, n) x^s y^w q^n$, for positive
parameters $a, b, m \ge 1$ matching Definition 1.1.

## Main declarations

* `cpMvSeries`, `cpMvSeries_def`, `coeff_cpMvSeries`, `map_cpMvSeries`,
  `multipliable_cpMvSkyFactor`, `multipliable_cpMvGroundFactor`, `multipliable_cpMvNumerFactor`,
  `isUnit_cpMvDenom`, `cpMvDenom_ne_zero`, `algebraMap_cpMvDenom_ne_zero`, `cpMvSeries_mul_tprod`,
  `cpMvSeries_eq_mul_invOfUnit_tprod`, `cpMvSeries_eq_div_tprod`: Theorem 1.2.
* `cpSeries`, `cpSeries_def`, `coeff_cpSeries`, `map_cpSeries`, `cpSeries_mul_tprod`: univariate
  generating series in `R⟦X⟧` and its $x = y = 1$ product identity.
-/

public section

namespace Papers.arxiv_2303_13376

open scoped PowerSeries MvPowerSeries.WithPiTopology PowerSeries.WithPiTopology

/-! ### Trivariate and Univariate Copartition Generating Series -/

/-- Trivariate formal power series $\sum_{n, w, s \ge 0} cp_{a,b,m}(w, s, n) x^s y^w q^n$ in
`MvPowerSeries (Fin 3) R`, with `X 0` = $x$ (sky), `X 1` = $y$ (ground), and `X 2` = $q$ (size). -/
noncomputable def cpMvSeries (R : Type*) [CommRing R] (a b m : ℕ) : MvPowerSeries (Fin 3) R :=
  fun d ↦ (cpByParts a b m (d 1) (d 0) (d 2) : R)

/-- Unapplied definitional unfolding of `cpMvSeries`. -/
theorem cpMvSeries_def (R : Type*) [CommRing R] (a b m : ℕ) :
    cpMvSeries R a b m = fun d ↦ (cpByParts a b m (d 1) (d 0) (d 2) : R) := by rfl

/-- Coefficient extraction for `cpMvSeries` at multi-index `d : Fin 3 →₀ ℕ`. -/
@[simp, grind =] theorem coeff_cpMvSeries (R : Type*) [CommRing R] (a b m : ℕ) (d : Fin 3 →₀ ℕ) :
    MvPowerSeries.coeff d (cpMvSeries R a b m) = (cpByParts a b m (d 1) (d 0) (d 2) : R) := by rfl

/-- Ring homomorphisms commute with `cpMvSeries`. -/
theorem map_cpMvSeries {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (a b m : ℕ) :
    MvPowerSeries.map φ (cpMvSeries R a b m) = cpMvSeries S a b m := by ext d; simp

/-- Univariate formal power series $\sum_{n=0}^{\infty} cp_{a,b,m}(n) X^n$ in `R⟦X⟧`. -/
noncomputable def cpSeries (R : Type*) [CommRing R] (a b m : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (cp a b m n : R)

/-- Unapplied definitional unfolding of `cpSeries`. -/
theorem cpSeries_def (R : Type*) [CommRing R] (a b m : ℕ) :
    cpSeries R a b m = PowerSeries.mk fun n ↦ (cp a b m n : R) := by rfl

/-- Coefficient extraction for `cpSeries` at degree `n`. -/
@[simp, grind =] theorem coeff_cpSeries (R : Type*) [CommRing R] (a b m n : ℕ) :
    PowerSeries.coeff n (cpSeries R a b m) = (cp a b m n : R) := by exact PowerSeries.coeff_mk n _

/-- Ring homomorphisms commute with `cpSeries`. -/
theorem map_cpSeries {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (a b m : ℕ) :
    PowerSeries.map φ (cpSeries R a b m) = cpSeries S a b m := by ext n; simp

/-! ### Restricted Part Series and Symmetric Durfee-Rectangle Identity -/

private noncomputable def invPoch {A : Type*} [CommRing A] (Q : A⟦X⟧) (w : ℕ) : A⟦X⟧ :=
  PowerSeries.invOfUnit (∏ i ∈ Finset.range w, (1 - Q ^ (i + 1))) 1
private lemma prod_mul_invPoch {A : Type*} [CommRing A] {Q : A⟦X⟧}
    (hQ : PowerSeries.constantCoeff Q = 0) (w : ℕ) :
    (∏ i ∈ Finset.range w, (1 - Q ^ (i + 1))) * invPoch Q w = 1 :=
  PowerSeries.mul_invOfUnit _ 1
    (by rw [map_prod]; simpa using Finset.prod_eq_one fun _ _ ↦ by simp [hQ])
private lemma invPoch_succ_mul {A : Type*} [CommRing A] {Q : A⟦X⟧}
    (hQ : PowerSeries.constantCoeff Q = 0) (w : ℕ) :
    invPoch Q (w + 1) * (1 - Q ^ (w + 1)) = invPoch Q w := by
  calc invPoch Q (w + 1) * (1 - Q ^ (w + 1))
      = invPoch Q (w + 1) * (1 - Q ^ (w + 1)) *
          ((∏ i ∈ Finset.range w, (1 - Q ^ (i + 1))) * invPoch Q w) := by
        rw [prod_mul_invPoch hQ w, mul_one]
    _ = ((∏ i ∈ Finset.range (w + 1), (1 - Q ^ (i + 1))) * invPoch Q (w + 1)) * invPoch Q w := by
        rw [Finset.prod_range_succ]; ring
    _ = invPoch Q w := by rw [prod_mul_invPoch hQ (w + 1), one_mul]

private lemma restrictedPartSeries_eq (A : Type*) [CommRing A] {m : ℕ} (hm : 1 ≤ m) (a w : ℕ) :
    (PowerSeries.mk fun k ↦ (restrictedPartCount a m w k : A)) =
      (PowerSeries.X : A⟦X⟧) ^ (a * w) * invPoch ((PowerSeries.X : A⟦X⟧) ^ m) w := by
  set X_A : A⟦X⟧ := PowerSeries.X
  set pZero : ℕ → A⟦X⟧ := fun u ↦ PowerSeries.mk fun N ↦ (partCountZero u N : A)
  have hprod : ∀ u, (∏ i ∈ Finset.range u, (1 - X_A ^ (i + 1))) * pZero u = 1 := fun u ↦ by
    induction u with
    | zero => refine PowerSeries.ext fun N ↦ ?_; cases N <;> simp [pZero]
    | succ u ih =>
      have hstep : (1 - X_A ^ (u + 1)) * pZero (u + 1) = pZero u := PowerSeries.ext fun N ↦ by
        rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul']
        rcases N with _ | N
        · cases u <;> simp [pZero]
        · simp only [pZero, PowerSeries.coeff_mk, partCountZero_succ_succ,
            show N + 1 - (u + 1) = N - u by omega]; split_ifs <;> simp
      rw [Finset.prod_range_succ, mul_assoc, hstep, ih]
  have hm0 : m ≠ 0 := by omega
  have hmul := congrArg (PowerSeries.expand m hm0) (hprod w)
  simp only [X_A, map_mul, map_prod, map_sub, map_one, map_pow, PowerSeries.expand_X] at hmul
  have hexp : PowerSeries.expand m hm0 (pZero w) = invPoch (X_A ^ m) w := by
    calc PowerSeries.expand m hm0 (pZero w) = invPoch (X_A ^ m) w *
          ((∏ i ∈ Finset.range w, (1 - (X_A ^ m) ^ (i + 1))) *
            PowerSeries.expand m hm0 (pZero w)) := by
          rw [← mul_assoc, mul_comm (invPoch _ w), prod_mul_invPoch (by simp [X_A, hm0]) w, one_mul]
      _ = invPoch (X_A ^ m) w := by rw [hmul, mul_one]
  rw [← hexp]; refine PowerSeries.ext fun k ↦ ?_
  rw [PowerSeries.coeff_mk, restrictedPartCount_eq_partCountZero a m w k hm,
    PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_expand]
  simp only [pZero, PowerSeries.coeff_mk, Nat.dvd_iff_mod_eq_zero]; split_ifs <;> simp_all

private lemma cpByPartsSeries_eq (A : Type*) [CommRing A] {a b m : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hm : 1 ≤ m) (w s : ℕ) :
    (PowerSeries.mk fun n ↦ (cpByParts a b m w s n : A)) =
      (PowerSeries.X : A⟦X⟧) ^ (m * w * s + a * w + b * s) *
        invPoch ((PowerSeries.X : A⟦X⟧) ^ m) w * invPoch ((PowerSeries.X : A⟦X⟧) ^ m) s := by
  set X_A : A⟦X⟧ := PowerSeries.X
  have hrw : X_A ^ (m * w * s + a * w + b * s) * invPoch (X_A ^ m) w * invPoch (X_A ^ m) s =
      X_A ^ (m * w * s) * ((X_A ^ (a * w) * invPoch (X_A ^ m) w) *
        (X_A ^ (b * s) * invPoch (X_A ^ m) s)) := by rw [pow_add, pow_add]; ring
  rw [hrw, ← restrictedPartSeries_eq A hm a w, ← restrictedPartSeries_eq A hm b s]
  refine PowerSeries.ext fun n ↦ ?_
  rw [PowerSeries.coeff_mk, cpByParts_eq_sum_mul a b m w s n hm, PowerSeries.coeff_X_pow_mul']
  by_cases hlt : n < m * w * s
  · simp [hlt, show ¬ m * w * s ≤ n by omega]
  · simp only [show ¬ ((a = 0 ∧ s = 0) ∨ (b = 0 ∧ w = 0) ∨ n < m * w * s) by omega,
      show m * w * s ≤ n by omega, ↓reduceIte, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, PowerSeries.coeff_mk, Nat.cast_sum,
      Nat.cast_mul]

private lemma coeff_eq_of_X_pow_dvd_sub {A : Type*} [CommRing A] {f g : A⟦X⟧} {n : ℕ}
    (h : (PowerSeries.X : A⟦X⟧) ^ (n + 1) ∣ f - g) :
    PowerSeries.coeff n f = PowerSeries.coeff n g :=
  sub_eq_zero.mp (by simpa using PowerSeries.X_pow_dvd_iff.mp h n (Nat.lt_succ_self n))
private noncomputable def durfeeTerm {A : Type*} [CommRing A] (Q U V : A⟦X⟧) (w s : ℕ) : A⟦X⟧ :=
  U ^ s * V ^ w * Q ^ (w * s) * invPoch Q w * invPoch Q s
private lemma dvd_durfeeTerm {A : Type*} [CommRing A] {D Q U V : A⟦X⟧} {w s : ℕ}
    (h : D ∣ U ^ s ∨ D ∣ V ^ w) : D ∣ durfeeTerm Q U V w s :=
  dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (h.elim (fun hu ↦ dvd_mul_of_dvd_left hu _) (fun hv ↦ dvd_mul_of_dvd_right hv _)) _) _) _
private noncomputable def durfeeSeries {A : Type*} [CommRing A] (Q U V : A⟦X⟧) : A⟦X⟧ :=
  PowerSeries.mk fun n ↦ PowerSeries.coeff n
    (∑ w ∈ Finset.range (n + 1), ∑ s ∈ Finset.range (n + 1), durfeeTerm Q U V w s)
private lemma durfeeSeries_symm {A : Type*} [CommRing A] (Q U V : A⟦X⟧) :
    durfeeSeries Q U V = durfeeSeries Q V U := PowerSeries.ext fun n ↦ by
  rw [durfeeSeries, durfeeSeries, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  refine congrArg (PowerSeries.coeff n) ?_; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun s _ ↦ by
    simp only [durfeeTerm, Nat.mul_comm s w]; ring
private lemma X_pow_dvd_durfeeSeries_sub {A : Type*} [CommRing A] (Q : A⟦X⟧) {U V : A⟦X⟧}
    (hU : PowerSeries.constantCoeff U = 0) (hV : PowerSeries.constantCoeff V = 0) {n M K : ℕ}
    (hnM : n < M) (hnK : n < K) : (PowerSeries.X : A⟦X⟧) ^ (n + 1) ∣
      durfeeSeries Q U V - ∑ w ∈ Finset.range M, ∑ s ∈ Finset.range K, durfeeTerm Q U V w s := by
  have hXU : (PowerSeries.X : A⟦X⟧) ∣ U := PowerSeries.X_dvd_iff.mpr hU
  have hXV : (PowerSeries.X : A⟦X⟧) ∣ V := PowerSeries.X_dvd_iff.mpr hV
  rw [PowerSeries.X_pow_dvd_iff]; intro k hk
  rw [map_sub, durfeeSeries, PowerSeries.coeff_mk, ← Finset.sum_product', ← Finset.sum_product',
    map_sum (PowerSeries.coeff (R := A) k), map_sum (PowerSeries.coeff (R := A) k), sub_eq_zero]
  refine Finset.sum_subset (Finset.product_subset_product (Finset.range_mono (by omega))
    (Finset.range_mono (by omega))) fun p _ hp ↦ ?_
  simp only [Finset.mem_product, Finset.mem_range, not_and_or, not_lt] at hp
  exact PowerSeries.X_pow_dvd_iff.mp (dvd_durfeeTerm (hp.elim
    (fun hw ↦ Or.inr ((pow_dvd_pow _ hw).trans (pow_dvd_pow_of_dvd hXV _)))
    (fun hs ↦ Or.inl ((pow_dvd_pow _ hs).trans (pow_dvd_pow_of_dvd hXU _))))) k (Nat.lt_succ_self k)
private lemma durfeeSeries_sub_mul_Q {A : Type*} [CommRing A] {Q U V : A⟦X⟧}
    (hQ : PowerSeries.constantCoeff Q = 0) (hU : PowerSeries.constantCoeff U = 0)
    (hV : PowerSeries.constantCoeff V = 0) :
    durfeeSeries Q U V - durfeeSeries Q (U * Q) V = U * durfeeSeries Q U (V * Q) := by
  refine PowerSeries.ext fun n ↦ coeff_eq_of_X_pow_dvd_sub ?_
  have hd1 := X_pow_dvd_durfeeSeries_sub Q hU hV (Nat.lt_succ_self n) (by omega : n < n + 2)
  have hd2 := X_pow_dvd_durfeeSeries_sub Q (U := U * Q) (by simp [hU]) hV
    (Nat.lt_succ_self n) (by omega : n < n + 2)
  have hd3 := X_pow_dvd_durfeeSeries_sub Q hU (V := V * Q) (by simp [hV])
    (Nat.lt_succ_self n) (Nat.lt_succ_self n)
  set S₁ := ∑ w ∈ Finset.range (n + 1), ∑ s ∈ Finset.range (n + 2), durfeeTerm Q U V w s
  set S₂ := ∑ w ∈ Finset.range (n + 1), ∑ s ∈ Finset.range (n + 2), durfeeTerm Q (U * Q) V w s
  set S₃ := ∑ w ∈ Finset.range (n + 1), ∑ s ∈ Finset.range (n + 1), durfeeTerm Q U (V * Q) w s
  have hsum : S₁ - S₂ = U * S₃ := by
    simp only [S₁, S₂, S₃, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [Finset.sum_range_succ' _ (n + 1),
      show durfeeTerm Q U V w 0 = durfeeTerm Q (U * Q) V w 0 by simp [durfeeTerm], sub_self,
      add_zero]; refine Finset.sum_congr rfl fun s _ ↦ ?_
    calc durfeeTerm Q U V w (s + 1) - durfeeTerm Q (U * Q) V w (s + 1)
        = U ^ (s + 1) * V ^ w * Q ^ (w * (s + 1)) * invPoch Q w *
            (invPoch Q (s + 1) * (1 - Q ^ (s + 1))) := by simp only [durfeeTerm, mul_pow]; ring
      _ = U * durfeeTerm Q U (V * Q) w s := by
          rw [invPoch_succ_mul hQ s]
          simp only [durfeeTerm, pow_succ, mul_add, mul_one, pow_add, mul_pow]; ring
  rw [show durfeeSeries Q U V - durfeeSeries Q (U * Q) V - U * durfeeSeries Q U (V * Q) =
      (durfeeSeries Q U V - S₁) - (durfeeSeries Q (U * Q) V - S₂) -
        U * (durfeeSeries Q U (V * Q) - S₃) + (S₁ - S₂ - U * S₃) by ring, hsum, sub_self, add_zero]
  exact dvd_sub (dvd_sub hd1 hd2) (dvd_mul_of_dvd_right hd3 U)
private lemma prod_mul_durfeeSeries {A : Type*} [CommRing A] {Q U V : A⟦X⟧}
    (hQ : PowerSeries.constantCoeff Q = 0) (hU : PowerSeries.constantCoeff U = 0)
    (hV : PowerSeries.constantCoeff V = 0) (N : ℕ) :
    (∏ i ∈ Finset.range N, (1 - U * Q ^ i)) * durfeeSeries Q U V =
      (∏ i ∈ Finset.range N, (1 - U * V * Q ^ i)) * durfeeSeries Q (U * Q ^ N) V := by
  have hone : ∀ W : A⟦X⟧, PowerSeries.constantCoeff W = 0 →
      (1 - W) * durfeeSeries Q W V = (1 - W * V) * durfeeSeries Q (W * Q) V := fun W hW ↦ by
    have h1 := durfeeSeries_sub_mul_Q hQ hW hV; have h2 := durfeeSeries_sub_mul_Q hQ hV hW
    rw [durfeeSeries_symm Q V W, durfeeSeries_symm Q (V * Q) W, durfeeSeries_symm Q V (W * Q)] at h2
    calc (1 - W) * durfeeSeries Q W V = durfeeSeries Q W V - W * durfeeSeries Q W (V * Q) -
          W * (durfeeSeries Q W V - durfeeSeries Q W (V * Q)) := by ring
      _ = (1 - W * V) * durfeeSeries Q (W * Q) V := by rw [h2, ← h1]; ring
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ, pow_succ, ← mul_assoc U (Q ^ N) Q]
    calc ((∏ i ∈ Finset.range N, (1 - U * Q ^ i)) * (1 - U * Q ^ N)) * durfeeSeries Q U V
        = (∏ i ∈ Finset.range N, (1 - U * V * Q ^ i)) *
            ((1 - U * Q ^ N) * durfeeSeries Q (U * Q ^ N) V) := by
          rw [mul_right_comm _ (1 - U * Q ^ N), ih]; ring
      _ = _ := by
          rw [hone (U * Q ^ N) (by simp [hU]), show U * Q ^ N * V = U * V * Q ^ N by ring]; ring
private noncomputable def pochInfSeries {A : Type*} [CommRing A] (W Q : A⟦X⟧) : A⟦X⟧ :=
  PowerSeries.mk fun n ↦ PowerSeries.coeff n (∏ i ∈ Finset.range (n + 1), (1 - W * Q ^ i))
private lemma X_pow_dvd_pochInfSeries_sub {A : Type*} [CommRing A] (W : A⟦X⟧) {Q : A⟦X⟧}
    (hQ : PowerSeries.constantCoeff Q = 0) {n M : ℕ} (hnM : n < M) :
    (PowerSeries.X : A⟦X⟧) ^ (n + 1) ∣
      pochInfSeries W Q - ∏ i ∈ Finset.range M, (1 - W * Q ^ i) := by
  have hXQ : (PowerSeries.X : A⟦X⟧) ∣ Q := PowerSeries.X_dvd_iff.mpr hQ
  rw [PowerSeries.X_pow_dvd_iff]; intro k hk
  rw [map_sub, pochInfSeries, PowerSeries.coeff_mk, sub_eq_zero]
  refine (PowerSeries.coeff_prod_eq_coeff_prod_of_X_pow_dvd_sub_one
    (Finset.range_mono (by omega : k + 1 ≤ M)) fun i hi ↦ ?_).symm
  rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hi; rw [sub_sub_cancel_left]
  exact dvd_neg.mpr (dvd_mul_of_dvd_right
    ((pow_dvd_pow _ (by omega : k + 1 ≤ i)).trans (pow_dvd_pow_of_dvd hXQ i)) W)

private lemma pochInfSeries_mul_durfeeSeries {A : Type*} [CommRing A] {Q U V : A⟦X⟧}
    (hQ : PowerSeries.constantCoeff Q = 0) (hU : PowerSeries.constantCoeff U = 0)
    (hV : PowerSeries.constantCoeff V = 0) :
    pochInfSeries U Q * durfeeSeries Q U V = pochInfSeries (U * V) Q * durfeeSeries Q 0 V := by
  refine PowerSeries.ext fun n ↦ coeff_eq_of_X_pow_dvd_sub ?_
  have hXQ : (PowerSeries.X : A⟦X⟧) ∣ Q := PowerSeries.X_dvd_iff.mpr hQ
  have hd1 := X_pow_dvd_pochInfSeries_sub U hQ (Nat.lt_succ_self n)
  have hd2 := X_pow_dvd_pochInfSeries_sub (U * V) hQ (Nat.lt_succ_self n)
  have hd3 := X_pow_dvd_durfeeSeries_sub Q (U := U * Q ^ (n + 1)) (by simp [hU]) hV
    (Nat.lt_succ_self n) (Nat.lt_succ_self n)
  have hd4 := X_pow_dvd_durfeeSeries_sub Q (U := 0) (by simp) hV (Nat.lt_succ_self n)
    (Nat.lt_succ_self n)
  have hd5 : (PowerSeries.X : A⟦X⟧) ^ (n + 1) ∣
      (∑ w ∈ Finset.range (n + 1), ∑ s ∈ Finset.range (n + 1), durfeeTerm Q (U * Q ^ (n + 1)) V w s)
        - ∑ w ∈ Finset.range (n + 1), ∑ s ∈ Finset.range (n + 1), durfeeTerm Q 0 V w s := by
    rw [← Finset.sum_sub_distrib]; refine Finset.dvd_sum fun w _ ↦ ?_
    rw [Finset.sum_range_succ' _ n, Finset.sum_range_succ' _ n,
      show durfeeTerm Q (U * Q ^ (n + 1)) V w 0 = durfeeTerm Q 0 V w 0 by simp [durfeeTerm],
      add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]; refine Finset.dvd_sum fun s _ ↦ ?_
    rw [show durfeeTerm Q 0 V w (s + 1) = 0 by simp [durfeeTerm], sub_zero]
    exact dvd_durfeeTerm (Or.inl (by
      rw [pow_succ' (U * Q ^ (n + 1)) s]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hXQ (n + 1)) U) _))
  have hd_tail : (PowerSeries.X : A⟦X⟧) ^ (n + 1) ∣
      durfeeSeries Q (U * Q ^ (n + 1)) V - durfeeSeries Q 0 V := by
    simpa only [sub_add_sub_cancel, sub_sub_sub_cancel_right] using dvd_sub (dvd_add hd3 hd5) hd4
  set P₁ := ∏ i ∈ Finset.range (n + 1), (1 - U * Q ^ i)
  set P₂ := ∏ i ∈ Finset.range (n + 1), (1 - U * V * Q ^ i)
  rw [show pochInfSeries U Q * durfeeSeries Q U V - pochInfSeries (U * V) Q * durfeeSeries Q 0 V =
      (pochInfSeries U Q - P₁) * durfeeSeries Q U V +
        (P₁ * durfeeSeries Q U V - P₂ * durfeeSeries Q (U * Q ^ (n + 1)) V) +
        P₂ * (durfeeSeries Q (U * Q ^ (n + 1)) V - durfeeSeries Q 0 V) -
        (pochInfSeries (U * V) Q - P₂) * durfeeSeries Q 0 V by ring,
    prod_mul_durfeeSeries hQ hU hV (n + 1), sub_self, add_zero]
  exact dvd_sub (dvd_add (dvd_mul_of_dvd_left hd1 _) (dvd_mul_of_dvd_right hd_tail _))
    (dvd_mul_of_dvd_left hd2 _)
private lemma durfeeSeries_mul_pochInfSeries {A : Type*} [CommRing A] {Q U V : A⟦X⟧}
    (hQ : PowerSeries.constantCoeff Q = 0) (hU : PowerSeries.constantCoeff U = 0)
    (hV : PowerSeries.constantCoeff V = 0) :
    durfeeSeries Q U V * (pochInfSeries U Q * pochInfSeries V Q) = pochInfSeries (U * V) Q := by
  have hinv0 : invPoch Q 0 = 1 := by simpa using prod_mul_invPoch hQ 0
  have h00 : durfeeSeries Q 0 0 = 1 := PowerSeries.ext fun n ↦ by
    rw [durfeeSeries, PowerSeries.coeff_mk, Finset.sum_range_succ' _ n, Finset.sum_range_succ' _ n]
    simp [durfeeTerm, hinv0]
  have hp0 : pochInfSeries (0 : A⟦X⟧) Q = 1 := PowerSeries.ext fun n ↦ by simp [pochInfSeries]
  have heuler := pochInfSeries_mul_durfeeSeries hQ hV (V := 0) (by simp)
  rw [mul_zero, hp0, h00, mul_one] at heuler
  calc durfeeSeries Q U V * (pochInfSeries U Q * pochInfSeries V Q)
      = pochInfSeries (U * V) Q * (pochInfSeries V Q * durfeeSeries Q V 0) := by
        rw [show durfeeSeries Q U V * (pochInfSeries U Q * pochInfSeries V Q) =
          (pochInfSeries U Q * durfeeSeries Q U V) * pochInfSeries V Q by ring,
          pochInfSeries_mul_durfeeSeries hQ hU hV, durfeeSeries_symm Q 0 V]; ring
    _ = pochInfSeries (U * V) Q := by rw [heuler, mul_one]

/-! ### Multivariate Infinite Products and Trivariate Generating Function -/

private noncomputable def mvPochLim {R : Type*} [CommRing R] (u : MvPowerSeries (Fin 3) R)
    (m : ℕ) : MvPowerSeries (Fin 3) R := fun d ↦
  MvPowerSeries.coeff d (∏ k ∈ Finset.range (d 2 + 1), (1 - u * (MvPowerSeries.X 2 ^ m) ^ k))
private lemma hasProd_mvPochLim {R : Type*} [CommRing R] [TopologicalSpace R]
    (u : MvPowerSeries (Fin 3) R) {m : ℕ} (hm : 1 ≤ m) :
    HasProd (fun k : ℕ ↦ 1 - u * (MvPowerSeries.X 2 ^ m) ^ k) (mvPochLim u m) := by
  classical rw [HasProd, MvPowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]; intro d
  have hkill : ∀ (t : Finset ℕ) (f : MvPowerSeries (Fin 3) R), (∀ k ∈ t, d 2 < m * k) →
      MvPowerSeries.coeff d ((∏ k ∈ t, (1 - u * (MvPowerSeries.X 2 ^ m) ^ k)) * f) =
        MvPowerSeries.coeff d f := fun t ↦ by
    induction t using Finset.induction_on with
    | empty => simp
    | insert k t hk ih =>
      intro f ht; rw [Finset.prod_insert hk, mul_assoc, sub_mul, one_mul, map_sub,
        ih f fun i hi ↦ ht i (Finset.mem_insert_of_mem hi)]
      have hdvd : (MvPowerSeries.X 2 : MvPowerSeries (Fin 3) R) ^ (m * k) ∣ u *
          (MvPowerSeries.X 2 ^ m) ^ k * ((∏ x ∈ t, (1 - u * (MvPowerSeries.X 2 ^ m) ^ x)) * f) := by
        rw [← pow_mul]; exact dvd_mul_of_dvd_left (dvd_mul_left _ u) _
      rw [MvPowerSeries.X_pow_dvd_iff.mp hdvd d (ht k (Finset.mem_insert_self k t)), sub_zero]
  refine tendsto_atTop_of_eventually_const (i₀ := Finset.range (d 2 + 1)) fun s hs ↦ ?_
  rw [← Finset.prod_sdiff hs]; refine hkill _ _ fun k hk ↦ ?_
  rw [Finset.mem_sdiff, Finset.mem_range] at hk
  exact lt_of_lt_of_le (Nat.lt_succ_self (d 2))
    (le_trans (Nat.le_of_not_lt hk.2) (Nat.le_mul_of_pos_left k hm))
private lemma constantCoeff_tprod_mvPoch {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    {u : MvPowerSeries (Fin 3) R} (hu : MvPowerSeries.constantCoeff u = 0) {m : ℕ} (hm : 1 ≤ m) :
    MvPowerSeries.constantCoeff (∏' k : ℕ, (1 - u * (MvPowerSeries.X 2 ^ m) ^ k)) = 1 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, (hasProd_mvPochLim u hm).tprod_eq]
  change MvPowerSeries.coeff 0 (∏ k ∈ Finset.range 1, (1 - u * (MvPowerSeries.X 2 ^ m) ^ k)) = 1
  simp [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hu]

/-- Multipliability of $(x q^b; q^m)_\infty$ in `MvPowerSeries (Fin 3) R` for $1 \le m$. -/
theorem multipliable_cpMvSkyFactor (R : Type*) [CommRing R] [TopologicalSpace R]
    (b : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    Multipliable fun k : ℕ ↦ 1 - (MvPowerSeries.X 0 : MvPowerSeries (Fin 3) R) *
      MvPowerSeries.X 2 ^ b * (MvPowerSeries.X 2 ^ m) ^ k := (hasProd_mvPochLim _ hm).multipliable

/-- Multipliability of $(y q^a; q^m)_\infty$ in `MvPowerSeries (Fin 3) R` for $1 \le m$. -/
theorem multipliable_cpMvGroundFactor (R : Type*) [CommRing R] [TopologicalSpace R]
    (a : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    Multipliable fun k : ℕ ↦ 1 - (MvPowerSeries.X 1 : MvPowerSeries (Fin 3) R) *
      MvPowerSeries.X 2 ^ a * (MvPowerSeries.X 2 ^ m) ^ k := (hasProd_mvPochLim _ hm).multipliable

/-- Multipliability of $(x y q^{a+b}; q^m)_\infty$ in `MvPowerSeries (Fin 3) R` for $1 \le m$. -/
theorem multipliable_cpMvNumerFactor (R : Type*) [CommRing R] [TopologicalSpace R]
    (a b : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    Multipliable fun k : ℕ ↦ 1 - (MvPowerSeries.X 0 : MvPowerSeries (Fin 3) R) *
      MvPowerSeries.X 1 * MvPowerSeries.X 2 ^ (a + b) * (MvPowerSeries.X 2 ^ m) ^ k :=
  (hasProd_mvPochLim _ hm).multipliable

/-- The denominator $(x q^b; q^m)_\infty (y q^a; q^m)_\infty$ is a unit for $1 \le m$. -/
theorem isUnit_cpMvDenom (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R]
    (a b : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    IsUnit ((∏' k : ℕ, (1 - (MvPowerSeries.X 0 : MvPowerSeries (Fin 3) R) *
        MvPowerSeries.X 2 ^ b * (MvPowerSeries.X 2 ^ m) ^ k)) *
      (∏' k : ℕ, (1 - (MvPowerSeries.X 1 : MvPowerSeries (Fin 3) R) * MvPowerSeries.X 2 ^ a *
        (MvPowerSeries.X 2 ^ m) ^ k))) := by
  rw [MvPowerSeries.isUnit_iff_constantCoeff, map_mul, constantCoeff_tprod_mvPoch (by simp) hm,
    constantCoeff_tprod_mvPoch (by simp) hm, mul_one]; exact isUnit_one

/-- Over any nontrivial Hausdorff commutative ring, $(x q^b; q^m)_\infty (y q^a; q^m)_\infty \ne 0$
in `MvPowerSeries (Fin 3) R` for $1 \le m$. -/
theorem cpMvDenom_ne_zero (R : Type*) [CommRing R] [Nontrivial R] [TopologicalSpace R] [T2Space R]
    (a b : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    (∏' k : ℕ, (1 - (MvPowerSeries.X 0 : MvPowerSeries (Fin 3) R) * MvPowerSeries.X 2 ^ b *
        (MvPowerSeries.X 2 ^ m) ^ k)) *
     (∏' k : ℕ, (1 - (MvPowerSeries.X 1 : MvPowerSeries (Fin 3) R) * MvPowerSeries.X 2 ^ a *
        (MvPowerSeries.X 2 ^ m) ^ k)) ≠ 0 := (isUnit_cpMvDenom R a b hm).ne_zero

private noncomputable def proj2 (d : Fin 3 →₀ ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 (d 0) + Finsupp.single 1 (d 1)
private noncomputable def lift3 (n : ℕ) (e : Fin 2 →₀ ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.single 0 (e 0) + Finsupp.single 1 (e 1) + Finsupp.single 2 n
@[simp] private lemma lift3_two (n : ℕ) (e : Fin 2 →₀ ℕ) : lift3 n e 2 = n := by simp [lift3]
@[simp] private lemma proj2_lift3 (n : ℕ) (e : Fin 2 →₀ ℕ) : proj2 (lift3 n e) = e := by
  ext i; fin_cases i <;> simp [proj2, lift3]
private lemma lift3_proj2 (d : Fin 3 →₀ ℕ) : lift3 (d 2) (proj2 d) = d := by
  ext i; fin_cases i <;> simp [proj2, lift3]
private lemma coeff_ite_monomial_proj2 {R : Type*} [CommRing R] (n : ℕ) (e : Fin 2 →₀ ℕ)
    (d : Fin 3 →₀ ℕ) :
    (if d 2 = n then MvPolynomial.monomial e (1 : R) else 0).coeff (proj2 d) =
      if d = lift3 n e then 1 else 0 := by
  by_cases hd : d = lift3 n e
  · subst hd; simp
  · simp only [hd, ↓reduceIte]; split_ifs with h2
    · rw [MvPolynomial.coeff_monomial]; exact ite_eq_right_iff.mpr fun he ↦
        (hd (by rw [← lift3_proj2 d, h2, he])).elim
    · simp
private noncomputable def bivToMvFun {R : Type*} [CommRing R]
    (g : (MvPolynomial (Fin 2) R)⟦X⟧) : MvPowerSeries (Fin 3) R :=
  fun d ↦ (PowerSeries.coeff (d 2) g).coeff (proj2 d)
@[simp] private lemma coeff_bivToMvFun {R : Type*} [CommRing R]
    (g : (MvPolynomial (Fin 2) R)⟦X⟧) (d : Fin 3 →₀ ℕ) :
    MvPowerSeries.coeff d (bivToMvFun g) = (PowerSeries.coeff (d 2) g).coeff (proj2 d) := rfl
private noncomputable def bivToMv (R : Type*) [CommRing R] :
    (MvPolynomial (Fin 2) R)⟦X⟧ →+* MvPowerSeries (Fin 3) R where
  toFun := bivToMvFun
  map_zero' := by ext d; simp
  map_one' := by
    ext d; rw [coeff_bivToMvFun, MvPowerSeries.coeff_one, PowerSeries.coeff_one,
      ← map_one MvPolynomial.C, MvPolynomial.C_apply, coeff_ite_monomial_proj2]; simp [lift3]
  map_add' _ _ := by ext d; simp
  map_mul' f g := by
    classical
    ext d; simp only [coeff_bivToMvFun, MvPowerSeries.coeff_mul, PowerSeries.coeff_mul,
      MvPolynomial.coeff_sum, MvPolynomial.coeff_mul, Finset.sum_sigma']
    refine Finset.sum_nbij' (fun p ↦ (lift3 p.1.1 p.2.1, lift3 p.1.2 p.2.2))
      (fun r ↦ ⟨(r.1 2, r.2 2), (proj2 r.1, proj2 r.2)⟩) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨⟨n₁, n₂⟩, ⟨e₁, e₂⟩⟩ hp; simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hp ⊢
      rw [← lift3_proj2 d, ← hp.1, ← hp.2]; ext i; fin_cases i <;> simp [lift3]
    · rintro ⟨r₁, r₂⟩ hr; simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hr ⊢
      exact ⟨by rw [← hr]; simp, by rw [← hr]; ext i; fin_cases i <;> simp [proj2]⟩
    · rintro ⟨⟨_, _⟩, ⟨_, _⟩⟩ _; simp
    · rintro ⟨_, _⟩ _; simp [lift3_proj2]
    · rintro ⟨⟨_, _⟩, ⟨_, _⟩⟩ _; simp
private lemma bivToMv_X (R : Type*) [CommRing R] :
    bivToMv R PowerSeries.X = MvPowerSeries.X 2 := by
  ext d; change MvPowerSeries.coeff d (bivToMvFun PowerSeries.X) = _
  rw [coeff_bivToMvFun, PowerSeries.coeff_X, MvPowerSeries.coeff_X, ← map_one MvPolynomial.C,
    MvPolynomial.C_apply, coeff_ite_monomial_proj2]; simp [lift3]
private lemma bivToMv_C_X (R : Type*) [CommRing R] (j : Fin 2) :
    bivToMv R (PowerSeries.C (MvPolynomial.X j)) = MvPowerSeries.X j.castSucc := by
  have hj : lift3 0 (Finsupp.single j 1) = Finsupp.single j.castSucc 1 := by
    fin_cases j <;> (ext i; fin_cases i <;> simp [lift3])
  ext d; change MvPowerSeries.coeff d (bivToMvFun (PowerSeries.C (MvPolynomial.X j))) = _
  rw [coeff_bivToMvFun, PowerSeries.coeff_C, MvPowerSeries.coeff_X, ← pow_one (MvPolynomial.X j),
    MvPolynomial.X_pow_eq_monomial, coeff_ite_monomial_proj2, hj]

private lemma bivToMv_durfeeSeries (R : Type*) [CommRing R] {a b m : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hm : 1 ≤ m) :
    bivToMv R (durfeeSeries ((PowerSeries.X : (MvPolynomial (Fin 2) R)⟦X⟧) ^ m)
      (PowerSeries.C (MvPolynomial.X 0) * PowerSeries.X ^ b)
      (PowerSeries.C (MvPolynomial.X 1) * PowerSeries.X ^ a)) = cpMvSeries R a b m := by
  let A := MvPolynomial (Fin 2) R
  set U : A⟦X⟧ := PowerSeries.C (MvPolynomial.X 0) * PowerSeries.X ^ b
  set V : A⟦X⟧ := PowerSeries.C (MvPolynomial.X 1) * PowerSeries.X ^ a
  set Q : A⟦X⟧ := PowerSeries.X ^ m
  ext d; change (PowerSeries.coeff (d 2) (durfeeSeries Q U V)).coeff (proj2 d) = _
  rw [durfeeSeries, PowerSeries.coeff_mk, coeff_cpMvSeries, map_sum, MvPolynomial.coeff_sum]
  have hterm : ∀ w : ℕ, ((PowerSeries.coeff (d 2))
      (∑ x ∈ Finset.range (d 2 + 1), durfeeTerm Q U V w x)).coeff (proj2 d) =
      ∑ s ∈ Finset.range (d 2 + 1), if Finsupp.single 0 s + Finsupp.single 1 w = proj2 d
        then (cpByParts a b m w s (d 2) : R) else 0 := fun w ↦ by
    rw [map_sum, MvPolynomial.coeff_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
    have ht : durfeeTerm Q U V w s = PowerSeries.C (MvPolynomial.X 0 ^ s * MvPolynomial.X 1 ^ w) *
        PowerSeries.mk fun k ↦ (cpByParts a b m w s k : A) := by
      rw [cpByPartsSeries_eq A ha hb hm w s]
      simp only [durfeeTerm, U, V, Q, mul_pow, ← pow_mul, ← map_pow, map_mul, pow_add]; ring
    have hmon : MvPolynomial.X 0 ^ s * MvPolynomial.X 1 ^ w * (cpByParts a b m w s (d 2) : A) =
        MvPolynomial.monomial (Finsupp.single 0 s + Finsupp.single 1 w)
          (cpByParts a b m w s (d 2) : R) := by
      change _ * _ * MvPolynomial.C (cpByParts a b m w s (d 2) : R) = _
      rw [MvPolynomial.C_apply, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial, add_zero, mul_one,
        one_mul]
    rw [ht, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, hmon, MvPolynomial.coeff_monomial]
  simp_rw [hterm]; by_cases hle : d 1 ≤ d 2 ∧ d 0 ≤ d 2
  · rw [Finset.sum_eq_single (d 1)]
    · rw [Finset.sum_eq_single (d 0)]
      · simp [proj2]
      · exact fun s _ hs ↦ ite_eq_right_iff.mpr fun heq ↦
          (hs (by simpa [proj2] using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) heq)).elim
      · exact fun hnot ↦ (hnot (Finset.mem_range.mpr (by omega))).elim
    · exact fun w _ hw ↦ Finset.sum_eq_zero fun s _ ↦ ite_eq_right_iff.mpr fun heq ↦
        (hw (by simpa [proj2] using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) heq)).elim
    · exact fun hnot ↦ (hnot (Finset.mem_range.mpr (by omega))).elim
  · have : Fintype (Copartition a b m (d 2)) := fintypeCopartition a b m (d 2) hm
    have hemp : IsEmpty { c : Copartition a b m (d 2) // c.γ.card = d 1 ∧ c.σ.card = d 0 } :=
      ⟨fun ⟨c, _, _⟩ ↦ by have := c.γ_card_le hm; have := c.σ_card_le hm; omega⟩
    rw [cpByParts_def, Nat.card_eq_fintype_card, Fintype.card_eq_zero_iff.mpr hemp, Nat.cast_zero]
    refine Finset.sum_eq_zero fun w hw ↦ Finset.sum_eq_zero fun s hs ↦
      ite_eq_right_iff.mpr fun heq ↦ (hle ?_).elim
    have h0 : s = d 0 := by simpa [proj2] using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) heq
    have h1 : w = d 1 := by simpa [proj2] using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) heq
    rw [Finset.mem_range] at hw hs; omega
private lemma bivToMv_pochInfSeries (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R]
    (W : (MvPolynomial (Fin 2) R)⟦X⟧) {m : ℕ} (hm : 1 ≤ m) :
    bivToMv R (pochInfSeries W ((PowerSeries.X : (MvPolynomial (Fin 2) R)⟦X⟧) ^ m)) =
      ∏' k : ℕ, (1 - bivToMv R W * (MvPowerSeries.X 2 ^ m) ^ k) := by
  set Q : (MvPolynomial (Fin 2) R)⟦X⟧ := PowerSeries.X ^ m
  have hQ : PowerSeries.constantCoeff Q = 0 := by simp [Q, show m ≠ 0 by omega]
  rw [(hasProd_mvPochLim (bivToMv R W) hm).tprod_eq]; ext d
  have hdvd : (MvPowerSeries.X 2 : MvPowerSeries (Fin 3) R) ^ (d 2 + 1) ∣
      bivToMv R (pochInfSeries W Q) -
        ∏ i ∈ Finset.range (d 2 + 1), (1 - bivToMv R W * (MvPowerSeries.X 2 ^ m) ^ i) := by
    simpa only [Q, map_pow, map_sub, map_prod, map_one, map_mul, bivToMv_X] using
      map_dvd (bivToMv R) (X_pow_dvd_pochInfSeries_sub W hQ (Nat.lt_succ_self (d 2)))
  have h0 := MvPowerSeries.X_pow_dvd_iff.mp hdvd d (Nat.lt_succ_self (d 2))
  rwa [map_sub, sub_eq_zero] at h0

/-- Product-cleared trivariate generating function identity for $(a, b, m)$-copartitions
($1 \le a$, $1 \le b$, $1 \le m$) in `MvPowerSeries (Fin 3) R`:
$cp_{a,b,m}(x, y, q) (x q^b; q^m)_\infty (y q^a; q^m)_\infty = (x y q^{a+b}; q^m)_\infty$. -/
theorem cpMvSeries_mul_tprod (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R]
    {a b m : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hm : 1 ≤ m) :
    cpMvSeries R a b m *
      ((∏' k : ℕ, (1 - MvPowerSeries.X 0 * MvPowerSeries.X 2 ^ b * (MvPowerSeries.X 2 ^ m) ^ k)) *
       (∏' k : ℕ, (1 - MvPowerSeries.X 1 * MvPowerSeries.X 2 ^ a * (MvPowerSeries.X 2 ^ m) ^ k))) =
    ∏' k : ℕ, (1 - MvPowerSeries.X 0 * MvPowerSeries.X 1 * MvPowerSeries.X 2 ^ (a + b) *
      (MvPowerSeries.X 2 ^ m) ^ k) := by
  let U : (MvPolynomial (Fin 2) R)⟦X⟧ := PowerSeries.C (MvPolynomial.X 0) * PowerSeries.X ^ b
  let V : (MvPolynomial (Fin 2) R)⟦X⟧ := PowerSeries.C (MvPolynomial.X 1) * PowerSeries.X ^ a
  let Q : (MvPolynomial (Fin 2) R)⟦X⟧ := PowerSeries.X ^ m
  have hid := congrArg (bivToMv R) (durfeeSeries_mul_pochInfSeries (Q := Q) (U := U) (V := V)
    (by simp [Q, show m ≠ 0 by omega]) (by simp [U, show b ≠ 0 by omega])
    (by simp [V, show a ≠ 0 by omega]))
  simp only [map_mul] at hid; rw [bivToMv_durfeeSeries R ha hb hm, bivToMv_pochInfSeries R U hm,
    bivToMv_pochInfSeries R V hm, bivToMv_pochInfSeries R (U * V) hm] at hid
  have hU : bivToMv R U = MvPowerSeries.X 0 * MvPowerSeries.X 2 ^ b := by
    simpa [U, map_mul, map_pow, bivToMv_X] using congrArg (· * MvPowerSeries.X 2 ^ b)
      (bivToMv_C_X R 0)
  have hV : bivToMv R V = MvPowerSeries.X 1 * MvPowerSeries.X 2 ^ a := by
    simpa [V, map_mul, map_pow, bivToMv_X] using congrArg (· * MvPowerSeries.X 2 ^ a)
      (bivToMv_C_X R 1)
  rwa [hU, hV, show bivToMv R (U * V) = MvPowerSeries.X 0 * MvPowerSeries.X 1 *
    MvPowerSeries.X 2 ^ (a + b) by rw [map_mul, hU, hV, pow_add]; ring] at hid

/-- Quotient form of the trivariate generating function via `MvPowerSeries.invOfUnit`. -/
theorem cpMvSeries_eq_mul_invOfUnit_tprod (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R]
    {a b m : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hm : 1 ≤ m) :
    cpMvSeries R a b m =
      (∏' k : ℕ, (1 - MvPowerSeries.X 0 * MvPowerSeries.X 1 * MvPowerSeries.X 2 ^ (a + b) *
          (MvPowerSeries.X 2 ^ m) ^ k)) *
        MvPowerSeries.invOfUnit ((∏' k : ℕ, (1 - MvPowerSeries.X 0 * MvPowerSeries.X 2 ^ b *
            (MvPowerSeries.X 2 ^ m) ^ k)) *
          (∏' k : ℕ, (1 - MvPowerSeries.X 1 * MvPowerSeries.X 2 ^ a *
            (MvPowerSeries.X 2 ^ m) ^ k))) 1 := by
  set D := (∏' k : ℕ, (1 - (MvPowerSeries.X 0 : MvPowerSeries (Fin 3) R) * MvPowerSeries.X 2 ^ b *
      (MvPowerSeries.X 2 ^ m) ^ k)) *
    (∏' k : ℕ, (1 - (MvPowerSeries.X 1 : MvPowerSeries (Fin 3) R) * MvPowerSeries.X 2 ^ a *
      (MvPowerSeries.X 2 ^ m) ^ k))
  have hD : D * MvPowerSeries.invOfUnit D 1 = 1 := MvPowerSeries.mul_invOfUnit D 1 (by
    rw [map_mul, constantCoeff_tprod_mvPoch (by simp) hm, constantCoeff_tprod_mvPoch (by simp) hm,
      mul_one]; rfl)
  rw [← cpMvSeries_mul_tprod R ha hb hm, mul_assoc, hD, mul_one]

/-- Non-vanishing of the denominator image in `FractionRing (MvPowerSeries (Fin 3) R)` over any
Hausdorff integral domain `R` for $1 \le m$. -/
theorem algebraMap_cpMvDenom_ne_zero (R : Type*) [CommRing R] [IsDomain R] [TopologicalSpace R]
    [T2Space R] (a b : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    algebraMap (MvPowerSeries (Fin 3) R) (FractionRing (MvPowerSeries (Fin 3) R))
      ((∏' k : ℕ, (1 - MvPowerSeries.X 0 * MvPowerSeries.X 2 ^ b * (MvPowerSeries.X 2 ^ m) ^ k)) *
       (∏' k : ℕ, (1 - MvPowerSeries.X 1 * MvPowerSeries.X 2 ^ a *
          (MvPowerSeries.X 2 ^ m) ^ k))) ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (cpMvDenom_ne_zero R a b hm)

/-- Explicit fraction-field division form
$cp_{a,b,m}(x, y, q) = \frac{(x y q^{a+b}; q^m)_\infty}{(x q^b; q^m)_\infty (y q^a; q^m)_\infty}$
in `FractionRing (MvPowerSeries (Fin 3) R)` over any Hausdorff integral domain `R`. -/
theorem cpMvSeries_eq_div_tprod (R : Type*) [CommRing R] [IsDomain R] [TopologicalSpace R]
    [T2Space R] {a b m : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hm : 1 ≤ m) :
    algebraMap (MvPowerSeries (Fin 3) R) (FractionRing (MvPowerSeries (Fin 3) R))
      (cpMvSeries R a b m) =
    algebraMap (MvPowerSeries (Fin 3) R) (FractionRing (MvPowerSeries (Fin 3) R))
      (∏' k : ℕ, (1 - MvPowerSeries.X 0 * MvPowerSeries.X 1 * MvPowerSeries.X 2 ^ (a + b) *
        (MvPowerSeries.X 2 ^ m) ^ k)) /
    algebraMap (MvPowerSeries (Fin 3) R) (FractionRing (MvPowerSeries (Fin 3) R))
      ((∏' k : ℕ, (1 - MvPowerSeries.X 0 * MvPowerSeries.X 2 ^ b * (MvPowerSeries.X 2 ^ m) ^ k)) *
       (∏' k : ℕ, (1 - MvPowerSeries.X 1 * MvPowerSeries.X 2 ^ a *
          (MvPowerSeries.X 2 ^ m) ^ k))) := by
  rw [eq_div_iff (algebraMap_cpMvDenom_ne_zero R a b hm), ← map_mul,
    cpMvSeries_mul_tprod R ha hb hm]

/-! ### Univariate Specialization ($x = y = 1$) in `R⟦X⟧` and Non-Vacuity -/

private lemma pochInfSeries_X_pow_eq_tprod (R : Type*) [CommRing R] [TopologicalSpace R]
    [T2Space R] (c : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    pochInfSeries ((PowerSeries.X : R⟦X⟧) ^ c) ((PowerSeries.X : R⟦X⟧) ^ m) =
      ∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (c + m * k)) := by
  have hQm : PowerSeries.constantCoeff ((PowerSeries.X : R⟦X⟧) ^ m) = 0 := by
    simp [show m ≠ 0 by omega]
  simpa only [pochInfSeries, ← pow_mul, ← pow_add] using
    ((PowerSeries.hasProd_one_sub_mul_pow ((PowerSeries.X : R⟦X⟧) ^ c) hQm).tprod_eq).symm

/-- Univariate ($x = y = 1$) generating function identity for $(a, b, m)$-copartitions
($1 \le a$, $1 \le b$, $1 \le m$) in `R⟦X⟧`:
$(\sum_{n=0}^{\infty} cp_{a,b,m}(n) X^n) (X^b; X^m)_\infty (X^a; X^m)_\infty =
(X^{a+b}; X^m)_\infty$. -/
theorem cpSeries_mul_tprod (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R]
    {a b m : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hm : 1 ≤ m) :
    cpSeries R a b m * ((∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (b + m * k))) *
      (∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (a + m * k)))) =
    ∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (a + b + m * k)) := by
  set Xr : R⟦X⟧ := PowerSeries.X
  have hid := durfeeSeries_mul_pochInfSeries (Q := Xr ^ m) (U := Xr ^ b) (V := Xr ^ a)
    (by simp [Xr, show m ≠ 0 by omega]) (by simp [Xr, show b ≠ 0 by omega])
    (by simp [Xr, show a ≠ 0 by omega])
  have hcp : durfeeSeries (Xr ^ m) (Xr ^ b) (Xr ^ a) = cpSeries R a b m := by
    ext n; rw [durfeeSeries, PowerSeries.coeff_mk, coeff_cpSeries, cp_eq_sum_cpByParts a b m n hm]
    simp only [map_sum, Nat.cast_sum]
    refine Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    have ht : durfeeTerm (Xr ^ m) (Xr ^ b) (Xr ^ a) w s =
        PowerSeries.mk fun k ↦ (cpByParts a b m w s k : R) := by
      rw [cpByPartsSeries_eq R ha hb hm w s]; simp only [durfeeTerm, Xr, ← pow_mul, pow_add]; ring
    rw [ht, PowerSeries.coeff_mk]
  rwa [hcp, pochInfSeries_X_pow_eq_tprod R b hm, pochInfSeries_X_pow_eq_tprod R a hm,
    ← pow_add, add_comm b a, pochInfSeries_X_pow_eq_tprod R (a + b) hm] at hid

/-- Joint non-vacuity check instantiating `cpMvSeries_eq_div_tprod` and `cpSeries` on
$(a, b, m) = (1, 3, 4)$ over $\mathbb{Z}$ with discrete topology. -/
theorem nonvacuity_cpMvSeries_1_3_4 :
    let _ : TopologicalSpace ℤ := ⊥; have _ : DiscreteTopology ℤ := ⟨rfl⟩
    PowerSeries.coeff 12 (cpSeries ℤ 1 3 4) = 7 ∧
    algebraMap (MvPowerSeries (Fin 3) ℤ) (FractionRing (MvPowerSeries (Fin 3) ℤ))
      (cpMvSeries ℤ 1 3 4) =
    algebraMap (MvPowerSeries (Fin 3) ℤ) (FractionRing (MvPowerSeries (Fin 3) ℤ))
      (∏' k : ℕ, (1 - MvPowerSeries.X 0 * MvPowerSeries.X 1 * MvPowerSeries.X 2 ^ (1 + 3) *
        (MvPowerSeries.X 2 ^ 4) ^ k)) /
    algebraMap (MvPowerSeries (Fin 3) ℤ) (FractionRing (MvPowerSeries (Fin 3) ℤ))
      ((∏' k : ℕ, (1 - MvPowerSeries.X 0 * MvPowerSeries.X 2 ^ 3 * (MvPowerSeries.X 2 ^ 4) ^ k)) *
       (∏' k : ℕ, (1 - MvPowerSeries.X 1 * MvPowerSeries.X 2 ^ 1 *
          (MvPowerSeries.X 2 ^ 4) ^ k))) := by
  let instTop : TopologicalSpace ℤ := ⊥; have instDisc : DiscreteTopology ℤ := ⟨rfl⟩
  refine ⟨?_, cpMvSeries_eq_div_tprod ℤ (by omega) (by omega) (by omega)⟩
  rw [coeff_cpSeries, example_1_1_cp_1_3_4_12]; rfl

end Papers.arxiv_2303_13376
