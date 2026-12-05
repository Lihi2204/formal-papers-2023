module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shalosh B. Ekhad, Doron Zeilberger,
   "Counting Clean Words According to the Number of Their Clean Neighbors", arXiv:2304.11253,
   https://arxiv.org/abs/2304.11253. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.MvPowerSeries.Rational
public import Papers.arxiv_2304_11253.TransferSystem

import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Rationality of Clean-Word Generating Functions

Proves that for every finite alphabet `A` and every finite set `M` of forbidden words, both the
bivariate generating function `cleanWordGF M` (tracking word length and number of clean neighbors)
and the letter-weighted multivariate generating function `letterWeightedGF M` (additionally tracking
individual letter counts) are rational formal power series (`MvPowerSeries.IsRational`), with an
explicit polynomial denominator having constant term `1`.

Although individual entries of the finite-state transfer matrix `transferMatrix M wt hk1` live in
`LaurentPolynomial R` (since `alphaDiff M v a` can be negative), every directed cycle in the clean
transition graph has nonnegative cumulative `alphaDiff` (`cycle_alphaDiff_sum_nonneg`). Decomposing
each permutation in the Leibniz expansion of `det (1 - X • T)` into disjoint orbits therefore shows
that `det (1 - X • T)` has exclusively nonnegative `y`-exponents and constant term `1` in `x`.
Applying Cramer's rule in `PowerSeries (LaurentPolynomial R)` and injectivity of `toLaurentPS`
yields a polynomial numerator and denominator over `Polynomial (Polynomial R)`, which then
transport along the canonical polynomial embeddings into `MvPolynomial (Fin 2) ℤ` and
`MvPolynomial (Fin 2 ⊕ A) ℤ`.

## Main declarations

* `weightedCleanWordPS_rational_poly`: existence of `P Q : Polynomial (Polynomial R)` with
  `Q.coeff 0 = 1` and `Q.toPowerSeries * weightedCleanWordPS M wt = P.toPowerSeries`.
* `polyPolyToMvBiv`, `polyPolyToMvTriv`: polynomial-level ring embeddings lifting `bivariateToMv`
  and `trivariateToMv`.
* `cleanWordGF_exists_poly_mul`, `cleanWordGF_isRational`: rationality of the bivariate clean-word
  generating function `cleanWordGF M` in `MvPowerSeries (Fin 2) ℤ`.
* `letterWeightedGF_exists_poly_mul`, `letterWeightedGF_isRational`: rationality of the
  letter-weighted clean-word generating function `letterWeightedGF M` in
  `MvPowerSeries (Fin 2 ⊕ A) ℤ`.

## Source correspondence

* `main.tex` (`arXiv:2304.11253`):
  * Main theorem (bivariate rationality): `cleanWordGF_exists_poly_mul`, `cleanWordGF_isRational`.
  * Generalization (letter-weighted rationality): `letterWeightedGF_exists_poly_mul`,
    `letterWeightedGF_isRational`.
-/

public section

namespace Papers.arxiv_2304_11253

open scoped BigOperators Matrix

/-! ### Nonnegative-exponent Laurent polynomials -/

section NonnegLaurent

variable {R : Type*} [CommRing R]

private def IsPolyLaurent (p : LaurentPolynomial R) : Prop :=
  ∃ q : Polynomial R, q.toLaurent = p

private theorem isPolyLaurent_zero : IsPolyLaurent (0 : LaurentPolynomial R) :=
  ⟨0, map_zero _⟩

private theorem isPolyLaurent_one : IsPolyLaurent (1 : LaurentPolynomial R) :=
  ⟨1, map_one _⟩

private theorem isPolyLaurent_C (r : R) : IsPolyLaurent (LaurentPolynomial.C r) :=
  ⟨Polynomial.C r, Polynomial.toLaurent_C r⟩

private theorem isPolyLaurent_T {n : ℤ} (hn : 0 ≤ n) :
    IsPolyLaurent (LaurentPolynomial.T n : LaurentPolynomial R) := by
  refine ⟨Polynomial.X ^ n.toNat, ?_⟩
  rw [Polynomial.toLaurent_X_pow, Int.toNat_of_nonneg hn]

private theorem IsPolyLaurent.mul {p q : LaurentPolynomial R}
    (hp : IsPolyLaurent p) (hq : IsPolyLaurent q) : IsPolyLaurent (p * q) := by
  obtain ⟨p', rfl⟩ := hp
  obtain ⟨q', rfl⟩ := hq
  exact ⟨p' * q', map_mul _ p' q'⟩

private theorem prod_laurentT {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    (∏ i ∈ s, (LaurentPolynomial.T (f i) : LaurentPolynomial R)) =
      LaurentPolynomial.T (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [LaurentPolynomial.T_zero]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, LaurentPolynomial.T_add]

private def IsPolyPolyLaurent (f : Polynomial (LaurentPolynomial R)) : Prop :=
  ∃ g : Polynomial (Polynomial R), Polynomial.map Polynomial.toLaurent g = f

private theorem isPolyPolyLaurent_zero :
    IsPolyPolyLaurent (0 : Polynomial (LaurentPolynomial R)) :=
  ⟨0, Polynomial.map_zero _⟩

private theorem isPolyPolyLaurent_one :
    IsPolyPolyLaurent (1 : Polynomial (LaurentPolynomial R)) :=
  ⟨1, Polynomial.map_one _⟩

private theorem isPolyPolyLaurent_X :
    IsPolyPolyLaurent (Polynomial.X : Polynomial (LaurentPolynomial R)) :=
  ⟨Polynomial.X, Polynomial.map_X _⟩

private theorem isPolyPolyLaurent_C {p : LaurentPolynomial R} (hp : IsPolyLaurent p) :
    IsPolyPolyLaurent (Polynomial.C p) := by
  obtain ⟨q, rfl⟩ := hp
  exact ⟨Polynomial.C q, Polynomial.map_C _⟩

private theorem IsPolyPolyLaurent.add {f g : Polynomial (LaurentPolynomial R)}
    (hf : IsPolyPolyLaurent f) (hg : IsPolyPolyLaurent g) : IsPolyPolyLaurent (f + g) := by
  obtain ⟨f', rfl⟩ := hf
  obtain ⟨g', rfl⟩ := hg
  exact ⟨f' + g', Polynomial.map_add _⟩

private theorem IsPolyPolyLaurent.neg {f : Polynomial (LaurentPolynomial R)}
    (hf : IsPolyPolyLaurent f) : IsPolyPolyLaurent (-f) := by
  obtain ⟨f', rfl⟩ := hf
  exact ⟨-f', Polynomial.map_neg _⟩

private theorem IsPolyPolyLaurent.sub {f g : Polynomial (LaurentPolynomial R)}
    (hf : IsPolyPolyLaurent f) (hg : IsPolyPolyLaurent g) : IsPolyPolyLaurent (f - g) := by
  obtain ⟨f', rfl⟩ := hf
  obtain ⟨g', rfl⟩ := hg
  exact ⟨f' - g', Polynomial.map_sub _⟩

private theorem IsPolyPolyLaurent.mul {f g : Polynomial (LaurentPolynomial R)}
    (hf : IsPolyPolyLaurent f) (hg : IsPolyPolyLaurent g) : IsPolyPolyLaurent (f * g) := by
  obtain ⟨f', rfl⟩ := hf
  obtain ⟨g', rfl⟩ := hg
  exact ⟨f' * g', Polynomial.map_mul _⟩

private theorem IsPolyPolyLaurent.zsmul (k : ℤ) {f : Polynomial (LaurentPolynomial R)}
    (hf : IsPolyPolyLaurent f) : IsPolyPolyLaurent (k • f) := by
  obtain ⟨f', rfl⟩ := hf
  exact ⟨k • f', map_zsmul (Polynomial.mapRingHom Polynomial.toLaurent) k f'⟩

private theorem isPolyPolyLaurent_sum {ι : Type*} (s : Finset ι)
    {f : ι → Polynomial (LaurentPolynomial R)}
    (hf : ∀ i ∈ s, IsPolyPolyLaurent (f i)) : IsPolyPolyLaurent (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isPolyPolyLaurent_zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private theorem isPolyPolyLaurent_prod {ι : Type*} (s : Finset ι)
    {f : ι → Polynomial (LaurentPolynomial R)}
    (hf : ∀ i ∈ s, IsPolyPolyLaurent (f i)) : IsPolyPolyLaurent (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isPolyPolyLaurent_one
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).mul
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

end NonnegLaurent

/-! ### Cycle decomposition of the transfer-matrix determinant -/

section DeterminantPolynomiality

variable {A R : Type*} [Fintype A] [DecidableEq A] [CommRing R]

private noncomputable def transferPolyMatrix (M : Finset (List A)) (wt : A → R)
    {k : ℕ} (hk1 : 1 ≤ k) :
    Matrix (CleanState M k) (CleanState M k) (Polynomial (LaurentPolynomial R)) :=
  1 - (Polynomial.X : Polynomial (LaurentPolynomial R)) •
    (transferMatrix M wt hk1).map Polynomial.C

private theorem transferPolyMatrix_apply (M : Finset (List A)) (wt : A → R)
    {k : ℕ} (hk1 : 1 ≤ k) (u w : CleanState M k) :
    transferPolyMatrix M wt hk1 u w =
      (if u = w then 1 else 0) - Polynomial.X * Polynomial.C (transferMatrix M wt hk1 u w) := by
  simp [transferPolyMatrix, Matrix.one_apply]

private theorem exists_pos_pow_fix {ι : Type*} [Finite ι] (τ : Equiv.Perm ι) (u : ι) :
    ∃ m : ℕ, 0 < m ∧ (τ ^ m) u = u := by
  obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ ↦ (τ ^ n) u)
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · refine ⟨j - i, by omega, ?_⟩
    apply (τ ^ i).injective
    have hadd : i + (j - i) = j := by omega
    calc
      (τ ^ i) ((τ ^ (j - i)) u) = (τ ^ (i + (j - i))) u := by
        rw [pow_add, Equiv.Perm.mul_apply]
      _ = (τ ^ j) u := by rw [hadd]
      _ = (τ ^ i) u := heq.symm
  · refine ⟨i - j, by omega, ?_⟩
    apply (τ ^ j).injective
    have hadd : j + (i - j) = i := by omega
    calc
      (τ ^ j) ((τ ^ (i - j)) u) = (τ ^ (j + (i - j))) u := by
        rw [pow_add, Equiv.Perm.mul_apply]
      _ = (τ ^ i) u := by rw [hadd]
      _ = (τ ^ j) u := heq

private theorem orbit_prod_isPolyPolyLaurent (M : Finset (List A)) (wt : A → R)
    {k : ℕ} (hk1 : 1 ≤ k) (h2m : 2 * maxForbiddenLen M ≤ k + 2)
    (τ : Equiv.Perm (CleanState M k)) (u : CleanState M k)
    {L : ℕ} (hL_pos : 0 < L) (hL_eq : (τ ^ L) u = u)
    (hL_min : ∀ m, 0 < m → m < L → (τ ^ m) u ≠ u) :
    IsPolyPolyLaurent
      (∏ i : Fin L, transferPolyMatrix M wt hk1 ((τ ^ i.1) u) (τ ((τ ^ i.1) u))) := by
  let φ : Fin L → CleanState M k := fun i ↦ (τ ^ i.1) u
  have hstep_phi : ∀ i : Fin L, τ (φ i) = φ ⟨(i.1 + 1) % L, Nat.mod_lt _ hL_pos⟩ := by
    intro i
    change τ ((τ ^ i.1) u) = (τ ^ ((i.1 + 1) % L)) u
    have hsucc : τ ((τ ^ i.1) u) = (τ ^ (i.1 + 1)) u := by
      rw [pow_succ', Equiv.Perm.mul_apply]
    rw [hsucc]
    by_cases hlt : i.1 + 1 < L
    · rw [Nat.mod_eq_of_lt hlt]
    · have heq : i.1 + 1 = L := by omega
      rw [heq, Nat.mod_self, hL_eq]
      simp
  by_cases hL1 : L = 1
  · subst hL1
    have hfix : τ u = u := by simpa using hL_eq
    have hprod :
        (∏ i : Fin 1, transferPolyMatrix M wt hk1 ((τ ^ i.1) u) (τ ((τ ^ i.1) u))) =
          1 - Polynomial.X * Polynomial.C (transferMatrix M wt hk1 u u) := by
      simp [transferPolyMatrix_apply, hfix]
    rw [hprod]
    have hT : IsPolyLaurent (transferMatrix M wt hk1 u u) := by
      rw [transferMatrix_apply]
      let a : A := u.1.getLast (cleanState_ne_nil hk1 u)
      by_cases hcond : IsClean M (u.1 ++ [a]) ∧ u.1.tail ++ [a] = u.1
      · simp only [a] at hcond
        simp only [hcond, and_self, ↓reduceIte]
        have hnonneg : 0 ≤ alphaDiff M u.1 a := by
          have hc := cycle_alphaDiff_sum_nonneg M hk1 h2m (by decide : 0 < 1)
            (fun _ : Fin 1 ↦ u.1) (fun _ : Fin 1 ↦ a)
            (fun _ ↦ (mem_cleanWordsOfLength.mp u.2).1)
            (fun _ ↦ hcond.1)
            (fun _ ↦ hcond.2.symm)
          simpa using hc
        exact (isPolyLaurent_C _).mul (isPolyLaurent_T hnonneg)
      · simp only [a] at hcond
        simp only [hcond, ↓reduceIte]
        exact isPolyLaurent_zero
    exact isPolyPolyLaurent_one.sub (isPolyPolyLaurent_X.mul (isPolyPolyLaurent_C hT))
  · have hL2 : 2 ≤ L := by omega
    have hne_step : ∀ i : Fin L, φ i ≠ τ (φ i) := by
      intro i heq
      have h1 : (τ ^ 1) u = u := by
        apply (τ ^ i.1).injective
        calc
          (τ ^ i.1) ((τ ^ 1) u) = (τ ^ (i.1 + 1)) u := by
            rw [pow_add, Equiv.Perm.mul_apply]
          _ = τ ((τ ^ i.1) u) := by rw [pow_succ', Equiv.Perm.mul_apply]
          _ = (τ ^ i.1) u := heq.symm
      exact hL_min 1 (by omega) (by omega) h1
    let a : Fin L → A := fun i ↦ (τ (φ i)).1.getLast (cleanState_ne_nil hk1 (τ (φ i)))
    have hfactor : ∀ i : Fin L,
        transferPolyMatrix M wt hk1 (φ i) (τ (φ i)) =
          (-Polynomial.X) * Polynomial.C (transferMatrix M wt hk1 (φ i) (τ (φ i))) := by
      intro i
      rw [transferPolyMatrix_apply, ite_eq_right (hne_step i)]
      ring
    have hprod_eq :
        (∏ i : Fin L, transferPolyMatrix M wt hk1 (φ i) (τ (φ i))) =
          (∏ _i : Fin L, (-Polynomial.X : Polynomial (LaurentPolynomial R))) *
            Polynomial.C (∏ i : Fin L, transferMatrix M wt hk1 (φ i) (τ (φ i))) := by
      simp_rw [hfactor]
      rw [Finset.prod_mul_distrib, map_prod]
    change IsPolyPolyLaurent (∏ i : Fin L, transferPolyMatrix M wt hk1 (φ i) (τ (φ i)))
    rw [hprod_eq]
    have hXprod :
        IsPolyPolyLaurent (∏ _i : Fin L, (-Polynomial.X : Polynomial (LaurentPolynomial R))) :=
      isPolyPolyLaurent_prod _ (fun _ _ ↦ isPolyPolyLaurent_X.neg)
    by_cases hall : ∀ i : Fin L,
        IsClean M ((φ i).1 ++ [a i]) ∧ (φ i).1.tail ++ [a i] = (τ (φ i)).1
    · have hTprod : IsPolyLaurent (∏ i : Fin L, transferMatrix M wt hk1 (φ i) (τ (φ i))) := by
        have hTentry : ∀ i : Fin L,
            transferMatrix M wt hk1 (φ i) (τ (φ i)) =
              LaurentPolynomial.C (wt ((φ i).1.head (cleanState_ne_nil hk1 (φ i)))) *
                LaurentPolynomial.T (alphaDiff M (φ i).1 (a i)) := by
          intro i
          rw [transferMatrix_apply]
          have hi := hall i
          simp only [a] at hi
          simp only [hi, and_self, ↓reduceIte]
          rfl
        simp_rw [hTentry]
        rw [Finset.prod_mul_distrib, ← map_prod, prod_laurentT]
        have hnonneg : 0 ≤ ∑ i : Fin L, alphaDiff M (φ i).1 (a i) := by
          refine cycle_alphaDiff_sum_nonneg M hk1 h2m hL_pos
            (fun i ↦ (φ i).1) a
            (fun i ↦ (mem_cleanWordsOfLength.mp (φ i).2).1)
            (fun i ↦ (hall i).1)
            (fun i ↦ ?_)
          have hs := congrArg Subtype.val (hstep_phi i)
          exact hs.symm.trans (hall i).2.symm
        exact (isPolyLaurent_C _).mul (isPolyLaurent_T hnonneg)
      exact hXprod.mul (isPolyPolyLaurent_C hTprod)
    · push Not at hall
      obtain ⟨i₀, hi₀⟩ := hall
      have hzero : transferMatrix M wt hk1 (φ i₀) (τ (φ i₀)) = 0 := by
        rw [transferMatrix_apply]
        have hnot :
            ¬ (IsClean M ((φ i₀).1 ++ [a i₀]) ∧ (φ i₀).1.tail ++ [a i₀] = (τ (φ i₀)).1) := by
          intro h
          exact hi₀ h.1 h.2
        simp only [a] at hnot
        simp [hnot]
      have hprod0 : (∏ i : Fin L, transferMatrix M wt hk1 (φ i) (τ (φ i))) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i₀) hzero
      rw [hprod0, map_zero, mul_zero]
      exact isPolyPolyLaurent_zero

private theorem invariant_prod_isPolyPolyLaurent (M : Finset (List A)) (wt : A → R)
    {k : ℕ} (hk1 : 1 ≤ k) (h2m : 2 * maxForbiddenLen M ≤ k + 2)
    (τ : Equiv.Perm (CleanState M k)) :
    ∀ n : ℕ, ∀ S : Finset (CleanState M k), S.card = n →
      (∀ x ∈ S, τ x ∈ S) →
      IsPolyPolyLaurent (∏ x ∈ S, transferPolyMatrix M wt hk1 x (τ x)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S hcard hinv
    by_cases hS : S = ∅
    · subst hS
      simpa using isPolyPolyLaurent_one
    · obtain ⟨u, huS⟩ := Finset.nonempty_iff_ne_empty.mpr hS
      classical
      have hex : ∃ m : ℕ, 0 < m ∧ (τ ^ m) u = u := exists_pos_pow_fix τ u
      let L : ℕ := Nat.find hex
      have hL_spec : 0 < L ∧ (τ ^ L) u = u := Nat.find_spec hex
      have hL_pos : 0 < L := hL_spec.1
      have hL_eq : (τ ^ L) u = u := hL_spec.2
      have hL_min : ∀ m, 0 < m → m < L → (τ ^ m) u ≠ u := by
        intro m hm hml heq
        exact Nat.find_min hex hml ⟨hm, heq⟩
      let φ : Fin L → CleanState M k := fun i ↦ (τ ^ i.1) u
      have hφ_inj : Function.Injective φ := by
        intro i j heq
        by_contra hij
        have hne : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hfix : (τ ^ (j.1 - i.1)) u = u := by
            apply (τ ^ i.1).injective
            have hadd : i.1 + (j.1 - i.1) = j.1 := by omega
            calc
              (τ ^ i.1) ((τ ^ (j.1 - i.1)) u) = (τ ^ (i.1 + (j.1 - i.1))) u := by
                rw [pow_add, Equiv.Perm.mul_apply]
              _ = (τ ^ j.1) u := by rw [hadd]
              _ = (τ ^ i.1) u := heq.symm
          exact hL_min (j.1 - i.1) (by omega) (by omega) hfix
        · have hfix : (τ ^ (i.1 - j.1)) u = u := by
            apply (τ ^ j.1).injective
            have hadd : j.1 + (i.1 - j.1) = i.1 := by omega
            calc
              (τ ^ j.1) ((τ ^ (i.1 - j.1)) u) = (τ ^ (j.1 + (i.1 - j.1))) u := by
                rw [pow_add, Equiv.Perm.mul_apply]
              _ = (τ ^ i.1) u := by rw [hadd]
              _ = (τ ^ j.1) u := heq
          exact hL_min (i.1 - j.1) (by omega) (by omega) hfix
      have hpow_mem : ∀ m : ℕ, (τ ^ m) u ∈ S := by
        intro m
        induction m with
        | zero => simpa using huS
        | succ m ihm =>
          rw [pow_succ', Equiv.Perm.mul_apply]
          exact hinv _ ihm
      let O : Finset (CleanState M k) := Finset.univ.image φ
      have hO_sub : O ⊆ S := by
        intro x hx
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
        exact hpow_mem i.1
      have huO : u ∈ O :=
        Finset.mem_image.mpr ⟨⟨0, hL_pos⟩, Finset.mem_univ _, by simp [φ]⟩
      have hstep_phi : ∀ i : Fin L, τ (φ i) = φ ⟨(i.1 + 1) % L, Nat.mod_lt _ hL_pos⟩ := by
        intro i
        change τ ((τ ^ i.1) u) = (τ ^ ((i.1 + 1) % L)) u
        have hsucc : τ ((τ ^ i.1) u) = (τ ^ (i.1 + 1)) u := by
          rw [pow_succ', Equiv.Perm.mul_apply]
        rw [hsucc]
        by_cases hlt : i.1 + 1 < L
        · rw [Nat.mod_eq_of_lt hlt]
        · have heq : i.1 + 1 = L := by omega
          rw [heq, Nat.mod_self, hL_eq]
          simp
      have hrem_inv : ∀ x ∈ S \ O, τ x ∈ S \ O := by
        intro x hx
        rw [Finset.mem_sdiff] at hx ⊢
        refine ⟨hinv x hx.1, ?_⟩
        intro hτO
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hτO
        let j' : Fin L := ⟨(j.1 + L - 1) % L, Nat.mod_lt _ hL_pos⟩
        have hmod : (j'.1 + 1) % L = j.1 := by
          dsimp only [j']
          by_cases hj0 : j.1 = 0
          · rw [hj0]
            have hLsub : (0 + L - 1) % L = L - 1 := by
              rw [Nat.zero_add]
              exact Nat.mod_eq_of_lt (by omega)
            rw [hLsub]
            have hadd : L - 1 + 1 = L := by omega
            rw [hadd, Nat.mod_self]
          · have hlt : j.1 - 1 < L := by omega
            have hsub : (j.1 + L - 1) % L = j.1 - 1 := by
              have hrew : j.1 + L - 1 = (j.1 - 1) + L := by omega
              rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
            rw [hsub]
            have hadd : j.1 - 1 + 1 = j.1 := by omega
            rw [hadd, Nat.mod_eq_of_lt j.2]
        have hpre : τ (φ j') = φ j := by
          rw [hstep_phi j']
          congr 1
          exact Fin.ext hmod
        have hx_eq : x = φ j' := τ.injective (hj.symm.trans hpre.symm)
        exact hx.2 (hx_eq ▸ Finset.mem_image_of_mem φ (Finset.mem_univ j'))
      have hcard_lt : (S \ O).card < n := by
        have hsum := Finset.card_sdiff_add_card_eq_card hO_sub
        have hOpos : 0 < O.card := Finset.card_pos.mpr ⟨u, huO⟩
        omega
      have hsplit : S = O ∪ (S \ O) := (Finset.union_sdiff_of_subset hO_sub).symm
      have hdisj : Disjoint O (S \ O) := Finset.disjoint_sdiff
      rw [hsplit, Finset.prod_union hdisj]
      have hO_poly : IsPolyPolyLaurent (∏ x ∈ O, transferPolyMatrix M wt hk1 x (τ x)) := by
        rw [Finset.prod_image (fun i _ j _ hij ↦ hφ_inj hij)]
        exact orbit_prod_isPolyPolyLaurent M wt hk1 h2m τ u hL_pos hL_eq hL_min
      have hrem_poly :
          IsPolyPolyLaurent (∏ x ∈ S \ O, transferPolyMatrix M wt hk1 x (τ x)) :=
        ih (S \ O).card hcard_lt (S \ O) rfl hrem_inv
      exact hO_poly.mul hrem_poly

private theorem transferPolyMatrix_det_lift (M : Finset (List A)) (wt : A → R)
    {k : ℕ} (hk1 : 1 ≤ k) (h2m : 2 * maxForbiddenLen M ≤ k + 2) :
    ∃ Q : Polynomial (Polynomial R),
      Polynomial.map Polynomial.toLaurent Q = (transferPolyMatrix M wt hk1).det ∧
      Q.coeff 0 = 1 := by
  have hpoly : IsPolyPolyLaurent (transferPolyMatrix M wt hk1).det := by
    rw [Matrix.det_apply]
    refine isPolyPolyLaurent_sum Finset.univ (fun σ _ ↦ ?_)
    have hreindex :
        (∏ u : CleanState M k, transferPolyMatrix M wt hk1 (σ u) u) =
          ∏ u : CleanState M k, transferPolyMatrix M wt hk1 u (σ⁻¹ u) := by
      refine Fintype.prod_equiv σ _ _ (fun u ↦ ?_)
      simp
    rw [hreindex, Units.smul_def]
    exact (invariant_prod_isPolyPolyLaurent M wt hk1 h2m σ⁻¹
      (Finset.univ : Finset (CleanState M k)).card Finset.univ rfl
      (fun _ _ ↦ Finset.mem_univ _)).zsmul _
  obtain ⟨Q, hQ⟩ := hpoly
  refine ⟨Q, hQ, ?_⟩
  have hdet0 : (transferPolyMatrix M wt hk1).det.coeff 0 = 1 := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    change Polynomial.evalRingHom (0 : LaurentPolynomial R)
      (transferPolyMatrix M wt hk1).det = 1
    rw [RingHom.map_det]
    have hmap :
        (Polynomial.evalRingHom (0 : LaurentPolynomial R)).mapMatrix
          (transferPolyMatrix M wt hk1) = 1 := by
      refine Matrix.ext fun u w ↦ ?_
      change Polynomial.eval 0 (transferPolyMatrix M wt hk1 u w) = (1 : Matrix _ _ _) u w
      rw [transferPolyMatrix_apply, Matrix.one_apply]
      by_cases huw : u = w <;> simp [huw]
    rw [hmap, Matrix.det_one]
  have hQ0 : (Q.coeff 0).toLaurent = (1 : Polynomial R).toLaurent := by
    rw [← Polynomial.coeff_map, hQ, hdet0, map_one]
  exact LaurentPolynomial.leftInverse_trunc_toLaurent.injective hQ0

end DeterminantPolynomiality

/-! ### Cramer's rule and rationality over `PowerSeries (Polynomial R)` -/

section PowerSeriesRationality

variable {A R : Type*} [Fintype A] [DecidableEq A] [CommRing R]

private theorem toLaurentPS_toPowerSeries (g : Polynomial (Polynomial R)) :
    toLaurentPS R g.toPowerSeries = (Polynomial.map Polynomial.toLaurent g).toPowerSeries := by
  refine PowerSeries.ext (fun n ↦ ?_)
  simp [Polynomial.coeff_coe]

private noncomputable def shortWordsPoly (M : Finset (List A)) (wt : A → R) (k : ℕ) :
    Polynomial (Polynomial R) :=
  ∑ i ∈ Finset.range k,
    Polynomial.monomial i
      (∑ w ∈ cleanWordsOfLength M i,
        Polynomial.C (wordLetterWeight wt w) *
          (Polynomial.X : Polynomial R) ^ cleanNeighborCount M w)

private theorem shortWordsPoly_toPowerSeries (M : Finset (List A)) (wt : A → R) (k : ℕ) :
    (shortWordsPoly M wt k).toPowerSeries = shortWordsPS M wt k := by
  refine PowerSeries.ext (fun n ↦ ?_)
  rw [Polynomial.coeff_coe, coeff_shortWordsPS, shortWordsPoly]
  change Polynomial.lcoeff (Polynomial R) n _ = _
  rw [map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
  by_cases hnk : n < k
  · simp only [hnk, ↓reduceIte]
    rw [Finset.sum_eq_single n]
    · simp
    · intro i _ hin
      simp [hin]
    · intro hnot
      exact absurd (Finset.mem_range.mpr hnk) hnot
  · simp only [hnk, ↓reduceIte]
    refine Finset.sum_eq_zero (fun i hi ↦ ?_)
    have hin : i ≠ n := by
      have hilt : i < k := Finset.mem_range.mp hi
      omega
    simp [hin]

/-- For every finite alphabet `A`, finite forbidden set `M`, and letter weight function `wt`, the
unified clean-word formal power series `weightedCleanWordPS M wt` is rational over
`Polynomial (Polynomial R)` with denominator constant coefficient `1`. -/
theorem weightedCleanWordPS_rational_poly (M : Finset (List A)) (wt : A → R) :
    ∃ P Q : Polynomial (Polynomial R),
      Q.coeff 0 = 1 ∧
      (Q.toPowerSeries : PowerSeries (Polynomial R)) * weightedCleanWordPS M wt =
        P.toPowerSeries := by
  let k : ℕ := max 1 (2 * maxForbiddenLen M - 2)
  have hk1 : 1 ≤ k := le_max_left _ _
  have h2m : 2 * maxForbiddenLen M ≤ k + 2 := by
    have hle : 2 * maxForbiddenLen M - 2 ≤ k := le_max_right _ _
    omega
  obtain ⟨Q, hQ_map, hQ0⟩ := transferPolyMatrix_det_lift M wt hk1 h2m
  let A_poly := transferPolyMatrix M wt hk1
  let toPS : Polynomial (LaurentPolynomial R) →+* PowerSeries (LaurentPolynomial R) :=
    Polynomial.coeToPowerSeries.ringHom
  let A_ps := A_poly.map toPS
  let W : CleanState M k → PowerSeries (LaurentPolynomial R) :=
    fun u ↦ toLaurentPS R (weightedCleanWordPrefixPS M wt u.1)
  let b_poly : CleanState M k → Polynomial (LaurentPolynomial R) :=
    fun u ↦ Polynomial.monomial u.1.length
      (Polynomial.C (wordLetterWeight wt u.1) *
        (Polynomial.X : Polynomial R) ^ cleanNeighborCount M u.1).toLaurent
  have hb_eq : ∀ u : CleanState M k, toPS (b_poly u) = toLaurentPS R (prefixBaseTerm M wt u.1) := by
    intro u
    refine PowerSeries.ext (fun n ↦ ?_)
    change PowerSeries.coeff n (b_poly u).toPowerSeries = _
    rw [Polynomial.coeff_coe, coeff_toLaurentPS, coeff_prefixBaseTerm]
    dsimp only [b_poly]
    rw [Polynomial.coeff_monomial]
    by_cases h : u.1.length = n <;> simp [h]
  have hsys : A_ps *ᵥ W = fun u ↦ toPS (b_poly u) := by
    funext u
    rw [Matrix.mulVec, dotProduct]
    have hterm : ∀ w : CleanState M k,
        A_ps u w * W w =
          (if u = w then W w else 0) -
            PowerSeries.X * PowerSeries.C (transferMatrix M wt hk1 u w) * W w := by
      intro w
      change toPS (transferPolyMatrix M wt hk1 u w) * W w = _
      rw [transferPolyMatrix_apply, map_sub, map_mul]
      have hX : toPS Polynomial.X = PowerSeries.X := by
        change (Polynomial.X : Polynomial (LaurentPolynomial R)).toPowerSeries = PowerSeries.X
        exact Polynomial.coe_X
      have hC : toPS (Polynomial.C (transferMatrix M wt hk1 u w)) =
          PowerSeries.C (transferMatrix M wt hk1 u w) := by
        change (Polynomial.C (transferMatrix M wt hk1 u w)).toPowerSeries = _
        exact Polynomial.coe_C _
      rw [hX, hC, sub_mul]
      congr 1
      by_cases huw : u = w <;> simp [huw]
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq Finset.univ u]
    simp only [Finset.mem_univ, ↓reduceIte]
    have hrec := transferMatrix_system M wt hk1 h2m u
    rw [hb_eq u]
    exact sub_eq_of_eq_add hrec
  have hcramer : A_ps.det • W = fun u ↦ toPS ((A_poly.adjugate *ᵥ b_poly) u) := by
    have h1 := congrArg (A_ps.adjugate *ᵥ ·) hsys
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
      Matrix.one_mulVec] at h1
    rw [h1]
    funext u
    have hadj : A_ps.adjugate = A_poly.adjugate.map toPS := (RingHom.map_adjugate toPS A_poly).symm
    rw [hadj]
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul]
  have hdet_eq : A_ps.det = toLaurentPS R Q.toPowerSeries := by
    have h1 : A_ps.det = toPS A_poly.det := (RingHom.map_det toPS A_poly).symm
    rw [h1, ← hQ_map, toLaurentPS_toPowerSeries]
    rfl
  let P_laurent : Polynomial (LaurentPolynomial R) :=
    Polynomial.map Polynomial.toLaurent (Q * shortWordsPoly M wt k) +
      ∑ u : CleanState M k, (A_poly.adjugate *ᵥ b_poly) u
  have hQ_mul_eq :
      toLaurentPS R (Q.toPowerSeries * weightedCleanWordPS M wt) = P_laurent.toPowerSeries := by
    rw [weightedCleanWordPS_eq_short_add_sum M wt k, mul_add, map_add]
    have hshort :
        toLaurentPS R (Q.toPowerSeries * shortWordsPS M wt k) =
          (Polynomial.map Polynomial.toLaurent (Q * shortWordsPoly M wt k)).toPowerSeries := by
      rw [← shortWordsPoly_toPowerSeries M wt k, ← Polynomial.coe_mul, toLaurentPS_toPowerSeries]
    have hlong :
        toLaurentPS R
            (Q.toPowerSeries *
              ∑ v ∈ cleanWordsOfLength M k, weightedCleanWordPrefixPS M wt v) =
          (∑ u : CleanState M k, (A_poly.adjugate *ᵥ b_poly) u).toPowerSeries := by
      rw [map_mul, map_sum, Finset.mul_sum]
      have hattach :
          (∑ v ∈ cleanWordsOfLength M k,
              toLaurentPS R Q.toPowerSeries *
                toLaurentPS R (weightedCleanWordPrefixPS M wt v)) =
            ∑ u : CleanState M k, toLaurentPS R Q.toPowerSeries * W u := by
        rw [← Finset.sum_attach (cleanWordsOfLength M k)
          (fun v ↦ toLaurentPS R Q.toPowerSeries *
            toLaurentPS R (weightedCleanWordPrefixPS M wt v))]
        rfl
      rw [hattach]
      have hterm : ∀ u : CleanState M k,
          toLaurentPS R Q.toPowerSeries * W u = toPS ((A_poly.adjugate *ᵥ b_poly) u) := by
        intro u
        rw [← hdet_eq]
        exact congrFun hcramer u
      simp_rw [hterm]
      rw [← map_sum]
      rfl
    rw [hshort, hlong]
    change _ = toPS P_laurent
    dsimp only [P_laurent]
    rw [map_add]
    rfl
  let F : PowerSeries (Polynomial R) := Q.toPowerSeries * weightedCleanWordPS M wt
  let N : ℕ := P_laurent.natDegree + 1
  let P : Polynomial (Polynomial R) :=
    ∑ i ∈ Finset.range N, Polynomial.monomial i (PowerSeries.coeff i F)
  refine ⟨P, Q, hQ0, ?_⟩
  refine PowerSeries.ext (fun n ↦ ?_)
  change PowerSeries.coeff n F = PowerSeries.coeff n P.toPowerSeries
  rw [Polynomial.coeff_coe]
  dsimp only [P]
  change _ = Polynomial.lcoeff (Polynomial R) n _
  rw [map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
  by_cases hn : n < N
  · rw [Finset.sum_eq_single n]
    · simp
    · intro i _ hin
      simp [hin]
    · intro hnot
      exact absurd (Finset.mem_range.mpr hn) hnot
  · trans 0
    · have hdeg : P_laurent.natDegree < n := by omega
      have hcoeff0 : (PowerSeries.coeff n F).toLaurent = (0 : Polynomial R).toLaurent := by
        rw [← coeff_toLaurentPS, hQ_mul_eq, Polynomial.coeff_coe,
          Polynomial.coeff_eq_zero_of_natDegree_lt hdeg, map_zero]
      exact LaurentPolynomial.leftInverse_trunc_toLaurent.injective hcoeff0
    · symm
      refine Finset.sum_eq_zero (fun i hi ↦ ?_)
      have hilt : i < N := Finset.mem_range.mp hi
      have hin : i ≠ n := by omega
      simp [hin]

end PowerSeriesRationality

/-! ### Polynomial embeddings and rationality of multivariate generating functions -/

section MultivariateRationality

/-- Canonical ring homomorphism `Polynomial (Polynomial R) →+* MvPolynomial (Fin 2) R` sending the
outer indeterminate to `X 0`, the inner indeterminate to `X 1`, and scalars to constants. -/
noncomputable def polyPolyToMvBiv (R : Type*) [CommRing R] :
    Polynomial (Polynomial R) →+* MvPolynomial (Fin 2) R :=
  Polynomial.eval₂RingHom
    (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 1))
    (MvPolynomial.X 0)

@[simp]
theorem polyPolyToMvBiv_X (R : Type*) [CommRing R] :
    polyPolyToMvBiv R Polynomial.X = MvPolynomial.X 0 := by
  simp [polyPolyToMvBiv]

@[simp]
theorem polyPolyToMvBiv_C_X (R : Type*) [CommRing R] :
    polyPolyToMvBiv R (Polynomial.C Polynomial.X) = MvPolynomial.X 1 := by
  simp [polyPolyToMvBiv]

@[simp]
theorem polyPolyToMvBiv_C_C (R : Type*) [CommRing R] (r : R) :
    polyPolyToMvBiv R (Polynomial.C (Polynomial.C r)) = MvPolynomial.C r := by
  simp [polyPolyToMvBiv]

/-- `polyPolyToMvBiv` commutes with the coercions to multivariate and univariate power series via
`bivariateToMv`. -/
theorem coe_polyPolyToMvBiv (R : Type*) [CommRing R] (P : Polynomial (Polynomial R)) :
    (polyPolyToMvBiv R P : MvPowerSeries (Fin 2) R) = bivariateToMv R P.toPowerSeries := by
  have hhom :
      (MvPolynomial.coeToMvPowerSeries.ringHom (σ := Fin 2) (R := R)).comp (polyPolyToMvBiv R) =
        (bivariateToMv R).comp Polynomial.coeToPowerSeries.ringHom := by
    apply Polynomial.ringHom_ext'
    · apply Polynomial.ringHom_ext'
      · refine RingHom.ext fun r ↦ ?_
        change (polyPolyToMvBiv R (Polynomial.C (Polynomial.C r)) : MvPowerSeries (Fin 2) R) =
          bivariateToMv R (Polynomial.C (Polynomial.C r)).toPowerSeries
        rw [polyPolyToMvBiv_C_C, MvPolynomial.coe_C, Polynomial.coe_C, bivariateToMv_C_C]
      · change (polyPolyToMvBiv R (Polynomial.C Polynomial.X) : MvPowerSeries (Fin 2) R) =
          bivariateToMv R (Polynomial.C Polynomial.X).toPowerSeries
        rw [polyPolyToMvBiv_C_X, MvPolynomial.coe_X, Polynomial.coe_C, bivariateToMv_C_X]
    · change (polyPolyToMvBiv R Polynomial.X : MvPowerSeries (Fin 2) R) =
        bivariateToMv R Polynomial.X.toPowerSeries
      rw [polyPolyToMvBiv_X, MvPolynomial.coe_X, Polynomial.coe_X, bivariateToMv_X]
  exact RingHom.congr_fun hhom P

@[simp]
theorem constantCoeff_polyPolyToMvBiv (R : Type*) [CommRing R] (Q : Polynomial (Polynomial R)) :
    MvPolynomial.constantCoeff (polyPolyToMvBiv R Q) = (Q.coeff 0).coeff 0 := by
  have h := congrArg (MvPowerSeries.coeff (0 : Fin 2 →₀ ℕ)) (coe_polyPolyToMvBiv R Q)
  simpa [MvPolynomial.coeff_coe, Polynomial.coeff_coe, MvPolynomial.constantCoeff_eq] using h

/-- Canonical ring homomorphism
`Polynomial (Polynomial (MvPolynomial A R)) →+* MvPolynomial (Fin 2 ⊕ A) R` sending the outer
indeterminate to `X (Sum.inl 0)`, the middle indeterminate to `X (Sum.inl 1)`, and inner
polynomials via `MvPolynomial.rename Sum.inr`. -/
noncomputable def polyPolyToMvTriv (A R : Type*) [CommRing R] :
    Polynomial (Polynomial (MvPolynomial A R)) →+* MvPolynomial (Fin 2 ⊕ A) R :=
  Polynomial.eval₂RingHom
    (Polynomial.eval₂RingHom
      (MvPolynomial.rename (Sum.inr : A → Fin 2 ⊕ A)).toRingHom
      (MvPolynomial.X (Sum.inl 1)))
    (MvPolynomial.X (Sum.inl 0))

@[simp]
theorem polyPolyToMvTriv_X (A R : Type*) [CommRing R] :
    polyPolyToMvTriv A R Polynomial.X = MvPolynomial.X (Sum.inl 0) := by
  simp [polyPolyToMvTriv]

@[simp]
theorem polyPolyToMvTriv_C_X (A R : Type*) [CommRing R] :
    polyPolyToMvTriv A R (Polynomial.C Polynomial.X) = MvPolynomial.X (Sum.inl 1) := by
  simp [polyPolyToMvTriv]

@[simp]
theorem polyPolyToMvTriv_C_C (A R : Type*) [CommRing R] (p : MvPolynomial A R) :
    polyPolyToMvTriv A R (Polynomial.C (Polynomial.C p)) = MvPolynomial.rename Sum.inr p := by
  simp [polyPolyToMvTriv]

private theorem trivariateToMv_X (A R : Type*) [CommRing R] :
    trivariateToMv A R (PowerSeries.X : PowerSeries (Polynomial (MvPolynomial A R))) =
      MvPowerSeries.X (Sum.inl 0) := by
  classical
  ext e
  rw [coeff_trivariateToMv, PowerSeries.coeff_X, MvPowerSeries.coeff_X]
  have hiff : e = Finsupp.single (Sum.inl 0 : Fin 2 ⊕ A) 1 ↔
      e (Sum.inl 0) = 1 ∧ e (Sum.inl 1) = 0 ∧
        e.comapDomain Sum.inr Sum.inr_injective.injOn = 0 := by
    constructor
    · rintro rfl
      refine ⟨by simp, by simp, ?_⟩
      ext a
      simp
    · rintro ⟨h0, h1, hr⟩
      ext s
      rcases s with i | a
      · fin_cases i <;> simpa
      · have ha := congrArg (fun d : A →₀ ℕ ↦ d a) hr
        simpa using ha
  by_cases h0 : e (Sum.inl 0) = 1
  · by_cases h1 : e (Sum.inl 1) = 0
    · by_cases hr : e.comapDomain Sum.inr Sum.inr_injective.injOn = 0
      · have he : e = Finsupp.single (Sum.inl 0 : Fin 2 ⊕ A) 1 := hiff.mpr ⟨h0, h1, hr⟩
        simp [he]
      · have he : e ≠ Finsupp.single (Sum.inl 0 : Fin 2 ⊕ A) 1 := fun h ↦ hr (hiff.mp h).2.2
        simp [h0, h1, he, MvPolynomial.coeff_one, Ne.symm hr]
    · have he : e ≠ Finsupp.single (Sum.inl 0 : Fin 2 ⊕ A) 1 := fun h ↦ h1 (hiff.mp h).2.1
      simp [h0, he, Polynomial.coeff_one, h1]
  · have he : e ≠ Finsupp.single (Sum.inl 0 : Fin 2 ⊕ A) 1 := fun h ↦ h0 (hiff.mp h).1
    simp [h0, he]

private theorem trivariateToMv_C_X (A R : Type*) [CommRing R] :
    trivariateToMv A R
        (PowerSeries.C (Polynomial.X : Polynomial (MvPolynomial A R))) =
      MvPowerSeries.X (Sum.inl 1) := by
  classical
  ext e
  rw [coeff_trivariateToMv, PowerSeries.coeff_C, MvPowerSeries.coeff_X]
  have hiff : e = Finsupp.single (Sum.inl 1 : Fin 2 ⊕ A) 1 ↔
      e (Sum.inl 0) = 0 ∧ e (Sum.inl 1) = 1 ∧
        e.comapDomain Sum.inr Sum.inr_injective.injOn = 0 := by
    constructor
    · rintro rfl
      refine ⟨by simp, by simp, ?_⟩
      ext a
      simp
    · rintro ⟨h0, h1, hr⟩
      ext s
      rcases s with i | a
      · fin_cases i <;> simpa
      · have ha := congrArg (fun d : A →₀ ℕ ↦ d a) hr
        simpa using ha
  by_cases h0 : e (Sum.inl 0) = 0
  · by_cases h1 : e (Sum.inl 1) = 1
    · by_cases hr : e.comapDomain Sum.inr Sum.inr_injective.injOn = 0
      · have he : e = Finsupp.single (Sum.inl 1 : Fin 2 ⊕ A) 1 := hiff.mpr ⟨h0, h1, hr⟩
        simp [he]
      · have he : e ≠ Finsupp.single (Sum.inl 1 : Fin 2 ⊕ A) 1 := fun h ↦ hr (hiff.mp h).2.2
        simp [h0, h1, he, MvPolynomial.coeff_one, Ne.symm hr]
    · have he : e ≠ Finsupp.single (Sum.inl 1 : Fin 2 ⊕ A) 1 := fun h ↦ h1 (hiff.mp h).2.1
      simp [h0, he, Polynomial.coeff_X, Ne.symm h1]
  · have he : e ≠ Finsupp.single (Sum.inl 1 : Fin 2 ⊕ A) 1 := fun h ↦ h0 (hiff.mp h).1
    simp [h0, he]

private theorem trivariateToMv_C_C_C (A R : Type*) [CommRing R] (r : R) :
    trivariateToMv A R
        (PowerSeries.C (Polynomial.C (MvPolynomial.C r : MvPolynomial A R))) =
      MvPowerSeries.C r := by
  classical
  ext e
  rw [coeff_trivariateToMv, PowerSeries.coeff_C, MvPowerSeries.coeff_C]
  have hiff : e = 0 ↔
      e (Sum.inl 0) = 0 ∧ e (Sum.inl 1) = 0 ∧
        e.comapDomain Sum.inr Sum.inr_injective.injOn = 0 := by
    constructor
    · rintro rfl
      simp
    · rintro ⟨h0, h1, hr⟩
      ext s
      rcases s with i | a
      · fin_cases i <;> simpa
      · have ha := congrArg (fun d : A →₀ ℕ ↦ d a) hr
        simpa using ha
  by_cases h0 : e (Sum.inl 0) = 0
  · by_cases h1 : e (Sum.inl 1) = 0
    · by_cases hr : e.comapDomain Sum.inr Sum.inr_injective.injOn = 0
      · have he : e = 0 := hiff.mpr ⟨h0, h1, hr⟩
        simp [he]
      · have he : e ≠ 0 := fun h ↦ hr (hiff.mp h).2.2
        simp [h0, h1, he, MvPolynomial.coeff_C, Ne.symm hr]
    · have he : e ≠ 0 := fun h ↦ h1 (hiff.mp h).2.1
      simp [h0, he, Polynomial.coeff_C, h1]
  · have he : e ≠ 0 := fun h ↦ h0 (hiff.mp h).1
    simp [h0, he]

private theorem trivariateToMv_C_C_X (A R : Type*) [CommRing R] (a : A) :
    trivariateToMv A R
        (PowerSeries.C (Polynomial.C (MvPolynomial.X a : MvPolynomial A R))) =
      MvPowerSeries.X (Sum.inr a) := by
  classical
  ext e
  rw [coeff_trivariateToMv, PowerSeries.coeff_C, MvPowerSeries.coeff_X]
  have hiff : e = Finsupp.single (Sum.inr a : Fin 2 ⊕ A) 1 ↔
      e (Sum.inl 0) = 0 ∧ e (Sum.inl 1) = 0 ∧
        e.comapDomain Sum.inr Sum.inr_injective.injOn = Finsupp.single a 1 := by
    constructor
    · rintro rfl
      refine ⟨by simp, by simp, ?_⟩
      ext b
      simp [Finsupp.single_apply]
    · rintro ⟨h0, h1, hr⟩
      ext s
      rcases s with i | b
      · fin_cases i <;> simpa
      · have hb := congrArg (fun d : A →₀ ℕ ↦ d b) hr
        simpa [Finsupp.single_apply] using hb
  by_cases h0 : e (Sum.inl 0) = 0
  · by_cases h1 : e (Sum.inl 1) = 0
    · by_cases hr : e.comapDomain Sum.inr Sum.inr_injective.injOn = Finsupp.single a 1
      · have he : e = Finsupp.single (Sum.inr a : Fin 2 ⊕ A) 1 := hiff.mpr ⟨h0, h1, hr⟩
        simp [he, MvPolynomial.coeff_X]
      · have he : e ≠ Finsupp.single (Sum.inr a : Fin 2 ⊕ A) 1 := fun h ↦ hr (hiff.mp h).2.2
        simp [h0, h1, he, MvPolynomial.coeff_X, Ne.symm hr]
    · have he : e ≠ Finsupp.single (Sum.inr a : Fin 2 ⊕ A) 1 := fun h ↦ h1 (hiff.mp h).2.1
      simp [h0, he, Polynomial.coeff_C, h1]
  · have he : e ≠ Finsupp.single (Sum.inr a : Fin 2 ⊕ A) 1 := fun h ↦ h0 (hiff.mp h).1
    simp [h0, he]

/-- `polyPolyToMvTriv` commutes with the coercions to multivariate and univariate power series via
`trivariateToMv`. -/
theorem coe_polyPolyToMvTriv (A R : Type*) [CommRing R]
    (P : Polynomial (Polynomial (MvPolynomial A R))) :
    (polyPolyToMvTriv A R P : MvPowerSeries (Fin 2 ⊕ A) R) =
      trivariateToMv A R P.toPowerSeries := by
  have hhom :
      (MvPolynomial.coeToMvPowerSeries.ringHom (σ := Fin 2 ⊕ A) (R := R)).comp
          (polyPolyToMvTriv A R) =
        (trivariateToMv A R).comp Polynomial.coeToPowerSeries.ringHom := by
    apply Polynomial.ringHom_ext'
    · apply Polynomial.ringHom_ext'
      · apply MvPolynomial.ringHom_ext'
        · refine RingHom.ext fun r ↦ ?_
          change (polyPolyToMvTriv A R (Polynomial.C (Polynomial.C (MvPolynomial.C r))) :
              MvPowerSeries (Fin 2 ⊕ A) R) =
            trivariateToMv A R (Polynomial.C (Polynomial.C (MvPolynomial.C r))).toPowerSeries
          rw [polyPolyToMvTriv_C_C, MvPolynomial.rename_C, MvPolynomial.coe_C,
            Polynomial.coe_C, trivariateToMv_C_C_C]
        · intro a
          change (polyPolyToMvTriv A R (Polynomial.C (Polynomial.C (MvPolynomial.X a))) :
              MvPowerSeries (Fin 2 ⊕ A) R) =
            trivariateToMv A R (Polynomial.C (Polynomial.C (MvPolynomial.X a))).toPowerSeries
          rw [polyPolyToMvTriv_C_C, MvPolynomial.rename_X, MvPolynomial.coe_X,
            Polynomial.coe_C, trivariateToMv_C_C_X]
      · change (polyPolyToMvTriv A R (Polynomial.C Polynomial.X) : MvPowerSeries (Fin 2 ⊕ A) R) =
          trivariateToMv A R (Polynomial.C Polynomial.X).toPowerSeries
        rw [polyPolyToMvTriv_C_X, MvPolynomial.coe_X, Polynomial.coe_C, trivariateToMv_C_X]
    · change (polyPolyToMvTriv A R Polynomial.X : MvPowerSeries (Fin 2 ⊕ A) R) =
        trivariateToMv A R Polynomial.X.toPowerSeries
      rw [polyPolyToMvTriv_X, MvPolynomial.coe_X, Polynomial.coe_X, trivariateToMv_X]
  exact RingHom.congr_fun hhom P

@[simp]
theorem constantCoeff_polyPolyToMvTriv (A R : Type*) [CommRing R]
    (Q : Polynomial (Polynomial (MvPolynomial A R))) :
    MvPolynomial.constantCoeff (polyPolyToMvTriv A R Q) =
      MvPolynomial.constantCoeff ((Q.coeff 0).coeff 0) := by
  have h := congrArg (MvPowerSeries.coeff (0 : (Fin 2 ⊕ A) →₀ ℕ)) (coe_polyPolyToMvTriv A R Q)
  simpa [MvPolynomial.coeff_coe, Polynomial.coeff_coe, MvPolynomial.constantCoeff_eq] using h

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- The bivariate clean-word generating function `cleanWordGF M` satisfies `Q * cleanWordGF M = P`
for multivariate polynomials `P Q : MvPolynomial (Fin 2) ℤ` with `constantCoeff Q = 1`. -/
theorem cleanWordGF_exists_poly_mul (M : Finset (List A)) :
    ∃ P Q : MvPolynomial (Fin 2) ℤ,
      MvPolynomial.constantCoeff Q = 1 ∧
      (Q : MvPowerSeries (Fin 2) ℤ) * cleanWordGF M = P := by
  obtain ⟨P, Q, hQ0, hPQ⟩ := weightedCleanWordPS_rational_poly M (fun _ : A ↦ (1 : ℤ))
  refine ⟨polyPolyToMvBiv ℤ P, polyPolyToMvBiv ℤ Q, ?_, ?_⟩
  · rw [constantCoeff_polyPolyToMvBiv, hQ0, Polynomial.coeff_one]
    simp
  · rw [coe_polyPolyToMvBiv, coe_polyPolyToMvBiv, ← bivariateToMv_weightedCleanWordPS,
      ← map_mul, hPQ]

/-- Main rationality theorem: for every finite alphabet `A` and every finite set `M` of forbidden
words, the bivariate clean-word generating function `cleanWordGF M` is rational. -/
theorem cleanWordGF_isRational (M : Finset (List A)) : (cleanWordGF M).IsRational := by
  obtain ⟨P, Q, hQ1, hPQ⟩ := cleanWordGF_exists_poly_mul M
  exact ⟨P, Q, hQ1 ▸ isUnit_one, hPQ⟩

/-- The letter-weighted multivariate clean-word generating function `letterWeightedGF M` satisfies
`Q * letterWeightedGF M = P` for polynomials `P Q : MvPolynomial (Fin 2 ⊕ A) ℤ` with
`constantCoeff Q = 1`. -/
theorem letterWeightedGF_exists_poly_mul (M : Finset (List A)) :
    ∃ P Q : MvPolynomial (Fin 2 ⊕ A) ℤ,
      MvPolynomial.constantCoeff Q = 1 ∧
      (Q : MvPowerSeries (Fin 2 ⊕ A) ℤ) * letterWeightedGF M = P := by
  obtain ⟨P, Q, hQ0, hPQ⟩ :=
    weightedCleanWordPS_rational_poly M (fun a : A ↦ (MvPolynomial.X a : MvPolynomial A ℤ))
  refine ⟨polyPolyToMvTriv A ℤ P, polyPolyToMvTriv A ℤ Q, ?_, ?_⟩
  · rw [constantCoeff_polyPolyToMvTriv, hQ0, Polynomial.coeff_one]
    simp
  · rw [coe_polyPolyToMvTriv, coe_polyPolyToMvTriv, ← trivariateToMv_weightedCleanWordPS,
      ← map_mul, hPQ]

/-- Generalized rationality theorem: for every finite alphabet `A` and every finite set `M` of
forbidden words, the letter-weighted clean-word generating function `letterWeightedGF M` is
rational. -/
theorem letterWeightedGF_isRational (M : Finset (List A)) : (letterWeightedGF M).IsRational := by
  obtain ⟨P, Q, hQ1, hPQ⟩ := letterWeightedGF_exists_poly_mul M
  exact ⟨P, Q, hQ1 ▸ isUnit_one, hPQ⟩

end MultivariateRationality

end Papers.arxiv_2304_11253
