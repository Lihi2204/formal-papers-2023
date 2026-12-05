module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marina Avitabile, Sandro Mattarei, "The
   Artin-Hasse series and Laguerre polynomials modulo a prime", arXiv:2308.14736,
   https://arxiv.org/abs/2308.14736. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_14736.LaguerreSeries
public import Papers.arxiv_2308_14736.ExpMultisection
public import Papers.arxiv_2308_14736.CoefficientFormula

import Mathlib.Combinatorics.Enumerative.Stirling
import TauCeti.RingTheory.PowerSeries.Expand

/-!
# Main Theorems: Explicit `G(X^p)`, `F(X^p)`, `p = 2` Case, `G(X^p) G(-X^p) T(X) = X^p`, and `e_p`

Formalization (under standard Lean axioms) of the headline results of Marina Avitabile and Sandro
Mattarei, *The Artin-Hasse series and Laguerre polynomials modulo a prime*, `arXiv:2308.14736`:
Theorem 1 (Equations (2) and (3)), Remark 7, Proposition 2 (Equation (4)), Proposition 3, and
concrete small-prime non-vacuity checks at `p = 2, 3, 5`.

## Source correspondence

* `G_x_.tex` (`arXiv:2308.14736`):
  - Section 1 (Theorem 1, Proposition 2, Proposition 3, lines 204–249).
  - Section 3 (Proofs, lines 371–502).
-/

public section

open scoped BigOperators Nat

namespace Papers.arxiv_2308_14736

/-! ### Helper Identities Connecting Cartier-0 and `PowerSeries.mk` -/

/-- The residue-zero Cartier component of `artinHasseMod p` has `n`-th coefficient `a_{np}`. -/
theorem cartier_zero_artinHasseMod (p : ℕ) [Fact p.Prime] :
    PowerSeries.cartier (ZMod p) p 0 (artinHasseMod p) =
      PowerSeries.mk fun n ↦ artinHasseModCoeff p (n * p) := by
  ext n
  rw [PowerSeries.coeff_cartier, add_zero, PowerSeries.coeff_mk, mul_comm p n,
    artinHasseModCoeff_def]

/-- Expanding `cartier 0 (artinHasseMod p)` yields `∑_{p ∣ m} a_m X^m`. -/
theorem expand_cartier_zero_artinHasseMod_eq (p : ℕ) [hp : Fact p.Prime] :
    PowerSeries.expand p hp.out.ne_zero (PowerSeries.cartier (ZMod p) p 0 (artinHasseMod p)) =
      PowerSeries.mk fun m ↦ if p ∣ m then artinHasseModCoeff p m else 0 := by
  ext m; rw [PowerSeries.coeff_expand, PowerSeries.coeff_mk]
  split_ifs with h
  · rw [PowerSeries.coeff_cartier, add_zero, Nat.mul_div_cancel' h, artinHasseModCoeff_def]
  · rfl

/-- For odd `p`, rescaling `expand p (cartier 0 E_p)` by `-1` inserts `(-1)^n` on `a_{np}`. -/
theorem rescale_neg_one_expand_cartier_zero_artinHasseMod {p : ℕ} [hp : Fact p.Prime]
    (hp2 : p ≠ 2) :
    PowerSeries.rescale (-1 : ZMod p)
        (PowerSeries.expand p hp.out.ne_zero
          (PowerSeries.cartier (ZMod p) p 0 (artinHasseMod p))) =
      PowerSeries.expand p hp.out.ne_zero
        (PowerSeries.mk fun n ↦ (-1 : ZMod p) ^ n * artinHasseModCoeff p (n * p)) := by
  rw [PowerSeries.rescale_expand, (hp.out.odd_of_ne_two hp2).neg_one_pow]
  congr 1; ext n
  rw [PowerSeries.coeff_rescale, PowerSeries.coeff_cartier, add_zero, PowerSeries.coeff_mk,
    mul_comm p n, artinHasseModCoeff_def]

/-- Expansion identity `T(X) = expand p (X + T(X))` over any commutative ring `R`. -/
theorem frobeniusTail_eq_expand_X_add (p : ℕ) [hp : Fact p.Prime] (R : Type*) [CommRing R] :
    frobeniusTail p R =
      PowerSeries.expand p hp.out.ne_zero (PowerSeries.X + frobeniusTail p R) := by
  rw [map_add, PowerSeries.expand_X, ← frobeniusTail_eq_X_pow_add_expand hp.out.one_lt R]

private lemma frobeniusTail_mul_one_sub_pow (p : ℕ) [hp : Fact p.Prime] :
    frobeniusTail p (ZMod p) * (1 - frobeniusTail p (ZMod p) ^ (p - 1)) = PowerSeries.X ^ p := by
  calc
    frobeniusTail p (ZMod p) * (1 - frobeniusTail p (ZMod p) ^ (p - 1))
        = frobeniusTail p (ZMod p) - frobeniusTail p (ZMod p) ^ (p - 1 + 1) := by
          rw [mul_sub, mul_one, ← pow_succ']
    _ = frobeniusTail p (ZMod p) - frobeniusTail p (ZMod p) ^ p := by
          rw [Nat.sub_add_cancel hp.out.pos]
    _ = PowerSeries.X ^ p := frobeniusTail_sub_pow_eq_X_pow p (ZMod p)

/-- `(X + T(X)) * cartier 0 S(X) = X` in `(ZMod p)⟦X⟧`. -/
theorem X_add_frobeniusTail_mul_cartier_zero_laguerreSeries (p : ℕ) [hp : Fact p.Prime] :
    (PowerSeries.X + frobeniusTail p (ZMod p)) *
        PowerSeries.cartier (ZMod p) p 0 (laguerreSeries p) = PowerSeries.X := by
  apply PowerSeries.expand_injective p hp.out.ne_zero
  rw [map_mul, ← frobeniusTail_eq_expand_X_add p (ZMod p), expand_cartier_zero_laguerreSeries,
    PowerSeries.expand_X, frobeniusTail_mul_one_sub_pow p]

/-- `(X + T(X)) * cartier 0 (S(-X)) = X` in `(ZMod p)⟦X⟧`. -/
theorem X_add_frobeniusTail_mul_cartier_zero_rescale_neg_one_laguerreSeries (p : ℕ)
    [hp : Fact p.Prime] :
    (PowerSeries.X + frobeniusTail p (ZMod p)) *
        PowerSeries.cartier (ZMod p) p 0
          (PowerSeries.rescale (-1 : ZMod p) (laguerreSeries p)) = PowerSeries.X := by
  apply PowerSeries.expand_injective p hp.out.ne_zero
  rw [map_mul, ← frobeniusTail_eq_expand_X_add p (ZMod p),
    expand_cartier_zero_rescale_neg_one_laguerreSeries, PowerSeries.expand_X,
    frobeniusTail_mul_one_sub_pow p]

/-! ### Theorem `\label{thm:G}` (`\eqref{eq:G}` and `\eqref{eq:F}`) -/

private lemma expand_mk_neg_artinHasseModCoeff {p : ℕ} [hp : Fact p.Prime] :
    PowerSeries.expand p hp.out.ne_zero
        (PowerSeries.mk fun n ↦ (-1 : ZMod p) ^ n * artinHasseModCoeff p (n * p)) =
      PowerSeries.mk fun m ↦
        if p ∣ m then (-1 : ZMod p) ^ (m / p) * artinHasseModCoeff p m else 0 := by
  ext m; by_cases h : p ∣ m
  · simp [PowerSeries.coeff_expand, h, Nat.div_mul_cancel h]
  · simp [PowerSeries.coeff_expand, h]

/-- For an odd prime `p`, `cartier 0 (E_p(-X)) = G(X)`. -/
theorem cartier_zero_rescale_neg_one_artinHasseMod_eq_laguerreFactorG {p : ℕ} [hp : Fact p.Prime]
    (hp2 : p ≠ 2) :
    PowerSeries.cartier (ZMod p) p 0 (PowerSeries.rescale (-1 : ZMod p) (artinHasseMod p)) =
      laguerreFactorG p := by
  have hprod :
      PowerSeries.X ^ p * PowerSeries.rescale (-1 : ZMod p) (artinHasseMod p) =
        PowerSeries.expand p hp.out.ne_zero
            (laguerreFactorG p * (PowerSeries.X + frobeniusTail p (ZMod p))) *
          PowerSeries.rescale (-1 : ZMod p) (laguerreSeries p) := by
    have h1 := frobeniusTail_mul_laguerreSeries_mul_rescale_neg_one p
    have hS := laguerreSeries_eq_artinHasseMod_mul_expand p
    have hT := frobeniusTail_eq_expand_X_add p (ZMod p)
    have hE := artinHasseMod_mul_rescale_neg_one hp2
    calc
      PowerSeries.X ^ p * PowerSeries.rescale (-1 : ZMod p) (artinHasseMod p)
          = frobeniusTail p (ZMod p) *
              (artinHasseMod p * PowerSeries.expand p hp.out.ne_zero (laguerreFactorG p)) *
              PowerSeries.rescale (-1 : ZMod p) (laguerreSeries p) *
              PowerSeries.rescale (-1 : ZMod p) (artinHasseMod p) := by
            rw [← h1]; conv_lhs => enter [1, 1, 2]; rw [hS]
      _ = (artinHasseMod p * PowerSeries.rescale (-1 : ZMod p) (artinHasseMod p)) *
            (PowerSeries.expand p hp.out.ne_zero (laguerreFactorG p) *
              frobeniusTail p (ZMod p)) *
            PowerSeries.rescale (-1 : ZMod p) (laguerreSeries p) := by ring
      _ = PowerSeries.expand p hp.out.ne_zero
              (laguerreFactorG p * (PowerSeries.X + frobeniusTail p (ZMod p))) *
            PowerSeries.rescale (-1 : ZMod p) (laguerreSeries p) := by
            rw [hE, one_mul, map_mul]; conv_lhs => enter [1, 2]; rw [hT]
  have hcart := congrArg (PowerSeries.cartier (ZMod p) p 0) hprod
  rw [← PowerSeries.expand_X (p := p) (hp := hp.out.ne_zero),
    PowerSeries.cartier_expand_mul p 0 hp.out.ne_zero hp.out.pos,
    PowerSeries.cartier_expand_mul p 0 hp.out.ne_zero hp.out.pos, mul_assoc,
    X_add_frobeniusTail_mul_cartier_zero_rescale_neg_one_laguerreSeries p,
    mul_comm (laguerreFactorG p) PowerSeries.X] at hcart
  exact PowerSeries.X_mul_cancel hcart

/-- Explicit coefficient formula `(laguerreFactorG p).coeff n = (-1)^n * a_{np}` (`p ≠ 2`). -/
theorem coeff_laguerreFactorG {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (n : ℕ) :
    (laguerreFactorG p).coeff n = (-1 : ZMod p) ^ n * artinHasseModCoeff p (n * p) := by
  rw [← cartier_zero_rescale_neg_one_artinHasseMod_eq_laguerreFactorG hp2,
    PowerSeries.coeff_cartier, add_zero, PowerSeries.coeff_rescale, mul_comm p n, pow_mul',
    (hp.out.odd_of_ne_two hp2).neg_one_pow, artinHasseModCoeff_def]

/-- Explicit power-series formula `laguerreFactorG p = ∑ (-1)^n a_{np} X^n` (`p ≠ 2`). -/
theorem laguerreFactorG_eq {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) :
    laguerreFactorG p =
      PowerSeries.mk fun n ↦ (-1 : ZMod p) ^ n * artinHasseModCoeff p (n * p) := by
  ext n; rw [coeff_laguerreFactorG hp2 n, PowerSeries.coeff_mk]

/-- **Theorem `\label{thm:G}`, Equation `\eqref{eq:G}` (`G_x_.tex`, lines 208–210)**:
for an odd prime `p`, $L_{p-1}^{(-T(X))}(X) = E_p(X) \sum_{n=0}^\infty (-1)^n a_{np} X^{np}$. -/
theorem laguerreSeries_eq_artinHasseMod_mul_sum_neg {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) :
    laguerreSeries p =
      artinHasseMod p *
        PowerSeries.expand p hp.out.ne_zero
          (PowerSeries.mk fun n ↦ (-1 : ZMod p) ^ n * artinHasseModCoeff p (n * p)) := by
  rw [← laguerreFactorG_eq hp2, ← laguerreSeries_eq_artinHasseMod_mul_expand p]

/-- Direct `PowerSeries.mk` form of Equation `\eqref{eq:G}` without `PowerSeries.expand`. -/
theorem laguerreSeries_eq_artinHasseMod_mul_mk_neg {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) :
    laguerreSeries p =
      artinHasseMod p *
        PowerSeries.mk
          fun m ↦ if p ∣ m then (-1 : ZMod p) ^ (m / p) * artinHasseModCoeff p m else 0 := by
  rw [laguerreSeries_eq_artinHasseMod_mul_sum_neg hp2, expand_mk_neg_artinHasseModCoeff]

/-- Cartier-0 relation `X * F(X) = (X + T(X)) * cartier 0 E_p(X)` for every prime `p`. -/
theorem X_mul_laguerreFactorF (p : ℕ) [hp : Fact p.Prime] :
    PowerSeries.X * laguerreFactorF p =
      (PowerSeries.X + frobeniusTail p (ZMod p)) *
        PowerSeries.cartier (ZMod p) p 0 (artinHasseMod p) := by
  have hmul :
      PowerSeries.expand p hp.out.ne_zero
            (laguerreFactorF p * (PowerSeries.X + frobeniusTail p (ZMod p))) *
          laguerreSeries p =
        PowerSeries.expand p hp.out.ne_zero (PowerSeries.X + frobeniusTail p (ZMod p)) *
          artinHasseMod p := by
    rw [map_mul, ← frobeniusTail_eq_expand_X_add p (ZMod p)]
    calc
      PowerSeries.expand p hp.out.ne_zero (laguerreFactorF p) * frobeniusTail p (ZMod p) *
            laguerreSeries p
          = frobeniusTail p (ZMod p) *
              (laguerreSeries p * PowerSeries.expand p hp.out.ne_zero (laguerreFactorF p)) := by
            ring
      _ = frobeniusTail p (ZMod p) * artinHasseMod p := by
            rw [laguerreSeries_mul_expand_eq_artinHasseMod p]
  have hcart := congrArg (PowerSeries.cartier (ZMod p) p 0) hmul
  rw [PowerSeries.cartier_expand_mul p 0 hp.out.ne_zero hp.out.pos,
    PowerSeries.cartier_expand_mul p 0 hp.out.ne_zero hp.out.pos, mul_assoc,
    X_add_frobeniusTail_mul_cartier_zero_laguerreSeries p, mul_comm (laguerreFactorF p)] at hcart
  exact hcart

/-- All-prime form of Equation `\eqref{eq:F}` (valid for `p = 2` as well as odd primes). -/
theorem laguerreSeries_mul_frobeniusTail_mul_expand_eq_of_prime (p : ℕ) [hp : Fact p.Prime] :
    laguerreSeries p * frobeniusTail p (ZMod p) *
        PowerSeries.expand p hp.out.ne_zero
          (PowerSeries.mk fun n ↦ artinHasseModCoeff p (n * p)) =
      PowerSeries.X ^ p * artinHasseMod p := by
  have hexp := congrArg (PowerSeries.expand p hp.out.ne_zero) (X_mul_laguerreFactorF p)
  rw [map_mul, map_mul, PowerSeries.expand_X, ← frobeniusTail_eq_expand_X_add p (ZMod p),
    cartier_zero_artinHasseMod p] at hexp
  calc
    laguerreSeries p * frobeniusTail p (ZMod p) *
          PowerSeries.expand p hp.out.ne_zero
            (PowerSeries.mk fun n ↦ artinHasseModCoeff p (n * p))
        = laguerreSeries p *
            (PowerSeries.X ^ p * PowerSeries.expand p hp.out.ne_zero (laguerreFactorF p)) := by
          rw [mul_assoc, ← hexp]
    _ = PowerSeries.X ^ p * artinHasseMod p := by
          rw [mul_left_comm, laguerreSeries_mul_expand_eq_artinHasseMod p]

/-- **Theorem `\label{thm:G}`, Equation `\eqref{eq:F}` (`G_x_.tex`, lines 212–217)**:
for an odd prime `p`,
$L_{p-1}^{(-T(X))}(X) \cdot T(X) \cdot \sum_{n=0}^\infty a_{np} X^{np} = X^p E_p(X)$. -/
theorem laguerreSeries_mul_frobeniusTail_mul_expand_eq {p : ℕ} [hp : Fact p.Prime]
    (_hp2 : p ≠ 2) :
    laguerreSeries p * frobeniusTail p (ZMod p) *
        PowerSeries.expand p hp.out.ne_zero
          (PowerSeries.mk fun n ↦ artinHasseModCoeff p (n * p)) =
      PowerSeries.X ^ p * artinHasseMod p :=
  laguerreSeries_mul_frobeniusTail_mul_expand_eq_of_prime p

/-- Direct `PowerSeries.mk` form of Equation `\eqref{eq:F}` without `PowerSeries.expand`. -/
theorem laguerreSeries_mul_frobeniusTail_mul_mk_eq {p : ℕ} [hp : Fact p.Prime] (_hp2 : p ≠ 2) :
    laguerreSeries p * frobeniusTail p (ZMod p) *
        PowerSeries.mk (fun m ↦ if p ∣ m then artinHasseModCoeff p m else 0) =
      PowerSeries.X ^ p * artinHasseMod p := by
  rw [← expand_cartier_zero_artinHasseMod_eq p, cartier_zero_artinHasseMod p]
  exact laguerreSeries_mul_frobeniusTail_mul_expand_eq_of_prime p

/-! ### Remark `\label{rem:p=2}` (`G_x_.tex`, lines 430–444) -/

/-- **Remark `\label{rem:p=2}`**: for `p = 2`,
$E_2(X) = S(X) \sum_{n=0}^\infty a_{2n+1} X^{2n}$ in `(ZMod 2)⟦X⟧`. -/
theorem artinHasseMod_two_eq_laguerreSeries_two_mul :
    artinHasseMod 2 =
      laguerreSeries 2 *
        PowerSeries.expand 2 (by decide)
          (PowerSeries.mk fun n ↦ artinHasseModCoeff 2 (2 * n + 1)) := by
  classical
  set E2 : PowerSeries (ZMod 2) :=
    PowerSeries.expand 2 (by decide) (PowerSeries.mk fun n ↦ artinHasseModCoeff 2 (2 * n + 1))
  have hE2 : ∀ k, E2.coeff k = if 2 ∣ k then artinHasseModCoeff 2 (k + 1) else 0 := fun k ↦ by
    dsimp only [E2]; rw [PowerSeries.coeff_expand]
    split_ifs with h
    · rw [PowerSeries.coeff_mk, Nat.mul_div_cancel' h]
    · rfl
  ext m
  rw [← artinHasseModCoeff_def, laguerreSeries_two,
    show (1 + PowerSeries.X + frobeniusTail 2 (ZMod 2)) * E2 =
      E2 + PowerSeries.X * E2 + frobeniusTail 2 (ZMod 2) * E2 by ring, map_add, map_add]
  rcases Nat.even_or_odd' m with ⟨n, rfl | rfl⟩
  · have hE2e : E2.coeff (2 * n) = artinHasseModCoeff 2 (2 * n + 1) := by
      rw [hE2, ite_eq_left_iff.mpr fun h ↦ absurd (dvd_mul_right 2 n) h]
    have hXEe : (PowerSeries.X * E2).coeff (2 * n) = 0 := by
      rcases n with _ | n
      · rw [mul_zero, PowerSeries.coeff_zero_X_mul]
      · rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, PowerSeries.coeff_succ_X_mul, hE2,
          ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
    have hTEe : (frobeniusTail 2 (ZMod 2) * E2).coeff (2 * n) =
        ∑ i ∈ Finset.Icc 1 (2 * n + 1),
          if 2 ^ i ≤ 2 * n + 1 then artinHasseModCoeff 2 (2 * n + 1 - 2 ^ i) else 0 := by
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun k j ↦ (frobeniusTail 2 (ZMod 2)).coeff k * E2.coeff j)]
      set s₁ := (Finset.range (2 * n + 1)).filter (fun k ↦ ∃ i : ℕ, 1 ≤ i ∧ k = 2 ^ i)
      set s₂ := (Finset.Icc 1 (2 * n + 1)).filter (fun i ↦ 2 ^ i ≤ 2 * n)
      have hl : ∑ k ∈ Finset.range (2 * n + 1),
            (frobeniusTail 2 (ZMod 2)).coeff k * E2.coeff (2 * n - k) =
          ∑ k ∈ s₁, (frobeniusTail 2 (ZMod 2)).coeff k * E2.coeff (2 * n - k) := by
        refine (Finset.sum_subset (Finset.filter_subset _ _) fun k hk hnot ↦ ?_).symm
        rw [coeff_frobeniusTail,
          ite_eq_right_iff.mpr fun h ↦ absurd (Finset.mem_filter.mpr ⟨hk, h⟩) hnot, zero_mul]
      have hr : ∑ i ∈ Finset.Icc 1 (2 * n + 1),
            (if 2 ^ i ≤ 2 * n + 1 then artinHasseModCoeff 2 (2 * n + 1 - 2 ^ i) else 0) =
          ∑ i ∈ s₂, artinHasseModCoeff 2 (2 * n + 1 - 2 ^ i) := by
        rw [← Finset.sum_filter (s := Finset.Icc 1 (2 * n + 1)) (p := fun i ↦ 2 ^ i ≤ 2 * n + 1)]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext i; simp only [s₂, Finset.mem_filter, Finset.mem_Icc]
        refine and_congr_right fun hi ↦ ⟨fun hle ↦ ?_, fun hle ↦ by omega⟩
        have : 2 ∣ 2 ^ i := dvd_pow_self 2 (by omega)
        omega
      rw [hl, hr]
      refine (Finset.sum_nbij' (fun i ↦ 2 ^ i) (fun k ↦ Nat.log 2 k)
        (fun i hi ↦ ?_) (fun k hk ↦ ?_) (fun i _ ↦ Nat.log_pow one_lt_two i)
        (fun k hk ↦ ?_) (fun i hi ↦ ?_)).symm
      · simp only [s₂, Finset.mem_filter, Finset.mem_Icc] at hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨i, hi.1.1, rfl⟩⟩
      · simp only [s₁, Finset.mem_filter, Finset.mem_range] at hk
        rcases hk.2 with ⟨j, hj1, rfl⟩; have := Nat.lt_pow_self one_lt_two (n := j)
        rw [Nat.log_pow one_lt_two]
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj1, by omega⟩, by omega⟩
      · simp only [s₁, Finset.mem_filter] at hk; rcases hk.2 with ⟨j, _, rfl⟩
        rw [Nat.log_pow one_lt_two]
      · simp only [s₂, Finset.mem_filter, Finset.mem_Icc] at hi
        rw [coeff_frobeniusTail, ite_eq_left_iff.mpr fun h ↦ absurd ⟨i, hi.1.1, rfl⟩ h, one_mul,
          hE2, ite_eq_left_iff.mpr fun h ↦ absurd (Nat.dvd_sub (dvd_mul_right 2 n)
            (dvd_pow_self 2 (by omega))) h, show 2 * n - 2 ^ i + 1 = 2 * n + 1 - 2 ^ i by omega]
    rw [hE2e, hXEe, add_zero, hTEe, artinHasseModCoeff_two_mul_two n]
  · have hE2o : E2.coeff (2 * n + 1) = 0 := by
      rw [hE2, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
    have hXEo : (PowerSeries.X * E2).coeff (2 * n + 1) = artinHasseModCoeff 2 (2 * n + 1) := by
      rw [PowerSeries.coeff_succ_X_mul, hE2,
        ite_eq_left_iff.mpr fun h ↦ absurd (dvd_mul_right 2 n) h]
    have hTEo : (frobeniusTail 2 (ZMod 2) * E2).coeff (2 * n + 1) = 0 := by
      rw [PowerSeries.coeff_mul]; refine Finset.sum_eq_zero fun x hx ↦ ?_
      rw [Finset.mem_antidiagonal] at hx; rw [coeff_frobeniusTail, hE2]
      split_ifs with h1 h2
      · rcases h1 with ⟨i, _, heq⟩
        have : 2 ∣ x.2 + x.1 := dvd_add h2 (heq ▸ dvd_pow_self 2 (by omega)); omega
      · simp
      · simp
      · simp
    rw [hE2o, hXEo, zero_add, hTEo, add_zero]

/-- Explicit formula for `laguerreFactorF 2`: `F(X) = ∑_{n=0}^∞ a_{2n+1} X^n`. -/
theorem laguerreFactorF_two :
    laguerreFactorF 2 = PowerSeries.mk fun n ↦ artinHasseModCoeff 2 (2 * n + 1) :=
  (eq_laguerreFactorF_of_mul_expand_eq artinHasseMod_two_eq_laguerreSeries_two_mul.symm).symm

/-- `laguerreFactorF 2` equals the residue-one Cartier component of `artinHasseMod 2`. -/
theorem laguerreFactorF_two_eq_cartier :
    laguerreFactorF 2 = PowerSeries.cartier (ZMod 2) 2 1 (artinHasseMod 2) := by
  rw [laguerreFactorF_two]; ext n
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_cartier, artinHasseModCoeff_def]

/-- Explicit mod-`2` Artin–Hasse coefficient `a_2 = 1`. -/
theorem artinHasseModCoeff_two_two : artinHasseModCoeff 2 2 = 1 := by
  have hu2 : Dwork.artinHasseCoeff 2 2 = 1 := by
    rw [artinHasseCoeff_eq_one_div_mul_sum (p := 2) one_lt_two (by decide : 1 ≤ 2)]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    norm_num [artinHasseCoeff_one one_lt_two, Dwork.artinHasseCoeff_zero]
  rw [artinHasseModCoeff_eq_ratMod, hu2]; norm_num

/-- Explicit mod-`2` Artin–Hasse coefficient `a_3 = 0`. -/
theorem artinHasseModCoeff_two_three : artinHasseModCoeff 2 3 = 0 := by
  rw [artinHasseModCoeff_eq_inv_mul_sum_of_not_dvd (p := 2) (n := 3) (by decide)]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num [artinHasseModCoeff_two_two, artinHasseModCoeff_one]; decide

/-- Degree-`1` coefficient `(laguerreFactorF 2).coeff 1 = 0`. -/
theorem coeff_one_laguerreFactorF_two : (laguerreFactorF 2).coeff 1 = 0 := by
  rw [laguerreFactorF_two, PowerSeries.coeff_mk, show 2 * 1 + 1 = 3 by rfl,
    artinHasseModCoeff_two_three]

/-- Degree-`1` coefficient `(laguerreFactorG 2).coeff 1 = 0`. -/
theorem coeff_one_laguerreFactorG_two : (laguerreFactorG 2).coeff 1 = 0 := by
  have h1 := congrArg (PowerSeries.coeff 1) (laguerreFactorG_mul_laguerreFactorF 2)
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦
      (laguerreFactorG 2).coeff i * (laguerreFactorF 2).coeff j),
    Finset.sum_range_succ, Finset.sum_range_one, Nat.sub_zero, Nat.sub_self,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    constantCoeff_laguerreFactorG, constantCoeff_laguerreFactorF,
    coeff_one_laguerreFactorF_two, mul_zero, zero_add, mul_one,
    PowerSeries.coeff_one, ite_eq_right_iff.mpr (by decide)] at h1
  exact h1

/-- **Failure of Equation `\eqref{eq:G}` at `p = 2`**:
$S(X) \ne E_2(X) \sum_{n=0}^\infty (-1)^n a_{2n} X^{2n}$ in `(ZMod 2)⟦X⟧`. -/
theorem not_laguerreSeries_two_eq_artinHasseMod_mul_sum_neg :
    laguerreSeries 2 ≠
      artinHasseMod 2 *
        PowerSeries.expand 2 (by decide)
          (PowerSeries.mk fun n ↦ (-1 : ZMod 2) ^ n * artinHasseModCoeff 2 (n * 2)) := by
  intro heq
  have h1 := congrArg (PowerSeries.coeff 1) (eq_laguerreFactorG_of_laguerreSeries_eq heq)
  rw [PowerSeries.coeff_mk, coeff_one_laguerreFactorG_two, pow_one, show 1 * 2 = 2 by rfl,
    artinHasseModCoeff_two_two, mul_one] at h1
  exact absurd h1 (by decide)

/-! ### Proposition `\label{prop:X^p}` (`\eqref{eq:+-}`, `G_x_.tex`, lines 222–230, 446–455) -/

/-- For an odd prime `p`, $G(X^p) G(-X^p) = 1 - T(X)^{p-1}$ in `(ZMod p)⟦X⟧`. -/
theorem laguerreFactorG_mul_rescale_neg_one_eq {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) :
    PowerSeries.expand p hp.out.ne_zero (laguerreFactorG p) *
        PowerSeries.rescale (-1 : ZMod p)
          (PowerSeries.expand p hp.out.ne_zero (laguerreFactorG p)) =
      1 - frobeniusTail p (ZMod p) ^ (p - 1) := by
  have hS := laguerreSeries_mul_rescale_neg_one p
  conv_lhs at hS => rw [laguerreSeries_eq_artinHasseMod_mul_expand p, map_mul]
  rw [← hS, ← one_mul (PowerSeries.expand p hp.out.ne_zero (laguerreFactorG p) * _),
    ← artinHasseMod_mul_rescale_neg_one hp2]; ring

/-- For an odd prime `p`, $G(X^p) G(-X^p) T(X) = X^p$ in `(ZMod p)⟦X⟧`. -/
theorem laguerreFactorG_mul_rescale_neg_one_mul_frobeniusTail {p : ℕ} [hp : Fact p.Prime]
    (hp2 : p ≠ 2) :
    PowerSeries.expand p hp.out.ne_zero (laguerreFactorG p) *
        PowerSeries.rescale (-1 : ZMod p)
          (PowerSeries.expand p hp.out.ne_zero (laguerreFactorG p)) *
        frobeniusTail p (ZMod p) = PowerSeries.X ^ p := by
  rw [laguerreFactorG_mul_rescale_neg_one_eq hp2, mul_comm _ (frobeniusTail p (ZMod p)),
    frobeniusTail_mul_one_sub_pow p]

/-- **Proposition `\label{prop:X^p}` (`\eqref{eq:+-}`, `G_x_.tex`, lines 222–230)**:
for an odd prime `p`,
$\sum_{s=0}^\infty a_{sp} X^{sp} \cdot \sum_{r=0}^\infty a_{rp} (-X)^{rp} \cdot T(X) = X^p$. -/
theorem expand_cartier_zero_artinHasseMod_mul_rescale_neg_one_mul_frobeniusTail
    {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) :
    PowerSeries.expand p hp.out.ne_zero (PowerSeries.mk fun s ↦ artinHasseModCoeff p (s * p)) *
        PowerSeries.rescale (-1 : ZMod p)
          (PowerSeries.expand p hp.out.ne_zero
            (PowerSeries.mk fun r ↦ artinHasseModCoeff p (r * p))) *
        frobeniusTail p (ZMod p) = PowerSeries.X ^ p := by
  have h1 :
      PowerSeries.rescale (-1 : ZMod p)
          (PowerSeries.expand p hp.out.ne_zero
            (PowerSeries.mk fun r ↦ artinHasseModCoeff p (r * p))) =
        PowerSeries.expand p hp.out.ne_zero (laguerreFactorG p) := by
    rw [← cartier_zero_artinHasseMod p, rescale_neg_one_expand_cartier_zero_artinHasseMod hp2,
      laguerreFactorG_eq hp2]
  have h2 :
      PowerSeries.expand p hp.out.ne_zero (PowerSeries.mk fun s ↦ artinHasseModCoeff p (s * p)) =
        PowerSeries.rescale (-1 : ZMod p)
          (PowerSeries.expand p hp.out.ne_zero (laguerreFactorG p)) := by
    rw [← h1, PowerSeries.rescale_rescale, show (-1 : ZMod p) * -1 = 1 by ring,
      PowerSeries.rescale_one, RingHom.id_apply]
  rw [h1, h2, mul_comm (PowerSeries.rescale (-1 : ZMod p) _)]
  exact laguerreFactorG_mul_rescale_neg_one_mul_frobeniusTail hp2

/-- Direct `PowerSeries.mk` form of Proposition `\label{prop:X^p}` (`\eqref{eq:+-}`). -/
theorem mk_artinHasseModCoeff_mul_rescale_neg_one_mul_frobeniusTail
    {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) :
    PowerSeries.mk (fun s ↦ if p ∣ s then artinHasseModCoeff p s else 0) *
        PowerSeries.mk
          (fun r ↦ if p ∣ r then (-1 : ZMod p) ^ r * artinHasseModCoeff p r else 0) *
        frobeniusTail p (ZMod p) = PowerSeries.X ^ p := by
  have hs :
      PowerSeries.mk (fun s ↦ if p ∣ s then artinHasseModCoeff p s else 0) =
        PowerSeries.expand p hp.out.ne_zero
          (PowerSeries.mk fun s ↦ artinHasseModCoeff p (s * p)) := by
    rw [← cartier_zero_artinHasseMod p, expand_cartier_zero_artinHasseMod_eq p]
  have hr :
      PowerSeries.mk (fun r ↦ if p ∣ r then (-1 : ZMod p) ^ r * artinHasseModCoeff p r else 0) =
        PowerSeries.rescale (-1 : ZMod p) (PowerSeries.expand p hp.out.ne_zero
          (PowerSeries.mk fun r ↦ artinHasseModCoeff p (r * p))) := by
    rw [← hs]; ext r; rw [PowerSeries.coeff_mk, PowerSeries.coeff_rescale, PowerSeries.coeff_mk]
    split_ifs <;> simp
  rw [hs, hr]; exact expand_cartier_zero_artinHasseMod_mul_rescale_neg_one_mul_frobeniusTail hp2

/-! ### Proposition `\label{prop:e_p}` (`G_x_.tex`, lines 235–249, 457–502) -/

/-- The rational product power series $e_p(X) e_p(-X) T(X) \in \mathbb{Q}⟦X⟧$. -/
noncomputable def expPMultisectionProdTail (p : ℕ) : PowerSeries ℚ :=
  expPMultisectionQ p * PowerSeries.rescale (-1 : ℚ) (expPMultisectionQ p) * frobeniusTail p ℚ

/-- Definitional unfolding of `expPMultisectionProdTail`. -/
theorem expPMultisectionProdTail_def (p : ℕ) :
    expPMultisectionProdTail p =
      expPMultisectionQ p * PowerSeries.rescale (-1 : ℚ) (expPMultisectionQ p) *
        frobeniusTail p ℚ := by rfl

/-- Expansion representation of `expPMultisectionProdTail p`. -/
theorem expPMultisectionProdTail_eq_expand {p : ℕ} (hp : p ≠ 0) :
    expPMultisectionProdTail p =
      PowerSeries.expand p hp (PowerSeries.mk fun s ↦ ((s * p)! : ℚ)⁻¹) *
        PowerSeries.expand p hp (PowerSeries.mk fun r ↦ (-1 : ℚ) ^ (r * p) / ((r * p)! : ℚ)) *
        frobeniusTail p ℚ := by
  rw [expPMultisectionProdTail_def, rescale_neg_one_expPMultisectionQ_eq_expand hp]
  conv_lhs => enter [1, 1]; rw [expPMultisectionQ_eq_expand hp]

/-- Direct `PowerSeries.mk` representation of `expPMultisectionProdTail p`. -/
theorem expPMultisectionProdTail_eq_mk (p : ℕ) :
    expPMultisectionProdTail p =
      PowerSeries.mk (fun s ↦ if p ∣ s then (s ! : ℚ)⁻¹ else 0) *
        PowerSeries.mk (fun r ↦ if p ∣ r then (-1 : ℚ) ^ r / (r ! : ℚ) else 0) *
        frobeniusTail p ℚ := by
  rw [expPMultisectionProdTail_def, expPMultisectionQ_def]; congr 2; ext r
  rw [PowerSeries.coeff_rescale, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  split_ifs
  · rw [div_eq_mul_inv]
  · simp

private noncomputable def padicArtinHasseMultisectionProdTail (p : ℕ) [Fact p.Prime] :
    PowerSeries ℤ_[p] :=
  padicArtinHasseMultisection p *
    PowerSeries.rescale (-1 : ℤ_[p]) (padicArtinHasseMultisection p) *
    frobeniusTail p ℤ_[p]

private lemma map_algebraMap_padicArtinHasseMultisectionProdTail {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) :
    PowerSeries.map (algebraMap ℤ_[p] ℚ_[p]) (padicArtinHasseMultisectionProdTail p) =
      PowerSeries.map (algebraMap ℚ ℚ_[p]) (expPMultisectionProdTail p) := by
  dsimp only [padicArtinHasseMultisectionProdTail]
  rw [expPMultisectionProdTail_def, map_mul,
    map_algebraMap_padicArtinHasseMultisection_mul_rescale_neg_one hp2, map_frobeniusTail,
    map_mul (PowerSeries.map (algebraMap ℚ ℚ_[p])) _ (frobeniusTail p ℚ), map_frobeniusTail]

private lemma map_toZMod_padicArtinHasseMultisectionProdTail {p : ℕ} [hp : Fact p.Prime]
    (hp2 : p ≠ 2) :
    PowerSeries.map (PadicInt.toZMod : ℤ_[p] →+* ZMod p)
        (padicArtinHasseMultisectionProdTail p) = PowerSeries.X ^ p := by
  dsimp only [padicArtinHasseMultisectionProdTail]
  rw [map_mul, map_toZMod_padicArtinHasseMultisection_mul_rescale_neg_one p, map_frobeniusTail,
    cartier_zero_artinHasseMod p]
  exact expand_cartier_zero_artinHasseMod_mul_rescale_neg_one_mul_frobeniusTail hp2

private lemma map_algebraMap_padic_prodTail_sub_X_pow {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    PowerSeries.map (algebraMap ℤ_[p] ℚ_[p])
        (padicArtinHasseMultisectionProdTail p - PowerSeries.X ^ p) =
      PowerSeries.map (algebraMap ℚ ℚ_[p]) (expPMultisectionProdTail p - PowerSeries.X ^ p) := by
  rw [map_sub, map_sub, map_pow, map_pow, PowerSeries.map_X, PowerSeries.map_X,
    map_algebraMap_padicArtinHasseMultisectionProdTail hp2]

/-- **Proposition `\label{prop:e_p}`, `p`-adic integrality (`ℤ_p` norm)**:
for an odd prime `p`, every coefficient of `e_p(X) e_p(-X) T(X)` has `p`-adic norm `≤ 1`. -/
theorem norm_coeff_expPMultisectionProdTail_padic_le_one {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (n : ℕ) : ‖((expPMultisectionProdTail p).coeff n : ℚ_[p])‖ ≤ 1 :=
  (norm_padic_le_one_and_toZMod_of_map_eq
    (map_algebraMap_padicArtinHasseMultisectionProdTail hp2) n).1

/-- **Proposition `\label{prop:e_p}`, `p`-adic integrality (denominator)**:
for an odd prime `p`, `p` never divides `((expPMultisectionProdTail p).coeff n).den`. -/
theorem not_dvd_coeff_expPMultisectionProdTail_den {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (n : ℕ) : ¬ p ∣ ((expPMultisectionProdTail p).coeff n).den :=
  (norm_padic_le_one_and_toZMod_of_map_eq
    (map_algebraMap_padicArtinHasseMultisectionProdTail hp2) n).2.1

/-- **Proposition `\label{prop:e_p}`, mod-`p` evaluation**:
for an odd prime `p`, `num * den⁻¹` of `(expPMultisectionProdTail p).coeff n` mod `p` is
`if n = p then 1 else 0`. -/
theorem toZMod_coeff_expPMultisectionProdTail {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (n : ℕ) :
    (((expPMultisectionProdTail p).coeff n).num : ZMod p) *
        (((expPMultisectionProdTail p).coeff n).den : ZMod p)⁻¹ = if n = p then 1 else 0 := by
  have h := (norm_padic_le_one_and_toZMod_of_map_eq
    (map_algebraMap_padicArtinHasseMultisectionProdTail hp2) n).2.2
  rw [← h, ← PowerSeries.coeff_map, map_toZMod_padicArtinHasseMultisectionProdTail hp2,
    PowerSeries.coeff_X_pow]

/-- **Proposition `\label{prop:e_p}`, congruence mod `p` (numerator divisibility)**:
for an odd prime `p`, `(p : ℤ)` divides `((expPMultisectionProdTail p - X^p).coeff n).num`. -/
theorem dvd_num_coeff_expPMultisectionProdTail_sub_X_pow {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (n : ℕ) : (p : ℤ) ∣ ((expPMultisectionProdTail p - PowerSeries.X ^ p).coeff n).num := by
  obtain ⟨_, hden, hmod⟩ :=
    norm_padic_le_one_and_toZMod_of_map_eq (map_algebraMap_padic_prodTail_sub_X_pow hp2) n
  have hzero : PadicInt.toZMod
      ((padicArtinHasseMultisectionProdTail p - PowerSeries.X ^ p).coeff n) = 0 := by
    rw [← PowerSeries.coeff_map, map_sub, map_pow, PowerSeries.map_X,
      map_toZMod_padicArtinHasseMultisectionProdTail hp2, sub_self, map_zero]
  rw [hzero] at hmod
  set q := (expPMultisectionProdTail p - PowerSeries.X ^ p).coeff n
  have hden_ne : ((q.den : ZMod p))⁻¹ ≠ 0 :=
    inv_ne_zero (fun h0 ↦ hden ((ZMod.natCast_eq_zero_iff q.den p).mp h0))
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd q.num p).mp
    (mul_right_cancel₀ hden_ne (hmod.symm.trans (zero_mul _).symm))

/-- **Proposition `\label{prop:e_p}`, `p`-adic norm bound**:
for an odd prime `p`, `‖((expPMultisectionProdTail p - X^p).coeff n : ℚ_[p])‖ ≤ (p : ℝ)⁻¹`. -/
theorem norm_coeff_expPMultisectionProdTail_sub_X_pow_padic_le_inv {p : ℕ} [hp : Fact p.Prime]
    (hp2 : p ≠ 2) (n : ℕ) :
    ‖((expPMultisectionProdTail p - PowerSeries.X ^ p).coeff n : ℚ_[p])‖ ≤ (p : ℝ)⁻¹ := by
  have hden : ¬ p ∣ ((expPMultisectionProdTail p - PowerSeries.X ^ p).coeff n).den :=
    (norm_padic_le_one_and_toZMod_of_map_eq (map_algebraMap_padic_prodTail_sub_X_pow hp2) n).2.1
  obtain ⟨m, hm⟩ := dvd_num_coeff_expPMultisectionProdTail_sub_X_pow hp2 n
  set q := (expPMultisectionProdTail p - PowerSeries.X ^ p).coeff n
  have hp_norm : ‖(p : ℚ_[p])‖ = (p : ℝ)⁻¹ := by
    rw [← PadicInt.coe_natCast, PadicInt.norm_coe, PadicInt.norm_p]
  have hm_norm : ‖(m : ℚ_[p])‖ ≤ 1 := by
    rw [← PadicInt.norm_intCast_eq_padic_norm]; exact PadicInt.norm_le_one _
  have hden_norm : ‖(q.den : ℚ_[p])‖ = 1 := by
    rw [← PadicInt.coe_natCast, PadicInt.norm_coe]
    exact PadicInt.norm_natCast_eq_one_iff.mpr (hp.out.coprime_iff_not_dvd.mpr hden)
  calc
    ‖(q : ℚ_[p])‖ = ‖((q.num : ℚ_[p]) / (q.den : ℚ_[p]))‖ := by
          conv_lhs => rw [← Rat.num_div_den q, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]
    _ = ‖((p : ℚ_[p]) * (m : ℚ_[p]))‖ / ‖(q.den : ℚ_[p])‖ := by
          rw [hm, Int.cast_mul, Int.cast_natCast, norm_div]
    _ = (p : ℝ)⁻¹ * ‖(m : ℚ_[p])‖ := by rw [norm_mul, hp_norm, hden_norm, div_one]
    _ ≤ (p : ℝ)⁻¹ * 1 := by gcongr
    _ = (p : ℝ)⁻¹ := mul_one _

/-! ### Non-Vacuity & Small-Prime Concrete Checks (`p = 2, 3, 5`) -/

local instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

private lemma coeff_frobeniusTail_three_le_nine {k : ℕ} (hk : k ≤ 9) :
    (frobeniusTail 3 ℚ).coeff k = if k = 3 ∨ k = 9 then 1 else 0 := by
  rw [coeff_frobeniusTail]; split_ifs with h1 h2 h3
  · rfl
  · rcases h1 with ⟨i, _, rfl⟩
    have hi3 : i < 3 := by
      by_contra hge
      have h27 := Nat.pow_le_pow_right (by decide : 0 < 3) (not_lt.mp hge); omega
    rcases (by omega : i = 1 ∨ i = 2) with rfl | rfl <;> exact absurd (by norm_num) h2
  · exfalso; rcases h3 with rfl | rfl
    · exact h1 ⟨1, le_rfl, by norm_num⟩
    · exact h1 ⟨2, by decide, by norm_num⟩
  · rfl

private lemma coeff_expPMultisectionQ_three_le_six {k : ℕ} (hk : k ≤ 6) :
    (expPMultisectionQ 3).coeff k =
      if k = 0 then 1 else if k = 3 then 1 / 6 else if k = 6 then 1 / 720 else 0 := by
  rw [coeff_expPMultisectionQ]
  have hk6 : k = 0 ∨ k = 3 ∨ k = 6 ∨ ¬ 3 ∣ k := by omega
  rcases hk6 with rfl | rfl | rfl | hndvd
  · norm_num
  · norm_num
  · norm_num
  · have h0 : k ≠ 0 := fun h ↦ hndvd (h ▸ dvd_zero 3)
    have h3 : k ≠ 3 := fun h ↦ hndvd (h ▸ (by decide : 3 ∣ 3))
    have h6 : k ≠ 6 := fun h ↦ hndvd (h ▸ by decide)
    simp [hndvd, h0, h3, h6]

/-- Explicit mod-`3` Artin–Hasse coefficients `a_0, ..., a_4` (`1, 1, 2, 2, 0`), verified both by
the Kanesaka–Sekiguchi recurrence and by Proposition `\label{le:a_rp+k}`. -/
theorem artinHasseModCoeff_three_values :
    artinHasseModCoeff 3 0 = 1 ∧ artinHasseModCoeff 3 1 = 1 ∧ artinHasseModCoeff 3 2 = 2 ∧
      artinHasseModCoeff 3 3 = 2 ∧ artinHasseModCoeff 3 4 = 0 := by
  have ha0 : artinHasseModCoeff 3 0 = 1 := artinHasseModCoeff_zero 3
  have ha1 : artinHasseModCoeff 3 1 = 1 := artinHasseModCoeff_one 3
  have ha2 : artinHasseModCoeff 3 2 = 2 := by
    rw [artinHasseModCoeff_of_lt (p := 3) (k := 2) (by decide)]
    exact inv_eq_of_mul_eq_one_right (by decide : ((2! : ℕ) : ZMod 3) * 2 = 1)
  have ha3 : artinHasseModCoeff 3 3 = 2 := by
    have hu2 : Dwork.artinHasseCoeff 3 2 = 1 / 2 := by
      rw [artinHasseCoeff_of_lt (by decide) (by decide : 2 < 3)]; norm_num
    have hu3 : Dwork.artinHasseCoeff 3 3 = 1 / 2 := by
      rw [artinHasseCoeff_eq_one_div_mul_sum (p := 3) (by decide) (by decide : 1 ≤ 3)]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      norm_num [hu2, Dwork.artinHasseCoeff_zero]
    rw [artinHasseModCoeff_eq_ratMod, hu3, show (1 / 2 : ℚ).num = 1 by norm_num,
      show (1 / 2 : ℚ).den = 2 by norm_num, Int.cast_one, one_mul]
    exact inv_eq_of_mul_eq_one_right (by decide : ((2 : ℕ) : ZMod 3) * 2 = 1)
  have ha4_rec : artinHasseModCoeff 3 4 = 0 := by
    rw [artinHasseModCoeff_eq_inv_mul_sum_of_not_dvd (p := 3) (n := 4) (by decide)]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    norm_num [ha3, ha1]; exact Or.inr (by decide)
  have ha4_form : artinHasseModCoeff 3 (1 * 3 + 1) = 0 := by
    rw [artinHasseModCoeff_mul_add_of_lt_pred 3 (r := 1) (k := 1) (by decide) (by decide)]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    norm_num [ha3, ha0, show Nat.stirlingFirst 2 1 = 1 by decide,
      show Nat.stirlingFirst 2 2 = 1 by decide]; decide
  exact ⟨ha0, ha1, ha2, ha3, ha4_rec.trans (ha4_form.symm ▸ rfl)⟩

/-- Explicit mod-`5` Artin–Hasse coefficients `a_0, ..., a_6` (`1, 1, 3, 1, 4, 0, 1`), verified
both by the Kanesaka–Sekiguchi recurrence and by Proposition `\label{le:a_rp+k}`. -/
theorem artinHasseModCoeff_five_values :
    artinHasseModCoeff 5 0 = 1 ∧ artinHasseModCoeff 5 1 = 1 ∧ artinHasseModCoeff 5 2 = 3 ∧
      artinHasseModCoeff 5 3 = 1 ∧ artinHasseModCoeff 5 4 = 4 ∧ artinHasseModCoeff 5 5 = 0 ∧
      artinHasseModCoeff 5 6 = 1 := by
  have ha0 : artinHasseModCoeff 5 0 = 1 := artinHasseModCoeff_zero 5
  have ha1 : artinHasseModCoeff 5 1 = 1 := artinHasseModCoeff_one 5
  have ha2 : artinHasseModCoeff 5 2 = 3 := by
    rw [artinHasseModCoeff_of_lt (p := 5) (k := 2) (by decide)]
    exact inv_eq_of_mul_eq_one_right (by decide : ((2! : ℕ) : ZMod 5) * 3 = 1)
  have ha3 : artinHasseModCoeff 5 3 = 1 := by
    rw [artinHasseModCoeff_of_lt (p := 5) (k := 3) (by decide)]
    exact inv_eq_of_mul_eq_one_right (by decide : ((3! : ℕ) : ZMod 5) * 1 = 1)
  have ha4 : artinHasseModCoeff 5 4 = 4 := by
    rw [artinHasseModCoeff_of_lt (p := 5) (k := 4) (by decide)]
    exact inv_eq_of_mul_eq_one_right (by decide : ((4! : ℕ) : ZMod 5) * 4 = 1)
  have ha5 : artinHasseModCoeff 5 5 = 0 := by
    have hu4 : Dwork.artinHasseCoeff 5 4 = 1 / 24 := by
      rw [artinHasseCoeff_of_lt (by decide) (by decide : 4 < 5)]; norm_num
    have hu5 : Dwork.artinHasseCoeff 5 5 = 5 / 24 := by
      rw [artinHasseCoeff_eq_one_div_mul_sum (p := 5) (by decide) (by decide : 1 ≤ 5)]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      norm_num [hu4, Dwork.artinHasseCoeff_zero]
    rw [artinHasseModCoeff_eq_ratMod, hu5, show (5 / 24 : ℚ).num = 5 by norm_num,
      show (5 / 24 : ℚ).den = 24 by norm_num, show ((5 : ℤ) : ZMod 5) = 0 by decide, zero_mul]
  have ha6_form : artinHasseModCoeff 5 (1 * 5 + 1) = 1 := by
    rw [artinHasseModCoeff_mul_add_of_lt_pred 5 (r := 1) (k := 1) (by decide) (by decide)]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    norm_num [ha5, ha0, show Nat.stirlingFirst 4 1 = 6 by decide,
      show Nat.stirlingFirst 4 2 = 11 by decide]; decide
  exact ⟨ha0, ha1, ha2, ha3, ha4, ha5, ha6_form⟩

/-- Explicit degree-`9` coefficient check for `prop:e_p` at `p = 3`:
`(expPMultisectionProdTail 3).coeff 9 = 39 / 40` (with numerator divisible by `3`). -/
theorem coeff_nine_expPMultisectionProdTail_three :
    (expPMultisectionProdTail 3).coeff 9 = 39 / 40 ∧
      (3 : ℤ) ∣ ((expPMultisectionProdTail 3 - PowerSeries.X ^ 3).coeff 9).num := by
  set eprod := expPMultisectionQ 3 * PowerSeries.rescale (-1 : ℚ) (expPMultisectionQ 3)
  have he0 : eprod.coeff 0 = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, constantCoeff_expPMultisectionQ,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale, pow_zero,
      one_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_expPMultisectionQ,
      mul_one]
  have he6 : eprod.coeff 6 = -1 / 40 := by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ (expPMultisectionQ 3).coeff i *
        (PowerSeries.rescale (-1 : ℚ) (expPMultisectionQ 3)).coeff j)]
    have hcongr : ∑ i ∈ Finset.range 7, (expPMultisectionQ 3).coeff i *
          (PowerSeries.rescale (-1 : ℚ) (expPMultisectionQ 3)).coeff (6 - i) =
        ∑ i ∈ Finset.range 7,
          (if i = 0 then (1 : ℚ) else if i = 3 then 1 / 6 else if i = 6 then 1 / 720 else 0) *
          ((-1 : ℚ) ^ (6 - i) * (if 6 - i = 0 then (1 : ℚ) else if 6 - i = 3 then 1 / 6
            else if 6 - i = 6 then 1 / 720 else 0)) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi6 : i ≤ 6 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [PowerSeries.coeff_rescale, coeff_expPMultisectionQ_three_le_six hi6,
        coeff_expPMultisectionQ_three_le_six (by omega)]
    rw [hcongr]; norm_num [Finset.sum_range_succ]
  have hc9 : (expPMultisectionProdTail 3).coeff 9 = 39 / 40 := by
    rw [expPMultisectionProdTail_def, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦
        eprod.coeff i * (frobeniusTail 3 ℚ).coeff j)]
    have hcongr : ∑ i ∈ Finset.range 10, eprod.coeff i * (frobeniusTail 3 ℚ).coeff (9 - i) =
        ∑ i ∈ Finset.range 10, eprod.coeff i * (if 9 - i = 3 ∨ 9 - i = 9 then 1 else 0) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi9 : i ≤ 9 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [coeff_frobeniusTail_three_le_nine (by omega)]
    rw [hcongr]; norm_num [Finset.sum_range_succ, he0, he6]
  exact ⟨hc9, dvd_num_coeff_expPMultisectionProdTail_sub_X_pow (p := 3) (by decide) 9⟩

/-- Joint intended-domain non-vacuity check on odd primes `p = 3` and `p = 5`, instantiating
`\label{thm:G}`, `\label{prop:X^p}`, `\label{prop:e_p}`, and `\label{le:a_rp+k}` together. -/
theorem nonvacuity_odd_prime_checks :
    (laguerreSeries 3 = artinHasseMod 3 * PowerSeries.expand 3 (by decide)
        (PowerSeries.mk fun n ↦ (-1 : ZMod 3) ^ n * artinHasseModCoeff 3 (n * 3))) ∧
    (laguerreSeries 3 * frobeniusTail 3 (ZMod 3) * PowerSeries.expand 3 (by decide)
        (PowerSeries.mk fun n ↦ artinHasseModCoeff 3 (n * 3)) =
      PowerSeries.X ^ 3 * artinHasseMod 3) ∧
    (PowerSeries.expand 3 (by decide) (PowerSeries.mk fun s ↦ artinHasseModCoeff 3 (s * 3)) *
        PowerSeries.rescale (-1 : ZMod 3) (PowerSeries.expand 3 (by decide)
          (PowerSeries.mk fun r ↦ artinHasseModCoeff 3 (r * 3))) *
        frobeniusTail 3 (ZMod 3) = PowerSeries.X ^ 3) ∧
    (∀ n : ℕ, ‖((expPMultisectionProdTail 3 - PowerSeries.X ^ 3).coeff n : ℚ_[3])‖ ≤ (3 : ℝ)⁻¹) ∧
    (laguerreSeries 5 = artinHasseMod 5 * PowerSeries.expand 5 (by decide)
        (PowerSeries.mk fun n ↦ (-1 : ZMod 5) ^ n * artinHasseModCoeff 5 (n * 5))) ∧
    (PowerSeries.expand 5 (by decide) (PowerSeries.mk fun s ↦ artinHasseModCoeff 5 (s * 5)) *
        PowerSeries.rescale (-1 : ZMod 5) (PowerSeries.expand 5 (by decide)
          (PowerSeries.mk fun r ↦ artinHasseModCoeff 5 (r * 5))) *
        frobeniusTail 5 (ZMod 5) = PowerSeries.X ^ 5) ∧
    (∀ n : ℕ, ‖((expPMultisectionProdTail 5 - PowerSeries.X ^ 5).coeff n : ℚ_[5])‖ ≤ (5 : ℝ)⁻¹) ∧
    (artinHasseModCoeff 3 4 = 0 ∧ artinHasseModCoeff 5 6 = 1) :=
  ⟨laguerreSeries_eq_artinHasseMod_mul_sum_neg (p := 3) (by decide),
    laguerreSeries_mul_frobeniusTail_mul_expand_eq (p := 3) (by decide),
    expand_cartier_zero_artinHasseMod_mul_rescale_neg_one_mul_frobeniusTail (p := 3) (by decide),
    norm_coeff_expPMultisectionProdTail_sub_X_pow_padic_le_inv (p := 3) (by decide),
    laguerreSeries_eq_artinHasseMod_mul_sum_neg (p := 5) (by decide),
    expand_cartier_zero_artinHasseMod_mul_rescale_neg_one_mul_frobeniusTail (p := 5) (by decide),
    norm_coeff_expPMultisectionProdTail_sub_X_pow_padic_le_inv (p := 5) (by decide),
    ⟨artinHasseModCoeff_three_values.2.2.2.2, artinHasseModCoeff_five_values.2.2.2.2.2.2⟩⟩

/-- Joint intended-domain check at `p = 2` (`\label{rem:p=2}`, all-prime `\eqref{eq:F}`, and
`\label{le:a_rp+k}`). -/
theorem nonvacuity_two_check :
    artinHasseMod 2 = laguerreSeries 2 * PowerSeries.expand 2 (by decide)
        (PowerSeries.mk fun n ↦ artinHasseModCoeff 2 (2 * n + 1)) ∧
    laguerreSeries 2 ≠ artinHasseMod 2 * PowerSeries.expand 2 (by decide)
        (PowerSeries.mk fun n ↦ (-1 : ZMod 2) ^ n * artinHasseModCoeff 2 (n * 2)) ∧
    laguerreSeries 2 * frobeniusTail 2 (ZMod 2) * PowerSeries.expand 2 (by decide)
        (PowerSeries.mk fun n ↦ artinHasseModCoeff 2 (n * 2)) =
      PowerSeries.X ^ 2 * artinHasseMod 2 ∧
    artinHasseModCoeff 2 2 = 1 ∧ artinHasseModCoeff 2 3 = 0 :=
  ⟨artinHasseMod_two_eq_laguerreSeries_two_mul,
    not_laguerreSeries_two_eq_artinHasseMod_mul_sum_neg,
    laguerreSeries_mul_frobeniusTail_mul_expand_eq_of_prime 2, artinHasseModCoeff_two_two,
    artinHasseModCoeff_two_three⟩

end Papers.arxiv_2308_14736
