module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
T. M. A. Fink, "Number of ordered factorizations and recursive divisors", arXiv:2307.16691,
https://arxiv.org/abs/2307.16691. Original paper copyright (c) 2023 T. M. A. Fink, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
at https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical definitions,
statements, and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Papers.arxiv_2307_16691.HypergeometricForm

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Analytic.Binomial

/-!
# Unconditional Proof of Conjecture 1, Symmetric Form, and Divisibility Corollary

This module unconditionally proves Conjecture 1 of `arXiv:2307.16691` ("Number of ordered
factorizations and recursive divisors" by T. M. A. Fink), answering Open Question 1 in Lean with
standard axioms:

1. **Combinatorial collapsing identity**:
   Via Vandermonde's shift identity `(b + i).choose (b + s) = ∑ j ≤ b, b.choose j * i.choose
   (s + j)` and the binomial absorption law `i.choose s * (a + i).choose a = (a + s).choose a *
   (a + i).choose (a + s)`, any `(m + 1)`-fold product `∏ k, (α k + i).choose (α k)` collapses
   to a finite weighted sum of `(α (Fin.last m) + i).choose (α (Fin.last m) + S u)`.
2. **Unconditional proof of Conjecture 1 (asymmetric form)**:
   Substituting the collapsing identity into the infinite binomial series for `κ₀` from
   `Papers.«arxiv-2307.16691».HypergeometricForm` and evaluating each shifted geometric-binomial
   series `(1 / 2) * ∑' i, (1 / 2) ^ i * (a + i).choose (a + s) = 2 ^ a` (independent of `s`)
   yields the exact natural-number identity for `κ₀(n)` (`ω ≥ 1`) and `2 K(n)` (`n ≥ 2`), both
   in `Fin (m + 1)`-indexed prime-power coordinates, under arbitrary prime-factor permutations
   `e : Fin (m + 1) ≃ n.primeFactors`, and in canonical intrinsic `n.primeFactors` form.
3. **Symmetric reformulation and `ω = 4` example**:
   The symmetric `ω`-fold sum over `0 ≤ i_k ≤ α_k` agrees with the asymmetric formula for
   `ω = m + 1` upon summing out the final index `i_ω`, and remains valid at `ω = 0` (`n = 1`);
   the explicit nested-sum example for `ω = 4` is also derived.
4. **Maximal-exponent divisibility corollary**:
   Permuting any prime factor achieving `n.maxPrimeExponent` (`α*(n)`) to the last coordinate
   immediately proves `2 ^ n.maxPrimeExponent ∣ kappaZero n` for all `n` and
   `2 ^ (n.maxPrimeExponent - 1) ∣ kalmarK n` for `n ≥ 2`.

## Main declarations

* `ArithmeticFunction.prod_add_choose_eq_sum_conjectureOne`.
* `ArithmeticFunction.kappaZero_eq_conjectureOne_prime_pow`,
  `ArithmeticFunction.two_mul_kalmarK_eq_conjectureOne_prime_pow`,
  `ArithmeticFunction.kappaZero_eq_conjectureOne_of_equiv`,
  `ArithmeticFunction.two_mul_kalmarK_eq_conjectureOne_of_equiv`,
  `ArithmeticFunction.kappaZero_eq_conjectureOne`,
  `ArithmeticFunction.two_mul_kalmarK_eq_conjectureOne`.
* `ArithmeticFunction.conjectureOneSymm_succ_eq_conjectureOne`,
  `ArithmeticFunction.kappaZero_eq_conjectureOneSymm_prime_pow`,
  `ArithmeticFunction.two_mul_kalmarK_eq_conjectureOneSymm_prime_pow`,
  `ArithmeticFunction.kappaZero_eq_conjectureOneSymm_of_equiv`,
  `ArithmeticFunction.kappaZero_eq_conjectureOneSymm`,
  `ArithmeticFunction.two_mul_kalmarK_eq_conjectureOneSymm`.
* `ArithmeticFunction.kappaZero_four_prime_pow_conjectureOne`.
* `ArithmeticFunction.two_pow_maxPrimeExponent_dvd_kappaZero`,
  `ArithmeticFunction.two_pow_maxPrimeExponent_sub_one_dvd_kalmarK`,
  `ArithmeticFunction.two_pow_dvd_kappaZero_prime_pow`.

## Source correspondence

* `paper6.tex`:
  - Section 2 Conjecture 1 (lines 223–230) and Section 5 Open Question 1 (line 540):
    `kappaZero_eq_conjectureOne_prime_pow`, `two_mul_kalmarK_eq_conjectureOne_prime_pow`,
    `kappaZero_eq_conjectureOne_of_equiv`, `two_mul_kalmarK_eq_conjectureOne_of_equiv`,
    `kappaZero_eq_conjectureOne`, `two_mul_kalmarK_eq_conjectureOne`.
  - Section 2 Example for $\omega = 4$ (lines 235–260):
    `kappaZero_four_prime_pow_conjectureOne`.
  - Section 5 symmetric form of Conjecture 1 (lines 518–524):
    `conjectureOneSymm_succ_eq_conjectureOne`, `kappaZero_eq_conjectureOneSymm_prime_pow`,
    `two_mul_kalmarK_eq_conjectureOneSymm_prime_pow`, `kappaZero_eq_conjectureOneSymm_of_equiv`,
    `kappaZero_eq_conjectureOneSymm`, `two_mul_kalmarK_eq_conjectureOneSymm`.
  - Section 5 divisibility corollary (lines 525–526):
    `two_pow_maxPrimeExponent_dvd_kappaZero`, `two_pow_maxPrimeExponent_sub_one_dvd_kalmarK`,
    `two_pow_dvd_kappaZero_prime_pow`.
-/

@[expose] public section

open Finset Nat
open scoped ArithmeticFunction

namespace Papers.arxiv_2307_16691

namespace ArithmeticFunction

/-! ### 1. Combinatorial Lemmas and Collapsing Identity -/

private lemma vandermonde_shift_choose (b s i : ℕ) :
    (b + i).choose (b + s) =
      ∑ j ∈ Finset.range (b + 1), b.choose j * i.choose (s + j) := by
  rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun x y ↦ b.choose x * i.choose y)]
  have hsub :
      ∑ x ∈ Finset.range (b + s + 1), b.choose x * i.choose (b + s - x) =
        ∑ x ∈ Finset.range (b + 1), b.choose x * i.choose (b + s - x) := by
    refine (Finset.sum_subset (Finset.range_mono (by omega)) ?_).symm
    intro x _ hxb
    have hlt : b < x := by
      rw [Finset.mem_range] at hxb
      omega
    rw [Nat.choose_eq_zero_of_lt hlt, zero_mul]
  rw [hsub, ← Finset.sum_range_reflect (fun x ↦ b.choose x * i.choose (b + s - x)) (b + 1)]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjb : j ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hsub_eq : b + 1 - 1 - j = b - j := by omega
  have hidx : b + s - (b - j) = s + j := by omega
  rw [hsub_eq, Nat.choose_symm hjb, hidx]

private lemma choose_mul_add_choose (a s i : ℕ) :
    i.choose s * (a + i).choose a = (a + s).choose a * (a + i).choose (a + s) := by
  have h := Nat.choose_mul (n := a + i) (k := a + s) (s := a) (Nat.le_add_right a s)
  rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left] at h
  linarith [h]

private lemma sum_piFinset_snoc {m : ℕ} {M : Type*} [AddCommMonoid M]
    (s : Fin (m + 1) → Finset ℕ) (f : (Fin (m + 1) → ℕ) → M) :
    ∑ v ∈ Fintype.piFinset s, f v =
      ∑ u ∈ Fintype.piFinset (fun k : Fin m ↦ s k.castSucc),
        ∑ r ∈ s (Fin.last m), f (Fin.snoc u r) := by
  rw [← Finset.sum_product']
  refine (Finset.sum_bij (fun p _ ↦ Fin.snoc p.1 p.2) ?_ ?_ ?_ ?_).symm
  · intro ⟨u, r⟩ hp
    rw [Finset.mem_product, Fintype.mem_piFinset] at hp
    rw [Fintype.mem_piFinset]
    intro j
    cases j using Fin.lastCases with
    | last => simpa [Fin.snoc_last] using hp.2
    | cast k => simpa [Fin.snoc_castSucc] using hp.1 k
  · intro ⟨u₁, r₁⟩ _ ⟨u₂, r₂⟩ _ h
    obtain ⟨hu, hr⟩ := Fin.snoc_inj.mp h
    exact Prod.ext hu hr
  · intro v hv
    rw [Fintype.mem_piFinset] at hv
    refine ⟨(Fin.init v, v (Fin.last m)), Finset.mem_product.mpr ⟨?_, hv (Fin.last m)⟩, ?_⟩
    · rw [Fintype.mem_piFinset]
      intro k
      simpa [Fin.init] using hv k.castSucc
    · exact Fin.snoc_init_self v
  · intro _ _
    rfl

private lemma Iic_castSucc_eq_map {m : ℕ} (k : Fin m) :
    Finset.Iic k.castSucc = (Finset.Iic k).map Fin.castSuccEmb := by
  ext x
  simp only [Finset.mem_Iic, Finset.mem_map, Fin.castSuccEmb_apply]
  constructor
  · intro hx
    have hxk : x.1 ≤ k.1 := hx
    exact ⟨⟨x.1, by omega⟩, hxk, Fin.ext rfl⟩
  · rintro ⟨t, htk, rfl⟩
    exact htk

private lemma sum_Iic_castSucc_snoc {m : ℕ} (u : Fin m → ℕ) (r : ℕ) (k : Fin m) :
    ∑ j ∈ Finset.Iic k.castSucc, Fin.snoc u r j = ∑ j ∈ Finset.Iic k, u j := by
  rw [Iic_castSucc_eq_map, Finset.sum_map]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [Fin.snoc_castSucc]

private lemma sum_univ_snoc {m : ℕ} (u : Fin m → ℕ) (r : ℕ) :
    ∑ j : Fin (m + 1), Fin.snoc u r j = ∑ j : Fin m, u j + r := by
  rw [Fin.sum_univ_castSucc]
  simp [Fin.snoc_castSucc, Fin.snoc_last]

/-- Exact combinatorial collapsing identity for a product of `m + 1` binomial coefficients
`(α k + i).choose (α k)` in terms of `m`-dimensional bounded partial-sum weights. -/
theorem prod_add_choose_eq_sum_conjectureOne (m : ℕ) (α : Fin (m + 1) → ℕ) (i : ℕ) :
    ∏ k : Fin (m + 1), (α k + i).choose (α k) =
      ∑ u ∈ Fintype.piFinset (fun k : Fin m ↦ Finset.range (α k.castSucc + 1)),
        (∏ k : Fin m,
          (α k.castSucc).choose (u k) *
            (α k.succ + ∑ j ∈ Finset.Iic k, u j).choose (α k.succ)) *
          (α (Fin.last m) + i).choose (α (Fin.last m) + ∑ j : Fin m, u j) := by
  induction m with
  | zero =>
    rw [Fin.prod_univ_one]
    have hpi :
        Fintype.piFinset (fun k : Fin 0 ↦ Finset.range (α k.castSucc + 1)) =
          Finset.univ := Fintype.piFinset_of_isEmpty _
    rw [hpi, Finset.univ_unique]
    simp [Fin.last]
  | succ m ih =>
    let α' : Fin (m + 1) → ℕ := fun k ↦ α k.castSucc
    let b : ℕ := α (Fin.last m).castSucc
    let a : ℕ := α (Fin.last (m + 1))
    rw [Fin.prod_univ_castSucc, ih α', Finset.sum_mul]
    have hstep :
        (∑ u ∈ Fintype.piFinset (fun k : Fin m ↦ Finset.range (α' k.castSucc + 1)),
          (∏ k : Fin m,
            (α' k.castSucc).choose (u k) *
              (α' k.succ + ∑ j ∈ Finset.Iic k, u j).choose (α' k.succ)) *
            (α' (Fin.last m) + i).choose (α' (Fin.last m) + ∑ j : Fin m, u j) *
            (a + i).choose a) =
          ∑ u ∈ Fintype.piFinset (fun k : Fin m ↦ Finset.range (α k.castSucc.castSucc + 1)),
            ∑ r ∈ Finset.range (b + 1),
              (∏ k : Fin m,
                (α k.castSucc.castSucc).choose (u k) *
                  (α k.succ.castSucc + ∑ j ∈ Finset.Iic k, u j).choose (α k.succ.castSucc)) *
                (b.choose r * (a + (∑ j : Fin m, u j + r)).choose a) *
                (a + i).choose (a + (∑ j : Fin m, u j + r)) := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      have hb : α' (Fin.last m) = b := rfl
      rw [hb, vandermonde_shift_choose b (∑ j : Fin m, u j) i, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hab :
          i.choose (∑ j : Fin m, u j + r) * (a + i).choose a =
            (a + (∑ j : Fin m, u j + r)).choose a *
              (a + i).choose (a + (∑ j : Fin m, u j + r)) :=
        choose_mul_add_choose a (∑ j : Fin m, u j + r) i
      calc
        (∏ k : Fin m,
              (α' k.castSucc).choose (u k) *
                (α' k.succ + ∑ j ∈ Finset.Iic k, u j).choose (α' k.succ)) *
            (b.choose r * i.choose (∑ j : Fin m, u j + r)) * (a + i).choose a
          = (∏ k : Fin m,
                (α' k.castSucc).choose (u k) *
                  (α' k.succ + ∑ j ∈ Finset.Iic k, u j).choose (α' k.succ)) *
              b.choose r * (i.choose (∑ j : Fin m, u j + r) * (a + i).choose a) := by ring
        _ = (∏ k : Fin m,
                (α' k.castSucc).choose (u k) *
                  (α' k.succ + ∑ j ∈ Finset.Iic k, u j).choose (α' k.succ)) *
              b.choose r *
              ((a + (∑ j : Fin m, u j + r)).choose a *
                (a + i).choose (a + (∑ j : Fin m, u j + r))) := by rw [hab]
        _ = (∏ k : Fin m,
                (α k.castSucc.castSucc).choose (u k) *
                  (α k.succ.castSucc + ∑ j ∈ Finset.Iic k, u j).choose (α k.succ.castSucc)) *
              (b.choose r * (a + (∑ j : Fin m, u j + r)).choose a) *
              (a + i).choose (a + (∑ j : Fin m, u j + r)) := by
            dsimp only [α']
            ring
    rw [hstep]
    symm
    rw [sum_piFinset_snoc (fun k : Fin (m + 1) ↦ Finset.range (α k.castSucc + 1))]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Fin.prod_univ_castSucc, sum_univ_snoc]
    have hpref :
        (∏ k : Fin m,
          (α k.castSucc.castSucc).choose ((Fin.snoc u r : Fin (m + 1) → ℕ) k.castSucc) *
            (α k.castSucc.succ +
                ∑ j ∈ Finset.Iic k.castSucc, (Fin.snoc u r : Fin (m + 1) → ℕ) j).choose
              (α k.castSucc.succ)) =
          ∏ k : Fin m,
            (α k.castSucc.castSucc).choose (u k) *
              (α k.succ.castSucc + ∑ j ∈ Finset.Iic k, u j).choose (α k.succ.castSucc) := by
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      have hsucc : k.castSucc.succ = k.succ.castSucc := Fin.ext rfl
      rw [Fin.snoc_castSucc, sum_Iic_castSucc_snoc, hsucc]
    have hlast_iic : Finset.Iic (Fin.last m) = (Finset.univ : Finset (Fin (m + 1))) := by
      ext x
      simp [Fin.le_last]
    have hlast_succ : (Fin.last m).succ = Fin.last (m + 1) := Fin.ext rfl
    rw [hpref, Fin.snoc_last, hlast_iic, sum_univ_snoc, hlast_succ]

/-! ### 2. Geometric-Binomial Series and Unconditional Proof of Conjecture 1 -/

private lemma hasSum_half_pow_mul_add_choose (a s : ℕ) :
    HasSum (fun i : ℕ ↦ (1 / 2 : ℝ) * (1 / 2) ^ i * ((a + i).choose (a + s) : ℝ))
      ((2 : ℝ) ^ a) := by
  let f : ℕ → ℝ := fun i ↦ (1 / 2 : ℝ) * (1 / 2) ^ i * ((a + i).choose (a + s) : ℝ)
  have hzero : ∑ i ∈ Finset.range s, f i = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have his : i < s := Finset.mem_range.mp hi
    have hch : (a + i).choose (a + s) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [f, hch]
  rw [← hasSum_nat_add_iff' s, hzero, sub_zero]
  have hbase :
      HasSum
        (fun t : ℕ ↦ Ring.multichoose ((a + s + 1 : ℕ) : ℝ) t * (1 / 2 : ℝ) ^ t)
        (1 / (1 - (1 / 2 : ℝ)) ^ ((a + s + 1 : ℕ) : ℝ)) :=
    TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one (by norm_num)
  have hval :
      (1 / 2 : ℝ) ^ (s + 1) * (1 / (1 - (1 / 2 : ℝ)) ^ ((a + s + 1 : ℕ) : ℝ)) = (2 : ℝ) ^ a := by
    have hsub : (1 - (1 / 2 : ℝ)) = (1 / 2 : ℝ) := by norm_num
    rw [hsub, Real.rpow_natCast]
    simp only [one_div, inv_pow, _root_.pow_add]
    have h2 : (2 : ℝ) ^ (s + 1) ≠ 0 := by positivity
    field_simp [h2]
  have hmul := hbase.mul_left ((1 / 2 : ℝ) ^ (s + 1))
  rw [hval] at hmul
  refine hmul.congr_fun fun t ↦ ?_
  have hmc : Ring.multichoose ((a + s + 1 : ℕ) : ℝ) t = ((a + s + t).choose (a + s) : ℝ) := by
    rw [Ring.multichoose_eq]
    have harg : ((a + s + 1 : ℕ) : ℝ) + (t : ℝ) - 1 = ((a + s + t : ℕ) : ℝ) := by
      push_cast
      ring
    rw [harg, Ring.choose_natCast, Nat.choose_symm_add]
  rw [hmc, _root_.pow_add, _root_.pow_succ']
  have hadd : a + (t + s) = a + s + t := by omega
  rw [hadd]
  ring

/-- Exact finite non-alternating binomial formula for `κ₀` on any `Fin (m + 1)`-indexed product of
prime powers over `ℕ`. -/
theorem kappaZero_eq_conjectureOne_prime_pow {m : ℕ} {p : Fin (m + 1) → ℕ}
    (α : Fin (m + 1) → ℕ) (hp_inj : Function.Injective p) (hp : ∀ k, (p k).Prime) :
    kappaZero (∏ k : Fin (m + 1), p k ^ α k) =
      2 ^ α (Fin.last m) *
        ∑ u ∈ Fintype.piFinset (fun k : Fin m ↦ Finset.range (α k.castSucc + 1)),
          ∏ k : Fin m,
            (α k.castSucc).choose (u k) *
              (α k.succ + ∑ j ∈ Finset.Iic k, u j).choose (α k.succ) := by
  let s := Fintype.piFinset (fun k : Fin m ↦ Finset.range (α k.castSucc + 1))
  let W : (Fin m → ℕ) → ℕ := fun u ↦
    ∏ k : Fin m, (α k.castSucc).choose (u k) *
      (α k.succ + ∑ j ∈ Finset.Iic k, u j).choose (α k.succ)
  have hseries := hasSum_kappaZero_prime_pow α hp_inj hp
  have hterm : ∀ u ∈ s,
      HasSum
        (fun i : ℕ ↦
          (W u : ℝ) *
            ((1 / 2 : ℝ) * (1 / 2) ^ i *
              ((α (Fin.last m) + i).choose (α (Fin.last m) + ∑ j : Fin m, u j) : ℝ)))
        ((W u : ℝ) * (2 : ℝ) ^ α (Fin.last m)) := fun u _ ↦
    (hasSum_half_pow_mul_add_choose (α (Fin.last m)) (∑ j : Fin m, u j)).mul_left (W u : ℝ)
  have hsum :
      HasSum
        (fun i : ℕ ↦
          ∑ u ∈ s,
            (W u : ℝ) *
              ((1 / 2 : ℝ) * (1 / 2) ^ i *
                ((α (Fin.last m) + i).choose (α (Fin.last m) + ∑ j : Fin m, u j) : ℝ)))
        (∑ u ∈ s, (W u : ℝ) * (2 : ℝ) ^ α (Fin.last m)) :=
    hasSum_sum hterm
  have hcongr :
      HasSum
        (fun i : ℕ ↦ (1 / 2 : ℝ) * (1 / 2) ^ i * ∏ k : Fin (m + 1), ((α k + i).choose (α k) : ℝ))
        (∑ u ∈ s, (W u : ℝ) * (2 : ℝ) ^ α (Fin.last m)) := by
    refine hsum.congr_fun fun i ↦ ?_
    have hcomb :
        (∏ k : Fin (m + 1), ((α k + i).choose (α k) : ℝ)) =
          ∑ u ∈ s,
            (W u : ℝ) *
              ((α (Fin.last m) + i).choose (α (Fin.last m) + ∑ j : Fin m, u j) : ℝ) := by
      exact_mod_cast prod_add_choose_eq_sum_conjectureOne m α i
    rw [hcomb, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    ring
  have heqR :
      (kappaZero (∏ k : Fin (m + 1), p k ^ α k) : ℝ) =
        ((2 ^ α (Fin.last m) * ∑ u ∈ s, W u : ℕ) : ℝ) := by
    rw [hseries.unique hcongr, ← Finset.sum_mul, mul_comm]
    push_cast
    rfl
  exact Nat.cast_injective heqR

/-- Exact finite non-alternating binomial formula for `2 * K` on a `Fin (m + 1)`-indexed product of
prime powers when `2 ≤ ∏ k, p k ^ α k`. -/
theorem two_mul_kalmarK_eq_conjectureOne_prime_pow {m : ℕ} {p : Fin (m + 1) → ℕ}
    (α : Fin (m + 1) → ℕ) (hp_inj : Function.Injective p) (hp : ∀ k, (p k).Prime)
    (hn : 2 ≤ ∏ k : Fin (m + 1), p k ^ α k) :
    2 * kalmarK (∏ k : Fin (m + 1), p k ^ α k) =
      2 ^ α (Fin.last m) *
        ∑ u ∈ Fintype.piFinset (fun k : Fin m ↦ Finset.range (α k.castSucc + 1)),
          ∏ k : Fin m,
            (α k.castSucc).choose (u k) *
              (α k.succ + ∑ j ∈ Finset.Iic k, u j).choose (α k.succ) := by
  rw [← kappaZero_eq_two_mul_kalmarK hn]
  exact kappaZero_eq_conjectureOne_prime_pow α hp_inj hp

private lemma prod_equiv_primeFactors_pow {n ω : ℕ} (hn : n ≠ 0)
    (e : Fin ω ≃ n.primeFactors) :
    ∏ k : Fin ω, (e k).1 ^ n.factorization (e k).1 = n := by
  calc
    ∏ k : Fin ω, (e k).1 ^ n.factorization (e k).1
      = ∏ q : n.primeFactors, (q : ℕ) ^ n.factorization q :=
        Fintype.prod_equiv e _ (fun q : n.primeFactors ↦ (q : ℕ) ^ n.factorization q) fun _ ↦ rfl
    _ = n := (Nat.prod_primeFactors_coe_pow_factorization hn).symm

/-- Intrinsic finite non-alternating binomial formula for `κ₀(n)` (`n ≠ 0`) under an arbitrary
enumeration `e : Fin (m + 1) ≃ n.primeFactors`. -/
theorem kappaZero_eq_conjectureOne_of_equiv {n m : ℕ} (hn : n ≠ 0)
    (e : Fin (m + 1) ≃ n.primeFactors) :
    kappaZero n =
      2 ^ n.factorization (e (Fin.last m)).1 *
        ∑ u ∈ Fintype.piFinset
            (fun k : Fin m ↦ Finset.range (n.factorization (e k.castSucc).1 + 1)),
          ∏ k : Fin m,
            (n.factorization (e k.castSucc).1).choose (u k) *
              (n.factorization (e k.succ).1 + ∑ j ∈ Finset.Iic k, u j).choose
                (n.factorization (e k.succ).1) := by
  let p : Fin (m + 1) → ℕ := fun k ↦ (e k).1
  let α : Fin (m + 1) → ℕ := fun k ↦ n.factorization (p k)
  have hp_inj : Function.Injective p := Subtype.val_injective.comp e.injective
  have hp : ∀ k, (p k).Prime := fun k ↦ Nat.prime_of_mem_primeFactors (e k).2
  have hprod : ∏ k : Fin (m + 1), p k ^ α k = n := prod_equiv_primeFactors_pow hn e
  simpa only [hprod] using kappaZero_eq_conjectureOne_prime_pow α hp_inj hp

/-- Intrinsic finite non-alternating binomial formula for `2 * K(n)` (`2 ≤ n`) under an arbitrary
enumeration `e : Fin (m + 1) ≃ n.primeFactors`. -/
theorem two_mul_kalmarK_eq_conjectureOne_of_equiv {n m : ℕ} (hn : 2 ≤ n)
    (e : Fin (m + 1) ≃ n.primeFactors) :
    2 * kalmarK n =
      2 ^ n.factorization (e (Fin.last m)).1 *
        ∑ u ∈ Fintype.piFinset
            (fun k : Fin m ↦ Finset.range (n.factorization (e k.castSucc).1 + 1)),
          ∏ k : Fin m,
            (n.factorization (e k.castSucc).1).choose (u k) *
              (n.factorization (e k.succ).1 + ∑ j ∈ Finset.Iic k, u j).choose
                (n.factorization (e k.succ).1) := by
  rw [← kappaZero_eq_two_mul_kalmarK hn]
  exact kappaZero_eq_conjectureOne_of_equiv (by omega : n ≠ 0) e

/-- Canonical intrinsic finite non-alternating binomial formula for `κ₀(n)` (`2 ≤ n`), indexed via
`n.primeFactors.equivFin`. -/
theorem kappaZero_eq_conjectureOne {n : ℕ} (hn : 2 ≤ n) :
    kappaZero n =
      2 ^ n.factorization
          (n.primeFactors.equivFin.symm
            ((Fin.last (n.primeFactors.card - 1)).cast
              (Nat.sub_add_cancel
                (Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr hn))))).1 *
        ∑ u ∈ Fintype.piFinset
            (fun k : Fin (n.primeFactors.card - 1) ↦
              Finset.range
                (n.factorization
                  (n.primeFactors.equivFin.symm
                    (k.castSucc.cast
                      (Nat.sub_add_cancel
                        (Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr hn))))).1 + 1)),
          ∏ k : Fin (n.primeFactors.card - 1),
            (n.factorization
                (n.primeFactors.equivFin.symm
                  (k.castSucc.cast
                    (Nat.sub_add_cancel
                      (Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr hn))))).1).choose
                (u k) *
              (n.factorization
                  (n.primeFactors.equivFin.symm
                    (k.succ.cast
                      (Nat.sub_add_cancel
                        (Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr hn))))).1 +
                  ∑ j ∈ Finset.Iic k, u j).choose
                (n.factorization
                  (n.primeFactors.equivFin.symm
                    (k.succ.cast
                      (Nat.sub_add_cancel
                        (Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr hn))))).1) := by
  let hcard : (n.primeFactors.card - 1) + 1 = n.primeFactors.card :=
    Nat.sub_add_cancel (Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr hn))
  let e : Fin ((n.primeFactors.card - 1) + 1) ≃ n.primeFactors :=
    (finCongr hcard).trans n.primeFactors.equivFin.symm
  exact kappaZero_eq_conjectureOne_of_equiv (by omega : n ≠ 0) e

/-- Canonical intrinsic finite non-alternating binomial formula for `2 * K(n)` (`2 ≤ n`), indexed
via `n.primeFactors.equivFin`. -/
theorem two_mul_kalmarK_eq_conjectureOne {n : ℕ} (hn : 2 ≤ n) :
    2 * kalmarK n =
      2 ^ n.factorization
          (n.primeFactors.equivFin.symm
            ((Fin.last (n.primeFactors.card - 1)).cast
              (Nat.sub_add_cancel
                (Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr hn))))).1 *
        ∑ u ∈ Fintype.piFinset
            (fun k : Fin (n.primeFactors.card - 1) ↦
              Finset.range
                (n.factorization
                  (n.primeFactors.equivFin.symm
                    (k.castSucc.cast
                      (Nat.sub_add_cancel
                        (Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr hn))))).1 + 1)),
          ∏ k : Fin (n.primeFactors.card - 1),
            (n.factorization
                (n.primeFactors.equivFin.symm
                  (k.castSucc.cast
                    (Nat.sub_add_cancel
                      (Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr hn))))).1).choose
                (u k) *
              (n.factorization
                  (n.primeFactors.equivFin.symm
                    (k.succ.cast
                      (Nat.sub_add_cancel
                        (Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr hn))))).1 +
                  ∑ j ∈ Finset.Iic k, u j).choose
                (n.factorization
                  (n.primeFactors.equivFin.symm
                    (k.succ.cast
                      (Nat.sub_add_cancel
                        (Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr hn))))).1) := by
  rw [← kappaZero_eq_two_mul_kalmarK hn]
  exact kappaZero_eq_conjectureOne hn

/-! ### 3. Symmetric Form of Conjecture 1 and the `ω = 4` Example -/

private lemma Iio_succ_eq_map {m : ℕ} (k : Fin m) :
    Finset.Iio k.succ = (Finset.Iic k).map Fin.castSuccEmb := by
  ext x
  simp only [Finset.mem_Iio, Finset.mem_map, Finset.mem_Iic, Fin.castSuccEmb_apply]
  constructor
  · intro hx
    have hxk : x.1 < k.1 + 1 := hx
    exact ⟨⟨x.1, by omega⟩, Nat.lt_succ_iff.mp hxk, Fin.ext rfl⟩
  · rintro ⟨t, htk, rfl⟩
    exact Nat.lt_succ_of_le htk

/-- Algebraic equivalence between the symmetric `(m + 1)`-fold non-alternating binomial sum and
the asymmetric `m`-fold sum upon summing out the final variable `u (Fin.last m)`. -/
theorem conjectureOneSymm_succ_eq_conjectureOne {m : ℕ} (α : Fin (m + 1) → ℕ) :
    (∑ u ∈ Fintype.piFinset (fun k : Fin (m + 1) ↦ Finset.range (α k + 1)),
      ∏ k : Fin (m + 1),
        (α k).choose (u k) * (α k + ∑ j ∈ Finset.Iio k, u j).choose (α k)) =
      2 ^ α (Fin.last m) *
        ∑ u ∈ Fintype.piFinset (fun k : Fin m ↦ Finset.range (α k.castSucc + 1)),
          ∏ k : Fin m,
            (α k.castSucc).choose (u k) *
              (α k.succ + ∑ j ∈ Finset.Iic k, u j).choose (α k.succ) := by
  rw [sum_piFinset_snoc (fun k : Fin (m + 1) ↦ Finset.range (α k + 1))]
  have hinner :
      (∑ u ∈ Fintype.piFinset (fun k : Fin m ↦ Finset.range (α k.castSucc + 1)),
        ∑ r ∈ Finset.range (α (Fin.last m) + 1),
          ∏ k : Fin (m + 1),
            (α k).choose ((Fin.snoc u r : Fin (m + 1) → ℕ) k) *
              (α k + ∑ j ∈ Finset.Iio k, (Fin.snoc u r : Fin (m + 1) → ℕ) j).choose (α k)) =
        ∑ u ∈ Fintype.piFinset (fun k : Fin m ↦ Finset.range (α k.castSucc + 1)),
          (∏ k : Fin m,
            (α k.castSucc).choose (u k) *
              (α k.succ + ∑ j ∈ Finset.Iic k, u j).choose (α k.succ)) *
            ∑ r ∈ Finset.range (α (Fin.last m) + 1), (α (Fin.last m)).choose r := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.prod_mul_distrib, Fin.prod_univ_castSucc, Fin.prod_univ_succ]
    have hzero : Finset.Iio (0 : Fin (m + 1)) = ∅ := by
      ext x
      simp
    have h0 :
        (α 0 + ∑ j ∈ Finset.Iio (0 : Fin (m + 1)),
          (Fin.snoc u r : Fin (m + 1) → ℕ) j).choose (α 0) = 1 := by
      rw [hzero, Finset.sum_empty, add_zero, Nat.choose_self]
    have htail :
        (∏ k : Fin m,
          (α k.succ + ∑ j ∈ Finset.Iio k.succ,
            (Fin.snoc u r : Fin (m + 1) → ℕ) j).choose (α k.succ)) =
          ∏ k : Fin m, (α k.succ + ∑ j ∈ Finset.Iic k, u j).choose (α k.succ) := by
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      rw [Iio_succ_eq_map, Finset.sum_map]
      have hsum :
          (∑ x ∈ Finset.Iic k, (Fin.snoc u r : Fin (m + 1) → ℕ) (Fin.castSuccEmb x)) =
            ∑ j ∈ Finset.Iic k, u j := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [Fin.castSuccEmb_apply, Fin.snoc_castSucc]
      rw [hsum]
    have hhead :
        (∏ k : Fin m, (α k.castSucc).choose ((Fin.snoc u r : Fin (m + 1) → ℕ) k.castSucc)) =
          ∏ k : Fin m, (α k.castSucc).choose (u k) :=
      Finset.prod_congr rfl fun k _ ↦ by simp [Fin.snoc_castSucc]
    rw [h0, one_mul, hhead, htail, Fin.snoc_last,
      mul_right_comm _ ((α (Fin.last m)).choose r) _, ← Finset.prod_mul_distrib]
  rw [hinner]
  simp_rw [Nat.sum_range_choose]
  rw [← Finset.sum_mul, mul_comm]

/-- Symmetric finite non-alternating binomial formula for `κ₀`, valid for all `ω : ℕ` (including
`ω = 0`, where `n = 1`). -/
theorem kappaZero_eq_conjectureOneSymm_prime_pow {ω : ℕ} {p : Fin ω → ℕ}
    (α : Fin ω → ℕ) (hp_inj : Function.Injective p) (hp : ∀ k, (p k).Prime) :
    kappaZero (∏ k : Fin ω, p k ^ α k) =
      ∑ u ∈ Fintype.piFinset (fun k : Fin ω ↦ Finset.range (α k + 1)),
        ∏ k : Fin ω,
          (α k).choose (u k) * (α k + ∑ j ∈ Finset.Iio k, u j).choose (α k) := by
  rcases ω with _ | m
  · simp
  · rw [conjectureOneSymm_succ_eq_conjectureOne]
    exact kappaZero_eq_conjectureOne_prime_pow α hp_inj hp

/-- Symmetric finite non-alternating binomial formula for `2 * K` when `2 ≤ ∏ k, p k ^ α k`. -/
theorem two_mul_kalmarK_eq_conjectureOneSymm_prime_pow {ω : ℕ} {p : Fin ω → ℕ}
    (α : Fin ω → ℕ) (hp_inj : Function.Injective p) (hp : ∀ k, (p k).Prime)
    (hn : 2 ≤ ∏ k : Fin ω, p k ^ α k) :
    2 * kalmarK (∏ k : Fin ω, p k ^ α k) =
      ∑ u ∈ Fintype.piFinset (fun k : Fin ω ↦ Finset.range (α k + 1)),
        ∏ k : Fin ω,
          (α k).choose (u k) * (α k + ∑ j ∈ Finset.Iio k, u j).choose (α k) := by
  rw [← kappaZero_eq_two_mul_kalmarK hn]
  exact kappaZero_eq_conjectureOneSymm_prime_pow α hp_inj hp

/-- Intrinsic symmetric finite non-alternating binomial formula for `κ₀(n)` (`n ≠ 0`) under an
arbitrary enumeration `e : Fin ω ≃ n.primeFactors`. -/
theorem kappaZero_eq_conjectureOneSymm_of_equiv {n ω : ℕ} (hn : n ≠ 0)
    (e : Fin ω ≃ n.primeFactors) :
    kappaZero n =
      ∑ u ∈ Fintype.piFinset (fun k : Fin ω ↦ Finset.range (n.factorization (e k).1 + 1)),
        ∏ k : Fin ω,
          (n.factorization (e k).1).choose (u k) *
            (n.factorization (e k).1 + ∑ j ∈ Finset.Iio k, u j).choose
              (n.factorization (e k).1) := by
  let p : Fin ω → ℕ := fun k ↦ (e k).1
  let α : Fin ω → ℕ := fun k ↦ n.factorization (p k)
  have hp_inj : Function.Injective p := Subtype.val_injective.comp e.injective
  have hp : ∀ k, (p k).Prime := fun k ↦ Nat.prime_of_mem_primeFactors (e k).2
  have hprod : ∏ k : Fin ω, p k ^ α k = n := prod_equiv_primeFactors_pow hn e
  simpa only [hprod] using kappaZero_eq_conjectureOneSymm_prime_pow α hp_inj hp

/-- Canonical intrinsic symmetric finite non-alternating binomial formula for `κ₀(n)` (`n ≠ 0`),
valid for all `n ≥ 1` (including `n = 1` where `ω = 0`). -/
theorem kappaZero_eq_conjectureOneSymm {n : ℕ} (hn : n ≠ 0) :
    kappaZero n =
      ∑ u ∈ Fintype.piFinset
          (fun k : Fin n.primeFactors.card ↦
            Finset.range (n.factorization (n.primeFactors.equivFin.symm k).1 + 1)),
        ∏ k : Fin n.primeFactors.card,
          (n.factorization (n.primeFactors.equivFin.symm k).1).choose (u k) *
            (n.factorization (n.primeFactors.equivFin.symm k).1 + ∑ j ∈ Finset.Iio k, u j).choose
              (n.factorization (n.primeFactors.equivFin.symm k).1) :=
  kappaZero_eq_conjectureOneSymm_of_equiv hn n.primeFactors.equivFin.symm

/-- Canonical intrinsic symmetric finite non-alternating binomial formula for `2 * K(n)`
(`2 ≤ n`). -/
theorem two_mul_kalmarK_eq_conjectureOneSymm {n : ℕ} (hn : 2 ≤ n) :
    2 * kalmarK n =
      ∑ u ∈ Fintype.piFinset
          (fun k : Fin n.primeFactors.card ↦
            Finset.range (n.factorization (n.primeFactors.equivFin.symm k).1 + 1)),
        ∏ k : Fin n.primeFactors.card,
          (n.factorization (n.primeFactors.equivFin.symm k).1).choose (u k) *
            (n.factorization (n.primeFactors.equivFin.symm k).1 + ∑ j ∈ Finset.Iio k, u j).choose
              (n.factorization (n.primeFactors.equivFin.symm k).1) := by
  rw [← kappaZero_eq_two_mul_kalmarK hn]
  exact kappaZero_eq_conjectureOneSymm (by omega : n ≠ 0)

/-- Explicit four-prime specialization (`ω = 4`) of the finite non-alternating binomial formula for
`κ₀(p₁ ^ α₁ * p₂ ^ α₂ * p₃ ^ α₃ * p₄ ^ α₄)`. -/
theorem kappaZero_four_prime_pow_conjectureOne
    {p₁ p₂ p₃ p₄ α₁ α₂ α₃ α₄ : ℕ}
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hp₃ : p₃.Prime) (hp₄ : p₄.Prime)
    (h₁₂ : p₁ ≠ p₂) (h₁₃ : p₁ ≠ p₃) (h₁₄ : p₁ ≠ p₄)
    (h₂₃ : p₂ ≠ p₃) (h₂₄ : p₂ ≠ p₄) (h₃₄ : p₃ ≠ p₄) :
    kappaZero (p₁ ^ α₁ * p₂ ^ α₂ * p₃ ^ α₃ * p₄ ^ α₄) =
      2 ^ α₄ *
        ∑ i₁ ∈ Finset.range (α₁ + 1),
          ∑ i₂ ∈ Finset.range (α₂ + 1),
            ∑ i₃ ∈ Finset.range (α₃ + 1),
              α₁.choose i₁ * α₂.choose i₂ * α₃.choose i₃ *
                (α₂ + i₁).choose α₂ * (α₃ + i₁ + i₂).choose α₃ *
                (α₄ + i₁ + i₂ + i₃).choose α₄ := by
  let p : Fin 4 → ℕ := ![p₁, p₂, p₃, p₄]
  let α : Fin 4 → ℕ := ![α₁, α₂, α₃, α₄]
  have hp_inj : Function.Injective p := by
    intro a b hab
    fin_cases a <;> fin_cases b <;>
      first
      | rfl
      | exact absurd hab h₁₂
      | exact absurd hab h₁₃
      | exact absurd hab h₁₄
      | exact absurd hab h₂₃
      | exact absurd hab h₂₄
      | exact absurd hab h₃₄
      | exact absurd hab.symm h₁₂
      | exact absurd hab.symm h₁₃
      | exact absurd hab.symm h₁₄
      | exact absurd hab.symm h₂₃
      | exact absurd hab.symm h₂₄
      | exact absurd hab.symm h₃₄
  have hp_all : ∀ k, (p k).Prime := fun k ↦ by fin_cases k <;> assumption
  have hmain := kappaZero_eq_conjectureOne_prime_pow α hp_inj hp_all
  have hprod : ∏ k : Fin 4, p k ^ α k = p₁ ^ α₁ * p₂ ^ α₂ * p₃ ^ α₃ * p₄ ^ α₄ := by
    simp [Fin.prod_univ_four, p, α, mul_assoc]
  rw [hprod] at hmain
  rw [hmain]
  congr 1
  rw [sum_piFinset_snoc, sum_piFinset_snoc, sum_piFinset_snoc]
  rw [Fintype.piFinset_of_isEmpty, Finset.univ_unique, Finset.sum_singleton]
  refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun i₂ _ ↦
    Finset.sum_congr rfl fun i₃ _ ↦ ?_
  rw [Fin.prod_univ_three]
  have h0 : Finset.Iic (0 : Fin 3) = {0} := by decide
  have h1 : Finset.Iic (1 : Fin 3) = {0, 1} := by decide
  have h2 : Finset.Iic (2 : Fin 3) = {0, 1, 2} := by decide
  rw [h0, h1, h2]
  simp only [Finset.sum_singleton, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)]
  rw [Finset.sum_insert (by decide : (0 : Fin 3) ∉ ({1, 2} : Finset (Fin 3))),
    Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)]
  have hv :
      ∀ u : Fin 0 → ℕ,
        (Fin.snoc (Fin.snoc (Fin.snoc u i₁) i₂) i₃ : Fin 3 → ℕ) = ![i₁, i₂, i₃] :=
    fun u ↦ by
      ext k
      fin_cases k <;> simp [Fin.snoc]
  rw [hv _]
  change
    α₁.choose i₁ * (α₂ + i₁).choose α₂ *
        (α₂.choose i₂ * (α₃ + (i₁ + i₂)).choose α₃) *
        (α₃.choose i₃ * (α₄ + (i₁ + (i₂ + i₃))).choose α₄) =
      α₁.choose i₁ * α₂.choose i₂ * α₃.choose i₃ *
        (α₂ + i₁).choose α₂ * (α₃ + i₁ + i₂).choose α₃ *
        (α₄ + i₁ + i₂ + i₃).choose α₄
  rw [← Nat.add_assoc α₃ i₁ i₂, ← Nat.add_assoc α₄ i₁ (i₂ + i₃), ← Nat.add_assoc (α₄ + i₁) i₂ i₃]
  ring

/-! ### 4. Maximal Prime-Exponent Divisibility Corollary -/

/-- Maximal-exponent divisibility: `2 ^ Nat.maxPrimeExponent n ∣ κ₀(n)` for every `n : ℕ`. -/
theorem two_pow_maxPrimeExponent_dvd_kappaZero (n : ℕ) :
    2 ^ Nat.maxPrimeExponent n ∣ kappaZero n := by
  rcases le_or_gt n 1 with hn1 | hn2
  · interval_cases n <;> simp
  · obtain ⟨pStar, hpStar_mem, hpStar_eq⟩ := Nat.exists_prime_factorization_eq_maxPrimeExponent hn2
    let t : Finset ℕ := n.primeFactors.erase pStar
    let m : ℕ := t.card
    have hcard : m + 1 = n.primeFactors.card := Finset.card_erase_add_one hpStar_mem
    let e₀ : Fin m ≃ t := t.equivFin.symm
    let f : Fin (m + 1) → n.primeFactors :=
      Fin.lastCases ⟨pStar, hpStar_mem⟩ fun k ↦ ⟨(e₀ k).1, Finset.erase_subset _ _ (e₀ k).2⟩
    have hf_inj : Function.Injective f := by
      intro a b hab
      induction a using Fin.lastCases with
      | last =>
        induction b using Fin.lastCases with
        | last => rfl
        | cast j =>
          have hne : (e₀ j).1 ≠ pStar := (Finset.mem_erase.mp (e₀ j).2).1
          have hval : pStar = (e₀ j).1 := by
            simpa [f, Fin.lastCases_last, Fin.lastCases_castSucc] using congrArg Subtype.val hab
          exact absurd hval.symm hne
      | cast i =>
        induction b using Fin.lastCases with
        | last =>
          have hne : (e₀ i).1 ≠ pStar := (Finset.mem_erase.mp (e₀ i).2).1
          have hval : (e₀ i).1 = pStar := by
            simpa [f, Fin.lastCases_last, Fin.lastCases_castSucc] using congrArg Subtype.val hab
          exact absurd hval hne
        | cast j =>
          have hval : (e₀ i).1 = (e₀ j).1 := by
            simpa [f, Fin.lastCases_castSucc] using congrArg Subtype.val hab
          have he0 : e₀ i = e₀ j := Subtype.ext hval
          rw [e₀.injective he0]
    have hf_bij : Function.Bijective f :=
      (Fintype.bijective_iff_injective_and_card f).mpr
        ⟨hf_inj, by simp [Fintype.card_coe, hcard]⟩
    let e : Fin (m + 1) ≃ n.primeFactors := Equiv.ofBijective f hf_bij
    have he_last : (e (Fin.last m)).1 = pStar := by
      simp [e, f, Fin.lastCases_last]
    have hconj := kappaZero_eq_conjectureOne_of_equiv (by omega : n ≠ 0) e
    rw [he_last, hpStar_eq] at hconj
    rw [hconj]
    exact dvd_mul_right _ _

/-- Maximal-exponent divisibility for `K(n)`: `2 ^ (Nat.maxPrimeExponent n - 1) ∣ K(n)` for every
`n ≥ 2`. -/
theorem two_pow_maxPrimeExponent_sub_one_dvd_kalmarK {n : ℕ} (hn : 2 ≤ n) :
    2 ^ (Nat.maxPrimeExponent n - 1) ∣ kalmarK n := by
  have h1 : 1 ≤ Nat.maxPrimeExponent n := Nat.one_le_maxPrimeExponent_iff.mpr hn
  have hdvd : 2 ^ Nat.maxPrimeExponent n ∣ 2 * kalmarK n := by
    rw [← kappaZero_eq_two_mul_kalmarK hn]
    exact two_pow_maxPrimeExponent_dvd_kappaZero n
  have hpow : 2 ^ Nat.maxPrimeExponent n = 2 * 2 ^ (Nat.maxPrimeExponent n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel h1, _root_.pow_succ']
  rw [hpow] at hdvd
  exact (Nat.mul_dvd_mul_iff_left (by norm_num)).mp hdvd

/-- Coordinatewise divisibility: for any `ω` distinct primes `p` and exponents `α`, `2 ^ α k`
divides `κ₀(∏ j, p j ^ α j)` for every coordinate `k`. -/
theorem two_pow_dvd_kappaZero_prime_pow {ω : ℕ} {p α : Fin ω → ℕ}
    (hp_inj : Function.Injective p) (hp : ∀ k, (p k).Prime) (k : Fin ω) :
    2 ^ α k ∣ kappaZero (∏ j : Fin ω, p j ^ α j) := by
  have hcop : ∀ j : Fin ω, j ≠ k → Nat.Coprime (p j ^ α j) (p k) := fun j hjk ↦
    ((Nat.coprime_primes (hp j) (hp k)).mpr (hp_inj.ne hjk)).pow_left _
  have hfac : (∏ j : Fin ω, p j ^ α j).factorization (p k) = α k := by
    rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ p j ^ α j) (Finset.mem_univ k)]
    have hk0 : p k ^ α k ≠ 0 := pow_ne_zero _ (hp k).ne_zero
    have hrest0 : ∏ j ∈ Finset.univ.erase k, p j ^ α j ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ ↦ pow_ne_zero _ (hp j).ne_zero
    rw [Nat.factorization_mul hk0 hrest0, Finsupp.add_apply, (hp k).factorization_pow,
      Finsupp.single_eq_same]
    have hnot : ¬ p k ∣ ∏ j ∈ Finset.univ.erase k, p j ^ α j := by
      have hcop_prod : Nat.Coprime (p k) (∏ j ∈ Finset.univ.erase k, p j ^ α j) :=
        Nat.Coprime.prod_right fun j hj ↦ (hcop j (Finset.mem_erase.mp hj).1).symm
      exact (hp k).coprime_iff_not_dvd.mp hcop_prod
    rw [Nat.factorization_eq_zero_of_not_dvd hnot, add_zero]
  have hle : α k ≤ Nat.maxPrimeExponent (∏ j : Fin ω, p j ^ α j) := by
    rw [← hfac]
    exact Nat.factorization_le_maxPrimeExponent _ _
  exact (Nat.pow_dvd_pow 2 hle).trans (two_pow_maxPrimeExponent_dvd_kappaZero _)

end ArithmeticFunction

end Papers.arxiv_2307_16691
