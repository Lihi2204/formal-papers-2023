module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ritik Jain, Han-Bom Moon, Peter Wu,
   "Distribution of the number of zeros of polynomials over a finite field", arXiv:2308.14580,
   https://arxiv.org/abs/2308.14580, DOI: https://doi.org/10.2140/involve.2025.18.707. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.CountConvergence
public import Mathlib.Data.Nat.Nth
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2308_14580.Leontev
public import Papers.arxiv_2308_14580.UniformMoments
public import TauCeti.Probability.Distributions.Uniform.Finite

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Single-variable root-count PGF, moments, and Poisson limit (`arXiv:2308.14580`, Section 3)

Formalization of Section 3 and `\label{cor:Possion}` of
*Distribution of the number of zeros of polynomials over a finite field* (`arXiv:2308.14580`):
1. Exact PGF for all `d : ℕ` (`pgf_rootCount_degreeLE`,
   `pgf_evalZeroCount_restrictDegree_fin_one`).
2. Mean `1`, `d = 0` variance `q - 1` (disproving `1 - 1 / q`), and `1 ≤ d` variance `1 - 1 / q`.
3. Stabilized PGF for `q - 1 ≤ d`, Poisson(1) convergence
   (`TendstoInDistribution`, `ProbabilityMeasure ℕ`, `tvDist`, singleton masses), and
   `ZMod` / `GaloisField` witnesses.

## Main declarations

- `Papers.arxiv_2308_14580.FiniteFieldPolyZeros.instFactPrimeNthPrime`
- `Papers.arxiv_2308_14580.pgf_rootCount_degreeLE`,
  `Papers.arxiv_2308_14580.pgf_evalZeroCount_restrictDegree_fin_one`,
  `Papers.arxiv_2308_14580.pgf_rootCount_degreeLE_of_le`,
  `Papers.arxiv_2308_14580.pgf_evalZeroCount_restrictDegree_fin_one_of_le`
- `Papers.arxiv_2308_14580.expectation_rootCount_degreeLE`,
  `Papers.arxiv_2308_14580.expectation_evalZeroCount_restrictDegree_field_fin_one`,
  `Papers.arxiv_2308_14580.variance_rootCount_degreeLE_zero`,
  `Papers.arxiv_2308_14580.variance_rootCount_degreeLE_zero_ne`,
  `Papers.arxiv_2308_14580.variance_rootCount_degreeLE_zero_zmod_two`,
  `Papers.arxiv_2308_14580.variance_rootCount_degreeLE`,
  `Papers.arxiv_2308_14580.variance_evalZeroCount_restrictDegree_fin_one`
- `Papers.arxiv_2308_14580.tendsto_pgf_rootCount_degreeLE`,
  `Papers.arxiv_2308_14580.tendstoInDistribution_rootCount_degreeLE_poissonMeasure`,
  `Papers.arxiv_2308_14580.tendsto_probabilityMeasure_rootCount_degreeLE_poissonMeasure`,
  `Papers.arxiv_2308_14580.tendsto_tvDist_rootCount_degreeLE_poissonMeasure`,
  `Papers.arxiv_2308_14580.tendsto_probReal_rootCount_degreeLE_eq`,
  `Papers.arxiv_2308_14580.tendsto_pgf_evalZeroCount_fin_one`,
  `Papers.arxiv_2308_14580.tendstoInDistribution_evalZeroCount_fin_one_poisson`,
  `Papers.arxiv_2308_14580.tendsto_probabilityMeasure_evalZeroCount_fin_one_poisson`,
  `Papers.arxiv_2308_14580.tendsto_tvDist_evalZeroCount_fin_one_poisson`,
  `Papers.arxiv_2308_14580.tendsto_probReal_evalZeroCount_fin_one_eq`,
  `Papers.arxiv_2308_14580.tendsto_rootCount_zmod_nth_prime_witness`,
  `Papers.arxiv_2308_14580.singleVar_witness_galoisField`

## Source correspondence

`Probability_distribution.tex` (lines 176–178, 265–392):
- `\label{thm:pgf}`, `\label{eqn:pgnn=1}` (lines 274–276, 300–332): `pgf_rootCount_degreeLE`,
  `pgf_evalZeroCount_restrictDegree_fin_one`.
- `\label{cor:meanandvar}` (lines 336–352): `expectation_rootCount_degreeLE`,
  `expectation_evalZeroCount_restrictDegree_field_fin_one`, `variance_rootCount_degreeLE_zero`,
  `variance_rootCount_degreeLE_zero_ne`, `variance_rootCount_degreeLE`,
  `variance_evalZeroCount_restrictDegree_fin_one`.
- `\label{cor:pgf}` (lines 356–377): `pgf_rootCount_degreeLE_of_le`,
  `pgf_evalZeroCount_restrictDegree_fin_one_of_le`.
- `\label{cor:poisson}`, `\label{cor:Possion}` (lines 176–178, 381–389):
  `tendsto_pgf_rootCount_degreeLE`,
  `tendstoInDistribution_rootCount_degreeLE_poissonMeasure`,
  `tendsto_probabilityMeasure_rootCount_degreeLE_poissonMeasure`,
  `tendsto_tvDist_rootCount_degreeLE_poissonMeasure`, `tendsto_probReal_rootCount_degreeLE_eq`,
  and the corresponding `evalZeroCount` limits.

## Formalization Notes

Line 339 omits `1 ≤ d` in `V(X_{1,d}) = 1 - 1 / q`. At `d = 0`,
`Var = q - 1` (`variance_rootCount_degreeLE_zero`), differing from `1 - 1 / q` for every finite
field `F` (`variance_rootCount_degreeLE_zero_ne`). The repaired variance theorems carry `1 ≤ d`
(`variance_rootCount_degreeLE`). See `Leontev.lean` for `\label{eqn:Leontevgenerating}`.
-/

public section

noncomputable section

namespace Papers.arxiv_2308_14580

open Filter MeasureTheory ProbabilityTheory
open scoped FiniteFieldPolyZeros Nat Topology

namespace FiniteFieldPolyZeros

/-- Primality fact for the `n`-th prime number, enabling finite-field synthesis on
`ZMod (Nat.nth Nat.Prime n)`. -/
scoped instance instFactPrimeNthPrime (n : ℕ) : Fact (Nat.Prime (Nat.nth Nat.Prime n)) :=
  ⟨Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime n⟩

end FiniteFieldPolyZeros

/-! ### 1. Univariate probability generating function for all degrees `d` -/

private lemma identDistrib_evalZeroCount_rootCount (F : Type*) [Field F] (d : ℕ) :
    IdentDistrib
      (fun p : MvPolynomial.restrictDegree (Fin 1) F d ↦ evalZeroCount p.1)
      (fun f : Polynomial.degreeLE F d ↦ rootCount f.1)
      (uniformOn Set.univ) (uniformOn Set.univ) := by
  refine identDistrib_of_equiv_uniformOn_univ
    (restrictDegreeFinOneLinearEquiv F d).toEquiv _ _ fun p ↦ ?_
  change rootCount (restrictDegreeFinOneLinearEquiv F d p : Polynomial F) = _
  rw [evalZeroCount_uniqueAlgEquiv, coe_restrictDegreeFinOneLinearEquiv]

private lemma pgf_evalZeroCount_eq_pgf_rootCount (F : Type*) [Field F] (d : ℕ) (t : ℝ) :
    TauCeti.Probability.pgf
        (fun f : MvPolynomial.restrictDegree (Fin 1) F d ↦ evalZeroCount f.1)
        (uniformOn Set.univ) t =
      TauCeti.Probability.pgf (fun f : Polynomial.degreeLE F d ↦ rootCount f.1)
        (uniformOn Set.univ) t := by
  have hid := identDistrib_evalZeroCount_rootCount F d
  rw [← TauCeti.Probability.pgf_map hid.aemeasurable_fst, hid.map_eq,
    TauCeti.Probability.pgf_map hid.aemeasurable_snd]

/-- Exact probability-generating function of `rootCount` on `Polynomial.degreeLE F d`
for every finite field `F`, degree bound `d : ℕ`, and `t : ℝ`. -/
theorem pgf_rootCount_degreeLE (F : Type*) [Field F] [Fintype F] (d : ℕ) (t : ℝ) :
    TauCeti.Probability.pgf (fun f : Polynomial.degreeLE F d ↦ rootCount f.1)
        (uniformOn Set.univ) t =
      ∑ i ∈ Finset.range (d + 1),
        (((Fintype.card F : ℝ) ^ (d + 1 - i) - 1) * ((Fintype.card F).choose i : ℝ)) /
          (Fintype.card F : ℝ) ^ (d + 1) * (t - 1) ^ i +
        t ^ Fintype.card F / (Fintype.card F : ℝ) ^ (d + 1) := by
  let q : ℝ := Fintype.card F
  have hq : q ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h1le : 1 ≤ Fintype.card F := Fintype.card_pos
  have hle (f : Polynomial.degreeLE F d) : rootCount f.1 ≤ Fintype.card F :=
    (rootCount_le f.1).trans_eq Nat.card_eq_fintype_card
  rw [pgf_uniformOn_univ_eq_sum hle t]
  have hprob (k : ℕ) :
      (uniformOn (Set.univ : Set (Polynomial.degreeLE F d))).real
          ((fun f : Polynomial.degreeLE F d ↦ rootCount f.1) ⁻¹' {k}) =
        (boundedDegreeRootCount F d k : ℝ) / q ^ (d + 1) := by
    rw [uniformOn_univ_eq_card_div, card_degreeLE, Nat.card_eq_fintype_card (α := F),
      boundedDegreeRootCount_def, Nat.cast_pow]
  simp_rw [hprob, boundedDegreeRootCount_eq_ite]
  have hsplit' : ∀ k ∈ Finset.range (Fintype.card F + 1),
      ((if k = Fintype.card F then
          (Fintype.card F - 1) * ∑ e ∈ Finset.range (d + 1), monicRootCount F e k + 1
        else (Fintype.card F - 1) * ∑ e ∈ Finset.range (d + 1),
          monicRootCount F e k : ℕ) : ℝ) / q ^ (d + 1) * t ^ k =
        (q - 1) * (∑ e ∈ Finset.range (d + 1), (monicRootCount F e k : ℝ)) /
            q ^ (d + 1) * t ^ k +
          if k = Fintype.card F then t ^ Fintype.card F / q ^ (d + 1) else 0 := fun k _ ↦ by
    split_ifs with hk <;> [subst hk; skip] <;> push_cast [h1le] <;> exact by simp only [q]; ring
  rw [Finset.sum_congr rfl hsplit', Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp only [Finset.mem_range, lt_add_one, ↓reduceIte]
  congr 1
  have hcomm :
      ∑ k ∈ Finset.range (Fintype.card F + 1),
          (q - 1) * (∑ e ∈ Finset.range (d + 1), (monicRootCount F e k : ℝ)) /
            q ^ (d + 1) * t ^ k =
        (q - 1) / q ^ (d + 1) * ∑ e ∈ Finset.range (d + 1), q ^ e *
          ∑ k ∈ Finset.range (Fintype.card F + 1),
            (monicRootCount F e k : ℝ) / q ^ e * t ^ k := by
    simp_rw [Finset.mul_sum, Finset.sum_div, Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun e _ ↦ ?_
    field_simp [pow_ne_zero e hq]
  rw [hcomm]
  simp_rw [show ∀ e : ℕ, ∑ k ∈ Finset.range (Fintype.card F + 1),
      (monicRootCount F e k : ℝ) / q ^ e * t ^ k =
      ∑ i ∈ Finset.range (e + 1), ((Fintype.card F).choose i : ℝ) / q ^ i * (t - 1) ^ i from
    fun e ↦ sum_monicRootCount_range_card_div_pow F e t]
  have h1 : ∑ e ∈ Finset.range (d + 1), q ^ e *
        ∑ i ∈ Finset.range (e + 1), ((Fintype.card F).choose i : ℝ) / q ^ i * (t - 1) ^ i =
      ∑ e ∈ Finset.range (d + 1), ∑ i ∈ Finset.range (d + 1), q ^ e *
        (if i ≤ e then ((Fintype.card F).choose i : ℝ) / q ^ i * (t - 1) ^ i else 0) := by
    refine Finset.sum_congr rfl fun e he ↦ ?_
    rw [← Finset.mul_sum]; congr 1; rw [← Finset.sum_filter]
    refine Finset.sum_congr (by
      ext i; simp only [Finset.mem_range, Finset.mem_filter]
      have hed : e ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp he); omega) fun _ _ ↦ rfl
  rw [h1, Finset.sum_comm]
  have hcut_eq : ∑ i ∈ Finset.range (d + 1), ∑ e ∈ Finset.range (d + 1), q ^ e *
        (if i ≤ e then ((Fintype.card F).choose i : ℝ) / q ^ i * (t - 1) ^ i else 0) =
      ∑ i ∈ Finset.range (d + 1), ((Fintype.card F).choose i : ℝ) / q ^ i * (t - 1) ^ i *
        ∑ e ∈ Finset.range (d + 1), (if i ≤ e then q ^ e else 0) :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> ring
  rw [hcut_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hshift : ∑ e ∈ Finset.range (d + 1), (if i ≤ e then q ^ e else 0) =
      q ^ i * ∑ j ∈ Finset.range (d + 1 - i), q ^ j := by
    rw [← Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_bij (fun e _ ↦ e - i)
      (fun _ he ↦ by simp only [Finset.mem_filter, Finset.mem_range] at he ⊢; omega)
      (fun _ h₁ _ h₂ _ ↦ by simp only [Finset.mem_filter, Finset.mem_range] at h₁ h₂; omega)
      (fun j hj ↦ ⟨j + i, by simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢; omega,
        by omega⟩)
      (fun e he ↦ by
        simp only [Finset.mem_filter, Finset.mem_range] at he
        rw [← pow_add, Nat.add_sub_cancel' he.2])
  have hgeom : (q - 1) * (∑ e ∈ Finset.range (d + 1), (if i ≤ e then q ^ e else 0)) =
      q ^ i * (q ^ (d + 1 - i) - 1) := by
    rw [hshift, mul_left_comm, mul_comm (q - 1), geom_sum_mul q (d + 1 - i)]
  rw [show (q - 1) / q ^ (d + 1) * (((Fintype.card F).choose i : ℝ) / q ^ i * (t - 1) ^ i *
      ∑ e ∈ Finset.range (d + 1), (if i ≤ e then q ^ e else 0)) =
      (q - 1) * (∑ e ∈ Finset.range (d + 1), (if i ≤ e then q ^ e else 0)) *
        (((Fintype.card F).choose i : ℝ) / q ^ i * (t - 1) ^ i) / q ^ (d + 1) by ring, hgeom]
  dsimp only [q]; field_simp [pow_ne_zero i hq]

/-- Exact probability-generating function of `evalZeroCount` on
`MvPolynomial.restrictDegree (Fin 1) F d` for every finite field `F`, degree bound `d : ℕ`, and
`t : ℝ`. -/
theorem pgf_evalZeroCount_restrictDegree_fin_one (F : Type*) [Field F] [Fintype F] (d : ℕ)
    (t : ℝ) :
    TauCeti.Probability.pgf
        (fun f : MvPolynomial.restrictDegree (Fin 1) F d ↦ evalZeroCount f.1)
        (uniformOn Set.univ) t =
      ∑ i ∈ Finset.range (d + 1),
        (((Fintype.card F : ℝ) ^ (d + 1 - i) - 1) * ((Fintype.card F).choose i : ℝ)) /
          (Fintype.card F : ℝ) ^ (d + 1) * (t - 1) ^ i +
        t ^ Fintype.card F / (Fintype.card F : ℝ) ^ (d + 1) := by
  rw [pgf_evalZeroCount_eq_pgf_rootCount, pgf_rootCount_degreeLE]

/-! ### 2. Mean and variance and `d = 0` variance disproof -/

private lemma deriv_pgf_rootCount_degreeLE (F : Type*) [Field F] [Fintype F] (d : ℕ) :
    deriv (TauCeti.Probability.pgf
        (fun f : Polynomial.degreeLE F d ↦ rootCount f.1) (uniformOn Set.univ)) =
      fun t ↦
        (∑ i ∈ Finset.range (d + 1),
          (((Fintype.card F : ℝ) ^ (d + 1 - i) - 1) * ((Fintype.card F).choose i : ℝ)) /
            (Fintype.card F : ℝ) ^ (d + 1) * ((i : ℝ) * (t - 1) ^ (i - 1))) +
          ((Fintype.card F : ℝ) * t ^ (Fintype.card F - 1)) /
            (Fintype.card F : ℝ) ^ (d + 1) := by
  let q : ℝ := Fintype.card F
  rw [show TauCeti.Probability.pgf
        (fun f : Polynomial.degreeLE F d ↦ rootCount f.1) (uniformOn Set.univ) =
      fun t ↦ ∑ i ∈ Finset.range (d + 1),
          ((q ^ (d + 1 - i) - 1) * ((Fintype.card F).choose i : ℝ)) / q ^ (d + 1) *
            (t - 1) ^ i + t ^ Fintype.card F / q ^ (d + 1) from
    funext (pgf_rootCount_degreeLE F d)]
  funext t
  have hsum : HasDerivAt
      (fun s ↦ ∑ i ∈ Finset.range (d + 1),
        ((q ^ (d + 1 - i) - 1) * ((Fintype.card F).choose i : ℝ)) / q ^ (d + 1) * (s - 1) ^ i)
      (∑ i ∈ Finset.range (d + 1),
        ((q ^ (d + 1 - i) - 1) * ((Fintype.card F).choose i : ℝ)) / q ^ (d + 1) *
          ((i : ℝ) * (t - 1) ^ (i - 1))) t :=
    HasDerivAt.fun_sum fun i _ ↦ by
      simpa only [Pi.pow_apply, id_eq, mul_one] using
        (((hasDerivAt_id t).sub_const 1).pow i).const_mul
          (((q ^ (d + 1 - i) - 1) * ((Fintype.card F).choose i : ℝ)) / q ^ (d + 1))
  exact (hsum.fun_add ((hasDerivAt_pow (Fintype.card F) t).div_const _)).deriv

private lemma deriv_pgf_rootCount_degreeLE_one (F : Type*) [Field F] [Finite F] (d : ℕ) :
    deriv (TauCeti.Probability.pgf
        (fun f : Polynomial.degreeLE F d ↦ rootCount f.1) (uniformOn Set.univ)) 1 = 1 := by
  cases nonempty_fintype F
  rw [deriv_pgf_rootCount_degreeLE]
  let q : ℝ := Fintype.card F
  have hq : q ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [sub_self, one_pow]
  rcases d with _ | d
  · simp [q, hq]
  · have hsum : ∑ i ∈ Finset.range (d + 2),
          ((q ^ (d + 2 - i) - 1) * ((Fintype.card F).choose i : ℝ)) / q ^ (d + 2) *
            ((i : ℝ) * (0 : ℝ) ^ (i - 1)) = (q ^ (d + 1) - 1) / q ^ (d + 1) := by
      rw [Finset.sum_eq_single_of_mem 1 (Finset.mem_range.mpr (by omega))]
      · simp only [Nat.choose_one_right, Nat.cast_one, Nat.sub_self, pow_zero, mul_one]
        rw [show d + 2 - 1 = d + 1 by omega, show d + 2 = (d + 1) + 1 by omega, pow_succ q (d + 1)]
        dsimp only [q] at *; field_simp [hq, pow_ne_zero (d + 1) hq]
      · intro i _ hi; rcases i with _ | _ | i <;> simp_all
    rw [hsum, show d + 1 + 1 = (d + 1) + 1 by rfl, pow_succ q (d + 1)]
    dsimp only [q] at *; field_simp [hq, pow_ne_zero (d + 1) hq]; ring

private lemma deriv_deriv_pgf_rootCount_degreeLE_one (F : Type*) [Field F] [Fintype F] (d : ℕ) :
    deriv (deriv (TauCeti.Probability.pgf
        (fun f : Polynomial.degreeLE F d ↦ rootCount f.1) (uniformOn Set.univ))) 1 =
      if 1 ≤ d then 1 - 1 / (Fintype.card F : ℝ) else (Fintype.card F : ℝ) - 1 := by
  rw [deriv_pgf_rootCount_degreeLE]
  let q : ℝ := Fintype.card F
  have hq : q ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hq1 : 1 ≤ Fintype.card F := Fintype.card_pos
  have hsum : HasDerivAt
      (fun t ↦ ∑ i ∈ Finset.range (d + 1),
        ((q ^ (d + 1 - i) - 1) * ((Fintype.card F).choose i : ℝ)) / q ^ (d + 1) *
          ((i : ℝ) * (t - 1) ^ (i - 1)))
      (∑ i ∈ Finset.range (d + 1),
        ((q ^ (d + 1 - i) - 1) * ((Fintype.card F).choose i : ℝ)) / q ^ (d + 1) *
          ((i : ℝ) * (((i - 1 : ℕ) : ℝ) * ((1 : ℝ) - 1) ^ (i - 1 - 1)))) 1 :=
    HasDerivAt.fun_sum fun i _ ↦ by
      simpa only [Pi.pow_apply, id_eq, mul_one, ← mul_assoc] using
        ((((hasDerivAt_id (1 : ℝ)).sub_const 1).pow (i - 1)).const_mul (i : ℝ)).const_mul
          (((q ^ (d + 1 - i) - 1) * ((Fintype.card F).choose i : ℝ)) / q ^ (d + 1))
  have htail : HasDerivAt (fun t : ℝ ↦ q * t ^ (Fintype.card F - 1) / q ^ (d + 1))
      (q * (((Fintype.card F - 1 : ℕ) : ℝ) * (1 : ℝ) ^ (Fintype.card F - 1 - 1)) / q ^ (d + 1))
      1 := ((hasDerivAt_pow (Fintype.card F - 1) 1).const_mul q).div_const _
  rw [(hsum.fun_add htail).deriv]
  simp only [sub_self, one_pow, mul_one]
  rcases d with _ | _ | d
  · simp [q, hq, hq1]
  · have hsum0 : ∑ i ∈ Finset.range 2, ((q ^ (2 - i) - 1) * ((Fintype.card F).choose i : ℝ)) /
        q ^ 2 * ((i : ℝ) * (((i - 1 : ℕ) : ℝ) * (0 : ℝ) ^ (i - 1 - 1))) = 0 := by
      simp [Finset.sum_range_succ]
    simp only [Nat.reduceAdd, Nat.cast_sub hq1, Nat.cast_one]
    rw [hsum0, zero_add]; have h1 : (1 : ℕ) ≤ 1 := le_rfl; simp only [h1, ↓reduceIte]
    change q * (q - 1) / q ^ 2 = 1 - 1 / q; rw [pow_two]; field_simp [hq]
  · have hsum2 : ∑ i ∈ Finset.range (d + 3),
          ((q ^ (d + 3 - i) - 1) * ((Fintype.card F).choose i : ℝ)) / q ^ (d + 3) *
            ((i : ℝ) * (((i - 1 : ℕ) : ℝ) * (0 : ℝ) ^ (i - 1 - 1))) =
          (q ^ (d + 1) - 1) * (q - 1) / q ^ (d + 2) := by
      rw [Finset.sum_eq_single_of_mem 2 (Finset.mem_range.mpr (by omega))]
      · simp only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_one, pow_zero, mul_one,
          Nat.choose_two_right]
        have hchoose : ((Fintype.card F * (Fintype.card F - 1) / 2 : ℕ) : ℝ) =
            q * (q - 1) / 2 := by
          rw [Nat.cast_div (Nat.even_mul_pred_self _).two_dvd (by norm_num), Nat.cast_mul,
            Nat.cast_sub hq1, Nat.cast_one, Nat.cast_ofNat]
        rw [hchoose, show d + 3 - 2 = d + 1 by omega, show d + 3 = (d + 2) + 1 by omega,
          pow_succ q (d + 2)]
        field_simp [hq, pow_ne_zero (d + 2) hq]
      · intro i _ hi; rcases i with _ | _ | _ | i <;> simp_all
    simp only [Nat.le_add_left, ↓reduceIte, Nat.cast_sub hq1, Nat.cast_one]
    rw [show d + 1 + 1 + 1 = d + 3 by omega, hsum2, show d + 3 = (d + 1) + 2 by omega,
      show d + 2 = (d + 1) + 1 by omega, pow_add q (d + 1) 2, pow_succ q (d + 1), pow_two]
    field_simp [hq, pow_ne_zero (d + 1) hq]; ring

/-- Expected number of distinct roots in `F` of a uniform random polynomial in
`Polynomial.degreeLE F d` is `1` for every finite field `F` and every `d : ℕ`. -/
theorem expectation_rootCount_degreeLE (F : Type*) [Field F] [Finite F] (d : ℕ) :
    (uniformOn (Set.univ : Set (Polynomial.degreeLE F d)))[fun f ↦
        (rootCount f.1 : ℝ)] = (1 : ℝ) := by
  let _ := instIsProbabilityMeasure_uniformOn_univ (Ω := Polynomial.degreeLE F d)
  rw [expectation_natCast_eq_deriv_pgf_one_of_finite
    (measurable_of_finite _).aemeasurable, deriv_pgf_rootCount_degreeLE_one]

/-- Univariate finite-field specialization derived from the PGF: the expected number of zeros of a
uniform random polynomial in `MvPolynomial.restrictDegree (Fin 1) F d` is `1` for every `d : ℕ`. -/
theorem expectation_evalZeroCount_restrictDegree_field_fin_one (F : Type*) [Field F] [Finite F]
    (d : ℕ) :
    (uniformOn (Set.univ : Set (MvPolynomial.restrictDegree (Fin 1) F d)))[fun f ↦
        (evalZeroCount f.1 : ℝ)] = (1 : ℝ) := by
  simpa only [Function.comp_def] using
    ((identDistrib_evalZeroCount_rootCount F d).comp
      (by fun_prop : Measurable (Nat.cast : ℕ → ℝ))).integral_eq.trans
      (expectation_rootCount_degreeLE F d)

/-- At `d = 0`, the variance of `rootCount` on `Polynomial.degreeLE F 0` equals
`(Fintype.card F : ℝ) - 1`. -/
theorem variance_rootCount_degreeLE_zero (F : Type*) [Field F] [Fintype F] :
    Var[fun f : Polynomial.degreeLE F (0 : ℕ) ↦ (rootCount f.1 : ℝ);
        uniformOn Set.univ] = (Fintype.card F : ℝ) - 1 := by
  let _ := instIsProbabilityMeasure_uniformOn_univ (Ω := Polynomial.degreeLE F (0 : ℕ))
  rw [variance_natCast_eq_deriv_pgf_of_finite (measurable_of_finite _).aemeasurable,
    deriv_deriv_pgf_rootCount_degreeLE_one, deriv_pgf_rootCount_degreeLE_one]; simp

/-- Compiling universal disproof of the `d = 0` variance formula: for every finite field `F`, the
variance of `rootCount` on `Polynomial.degreeLE F 0` differs from `1 - 1 / Fintype.card F`. -/
theorem variance_rootCount_degreeLE_zero_ne (F : Type*) [Field F] [Fintype F] :
    Var[fun f : Polynomial.degreeLE F (0 : ℕ) ↦ (rootCount f.1 : ℝ);
        uniformOn Set.univ] ≠ 1 - 1 / (Fintype.card F : ℝ) := by
  rw [variance_rootCount_degreeLE_zero]
  have h1lt : (1 : ℝ) < (Fintype.card F : ℝ) := Nat.one_lt_cast.mpr Fintype.one_lt_card
  have hq : (Fintype.card F : ℝ) ≠ 0 := by positivity
  intro heq
  have hsq : ((Fintype.card F : ℝ) - 1) ^ 2 = 0 := by field_simp [hq] at heq; linarith
  exact absurd (sq_eq_zero_iff.mp hsq) (sub_ne_zero.mpr h1lt.ne')

/-- Concrete `ZMod 2` witness at `d = 0` showing the variance is `1` rather than `1 / 2`. -/
theorem variance_rootCount_degreeLE_zero_zmod_two :
    Var[fun f : Polynomial.degreeLE (ZMod 2) (0 : ℕ) ↦ (rootCount f.1 : ℝ);
        uniformOn Set.univ] = 1 ∧
      Var[fun f : Polynomial.degreeLE (ZMod 2) (0 : ℕ) ↦ (rootCount f.1 : ℝ);
        uniformOn Set.univ] ≠ 1 - 1 / (Fintype.card (ZMod 2) : ℝ) :=
  ⟨by rw [variance_rootCount_degreeLE_zero, ZMod.card]; norm_num,
    variance_rootCount_degreeLE_zero_ne (ZMod 2)⟩

/-- Repaired sharp variance formula: for every finite field `F` and every `d ≥ 1`, the variance of
`rootCount` on `Polynomial.degreeLE F d` equals `1 - 1 / Fintype.card F`. -/
theorem variance_rootCount_degreeLE (F : Type*) [Field F] [Fintype F] {d : ℕ} (hd : 1 ≤ d) :
    Var[fun f : Polynomial.degreeLE F d ↦ (rootCount f.1 : ℝ); uniformOn Set.univ] =
      1 - 1 / (Fintype.card F : ℝ) := by
  let _ := instIsProbabilityMeasure_uniformOn_univ (Ω := Polynomial.degreeLE F d)
  rw [variance_natCast_eq_deriv_pgf_of_finite (measurable_of_finite _).aemeasurable,
    deriv_deriv_pgf_rootCount_degreeLE_one, deriv_pgf_rootCount_degreeLE_one]; simp [hd]

/-- Repaired sharp variance formula for `evalZeroCount` on
`MvPolynomial.restrictDegree (Fin 1) F d`: for every finite field `F` and `d ≥ 1`, the variance
equals `1 - 1 / Fintype.card F`. -/
theorem variance_evalZeroCount_restrictDegree_fin_one (F : Type*) [Field F] [Fintype F]
    {d : ℕ} (hd : 1 ≤ d) :
    Var[fun f : MvPolynomial.restrictDegree (Fin 1) F d ↦
        (evalZeroCount f.1 : ℝ); uniformOn Set.univ] =
      1 - 1 / (Fintype.card F : ℝ) := by
  simpa only [Function.comp_def] using
    ((identDistrib_evalZeroCount_rootCount F d).comp
      (by fun_prop : Measurable (Nat.cast : ℕ → ℝ))).variance_eq.trans
      (variance_rootCount_degreeLE F hd)

/-! ### 3. Stabilized binomial PGF for `q - 1 ≤ d` -/

/-- When `Fintype.card F - 1 ≤ d`, the PGF of `rootCount` on `Polynomial.degreeLE F d`
stabilizes to `(1 + (t - 1) / Fintype.card F) ^ Fintype.card F`. -/
theorem pgf_rootCount_degreeLE_of_le (F : Type*) [Field F] [Fintype F] {d : ℕ}
    (hd : Fintype.card F - 1 ≤ d) (t : ℝ) :
    TauCeti.Probability.pgf (fun f : Polynomial.degreeLE F d ↦ rootCount f.1)
        (uniformOn Set.univ) t =
      (1 + (t - 1) / (Fintype.card F : ℝ)) ^ Fintype.card F := by
  rw [pgf_rootCount_degreeLE]
  let q : ℝ := Fintype.card F
  have hq : q ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hterm (i : ℕ) (hi : i ≤ Fintype.card F) :
      ((q ^ (d + 1 - i) - 1) * ((Fintype.card F).choose i : ℝ)) / q ^ (d + 1) * (t - 1) ^ i =
        ((Fintype.card F).choose i : ℝ) * ((t - 1) / q) ^ i -
          ((Fintype.card F).choose i : ℝ) * (t - 1) ^ i / q ^ (d + 1) := by
    have hpow : q ^ (d + 1) = q ^ (d + 1 - i) * q ^ i := by
      rw [← pow_add, Nat.sub_add_cancel (hi.trans (by omega))]
    rw [div_pow, hpow]; field_simp [pow_ne_zero (d + 1 - i) hq, pow_ne_zero i hq]
  have hsum_eq :
      ∑ i ∈ Finset.range (d + 1),
          ((q ^ (d + 1 - i) - 1) * ((Fintype.card F).choose i : ℝ)) / q ^ (d + 1) * (t - 1) ^ i =
        ∑ i ∈ Finset.range (Fintype.card F + 1),
          (((Fintype.card F).choose i : ℝ) * ((t - 1) / q) ^ i -
            ((Fintype.card F).choose i : ℝ) * (t - 1) ^ i / q ^ (d + 1)) := by
    rw [← Finset.sum_congr rfl fun i hi ↦ hterm i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
    rcases eq_or_lt_of_le hd with hEq | hLt
    · have hd1 : d + 1 = Fintype.card F := by have := Fintype.card_pos (α := F); omega
      rw [hd1, Finset.sum_range_succ]; simp
    · refine (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (by omega))) ?_).symm
      intro i _ hni
      rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.not.mp hni |> Nat.le_of_not_lt)]; simp
  rw [hsum_eq, Finset.sum_sub_distrib, ← Finset.sum_div, show
      ∑ i ∈ Finset.range (Fintype.card F + 1), ((Fintype.card F).choose i : ℝ) *
        ((t - 1) / q) ^ i = (1 + (t - 1) / q) ^ Fintype.card F from by
      rw [add_comm 1, add_pow]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm],
    show ∑ i ∈ Finset.range (Fintype.card F + 1), ((Fintype.card F).choose i : ℝ) *
        (t - 1) ^ i = t ^ Fintype.card F from by
      have hadd := add_pow (t - 1) 1 (Fintype.card F)
      rw [show t - 1 + 1 = t by ring] at hadd; rw [hadd]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm], sub_add_cancel]

/-- When `Fintype.card F - 1 ≤ d`, the PGF of `evalZeroCount` on
`MvPolynomial.restrictDegree (Fin 1) F d` stabilizes to
`(1 + (t - 1) / Fintype.card F) ^ Fintype.card F`. -/
theorem pgf_evalZeroCount_restrictDegree_fin_one_of_le (F : Type*) [Field F] [Fintype F]
    {d : ℕ} (hd : Fintype.card F - 1 ≤ d) (t : ℝ) :
    TauCeti.Probability.pgf
        (fun f : MvPolynomial.restrictDegree (Fin 1) F d ↦ evalZeroCount f.1)
        (uniformOn Set.univ) t =
      (1 + (t - 1) / (Fintype.card F : ℝ)) ^ Fintype.card F := by
  rw [pgf_evalZeroCount_eq_pgf_rootCount, pgf_rootCount_degreeLE_of_le F hd t]

/-! ### 4. Univariate Poisson limit (`\label{cor:poisson}` and `\label{cor:Possion}`) -/

section PoissonLimit

variable {ι : Type*} {l : Filter ι} {F : ι → Type*} [∀ i, Field (F i)] [∀ i, Fintype (F i)]
  {d : ι → ℕ}

private lemma isProb_degreeLE {ι : Type*} (F : ι → Type*) [∀ i, Field (F i)] [∀ i, Finite (F i)]
    (d : ι → ℕ) (i : ι) :
    IsProbabilityMeasure (uniformOn (Set.univ : Set (Polynomial.degreeLE (F i) (d i)))) :=
  instIsProbabilityMeasure_uniformOn_univ

private lemma isProb_restrictDegreeFinOne {ι : Type*} (F : ι → Type*) [∀ i, Field (F i)]
    [∀ i, Finite (F i)] (d : ι → ℕ) (i : ι) :
    IsProbabilityMeasure
      (uniformOn (Set.univ : Set (MvPolynomial.restrictDegree (Fin 1) (F i) (d i)))) :=
  instIsProbabilityMeasure_uniformOn_univ

private lemma map_evalZeroCount_eq_map_rootCount (F : Type*) [Field F] (d : ℕ) :
    (uniformOn (Set.univ : Set (MvPolynomial.restrictDegree (Fin 1) F d))).map
        (fun f : MvPolynomial.restrictDegree (Fin 1) F d ↦ evalZeroCount f.1) =
      (uniformOn (Set.univ : Set (Polynomial.degreeLE F d))).map
        (fun f : Polynomial.degreeLE F d ↦ rootCount f.1) :=
  (identDistrib_evalZeroCount_rootCount F d).map_eq

/-- Pointwise convergence of the PGF of `rootCount` on `Polynomial.degreeLE (F i) (d i)`
to `Real.exp (t - 1)` whenever `Fintype.card (F i) → ∞` and eventually
`Fintype.card (F i) - 1 ≤ d i`. -/
theorem tendsto_pgf_rootCount_degreeLE
    (hq : Tendsto (fun i ↦ Fintype.card (F i)) l atTop)
    (hd : ∀ᶠ i in l, Fintype.card (F i) - 1 ≤ d i) (t : ℝ) :
    Tendsto (fun i ↦ TauCeti.Probability.pgf
        (fun f : Polynomial.degreeLE (F i) (d i) ↦ rootCount f.1)
        (uniformOn Set.univ) t) l (𝓝 (Real.exp (t - 1))) :=
  ((Real.tendsto_one_add_div_pow_exp (t - 1)).comp hq).congr'
    (hd.mono fun i hi ↦ (pgf_rootCount_degreeLE_of_le (F i) hi t).symm)

/-- Convergence in distribution (`MeasureTheory.TendstoInDistribution`) of `rootCount`
on `Polynomial.degreeLE (F i) (d i)` to `poissonMeasure 1`. -/
theorem tendstoInDistribution_rootCount_degreeLE_poissonMeasure
    (hq : Tendsto (fun i ↦ Fintype.card (F i)) l atTop)
    (hd : ∀ᶠ i in l, Fintype.card (F i) - 1 ≤ d i) :
    TendstoInDistribution
      (fun i (f : Polynomial.degreeLE (F i) (d i)) ↦ rootCount f.1)
      l id (fun i ↦ uniformOn (Set.univ : Set (Polynomial.degreeLE (F i) (d i))))
      (poissonMeasure 1) := by
  let _ := isProb_degreeLE F d
  refine tendstoInDistribution_nat_of_tendsto_pgf_Ioo
    (fun _ ↦ (measurable_of_finite _).aemeasurable) aemeasurable_id
    ⟨1, zero_lt_one, fun t _ ↦ ?_⟩
  simpa only [TauCeti.Probability.pgf_poissonMeasure, NNReal.coe_one, one_mul] using
    tendsto_pgf_rootCount_degreeLE hq hd t

/-- Weak convergence in `ProbabilityMeasure ℕ` of the law of `rootCount` on
`Polynomial.degreeLE (F i) (d i)` to `(poissonMeasure 1).toProbabilityMeasure`. -/
theorem tendsto_probabilityMeasure_rootCount_degreeLE_poissonMeasure
    (hq : Tendsto (fun i ↦ Fintype.card (F i)) l atTop)
    (hd : ∀ᶠ i in l, Fintype.card (F i) - 1 ≤ d i) :
    Tendsto (fun i ↦ ((uniformOn (Set.univ : Set (Polynomial.degreeLE (F i) (d i)))).map
        (fun f : Polynomial.degreeLE (F i) (d i) ↦
          rootCount f.1)).toProbabilityMeasure)
      l (𝓝 (poissonMeasure 1).toProbabilityMeasure) := by
  have hlim := (tendstoInDistribution_rootCount_degreeLE_poissonMeasure hq hd).tendsto
  rwa [show (⟨(poissonMeasure 1).map id, _⟩ : ProbabilityMeasure ℕ) =
      (poissonMeasure 1).toProbabilityMeasure from Subtype.ext Measure.map_id] at hlim

/-- Total-variation convergence of the law of `rootCount` on
`Polynomial.degreeLE (F i) (d i)` to `poissonMeasure 1`. -/
theorem tendsto_tvDist_rootCount_degreeLE_poissonMeasure
    (hq : Tendsto (fun i ↦ Fintype.card (F i)) l atTop)
    (hd : ∀ᶠ i in l, Fintype.card (F i) - 1 ≤ d i) :
    Tendsto (fun i ↦
        tvDist ((uniformOn (Set.univ : Set (Polynomial.degreeLE (F i) (d i)))).map
          (fun f : Polynomial.degreeLE (F i) (d i) ↦ rootCount f.1))
          (poissonMeasure 1)) l (𝓝 0) := by
  let _ := isProb_degreeLE F d
  exact ((tfae_tendsto_probabilityMeasure_nat
    (fun i ↦ ((uniformOn (Set.univ : Set (Polynomial.degreeLE (F i) (d i)))).map
      (fun f : Polynomial.degreeLE (F i) (d i) ↦
        rootCount f.1)).toProbabilityMeasure)
    (poissonMeasure 1).toProbabilityMeasure l).out 1 2).mp
      (tendsto_probabilityMeasure_rootCount_degreeLE_poissonMeasure hq hd)

/-- Pointwise singleton probability convergence `P(rootCount f = k) → exp (-1) / k!` on
`Polynomial.degreeLE (F i) (d i)`. -/
theorem tendsto_probReal_rootCount_degreeLE_eq
    (hq : Tendsto (fun i ↦ Fintype.card (F i)) l atTop)
    (hd : ∀ᶠ i in l, Fintype.card (F i) - 1 ≤ d i) (k : ℕ) :
    Tendsto (fun i ↦ (uniformOn (Set.univ : Set (Polynomial.degreeLE (F i) (d i)))).real
        {f | rootCount f.1 = k}) l (𝓝 (Real.exp (-1) / (k ! : ℝ))) := by
  let _ := isProb_degreeLE F d
  have hsing := ((tendstoInDistribution_nat_iff_forall_tendsto_probReal_singleton
    (fun i ↦ (measurable_of_finite _).aemeasurable) aemeasurable_id).mp
      (tendstoInDistribution_rootCount_degreeLE_poissonMeasure hq hd)) k
  have hpre (i : ι) : {f : Polynomial.degreeLE (F i) (d i) | rootCount f.1 = k} =
      (fun f : Polynomial.degreeLE (F i) (d i) ↦ rootCount f.1) ⁻¹' {k} := rfl
  have hlim : (poissonMeasure 1).real (id ⁻¹' {k}) = Real.exp (-1) / (k ! : ℝ) := by
    simp [poissonMeasure_real_singleton]
  simpa only [hpre, hlim] using hsing

/-- Pointwise convergence of the PGF of `evalZeroCount` on
`MvPolynomial.restrictDegree (Fin 1) (F i) (d i)` to `Real.exp (t - 1)` whenever
`Fintype.card (F i) → ∞` and eventually `Fintype.card (F i) - 1 ≤ d i`. -/
theorem tendsto_pgf_evalZeroCount_fin_one
    (hq : Tendsto (fun i ↦ Fintype.card (F i)) l atTop)
    (hd : ∀ᶠ i in l, Fintype.card (F i) - 1 ≤ d i) (t : ℝ) :
    Tendsto (fun i ↦ TauCeti.Probability.pgf
        (fun f : MvPolynomial.restrictDegree (Fin 1) (F i) (d i) ↦ evalZeroCount f.1)
        (uniformOn Set.univ) t) l (𝓝 (Real.exp (t - 1))) := by
  simp_rw [pgf_evalZeroCount_eq_pgf_rootCount]
  exact tendsto_pgf_rootCount_degreeLE hq hd t

/-- Convergence in distribution (`MeasureTheory.TendstoInDistribution`) of `evalZeroCount` on
`MvPolynomial.restrictDegree (Fin 1) (F i) (d i)` to `poissonMeasure 1`. -/
theorem tendstoInDistribution_evalZeroCount_fin_one_poisson
    (hq : Tendsto (fun i ↦ Fintype.card (F i)) l atTop)
    (hd : ∀ᶠ i in l, Fintype.card (F i) - 1 ≤ d i) :
    TendstoInDistribution
      (fun i (f : MvPolynomial.restrictDegree (Fin 1) (F i) (d i)) ↦
        evalZeroCount f.1)
      l id (fun i ↦ uniformOn (Set.univ : Set (MvPolynomial.restrictDegree (Fin 1) (F i) (d i))))
      (poissonMeasure 1) := by
  let _ := isProb_restrictDegreeFinOne F d
  refine tendstoInDistribution_nat_of_tendsto_pgf_Ioo
    (fun _ ↦ (measurable_of_finite _).aemeasurable) aemeasurable_id
    ⟨1, zero_lt_one, fun t _ ↦ ?_⟩
  simpa only [TauCeti.Probability.pgf_poissonMeasure, NNReal.coe_one, one_mul] using
    tendsto_pgf_evalZeroCount_fin_one hq hd t

/-- Weak convergence in `ProbabilityMeasure ℕ` of the law of `evalZeroCount` on
`MvPolynomial.restrictDegree (Fin 1) (F i) (d i)` to `(poissonMeasure 1).toProbabilityMeasure`. -/
theorem tendsto_probabilityMeasure_evalZeroCount_fin_one_poisson
    (hq : Tendsto (fun i ↦ Fintype.card (F i)) l atTop)
    (hd : ∀ᶠ i in l, Fintype.card (F i) - 1 ≤ d i) :
    Tendsto (fun i ↦
        ((uniformOn (Set.univ : Set (MvPolynomial.restrictDegree (Fin 1) (F i) (d i)))).map
          (fun f : MvPolynomial.restrictDegree (Fin 1) (F i) (d i) ↦
            evalZeroCount f.1)).toProbabilityMeasure)
      l (𝓝 (poissonMeasure 1).toProbabilityMeasure) := by
  simpa only [map_evalZeroCount_eq_map_rootCount] using
    tendsto_probabilityMeasure_rootCount_degreeLE_poissonMeasure hq hd

/-- Total-variation convergence of the law of `evalZeroCount` on
`MvPolynomial.restrictDegree (Fin 1) (F i) (d i)` to `poissonMeasure 1`. -/
theorem tendsto_tvDist_evalZeroCount_fin_one_poisson
    (hq : Tendsto (fun i ↦ Fintype.card (F i)) l atTop)
    (hd : ∀ᶠ i in l, Fintype.card (F i) - 1 ≤ d i) :
    Tendsto (fun i ↦
        tvDist ((uniformOn (Set.univ : Set (MvPolynomial.restrictDegree (Fin 1) (F i) (d i)))).map
          (fun f : MvPolynomial.restrictDegree (Fin 1) (F i) (d i) ↦
            evalZeroCount f.1)) (poissonMeasure 1)) l (𝓝 0) := by
  simpa only [map_evalZeroCount_eq_map_rootCount] using
    tendsto_tvDist_rootCount_degreeLE_poissonMeasure hq hd

/-- Pointwise singleton probability convergence `P(evalZeroCount f = k) → exp (-1) / k!` on
`MvPolynomial.restrictDegree (Fin 1) (F i) (d i)`. -/
theorem tendsto_probReal_evalZeroCount_fin_one_eq
    (hq : Tendsto (fun i ↦ Fintype.card (F i)) l atTop)
    (hd : ∀ᶠ i in l, Fintype.card (F i) - 1 ≤ d i) (k : ℕ) :
    Tendsto (fun i ↦
        (uniformOn (Set.univ : Set (MvPolynomial.restrictDegree (Fin 1) (F i) (d i)))).real
          {f | evalZeroCount f.1 = k}) l (𝓝 (Real.exp (-1) / (k ! : ℝ))) := by
  have hprob (i : ι) : (uniformOn (Set.univ :
      Set (MvPolynomial.restrictDegree (Fin 1) (F i) (d i)))).real
        {f | evalZeroCount f.1 = k} =
      (uniformOn (Set.univ : Set (Polynomial.degreeLE (F i) (d i)))).real
        {f | rootCount f.1 = k} :=
    congrArg ENNReal.toReal ((identDistrib_evalZeroCount_rootCount (F i) (d i)).measure_mem_eq
      (measurableSet_singleton k))
  simp_rw [hprob]; exact tendsto_probReal_rootCount_degreeLE_eq hq hd k

end PoissonLimit

/-! ### 5. Intended-domain non-vacuity witnesses -/

/-- Concrete prime-sequence non-vacuity witness for the Poisson(1) limit along
`p n = Nat.nth Nat.Prime n` and the sharp threshold `d n = p n - 1`. -/
theorem tendsto_rootCount_zmod_nth_prime_witness :
    TendstoInDistribution
        (fun n (f : Polynomial.degreeLE (ZMod (Nat.nth Nat.Prime n))
            (Nat.nth Nat.Prime n - 1 : ℕ)) ↦ rootCount f.1)
        atTop id
        (fun n ↦ uniformOn (Set.univ : Set (Polynomial.degreeLE (ZMod (Nat.nth Nat.Prime n))
          (Nat.nth Nat.Prime n - 1 : ℕ))))
        (poissonMeasure 1) ∧
      Tendsto (fun n ↦
        tvDist ((uniformOn (Set.univ :
            Set (MvPolynomial.restrictDegree (Fin 1) (ZMod (Nat.nth Nat.Prime n))
              (Nat.nth Nat.Prime n - 1)))).map
            (fun f : MvPolynomial.restrictDegree (Fin 1) (ZMod (Nat.nth Nat.Prime n))
                (Nat.nth Nat.Prime n - 1) ↦ evalZeroCount f.1))
          (poissonMeasure 1))
        atTop (𝓝 0) := by
  have hq : Tendsto (fun n ↦ Fintype.card (ZMod (Nat.nth Nat.Prime n))) atTop atTop := by
    simpa only [ZMod.card] using (Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop
  have hd : ∀ᶠ n in atTop,
      Fintype.card (ZMod (Nat.nth Nat.Prime n)) - 1 ≤ Nat.nth Nat.Prime n - 1 :=
    Eventually.of_forall fun n ↦ by rw [ZMod.card]
  exact ⟨tendstoInDistribution_rootCount_degreeLE_poissonMeasure hq hd,
    tendsto_tvDist_evalZeroCount_fin_one_poisson hq hd⟩

/-- Joint intended-domain non-vacuity witness over the non-prime finite field `GaloisField 2 2`
(order `4`) and the prime field `ZMod 3` (order `3`), verifying the stabilized PGF at the sharp
thresholds `d = 3` and `d = 2` (field cardinality minus `1`), the unit expectation, the sharp
variance at `d ≥ 1`, and the `d = 0` variance separation. -/
theorem singleVar_witness_galoisField (t : ℝ) :
    TauCeti.Probability.pgf
          (fun f : MvPolynomial.restrictDegree (Fin 1) (GaloisField 2 2) 3 ↦
            evalZeroCount f.1) (uniformOn Set.univ) t = (1 + (t - 1) / 4) ^ 4 ∧
      Var[fun f : MvPolynomial.restrictDegree (Fin 1) (GaloisField 2 2) 1 ↦
          (evalZeroCount f.1 : ℝ); uniformOn Set.univ] = (3 / 4 : ℝ) ∧
      Var[fun f : Polynomial.degreeLE (GaloisField 2 2) (0 : ℕ) ↦ (rootCount f.1 : ℝ);
          uniformOn Set.univ] = (3 : ℝ) ∧
      TauCeti.Probability.pgf
          (fun f : Polynomial.degreeLE (ZMod 3) (2 : ℕ) ↦ rootCount f.1)
          (uniformOn Set.univ) t = (1 + (t - 1) / 3) ^ 3 ∧
      (uniformOn (Set.univ : Set (Polynomial.degreeLE (ZMod 3) (2 : ℕ))))[fun f ↦
          (rootCount f.1 : ℝ)] = (1 : ℝ) ∧
      Var[fun f : Polynomial.degreeLE (ZMod 3) (2 : ℕ) ↦ (rootCount f.1 : ℝ);
          uniformOn Set.univ] = (2 / 3 : ℝ) := by
  let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite _
  have hGF : Fintype.card (GaloisField 2 2) = 4 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 2 (by decide)]; norm_num
  have hZ3 : Fintype.card (ZMod 3) = 3 := ZMod.card 3
  refine ⟨?_, ?_, ?_, ?_, expectation_rootCount_degreeLE (ZMod 3) 2, ?_⟩
  · simpa only [hGF, Nat.cast_ofNat] using
      pgf_evalZeroCount_restrictDegree_fin_one_of_le (GaloisField 2 2) (d := 3) (by omega) t
  · rw [variance_evalZeroCount_restrictDegree_fin_one (GaloisField 2 2) (d := 1) le_rfl, hGF]
    norm_num
  · rw [variance_rootCount_degreeLE_zero (GaloisField 2 2), hGF]; norm_num
  · simpa only [hZ3, Nat.cast_ofNat] using
      pgf_rootCount_degreeLE_of_le (ZMod 3) (d := 2) (by omega) t
  · rw [variance_rootCount_degreeLE (ZMod 3) (d := 2) (by decide), hZ3]; norm_num

end Papers.arxiv_2308_14580
