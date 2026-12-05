module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom Coates, Alexander M. Kasprzyk, Sara
   Veneziale, "Machine learning detects terminal singularities", arXiv:2310.20458 (v1),
   https://arxiv.org/abs/2310.20458. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2310_20458.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Quantum Period Growth Root, Coefficients, and Log-Sum Bound

This module establishes the existence and projective uniqueness of the strictly positive interior
root `[μ : ν] ∈ ℙ¹(ℝ)` governing the asymptotic growth of the regularized quantum period of a
Picard-rank-two toric Fano variety, defines the resulting probability distribution `p_i` and
growth coefficients `A` and `B`, proves the Shannon-entropy / log-sum upper bound `A ≤ log N`,
and formalizes the boundary-root counterexample showing that strict positivity `a_i μ + b_i ν > 0`
is required for uniqueness.

## Main declarations

- `IsInteriorWeightRoot`: the logarithmic saddle-point condition `a_i μ + b_i ν > 0` and
  `∑ i, (a_i b - b_i a) * log (a_i μ + b_i ν) = 0`.
- `isInteriorWeightRoot_iff_prod_sPos_eq_prod_sNeg`, `isInteriorWeightRoot_iff_prod_eq_of_nonneg`:
  equivalence of `IsInteriorWeightRoot` with the homogeneous polynomial equation.
- `existsUnique_normalized_interiorWeightRoot`, `isInteriorWeightRoot_projective_unique`:
  existence and uniqueness of the normalized root (`μ a + ν b = 1`) and projective uniqueness in
  `ℙ¹(ℝ)` for any admissible weight matrix.
- `erratum3Weight`, `erratum3Weight_isAdmissibleWeight`, `erratum3Weight_isInStandardForm`,
  `erratum3_spurious_boundary_root`: concrete `2 × 5` standard-form admissible weight matrix
  exhibiting a spurious boundary root `[2 : -1]` under the non-strict inequality
  `a_i μ + b_i ν ≥ 0`.
- `normalizedRoot`, `growthProb`, `growthCoeffA`, `growthCoeffB`: the canonical root, growth
  probabilities `p_i`, and asymptotic growth coefficients `A` and `B`.
- `neg_sum_mul_log_le_log_card`, `growthCoeffA_le_log`, `growthCoeffA_le_log_ten`: the log-sum
  upper bound `A ≤ log N` and its `N = 10` specialization.

## Source correspondence

Formalizes Section 6 of `main.tex`
(`arXiv:2310.20458v1`):
- Homogeneous root equation `\label{eq:probability_equation}` (lines 357–362).
- Growth coefficients `\label{eq:A_and_B}` and probabilities `p_i` (lines 367–373).
- Log-sum upper bound `A ≤ log N` and `N = 10` boundary (lines 414–418).

## Formalization Notes

In `arXiv:2310.20458v1` (Section 6, lines 357–362), uniqueness of the real projective root
`[μ : ν] ∈ ℙ¹(ℝ)` of `\label{eq:probability_equation}` is stated under the non-strict condition
`a_i μ + b_i ν ≥ 0`. On the well-formed standard-form weight matrix `erratum3Weight`, the boundary
point `[2 : -1]` also annihilates both products (since `a_5 μ + b_5 ν = 0` with positive exponents),
breaking uniqueness; requiring strict positivity `a_i μ + b_i ν > 0` restores uniqueness.
-/

public section

namespace Papers.arxiv_2310_20458

open Matrix

/-! ### 1. Interior weight root and equivalence with the polynomial equation -/

section InteriorWeightRoot

variable {N : ℕ}

/-- The strict interior saddle-point condition for a real pair `(μ, ν)` associated with a `2 × N`
weight matrix `W`: every linear form `a_i μ + b_i ν` is strictly positive and the signed
logarithmic sum `∑ i, (a_i b - b_i a) * log (a_i μ + b_i ν)` vanishes. -/
def IsInteriorWeightRoot (W : Matrix (Fin 2) (Fin N) ℤ) (μ ν : ℝ) : Prop :=
  (∀ i : Fin N, 0 < (W 0 i : ℝ) * μ + (W 1 i : ℝ) * ν) ∧
    (∑ i : Fin N, (detColSum W i : ℝ) * Real.log ((W 0 i : ℝ) * μ + (W 1 i : ℝ) * ν)) = 0

theorem isInteriorWeightRoot_iff (W : Matrix (Fin 2) (Fin N) ℤ) (μ ν : ℝ) :
    IsInteriorWeightRoot W μ ν ↔
      (∀ i : Fin N, 0 < (W 0 i : ℝ) * μ + (W 1 i : ℝ) * ν) ∧
        (∑ i : Fin N, (detColSum W i : ℝ) * Real.log ((W 0 i : ℝ) * μ + (W 1 i : ℝ) * ν)) = 0 :=
  Iff.rfl

/-- `IsInteriorWeightRoot` is invariant under positive real scaling `(μ, ν) ↦ (c * μ, c * ν)`. -/
theorem isInteriorWeightRoot_smul (W : Matrix (Fin 2) (Fin N) ℤ) {c : ℝ} (hc : 0 < c) (μ ν : ℝ) :
    IsInteriorWeightRoot W (c * μ) (c * ν) ↔ IsInteriorWeightRoot W μ ν := by
  have hlin : ∀ i : Fin N,
      (W 0 i : ℝ) * (c * μ) + (W 1 i : ℝ) * (c * ν) =
        c * ((W 0 i : ℝ) * μ + (W 1 i : ℝ) * ν) := fun i ↦ by ring
  have hdet0 : (∑ i : Fin N, (detColSum W i : ℝ)) = 0 := by
    exact_mod_cast sum_detColSum W
  have hpos_iff :
      (∀ i : Fin N, 0 < c * ((W 0 i : ℝ) * μ + (W 1 i : ℝ) * ν)) ↔
        (∀ i : Fin N, 0 < (W 0 i : ℝ) * μ + (W 1 i : ℝ) * ν) :=
    forall_congr' fun _ ↦
      ⟨fun h ↦ pos_of_mul_pos_right h hc.le, fun h ↦ mul_pos hc h⟩
  simp only [isInteriorWeightRoot_iff, hlin]
  refine ⟨fun ⟨hpos, hsum⟩ ↦ ?_, fun ⟨hpos, hsum⟩ ↦ ?_⟩
  · have hpos' := hpos_iff.mp hpos
    refine ⟨hpos', ?_⟩
    have hlog : ∀ i : Fin N,
        (detColSum W i : ℝ) * Real.log (c * ((W 0 i : ℝ) * μ + (W 1 i : ℝ) * ν)) =
          (detColSum W i : ℝ) * Real.log c +
            (detColSum W i : ℝ) * Real.log ((W 0 i : ℝ) * μ + (W 1 i : ℝ) * ν) := fun i ↦ by
      rw [Real.log_mul hc.ne' (hpos' i).ne', mul_add]
    simp only [hlog, Finset.sum_add_distrib, ← Finset.sum_mul, hdet0, zero_mul, zero_add] at hsum
    exact hsum
  · refine ⟨hpos_iff.mpr hpos, ?_⟩
    have hlog : ∀ i : Fin N,
        (detColSum W i : ℝ) * Real.log (c * ((W 0 i : ℝ) * μ + (W 1 i : ℝ) * ν)) =
          (detColSum W i : ℝ) * Real.log c +
            (detColSum W i : ℝ) * Real.log ((W 0 i : ℝ) * μ + (W 1 i : ℝ) * ν) := fun i ↦ by
      rw [Real.log_mul hc.ne' (hpos i).ne', mul_add]
    simp only [hlog, Finset.sum_add_distrib, ← Finset.sum_mul, hdet0, zero_mul, zero_add, hsum]

/-- General polynomial characterization of `IsInteriorWeightRoot` valid for arbitrary signed
integer weight matrices `W`, splitting exponents according to `s_+` and `s_-`. -/
theorem isInteriorWeightRoot_iff_prod_sPos_eq_prod_sNeg (W : Matrix (Fin 2) (Fin N) ℤ) (μ ν : ℝ) :
    IsInteriorWeightRoot W μ ν ↔
      (∀ i : Fin N, 0 < (W 0 i : ℝ) * μ + (W 1 i : ℝ) * ν) ∧
        (∏ i ∈ sPos W, ((W 0 i : ℝ) * μ + (W 1 i : ℝ) * ν) ^ (detColSum W i).toNat) =
          ∏ i ∈ sNeg W, ((W 0 i : ℝ) * μ + (W 1 i : ℝ) * ν) ^ (-detColSum W i).toNat := by
  rw [isInteriorWeightRoot_iff]
  refine and_congr_right fun hpos ↦ ?_
  let L : Fin N → ℝ := fun i ↦ (W 0 i : ℝ) * μ + (W 1 i : ℝ) * ν
  have hP1 : 0 < ∏ i ∈ sPos W, (L i) ^ (detColSum W i).toNat :=
    Finset.prod_pos fun i _ ↦ pow_pos (hpos i) _
  have hP2 : 0 < ∏ i ∈ sNeg W, (L i) ^ (-detColSum W i).toNat :=
    Finset.prod_pos fun i _ ↦ pow_pos (hpos i) _
  have hlog1 : Real.log (∏ i ∈ sPos W, (L i) ^ (detColSum W i).toNat) =
      ∑ i ∈ sPos W, (detColSum W i : ℝ) * Real.log (L i) := by
    rw [Real.log_prod fun i _ ↦ (pow_pos (hpos i) _).ne']
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Real.log_pow]
    have hgt : 0 < detColSum W i := (mem_sPos W i).mp hi
    have hcoe : ((detColSum W i).toNat : ℝ) = (detColSum W i : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hgt.le
    rw [hcoe]
  have hlog2 : Real.log (∏ i ∈ sNeg W, (L i) ^ (-detColSum W i).toNat) =
      -∑ i ∈ sNeg W, (detColSum W i : ℝ) * Real.log (L i) := by
    rw [Real.log_prod fun i _ ↦ (pow_pos (hpos i) _).ne', ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Real.log_pow]
    have hlt : detColSum W i < 0 := (mem_sNeg W i).mp hi
    have hcoe : ((-detColSum W i).toNat : ℝ) = -(detColSum W i : ℝ) := by
      have : ((-detColSum W i).toNat : ℤ) = -detColSum W i := Int.toNat_of_nonneg (by omega)
      exact_mod_cast this
    rw [hcoe, neg_mul]
  have hsplit : (∑ i : Fin N, (detColSum W i : ℝ) * Real.log (L i)) =
      (∑ i ∈ sPos W, (detColSum W i : ℝ) * Real.log (L i)) +
        ∑ i ∈ sNeg W, (detColSum W i : ℝ) * Real.log (L i) := by
    rw [← Finset.sum_union (disjoint_sPos_sNeg W)]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
    simp only [Finset.mem_union, mem_sPos, mem_sNeg, not_or, not_lt] at hi
    have hz : detColSum W i = 0 := le_antisymm hi.1 hi.2
    simp [hz]
  constructor
  · intro hsum
    have hlog_eq : Real.log (∏ i ∈ sPos W, (L i) ^ (detColSum W i).toNat) =
        Real.log (∏ i ∈ sNeg W, (L i) ^ (-detColSum W i).toNat) := by
      rw [hlog1, hlog2]
      linarith
    exact Real.log_injOn_pos (Set.mem_Ioi.mpr hP1) (Set.mem_Ioi.mpr hP2) hlog_eq
  · intro hprod
    have hlog_eq := congrArg Real.log hprod
    rw [hlog1, hlog2] at hlog_eq
    linarith

/-- For a weight matrix with non-negative entries (in particular any weight matrix in standard
form), `IsInteriorWeightRoot` is equivalent to strict positivity `a_i μ + b_i ν > 0` together with
the homogeneous polynomial identity
`∏ i, (a_i μ + b_i ν) ^ (a_i * b) = ∏ i, (a_i μ + b_i ν) ^ (b_i * a)`. -/
theorem isInteriorWeightRoot_iff_prod_eq_of_nonneg {W : Matrix (Fin 2) (Fin N) ℤ}
    (ha : ∀ i : Fin N, 0 ≤ W 0 i) (hb : ∀ i : Fin N, 0 ≤ W 1 i) (μ ν : ℝ) :
    IsInteriorWeightRoot W μ ν ↔
      (∀ i : Fin N, 0 < (W 0 i : ℝ) * μ + (W 1 i : ℝ) * ν) ∧
        (∏ i : Fin N, ((W 0 i : ℝ) * μ + (W 1 i : ℝ) * ν) ^ (W 0 i * sumB W).toNat) =
          ∏ i : Fin N, ((W 0 i : ℝ) * μ + (W 1 i : ℝ) * ν) ^ (W 1 i * sumA W).toNat := by
  rw [isInteriorWeightRoot_iff]
  refine and_congr_right fun hpos ↦ ?_
  let L : Fin N → ℝ := fun i ↦ (W 0 i : ℝ) * μ + (W 1 i : ℝ) * ν
  have hsumA_nn : 0 ≤ sumA W := by
    rw [sumA_def]; exact Finset.sum_nonneg fun i _ ↦ ha i
  have hsumB_nn : 0 ≤ sumB W := by
    rw [sumB_def]; exact Finset.sum_nonneg fun i _ ↦ hb i
  have hP1 : 0 < ∏ i : Fin N, (L i) ^ (W 0 i * sumB W).toNat :=
    Finset.prod_pos fun i _ ↦ pow_pos (hpos i) _
  have hP2 : 0 < ∏ i : Fin N, (L i) ^ (W 1 i * sumA W).toNat :=
    Finset.prod_pos fun i _ ↦ pow_pos (hpos i) _
  have hlog_sub :
      Real.log (∏ i : Fin N, (L i) ^ (W 0 i * sumB W).toNat) -
          Real.log (∏ i : Fin N, (L i) ^ (W 1 i * sumA W).toNat) =
        ∑ i : Fin N, (detColSum W i : ℝ) * Real.log (L i) := by
    rw [Real.log_prod fun i _ ↦ (pow_pos (hpos i) _).ne',
      Real.log_prod fun i _ ↦ (pow_pos (hpos i) _).ne', ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.log_pow, Real.log_pow]
    have hc1 : ((W 0 i * sumB W).toNat : ℝ) = (W 0 i : ℝ) * (sumB W : ℝ) := by
      have h1 : ((W 0 i * sumB W).toNat : ℤ) = W 0 i * sumB W :=
        Int.toNat_of_nonneg (mul_nonneg (ha i) hsumB_nn)
      exact_mod_cast h1
    have hc2 : ((W 1 i * sumA W).toNat : ℝ) = (W 1 i : ℝ) * (sumA W : ℝ) := by
      have h2 : ((W 1 i * sumA W).toNat : ℤ) = W 1 i * sumA W :=
        Int.toNat_of_nonneg (mul_nonneg (hb i) hsumA_nn)
      exact_mod_cast h2
    rw [hc1, hc2, detColSum_def]
    push_cast
    ring
  constructor
  · intro hsum
    have hlog_eq : Real.log (∏ i : Fin N, (L i) ^ (W 0 i * sumB W).toNat) =
        Real.log (∏ i : Fin N, (L i) ^ (W 1 i * sumA W).toNat) := by linarith
    exact Real.log_injOn_pos (Set.mem_Ioi.mpr hP1) (Set.mem_Ioi.mpr hP2) hlog_eq
  · intro hprod
    have hlog_eq := congrArg Real.log hprod
    linarith

end InteriorWeightRoot

/-! ### 2. Existence and uniqueness of the normalized interior root -/

section RootExistenceUniqueness

variable {N : ℕ}

/-- Any two normalized pairs `(μ₀, ν₀)` and `(μ, ν)` on the affine line `μ a + ν b = 1` for an
admissible weight matrix differ by a unique real multiple of `(b, -a)`. -/
theorem exists_affine_param_of_sum_eq_one {W : Matrix (Fin 2) (Fin N) ℤ}
    (hW : IsAdmissibleWeight W) {μ₀ ν₀ μ ν : ℝ}
    (h₀ : μ₀ * (sumA W : ℝ) + ν₀ * (sumB W : ℝ) = 1)
    (h₁ : μ * (sumA W : ℝ) + ν * (sumB W : ℝ) = 1) :
    ∃ t : ℝ, μ = μ₀ + t * (sumB W : ℝ) ∧ ν = ν₀ - t * (sumA W : ℝ) := by
  have hab_ne : sumA W ≠ 0 ∨ sumB W ≠ 0 := by
    have hpos := hW.fanoIndex_pos
    rwa [fanoIndex_def, Int.gcd_pos_iff] at hpos
  have hden_pos : 0 < (sumA W : ℝ) ^ 2 + (sumB W : ℝ) ^ 2 := by
    rcases hab_ne with ha | hb
    · have haR : (sumA W : ℝ) ≠ 0 := by exact_mod_cast ha
      positivity
    · have hbR : (sumB W : ℝ) ≠ 0 := by exact_mod_cast hb
      positivity
  let t : ℝ :=
    ((μ - μ₀) * (sumB W : ℝ) - (ν - ν₀) * (sumA W : ℝ)) /
      ((sumA W : ℝ) ^ 2 + (sumB W : ℝ) ^ 2)
  have hdiff : (μ - μ₀) * (sumA W : ℝ) + (ν - ν₀) * (sumB W : ℝ) = 0 := by linarith
  refine ⟨t, ?_, ?_⟩
  · have hmul : t * (sumB W : ℝ) = μ - μ₀ := by
      dsimp only [t]
      rw [div_mul_eq_mul_div, div_eq_iff hden_pos.ne']
      linear_combination -(sumA W : ℝ) * hdiff
    linarith
  · have hmul : t * (sumA W : ℝ) = ν₀ - ν := by
      dsimp only [t]
      rw [div_mul_eq_mul_div, div_eq_iff hden_pos.ne']
      linear_combination (sumB W : ℝ) * hdiff
    linarith

private theorem exists_neg_sum_mul_log {d p₀ : Fin N → ℝ}
    (hd_ne : ∀ i, d i ≠ 0) (hd_sum : ∑ i, d i = 0) (hd_pos : ∃ i, 0 < d i)
    (hp₀_pos : ∀ i, 0 < p₀ i) (hp₀_sum : ∑ i, p₀ i = 1) :
    ∃ t : ℝ, t < 0 ∧ (∀ i, 0 < p₀ i + t * d i) ∧
      (∑ i, d i * Real.log (p₀ i + t * d i)) < 0 := by
  classical
  let pos : Finset (Fin N) := Finset.univ.filter fun i ↦ 0 < d i
  let neg : Finset (Fin N) := Finset.univ.filter fun i ↦ d i < 0
  have hpos_ne : pos.Nonempty := by
    obtain ⟨i, hi⟩ := hd_pos
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  have hdisj : Disjoint pos neg := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    have h1' : 0 < d i := (Finset.mem_filter.mp h1).2
    have h2' : d i < 0 := (Finset.mem_filter.mp h2).2
    linarith
  have hunion : pos ∪ neg = Finset.univ := by
    ext i
    simp only [pos, neg, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact lt_or_gt_of_ne (hd_ne i).symm
  let tMin : ℝ := pos.sup' hpos_ne fun i ↦ -p₀ i / d i
  have htMin_neg : tMin < 0 := by
    rw [Finset.sup'_lt_iff]
    intro i hi
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (hp₀_pos i)) (Finset.mem_filter.mp hi).2
  obtain ⟨iMin, hiMin_mem, hiMin_eq⟩ := Finset.exists_mem_eq_sup' hpos_ne fun i ↦ -p₀ i / d i
  have hdMin_pos : 0 < d iMin := (Finset.mem_filter.mp hiMin_mem).2
  let Mpos : ℝ := ∑ i ∈ neg, d i * Real.log (p₀ i)
  let δ : ℝ := min (-tMin / 2) (Real.exp ((-Mpos - 1) / d iMin) / d iMin)
  have hδ_pos : 0 < δ := lt_min (by linarith) (div_pos (Real.exp_pos _) hdMin_pos)
  let t : ℝ := tMin + δ
  have ht_gt : tMin < t := by dsimp only [t]; linarith
  have ht_neg : t < 0 := by
    have hle : δ ≤ -tMin / 2 := min_le_left _ _
    dsimp only [t]; linarith
  have hp_pos : ∀ i : Fin N, 0 < p₀ i + t * d i := fun i ↦ by
    rcases lt_or_gt_of_ne (hd_ne i) with hneg | hpos
    · have := hp₀_pos i; nlinarith
    · have hi : i ∈ pos := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpos⟩
      have hlt : -p₀ i / d i < t :=
        lt_of_le_of_lt (Finset.le_sup' (f := fun i ↦ -p₀ i / d i) hi) ht_gt
      rw [div_lt_iff₀ hpos] at hlt
      linarith
  have hp_sum : ∑ i : Fin N, (p₀ i + t * d i) = 1 := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hd_sum, mul_zero, add_zero, hp₀_sum]
  have hp_le_one : ∀ i : Fin N, p₀ i + t * d i ≤ 1 := fun i ↦ by
    rw [← hp_sum]
    exact Finset.single_le_sum (f := fun j ↦ p₀ j + t * d j) (fun j _ ↦ (hp_pos j).le)
      (Finset.mem_univ i)
  refine ⟨t, ht_neg, hp_pos, ?_⟩
  have hsplit : (∑ i : Fin N, d i * Real.log (p₀ i + t * d i)) =
      (∑ i ∈ pos, d i * Real.log (p₀ i + t * d i)) +
        ∑ i ∈ neg, d i * Real.log (p₀ i + t * d i) := by
    rw [← Finset.sum_union hdisj, hunion]
  have hpos_sum_le :
      (∑ i ∈ pos, d i * Real.log (p₀ i + t * d i)) ≤ d iMin * Real.log (p₀ iMin + t * d iMin) := by
    have hnonpos : ∀ i ∈ pos, d i * Real.log (p₀ i + t * d i) ≤ 0 := fun i hi ↦
      mul_nonpos_of_nonneg_of_nonpos (Finset.mem_filter.mp hi).2.le
        (Real.log_nonpos (hp_pos i).le (hp_le_one i))
    have hsingle := Finset.single_le_sum (f := fun i ↦ -(d i * Real.log (p₀ i + t * d i)))
      (fun i hi ↦ neg_nonneg.mpr (hnonpos i hi)) hiMin_mem
    rw [Finset.sum_neg_distrib] at hsingle
    linarith
  have hp_iMin : p₀ iMin + t * d iMin = δ * d iMin := by
    have h0 : p₀ iMin + tMin * d iMin = 0 := by
      have h : tMin = -p₀ iMin / d iMin := hiMin_eq
      rw [h, div_mul_cancel₀ _ hdMin_pos.ne']
      ring
    dsimp only [t]
    linear_combination h0
  have hterm_le : d iMin * Real.log (p₀ iMin + t * d iMin) ≤ -Mpos - 1 := by
    have hmul_le : p₀ iMin + t * d iMin ≤ Real.exp ((-Mpos - 1) / d iMin) := by
      rw [hp_iMin]
      calc δ * d iMin
          ≤ (Real.exp ((-Mpos - 1) / d iMin) / d iMin) * d iMin :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hdMin_pos.le
        _ = Real.exp ((-Mpos - 1) / d iMin) := div_mul_cancel₀ _ hdMin_pos.ne'
    have hlog_le : Real.log (p₀ iMin + t * d iMin) ≤ (-Mpos - 1) / d iMin := by
      rw [← Real.log_exp ((-Mpos - 1) / d iMin)]
      exact Real.log_le_log (hp_pos iMin) hmul_le
    calc d iMin * Real.log (p₀ iMin + t * d iMin)
        ≤ d iMin * ((-Mpos - 1) / d iMin) := mul_le_mul_of_nonneg_left hlog_le hdMin_pos.le
      _ = -Mpos - 1 := mul_div_cancel₀ _ hdMin_pos.ne'
  have hneg_sum_le : (∑ i ∈ neg, d i * Real.log (p₀ i + t * d i)) ≤ Mpos := by
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hd : d i < 0 := (Finset.mem_filter.mp hi).2
    exact mul_le_mul_of_nonpos_left (Real.log_le_log (hp₀_pos i) (by nlinarith)) hd.le
  linarith

/-- Every admissible `2 × N` weight matrix admits a unique normalized interior weight root
`(μ, ν) ∈ ℝ × ℝ` satisfying `μ * sumA W + ν * sumB W = 1`. -/
theorem existsUnique_normalized_interiorWeightRoot {W : Matrix (Fin 2) (Fin N) ℤ}
    (hW : IsAdmissibleWeight W) :
    ∃! p : ℝ × ℝ, IsInteriorWeightRoot W p.1 p.2 ∧
      p.1 * (sumA W : ℝ) + p.2 * (sumB W : ℝ) = 1 := by
  have hN : 4 ≤ N := hW.four_le
  have hPos : (sPos W).Nonempty :=
    Finset.card_pos.mp (by have := ((hasPicardRankTwo_iff W).mp hW.picardRankTwo).1; omega)
  have hNeg : (sNeg W).Nonempty :=
    Finset.card_pos.mp (by have := ((hasPicardRankTwo_iff W).mp hW.picardRankTwo).2; omega)
  obtain ⟨u₀, v₀, huv⟩ := (hasStrictlyConvexColumns_iff W).mp hW.strictlyConvex
  let S : ℝ := u₀ * (sumA W : ℝ) + v₀ * (sumB W : ℝ)
  have hS_eq : S = ∑ j : Fin N, (u₀ * (W 0 j : ℝ) + v₀ * (W 1 j : ℝ)) := by
    simp only [S, sumA_def, sumB_def, Int.cast_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  have hS_pos : 0 < S := by
    rw [hS_eq]
    exact Finset.sum_pos (fun j _ ↦ huv j) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let μ₀ : ℝ := u₀ / S
  let ν₀ : ℝ := v₀ / S
  have hnorm0 : μ₀ * (sumA W : ℝ) + ν₀ * (sumB W : ℝ) = 1 := by
    dsimp only [μ₀, ν₀]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_one_iff_eq hS_pos.ne']
  let p₀ : Fin N → ℝ := fun i ↦ (W 0 i : ℝ) * μ₀ + (W 1 i : ℝ) * ν₀
  have hp₀_pos : ∀ i : Fin N, 0 < p₀ i := fun i ↦ by
    have heq : p₀ i = (u₀ * (W 0 i : ℝ) + v₀ * (W 1 i : ℝ)) / S := by
      dsimp only [p₀, μ₀, ν₀]; ring
    rw [heq]
    exact div_pos (huv i) hS_pos
  have hp₀_sum : ∑ i : Fin N, p₀ i = 1 := by
    have h1 : ∑ i : Fin N, p₀ i = μ₀ * (sumA W : ℝ) + ν₀ * (sumB W : ℝ) := by
      simp only [p₀, sumA_def, sumB_def, Int.cast_sum, Finset.sum_add_distrib, ← Finset.sum_mul]
      ring
    rw [h1, hnorm0]
  let pLine : ℝ → Fin N → ℝ := fun t i ↦ p₀ i + t * (detColSum W i : ℝ)
  have hline_eval : ∀ (t : ℝ) (i : Fin N),
      (W 0 i : ℝ) * (μ₀ + t * (sumB W : ℝ)) + (W 1 i : ℝ) * (ν₀ - t * (sumA W : ℝ)) =
        pLine t i := fun t i ↦ by
    simp only [pLine, p₀, detColSum_def, Int.cast_sub, Int.cast_mul]
    ring
  have hline_norm : ∀ t : ℝ,
      (μ₀ + t * (sumB W : ℝ)) * (sumA W : ℝ) +
        (ν₀ - t * (sumA W : ℝ)) * (sumB W : ℝ) = 1 := fun t ↦ by
    linear_combination hnorm0
  let tMin : ℝ := (sPos W).sup' hPos fun i ↦ -p₀ i / (detColSum W i : ℝ)
  let tMax : ℝ := (sNeg W).inf' hNeg fun i ↦ -p₀ i / (detColSum W i : ℝ)
  have hpos_iff_mem : ∀ t : ℝ, (∀ i : Fin N, 0 < pLine t i) ↔ t ∈ Set.Ioo tMin tMax := by
    intro t
    constructor
    · intro hp
      refine ⟨?_, ?_⟩
      · rw [Finset.sup'_lt_iff]
        intro i hi
        have hd : (0 : ℝ) < (detColSum W i : ℝ) := by exact_mod_cast (mem_sPos W i).mp hi
        rw [div_lt_iff₀ hd]
        linarith [hp i]
      · rw [Finset.lt_inf'_iff]
        intro i hi
        have hd : (detColSum W i : ℝ) < 0 := by exact_mod_cast (mem_sNeg W i).mp hi
        rw [lt_div_iff_of_neg hd]
        linarith [hp i]
    · rintro ⟨hlo, hhi⟩ i
      rcases lt_or_gt_of_ne ((isSimplicialWeight_iff W).mp hW.simplicial i) with hneg | hpos
      · have hi : i ∈ sNeg W := (mem_sNeg W i).mpr hneg
        have hlt : t < -p₀ i / (detColSum W i : ℝ) :=
          lt_of_lt_of_le hhi (Finset.inf'_le _ hi)
        have hd : (detColSum W i : ℝ) < 0 := by exact_mod_cast hneg
        rw [lt_div_iff_of_neg hd] at hlt
        dsimp only [pLine]; linarith
      · have hi : i ∈ sPos W := (mem_sPos W i).mpr hpos
        have hlt : -p₀ i / (detColSum W i : ℝ) < t :=
          lt_of_le_of_lt (Finset.le_sup' (f := fun i ↦ -p₀ i / (detColSum W i : ℝ)) hi) hlo
        have hd : (0 : ℝ) < (detColSum W i : ℝ) := by exact_mod_cast hpos
        rw [div_lt_iff₀ hd] at hlt
        dsimp only [pLine]; linarith
  let g : ℝ → ℝ := fun t ↦ ∑ i : Fin N, (detColSum W i : ℝ) * Real.log (pLine t i)
  have hg_deriv : ∀ t ∈ Set.Ioo tMin tMax,
      HasDerivAt g (∑ i : Fin N, (detColSum W i : ℝ) ^ 2 / pLine t i) t := by
    intro t ht
    have hpos := (hpos_iff_mem t).mpr ht
    have hterm : ∀ i : Fin N,
        HasDerivAt (fun s ↦ (detColSum W i : ℝ) * Real.log (pLine s i))
          ((detColSum W i : ℝ) ^ 2 / pLine t i) t := fun i ↦ by
      have hp : HasDerivAt (fun s ↦ pLine s i) (detColSum W i : ℝ) t := by
        simpa only [pLine, id_eq, one_mul] using
          ((hasDerivAt_id t).mul_const (detColSum W i : ℝ)).const_add (p₀ i)
      have hlog := (hp.log (hpos i).ne').const_mul (detColSum W i : ℝ)
      convert hlog using 1
      ring
    exact HasDerivAt.fun_sum fun i _ ↦ hterm i
  have hg_cont : ContinuousOn g (Set.Ioo tMin tMax) := fun t ht ↦
    (hg_deriv t ht).continuousAt.continuousWithinAt
  have hg_strictMono : StrictMonoOn g (Set.Ioo tMin tMax) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo tMin tMax) hg_cont fun t ht ↦ ?_
    rw [interior_Ioo] at ht
    rw [(hg_deriv t ht).deriv]
    have hpos := (hpos_iff_mem t).mpr ht
    refine Finset.sum_pos (fun i _ ↦ ?_) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    have hd : (detColSum W i : ℝ) ≠ 0 := by
      exact_mod_cast (isSimplicialWeight_iff W).mp hW.simplicial i
    exact div_pos (sq_pos_of_ne_zero hd) (hpos i)
  have hd_ne : ∀ i : Fin N, (detColSum W i : ℝ) ≠ 0 := fun i ↦ by
    exact_mod_cast (isSimplicialWeight_iff W).mp hW.simplicial i
  have hd_sum : (∑ i : Fin N, (detColSum W i : ℝ)) = 0 := by exact_mod_cast sum_detColSum W
  obtain ⟨iP, hiP⟩ := hPos
  obtain ⟨iN, hiN⟩ := hNeg
  obtain ⟨t₁, ht₁_neg, ht₁_pos, hg_t₁⟩ := exists_neg_sum_mul_log hd_ne hd_sum
    ⟨iP, by exact_mod_cast (mem_sPos W iP).mp hiP⟩ hp₀_pos hp₀_sum
  obtain ⟨s₂, hs₂_neg, hs₂_pos, hs₂_sum⟩ := exists_neg_sum_mul_log
    (fun i ↦ neg_ne_zero.mpr (hd_ne i)) (by rw [Finset.sum_neg_distrib, hd_sum, neg_zero])
    ⟨iN, neg_pos.mpr (by exact_mod_cast (mem_sNeg W iN).mp hiN)⟩ hp₀_pos hp₀_sum
  let t₂ : ℝ := -s₂
  have ht₂_pos : 0 < t₂ := neg_pos.mpr hs₂_neg
  have ht₁_mem : t₁ ∈ Set.Ioo tMin tMax := (hpos_iff_mem t₁).mp ht₁_pos
  have ht₂_mem : t₂ ∈ Set.Ioo tMin tMax := (hpos_iff_mem t₂).mp fun i ↦ by
    simpa [pLine, t₂] using hs₂_pos i
  have hg_t₂ : 0 < g t₂ := by
    have heq : ∑ i : Fin N, -(detColSum W i : ℝ) * Real.log (p₀ i + s₂ * -(detColSum W i : ℝ)) =
        -g t₂ := by
      dsimp only [g, pLine, t₂]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring_nf
    linarith
  have hsub : Set.Icc t₁ t₂ ⊆ Set.Ioo tMin tMax := fun t ⟨h1, h2⟩ ↦
    ⟨lt_of_lt_of_le ht₁_mem.1 h1, lt_of_le_of_lt h2 ht₂_mem.2⟩
  obtain ⟨tStar, htStar_icc, htStar_zero⟩ := intermediate_value_Icc
    (le_of_lt (lt_trans ht₁_neg ht₂_pos)) (hg_cont.mono hsub) ⟨hg_t₁.le, hg_t₂.le⟩
  have htStar_mem : tStar ∈ Set.Ioo tMin tMax := hsub htStar_icc
  refine ⟨(μ₀ + tStar * (sumB W : ℝ), ν₀ - tStar * (sumA W : ℝ)), ?_, ?_⟩
  · refine ⟨⟨fun i ↦ ?_, ?_⟩, hline_norm tStar⟩
    · rw [hline_eval tStar i]
      exact (hpos_iff_mem tStar).mpr htStar_mem i
    · simp_rw [hline_eval tStar]
      exact htStar_zero
  · rintro ⟨μ, ν⟩ ⟨hroot, hnorm⟩
    obtain ⟨t, hμ, hν⟩ := exists_affine_param_of_sum_eq_one hW hnorm0 hnorm
    have ht_pos : ∀ i : Fin N, 0 < pLine t i := fun i ↦ by
      rw [← hline_eval t i, ← hμ, ← hν]
      exact hroot.1 i
    have ht_mem : t ∈ Set.Ioo tMin tMax := (hpos_iff_mem t).mp ht_pos
    have hgt : g t = 0 := by
      dsimp only [g]
      simp_rw [← hline_eval t, ← hμ, ← hν]
      exact hroot.2
    have ht_eq : t = tStar := hg_strictMono.injOn ht_mem htStar_mem (hgt.trans htStar_zero.symm)
    exact Prod.ext (by rw [← ht_eq]; exact hμ) (by rw [← ht_eq]; exact hν)

/-- Projective uniqueness of the interior weight root in `ℙ¹(ℝ)`: any two interior weight roots
for an admissible weight matrix differ by a strictly positive real scalar. -/
theorem isInteriorWeightRoot_projective_unique {W : Matrix (Fin 2) (Fin N) ℤ}
    (hW : IsAdmissibleWeight W) {μ₁ ν₁ μ₂ ν₂ : ℝ}
    (h₁ : IsInteriorWeightRoot W μ₁ ν₁) (h₂ : IsInteriorWeightRoot W μ₂ ν₂) :
    ∃ c : ℝ, 0 < c ∧ μ₂ = c * μ₁ ∧ ν₂ = c * ν₁ := by
  have hN : 4 ≤ N := hW.four_le
  have hsum_pos : ∀ μ ν : ℝ, IsInteriorWeightRoot W μ ν →
      0 < μ * (sumA W : ℝ) + ν * (sumB W : ℝ) := fun μ ν h ↦ by
    have heq : μ * (sumA W : ℝ) + ν * (sumB W : ℝ) =
        ∑ i : Fin N, ((W 0 i : ℝ) * μ + (W 1 i : ℝ) * ν) := by
      simp only [sumA_def, sumB_def, Int.cast_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [heq]
    exact Finset.sum_pos (fun i _ ↦ h.1 i) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let S₁ : ℝ := μ₁ * (sumA W : ℝ) + ν₁ * (sumB W : ℝ)
  let S₂ : ℝ := μ₂ * (sumA W : ℝ) + ν₂ * (sumB W : ℝ)
  have hS₁ : 0 < S₁ := hsum_pos μ₁ ν₁ h₁
  have hS₂ : 0 < S₂ := hsum_pos μ₂ ν₂ h₂
  have hnorm₁ : IsInteriorWeightRoot W (S₁⁻¹ * μ₁) (S₁⁻¹ * ν₁) ∧
      (S₁⁻¹ * μ₁) * (sumA W : ℝ) + (S₁⁻¹ * ν₁) * (sumB W : ℝ) = 1 := by
    refine ⟨(isInteriorWeightRoot_smul W (inv_pos.mpr hS₁) μ₁ ν₁).mpr h₁, ?_⟩
    have : (S₁⁻¹ * μ₁) * (sumA W : ℝ) + (S₁⁻¹ * ν₁) * (sumB W : ℝ) = S₁⁻¹ * S₁ := by
      dsimp only [S₁]; ring
    rw [this, inv_mul_cancel₀ hS₁.ne']
  have hnorm₂ : IsInteriorWeightRoot W (S₂⁻¹ * μ₂) (S₂⁻¹ * ν₂) ∧
      (S₂⁻¹ * μ₂) * (sumA W : ℝ) + (S₂⁻¹ * ν₂) * (sumB W : ℝ) = 1 := by
    refine ⟨(isInteriorWeightRoot_smul W (inv_pos.mpr hS₂) μ₂ ν₂).mpr h₂, ?_⟩
    have : (S₂⁻¹ * μ₂) * (sumA W : ℝ) + (S₂⁻¹ * ν₂) * (sumB W : ℝ) = S₂⁻¹ * S₂ := by
      dsimp only [S₂]; ring
    rw [this, inv_mul_cancel₀ hS₂.ne']
  obtain ⟨_, _, huniq⟩ := existsUnique_normalized_interiorWeightRoot hW
  have heq : (S₁⁻¹ * μ₁, S₁⁻¹ * ν₁) = (S₂⁻¹ * μ₂, S₂⁻¹ * ν₂) :=
    (huniq _ hnorm₁).trans (huniq _ hnorm₂).symm
  have hμ : S₁⁻¹ * μ₁ = S₂⁻¹ * μ₂ := congrArg Prod.fst heq
  have hν : S₁⁻¹ * ν₁ = S₂⁻¹ * ν₂ := congrArg Prod.snd heq
  refine ⟨S₂ / S₁, div_pos hS₂ hS₁, ?_, ?_⟩
  · calc μ₂ = S₂ * (S₂⁻¹ * μ₂) := by rw [← mul_assoc, mul_inv_cancel₀ hS₂.ne', one_mul]
      _ = S₂ * (S₁⁻¹ * μ₁) := by rw [← hμ]
      _ = S₂ / S₁ * μ₁ := by ring
  · calc ν₂ = S₂ * (S₂⁻¹ * ν₂) := by rw [← mul_assoc, mul_inv_cancel₀ hS₂.ne', one_mul]
      _ = S₂ * (S₁⁻¹ * ν₁) := by rw [← hν]
      _ = S₂ / S₁ * ν₁ := by ring

end RootExistenceUniqueness

/-! ### 3. Growth probabilities, growth coefficients `A` and `B`, and log-sum bound -/

section GrowthCoefficients

variable {N : ℕ}

/-- The unique normalized interior weight root `(μ*, ν*)` satisfying `μ* a + ν* b = 1` for an
admissible weight matrix `W`. -/
noncomputable def normalizedRoot {W : Matrix (Fin 2) (Fin N) ℤ} (hW : IsAdmissibleWeight W) :
    ℝ × ℝ :=
  (existsUnique_normalized_interiorWeightRoot hW).choose

theorem normalizedRoot_isInteriorWeightRoot {W : Matrix (Fin 2) (Fin N) ℤ}
    (hW : IsAdmissibleWeight W) :
    IsInteriorWeightRoot W (normalizedRoot hW).1 (normalizedRoot hW).2 :=
  (existsUnique_normalized_interiorWeightRoot hW).choose_spec.1.1

theorem normalizedRoot_sum_eq_one {W : Matrix (Fin 2) (Fin N) ℤ}
    (hW : IsAdmissibleWeight W) :
    (normalizedRoot hW).1 * (sumA W : ℝ) + (normalizedRoot hW).2 * (sumB W : ℝ) = 1 :=
  (existsUnique_normalized_interiorWeightRoot hW).choose_spec.1.2

/-- The equilibrium growth probability `p_i = a_i μ* + b_i ν*` at column `i` of an admissible
weight matrix `W`. -/
noncomputable def growthProb {W : Matrix (Fin 2) (Fin N) ℤ} (hW : IsAdmissibleWeight W)
    (i : Fin N) : ℝ :=
  (W 0 i : ℝ) * (normalizedRoot hW).1 + (W 1 i : ℝ) * (normalizedRoot hW).2

theorem growthProb_def {W : Matrix (Fin 2) (Fin N) ℤ} (hW : IsAdmissibleWeight W) (i : Fin N) :
    growthProb hW i =
      (W 0 i : ℝ) * (normalizedRoot hW).1 + (W 1 i : ℝ) * (normalizedRoot hW).2 := by rfl

/-- Every equilibrium growth probability `p_i` is strictly positive. -/
theorem growthProb_pos {W : Matrix (Fin 2) (Fin N) ℤ} (hW : IsAdmissibleWeight W) (i : Fin N) :
    0 < growthProb hW i :=
  (normalizedRoot_isInteriorWeightRoot hW).1 i

/-- The equilibrium growth probabilities sum to `1`. -/
theorem sum_growthProb_eq_one {W : Matrix (Fin 2) (Fin N) ℤ} (hW : IsAdmissibleWeight W) :
    ∑ i : Fin N, growthProb hW i = 1 := by
  have h1 : ∑ i : Fin N, growthProb hW i =
      (normalizedRoot hW).1 * (sumA W : ℝ) + (normalizedRoot hW).2 * (sumB W : ℝ) := by
    simp only [growthProb_def, sumA_def, sumB_def, Int.cast_sum, Finset.sum_add_distrib,
      ← Finset.sum_mul]
    ring
  rw [h1, normalizedRoot_sum_eq_one hW]

/-- Every equilibrium growth probability `p_i` is strictly less than `1`. -/
theorem growthProb_lt_one {W : Matrix (Fin 2) (Fin N) ℤ} (hW : IsAdmissibleWeight W) (i : Fin N) :
    growthProb hW i < 1 := by
  have hN : 4 ≤ N := hW.four_le
  let j : Fin N := if i.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hij : i ≠ j := by
    intro h
    by_cases h0 : i.1 = 0
    · have : i.1 = 1 := by simpa [j, h0] using congrArg Fin.val h
      omega
    · have : i.1 = 0 := by simpa [j, h0] using congrArg Fin.val h
      exact h0 this
  have hle : growthProb hW i + growthProb hW j ≤ ∑ k : Fin N, growthProb hW k := by
    rw [← Finset.sum_pair hij]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun k _ _ ↦ (growthProb_pos hW k).le
  linarith [sum_growthProb_eq_one hW, growthProb_pos hW j]

/-- The saddle-point logarithmic orthogonality relation `∑ i, detColSum W i * log p_i = 0`. -/
theorem sum_detColSum_mul_log_growthProb {W : Matrix (Fin 2) (Fin N) ℤ}
    (hW : IsAdmissibleWeight W) :
    (∑ i : Fin N, (detColSum W i : ℝ) * Real.log (growthProb hW i)) = 0 :=
  (normalizedRoot_isInteriorWeightRoot hW).2

/-- Invariance of `growthProb` under positive scaling: for any interior weight root `(μ, ν)`,
`p_i = (a_i μ + b_i ν) / (μ a + ν b)`. -/
theorem growthProb_eq_of_isInteriorWeightRoot {W : Matrix (Fin 2) (Fin N) ℤ}
    (hW : IsAdmissibleWeight W) {μ ν : ℝ} (h : IsInteriorWeightRoot W μ ν) (i : Fin N) :
    growthProb hW i =
      ((W 0 i : ℝ) * μ + (W 1 i : ℝ) * ν) / (μ * (sumA W : ℝ) + ν * (sumB W : ℝ)) := by
  obtain ⟨c, hc, hμ, hν⟩ :=
    isInteriorWeightRoot_projective_unique hW (normalizedRoot_isInteriorWeightRoot hW) h
  have hnum : (W 0 i : ℝ) * μ + (W 1 i : ℝ) * ν = c * growthProb hW i := by
    rw [hμ, hν, growthProb_def]; ring
  have hden : μ * (sumA W : ℝ) + ν * (sumB W : ℝ) = c := by
    rw [hμ, hν]
    have := normalizedRoot_sum_eq_one hW
    linear_combination c * this
  rw [hnum, hden, mul_div_cancel_left₀ _ hc.ne']

/-- The leading exponential growth coefficient `A = -∑ i, p_i * log p_i` of the regularized quantum
period. -/
noncomputable def growthCoeffA {W : Matrix (Fin 2) (Fin N) ℤ} (hW : IsAdmissibleWeight W) : ℝ :=
  -∑ i : Fin N, growthProb hW i * Real.log (growthProb hW i)

theorem growthCoeffA_def {W : Matrix (Fin 2) (Fin N) ℤ} (hW : IsAdmissibleWeight W) :
    growthCoeffA hW = -∑ i : Fin N, growthProb hW i * Real.log (growthProb hW i) := by rfl

/-- The subleading constant `B` in the asymptotic expansion of `log c_d`. -/
noncomputable def growthCoeffB {W : Matrix (Fin 2) (Fin N) ℤ} (hW : IsAdmissibleWeight W) : ℝ :=
  -((N - 2 : ℝ) / 2) * Real.log (2 * Real.pi) -
    (1 / 2) * ∑ i : Fin N, Real.log (growthProb hW i) -
    (1 / 2) * Real.log
      (∑ i : Fin N, (detColSum W i : ℝ) ^ 2 / ((fanoIndex W : ℝ) ^ 2 * growthProb hW i))

theorem growthCoeffB_def {W : Matrix (Fin 2) (Fin N) ℤ} (hW : IsAdmissibleWeight W) :
    growthCoeffB hW =
      -((N - 2 : ℝ) / 2) * Real.log (2 * Real.pi) -
        (1 / 2) * ∑ i : Fin N, Real.log (growthProb hW i) -
        (1 / 2) * Real.log
          (∑ i : Fin N, (detColSum W i : ℝ) ^ 2 /
            ((fanoIndex W : ℝ) ^ 2 * growthProb hW i)) := by rfl

/-- The leading growth coefficient `A` is strictly positive for any admissible weight matrix. -/
theorem growthCoeffA_pos {W : Matrix (Fin 2) (Fin N) ℤ} (hW : IsAdmissibleWeight W) :
    0 < growthCoeffA hW := by
  have hN : 4 ≤ N := hW.four_le
  rw [growthCoeffA_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_pos (fun i _ ↦ ?_) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hpos := growthProb_pos hW i
  have hlog : Real.log (growthProb hW i) < 0 := Real.log_neg hpos (growthProb_lt_one hW i)
  nlinarith

/-- General Shannon-entropy / log-sum upper bound: any strictly positive probability distribution
`p` on a nonempty finite type `ι` has entropy `-(∑ i, p i * log (p i)) ≤ log |ι|`. -/
theorem neg_sum_mul_log_le_log_card {ι : Type*} [Fintype ι] [Nonempty ι] {p : ι → ℝ}
    (hp : ∀ i, 0 < p i) (hsum : ∑ i, p i = 1) :
    -(∑ i, p i * Real.log (p i)) ≤ Real.log (Fintype.card ι : ℝ) := by
  let n : ℝ := Fintype.card ι
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hterm : ∀ i : ι,
      -p i * Real.log n - p i * Real.log (p i) ≤ 1 / n - p i := fun i ↦ by
    have hlog := Real.log_le_sub_one_of_pos (div_pos one_pos (mul_pos hn_pos (hp i)))
    have hmul := mul_le_mul_of_nonneg_left hlog (hp i).le
    have hlhs : p i * Real.log (1 / (n * p i)) = -p i * Real.log n - p i * Real.log (p i) := by
      rw [one_div, Real.log_inv, Real.log_mul hn_pos.ne' (hp i).ne']
      ring
    have hrhs : p i * (1 / (n * p i) - 1) = 1 / n - p i := by
      field_simp [(hp i).ne']
    linarith
  have hsum_le := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
  simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.sum_mul, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, hsum] at hsum_le
  have hn_mul : n * (1 / n) = 1 := mul_one_div_cancel hn_pos.ne'
  dsimp only [n] at hn_mul hsum_le
  linarith

/-- The growth coefficient `A` of any admissible `2 × N` weight matrix satisfies `A ≤ log N`. -/
theorem growthCoeffA_le_log {W : Matrix (Fin 2) (Fin N) ℤ} (hW : IsAdmissibleWeight W) :
    growthCoeffA hW ≤ Real.log (N : ℝ) := by
  have hN : 4 ≤ N := hW.four_le
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  simpa [growthCoeffA_def] using
    neg_sum_mul_log_le_log_card (growthProb_pos hW) (sum_growthProb_eq_one hW)

/-- Specialization of the log-sum upper bound to `N = 10` (eight-dimensional Picard-rank-two Fano
toric varieties): `A ≤ log 10`. -/
theorem growthCoeffA_le_log_ten {W : Matrix (Fin 2) (Fin 10) ℤ} (hW : IsAdmissibleWeight W) :
    growthCoeffA hW ≤ Real.log 10 := by
  simpa using growthCoeffA_le_log hW

end GrowthCoefficients

/-! ### 4. Boundary-root counterexample under non-strict inequality -/

section BoundaryRootCounterexample

/-- Concrete `2 × 5` admissible weight matrix in standard form whose homogeneous root equation
admits a spurious boundary root `[2 : -1]` when the strict inequality `a_i μ + b_i ν > 0` is
weakened to `a_i μ + b_i ν ≥ 0`. -/
def erratum3Weight : Matrix (Fin 2) (Fin 5) ℤ :=
  Matrix.of ![![1, 1, 1, 1, 1], ![0, 0, 1, 1, 2]]

private theorem erratum3Weight_sumA : sumA erratum3Weight = 5 := by
  rw [sumA_def]; decide

private theorem erratum3Weight_sumB : sumB erratum3Weight = 4 := by
  rw [sumB_def]; decide

private theorem erratum3Weight_detColSum (i : Fin 5) :
    detColSum erratum3Weight i = ![4, 4, -1, -1, -6] i := by
  rw [detColSum_def, erratum3Weight_sumA, erratum3Weight_sumB]
  fin_cases i <;> decide

/-- `erratum3Weight` satisfies all admissibility conditions (0)–(4). -/
theorem erratum3Weight_isAdmissibleWeight : IsAdmissibleWeight erratum3Weight := by
  rw [isAdmissibleWeight_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hasStrictlyConvexColumns_iff]
    refine ⟨1, 0, fun j ↦ ?_⟩
    fin_cases j <;> norm_num [erratum3Weight]
  · rw [isSimplicialWeight_iff]
    intro j
    rw [erratum3Weight_detColSum]
    fin_cases j <;> decide
  · rw [hasPicardRankTwo_iff]
    have hpos_sub : ({0, 1} : Finset (Fin 5)) ⊆ sPos erratum3Weight := by
      intro i hi
      rw [mem_sPos, erratum3Weight_detColSum]
      fin_cases i <;> simp_all
    have hneg_sub : ({2, 3, 4} : Finset (Fin 5)) ⊆ sNeg erratum3Weight := by
      intro i hi
      rw [mem_sNeg, erratum3Weight_detColSum]
      fin_cases i <;> simp_all
    exact ⟨le_trans (by decide) (Finset.card_le_card hpos_sub),
      le_trans (by decide) (Finset.card_le_card hneg_sub)⟩
  · rw [isWellFormedWeight_def]
    intro k
    have hminor02 : (minor2 erratum3Weight 0 2).natAbs = 1 := by rw [minor2_def]; decide
    have hminor13 : (minor2 erratum3Weight 1 3).natAbs = 1 := by rw [minor2_def]; decide
    apply Nat.eq_one_of_dvd_one
    fin_cases k
    · exact hminor13 ▸ Finset.gcd_dvd (b := (1, 3)) (by decide)
    · exact hminor02 ▸ Finset.gcd_dvd (b := (0, 2)) (by decide)
    · exact hminor13 ▸ Finset.gcd_dvd (b := (1, 3)) (by decide)
    · exact hminor02 ▸ Finset.gcd_dvd (b := (0, 2)) (by decide)
    · exact hminor02 ▸ Finset.gcd_dvd (b := (0, 2)) (by decide)

/-- `erratum3Weight` is in standard form. -/
theorem erratum3Weight_isInStandardForm : IsInStandardForm erratum3Weight := by
  refine ⟨by decide, fun j ↦ ?_, fun j ↦ ?_, ?_, fun i j hij ↦ ?_, ?_⟩
  · fin_cases j <;> decide
  · fin_cases j <;> decide
  · decide
  · rw [minor2_def]
    fin_cases i <;> fin_cases j <;> simp_all [erratum3Weight]
  · decide

/-- On `erratum3Weight`, the boundary point `(μ, ν) = (2, -1)` satisfies `a_i μ + b_i ν ≥ 0` for
all `i` and solves the homogeneous polynomial equation (both products vanish at `i = 4`), yet it
is not a positive scalar multiple of the unique normalized interior root (and fails strict
positivity). -/
theorem erratum3_spurious_boundary_root :
    (∀ i : Fin 5,
      0 ≤ (erratum3Weight 0 i : ℝ) * 2 + (erratum3Weight 1 i : ℝ) * (-1)) ∧
    (∏ i : Fin 5, ((erratum3Weight 0 i : ℝ) * 2 + (erratum3Weight 1 i : ℝ) * (-1)) ^
        (erratum3Weight 0 i * sumB erratum3Weight).toNat) =
      (∏ i : Fin 5, ((erratum3Weight 0 i : ℝ) * 2 + (erratum3Weight 1 i : ℝ) * (-1)) ^
        (erratum3Weight 1 i * sumA erratum3Weight).toNat) ∧
    ¬ IsInteriorWeightRoot erratum3Weight 2 (-1) ∧
    ¬ ∃ c : ℝ, 0 < c ∧
      (2 : ℝ) = c * (normalizedRoot erratum3Weight_isAdmissibleWeight).1 ∧
      (-1 : ℝ) = c * (normalizedRoot erratum3Weight_isAdmissibleWeight).2 := by
  have hzero4 :
      (erratum3Weight 0 4 : ℝ) * 2 + (erratum3Weight 1 4 : ℝ) * (-1) = 0 := by
    norm_num [erratum3Weight]
  have hexp1 : (erratum3Weight 0 4 * sumB erratum3Weight).toNat = 4 := by
    rw [erratum3Weight_sumB]; decide
  have hexp2 : (erratum3Weight 1 4 * sumA erratum3Weight).toNat = 10 := by
    rw [erratum3Weight_sumA]; decide
  refine ⟨fun i ↦ ?_, ?_, ?_, ?_⟩
  · fin_cases i <;> norm_num [erratum3Weight]
  · have hL : (∏ i : Fin 5, ((erratum3Weight 0 i : ℝ) * 2 + (erratum3Weight 1 i : ℝ) * (-1)) ^
        (erratum3Weight 0 i * sumB erratum3Weight).toNat) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ (4 : Fin 5)) (by rw [hzero4, hexp1]; norm_num)
    have hR : (∏ i : Fin 5, ((erratum3Weight 0 i : ℝ) * 2 + (erratum3Weight 1 i : ℝ) * (-1)) ^
        (erratum3Weight 1 i * sumA erratum3Weight).toNat) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ (4 : Fin 5)) (by rw [hzero4, hexp2]; norm_num)
    rw [hL, hR]
  · intro hroot
    have h4 := hroot.1 4
    linarith
  · rintro ⟨c, hc, hμ, hν⟩
    have hpos := growthProb_pos erratum3Weight_isAdmissibleWeight 4
    have heq : (erratum3Weight 0 4 : ℝ) * 2 + (erratum3Weight 1 4 : ℝ) * (-1) =
        c * growthProb erratum3Weight_isAdmissibleWeight 4 := by
      rw [hμ, hν, growthProb_def]; ring
    linarith [mul_pos hc hpos]

end BoundaryRootCounterexample

end Papers.arxiv_2310_20458
