module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ian Marquette, Junze Zhang, Yao-Zhong
   Zhang, "Infinite dimensional representations of cubic and quintic algebras and special
   functions", arXiv:2302.11945 (v1), https://arxiv.org/abs/2302.11945, DOI:
   https://doi.org/10.1140/epjp/s13360-023-04155-2. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Papers.arxiv_2302_11945.DarbouxTwo
public import Papers.arxiv_2302_11945.Quintic

import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import Papers.arxiv_2302_11945.QuinticPDEAlgebra

/-!
# Concrete Infinite-Dimensional Representation and Section 4 Errata for $\mathfrak{Q}(5)$

Constructs a concrete, non-vacuous infinite-dimensional representation `quinticRep` of the
universal quintic algebra $\mathfrak{Q}(5)$ (`QuinticAlgebra`) on `ℕ →₀ ℝ` via a 1D Weyl
realization of $\mathfrak{sl}_2$ (`weyl1d_to_sl2`), proves triangularity and linear
independence of the cyclic family `psiSeq (quinticRep ...) (Finsupp.single 0 1)`, instantiates
repaired Proposition 4.1 and Corollary 4.2 ($V_{m,n} = W$), and proves explicit
counterexamples to the Section 4 errata in `arXiv:2302.11945v1` (lines 760–814).

## Main declarations

* `quinticRep`, `quinticRep_H_apply`, `quinticRep_casimir_apply`, `quinticRep_Y₁_base`:
  concrete `ℕ →₀ ℝ` representation parametrized by `(c₀, c₁, c₂, α, s)` with `H = E • 1`
  (`E = c₀^2 * α * (α - 1)`), `casimir = E^3 • 1`, and base `Y₁`-eigenvector `single 0 1`.
* `quinticRep_psiSeq_coeff_gt`, `quinticRep_psiSeq_diag`,
  `quinticRep_psiSeq_linearIndependent`, `quinticRep_nonvacuity`: upper-triangularity and linear
  independence of `psiSeq`, plus full non-vacuity instantiation of `prop41_Y₁`,
  `prop41_Y₂_recurrence`, `prop41_Y₂_eq_add_span`, and `submodule_monomials_eq_cyclic`.
* `paperCasimir`, `erratum_paperCasimir_not_central`, `erratum_line810_814_commutators`,
  `erratum_line778_787_prop41_Y1`, `erratum_line781_794_prop41_Y2`: Section 4 errata witnesses.
-/

public section

namespace Papers.arxiv_2302_11945.Quintic

open Finset
open Papers.arxiv_2302_11945.DarbouxTwo

section ConcreteRep

private lemma weyl1d_to_sl2 {R : Type*} [Ring R] [Algebra ℝ R] {y₁ t : R}
    (hy₁t : y₁ * t - t * y₁ = 1) (α : ℝ) :
    let Y₁ := y₁
    let D := t * y₁ + α • (1 : R)
    let D₆ := t ^ 2 * y₁ + (2 * α) • t
    let C := (α * (α - 1)) • (1 : R)
    (Y₁ * D - D * Y₁ = Y₁) ∧ (Y₁ * D₆ - D₆ * Y₁ = (2 : ℝ) • D) ∧
      (D * D₆ - D₆ * D = D₆) ∧ (C = D ^ 2 - D₆ * Y₁ - D) := by
  have hy1t' : y₁ * t = t * y₁ + 1 := eq_add_of_sub_eq' hy₁t
  have hy1t2 : y₁ * t ^ 2 = t ^ 2 * y₁ + 2 * t := by
    calc y₁ * t ^ 2 = (y₁ * t) * t := by rw [sq, ← mul_assoc]
      _ = (t * y₁ + 1) * t := by rw [hy1t']
      _ = t * (y₁ * t) + t := by noncomm_ring
      _ = t * (t * y₁ + 1) + t := by rw [hy1t']
      _ = t ^ 2 * y₁ + 2 * t := by rw [sq]; noncomm_ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc y₁ * (t * y₁ + α • (1 : R)) - (t * y₁ + α • (1 : R)) * y₁
        = (y₁ * t) * y₁ - t * y₁ ^ 2 + (α • (y₁ * 1) - α • (1 * y₁)) := by
            simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc]; noncomm_ring
      _ = (t * y₁ + 1) * y₁ - t * y₁ ^ 2 := by rw [hy1t', mul_one, one_mul, sub_self, add_zero]
      _ = y₁ := by rw [sq]; noncomm_ring
  · calc y₁ * (t ^ 2 * y₁ + (2 * α) • t) - (t ^ 2 * y₁ + (2 * α) • t) * y₁
        = (y₁ * t ^ 2) * y₁ - t ^ 2 * y₁ ^ 2 + (2 * α) • (y₁ * t - t * y₁) := by
            simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_sub]
            noncomm_ring
      _ = (t ^ 2 * y₁ + 2 * t) * y₁ - t ^ 2 * y₁ ^ 2 + (2 * α) • 1 := by rw [hy1t2, hy₁t]
      _ = 2 * (t * y₁) + (2 * α) • (1 : R) := by rw [sq]; noncomm_ring
      _ = (2 : ℝ) • (t * y₁ + α • (1 : R)) := by
            rw [smul_add, smul_smul, show (2 : ℝ) • (t * y₁) = 2 * (t * y₁) by
              rw [two_smul, two_mul]]
  · calc (t * y₁ + α • (1 : R)) * (t ^ 2 * y₁ + (2 * α) • t) -
          (t ^ 2 * y₁ + (2 * α) • t) * (t * y₁ + α • (1 : R))
        = t * (y₁ * t ^ 2) * y₁ - t ^ 2 * (y₁ * t) * y₁ +
            (2 * α) • (t * (y₁ * t) - t * (t * y₁)) := by
            simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, one_mul, mul_one,
              smul_add, smul_smul]
            have hcomm : α * (2 * α) = (2 * α) * α := mul_comm _ _
            have h1 : t * y₁ * (t ^ 2 * y₁) = t * (y₁ * t ^ 2) * y₁ := by noncomm_ring
            have h2 : t ^ 2 * y₁ * (t * y₁) = t ^ 2 * (y₁ * t) * y₁ := by noncomm_ring
            have h3 : t * y₁ * t = t * (y₁ * t) := by noncomm_ring
            rw [h1, h2, h3, hcomm, smul_sub]
            abel
      _ = t * (t ^ 2 * y₁ + 2 * t) * y₁ - t ^ 2 * (t * y₁ + 1) * y₁ + (2 * α) • t := by
            rw [hy1t2, hy1t', show t * (t * y₁ + 1) - t * (t * y₁) = t by noncomm_ring]
      _ = t ^ 2 * y₁ + (2 * α) • t := by rw [sq]; noncomm_ring
  · have hD2 : (t * y₁ + α • (1 : R)) ^ 2 =
        t ^ 2 * y₁ ^ 2 + t * y₁ + (2 * α) • (t * y₁) + α ^ 2 • (1 : R) := by
      calc (t * y₁ + α • (1 : R)) ^ 2
          = t * (y₁ * t) * y₁ + (2 * α) • (t * y₁) + α ^ 2 • (1 : R) := by
              rw [sq, mul_add, add_mul, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul,
                smul_mul_assoc, mul_smul_comm, one_mul, smul_smul, ← sq, two_mul, add_smul]
              noncomm_ring
        _ = t * (t * y₁ + 1) * y₁ + (2 * α) • (t * y₁) + α ^ 2 • (1 : R) := by rw [hy1t']
        _ = t ^ 2 * y₁ ^ 2 + t * y₁ + (2 * α) • (t * y₁) + α ^ 2 • (1 : R) := by
              rw [sq, sq]; noncomm_ring
    have hD6Y1 : (t ^ 2 * y₁ + (2 * α) • t) * y₁ = t ^ 2 * y₁ ^ 2 + (2 * α) • (t * y₁) := by
      rw [add_mul, smul_mul_assoc, mul_assoc, ← sq]
    rw [hD2, hD6Y1]
    calc (α * (α - 1)) • (1 : R)
        = α ^ 2 • (1 : R) - α • (1 : R) := by rw [← sub_smul]; congr 1; ring
      _ = (t ^ 2 * y₁ ^ 2 + t * y₁ + (2 * α) • (t * y₁) + α ^ 2 • 1) -
            (t ^ 2 * y₁ ^ 2 + (2 * α) • (t * y₁)) - (t * y₁ + α • 1) := by abel

private noncomputable def repY₁ (s : ℝ) : Module.End ℝ (ℕ →₀ ℝ) := polyDiffT ℝ + s • 1

private noncomputable def repD (α s : ℝ) : Module.End ℝ (ℕ →₀ ℝ) := polyMulT ℝ * repY₁ s + α • 1

private noncomputable def repD₆ (α s : ℝ) : Module.End ℝ (ℕ →₀ ℝ) :=
  polyMulT ℝ ^ 2 * repY₁ s + (2 * α) • polyMulT ℝ

private noncomputable def repC (α : ℝ) : Module.End ℝ (ℕ →₀ ℝ) := (α * (α - 1)) • 1

private noncomputable def repH (c₀ α : ℝ) : Module.End ℝ (ℕ →₀ ℝ) := c₀ ^ 2 • repC α

private noncomputable def repK (c₀ c₁ α s : ℝ) : Module.End ℝ (ℕ →₀ ℝ) :=
  c₀ • (repD α s * repH c₀ α) + (c₁ / 2) • anticomm (repD α s) (repY₁ s ^ 2)

private noncomputable def repY₂ (c₀ c₁ c₂ α s : ℝ) : Module.End ℝ (ℕ →₀ ℝ) :=
  (c₀ / 2) • (repD₆ α s * repH c₀ α) + (c₁ / 4) • anticomm (repD₆ α s) (repY₁ s ^ 2) +
    (c₂ ^ 2 / (2 * c₁ ^ 2)) • (c₀ • (repH c₀ α * repY₁ s) + c₁ • repY₁ s ^ 3)

private lemma repY₁_mul_polyMulT_sub (s : ℝ) :
    repY₁ s * polyMulT ℝ - polyMulT ℝ * repY₁ s = 1 := by
  rw [repY₁, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
    ← polyDiffT_mul_polyMulT_sub ℝ]
  abel

private lemma rep_tuple_and_casimir {c₀ c₁ : ℝ} (hc₀ : c₀ ≠ 0) (hc₁ : c₁ ≠ 0) (c₂ α s : ℝ) :
    IsQuinticTuple c₀ c₁ (quinticParamR5 c₂) (quinticParamD1 c₀ c₁ c₂)
        (quinticParamD2 c₀ c₁ c₂) (repY₁ s) (repY₂ c₀ c₁ c₂ α s) (repK c₀ c₁ α s) (repH c₀ α) ∧
      (repK c₀ c₁ α s ^ 2 - c₁ • (repY₁ s ^ 3 * repY₂ c₀ c₁ c₂ α s +
          repY₂ c₀ c₁ c₂ α s * repY₁ s ^ 3) -
        c₀ • (repH c₀ α * (repY₁ s * repY₂ c₀ c₁ c₂ α s + repY₂ c₀ c₁ c₂ α s * repY₁ s)) +
        (quinticParamR5 c₂ / 3) • repY₁ s ^ 6 + (4 * c₁ ^ 2) • repY₁ s ^ 4 +
        (quinticParamD2 c₀ c₁ c₂ / 2) • (repH c₀ α * repY₁ s ^ 4) +
        (3 * c₀ * c₁) • (repH c₀ α * repY₁ s ^ 2) +
        quinticParamD1 c₀ c₁ c₂ • (repH c₀ α ^ 2 * repY₁ s ^ 2) = repH c₀ α ^ 3) := by
  obtain ⟨hsl1, hsl2, hsl3, hC⟩ := weyl1d_to_sl2 (repY₁_mul_polyMulT_sub s) α
  obtain ⟨hT, hCas⟩ := sl2_quinticTuple_and_casimir hsl1 hsl2 hsl3 hC (c₀ := c₀) (c₂ := c₂) hc₀ hc₁
  rw [← quinticParamR5_def c₂, ← quinticParamD1_def c₀ c₁ c₂, ← quinticParamD2_def c₀ c₁ c₂]
    at hT hCas
  exact ⟨hT, hCas⟩

/-- Concrete infinite-dimensional representation of `QuinticAlgebra` on `ℕ →₀ ℝ`, realized from
the 1D Weyl algebra `(polyDiffT + s • 1, polyMulT)` via $\mathfrak{sl}_2$. -/
noncomputable def quinticRep {c₀ c₁ : ℝ} (hc₀ : c₀ ≠ 0) (hc₁ : c₁ ≠ 0) (c₂ α s : ℝ) :
    QuinticAlgebra ℝ c₀ c₁ (quinticParamR5 c₂) (quinticParamD1 c₀ c₁ c₂)
        (quinticParamD2 c₀ c₁ c₂) →ₐ[ℝ] Module.End ℝ (ℕ →₀ ℝ) :=
  QuinticAlgebra.lift ⟨(repY₁ s, repY₂ c₀ c₁ c₂ α s, repK c₀ c₁ α s, repH c₀ α),
    (rep_tuple_and_casimir hc₀ hc₁ c₂ α s).1⟩

private lemma repH_eq_smul_one (c₀ α : ℝ) :
    repH c₀ α = (c₀ ^ 2 * α * (α - 1)) • (1 : Module.End ℝ (ℕ →₀ ℝ)) := by
  rw [repH, repC, smul_smul]; congr 1; ring

/-- In `quinticRep hc₀ hc₁ c₂ α s`, the central generator `H` acts as scalar
`c₀^2 * α * (α - 1)`. -/
@[simp]
theorem quinticRep_H_apply {c₀ c₁ : ℝ} (hc₀ : c₀ ≠ 0) (hc₁ : c₁ ≠ 0) (c₂ α s : ℝ)
    (v : ℕ →₀ ℝ) :
    quinticRep hc₀ hc₁ c₂ α s QuinticAlgebra.H v = (c₀ ^ 2 * α * (α - 1)) • v := by
  simp only [quinticRep, QuinticAlgebra.lift_H, repH_eq_smul_one, LinearMap.smul_apply,
    one_apply_eq_self]

/-- In `quinticRep hc₀ hc₁ c₂ α s`, `QuinticAlgebra.casimir` acts as the scalar `E^3`, where
`E = c₀^2 * α * (α - 1)`. -/
theorem quinticRep_casimir_apply {c₀ c₁ : ℝ} (hc₀ : c₀ ≠ 0) (hc₁ : c₁ ≠ 0) (c₂ α s : ℝ)
    (v : ℕ →₀ ℝ) :
    quinticRep hc₀ hc₁ c₂ α s QuinticAlgebra.casimir v =
      (c₀ ^ 2 * α * (α - 1)) ^ 3 • v := by
  have hcas : quinticRep hc₀ hc₁ c₂ α s QuinticAlgebra.casimir = repH c₀ α ^ 3 := by
    rw [QuinticAlgebra.casimir_def]
    simp only [quinticRep, map_sub, map_add, map_smul, map_mul, map_pow, QuinticAlgebra.lift_K,
      QuinticAlgebra.lift_Y₁, QuinticAlgebra.lift_Y₂, QuinticAlgebra.lift_H]
    exact (rep_tuple_and_casimir hc₀ hc₁ c₂ α s).2
  have hpow : repH c₀ α ^ 3 =
      ((c₀ ^ 2 * α * (α - 1)) ^ 3) • (1 : Module.End ℝ (ℕ →₀ ℝ)) := by
    simp only [repH_eq_smul_one, pow_three, smul_mul_assoc, mul_smul_comm, one_mul, smul_smul]
    congr 1; ring
  rw [hcas, hpow, LinearMap.smul_apply, one_apply_eq_self]

/-- The cyclic vector `Finsupp.single 0 1` is an eigenvector of `quinticRep ... Y₁` with
eigenvalue `s`. -/
theorem quinticRep_Y₁_base {c₀ c₁ : ℝ} (hc₀ : c₀ ≠ 0) (hc₁ : c₁ ≠ 0) (c₂ α s : ℝ) :
    quinticRep hc₀ hc₁ c₂ α s QuinticAlgebra.Y₁ (Finsupp.single 0 1) =
      s • Finsupp.single 0 1 := by
  simp only [quinticRep, QuinticAlgebra.lift_Y₁]
  rw [repY₁, LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self, polyDiffT_zero,
    zero_add]

private lemma repY₁_single (s : ℝ) (i : ℕ) :
    repY₁ s (Finsupp.single i 1) =
      s • Finsupp.single i 1 + (i : ℝ) • Finsupp.single (i - 1) 1 := by
  rw [repY₁, LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self]
  cases i with
  | zero => simp
  | succ k => simp [add_comm]

private lemma repD_single (α s : ℝ) (i : ℕ) :
    repD α s (Finsupp.single i 1) =
      s • Finsupp.single (i + 1) 1 + ((i : ℝ) + α) • Finsupp.single i 1 := by
  rw [repD, LinearMap.add_apply, mul_apply_eq_comp, LinearMap.smul_apply, one_apply_eq_self,
    repY₁_single, map_add, map_smul, map_smul, polyMulT_single]
  cases i with
  | zero => simp
  | succ k => simp [add_smul, add_assoc]

private lemma coeff_eq_sum_single (v : ℕ →₀ ℝ) (n : ℕ) (hv : ∀ j, n < j → v j = 0) :
    v = ∑ i ∈ range (n + 1), v i • Finsupp.single i 1 := by
  ext j
  simp only [Finset.sum_apply', Finsupp.coe_smul, Pi.smul_apply,
    smul_eq_mul, Finsupp.single_apply, mul_ite, mul_one, mul_zero]
  by_cases hj : j ≤ n
  · rw [Finset.sum_eq_single j (fun i _ hi ↦ by simp [hi]) (fun hmem ↦
      absurd (Finset.mem_range.mpr (by omega)) hmem)]
    simp
  · rw [hv j (by omega), Finset.sum_eq_zero]
    intro i hi; have := Finset.mem_range.mp hi; simp [show i ≠ j by omega]

private lemma repY₁_coeff_upper (s : ℝ) {v : ℕ →₀ ℝ} {n : ℕ} (hv : ∀ j, n < j → v j = 0) :
    (∀ j, n < j → (repY₁ s v) j = 0) ∧ (repY₁ s v) n = s * v n := by
  have heq := coeff_eq_sum_single v n hv
  have hmap : repY₁ s v = ∑ i ∈ range (n + 1),
      v i • (s • Finsupp.single i 1 + (i : ℝ) • Finsupp.single (i - 1) 1) := by
    conv_lhs => rw [heq, map_sum]
    exact sum_congr rfl fun i _ ↦ by rw [map_smul, repY₁_single]
  rw [hmap]
  constructor
  · intro j hj
    simp only [Finset.sum_apply', Finsupp.coe_smul, Finsupp.coe_add, Pi.smul_apply,
      Pi.add_apply, smul_eq_mul, Finsupp.single_apply]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hne1 : i ≠ j := by omega
    have hne2 : i - 1 ≠ j := by omega
    simp [hne1, hne2]
  · simp only [Finset.sum_apply', Finsupp.coe_smul, Finsupp.coe_add, Pi.smul_apply,
      Pi.add_apply, smul_eq_mul, Finsupp.single_apply]
    rw [Finset.sum_eq_single n]
    · have hne : ∀ k : ℕ, k + 1 - 1 ≠ k + 1 := fun k ↦ by omega
      cases n with
      | zero => simp [mul_comm]
      | succ k => simp [mul_comm]
    · intro i hi hne
      have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hne2 : i - 1 ≠ n := by omega
      simp [hne, hne2]
    · intro hmem; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hmem

private lemma repD_coeff_upper (α s : ℝ) {v : ℕ →₀ ℝ} {n : ℕ} (hv : ∀ j, n < j → v j = 0) :
    (∀ j, n + 1 < j → (repD α s v) j = 0) ∧ (repD α s v) (n + 1) = s * v n := by
  have heq := coeff_eq_sum_single v n hv
  have hmap : repD α s v = ∑ i ∈ range (n + 1),
      v i • (s • Finsupp.single (i + 1) 1 + ((i : ℝ) + α) • Finsupp.single i 1) := by
    conv_lhs => rw [heq, map_sum]
    exact sum_congr rfl fun i _ ↦ by rw [map_smul, repD_single]
  rw [hmap]
  constructor
  · intro j hj
    simp only [Finset.sum_apply', Finsupp.coe_smul, Finsupp.coe_add, Pi.smul_apply,
      Pi.add_apply, smul_eq_mul, Finsupp.single_apply]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hne1 : i + 1 ≠ j := by omega
    have hne2 : i ≠ j := by omega
    simp [hne1, hne2]
  · simp only [Finset.sum_apply', Finsupp.coe_smul, Finsupp.coe_add, Pi.smul_apply,
      Pi.add_apply, smul_eq_mul, Finsupp.single_apply]
    rw [Finset.sum_eq_single n]
    · split_ifs <;> first | omega | ring
    · intro i hi hne
      have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hne2 : i ≠ n + 1 := by omega
      simp [hne, hne2]
    · intro hmem; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hmem

private lemma repK_coeff_upper (c₀ c₁ α s : ℝ) {v : ℕ →₀ ℝ} {n : ℕ}
    (hv : ∀ j, n < j → v j = 0) :
    (∀ j, n + 1 < j → (repK c₀ c₁ α s v) j = 0) ∧
      (repK c₀ c₁ α s v) (n + 1) = (c₀ * (c₀ ^ 2 * α * (α - 1)) * s + c₁ * s ^ 3) * v n := by
  have hy1 := repY₁_coeff_upper s hv
  have hy2 := repY₁_coeff_upper s hy1.1
  have hD := repD_coeff_upper α s hv
  have hDy2 := repD_coeff_upper α s hy2.1
  have hy1D := repY₁_coeff_upper s hD.1
  have hy2D := repY₁_coeff_upper s hy1D.1
  have hDH : (repD α s * repH c₀ α) v = (c₀ ^ 2 * α * (α - 1)) • repD α s v := by
    rw [mul_apply_eq_comp, repH_eq_smul_one, LinearMap.smul_apply, one_apply_eq_self, map_smul]
  have hant : anticomm (repD α s) (repY₁ s ^ 2) v =
      repD α s (repY₁ s (repY₁ s v)) + repY₁ s (repY₁ s (repD α s v)) := by
    rw [anticomm_def, LinearMap.add_apply, sq, mul_apply_eq_comp, mul_apply_eq_comp,
      mul_apply_eq_comp, mul_apply_eq_comp]
  constructor
  · intro j hj
    rw [repK, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, hDH, hant]
    simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      hD.1 j hj, hDy2.1 j hj, hy2D.1 j hj]
    ring
  · rw [repK, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, hDH, hant]
    simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      hD.2, hDy2.2, hy2.2, hy1.2, hy2D.2, hy1D.2]
    ring

/-- Upper-triangularity of `psiSeq (quinticRep ...) (Finsupp.single 0 1)`: all coordinates above
`m` vanish. -/
theorem quinticRep_psiSeq_coeff_gt {c₀ c₁ : ℝ} (hc₀ : c₀ ≠ 0) (hc₁ : c₁ ≠ 0) (c₂ α s : ℝ)
    (m j : ℕ) (hj : m < j) :
    psiSeq (quinticRep hc₀ hc₁ c₂ α s) (Finsupp.single 0 1) m j = 0 := by
  induction m generalizing j with
  | zero =>
    rw [psiSeq_zero, Finsupp.single_eq_of_ne (by omega)]
  | succ m ih =>
    have hK : psiSeq (quinticRep hc₀ hc₁ c₂ α s) (Finsupp.single 0 1) (m + 1) =
        repK c₀ c₁ α s (psiSeq (quinticRep hc₀ hc₁ c₂ α s) (Finsupp.single 0 1) m) := by
      rw [← psiSeq_K]; simp only [quinticRep, QuinticAlgebra.lift_K]
    rw [hK]
    exact (repK_coeff_upper c₀ c₁ α s (fun k hk ↦ ih k hk)).1 j hj

/-- Diagonal coefficient of `psiSeq (quinticRep ...) (Finsupp.single 0 1)`: the `m`-th coordinate
of the `m`-th cyclic vector is `(c₀ * E * s + c₁ * s ^ 3) ^ m`, where `E = c₀^2 * α * (α - 1)`. -/
theorem quinticRep_psiSeq_diag {c₀ c₁ : ℝ} (hc₀ : c₀ ≠ 0) (hc₁ : c₁ ≠ 0) (c₂ α s : ℝ)
    (m : ℕ) :
    psiSeq (quinticRep hc₀ hc₁ c₂ α s) (Finsupp.single 0 1) m m =
      (c₀ * (c₀ ^ 2 * α * (α - 1)) * s + c₁ * s ^ 3) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hK : psiSeq (quinticRep hc₀ hc₁ c₂ α s) (Finsupp.single 0 1) (m + 1) =
        repK c₀ c₁ α s (psiSeq (quinticRep hc₀ hc₁ c₂ α s) (Finsupp.single 0 1) m) := by
      rw [← psiSeq_K]; simp only [quinticRep, QuinticAlgebra.lift_K]
    rw [hK, (repK_coeff_upper c₀ c₁ α s (fun k hk ↦
      quinticRep_psiSeq_coeff_gt hc₀ hc₁ c₂ α s m k hk)).2, ih, ← pow_succ']

/-- Whenever `c₀ * (c₀^2 * α * (α - 1)) * s + c₁ * s^3 ≠ 0`, the cyclic vectors
`psiSeq (quinticRep hc₀ hc₁ c₂ α s) (Finsupp.single 0 1) m` (`m ∈ ℕ`) are linearly independent over
`ℝ`, proving that `quinticRep` is genuinely infinite-dimensional. -/
theorem quinticRep_psiSeq_linearIndependent {c₀ c₁ : ℝ} (hc₀ : c₀ ≠ 0) (hc₁ : c₁ ≠ 0)
    (c₂ α s : ℝ) (hγ : c₀ * (c₀ ^ 2 * α * (α - 1)) * s + c₁ * s ^ 3 ≠ 0) :
    LinearIndependent ℝ (psiSeq (quinticRep hc₀ hc₁ c₂ α s) (Finsupp.single 0 1)) := by
  rw [linearIndependent_iff']
  intro t g hg i hit
  by_contra hgi
  let t' : Finset ℕ := t.filter fun k ↦ g k ≠ 0
  have ht' : t'.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨hit, hgi⟩⟩
  let m : ℕ := t'.max' ht'
  have hm_mem : m ∈ t' := Finset.max'_mem t' ht'
  have hm_ne : g m ≠ 0 := (Finset.mem_filter.mp hm_mem).2
  have hm_t : m ∈ t := (Finset.mem_filter.mp hm_mem).1
  have heval := congrArg (fun f : ℕ →₀ ℝ ↦ f m) hg
  rw [Finset.sum_apply', Finsupp.coe_zero, Pi.zero_apply] at heval
  have hsum : ∑ k ∈ t, (g k • psiSeq (quinticRep hc₀ hc₁ c₂ α s) (Finsupp.single 0 1) k) m =
      g m * (c₀ * (c₀ ^ 2 * α * (α - 1)) * s + c₁ * s ^ 3) ^ m := by
    rw [Finset.sum_eq_single m]
    · simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
        quinticRep_psiSeq_diag hc₀ hc₁ c₂ α s m]
    · intro k hkt hkm
      simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
      by_cases hgk : g k = 0
      · simp [hgk]
      · have hle : k ≤ m := Finset.le_max' t' k (Finset.mem_filter.mpr ⟨hkt, hgk⟩)
        have hlt : k < m := lt_of_le_of_ne hle hkm
        rw [quinticRep_psiSeq_coeff_gt hc₀ hc₁ c₂ α s k m hlt, mul_zero]
    · intro hnot; exact absurd hm_t hnot
  rw [hsum] at heval
  exact (mul_ne_zero hm_ne (pow_ne_zero m hγ)) heval

/-- Non-vacuity witness at `(c₀ = 1, c₁ = 1, c₂ = 1, α = 2, s = 2)` (`E = 2`, `CV = 8`,
`γ = 12 ≠ 0`): `quinticRep` satisfies every hypothesis of `prop41_Y₁`, `prop41_Y₂_recurrence`,
`prop41_Y₂_eq_add_span`, and `submodule_monomials_eq_cyclic` simultaneously, and yields an
infinite-dimensional linearly independent cyclic family. -/
theorem quinticRep_nonvacuity :
    let hc₀ : (1 : ℝ) ≠ 0 := by norm_num
    let hc₁ : (1 : ℝ) ≠ 0 := by norm_num
    let ρ := quinticRep hc₀ hc₁ 1 2 2
    let Ψ : ℕ →₀ ℝ := Finsupp.single 0 1
    Ψ ≠ 0 ∧
      LinearIndependent ℝ (psiSeq ρ Ψ) ∧
      monomialSpan ρ Ψ = cyclicSpan ρ Ψ ∧
      (∀ m : ℕ, ρ QuinticAlgebra.Y₁ (psiSeq ρ Ψ m) =
        (2 : ℝ) • psiSeq ρ Ψ m - ∑ l ∈ range m, prop41C (1 : ℝ) 1 2 2 m l • psiSeq ρ Ψ l) ∧
      (∀ m : ℕ,
        ∃ w ∈ Submodule.span ℝ {v | ∃ j ≤ m + 1, v = psiSeq ρ Ψ j},
          ρ QuinticAlgebra.Y₂ (psiSeq ρ Ψ m) =
            (2 * ((1 : ℝ) * 2 * 2 + 1 * 2 ^ 3))⁻¹ • psiSeq ρ Ψ (m + 2) + w) := by
  intro hc₀ hc₁ ρ Ψ
  have hH : ρ QuinticAlgebra.H Ψ = (2 : ℝ) • Ψ := by
    rw [quinticRep_H_apply]; norm_num
  have hY₁ : ρ QuinticAlgebra.Y₁ Ψ = (2 : ℝ) • Ψ := quinticRep_Y₁_base hc₀ hc₁ 1 2 2
  have hC : ρ QuinticAlgebra.casimir Ψ = (8 : ℝ) • Ψ := by
    rw [quinticRep_casimir_apply]; norm_num
  have hγ : (1 : ℝ) * ((1 : ℝ) ^ 2 * 2 * (2 - 1)) * 2 + 1 * 2 ^ 3 ≠ 0 := by norm_num
  have hρ : (1 : ℝ) * 2 * 2 + 1 * 2 ^ 3 ≠ 0 := by norm_num
  refine ⟨by simp [Ψ], quinticRep_psiSeq_linearIndependent hc₀ hc₁ 1 2 2 hγ,
    submodule_monomials_eq_cyclic ρ (by norm_num) (by norm_num) hH hY₁ hC hρ,
    fun m ↦ prop41_Y₁ ρ hH hY₁ m,
    fun m ↦ prop41_Y₂_eq_add_span ρ (by norm_num) (by norm_num) hH hY₁ hC hρ m⟩

end ConcreteRep

section Errata

open QuinticAlgebra

/-- The literal Casimir expression `C_{(5)}` printed in Section 4 (lines 760–763 of
`arXiv:2302.11945v1`), over `[Field k]`. -/
def paperCasimir {k : Type*} [Field k] {c₀ c₁ : k} (c₂ : k) :
    QuinticAlgebra k c₀ c₁ (quinticParamR5 c₂) (quinticParamD1 c₀ c₁ c₂)
      (quinticParamD2 c₀ c₁ c₂) :=
  K ^ 2 - c₁ • (Y₁ ^ 3 * Y₂ + Y₂ * Y₁ ^ 3) - c₀ • (H * (Y₁ * Y₂ + Y₂ * Y₁)) + c₂ ^ 2 • Y₁ ^ 6 +
    (1 / 2 : k) • ((7 / 2 * c₁ ^ 2) • Y₁ ^ 4 - quinticParamD2 c₀ c₁ c₂ • (H * Y₁ ^ 4) +
      (3 * c₁ * c₀) • (H * Y₁ ^ 4)) +
    (3 * c₀ * c₁) • (H * Y₁ ^ 2) - quinticParamD1 c₀ c₁ c₂ • (H ^ 2 * Y₁ ^ 2)

theorem paperCasimir_def {k : Type*} [Field k] {c₀ c₁ : k} (c₂ : k) :
    (paperCasimir c₂ : QuinticAlgebra k c₀ c₁ (quinticParamR5 c₂) (quinticParamD1 c₀ c₁ c₂)
        (quinticParamD2 c₀ c₁ c₂)) =
      K ^ 2 - c₁ • (Y₁ ^ 3 * Y₂ + Y₂ * Y₁ ^ 3) - c₀ • (H * (Y₁ * Y₂ + Y₂ * Y₁)) + c₂ ^ 2 • Y₁ ^ 6 +
        (1 / 2 : k) • ((7 / 2 * c₁ ^ 2) • Y₁ ^ 4 - quinticParamD2 c₀ c₁ c₂ • (H * Y₁ ^ 4) +
          (3 * c₁ * c₀) • (H * Y₁ ^ 4)) +
        (3 * c₀ * c₁) • (H * Y₁ ^ 2) - quinticParamD1 c₀ c₁ c₂ • (H ^ 2 * Y₁ ^ 2) := by
  rfl

/-- Erratum (Section 4, lines 760–763): the printed Casimir expression `paperCasimir 1` fails to
commute with `Y₂` in `quinticRep` at `(c₀ = 1, c₁ = 1, c₂ = 1, α = 0, s = 1)`, hence does not
belong to `Subalgebra.center ℝ`. -/
theorem erratum_paperCasimir_not_central :
    let hc₀ : (1 : ℝ) ≠ 0 := by norm_num
    let hc₁ : (1 : ℝ) ≠ 0 := by norm_num
    let ρ := quinticRep hc₀ hc₁ 1 0 1
    ρ Y₂ * ρ (paperCasimir 1) ≠ ρ (paperCasimir 1) * ρ Y₂ ∧
      (paperCasimir (1 : ℝ) : QuinticAlgebra ℝ 1 1 (quinticParamR5 1) (quinticParamD1 1 1 1)
          (quinticParamD2 1 1 1)) ∉
        Subalgebra.center ℝ (QuinticAlgebra ℝ 1 1 (quinticParamR5 1) (quinticParamD1 1 1 1)
          (quinticParamD2 1 1 1)) := by
  intro hc₀ hc₁ ρ
  have hH0 : ρ H = 0 := LinearMap.ext fun v ↦ by rw [quinticRep_H_apply]; simp
  have hdiff : (paperCasimir (1 : ℝ) : QuinticAlgebra ℝ 1 1 (quinticParamR5 1)
      (quinticParamD1 1 1 1) (quinticParamD2 1 1 1)) =
      casimir - (9 / 4 : ℝ) • Y₁ ^ 4 + (3 / 2 : ℝ) • (H * Y₁ ^ 4) -
        quinticParamD2 (1 : ℝ) 1 1 • (H * Y₁ ^ 4) -
        (2 * quinticParamD1 (1 : ℝ) 1 1) • (H ^ 2 * Y₁ ^ 2) := by
    rw [paperCasimir_def, casimir_def, quinticParamR5_def]
    simp only [one_pow, mul_one, one_smul, smul_add, smul_sub, smul_smul]
    rw [show (3 / 3 : ℝ) = 1 by norm_num, one_smul]
    module
  have hcomm_Y4 : ρ Y₂ * ρ (paperCasimir 1) - ρ (paperCasimir 1) * ρ Y₂ =
      -(9 / 4 : ℝ) • (ρ Y₂ * ρ Y₁ ^ 4 - ρ Y₁ ^ 4 * ρ Y₂) := by
    have hcas_comm : ρ Y₂ * ρ casimir = ρ casimir * ρ Y₂ := by
      rw [← map_mul, ← map_mul]
      exact congrArg ρ (Subalgebra.mem_center_iff.mp (casimir_mem_center (k := ℝ) (by norm_num)
        (by norm_num)) Y₂)
    have hρC : ρ (paperCasimir 1) = ρ casimir - (9 / 4 : ℝ) • ρ Y₁ ^ 4 := by
      rw [hdiff]
      simp only [map_sub, map_add, map_smul, map_mul, map_pow, hH0, zero_mul, zero_pow two_ne_zero,
        smul_zero, sub_zero, add_zero]
    rw [hρC, mul_sub, sub_mul, hcas_comm, mul_smul_comm, smul_mul_assoc, sub_sub_sub_comm,
      sub_self, zero_sub, ← smul_sub, neg_smul]
  have hY1_s0 : ρ Y₁ (Finsupp.single 0 1) = Finsupp.single 0 1 := by
    simpa using quinticRep_Y₁_base hc₀ hc₁ 1 0 1
  have hY1_s1 : ρ Y₁ (Finsupp.single 1 1) = Finsupp.single 0 1 + Finsupp.single 1 1 := by
    have h := repY₁_single 1 1
    simpa [ρ, quinticRep, add_comm] using h
  have hY1_s2 : ρ Y₁ (Finsupp.single 2 1) = (2 : ℝ) • Finsupp.single 1 1 + Finsupp.single 2 1 := by
    have h := repY₁_single 1 2
    simpa [ρ, quinticRep, add_comm] using h
  have hY2_0 : ρ Y₂ (Finsupp.single 0 1) =
      Finsupp.single 0 1 + Finsupp.single 1 1 + (1 / 2 : ℝ) • Finsupp.single 2 1 := by
    have hrepY1_0 : repY₁ 1 (Finsupp.single 0 1) = Finsupp.single 0 1 := by
      simpa using repY₁_single 1 0
    have hrepY1_1 : repY₁ 1 (Finsupp.single 1 1) = Finsupp.single 0 1 + Finsupp.single 1 1 := by
      simpa [add_comm] using repY₁_single 1 1
    have hrepY1_2 : repY₁ 1 (Finsupp.single 2 1) =
        (2 : ℝ) • Finsupp.single 1 1 + Finsupp.single 2 1 := by
      simpa [add_comm] using repY₁_single 1 2
    have hD60 : repD₆ 0 1 (Finsupp.single 0 1) = Finsupp.single 2 1 := by
      rw [repD₆, mul_zero, zero_smul, add_zero, mul_apply_eq_comp, hrepY1_0, sq, mul_apply_eq_comp,
        polyMulT_single, polyMulT_single]
    have hD6_y20 : repD₆ 0 1 ((repY₁ 1 ^ 2) (Finsupp.single 0 1)) = Finsupp.single 2 1 := by
      have hy : (repY₁ 1 ^ 2) (Finsupp.single 0 1) = Finsupp.single 0 1 := by
        rw [sq, mul_apply_eq_comp, hrepY1_0, hrepY1_0]
      rw [hy, hD60]
    have hy2_2 : (repY₁ 1 ^ 2) (Finsupp.single 2 1) =
        (2 : ℝ) • Finsupp.single 0 1 + (4 : ℝ) • Finsupp.single 1 1 + Finsupp.single 2 1 := by
      rw [sq, mul_apply_eq_comp, hrepY1_2, map_add, map_smul, hrepY1_1, hrepY1_2]
      module
    have hy3_0 : (repY₁ 1 ^ 3) (Finsupp.single 0 1) = Finsupp.single 0 1 := by
      rw [pow_three, mul_apply_eq_comp, mul_apply_eq_comp, hrepY1_0, hrepY1_0, hrepY1_0]
    have hrepH0 : repH 1 0 = 0 := by rw [repH_eq_smul_one]; simp
    have hY2_raw : ρ Y₂ = (1 / 4 : ℝ) • anticomm (repD₆ 0 1) (repY₁ 1 ^ 2) +
        (1 / 2 : ℝ) • repY₁ 1 ^ 3 := by
      simp only [ρ, quinticRep, lift_Y₂, repY₂, hrepH0, mul_zero, zero_mul, smul_zero, zero_add,
        one_pow, mul_one, one_smul]
    rw [hY2_raw, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
      anticomm_def, LinearMap.add_apply, mul_apply_eq_comp, mul_apply_eq_comp, hD6_y20, hD60,
      hy2_2, hy3_0]
    module
  have hY14_s0 : (ρ Y₁ ^ 4) (Finsupp.single 0 1) = Finsupp.single 0 1 := by
    rw [pow_succ', mul_apply_eq_comp, pow_three, mul_apply_eq_comp, mul_apply_eq_comp,
      hY1_s0, hY1_s0, hY1_s0, hY1_s0]
  have hY14_s1 : (ρ Y₁ ^ 4) (Finsupp.single 1 1) =
      (4 : ℝ) • Finsupp.single 0 1 + Finsupp.single 1 1 := by
    have h2 : (ρ Y₁ ^ 2) (Finsupp.single 1 1) =
        (2 : ℝ) • Finsupp.single 0 1 + Finsupp.single 1 1 := by
      rw [sq, mul_apply_eq_comp, hY1_s1, map_add, hY1_s0, hY1_s1]; module
    have h3 : (ρ Y₁ ^ 3) (Finsupp.single 1 1) =
        (3 : ℝ) • Finsupp.single 0 1 + Finsupp.single 1 1 := by
      rw [pow_succ', mul_apply_eq_comp, h2, map_add, map_smul, hY1_s0, hY1_s1]; module
    rw [pow_succ', mul_apply_eq_comp, h3, map_add, map_smul, hY1_s0, hY1_s1]; module
  have hY14_s2 : (ρ Y₁ ^ 4) (Finsupp.single 2 1) =
      (12 : ℝ) • Finsupp.single 0 1 + (8 : ℝ) • Finsupp.single 1 1 + Finsupp.single 2 1 := by
    have h2 : (ρ Y₁ ^ 2) (Finsupp.single 2 1) =
        (2 : ℝ) • Finsupp.single 0 1 + (4 : ℝ) • Finsupp.single 1 1 + Finsupp.single 2 1 := by
      rw [sq, mul_apply_eq_comp, hY1_s2, map_add, map_smul, hY1_s1, hY1_s2]; module
    have h3 : (ρ Y₁ ^ 3) (Finsupp.single 2 1) =
        (6 : ℝ) • Finsupp.single 0 1 + (6 : ℝ) • Finsupp.single 1 1 + Finsupp.single 2 1 := by
      rw [pow_succ', mul_apply_eq_comp, h2, map_add, map_add, map_smul, map_smul, hY1_s0, hY1_s1,
        hY1_s2]
      module
    rw [pow_succ', mul_apply_eq_comp, h3, map_add, map_add, map_smul, map_smul, hY1_s0, hY1_s1,
      hY1_s2]
    module
  have hne : ρ Y₂ * ρ (paperCasimir 1) ≠ ρ (paperCasimir 1) * ρ Y₂ := fun heq ↦ by
    have hzero : (ρ Y₂ * ρ (paperCasimir 1) - ρ (paperCasimir 1) * ρ Y₂)
        (Finsupp.single 0 1) 1 = 0 := by
      rw [heq, sub_self, LinearMap.zero_apply, Finsupp.coe_zero, Pi.zero_apply]
    rw [hcomm_Y4, LinearMap.smul_apply, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp,
      hY14_s0, hY2_0, map_add, map_add, map_smul, hY14_s0, hY14_s1, hY14_s2] at hzero
    have hne10 : (1 : ℕ) ≠ 0 := by decide
    have hne12 : (1 : ℕ) ≠ 2 := by decide
    simp only [Finsupp.coe_smul, Finsupp.coe_sub, Finsupp.coe_add, Pi.smul_apply, Pi.sub_apply,
      Pi.add_apply, smul_eq_mul, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne10,
      Finsupp.single_eq_of_ne hne12] at hzero
    norm_num at hzero
  refine ⟨hne, fun hmem ↦ hne ?_⟩
  have h1 := congrArg ρ (Subalgebra.mem_center_iff.mp hmem Y₂)
  simpa [map_mul] using h1

/-- Literal coefficient `Υ_ℓ` from eq. `\eqref{upsilon}` (line 787 of `arXiv:2302.11945v1`). -/
def paperUpsilon {k : Type*} [CommRing k] (c₀ c₁ E s : k) (m l : ℕ) : k :=
  (-1 : k) ^ m *
    (∑ j ∈ range (m - l + 1), ((m.choose j * j.choose l : ℕ) : k)) *
    (∑ t ∈ range (m - l + 1), (c₀ * E) ^ (m - l - t) * c₁ ^ t * s ^ (2 * t + 1))

theorem paperUpsilon_def {k : Type*} [CommRing k] (c₀ c₁ E s : k) (m l : ℕ) :
    paperUpsilon c₀ c₁ E s m l =
      (-1 : k) ^ m * (∑ j ∈ range (m - l + 1), ((m.choose j * j.choose l : ℕ) : k)) *
        (∑ t ∈ range (m - l + 1), (c₀ * E) ^ (m - l - t) * c₁ ^ t * s ^ (2 * t + 1)) := by
  rfl

/-- Erratum (Section 4, lines 810 & 814):
1. `\eqref{eq:gn}` (line 810) writes `λ^n` instead of `(√λ)^n`, failing at `(c₀=1, c₁=1, c₂=1,
   E=0, s=2, λ=4, n=1)` (`8 ≠ 64`).
2. `\eqref{eq:nn}` (line 814) omits the `(2k + 1)` differentiation factors from `ad_K^p(Y₁)`,
   failing at `p = 2` for `(c₀=1, c₁=1, E=0, s=1)` (`3 ≠ 1`) and `(c₀=1, c₁=1, E=2, s=1)`
   (`15 ≠ 7` and `15 ≠ 5`). -/
theorem erratum_line810_814_commutators :
    (let hc₀ : (1 : ℝ) ≠ 0 := by norm_num
     let hc₁ : (1 : ℝ) ≠ 0 := by norm_num
     let ρ := quinticRep hc₀ hc₁ 1 0 2
     comm (ρ Y₁ ^ 1) (ρ K) (Finsupp.single 0 1) ≠
       ((1 : ℝ) * ((1 : ℝ) * 0 * (4 : ℝ) ^ 1 + 1 * (4 : ℝ) ^ (1 + 2))) • Finsupp.single 0 1) ∧
    (let hc₀ : (1 : ℝ) ≠ 0 := by norm_num
     let hc₁ : (1 : ℝ) ≠ 0 := by norm_num
     let ρ₁ := quinticRep hc₀ hc₁ 1 0 1
     let ρ₂ := quinticRep hc₀ hc₁ 1 2 1
     adIter (ρ₁ K) 2 (ρ₁ Y₁) (Finsupp.single 0 1) ≠
       (-1 : ℝ) ^ 2 • (((1 : ℝ) • ρ₁ H) ^ 2 * ρ₁ Y₁ +
         ((1 : ℝ) • ρ₁ H) * (1 : ℝ) • ρ₁ Y₁ ^ 3 + (1 : ℝ) ^ 2 • ρ₁ Y₁ ^ 5)
         (Finsupp.single 0 1) ∧
       adIter (ρ₂ K) 2 (ρ₂ Y₁) (Finsupp.single 0 1) ≠
         (-1 : ℝ) ^ 2 • (((1 : ℝ) • ρ₂ H) ^ 2 * ρ₂ Y₁ +
           ((1 : ℝ) • ρ₂ H) * (1 : ℝ) • ρ₂ Y₁ ^ 3 + (1 : ℝ) ^ 2 • ρ₂ Y₁ ^ 5)
           (Finsupp.single 0 1) ∧
       adIter (ρ₂ K) 2 (ρ₂ Y₁) (Finsupp.single 0 1) ≠
         (-1 : ℝ) ^ 2 • (((1 : ℝ) • ρ₂ H) ^ 2 * ρ₂ Y₁ + (1 : ℝ) ^ 2 • ρ₂ Y₁ ^ 5)
           (Finsupp.single 0 1)) := by
  have had2 : ∀ (E s : ℝ) (ρ : QuinticAlgebra ℝ 1 1 (quinticParamR5 1) (quinticParamD1 1 1 1)
      (quinticParamD2 1 1 1) →ₐ[ℝ] Module.End ℝ (ℕ →₀ ℝ)),
      ρ H (Finsupp.single 0 1) = E • Finsupp.single 0 1 →
      ρ Y₁ (Finsupp.single 0 1) = s • Finsupp.single 0 1 →
      adIter (ρ K) 2 (ρ Y₁) (Finsupp.single 0 1) =
        (E ^ 2 * s + 4 * E * s ^ 3 + 3 * s ^ 5) • Finsupp.single 0 1 := by
    intro E s ρ hH hY1
    rw [adIter_K_Y₁_on_eigenspace ρ hH 2]
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
    have hp1 : polyDerive (quinticPoly (1 : ℝ) 1 E) Polynomial.X =
        -(Polynomial.C E * Polynomial.X + Polynomial.C 1 * Polynomial.X ^ 3) := by
      simp [polyDerive_apply, quinticPoly_def]
    have hp2 : polyDerive (quinticPoly (1 : ℝ) 1 E)
        (-(Polynomial.C E * Polynomial.X + Polynomial.C 1 * Polynomial.X ^ 3)) =
        Polynomial.C (E ^ 2) * Polynomial.X + Polynomial.C (4 * E) * Polynomial.X ^ 3 +
          Polynomial.C 3 * Polynomial.X ^ 5 := by
      rw [polyDerive_apply, quinticPoly_def]
      simp only [Polynomial.derivative_neg, Polynomial.derivative_add, Polynomial.derivative_mul,
        Polynomial.derivative_C, Polynomial.derivative_X, Polynomial.derivative_pow, zero_mul,
        zero_add, mul_one]
      simp only [Polynomial.C_1, Nat.cast_ofNat, Polynomial.C_mul, Polynomial.C_pow,
        Polynomial.C_ofNat]
      ring
    rw [hp1, hp2, aeval_apply_of_eigenvector hY1]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_pow]
  refine ⟨?_, ?_⟩
  · intro hc₀ hc₁ ρ h
    have hY1 : ρ Y₁ (Finsupp.single 0 1) = (2 : ℝ) • Finsupp.single 0 1 :=
      quinticRep_Y₁_base hc₀ hc₁ 1 0 2
    have hY1_3 : (ρ Y₁ ^ 3) (Finsupp.single 0 1) = (8 : ℝ) • Finsupp.single 0 1 := by
      simp only [pow_three, mul_apply_eq_comp, hY1, map_smul, smul_smul]
      congr 1; norm_num
    have hcomm : comm (ρ Y₁ ^ 1) (ρ K) (Finsupp.single 0 1) = (8 : ℝ) • Finsupp.single 0 1 := by
      rw [pow_one, comm_def, ← map_mul, ← map_mul, ← map_sub, Y₁_mul_K_sub,
        map_add, map_smul, map_smul, map_pow, map_mul, LinearMap.add_apply, LinearMap.smul_apply,
        LinearMap.smul_apply, one_smul, one_smul, mul_apply_eq_comp, hY1, map_smul,
        quinticRep_H_apply, hY1_3]
      simp
    rw [hcomm] at h
    have h0 := congrArg (fun f : ℕ →₀ ℝ ↦ f 0) h
    simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finsupp.single_eq_same] at h0
    norm_num at h0
  · intro hc₀ hc₁ ρ₁ ρ₂
    have hpowY1 : ∀ (ρ : QuinticAlgebra ℝ 1 1 (quinticParamR5 1) (quinticParamD1 1 1 1)
          (quinticParamD2 1 1 1) →ₐ[ℝ] Module.End ℝ (ℕ →₀ ℝ)),
        ρ Y₁ (Finsupp.single 0 1) = (1 : ℝ) • Finsupp.single 0 1 →
        ∀ n : ℕ, (ρ Y₁ ^ n) (Finsupp.single 0 1) = Finsupp.single 0 1 := by
      intro ρ h n
      induction n with
      | zero => simp
      | succ n ih => simp [pow_succ, mul_apply_eq_comp, ih, h]
    have hH2_eq : ρ₂ H (Finsupp.single 0 1) = (2 : ℝ) • Finsupp.single 0 1 := by
      rw [quinticRep_H_apply]; norm_num
    have hH2_sq : (ρ₂ H ^ 2) (Finsupp.single 0 1) = (4 : ℝ) • Finsupp.single 0 1 := by
      rw [sq, mul_apply_eq_comp, hH2_eq, map_smul, hH2_eq, smul_smul]; norm_num
    refine ⟨?_, ?_, ?_⟩
    · intro h
      have hH : ρ₁ H (Finsupp.single 0 1) = (0 : ℝ) • Finsupp.single 0 1 := by
        rw [quinticRep_H_apply]; norm_num
      have hH0 : ρ₁ H (Finsupp.single 0 1) = 0 := by rw [hH, zero_smul]
      have hY1 : ρ₁ Y₁ (Finsupp.single 0 1) = (1 : ℝ) • Finsupp.single 0 1 :=
        quinticRep_Y₁_base hc₀ hc₁ 1 0 1
      have hHY : (ρ₁ H ^ 2 * ρ₁ Y₁) (Finsupp.single 0 1) = 0 := by
        rw [mul_apply_eq_comp, hY1, one_smul, pow_two, mul_apply_eq_comp, hH0, map_zero]
      have hHY3 : (ρ₁ H * ρ₁ Y₁ ^ 3) (Finsupp.single 0 1) = 0 := by
        rw [mul_apply_eq_comp, hpowY1 ρ₁ hY1, hH0]
      have hL := had2 0 1 ρ₁ hH hY1
      rw [hL] at h
      simp only [one_smul, one_pow] at h
      rw [LinearMap.add_apply, LinearMap.add_apply, hHY, hHY3,
        hpowY1 ρ₁ hY1, zero_add, zero_add] at h
      have h0 := congrArg (fun f : ℕ →₀ ℝ ↦ f 0) h
      simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finsupp.single_eq_same] at h0
      norm_num at h0
    · intro h
      have hY1 : ρ₂ Y₁ (Finsupp.single 0 1) = (1 : ℝ) • Finsupp.single 0 1 :=
        quinticRep_Y₁_base hc₀ hc₁ 1 2 1
      have hHY : (ρ₂ H ^ 2 * ρ₂ Y₁) (Finsupp.single 0 1) = (4 : ℝ) • Finsupp.single 0 1 := by
        rw [mul_apply_eq_comp, hY1, one_smul, hH2_sq]
      have hHY3 : (ρ₂ H * ρ₂ Y₁ ^ 3) (Finsupp.single 0 1) = (2 : ℝ) • Finsupp.single 0 1 := by
        rw [mul_apply_eq_comp, hpowY1 ρ₂ hY1, hH2_eq]
      have hL := had2 2 1 ρ₂ hH2_eq hY1
      rw [hL] at h
      simp only [one_smul, one_pow] at h
      rw [LinearMap.add_apply, LinearMap.add_apply, hHY, hHY3,
        hpowY1 ρ₂ hY1] at h
      have h0 := congrArg (fun f : ℕ →₀ ℝ ↦ f 0) h
      simp at h0; norm_num at h0
    · intro h
      have hY1 : ρ₂ Y₁ (Finsupp.single 0 1) = (1 : ℝ) • Finsupp.single 0 1 :=
        quinticRep_Y₁_base hc₀ hc₁ 1 2 1
      have hHY : (ρ₂ H ^ 2 * ρ₂ Y₁) (Finsupp.single 0 1) = (4 : ℝ) • Finsupp.single 0 1 := by
        rw [mul_apply_eq_comp, hY1, one_smul, hH2_sq]
      have hL := had2 2 1 ρ₂ hH2_eq hY1
      rw [hL] at h
      simp only [one_smul, one_pow] at h
      rw [LinearMap.add_apply, hHY, hpowY1 ρ₂ hY1] at h
      have h0 := congrArg (fun f : ℕ →₀ ℝ ↦ f 0) h
      simp at h0; norm_num at h0

/-- Erratum (Section 4, Proposition 4.1 lines 778 & 787):
`paperUpsilon` from `\eqref{upsilon}` evaluates to `-6` instead of `prop41C = -3` at `(c₀=1,
c₁=1, E=2, s=1, m=1, ℓ=0)`, and line 778 disagrees with `ρ Y₁ (psiSeq ρ Ψ 1)` in
`quinticRep`. -/
theorem erratum_line778_787_prop41_Y1 :
    paperUpsilon (1 : ℝ) 1 2 1 1 0 = -6 ∧
      prop41C (1 : ℝ) 1 2 1 1 0 = -3 ∧
      paperUpsilon (1 : ℝ) 1 2 1 1 0 ≠ prop41C (1 : ℝ) 1 2 1 1 0 ∧
      (let hc₀ : (1 : ℝ) ≠ 0 := by norm_num
       let hc₁ : (1 : ℝ) ≠ 0 := by norm_num
       let ρ := quinticRep hc₀ hc₁ 1 2 1
       let Ψ : ℕ →₀ ℝ := Finsupp.single 0 1
       ρ Y₁ (psiSeq ρ Ψ 1) ≠
         (1 : ℝ) • psiSeq ρ Ψ 1 -
           ∑ l ∈ range 1, paperUpsilon (1 : ℝ) 1 2 1 1 l • psiSeq ρ Ψ l) := by
  have hU : paperUpsilon (1 : ℝ) 1 2 1 1 0 = -6 := by
    rw [paperUpsilon_def, Nat.sub_zero, sum_range_succ, sum_range_succ, sum_range_zero,
      sum_range_succ, sum_range_succ, sum_range_zero]
    norm_num
  have hC : prop41C (1 : ℝ) 1 2 1 1 0 = -3 := by
    rw [prop41C_def, Nat.sub_zero, Nat.sub_self, Function.iterate_one, polyDerive_apply,
      quinticPoly_def, Polynomial.derivative_X, one_mul]
    simp only [Polynomial.eval_neg, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_pow, pow_zero, Nat.choose_zero_right, Nat.cast_one,
      Int.cast_one, mul_one, one_mul]
    norm_num
  refine ⟨hU, hC, by linarith, ?_⟩
  intro hc₀ hc₁ ρ Ψ h
  have hH : ρ H Ψ = (2 : ℝ) • Ψ := by rw [quinticRep_H_apply]; norm_num
  have hY1 : ρ Y₁ Ψ = (1 : ℝ) • Ψ := quinticRep_Y₁_base hc₀ hc₁ 1 2 1
  have htrue := prop41_Y₁ ρ hH hY1 1
  rw [htrue, sum_range_one, sum_range_one, hC, hU] at h
  have hsub : (3 : ℝ) • Ψ = 0 := by
    have hs := sub_eq_zero.mpr h
    rw [show ((1 : ℝ) • psiSeq ρ Ψ 1 - (-3 : ℝ) • psiSeq ρ Ψ 0) -
        ((1 : ℝ) • psiSeq ρ Ψ 1 - (-6 : ℝ) • psiSeq ρ Ψ 0) = (-3 : ℝ) • Ψ by
      rw [psiSeq_zero]; module] at hs
    have hneg := congrArg ((-1 : ℝ) • ·) hs
    simpa only [smul_smul, smul_zero, neg_mul, one_mul, neg_neg] using hneg
  have h0 := congrArg (fun f : ℕ →₀ ℝ ↦ f 0) hsub
  simp only [Ψ, Finsupp.coe_smul, Finsupp.coe_zero, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
    Finsupp.single_eq_same] at h0
  norm_num at h0

/-- Literal `ρ₁, ρ₂, ρ₃` expressions printed in eq. `\eqref{eq:coelast}` (line 792 of
`arXiv:2302.11945v1`), written with `lam = s^2`. -/
def paperRho1 {k : Type*} [CommRing k] (c₀ c₁ E s : k) : k := c₀ * E + 3 * c₁ * s ^ 2

/-- Literal `ρ₂` coefficient printed in eq. `\eqref{eq:coelast}` (line 792 of
`arXiv:2302.11945v1`), written with `lam = s^2`. -/
def paperRho2 {k : Type*} [CommRing k] (c₀ E s : k) : k := 2 * c₀ * E * s

/-- Literal `ρ₃` coefficient printed in eq. `\eqref{eq:coelast}` (line 792 of
`arXiv:2302.11945v1`), written with `lam = s^2`. -/
def paperRho3 {k : Type*} [Field k] (c₀ c₁ c₂ d₁ d₂ E s : k) : k :=
  E - c₂ ^ 2 * (s ^ 2) ^ 3 + (1 / 2 * d₂ * E - 4 * c₁ ^ 2 + 3 * c₁ ^ 2) * (s ^ 2) ^ 2 +
    (d₁ * E ^ 2 + 3 * c₀ * c₁ * E - 3 * c₀ * c₁) * s ^ 2

/-- Erratum (Section 4, lines 781, 792, 807):
1. `\eqref{eq:coelast}` (line 792): at `(c₀=1, c₁=1, c₂=1, E=2, s=1)`, `paperRho2 = 4 ≠ 6` and
   `paperRho3 = 1 ≠ 8`.
2. Line 807: `(ψ₃ - ρ₁ ψ₂ - ρ₂ Y₂ Ψ)` has coordinate `2` equal to `3` while `ρ₃ Ψ` has
   coordinate `2` equal to `0`.
3. Line 781: at `m = 2`, the LHS coordinate `4` evaluates to `+81` whereas the RHS coordinate `4`
   evaluates to `-81` for all coefficients `u₀, u₁, u₂ : ℝ`. -/
theorem erratum_line781_794_prop41_Y2 :
    (paperRho2 (1 : ℝ) 2 1 = 4 ∧ 2 * ((1 : ℝ) * 2 * 1 + 1 * 1 ^ 3) = 6 ∧
      paperRho2 (1 : ℝ) 2 1 ≠ 2 * ((1 : ℝ) * 2 * 1 + 1 * 1 ^ 3)) ∧
    (paperRho3 (1 : ℝ) 1 1 (-1) 2 2 1 = 1 ∧
      ((2 : ℝ) ^ 3 - (quinticParamR5 (1 : ℝ) / 3 * 1 ^ 6 + (1 ^ 2 + 2 / 2 * 2) * 1 ^ 4 +
        (-1) * 2 ^ 2 * 1 ^ 2) : ℝ) = 8 ∧
      paperRho3 (1 : ℝ) 1 1 (-1) 2 2 1 ≠ 8) ∧
    (let hc₀ : (1 : ℝ) ≠ 0 := by norm_num
     let hc₁ : (1 : ℝ) ≠ 0 := by norm_num
     let ρ := quinticRep hc₀ hc₁ 1 2 1
     let Ψ : ℕ →₀ ℝ := Finsupp.single 0 1
     (psiSeq ρ Ψ 2 - paperRho1 (1 : ℝ) 1 2 1 • psiSeq ρ Ψ 1 -
         paperRho2 (1 : ℝ) 2 1 • ρ Y₂ Ψ) 2 = 3 ∧
       (paperRho3 (1 : ℝ) 1 1 (-1) 2 2 1 • Ψ) 2 = 0 ∧
       psiSeq ρ Ψ 2 - paperRho1 (1 : ℝ) 1 2 1 • psiSeq ρ Ψ 1 -
           paperRho2 (1 : ℝ) 2 1 • ρ Y₂ Ψ ≠
         paperRho3 (1 : ℝ) 1 1 (-1) 2 2 1 • Ψ) ∧
    (let hc₀ : (1 : ℝ) ≠ 0 := by norm_num
     let hc₁ : (1 : ℝ) ≠ 0 := by norm_num
     let ρ := quinticRep hc₀ hc₁ 1 2 1
     let Ψ : ℕ →₀ ℝ := Finsupp.single 0 1
     ∀ u₀ u₁ u₂ : ℝ,
       ((paperUpsilon (1 : ℝ) 1 2 1 2 0 - paperUpsilon (1 : ℝ) 1 2 1 2 1) •
             ρ Y₂ (psiSeq ρ Ψ 1) +
           (paperUpsilon (1 : ℝ) 1 2 1 2 1 - paperUpsilon (1 : ℝ) 1 2 1 2 2) •
             ρ Y₂ (psiSeq ρ Ψ 2)) 4 = 81 ∧
         (-psiSeq ρ Ψ 4 + (1 * 2 : ℝ) • psiSeq ρ Ψ 3 + (2 : ℝ) • psiSeq ρ Ψ 2 +
           (u₀ • psiSeq ρ Ψ 0 + u₁ • psiSeq ρ Ψ 1 + u₂ • psiSeq ρ Ψ 2) -
           (paperUpsilon (1 : ℝ) 1 2 1 2 0 / paperRho2 (1 : ℝ) 2 1) •
             (psiSeq ρ Ψ 2 - paperRho1 (1 : ℝ) 1 2 1 • psiSeq ρ Ψ 1 -
               paperRho3 (1 : ℝ) 1 1 (-1) 2 2 1 • Ψ)) 4 = -81 ∧
         ((paperUpsilon (1 : ℝ) 1 2 1 2 0 - paperUpsilon (1 : ℝ) 1 2 1 2 1) •
               ρ Y₂ (psiSeq ρ Ψ 1) +
             (paperUpsilon (1 : ℝ) 1 2 1 2 1 - paperUpsilon (1 : ℝ) 1 2 1 2 2) •
               ρ Y₂ (psiSeq ρ Ψ 2)) 4 ≠
           (-psiSeq ρ Ψ 4 + (1 * 2 : ℝ) • psiSeq ρ Ψ 3 + (2 : ℝ) • psiSeq ρ Ψ 2 +
             (u₀ • psiSeq ρ Ψ 0 + u₁ • psiSeq ρ Ψ 1 + u₂ • psiSeq ρ Ψ 2) -
             (paperUpsilon (1 : ℝ) 1 2 1 2 0 / paperRho2 (1 : ℝ) 2 1) •
               (psiSeq ρ Ψ 2 - paperRho1 (1 : ℝ) 1 2 1 • psiSeq ρ Ψ 1 -
                 paperRho3 (1 : ℝ) 1 1 (-1) 2 2 1 • Ψ)) 4) := by
  have hr2 : paperRho2 (1 : ℝ) 2 1 = 4 := by rw [paperRho2]; norm_num
  have hr3 : paperRho3 (1 : ℝ) 1 1 (-1) 2 2 1 = 1 := by rw [paperRho3]; norm_num
  refine ⟨⟨hr2, by norm_num, by rw [hr2]; norm_num⟩,
    ⟨hr3, by rw [quinticParamR5_def]; norm_num, by rw [hr3]; norm_num⟩, ?_, ?_⟩
  · intro hc₀ hc₁ ρ Ψ
    have hH : ρ H Ψ = (2 : ℝ) • Ψ := by rw [quinticRep_H_apply]; norm_num
    have hY1 : ρ Y₁ Ψ = (1 : ℝ) • Ψ := quinticRep_Y₁_base hc₀ hc₁ 1 2 1
    have hC : ρ casimir Ψ = (8 : ℝ) • Ψ := by rw [quinticRep_casimir_apply]; norm_num
    have hbase := prop41_Y₂_base ρ hH hY1 hC
    have hd1 : quinticParamD1 (1 : ℝ) 1 1 = -1 := by rw [quinticParamD1_def]; norm_num
    have hd2 : quinticParamD2 (1 : ℝ) 1 1 = 2 := by rw [quinticParamD2_def]; norm_num
    have hr5 : quinticParamR5 (1 : ℝ) = 3 := by rw [quinticParamR5_def]; norm_num
    have hnum : (quinticParamR5 (1 : ℝ) / 3 * 1 ^ 6 +
        (1 ^ 2 + quinticParamD2 (1 : ℝ) 1 1 / 2 * 2) * 1 ^ 4 +
        quinticParamD1 (1 : ℝ) 1 1 * 2 ^ 2 * 1 ^ 2 - 8 : ℝ) = -8 := by
      rw [hr5, hd1, hd2]; norm_num
    have hpsi2 : psiSeq ρ Ψ 2 - paperRho1 (1 : ℝ) 1 2 1 • psiSeq ρ Ψ 1 =
        (6 : ℝ) • ρ Y₂ Ψ + (8 : ℝ) • Ψ := by
      have hp : paperRho1 (1 : ℝ) 1 2 1 = 1 * 2 + 3 * 1 * 1 ^ 2 := by rw [paperRho1]
      rw [hp]; rw [hnum] at hbase
      have hsub := eq_sub_of_add_eq hbase.symm
      rw [show (2 * ((1 : ℝ) * 2 * 1 + 1 * 1 ^ 3) : ℝ) = 6 by norm_num] at hsub
      rw [hsub]; module
    have hY2_0 : ρ Y₂ Ψ 2 = 3 / 2 := by
      have hrepY1_0 : repY₁ 1 Ψ = Ψ := by simpa [Ψ] using repY₁_single 1 0
      have hrepY1_0' : repY₁ 1 (Finsupp.single 0 1) = Finsupp.single 0 1 := hrepY1_0
      have hrepY1_1 : repY₁ 1 (Finsupp.single 1 1) = Finsupp.single 0 1 + Finsupp.single 1 1 := by
        simpa [add_comm] using repY₁_single 1 1
      have hrepY1_2 : repY₁ 1 (Finsupp.single 2 1) =
          (2 : ℝ) • Finsupp.single 1 1 + Finsupp.single 2 1 := by
        simpa [add_comm] using repY₁_single 1 2
      have hD6 : repD₆ 2 1 Ψ = (4 : ℝ) • Finsupp.single 1 1 + Finsupp.single 2 1 := by
        rw [repD₆, LinearMap.add_apply, mul_apply_eq_comp, LinearMap.smul_apply, hrepY1_0,
          sq, mul_apply_eq_comp, polyMulT_single, polyMulT_single]
        norm_num; module
      have hy12_0 : (repY₁ 1 ^ 2) Ψ = Ψ := by rw [sq, mul_apply_eq_comp, hrepY1_0, hrepY1_0]
      have hy12_D6 : (repY₁ 1 ^ 2) (repD₆ 2 1 Ψ) =
          (10 : ℝ) • Finsupp.single 0 1 + (8 : ℝ) • Finsupp.single 1 1 + Finsupp.single 2 1 := by
        rw [hD6, sq, mul_apply_eq_comp]
        simp only [map_add, map_smul, hrepY1_0', hrepY1_1, hrepY1_2]
        module
      have hY2_raw : ρ Y₂ Ψ = ((1 / 2 : ℝ) • (2 : ℝ) • repD₆ 2 1 Ψ) +
          (1 / 4 : ℝ) • (repD₆ 2 1 Ψ + (repY₁ 1 ^ 2) (repD₆ 2 1 Ψ)) +
          (1 / 2 : ℝ) • ((2 : ℝ) • Ψ + Ψ) := by
        simp only [ρ, quinticRep, lift_Y₂, repY₂, LinearMap.add_apply, LinearMap.smul_apply,
          mul_apply_eq_comp, show repH 1 2 Ψ = (2 : ℝ) • Ψ from by
            rw [repH_eq_smul_one, LinearMap.smul_apply, one_apply_eq_self]; norm_num,
          anticomm_def, hy12_0, show (repY₁ 1 ^ 3) Ψ = Ψ from by
            rw [pow_three, mul_apply_eq_comp, mul_apply_eq_comp, hrepY1_0, hrepY1_0, hrepY1_0],
          show repH 1 2 (repY₁ 1 Ψ) = (2 : ℝ) • Ψ from by
            rw [hrepY1_0, repH_eq_smul_one, LinearMap.smul_apply, one_apply_eq_self]; norm_num,
          one_pow, mul_one, one_smul]
        norm_num
      rw [hY2_raw, hy12_D6, hD6]
      have h20 : (2 : ℕ) ≠ 0 := by decide
      have h21 : (2 : ℕ) ≠ 1 := by decide
      simp only [Ψ, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Finsupp.single_eq_same, Finsupp.single_eq_of_ne h20, Finsupp.single_eq_of_ne h21]
      norm_num
    have hL : (psiSeq ρ Ψ 2 - paperRho1 (1 : ℝ) 1 2 1 • psiSeq ρ Ψ 1 -
        paperRho2 (1 : ℝ) 2 1 • ρ Y₂ Ψ) 2 = 3 := by
      rw [hpsi2, hr2, show (6 : ℝ) • ρ Y₂ Ψ + (8 : ℝ) • Ψ - (4 : ℝ) • ρ Y₂ Ψ =
        (2 : ℝ) • ρ Y₂ Ψ + (8 : ℝ) • Ψ by module]
      simp only [Ψ, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        hY2_0, Finsupp.single_eq_of_ne (show (2 : ℕ) ≠ 0 by decide)]
      norm_num
    have hR : (paperRho3 (1 : ℝ) 1 1 (-1) 2 2 1 • Ψ) 2 = 0 := by
      simp [Ψ, Finsupp.single_eq_of_ne (show (2 : ℕ) ≠ 0 by decide)]
    refine ⟨hL, hR, fun h ↦ ?_⟩
    have h2 := congrArg (fun f : ℕ →₀ ℝ ↦ f 2) h
    rw [hL, hR] at h2; norm_num at h2
  · intro hc₀ hc₁ ρ Ψ u₀ u₁ u₂
    have hH : ρ H Ψ = (2 : ℝ) • Ψ := by rw [quinticRep_H_apply]; norm_num
    have hY1 : ρ Y₁ Ψ = (1 : ℝ) • Ψ := quinticRep_Y₁_base hc₀ hc₁ 1 2 1
    have hC : ρ casimir Ψ = (8 : ℝ) • Ψ := by rw [quinticRep_casimir_apply]; norm_num
    have hρ : (1 : ℝ) * 2 * 1 + 1 * 1 ^ 3 ≠ 0 := by norm_num
    have hdiag4 : psiSeq ρ Ψ 4 4 = 81 := by
      rw [quinticRep_psiSeq_diag]; norm_num
    have hlt4 : ∀ j ≤ 3, psiSeq ρ Ψ j 4 = 0 := fun j hj ↦
      quinticRep_psiSeq_coeff_gt hc₀ hc₁ 1 2 1 j 4 (by omega)
    have hspan_zero : ∀ w ∈ Submodule.span ℝ {v | ∃ j ≤ 3, v = psiSeq ρ Ψ j}, w 4 = 0 := by
      intro w hw
      induction hw using Submodule.span_induction with
      | mem v hv => rcases hv with ⟨j, hj, rfl⟩; exact hlt4 j hj
      | zero => simp
      | add _ _ _ _ ha hb => simp [ha, hb]
      | smul _ _ _ ha => simp [ha]
    have hY2_1 : ρ Y₂ (psiSeq ρ Ψ 1) 4 = 0 := by
      obtain ⟨w, hw, heq⟩ := prop41_Y₂_eq_add_span ρ (by norm_num) (by norm_num) hH hY1 hC hρ 1
      have hle : Submodule.span ℝ {v | ∃ j ≤ 1 + 1, v = psiSeq ρ Ψ j} ≤
          Submodule.span ℝ {v | ∃ j ≤ 3, v = psiSeq ρ Ψ j} :=
        Submodule.span_mono fun v ⟨j, hj, hv⟩ ↦ ⟨j, by omega, hv⟩
      rw [heq, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        hlt4 3 le_rfl, hspan_zero w (hle hw), mul_zero, add_zero]
    have hY2_2 : ρ Y₂ (psiSeq ρ Ψ 2) 4 = 81 / 6 := by
      obtain ⟨w, hw, heq⟩ := prop41_Y₂_eq_add_span ρ (by norm_num) (by norm_num) hH hY1 hC hρ 2
      rw [heq, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        hdiag4, hspan_zero w hw]
      norm_num
    have hU1 : paperUpsilon (1 : ℝ) 1 2 1 2 1 = 6 := by
      rw [paperUpsilon_def, show (2 : ℕ) - 1 = 1 by rfl, sum_range_succ, sum_range_succ,
        sum_range_zero, sum_range_succ, sum_range_succ, sum_range_zero]
      norm_num
    have hU2 : paperUpsilon (1 : ℝ) 1 2 1 2 2 = 0 := by
      rw [paperUpsilon_def, Nat.sub_self, sum_range_one, sum_range_one]
      norm_num
    have hLHS : ((paperUpsilon (1 : ℝ) 1 2 1 2 0 - paperUpsilon (1 : ℝ) 1 2 1 2 1) •
          ρ Y₂ (psiSeq ρ Ψ 1) +
        (paperUpsilon (1 : ℝ) 1 2 1 2 1 - paperUpsilon (1 : ℝ) 1 2 1 2 2) •
          ρ Y₂ (psiSeq ρ Ψ 2)) 4 = 81 := by
      rw [Finsupp.coe_add, Finsupp.coe_smul, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
        Pi.smul_apply, smul_eq_mul, smul_eq_mul, hY2_1, hY2_2, hU1, hU2]
      norm_num
    have hRHS : (-psiSeq ρ Ψ 4 + (1 * 2 : ℝ) • psiSeq ρ Ψ 3 + (2 : ℝ) • psiSeq ρ Ψ 2 +
        (u₀ • psiSeq ρ Ψ 0 + u₁ • psiSeq ρ Ψ 1 + u₂ • psiSeq ρ Ψ 2) -
        (paperUpsilon (1 : ℝ) 1 2 1 2 0 / paperRho2 (1 : ℝ) 2 1) •
          (psiSeq ρ Ψ 2 - paperRho1 (1 : ℝ) 1 2 1 • psiSeq ρ Ψ 1 -
            paperRho3 (1 : ℝ) 1 1 (-1) 2 2 1 • Ψ)) 4 = -81 := by
      have hPsi4 : Ψ 4 = 0 := by simpa [psiSeq_zero] using hlt4 0 (by decide)
      simp only [Finsupp.coe_sub, Finsupp.coe_add, Finsupp.coe_neg, Finsupp.coe_smul, Pi.sub_apply,
        Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, hdiag4, hlt4 3 (by decide),
        hlt4 2 (by decide), hlt4 1 (by decide), hlt4 0 (by decide), hPsi4]
      norm_num
    exact ⟨hLHS, hRHS, by rw [hLHS, hRHS]; norm_num⟩

end Errata

end Papers.arxiv_2302_11945.Quintic
