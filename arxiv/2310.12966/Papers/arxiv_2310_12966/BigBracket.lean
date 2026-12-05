module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amine Bahayou, "Bialgebra Structures on
   Flat Lie Algebras and Their Poisson-Lie Groups", arXiv:2310.12966v2,
   https://arxiv.org/abs/2310.12966. Original paper copyright (c) 2023 Amine Bahayou, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dual.Basis
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Papers.arxiv_2310_12966.BigBracketCore
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The Big Bracket on `⋀(V* ⊕ V)`

This module constructs the Big Bracket `bigBracket` on `BigAlgebra V` (Section 3 of
`arXiv:2310.12966v2`) and proves properties (i)–(iii), graded anticommutativity, the graded
Jacobi identity, and basis-independence (`bigBracket_unique`).

## Main definitions

* `Papers.arxiv_2310_12966.bigBracket`: the Big Bracket `{·, ·}` on `BigAlgebra V`.

## Main results

* `Papers.arxiv_2310_12966.bigBracket_eq_zero_of_vec`,
  `Papers.arxiv_2310_12966.bigBracket_eq_zero_of_dual`,
  `Papers.arxiv_2310_12966.bigBracket_bigInr_bigInl`,
  `Papers.arxiv_2310_12966.bigBracket_mul_right`,
  `Papers.arxiv_2310_12966.bigBracket_anticomm`,
  `Papers.arxiv_2310_12966.bigBracket_jacobi`,
  `Papers.arxiv_2310_12966.bigBracket_unique`.

## References

* Amine Bahayou, *Bialgebra Structures on Flat Lie Algebras and Their Poisson-Lie Groups*,
  `arXiv:2310.12966v2`, Section 3.
-/

public section

namespace Papers.arxiv_2310_12966

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

section BigBracketDef

variable [FiniteDimensional ℝ V]

/-- The Big Bracket `{a, b}` on `BigAlgebra V = ⋀(V* ⊕ V)`, defined via contraction against
a basis of `V` and its dual basis (shown to be basis-independent in `bigBracket_unique`). -/
noncomputable def bigBracket : BigAlgebra V →ₗ[ℝ] BigAlgebra V →ₗ[ℝ] BigAlgebra V :=
  let b := Module.finBasis ℝ V
  { toFun := fun a ↦
      { toFun := fun c ↦
          -∑ r, (bigContract (0, b r) (bigSign a) * bigContract (b.dualBasis r, 0) c +
                 bigContract (b.dualBasis r, 0) (bigSign a) * bigContract (0, b r) c)
        map_add' := fun c₁ c₂ ↦ by
          simp only [map_add, mul_add]
          rw [← neg_add, ← Finset.sum_add_distrib]
          congr 1; apply Finset.sum_congr rfl; intro r _; abel
        map_smul' := fun t c ↦ by
          simp only [map_smul, mul_smul_comm, ← smul_add, ← Finset.smul_sum, smul_neg,
            RingHom.id_apply] }
    map_add' := fun a₁ a₂ ↦ by
      refine LinearMap.ext fun c ↦ ?_
      simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk, map_add, add_mul]
      rw [← neg_add, ← Finset.sum_add_distrib]
      congr 1; apply Finset.sum_congr rfl; intro r _; abel
    map_smul' := fun t a ↦ by
      refine LinearMap.ext fun c ↦ ?_
      simp only [LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, map_smul, smul_mul_assoc,
        ← smul_add, ← Finset.smul_sum, smul_neg, RingHom.id_apply] }

theorem bigBracket_def (a c : BigAlgebra V) :
    let b := Module.finBasis ℝ V
    bigBracket a c =
      -∑ r, (bigContract (0, b r) (bigSign a) * bigContract (b.dualBasis r, 0) c +
             bigContract (b.dualBasis r, 0) (bigSign a) * bigContract (0, b r) c) := by
  unfold bigBracket
  rfl

@[simp] theorem bigBracket_one_left (c : BigAlgebra V) : bigBracket (1 : BigAlgebra V) c = 0 := by
  simp [bigBracket_def]

@[simp] theorem bigBracket_one_right (a : BigAlgebra V) : bigBracket a (1 : BigAlgebra V) = 0 := by
  simp [bigBracket_def]

@[simp] theorem bigBracket_algebraMap_left (t : ℝ) (c : BigAlgebra V) :
    bigBracket (algebraMap ℝ (BigAlgebra V) t) c = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, LinearMap.smul_apply, bigBracket_one_left,
    smul_zero]

@[simp] theorem bigBracket_algebraMap_right (a : BigAlgebra V) (t : ℝ) :
    bigBracket a (algebraMap ℝ (BigAlgebra V) t) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, bigBracket_one_right, smul_zero]

/-- Contracting the Big Bracket on the right with a vector `v ∈ V` equals
`-bigContract (0, v) ∘ bigSign`. -/
theorem bigBracket_bigInr_right (a : BigAlgebra V) (v : V) :
    bigBracket a (bigInr v) = -bigContract (0, v) (bigSign a) := by
  rw [bigBracket_def]
  set b := Module.finBasis ℝ V
  have hsum :
      ∑ r, (bigContract (0, b r) (bigSign a) * bigContract (b.dualBasis r, 0) (bigInr v) +
            bigContract (b.dualBasis r, 0) (bigSign a) * bigContract (0, b r) (bigInr v)) =
        bigContract (0, v) (bigSign a) := by
    have h1 : ∀ r,
        bigContract (0, b r) (bigSign a) * bigContract (b.dualBasis r, 0) (bigInr v) +
          bigContract (b.dualBasis r, 0) (bigSign a) * bigContract (0, b r) (bigInr v) =
          bigContract (0, (b.dualBasis r v) • b r) (bigSign a) := by
      intro r
      rw [bigContract_bigInr, bigContract_bigInr]
      simp only [LinearMap.zero_apply, map_zero, mul_zero, add_zero,
        Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]
      have hpair : ((0 : Module.Dual ℝ V), (b.dualBasis r v) • b r) =
          (b.dualBasis r v) • ((0 : Module.Dual ℝ V), b r) := by
        ext <;> simp
      rw [hpair, bigContract_smul_left]
    simp_rw [h1]
    rw [← bigContract_sum_left]
    have hv : ∑ r, ((0 : Module.Dual ℝ V), (b.dualBasis r v) • b r) = (0, v) := by
      ext
      · simp [Prod.fst_sum]
      · simp only [Prod.snd_sum]
        simp
    rw [hv]
  rw [hsum]

/-- Contracting the Big Bracket on the right with a covector `α ∈ V*` equals
`-bigContract (α, 0) ∘ bigSign`. -/
theorem bigBracket_bigInl_right (a : BigAlgebra V) (α : Module.Dual ℝ V) :
    bigBracket a (bigInl α) = -bigContract (α, 0) (bigSign a) := by
  rw [bigBracket_def]
  set b := Module.finBasis ℝ V
  have hsum :
      ∑ r, (bigContract (0, b r) (bigSign a) * bigContract (b.dualBasis r, 0) (bigInl α) +
            bigContract (b.dualBasis r, 0) (bigSign a) * bigContract (0, b r) (bigInl α)) =
        bigContract (α, 0) (bigSign a) := by
    have h1 : ∀ r,
        bigContract (0, b r) (bigSign a) * bigContract (b.dualBasis r, 0) (bigInl α) +
          bigContract (b.dualBasis r, 0) (bigSign a) * bigContract (0, b r) (bigInl α) =
          bigContract (α (b r) • b.dualBasis r, 0) (bigSign a) := by
      intro r
      rw [bigContract_bigInl, bigContract_bigInl]
      simp only [map_zero, mul_zero, zero_add, Algebra.algebraMap_eq_smul_one, mul_smul_comm,
        mul_one]
      have hpair : (α (b r) • b.dualBasis r, (0 : V)) =
          α (b r) • (b.dualBasis r, (0 : V)) := by
        ext <;> simp
      rw [hpair, bigContract_smul_left]
    simp_rw [h1]
    rw [← bigContract_sum_left]
    have hα : ∑ r, (α (b r) • b.dualBasis r, (0 : V)) = (α, 0) := by
      ext x
      · simp only [Prod.fst_sum, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
        have hx := b.sum_repr x
        conv_rhs => rw [← hx]
        rw [map_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [map_smul, smul_eq_mul, mul_comm]
        simp [Module.Basis.coord_apply]
      · simp [Prod.snd_sum]
    rw [hα]
  rw [hsum]

theorem bigBracket_bigInr_bigInr (u v : V) :
    bigBracket (bigInr u) (bigInr v) = 0 := by
  rw [bigBracket_bigInr_right, bigSign_bigInr, map_neg, bigContract_bigInr]
  simp

theorem bigBracket_bigInl_bigInl (α β : Module.Dual ℝ V) :
    bigBracket (bigInl α) (bigInl β) = 0 := by
  rw [bigBracket_bigInl_right, bigSign_bigInl, map_neg, bigContract_bigInl]
  simp

/-- Property (i) of the Big Bracket on `ℝ ⊕ V`. -/
theorem bigBracket_eq_zero_of_vec (c₁ c₂ : ℝ) (u v : V) :
    bigBracket (algebraMap ℝ (BigAlgebra V) c₁ + bigInr u)
      (algebraMap ℝ (BigAlgebra V) c₂ + bigInr v) = 0 := by
  simp only [map_add, LinearMap.add_apply, bigBracket_algebraMap_left, bigBracket_algebraMap_right,
    bigBracket_bigInr_bigInr, add_zero]

/-- Property (i) of the Big Bracket on `ℝ ⊕ V*`. -/
theorem bigBracket_eq_zero_of_dual (c₁ c₂ : ℝ) (α β : Module.Dual ℝ V) :
    bigBracket (algebraMap ℝ (BigAlgebra V) c₁ + bigInl α)
      (algebraMap ℝ (BigAlgebra V) c₂ + bigInl β) = 0 := by
  simp only [map_add, LinearMap.add_apply, bigBracket_algebraMap_left, bigBracket_algebraMap_right,
    bigBracket_bigInl_bigInl, add_zero]

/-- Property (ii) of the Big Bracket: `{v, α} = α(v)`. -/
theorem bigBracket_bigInr_bigInl (v : V) (α : Module.Dual ℝ V) :
    bigBracket (bigInr v) (bigInl α) = algebraMap ℝ (BigAlgebra V) (α v) := by
  rw [bigBracket_bigInl_right, bigSign_bigInr, map_neg, neg_neg, bigContract_bigInr]

/-- Symmetry of Property (ii): `{α, v} = α(v)`. -/
theorem bigBracket_bigInl_bigInr (α : Module.Dual ℝ V) (v : V) :
    bigBracket (bigInl α) (bigInr v) = algebraMap ℝ (BigAlgebra V) (α v) := by
  rw [bigBracket_bigInr_right, bigSign_bigInl, map_neg, neg_neg, bigContract_bigInl]

theorem bigBracket_of_mem_bigHomog_zero_left {a : BigAlgebra V} (ha : a ∈ bigHomog 0)
    (c : BigAlgebra V) : bigBracket a c = 0 := by
  rw [bigBracket_def]
  have h0 : ∀ w, bigContract w (bigSign a) = 0 := fun w ↦
    bigContract_of_mem_bigHomog_zero (bigSign_mem_bigHomog ha) w
  simp [h0]

theorem bigBracket_of_mem_bigHomog_zero_right (a : BigAlgebra V) {c : BigAlgebra V}
    (hc : c ∈ bigHomog 0) : bigBracket a c = 0 := by
  rw [bigBracket_def]
  have h0 : ∀ w, bigContract w c = 0 := fun w ↦ bigContract_of_mem_bigHomog_zero hc w
  simp [h0]

theorem bigBracket_mem_bigHomog {m n : ℕ} {a b : BigAlgebra V}
    (ha : a ∈ bigHomog m) (hb : b ∈ bigHomog n) :
    bigBracket a b ∈ bigHomog (m + n - 2) := by
  cases m with
  | zero =>
    rw [bigBracket_of_mem_bigHomog_zero_left ha]
    exact Submodule.zero_mem _
  | succ m =>
    cases n with
    | zero =>
      rw [bigBracket_of_mem_bigHomog_zero_right a hb]
      exact Submodule.zero_mem _
    | succ n =>
      rw [bigBracket_def]
      have hdeg : m + 1 + (n + 1) - 2 = m + n := by omega
      rw [hdeg]
      refine Submodule.neg_mem _ (Submodule.sum_mem _ fun r _ ↦ Submodule.add_mem _ ?_ ?_)
      · exact mul_mem_bigHomog
          (bigContract_mem_bigHomog (bigSign_mem_bigHomog ha) _)
          (bigContract_mem_bigHomog hb _)
      · exact mul_mem_bigHomog
          (bigContract_mem_bigHomog (bigSign_mem_bigHomog ha) _)
          (bigContract_mem_bigHomog hb _)

/-- The Big Bracket has bidegree `(-1, -1)` on `bigBideg`. -/
theorem bigBracket_mem_bigBideg {p₁ q₁ p₂ q₂ : ℕ} {a b : BigAlgebra V}
    (ha : a ∈ bigBideg p₁ q₁) (hb : b ∈ bigBideg p₂ q₂) :
    bigBracket a b ∈ bigBideg (p₁ + p₂ - 1) (q₁ + q₂ - 1) := by
  rw [bigBracket_def]
  refine Submodule.neg_mem _ (Submodule.sum_mem _ fun r _ ↦ Submodule.add_mem _ ?_ ?_)
  · cases p₁ with
    | zero =>
      rw [bigContract_vec_of_mem_bigBideg_zero (bigSign_mem_bigBideg ha), zero_mul]
      exact Submodule.zero_mem _
    | succ p₁ =>
      cases q₂ with
      | zero =>
        rw [bigContract_dual_of_mem_bigBideg_zero hb, mul_zero]
        exact Submodule.zero_mem _
      | succ q₂ =>
        have hp : p₁ + 1 + p₂ - 1 = p₁ + p₂ := by omega
        have hq : q₁ + (q₂ + 1) - 1 = q₁ + q₂ := by omega
        rw [hp, hq]
        exact mul_mem_bigBideg
          (bigContract_vec_mem_bigBideg (bigSign_mem_bigBideg ha) _)
          (bigContract_dual_mem_bigBideg hb _)
  · cases q₁ with
    | zero =>
      rw [bigContract_dual_of_mem_bigBideg_zero (bigSign_mem_bigBideg ha), zero_mul]
      exact Submodule.zero_mem _
    | succ q₁ =>
      cases p₂ with
      | zero =>
        rw [bigContract_vec_of_mem_bigBideg_zero hb, mul_zero]
        exact Submodule.zero_mem _
      | succ p₂ =>
        have hp : p₁ + (p₂ + 1) - 1 = p₁ + p₂ := by omega
        have hq : q₁ + 1 + q₂ - 1 = q₁ + q₂ := by omega
        rw [hp, hq]
        exact mul_mem_bigBideg
          (bigContract_dual_mem_bigBideg (bigSign_mem_bigBideg ha) _)
          (bigContract_vec_mem_bigBideg hb _)

private noncomputable def bigEulerDual : BigAlgebra V →ₗ[ℝ] BigAlgebra V :=
  let b := Module.finBasis ℝ V
  { toFun := fun a ↦ ∑ r, bigInl (b.dualBasis r) * bigContract (0, b r) a
    map_add' := fun x y ↦ by simp [map_add, mul_add, Finset.sum_add_distrib]
    map_smul' := fun c x ↦ by simp [map_smul, Finset.smul_sum] }

private lemma bigEulerDual_mul (a b : BigAlgebra V) :
    bigEulerDual (a * b) = bigEulerDual a * b + a * bigEulerDual b := by
  dsimp only [bigEulerDual, LinearMap.coe_mk, AddHom.coe_mk]
  set e := Module.finBasis ℝ V
  have hterm : ∀ r,
      bigInl (e.dualBasis r) * bigContract (0, e r) (a * b) =
        (bigInl (e.dualBasis r) * bigContract (0, e r) a) * b +
          a * (bigInl (e.dualBasis r) * bigContract (0, e r) b) := fun r ↦ by
    rw [bigContract_mul, mul_add, ← mul_assoc, ← mul_assoc, bigInl_apply, ι_mul_bigSign,
      mul_assoc, mul_assoc]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]

private lemma bigEulerDual_bigInl (α : Module.Dual ℝ V) :
    bigEulerDual (bigInl α) = bigInl α := by
  dsimp only [bigEulerDual, LinearMap.coe_mk, AddHom.coe_mk]
  set e := Module.finBasis ℝ V
  have h1 : ∀ r, bigInl (e.dualBasis r) * bigContract (0, e r) (bigInl α) =
      bigInl (α (e r) • e.dualBasis r) := fun r ↦ by
    rw [bigContract_bigInl, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, map_smul]
  simp_rw [h1, ← map_sum]
  congr 1
  ext x
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  have hx := e.sum_repr x
  conv_rhs => rw [← hx]
  rw [map_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [map_smul, smul_eq_mul, mul_comm]
  simp [Module.Basis.coord_apply]

private lemma bigEulerDual_bigInr (v : V) : bigEulerDual (bigInr v) = 0 := by
  dsimp only [bigEulerDual, LinearMap.coe_mk, AddHom.coe_mk]
  simp

private lemma bigEulerDual_of_mem_bigBideg {p q : ℕ} {a : BigAlgebra V} (ha : a ∈ bigBideg p q) :
    bigEulerDual a = (p : ℝ) • a := by
  induction p generalizing a with
  | zero =>
    induction q generalizing a with
    | zero =>
      rw [bigBideg_zero_zero] at ha
      refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
      · rintro _ rfl; simp [bigEulerDual]
      · simp
      · intro x y _ _ hx hy; rw [map_add, hx, hy, smul_add]
      · intro c x _ hx; rw [map_smul, hx, smul_comm]
    | succ q ihq =>
      rw [bigBideg_zero_succ] at ha
      refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
      · rintro _ ⟨v, b, hb, rfl⟩
        rw [bigEulerDual_mul, bigEulerDual_bigInr, ihq hb]
        simp
      · simp
      · intro x y _ _ hx hy; rw [map_add, hx, hy, smul_add]
      · intro c x _ hx; rw [map_smul, hx, smul_comm]
  | succ p ihp =>
    rw [bigBideg_succ] at ha
    refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
    · rintro _ ⟨α, b, hb, rfl⟩
      rw [bigEulerDual_mul, bigEulerDual_bigInl, ihp hb, mul_smul_comm, Nat.cast_succ, add_smul,
        one_smul, add_comm]
    · simp
    · intro x y _ _ hx hy; rw [map_add, hx, hy, smul_add]
    · intro c x _ hx; rw [map_smul, hx, smul_comm]

/-- An element of `bigBideg (p + 1) q` whose Big Bracket with every vector `bigInr v` vanishes
is zero. -/
theorem eq_zero_of_bigBracket_bigInr_eq_zero {p q : ℕ} {a : BigAlgebra V}
    (ha : a ∈ bigBideg (p + 1) q) (h : ∀ v : V, bigBracket a (bigInr v) = 0) : a = 0 := by
  have hcon : ∀ v : V, bigContract ((0 : Module.Dual ℝ V), v) a = 0 := fun v ↦ by
    have hv := h v
    rw [bigBracket_bigInr_right, neg_eq_zero, bigSign_of_mem_bigHomog (bigBideg_le_bigHomog _ _ ha),
      map_smul] at hv
    exact (smul_eq_zero.mp hv).resolve_left (pow_ne_zero _ (by norm_num))
  have heu : bigEulerDual a = 0 := by
    dsimp only [bigEulerDual, LinearMap.coe_mk, AddHom.coe_mk]
    simp [hcon]
  rw [bigEulerDual_of_mem_bigBideg ha] at heu
  have hp : ((p + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero p)
  exact (smul_eq_zero.mp heu).resolve_left hp

/-- Property (iii) of the Big Bracket: `{a, ·}` is a graded derivation of parity `m` when
`a ∈ bigHomog m`. -/
theorem bigBracket_mul_right {m n : ℕ} {a b : BigAlgebra V}
    (ha : a ∈ bigHomog m) (hb : b ∈ bigHomog n) (c : BigAlgebra V) :
    bigBracket a (b * c) =
      bigBracket a b * c + ((-1 : ℝ) ^ (m * n)) • (b * bigBracket a c) := by
  cases m with
  | zero =>
    rw [bigBracket_of_mem_bigHomog_zero_left ha, bigBracket_of_mem_bigHomog_zero_left ha,
      bigBracket_of_mem_bigHomog_zero_left ha]
    simp
  | succ m =>
    rw [bigBracket_def, bigBracket_def, bigBracket_def]
    have hcomm : ∀ w : Module.Dual ℝ V × V,
        bigContract w (bigSign a) * bigSign b =
          ((-1 : ℝ) ^ ((m + 1) * n)) • (b * bigContract w (bigSign a)) := fun w ↦ by
      rw [bigSign_of_mem_bigHomog hb, mul_smul_comm,
        mul_comm_of_mem_bigHomog (bigContract_mem_bigHomog (bigSign_mem_bigHomog ha) w) hb,
        smul_smul, ← pow_add, Nat.succ_mul, add_comm]
    simp_rw [bigContract_mul, mul_add, ← mul_assoc, hcomm, smul_mul_assoc]
    rw [neg_mul, Finset.sum_mul, mul_neg, Finset.mul_sum, smul_neg, Finset.smul_sum, ← neg_add,
      ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [add_mul, mul_add, smul_add, mul_assoc]
    abel

/-- Graded anticommutativity of the Big Bracket. -/
theorem bigBracket_anticomm {m n : ℕ} {a b : BigAlgebra V}
    (ha : a ∈ bigHomog m) (hb : b ∈ bigHomog n) :
    bigBracket a b = -((-1 : ℝ) ^ (m * n)) • bigBracket b a := by
  cases m with
  | zero =>
    rw [bigBracket_of_mem_bigHomog_zero_left ha, bigBracket_of_mem_bigHomog_zero_right b ha]
    simp
  | succ m =>
    cases n with
    | zero =>
      rw [bigBracket_of_mem_bigHomog_zero_right a hb, bigBracket_of_mem_bigHomog_zero_left hb]
      simp
    | succ n =>
      rw [bigBracket_def, bigBracket_def]
      rw [bigSign_of_mem_bigHomog ha, bigSign_of_mem_bigHomog hb]
      have hterm : ∀ w₁ w₂ : Module.Dual ℝ V × V,
          bigContract w₁ (((-1 : ℝ) ^ (m + 1)) • a) * bigContract w₂ b =
            (-((-1 : ℝ) ^ ((m + 1) * (n + 1)))) •
              (bigContract w₂ (((-1 : ℝ) ^ (n + 1)) • b) * bigContract w₁ a) := fun w₁ w₂ ↦ by
        rw [map_smul, map_smul, smul_mul_assoc, smul_mul_assoc,
          mul_comm_of_mem_bigHomog (bigContract_mem_bigHomog ha w₁)
            (bigContract_mem_bigHomog hb w₂), smul_smul, smul_smul]
        congr 1
        have hpar : (m + 1) + m * n + ((m + 1) * (n + 1) + (n + 1)) =
            2 * (m * n + m + n + 1) + 1 := by ring
        have hpow : ((-1 : ℝ) ^ (m + 1) * (-1 : ℝ) ^ (m * n)) *
            ((-1 : ℝ) ^ ((m + 1) * (n + 1)) * (-1 : ℝ) ^ (n + 1)) = -1 := by
          rw [← pow_add, ← pow_add, ← pow_add, hpar, pow_add, pow_mul]
          norm_num
        have hsq : ((-1 : ℝ) ^ ((m + 1) * (n + 1)) * (-1 : ℝ) ^ (n + 1)) ^ 2 = 1 := by
          rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm _ 2, mul_comm _ 2, pow_mul, pow_mul]
          norm_num
        linear_combination
          ((-1 : ℝ) ^ ((m + 1) * (n + 1)) * (-1 : ℝ) ^ (n + 1)) * hpow -
            ((-1 : ℝ) ^ (m + 1) * (-1 : ℝ) ^ (m * n)) * hsq
      simp_rw [hterm, ← smul_add, ← Finset.smul_sum, neg_smul, neg_neg, smul_neg, neg_neg]
      apply congrArg (fun x : BigAlgebra V ↦ ((-1 : ℝ) ^ ((m + 1) * (n + 1))) • x)
      refine Finset.sum_congr rfl fun r _ ↦ add_comm _ _

/-- Derivation rule in the first argument of the Big Bracket. -/
theorem bigBracket_mul_left {m n p : ℕ} {a b c : BigAlgebra V}
    (ha : a ∈ bigHomog m) (hb : b ∈ bigHomog n) (hc : c ∈ bigHomog p) :
    bigBracket (a * b) c =
      a * bigBracket b c + ((-1 : ℝ) ^ (n * p)) • (bigBracket a c * b) := by
  have hab : a * b ∈ bigHomog (m + n) := mul_mem_bigHomog ha hb
  rw [bigBracket_anticomm hab hc, bigBracket_mul_right hc ha b,
    bigBracket_anticomm hc ha, bigBracket_anticomm hc hb]
  have h1 : ((-1 : ℝ) ^ ((m + n) * p)) * ((-1 : ℝ) ^ (p * m)) = (-1 : ℝ) ^ (n * p) := by
    rw [← pow_add]
    have heq : (m + n) * p + p * m = n * p + 2 * (m * p) := by ring
    rw [heq, pow_add, pow_mul]; norm_num
  have h2 : ((-1 : ℝ) ^ ((m + n) * p)) * (((-1 : ℝ) ^ (p * m)) * ((-1 : ℝ) ^ (p * n))) = 1 := by
    rw [← mul_assoc, h1, ← pow_add]
    have heq : n * p + p * n = 2 * (n * p) := by ring
    rw [heq, pow_mul]; norm_num
  simp only [neg_smul, smul_add, smul_neg, neg_mul, mul_neg, neg_neg, smul_mul_assoc,
    mul_smul_comm, smul_smul, h1, h2, one_smul]
  abel

private lemma bigBracket_mul_right_sign {m : ℕ} {a : BigAlgebra V} (ha : a ∈ bigHomog m)
    (b c : BigAlgebra V) :
    bigBracket a (b * c) =
      bigBracket a b * c + (bigSign^[m] b) * bigBracket a c := by
  induction b using ExteriorAlgebra.induction generalizing c with
  | algebraMap r =>
    have hr : algebraMap ℝ (BigAlgebra V) r ∈ bigHomog 0 := algebraMap_mem_bigHomog_zero r
    have h := bigBracket_mul_right ha hr c
    have hiter : bigSign^[m] (algebraMap ℝ (BigAlgebra V) r) = algebraMap ℝ (BigAlgebra V) r := by
      clear ha h hr
      induction m with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', ih, AlgHom.commutes]
    simpa [hiter] using h
  | ι w =>
    have hw : ExteriorAlgebra.ι ℝ w ∈ bigHomog 1 := ι_mem_bigHomog_one w
    have h := bigBracket_mul_right ha hw c
    have hiter : bigSign^[m] (ExteriorAlgebra.ι ℝ w) =
        ((-1 : ℝ) ^ m) • ExteriorAlgebra.ι ℝ w := by
      clear ha h hw
      induction m with
      | zero => simp
      | succ k ih =>
        rw [Function.iterate_succ_apply', ih, map_smul, bigSign_ι, pow_succ, smul_neg,
          mul_neg_one, neg_smul]
    simpa [hiter, smul_mul_assoc] using h
  | mul x y hx hy =>
    have hiter : bigSign^[m] (x * y) = (bigSign^[m] x) * (bigSign^[m] y) := by
      clear ha hx hy
      induction m with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
          Function.iterate_succ_apply', ih, map_mul]
    rw [mul_assoc, hx (y * c), hy c, hx y, mul_add, add_mul, mul_assoc, mul_assoc, hiter,
      mul_assoc, add_assoc]
  | add x y hx hy =>
    have hiter : bigSign^[m] (x + y) = bigSign^[m] x + bigSign^[m] y := by
      clear ha hx hy
      induction m with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
          Function.iterate_succ_apply', ih, map_add]
    rw [add_mul, map_add, map_add, hx c, hy c, add_mul, hiter, add_mul]
    abel

private lemma bigSign_bigBracket {m : ℕ} {a : BigAlgebra V} (ha : a ∈ bigHomog m)
    (c : BigAlgebra V) :
    bigSign (bigBracket a c) = ((-1 : ℝ) ^ m) • bigBracket a (bigSign c) := by
  induction c using ExteriorAlgebra.induction with
  | algebraMap r => simp
  | ι w =>
    have hw : ExteriorAlgebra.ι ℝ w ∈ bigHomog 1 := ι_mem_bigHomog_one w
    have hmem : bigBracket a (ExteriorAlgebra.ι ℝ w) ∈ bigHomog (m + 1 - 2) :=
      bigBracket_mem_bigHomog ha hw
    cases m with
    | zero =>
      rw [bigBracket_of_mem_bigHomog_zero_left ha, bigBracket_of_mem_bigHomog_zero_left ha]
      simp
    | succ m =>
      rw [bigSign_of_mem_bigHomog hmem, bigSign_ι, map_neg, smul_neg]
      have hdeg : m + 1 + 1 - 2 = m := by omega
      rw [hdeg, pow_succ, mul_neg_one, neg_smul, neg_neg]
  | mul x y hx hy =>
    have hcomm : ∀ k (z : BigAlgebra V), bigSign (bigSign^[k] z) = bigSign^[k] (bigSign z) := by
      intro k z
      induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    rw [bigBracket_mul_right_sign ha, map_add, map_mul, map_mul, hx, hy, hcomm, map_mul,
      bigBracket_mul_right_sign ha, smul_add, smul_mul_assoc, mul_smul_comm]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy, smul_add]

private lemma bigSign_iter_bigBracket {m n : ℕ} {a : BigAlgebra V} (ha : a ∈ bigHomog m)
    (c : BigAlgebra V) :
    bigSign^[n] (bigBracket a c) =
      ((-1 : ℝ) ^ (m * n)) • bigBracket a (bigSign^[n] c) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, map_smul,
      bigSign_bigBracket ha, smul_smul, ← pow_add, Nat.mul_succ, add_comm]

private lemma bigBracket_jacobi_of_gens {m n : ℕ} {a b : BigAlgebra V}
    (ha : a ∈ bigHomog m) (hb : b ∈ bigHomog n)
    (hgen : ∀ w : Module.Dual ℝ V × V,
      bigBracket a (bigBracket b (ExteriorAlgebra.ι ℝ w)) =
        bigBracket (bigBracket a b) (ExteriorAlgebra.ι ℝ w) +
          ((-1 : ℝ) ^ (m * n)) • bigBracket b (bigBracket a (ExteriorAlgebra.ι ℝ w)))
    (c : BigAlgebra V) :
    bigBracket a (bigBracket b c) =
      bigBracket (bigBracket a b) c +
        ((-1 : ℝ) ^ (m * n)) • bigBracket b (bigBracket a c) := by
  cases m with
  | zero =>
    simp [bigBracket_of_mem_bigHomog_zero_left ha]
  | succ m =>
    cases n with
    | zero =>
      simp [bigBracket_of_mem_bigHomog_zero_left hb, bigBracket_of_mem_bigHomog_zero_right a hb]
    | succ n =>
      set M := m + 1
      set N := n + 1
      let J : BigAlgebra V → BigAlgebra V := fun c ↦
        bigBracket a (bigBracket b c) - bigBracket (bigBracket a b) c -
          ((-1 : ℝ) ^ (M * N)) • bigBracket b (bigBracket a c)
      suffices hJ : J c = 0 by
        dsimp only [J] at hJ
        rw [sub_eq_zero, sub_eq_iff_eq_add] at hJ
        simpa [add_comm] using hJ
      have hiter_ab : ∀ x : BigAlgebra V, bigSign^[M + N - 2] x = bigSign^[M + N] x := fun x ↦ by
        have h : M + N - 2 = m + n := by omega
        have h2 : M + N = (m + n) + 2 := by omega
        rw [h, h2]; simp [Function.iterate_succ_apply']
      have hiter_add : ∀ x : BigAlgebra V, bigSign^[M] (bigSign^[N] x) = bigSign^[M + N] x :=
        fun x ↦ by
          rw [← Function.comp_apply (f := bigSign^[M]) (g := bigSign^[N]), ← Function.iterate_add]
      have hiter_comm : ∀ x : BigAlgebra V, bigSign^[N] (bigSign^[M] x) = bigSign^[M + N] x :=
        fun x ↦ by
          rw [← Function.comp_apply (f := bigSign^[N]) (g := bigSign^[M]), ← Function.iterate_add,
            add_comm]
      have hder : ∀ x y, J (x * y) = J x * y + (bigSign^[M + N] x) * J y := fun x y ↦ by
        have hab : bigBracket a b ∈ bigHomog (M + N - 2) := bigBracket_mem_bigHomog ha hb
        dsimp only [J]
        rw [bigBracket_mul_right_sign hb, map_add,
          bigBracket_mul_right_sign ha, bigBracket_mul_right_sign ha,
          bigBracket_mul_right_sign hab,
          bigBracket_mul_right_sign ha, map_add,
          bigBracket_mul_right_sign hb, bigBracket_mul_right_sign hb,
          bigSign_iter_bigBracket hb, bigSign_iter_bigBracket ha,
          hiter_ab, hiter_add, hiter_comm]
        have hsign : ((-1 : ℝ) ^ (M * N)) * ((-1 : ℝ) ^ (M * N)) = 1 := by
          rw [← mul_pow]; norm_num
        have hmn : ((-1 : ℝ) ^ (N * M)) = (-1 : ℝ) ^ (M * N) := by rw [mul_comm]
        simp only [hmn, smul_add, smul_mul_assoc, mul_smul_comm, smul_smul, hsign, one_smul,
          sub_mul, mul_sub]
        abel
      induction c using ExteriorAlgebra.induction with
      | algebraMap r => simp [J]
      | ι w => dsimp only [J]; rw [hgen w]; abel
      | mul x y hx hy => rw [hder x y, hx, hy, zero_mul, mul_zero, add_zero]
      | add x y hx hy =>
        have hadd : J (x + y) = J x + J y := by
          dsimp only [J]; simp only [map_add, smul_add]; abel
        rw [hadd, hx, hy, add_zero]

private lemma neg_one_pow_sub_two (k t : ℕ) (ht : 2 ≤ t) :
    ((-1 : ℝ) ^ (k * (t - 2))) = (-1 : ℝ) ^ (k * t) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [Nat.add_sub_cancel_left, Nat.mul_add, pow_add, mul_comm k 2, pow_mul]
  norm_num

private lemma bigBracket_jacobi_cyclic {m n p : ℕ} {a b c : BigAlgebra V}
    (ha : a ∈ bigHomog m) (hb : b ∈ bigHomog n) (hc : c ∈ bigHomog p)
    (h : bigBracket c (bigBracket a b) =
      bigBracket (bigBracket c a) b + ((-1 : ℝ) ^ (p * m)) • bigBracket a (bigBracket c b)) :
    bigBracket a (bigBracket b c) =
      bigBracket (bigBracket a b) c + ((-1 : ℝ) ^ (m * n)) • bigBracket b (bigBracket a c) := by
  cases m with
  | zero =>
    simp [bigBracket_of_mem_bigHomog_zero_left ha]
  | succ m =>
    cases n with
    | zero =>
      simp [bigBracket_of_mem_bigHomog_zero_left hb, bigBracket_of_mem_bigHomog_zero_right _ hb]
    | succ n =>
      cases p with
      | zero =>
        simp [bigBracket_of_mem_bigHomog_zero_right _ hc]
      | succ p =>
        set M := m + 1
        set N := n + 1
        set P := p + 1
        have hab := bigBracket_mem_bigHomog ha hb
        have hca := bigBracket_mem_bigHomog hc ha
        have h1 : bigBracket c (bigBracket a b) =
            -((-1 : ℝ) ^ (P * (M + N))) • bigBracket (bigBracket a b) c := by
          rw [bigBracket_anticomm hc hab, neg_one_pow_sub_two P (M + N) (by omega)]
        have h2 : bigBracket (bigBracket c a) b =
            ((-1 : ℝ) ^ (P * M + (P + M) * N)) • bigBracket b (bigBracket a c) := by
          rw [bigBracket_anticomm hca hb, bigBracket_anticomm hc ha, neg_smul, map_smul,
            neg_smul, smul_neg, neg_neg, smul_smul,
            mul_comm (P + M - 2) N, neg_one_pow_sub_two N (P + M) (by omega),
            mul_comm N (P + M), ← pow_add, add_comm]
        have h3 : ((-1 : ℝ) ^ (P * M)) • bigBracket a (bigBracket c b) =
            -((-1 : ℝ) ^ (P * M + P * N)) • bigBracket a (bigBracket b c) := by
          rw [bigBracket_anticomm hc hb, neg_smul, map_neg, map_smul, smul_neg, smul_smul,
            ← pow_add, ← neg_smul]
        rw [h1, h2, h3] at h
        have hmul := congrArg (((-1 : ℝ) ^ (P * (M + N))) • ·) h
        have hs1 : ((-1 : ℝ) ^ (P * (M + N))) * ((-1 : ℝ) ^ (P * (M + N))) = 1 := by
          rw [← mul_pow]; norm_num
        have hs2 : ((-1 : ℝ) ^ (P * (M + N))) * ((-1 : ℝ) ^ (P * M + (P + M) * N)) =
            (-1 : ℝ) ^ (M * N) := by
          rw [← pow_add]
          have heq : P * (M + N) + (P * M + (P + M) * N) = M * N + 2 * (P * M + P * N) := by ring
          rw [heq, pow_add, pow_mul]; norm_num
        have hs3 : ((-1 : ℝ) ^ (P * (M + N))) * ((-1 : ℝ) ^ (P * M + P * N)) = 1 := by
          rw [← pow_add]
          have heq : P * (M + N) + (P * M + P * N) = 2 * (P * M + P * N) := by ring
          rw [heq, pow_mul]; norm_num
        simp only [smul_add, neg_smul, smul_neg, smul_smul, hs1, hs2, hs3, one_smul] at hmul
        have hstep :=
          congrArg (· + bigBracket (bigBracket a b) c + bigBracket a (bigBracket b c)) hmul
        have hL : -bigBracket (bigBracket a b) c + bigBracket (bigBracket a b) c +
            bigBracket a (bigBracket b c) = bigBracket a (bigBracket b c) := by abel
        have hR : ((-1 : ℝ) ^ (M * N) • bigBracket b (bigBracket a c) +
              -bigBracket a (bigBracket b c)) +
            bigBracket (bigBracket a b) c + bigBracket a (bigBracket b c) =
            bigBracket (bigBracket a b) c +
              (-1 : ℝ) ^ (M * N) • bigBracket b (bigBracket a c) := by abel
        rw [hL, hR] at hstep
        exact hstep

/-- Graded Jacobi identity of the Big Bracket. -/
theorem bigBracket_jacobi {m n : ℕ} {a b : BigAlgebra V}
    (ha : a ∈ bigHomog m) (hb : b ∈ bigHomog n) (c : BigAlgebra V) :
    bigBracket a (bigBracket b c) =
      bigBracket (bigBracket a b) c +
        ((-1 : ℝ) ^ (m * n)) • bigBracket b (bigBracket a c) := by
  have hι1 : ∀ u v w : Module.Dual ℝ V × V,
      bigBracket (ExteriorAlgebra.ι ℝ u)
        (bigBracket (ExteriorAlgebra.ι ℝ v) (ExteriorAlgebra.ι ℝ w)) =
        bigBracket (bigBracket (ExteriorAlgebra.ι ℝ u) (ExteriorAlgebra.ι ℝ v))
          (ExteriorAlgebra.ι ℝ w) +
          ((-1 : ℝ) ^ (1 * 1)) •
            bigBracket (ExteriorAlgebra.ι ℝ v)
              (bigBracket (ExteriorAlgebra.ι ℝ u) (ExteriorAlgebra.ι ℝ w)) := by
    intro u v w
    have h0 : ∀ x y : Module.Dual ℝ V × V,
        bigBracket (ExteriorAlgebra.ι ℝ x) (ExteriorAlgebra.ι ℝ y) ∈ bigHomog 0 := fun x y ↦
      bigBracket_mem_bigHomog (ι_mem_bigHomog_one x) (ι_mem_bigHomog_one y)
    rw [bigBracket_of_mem_bigHomog_zero_right _ (h0 v w),
      bigBracket_of_mem_bigHomog_zero_left (h0 u v),
      bigBracket_of_mem_bigHomog_zero_right _ (h0 u w)]
    simp
  have hι2 : ∀ (u v : Module.Dual ℝ V × V) (z : BigAlgebra V),
      bigBracket (ExteriorAlgebra.ι ℝ u) (bigBracket (ExteriorAlgebra.ι ℝ v) z) =
        bigBracket (bigBracket (ExteriorAlgebra.ι ℝ u) (ExteriorAlgebra.ι ℝ v)) z +
          ((-1 : ℝ) ^ (1 * 1)) •
            bigBracket (ExteriorAlgebra.ι ℝ v) (bigBracket (ExteriorAlgebra.ι ℝ u) z) := fun u v z ↦
    bigBracket_jacobi_of_gens (ι_mem_bigHomog_one u) (ι_mem_bigHomog_one v) (hι1 u v) z
  have h1 : ∀ {k : ℕ} {x : BigAlgebra V} (_ : x ∈ bigHomog k) (u : Module.Dual ℝ V × V)
      (z : BigAlgebra V),
      bigBracket x (bigBracket (ExteriorAlgebra.ι ℝ u) z) =
        bigBracket (bigBracket x (ExteriorAlgebra.ι ℝ u)) z +
          ((-1 : ℝ) ^ (k * 1)) • bigBracket (ExteriorAlgebra.ι ℝ u) (bigBracket x z) := by
    intro k x hx u z
    refine bigBracket_jacobi_of_gens hx (ι_mem_bigHomog_one u) (fun v ↦ ?_) z
    exact bigBracket_jacobi_cyclic hx (ι_mem_bigHomog_one u) (ι_mem_bigHomog_one v)
      (bigBracket_jacobi_cyclic (ι_mem_bigHomog_one v) hx (ι_mem_bigHomog_one u)
        (hι2 u v x))
  refine bigBracket_jacobi_of_gens ha hb (fun w ↦ ?_) c
  exact bigBracket_jacobi_cyclic ha hb (ι_mem_bigHomog_one w)
    (bigBracket_jacobi_cyclic (ι_mem_bigHomog_one w) ha hb (h1 hb w a))

/-- Uniqueness (basis-independence) of the Big Bracket: any bilinear map satisfying
properties (i)–(iii) and graded anticommutativity equals `bigBracket`. -/
theorem bigBracket_unique (B : BigAlgebra V →ₗ[ℝ] BigAlgebra V →ₗ[ℝ] BigAlgebra V)
    (hvec : ∀ c₁ c₂ u v,
      B (algebraMap ℝ (BigAlgebra V) c₁ + bigInr u)
        (algebraMap ℝ (BigAlgebra V) c₂ + bigInr v) = 0)
    (hdual : ∀ c₁ c₂ α β,
      B (algebraMap ℝ (BigAlgebra V) c₁ + bigInl α)
        (algebraMap ℝ (BigAlgebra V) c₂ + bigInl β) = 0)
    (hpair : ∀ v α, B (bigInr v) (bigInl α) = algebraMap ℝ (BigAlgebra V) (α v))
    (hder : ∀ {m n : ℕ} {a b : BigAlgebra V}, a ∈ bigHomog m → b ∈ bigHomog n →
      ∀ c : BigAlgebra V,
        B a (b * c) = B a b * c + ((-1 : ℝ) ^ (m * n)) • (b * B a c))
    (hanti : ∀ {m n : ℕ} {a b : BigAlgebra V}, a ∈ bigHomog m → b ∈ bigHomog n →
      B a b = -((-1 : ℝ) ^ (m * n)) • B b a) :
    B = bigBracket := by
  have hB1 : ∀ {m : ℕ} {a : BigAlgebra V}, a ∈ bigHomog m → B a 1 = 0 := by
    intro m a ha
    have h := hder ha one_mem_bigHomog_zero 1
    simp only [mul_one, mul_zero, pow_zero, one_smul, one_mul] at h
    have hsub := congrArg (· - B a 1) h
    simpa using hsub.symm
  have hgen_eq : ∀ u w : Module.Dual ℝ V × V,
      B (ExteriorAlgebra.ι ℝ u) (ExteriorAlgebra.ι ℝ w) =
        bigBracket (ExteriorAlgebra.ι ℝ u) (ExteriorAlgebra.ι ℝ w) := by
    intro u w
    have hu : ExteriorAlgebra.ι ℝ u = bigInl u.1 + bigInr u.2 := by
      rw [bigInl_apply, bigInr_apply, ← map_add]; congr 1; ext <;> simp
    have hw : ExteriorAlgebra.ι ℝ w = bigInl w.1 + bigInr w.2 := by
      rw [bigInl_apply, bigInr_apply, ← map_add]; congr 1; ext <;> simp
    have hll : B (bigInl u.1) (bigInl w.1) = 0 := by
      simpa using hdual 0 0 u.1 w.1
    have hrr : B (bigInr u.2) (bigInr w.2) = 0 := by
      simpa using hvec 0 0 u.2 w.2
    have hlr : B (bigInl u.1) (bigInr w.2) = algebraMap ℝ (BigAlgebra V) (u.1 w.2) := by
      rw [hanti (bigInl_mem_bigHomog_one u.1) (bigInr_mem_bigHomog_one w.2), hpair]
      simp
    rw [hu, hw]
    simp only [map_add, LinearMap.add_apply, hll, hrr, hlr, hpair,
      bigBracket_bigInl_bigInl, bigBracket_bigInr_bigInr,
      bigBracket_bigInl_bigInr, bigBracket_bigInr_bigInl]
  have hhom_ind : ∀ (P : BigAlgebra V → Prop),
      (∀ {k : ℕ} {z : BigAlgebra V}, z ∈ bigHomog k → P z) →
      P 0 → (∀ {x y}, P x → P y → P (x + y)) → ∀ z : BigAlgebra V, P z := by
    intro P hP h0 hadd z
    have hex : ∀ w : BigAlgebra V, ∃ L : List (BigAlgebra V),
        (∀ x ∈ L, ∃ k, x ∈ bigHomog k) ∧ w = L.sum := fun w ↦ by
      induction w using ExteriorAlgebra.induction with
      | algebraMap r =>
        exact ⟨[algebraMap ℝ (BigAlgebra V) r], by
          intro x hx; rw [List.mem_singleton.mp hx]; exact ⟨0, algebraMap_mem_bigHomog_zero r⟩,
          by simp⟩
      | ι u =>
        exact ⟨[ExteriorAlgebra.ι ℝ u], by
          intro x hx; rw [List.mem_singleton.mp hx]; exact ⟨1, ι_mem_bigHomog_one u⟩, by simp⟩
      | mul p q hp hq =>
        rcases hp with ⟨L₁, hL₁, rfl⟩
        rcases hq with ⟨L₂, hL₂, rfl⟩
        refine ⟨L₁.flatMap (fun x ↦ L₂.map (fun y ↦ x * y)), ?_, ?_⟩
        · intro z hz
          rw [List.mem_flatMap] at hz
          rcases hz with ⟨x, hx, hz⟩
          rw [List.mem_map] at hz
          rcases hz with ⟨y, hy, rfl⟩
          obtain ⟨k₁, hk₁⟩ := hL₁ x hx
          obtain ⟨k₂, hk₂⟩ := hL₂ y hy
          exact ⟨k₁ + k₂, mul_mem_bigHomog hk₁ hk₂⟩
        · clear hL₁ hL₂
          induction L₁ with
          | nil => simp
          | cons a as ih =>
            simp only [List.sum_cons, add_mul, List.flatMap_cons, List.sum_append, ih]
            congr 1
            clear ih
            induction L₂ with
            | nil => simp
            | cons b bs ih2 => simp [mul_add, ih2]
      | add p q hp hq =>
        rcases hp with ⟨L₁, hL₁, rfl⟩
        rcases hq with ⟨L₂, hL₂, rfl⟩
        exact ⟨L₁ ++ L₂, fun x hx ↦ (List.mem_append.mp hx).elim (hL₁ x) (hL₂ x),
          (List.sum_append).symm⟩
    obtain ⟨L, hL, rfl⟩ := hex z
    induction L with
    | nil => exact h0
    | cons a as ih =>
      rw [List.sum_cons]
      obtain ⟨k, hk⟩ := hL a List.mem_cons_self
      exact hadd (hP hk) (ih fun x hx ↦ hL x (List.mem_cons_of_mem _ hx))
  have hright : ∀ {m : ℕ} {a : BigAlgebra V}, a ∈ bigHomog m →
      (∀ w, B a (ExteriorAlgebra.ι ℝ w) = bigBracket a (ExteriorAlgebra.ι ℝ w)) →
      ∀ c : BigAlgebra V, B a c = bigBracket a c := by
    intro m a ha hgw c
    have hhom : ∀ {k : ℕ} {z : BigAlgebra V}, z ∈ bigHomog k → B a z = bigBracket a z := by
      intro k
      induction k with
      | zero =>
        intro z hz
        rw [bigHomog_zero] at hz
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
        · rintro _ rfl; rw [hB1 ha, bigBracket_one_right]
        · simp
        · intro x y _ _ hx hy; rw [map_add, map_add, hx, hy]
        · intro r x _ hx; rw [map_smul, map_smul, hx]
      | succ k ih =>
        intro z hz
        rw [bigHomog_succ] at hz
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
        · rintro _ ⟨w, z', hz', rfl⟩
          rw [hder ha (ι_mem_bigHomog_one w) z', bigBracket_mul_right ha (ι_mem_bigHomog_one w) z',
            hgw w, ih hz']
        · simp
        · intro x y _ _ hx hy; rw [map_add, map_add, hx, hy]
        · intro r x _ hx; rw [map_smul, map_smul, hx]
    exact hhom_ind (fun z ↦ B a z = bigBracket a z) (fun hz ↦ hhom hz) (by simp)
      (fun hx hy ↦ by rw [map_add, map_add, hx, hy]) c
  have hι_left : ∀ u c, B (ExteriorAlgebra.ι ℝ u) c = bigBracket (ExteriorAlgebra.ι ℝ u) c :=
    fun u ↦ hright (ι_mem_bigHomog_one u) (hgen_eq u)
  ext a c
  exact hhom_ind (fun z ↦ B z c = bigBracket z c)
    (fun {_ z} hz ↦ hright hz (fun w ↦ by
      rw [hanti hz (ι_mem_bigHomog_one w), bigBracket_anticomm hz (ι_mem_bigHomog_one w),
        hι_left w z]) c)
    (by simp) (fun hx hy ↦ by simp [map_add, LinearMap.add_apply, hx, hy]) a

end BigBracketDef


end Papers.arxiv_2310_12966
