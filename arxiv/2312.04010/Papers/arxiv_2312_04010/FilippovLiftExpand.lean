module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junyuan Huang, Xueqing Chen, Zhiqi Chen,
   Ming Ding, "On a conjecture of transposed Poisson $n$-Lie algebras", arXiv:2312.04010,
   https://arxiv.org/abs/2312.04010v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_04010.DerivationCalculus

import Mathlib.Tactic.FinCases

/-!
# Filippov Identity Expansions for Wronskian Lifts (Section 3 of arXiv:2312.04010v1)

Left-hand and right-hand expansions of the Filippov fundamental identity for the Wronskian lift
`μ.wronskianLift D` in the proof of Theorem 3.3 of Junyuan Huang, Xueqing Chen,
Zhiqi Chen, and Ming Ding, *On a conjecture of transposed Poisson $n$-Lie algebras*
(`arXiv:2312.04010v1`):

* `wronskian_filippov_lhs_expand`: expands `μ.wronskianLift D (Fin.cons (μ.wronskianLift D y) x)`
  into three sums (`L₁ + L₂ + L₃`).
* `wronskian_filippov_rhs_expand`: expands
  `∑ k, (-1)^k • μ.wronskianLift D (Fin.cons (μ.wronskianLift D (Fin.cons (y k) x)) ...)` into the
  seven sums `A₁ + A₂ + A₃ + A₄ + A₅ + A₆ + A₇` using Lemma 3.2(2).

## Main declarations

* `Papers.arxiv_2312_04010.wronskian_filippov_lhs_expand`
* `Papers.arxiv_2312_04010.wronskian_filippov_rhs_expand`

## Source correspondence

From `main.tex` (`arXiv:2312.04010v1`, lines 655--745):
* `\label{lie3.4}` (Theorem 3.3, LHS & RHS expansions): `wronskian_filippov_lhs_expand`,
  `wronskian_filippov_rhs_expand`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_04010

section Helpers

private lemma removeNth_zero_cons {L : Type*} {k : ℕ} (a : L) (v : Fin k → L) :
    (0 : Fin (k + 1)).removeNth (Fin.cons a v : Fin (k + 1) → L) = v := by
  ext i; simp [Fin.removeNth_apply]

private lemma removeNth_succ_cons {L : Type*} {k : ℕ} (i : Fin (k + 1)) (a : L)
    (v : Fin (k + 1) → L) :
    i.succ.removeNth (Fin.cons a v : Fin (k + 2) → L) =
      (Fin.cons a (i.removeNth v) : Fin (k + 1) → L) := by
  ext r
  cases r using Fin.cases with
  | zero => rfl
  | succ r' => simp [Fin.removeNth_apply]

end Helpers

section Expansions

variable {K L : Type*} [Field K] [NonUnitalCommRing L] [Module K L]
  [IsScalarTower K L L] [SMulCommClass K L L]

/-- Expand the left-hand side `μ.wronskianLift D (Fin.cons (μ.wronskianLift D y) x)` of the
Filippov identity for the Wronskian lift into three constituent sums (`L₁ + L₂ + L₃`). -/
theorem wronskian_filippov_lhs_expand {m : ℕ} {μ : L [⋀^Fin (m + 2)]→ₗ[K] L}
    {D : L →ₗ[K] L} (hD_mul : D.IsMulDerivation) (hD_lie : μ.IsNLieDerivation D)
    (y : Fin (m + 3) → L) (x : Fin (m + 2) → L) :
    μ.wronskianLift D (Fin.cons (μ.wronskianLift D y) x) =
      (∑ i : Fin (m + 3), (-1 : ℤ) ^ (i : ℕ) • (D (D (y i)) * μ (i.removeNth y) * μ x)) +
      (∑ i : Fin (m + 3), ∑ k : Fin (m + 3), if k = i then 0 else
        (-1 : ℤ) ^ (i : ℕ) •
          (D (y i) * μ (i.removeNth (Function.update y k (D (y k)))) * μ x)) +
      (∑ i : Fin (m + 3), ∑ j : Fin (m + 2), (-1 : ℤ) ^ ((i : ℕ) + (j : ℕ) + 1) •
        (D (x j) * μ (Fin.cons (D (y i) * μ (i.removeNth y)) (j.removeNth x)))) := by
  rw [AlternatingMap.wronskianLift_cons]
  have hDm : D (μ.wronskianLift D y) =
      ∑ i : Fin (m + 3), (-1 : ℤ) ^ (i : ℕ) •
        (D (D (y i)) * μ (i.removeNth y) + D (y i) * D (μ (i.removeNth y))) := by
    rw [AlternatingMap.wronskianLift_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_zsmul, hD_mul, mul_comm (μ (i.removeNth y)),
      add_comm (D (y i) * D (μ (i.removeNth y)))]
  have hmul : D (μ.wronskianLift D y) * μ x =
      (∑ i : Fin (m + 3), (-1 : ℤ) ^ (i : ℕ) • (D (D (y i)) * μ (i.removeNth y) * μ x)) +
      (∑ i : Fin (m + 3), ∑ k : Fin (m + 3), if k = i then 0 else
        (-1 : ℤ) ^ (i : ℕ) •
          (D (y i) * μ (i.removeNth (Function.update y k (D (y k)))) * μ x)) := by
    rw [hDm, Finset.sum_mul]
    simp_rw [smul_mul_assoc, add_mul, smul_add, Finset.sum_add_distrib]
    congr 1
    have hfactor :
        (∑ i : Fin (m + 3), (-1 : ℤ) ^ (i : ℕ) • (D (y i) * D (μ (i.removeNth y)) * μ x)) =
          (∑ i : Fin (m + 3),
            (-1 : ℤ) ^ (i : ℕ) • (D (y i) * D (μ (i.removeNth y)))) * μ x := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ (smul_mul_assoc _ _ _).symm
    rw [hfactor, lem3_3_deriv_sum_double hD_lie y, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs with hki
    · rw [zero_mul]
    · rw [smul_mul_assoc]
  have hL3 : (∑ j : Fin (m + 2), (-1 : ℤ) ^ ((j : ℕ) + 1) •
        (D (x j) * μ (Fin.cons (μ.wronskianLift D y) (j.removeNth x)))) =
      ∑ i : Fin (m + 3), ∑ j : Fin (m + 2), (-1 : ℤ) ^ ((i : ℕ) + (j : ℕ) + 1) •
        (D (x j) * μ (Fin.cons (D (y i) * μ (i.removeNth y)) (j.removeNth x))) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hlin : μ (Fin.cons (μ.wronskianLift D y) (j.removeNth x)) =
        ∑ i : Fin (m + 3), (-1 : ℤ) ^ (i : ℕ) •
          μ (Fin.cons (D (y i) * μ (i.removeNth y)) (j.removeNth x)) := by
      change μ.rightAdjoint (j.removeNth x) (∑ i : Fin (m + 3), (-1 : ℤ) ^ (i : ℕ) •
        (D (y i) * μ (i.removeNth y))) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ map_zsmul _ _ _
    rw [hlin, Finset.mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_smul_comm, smul_smul, ← pow_add]
    have hexp : (j : ℕ) + 1 + (i : ℕ) = (i : ℕ) + (j : ℕ) + 1 := by ring
    rw [hexp]
  rw [hmul, hL3]

variable [CharZero K]

/-- Expand the right-hand side of the Filippov identity for the Wronskian lift into seven
sums `A₁ + A₂ + A₃ + A₄ + A₅ + A₆ + A₇` via `lem3_3_deriv_sum_triple`. -/
theorem wronskian_filippov_rhs_expand {m : ℕ} {μ : L [⋀^Fin (m + 2)]→ₗ[K] L}
    (hμ : μ.IsTransposedPoissonNLie) {D : L →ₗ[K] L} (hD_mul : D.IsMulDerivation)
    (hD_lie : μ.IsNLieDerivation D) (y : Fin (m + 3) → L) (x : Fin (m + 2) → L) :
    (∑ k : Fin (m + 3), (-1 : ℤ) ^ (k : ℕ) •
        μ.wronskianLift D
          (Fin.cons (μ.wronskianLift D (Fin.cons (y k) x)) (k.removeNth y))) =
      (∑ k : Fin (m + 3), (-1 : ℤ) ^ (k : ℕ) •
        (D (D (y k)) * μ x * μ (k.removeNth y))) +
      (∑ k : Fin (m + 3), ∑ j : Fin (m + 2), (-1 : ℤ) ^ ((k : ℕ) + (j : ℕ) + 1) •
        (D (D (x j)) * μ (Fin.cons (y k) (j.removeNth x)) * μ (k.removeNth y))) +
      (∑ k : Fin (m + 3), ∑ j : Fin (m + 2), ∑ t : Fin (m + 2), if j < t then
        (-1 : ℤ) ^ ((k : ℕ) + 1) •
          (y k * μ (Function.update (Function.update x j (D (x j))) t (D (x t))) *
            μ (k.removeNth y)) else 0) +
      (∑ k : Fin (m + 3), ∑ i : Fin (m + 2), ∑ j : Fin (m + 2), ∑ t : Fin (m + 2),
        if j < t ∧ j ≠ i ∧ t ≠ i then
          (-1 : ℤ) ^ ((k : ℕ) + (i : ℕ)) • (x i * μ (Fin.cons (y k) (i.removeNth
            (Function.update (Function.update x j (D (x j))) t (D (x t))))) *
            μ (k.removeNth y)) else 0) +
      (∑ k : Fin (m + 3), ∑ r : Fin (m + 2), (-1 : ℤ) ^ ((k : ℕ) + (r : ℕ) + 1) •
        (D ((k.removeNth y) r) *
          μ (Fin.cons (D (y k) * μ x) (r.removeNth (k.removeNth y))))) +
      (∑ k : Fin (m + 3), ∑ i : Fin (m + 2), ∑ j : Fin (m + 2), if j = i then 0 else
        (-1 : ℤ) ^ ((k : ℕ) + (i : ℕ)) • (x i * μ (Fin.cons (D (y k))
          (i.removeNth (Function.update x j (D (x j))))) * μ (k.removeNth y))) +
      (∑ k : Fin (m + 3), ∑ r : Fin (m + 2), ∑ j : Fin (m + 2),
        (-1 : ℤ) ^ ((k : ℕ) + (r : ℕ) + (j : ℕ)) • (D ((k.removeNth y) r) *
          μ (Fin.cons (D (x j) * μ (Fin.cons (y k) (j.removeNth x)))
            (r.removeNth (k.removeNth y))))) := by
  have hterm : ∀ k : Fin (m + 3),
      (-1 : ℤ) ^ (k : ℕ) •
        μ.wronskianLift D (Fin.cons (μ.wronskianLift D (Fin.cons (y k) x)) (k.removeNth y)) =
      (-1 : ℤ) ^ (k : ℕ) • (D (D (y k)) * μ x * μ (k.removeNth y)) +
      (∑ j : Fin (m + 2), (-1 : ℤ) ^ ((k : ℕ) + (j : ℕ) + 1) •
        (D (D (x j)) * μ (Fin.cons (y k) (j.removeNth x)) * μ (k.removeNth y))) +
      (∑ j : Fin (m + 2), ∑ t : Fin (m + 2), if j < t then
        (-1 : ℤ) ^ ((k : ℕ) + 1) •
          (y k * μ (Function.update (Function.update x j (D (x j))) t (D (x t))) *
            μ (k.removeNth y)) else 0) +
      (∑ i : Fin (m + 2), ∑ j : Fin (m + 2), ∑ t : Fin (m + 2),
        if j < t ∧ j ≠ i ∧ t ≠ i then
          (-1 : ℤ) ^ ((k : ℕ) + (i : ℕ)) • (x i * μ (Fin.cons (y k) (i.removeNth
            (Function.update (Function.update x j (D (x j))) t (D (x t))))) *
            μ (k.removeNth y)) else 0) +
      (∑ r : Fin (m + 2), (-1 : ℤ) ^ ((k : ℕ) + (r : ℕ) + 1) •
        (D ((k.removeNth y) r) *
          μ (Fin.cons (D (y k) * μ x) (r.removeNth (k.removeNth y))))) +
      (∑ i : Fin (m + 2), ∑ j : Fin (m + 2), if j = i then 0 else
        (-1 : ℤ) ^ ((k : ℕ) + (i : ℕ)) • (x i * μ (Fin.cons (D (y k))
          (i.removeNth (Function.update x j (D (x j))))) * μ (k.removeNth y))) +
      (∑ r : Fin (m + 2), ∑ j : Fin (m + 2),
        (-1 : ℤ) ^ ((k : ℕ) + (r : ℕ) + (j : ℕ)) • (D ((k.removeNth y) r) *
          μ (Fin.cons (D (x j) * μ (Fin.cons (y k) (j.removeNth x)))
            (r.removeNth (k.removeNth y))))) := by
    intro k
    let z : Fin (m + 3) → L := Fin.cons (y k) x
    have hD_inner : D (μ.wronskianLift D z) =
        (D (D (y k)) * μ x + ∑ j : Fin (m + 2), (-1 : ℤ) ^ ((j : ℕ) + 1) •
          (D (D (x j)) * μ (Fin.cons (y k) (j.removeNth x)))) +
        ∑ s : Fin (m + 3), (-1 : ℤ) ^ (s : ℕ) • (D (z s) * D (μ (s.removeNth z))) := by
      have hw : μ.wronskianLift D z =
          D (y k) * μ x + ∑ j : Fin (m + 2), (-1 : ℤ) ^ ((j : ℕ) + 1) •
            (D (x j) * μ (Fin.cons (y k) (j.removeNth x))) :=
        AlternatingMap.wronskianLift_cons μ D (y k) x
      have hj : ∀ j : Fin (m + 2),
          D ((-1 : ℤ) ^ ((j : ℕ) + 1) • (D (x j) * μ (Fin.cons (y k) (j.removeNth x)))) =
            (-1 : ℤ) ^ ((j : ℕ) + 1) • (D (D (x j)) * μ (Fin.cons (y k) (j.removeNth x))) +
            (-1 : ℤ) ^ ((j : ℕ) + 1) •
              (D (x j) * D (μ (Fin.cons (y k) (j.removeNth x)))) := fun j ↦ by
        rw [map_zsmul, hD_mul, mul_comm (μ (Fin.cons (y k) (j.removeNth x))),
          add_comm (D (x j) * D (μ (Fin.cons (y k) (j.removeNth x)))), smul_add]
      rw [hw, map_add, map_sum, hD_mul, mul_comm (μ x)]
      simp_rw [hj, Finset.sum_add_distrib]
      have hsum_z :
          (∑ s : Fin (m + 3), (-1 : ℤ) ^ (s : ℕ) • (D (z s) * D (μ (s.removeNth z)))) =
          D (y k) * D (μ x) + ∑ j : Fin (m + 2), (-1 : ℤ) ^ ((j : ℕ) + 1) •
            (D (x j) * D (μ (Fin.cons (y k) (j.removeNth x)))) := by
        rw [Fin.sum_univ_succ]
        simp only [z, Fin.val_zero, pow_zero, one_smul, Fin.cons_zero, removeNth_zero_cons,
          Fin.val_succ, Fin.cons_succ, removeNth_succ_cons]
      rw [hsum_z]
      abel
    have htrip := lem3_3_deriv_sum_triple hμ hD_lie z
    have htrip₀ : (∑ j : Fin (m + 3), ∑ t : Fin (m + 3),
        if j < t ∧ j ≠ 0 ∧ t ≠ 0 then
          (-1 : ℤ) ^ (((0 : Fin (m + 3)) : ℕ) + 1) •
            (z 0 * μ ((0 : Fin (m + 3)).removeNth
              (Function.update (Function.update z j (D (z j))) t (D (z t))))) else 0) =
        ∑ j : Fin (m + 2), ∑ t : Fin (m + 2), if j < t then
          (-1 : ℤ) ^ (1 : ℕ) • (y k * μ (Function.update (Function.update x j (D (x j))) t
            (D (x t)))) else 0 := by
      rw [Fin.sum_univ_succ]
      have hfst0 : (∑ t : Fin (m + 3), if (0 : Fin (m + 3)) < t ∧
            (0 : Fin (m + 3)) ≠ 0 ∧ t ≠ 0 then
          (-1 : ℤ) ^ (((0 : Fin (m + 3)) : ℕ) + 1) •
            (z 0 * μ ((0 : Fin (m + 3)).removeNth
              (Function.update (Function.update z 0 (D (z 0))) t (D (z t))))) else 0) = 0 :=
        Finset.sum_eq_zero fun t _ ↦ by simp
      rw [hfst0, zero_add]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Fin.sum_univ_succ]
      simp only [Fin.not_lt_zero, false_and, ite_false, zero_add, Fin.succ_lt_succ_iff, ne_eq,
        Fin.succ_ne_zero, not_false_eq_true, and_true, Fin.val_zero, z, Fin.cons_zero,
        Fin.cons_succ, ← Fin.cons_update, removeNth_zero_cons]
    have htrip_i : (∑ i : Fin (m + 2), ∑ j : Fin (m + 3), ∑ t : Fin (m + 3),
        if j < t ∧ j ≠ i.succ ∧ t ≠ i.succ then
          (-1 : ℤ) ^ ((i.succ : ℕ) + 1) • (z i.succ * μ (i.succ.removeNth
            (Function.update (Function.update z j (D (z j))) t (D (z t))))) else 0) =
        (∑ i : Fin (m + 2), ∑ j : Fin (m + 2), if j = i then 0 else
          (-1 : ℤ) ^ (i : ℕ) • (x i * μ (Fin.cons (D (y k))
            (i.removeNth (Function.update x j (D (x j))))))) +
        (∑ i : Fin (m + 2), ∑ j : Fin (m + 2), ∑ t : Fin (m + 2),
          if j < t ∧ j ≠ i ∧ t ≠ i then
            (-1 : ℤ) ^ (i : ℕ) • (x i * μ (Fin.cons (y k) (i.removeNth
              (Function.update (Function.update x j (D (x j))) t (D (x t)))))) else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Fin.sum_univ_succ]
      congr 1
      · rw [Fin.sum_univ_succ]
        simp only [lt_self_iff_false, false_and, ite_false, zero_add]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hpos : (0 : Fin (m + 3)) < j.succ := Fin.succ_pos j
        by_cases hji : j = i
        · subst hji; simp
        · have hsne : j.succ ≠ i.succ := fun h ↦ hji (Fin.succ_inj.mp h)
          have h0 : (0 : Fin (m + 3)) ≠ i.succ := (Fin.succ_ne_zero i).symm
          rw [ite_eq_left ⟨hpos, h0, hsne⟩, ite_eq_right hji]
          simp only [Fin.val_succ, z, Fin.cons_zero, Fin.cons_succ, Fin.update_cons_zero,
            ← Fin.cons_update, removeNth_succ_cons]
          have hexp : (i : ℕ) + 1 + 1 = (i : ℕ) + 2 := rfl
          rw [hexp, pow_add]; simp
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Fin.sum_univ_succ]
        simp only [Fin.not_lt_zero, false_and, ite_false, zero_add]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        simp only [Fin.succ_lt_succ_iff, ne_eq, Fin.succ_inj, Fin.val_succ, z, Fin.cons_succ,
          ← Fin.cons_update, removeNth_succ_cons]
        split_ifs with hcond
        · have hexp : (i : ℕ) + 1 + 1 = (i : ℕ) + 2 := rfl
          rw [hexp, pow_add]; simp
        · rfl
    have htrip0 :
        (∑ s : Fin (m + 3), (-1 : ℤ) ^ (s : ℕ) • (D (z s) * D (μ (s.removeNth z)))) =
          (∑ j : Fin (m + 2), ∑ t : Fin (m + 2), if j < t then
            (-1 : ℤ) ^ (1 : ℕ) • (y k * μ (Function.update (Function.update x j (D (x j))) t
              (D (x t)))) else 0) +
          ((∑ i : Fin (m + 2), ∑ j : Fin (m + 2), if j = i then 0 else
            (-1 : ℤ) ^ (i : ℕ) • (x i * μ (Fin.cons (D (y k))
              (i.removeNth (Function.update x j (D (x j))))))) +
          (∑ i : Fin (m + 2), ∑ j : Fin (m + 2), ∑ t : Fin (m + 2),
            if j < t ∧ j ≠ i ∧ t ≠ i then
              (-1 : ℤ) ^ (i : ℕ) • (x i * μ (Fin.cons (y k) (i.removeNth
                (Function.update (Function.update x j (D (x j))) t (D (x t)))))) else 0)) := by
      calc
        _ = (∑ j : Fin (m + 3), ∑ t : Fin (m + 3),
              if j < t ∧ j ≠ 0 ∧ t ≠ 0 then
                (-1 : ℤ) ^ (((0 : Fin (m + 3)) : ℕ) + 1) •
                  (z 0 * μ ((0 : Fin (m + 3)).removeNth
                    (Function.update (Function.update z j (D (z j))) t (D (z t))))) else 0) +
            (∑ i : Fin (m + 2), ∑ j : Fin (m + 3), ∑ t : Fin (m + 3),
              if j < t ∧ j ≠ i.succ ∧ t ≠ i.succ then
                (-1 : ℤ) ^ ((i.succ : ℕ) + 1) • (z i.succ * μ (i.succ.removeNth
                  (Function.update (Function.update z j (D (z j))) t (D (z t))))) else 0) := by
            rw [htrip, Fin.sum_univ_succ]
        _ = _ := by rw [htrip₀, htrip_i]
    rw [AlternatingMap.wronskianLift_cons]
    have hpart1 : (-1 : ℤ) ^ (k : ℕ) • (D (μ.wronskianLift D z) * μ (k.removeNth y)) =
        (-1 : ℤ) ^ (k : ℕ) • (D (D (y k)) * μ x * μ (k.removeNth y)) +
        (∑ j : Fin (m + 2), (-1 : ℤ) ^ ((k : ℕ) + (j : ℕ) + 1) •
          (D (D (x j)) * μ (Fin.cons (y k) (j.removeNth x)) * μ (k.removeNth y))) +
        (∑ j : Fin (m + 2), ∑ t : Fin (m + 2), if j < t then
          (-1 : ℤ) ^ ((k : ℕ) + 1) •
            (y k * μ (Function.update (Function.update x j (D (x j))) t (D (x t))) *
              μ (k.removeNth y)) else 0) +
        (∑ i : Fin (m + 2), ∑ j : Fin (m + 2), if j = i then 0 else
          (-1 : ℤ) ^ ((k : ℕ) + (i : ℕ)) • (x i * μ (Fin.cons (D (y k))
            (i.removeNth (Function.update x j (D (x j))))) * μ (k.removeNth y))) +
        (∑ i : Fin (m + 2), ∑ j : Fin (m + 2), ∑ t : Fin (m + 2),
          if j < t ∧ j ≠ i ∧ t ≠ i then
            (-1 : ℤ) ^ ((k : ℕ) + (i : ℕ)) • (x i * μ (Fin.cons (y k) (i.removeNth
              (Function.update (Function.update x j (D (x j))) t (D (x t))))) *
              μ (k.removeNth y)) else 0) := by
      rw [hD_inner, htrip0]
      simp only [add_mul, Finset.sum_mul, ite_mul, zero_mul, smul_mul_assoc, smul_add,
        Finset.smul_sum, smul_ite, smul_zero, smul_smul, ← pow_add]
      have h1a : (∑ j : Fin (m + 2), (-1 : ℤ) ^ ((k : ℕ) + ((j : ℕ) + 1)) •
            (D (D (x j)) * μ (Fin.cons (y k) (j.removeNth x)) * μ (k.removeNth y))) =
          ∑ j : Fin (m + 2), (-1 : ℤ) ^ ((k : ℕ) + (j : ℕ) + 1) •
            (D (D (x j)) * μ (Fin.cons (y k) (j.removeNth x)) * μ (k.removeNth y)) := by
        refine Finset.sum_congr rfl fun j _ ↦ by rw [← add_assoc]
      rw [h1a, ← add_assoc, ← add_assoc]
    have hinner : ∀ r : Fin (m + 2),
        μ (Fin.cons (μ.wronskianLift D (Fin.cons (y k) x)) (r.removeNth (k.removeNth y))) =
          μ (Fin.cons (D (y k) * μ x) (r.removeNth (k.removeNth y))) +
          ∑ j : Fin (m + 2), (-1 : ℤ) ^ ((j : ℕ) + 1) •
            μ (Fin.cons (D (x j) * μ (Fin.cons (y k) (j.removeNth x)))
              (r.removeNth (k.removeNth y))) := by
      intro r
      rw [AlternatingMap.wronskianLift_cons]
      change μ.rightAdjoint (r.removeNth (k.removeNth y)) (_ + _) = _
      rw [map_add, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ map_zsmul _ _ _
    have hpart2 : (-1 : ℤ) ^ (k : ℕ) • (∑ r : Fin (m + 2), (-1 : ℤ) ^ ((r : ℕ) + 1) •
          (D ((k.removeNth y) r) * μ (Fin.cons (μ.wronskianLift D z)
            (r.removeNth (k.removeNth y))))) =
        (∑ r : Fin (m + 2), (-1 : ℤ) ^ ((k : ℕ) + (r : ℕ) + 1) •
          (D ((k.removeNth y) r) *
            μ (Fin.cons (D (y k) * μ x) (r.removeNth (k.removeNth y))))) +
        (∑ r : Fin (m + 2), ∑ j : Fin (m + 2), (-1 : ℤ) ^ ((k : ℕ) + (r : ℕ) + (j : ℕ)) •
          (D ((k.removeNth y) r) *
            μ (Fin.cons (D (x j) * μ (Fin.cons (y k) (j.removeNth x)))
              (r.removeNth (k.removeNth y))))) := by
      rw [Finset.smul_sum]
      have hr : ∀ r : Fin (m + 2), (-1 : ℤ) ^ (k : ℕ) • ((-1 : ℤ) ^ ((r : ℕ) + 1) •
            (D ((k.removeNth y) r) * μ (Fin.cons (μ.wronskianLift D (Fin.cons (y k) x))
              (r.removeNth (k.removeNth y))))) =
          (-1 : ℤ) ^ ((k : ℕ) + (r : ℕ) + 1) •
            (D ((k.removeNth y) r) *
              μ (Fin.cons (D (y k) * μ x) (r.removeNth (k.removeNth y)))) +
          ∑ j : Fin (m + 2), (-1 : ℤ) ^ ((k : ℕ) + (r : ℕ) + (j : ℕ)) •
            (D ((k.removeNth y) r) *
              μ (Fin.cons (D (x j) * μ (Fin.cons (y k) (j.removeNth x)))
                (r.removeNth (k.removeNth y)))) := fun r ↦ by
        rw [hinner r, mul_add, smul_add, smul_add, Finset.mul_sum, Finset.smul_sum,
          Finset.smul_sum]
        congr 1
        · rw [smul_smul, ← pow_add, ← add_assoc (k : ℕ)]
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [mul_smul_comm, smul_smul, smul_smul, ← pow_add, ← pow_add]
          have hexp : (k : ℕ) + ((r : ℕ) + 1) + ((j : ℕ) + 1) =
              (k : ℕ) + (r : ℕ) + (j : ℕ) + 2 := by ring
          rw [hexp, pow_add]; norm_num
      simp_rw [show z = Fin.cons (y k) x from rfl, hr, Finset.sum_add_distrib]
    rw [smul_add, hpart1, hpart2]
    ac_rfl
  simp_rw [hterm, Finset.sum_add_distrib]

end Expansions

end Papers.arxiv_2312_04010
