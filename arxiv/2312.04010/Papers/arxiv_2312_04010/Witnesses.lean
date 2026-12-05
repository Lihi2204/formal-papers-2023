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

public import Papers.arxiv_2312_04010.MainTheorem
public import Mathlib.Algebra.MvPolynomial.PDeriv

import Mathlib.Tactic.FinCases

/-!
# Multivariate Polynomial Witnesses for Transposed Poisson $n$-Lie Algebras

Infinite family of non-degenerate strong transposed Poisson `(m + 2)`-Lie algebras and common
derivations on `MvPolynomial (Fin (m + 1)) K` over any characteristic-zero field `K`, verifying
joint non-vacuity of the standing hypotheses and Theorem 3.4 at every arity `n = m + 2 ≥ 2`.

## Main declarations

* `Papers.arxiv_2312_04010.mvPolyNLieBracketAux`
* `Papers.arxiv_2312_04010.mvPolyNLieBracket`
* `Papers.arxiv_2312_04010.isNLieDerivation_pderiv_mvPolyNLieBracket`
* `Papers.arxiv_2312_04010.isStrongTransposedPoissonNLie_mvPolyNLieBracket`
* `Papers.arxiv_2312_04010.mvPolyNLieBracket_eval_ne_zero`
* `Papers.arxiv_2312_04010.witness_mvPoly_strong_transposed_poisson`
* `Papers.arxiv_2312_04010.witness_mvPoly_eval_ne_zero`
* `Papers.arxiv_2312_04010.witness_mvPoly_wronskianLift_ne_zero`

## Source correspondence

Companion joint-satisfiability and non-degeneracy witnesses for `arXiv:2312.04010`
(`arXiv:2312.04010v1`, Sections 2--3).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_04010

section PolynomialHierarchy

private lemma pderiv_isNLieDerivation_transposedBracket {K : Type*} [Field K] {N : ℕ}
    (k j : Fin N) :
    (AlternatingMap.ofSkewBilinear (MvPolynomial.pderiv (R := K) j).transposedBracket
      (fun x ↦ (MvPolynomial.pderiv (R := K) j).transposedBracket_apply x x ▸
        sub_self _)).IsNLieDerivation
      (MvPolynomial.pderiv (R := K) k).toLinearMap := by
  intro x
  rw [Fin.sum_univ_two]
  have hx0 : Function.update x 0 ((MvPolynomial.pderiv (R := K) k).toLinearMap (x 0)) =
      ![(MvPolynomial.pderiv (R := K) k) (x 0), x 1] := by ext i; fin_cases i <;> rfl
  have hx1 : Function.update x 1 ((MvPolynomial.pderiv (R := K) k).toLinearMap (x 1)) =
      ![x 0, (MvPolynomial.pderiv (R := K) k) (x 1)] := by ext i; fin_cases i <;> rfl
  rw [hx0, hx1]
  change (MvPolynomial.pderiv k) (x 0 * (MvPolynomial.pderiv j) (x 1) -
      x 1 * (MvPolynomial.pderiv j) (x 0)) =
    ((MvPolynomial.pderiv k) (x 0) * (MvPolynomial.pderiv j) (x 1) -
      x 1 * (MvPolynomial.pderiv j) ((MvPolynomial.pderiv k) (x 0))) +
    (x 0 * (MvPolynomial.pderiv j) ((MvPolynomial.pderiv k) (x 1)) -
      (MvPolynomial.pderiv k) (x 1) * (MvPolynomial.pderiv j) (x 0))
  simp only [map_sub, Derivation.leibniz, smul_eq_mul, MvPolynomial.pderiv_comm k j]
  ring

/-- Auxiliary `r`-step iterated Wronskian bracket on `MvPolynomial (Fin N) K` (`N ≥ 1`), starting
from `(pderiv 0).transposedBracket` at `r = 0` and lifting by `pderiv (Fin.ofNat N (r + 1))`. -/
@[expose] noncomputable def mvPolyNLieBracketAux (K : Type*) [Field K] (N : ℕ) [NeZero N] :
    (r : ℕ) → (MvPolynomial (Fin N) K) [⋀^Fin (r + 2)]→ₗ[K] MvPolynomial (Fin N) K
  | 0 => AlternatingMap.ofSkewBilinear (MvPolynomial.pderiv (R := K) (0 : Fin N)).transposedBracket
      (fun x ↦ (MvPolynomial.pderiv (R := K) (0 : Fin N)).transposedBracket_apply x x ▸
        sub_self _)
  | r + 1 => (mvPolyNLieBracketAux K N r).wronskianLift
      (MvPolynomial.pderiv (R := K) (Fin.ofNat N (r + 1))).toLinearMap

/-- Base case evaluation (`r = 0`) for `mvPolyNLieBracketAux`. -/
@[simp, grind =] theorem mvPolyNLieBracketAux_zero (K : Type*) [Field K] (N : ℕ) [NeZero N] :
    mvPolyNLieBracketAux K N 0 =
      AlternatingMap.ofSkewBilinear (MvPolynomial.pderiv (R := K) (0 : Fin N)).transposedBracket
        (fun x ↦ (MvPolynomial.pderiv (R := K) (0 : Fin N)).transposedBracket_apply x x ▸
          sub_self _) :=
  rfl

/-- Inductive step (`r + 1`) for `mvPolyNLieBracketAux`. -/
@[simp, grind =] theorem mvPolyNLieBracketAux_succ (K : Type*) [Field K] (N : ℕ) [NeZero N]
    (r : ℕ) :
    mvPolyNLieBracketAux K N (r + 1) =
      (mvPolyNLieBracketAux K N r).wronskianLift
        (MvPolynomial.pderiv (R := K) (Fin.ofNat N (r + 1))).toLinearMap :=
  rfl

/-- Canonical strong transposed Poisson `(m + 2)`-Lie bracket on `MvPolynomial (Fin (m + 1)) K`
constructed by `m` iterated Wronskian lifts with respect to coordinate partial derivatives. -/
@[expose] noncomputable def mvPolyNLieBracket (K : Type*) [Field K] (m : ℕ) :
    (MvPolynomial (Fin (m + 1)) K) [⋀^Fin (m + 2)]→ₗ[K] MvPolynomial (Fin (m + 1)) K :=
  mvPolyNLieBracketAux K (m + 1) m

/-- Definitional unfolding of `mvPolyNLieBracket`. -/
theorem mvPolyNLieBracket_def (K : Type*) [Field K] (m : ℕ) :
    mvPolyNLieBracket K m = mvPolyNLieBracketAux K (m + 1) m :=
  rfl

/-- For every `k : Fin N` and `r : ℕ`, `pderiv k` is an `(r + 2)`-Lie derivation of
`mvPolyNLieBracketAux K N r`. -/
theorem isNLieDerivation_pderiv_mvPolyNLieBracketAux (K : Type*) [Field K] (N : ℕ) [NeZero N]
    (k : Fin N) :
    ∀ r : ℕ, (mvPolyNLieBracketAux K N r).IsNLieDerivation
      (MvPolynomial.pderiv (R := K) k).toLinearMap
  | 0 => pderiv_isNLieDerivation_transposedBracket k 0
  | r + 1 => by
      refine (isNLieDerivation_pderiv_mvPolyNLieBracketAux K N k r).wronskianLift_of_comm
        (MvPolynomial.pderiv (R := K) k).isMulDerivation ?_
      exact LinearMap.ext fun p ↦ MvPolynomial.pderiv_comm k (Fin.ofNat N (r + 1)) p

/-- Every `MvPolynomial.pderiv k` is an `(m + 2)`-Lie derivation of `mvPolyNLieBracket K m`. -/
theorem isNLieDerivation_pderiv_mvPolyNLieBracket (K : Type*) [Field K] (m : ℕ)
    (k : Fin (m + 1)) :
    (mvPolyNLieBracket K m).IsNLieDerivation (MvPolynomial.pderiv (R := K) k).toLinearMap :=
  isNLieDerivation_pderiv_mvPolyNLieBracketAux K (m + 1) k m

/-- Over any field `K` of characteristic `0`, `mvPolyNLieBracketAux K N r` is a strong transposed
Poisson `(r + 2)`-Lie bracket. -/
theorem isStrongTransposedPoissonNLie_mvPolyNLieBracketAux (K : Type*) [Field K] [CharZero K]
    (N : ℕ) [NeZero N] :
    ∀ r : ℕ, IsStrongTransposedPoissonNLie (mvPolyNLieBracketAux K N r)
  | 0 => by
      have h0 : (mvPolyNLieBracketAux K N 0).IsTransposedPoissonNLie :=
        AlternatingMap.isTransposedPoissonNLie_ofSkewBilinear_transposedBracket
          (MvPolynomial.pderiv (R := K) (0 : Fin N))
      exact (remark2_5_binary_isStrong h0).1
  | r + 1 =>
      thm3_5_wronskian_isStrongTransposedPoissonNLie
        (isStrongTransposedPoissonNLie_mvPolyNLieBracketAux K N r)
        (MvPolynomial.pderiv (R := K) (Fin.ofNat N (r + 1))).isMulDerivation
        (isNLieDerivation_pderiv_mvPolyNLieBracketAux K N (Fin.ofNat N (r + 1)) r)

/-- Over any field `K` of characteristic `0` and for every `m : ℕ`, `mvPolyNLieBracket K m` is a
strong transposed Poisson `(m + 2)`-Lie bracket on `MvPolynomial (Fin (m + 1)) K`. -/
theorem isStrongTransposedPoissonNLie_mvPolyNLieBracket (K : Type*) [Field K] [CharZero K]
    (m : ℕ) :
    IsStrongTransposedPoissonNLie (mvPolyNLieBracket K m) :=
  isStrongTransposedPoissonNLie_mvPolyNLieBracketAux K (m + 1) m

private lemma mvPolyNLieBracketAux_eval_basis (K : Type*) [Field K] (m : ℕ) :
    ∀ r : ℕ, (hr : r ≤ m) →
      mvPolyNLieBracketAux K (m + 1) r
        (Fin.cons (1 : MvPolynomial (Fin (m + 1)) K) fun s : Fin (r + 1) ↦
          MvPolynomial.X ⟨s, by omega⟩) =
      (-1 : ℤ) ^ (r * (r + 3) / 2) • (1 : MvPolynomial (Fin (m + 1)) K)
  | 0, _ => by
      simp only [mvPolyNLieBracketAux_zero, Nat.zero_mul, Nat.zero_div, pow_zero, one_smul]
      change (1 : MvPolynomial (Fin (m + 1)) K) *
          MvPolynomial.pderiv (0 : Fin (m + 1)) (MvPolynomial.X ⟨0, Nat.succ_pos m⟩) -
        MvPolynomial.X ⟨0, Nat.succ_pos m⟩ * MvPolynomial.pderiv (0 : Fin (m + 1)) 1 = 1
      have h0 : (⟨0, Nat.succ_pos m⟩ : Fin (m + 1)) = 0 := rfl
      rw [h0, MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_one, mul_one, mul_zero, sub_zero]
  | r + 1, hr => by
      let v : Fin (r + 3) → MvPolynomial (Fin (m + 1)) K :=
        Fin.cons 1 fun s : Fin (r + 2) ↦ MvPolynomial.X ⟨s, by omega⟩
      have hof : Fin.ofNat (m + 1) (r + 1) = ⟨r + 1, by omega⟩ := by
        ext; simp [Fin.ofNat, Nat.mod_eq_of_lt (by omega : r + 1 < m + 1)]
      rw [mvPolyNLieBracketAux_succ, AlternatingMap.wronskianLift_apply, Fin.sum_univ_succ]
      have h0 : (MvPolynomial.pderiv (Fin.ofNat (m + 1) (r + 1))) (v 0) = 0 := by
        simp [v]
      change (-1 : ℤ) ^ (0 : ℕ) •
          ((MvPolynomial.pderiv (Fin.ofNat (m + 1) (r + 1))) (v 0) *
            mvPolyNLieBracketAux K (m + 1) r ((0 : Fin (r + 3)).removeNth v)) +
        ∑ x : Fin (r + 2), (-1 : ℤ) ^ ((x.succ : ℕ)) •
          ((MvPolynomial.pderiv (Fin.ofNat (m + 1) (r + 1))) (v x.succ) *
            mvPolyNLieBracketAux K (m + 1) r (x.succ.removeNth v)) = _
      rw [h0, zero_mul, smul_zero, zero_add, Fin.sum_univ_castSucc]
      have hinit : (∑ i : Fin (r + 1), (-1 : ℤ) ^ ((i.castSucc.succ : ℕ)) •
          ((MvPolynomial.pderiv (Fin.ofNat (m + 1) (r + 1))) (v i.castSucc.succ) *
            mvPolyNLieBracketAux K (m + 1) r (i.castSucc.succ.removeNth v))) = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hne : (⟨i, by omega⟩ : Fin (m + 1)) ≠ Fin.ofNat (m + 1) (r + 1) := by
          rw [hof]; intro h; exact absurd (congrArg Fin.val h) (by simp; omega)
        simp only [v, Fin.cons_succ, Fin.val_castSucc, MvPolynomial.pderiv_X_of_ne hne,
          zero_mul, smul_zero]
      have hlast : (Fin.last (r + 1)).succ.removeNth v =
          Fin.cons (1 : MvPolynomial (Fin (m + 1)) K) fun s : Fin (r + 1) ↦
            MvPolynomial.X ⟨s, by omega⟩ := by
        ext k
        cases k using Fin.cases with
        | zero => rfl
        | succ k' => simp [v, Fin.removeNth_apply]
      have hder_last : (MvPolynomial.pderiv (Fin.ofNat (m + 1) (r + 1)))
          (v (Fin.last (r + 1)).succ) = 1 := by
        have heq : (⟨(Fin.last (r + 1) : ℕ), by omega⟩ : Fin (m + 1)) =
            Fin.ofNat (m + 1) (r + 1) := by
          rw [hof]; rfl
        simp only [v, Fin.cons_succ, Fin.val_last]
        change (MvPolynomial.pderiv (Fin.ofNat (m + 1) (r + 1)))
          (MvPolynomial.X ⟨(Fin.last (r + 1) : ℕ), by omega⟩) = 1
        rw [heq]
        exact MvPolynomial.pderiv_X_self _
      rw [hinit, zero_add, hlast, hder_last, one_mul,
        mvPolyNLieBracketAux_eval_basis K m r (by omega), smul_smul, ← pow_add]
      have hexp : ((r + 1 + 1) + r * (r + 3) / 2) = (r + 1) * ((r + 1) + 3) / 2 := by
        have hdiv : (r + 1) * (r + 4) = r * (r + 3) + 2 * (r + 2) := by ring
        rw [hdiv, Nat.add_mul_div_left _ _ (by positivity)]
        ring
      simp only [Fin.val_succ, Fin.val_last, hexp]

/-- Evaluating `mvPolyNLieBracket K m` on `(1, X 0, ..., X m)` yields `±1 ≠ 0`. -/
theorem mvPolyNLieBracket_eval_ne_zero (K : Type*) [Field K] (m : ℕ) :
    mvPolyNLieBracket K m (Fin.cons (1 : MvPolynomial (Fin (m + 1)) K)
      fun i : Fin (m + 1) ↦ MvPolynomial.X i) ≠ 0 := by
  have hev := mvPolyNLieBracketAux_eval_basis K m m le_rfl
  rw [← mvPolyNLieBracket_def K m] at hev
  rw [hev]
  rcases Nat.even_or_odd (m * (m + 3) / 2) with h | h
  · rw [h.neg_one_pow, one_smul]; exact one_ne_zero
  · rw [h.neg_one_pow, neg_one_smul]; exact neg_ne_zero.mpr one_ne_zero

/-- Concrete non-degenerate witness on `MvPolynomial (Fin (m + 1)) ℚ`: for every `m : ℕ`,
`mvPolyNLieBracket ℚ m` is a strong transposed Poisson `(m + 2)`-Lie bracket and every partial
derivative `MvPolynomial.pderiv k` is a common derivation of `MvPolynomial (Fin (m + 1)) ℚ` and
`mvPolyNLieBracket ℚ m`. -/
theorem witness_mvPoly_strong_transposed_poisson (m : ℕ) (k : Fin (m + 1)) :
    IsStrongTransposedPoissonNLie (mvPolyNLieBracket ℚ m) ∧
      (MvPolynomial.pderiv (R := ℚ) k).toLinearMap.IsMulDerivation ∧
        (mvPolyNLieBracket ℚ m).IsNLieDerivation
          (MvPolynomial.pderiv (R := ℚ) k).toLinearMap :=
  ⟨isStrongTransposedPoissonNLie_mvPolyNLieBracket ℚ m,
    (MvPolynomial.pderiv (R := ℚ) k).isMulDerivation,
    isNLieDerivation_pderiv_mvPolyNLieBracket ℚ m k⟩

/-- Non-degeneracy of the polynomial witness at every arity `m + 2 ≥ 2`: evaluating
`mvPolyNLieBracket ℚ m` on `(1, X 0, ..., X m)` yields a nonzero polynomial. -/
theorem witness_mvPoly_eval_ne_zero (m : ℕ) :
    mvPolyNLieBracket ℚ m (Fin.cons (1 : MvPolynomial (Fin (m + 1)) ℚ)
      fun i : Fin (m + 1) ↦ MvPolynomial.X i) ≠ 0 :=
  mvPolyNLieBracket_eval_ne_zero ℚ m

/-- Non-degeneracy of the lifted Wronskian bracket at every arity `m + 3 ≥ 3`: lifting
`mvPolyNLieBracketAux ℚ (m + 2) m` along `pderiv (Fin.ofNat (m + 2) (m + 1))` produces a
nonzero strong transposed Poisson `(m + 3)`-Lie bracket on `MvPolynomial (Fin (m + 2)) ℚ`. -/
theorem witness_mvPoly_wronskianLift_ne_zero (m : ℕ) :
    let μ := mvPolyNLieBracketAux ℚ (m + 2) m
    let D := (MvPolynomial.pderiv (R := ℚ) (Fin.ofNat (m + 2) (m + 1))).toLinearMap
    IsStrongTransposedPoissonNLie μ ∧
      D.IsMulDerivation ∧
      μ.IsNLieDerivation D ∧
      IsStrongTransposedPoissonNLie (μ.wronskianLift D) ∧
      (μ.wronskianLift D) (Fin.cons (1 : MvPolynomial (Fin (m + 2)) ℚ)
        fun i : Fin (m + 2) ↦ MvPolynomial.X i) ≠ 0 := by
  refine ⟨isStrongTransposedPoissonNLie_mvPolyNLieBracketAux ℚ (m + 2) m,
    (MvPolynomial.pderiv (R := ℚ) (Fin.ofNat (m + 2) (m + 1))).isMulDerivation,
    isNLieDerivation_pderiv_mvPolyNLieBracketAux ℚ (m + 2) (Fin.ofNat (m + 2) (m + 1)) m,
    thm3_5_wronskian_isStrongTransposedPoissonNLie
      (isStrongTransposedPoissonNLie_mvPolyNLieBracketAux ℚ (m + 2) m)
      (MvPolynomial.pderiv (R := ℚ) (Fin.ofNat (m + 2) (m + 1))).isMulDerivation
      (isNLieDerivation_pderiv_mvPolyNLieBracketAux ℚ (m + 2) (Fin.ofNat (m + 2) (m + 1)) m),
    ?_⟩
  change mvPolyNLieBracket ℚ (m + 1) (Fin.cons (1 : MvPolynomial (Fin (m + 2)) ℚ)
    fun i : Fin (m + 2) ↦ MvPolynomial.X i) ≠ 0
  exact mvPolyNLieBracket_eval_ne_zero ℚ (m + 1)

end PolynomialHierarchy

end Papers.arxiv_2312_04010
