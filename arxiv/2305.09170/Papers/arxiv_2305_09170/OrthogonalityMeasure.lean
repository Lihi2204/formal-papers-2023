module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ryu Sasaki,
"Multivariate Hahn polynomials and difference equations", arXiv:2305.09170 (v3),
https://arxiv.org/abs/2305.09170. Original paper copyright (c) 2023-2025 Ryu Sasaki,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Sec. 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2305_09170.Operators
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.RingTheory.Polynomial.Pochhammer

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Kummer

/-!
# Hypergeometric Multinomial Orthogonality Measure and Ground State

This module formalizes Section 2.2 and the weighted polynomial inner
product symmetry of Ryu Sasaki, "Multivariate Hahn
polynomials and difference equations" (`arXiv:2305.09170v3`) under standard Lean axioms:

1. **Hypergeometric multinomial distribution**: `hypergeomMultinomialWeight`, positivity for
   positive parameters, normalization `sum_hypergeomMultinomialWeight_eq_one` via the multivariate
   Chu–Vandermonde identity, and detailed balance relations
   for birth-death and coordinate-exchange steps.
2. **Ground state `φ₀ = √W`**: `hahnMultivariateGroundState` on
   `EuclideanSpace ℝ (SimplexLattice n N)`, positivity, unit norm, and the adjacent birth-death
   ground-state ratio `hahnMultivariateGroundState_ratio`.
3. **Weighted polynomial inner product and symmetry**: `hahnWeightedInner` and
   symmetry of `hahnBirthDeathDiffOp`, `subsetExchangeOp`, `hahnMinorDiffOp`, `hahnDiffOpFamily`,
   and `hahnTotalDiffOp`.

## Main declarations

* Weight & ground state: `Papers.arxiv_2305_09170.hypergeomMultinomialWeight`,
  `Papers.arxiv_2305_09170.hypergeomMultinomialWeight_def`,
  `Papers.arxiv_2305_09170.hypergeomMultinomialWeight_pos`,
  `Papers.arxiv_2305_09170.sum_hypergeomMultinomialWeight_eq_one`,
  `Papers.arxiv_2305_09170.hypergeomMultinomialWeight_detailed_balance_bd`,
  `Papers.arxiv_2305_09170.hypergeomMultinomialWeight_detailed_balance_exch`,
  `Papers.arxiv_2305_09170.hahnMultivariateGroundState`,
  `Papers.arxiv_2305_09170.hahnMultivariateGroundState_def`,
  `Papers.arxiv_2305_09170.hahnMultivariateGroundState_apply`,
  `Papers.arxiv_2305_09170.hahnMultivariateGroundState_pos`,
  `Papers.arxiv_2305_09170.inner_self_hahnMultivariateGroundState`,
  `Papers.arxiv_2305_09170.hahnMultivariateGroundState_ratio`.
* Polynomial inner product: `Papers.arxiv_2305_09170.hahnWeightedInner`,
  `Papers.arxiv_2305_09170.hahnWeightedInner_def`,
  `Papers.arxiv_2305_09170.hahnWeightedInner_comm`,
  `Papers.arxiv_2305_09170.hahnWeightedInner_self_nonneg`,
  `Papers.arxiv_2305_09170.hahnWeightedInner_hahnBirthDeathDiffOp_symm`,
  `Papers.arxiv_2305_09170.hahnWeightedInner_subsetExchangeOp_symm`,
  `Papers.arxiv_2305_09170.hahnWeightedInner_hahnMinorDiffOp_symm`,
  `Papers.arxiv_2305_09170.hahnWeightedInner_hahnDiffOpFamily_symm`,
  `Papers.arxiv_2305_09170.hahnWeightedInner_hahnTotalDiffOp_symm`.
-/

@[expose] public section

namespace Papers.arxiv_2305_09170

open MvPolynomial Finset
open scoped Nat

section Helpers

private def simplexLatticeSuccEquiv (n N : ℕ) :
    SimplexLattice (n + 1) N ≃ Σ k : Fin (N + 1), SimplexLattice n (N - k.1) where
  toFun x :=
    have hsum : x.1 0 + ∑ i : Fin n, x.1 i.succ ≤ N := by
      simpa [Fin.sum_univ_succ] using mem_simplexLattice.mp x.2
    ⟨⟨x.1 0, Nat.lt_succ_of_le (Nat.le_of_add_right_le hsum)⟩,
      ⟨Fin.tail x.1, mem_simplexLattice.mpr (by
        change ∑ i : Fin n, x.1 i.succ ≤ N - x.1 0
        omega)⟩⟩
  invFun p :=
    ⟨Fin.cons p.1.1 p.2.1, mem_simplexLattice.mpr (by
      rw [Fin.sum_univ_succ, Fin.cons_zero]
      simp only [Fin.cons_succ]
      have hp1 : p.1.1 ≤ N := Nat.lt_succ_iff.mp p.1.2
      have hp2 : ∑ i : Fin n, p.2.1 i ≤ N - p.1.1 := mem_simplexLattice.mp p.2.2
      omega)⟩
  left_inv x := Subtype.ext (Fin.cons_self_tail x.1)
  right_inv p := by
    rcases p with ⟨⟨k, hk⟩, ⟨y, hy⟩⟩
    refine Sigma.ext (Fin.ext (by simp)) ?_
    refine (Subtype.heq_iff_coe_eq (fun _ ↦ ?_)).mpr ?_
    · simp
    · ext i; simp

private noncomputable def hypergeomMultinomialTerm {n : ℕ} (a : Fin n → ℝ) (b : ℝ) (N : ℕ)
    (x : Fin n → ℕ) : ℝ :=
  ((∏ i : Fin n, (ascPochhammer ℝ (x i)).eval (a i)) *
      (ascPochhammer ℝ (N - ∑ i : Fin n, x i)).eval b) /
    ((∏ i : Fin n, ((x i).factorial : ℝ)) * ((N - ∑ i : Fin n, x i).factorial : ℝ))

private lemma sum_hypergeomMultinomialTerm (n : ℕ) (a : Fin n → ℝ) (b : ℝ) (N : ℕ) :
    ∑ x : SimplexLattice n N, hypergeomMultinomialTerm a b N x.1 =
      (ascPochhammer ℝ N).eval (∑ i : Fin n, a i + b) / (N.factorial : ℝ) := by
  induction n generalizing b N with
  | zero =>
    have huniq : Unique (SimplexLattice 0 N) :=
      { default := ⟨0, zero_mem_simplexLattice 0 N⟩
        uniq := fun x ↦ Subtype.ext (Subsingleton.elim _ _) }
    rw [Fintype.sum_unique]
    simp [hypergeomMultinomialTerm]
  | succ n ih =>
    rw [(Equiv.sum_comp (simplexLatticeSuccEquiv n N).symm
      (fun x : SimplexLattice (n + 1) N ↦ hypergeomMultinomialTerm a b N x.1)).symm,
      Fintype.sum_sigma]
    have hstep :
        ∀ k : Fin (N + 1),
          ∑ y : SimplexLattice n (N - k.1),
              hypergeomMultinomialTerm a b N ((simplexLatticeSuccEquiv n N).symm ⟨k, y⟩).1 =
            ((ascPochhammer ℝ k.1).eval (a 0) / (k.1.factorial : ℝ)) *
              ((ascPochhammer ℝ (N - k.1)).eval (∑ i : Fin n, Fin.tail a i + b) /
                ((N - k.1).factorial : ℝ)) := by
      intro k
      have hterm :
          ∀ y : SimplexLattice n (N - k.1),
            hypergeomMultinomialTerm a b N ((simplexLatticeSuccEquiv n N).symm ⟨k, y⟩).1 =
              ((ascPochhammer ℝ k.1).eval (a 0) / (k.1.factorial : ℝ)) *
                hypergeomMultinomialTerm (Fin.tail a) b (N - k.1) y.1 := by
        intro y
        simp only [simplexLatticeSuccEquiv, Equiv.coe_fn_symm_mk, hypergeomMultinomialTerm,
          Fin.prod_univ_succ, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
        rw [show N - (k.1 + ∑ i : Fin n, y.1 i) = N - k.1 - ∑ i : Fin n, y.1 i by omega]
        change ((ascPochhammer ℝ k.1).eval (a 0) *
              ∏ i : Fin n, (ascPochhammer ℝ (y.1 i)).eval (Fin.tail a i)) *
            (ascPochhammer ℝ (N - k.1 - ∑ i : Fin n, y.1 i)).eval b /
          (((k.1.factorial : ℝ) * ∏ i : Fin n, ((y.1 i).factorial : ℝ)) *
            ((N - k.1 - ∑ i : Fin n, y.1 i).factorial : ℝ)) = _
        ring
      simp_rw [hterm, ← mul_sum, ih]
    simp_rw [hstep]
    rw [Fin.sum_univ_eq_sum_range (fun k ↦
      ((ascPochhammer ℝ k).eval (a 0) / (k.factorial : ℝ)) *
        ((ascPochhammer ℝ (N - k)).eval (∑ i : Fin n, Fin.tail a i + b) /
          ((N - k).factorial : ℝ)))]
    have hchoose :
        ∀ k ∈ range (N + 1),
          ((ascPochhammer ℝ k).eval (a 0) / (k.factorial : ℝ)) *
              ((ascPochhammer ℝ (N - k)).eval (∑ i : Fin n, Fin.tail a i + b) /
                ((N - k).factorial : ℝ)) =
            ((N.choose k : ℝ) * (ascPochhammer ℝ k).eval (a 0) *
                (ascPochhammer ℝ (N - k)).eval (∑ i : Fin n, Fin.tail a i + b)) /
              (N.factorial : ℝ) := by
      intro k hk
      have hkN : k ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hk)
      have hcast :
          ((N.choose k * k.factorial * (N - k).factorial : ℕ) : ℝ) = (N.factorial : ℝ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkN
      push_cast at hcast
      have hk_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
      have hnk_ne : ((N - k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (N - k).factorial_ne_zero
      have hN_ne : (N.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr N.factorial_ne_zero
      rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero hk_ne hnk_ne) hN_ne]
      linear_combination
        (ascPochhammer ℝ k).eval (a 0) *
          (ascPochhammer ℝ (N - k)).eval (∑ i : Fin n, Fin.tail a i + b) * hcast.symm
    rw [sum_congr rfl hchoose, ← sum_div, ← ascPochhammer_eval_add_eq_sum, Fin.sum_univ_succ,
      add_assoc]
    rfl

private def stepPosLattice {n N : ℕ} (x : SimplexLattice n N) (hx : ∑ i, x.1 i < N) (j : Fin n) :
    SimplexLattice n N :=
  ⟨x.1 + Pi.single (M := fun _ ↦ ℕ) j 1, by
    have hsum :
        ∑ i : Fin n, (x.1 + Pi.single (M := fun _ ↦ ℕ) j 1) i = ∑ i : Fin n, x.1 i + 1 := by
      simp [sum_add_distrib, sum_pi_single']
    rw [mem_simplexLattice, hsum]
    omega⟩

private def stepNegLattice {n N : ℕ} (x : SimplexLattice n N) {j : Fin n} (_hj : 0 < x.1 j) :
    SimplexLattice n N :=
  ⟨x.1 - Pi.single (M := fun _ ↦ ℕ) j 1, by
    rw [mem_simplexLattice]
    have hle :
        ∑ i : Fin n, (x.1 - Pi.single (M := fun _ ↦ ℕ) j 1) i ≤ ∑ i : Fin n, x.1 i :=
      sum_le_sum fun i _ ↦ Nat.sub_le _ _
    exact hle.trans (mem_simplexLattice.mp x.2)⟩

private def stepExchLattice {n N : ℕ} (x : SimplexLattice n N) (j k : Fin n) (_hj : 0 < x.1 j) :
    SimplexLattice n N :=
  ⟨x.1 - Pi.single (M := fun _ ↦ ℕ) j 1 + Pi.single (M := fun _ ↦ ℕ) k 1, by
    rw [mem_simplexLattice]
    have hsum :
        ∑ i : Fin n,
            (x.1 - Pi.single (M := fun _ ↦ ℕ) j 1 + Pi.single (M := fun _ ↦ ℕ) k 1) i =
          ∑ i : Fin n, x.1 i := by
      rw [← sum_erase_add univ _ (mem_univ j), ← sum_erase_add univ _ (mem_univ j)]
      by_cases hjk : k = j
      · subst hjk
        refine congrArg₂ (· + ·) (sum_congr rfl fun i hi ↦ ?_) ?_
        · have hij : i ≠ k := (mem_erase.mp hi).1
          simp [hij]
        · simp; omega
      · have hk_er : k ∈ univ.erase j := mem_erase.mpr ⟨hjk, mem_univ k⟩
        rw [← sum_erase_add (univ.erase j) _ hk_er, ← sum_erase_add (univ.erase j) _ hk_er]
        have hrest :
            ∑ i ∈ (univ.erase j).erase k,
                (x.1 - Pi.single (M := fun _ ↦ ℕ) j 1 + Pi.single (M := fun _ ↦ ℕ) k 1) i =
              ∑ i ∈ (univ.erase j).erase k, x.1 i := by
          refine sum_congr rfl fun i hi ↦ ?_
          have hik : i ≠ k := (mem_erase.mp hi).1
          have hij : i ≠ j := (mem_erase.mp (mem_erase.mp hi).2).1
          simp [hij, hik]
        rw [hrest]
        simp [hjk, Ne.symm hjk]
        omega
    rw [hsum]
    exact mem_simplexLattice.mp x.2⟩

private lemma stepPosLattice_cast {n N : ℕ} (x : SimplexLattice n N) (hx : ∑ i, x.1 i < N)
    (j : Fin n) :
    (fun r : Fin n ↦ ((stepPosLattice x hx j).1 r : ℝ)) =
      (fun r : Fin n ↦ (x.1 r : ℝ)) + (Pi.single j 1 : Fin n → ℝ) := by
  ext r
  rcases eq_or_ne j r with rfl | hr
  · simp [stepPosLattice]
  · simp [stepPosLattice, Ne.symm hr]

private lemma stepNegLattice_cast {n N : ℕ} (x : SimplexLattice n N) {j : Fin n} (hj : 0 < x.1 j) :
    (fun r : Fin n ↦ ((stepNegLattice x hj).1 r : ℝ)) =
      (fun r : Fin n ↦ (x.1 r : ℝ)) - (Pi.single j 1 : Fin n → ℝ) := by
  ext r
  rcases eq_or_ne j r with rfl | hr
  · have hsub : (stepNegLattice x hj).1 j = x.1 j - 1 := by simp [stepNegLattice]
    rw [hsub, Pi.sub_apply, Pi.single_eq_same, Nat.cast_sub (Nat.succ_le_of_lt hj), Nat.cast_one]
  · simp [stepNegLattice, Ne.symm hr]

private lemma stepExchLattice_cast {n N : ℕ} (x : SimplexLattice n N) {j k : Fin n}
    (hjk : j ≠ k) (hj : 0 < x.1 j) :
    (fun r : Fin n ↦ ((stepExchLattice x j k hj).1 r : ℝ)) =
      (fun r : Fin n ↦ (x.1 r : ℝ)) - (Pi.single j 1 : Fin n → ℝ) +
        (Pi.single k 1 : Fin n → ℝ) := by
  ext r
  rcases eq_or_ne j r with rfl | hrj
  · simp [stepExchLattice, hjk, Nat.cast_sub (Nat.succ_le_of_lt hj)]
  · rcases eq_or_ne k r with rfl | hrk
    · simp [stepExchLattice, Ne.symm hjk]
    · simp [stepExchLattice, Ne.symm hrj, Ne.symm hrk]

private lemma sum_erase_swap {α : Type*} [DecidableEq α] (S : Finset α) (f : α → α → ℝ) :
    (∑ j ∈ S, ∑ k ∈ S.erase j, f j k) = ∑ j ∈ S, ∑ k ∈ S.erase j, f k j := by
  have h1 :
      (∑ j ∈ S, ∑ k ∈ S.erase j, f j k) =
        ∑ p ∈ (S ×ˢ S).filter (fun p : α × α ↦ p.2 ≠ p.1), f p.1 p.2 := by
    rw [sum_filter, sum_product]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [← sum_filter]; congr 1; ext k; simp [and_comm]
  have h2 :
      (∑ j ∈ S, ∑ k ∈ S.erase j, f k j) =
        ∑ p ∈ (S ×ˢ S).filter (fun p : α × α ↦ p.2 ≠ p.1), f p.2 p.1 := by
    rw [sum_filter, sum_product]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [← sum_filter]; congr 1; ext k; simp [and_comm]
  rw [h1, h2]
  refine sum_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_ ?_
  · intro p hp; simp only [mem_filter, mem_product] at hp ⊢; exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.symm⟩
  · intro p₁ _ p₂ _ heq; exact Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)
  · intro p hp; simp only [mem_filter, mem_product] at hp ⊢
    exact ⟨(p.2, p.1), ⟨⟨hp.1.2, hp.1.1⟩, hp.2.symm⟩, rfl⟩
  · intro _ _; rfl

end Helpers

/-! ### Section 2.2: Hypergeometric Multinomial Distribution and Ground State -/

section OrthogonalityMeasure

/-- The hypergeometric multinomial probability weight
`W(x; a, b, N) = (N! / (∏ x_i! (N - |x|)!)) * (∏ (a_i)_{x_i} (b)_{N - |x|}) / (|a| + b)_N`. -/
noncomputable def hypergeomMultinomialWeight {n : ℕ} (a : Fin n → ℝ) (b : ℝ) (N : ℕ)
    (x : SimplexLattice n N) : ℝ :=
  ((N.factorial : ℝ) /
      ((∏ i : Fin n, ((x.1 i).factorial : ℝ)) * ((N - ∑ i : Fin n, x.1 i).factorial : ℝ))) *
    (((∏ i : Fin n, (ascPochhammer ℝ (x.1 i)).eval (a i)) *
        (ascPochhammer ℝ (N - ∑ i : Fin n, x.1 i)).eval b) /
      (ascPochhammer ℝ N).eval (∑ i : Fin n, a i + b))

/-- Definitional expansion of `hypergeomMultinomialWeight`. -/
theorem hypergeomMultinomialWeight_def {n : ℕ} (a : Fin n → ℝ) (b : ℝ) (N : ℕ)
    (x : SimplexLattice n N) :
    hypergeomMultinomialWeight a b N x =
      ((N.factorial : ℝ) /
          ((∏ i : Fin n, ((x.1 i).factorial : ℝ)) * ((N - ∑ i : Fin n, x.1 i).factorial : ℝ))) *
        (((∏ i : Fin n, (ascPochhammer ℝ (x.1 i)).eval (a i)) *
            (ascPochhammer ℝ (N - ∑ i : Fin n, x.1 i)).eval b) /
          (ascPochhammer ℝ N).eval (∑ i : Fin n, a i + b)) := rfl

/-- Positivity of `hypergeomMultinomialWeight a b N x` when `a i > 0` for all `i` and `b > 0`. -/
theorem hypergeomMultinomialWeight_pos {n : ℕ} {a : Fin n → ℝ} {b : ℝ} {N : ℕ}
    (ha : ∀ i, 0 < a i) (hb : 0 < b) (x : SimplexLattice n N) :
    0 < hypergeomMultinomialWeight a b N x := by
  rw [hypergeomMultinomialWeight_def]
  have hab : 0 < ∑ i : Fin n, a i + b := by
    have hsum : 0 ≤ ∑ i : Fin n, a i := sum_nonneg fun i _ ↦ (ha i).le
    linarith
  refine mul_pos (div_pos (Nat.cast_pos.mpr N.factorial_pos) (mul_pos ?_ ?_))
    (div_pos (mul_pos ?_ ?_) (ascPochhammer_pos N _ hab))
  · exact prod_pos fun i _ ↦ Nat.cast_pos.mpr (x.1 i).factorial_pos
  · exact Nat.cast_pos.mpr (N - ∑ i : Fin n, x.1 i).factorial_pos
  · exact prod_pos fun i _ ↦ ascPochhammer_pos (x.1 i) (a i) (ha i)
  · exact ascPochhammer_pos (N - ∑ i : Fin n, x.1 i) b hb

/-- Normalization of the hypergeometric multinomial distribution: `∑ x : SimplexLattice n N,
W(x; a, b, N) = 1`. -/
theorem sum_hypergeomMultinomialWeight_eq_one {n : ℕ} {a : Fin n → ℝ} {b : ℝ} (N : ℕ)
    (ha : ∀ i, 0 < a i) (hb : 0 < b) :
    ∑ x : SimplexLattice n N, hypergeomMultinomialWeight a b N x = 1 := by
  have hterm :
      ∀ x : SimplexLattice n N,
        hypergeomMultinomialWeight a b N x =
          ((N.factorial : ℝ) / (ascPochhammer ℝ N).eval (∑ i : Fin n, a i + b)) *
            hypergeomMultinomialTerm a b N x.1 := fun x ↦ by
    simp only [hypergeomMultinomialWeight_def, hypergeomMultinomialTerm]
    ring
  simp_rw [hterm, ← mul_sum, sum_hypergeomMultinomialTerm]
  have hab : 0 < ∑ i : Fin n, a i + b := by
    have hsum : 0 ≤ ∑ i : Fin n, a i := sum_nonneg fun i _ ↦ (ha i).le
    linarith
  have hN_ne : (N.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr N.factorial_ne_zero
  have hp_ne : (ascPochhammer ℝ N).eval (∑ i : Fin n, a i + b) ≠ 0 :=
    (ascPochhammer_pos N _ hab).ne'
  rw [div_mul_div_cancel₀ hp_ne, div_self hN_ne]

/-- Birth-death detailed balance `B_j(x) W(x) = D_j(x + e_j) W(x + e_j)` for `∑ i, x.1 i < N`. -/
theorem hypergeomMultinomialWeight_detailed_balance_bd {n : ℕ} (a : Fin n → ℝ) (b : ℝ) {N : ℕ}
    {x : SimplexLattice n N} (hx : ∑ i, x.1 i < N) (j : Fin n) :
    ((N : ℝ) - ∑ i, (x.1 i : ℝ)) * ((x.1 j : ℝ) + a j) *
        hypergeomMultinomialWeight a b N x =
      ((x.1 j : ℝ) + 1) * ((N : ℝ) - ((∑ i, (x.1 i : ℝ)) + 1) + b) *
        hypergeomMultinomialWeight a b N
          ⟨x.1 + (Pi.single j 1 : Fin n → ℕ), by
            have hsum :
                ∑ i : Fin n, (x.1 + (Pi.single j 1 : Fin n → ℕ)) i = ∑ i : Fin n, x.1 i + 1 := by
              simp [sum_add_distrib, sum_pi_single']
            rw [mem_simplexLattice, hsum]
            omega⟩ := by
  set x' : SimplexLattice n N := stepPosLattice x hx j
  have hs' : ∑ i : Fin n, x'.1 i = ∑ i : Fin n, x.1 i + 1 := by
    simp [x', stepPosLattice, sum_add_distrib, sum_pi_single']
  have hxj' : x'.1 j = x.1 j + 1 := by simp [x', stepPosLattice]
  have hfac_prod :
      ((x.1 j : ℝ) + 1) * ∏ i : Fin n, ((x.1 i).factorial : ℝ) =
        ∏ i : Fin n, ((x'.1 i).factorial : ℝ) := by
    rw [← mul_prod_erase univ _ (mem_univ j), ← mul_prod_erase univ _ (mem_univ j)]
    have her :
        ∏ i ∈ univ.erase j, ((x'.1 i).factorial : ℝ) =
          ∏ i ∈ univ.erase j, ((x.1 i).factorial : ℝ) := by
      refine prod_congr rfl fun i hi ↦ ?_
      have hij : i ≠ j := (mem_erase.mp hi).1
      simp [x', stepPosLattice, hij]
    rw [her, hxj', Nat.factorial_succ]
    push_cast; ring
  have hfac_rem :
      ((N - ∑ i : Fin n, x.1 i).factorial : ℝ) =
        ((N : ℝ) - ∑ i, (x.1 i : ℝ)) * ((N - ∑ i : Fin n, x'.1 i).factorial : ℝ) := by
    rw [hs', show N - ∑ i, x.1 i = (N - (∑ i, x.1 i + 1)) + 1 by omega, Nat.factorial_succ]
    push_cast [Nat.cast_sub (Nat.succ_le_of_lt hx)]
    ring
  have hpoch_prod :
      ∏ i : Fin n, (ascPochhammer ℝ (x'.1 i)).eval (a i) =
        ((x.1 j : ℝ) + a j) * ∏ i : Fin n, (ascPochhammer ℝ (x.1 i)).eval (a i) := by
    rw [← mul_prod_erase univ _ (mem_univ j), ← mul_prod_erase univ _ (mem_univ j)]
    have her :
        ∏ i ∈ univ.erase j, (ascPochhammer ℝ (x'.1 i)).eval (a i) =
          ∏ i ∈ univ.erase j, (ascPochhammer ℝ (x.1 i)).eval (a i) := by
      refine prod_congr rfl fun i hi ↦ ?_
      have hij : i ≠ j := (mem_erase.mp hi).1
      simp [x', stepPosLattice, hij]
    rw [her, hxj', ascPochhammer_succ_eval]; ring
  have hpoch_rem :
      (ascPochhammer ℝ (N - ∑ i : Fin n, x.1 i)).eval b =
        ((N : ℝ) - ((∑ i, (x.1 i : ℝ)) + 1) + b) *
          (ascPochhammer ℝ (N - ∑ i : Fin n, x'.1 i)).eval b := by
    rw [hs', show N - ∑ i, x.1 i = (N - (∑ i, x.1 i + 1)) + 1 by omega, ascPochhammer_succ_eval]
    push_cast [Nat.cast_sub (Nat.succ_le_of_lt hx)]
    ring
  change ((N : ℝ) - ∑ i, (x.1 i : ℝ)) * ((x.1 j : ℝ) + a j) *
      hypergeomMultinomialWeight a b N x =
    ((x.1 j : ℝ) + 1) * ((N : ℝ) - ((∑ i, (x.1 i : ℝ)) + 1) + b) *
      hypergeomMultinomialWeight a b N x'
  simp only [hypergeomMultinomialWeight_def, ← mul_div_assoc]
  congr 1
  have hd1 :
      (∏ i : Fin n, ((x.1 i).factorial : ℝ)) * ((N - ∑ i : Fin n, x.1 i).factorial : ℝ) ≠ 0 :=
    mul_ne_zero (prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (x.1 i).factorial_ne_zero)
      (Nat.cast_ne_zero.mpr (N - ∑ i : Fin n, x.1 i).factorial_ne_zero)
  have hd2 :
      (∏ i : Fin n, ((x'.1 i).factorial : ℝ)) * ((N - ∑ i : Fin n, x'.1 i).factorial : ℝ) ≠ 0 :=
    mul_ne_zero (prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (x'.1 i).factorial_ne_zero)
      (Nat.cast_ne_zero.mpr (N - ∑ i : Fin n, x'.1 i).factorial_ne_zero)
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← mul_div_assoc, ← mul_div_assoc,
    div_eq_div_iff hd1 hd2]
  rw [← hfac_prod, hfac_rem, hpoch_prod, hpoch_rem]
  ring

/-- Exchange detailed balance `x_j (x_k + a_k) W(x) = (x_k + 1)(x_j - 1 + a_j) W(x - e_j + e_k)`
for `j ≠ k` and `0 < x.1 j`. -/
theorem hypergeomMultinomialWeight_detailed_balance_exch {n : ℕ} (a : Fin n → ℝ) (b : ℝ) {N : ℕ}
    {x : SimplexLattice n N} {j k : Fin n} (hjk : j ≠ k) (hj : 0 < x.1 j) :
    ((x.1 j : ℝ) * ((x.1 k : ℝ) + a k)) * hypergeomMultinomialWeight a b N x =
      (((x.1 k : ℝ) + 1) * (((x.1 j : ℝ) - 1) + a j)) *
        hypergeomMultinomialWeight a b N
          ⟨x.1 - (Pi.single j 1 : Fin n → ℕ) + (Pi.single k 1 : Fin n → ℕ), by
            rw [mem_simplexLattice]
            have hk_er : k ∈ univ.erase j := mem_erase.mpr ⟨Ne.symm hjk, mem_univ k⟩
            have hsum :
                ∑ i : Fin n,
                    (x.1 - (Pi.single j 1 : Fin n → ℕ) + (Pi.single k 1 : Fin n → ℕ)) i =
                  ∑ i : Fin n, x.1 i := by
              rw [← sum_erase_add univ _ (mem_univ j), ← sum_erase_add univ _ (mem_univ j),
                ← sum_erase_add (univ.erase j) _ hk_er, ← sum_erase_add (univ.erase j) _ hk_er]
              have hrest :
                  ∑ i ∈ (univ.erase j).erase k,
                      (x.1 - (Pi.single j 1 : Fin n → ℕ) + (Pi.single k 1 : Fin n → ℕ)) i =
                    ∑ i ∈ (univ.erase j).erase k, x.1 i := by
                refine sum_congr rfl fun i hi ↦ ?_
                have hik : i ≠ k := (mem_erase.mp hi).1
                have hij : i ≠ j := (mem_erase.mp (mem_erase.mp hi).2).1
                simp [hij, hik]
              rw [hrest]
              simp [hjk, Ne.symm hjk]
              omega
            rw [hsum]
            exact mem_simplexLattice.mp x.2⟩ := by
  set x' : SimplexLattice n N := stepExchLattice x j k hj
  have hs' : ∑ i : Fin n, x'.1 i = ∑ i : Fin n, x.1 i := by
    have hcast := congrArg (fun f : Fin n → ℝ ↦ ∑ i : Fin n, f i) (stepExchLattice_cast x hjk hj)
    simp only [Pi.add_apply, Pi.sub_apply, sum_add_distrib, sum_sub_distrib,
      sum_pi_single', mem_univ, ↓reduceIte] at hcast
    exact_mod_cast (show (∑ i : Fin n, (x'.1 i : ℝ)) = ∑ i : Fin n, (x.1 i : ℝ) by linarith)
  have hxj' : x'.1 j = x.1 j - 1 := by simp [x', stepExchLattice, hjk]
  have hxk' : x'.1 k = x.1 k + 1 := by simp [x', stepExchLattice, Ne.symm hjk]
  have hk_er : k ∈ univ.erase j := mem_erase.mpr ⟨Ne.symm hjk, mem_univ k⟩
  have hfac_prod :
      ((x.1 k : ℝ) + 1) * ∏ i : Fin n, ((x.1 i).factorial : ℝ) =
        (x.1 j : ℝ) * ∏ i : Fin n, ((x'.1 i).factorial : ℝ) := by
    rw [← mul_prod_erase univ _ (mem_univ j), ← mul_prod_erase (univ.erase j) _ hk_er,
      ← mul_prod_erase univ _ (mem_univ j), ← mul_prod_erase (univ.erase j) _ hk_er]
    have her :
        ∏ i ∈ (univ.erase j).erase k, ((x'.1 i).factorial : ℝ) =
          ∏ i ∈ (univ.erase j).erase k, ((x.1 i).factorial : ℝ) := by
      refine prod_congr rfl fun i hi ↦ ?_
      have hik : i ≠ k := (mem_erase.mp hi).1
      have hij : i ≠ j := (mem_erase.mp (mem_erase.mp hi).2).1
      simp [x', stepExchLattice, hij, hik]
    rw [her, hxj', hxk', show x.1 j = (x.1 j - 1) + 1 by omega, Nat.factorial_succ,
      Nat.factorial_succ]
    push_cast; ring
  have hpoch_prod :
      ((x.1 k : ℝ) + a k) * ∏ i : Fin n, (ascPochhammer ℝ (x.1 i)).eval (a i) =
        (((x.1 j : ℝ) - 1) + a j) * ∏ i : Fin n, (ascPochhammer ℝ (x'.1 i)).eval (a i) := by
    rw [← mul_prod_erase univ _ (mem_univ j), ← mul_prod_erase (univ.erase j) _ hk_er,
      ← mul_prod_erase univ _ (mem_univ j), ← mul_prod_erase (univ.erase j) _ hk_er]
    have her :
        ∏ i ∈ (univ.erase j).erase k, (ascPochhammer ℝ (x'.1 i)).eval (a i) =
          ∏ i ∈ (univ.erase j).erase k, (ascPochhammer ℝ (x.1 i)).eval (a i) := by
      refine prod_congr rfl fun i hi ↦ ?_
      have hik : i ≠ k := (mem_erase.mp hi).1
      have hij : i ≠ j := (mem_erase.mp (mem_erase.mp hi).2).1
      simp [x', stepExchLattice, hij, hik]
    rw [her, hxj', hxk', show x.1 j = (x.1 j - 1) + 1 by omega, ascPochhammer_succ_eval,
      ascPochhammer_succ_eval]
    push_cast; ring
  change ((x.1 j : ℝ) * ((x.1 k : ℝ) + a k)) * hypergeomMultinomialWeight a b N x =
    (((x.1 k : ℝ) + 1) * (((x.1 j : ℝ) - 1) + a j)) * hypergeomMultinomialWeight a b N x'
  simp only [hypergeomMultinomialWeight_def, ← mul_div_assoc]
  congr 1
  have hd1 :
      (∏ i : Fin n, ((x.1 i).factorial : ℝ)) * ((N - ∑ i : Fin n, x.1 i).factorial : ℝ) ≠ 0 :=
    mul_ne_zero (prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (x.1 i).factorial_ne_zero)
      (Nat.cast_ne_zero.mpr (N - ∑ i : Fin n, x.1 i).factorial_ne_zero)
  have hd2 :
      (∏ i : Fin n, ((x'.1 i).factorial : ℝ)) * ((N - ∑ i : Fin n, x'.1 i).factorial : ℝ) ≠ 0 :=
    mul_ne_zero (prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (x'.1 i).factorial_ne_zero)
      (Nat.cast_ne_zero.mpr (N - ∑ i : Fin n, x'.1 i).factorial_ne_zero)
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← mul_div_assoc, ← mul_div_assoc,
    div_eq_div_iff hd1 hd2, hs']
  have hprod_eq :
      (x.1 j : ℝ) * ((x.1 k : ℝ) + a k) *
          (∏ i : Fin n, (ascPochhammer ℝ (x.1 i)).eval (a i)) *
          (∏ i : Fin n, ((x'.1 i).factorial : ℝ)) =
        ((x.1 k : ℝ) + 1) * (((x.1 j : ℝ) - 1) + a j) *
          (∏ i : Fin n, (ascPochhammer ℝ (x'.1 i)).eval (a i)) *
          (∏ i : Fin n, ((x.1 i).factorial : ℝ)) := by
    linear_combination
      -((x.1 k : ℝ) + a k) * (∏ i : Fin n, (ascPochhammer ℝ (x.1 i)).eval (a i)) * hfac_prod +
        ((x.1 k : ℝ) + 1) * (∏ i : Fin n, ((x.1 i).factorial : ℝ)) * hpoch_prod
  linear_combination
    (N.factorial : ℝ) * (ascPochhammer ℝ (N - ∑ i : Fin n, x.1 i)).eval b *
      ((N - ∑ i : Fin n, x.1 i).factorial : ℝ) * hprod_eq

/-- The ground-state vector `φ₀(x) = √(W(x; a, b, N))` in `EuclideanSpace ℝ (SimplexLattice n
N)`. -/
noncomputable def hahnMultivariateGroundState {n : ℕ} (a : Fin n → ℝ) (b : ℝ) (N : ℕ) :
    EuclideanSpace ℝ (SimplexLattice n N) :=
  WithLp.toLp 2 fun x ↦ Real.sqrt (hypergeomMultinomialWeight a b N x)

theorem hahnMultivariateGroundState_def {n : ℕ} (a : Fin n → ℝ) (b : ℝ) (N : ℕ) :
    hahnMultivariateGroundState a b N =
      WithLp.toLp 2 fun x ↦ Real.sqrt (hypergeomMultinomialWeight a b N x) := rfl

@[simp, grind =]
theorem hahnMultivariateGroundState_apply {n : ℕ} (a : Fin n → ℝ) (b : ℝ) (N : ℕ)
    (x : SimplexLattice n N) :
    hahnMultivariateGroundState a b N x = Real.sqrt (hypergeomMultinomialWeight a b N x) := rfl

/-- Positivity of the ground state `φ₀(x) > 0` for `a i > 0` and `b > 0`. -/
theorem hahnMultivariateGroundState_pos {n : ℕ} {a : Fin n → ℝ} {b : ℝ} {N : ℕ}
    (ha : ∀ i, 0 < a i) (hb : 0 < b) (x : SimplexLattice n N) :
    0 < hahnMultivariateGroundState a b N x :=
  Real.sqrt_pos.mpr (hypergeomMultinomialWeight_pos ha hb x)

/-- Normalization `⟪φ₀, φ₀⟫ = 1` of the ground state for `a i > 0` and `b > 0`. -/
theorem inner_self_hahnMultivariateGroundState {n : ℕ} {a : Fin n → ℝ} {b : ℝ} (N : ℕ)
    (ha : ∀ i, 0 < a i) (hb : 0 < b) :
    inner ℝ (hahnMultivariateGroundState a b N) (hahnMultivariateGroundState a b N) = 1 := by
  simp only [PiLp.inner_apply, hahnMultivariateGroundState_apply, RCLike.inner_apply, conj_trivial]
  have hsq :
      ∀ x : SimplexLattice n N,
        Real.sqrt (hypergeomMultinomialWeight a b N x) *
            Real.sqrt (hypergeomMultinomialWeight a b N x) =
          hypergeomMultinomialWeight a b N x := fun x ↦
    Real.mul_self_sqrt (hypergeomMultinomialWeight_pos ha hb x).le
  simp_rw [hsq]
  exact sum_hypergeomMultinomialWeight_eq_one N ha hb

/-- Adjacent birth-death ground-state ratio
`φ₀(x + e_j) / φ₀(x) = √(B_j(x) / D_j(x + e_j))`. -/
theorem hahnMultivariateGroundState_ratio {n : ℕ} {a : Fin n → ℝ} {b : ℝ} {N : ℕ}
    (ha : ∀ i, 0 < a i) (hb : 0 < b) {x : SimplexLattice n N} (hx : ∑ i, x.1 i < N)
    (j : Fin n) :
    hahnMultivariateGroundState a b N
        ⟨x.1 + (Pi.single j 1 : Fin n → ℕ), by
          have hsum :
              ∑ i : Fin n, (x.1 + (Pi.single j 1 : Fin n → ℕ)) i = ∑ i : Fin n, x.1 i + 1 := by
            simp [sum_add_distrib, sum_pi_single']
          rw [mem_simplexLattice, hsum]
          omega⟩ /
      hahnMultivariateGroundState a b N x =
    Real.sqrt
      (eval (fun r ↦ (x.1 r : ℝ)) (hahnBirthPoly a N j) /
        eval (fun r ↦ ((x.1 + (Pi.single j 1 : Fin n → ℕ)) r : ℝ)) (hahnDeathPoly b N j)) := by
  set x' : SimplexLattice n N := stepPosLattice x hx j
  have hB_eq :
      eval (fun r ↦ (x.1 r : ℝ)) (hahnBirthPoly a N j) =
        ((N : ℝ) - ∑ r, (x.1 r : ℝ)) * ((x.1 j : ℝ) + a j) := eval_hahnBirthPoly a N j _
  have hD_eq :
      eval (fun r ↦ (x'.1 r : ℝ)) (hahnDeathPoly b N j) =
        ((x.1 j : ℝ) + 1) * ((N : ℝ) - ((∑ r, (x.1 r : ℝ)) + 1) + b) := by
    rw [eval_hahnDeathPoly]
    have hx'j : (x'.1 j : ℝ) = (x.1 j : ℝ) + 1 := by simp [x', stepPosLattice]
    have hx'sum : ∑ r : Fin n, (x'.1 r : ℝ) = (∑ r : Fin n, (x.1 r : ℝ)) + 1 := by
      have hc := congrArg (fun f : Fin n → ℝ ↦ ∑ r, f r) (stepPosLattice_cast x hx j)
      simp only [Pi.add_apply, sum_add_distrib, sum_pi_single', mem_univ, ↓reduceIte] at hc
      exact hc
    rw [hx'j, hx'sum]
  have hB_pos : 0 < eval (fun r ↦ (x.1 r : ℝ)) (hahnBirthPoly a N j) := by
    rw [hB_eq]
    have hN : ∑ r : Fin n, (x.1 r : ℝ) < (N : ℝ) := by exact_mod_cast hx
    have hxj : 0 < (x.1 j : ℝ) + a j := by
      linarith [ha j, (Nat.cast_nonneg (x.1 j) : (0 : ℝ) ≤ _)]
    exact mul_pos (by linarith) hxj
  have hD_pos : 0 < eval (fun r ↦ (x'.1 r : ℝ)) (hahnDeathPoly b N j) := by
    rw [hD_eq]
    have hN : ∑ r : Fin n, (x.1 r : ℝ) + 1 ≤ (N : ℝ) := by
      exact_mod_cast (show ∑ r : Fin n, x.1 r + 1 ≤ N by omega)
    exact mul_pos (by positivity) (by linarith)
  have hWx_pos := hypergeomMultinomialWeight_pos ha hb x
  have hWx'_pos := hypergeomMultinomialWeight_pos ha hb x'
  have hdb := hypergeomMultinomialWeight_detailed_balance_bd a b hx j
  change ((N : ℝ) - ∑ i, (x.1 i : ℝ)) * ((x.1 j : ℝ) + a j) * hypergeomMultinomialWeight a b N x =
      ((x.1 j : ℝ) + 1) * ((N : ℝ) - ((∑ i, (x.1 i : ℝ)) + 1) + b) *
        hypergeomMultinomialWeight a b N x' at hdb
  have hratio :
      hypergeomMultinomialWeight a b N x' / hypergeomMultinomialWeight a b N x =
        eval (fun r ↦ (x.1 r : ℝ)) (hahnBirthPoly a N j) /
          eval (fun r ↦ (x'.1 r : ℝ)) (hahnDeathPoly b N j) := by
    rw [div_eq_div_iff hWx_pos.ne' hD_pos.ne', hB_eq, hD_eq]
    change hypergeomMultinomialWeight a b N x' *
        (((x.1 j : ℝ) + 1) * ((N : ℝ) - ((∑ r, (x.1 r : ℝ)) + 1) + b)) =
      ((N : ℝ) - ∑ r, (x.1 r : ℝ)) * ((x.1 j : ℝ) + a j) *
        hypergeomMultinomialWeight a b N x
    linarith
  change Real.sqrt (hypergeomMultinomialWeight a b N x') /
      Real.sqrt (hypergeomMultinomialWeight a b N x) =
    Real.sqrt
      (eval (fun r ↦ (x.1 r : ℝ)) (hahnBirthPoly a N j) /
        eval (fun r ↦ (x'.1 r : ℝ)) (hahnDeathPoly b N j))
  rw [← Real.sqrt_div hWx'_pos.le, hratio]

end OrthogonalityMeasure

/-! ### Weighted Polynomial Inner Product and Symmetry -/

section PolynomialInnerProduct

/-- The weighted inner product `(p, q) = ∑ x ∈ X, p(x) q(x) W(x; a, b, N)` on
`MvPolynomial (Fin n) ℝ`. -/
noncomputable def hahnWeightedInner {n : ℕ} (a : Fin n → ℝ) (b : ℝ) (N : ℕ)
    (p q : MvPolynomial (Fin n) ℝ) : ℝ :=
  ∑ x : SimplexLattice n N,
    eval (fun r ↦ (x.1 r : ℝ)) p * eval (fun r ↦ (x.1 r : ℝ)) q *
      hypergeomMultinomialWeight a b N x

theorem hahnWeightedInner_def {n : ℕ} (a : Fin n → ℝ) (b : ℝ) (N : ℕ)
    (p q : MvPolynomial (Fin n) ℝ) :
    hahnWeightedInner a b N p q =
      ∑ x : SimplexLattice n N,
        eval (fun r ↦ (x.1 r : ℝ)) p * eval (fun r ↦ (x.1 r : ℝ)) q *
          hypergeomMultinomialWeight a b N x := rfl

theorem hahnWeightedInner_comm {n : ℕ} (a : Fin n → ℝ) (b : ℝ) (N : ℕ)
    (p q : MvPolynomial (Fin n) ℝ) :
    hahnWeightedInner a b N p q = hahnWeightedInner a b N q p := by
  simp only [hahnWeightedInner_def]
  exact sum_congr rfl fun _ _ ↦ by ring

theorem hahnWeightedInner_self_nonneg {n : ℕ} {a : Fin n → ℝ} {b : ℝ} {N : ℕ}
    (ha : ∀ i, 0 < a i) (hb : 0 < b) (p : MvPolynomial (Fin n) ℝ) :
    0 ≤ hahnWeightedInner a b N p p := by
  rw [hahnWeightedInner_def]
  refine sum_nonneg fun x _ ↦ ?_
  exact mul_nonneg (mul_self_nonneg _) (hypergeomMultinomialWeight_pos ha hb x).le

/-- Symmetry of the birth-death difference operator `hahnBirthDeathDiffOp` with respect to
`hahnWeightedInner a b N` (`\label{Htherm}` for `i = 0`). -/
theorem hahnWeightedInner_hahnBirthDeathDiffOp_symm {n : ℕ} (a : Fin n → ℝ) (b : ℝ) (N : ℕ)
    (p q : MvPolynomial (Fin n) ℝ) :
    hahnWeightedInner a b N (hahnBirthDeathDiffOp a b (N : ℝ) p) q =
      hahnWeightedInner a b N p (hahnBirthDeathDiffOp a b (N : ℝ) q) := by
  suffices hdir :
      ∀ p' q' : MvPolynomial (Fin n) ℝ,
        hahnWeightedInner a b N (hahnBirthDeathDiffOp a b (N : ℝ) p') q' =
          ∑ j : Fin n,
            ∑ x ∈ univ.filter (fun x : SimplexLattice n N ↦ ∑ i, x.1 i < N),
              ((N : ℝ) - ∑ i, (x.1 i : ℝ)) * ((x.1 j : ℝ) + a j) *
                hypergeomMultinomialWeight a b N x *
                (eval (fun r ↦ (x.1 r : ℝ)) p' -
                  eval ((fun r ↦ (x.1 r : ℝ)) + Pi.single j 1) p') *
                (eval (fun r ↦ (x.1 r : ℝ)) q' -
                  eval ((fun r ↦ (x.1 r : ℝ)) + Pi.single j 1) q') by
    rw [hdir p q, hahnWeightedInner_comm, hdir q p]
    exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
  intro p' q'
  rw [hahnWeightedInner_def]
  simp_rw [eval_hahnBirthDeathDiffOp, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun j _ ↦ ?_
  have hsplit :
      ∑ x : SimplexLattice n N,
          (((N : ℝ) - ∑ r, (x.1 r : ℝ)) * ((x.1 j : ℝ) + a j) *
              (eval (fun r ↦ (x.1 r : ℝ)) p' -
                eval ((fun r ↦ (x.1 r : ℝ)) + Pi.single j 1) p') +
            (x.1 j : ℝ) * ((N : ℝ) - ∑ r, (x.1 r : ℝ) + b) *
              (eval (fun r ↦ (x.1 r : ℝ)) p' -
                eval ((fun r ↦ (x.1 r : ℝ)) - Pi.single j 1) p')) *
            eval (fun r ↦ (x.1 r : ℝ)) q' * hypergeomMultinomialWeight a b N x =
        (∑ x ∈ univ.filter (fun x : SimplexLattice n N ↦ ∑ i, x.1 i < N),
            ((N : ℝ) - ∑ r, (x.1 r : ℝ)) * ((x.1 j : ℝ) + a j) *
              hypergeomMultinomialWeight a b N x *
              (eval (fun r ↦ (x.1 r : ℝ)) p' -
                eval ((fun r ↦ (x.1 r : ℝ)) + Pi.single j 1) p') *
              eval (fun r ↦ (x.1 r : ℝ)) q') +
          ∑ x' ∈ univ.filter (fun x' : SimplexLattice n N ↦ 0 < x'.1 j),
            (x'.1 j : ℝ) * ((N : ℝ) - ∑ r, (x'.1 r : ℝ) + b) *
              hypergeomMultinomialWeight a b N x' *
              (eval (fun r ↦ (x'.1 r : ℝ)) p' -
                eval ((fun r ↦ (x'.1 r : ℝ)) - Pi.single j 1) p') *
              eval (fun r ↦ (x'.1 r : ℝ)) q' := by
    have hsplit1 :
        (∑ x : SimplexLattice n N,
            ((N : ℝ) - ∑ r, (x.1 r : ℝ)) * ((x.1 j : ℝ) + a j) *
              hypergeomMultinomialWeight a b N x *
              (eval (fun r ↦ (x.1 r : ℝ)) p' -
                eval ((fun r ↦ (x.1 r : ℝ)) + Pi.single j 1) p') *
              eval (fun r ↦ (x.1 r : ℝ)) q') =
          (∑ x ∈ univ.filter (fun x : SimplexLattice n N ↦ ∑ i, x.1 i < N),
              ((N : ℝ) - ∑ r, (x.1 r : ℝ)) * ((x.1 j : ℝ) + a j) *
                hypergeomMultinomialWeight a b N x *
                (eval (fun r ↦ (x.1 r : ℝ)) p' -
                  eval ((fun r ↦ (x.1 r : ℝ)) + Pi.single j 1) p') *
                eval (fun r ↦ (x.1 r : ℝ)) q') +
            ∑ x ∈ univ.filter (fun x : SimplexLattice n N ↦ ¬ ∑ i, x.1 i < N),
              ((N : ℝ) - ∑ r, (x.1 r : ℝ)) * ((x.1 j : ℝ) + a j) *
                hypergeomMultinomialWeight a b N x *
                (eval (fun r ↦ (x.1 r : ℝ)) p' -
                  eval ((fun r ↦ (x.1 r : ℝ)) + Pi.single j 1) p') *
                eval (fun r ↦ (x.1 r : ℝ)) q' :=
      (sum_filter_add_sum_filter_not univ (fun x : SimplexLattice n N ↦ ∑ i, x.1 i < N) _).symm
    have hsplit2 :
        (∑ x' : SimplexLattice n N,
            (x'.1 j : ℝ) * ((N : ℝ) - ∑ r, (x'.1 r : ℝ) + b) *
              hypergeomMultinomialWeight a b N x' *
              (eval (fun r ↦ (x'.1 r : ℝ)) p' -
                eval ((fun r ↦ (x'.1 r : ℝ)) - Pi.single j 1) p') *
              eval (fun r ↦ (x'.1 r : ℝ)) q') =
          (∑ x' ∈ univ.filter (fun x' : SimplexLattice n N ↦ 0 < x'.1 j),
              (x'.1 j : ℝ) * ((N : ℝ) - ∑ r, (x'.1 r : ℝ) + b) *
                hypergeomMultinomialWeight a b N x' *
                (eval (fun r ↦ (x'.1 r : ℝ)) p' -
                  eval ((fun r ↦ (x'.1 r : ℝ)) - Pi.single j 1) p') *
                eval (fun r ↦ (x'.1 r : ℝ)) q') +
            ∑ x' ∈ univ.filter (fun x' : SimplexLattice n N ↦ ¬ 0 < x'.1 j),
              (x'.1 j : ℝ) * ((N : ℝ) - ∑ r, (x'.1 r : ℝ) + b) *
                hypergeomMultinomialWeight a b N x' *
                (eval (fun r ↦ (x'.1 r : ℝ)) p' -
                  eval ((fun r ↦ (x'.1 r : ℝ)) - Pi.single j 1) p') *
                eval (fun r ↦ (x'.1 r : ℝ)) q' :=
      (sum_filter_add_sum_filter_not univ (fun x' : SimplexLattice n N ↦ 0 < x'.1 j) _).symm
    have hzero1 :
        ∑ x ∈ univ.filter (fun x : SimplexLattice n N ↦ ¬ ∑ i, x.1 i < N),
            ((N : ℝ) - ∑ r, (x.1 r : ℝ)) * ((x.1 j : ℝ) + a j) *
              hypergeomMultinomialWeight a b N x *
              (eval (fun r ↦ (x.1 r : ℝ)) p' -
                eval ((fun r ↦ (x.1 r : ℝ)) + Pi.single j 1) p') *
              eval (fun r ↦ (x.1 r : ℝ)) q' = 0 := by
      refine sum_eq_zero fun x hx ↦ ?_
      have hge : N ≤ ∑ i, x.1 i := Nat.not_lt.mp (mem_filter.mp hx).2
      have hle : ∑ i, x.1 i ≤ N := mem_simplexLattice.mp x.2
      have heq : ∑ r : Fin n, (x.1 r : ℝ) = (N : ℝ) := by exact_mod_cast le_antisymm hle hge
      rw [heq]; ring
    have hzero2 :
        ∑ x' ∈ univ.filter (fun x' : SimplexLattice n N ↦ ¬ 0 < x'.1 j),
            (x'.1 j : ℝ) * ((N : ℝ) - ∑ r, (x'.1 r : ℝ) + b) *
              hypergeomMultinomialWeight a b N x' *
              (eval (fun r ↦ (x'.1 r : ℝ)) p' -
                eval ((fun r ↦ (x'.1 r : ℝ)) - Pi.single j 1) p') *
              eval (fun r ↦ (x'.1 r : ℝ)) q' = 0 := by
      refine sum_eq_zero fun x' hx' ↦ ?_
      have hx0 : (x'.1 j : ℝ) = 0 :=
        Nat.cast_eq_zero.mpr (Nat.eq_zero_of_not_pos (mem_filter.mp hx').2)
      rw [hx0]; ring
    have hterm_eq :
        ∑ x : SimplexLattice n N,
            (((N : ℝ) - ∑ r, (x.1 r : ℝ)) * ((x.1 j : ℝ) + a j) *
                (eval (fun r ↦ (x.1 r : ℝ)) p' -
                  eval ((fun r ↦ (x.1 r : ℝ)) + Pi.single j 1) p') +
              (x.1 j : ℝ) * ((N : ℝ) - ∑ r, (x.1 r : ℝ) + b) *
                (eval (fun r ↦ (x.1 r : ℝ)) p' -
                  eval ((fun r ↦ (x.1 r : ℝ)) - Pi.single j 1) p')) *
              eval (fun r ↦ (x.1 r : ℝ)) q' * hypergeomMultinomialWeight a b N x =
          (∑ x : SimplexLattice n N,
              ((N : ℝ) - ∑ r, (x.1 r : ℝ)) * ((x.1 j : ℝ) + a j) *
                hypergeomMultinomialWeight a b N x *
                (eval (fun r ↦ (x.1 r : ℝ)) p' -
                  eval ((fun r ↦ (x.1 r : ℝ)) + Pi.single j 1) p') *
                eval (fun r ↦ (x.1 r : ℝ)) q') +
            ∑ x' : SimplexLattice n N,
              (x'.1 j : ℝ) * ((N : ℝ) - ∑ r, (x'.1 r : ℝ) + b) *
                hypergeomMultinomialWeight a b N x' *
                (eval (fun r ↦ (x'.1 r : ℝ)) p' -
                  eval ((fun r ↦ (x'.1 r : ℝ)) - Pi.single j 1) p') *
                eval (fun r ↦ (x'.1 r : ℝ)) q' := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun x _ ↦ by ring
    rw [hterm_eq, hsplit1, hsplit2, hzero1, hzero2, add_zero, add_zero]
  rw [hsplit]
  have hbij :
      ∑ x' ∈ univ.filter (fun x' : SimplexLattice n N ↦ 0 < x'.1 j),
          (x'.1 j : ℝ) * ((N : ℝ) - ∑ r, (x'.1 r : ℝ) + b) *
            hypergeomMultinomialWeight a b N x' *
            (eval (fun r ↦ (x'.1 r : ℝ)) p' -
              eval ((fun r ↦ (x'.1 r : ℝ)) - Pi.single j 1) p') *
            eval (fun r ↦ (x'.1 r : ℝ)) q' =
        ∑ x ∈ univ.filter (fun x : SimplexLattice n N ↦ ∑ i, x.1 i < N),
          ((N : ℝ) - ∑ r, (x.1 r : ℝ)) * ((x.1 j : ℝ) + a j) *
            hypergeomMultinomialWeight a b N x *
            (eval ((fun r ↦ (x.1 r : ℝ)) + Pi.single j 1) p' -
              eval (fun r ↦ (x.1 r : ℝ)) p') *
            eval ((fun r ↦ (x.1 r : ℝ)) + Pi.single j 1) q' := by
    refine sum_bij (fun x' hx' ↦ stepNegLattice x' (mem_filter.mp hx').2) ?_ ?_ ?_ ?_
    · intro x' hx'
      rw [mem_filter]
      refine ⟨mem_univ _, ?_⟩
      have hpos : 0 < x'.1 j := (mem_filter.mp hx').2
      have hcast := congrArg (fun f : Fin n → ℝ ↦ ∑ r : Fin n, f r) (stepNegLattice_cast x' hpos)
      simp only [Pi.sub_apply, sum_sub_distrib, sum_pi_single', mem_univ, ↓reduceIte] at hcast
      have hle : (∑ r : Fin n, (x'.1 r : ℝ)) ≤ (N : ℝ) := by
        exact_mod_cast mem_simplexLattice.mp x'.2
      exact_mod_cast
        (show (∑ r : Fin n, ((stepNegLattice x' hpos).1 r : ℝ)) < (N : ℝ) by linarith)
    · intro x₁ hx₁ x₂ hx₂ heq
      ext r
      have h1 := (mem_filter.mp hx₁).2
      have h2 := (mem_filter.mp hx₂).2
      have hr := congrArg (fun y : SimplexLattice n N ↦ y.1 r) heq
      by_cases hrj : r = j
      · subst hrj; simp [stepNegLattice] at hr; omega
      · simpa [stepNegLattice, hrj] using hr
    · intro x hx
      have hlt : ∑ i, x.1 i < N := (mem_filter.mp hx).2
      refine ⟨stepPosLattice x hlt j, mem_filter.mpr ⟨mem_univ _, by simp [stepPosLattice]⟩, ?_⟩
      ext r
      by_cases hr : r = j
      · subst hr; simp [stepPosLattice, stepNegLattice]
      · simp [stepPosLattice, stepNegLattice, hr]
    · intro x' hx'
      have hpos : 0 < x'.1 j := (mem_filter.mp hx').2
      set x := stepNegLattice x' hpos
      have hlt : ∑ i, x.1 i < N := by
        have hc := congrArg (fun f : Fin n → ℝ ↦ ∑ r, f r) (stepNegLattice_cast x' hpos)
        simp only [Pi.sub_apply, sum_sub_distrib, sum_pi_single', mem_univ, ↓reduceIte] at hc
        have hle : (∑ r : Fin n, (x'.1 r : ℝ)) ≤ (N : ℝ) := by
          exact_mod_cast mem_simplexLattice.mp x'.2
        exact_mod_cast (show (∑ r : Fin n, (x.1 r : ℝ)) < (N : ℝ) by linarith)
      have hx'_eq : x' = stepPosLattice x hlt j := by
        ext r
        by_cases hr : r = j
        · subst hr; simp [x, stepPosLattice, stepNegLattice]; omega
        · simp [x, stepPosLattice, stepNegLattice, hr]
      have hdb := hypergeomMultinomialWeight_detailed_balance_bd a b hlt j
      have hcast' :
          (fun r : Fin n ↦ (x'.1 r : ℝ)) = (fun r : Fin n ↦ (x.1 r : ℝ)) + Pi.single j 1 := by
        rw [hx'_eq]; exact stepPosLattice_cast x hlt j
      have hcast :
          (fun r : Fin n ↦ (x.1 r : ℝ)) = (fun r : Fin n ↦ (x'.1 r : ℝ)) - Pi.single j 1 :=
        stepNegLattice_cast x' hpos
      have hx'j : (x'.1 j : ℝ) = (x.1 j : ℝ) + 1 := by
        simpa using congrFun hcast' j
      have hsum' : ∑ r : Fin n, (x'.1 r : ℝ) = (∑ r : Fin n, (x.1 r : ℝ)) + 1 := by
        have hc := congrArg (fun f : Fin n → ℝ ↦ ∑ r, f r) hcast'
        simp only [Pi.add_apply, sum_add_distrib, sum_pi_single', mem_univ, ↓reduceIte] at hc
        exact hc
      rw [← hcast, hsum', hcast', hx'j, hx'_eq]
      change ((N : ℝ) - ∑ i, (x.1 i : ℝ)) * ((x.1 j : ℝ) + a j) *
            hypergeomMultinomialWeight a b N x =
          ((x.1 j : ℝ) + 1) * ((N : ℝ) - ((∑ i, (x.1 i : ℝ)) + 1) + b) *
            hypergeomMultinomialWeight a b N (stepPosLattice x hlt j) at hdb
      linear_combination
        (eval ((fun r ↦ (x.1 r : ℝ)) + Pi.single j 1) p' - eval (fun r ↦ (x.1 r : ℝ)) p') *
          eval ((fun r ↦ (x.1 r : ℝ)) + Pi.single j 1) q' * hdb.symm
  rw [hbij, ← sum_add_distrib]
  exact sum_congr rfl fun x _ ↦ by ring

/-- Symmetry of the subset exchange operator `subsetExchangeOp a S` with respect to
`hahnWeightedInner a b N`. -/
theorem hahnWeightedInner_subsetExchangeOp_symm {n : ℕ} (a : Fin n → ℝ) (b : ℝ) (N : ℕ)
    (S : Finset (Fin n)) (p q : MvPolynomial (Fin n) ℝ) :
    hahnWeightedInner a b N (subsetExchangeOp a S p) q =
      hahnWeightedInner a b N p (subsetExchangeOp a S q) := by
  suffices hdir :
      ∀ p' q' : MvPolynomial (Fin n) ℝ,
        2 * hahnWeightedInner a b N (subsetExchangeOp a S p') q' =
          ∑ j ∈ S, ∑ k ∈ S.erase j,
            ∑ x ∈ univ.filter (fun x : SimplexLattice n N ↦ 0 < x.1 j),
              (x.1 j : ℝ) * ((x.1 k : ℝ) + a k) * hypergeomMultinomialWeight a b N x *
                (eval (fun r ↦ (x.1 r : ℝ)) p' -
                  eval ((fun r ↦ (x.1 r : ℝ)) - Pi.single j 1 + Pi.single k 1) p') *
                (eval (fun r ↦ (x.1 r : ℝ)) q' -
                  eval ((fun r ↦ (x.1 r : ℝ)) - Pi.single j 1 + Pi.single k 1) q') by
    have h1 := hdir p q
    have h2 := hdir q p
    rw [hahnWeightedInner_comm] at h2
    have heq :
        (∑ j ∈ S, ∑ k ∈ S.erase j,
            ∑ x ∈ univ.filter (fun x : SimplexLattice n N ↦ 0 < x.1 j),
              (x.1 j : ℝ) * ((x.1 k : ℝ) + a k) * hypergeomMultinomialWeight a b N x *
                (eval (fun r ↦ (x.1 r : ℝ)) p -
                  eval ((fun r ↦ (x.1 r : ℝ)) - Pi.single j 1 + Pi.single k 1) p) *
                (eval (fun r ↦ (x.1 r : ℝ)) q -
                  eval ((fun r ↦ (x.1 r : ℝ)) - Pi.single j 1 + Pi.single k 1) q)) =
          ∑ j ∈ S, ∑ k ∈ S.erase j,
            ∑ x ∈ univ.filter (fun x : SimplexLattice n N ↦ 0 < x.1 j),
              (x.1 j : ℝ) * ((x.1 k : ℝ) + a k) * hypergeomMultinomialWeight a b N x *
                (eval (fun r ↦ (x.1 r : ℝ)) q -
                  eval ((fun r ↦ (x.1 r : ℝ)) - Pi.single j 1 + Pi.single k 1) q) *
                (eval (fun r ↦ (x.1 r : ℝ)) p -
                  eval ((fun r ↦ (x.1 r : ℝ)) - Pi.single j 1 + Pi.single k 1) p) :=
      sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
    linarith
  intro p' q'
  have hsingle :
      hahnWeightedInner a b N (subsetExchangeOp a S p') q' =
        ∑ j ∈ S, ∑ k ∈ S.erase j,
          ∑ x ∈ univ.filter (fun x : SimplexLattice n N ↦ 0 < x.1 j),
            (x.1 j : ℝ) * ((x.1 k : ℝ) + a k) * hypergeomMultinomialWeight a b N x *
              (eval (fun r ↦ (x.1 r : ℝ)) p' -
                eval ((fun r ↦ (x.1 r : ℝ)) - Pi.single j 1 + Pi.single k 1) p') *
              eval (fun r ↦ (x.1 r : ℝ)) q' := by
    rw [hahnWeightedInner_def]
    simp_rw [eval_subsetExchangeOp, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [sum_comm]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [← sum_filter_add_sum_filter_not univ (fun x : SimplexLattice n N ↦ 0 < x.1 j)]
    have hzero :
        ∑ x ∈ univ.filter (fun x : SimplexLattice n N ↦ ¬ 0 < x.1 j),
            (x.1 j : ℝ) * ((x.1 k : ℝ) + a k) *
              (eval (fun r ↦ (x.1 r : ℝ)) p' -
                eval ((fun r ↦ (x.1 r : ℝ)) - Pi.single j 1 + Pi.single k 1) p') *
              eval (fun r ↦ (x.1 r : ℝ)) q' * hypergeomMultinomialWeight a b N x = 0 := by
      refine sum_eq_zero fun x hx ↦ ?_
      have hx0 : (x.1 j : ℝ) = 0 :=
        Nat.cast_eq_zero.mpr (Nat.eq_zero_of_not_pos (mem_filter.mp hx).2)
      rw [hx0]; ring
    rw [hzero, add_zero]
    exact sum_congr rfl fun x _ ↦ by ring
  have hexch_sum :
      ∀ j ∈ S, ∀ k ∈ S.erase j,
        (∑ x ∈ univ.filter (fun x : SimplexLattice n N ↦ 0 < x.1 k),
            (x.1 k : ℝ) * ((x.1 j : ℝ) + a j) * hypergeomMultinomialWeight a b N x *
              (eval (fun r ↦ (x.1 r : ℝ)) p' -
                eval ((fun r ↦ (x.1 r : ℝ)) - Pi.single k 1 + Pi.single j 1) p') *
              eval (fun r ↦ (x.1 r : ℝ)) q') =
          ∑ x ∈ univ.filter (fun x : SimplexLattice n N ↦ 0 < x.1 j),
            (x.1 j : ℝ) * ((x.1 k : ℝ) + a k) * hypergeomMultinomialWeight a b N x *
              (eval ((fun r ↦ (x.1 r : ℝ)) - Pi.single j 1 + Pi.single k 1) p' -
                eval (fun r ↦ (x.1 r : ℝ)) p') *
              eval ((fun r ↦ (x.1 r : ℝ)) - Pi.single j 1 + Pi.single k 1) q' := by
    intro j _ k hk
    have hkj : k ≠ j := (mem_erase.mp hk).1
    refine sum_bij (fun x' hx' ↦ stepExchLattice x' k j (mem_filter.mp hx').2) ?_ ?_ ?_ ?_
    · intro x' hx'
      rw [mem_filter]
      refine ⟨mem_univ _, ?_⟩
      simp [stepExchLattice, Ne.symm hkj]
    · intro x₁ hx₁ x₂ hx₂ heq
      ext r
      have h1 := (mem_filter.mp hx₁).2
      have h2 := (mem_filter.mp hx₂).2
      have hr := congrArg (fun y : SimplexLattice n N ↦ y.1 r) heq
      by_cases hrk : r = k
      · subst hrk; simp [stepExchLattice, hkj] at hr; omega
      · by_cases hrj : r = j
        · subst hrj; simpa [stepExchLattice, Ne.symm hkj] using hr
        · simpa [stepExchLattice, hrk, hrj] using hr
    · intro x hx
      have hpos : 0 < x.1 j := (mem_filter.mp hx).2
      refine ⟨stepExchLattice x j k hpos,
        mem_filter.mpr ⟨mem_univ _, by simp [stepExchLattice, hkj]⟩, ?_⟩
      ext r
      by_cases hrj : r = j
      · subst hrj; simp [stepExchLattice, hkj.symm]; omega
      · by_cases hrk : r = k
        · subst hrk; simp [stepExchLattice, hkj]
        · simp [stepExchLattice, hrj, hrk]
    · intro x' hx'
      have hpos : 0 < x'.1 k := (mem_filter.mp hx').2
      set x := stepExchLattice x' k j hpos
      have hx'_eq : x' = stepExchLattice x j k (by simp [x, stepExchLattice, Ne.symm hkj]) := by
        ext r
        by_cases hrk : r = k
        · subst hrk; simp [x, stepExchLattice, hkj]; omega
        · by_cases hrj : r = j
          · subst hrj; simp [x, stepExchLattice, Ne.symm hkj]
          · simp [x, stepExchLattice, hrk, hrj]
      have hdb := hypergeomMultinomialWeight_detailed_balance_exch a b hkj hpos
      change ((x'.1 k : ℝ) * ((x'.1 j : ℝ) + a j)) * hypergeomMultinomialWeight a b N x' =
          (((x'.1 j : ℝ) + 1) * (((x'.1 k : ℝ) - 1) + a k)) *
            hypergeomMultinomialWeight a b N x at hdb
      have hcast' :
          (fun r : Fin n ↦ (x'.1 r : ℝ)) =
            (fun r : Fin n ↦ (x.1 r : ℝ)) - Pi.single j 1 + Pi.single k 1 := by
        rw [hx'_eq]; exact stepExchLattice_cast x hkj.symm _
      have hcast :
          (fun r : Fin n ↦ (x.1 r : ℝ)) =
            (fun r : Fin n ↦ (x'.1 r : ℝ)) - Pi.single k 1 + Pi.single j 1 :=
        stepExchLattice_cast x' hkj hpos
      have hx'k : (x'.1 k : ℝ) = (x.1 k : ℝ) + 1 := by
        simpa [hkj] using congrFun hcast' k
      have hx'j : (x'.1 j : ℝ) = (x.1 j : ℝ) - 1 := by
        simpa [Ne.symm hkj] using congrFun hcast' j
      rw [hx'k, hx'j] at hdb
      rw [← hcast, hcast', hx'k, hx'j]
      rw [hx'_eq] at hdb ⊢
      linear_combination
        (eval ((fun r ↦ (x.1 r : ℝ)) - Pi.single j 1 + Pi.single k 1) p' -
            eval (fun r ↦ (x.1 r : ℝ)) p') *
          eval ((fun r ↦ (x.1 r : ℝ)) - Pi.single j 1 + Pi.single k 1) q' * hdb
  rw [two_mul]
  conv_lhs =>
    arg 1
    rw [hsingle]
  conv_lhs =>
    arg 2
    rw [hsingle, sum_erase_swap S]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j hj ↦ ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun k hk ↦ ?_
  rw [hexch_sum j hj k hk, ← sum_add_distrib]
  exact sum_congr rfl fun x _ ↦ by ring

/-- Symmetry of the nested minor exchange operator `hahnMinorDiffOp a r` with respect to
`hahnWeightedInner a b N`. -/
theorem hahnWeightedInner_hahnMinorDiffOp_symm {n : ℕ} (a : Fin n → ℝ) (b : ℝ) (N r : ℕ)
    (p q : MvPolynomial (Fin n) ℝ) :
    hahnWeightedInner a b N (hahnMinorDiffOp a r p) q =
      hahnWeightedInner a b N p (hahnMinorDiffOp a r q) := by
  rw [hahnMinorDiffOp_def]
  exact hahnWeightedInner_subsetExchangeOp_symm a b N _ p q

/-- Symmetry of every member `hahnDiffOpFamily a b N i` of the commuting difference-operator
family with respect to `hahnWeightedInner a b N`. -/
theorem hahnWeightedInner_hahnDiffOpFamily_symm {n : ℕ} (a : Fin n → ℝ) (b : ℝ) (N : ℕ)
    (i : Fin n) (p q : MvPolynomial (Fin n) ℝ) :
    hahnWeightedInner a b N (hahnDiffOpFamily a b (N : ℝ) i p) q =
      hahnWeightedInner a b N p (hahnDiffOpFamily a b (N : ℝ) i q) := by
  rw [hahnDiffOpFamily_def]
  split_ifs
  · exact hahnWeightedInner_hahnBirthDeathDiffOp_symm a b N p q
  · exact hahnWeightedInner_hahnMinorDiffOp_symm a b N _ p q

/-- Symmetry of the total difference operator `hahnTotalDiffOp a b N` with respect to
`hahnWeightedInner a b N`. -/
theorem hahnWeightedInner_hahnTotalDiffOp_symm {n : ℕ} (a : Fin n → ℝ) (b : ℝ) (N : ℕ)
    (p q : MvPolynomial (Fin n) ℝ) :
    hahnWeightedInner a b N (hahnTotalDiffOp a b (N : ℝ) p) q =
      hahnWeightedInner a b N p (hahnTotalDiffOp a b (N : ℝ) q) := by
  have h1 :
      hahnWeightedInner a b N (hahnTotalDiffOp a b (N : ℝ) p) q =
        hahnWeightedInner a b N (hahnBirthDeathDiffOp a b (N : ℝ) p) q +
          hahnWeightedInner a b N (hahnMinorDiffOp a 0 p) q := by
    simp only [hahnWeightedInner_def, hahnTotalDiffOp_apply, eval_add, add_mul, sum_add_distrib]
  have h2 :
      hahnWeightedInner a b N p (hahnTotalDiffOp a b (N : ℝ) q) =
        hahnWeightedInner a b N p (hahnBirthDeathDiffOp a b (N : ℝ) q) +
          hahnWeightedInner a b N p (hahnMinorDiffOp a 0 q) := by
    simp only [hahnWeightedInner_def, hahnTotalDiffOp_apply, eval_add, mul_add, add_mul,
      sum_add_distrib]
  rw [h1, h2, hahnWeightedInner_hahnBirthDeathDiffOp_symm, hahnWeightedInner_hahnMinorDiffOp_symm]

end PolynomialInnerProduct

end Papers.arxiv_2305_09170
