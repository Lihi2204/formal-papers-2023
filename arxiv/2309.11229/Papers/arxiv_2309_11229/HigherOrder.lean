module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinjie Gao, Haibin Kan, Yuan Li, Jiahua Xu,
   Qichun Wang, "Trace Monomial Boolean Functions with Large High-Order Nonlinearities",
   arXiv:2309.11229 (v1), https://arxiv.org/abs/2309.11229. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2309_11229.HigherOrderDerivs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Higher-Order Nonlinearities of $\mathrm{tr}_n(x^{2^{r+1}-1})$

Completes Section 5 (`main.tex:1469-1619`) and `Theorem \ref{theorem_4}` (`main.tex:418-425`) of
`arXiv:2309.11229v1` on higher-order nonlinearities of $f(x) = \mathrm{tr}_n(x^{2^{r+1}-1})$:
`Lemma \ref{nonliearity_derivative}` (repaired with `LinearIndependent (ZMod 2)`),
`Lemma \ref{expansion_formula_multiple}`, repaired `(1564)` & `Claim \ref{l_i_def}` (`2^(i+j-1)`),
`Theorem \ref{lower_nlr_high}` / `Theorem \ref{theorem_4}`, and the exponential remark.
-/

public section

open Finset

namespace Papers.arxiv_2309_11229

/-! ### 1. Nonlinearity of $(r - 1)$-th order derivatives (`Lemma \ref{nonliearity_derivative}`) -/

section DerivativeNonlinearity

private lemma charP_two_alg {F : Type*} [Field F] [Algebra (ZMod 2) F] : CharP F 2 :=
  charP_of_injective_algebraMap (algebraMap (ZMod 2) F).injective 2

private lemma pow_two_pow_add_self {F : Type*} [CommRing F] [CharP F 2] (x y : F) :
    ∀ k : ℕ, (x + y) ^ (2 ^ k) = x ^ (2 ^ k) + y ^ (2 ^ k)
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ, pow_mul, pow_two_pow_add_self x y k, pow_mul, pow_mul, add_sq,
      show (2 : F) * x ^ (2 ^ k) * y ^ (2 ^ k) = 0 by rw [CharTwo.two_eq_zero, zero_mul, zero_mul],
      add_zero]

private lemma sum_pow_two_pow_self {ι F : Type*} [CommRing F] [CharP F 2] (s : Finset ι)
    (f : ι → F) (k : ℕ) : (∑ i ∈ s, f i) ^ (2 ^ k) = ∑ i ∈ s, (f i) ^ (2 ^ k) := by
  classical
  induction s using Finset.induction with
  | empty => simp [zero_pow (pow_ne_zero k two_ne_zero)]
  | insert _ _ ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, pow_two_pow_add_self, ih]

private lemma poly_sum_coeff {ι R : Type*} [Semiring R] (s : Finset ι)
    (f : ι → Polynomial R) (m : ℕ) : (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert _ _ ha ih => rw [Finset.sum_insert ha, Polynomial.coeff_add, ih, Finset.sum_insert ha]

private lemma poly_sum_eval {ι R : Type*} [CommSemiring R] (s : Finset ι)
    (f : ι → Polynomial R) (x : R) : (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert _ _ ha ih => rw [Finset.sum_insert ha, Polynomial.eval_add, ih, Finset.sum_insert ha]

private lemma polarMap_eq_zero_of_mem_rmCodeOver_one {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod 2) F] {p : F → ZMod 2} (hp : p ∈ rmCodeOver F 1) (x y : F) :
    polarMap p x y = 0 := by
  obtain ⟨α, c, rfl⟩ := (mem_rmCodeOver_one_iff).mp hp
  simp only [polarMap_apply, mul_zero, absTrace_zero, zero_add, mul_add, absTrace_add]
  exact (by decide : ∀ u v w : ZMod 2, w + (u + w) + (v + w) + (u + v + w) = 0) _ _ _

private lemma two_pow_surjective {F : Type*} [Field F] [Finite F] [CharP F 2] (r : ℕ) :
    Function.Surjective (fun y : F ↦ y ^ (2 ^ r)) := by
  refine Finite.injective_iff_surjective.mp fun y₁ y₂ heq ↦ ?_
  have hsub : (y₁ - y₂) ^ (2 ^ r) = 0 := by
    rw [sub_eq_add_neg, CharTwo.neg_eq, pow_two_pow_add_self, heq, CharTwo.add_self_eq_zero]
  exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsub)

private lemma polarMap_two_pow_pair {F : Type*} [Field F] [CharP F 2] {m : ℕ}
    {S : Finset (Fin m)} (hS_card : S.card = 2) (c x y : F) :
    (0 ^ (∑ k ∈ S, 2 ^ (k : ℕ)) + x ^ (∑ k ∈ S, 2 ^ (k : ℕ)) +
      y ^ (∑ k ∈ S, 2 ^ (k : ℕ)) + (x + y) ^ (∑ k ∈ S, 2 ^ (k : ℕ))) * c =
      ∑ q ∈ S.offDiag, c * x ^ (2 ^ (q.1 : ℕ)) * y ^ (2 ^ (q.2 : ℕ)) := by
  obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hS_card
  have hne0 : ∑ k ∈ ({u, v} : Finset (Fin m)), 2 ^ (k : ℕ) ≠ 0 := by
    rw [Finset.sum_pair huv]; exact (Nat.add_pos_left (pow_pos two_pos _) _).ne'
  rw [zero_pow hne0, zero_add, Finset.sum_pair huv, pow_add, pow_add, pow_add,
    pow_two_pow_add_self, pow_two_pow_add_self]
  have hoff : ({u, v} : Finset (Fin m)).offDiag = {(u, v), (v, u)} := by
    ext ⟨a₁, a₂⟩; simp only [Finset.mem_offDiag, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro ⟨rfl | rfl, rfl | rfl, hne⟩ <;> [exact (hne rfl).elim; exact Or.inl rfl;
        exact Or.inr rfl; exact (hne rfl).elim]
    · rintro (h | h) <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exacts [⟨Or.inl rfl, Or.inr rfl, huv⟩, ⟨Or.inr rfl, Or.inl rfl, huv.symm⟩]
  rw [hoff, Finset.sum_pair (fun h ↦ huv (Prod.ext_iff.mp h).1)]
  have h2 : ∀ z : F, z + z = 0 := CharTwo.add_self_eq_zero
  set xu := x ^ (2 ^ (u : ℕ)); set xv := x ^ (2 ^ (v : ℕ))
  set yu := y ^ (2 ^ (u : ℕ)); set yv := y ^ (2 ^ (v : ℕ))
  rw [show xu * xv + yu * yv + (xu + yu) * (xv + yv) = xu * yv + xv * yu from by
    calc _ = (xu * xv + xu * xv) + (yu * yv + yu * yv) + (xu * yv + xv * yu) := by ring
      _ = _ := by rw [h2, h2, zero_add, zero_add], add_mul]
  simp only [mul_assoc, mul_comm _ c]

/-- Dimension of the linear kernel of any `(r - 1)`-th order derivative along a `ZMod 2`-linearly
independent tuple `a : Fin (r - 1) → F` is at most `2 * r`. -/
theorem finrank_linearKernelSubmodule_iterDeriv_traceMersenneFunc_le {F : Type*} [Field F]
    [Fintype F] [Algebra (ZMod 2) F] {r : ℕ} (hr : 1 ≤ r) {a : Fin (r - 1) → F}
    (ha : LinearIndependent (ZMod 2) a) :
    Module.finrank (ZMod 2)
        (linearKernelSubmodule (isQuadraticFunction_iterDeriv_traceMersenneFunc hr a)) ≤
      2 * r := by
  cases r with
  | zero => omega
  | succ s =>
    classical
    have _ : CharP F 2 := charP_two_alg (F := F)
    set g := iterDeriv (List.ofFn a) (traceMersenneFunc F (s + 1))
    set hq := isQuadraticFunction_iterDeriv_traceMersenneFunc hr a
    obtain ⟨p, hp, hg⟩ := iterDeriv_traceMersenneFunc_emb (r := s + 1) (t := s) (by omega) a
    have hp1 : p ∈ rmCodeOver F 1 := by convert hp using 2; omega
    let Pa (e : Fin s → Fin (s + 2)) : F := ∏ i : Fin s, a i ^ (2 ^ (e i : ℕ))
    let P : Polynomial F := ∑ e ∈ embChains (s + 1) s, ∑ q ∈ (remSet (s + 1) s e).offDiag,
      Polynomial.C ((Pa e) ^ (2 ^ (s + 1 - (q.2 : ℕ)))) *
        Polynomial.X ^ (2 ^ ((q.1 : ℕ) + (s + 1 - (q.2 : ℕ))))
    have hP_eval : ∀ x : F, x ∈ linearKernelSubmodule hq → P.eval x = 0 := fun x hx ↦ by
      have hx_ker : ∀ y : F, polarMap g x y = 0 := fun y ↦ by
        rw [polarMap_comm]
        exact (mem_linearKernel_iff_polarMap_eq_zero).mp
          ((mem_linearKernelSubmodule_iff hq).mp hx) y
      let S (e : Fin s → Fin (s + 2)) : ℕ := ∑ m ∈ remSet (s + 1) s e, 2 ^ (m : ℕ)
      let F₀ (z : F) : F := ∑ e ∈ embChains (s + 1) s, z ^ (S e) * Pa e
      have hpol_eq : ∀ y : F, polarMap g x y = absTrace F (P.eval x * y ^ (2 ^ (s + 1))) :=
        fun y ↦ by
          have hg_app : ∀ z : F, g z = absTrace F (F₀ z) + p z :=
            fun z ↦ by simpa [g, F₀, S, Pa] using congrFun hg z
          have hpol_g : polarMap g x y = polarMap (fun z : F ↦ absTrace F (F₀ z)) x y := by
            have hp0 := polarMap_eq_zero_of_mem_rmCodeOver_one hp1 x y
            simp only [polarMap_apply, hg_app] at hp0 ⊢
            exact (by decide : ∀ a0 a1 a2 a3 b0 b1 b2 b3 : ZMod 2, b0 + b1 + b2 + b3 = 0 →
              (a0 + b0) + (a1 + b1) + (a2 + b2) + (a3 + b3) = a0 + a1 + a2 + a3)
              _ _ _ _ _ _ _ _ hp0
          rw [hpol_g]; simp only [polarMap_apply, F₀, ← absTrace_add, ← Finset.sum_add_distrib]
          have hsum_e : ∀ e ∈ embChains (s + 1) s,
              0 ^ S e * Pa e + x ^ S e * Pa e + y ^ S e * Pa e + (x + y) ^ S e * Pa e =
              ∑ q ∈ (remSet (s + 1) s e).offDiag,
                Pa e * x ^ (2 ^ (q.1 : ℕ)) * y ^ (2 ^ (q.2 : ℕ)) := fun e he ↦ by
            rw [← add_mul, ← add_mul, ← add_mul]
            exact polarMap_two_pow_pair (by rw [card_remSet (mem_embChains.mp he)]; omega) _ x y
          rw [Finset.sum_congr rfl hsum_e, absTrace_sum]; simp_rw [absTrace_sum]
          have hterm : ∀ e ∈ embChains (s + 1) s, ∀ q ∈ (remSet (s + 1) s e).offDiag,
              absTrace F (Pa e * x ^ (2 ^ (q.1 : ℕ)) * y ^ (2 ^ (q.2 : ℕ))) =
              absTrace F (((Pa e) ^ (2 ^ (s + 1 - (q.2 : ℕ))) *
                x ^ (2 ^ ((q.1 : ℕ) + (s + 1 - (q.2 : ℕ))))) * y ^ (2 ^ (s + 1))) :=
            fun e _ q _ ↦ by
              have hpow : (Pa e * x ^ (2 ^ (q.1 : ℕ)) * y ^ (2 ^ (q.2 : ℕ))) ^
                  (2 ^ (s + 1 - (q.2 : ℕ))) =
                  ((Pa e) ^ (2 ^ (s + 1 - (q.2 : ℕ))) *
                    x ^ (2 ^ ((q.1 : ℕ) + (s + 1 - (q.2 : ℕ))))) * y ^ (2 ^ (s + 1)) := by
                rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add,
                  Nat.add_sub_cancel' (Nat.lt_succ_iff.mp q.2.2)]
              rw [← hpow, absTrace_pow_two_pow]
          rw [Finset.sum_congr rfl fun e he ↦ Finset.sum_congr rfl (hterm e he)]
          simp only [← absTrace_sum, ← Finset.sum_mul]; congr 2; dsimp only [P]
          simp only [poly_sum_eval, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
            Polynomial.eval_X]
      exact eq_zero_of_forall_absTrace_mul_eq_zero fun z ↦ by
        obtain ⟨y, rfl⟩ := two_pow_surjective (F := F) (s + 1) z; rw [← hpol_eq y, hx_ker y]
    have hP_deg : P.natDegree ≤ 2 ^ (2 * (s + 1)) :=
      Polynomial.natDegree_sum_le_of_forall_le _ _ fun _ _ ↦
        Polynomial.natDegree_sum_le_of_forall_le _ _ fun q _ ↦
          (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.pow_le_pow_right two_pos
            (by have := Nat.lt_succ_iff.mp q.1.2; have := Nat.lt_succ_iff.mp q.2.2; omega))
    have hP_coeff : P.coeff (2 ^ (2 * (s + 1))) ≠ 0 := by
      simp only [P, poly_sum_coeff, Polynomial.coeff_C_mul_X_pow]
      have hpow_eq : ∀ q : Fin (s + 2) × Fin (s + 2),
          (2 ^ (2 * (s + 1)) = 2 ^ ((q.1 : ℕ) + (s + 1 - (q.2 : ℕ)))) ↔
            q = (Fin.last (s + 1), 0) := fun q ↦
        ⟨fun heq ↦ by
          have := Nat.pow_right_injective (by norm_num : 1 < 2) heq
          have := Nat.lt_succ_iff.mp q.1.2; have := Nat.lt_succ_iff.mp q.2.2
          exact Prod.ext (Fin.ext (by simp only [Fin.val_last]; omega))
            (Fin.ext (by simp only [Fin.val_zero]; omega)), fun h ↦ by subst h; simp [two_mul]⟩
      simp_rw [hpow_eq, Finset.sum_ite_eq']
      let midEmbs := (embChains (s + 1) s).filter fun e ↦
        (Fin.last (s + 1), (0 : Fin (s + 2))) ∈ (remSet (s + 1) s e).offDiag
      rw [show (∑ e ∈ embChains (s + 1) s,
          if (Fin.last (s + 1), (0 : Fin (s + 2))) ∈ (remSet (s + 1) s e).offDiag then
            (Pa e) ^ (2 ^ (s + 1 - ((0 : Fin (s + 2)) : ℕ))) else 0) =
          ∑ e ∈ midEmbs, (Pa e) ^ (2 ^ (s + 1)) by
        rw [← Finset.sum_filter]; exact Finset.sum_congr rfl fun e _ ↦ by simp]
      have hbij : (∑ e ∈ midEmbs, (Pa e) ^ (2 ^ (s + 1))) =
          ∑ τ : Equiv.Perm (Fin s), (∏ i : Fin s, a i ^ (2 ^ (τ i : ℕ))) ^ (2 ^ (s + 2)) := by
        have hbounds : ∀ {e : Fin s → Fin (s + 2)}, e ∈ midEmbs → ∀ i : Fin s,
            (e i : ℕ) ≠ 0 ∧ (e i : ℕ) ≠ s + 1 := fun he i ↦ by
          rw [Finset.mem_filter, Finset.mem_offDiag, mem_remSet, mem_remSet] at he
          exact ⟨fun h0 ↦ he.2.2.1 i (Fin.ext h0), fun hl ↦ he.2.1 i (Fin.ext (by simpa using hl))⟩
        refine Finset.sum_bij (fun e he ↦
            Equiv.ofBijective (fun i : Fin s ↦ ⟨(e i : ℕ) - 1, by
              have := hbounds he i; have := (e i).2; omega⟩)
              ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun i₁ i₂ heq ↦ by
                have := hbounds he i₁; have := hbounds he i₂
                have hval : (e i₁ : ℕ) - 1 = (e i₂ : ℕ) - 1 := congrArg Fin.val heq
                exact (mem_embChains.mp (Finset.mem_filter.mp he).1) (Fin.ext (by omega)), rfl⟩))
          (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
        · intro e₁ he₁ e₂ he₂ heq; ext i
          have := hbounds he₁ i; have := hbounds he₂ i
          have hval := congrArg (fun τ : Equiv.Perm (Fin s) ↦ (τ i).1) heq
          simp only [Equiv.ofBijective_apply] at hval; omega
        · intro τ _
          let e : Fin s → Fin (s + 2) := fun i ↦ ⟨(τ i : ℕ) + 1, by omega⟩
          refine ⟨e, ?_, by ext i; simp [e]⟩
          rw [Finset.mem_filter, mem_embChains, Finset.mem_offDiag, mem_remSet, mem_remSet]
          exact ⟨fun i₁ i₂ h ↦ τ.injective (Fin.ext (by
              have := congrArg Fin.val h; simp only [e] at this; omega)),
            ⟨fun i h ↦ by have := congrArg Fin.val h; simp only [e, Fin.val_last] at this; omega,
             fun i h ↦ by have := congrArg Fin.val h; simp only [e, Fin.val_zero] at this; omega,
             Fin.ne_of_val_ne (by simp)⟩⟩
        · intro e he; dsimp only [Pa]; rw [← Finset.prod_pow, ← Finset.prod_pow]
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
          have := hbounds he i; congr 2; simp only [Equiv.ofBijective_apply]; omega
      rw [hbij, ← sum_pow_two_pow_self]; exact pow_ne_zero _ (sum_perm_pow_two_pow_ne_zero ha)
    have hP0 : P ≠ 0 := fun h ↦ hP_coeff (by rw [h, Polynomial.coeff_zero])
    let K_fin := (Finset.univ : Finset F).filter (fun x ↦ x ∈ linearKernelSubmodule hq)
    have hK_sub : K_fin ⊆ P.roots.toFinset := fun x hx ↦ by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0, Polynomial.IsRoot.def]
      exact hP_eval x (Finset.mem_filter.mp hx).2
    have hcard_K : #K_fin = 2 ^ Module.finrank (ZMod 2) (linearKernelSubmodule hq) := by
      rw [show #K_fin = Nat.card (linearKernelSubmodule hq) by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype], card_linearKernelSubmodule]
    exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp (calc
      2 ^ Module.finrank (ZMod 2) (linearKernelSubmodule hq) = #K_fin := hcard_K.symm
      _ ≤ #P.roots.toFinset := Finset.card_le_card hK_sub
      _ ≤ Multiset.card P.roots := Multiset.toFinset_card_le _
      _ ≤ P.natDegree := Polynomial.card_roots' P
      _ ≤ 2 ^ (2 * (s + 1)) := hP_deg)

/-- `Lemma \ref{nonliearity_derivative}` (`main.tex:1469-1474`, repaired): for `r ≥ 1` and any
`ZMod 2`-linearly independent tuple `a : Fin (r - 1) → F`, the first-order nonlinearity of
$D_{a_{r-1}} \cdots D_{a_1} \mathrm{tr}_n(x^{2^{r+1}-1})$ is at least
$2^{n-1} - 2^{(n + 2r - 2)/2}$. -/
theorem firstNonlinearity_iterDeriv_traceMersenneFunc_ge {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod 2) F] {r : ℕ} (hr : 1 ≤ r) {a : Fin (r - 1) → F}
    (ha : LinearIndependent (ZMod 2) a) :
    (firstNonlinearity F (iterDeriv (List.ofFn a) (traceMersenneFunc F r)) : ℝ) ≥
      (2 : ℝ) ^ (Module.finrank (ZMod 2) F - 1) -
        (2 : ℝ) ^ (((Module.finrank (ZMod 2) F : ℝ) + 2 * (r : ℝ) - 2) / 2) := by
  have hq := isQuadraticFunction_iterDeriv_traceMersenneFunc hr a
  have hnl := firstNonlinearity_quadratic_real hq
  have hk_real : (Module.finrank (ZMod 2) (linearKernelSubmodule hq) : ℝ) ≤ 2 * (r : ℝ) := by
    exact_mod_cast finrank_linearKernelSubmodule_iterDeriv_traceMersenneFunc_le hr ha
  have hrpow_le : (2 : ℝ) ^ (((Module.finrank (ZMod 2) F : ℝ) +
      (Module.finrank (ZMod 2) (linearKernelSubmodule hq) : ℝ) - 2) / 2) ≤
      (2 : ℝ) ^ (((Module.finrank (ZMod 2) F : ℝ) + 2 * (r : ℝ) - 2) / 2) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  linarith

end DerivativeNonlinearity

/-! ### 2. Multiple-term square-completion inequality (`Lemma \ref{expansion_formula_multiple}`) -/

section ExpansionFormula

/-- General `Finset`-indexed square-completion inequality for sums of powers of `2`. -/
theorem add_sum_two_rpow_le_sq {ι : Type*} (s : Finset ι) {c₀ α₀ : ℝ} (hc₀ : 0 < c₀)
    (c α : ι → ℝ) :
    c₀ * (2 : ℝ) ^ α₀ + ∑ i ∈ s, c i * (2 : ℝ) ^ (α i) ≤
      (Real.sqrt c₀ * (2 : ℝ) ^ (α₀ / 2) +
        ∑ i ∈ s, (c i / (2 * Real.sqrt c₀)) * (2 : ℝ) ^ (α i - α₀ / 2)) ^ 2 := by
  set A : ℝ := Real.sqrt c₀ * (2 : ℝ) ^ (α₀ / 2)
  set S : ℝ := ∑ i ∈ s, (c i / (2 * Real.sqrt c₀)) * (2 : ℝ) ^ (α i - α₀ / 2)
  have hA2 : A ^ 2 = c₀ * (2 : ℝ) ^ α₀ := by
    rw [show A ^ 2 = (Real.sqrt c₀) ^ 2 * ((2 : ℝ) ^ (α₀ / 2)) ^ 2 by dsimp only [A]; ring,
      Real.sq_sqrt hc₀.le, ← Real.rpow_natCast ((2 : ℝ) ^ (α₀ / 2)) 2,
      ← Real.rpow_mul two_pos.le]; congr 2; push_cast; ring
  have h2AS : 2 * A * S = ∑ i ∈ s, c i * (2 : ℝ) ^ (α i) := by
    dsimp only [A, S]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show 2 * (Real.sqrt c₀ * (2 : ℝ) ^ (α₀ / 2)) *
          ((c i / (2 * Real.sqrt c₀)) * (2 : ℝ) ^ (α i - α₀ / 2)) =
        (2 * Real.sqrt c₀ / (2 * Real.sqrt c₀)) * c i *
          ((2 : ℝ) ^ (α₀ / 2) * (2 : ℝ) ^ (α i - α₀ / 2)) by ring,
      div_self (mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr hc₀).ne'), one_mul,
      ← Real.rpow_add two_pos, show α₀ / 2 + (α i - α₀ / 2) = α i by ring]
  linarith [sq_nonneg S, show (A + S) ^ 2 = A ^ 2 + 2 * A * S + S ^ 2 by ring]

/-- Square-root form of `add_sum_two_rpow_le_sq` when all tail coefficients are nonnegative. -/
theorem sqrt_add_sum_two_rpow_le {ι : Type*} (s : Finset ι) {c₀ α₀ : ℝ} (hc₀ : 0 < c₀)
    {c α : ι → ℝ} (hc : ∀ i ∈ s, 0 ≤ c i) :
    Real.sqrt (c₀ * (2 : ℝ) ^ α₀ + ∑ i ∈ s, c i * (2 : ℝ) ^ (α i)) ≤
      Real.sqrt c₀ * (2 : ℝ) ^ (α₀ / 2) +
        ∑ i ∈ s, (c i / (2 * Real.sqrt c₀)) * (2 : ℝ) ^ (α i - α₀ / 2) := by
  refine Real.sqrt_le_iff.mpr ⟨add_nonneg (by positivity) (Finset.sum_nonneg fun i hi ↦ ?_),
    add_sum_two_rpow_le_sq s hc₀ c α⟩
  have := hc i hi; have := Real.sqrt_nonneg c₀; positivity

/-- General multiple-term square-completion bound: for `r ≥ 1` and `c α : Fin r → ℝ` with
`0 < c 0`, `∑ i, c i * 2^(α i)` is bounded above by the completed square of `√(c 0) * 2^(α 0 / 2)`
plus the tail sum over `Finset.univ.erase 0`. -/
theorem sum_mul_two_rpow_le_sq {r : ℕ} [NeZero r] {c α : Fin r → ℝ} (hc0 : 0 < c 0) :
    ∑ i : Fin r, c i * (2 : ℝ) ^ (α i) ≤
      (Real.sqrt (c 0) * (2 : ℝ) ^ (α 0 / 2) +
        ∑ i ∈ Finset.univ.erase 0,
          (c i / (2 * Real.sqrt (c 0))) * (2 : ℝ) ^ (α i - α 0 / 2)) ^ 2 := by
  rw [← Finset.add_sum_erase _ (fun i ↦ c i * (2 : ℝ) ^ (α i)) (Finset.mem_univ 0)]
  exact add_sum_two_rpow_le_sq (Finset.univ.erase 0) hc0 c α

/-- Square-root form of `sum_mul_two_rpow_le_sq` when all coefficients `c i` are nonnegative. -/
theorem sqrt_sum_mul_two_rpow_le {r : ℕ} [NeZero r] {c α : Fin r → ℝ} (hc0 : 0 < c 0)
    (hc : ∀ i : Fin r, 0 ≤ c i) :
    Real.sqrt (∑ i : Fin r, c i * (2 : ℝ) ^ (α i)) ≤
      Real.sqrt (c 0) * (2 : ℝ) ^ (α 0 / 2) +
        ∑ i ∈ Finset.univ.erase 0,
          (c i / (2 * Real.sqrt (c 0))) * (2 : ℝ) ^ (α i - α 0 / 2) := by
  rw [← Finset.add_sum_erase _ (fun i ↦ c i * (2 : ℝ) ^ (α i)) (Finset.mem_univ 0)]
  exact sqrt_add_sum_two_rpow_le (Finset.univ.erase 0) hc0 fun i _ ↦ hc i

/-- `Lemma \ref{expansion_formula_multiple}` (`main.tex:1519-1526`): scaled by `n : ℝ` in the
exponents, for any `r ≥ 1` (`[NeZero r]`) and `c α : Fin r → ℝ` with `0 < c 0`. -/
theorem expansion_formula_multiple {r : ℕ} [NeZero r] {c α : Fin r → ℝ} (hc0 : 0 < c 0) (n : ℝ) :
    ∑ i : Fin r, c i * (2 : ℝ) ^ (α i * n) ≤
      (Real.sqrt (c 0) * (2 : ℝ) ^ ((1 / 2 : ℝ) * α 0 * n) +
        ∑ i ∈ Finset.univ.erase 0,
          (c i / (2 * Real.sqrt (c 0))) * (2 : ℝ) ^ ((α i - (1 / 2 : ℝ) * α 0) * n)) ^ 2 := by
  simpa only [show (1 / 2 : ℝ) * α 0 * n = α 0 * n / 2 by ring,
    show ∀ i : Fin r, (α i - (1 / 2 : ℝ) * α 0) * n = α i * n - α 0 * n / 2 by intro i; ring] using
    sum_mul_two_rpow_le_sq (c := c) (α := fun i ↦ α i * n) hc0

end ExpansionFormula

/-! ### 3. Minimum iterated-derivative nonlinearity and recursive bound -/

section IterDerivRecurrence

/-- Minimum `(r - i)`-th order nonlinearity of `D_{a_i} ... D_{a_1} tr_n(x^{2^{r+1}-1})` over
all `ZMod 2`-linearly independent `i`-tuples `a : Fin i → F` (`l_i`). -/
noncomputable def minIterDerivNonlinearity (F : Type*) [Field F] [Fintype F] [Algebra (ZMod 2) F]
    (r i : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ a : Fin i → F, LinearIndependent (ZMod 2) a ∧
    nonlinearityOrder F ((r : ℤ) - i) (iterDeriv (List.ofFn a) (traceMersenneFunc F r)) = m}

/-- Definitional unfolding of `minIterDerivNonlinearity`. -/
lemma minIterDerivNonlinearity_def (F : Type*) [Field F] [Fintype F] [Algebra (ZMod 2) F]
    (r i : ℕ) :
    minIterDerivNonlinearity F r i =
      sInf {m : ℕ | ∃ a : Fin i → F, LinearIndependent (ZMod 2) a ∧
        nonlinearityOrder F ((r : ℤ) - i)
          (iterDeriv (List.ofFn a) (traceMersenneFunc F r)) = m} := by
  rw [minIterDerivNonlinearity]

/-- At `i = 0`, `minIterDerivNonlinearity F r 0 = nonlinearityOrder F r (traceMersenneFunc F r)`. -/
@[simp]
lemma minIterDerivNonlinearity_zero (F : Type*) [Field F] [Fintype F] [Algebra (ZMod 2) F]
    (r : ℕ) :
    minIterDerivNonlinearity F r 0 = nonlinearityOrder F r (traceMersenneFunc F r) := by
  have hset : {m : ℕ | ∃ a : Fin 0 → F, LinearIndependent (ZMod 2) a ∧
      nonlinearityOrder F ((r : ℤ) - (0 : ℕ))
        (iterDeriv (List.ofFn a) (traceMersenneFunc F r)) = m} =
      {nonlinearityOrder F r (traceMersenneFunc F r)} := by
    ext m; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun ⟨a, _, hm⟩ ↦ by
        have : a = Fin.elim0 := Subsingleton.elim _ _; subst this
        simpa [List.ofFn_zero, iterDeriv_nil] using hm.symm,
      fun hm ↦ hm ▸ ⟨Fin.elim0, linearIndependent_empty_type,
        by simp [List.ofFn_zero, iterDeriv_nil]⟩⟩
  rw [minIterDerivNonlinearity_def, hset, csInf_singleton]

/-- Upper bound on `minIterDerivNonlinearity F r i` from any `ZMod 2`-linearly independent tuple. -/
lemma minIterDerivNonlinearity_le {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {r i : ℕ} {a : Fin i → F} (ha : LinearIndependent (ZMod 2) a) :
    minIterDerivNonlinearity F r i ≤
      nonlinearityOrder F ((r : ℤ) - i) (iterDeriv (List.ofFn a) (traceMersenneFunc F r)) := by
  rw [minIterDerivNonlinearity_def]; exact Nat.sInf_le ⟨a, ha, rfl⟩

private lemma exists_minIterDerivNonlinearity_eq {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod 2) F] {r i : ℕ} (hi : i ≤ Module.finrank (ZMod 2) F) :
    ∃ a : Fin i → F, LinearIndependent (ZMod 2) a ∧
      nonlinearityOrder F ((r : ℤ) - i) (iterDeriv (List.ofFn a) (traceMersenneFunc F r)) =
        minIterDerivNonlinearity F r i := by
  have hmem : minIterDerivNonlinearity F r i ∈ {m : ℕ | ∃ a : Fin i → F,
      LinearIndependent (ZMod 2) a ∧
        nonlinearityOrder F ((r : ℤ) - i)
          (iterDeriv (List.ofFn a) (traceMersenneFunc F r)) = m} := by
    rw [minIterDerivNonlinearity_def]
    exact Nat.sInf_mem ⟨_, (Module.finBasis (ZMod 2) F) ∘ Fin.castLE hi,
      (Module.finBasis (ZMod 2) F).linearIndependent.comp _ (Fin.castLE_injective hi), rfl⟩
  exact hmem

/-- Gap `u_i = 2^(n - 1) - l_i` associated with `minIterDerivNonlinearity F r i`. -/
noncomputable def gapIterDeriv (F : Type*) [Field F] [Fintype F] [Algebra (ZMod 2) F]
    (r i : ℕ) : ℝ :=
  (2 : ℝ) ^ (Module.finrank (ZMod 2) F - 1) - (minIterDerivNonlinearity F r i : ℝ)

/-- Definitional unfolding of `gapIterDeriv`. -/
lemma gapIterDeriv_def (F : Type*) [Field F] [Fintype F] [Algebra (ZMod 2) F] (r i : ℕ) :
    gapIterDeriv F r i =
      (2 : ℝ) ^ (Module.finrank (ZMod 2) F - 1) - (minIterDerivNonlinearity F r i : ℝ) := by
  rw [gapIterDeriv]

/-- Nonnegativity of `gapIterDeriv F r i` when `i ≤ r` and `i ≤ finrank (ZMod 2) F`. -/
lemma gapIterDeriv_nonneg {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {r i : ℕ} (hir : i ≤ r) (hin : i ≤ Module.finrank (ZMod 2) F) :
    0 ≤ gapIterDeriv F r i := by
  obtain ⟨a, _, ha_eq⟩ := exists_minIterDerivNonlinearity_eq (r := r) hin
  have hle := nonlinearityOrder_le_half_card (F := F) (by omega : (0 : ℤ) ≤ (r : ℤ) - i)
    (iterDeriv (List.ofFn a) (traceMersenneFunc F r))
  have hcard : Fintype.card F = 2 * 2 ^ (Module.finrank (ZMod 2) F - 1) := by
    rw [BooleanFunction.card_eq_two_pow_finrank F, ← pow_succ',
      Nat.sub_add_cancel (Module.finrank_pos (R := ZMod 2) (M := F))]
  have hreal : (minIterDerivNonlinearity F r i : ℝ) ≤
      (2 : ℝ) ^ (Module.finrank (ZMod 2) F - 1) := by
    exact_mod_cast (show minIterDerivNonlinearity F r i ≤ 2 ^ (Module.finrank (ZMod 2) F - 1) by
      rw [← ha_eq]; omega)
  rw [gapIterDeriv_def]; linarith

/-- Base case `i = r - 1` for `gapIterDeriv` via
`firstNonlinearity_iterDeriv_traceMersenneFunc_ge`. -/
lemma gapIterDeriv_r_sub_one {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {r : ℕ} (hr : 1 ≤ r) (hn : r - 1 ≤ Module.finrank (ZMod 2) F) :
    gapIterDeriv F r (r - 1) ≤
      (2 : ℝ) ^ (((Module.finrank (ZMod 2) F : ℝ) + 2 * (r : ℝ) - 2) / 2) := by
  obtain ⟨a, ha, ha_eq⟩ := exists_minIterDerivNonlinearity_eq (r := r) hn
  have hnl := firstNonlinearity_iterDeriv_traceMersenneFunc_ge hr ha
  rw [show (r : ℤ) - (r - 1 : ℕ) = 1 by omega] at ha_eq
  change (nonlinearityOrder F 1 _ : ℝ) ≥ _ at hnl
  rw [ha_eq] at hnl
  rw [gapIterDeriv_def]; linarith

private lemma linearIndependent_snoc {F : Type*} [Field F] [Algebra (ZMod 2) F] {i : ℕ}
    {a : Fin i → F} (ha : LinearIndependent (ZMod 2) a) {b : F}
    (hb : b ∉ Submodule.span (ZMod 2) (Set.range a)) :
    LinearIndependent (ZMod 2) (Fin.snoc a b) := by
  refine Fintype.linearIndependent_iff.mpr fun g hg j ↦ ?_
  rw [Fin.sum_univ_castSucc] at hg; simp only [Fin.snoc_castSucc, Fin.snoc_last] at hg
  have hg_last : g (Fin.last i) = 0 := by
    by_contra hne
    rw [(by decide : ∀ z : ZMod 2, z ≠ 0 → z = 1) _ hne, one_smul] at hg
    refine hb (eq_neg_of_add_eq_zero_right hg ▸ Submodule.neg_mem _ (Submodule.sum_mem _ fun k _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)))
  rw [hg_last, zero_smul, add_zero] at hg
  exact Fin.lastCases hg_last (Fintype.linearIndependent_iff.mp ha _ hg) j

/-- Repaired recursive inequality `(1564)` (`main.tex:1556-1565`): when minimizing over
`ZMod 2`-linearly independent tuples, only the `2^i` elements of `span(a)` are excluded, giving
`u_i ≤ (1/2) * √(2^(n + i) + 2^(n + 1) * u_{i+1})`. -/
theorem gapIterDeriv_rec {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {r i : ℕ} (hr : 2 ≤ r) (hn : r - 1 ≤ Module.finrank (ZMod 2) F) (hi : i ≤ r - 2) :
    gapIterDeriv F r i ≤
      (1 / 2 : ℝ) * Real.sqrt ((2 : ℝ) ^ (Module.finrank (ZMod 2) F + i) +
        (2 : ℝ) ^ (Module.finrank (ZMod 2) F + 1) * gapIterDeriv F r (i + 1)) := by
  classical
  set n := Module.finrank (ZMod 2) F
  have hn1 : 1 ≤ n := Module.finrank_pos (R := ZMod 2) (M := F)
  have hi_n : i ≤ n := by omega
  obtain ⟨a, ha, ha_eq⟩ := exists_minIterDerivNonlinearity_eq (r := r) hi_n
  set g := iterDeriv (List.ofFn a) (traceMersenneFunc F r)
  have hcarlet := lower_nonlinearity_of_deriv (by omega : (1 : ℤ) ≤ (r : ℤ) - i) g
  set S : Submodule (ZMod 2) F := Submodule.span (ZMod 2) (Set.range a)
  let _ : Fintype S := Fintype.ofFinite S
  have hS_card : Fintype.card S = 2 ^ i := by
    rw [BooleanFunction.card_eq_two_pow_finrank, finrank_span_eq_card ha, Fintype.card_fin]
  have hnot_card : #(Finset.univ.filter fun b : F ↦ b ∉ S) = 2 ^ n - 2 ^ i := by
    rw [show (Finset.univ.filter fun b : F ↦ b ∉ S) =
        Finset.univ \ (Finset.univ.filter fun b : F ↦ b ∈ S) by ext b; simp,
      Finset.card_sdiff_of_subset (Finset.filter_subset _ _), Finset.card_univ,
      BooleanFunction.card_eq_two_pow_finrank F,
      show #(Finset.univ.filter fun b : F ↦ b ∈ S) = 2 ^ i by rw [← hS_card, Fintype.card_subtype]]
  have hsum_deriv : ((2 ^ n - 2 ^ i : ℕ) : ℝ) * (minIterDerivNonlinearity F r (i + 1) : ℝ) ≤
      ∑ b : F, (nonlinearityOrder F ((r : ℤ) - i - 1) (deriv b g) : ℝ) := by
    have hsub_sum : ∑ _b ∈ Finset.univ.filter (fun b : F ↦ b ∉ S),
          (minIterDerivNonlinearity F r (i + 1) : ℝ) ≤
        ∑ b ∈ Finset.univ.filter (fun b : F ↦ b ∉ S),
          (nonlinearityOrder F ((r : ℤ) - i - 1) (deriv b g) : ℝ) := by
      refine Finset.sum_le_sum fun b hb ↦ ?_
      have hsnoc : deriv b g = iterDeriv (List.ofFn (Fin.snoc a b)) (traceMersenneFunc F r) := by
        rw [List.ofFn_succ', List.concat_eq_append, iterDeriv_append, iterDeriv_singleton,
          iterDeriv_deriv_swap]; simp only [Fin.snoc_last, Fin.snoc_castSucc]; rfl
      have hmin := minIterDerivNonlinearity_le (r := r)
        (linearIndependent_snoc ha (Finset.mem_filter.mp hb).2)
      rw [← hsnoc, show (r : ℤ) - ((i + 1 : ℕ) : ℤ) = (r : ℤ) - i - 1 by omega] at hmin
      exact_mod_cast hmin
    rw [Finset.sum_const, nsmul_eq_mul, hnot_card] at hsub_sum
    exact hsub_sum.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun _ _ _ ↦ Nat.cast_nonneg _)
  have hu1_nn : 0 ≤ gapIterDeriv F r (i + 1) := gapIterDeriv_nonneg (by omega) (by omega)
  have hrad : (2 : ℝ) ^ (2 * n) -
      2 * ∑ b : F, (nonlinearityOrder F ((r : ℤ) - i - 1) (deriv b g) : ℝ) ≤
      (2 : ℝ) ^ (n + i) + (2 : ℝ) ^ (n + 1) * gapIterDeriv F r (i + 1) := by
    rw [show ((2 ^ n - 2 ^ i : ℕ) : ℝ) = (2 : ℝ) ^ n - (2 : ℝ) ^ i by
        rw [Nat.cast_sub (Nat.pow_le_pow_right two_pos hi_n)]; push_cast; rfl,
      show (minIterDerivNonlinearity F r (i + 1) : ℝ) =
        (2 : ℝ) ^ (n - 1) - gapIterDeriv F r (i + 1) by rw [gapIterDeriv_def]; ring] at hsum_deriv
    have h2pow : 2 * (2 : ℝ) ^ (n - 1) = (2 : ℝ) ^ n := by rw [← pow_succ', Nat.sub_add_cancel hn1]
    have hexp : (2 : ℝ) ^ (2 * n) -
        2 * (((2 : ℝ) ^ n - (2 : ℝ) ^ i) * ((2 : ℝ) ^ (n - 1) - gapIterDeriv F r (i + 1))) =
        (2 : ℝ) ^ (n + i) + (2 : ℝ) ^ (n + 1) * gapIterDeriv F r (i + 1) -
          (2 : ℝ) ^ (i + 1) * gapIterDeriv F r (i + 1) := by
      rw [show (2 : ℝ) ^ (2 * n) = (2 : ℝ) ^ n * (2 : ℝ) ^ n by rw [← pow_add, two_mul],
        show (2 : ℝ) ^ (n + i) = (2 : ℝ) ^ n * (2 : ℝ) ^ i by rw [pow_add],
        show (2 : ℝ) ^ (n + 1) = 2 * (2 : ℝ) ^ n by rw [pow_succ, mul_comm],
        show (2 : ℝ) ^ (i + 1) = 2 * (2 : ℝ) ^ i by rw [pow_succ, mul_comm],
        show 2 * (((2 : ℝ) ^ n - (2 : ℝ) ^ i) * ((2 : ℝ) ^ (n - 1) - gapIterDeriv F r (i + 1))) =
          ((2 : ℝ) ^ n - (2 : ℝ) ^ i) * (2 * (2 : ℝ) ^ (n - 1) -
            2 * gapIterDeriv F r (i + 1)) by ring, h2pow]; ring
    linarith [show 0 ≤ (2 : ℝ) ^ (i + 1) * gapIterDeriv F r (i + 1) by positivity]
  have hsqrt := Real.sqrt_le_sqrt hrad
  have ha_real : (minIterDerivNonlinearity F r i : ℝ) ≥ (2 : ℝ) ^ (n - 1) -
      (1 / 2 : ℝ) * Real.sqrt ((2 : ℝ) ^ (2 * n) -
        2 * ∑ b : F, (nonlinearityOrder F ((r : ℤ) - i - 1) (deriv b g) : ℝ)) := by
    simpa [ha_eq] using hcarlet
  rw [gapIterDeriv_def]; linarith

end IterDerivRecurrence

/-! ### 4. Closed-form bound (`Claim \ref{l_i_def}`) and main theorems -/

section MainTheorems

private noncomputable def gapBound (n r i : ℕ) : ℝ :=
  (2 : ℝ) ^ ((1 - (2 : ℝ) ^ (-(r - i : ℤ))) * (n : ℝ) + (r : ℝ) / (2 : ℝ) ^ (r - i - 1)) +
    ∑ j ∈ Finset.Icc 1 (r - i - 1), (2 : ℝ) ^ (i + j - 1) *
      (2 : ℝ) ^ ((((2 : ℝ) ^ j - 1) / (2 : ℝ) ^ (r - i)) * (n : ℝ) -
        (((2 : ℝ) ^ j - 1) / (2 : ℝ) ^ (r - i - 1)) * (r : ℝ) - (j : ℝ))

private lemma gapIterDeriv_le_aux {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {r : ℕ} (hr : 2 ≤ r) (hn : r - 1 ≤ Module.finrank (ZMod 2) F) :
    ∀ t : ℕ, t ≤ r - 1 →
      let i := r - 1 - t
      gapIterDeriv F r i ≤ (1 / 2 : ℝ) * gapBound (Module.finrank (ZMod 2) F) r i := by
  set nNat := Module.finrank (ZMod 2) F; intro t
  induction t with
  | zero =>
    intro _; simp only [Nat.sub_zero]
    refine (gapIterDeriv_r_sub_one (F := F) (by omega) hn).trans_eq ?_
    rw [gapBound, show (r : ℤ) - ((r - 1 : ℕ) : ℤ) = 1 by omega,
      show r - (r - 1) - 1 = 0 by omega, Finset.Icc_eq_empty_of_lt (by omega), Finset.sum_empty,
      add_zero, pow_zero, div_one, zpow_neg_one,
      show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by norm_num, ← Real.rpow_add two_pos]
    congr 1; dsimp only [nNat]; ring
  | succ t ih =>
    intro hts; set i := r - 1 - (t + 1)
    have hih := ih (by omega); rw [show r - 1 - t = i + 1 by omega] at hih
    set m := r - (i + 1)
    have hm1 : 1 ≤ m := by omega
    have hri : r - i = m + 1 := by omega
    have hri1 : r - i - 1 = m := by omega
    have hrec := gapIterDeriv_rec hr hn (by omega : i ≤ r - 2)
    have hstep : (2 : ℝ) ^ (nNat + 1) * gapIterDeriv F r (i + 1) ≤
        (2 : ℝ) ^ nNat * gapBound nNat r (i + 1) :=
      (mul_le_mul_of_nonneg_left hih (by positivity)).trans_eq (by rw [← mul_assoc, pow_succ]; ring)
    let α₀ : ℝ := (2 - (2 : ℝ) ^ (-(m : ℤ))) * (nNat : ℝ) + (r : ℝ) / (2 : ℝ) ^ (m - 1)
    let c : ℕ → ℝ := fun j ↦ (2 : ℝ) ^ (i + j)
    let α : ℕ → ℝ := fun j ↦ (1 + ((2 : ℝ) ^ j - 1) / (2 : ℝ) ^ m) * (nNat : ℝ) -
      (((2 : ℝ) ^ j - 1) / (2 : ℝ) ^ (m - 1)) * (r : ℝ) - (j : ℝ)
    have hsum_eq : (2 : ℝ) ^ (nNat + i) + (2 : ℝ) ^ nNat * gapBound nNat r (i + 1) =
        1 * (2 : ℝ) ^ α₀ + ∑ j ∈ Finset.Icc 0 (m - 1), c j * (2 : ℝ) ^ (α j) := by
      have herase : (Finset.Icc 0 (m - 1)).erase 0 = Finset.Icc 1 (m - 1) := by
        ext k; simp only [Finset.mem_erase, Finset.mem_Icc]; omega
      rw [← Finset.add_sum_erase (Finset.Icc 0 (m - 1)) (fun j ↦ c j * (2 : ℝ) ^ (α j))
        (Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩), herase, gapBound,
        show (r : ℤ) - ((i + 1 : ℕ) : ℤ) = m by omega,
        show r - (i + 1) - 1 = m - 1 from rfl, mul_add,
        show c 0 * (2 : ℝ) ^ (α 0) = (2 : ℝ) ^ (nNat + i) by
          simp only [c, α, add_zero, pow_zero, sub_self, zero_div, zero_mul, sub_zero,
            Nat.cast_zero, one_mul, Real.rpow_natCast, ← pow_add, add_comm i nNat],
        show (2 : ℝ) ^ nNat * (2 : ℝ) ^ ((1 - (2 : ℝ) ^ (-(m : ℤ))) * (nNat : ℝ) +
            (r : ℝ) / (2 : ℝ) ^ (m - 1)) = 1 * (2 : ℝ) ^ α₀ by
          rw [one_mul, ← Real.rpow_natCast (2 : ℝ) nNat, ← Real.rpow_add two_pos]
          congr 1; dsimp only [α₀]; ring,
        show (2 : ℝ) ^ nNat * ∑ j ∈ Finset.Icc 1 (m - 1), (2 : ℝ) ^ (i + 1 + j - 1) *
            (2 : ℝ) ^ ((((2 : ℝ) ^ j - 1) / (2 : ℝ) ^ m) * (nNat : ℝ) -
              (((2 : ℝ) ^ j - 1) / (2 : ℝ) ^ (m - 1)) * (r : ℝ) - (j : ℝ)) =
            ∑ j ∈ Finset.Icc 1 (m - 1), c j * (2 : ℝ) ^ (α j) by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [Finset.mem_Icc] at hj; dsimp only [c, α]
          rw [show i + 1 + j - 1 = i + j by omega, ← mul_assoc,
            mul_comm ((2 : ℝ) ^ nNat) ((2 : ℝ) ^ (i + j)), mul_assoc,
            ← Real.rpow_natCast (2 : ℝ) nNat, ← Real.rpow_add two_pos]; congr 2; ring]
      ring
    have hsqrt_le := (Real.sqrt_le_sqrt (show (2 : ℝ) ^ (Module.finrank (ZMod 2) F + i) +
        (2 : ℝ) ^ (Module.finrank (ZMod 2) F + 1) * gapIterDeriv F r (i + 1) ≤
        1 * (2 : ℝ) ^ α₀ + ∑ j ∈ Finset.Icc 0 (m - 1), c j * (2 : ℝ) ^ (α j) from by
      change (2 : ℝ) ^ (nNat + i) + (2 : ℝ) ^ (nNat + 1) * gapIterDeriv F r (i + 1) ≤ _
      linarith)).trans (sqrt_add_sum_two_rpow_le (Finset.Icc 0 (m - 1)) (c₀ := 1) (α₀ := α₀)
        (c := c) (α := α) one_pos (fun j _ ↦ by dsimp [c]; positivity))
    have h2m : (2 : ℝ) ^ m = 2 * (2 : ℝ) ^ (m - 1) := by rw [← pow_succ', Nat.sub_add_cancel hm1]
    have hlead_half : Real.sqrt 1 * (2 : ℝ) ^ (α₀ / 2) =
        (2 : ℝ) ^ ((1 - (2 : ℝ) ^ (-(r - i : ℤ))) * (nNat : ℝ) +
          (r : ℝ) / (2 : ℝ) ^ (r - i - 1)) := by
      rw [Real.sqrt_one, one_mul, show (r : ℤ) - (i : ℤ) = (m + 1 : ℕ) by omega, hri1]; congr 1
      rw [Nat.cast_add, Nat.cast_one, neg_add, zpow_add₀ two_ne_zero, zpow_neg_one,
        div_eq_mul_inv] at *; dsimp only [α₀]; rw [h2m]; ring
    have htail_eq : ∑ j ∈ Finset.Icc 0 (m - 1),
          (c j / (2 * Real.sqrt 1)) * (2 : ℝ) ^ (α j - α₀ / 2) =
        ∑ j ∈ Finset.Icc 1 (r - i - 1), (2 : ℝ) ^ (i + j - 1) *
          (2 : ℝ) ^ ((((2 : ℝ) ^ j - 1) / (2 : ℝ) ^ (r - i)) * (nNat : ℝ) -
            (((2 : ℝ) ^ j - 1) / (2 : ℝ) ^ (r - i - 1)) * (r : ℝ) - (j : ℝ)) := by
      rw [hri1, hri]
      refine Finset.sum_bij (fun j _ ↦ j + 1) (fun j hj ↦ by rw [Finset.mem_Icc] at hj ⊢; omega)
        (fun _ _ _ _ h ↦ by omega) (fun j hj ↦ ⟨j - 1, Finset.mem_Icc.mpr ⟨Nat.zero_le _, by
          rw [Finset.mem_Icc] at hj; omega⟩, by rw [Finset.mem_Icc] at hj; omega⟩) (fun j _ ↦ ?_)
      rw [Real.sqrt_one, mul_one, show i + (j + 1) - 1 = i + j by omega]; dsimp only [c, α, α₀]
      rw [div_eq_mul_inv, show (2 : ℝ)⁻¹ = (2 : ℝ) ^ (-1 : ℝ) by norm_num, mul_assoc,
        ← Real.rpow_add two_pos]; congr 2
      rw [zpow_neg, zpow_natCast, pow_succ' (2 : ℝ) m, h2m, pow_succ' (2 : ℝ) j,
        Nat.cast_add, Nat.cast_one]; field_simp; ring
    rw [hlead_half, htail_eq] at hsqrt_le
    exact hrec.trans (mul_le_mul_of_nonneg_left hsqrt_le (by norm_num))

/-- `Claim \ref{l_i_def}` (`main.tex:1567-1574`, repaired): closed-form upper bound on
`gapIterDeriv F r i` for `2 ≤ r`, `r - 1 ≤ finrank (ZMod 2) F`, and `i ≤ r - 2`. -/
theorem gapIterDeriv_le {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {r i : ℕ} (hr : 2 ≤ r) (hn : r - 1 ≤ Module.finrank (ZMod 2) F) (hi : i ≤ r - 2) :
    gapIterDeriv F r i ≤
      (1 / 2 : ℝ) *
        ((2 : ℝ) ^ ((1 - (2 : ℝ) ^ (-(r - i : ℤ))) * (Module.finrank (ZMod 2) F : ℝ) +
            (r : ℝ) / (2 : ℝ) ^ (r - i - 1)) +
          ∑ j ∈ Finset.Icc 1 (r - i - 1),
            (2 : ℝ) ^ (i + j - 1) *
              (2 : ℝ) ^ ((((2 : ℝ) ^ j - 1) / (2 : ℝ) ^ (r - i)) *
                  (Module.finrank (ZMod 2) F : ℝ) -
                (((2 : ℝ) ^ j - 1) / (2 : ℝ) ^ (r - i - 1)) * (r : ℝ) - (j : ℝ))) := by
  have haux := gapIterDeriv_le_aux hr hn (r - 1 - i) (by omega)
  rwa [show r - 1 - (r - 1 - i) = i by omega] at haux

/-- `Theorem \ref{lower_nlr_high}` (`main.tex:1539-1544`): for any `r ≥ 1` and any finite
extension `F` of `ZMod 2` (`n = Module.finrank (ZMod 2) F`),
$\mathrm{nl}_r(\mathrm{tr}_n(x^{2^{r+1}-1}))$ is at least
$2^{n-1} - 2^{(1-2^{-r})n + r/2^{r-1} - 1} - \frac{r-1}{4} 2^{n/2}$. -/
theorem nonlinearityOrder_traceMersenneFunc {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod 2) F] {r : ℕ} (hr : 1 ≤ r) :
    (nonlinearityOrder F r (traceMersenneFunc F r) : ℝ) ≥
      (2 : ℝ) ^ (Module.finrank (ZMod 2) F - 1) -
        (2 : ℝ) ^ ((1 - (2 : ℝ) ^ (-(r : ℤ))) * (Module.finrank (ZMod 2) F : ℝ) +
          (r : ℝ) / (2 : ℝ) ^ (r - 1) - 1) -
        (((r : ℝ) - 1) / 4) * (2 : ℝ) ^ ((Module.finrank (ZMod 2) F : ℝ) / 2) := by
  set n := Module.finrank (ZMod 2) F
  have hn1 : 1 ≤ n := Module.finrank_pos (R := ZMod 2) (M := F)
  rcases eq_or_lt_of_le hr with rfl | hr2
  · have hfn := firstNonlinearity_iterDeriv_traceMersenneFunc_ge (F := F) (r := 1) le_rfl
      (linearIndependent_empty_type : LinearIndependent (ZMod 2) (Fin.elim0 : Fin 0 → F))
    change (nonlinearityOrder F 1 _ : ℝ) ≥ _ at hfn
    simp only [List.ofFn_zero, iterDeriv_nil, Nat.cast_one] at hfn ⊢
    rw [show (1 - (2 : ℝ) ^ (-(1 : ℤ))) * (n : ℝ) + (1 : ℝ) / (2 : ℝ) ^ (1 - 1) - 1 =
        ((n : ℝ) + 2 * 1 - 2) / 2 by norm_num; ring,
      show (((1 : ℝ) - 1) / 4) * (2 : ℝ) ^ ((n : ℝ) / 2) = 0 by norm_num, sub_zero]; exact hfn
  · by_cases hn2r : n ≤ 2 * r
    · have hexp_le : ((n - 1 : ℕ) : ℝ) ≤
          (1 - (2 : ℝ) ^ (-(r : ℤ))) * (n : ℝ) + (r : ℝ) / (2 : ℝ) ^ (r - 1) - 1 := by
        rw [Nat.cast_sub hn1, Nat.cast_one]
        have hn_r : (n : ℝ) ≤ 2 * (r : ℝ) := by exact_mod_cast hn2r
        have h2r : (2 : ℝ) ^ r = 2 * (2 : ℝ) ^ (r - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel (by omega)]
        rw [show (1 - (2 : ℝ) ^ (-(r : ℤ))) * (n : ℝ) + (r : ℝ) / (2 : ℝ) ^ (r - 1) - 1 =
            ((n : ℝ) - 1) + (2 * (r : ℝ) - (n : ℝ)) / (2 : ℝ) ^ r by
          rw [zpow_neg, zpow_natCast, h2r]; ring]
        linarith [div_nonneg (show 0 ≤ 2 * (r : ℝ) - (n : ℝ) by linarith)
          (show (0 : ℝ) ≤ (2 : ℝ) ^ r by positivity)]
      have hpow_le : (2 : ℝ) ^ (n - 1) ≤
          (2 : ℝ) ^ ((1 - (2 : ℝ) ^ (-(r : ℤ))) * (n : ℝ) + (r : ℝ) / (2 : ℝ) ^ (r - 1) - 1) :=
        (Real.rpow_natCast (2 : ℝ) (n - 1)).symm.trans_le
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le)
      have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
      linarith [Nat.cast_nonneg (α := ℝ) (nonlinearityOrder F r (traceMersenneFunc F r)),
        show 0 ≤ (((r : ℝ) - 1) / 4) * (2 : ℝ) ^ ((n : ℝ) / 2) by positivity]
    · have hgap := gapIterDeriv_le (F := F) hr2 (by omega) (by omega : 0 ≤ r - 2)
      rw [gapIterDeriv_def, minIterDerivNonlinearity_zero, Nat.sub_zero, Nat.cast_zero,
        sub_zero] at hgap
      have hlead : (1 / 2 : ℝ) * (2 : ℝ) ^ ((1 - (2 : ℝ) ^ (-(r : ℤ))) * (n : ℝ) +
            (r : ℝ) / (2 : ℝ) ^ (r - 1)) =
          (2 : ℝ) ^ ((1 - (2 : ℝ) ^ (-(r : ℤ))) * (n : ℝ) +
            (r : ℝ) / (2 : ℝ) ^ (r - 1) - 1) := by
        rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by norm_num, ← Real.rpow_add two_pos]
        congr 1; ring
      have hsum_le : (1 / 2 : ℝ) * ∑ j ∈ Finset.Icc 1 (r - 1), (2 : ℝ) ^ (0 + j - 1) *
            (2 : ℝ) ^ ((((2 : ℝ) ^ j - 1) / (2 : ℝ) ^ r) * (n : ℝ) -
              (((2 : ℝ) ^ j - 1) / (2 : ℝ) ^ (r - 1)) * (r : ℝ) - (j : ℝ)) ≤
          (((r : ℝ) - 1) / 4) * (2 : ℝ) ^ ((n : ℝ) / 2) := by
        rw [Finset.mul_sum]
        refine (Finset.sum_le_sum (g := fun _ ↦ (1 / 4 : ℝ) * (2 : ℝ) ^ ((n : ℝ) / 2))
          fun j hj ↦ ?_).trans_eq (by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, show r - 1 + 1 - 1 = r - 1 by omega,
            Nat.cast_sub (by omega), Nat.cast_one]; ring)
        rw [Finset.mem_Icc] at hj
        have hcoef : (1 / 2 : ℝ) * (2 : ℝ) ^ (0 + j - 1) * (2 : ℝ) ^ (-(j : ℝ)) = 1 / 4 := by
          rw [zero_add, ← Real.rpow_natCast (2 : ℝ) (j - 1),
            show ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 by rw [Nat.cast_sub hj.1, Nat.cast_one],
            show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by norm_num, mul_assoc,
            ← Real.rpow_add two_pos, ← Real.rpow_add two_pos,
            show (-1 : ℝ) + ((j : ℝ) - 1 + -(j : ℝ)) = -2 by ring]; norm_num
        rw [show (1 / 2 : ℝ) * ((2 : ℝ) ^ (0 + j - 1) *
              (2 : ℝ) ^ ((((2 : ℝ) ^ j - 1) / (2 : ℝ) ^ r) * (n : ℝ) -
                (((2 : ℝ) ^ j - 1) / (2 : ℝ) ^ (r - 1)) * (r : ℝ) - (j : ℝ))) =
            ((1 / 2 : ℝ) * (2 : ℝ) ^ (0 + j - 1) * (2 : ℝ) ^ (-(j : ℝ))) *
              (2 : ℝ) ^ ((((2 : ℝ) ^ j - 1) / (2 : ℝ) ^ r) * (n : ℝ) -
                (((2 : ℝ) ^ j - 1) / (2 : ℝ) ^ (r - 1)) * (r : ℝ)) by
          rw [sub_eq_add_neg _ (j : ℝ), Real.rpow_add two_pos]; ring, hcoef]
        refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
          (by norm_num)
        have hpowj : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (r - 1) := pow_le_pow_right₀ (by norm_num) hj.2
        have h2r : (2 : ℝ) ^ r = 2 * (2 : ℝ) ^ (r - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel (by omega)]
        have hfrac_n : (((2 : ℝ) ^ j - 1) / (2 : ℝ) ^ r) ≤ 1 / 2 := by
          rw [h2r, div_le_iff₀ (by positivity)]; linarith
        have hterm_r : 0 ≤ (((2 : ℝ) ^ j - 1) / (2 : ℝ) ^ (r - 1)) * (r : ℝ) := by
          have : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num); positivity
        nlinarith [show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg _]
      rw [mul_add, hlead] at hgap; linarith

/-- `Theorem \ref{theorem_4}` (`main.tex:418-425`): specialization of `Theorem \ref{lower_nlr_high}`
for `r ≥ 2`. -/
theorem nonlinearityOrder_traceMersenneFunc_two_le {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod 2) F] {r : ℕ} (hr : 2 ≤ r) :
    (nonlinearityOrder F r (traceMersenneFunc F r) : ℝ) ≥
      (2 : ℝ) ^ (Module.finrank (ZMod 2) F - 1) -
        (2 : ℝ) ^ ((1 - (2 : ℝ) ^ (-(r : ℤ))) * (Module.finrank (ZMod 2) F : ℝ) +
          (r : ℝ) / (2 : ℝ) ^ (r - 1) - 1) -
        (((r : ℝ) - 1) / 4) * (2 : ℝ) ^ ((Module.finrank (ZMod 2) F : ℝ) / 2) :=
  nonlinearityOrder_traceMersenneFunc (by omega)

/-- Exponential identity from the `Remark` (`main.tex:1611-1619`): for `1 ≤ n`,
$2^{n-1} - 2^{(1 - 2^{-r})n + r/2^{r-1} - 1} = 2^{n-1} (1 - \exp(-(\ln 2)(n/2^r - r/2^{r-1})))$. -/
theorem nonlinearityOrder_traceMersenneFunc_exp {n r : ℕ} (hn : 1 ≤ n) :
    (2 : ℝ) ^ (n - 1) -
        (2 : ℝ) ^ ((1 - (2 : ℝ) ^ (-(r : ℤ))) * (n : ℝ) + (r : ℝ) / (2 : ℝ) ^ (r - 1) - 1) =
      (2 : ℝ) ^ (n - 1) *
        (1 - Real.exp (-(Real.log 2 * ((n : ℝ) / (2 : ℝ) ^ r - (r : ℝ) / (2 : ℝ) ^ (r - 1))))) := by
  have hexp : (1 - (2 : ℝ) ^ (-(r : ℤ))) * (n : ℝ) + (r : ℝ) / (2 : ℝ) ^ (r - 1) - 1 =
      ((n - 1 : ℕ) : ℝ) + (-((n : ℝ) / (2 : ℝ) ^ r - (r : ℝ) / (2 : ℝ) ^ (r - 1))) := by
    rw [Nat.cast_sub hn, Nat.cast_one, zpow_neg, zpow_natCast]; ring
  rw [hexp, Real.rpow_add two_pos, Real.rpow_natCast, Real.rpow_def_of_pos two_pos, mul_neg]
  ring

/-- Exponential form of `Theorem \ref{lower_nlr_high}` (`Remark`, `main.tex:1611-1619`). -/
theorem nonlinearityOrder_traceMersenneFunc_ge_exp {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod 2) F] {r : ℕ} (hr : 1 ≤ r) :
    (nonlinearityOrder F r (traceMersenneFunc F r) : ℝ) ≥
      (2 : ℝ) ^ (Module.finrank (ZMod 2) F - 1) *
          (1 - Real.exp (-(Real.log 2 *
            ((Module.finrank (ZMod 2) F : ℝ) / (2 : ℝ) ^ r - (r : ℝ) / (2 : ℝ) ^ (r - 1))))) -
        (((r : ℝ) - 1) / 4) * (2 : ℝ) ^ ((Module.finrank (ZMod 2) F : ℝ) / 2) := by
  have hn : 1 ≤ Module.finrank (ZMod 2) F := Module.finrank_pos (R := ZMod 2) (M := F)
  rw [← nonlinearityOrder_traceMersenneFunc_exp hn (r := r)]
  exact nonlinearityOrder_traceMersenneFunc (F := F) hr

end MainTheorems

end Papers.arxiv_2309_11229
