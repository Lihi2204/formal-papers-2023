module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johan Chrisnata, Han Mao Kiah, Van Long
   Phuoc Pham, "Deletion Correcting Codes for Efficient DNA Synthesis", arXiv:2305.07274 (v1),
   https://arxiv.org/abs/2305.07274. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2305_07274.Defs
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Generating Function, Recursive Partition, and Differential Complement Bound for $W(n, T)$

This module establishes the enumerative and structural properties of the largest
$(n, T)$-synthesis codes $W(n, T) = \{\bx \in \Sigma^n \mid S(\bx) \le T\}$ and their sizes
$A(n, T) = |W(n, T)|$:
1. The formal power series generating function of Lenz et al. (Proposition in Section 2):
   $$\left(\sum_{T \ge 0} A(n, T) z^T\right)(1 - z) = (z + z^2 + z^3 + z^4)^n$$
   and
   $$\left(\sum_{T \ge 0} A(n, T) z^T\right)(1 - z)^{n+1} = z^n (1 - z^4)^n.$$
2. The recursive decomposition of $W(n, T)$ via the step-extension maps $\sigma^{n,k}_T$
   (Theorem `\ref{recursion}`), the linear recurrence $A(n, T) = \sum_{k=1}^4 A(n-1, T-k)$
   (Corollary `\ref{cor:ranking}`), base cases (Proposition `\ref{prop:base}`), and concrete
   values such as $A(3, 6) = 20$ (Example `\ref{ex:ranking}`).
3. The differential complement involution $\bx \mapsto D^{-1}(5 - D(\bx))$ satisfying
   $S(\bx) + S(\overline{\bx}) = 5n$, yielding the halving lower bound $4^n \le 2 A(n, T)$ for
   $2.5 n \le T$ used in Corollary `\ref{cor:VTabT}` and Section 3.2.

## Main declarations

* `synthCodeGenFun`, `synthCodeGenFun_mul_one_sub_X`, `synthCodeGenFun_mul_one_sub_X_pow_succ`:
  ordinary generating function of $A(n, T)$ and the Lenz et al. formal power series identities.
* `sigmaExt`, `sigmaExt_injective`, `mem_synthCodeSet_sigmaExt`, `synthCodeSet_eq_biUnion`,
  `synthCodeSize_rec`: step-extension maps, disjoint union recursion for $W(n, T)$, and
  recurrence for $A(n, T)$.
* `synthCodeSet_one`, `synthCodeSize_one`, `synthCodeSet_zero_time`, `synthCodeSize_zero_time`,
  `example_synthCodeSize_3_6`: base cases and worked example $A(3, 6) = 20$.
* `compSym`, `compDiffWord`, `compDiffWord_involutive`, `compDiffWord_ne_self`,
  `synthesisTime_add_synthesisTime_compDiffWord`, `four_pow_le_two_mul_synthCodeSize`:
  differential complement involution and cardinality lower bound for $2.5 n \le T$.

## Source correspondence

* `Deletion_Correcting_Codes_arxiv.tex`:
  * Section 2, Proposition (Lenz et al., lines 357–361): `synthCodeGenFun`,
    `synthCodeGenFun_mul_one_sub_X`, `synthCodeGenFun_mul_one_sub_X_pow_succ`.
  * Section 2.1, Corollary `\ref{cor:VTabT}` (lines 423–425) and Section 3.2, Algorithm
    `\ref{alg:constrainedencoder}` (lines 707–720): `compSym`, `compDiffWord`,
    `synthesisTime_add_synthesisTime_compDiffWord`, `four_pow_le_two_mul_synthCodeSize`.
  * Section 3.1, Theorem `\ref{recursion}` (lines 564–576), Corollary `\ref{cor:ranking}`
    (lines 578–580), Proposition `\ref{prop:base}` (lines 581–588), Example `\ref{ex:ranking}`
    (lines 591–620): `sigmaExt`, `sigmaExt_injective`, `synthCodeSet_eq_biUnion`,
    `synthCodeSize_rec`, `synthCodeSet_one`, `synthCodeSize_one`, `synthCodeSet_zero_time`,
    `example_synthCodeSize_3_6`.
-/

public section

namespace Papers.arxiv_2305_07274

/-! ### Generating function of $A(n, T)$ -/

/-- The ordinary generating function $\sum_{T \ge 0} A(n, T) z^T$ of the largest $(n, T)$-synthesis
code sizes in `PowerSeries R`. -/
noncomputable def synthCodeGenFun (R : Type*) [Semiring R] (n : ℕ) : PowerSeries R :=
  PowerSeries.mk fun T ↦ (synthCodeSize n T : R)

@[simp]
theorem coeff_synthCodeGenFun (R : Type*) [Semiring R] (n T : ℕ) :
    PowerSeries.coeff T (synthCodeGenFun R n) = (synthCodeSize n T : R) :=
  PowerSeries.coeff_mk T _

theorem synthCodeGenFun_def (R : Type*) [Semiring R] (n : ℕ) :
    synthCodeGenFun R n = PowerSeries.mk fun T ↦ (synthCodeSize n T : R) := by
  ext T
  simp

private noncomputable def stepPoly (R : Type*) [Semiring R] : PowerSeries R :=
  PowerSeries.X + PowerSeries.X ^ 2 + PowerSeries.X ^ 3 + PowerSeries.X ^ 4

private lemma coeff_stepPoly (R : Type*) [Semiring R] (k : ℕ) :
    PowerSeries.coeff k (stepPoly R) =
      if 1 ≤ k ∧ k ≤ 4 then (1 : R) else 0 := by
  simp only [stepPoly, map_add, PowerSeries.coeff_X, PowerSeries.coeff_X_pow]
  rcases k with _ | _ | _ | _ | _ | k <;> simp

private lemma coeff_zero_mul_X {R : Type*} [Semiring R] (φ : PowerSeries R) :
    PowerSeries.coeff 0 (φ * PowerSeries.X) = 0 := by
  rw [PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  have hp0 : p.2 = 0 := by
    have hsum := Finset.mem_antidiagonal.mp hp
    omega
  rw [hp0, PowerSeries.coeff_zero_X, mul_zero]

private def normEqFinset (n T : ℕ) : Finset (Fin n → Fin 4) :=
  Finset.univ.filter (fun d ↦ wordNorm d = T)

private lemma normEqFinset_zero_len (T : ℕ) :
    (normEqFinset 0 T).card = if T = 0 then 1 else 0 := by
  by_cases hT : T = 0
  · subst hT
    have huniv : normEqFinset 0 0 = Finset.univ := by
      ext d
      simp [normEqFinset]
    simp [huniv]
  · have hemp : normEqFinset 0 T = ∅ := by
      ext d
      simp [normEqFinset, Ne.symm hT]
    simp [hemp, hT]

private lemma normEqFinset_succ_zero (n : ℕ) :
    (normEqFinset (n + 1) 0).card = 0 := by
  have hemp : normEqFinset (n + 1) 0 = ∅ := by
    ext d
    simp only [normEqFinset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
      iff_false]
    have hlen : n + 1 ≤ wordNorm d := by
      calc n + 1 = ∑ _ : Fin (n + 1), 1 := by simp
        _ ≤ ∑ i : Fin (n + 1), symVal (d i) := Finset.sum_le_sum fun i _ ↦ symVal_pos _
    omega
  simp [hemp]

private lemma card_normEqFinset_succ (n T : ℕ) :
    (normEqFinset (n + 1) T).card =
      ∑ a : Fin 4, if symVal a ≤ T then (normEqFinset n (T - symVal a)).card else 0 := by
  have hbij :
      (normEqFinset (n + 1) T).card =
        ((Finset.univ : Finset ((Fin n → Fin 4) × Fin 4)).filter
          (fun p ↦ wordNorm p.1 + symVal p.2 = T)).card := by
    refine Finset.card_bij (fun d _ ↦ (Fin.init d, d (Fin.last n))) ?_ ?_ ?_
    · intro d hd
      simp only [normEqFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
      have hsnoc : Fin.snoc (Fin.init d) (d (Fin.last n)) = d := Fin.snoc_init_self d
      rw [← hsnoc, wordNorm_snoc] at hd
      exact hd
    · intro d₁ _ d₂ _ heq
      have hinit : Fin.init d₁ = Fin.init d₂ := congrArg Prod.fst heq
      have hlast : d₁ (Fin.last n) = d₂ (Fin.last n) := congrArg Prod.snd heq
      rw [← Fin.snoc_init_self d₁, ← Fin.snoc_init_self d₂, hinit, hlast]
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      refine ⟨Fin.snoc p.1 p.2, ?_, ?_⟩
      · simp only [normEqFinset, Finset.mem_filter, Finset.mem_univ, true_and, wordNorm_snoc]
        exact hp
      · ext <;> simp
  have hsigma :
      (Finset.univ.sigma fun a : Fin 4 ↦
        if symVal a ≤ T then normEqFinset n (T - symVal a) else ∅).card =
      ((Finset.univ : Finset ((Fin n → Fin 4) × Fin 4)).filter
        (fun p ↦ wordNorm p.1 + symVal p.2 = T)).card := by
    refine Finset.card_bij (fun q _ ↦ (q.2, q.1)) ?_ ?_ ?_
    · intro q hq
      simp only [Finset.mem_sigma, Finset.mem_univ, true_and] at hq
      split_ifs at hq with hle
      · simp only [normEqFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
        omega
      · simp at hq
    · intro q₁ _ q₂ _ heq
      cases q₁
      cases q₂
      simp only [Prod.mk.injEq] at heq
      simp [heq.1, heq.2]
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      refine ⟨⟨p.2, p.1⟩, ?_, rfl⟩
      have hle : symVal p.2 ≤ T := by omega
      simp only [Finset.mem_sigma, Finset.mem_univ, true_and, hle, ↓reduceIte, normEqFinset,
        Finset.mem_filter]
      omega
  rw [hbij, ← hsigma, Finset.card_sigma]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  split_ifs <;> simp

private lemma coeff_stepPoly_pow (R : Type*) [Semiring R] (n T : ℕ) :
    PowerSeries.coeff T (stepPoly R ^ n) = ((normEqFinset n T).card : R) := by
  induction n generalizing T with
  | zero =>
    rw [pow_zero, PowerSeries.coeff_one, normEqFinset_zero_len]
    split_ifs <;> simp
  | succ n ih =>
    rw [pow_succ, PowerSeries.coeff_mul, card_normEqFinset_succ, Nat.cast_sum]
    have hsplit :
        (∑ p ∈ Finset.antidiagonal T,
          PowerSeries.coeff p.1 (stepPoly R ^ n) * PowerSeries.coeff p.2 (stepPoly R)) =
        ∑ k ∈ Finset.Icc 1 4,
          if k ≤ T then PowerSeries.coeff (T - k) (stepPoly R ^ n) else 0 := by
      rw [← Finset.Nat.sum_antidiagonal_swap, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      dsimp only [Prod.swap_prod_mk]
      have hterm :
          (∑ k ∈ Finset.range (T + 1),
            PowerSeries.coeff (T - k) (stepPoly R ^ n) * PowerSeries.coeff k (stepPoly R)) =
          ∑ k ∈ Finset.range (T + 1),
            if k ∈ Finset.Icc 1 4 then PowerSeries.coeff (T - k) (stepPoly R ^ n) else 0 := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [coeff_stepPoly]
        simp only [Finset.mem_Icc]
        split_ifs <;> simp
      rw [hterm, ← Finset.sum_filter]
      have hinter :
          (Finset.range (T + 1)).filter (fun k ↦ k ∈ Finset.Icc 1 4) =
            (Finset.Icc 1 4).filter (fun k ↦ k ≤ T) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
        omega
      rw [hinter, Finset.sum_filter]
    rw [hsplit]
    have hfin :
        (∑ a : Fin 4,
          ((if symVal a ≤ T then (normEqFinset n (T - symVal a)).card else 0 : ℕ) : R)) =
        ∑ k ∈ Finset.Icc 1 4,
          if k ≤ T then ((normEqFinset n (T - k)).card : R) else 0 := by
      refine Finset.sum_bij (fun a _ ↦ symVal a) ?_ ?_ ?_ ?_
      · intro a _
        simp only [Finset.mem_Icc]
        exact ⟨symVal_pos a, symVal_le_four a⟩
      · intro a₁ _ a₂ _ h
        exact symVal_injective h
      · intro k hk
        simp only [Finset.mem_Icc] at hk
        refine ⟨⟨k - 1, by omega⟩, Finset.mem_univ _, ?_⟩
        simp only [symVal_def]
        omega
      · intro a _
        split_ifs <;> simp
    rw [hfin]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs with hk
    · exact ih (T - k)
    · rfl

private lemma synthCodeSize_zero_eq_card_normEqFinset (n : ℕ) :
    synthCodeSize n 0 = (normEqFinset n 0).card := by
  cases n with
  | zero =>
    rw [normEqFinset_zero_len]
    simp only [↓reduceIte, synthCodeSize_def]
    have huniv : synthCodeSet 0 0 = Finset.univ := by
      ext x
      simp [synthCodeSet]
    simp [huniv]
  | succ n =>
    rw [normEqFinset_succ_zero, synthCodeSize_def]
    have hemp : synthCodeSet (n + 1) 0 = ∅ := by
      ext x
      simp only [synthCodeSet, Finset.mem_filter, Finset.mem_univ, true_and, Nat.le_zero,
        Finset.notMem_empty, iff_false]
      have hlen := length_le_synthesisTime x
      rw [synthesisTime_eq_wordNorm_diffWord] at hlen
      omega
    simp [hemp]

private lemma synthCodeSize_succ_eq (n t : ℕ) :
    synthCodeSize n (t + 1) = synthCodeSize n t + (normEqFinset n (t + 1)).card := by
  have hunion :
      synthCodeSet n (t + 1) =
        synthCodeSet n t ∪
          Finset.univ.filter (fun x : Fin n → Fin 4 ↦ wordNorm (diffWord x) = t + 1) := by
    ext x
    simp only [synthCodeSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hdisj :
      Disjoint (synthCodeSet n t)
        (Finset.univ.filter (fun x : Fin n → Fin 4 ↦ wordNorm (diffWord x) = t + 1)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [synthCodeSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
    omega
  have hbij :
      (Finset.univ.filter (fun x : Fin n → Fin 4 ↦ wordNorm (diffWord x) = t + 1)).card =
        (normEqFinset n (t + 1)).card := by
    refine Finset.card_bij (fun x _ ↦ diffWord x) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      simp only [normEqFinset, Finset.mem_filter, Finset.mem_univ, true_and, hx]
    · intro x₁ _ x₂ _ heq
      exact (diffWordEquiv n).injective heq
    · intro d hd
      simp only [normEqFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hd
      refine ⟨invDiffWord d, ?_, diffWord_invDiffWord d⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, diffWord_invDiffWord, hd]
  rw [synthCodeSize_def, hunion, Finset.card_union_of_disjoint hdisj, ← synthCodeSize_def, hbij]

/-- Proposition (Lenz et al.): the ordinary generating function of $A(n, T)$ satisfies
$$\left(\sum_{T \ge 0} A(n, T) z^T\right)(1 - z) = (z + z^2 + z^3 + z^4)^n$$
in `PowerSeries R` for any ring `R`. -/
theorem synthCodeGenFun_mul_one_sub_X (R : Type*) [Ring R] (n : ℕ) :
    synthCodeGenFun R n * (1 - PowerSeries.X) =
      (PowerSeries.X + PowerSeries.X ^ 2 + PowerSeries.X ^ 3 + PowerSeries.X ^ 4) ^ n := by
  change synthCodeGenFun R n * (1 - PowerSeries.X) = stepPoly R ^ n
  ext T
  rw [mul_sub, mul_one, map_sub, coeff_synthCodeGenFun, coeff_stepPoly_pow]
  cases T with
  | zero =>
    rw [coeff_zero_mul_X, sub_zero, synthCodeSize_zero_eq_card_normEqFinset]
  | succ t =>
    rw [PowerSeries.coeff_succ_mul_X, coeff_synthCodeGenFun, synthCodeSize_succ_eq, Nat.cast_add,
      add_sub_cancel_left]

/-- Proposition (Lenz et al.): multiplying by $(1 - z)^n$ gives
$$\left(\sum_{T \ge 0} A(n, T) z^T\right)(1 - z)^{n+1} = z^n (1 - z^4)^n$$
in `PowerSeries R` for any ring `R`. -/
theorem synthCodeGenFun_mul_one_sub_X_pow_succ (R : Type*) [Ring R] (n : ℕ) :
    synthCodeGenFun R n * (1 - PowerSeries.X) ^ (n + 1) =
      PowerSeries.X ^ n * (1 - PowerSeries.X ^ 4) ^ n := by
  have hpoly :
      (PowerSeries.X + PowerSeries.X ^ 2 + PowerSeries.X ^ 3 + PowerSeries.X ^ 4 : PowerSeries R) *
        (1 - PowerSeries.X) = PowerSeries.X * (1 - PowerSeries.X ^ 4) := by
    noncomm_ring
  have hcomm1 :
      Commute
        (PowerSeries.X + PowerSeries.X ^ 2 + PowerSeries.X ^ 3 + PowerSeries.X ^ 4 : PowerSeries R)
        (1 - PowerSeries.X) :=
    (Commute.one_right _).sub_right (PowerSeries.commute_X _)
  have hcomm2 : Commute (PowerSeries.X : PowerSeries R) (1 - PowerSeries.X ^ 4) :=
    (PowerSeries.commute_X (1 - PowerSeries.X ^ 4)).symm
  calc synthCodeGenFun R n * (1 - PowerSeries.X) ^ (n + 1)
    _ = (synthCodeGenFun R n * (1 - PowerSeries.X)) * (1 - PowerSeries.X) ^ n := by
        rw [pow_succ', mul_assoc]
    _ = (PowerSeries.X + PowerSeries.X ^ 2 + PowerSeries.X ^ 3 + PowerSeries.X ^ 4) ^ n *
          (1 - PowerSeries.X) ^ n := by
        rw [synthCodeGenFun_mul_one_sub_X]
    _ = ((PowerSeries.X + PowerSeries.X ^ 2 + PowerSeries.X ^ 3 + PowerSeries.X ^ 4) *
          (1 - PowerSeries.X)) ^ n :=
        (hcomm1.mul_pow n).symm
    _ = (PowerSeries.X * (1 - PowerSeries.X ^ 4)) ^ n := by
        rw [hpoly]
    _ = PowerSeries.X ^ n * (1 - PowerSeries.X ^ 4) ^ n :=
        hcomm2.mul_pow n

/-- Integer specialization of the Lenz et al. generating function identity. -/
theorem synthCodeGenFun_int_identities (n : ℕ) :
    synthCodeGenFun ℤ n * (1 - PowerSeries.X) =
      (PowerSeries.X + PowerSeries.X ^ 2 + PowerSeries.X ^ 3 + PowerSeries.X ^ 4) ^ n ∧
    synthCodeGenFun ℤ n * (1 - PowerSeries.X) ^ (n + 1) =
      PowerSeries.X ^ n * (1 - PowerSeries.X ^ 4) ^ n :=
  ⟨synthCodeGenFun_mul_one_sub_X ℤ n, synthCodeGenFun_mul_one_sub_X_pow_succ ℤ n⟩

/-- Rational specialization of the Lenz et al. generating function identity. -/
theorem synthCodeGenFun_rat_identities (n : ℕ) :
    synthCodeGenFun ℚ n * (1 - PowerSeries.X) =
      (PowerSeries.X + PowerSeries.X ^ 2 + PowerSeries.X ^ 3 + PowerSeries.X ^ 4) ^ n ∧
    synthCodeGenFun ℚ n * (1 - PowerSeries.X) ^ (n + 1) =
      PowerSeries.X ^ n * (1 - PowerSeries.X ^ 4) ^ n :=
  ⟨synthCodeGenFun_mul_one_sub_X ℚ n, synthCodeGenFun_mul_one_sub_X_pow_succ ℚ n⟩

/-! ### Recursive decomposition of $W(n, T)$ and recurrence for $A(n, T)$ -/

/-- The step-extension map $\sigma^{n,k}_T : \Sigma^{n-1} \to \Sigma^n$ for $n \ge 2$ and
$1 \le k \le 4$, appending $(x_{n-1} + k) \bmod 4$ (in shifted modulo-$4$ representation) to
$\bx \in \Sigma^{n-1}$. For $n < 2$, it defaults to `0`. -/
def sigmaExt (n k _T : ℕ) (x : Fin (n - 1) → Fin 4) : Fin n → Fin 4 :=
  if hn : 2 ≤ n then
    fun i ↦
      if hi : i.val < n - 1 then
        x ⟨i.val, hi⟩
      else
        shiftMod4 ((symVal (x ⟨n - 2, by omega⟩) : ℤ) + (k : ℤ))
  else
    0

theorem sigmaExt_eq_snoc {m k T : ℕ} (x : Fin (m + 1) → Fin 4) :
    sigmaExt (m + 2) k T x =
      Fin.snoc x (shiftMod4 ((symVal (x (Fin.last m)) : ℤ) + (k : ℤ))) := by
  ext ⟨i, hi⟩
  simp only [sigmaExt, Nat.add_sub_cancel, le_add_iff_nonneg_left, zero_le, ↓reduceDIte]
  rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
  · simp [Fin.snoc, hlt]
  · simp [Fin.snoc, Fin.last]

/-- For every $n \ge 2$, the step-extension map $\sigma^{n,k}_T$ is injective. -/
theorem sigmaExt_injective {n k T : ℕ} (hn : 2 ≤ n) : Function.Injective (sigmaExt n k T) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  intro x₁ x₂ heq
  rw [sigmaExt_eq_snoc, sigmaExt_eq_snoc] at heq
  funext i
  have hi := congrFun heq i.castSucc
  simpa using hi

private lemma symVal_shiftMod4_nat {k : ℕ} (hk1 : 1 ≤ k) (hk4 : k ≤ 4) :
    symVal (shiftMod4 (k : ℤ)) = k := by
  have hmod : ((k : ℤ) - 1) % 4 = (k : ℤ) - 1 := Int.emod_eq_of_lt (by omega) (by omega)
  rw [symVal_def, shiftMod4_val, hmod]
  omega

private lemma wordNorm_diffWord_sigmaExt {m k T : ℕ} (hk1 : 1 ≤ k) (hk4 : k ≤ 4)
    (x : Fin (m + 1) → Fin 4) :
    wordNorm (diffWord (sigmaExt (m + 2) k T x)) = wordNorm (diffWord x) + k := by
  rw [sigmaExt_eq_snoc, wordNorm_diffWord_snoc, shiftMod4_symVal_shiftMod4_sub]
  have hsub :
      (symVal (x (Fin.last m)) : ℤ) + (k : ℤ) - (symVal (x (Fin.last m)) : ℤ) = (k : ℤ) := by
    ring
  rw [hsub, symVal_shiftMod4_nat hk1 hk4]

/-- If $n \ge 2$, $1 \le k \le 4$, $k \le T$, and $\bx \in W(n-1, T-k)$, then
$\sigma^{n,k}_T(\bx) \in W(n, T)$. -/
theorem mem_synthCodeSet_sigmaExt {n k T : ℕ} (hn : 2 ≤ n) (hk1 : 1 ≤ k) (hk4 : k ≤ 4)
    (hkT : k ≤ T) {x : Fin (n - 1) → Fin 4} (hx : x ∈ synthCodeSet (n - 1) (T - k)) :
    sigmaExt n k T x ∈ synthCodeSet n T := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  simp only [synthCodeSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  rw [wordNorm_diffWord_sigmaExt hk1 hk4]
  omega

private lemma diffWord_sigmaExt_last {m k T : ℕ} (x : Fin (m + 1) → Fin 4) :
    diffWord (sigmaExt (m + 2) k T x) (Fin.last (m + 1)) = shiftMod4 (k : ℤ) := by
  rw [sigmaExt_eq_snoc, diffWord_snoc_last, shiftMod4_symVal_shiftMod4_sub]
  congr 1
  ring

/-- For $n \ge 2$ and distinct $k, k' \in \{1, 2, 3, 4\}$, the images of $\sigma^{n,k}_T$ and
$\sigma^{n,k'}_T$ are disjoint. -/
theorem sigmaExt_image_disjoint {n k k' T : ℕ} (hn : 2 ≤ n) (hk1 : 1 ≤ k) (hk4 : k ≤ 4)
    (hk'1 : 1 ≤ k') (hk'4 : k' ≤ 4) (hne : k ≠ k') (S : Finset (Fin (n - 1) → Fin 4))
    (S' : Finset (Fin (n - 1) → Fin 4)) :
    Disjoint (S.image (sigmaExt n k T)) (S'.image (sigmaExt n k' T)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [Finset.disjoint_left]
  rintro _ hx hx'
  rcases Finset.mem_image.mp hx with ⟨x, _, rfl⟩
  rcases Finset.mem_image.mp hx' with ⟨x', _, heq⟩
  have hlast := congrArg (fun w ↦ symVal (diffWord w (Fin.last (m + 1)))) heq
  simp only [diffWord_sigmaExt_last, symVal_shiftMod4_nat hk1 hk4,
    symVal_shiftMod4_nat hk'1 hk'4] at hlast
  exact hne hlast.symm

/-- Theorem `\ref{recursion}`: for every $n \ge 2$ and $T \ge 0$, $W(n, T)$ decomposes as the
disjoint union $\bigsqcup_{k=1}^4 \sigma^{n,k}_T(W(n-1, T-k))$. -/
theorem synthCodeSet_eq_biUnion {n T : ℕ} (hn : 2 ≤ n) :
    synthCodeSet n T =
      (Finset.Icc 1 4).biUnion (fun k ↦
        if k ≤ T then (synthCodeSet (n - 1) (T - k)).image (sigmaExt n k T) else ∅) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  ext y
  simp only [Finset.mem_biUnion, Finset.mem_Icc]
  constructor
  · intro hy
    simp only [synthCodeSet, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    let k := symVal (diffWord y (Fin.last (m + 1)))
    have hk1 : 1 ≤ k := symVal_pos _
    have hk4 : k ≤ 4 := symVal_le_four _
    let x : Fin (m + 1) → Fin 4 := Fin.init y
    have hy_snoc : y = Fin.snoc x (y (Fin.last (m + 1))) := (Fin.snoc_init_self y).symm
    have hnorm : wordNorm (diffWord y) = wordNorm (diffWord x) + k := by
      conv_lhs => rw [hy_snoc]
      exact wordNorm_diffWord_snoc x (y (Fin.last (m + 1)))
    have hkT : k ≤ T := by omega
    have hlast_eq :
        shiftMod4 ((symVal (x (Fin.last m)) : ℤ) + (k : ℤ)) = y (Fin.last (m + 1)) := by
      have hdiff_last :
          diffWord y (Fin.last (m + 1)) =
            shiftMod4 ((symVal (y (Fin.last (m + 1))) : ℤ) - (symVal (x (Fin.last m)) : ℤ)) := by
        conv_lhs => rw [hy_snoc]
        exact diffWord_snoc_last x (y (Fin.last (m + 1)))
      dsimp only [k]
      rw [hdiff_last, shiftMod4_symVal_add_shiftMod4]
      have hsub :
          (symVal (x (Fin.last m)) : ℤ) +
            ((symVal (y (Fin.last (m + 1))) : ℤ) - (symVal (x (Fin.last m)) : ℤ)) =
          (symVal (y (Fin.last (m + 1))) : ℤ) := by
        ring
      rw [hsub, shiftMod4_symVal]
    refine ⟨k, ⟨hk1, hk4⟩, ?_⟩
    simp only [hkT, ↓reduceIte, Finset.mem_image]
    refine ⟨x, ?_, ?_⟩
    · simp only [synthCodeSet, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    · rw [sigmaExt_eq_snoc, hlast_eq, ← hy_snoc]
  · rintro ⟨k, ⟨hk1, hk4⟩, hy⟩
    split_ifs at hy with hkT
    · rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      exact mem_synthCodeSet_sigmaExt (by omega) hk1 hk4 hkT hx
    · exact absurd hy (Finset.notMem_empty _)

/-- Corollary `\ref{cor:ranking}`: for every $n \ge 2$ and $T \ge 0$,
$$A(n, T) = \sum_{k=1}^4 A(n - 1, T - k)$$
with the convention $A(n - 1, T - k) = 0$ for $T < k$. -/
theorem synthCodeSize_rec {n T : ℕ} (hn : 2 ≤ n) :
    synthCodeSize n T =
      ∑ k ∈ Finset.Icc 1 4, if k ≤ T then synthCodeSize (n - 1) (T - k) else 0 := by
  rw [synthCodeSize_def, synthCodeSet_eq_biUnion hn, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs with hkT
    · rw [Finset.card_image_of_injective _ (sigmaExt_injective hn), synthCodeSize_def]
    · exact Finset.card_empty
  · intro k hk k' hk' hne
    rw [Finset.mem_coe, Finset.mem_Icc] at hk hk'
    dsimp only [Function.onFun]
    split_ifs
    · exact sigmaExt_image_disjoint hn hk.1 hk.2 hk'.1 hk'.2 hne _ _
    · exact Finset.disjoint_empty_right _
    · exact Finset.disjoint_empty_left _
    · exact Finset.disjoint_empty_left _

/-! ### Base cases and worked example -/

/-- Proposition `\ref{prop:base}` (length-$1$ case): $W(1, T)$ consists of all symbols of length $1$
whose nucleotide value in $\{1, 2, 3, 4\}$ is at most $T$. -/
theorem synthCodeSet_one (T : ℕ) :
    synthCodeSet 1 T = Finset.univ.filter (fun x : Fin 1 → Fin 4 ↦ symVal (x 0) ≤ T) := by
  ext x
  simp [synthCodeSet, wordNorm_def]

/-- Proposition `\ref{prop:base}` (length-$1$ cardinality): $A(1, T) = \min(T, 4)$. -/
theorem synthCodeSize_one (T : ℕ) : synthCodeSize 1 T = min T 4 := by
  rw [synthCodeSize_def, synthCodeSet_one]
  have hbij :
      (Finset.univ.filter (fun x : Fin 1 → Fin 4 ↦ symVal (x 0) ≤ T)).card =
        (Finset.univ.filter (fun a : Fin 4 ↦ symVal a ≤ T)).card := by
    refine Finset.card_bij (fun x _ ↦ x 0) ?_ ?_ ?_
    · intro x hx
      simpa using hx
    · intro x₁ _ x₂ _ h
      funext i
      fin_cases i
      exact h
    · intro a ha
      refine ⟨fun _ ↦ a, ?_, rfl⟩
      simpa using ha
  rw [hbij]
  rcases T with _ | _ | _ | _ | T
  · decide
  · decide
  · decide
  · decide
  · have huniv : Finset.univ.filter (fun a : Fin 4 ↦ symVal a ≤ T + 4) = Finset.univ := by
      ext a
      have ha := symVal_le_four a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      omega
    rw [huniv, Finset.card_univ, Fintype.card_fin]
    omega

/-- Proposition `\ref{prop:base}` (zero-time case): $W(n, 0) = \emptyset$ for all $n \ge 1$. -/
theorem synthCodeSet_zero_time {n : ℕ} (hn : 1 ≤ n) : synthCodeSet n 0 = ∅ := by
  ext x
  simp only [synthCodeSet, Finset.mem_filter, Finset.mem_univ, true_and, Nat.le_zero,
    Finset.notMem_empty, iff_false]
  have hlen := length_le_synthesisTime x
  rw [synthesisTime_eq_wordNorm_diffWord] at hlen
  omega

/-- Proposition `\ref{prop:base}` (zero-time cardinality): $A(n, 0) = 0$ for all $n \ge 1$. -/
theorem synthCodeSize_zero_time {n : ℕ} (hn : 1 ≤ n) : synthCodeSize n 0 = 0 := by
  rw [synthCodeSize_def, synthCodeSet_zero_time hn, Finset.card_empty]

/-- Example `\ref{ex:ranking}`: $A(2, 2) = 1$, $A(2, 3) = 3$, $A(2, 4) = 6$, $A(2, 5) = 10$, and
$A(3, 6) = 20$. -/
theorem example_synthCodeSize_3_6 :
    synthCodeSize 2 2 = 1 ∧
    synthCodeSize 2 3 = 3 ∧
    synthCodeSize 2 4 = 6 ∧
    synthCodeSize 2 5 = 10 ∧
    synthCodeSize 3 6 = 20 := by
  have hIcc : Finset.Icc 1 4 = ({1, 2, 3, 4} : Finset ℕ) := by decide
  have h22 : synthCodeSize 2 2 = 1 := by
    rw [synthCodeSize_rec (by omega), hIcc]
    simp [synthCodeSize_one]
  have h23 : synthCodeSize 2 3 = 3 := by
    rw [synthCodeSize_rec (by omega), hIcc]
    simp [synthCodeSize_one]
  have h24 : synthCodeSize 2 4 = 6 := by
    rw [synthCodeSize_rec (by omega), hIcc]
    simp [synthCodeSize_one]
  have h25 : synthCodeSize 2 5 = 10 := by
    rw [synthCodeSize_rec (by omega), hIcc]
    simp [synthCodeSize_one]
  have h36 : synthCodeSize 3 6 = 20 := by
    rw [synthCodeSize_rec (by omega), hIcc]
    simp [h25, h24, h23, h22]
  exact ⟨h22, h23, h24, h25, h36⟩

/-! ### Differential complement involution and halving lower bound -/

/-- The nucleotide complement $a \mapsto 5 - a$ on `Fin 4` (sending $1 \leftrightarrow 4$ and
$2 \leftrightarrow 3$ under `symVal`). -/
def compSym (a : Fin 4) : Fin 4 :=
  ⟨3 - a.val, by omega⟩

@[simp]
theorem symVal_compSym (a : Fin 4) : symVal (compSym a) = 5 - symVal a := by
  fin_cases a <;> decide

@[simp]
theorem compSym_compSym (a : Fin 4) : compSym (compSym a) = a := by
  fin_cases a <;> decide

theorem compSym_involutive : Function.Involutive compSym :=
  compSym_compSym

theorem compSym_ne_self (a : Fin 4) : compSym a ≠ a := by
  fin_cases a <;> decide

theorem symVal_add_symVal_compSym (a : Fin 4) : symVal a + symVal (compSym a) = 5 := by
  fin_cases a <;> decide

/-- The differential-word complement $D^{-1}(5 - D(\bx))$ of a quaternary word
$\bx \in \Sigma^n$. -/
def compDiffWord {n : ℕ} (x : Fin n → Fin 4) : Fin n → Fin 4 :=
  invDiffWord (fun i ↦ compSym (diffWord x i))

@[simp]
theorem diffWord_compDiffWord {n : ℕ} (x : Fin n → Fin 4) :
    diffWord (compDiffWord x) = fun i ↦ compSym (diffWord x i) :=
  diffWord_invDiffWord _

@[simp]
theorem compDiffWord_compDiffWord {n : ℕ} (x : Fin n → Fin 4) :
    compDiffWord (compDiffWord x) = x := by
  simp [compDiffWord]

theorem compDiffWord_involutive (n : ℕ) : Function.Involutive (compDiffWord (n := n)) :=
  compDiffWord_compDiffWord

theorem compDiffWord_injective (n : ℕ) : Function.Injective (compDiffWord (n := n)) :=
  (compDiffWord_involutive n).injective

theorem compDiffWord_ne_self {n : ℕ} (hn : 1 ≤ n) (x : Fin n → Fin 4) : compDiffWord x ≠ x := by
  intro h
  have hi0 := congrFun (congrArg diffWord h) ⟨0, hn⟩
  rw [diffWord_compDiffWord] at hi0
  exact compSym_ne_self _ hi0

/-- For every quaternary word $\bx \in \Sigma^n$, $S(\bx) + S(D^{-1}(5 - D(\bx))) = 5n$. -/
theorem synthesisTime_add_synthesisTime_compDiffWord {n : ℕ} (x : Fin n → Fin 4) :
    synthesisTime x + synthesisTime (compDiffWord x) = 5 * n := by
  rw [synthesisTime_eq_wordNorm_diffWord, synthesisTime_eq_wordNorm_diffWord,
    diffWord_compDiffWord, wordNorm_def, wordNorm_def, ← Finset.sum_add_distrib]
  calc ∑ i : Fin n, (symVal (diffWord x i) + symVal (compSym (diffWord x i)))
    _ = ∑ _ : Fin n, 5 := Finset.sum_congr rfl fun i _ ↦ symVal_add_symVal_compSym _
    _ = 5 * n := by simp [Nat.mul_comm]

/-- Halving bound for Corollary `\ref{cor:VTabT}`: whenever $2.5 n \le T$ (written $5n \le 2T$),
at least half of all $4^n$ quaternary words of length $n$ belong to $W(n, T)$, i.e.,
$4^n \le 2 A(n, T)$. -/
theorem four_pow_le_two_mul_synthCodeSize {n T : ℕ} (hT : 5 * n ≤ 2 * T) :
    4 ^ n ≤ 2 * synthCodeSize n T := by
  have huniv :
      (Finset.univ : Finset (Fin n → Fin 4)) =
        synthCodeSet n T ∪ (synthCodeSet n T).image compDiffWord := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_image, true_iff]
    have hsum := synthesisTime_add_synthesisTime_compDiffWord x
    by_cases hx : synthesisTime x ≤ T
    · exact Or.inl (mem_synthCodeSet_iff.mpr hx)
    · right
      refine ⟨compDiffWord x, ?_, compDiffWord_compDiffWord x⟩
      rw [mem_synthCodeSet_iff]
      omega
  have hcard : (Finset.univ : Finset (Fin n → Fin 4)).card = 4 ^ n := by
    simp
  calc 4 ^ n
    _ = (Finset.univ : Finset (Fin n → Fin 4)).card := hcard.symm
    _ = (synthCodeSet n T ∪ (synthCodeSet n T).image compDiffWord).card := by rw [huniv]
    _ ≤ (synthCodeSet n T).card + ((synthCodeSet n T).image compDiffWord).card :=
        Finset.card_union_le _ _
    _ ≤ synthCodeSize n T + synthCodeSize n T :=
        Nat.add_le_add_left Finset.card_image_le _
    _ = 2 * synthCodeSize n T := by ring

end Papers.arxiv_2305_07274
