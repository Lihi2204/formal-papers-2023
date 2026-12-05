module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huacheng Yu, Wei Zhan, "Randomized vs.
   Deterministic Separation in Time-Space Tradeoffs of Multi-Output Functions",
   arXiv:2306.15817, https://arxiv.org/abs/2306.15817. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import CslibFrontier.Computability.Streaming.Basic
public import Papers.arxiv_2306_15817.Defs
import Cslib.Probability.PMF
import CslibFrontier.Foundations.Data.MvPolynomial.SchwartzZippel
import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Log
import Mathlib.Data.ZMod.Basic
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Randomized Promise Check and Sampling for `(n, p)`-NOE

This module formalizes Subsection 3.1 (`main.tex:191-226`) of Yu and Zhan (`arXiv:2306.15817`)
under standard Lean axioms:

* `lemma_promise` (`\label{lemma:promise}`, `main.tex:193-208`): one-pass randomized
  streaming algorithm (`Cslib.Streaming.Algorithm`) based on Reed–Muller monomial sketches
  over `ZMod p` and the Schwartz–Zippel lemma
  (`MvPolynomial.card_filter_eval_eq_zero_mul_card_le`), using `O(log n)` space and
  `O(log n)` random bits, accepting with probability `1` when every element occurs a
  multiple of `p` times and rejecting with probability at least `1 - 2 p^(-1/2) log₂ n`
  otherwise.
* `lemma_noe` (`\label{lemma:noe}`, `main.tex:210-224`): randomized oblivious layered
  branching program with one-way access to random bits, space `O(log n)`, and time
  `O(n² p⁻² log₂ n)` solving `nonOccurringElements` with probability at least `1 - 1 / n`
  on every input where each element occurs either `0` or at least `p` times.
-/

public section

namespace Papers.arxiv_2306_15817

open PaperLib

/-! ### Base-`d` helper lemmas for Reed–Muller monomial indexing -/

/-- The `j`-th base-`d` digit `(c / d ^ j) % d` of `c : ℕ`. -/
private def rmDigit (d c j : ℕ) : ℕ :=
  (c / d ^ j) % d

private theorem baseDigit_lt' {d : ℕ} (hd : 0 < d) (c j : ℕ) :
    rmDigit d c j < d :=
  Nat.mod_lt _ hd

private theorem sum_baseDigit_eq {d : ℕ} (hd : 0 < d) :
    ∀ (m c : ℕ), c < d ^ m → ∑ j : Fin m, rmDigit d c j.val * d ^ j.val = c
  | 0, c, hc => by
    simp only [pow_zero, Nat.lt_one_iff] at hc
    simp [hc]
  | m + 1, c, hc => by
    rw [Fin.sum_univ_succ]
    have h0 : rmDigit d c 0 * d ^ 0 = c % d := by simp [rmDigit]
    have hsucc : ∀ j : Fin m,
        rmDigit d c j.succ.val * d ^ j.succ.val =
          (rmDigit d (c / d) j.val * d ^ j.val) * d := by
      intro j
      dsimp only [rmDigit]
      rw [Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul]
      ring
    simp only [Fin.val_zero, h0, hsucc]
    rw [← Finset.sum_mul]
    have hdiv : c / d < d ^ m := by
      rw [Nat.div_lt_iff_lt_mul hd]
      simpa [pow_succ] using hc
    rw [sum_baseDigit_eq hd m (c / d) hdiv]
    have hdm := Nat.mod_add_div c d
    linarith [mul_comm d (c / d)]

private theorem baseDigit_inj {d m c₁ c₂ : ℕ} (hd : 0 < d) (hc₁ : c₁ < d ^ m) (hc₂ : c₂ < d ^ m)
    (heq : ∀ j : Fin m, rmDigit d c₁ j.val = rmDigit d c₂ j.val) :
    c₁ = c₂ := by
  rw [← sum_baseDigit_eq hd m c₁ hc₁, ← sum_baseDigit_eq hd m c₂ hc₂]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [heq j]

/-! ### Subsection 3.1: Randomized Oblivious Upper Bound -/

/-- The Reed–Muller degree parameter `d(p) = max 2 ⌈√p⌉` of Lemma 3.1 (`main.tex:205`). -/
noncomputable def rmDegreeParam (p : ℕ) : ℕ :=
  max 2 ⌈Real.sqrt (p : ℝ)⌉₊

/-- The Reed–Muller variable count `m(n, p) = ⌈2 log₂ n / log₂ p⌉` of Lemma 3.1
(`main.tex:205`). -/
noncomputable def rmVarCount (n p : ℕ) : ℕ :=
  ⌈2 * Real.logb 2 (n : ℝ) / Real.logb 2 (p : ℝ)⌉₊

/-- Evaluate the Reed–Muller monomial `∏_{j < m} β_j ^ d_j(c)` associated with `c : ℕ`
at a seed `β : Fin m → ZMod p`. -/
def rmMonomialEval {p d m : ℕ} (β : Fin m → ZMod p) (c : ℕ) : ZMod p :=
  ∏ j : Fin m, β j ^ rmDigit d c j.val

/-- Deterministic one-pass streaming algorithm (`Cslib.Streaming.Algorithm`) of Lemma 3.1
instantiated with a random seed `β : Fin m → ZMod p`: stores `(β, acc)` in memory of size
`p ^ (m + 1) = 2 ^ O(log n)`, accumulates `rmMonomialEval β c.val` over the stream, and
accepts iff the final sum in `ZMod p` equals `0`. -/
def rmPromiseStreamAlg (n p d m : ℕ) (β : Fin m → ZMod p) :
    Cslib.Streaming.Algorithm ((Fin m → ZMod p) × ZMod p) (Fin n) Bool where
  init := (β, 0)
  update q c := (q.1, q.2 + rmMonomialEval (d := d) q.1 c.val)
  output q := decide (q.2 = 0)

private theorem rmPromiseStreamAlg_state (n p d m : ℕ) (β : Fin m → ZMod p) (s : List (Fin n)) :
    (rmPromiseStreamAlg n p d m β).state s =
      (β, (s.map fun c ↦ rmMonomialEval (d := d) β c.val).sum) := by
  have hgen : ∀ (l : List (Fin n)) (acc : ZMod p),
      (rmPromiseStreamAlg n p d m β).stateFrom (β, acc) l =
        (β, acc + (l.map fun c ↦ rmMonomialEval (d := d) β c.val).sum) := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons a l ih =>
      intro acc
      have hup : (rmPromiseStreamAlg n p d m β).update (β, acc) a =
          (β, acc + rmMonomialEval (d := d) β a.val) := rfl
      rw [Cslib.Streaming.Algorithm.stateFrom_cons, hup, ih]
      simp [add_assoc]
  have hinit : (rmPromiseStreamAlg n p d m β).init = (β, 0) := rfl
  rw [Cslib.Streaming.Algorithm.state, hinit, hgen s 0, zero_add]

private theorem rmPromiseStreamAlg_run_ofFn {n p d m : ℕ} (β : Fin m → ZMod p)
    (X : Fin n → Fin n) :
    (rmPromiseStreamAlg n p d m β).run (List.ofFn X) =
      decide (∑ c : Fin n, (occurrenceCount X c : ZMod p) * rmMonomialEval (d :=
        d) β c.val = 0) := by
  rw [Cslib.Streaming.Algorithm.run, rmPromiseStreamAlg_state]
  dsimp only [rmPromiseStreamAlg]
  congr 1
  refine propext (Iff.of_eq (congrArg (· = 0) ?_))
  have hlist : ((List.ofFn X).map fun c ↦ rmMonomialEval (d := d) β c.val).sum =
      ∑ i : Fin n, rmMonomialEval (d := d) β (X i).val := by
    rw [← List.ofFn_comp', Fin.sum_ofFn]
  rw [hlist]
  have hfiber : (∑ i : Fin n, rmMonomialEval (d := d) β (X i).val) =
      ∑ c : Fin n, ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ X i = c),
        rmMonomialEval (d := d) β (X i).val := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := X) (fun _ _ ↦ Finset.mem_univ _)]
  rw [hfiber]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hconst : ∀ i ∈ Finset.univ.filter (fun i : Fin n ↦ X i = c),
      rmMonomialEval (d := d) β (X i).val = rmMonomialEval (d := d) β c.val := by
    intro i hi
    rw [(Finset.mem_filter.mp hi).2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
    card_filter_eq_occurrenceCount]

/-- **Lemma 3.1 (`\label{lemma:promise}`, `main.tex:193-208`).**
For every `n > 1` and prime factor `p` of `n`, there is a one-pass randomized streaming
algorithm (drawn uniformly from a finite seed space `Fin m → Fin p` using `R ≤ 6 log₂ n`
random bits, and using `S ≤ 8 log₂ n` bits of space including storage of the random seed)
such that on every input `X : Fin n → Fin n` read as the stream `List.ofFn X`:
1. if every `c ∈ [n]` occurs in `X` a multiple of `p` times, the algorithm accepts with
   probability `1` (every seed accepts);
2. otherwise, the algorithm rejects with probability at least `1 - 2 p^(-1/2) log₂ n`. -/
theorem lemma_promise {n p : ℕ} (hn : 1 < n) (hp : p.Prime) (hdvd : p ∣ n) :
    ∃ (S R m : ℕ) (alg : (Fin m → Fin p) →
        Cslib.Streaming.Algorithm ((Fin m → ZMod p) × ZMod p) (Fin n) Bool),
      (S : ℝ) ≤ 8 * Real.logb 2 (n : ℝ) ∧
      (R : ℝ) ≤ 6 * Real.logb 2 (n : ℝ) ∧
      Fintype.card (Fin m → Fin p) ≤ 2 ^ R ∧
      (∀ β, (alg β).SpaceLE n S) ∧
      (∀ X : Fin n → Fin n, AllCountsMultipleOf p X →
        ∀ β, (alg β).run (List.ofFn X) = true) ∧
      (∀ X : Fin n → Fin n, ¬AllCountsMultipleOf p X →
        1 - 2 * (p : ℝ) ^ (-(1 : ℝ) / 2) * Real.logb 2 (n : ℝ) ≤
          (((Finset.univ.filter fun β ↦ (alg β).run (List.ofFn X) = false).card : ℝ) /
            (Fintype.card (Fin m → Fin p) : ℝ))) := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have hp_le_n : p ≤ n := Nat.le_of_dvd (by omega) hdvd
  have hp2 : 2 ≤ p := hp.two_le
  have hlogn_ge1 : (1 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
      _ ≤ Real.logb 2 (n : ℝ) :=
          Real.logb_le_logb_of_le (by norm_num) (by norm_num)
            (by exact_mod_cast Nat.succ_le_of_lt hn)
  have hlogp_ge1 : (1 : ℝ) ≤ Real.logb 2 (p : ℝ) := by
    calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
      _ ≤ Real.logb 2 (p : ℝ) :=
          Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hp2)
  let d := rmDegreeParam p
  let m := rmVarCount n p
  let R := Nat.log 2 (p ^ m) + 1
  let S := Nat.log 2 (p ^ (m + 1)) + 1
  -- Bound `p ^ m ≤ n ^ 3` and `p ^ (m + 1) ≤ n ^ 4`.
  have hpm_real : ((p ^ m : ℕ) : ℝ) ≤ (n : ℝ) ^ 3 := by
    have hm_lt : (m : ℝ) ≤ 2 * Real.logb 2 (n : ℝ) / Real.logb 2 (p : ℝ) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have hpr : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
    have hnr : (0 : ℝ) < (n : ℝ) := by positivity
    calc ((p ^ m : ℕ) : ℝ)
        = (p : ℝ) ^ (m : ℝ) := by rw [Nat.cast_pow, Real.rpow_natCast]
      _ ≤ (p : ℝ) ^ (2 * Real.logb 2 (n : ℝ) / Real.logb 2 (p : ℝ) + 1) :=
          Real.rpow_le_rpow_of_exponent_le hpr.le hm_lt
      _ = (p : ℝ) ^ (2 * Real.logb p (n : ℝ)) * (p : ℝ) := by
          rw [Real.rpow_add (by positivity), Real.rpow_one]
          congr 2
          rw [Real.logb, Real.logb, Real.logb]
          have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
          have hlogp : Real.log (p : ℝ) ≠ 0 := (Real.log_pos hpr).ne'
          field_simp
      _ = (n : ℝ) ^ 2 * (p : ℝ) := by
          congr 1
          rw [mul_comm, Real.rpow_mul (by positivity), Real.rpow_logb (by positivity) hpr.ne' hnr,
            Real.rpow_two]
      _ ≤ (n : ℝ) ^ 2 * (n : ℝ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hp_le_n) (by positivity)
      _ = (n : ℝ) ^ 3 := by ring
  have hpm_nat : p ^ m ≤ n ^ 3 := by exact_mod_cast hpm_real
  have hpm1_nat : p ^ (m + 1) ≤ n ^ 4 := by
    calc p ^ (m + 1) = p ^ m * p := pow_succ p m
      _ ≤ n ^ 3 * n := Nat.mul_le_mul hpm_nat hp_le_n
      _ = n ^ 4 := by ring
  have hnatlog_le : ∀ {a k : ℕ}, 0 < a → a ≤ n ^ k →
      (Nat.log 2 a : ℝ) ≤ (k : ℝ) * Real.logb 2 (n : ℝ) := by
    intro a k ha han
    have hpow : (2 : ℝ) ^ Nat.log 2 a ≤ (n : ℝ) ^ k := by
      have h1 : 2 ^ Nat.log 2 a ≤ n ^ k := (Nat.pow_log_le_self 2 ha.ne').trans han
      exact_mod_cast h1
    calc (Nat.log 2 a : ℝ)
        = Real.logb 2 ((2 : ℝ) ^ Nat.log 2 a) := by
          rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
      _ ≤ Real.logb 2 ((n : ℝ) ^ k) :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity) hpow
      _ = (k : ℝ) * Real.logb 2 (n : ℝ) := Real.logb_pow _ _ _
  have hR_le : (R : ℝ) ≤ 6 * Real.logb 2 (n : ℝ) := by
    have h1 := hnatlog_le (k := 3) (pow_pos hp.pos m) hpm_nat
    have hRc : (R : ℝ) = (Nat.log 2 (p ^ m) : ℝ) + 1 := by simp [R]
    push_cast at h1
    linarith
  have hS_le : (S : ℝ) ≤ 8 * Real.logb 2 (n : ℝ) := by
    have h1 := hnatlog_le (k := 4) (pow_pos hp.pos (m + 1)) hpm1_nat
    have hSc : (S : ℝ) = (Nat.log 2 (p ^ (m + 1)) : ℝ) + 1 := by simp [S]
    push_cast at h1
    linarith
  have hcard_seed : Fintype.card (Fin m → ZMod p) = p ^ m := by
    simp [ZMod.card]
  have hcard_state : Fintype.card ((Fin m → ZMod p) × ZMod p) = p ^ (m + 1) := by
    simp [Fintype.card_prod, hcard_seed, ZMod.card, pow_succ]
  -- Check `n ≤ d ^ m` so every element of `Fin n` gets a distinct Reed–Muller monomial.
  have hn_le_dm : n ≤ d ^ m := by
    have hd_sqrt : Real.sqrt (p : ℝ) ≤ (d : ℝ) := by
      have hc : ⌈Real.sqrt (p : ℝ)⌉₊ ≤ d := le_max_right 2 _
      exact (Nat.le_ceil _).trans (by exact_mod_cast hc)
    have hpr : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
    have hnr : (0 : ℝ) < (n : ℝ) := by positivity
    have hreal : (n : ℝ) ≤ ((d ^ m : ℕ) : ℝ) := by
      rw [Nat.cast_pow]
      calc (n : ℝ)
          = (p : ℝ) ^ (Real.logb p (n : ℝ)) :=
            (Real.rpow_logb (by positivity) hpr.ne' hnr).symm
        _ = (Real.sqrt (p : ℝ)) ^ (2 * Real.logb 2 (n : ℝ) / Real.logb 2 (p : ℝ)) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
            congr 1
            rw [Real.logb, Real.logb, Real.logb]
            have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
            have hlogp : Real.log (p : ℝ) ≠ 0 := (Real.log_pos hpr).ne'
            field_simp
        _ ≤ (Real.sqrt (p : ℝ)) ^ (m : ℝ) := by
            refine Real.rpow_le_rpow_of_exponent_le ?_ (Nat.le_ceil _)
            exact Real.one_le_sqrt.mpr (by exact_mod_cast hp.one_lt.le)
        _ ≤ (d : ℝ) ^ (m : ℝ) :=
            Real.rpow_le_rpow (Real.sqrt_nonneg _) hd_sqrt (Nat.cast_nonneg m)
        _ = (d : ℝ) ^ m := Real.rpow_natCast _ _
    exact_mod_cast hreal
  let seedEquiv : (Fin m → Fin p) ≃ (Fin m → ZMod p) :=
    Equiv.piCongrRight fun _ ↦ (ZMod.finEquiv p).toEquiv
  refine ⟨S, R, m, fun β ↦ rmPromiseStreamAlg n p d m (seedEquiv β), hS_le, hR_le, ?_, ?_, ?_, ?_⟩
  · simp only [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact (Nat.lt_pow_succ_log_self Nat.one_lt_two (p ^ m)).le
  · intro β
    refine Cslib.Streaming.Algorithm.spaceLE_of_card_le ?_
    rw [hcard_state]
    exact (Nat.lt_pow_succ_log_self Nat.one_lt_two (p ^ (m + 1))).le
  · -- Completeness: every seed accepts when `p ∣ occurrenceCount X c` for all `c`.
    intro X hX β
    rw [rmPromiseStreamAlg_run_ofFn, decide_eq_true_iff]
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    have hc0 : (occurrenceCount X c : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff (occurrenceCount X c) p).mpr
        ((allCountsMultipleOf_iff.mp hX) c)
    rw [hc0, zero_mul]
  · -- Soundness via Schwartz–Zippel over `ZMod p`.
    intro X hX
    have hcard_fin : Fintype.card (Fin m → Fin p) = Fintype.card (Fin m → ZMod p) :=
      Fintype.card_congr seedEquiv
    have hrej_card :
        (Finset.univ.filter fun β : Fin m → Fin p ↦
          (rmPromiseStreamAlg n p d m (seedEquiv β)).run (List.ofFn X) = false).card =
        (Finset.univ.filter fun β : Fin m → ZMod p ↦
          (rmPromiseStreamAlg n p d m β).run (List.ofFn X) = false).card := by
      rw [← Fintype.card_coe, ← Fintype.card_coe]
      exact Fintype.card_congr (Equiv.subtypeEquiv seedEquiv fun _ ↦ by simp)
    rw [hcard_fin, hrej_card]
    by_cases htriv : 1 ≤ 2 * (p : ℝ) ^ (-(1 : ℝ) / 2) * Real.logb 2 (n : ℝ)
    · have hnonneg : (0 : ℝ) ≤
          ((Finset.univ.filter fun β : Fin m → ZMod p ↦
              (rmPromiseStreamAlg n p d m β).run (List.ofFn X) = false).card : ℝ) /
            (Fintype.card (Fin m → ZMod p) : ℝ) := by positivity
      linarith
    · push Not at htriv
      -- Build the Reed–Muller frequency polynomial `polyX ∈ MvPolynomial (Fin m) (ZMod p)`.
      let expOf : Fin n → Fin m →₀ ℕ := fun c ↦
        Finsupp.equivFunOnFinite.symm fun j ↦ rmDigit d c.val j.val
      have hd_pos : 0 < d := lt_of_lt_of_le (by norm_num) (le_max_left 2 _)
      have hexp_inj : Function.Injective expOf := by
        intro c₁ c₂ heq
        have hfun : ∀ j : Fin m,
            rmDigit d c₁.val j.val = rmDigit d c₂.val j.val :=
          congrFun (Finsupp.equivFunOnFinite.symm.injective heq)
        exact Fin.ext (baseDigit_inj hd_pos
          (c₁.isLt.trans_le hn_le_dm) (c₂.isLt.trans_le hn_le_dm) hfun)
      let polyX : MvPolynomial (Fin m) (ZMod p) :=
        ∑ c : Fin n, MvPolynomial.monomial (expOf c) (occurrenceCount X c : ZMod p)
      have hpoly_ne : polyX ≠ 0 := by
        rw [allCountsMultipleOf_iff] at hX
        push Not at hX
        obtain ⟨c₀, hc₀⟩ := hX
        intro h0
        have hcoeff : polyX.coeff (expOf c₀) =
            (0 : MvPolynomial (Fin m) (ZMod p)).coeff (expOf c₀) :=
          congrArg (fun q ↦ q.coeff (expOf c₀)) h0
        simp only [polyX, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial] at hcoeff
        change _ = (0 : ZMod p) at hcoeff
        rw [Finset.sum_eq_single c₀] at hcoeff
        · simp only [↓reduceIte] at hcoeff
          exact hc₀ ((ZMod.natCast_eq_zero_iff _ p).mp hcoeff)
        · intro c _ hne
          exact ite_eq_right fun he ↦ hne (hexp_inj he)
        · intro hmem; exact (hmem (Finset.mem_univ c₀)).elim
      have hpoly_deg : polyX.totalDegree ≤ m * (d - 1) := by
        refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
        refine Finset.sup_le fun c _ ↦ ?_
        refine (MvPolynomial.totalDegree_monomial_le (expOf c) _).trans ?_
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
        calc (∑ j : Fin m, expOf c j)
            ≤ ∑ _j : Fin m, (d - 1) := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              change rmDigit d c.val j.val ≤ d - 1
              exact Nat.le_sub_one_of_lt (baseDigit_lt' hd_pos c.val j.val)
          _ = m * (d - 1) := by simp
      have hpoly_eval : ∀ β : Fin m → ZMod p,
          MvPolynomial.eval β polyX =
            ∑ c : Fin n, (occurrenceCount X c : ZMod p) * rmMonomialEval (d := d) β c.val := by
        intro β
        simp only [polyX, map_sum, MvPolynomial.eval_monomial, rmMonomialEval]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        congr 1
        rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
        rfl
      -- Apply upstream Schwartz–Zippel
      -- (`CslibFrontier.Foundations.Data.MvPolynomial.SchwartzZippel`).
      have hsz := MvPolynomial.card_filter_eval_eq_zero_mul_card_le hpoly_ne hpoly_deg
      rw [ZMod.card] at hsz
      let zeros := Finset.univ.filter fun β : Fin m → ZMod p ↦ MvPolynomial.eval β polyX = 0
      let rejects := Finset.univ.filter fun β : Fin m → ZMod p ↦
        (rmPromiseStreamAlg n p d m β).run (List.ofFn X) = false
      have hpart : zeros.card + rejects.card = Fintype.card (Fin m → ZMod p) := by
        have hcomp : rejects = Finset.univ \ zeros := by
          ext β
          simp [rejects, zeros, rmPromiseStreamAlg_run_ofFn, hpoly_eval]
        rw [hcomp, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
        exact Nat.add_sub_of_le (Finset.card_le_univ zeros)
      have hsz_div : (zeros.card : ℝ) / (Fintype.card (Fin m → ZMod p) : ℝ) ≤
          (m : ℝ) * ((d - 1 : ℕ) : ℝ) / (p : ℝ) := by
        rw [hcard_seed]
        have hsz_r : (zeros.card : ℝ) * (p : ℝ) ≤
            (m : ℝ) * ((d - 1 : ℕ) : ℝ) * ((p ^ m : ℕ) : ℝ) := by
          have hc : ((zeros.card * p : ℕ) : ℝ) ≤ ((m * (d - 1) * p ^ m : ℕ) : ℝ) := by
            exact_mod_cast hsz
          simpa [mul_assoc] using hc
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith
      -- Since `2 * p^(-1/2) * log₂ n < 1` and `log₂ n ≥ 1`, we have `√p > 2`, hence `p ≥ 5`.
      have hp_rpow : (p : ℝ) ^ (-(1 : ℝ) / 2) = (Real.sqrt (p : ℝ))⁻¹ := by
        have hneg : -(1 : ℝ) / 2 = -((1 : ℝ) / 2) := by ring
        rw [hneg, Real.rpow_neg (Nat.cast_nonneg p), Real.sqrt_eq_rpow]
      have hsqrt_gt2 : (2 : ℝ) < Real.sqrt (p : ℝ) := by
        rw [hp_rpow] at htriv
        have hsqrt_pos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr (by positivity)
        have hmul : 2 * Real.logb 2 (n : ℝ) < Real.sqrt (p : ℝ) := by
          have := (mul_lt_mul_iff_left₀ hsqrt_pos).mpr htriv
          field_simp [hsqrt_pos.ne'] at this
          linarith
        linarith
      have hp5 : 5 ≤ p := by
        have h4 : (4 : ℝ) < (p : ℝ) := by
          have hsq : (2 : ℝ) ^ 2 < (Real.sqrt (p : ℝ)) ^ 2 :=
            pow_lt_pow_left₀ hsqrt_gt2 (by norm_num) (by norm_num)
          rwa [Real.sq_sqrt (Nat.cast_nonneg p), show (2 : ℝ) ^ 2 = 4 by norm_num] at hsq
        have h4n : 4 < p := by exact_mod_cast h4
        omega
      have hlogp_gt2 : (2 : ℝ) < Real.logb 2 (p : ℝ) := by
        have h4 : (2 : ℝ) ^ 2 < (p : ℝ) := by
          have : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
          linarith
        calc (2 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (2 : ℕ)) := by
              rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
              norm_num
          _ < Real.logb 2 (p : ℝ) :=
              Real.logb_lt_logb (by norm_num) (by norm_num) h4
      have hm_le : (m : ℝ) ≤ 2 * Real.logb 2 (n : ℝ) := by
        have h1 : (m : ℝ) ≤ 2 * Real.logb 2 (n : ℝ) / Real.logb 2 (p : ℝ) + 1 :=
          (Nat.ceil_lt_add_one (by positivity)).le
        have h2 : 2 * Real.logb 2 (n : ℝ) / Real.logb 2 (p : ℝ) ≤ Real.logb 2 (n : ℝ) := by
          rw [div_le_iff₀ (by linarith)]
          nlinarith
        linarith
      have hd_sub_le : ((d - 1 : ℕ) : ℝ) ≤ Real.sqrt (p : ℝ) := by
        have hceil_ge3 : 2 ≤ ⌈Real.sqrt (p : ℝ)⌉₊ := by
          have : (2 : ℝ) < (⌈Real.sqrt (p : ℝ)⌉₊ : ℝ) := hsqrt_gt2.trans_le (Nat.le_ceil _)
          exact_mod_cast this.le
        have hdeq : d = ⌈Real.sqrt (p : ℝ)⌉₊ := max_eq_right hceil_ge3
        rw [hdeq]
        have hlt := Nat.ceil_lt_add_one (Real.sqrt_nonneg (p : ℝ))
        have hpos : 1 ≤ ⌈Real.sqrt (p : ℝ)⌉₊ := by omega
        rw [Nat.cast_sub hpos, Nat.cast_one]
        linarith
      have hmd_bound : (m : ℝ) * ((d - 1 : ℕ) : ℝ) / (p : ℝ) ≤
          2 * (p : ℝ) ^ (-(1 : ℝ) / 2) * Real.logb 2 (n : ℝ) := by
        rw [hp_rpow]
        have hsqrt_pos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr (by positivity)
        have hp_sq : (p : ℝ) = Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ) :=
          (Real.mul_self_sqrt (Nat.cast_nonneg p)).symm
        calc (m : ℝ) * ((d - 1 : ℕ) : ℝ) / (p : ℝ)
            ≤ (2 * Real.logb 2 (n : ℝ)) * Real.sqrt (p : ℝ) / (p : ℝ) := by
              refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg p)
              exact mul_le_mul hm_le hd_sub_le (Nat.cast_nonneg _) (by positivity)
          _ = 2 * (Real.sqrt (p : ℝ))⁻¹ * Real.logb 2 (n : ℝ) := by
              set s := Real.sqrt (p : ℝ)
              have hne : s ≠ 0 := hsqrt_pos.ne'
              rw [hp_sq, inv_eq_one_div]
              field_simp [hne]
      have hcard_pos : (0 : ℝ) < (Fintype.card (Fin m → ZMod p) : ℝ) := by
        rw [hcard_seed]; positivity
      have hrej_eq : (rejects.card : ℝ) / (Fintype.card (Fin m → ZMod p) : ℝ) =
          1 - (zeros.card : ℝ) / (Fintype.card (Fin m → ZMod p) : ℝ) := by
        have hp_cast : (zeros.card : ℝ) + (rejects.card : ℝ) =
            (Fintype.card (Fin m → ZMod p) : ℝ) := by exact_mod_cast hpart
        field_simp [hcard_pos.ne']
        linarith
      rw [hrej_eq]
      linarith [hsz_div.trans hmd_bound]

/-! ### Sampling algorithm for Non-Occurring Elements (Lemma 3.2) -/

/-- Sample size `r(n, p) = max 1 ⌈3 (n / p) ln n⌉` per round in Lemma 3.2 (`main.tex:214`). -/
@[expose]
noncomputable def noeSampleSize (n p : ℕ) : ℕ :=
  max 1 ⌈3 * ((n : ℝ) / (p : ℝ)) * Real.log (n : ℝ)⌉₊

/-- Update the running candidate minimum `j' ∈ Fin (n + 2)` upon observing `a : Fin n`
(encoded as `a.val + 1 ∈ {1, ..., n}`) above the previous threshold `j : Fin (n + 2)`. -/
@[expose]
def noeUpdateCand {n : ℕ} (j j' : Fin (n + 2)) (a : Fin n) : Fin (n + 2) :=
  if j.val < a.val + 1 then min j' ⟨a.val + 1, by omega⟩ else j'

/-- Emit all elements `c : Fin n` with `lo < c.val + 1 < hi` (representing the open interval
`(lo, hi)` in `[n]`). -/
@[expose]
def noeIntervalEmit (n lo hi : ℕ) : List (Fin n) :=
  (List.finRange n).filter fun c ↦ decide (lo < c.val + 1 ∧ c.val + 1 < hi)

@[simp]
private theorem mem_noeIntervalEmit_iff {n lo hi : ℕ} {c : Fin n} :
    c ∈ noeIntervalEmit n lo hi ↔ lo < c.val + 1 ∧ c.val + 1 < hi := by
  simp [noeIntervalEmit]

/-- Single step of the `K`-round sampling pass of Lemma 3.2 (guarded by an enable flag
`ok : Bool`, so `ok = false` suppresses all emissions for direct reuse in Theorem 1.1). -/
@[expose]
def noeRoundTransition (n K r : ℕ) (stepIdx : ℕ)
    (st : Bool × Fin (n + 2) × Fin (n + 2)) (a : Fin n) :
    (Bool × Fin (n + 2) × Fin (n + 2)) × List (Fin n) :=
  let ok := st.1
  let j := st.2.1
  let j' := noeUpdateCand j st.2.2 a
  if !ok then
    ((false, j, st.2.2), [])
  else if stepIdx % r + 1 < r then
    ((true, j, j'), [])
  else if stepIdx / r + 1 < K then
    ((true, j', ⟨n + 1, by omega⟩), noeIntervalEmit n j.val j'.val)
  else
    ((true, ⟨n + 1, by omega⟩, ⟨n + 1, by omega⟩),
      noeIntervalEmit n j.val j'.val ++ noeIntervalEmit n j'.val (n + 1))

theorem noeRoundTransition_of_false (n K r stepIdx : ℕ)
    {st : Bool × Fin (n + 2) × Fin (n + 2)} (a : Fin n) (h : st.1 = false) :
    noeRoundTransition n K r stepIdx st a = ((false, st.2.1, st.2.2), []) := by
  simp [noeRoundTransition, h]

/-- Core deterministic correctness of the `K`-round sampling pass: if `X` has at most `K`
distinct occurring elements (`1 ≤ K`, `1 ≤ r`) and in every round `u < K` the `r` sampled
values hit every occurring element of `X`, then the emitted elements are precisely
`nonOccurringElements X`. -/
theorem noeRounds_outputs_eq_of_covers {n K r : ℕ} (hK : 1 ≤ K) (hr : 1 ≤ r)
    (X : Fin n → Fin n) (hcard : (occurringElements X).card ≤ K)
    (idx : Fin (K * r) → Fin n)
    (hcover : ∀ (u : Fin K) (c : Fin n), c ∈ occurringElements X →
      ∃ s : Fin r, X (idx ⟨u.val * r + s.val, by
        have := u.isLt; have : (u.val + 1) * r ≤ K * r := Nat.mul_le_mul_right r u.isLt
        have : (u.val + 1) * r = u.val * r + r := by ring
        omega⟩) = c) :
    let init : Bool × Fin (n + 2) × Fin (n + 2) := (true, ⟨0, by omega⟩, ⟨n + 1, by omega⟩)
    let δ : Fin (K * r) → (Bool × Fin (n + 2) × Fin (n + 2)) → Fin n →
        Bool × Fin (n + 2) × Fin (n + 2) :=
      fun t st a ↦ (noeRoundTransition n K r t.val st a).1
    let out : Fin (K * r) → (Bool × Fin (n + 2) × Fin (n + 2)) → Fin n → List (Fin n) :=
      fun t st a ↦ (noeRoundTransition n K r t.val st a).2
    let stAt := LayeredBranchingProgram.uniformStateAt (K * r) init (fun t _ ↦ idx t) δ X
    ∀ c : Fin n,
      (∃ t : Fin (K * r), c ∈ out t (stAt t.castSucc) (X (idx t))) ↔
        c ∈ nonOccurringElements X := by
  intro init δ out stAt
  -- Compute the minimum occurring element strictly above `lo`, or `n + 1` if none exists.
  let nextOcc : ℕ → ℕ := fun lo ↦
    let above := (occurringElements X).filter fun c ↦ lo < c.val + 1
    if hne : above.Nonempty then (above.min' hne).val + 1 else n + 1
  have hnextOcc_le : ∀ lo, nextOcc lo ≤ n + 1 := by
    intro lo
    dsimp only [nextOcc]
    split_ifs with hne
    · have hlt := (((occurringElements X).filter fun c ↦ lo < c.val + 1).min' hne).isLt
      omega
    · exact le_rfl
  have hnextOcc_gt : ∀ lo, lo ≤ n + 1 → lo < nextOcc lo ∨ lo = n + 1 := by
    intro lo hlo
    dsimp only [nextOcc]
    split_ifs with hne
    · left
      exact (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
    · omega
  have hnextOcc_not_occ : ∀ lo (c : Fin n), lo < c.val + 1 → c.val + 1 < nextOcc lo →
      c ∉ occurringElements X := by
    intro lo c h1 h2 hocc
    have hmem : c ∈ (occurringElements X).filter (fun z ↦ lo < z.val + 1) :=
      Finset.mem_filter.mpr ⟨hocc, h1⟩
    have hne : ((occurringElements X).filter (fun z ↦ lo < z.val + 1)).Nonempty := ⟨c, hmem⟩
    dsimp only [nextOcc] at h2
    rw [dite_eq_left hne] at h2
    have hmin : ((occurringElements X).filter (fun z ↦ lo < z.val + 1)).min' hne ≤ c :=
      Finset.min'_le _ c hmem
    change _ ≤ c.val at hmin
    omega
  have hnextOcc_mem_or_top : ∀ lo,
      (∃ c ∈ occurringElements X, nextOcc lo = c.val + 1 ∧ lo < c.val + 1) ∨
        nextOcc lo = n + 1 := by
    intro lo
    dsimp only [nextOcc]
    split_ifs with hne
    · left
      let m := ((occurringElements X).filter (fun z ↦ lo < z.val + 1)).min' hne
      have hm := Finset.mem_filter.mp (Finset.min'_mem _ hne)
      exact ⟨m, hm.1, rfl, hm.2⟩
    · exact Or.inr rfl
  -- Track a single round `u`: starting from `(true, j, n + 1)`, the running minimum after `r`
  -- steps equals `nextOcc j.val`.
  let seqJ : ℕ → ℕ := fun u ↦ nextOcc^[u] 0
  have hseqJ_succ : ∀ u, seqJ (u + 1) = nextOcc (seqJ u) :=
    fun u ↦ Function.iterate_succ_apply' nextOcc u 0
  have hseqJ_le : ∀ u, seqJ u ≤ n + 1 := by
    intro u
    cases u with
    | zero => change 0 ≤ n + 1; omega
    | succ u => rw [hseqJ_succ]; exact hnextOcc_le _
  have hlast_idx_lt : ∀ u : ℕ, u < K → u * r + (r - 1) < K * r := by
    intro u hu
    have h1 : (u + 1) * r ≤ K * r := Nat.mul_le_mul_right r hu
    have h2 : (u + 1) * r = u * r + r := by ring
    omega
  have hround_cand : ∀ (u : Fin K) (j₀ : Fin (n + 2))
      (hstart : stAt ⟨u.val * r, by
        have : (u.val + 1) * r ≤ K * r := Nat.mul_le_mul_right r u.isLt; nlinarith⟩ =
        (true, j₀, ⟨n + 1, by omega⟩)),
      (∀ s : ℕ, (hs : s < r) →
        let st := stAt ⟨u.val * r + s, by
          have : (u.val + 1) * r ≤ K * r := Nat.mul_le_mul_right r u.isLt; nlinarith⟩
        st.1 = true ∧ st.2.1 = j₀ ∧ nextOcc j₀.val ≤ st.2.2.val ∧
          (∀ s' : ℕ, (hs' : s' < s) →
            let a := X (idx ⟨u.val * r + s', by
              have : (u.val + 1) * r ≤ K * r := Nat.mul_le_mul_right r u.isLt; nlinarith⟩)
            j₀.val < a.val + 1 → st.2.2.val ≤ a.val + 1)) := by
    intro u j₀ hstart s
    induction s with
    | zero =>
      intro _
      have hidx0 : (⟨u.val * r + 0, by
          have : (u.val + 1) * r ≤ K * r := Nat.mul_le_mul_right r u.isLt; nlinarith⟩ :
          Fin (K * r + 1)) = ⟨u.val * r, by
          have : (u.val + 1) * r ≤ K * r := Nat.mul_le_mul_right r u.isLt; nlinarith⟩ := by
        ext; simp
      dsimp only
      rw [hidx0, hstart]
      refine ⟨rfl, rfl, hnextOcc_le j₀.val, fun s' hs' ↦ (Nat.not_lt_zero s' hs').elim⟩
    | succ s ih =>
      intro hs
      have hs0 : s < r := Nat.lt_of_succ_lt hs
      obtain ⟨hok, hj, hge, hseen⟩ := ih hs0
      have ht_lt : u.val * r + s < K * r := by
        have : (u.val + 1) * r ≤ K * r := Nat.mul_le_mul_right r u.isLt; nlinarith
      let tStep : Fin (K * r) := ⟨u.val * r + s, ht_lt⟩
      have hsucc_eq : tStep.succ = ⟨u.val * r + (s + 1), by omega⟩ := by ext; dsimp [tStep]; omega
      rw [← hsucc_eq]
      have hstep : stAt tStep.succ =
          δ tStep (stAt tStep.castSucc) (X (idx tStep)) :=
        LayeredBranchingProgram.uniformStateAt_succ _ _ _ _ _ tStep
      rw [hstep]
      have hmod : tStep.val % r + 1 < r := by
        dsimp [tStep]
        rw [mul_comm u.val r, Nat.mul_add_mod, Nat.mod_eq_of_lt hs0]
        exact hs
      dsimp only [δ, noeRoundTransition]
      have hcast_ok : (stAt tStep.castSucc).1 = true := hok
      have hcast_j : (stAt tStep.castSucc).2.1 = j₀ := hj
      rw [hcast_ok]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [ite_eq_left hmod, hcast_j]
      refine ⟨rfl, rfl, ?_, ?_⟩
      · dsimp only [noeUpdateCand]
        split_ifs with hlt
        · simp only [Fin.val_min, le_min_iff]
          refine ⟨hge, ?_⟩
          have ha_occ : X (idx tStep) ∈ occurringElements X :=
            mem_occurringElements_iff.mpr ⟨idx tStep, rfl⟩
          by_contra! hlt_next
          exact hnextOcc_not_occ j₀.val (X (idx tStep)) hlt hlt_next ha_occ
        · exact hge
      · intro s' hs' ha_gt
        dsimp only [noeUpdateCand]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hs' with hlt_s | rfl
        · have hold := hseen s' hlt_s ha_gt
          split_ifs
          · exact (min_le_left _ _).trans hold
          · exact hold
        · rw [ite_eq_left ha_gt]
          exact min_le_right _ _
  have hlast_cand : ∀ (u : Fin K) (j₀ : Fin (n + 2))
      (hstart : stAt ⟨u.val * r, by
        have : (u.val + 1) * r ≤ K * r := Nat.mul_le_mul_right r u.isLt; nlinarith⟩ =
        (true, j₀, ⟨n + 1, by omega⟩)),
      let tLast : Fin (K * r) := ⟨u.val * r + (r - 1), hlast_idx_lt u.val u.isLt⟩
      (noeUpdateCand (stAt tLast.castSucc).2.1 (stAt tLast.castSucc).2.2 (X (idx tLast))).val =
        nextOcc j₀.val := by
    intro u j₀ hstart
    have hr0 : r - 1 < r := by omega
    obtain ⟨_, hj, hge, hseen⟩ := hround_cand u j₀ hstart (r - 1) hr0
    let tLast : Fin (K * r) := ⟨u.val * r + (r - 1), hlast_idx_lt u.val u.isLt⟩
    change (noeUpdateCand (stAt tLast.castSucc).2.1 (stAt tLast.castSucc).2.2
      (X (idx tLast))).val = nextOcc j₀.val
    have hj' : (stAt tLast.castSucc).2.1 = j₀ := hj
    rw [hj']
    have hlow : nextOcc j₀.val ≤
        (noeUpdateCand j₀ (stAt tLast.castSucc).2.2 (X (idx tLast))).val := by
      dsimp only [noeUpdateCand]
      split_ifs with hlt
      · simp only [Fin.val_min, le_min_iff]
        refine ⟨hge, ?_⟩
        by_contra! hc
        exact hnextOcc_not_occ j₀.val (X (idx tLast)) hlt hc
          (mem_occurringElements_iff.mpr ⟨idx tLast, rfl⟩)
      · exact hge
    have hhigh : (noeUpdateCand j₀ (stAt tLast.castSucc).2.2 (X (idx tLast))).val ≤
        nextOcc j₀.val := by
      rcases hnextOcc_mem_or_top j₀.val with ⟨c, hc_occ, hceq, hc_gt⟩ | htop
      · rw [hceq]
        obtain ⟨s, hs_eq⟩ := hcover u c hc_occ
        rcases Nat.lt_or_eq_of_le (Nat.le_sub_one_of_lt s.isLt) with hslt | hseq
        · have hold : (stAt tLast.castSucc).2.2.val ≤ c.val + 1 := by
            have hsp := hseen s.val hslt
            dsimp only at hsp
            have hs_eq' : X (idx ⟨u.val * r + s.val, _⟩) = c := hs_eq
            rw [hs_eq'] at hsp
            exact hsp hc_gt
          dsimp only [noeUpdateCand]
          split_ifs
          · exact (min_le_left _ _).trans hold
          · exact hold
        · have ha_eq : X (idx tLast) = c := by
            have hfin : (⟨u.val * r + s.val, hseq ▸ hlast_idx_lt u.val u.isLt⟩ : Fin (K * r)) =
                tLast := by
              ext; dsimp [tLast]; omega
            rw [← hfin]; exact hs_eq
          dsimp only [noeUpdateCand]
          rw [ha_eq, ite_eq_left hc_gt]
          exact min_le_right _ _
      · rw [htop]
        have := (noeUpdateCand j₀ (stAt tLast.castSucc).2.2 (X (idx tLast))).isLt
        omega
    exact le_antisymm hhigh hlow
  have hround_start : ∀ (u : ℕ) (hu : u < K),
      stAt ⟨u * r, by have : (u + 1) * r ≤ K * r := Nat.mul_le_mul_right r hu; nlinarith⟩ =
        (true, ⟨seqJ u, Nat.lt_succ_of_le (hseqJ_le u)⟩, ⟨n + 1, by omega⟩) := by
    intro u
    induction u with
    | zero =>
      intro _
      have h0 : (⟨0 * r, by nlinarith⟩ : Fin (K * r + 1)) = 0 := by ext; simp
      rw [h0]
      dsimp only [stAt]
      rw [LayeredBranchingProgram.uniformStateAt_zero]
      rfl
    | succ u ih =>
      intro hu
      have hu0 : u < K := Nat.lt_of_succ_lt hu
      have hprev := ih hu0
      have hr0 : r - 1 < r := by omega
      obtain ⟨hok, _, _, _⟩ := hround_cand ⟨u, hu0⟩ ⟨seqJ u, _⟩ hprev (r - 1) hr0
      have hcand := hlast_cand ⟨u, hu0⟩ ⟨seqJ u, _⟩ hprev
      let tLast : Fin (K * r) := ⟨u * r + (r - 1), hlast_idx_lt u hu0⟩
      have hsucc_eq : tLast.succ = ⟨(u + 1) * r, by
          have : (u + 1) * r ≤ K * r := Nat.mul_le_mul_right r hu.le; omega⟩ := by
        ext
        change u * r + (r - 1) + 1 = (u + 1) * r
        have : (u + 1) * r = u * r + r := by ring
        omega
      rw [← hsucc_eq]
      change (LayeredBranchingProgram.uniformStateAt (K * r) init _ δ X) tLast.succ = _
      rw [LayeredBranchingProgram.uniformStateAt_succ]
      change δ tLast (stAt tLast.castSucc) (X (idx tLast)) = _
      have hnot_mid : ¬(tLast.val % r + 1 < r) := by
        dsimp [tLast]
        rw [mul_comm u r, Nat.mul_add_mod, Nat.mod_eq_of_lt hr0]
        omega
      have hdiv_lt : tLast.val / r + 1 < K := by
        dsimp [tLast]
        rw [mul_comm u r, Nat.mul_add_div hr, Nat.div_eq_of_lt hr0, add_zero]
        exact hu
      dsimp only [δ, noeRoundTransition]
      have hok' : (stAt tLast.castSucc).1 = true := hok
      simp only [hok', Bool.not_true, Bool.false_eq_true, ↓reduceIte, hnot_mid, hdiv_lt]
      refine Prod.ext rfl (Prod.ext ?_ rfl)
      ext
      change (noeUpdateCand (stAt tLast.castSucc).2.1 (stAt tLast.castSucc).2.2
        (X (idx tLast))).val = seqJ (u + 1)
      rw [hseqJ_succ]
      exact hcand
  -- Show no occurring element exceeds `seqJ K` (since `seqJ` hits a new occurring element at each
  -- step before reaching `n + 1`, and there are at most `K` occurring elements).
  have hseqJ_mono : ∀ u, seqJ u ≤ seqJ (u + 1) := by
    intro u
    rw [hseqJ_succ]
    have hle := hseqJ_le u
    rcases hnextOcc_gt (seqJ u) hle with hlt | heq
    · exact hlt.le
    · rw [heq]
      dsimp only [nextOcc]
      split_ifs with hne
      · have hlt := (((occurringElements X).filter fun c ↦ n + 1 < c.val + 1).min' hne).isLt
        have hm := (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
        omega
      · exact le_rfl
  have hseqJ_le_iter : ∀ a d, seqJ a ≤ seqJ (a + d) := by
    intro a d
    induction d with
    | zero => exact le_rfl
    | succ d ih => exact le_trans ih (hseqJ_mono (a + d))
  have hseqJ_le_of_le : ∀ a b, a ≤ b → seqJ a ≤ seqJ b := by
    intro a b hab
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    exact hseqJ_le_iter a d
  have hseqJ_K_covers_all : ∀ c ∈ occurringElements X, c.val + 1 ≤ seqJ K := by
    intro c hc
    by_contra! hgt
    have hlt_top : ∀ u ≤ K, seqJ u < c.val + 1 :=
      fun u hu ↦ lt_of_le_of_lt (hseqJ_le_of_le u K hu) hgt
    have hstep_strict : ∀ u < K, seqJ u < seqJ (u + 1) ∧
        ∃ z ∈ occurringElements X, seqJ (u + 1) = z.val + 1 := by
      intro u hu
      have htop : seqJ (u + 1) ≠ n + 1 := by
        have := hlt_top (u + 1) (Nat.succ_le_of_lt hu); have := c.isLt; omega
      rcases hnextOcc_mem_or_top (seqJ u) with ⟨z, hz, hzeq, hzgt⟩ | heq
      · rw [← hseqJ_succ] at hzeq
        exact ⟨by omega, z, hz, hzeq⟩
      · rw [← hseqJ_succ] at heq
        exact (htop heq).elim
    let pickOcc : Fin K → Fin n := fun u ↦ (hstep_strict u.val u.isLt).2.choose
    have hpick_mem : ∀ u : Fin K, pickOcc u ∈ occurringElements X :=
      fun u ↦ (hstep_strict u.val u.isLt).2.choose_spec.1
    have hpick_val : ∀ u : Fin K, (pickOcc u).val + 1 = seqJ (u.val + 1) :=
      fun u ↦ (hstep_strict u.val u.isLt).2.choose_spec.2.symm
    have hpick_inj : Function.Injective pickOcc := by
      intro u₁ u₂ heq
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
      · have h1 := hseqJ_le_of_le (u₁.val + 1) u₂.val hlt
        have h2 := (hstep_strict u₂.val u₂.isLt).1
        have hv : (pickOcc u₁).val + 1 = (pickOcc u₂).val + 1 := by rw [heq]
        rw [hpick_val, hpick_val] at hv
        omega
      · have h1 := hseqJ_le_of_le (u₂.val + 1) u₁.val hlt
        have h2 := (hstep_strict u₁.val u₁.isLt).1
        have hv : (pickOcc u₁).val + 1 = (pickOcc u₂).val + 1 := by rw [heq]
        rw [hpick_val, hpick_val] at hv
        omega
    let S : Finset (Fin n) := insert c (Finset.univ.image pickOcc)
    have hc_notMem : c ∉ Finset.univ.image pickOcc := by
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨u, _, rfl⟩
      have hv := hpick_val u
      have hl := hlt_top (u.val + 1) (Nat.succ_le_of_lt u.isLt)
      omega
    have hS_sub : S ⊆ occurringElements X := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact hc
      · rcases Finset.mem_image.mp hz with ⟨u, _, rfl⟩
        exact hpick_mem u
    have hS_card : S.card = K + 1 := by
      rw [Finset.card_insert_of_notMem hc_notMem, Finset.card_image_of_injective _ hpick_inj,
        Finset.card_univ, Fintype.card_fin]
    have hle := (Finset.card_le_card hS_sub).trans hcard
    omega
  -- Characterize outputs emitted at step `t` for every `t : Fin (K * r)`.
  have hout_iff : ∀ (t : Fin (K * r)) (c : Fin n),
      c ∈ out t (stAt t.castSucc) (X (idx t)) ↔
        t.val % r + 1 = r ∧
          ((seqJ (t.val / r) < c.val + 1 ∧ c.val + 1 < seqJ (t.val / r + 1)) ∨
            (t.val / r + 1 = K ∧ seqJ K < c.val + 1)) := by
    intro t c
    let u : Fin K := ⟨t.val / r, Nat.div_lt_of_lt_mul (by linarith [t.isLt, mul_comm K r])⟩
    let s : ℕ := t.val % r
    have hs_lt : s < r := Nat.mod_lt _ hr
    have hteq : t.val = u.val * r + s := by
      dsimp [u, s]; linarith [Nat.div_add_mod t.val r, mul_comm r (t.val / r)]
    have hstart := hround_start u.val u.isLt
    obtain ⟨hok, hj, _, _⟩ := hround_cand u ⟨seqJ u.val, _⟩ hstart s hs_lt
    have hcast_eq : stAt t.castSucc = stAt ⟨u.val * r + s, by omega⟩ := by
      congr 1; ext; exact hteq
    dsimp only [out, noeRoundTransition]
    rw [hcast_eq, hok]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases hmid : t.val % r + 1 < r
    · rw [ite_eq_left hmid]
      simp only [List.not_mem_nil, false_iff, not_and]
      omega
    · have hs_end : s = r - 1 := by dsimp [s]; omega
      have hsr : t.val % r + 1 = r := by omega
      rw [ite_eq_right hmid]
      have hcand := hlast_cand u ⟨seqJ u.val, _⟩ hstart
      dsimp only at hcand
      have htLast : t = ⟨u.val * r + (r - 1), hlast_idx_lt u.val u.isLt⟩ := by ext; dsimp; omega
      have hstLast : stAt ⟨u.val * r + s, by omega⟩ =
          stAt (⟨u.val * r + (r - 1), hlast_idx_lt u.val u.isLt⟩ : Fin (K * r)).castSucc := by
        congr 1; ext; dsimp; omega
      have hcand' : (noeUpdateCand (stAt ⟨u.val * r + s, by omega⟩).2.1
          (stAt ⟨u.val * r + s, by omega⟩).2.2 (X (idx t))).val = seqJ (u.val + 1) := by
        rw [hstLast, htLast, hseqJ_succ]
        exact hcand
      have hj' : (stAt ⟨u.val * r + s, by omega⟩).2.1.val = seqJ u.val := by rw [hj]
      by_cases hu_lt : t.val / r + 1 < K
      · rw [ite_eq_left hu_lt, mem_noeIntervalEmit_iff, hj', hcand']
        have hneK : t.val / r + 1 ≠ K := by omega
        simp [hsr, hneK, u]
      · have heqK : t.val / r + 1 = K := by have := u.isLt; dsimp [u] at this; omega
        rw [ite_eq_right hu_lt, List.mem_append, mem_noeIntervalEmit_iff,
          mem_noeIntervalEmit_iff, hj', hcand']
        have hclt : c.val + 1 < n + 1 := Nat.succ_lt_succ c.isLt
        have hu1 : u.val + 1 = K := heqK
        have huval : u.val = t.val / r := rfl
        rw [hu1, huval]
        simp only [hsr, hclt, true_and, and_true]
  -- Conclude that emitted outputs are exactly `nonOccurringElements X`.
  intro c
  rw [mem_nonOccurringElements_iff_notMem_occurring]
  constructor
  · rintro ⟨t, ht⟩
    rw [hout_iff] at ht
    rcases ht with ⟨_, ⟨h1, h2⟩ | ⟨_, hgt⟩⟩
    · rw [hseqJ_succ] at h2
      exact hnextOcc_not_occ (seqJ (t.val / r)) c h1 h2
    · intro hocc
      have := hseqJ_K_covers_all c hocc
      omega
  · intro hnot_occ
    by_cases habove : seqJ K < c.val + 1
    · have hu_lt : K - 1 < K := by omega
      have ht_lt : (K - 1) * r + (r - 1) < K * r := by
        have : (K - 1 + 1) * r = K * r := by congr 1; omega
        have : (K - 1 + 1) * r = (K - 1) * r + r := by ring
        omega
      let tEnd : Fin (K * r) := ⟨(K - 1) * r + (r - 1), ht_lt⟩
      refine ⟨tEnd, (hout_iff tEnd c).mpr ?_⟩
      have hr0 : r - 1 < r := by omega
      have hmod : tEnd.val % r = r - 1 := by
        dsimp [tEnd]; rw [mul_comm (K - 1) r, Nat.mul_add_mod, Nat.mod_eq_of_lt hr0]
      have hdiv : tEnd.val / r = K - 1 := by
        dsimp [tEnd]; rw [mul_comm (K - 1) r, Nat.mul_add_div hr, Nat.div_eq_of_lt hr0, add_zero]
      exact ⟨by omega, Or.inr ⟨by omega, habove⟩⟩
    · have hleK : c.val + 1 ≤ seqJ K := not_lt.mp habove
      -- Find the unique `u < K` with `seqJ u < c.val + 1 ≤ seqJ (u + 1)`.
      have hex_u : ∃ u < K, seqJ u < c.val + 1 ∧ c.val + 1 ≤ seqJ (u + 1) := by
        have hrec : ∀ m, c.val + 1 ≤ seqJ m →
            ∃ u < m, seqJ u < c.val + 1 ∧ c.val + 1 ≤ seqJ (u + 1) := by
          intro m
          induction m with
          | zero => intro h0; dsimp [seqJ] at h0; omega
          | succ m ih =>
            intro hm
            by_cases hcm : c.val + 1 ≤ seqJ m
            · obtain ⟨u, hu, h1, h2⟩ := ih hcm
              exact ⟨u, Nat.lt_succ_of_lt hu, h1, h2⟩
            · exact ⟨m, Nat.lt_succ_self m, lt_of_not_ge hcm, hm⟩
        exact hrec K hleK
      obtain ⟨u, hu, h1, h2⟩ := hex_u
      have h2_strict : c.val + 1 < seqJ (u + 1) := by
        refine lt_of_le_of_ne h2 fun heq ↦ ?_
        rw [hseqJ_succ] at heq
        rcases hnextOcc_mem_or_top (seqJ u) with ⟨z, hz, hzeq, _⟩ | htop
        · have hcz : c = z := Fin.ext (by omega)
          subst hcz
          exact hnot_occ hz
        · have := c.isLt
          omega
      let tHit : Fin (K * r) := ⟨u * r + (r - 1), hlast_idx_lt u hu⟩
      refine ⟨tHit, (hout_iff tHit c).mpr ?_⟩
      have hr0 : r - 1 < r := by omega
      have hmod : tHit.val % r = r - 1 := by
        dsimp [tHit]; rw [mul_comm u r, Nat.mul_add_mod, Nat.mod_eq_of_lt hr0]
      have hdiv : tHit.val / r = u := by
        dsimp [tHit]; rw [mul_comm u r, Nat.mul_add_div hr, Nat.div_eq_of_lt hr0, add_zero]
      exact ⟨by omega, Or.inl ⟨by rw [hdiv]; exact h1, by rw [hdiv]; exact h2_strict⟩⟩

/-- Tail bound for a single round of `r = noeSampleSize n p` i.i.d. uniform queries missing
an occurring element `c` with `occurrenceCount X c ≥ p`:
`((n - count(c)) / n) ^ r ≤ 1 / n ^ 3`. -/
private theorem miss_prob_pow_le {n p : ℕ} (hn : 1 < n) (hp : 1 ≤ p) {cnt : ℕ}
    (hcnt_ge : p ≤ cnt) (hcnt_le : cnt ≤ n) :
    (((n - cnt : ℕ) : ENNReal) / (n : ENNReal)) ^ noeSampleSize n p ≤
      ENNReal.ofReal (1 / (n : ℝ) ^ 3) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  let r := noeSampleSize n p
  have hreal : (((n - cnt : ℕ) : ℝ) / (n : ℝ)) ^ r ≤ 1 / (n : ℝ) ^ 3 := by
    have hbase_nn : 0 ≤ ((n - cnt : ℕ) : ℝ) / (n : ℝ) := by positivity
    have hbase_le : ((n - cnt : ℕ) : ℝ) / (n : ℝ) ≤ 1 - (p : ℝ) / (n : ℝ) := by
      rw [Nat.cast_sub hcnt_le, sub_div, div_self hn_pos.ne']
      have hcp : (p : ℝ) ≤ (cnt : ℝ) := by exact_mod_cast hcnt_ge
      gcongr
    have hexp1 : 1 - (p : ℝ) / (n : ℝ) ≤ Real.exp (-(p : ℝ) / (n : ℝ)) := by
      have h := Real.add_one_le_exp (-((p : ℝ) / (n : ℝ)))
      have hneg : -((p : ℝ) / (n : ℝ)) = -(p : ℝ) / (n : ℝ) := by ring
      rw [hneg] at h
      linarith
    have hr_ge : 3 * ((n : ℝ) / (p : ℝ)) * Real.log (n : ℝ) ≤ (r : ℝ) := by
      have hc : ⌈3 * ((n : ℝ) / (p : ℝ)) * Real.log (n : ℝ)⌉₊ ≤ r := le_max_right 1 _
      exact (Nat.le_ceil _).trans (by exact_mod_cast hc)
    have hexp_mul : -(p : ℝ) / (n : ℝ) * (r : ℝ) ≤ -3 * Real.log (n : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hr_ge (div_nonneg hp_pos.le hn_pos.le)
      have hsimp : (p : ℝ) / (n : ℝ) * (3 * ((n : ℝ) / (p : ℝ)) * Real.log (n : ℝ)) =
          3 * Real.log (n : ℝ) := by
        field_simp [hn_pos.ne', hp_pos.ne']
      rw [hsimp] at hmul
      have hneg : -(p : ℝ) / (n : ℝ) * (r : ℝ) = -((p : ℝ) / (n : ℝ) * (r : ℝ)) := by ring
      linarith
    calc (((n - cnt : ℕ) : ℝ) / (n : ℝ)) ^ r
        ≤ (Real.exp (-(p : ℝ) / (n : ℝ))) ^ r :=
          pow_le_pow_left₀ hbase_nn (hbase_le.trans hexp1) r
      _ = Real.exp ((r : ℝ) * (-(p : ℝ) / (n : ℝ))) := (Real.exp_nat_mul _ r).symm
      _ ≤ Real.exp (-3 * Real.log (n : ℝ)) := by
          refine Real.exp_le_exp.mpr ?_
          linarith
      _ = 1 / (n : ℝ) ^ 3 := by
          have h3 : -3 * Real.log (n : ℝ) = -(Real.log ((n : ℝ) ^ 3)) := by
            rw [Real.log_pow]; push_cast; ring
          rw [h3, Real.exp_neg, Real.exp_log (pow_pos hn_pos 3), one_div]
  have hlhs : (((n - cnt : ℕ) : ENNReal) / (n : ENNReal)) ^ r =
      ENNReal.ofReal ((((n - cnt : ℕ) : ℝ) / (n : ℝ)) ^ r) := by
    rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_div_of_pos hn_pos,
      ENNReal.ofReal_natCast (n - cnt), ENNReal.ofReal_natCast n]
  rw [hlhs]
  exact ENNReal.ofReal_le_ofReal hreal

/-- Outer-measure probability that `pmfPiFin` over uniform `Fin n` queries misses a given
occurring element `c` throughout all `r` steps of round `u` (starting at offset `off`). -/
private theorem outerMeasure_round_miss_le {n T off K r p : ℕ}
    (hn : 1 < n) (hp : 1 ≤ p) (hr_eq : r = noeSampleSize n p)
    (hoff : off + K * r ≤ T)
    {Ω : Fin T → Type*} (seed : (t : Fin T) → PMF (Ω t))
    (extractIdx : (u : Fin K) → (s : Fin r) →
      (h : off + (u.val * r + s.val) < T) → Ω ⟨off + (u.val * r + s.val), h⟩ → Fin n)
    (hunif : ∀ (u : Fin K) (s : Fin r) (h : off + (u.val * r + s.val) < T)
        (S : Finset (Fin n)),
      (seed ⟨off + (u.val * r + s.val), h⟩).toOuterMeasure
        (extractIdx u s h ⁻¹' (S : Set (Fin n))) =
        (S.card : ENNReal) / (n : ENNReal))
    (X : Fin n → Fin n) (u : Fin K) {c : Fin n} (hc : p ≤ occurrenceCount X c) :
    (pmfPiFin seed).toOuterMeasure
        {ω | ∀ s : Fin r,
          X (extractIdx u s (by
            have : (u.val + 1) * r ≤ K * r := Nat.mul_le_mul_right r u.isLt
            have : (u.val + 1) * r = u.val * r + r := by ring
            omega) (ω ⟨off + (u.val * r + s.val), _⟩)) ≠ c} ≤
      ENNReal.ofReal (1 / (n : ℝ) ^ 3) := by
  let E : (t : Fin T) → Set (Ω t) := fun t ↦
    if ht : off + u.val * r ≤ t.val ∧ t.val < off + u.val * r + r then
      let s : Fin r := ⟨t.val - (off + u.val * r), by omega⟩
      have heq : off + (u.val * r + s.val) = t.val := by dsimp [s]; omega
      have hlt : off + (u.val * r + s.val) < T := heq ▸ t.isLt
      have hfin : t = ⟨off + (u.val * r + s.val), hlt⟩ := Fin.ext heq.symm
      {a : Ω t | X (extractIdx u s hlt (cast (congrArg Ω hfin) a)) ≠ c}
    else
      Set.univ
  have hsub :
      {ω : (t : Fin T) → Ω t | ∀ s : Fin r,
        X (extractIdx u s (by
          have : (u.val + 1) * r ≤ K * r := Nat.mul_le_mul_right r u.isLt
          have : (u.val + 1) * r = u.val * r + r := by ring
          omega) (ω ⟨off + (u.val * r + s.val), _⟩)) ≠ c} ⊆
      {ω | ∀ t : Fin T, ω t ∈ E t} := by
    intro ω hω t
    dsimp only [E]
    split_ifs with ht
    · let s : Fin r := ⟨t.val - (off + u.val * r), by omega⟩
      have heq : off + (u.val * r + s.val) = t.val := by dsimp [s]; omega
      have hlt : off + (u.val * r + s.val) < T := heq ▸ t.isLt
      have hfin : t = ⟨off + (u.val * r + s.val), hlt⟩ := Fin.ext heq.symm
      have hcast : cast (congrArg Ω hfin) (ω t) = ω ⟨off + (u.val * r + s.val), hlt⟩ := by
        have hgen : ∀ (t₁ t₂ : Fin T) (h : t₁ = t₂), cast (congrArg Ω h) (ω t₁) = ω t₂ := by
          rintro _ _ rfl; rfl
        exact hgen t _ hfin
      change X (extractIdx u s hlt (cast (congrArg Ω hfin) (ω t))) ≠ c
      rw [hcast]
      exact hω s
    · trivial
  refine ((pmfPiFin seed).toOuterMeasure.mono hsub).trans ?_
  change (pmfPiFin seed).toOuterMeasure {ω | ∀ t : Fin T, ω t ∈ E t} ≤ _
  rw [pmfPiFin_toOuterMeasure_pi]
  let idxEmb : Fin r ↪ Fin T :=
    { toFun := fun s ↦ ⟨off + (u.val * r + s.val), by
        have : (u.val + 1) * r ≤ K * r := Nat.mul_le_mul_right r u.isLt
        have : (u.val + 1) * r = u.val * r + r := by ring
        omega⟩
      inj' := fun s₁ s₂ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega) }
  have houtside : ∀ t : Fin T, t ∉ Finset.univ.map idxEmb →
      (seed t).toOuterMeasure (E t) = 1 := by
    intro t ht
    have hnot : ¬(off + u.val * r ≤ t.val ∧ t.val < off + u.val * r + r) := by
      intro hrange
      refine ht (Finset.mem_map.mpr ⟨⟨t.val - (off + u.val * r), by omega⟩,
        Finset.mem_univ _, ?_⟩)
      ext
      change off + (u.val * r + (t.val - (off + u.val * r))) = t.val
      omega
    have hEt : E t = Set.univ := dite_eq_right hnot
    rw [hEt, PMF.toOuterMeasure_apply]
    simp [(seed t).tsum_coe]
  rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.map idxEmb))
    (fun t _ ht ↦ houtside t ht), Finset.prod_map]
  have hterm : ∀ s : Fin r,
      (seed (idxEmb s)).toOuterMeasure (E (idxEmb s)) =
        ((n - occurrenceCount X c : ℕ) : ENNReal) / (n : ENNReal) := by
    intro s
    have hval : (idxEmb s).val = off + (u.val * r + s.val) := rfl
    have hrange : off + u.val * r ≤ (idxEmb s).val ∧ (idxEmb s).val < off + u.val * r + r := by
      rw [hval]; have := s.isLt; omega
    have hsub_s : (⟨(idxEmb s).val - (off + u.val * r), by omega⟩ : Fin r) = s := by
      ext; change (idxEmb s).val - (off + u.val * r) = s.val; rw [hval]; omega
    let Sneq : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ X i ≠ c
    have hEs : E (idxEmb s) =
        extractIdx u s (idxEmb s).isLt ⁻¹' (Sneq : Set (Fin n)) := by
      dsimp only [E]
      rw [dite_eq_left hrange]
      ext a
      simp only [Sneq, Set.mem_preimage, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter,
        Finset.mem_univ, true_and]
      have hgen : ∀ (s' : Fin r) (hs' : s' = s)
          (heq : off + (u.val * r + s'.val) = (idxEmb s).val),
          extractIdx u s' (heq ▸ (idxEmb s).isLt)
            (cast (congrArg Ω (Fin.ext heq.symm)) a) =
            extractIdx u s (idxEmb s).isLt a := by
        rintro _ rfl _; rfl
      rw [hgen _ hsub_s (by rw [hsub_s, hval])]
    have hidx_eq : idxEmb s = ⟨off + (u.val * r + s.val), (idxEmb s).isLt⟩ := rfl
    rw [hEs]
    exact (hunif u s (idxEmb s).isLt Sneq).trans (by
      congr 2
      have hcomp : Sneq = Finset.univ \ (Finset.univ.filter fun i : Fin n ↦ X i = c) := by
        ext i; simp [Sneq]
      rw [hcomp, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Fintype.card_fin, card_filter_eq_occurrenceCount])
  simp_rw [hterm, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hr_eq]
  have hcnt_le : occurrenceCount X c ≤ n := by
    rw [← card_filter_eq_occurrenceCount]
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  exact miss_prob_pow_le hn hp hc hcnt_le

/-- Union-bound error estimate across all `K` sampling rounds under `AllCountsZeroOrGe`. -/
theorem outerMeasure_any_round_miss_le {n T off K r p : ℕ}
    (hn : 1 < n) (hp : 1 ≤ p) (hK_le : K ≤ n) (hr_eq : r = noeSampleSize n p)
    (hoff : off + K * r ≤ T)
    {Ω : Fin T → Type*} (seed : (t : Fin T) → PMF (Ω t))
    (extractIdx : (u : Fin K) → (s : Fin r) →
      (h : off + (u.val * r + s.val) < T) → Ω ⟨off + (u.val * r + s.val), h⟩ → Fin n)
    (hunif : ∀ (u : Fin K) (s : Fin r) (h : off + (u.val * r + s.val) < T)
        (S : Finset (Fin n)),
      (seed ⟨off + (u.val * r + s.val), h⟩).toOuterMeasure
        (extractIdx u s h ⁻¹' (S : Set (Fin n))) =
        (S.card : ENNReal) / (n : ENNReal))
    {X : Fin n → Fin n} (hX : AllCountsZeroOrGe p X) :
    (pmfPiFin seed).toOuterMeasure
        {ω | ¬∀ (u : Fin K) (c : Fin n), c ∈ occurringElements X →
          ∃ s : Fin r,
            X (extractIdx u s (by
              have : (u.val + 1) * r ≤ K * r := Nat.mul_le_mul_right r u.isLt
              have : (u.val + 1) * r = u.val * r + r := by ring
              omega) (ω ⟨off + (u.val * r + s.val), _⟩)) = c} ≤
      ENNReal.ofReal (1 / (n : ℝ)) := by
  have hidx_lt : ∀ (u : Fin K) (s : Fin r), off + (u.val * r + s.val) < T := by
    intro u s
    have h1 : (u.val + 1) * r ≤ K * r := Nat.mul_le_mul_right r u.isLt
    have h2 : (u.val + 1) * r = u.val * r + r := by ring
    omega
  let bad : Fin K → Fin n → Set ((t : Fin T) → Ω t) := fun u c ↦
    {ω | ∀ s : Fin r,
      X (extractIdx u s (hidx_lt u s) (ω ⟨off + (u.val * r + s.val), hidx_lt u s⟩)) ≠ c}
  have hsub :
      {ω : (t : Fin T) → Ω t | ¬∀ (u : Fin K) (c : Fin n), c ∈ occurringElements X →
        ∃ s : Fin r, X (extractIdx u s (hidx_lt u s)
          (ω ⟨off + (u.val * r + s.val), hidx_lt u s⟩)) = c} ⊆
      ⋃ u ∈ (Finset.univ : Finset (Fin K)), ⋃ c ∈ occurringElements X, bad u c := by
    intro ω hω
    push Not at hω
    rcases hω with ⟨u, c, hc, hmiss⟩
    exact Set.mem_biUnion (Finset.mem_univ u) (Set.mem_biUnion hc hmiss)
  calc (pmfPiFin seed).toOuterMeasure _
      ≤ (pmfPiFin seed).toOuterMeasure
          (⋃ u ∈ (Finset.univ : Finset (Fin K)), ⋃ c ∈ occurringElements X, bad u c) :=
        (pmfPiFin seed).toOuterMeasure.mono hsub
    _ ≤ ∑ u ∈ (Finset.univ : Finset (Fin K)),
          (pmfPiFin seed).toOuterMeasure (⋃ c ∈ occurringElements X, bad u c) :=
        MeasureTheory.measure_biUnion_finset_le _ _
    _ ≤ ∑ u ∈ (Finset.univ : Finset (Fin K)),
          ∑ c ∈ occurringElements X, (pmfPiFin seed).toOuterMeasure (bad u c) :=
        Finset.sum_le_sum fun _ _ ↦ MeasureTheory.measure_biUnion_finset_le _ _
    _ ≤ ∑ _u ∈ (Finset.univ : Finset (Fin K)),
          ∑ _c ∈ occurringElements X, ENNReal.ofReal (1 / (n : ℝ) ^ 3) := by
        refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun c hc ↦ ?_
        have hpos : 0 < occurrenceCount X c := mem_occurringElements_iff_pos.mp hc
        have hge : p ≤ occurrenceCount X c := by
          rcases (allCountsZeroOrGe_iff.mp hX) c with h0 | hge
          · omega
          · exact hge
        exact outerMeasure_round_miss_le hn hp hr_eq hoff seed extractIdx hunif X u hge
    _ ≤ ENNReal.ofReal (1 / (n : ℝ)) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [← mul_assoc, ← Nat.cast_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hocc_le : (occurringElements X).card ≤ n :=
          (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
        have hprod_le : ((K * (occurringElements X).card : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by
          have hn2 : K * (occurringElements X).card ≤ n ^ 2 := by
            rw [sq]; exact Nat.mul_le_mul hK_le hocc_le
          exact_mod_cast hn2
        have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
        calc ((K * (occurringElements X).card : ℕ) : ℝ) * (1 / (n : ℝ) ^ 3)
            ≤ (n : ℝ) ^ 2 * (1 / (n : ℝ) ^ 3) :=
              mul_le_mul_of_nonneg_right hprod_le (by positivity)
          _ = 1 / (n : ℝ) := by field_simp [hn_pos.ne']

/-- Outer measure of a finite subset under the uniform distribution on `Fin n`. -/
theorem uniformOfFintype_fin_toOuterMeasure {n : ℕ} [NeZero n] (S : Finset (Fin n)) :
    (Cslib.Probability.PMF.uniformOfFintype (Fin n)).toOuterMeasure (S : Set (Fin n)) =
      (S.card : ENNReal) / (n : ENNReal) := by
  rw [PMF.toOuterMeasure_apply, tsum_fintype]
  have hsum :
      (∑ i : Fin n,
        (S : Set (Fin n)).indicator (Cslib.Probability.PMF.uniformOfFintype (Fin n)) i) =
      ∑ i : Fin n, if i ∈ S then ((n : ENNReal))⁻¹ else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : i ∈ S <;>
      simp [Set.indicator, hi, Cslib.Probability.PMF.uniformOfFintype_apply]
  rw [hsum, ← Finset.sum_filter, Finset.filter_univ_mem, Finset.sum_const, nsmul_eq_mul,
    div_eq_mul_inv]

/-- Explicit upper bound `(n / p) * noeSampleSize n p ≤ 5 n² p⁻² log₂ n`. -/
theorem mul_noeSampleSize_le {n p : ℕ} (hn : 1 < n) (hp : 1 ≤ p) (hpn : p ≤ n) :
    (((n / p) * noeSampleSize n p : ℕ) : ℝ) ≤
      5 * (n : ℝ) ^ 2 / (p : ℝ) ^ 2 * Real.logb 2 (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hnp_ge1 : (1 : ℝ) ≤ (n : ℝ) / (p : ℝ) :=
    (one_le_div hp_pos).mpr (by exact_mod_cast hpn)
  have hlog2_ge1 : (1 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
      _ ≤ Real.logb 2 (n : ℝ) :=
          Real.logb_le_logb_of_le (by norm_num) (by norm_num)
            (by exact_mod_cast Nat.succ_le_of_lt hn)
  have hlog_le : Real.log (n : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    rw [Real.logb]
    have hlog2_le1 : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by norm_num; omega)
    rw [le_div_iff₀ hlog2_pos]
    nlinarith
  have hr_le : (noeSampleSize n p : ℝ) ≤ 5 * ((n : ℝ) / (p : ℝ)) * Real.logb 2 (n : ℝ) := by
    have hceil : (⌈3 * ((n : ℝ) / (p : ℝ)) * Real.log (n : ℝ)⌉₊ : ℝ) ≤
        3 * ((n : ℝ) / (p : ℝ)) * Real.log (n : ℝ) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have h1 : (1 : ℝ) ≤ ((n : ℝ) / (p : ℝ)) * Real.logb 2 (n : ℝ) :=
      one_le_mul_of_one_le_of_one_le hnp_ge1 hlog2_ge1
    have h2 : 3 * ((n : ℝ) / (p : ℝ)) * Real.log (n : ℝ) ≤
        3 * ((n : ℝ) / (p : ℝ)) * Real.logb 2 (n : ℝ) := by gcongr
    rw [noeSampleSize, Nat.cast_max, Nat.cast_one]
    refine max_le (by linarith) (by linarith)
  have hdiv_le : ((n / p : ℕ) : ℝ) ≤ (n : ℝ) / (p : ℝ) := Nat.cast_div_le
  rw [Nat.cast_mul]
  calc ((n / p : ℕ) : ℝ) * (noeSampleSize n p : ℝ)
      ≤ ((n : ℝ) / (p : ℝ)) * (5 * ((n : ℝ) / (p : ℝ)) * Real.logb 2 (n : ℝ)) :=
        mul_le_mul hdiv_le hr_le (Nat.cast_nonneg _) (by positivity)
    _ = 5 * (n : ℝ) ^ 2 / (p : ℝ) ^ 2 * Real.logb 2 (n : ℝ) := by ring

/-- **Lemma 3.2 (`\label{lemma:noe}`, `main.tex:210-224`).**
For every `n > 1` and `1 ≤ p ≤ n`, there is a randomized oblivious layered branching
program `μ` with one-way access to random bits, space `S ≤ 8 log₂ n`, and time
`T ≤ 5 n² p⁻² log₂ n` such that on every input `X : Fin n → Fin n` where each `c ∈ [n]`
occurs either `0` or at least `p` times, `μ` outputs `nonOccurringElements X` with
probability at least `1 - 1 / n`. -/
theorem lemma_noe {n p : ℕ} (hn : 1 < n) (hp : 1 ≤ p) (hpn : p ≤ n) :
    ∃ (S T : ℕ) (μ : RandomizedLayeredBP (Fin n) (Fin n) (Fin n)),
      (S : ℝ) ≤ 8 * Real.logb 2 (n : ℝ) ∧
      (T : ℝ) ≤ 5 * (n : ℝ) ^ 2 / (p : ℝ) ^ 2 * Real.logb 2 (n : ℝ) ∧
      μ.HasTimeSpace S T ∧
      μ.IsOblivious ∧
      μ.HasOneWayRandomness ∧
      ∀ X : Fin n → Fin n, AllCountsZeroOrGe p X →
        1 - 1 / (n : ℝ) ≤ μ.successProb nonOccurringElements X := by
  have : NeZero n := ⟨by omega⟩
  let K : ℕ := n / p
  have hK_pos : 1 ≤ K := (Nat.le_div_iff_mul_le hp).mpr (by simpa using hpn)
  have hK_le : K ≤ n := Nat.div_le_self n p
  let r : ℕ := noeSampleSize n p
  have hr_pos : 1 ≤ r := le_max_left 1 _
  let T : ℕ := K * r
  let σ := Bool × Fin (n + 2) × Fin (n + 2)
  let init : σ := (true, ⟨0, by omega⟩, ⟨n + 1, by omega⟩)
  let seed : (t : Fin T) → PMF (Fin n) := fun _ ↦ Cslib.Probability.PMF.uniformOfFintype (Fin n)
  let μ := RandomizedLayeredBP.ofOneWayUniform T init seed
    (fun _ i _ ↦ i)
    (fun t _ st a ↦ (noeRoundTransition n K r t.val st a).1)
    (fun t _ st a ↦ (noeRoundTransition n K r t.val st a).2)
  let S : ℕ := Nat.log 2 (Fintype.card σ) + 1
  have hlog2_ge1 : (1 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
      _ ≤ Real.logb 2 (n : ℝ) :=
          Real.logb_le_logb_of_le (by norm_num) (by norm_num)
            (by exact_mod_cast Nat.succ_le_of_lt hn)
  have hcard_le : Fintype.card σ ≤ n ^ 5 := by
    have hsc : Fintype.card σ = 2 * (n + 2) ^ 2 := by
      simp [σ, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]; ring
    rw [hsc]
    have hn2 : n + 2 ≤ 2 * n := by omega
    calc 2 * (n + 2) ^ 2 ≤ 2 * (2 * n) ^ 2 := by gcongr
      _ = 8 * n ^ 2 := by ring
      _ = 2 ^ 3 * n ^ 2 := by norm_num
      _ ≤ n ^ 3 * n ^ 2 :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.succ_le_of_lt hn) 3)
      _ = n ^ 5 := by ring
  have hS_le : (S : ℝ) ≤ 8 * Real.logb 2 (n : ℝ) := by
    have hsc_pos : Fintype.card σ ≠ 0 := Fintype.card_ne_zero
    have hpow : (2 : ℝ) ^ Nat.log 2 (Fintype.card σ) ≤ (n : ℝ) ^ 5 := by
      exact_mod_cast (Nat.pow_log_le_self 2 hsc_pos).trans hcard_le
    have hnl : (Nat.log 2 (Fintype.card σ) : ℝ) ≤ 5 * Real.logb 2 (n : ℝ) := by
      calc (Nat.log 2 (Fintype.card σ) : ℝ)
          = Real.logb 2 ((2 : ℝ) ^ Nat.log 2 (Fintype.card σ)) := by
            rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
        _ ≤ Real.logb 2 ((n : ℝ) ^ 5) :=
            Real.logb_le_logb_of_le (by norm_num) (by positivity) hpow
        _ = 5 * Real.logb 2 (n : ℝ) := by rw [Real.logb_pow]; push_cast; ring
    have hSc : (S : ℝ) = (Nat.log 2 (Fintype.card σ) : ℝ) + 1 := by simp [S]
    linarith
  have hcard_S : Fintype.card σ ≤ 2 ^ S :=
    (Nat.lt_pow_succ_log_self Nat.one_lt_two (Fintype.card σ)).le
  refine ⟨S, T, μ, hS_le, mul_noeSampleSize_le hn hp hpn,
    RandomizedLayeredBP.hasTimeSpace_ofOneWayUniform init seed _ _ _ hcard_S le_rfl,
    RandomizedLayeredBP.isOblivious_ofOneWayUniform T init seed _ _ _,
    RandomizedLayeredBP.hasOneWayRandomness_ofOneWayUniform T init seed _ _ _, ?_⟩
  intro X hX
  refine RandomizedLayeredBP.one_sub_le_successProb_of_outerMeasure_le (by positivity) ?_
  dsimp only [μ]
  rw [RandomizedLayeredBP.ofOneWayUniform_eq_map, PMF.toOuterMeasure_map_apply]
  have hsub :
      (fun ω : (t : Fin T) → Fin n ↦
        LayeredBranchingProgram.ofUniformState T init (fun t _ ↦ ω t)
          (fun t st a ↦ (noeRoundTransition n K r t.val st a).1)
          (fun t st a ↦ (noeRoundTransition n K r t.val st a).2)) ⁻¹'
        {P | P.pathOutputs X ≠ nonOccurringElements X} ⊆
      {ω : (t : Fin T) → Fin n | ¬∀ (u : Fin K) (c : Fin n), c ∈ occurringElements X →
        ∃ s : Fin r, X (ω ⟨0 + (u.val * r + s.val), by
          have : (u.val + 1) * r ≤ K * r := Nat.mul_le_mul_right r u.isLt
          have : (u.val + 1) * r = u.val * r + r := by ring
          omega⟩) = c} := by
    intro ω hbad hgood
    refine hbad ?_
    ext c
    rw [LayeredBranchingProgram.mem_pathOutputs_ofUniformState]
    exact noeRounds_outputs_eq_of_covers hK_pos hr_pos X
      (card_occurringElements_le_div hp hX) ω
      (fun u z hz ↦ by
        obtain ⟨s, hs⟩ := hgood u z hz
        exact ⟨s, by simpa using hs⟩) c
  refine ((pmfPiFin seed).toOuterMeasure.mono hsub).trans ?_
  exact outerMeasure_any_round_miss_le (off := 0) (r := r) hn hp hK_le rfl
    (by rw [zero_add]) seed (fun _ _ _ i ↦ i)
    (fun _ _ _ A ↦ uniformOfFintype_fin_toOuterMeasure A) hX


end Papers.arxiv_2306_15817
