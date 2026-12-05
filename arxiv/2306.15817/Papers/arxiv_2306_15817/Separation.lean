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


public import Papers.arxiv_2306_15817.DeterministicLower
public import Papers.arxiv_2306_15817.PromiseSampling
import Cslib.Probability.PMF
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Log
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polynomial Separation for Oblivious Computation

This module completes Section 3 (`main.tex:226-254`) and proves Main Theorem 1.1
(`\label{thm:main}`, `main.tex:122-125`) of Yu and Zhan (`arXiv:2306.15817`) under standard
Lean axioms:

* `rand_oblivious_upper_bound_npNOE` (`main.tex:122-124, 226`): combined one-way-randomness
  oblivious layered branching program computing `(n, p)`-NOE in space `O(log n)` and time
  `max {1, n / p²} · O(n log₂ n)` with success probability at least `1 - 2 / n` on every
  input, for every `n > 1` and prime `p ∣ n`.
* `det_oblivious_lower_bound_npNOE` (Lemma 3.3, `main.tex:229-253`):
  every deterministic oblivious branching program of space `S` and time `T` computing
  `(n, p)`-NOE satisfies `T² (S + log₂ T) ≥ n³ / (128 p)`.
* `thm_main` (`\label{thm:main}`, `main.tex:122-124`): unified statement combining the
  randomized oblivious upper bound and deterministic oblivious lower bound.
* `thm_main_prime_sq_separation` (`main.tex:78-80, 125`) and `thm_main_nonvacuity`: prime-square
  specialization `n = p²` giving `O(log n)` space and `O(n log n)` time vs.
  `T² S ≥ Ω(n^(2.5) / log n)`, plus an unconditional non-degenerate witness.
-/

public section

namespace Papers.arxiv_2306_15817

open PaperLib

/-- **Combined Randomized Oblivious Upper Bound of Theorem 1.1 (`main.tex:122-124, 226`).**
For every `n > 1` and prime factor `p` of `n`, there is a randomized oblivious branching
program with one-way access to random bits, space `S ≤ 16 log₂ n`, and time
`T ≤ max 1 (n / p²) · (8 n log₂ n)` computing `(n, p)`-NOE with probability at least
`1 - 2 / n` on every input `X ∈ [n]^n`.

Phase 1 performs a one-pass characteristic-`p` linear frequency sketch over the finite
field `F_q = GaloisField p (⌊log_p (n²)⌋ + 1)` (`n² < q ≤ n³`, requiring `O(log n)` space
and one fresh random field element drawn in layer `0`, rejecting every input violating
`AllCountsMultipleOf p X` with probability `≥ 1 - (n - 1) / q ≥ 1 - 1 / n`), and Phase 2
runs the `K`-round sampling pass of Lemma 3.2 gated on the acceptance bit of Phase 1. -/
theorem rand_oblivious_upper_bound_npNOE {n p : ℕ} (hn : 1 < n) (hp : p.Prime) (hdvd : p ∣ n) :
    ∃ (S T : ℕ) (μ : RandomizedLayeredBP (Fin n) (Fin n) (Fin n)),
      (S : ℝ) ≤ 16 * Real.logb 2 (n : ℝ) ∧
      (T : ℝ) ≤ max 1 ((n : ℝ) / (p : ℝ) ^ 2) * (8 * (n : ℝ) * Real.logb 2 (n : ℝ)) ∧
      μ.HasTimeSpace S T ∧
      μ.IsOblivious ∧
      μ.HasOneWayRandomness ∧
      μ.ComputesSetWithProb (npNonOccurringElements p) (1 - 2 / (n : ℝ)) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero n := ⟨by omega⟩
  have hpn : p ≤ n := Nat.le_of_dvd (by omega) hdvd
  let e : ℕ := Nat.log p (n ^ 2) + 1
  have he_ne : e ≠ 0 := Nat.succ_ne_zero _
  let Fq := GaloisField p e
  let : Fintype Fq := Fintype.ofFinite Fq
  have hcardFq : Fintype.card Fq = p ^ e := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p e he_ne]
  have hn2_lt_q : n ^ 2 < Fintype.card Fq := by
    rw [hcardFq]
    exact Nat.lt_pow_succ_log_self hp.one_lt (n ^ 2)
  have hq_le_n3 : Fintype.card Fq ≤ n ^ 3 := by
    rw [hcardFq]
    dsimp [e]
    rw [pow_succ]
    calc p ^ Nat.log p (n ^ 2) * p
        ≤ n ^ 2 * n := Nat.mul_le_mul (Nat.pow_log_le_self p (by positivity)) hpn
      _ = n ^ 3 := by ring
  let K : ℕ := n / p
  have hK_pos : 1 ≤ K := (Nat.le_div_iff_mul_le hp.pos).mpr (by simpa using hpn)
  have hK_le : K ≤ n := Nat.div_le_self n p
  let r : ℕ := noeSampleSize n p
  have hr_pos : 1 ≤ r := le_max_left 1 _
  let off : ℕ := 1 + n
  let T : ℕ := off + K * r
  -- State space: `Sum.inl (β, acc)` during Phase 1; `Sum.inr (ok, j, j')` during Phase 2.
  let σ := (Fq × Fq) ⊕ (Bool × Fin (n + 2) × Fin (n + 2))
  let init : σ := Sum.inl (0, 0)
  let i₀ : Fin n := ⟨0, by omega⟩
  let Ω : Fin T → Type := fun t ↦
    if t.val = 0 then Fq else if t.val < off then Unit else Fin n
  have hΩ0 : ∀ {t : Fin T}, t.val = 0 → Ω t = Fq := fun h0 ↦ ite_eq_left h0
  have hΩ1 : ∀ {t : Fin T}, t.val ≠ 0 → t.val < off → Ω t = Unit := fun h0 h1 ↦ by
    dsimp only [Ω]; rw [ite_eq_right h0, ite_eq_left h1]
  have hΩ2 : ∀ {t : Fin T}, t.val ≠ 0 → ¬t.val < off → Ω t = Fin n := fun h0 h1 ↦ by
    dsimp only [Ω]; rw [ite_eq_right h0, ite_eq_right h1]
  let seed : (t : Fin T) → PMF (Ω t) := fun t ↦
    if h0 : t.val = 0 then
      cast (congrArg PMF (hΩ0 h0).symm) (Cslib.Probability.PMF.uniformOfFintype Fq)
    else if h1 : t.val < off then
      cast (congrArg PMF (hΩ1 h0 h1).symm) (PMF.pure ())
    else
      cast (congrArg PMF (hΩ2 h0 h1).symm) (Cslib.Probability.PMF.uniformOfFintype (Fin n))
  let qFun : (t : Fin T) → Ω t → Fin n := fun t ω ↦
    if h0 : t.val = 0 then i₀
    else if h1 : t.val < off then ⟨t.val - 1, by dsimp [off] at h1; omega⟩
    else cast (hΩ2 h0 h1) ω
  let δFun : (t : Fin T) → Ω t → σ → Fin n → σ := fun t ω st a ↦
    if h0 : t.val = 0 then
      let β : Fq := cast (hΩ0 h0) ω
      Sum.inl (β, 0)
    else if h1 : t.val < off then
      match st with
      | Sum.inl (β, acc) =>
        let acc' : Fq := acc + β ^ a.val
        if t.val = n then
          Sum.inr (decide (acc' = 0), ⟨0, by omega⟩, ⟨n + 1, by omega⟩)
        else
          Sum.inl (β, acc')
      | Sum.inr s2 => Sum.inr s2
    else
      match st with
      | Sum.inl _ => Sum.inr (false, ⟨0, by omega⟩, ⟨n + 1, by omega⟩)
      | Sum.inr s2 => Sum.inr (noeRoundTransition n K r (t.val - off) s2 a).1
  let outFun : (t : Fin T) → Ω t → σ → Fin n → List (Fin n) := fun t _ st a ↦
    if t.val < off then
      []
    else
      match st with
      | Sum.inl _ => []
      | Sum.inr s2 => (noeRoundTransition n K r (t.val - off) s2 a).2
  let μ := RandomizedLayeredBP.ofOneWayUniform T init seed
    (fun t ω _ ↦ qFun t ω) δFun outFun
  let S : ℕ := Nat.log 2 (Fintype.card σ) + 1
  have hn_ge2 : 2 ≤ n := Nat.succ_le_of_lt hn
  have hlog2_ge1 : (1 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
      _ ≤ Real.logb 2 (n : ℝ) :=
          Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hn_ge2)
  -- Space bound: `|σ| = q² + 2(n + 2)² ≤ n⁶ + n⁵ ≤ n⁷`, so `S ≤ 7 log₂ n + 1 ≤ 16 log₂ n`.
  have hcard_σ : Fintype.card σ ≤ n ^ 7 := by
    have hsc : Fintype.card σ = Fintype.card Fq ^ 2 + 2 * (n + 2) ^ 2 := by
      simp [σ, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]; ring
    rw [hsc]
    have hq2 : Fintype.card Fq ^ 2 ≤ n ^ 6 := by
      calc Fintype.card Fq ^ 2 ≤ (n ^ 3) ^ 2 := Nat.pow_le_pow_left hq_le_n3 2
        _ = n ^ 6 := by ring
    have hn2 : 2 * (n + 2) ^ 2 ≤ n ^ 6 := by
      have h1 : n + 2 ≤ 2 * n := by omega
      calc 2 * (n + 2) ^ 2 ≤ 2 * (2 * n) ^ 2 := by gcongr
        _ = 2 ^ 3 * n ^ 2 := by ring
        _ ≤ n ^ 3 * n ^ 2 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hn_ge2 3)
        _ = n ^ 5 := by ring
        _ ≤ n ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
    calc Fintype.card Fq ^ 2 + 2 * (n + 2) ^ 2
        ≤ 2 * n ^ 6 := by omega
      _ ≤ n * n ^ 6 := Nat.mul_le_mul_right _ hn_ge2
      _ = n ^ 7 := by ring
  have hS_le : (S : ℝ) ≤ 16 * Real.logb 2 (n : ℝ) := by
    have hpow : (2 : ℝ) ^ Nat.log 2 (Fintype.card σ) ≤ (n : ℝ) ^ 7 := by
      exact_mod_cast (Nat.pow_log_le_self 2 Fintype.card_ne_zero).trans hcard_σ
    have hnl : (Nat.log 2 (Fintype.card σ) : ℝ) ≤ 7 * Real.logb 2 (n : ℝ) := by
      calc (Nat.log 2 (Fintype.card σ) : ℝ)
          = Real.logb 2 ((2 : ℝ) ^ Nat.log 2 (Fintype.card σ)) := by
            rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
        _ ≤ Real.logb 2 ((n : ℝ) ^ 7) :=
            Real.logb_le_logb_of_le (by norm_num) (by positivity) hpow
        _ = 7 * Real.logb 2 (n : ℝ) := by rw [Real.logb_pow]; push_cast; ring
    have hSc : (S : ℝ) = (Nat.log 2 (Fintype.card σ) : ℝ) + 1 := by simp [S]
    linarith
  -- Time bound: `1 + n + K * r ≤ 2 n log₂ n + 5 (n² / p²) log₂ n ≤ max(1, n/p²) * 8 n log₂ n`.
  have hT_le : (T : ℝ) ≤ max 1 ((n : ℝ) / (p : ℝ) ^ 2) * (8 * (n : ℝ) * Real.logb 2 (n : ℝ)) := by
    have h1 : (off : ℝ) ≤ 2 * (n : ℝ) * Real.logb 2 (n : ℝ) := by
      have hoffc : (off : ℝ) = 1 + (n : ℝ) := by simp [off]
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge2
      nlinarith
    have h2 : ((K * r : ℕ) : ℝ) ≤
      5 * ((n : ℝ) / (p : ℝ) ^ 2) * ((n : ℝ) * Real.logb 2 (n : ℝ)) := by
      have hm := mul_noeSampleSize_le hn hp.pos hpn
      linarith [show 5 * (n : ℝ) ^ 2 / (p : ℝ) ^ 2 * Real.logb 2 (n : ℝ) =
        5 * ((n : ℝ) / (p : ℝ) ^ 2) * ((n : ℝ) * Real.logb 2 (n : ℝ)) by ring]
    have hm1 : (1 : ℝ) ≤ max 1 ((n : ℝ) / (p : ℝ) ^ 2) := le_max_left _ _
    have hm2 : (n : ℝ) / (p : ℝ) ^ 2 ≤ max 1 ((n : ℝ) / (p : ℝ) ^ 2) := le_max_right _ _
    have hnlog_nn : 0 ≤ (n : ℝ) * Real.logb 2 (n : ℝ) := by positivity
    have hTc : (T : ℝ) = (off : ℝ) + ((K * r : ℕ) : ℝ) := by simp [T]
    rw [hTc]
    nlinarith
  have hcard_S : Fintype.card σ ≤ 2 ^ S :=
    (Nat.lt_pow_succ_log_self Nat.one_lt_two (Fintype.card σ)).le
  refine ⟨S, T, μ, hS_le, hT_le,
    RandomizedLayeredBP.hasTimeSpace_ofOneWayUniform init seed _ _ _ hcard_S le_rfl,
    RandomizedLayeredBP.isOblivious_ofOneWayUniform T init seed _ _ _,
    RandomizedLayeredBP.hasOneWayRandomness_ofOneWayUniform T init seed _ _ _, ?_⟩
  rw [RandomizedLayeredBP.computesSetWithProb_iff]
  intro X
  have h2n_ge : 1 / (n : ℝ) ≤ 2 / (n : ℝ) := by
    have : (0 : ℝ) < (n : ℝ) := by positivity
    gcongr; norm_num
  refine (sub_le_sub_left h2n_ge 1).trans ?_
  refine RandomizedLayeredBP.one_sub_le_successProb_of_outerMeasure_le (by positivity) ?_
  dsimp only [μ]
  rw [RandomizedLayeredBP.ofOneWayUniform_eq_map, PMF.toOuterMeasure_map_apply]
  -- Helper tracking Phase 1 on any seed tuple `ω`: reaches `Sum.inr (decide (sketch = 0), 0, n+1)`.
  have hphase1 : ∀ (ω : (t : Fin T) → Ω t),
      let β : Fq := cast (hΩ0 rfl) (ω ⟨0, by dsimp [T, off]; omega⟩)
      let sketch : Fq := ∑ c : Fin n, (occurrenceCount X c : Fq) * β ^ c.val
      LayeredBranchingProgram.uniformStateAt T init
          (fun t _ ↦ qFun t (ω t)) (fun t ↦ δFun t (ω t)) X
          ⟨off, by dsimp [T]; omega⟩ =
        Sum.inr (decide (sketch = 0), ⟨0, by omega⟩, ⟨n + 1, by omega⟩) := by
    intro ω
    let β : Fq := cast (hΩ0 rfl) (ω ⟨0, by dsimp [T, off]; omega⟩)
    let stAt := LayeredBranchingProgram.uniformStateAt T init
      (fun t _ ↦ qFun t (ω t)) (fun t ↦ δFun t (ω t)) X
    have hacc : ∀ (k : ℕ) (hk : k < n),
        stAt ⟨1 + k, by dsimp [T, off]; omega⟩ =
          Sum.inl (β, ∑ i : Fin n with i.val < k, β ^ (X i).val) := by
      intro k
      induction k with
      | zero =>
        intro _
        let t0 : Fin T := ⟨0, by dsimp [T, off]; omega⟩
        have hs : t0.succ = ⟨1 + 0, by dsimp [T, off]; omega⟩ := rfl
        have hst0 : stAt 0 = Sum.inl (0, 0) :=
          LayeredBranchingProgram.uniformStateAt_zero _ _ _ _ _
        have hstep := LayeredBranchingProgram.uniformStateAt_succ T init
          (fun t _ ↦ qFun t (ω t)) (fun t ↦ δFun t (ω t)) X t0
        change stAt t0.succ = _ at hstep
        rw [← hs, hstep]
        have hfilt : (Finset.univ.filter fun i : Fin n ↦ i.val < 0) = ∅ := by ext i; simp
        rw [hfilt, Finset.sum_empty]
        dsimp only [δFun]
        rw [dite_eq_left (rfl : t0.val = 0)]
      | succ k ih =>
        intro hk
        have hk0 : k < n := Nat.lt_of_succ_lt hk
        have hprev := ih hk0
        let tk : Fin T := ⟨1 + k, by dsimp [T, off]; omega⟩
        have hs : tk.succ = ⟨1 + (k + 1), by dsimp [T, off]; omega⟩ := by ext; dsimp [tk]; omega
        have hstep := LayeredBranchingProgram.uniformStateAt_succ T init
          (fun t _ ↦ qFun t (ω t)) (fun t ↦ δFun t (ω t)) X tk
        change stAt tk.succ = δFun tk (ω tk) (stAt tk.castSucc) (X (qFun tk (ω tk))) at hstep
        rw [← hs, hstep]
        have hcast : stAt tk.castSucc =
            Sum.inl (β, ∑ i : Fin n with i.val < k, β ^ (X i).val) := hprev
        have hne0 : tk.val ≠ 0 := by dsimp [tk]; omega
        have hlt_off : tk.val < off := by dsimp [tk, off]; omega
        have hnen : tk.val ≠ n := by dsimp [tk]; omega
        have hqk : qFun tk (ω tk) = ⟨k, hk0⟩ := by
          dsimp only [qFun]; rw [dite_eq_right hne0, dite_eq_left hlt_off]; ext; dsimp [tk]; omega
        rw [hcast, hqk]
        dsimp only [δFun]
        rw [dite_eq_right hne0, dite_eq_left hlt_off, ite_eq_right hnen]
        congr 2
        have hsplit : (Finset.univ.filter fun i : Fin n ↦ i.val < k + 1) =
            insert (⟨k, hk0⟩ : Fin n) (Finset.univ.filter fun i : Fin n ↦ i.val < k) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff]
          omega
        rw [hsplit, Finset.sum_insert (by simp), add_comm]
    -- Final Phase-1 step `k = n - 1` transitions into `Sum.inr`.
    have hnm1 : n - 1 < n := by omega
    have hprev := hacc (n - 1) hnm1
    let tLast : Fin T := ⟨1 + (n - 1), by dsimp [T, off]; omega⟩
    have hs : tLast.succ = ⟨off, by dsimp [T]; omega⟩ := by ext; dsimp [tLast, off]; omega
    have hstep := LayeredBranchingProgram.uniformStateAt_succ T init
      (fun t _ ↦ qFun t (ω t)) (fun t ↦ δFun t (ω t)) X tLast
    rw [← hs, hstep]
    have hcast : stAt tLast.castSucc =
        Sum.inl (β, ∑ i : Fin n with i.val < n - 1, β ^ (X i).val) := hprev
    have hne0 : tLast.val ≠ 0 := by dsimp [tLast]; omega
    have hlt_off : tLast.val < off := by dsimp [tLast, off]; omega
    have heqn : tLast.val = n := by dsimp [tLast]; omega
    have hqk : qFun tLast (ω tLast) = ⟨n - 1, hnm1⟩ := by
      dsimp only [qFun]; rw [dite_eq_right hne0, dite_eq_left hlt_off]; ext; dsimp [tLast]; omega
    change δFun tLast (ω tLast) (stAt tLast.castSucc) (X (qFun tLast (ω tLast))) = _
    rw [hcast, hqk]
    dsimp only [δFun]
    rw [dite_eq_right hne0, dite_eq_left hlt_off, ite_eq_left heqn]
    have hsum_eq : (∑ i : Fin n with i.val < n - 1, β ^ (X i).val) + β ^ (X ⟨n - 1, hnm1⟩).val =
        ∑ c : Fin n, (occurrenceCount X c : Fq) * β ^ c.val := by
      have hsum_all : (∑ i : Fin n with i.val < n - 1, β ^ (X i).val) + β ^ (X ⟨n - 1, hnm1⟩).val =
          ∑ i : Fin n, β ^ (X i).val := by
        have huniv : (Finset.univ : Finset (Fin n)) =
            insert (⟨n - 1, hnm1⟩ : Fin n) (Finset.univ.filter fun i : Fin n ↦ i.val < n - 1) := by
          ext i
          simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, Fin.ext_iff,
            true_iff]
          have := i.isLt; omega
        conv_rhs => rw [huniv]
        rw [Finset.sum_insert (by simp), add_comm]
      rw [hsum_all, ← Finset.sum_fiberwise_of_maps_to (g := X) (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      have hconst : ∀ i ∈ Finset.univ.filter (fun i : Fin n ↦ X i = c),
          β ^ (X i).val = β ^ c.val := fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
        card_filter_eq_occurrenceCount]
    rw [hsum_eq]
  -- Helper tracking Phase 2: agrees step-for-step with a standalone `(K * r)`-step NOE pass.
  have hphase2 : ∀ (ω : (t : Fin T) → Ω t) (ok : Bool)
      (hstart : LayeredBranchingProgram.uniformStateAt T init
        (fun t _ ↦ qFun t (ω t)) (fun t ↦ δFun t (ω t)) X ⟨off, by dsimp [T]; omega⟩ =
        Sum.inr (ok, ⟨0, by omega⟩, ⟨n + 1, by omega⟩)),
      let idx2 : Fin (K * r) → Fin n := fun τ ↦
        qFun ⟨off + τ.val, by dsimp [T]; omega⟩ (ω ⟨off + τ.val, by dsimp [T]; omega⟩)
      let st2 := LayeredBranchingProgram.uniformStateAt (K * r)
        (ok, (⟨0, by omega⟩ : Fin (n + 2)), (⟨n + 1, by omega⟩ : Fin (n + 2)))
        (fun τ _ ↦ idx2 τ)
        (fun τ s2 a ↦ (noeRoundTransition n K r τ.val s2 a).1) X
      ∀ (k : Fin (K * r + 1)),
        LayeredBranchingProgram.uniformStateAt T init
          (fun t _ ↦ qFun t (ω t)) (fun t ↦ δFun t (ω t)) X
          ⟨off + k.val, by dsimp [T]; omega⟩ = Sum.inr (st2 k) := by
    intro ω ok hstart idx2 st2 k
    induction k using Fin.induction with
    | zero =>
      dsimp only [st2]
      rw [LayeredBranchingProgram.uniformStateAt_zero]
      have hidx : (⟨off + (0 : Fin (K * r + 1)).val, by dsimp [T]; omega⟩ : Fin (T + 1)) =
          ⟨off, by dsimp [T]; omega⟩ := by ext; simp
      rw [hidx, hstart]
    | succ τ ih =>
      let tFull : Fin T := ⟨off + τ.val, by dsimp [T]; omega⟩
      have hs : tFull.succ = ⟨off + τ.succ.val, by dsimp [T]; omega⟩ := by
        ext; dsimp [tFull]; omega
      rw [← hs, LayeredBranchingProgram.uniformStateAt_succ]
      have hstep2 := LayeredBranchingProgram.uniformStateAt_succ (K * r)
        (ok, (⟨0, by omega⟩ : Fin (n + 2)), (⟨n + 1, by omega⟩ : Fin (n + 2)))
        (fun τ _ ↦ idx2 τ) (fun τ s2 a ↦ (noeRoundTransition n K r τ.val s2 a).1) X τ
      change st2 τ.succ = _ at hstep2
      rw [hstep2]
      have hcast : LayeredBranchingProgram.uniformStateAt T init
          (fun t _ ↦ qFun t (ω t)) (fun t ↦ δFun t (ω t)) X tFull.castSucc =
          Sum.inr (st2 τ.castSucc) := ih
      have hne0 : tFull.val ≠ 0 := by dsimp [tFull, off]; omega
      have hnot_off : ¬(tFull.val < off) := by dsimp [tFull]; omega
      rw [hcast]
      dsimp only [δFun]
      rw [dite_eq_right hne0, dite_eq_right hnot_off]
      have hsub : tFull.val - off = τ.val := by dsimp [tFull]; omega
      rw [hsub]
  -- Case split on whether `X` satisfies the multiple-of-`p` promise!
  by_cases hprom : AllCountsMultipleOf p X
  · rw [npNonOccurringElements_of_allCountsMultipleOf hprom]
    let extractIdx : (u : Fin K) → (s : Fin r) →
        (h : off + (u.val * r + s.val) < T) → Ω ⟨off + (u.val * r + s.val), h⟩ → Fin n :=
      fun _ _ h a ↦ qFun ⟨off + _, h⟩ a
    have hsub :
        (fun ω : (t : Fin T) → Ω t ↦
          LayeredBranchingProgram.ofUniformState T init (fun t _ ↦ qFun t (ω t))
            (fun t ↦ δFun t (ω t)) (fun t ↦ outFun t (ω t))) ⁻¹'
          {P | P.pathOutputs X ≠ nonOccurringElements X} ⊆
        {ω | ¬∀ (u : Fin K) (c : Fin n), c ∈ occurringElements X →
          ∃ s : Fin r, X (extractIdx u s (by
            have : (u.val + 1) * r ≤ K * r := Nat.mul_le_mul_right r u.isLt
            have : (u.val + 1) * r = u.val * r + r := by ring
            omega) (ω ⟨off + (u.val * r + s.val), _⟩)) = c} := by
      intro ω hbad hgood
      refine hbad ?_
      -- Since `Fq` has characteristic `p`, `sketch = 0`, so `ok = true`.
      have hsk0 : (∑ c : Fin n, (occurrenceCount X c : Fq) *
          (cast (hΩ0 rfl) (ω ⟨0, by dsimp [T, off]; omega⟩) : Fq) ^ c.val) = 0 := by
        refine Finset.sum_eq_zero fun c _ ↦ ?_
        have hc0 : (occurrenceCount X c : Fq) = 0 :=
          (CharP.cast_eq_zero_iff Fq p _).mpr ((allCountsMultipleOf_iff.mp hprom) c)
        rw [hc0, zero_mul]
      have hst_off := hphase1 ω
      dsimp only at hst_off
      rw [hsk0] at hst_off
      simp only [decide_true] at hst_off
      have hp2 := hphase2 ω true hst_off
      let idx2 : Fin (K * r) → Fin n := fun τ ↦
        qFun ⟨off + τ.val, by dsimp [T]; omega⟩ (ω ⟨off + τ.val, by dsimp [T]; omega⟩)
      have hnoe := noeRounds_outputs_eq_of_covers hK_pos hr_pos X
        (card_occurringElements_le_div hp.pos hprom.allCountsZeroOrGe) idx2
        (fun u c hc ↦ hgood u c hc)
      ext c
      rw [LayeredBranchingProgram.mem_pathOutputs_ofUniformState, ← hnoe c]
      constructor
      · rintro ⟨t, ht⟩
        by_cases hlt : t.val < off
        · dsimp only [outFun] at ht; rw [ite_eq_left hlt] at ht; cases ht
        · let τ : Fin (K * r) := ⟨t.val - off, by have := t.isLt; dsimp [T] at this; omega⟩
          refine ⟨τ, ?_⟩
          let t' : Fin T := ⟨off + τ.val, by dsimp [T]; omega⟩
          have hteq : t = t' := by ext; dsimp [t', τ]; omega
          dsimp only at ht
          rw [hteq] at ht
          have hnot' : ¬(t'.val < off) := by dsimp [t']; omega
          dsimp only [outFun] at ht
          rw [ite_eq_right hnot'] at ht
          have hst_eq : LayeredBranchingProgram.uniformStateAt T init
              (fun s _ ↦ qFun s (ω s)) (fun s ↦ δFun s (ω s)) X t'.castSucc =
              Sum.inr (LayeredBranchingProgram.uniformStateAt (K * r)
                (true, (⟨0, by omega⟩ : Fin (n + 2)), (⟨n + 1, by omega⟩ : Fin (n + 2)))
                (fun s _ ↦ idx2 s) (fun s s2 a ↦ (noeRoundTransition n K r s.val s2 a).1) X
                τ.castSucc) := hp2 τ.castSucc
          have hsub' : t'.val - off = τ.val := by dsimp [t']; omega
          rw [hst_eq, hsub'] at ht
          exact ht
      · rintro ⟨τ, hτ⟩
        let t : Fin T := ⟨off + τ.val, by dsimp [T]; omega⟩
        refine ⟨t, ?_⟩
        have hnot : ¬(t.val < off) := by dsimp [t]; omega
        dsimp only [outFun]
        rw [ite_eq_right hnot]
        have hst_eq : LayeredBranchingProgram.uniformStateAt T init
            (fun s _ ↦ qFun s (ω s)) (fun s ↦ δFun s (ω s)) X t.castSucc =
            Sum.inr (LayeredBranchingProgram.uniformStateAt (K * r)
              (true, (⟨0, by omega⟩ : Fin (n + 2)), (⟨n + 1, by omega⟩ : Fin (n + 2)))
              (fun s _ ↦ idx2 s) (fun s s2 a ↦ (noeRoundTransition n K r s.val s2 a).1) X
              τ.castSucc) := hp2 τ.castSucc
        have hsub' : t.val - off = τ.val := by dsimp [t]; omega
        rw [hst_eq, hsub']
        exact hτ
    refine ((pmfPiFin seed).toOuterMeasure.mono hsub).trans ?_
    refine outerMeasure_any_round_miss_le hn hp.pos hK_le rfl (le_refl T) seed extractIdx ?_
      hprom.allCountsZeroOrGe
    intro u s h A
    have h0 : (⟨off + (u.val * r + s.val), h⟩ : Fin T).val ≠ 0 := by dsimp [off]; omega
    have h1 : ¬((⟨off + (u.val * r + s.val), h⟩ : Fin T).val < off) := by dsimp; omega
    have hΩ : Ω ⟨off + (u.val * r + s.val), h⟩ = Fin n := hΩ2 h0 h1
    have hgen : ∀ (α : Type) (hα : α = Fin n) (a_seed : PMF α) (q : α → Fin n),
        a_seed = cast (congrArg PMF hα.symm) (Cslib.Probability.PMF.uniformOfFintype (Fin n)) →
        (∀ x, q x = cast hα x) →
        a_seed.toOuterMeasure (q ⁻¹' (A : Set (Fin n))) =
          (A.card : ENNReal) / (n : ENNReal) := by
      rintro _ rfl _ q rfl hq
      have hqeq : q = id := funext hq
      rw [hqeq]
      exact uniformOfFintype_fin_toOuterMeasure A
    refine hgen (Ω ⟨off + (u.val * r + s.val), h⟩) hΩ
      (seed ⟨off + (u.val * r + s.val), h⟩) (extractIdx u s h) ?_ ?_
    · dsimp only [seed]; rw [dite_eq_right h0, dite_eq_right h1]
    · intro x; dsimp only [extractIdx, qFun]; rw [dite_eq_right h0, dite_eq_right h1]
  · -- Promise violated: `npNonOccurringElements p X = ∅`. Whenever `sketch(β) ≠ 0`, `ok = false`
    -- and every single layer emits `[]`, so `pathOutputs X = ∅`!
    rw [npNonOccurringElements_of_not_allCountsMultipleOf hprom]
    let t0 : Fin T := ⟨0, by dsimp [T, off]; omega⟩
    let polyX : Polynomial Fq :=
      ∑ c : Fin n, Polynomial.monomial c.val (occurrenceCount X c : Fq)
    have hpoly_ne : polyX ≠ 0 := by
      have hprom' := hprom
      rw [allCountsMultipleOf_iff] at hprom'
      push Not at hprom'
      obtain ⟨c₀, hc₀⟩ := hprom'
      intro h0
      have hcoeff : (Polynomial.lcoeff Fq c₀.val) polyX = 0 := by rw [h0, map_zero]
      simp only [polyX, map_sum, Polynomial.lcoeff_apply] at hcoeff
      rw [Finset.sum_eq_single c₀] at hcoeff
      · simp only [Polynomial.coeff_monomial_same] at hcoeff
        exact hc₀ ((CharP.cast_eq_zero_iff Fq p _).mp hcoeff)
      · intro c _ hne
        simp [Polynomial.coeff_monomial, Fin.val_ne_of_ne hne.symm]
      · intro hm; exact (hm (Finset.mem_univ c₀)).elim
    have hpoly_deg : polyX.natDegree ≤ n - 1 := by
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun c _ ↦ ?_
      exact (Polynomial.natDegree_monomial_le _).trans (Nat.le_sub_one_of_lt c.isLt)
    have hsub :
        (fun ω : (t : Fin T) → Ω t ↦
          LayeredBranchingProgram.ofUniformState T init (fun t _ ↦ qFun t (ω t))
            (fun t ↦ δFun t (ω t)) (fun t ↦ outFun t (ω t))) ⁻¹'
          {P | P.pathOutputs X ≠ ∅} ⊆
        {ω : (t : Fin T) → Ω t | ∀ t : Fin T,
          ω t ∈ (if ht : t = t0 then {a : Ω t | polyX.eval (cast (by subst ht; rfl) a) = 0}
                 else Set.univ)} := by
      intro ω hbad t
      split_ifs with ht
      · subst ht
        by_contra hne0
        refine hbad ?_
        set b0 : Fq := cast (hΩ0 (rfl : t0.val = 0)) (ω t0)
        have hsk : (∑ c : Fin n, (occurrenceCount X c : Fq) * b0 ^ c.val) = polyX.eval b0 := by
          change (∑ c : Fin n, (occurrenceCount X c : Fq) * b0 ^ c.val) =
            (Polynomial.evalRingHom b0) polyX
          simp only [polyX, map_sum, Polynomial.coe_evalRingHom, Polynomial.eval_monomial]
        have hst_off := hphase1 ω
        dsimp only at hst_off
        have hne0' : polyX.eval b0 ≠ 0 := hne0
        rw [hsk, decide_eq_false hne0'] at hst_off
        have hp2 := hphase2 ω false hst_off
        -- Prove `st2 k` always keeps `ok = false`.
        let idx2 : Fin (K * r) → Fin n := fun τ ↦
          qFun ⟨off + τ.val, by dsimp [T]; omega⟩ (ω ⟨off + τ.val, by dsimp [T]; omega⟩)
        have hfalse : ∀ k : Fin (K * r + 1),
            (LayeredBranchingProgram.uniformStateAt (K * r)
              (false, (⟨0, by omega⟩ : Fin (n + 2)), (⟨n + 1, by omega⟩ : Fin (n + 2)))
              (fun τ _ ↦ idx2 τ)
              (fun τ s2 a ↦ (noeRoundTransition n K r τ.val s2 a).1) X k).1 = false := by
          intro k
          induction k using Fin.induction with
          | zero => rw [LayeredBranchingProgram.uniformStateAt_zero]
          | succ τ ih =>
            rw [LayeredBranchingProgram.uniformStateAt_succ]
            have hfalse_step : ∀ (m : ℕ) (st : Bool × Fin (n + 2) × Fin (n + 2)) (a : Fin n),
                st.1 = false → (noeRoundTransition n K r m st a).1.1 = false := by
              intro m st a h; rw [noeRoundTransition_of_false n K r m a h]
            exact hfalse_step _ _ _ ih
        have hfalse_emit : ∀ (m : ℕ) (st : Bool × Fin (n + 2) × Fin (n + 2)) (a : Fin n),
            st.1 = false → (noeRoundTransition n K r m st a).2 = [] := by
          intro m st a h; rw [noeRoundTransition_of_false n K r m a h]
        refine Finset.eq_empty_iff_forall_notMem.mpr fun c hc ↦ ?_
        rw [LayeredBranchingProgram.mem_pathOutputs_ofUniformState] at hc
        rcases hc with ⟨step, hstep⟩
        by_cases hlt : step.val < off
        · dsimp only [outFun] at hstep; rw [ite_eq_left hlt] at hstep; cases hstep
        · let τ : Fin (K * r) := ⟨step.val - off, by have := step.isLt; dsimp [T] at this; omega⟩
          let step' : Fin T := ⟨off + τ.val, by dsimp [T]; omega⟩
          have hse : step = step' := by ext; dsimp [step', τ]; omega
          dsimp only at hstep
          rw [hse] at hstep
          have hnot' : ¬(step'.val < off) := by dsimp [step']; omega
          dsimp only [outFun] at hstep
          rw [ite_eq_right hnot'] at hstep
          have hst_eq : LayeredBranchingProgram.uniformStateAt T init
              (fun s _ ↦ qFun s (ω s)) (fun s ↦ δFun s (ω s)) X step'.castSucc =
              Sum.inr (LayeredBranchingProgram.uniformStateAt (K * r)
                (false, (⟨0, by omega⟩ : Fin (n + 2)), (⟨n + 1, by omega⟩ : Fin (n + 2)))
                (fun s _ ↦ idx2 s) (fun s s2 a ↦ (noeRoundTransition n K r s.val s2 a).1) X
                τ.castSucc) := hp2 τ.castSucc
          rw [hst_eq] at hstep
          dsimp only at hstep
          rw [hfalse_emit _ _ _ (hfalse τ.castSucc)] at hstep
          cases hstep
      · trivial
    refine ((pmfPiFin seed).toOuterMeasure.mono hsub).trans ?_
    let E0 : (t : Fin T) → Set (Ω t) := fun t ↦
      if ht : t = t0 then {a : Ω t | polyX.eval (cast (by subst ht; rfl) a) = 0} else Set.univ
    change (pmfPiFin seed).toOuterMeasure {ω | ∀ t : Fin T, ω t ∈ E0 t} ≤ _
    rw [pmfPiFin_toOuterMeasure_pi, Finset.prod_eq_single t0]
    · -- Only layer `0` contributes: `#{β : Fq | polyX.eval β = 0} / |Fq| ≤ (n - 1) / n² ≤ 1 / n`.
      have hroots_card : (Finset.univ.filter fun β : Fq ↦ polyX.eval β = 0).card ≤ n - 1 := by
        let Z := Finset.univ.filter fun β : Fq ↦ polyX.eval β = 0
        have hle : Z.val ≤ polyX.roots :=
          (Multiset.le_iff_subset Z.nodup).mpr fun β hβ ↦
            (Polynomial.mem_roots hpoly_ne).mpr (Finset.mem_filter.mp hβ).2
        exact ((Multiset.card_le_card hle).trans (Polynomial.card_roots' polyX)).trans hpoly_deg
      dsimp only [E0]
      rw [dite_eq_left rfl]
      have hseed0 : (Cslib.Probability.PMF.uniformOfFintype Fq).toOuterMeasure
            {a : Fq | polyX.eval a = 0} =
          ((Finset.univ.filter fun β : Fq ↦ polyX.eval β = 0).card : ENNReal) /
            (Fintype.card Fq : ENNReal) := by
        rw [PMF.toOuterMeasure_apply, tsum_fintype]
        have hsum : (∑ β : Fq, ({a : Fq | polyX.eval a = 0} : Set Fq).indicator
              (Cslib.Probability.PMF.uniformOfFintype Fq) β) =
            ∑ β : Fq, if polyX.eval β = 0 then ((Fintype.card Fq : ENNReal))⁻¹ else 0 := by
          refine Finset.sum_congr rfl fun β _ ↦ ?_
          by_cases hβ : polyX.eval β = 0 <;>
            simp [Set.indicator, hβ, Cslib.Probability.PMF.uniformOfFintype_apply]
        rw [hsum, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
      have hseed0' : (seed t0).toOuterMeasure {a : Ω t0 | polyX.eval (cast (hΩ0 rfl) a) = 0} =
          ((Finset.univ.filter fun β : Fq ↦ polyX.eval β = 0).card : ENNReal) /
            (Fintype.card Fq : ENNReal) := by
        have hgen : ∀ (α : Type) (hα : α = Fq) (ν : PMF α),
            ν = cast (congrArg PMF hα.symm) (Cslib.Probability.PMF.uniformOfFintype Fq) →
            ν.toOuterMeasure {a : α | polyX.eval (cast hα a) = 0} =
              (Cslib.Probability.PMF.uniformOfFintype Fq).toOuterMeasure {b | polyX.eval b =
                0} := by
          rintro _ rfl _ rfl; rfl
        exact (hgen (Ω t0) (hΩ0 rfl) (seed t0) (dite_eq_left rfl)).trans hseed0
      rw [hseed0']
      have hq_pos : (0 : ℝ) < (Fintype.card Fq : ℝ) := by
        exact_mod_cast (lt_trans (by positivity) hn2_lt_q)
      have hlhs : ((Finset.univ.filter fun β : Fq ↦ polyX.eval β = 0).card : ENNReal) /
          (Fintype.card Fq : ENNReal) =
          ENNReal.ofReal (((Finset.univ.filter fun β : Fq ↦ polyX.eval β = 0).card : ℝ) /
            (Fintype.card Fq : ℝ)) := by
        rw [ENNReal.ofReal_div_of_pos hq_pos, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
      rw [hlhs]
      refine ENNReal.ofReal_le_ofReal ?_
      have hrc : ((Finset.univ.filter fun β : Fq ↦ polyX.eval β = 0).card : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast hroots_card.trans (Nat.sub_le n 1)
      have hqr : (n : ℝ) ^ 2 ≤ (Fintype.card Fq : ℝ) := by exact_mod_cast hn2_lt_q.le
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      calc ((Finset.univ.filter fun β : Fq ↦ polyX.eval β = 0).card : ℝ) / (Fintype.card Fq : ℝ)
          ≤ (n : ℝ) / (n : ℝ) ^ 2 := div_le_div₀ (Nat.cast_nonneg n) hrc (by positivity) hqr
        _ = 1 / (n : ℝ) := by field_simp [hn_pos.ne']
    · intro t _ hne
      dsimp only [E0]
      rw [dite_eq_right hne, PMF.toOuterMeasure_apply]
      simp [(seed t).tsum_coe]
    · intro hm; exact (hm (Finset.mem_univ t0)).elim

/-! ### Main Theorem (`\label{thm:main}`, `main.tex:122-125`) and Non-Vacuity -/

/-- **Theorem 1.1 (`\label{thm:main}`, `main.tex:122-124`).**
There exist absolute positive constants `C_S, C_T, c_LB > 0` such that for every `n > 1`
and every prime factor `p` of `n`:
1. *(Randomized oblivious upper bound with one-way randomness)*: there exists a randomized
   oblivious layered branching program `μ` with one-way access to random bits, space
   `S ≤ C_S log₂ n`, and time `T ≤ max {1, n / p²} · C_T n log₂ n` that computes
   `(n, p)`-NOE with probability at least `1 - 2 / n` on every input;
2. *(Deterministic oblivious lower bound)*: every deterministic oblivious layered branching
   program `P` with space `S` and time `T` that correctly computes `(n, p)`-NOE satisfies
   `T² (S + log₂ T) ≥ c_LB · n³ / p`. -/
theorem thm_main :
    ∃ (C_S C_T c_LB : ℝ), 0 < C_S ∧ 0 < C_T ∧ 0 < c_LB ∧
      ∀ (n p : ℕ), 1 < n → p.Prime → p ∣ n →
        (∃ (S T : ℕ) (μ : RandomizedLayeredBP (Fin n) (Fin n) (Fin n)),
          (S : ℝ) ≤ C_S * Real.logb 2 (n : ℝ) ∧
          (T : ℝ) ≤ max 1 ((n : ℝ) / (p : ℝ) ^ 2) * (C_T * (n : ℝ) * Real.logb 2 (n : ℝ)) ∧
          μ.HasTimeSpace S T ∧
          μ.IsOblivious ∧
          μ.HasOneWayRandomness ∧
          μ.ComputesSetWithProb (npNonOccurringElements p) (1 - 2 / (n : ℝ))) ∧
        (∀ (S T : ℕ) (P : LayeredBranchingProgram (Fin n) (Fin n) (Fin n)),
          P.HasTimeSpace S T → P.IsOblivious → P.ComputesSet (npNonOccurringElements p) →
          c_LB * ((n : ℝ) ^ 3 / (p : ℝ)) ≤
            (T : ℝ) ^ 2 * ((S : ℝ) + Real.logb 2 (T : ℝ))) := by
  refine ⟨16, 8, 1 / 128, by norm_num, by norm_num, by norm_num, fun n p hn hp hdvd ↦ ⟨?_, ?_⟩⟩
  · exact rand_oblivious_upper_bound_npNOE hn hp hdvd
  · intro S T P hTS hobl hcomp
    have h := det_oblivious_lower_bound_npNOE hn hp hdvd P hTS hobl hcomp
    linarith [show (1 : ℝ) / 128 * ((n : ℝ) ^ 3 / (p : ℝ)) =
      (n : ℝ) ^ 3 / (128 * (p : ℝ)) by ring]

/-- **Polynomial Separation Corollary at `n = p²` (`main.tex:78-80, 125`).**
Taking `n = p²` for any prime `p`:
* there is a randomized oblivious branching program with one-way randomness, space
  `O(log₂ n)`, and time `O(n log₂ n)` computing `(n, p)`-NOE with probability `≥ 1 - 2 / n`;
* every deterministic oblivious branching program with positive space `S ≥ 1` and time `T`
  computing `(n, p)`-NOE satisfies `T² S ≥ (1 / 384) · n^(2.5) / log₂ n`. -/
theorem thm_main_prime_sq_separation {p : ℕ} (hp : p.Prime) :
    let n := p ^ 2
    (∃ (S T : ℕ) (μ : RandomizedLayeredBP (Fin n) (Fin n) (Fin n)),
      (S : ℝ) ≤ 16 * Real.logb 2 (n : ℝ) ∧
      (T : ℝ) ≤ 8 * (n : ℝ) * Real.logb 2 (n : ℝ) ∧
      μ.HasTimeSpace S T ∧
      μ.IsOblivious ∧
      μ.HasOneWayRandomness ∧
      μ.ComputesSetWithProb (npNonOccurringElements p) (1 - 2 / (n : ℝ))) ∧
    (∀ (S T : ℕ) (P : LayeredBranchingProgram (Fin n) (Fin n) (Fin n)),
      1 ≤ S → P.HasTimeSpace S T → P.IsOblivious → P.ComputesSet (npNonOccurringElements p) →
      (1 / 384 : ℝ) * ((n : ℝ) ^ ((5 : ℝ) / 2) / Real.logb 2 (n : ℝ)) ≤
        (T : ℝ) ^ 2 * (S : ℝ)) := by
  intro n
  have hp2 : 2 ≤ p := hp.two_le
  have hn : 1 < n := by dsimp [n]; nlinarith
  have hdvd : p ∣ n := dvd_pow_self p (by norm_num)
  have hlogn_ge2 : (2 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    have hn4 : (4 : ℝ) ≤ (n : ℝ) := by
      have : 4 ≤ n := by dsimp [n]; nlinarith
      exact_mod_cast this
    calc (2 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (2 : ℕ)) := by
          rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; norm_num
      _ ≤ Real.logb 2 (n : ℝ) :=
          Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by linarith)
  have hn_25 : (n : ℝ) ^ 3 / (p : ℝ) = (n : ℝ) ^ ((5 : ℝ) / 2) := by
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    have hnr : (n : ℝ) = (p : ℝ) ^ (2 : ℝ) := by dsimp [n]; rw [Nat.cast_pow, Real.rpow_two]
    rw [hnr, ← Real.rpow_natCast ((p : ℝ) ^ (2 : ℝ)) 3, ← Real.rpow_mul hp_pos.le,
      ← Real.rpow_mul hp_pos.le, ← Real.rpow_sub_one hp_pos.ne']
    congr 1; norm_num
  constructor
  · obtain ⟨S, T, μ, hS, hT, hTS, hobl, h1w, hprob⟩ :=
      rand_oblivious_upper_bound_npNOE hn hp hdvd
    have hmax : max (1 : ℝ) ((n : ℝ) / (p : ℝ) ^ 2) = 1 := by
      have hdiv : (n : ℝ) / (p : ℝ) ^ 2 = 1 := by
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
        have hnr : (n : ℝ) = (p : ℝ) ^ 2 := by dsimp [n]; push_cast; rfl
        rw [hnr, div_self (by positivity)]
      rw [hdiv, max_self]
    rw [hmax, one_mul] at hT
    exact ⟨S, T, μ, hS, hT, hTS, hobl, h1w, hprob⟩
  · intro S T P hS1 hTS hobl hcomp
    have hSr : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS1
    by_cases hTbig : n ^ 2 < T
    · have hTr : (n : ℝ) ^ 2 ≤ (T : ℝ) := by
        have : ((n ^ 2 : ℕ) : ℝ) ≤ (T : ℝ) := by exact_mod_cast hTbig.le
        simpa using this
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn.le
      calc (1 / 384 : ℝ) * ((n : ℝ) ^ ((5 : ℝ) / 2) / Real.logb 2 (n : ℝ))
          ≤ 1 * ((n : ℝ) ^ ((5 : ℝ) / 2) / 1) := by
            gcongr
            · norm_num
            · linarith
        _ = (n : ℝ) ^ ((5 : ℝ) / 2) := by ring
        _ ≤ (n : ℝ) ^ (4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
        _ = ((n : ℝ) ^ 2) ^ 2 * 1 := by
            rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
        _ ≤ (T : ℝ) ^ 2 * (S : ℝ) :=
            mul_le_mul (pow_le_pow_left₀ (by positivity) hTr 2) hSr zero_le_one (sq_nonneg _)
    · push Not at hTbig
      have hlb := det_oblivious_lower_bound_npNOE hn hp hdvd P hTS hobl hcomp
      have hlb' : ((n : ℝ) ^ 3 / (p : ℝ)) / 128 ≤
          (T : ℝ) ^ 2 * ((S : ℝ) + Real.logb 2 (T : ℝ)) := by
        linarith [show (n : ℝ) ^ 3 / (128 * (p : ℝ)) = ((n : ℝ) ^ 3 / (p : ℝ)) / 128 by ring]
      rw [hn_25] at hlb'
      have hTn : 1 ≤ T := (by omega : 1 ≤ n).trans
        (time_ge_of_det_oblivious_npNOE hn hp hdvd P hTS hobl hcomp)
      have hlogT : Real.logb 2 (T : ℝ) ≤ 2 * Real.logb 2 (n : ℝ) := by
        calc Real.logb 2 (T : ℝ)
            ≤ Real.logb 2 ((n : ℝ) ^ 2) :=
              Real.logb_le_logb_of_le (by norm_num) (by positivity) (by exact_mod_cast hTbig)
          _ = 2 * Real.logb 2 (n : ℝ) := by rw [Real.logb_pow]; push_cast; ring
      have hSlog : (S : ℝ) + Real.logb 2 (T : ℝ) ≤ 3 * (S : ℝ) * Real.logb 2 (n : ℝ) := by
        nlinarith
      have hcomb : (n : ℝ) ^ ((5 : ℝ) / 2) / 128 ≤
          (T : ℝ) ^ 2 * (3 * (S : ℝ) * Real.logb 2 (n : ℝ)) :=
        hlb'.trans (mul_le_mul_of_nonneg_left hSlog (sq_nonneg _))
      rw [mul_div_assoc', div_le_iff₀ (by linarith)]
      linarith

/-- **Non-vacuity witness for Theorem 1.1**: at `(n, p) = (9, 3)` (`n = 3² > 1`, `3` prime,
`3 ∣ 9`), both an explicit randomized oblivious one-way branching program succeeding with
probability `≥ 7 / 9` and an explicit deterministic oblivious branching program solving
`(9, 3)`-NOE (with non-degenerate inputs having both nonempty and empty outputs) exist. -/
theorem thm_main_nonvacuity :
    (∃ (S T : ℕ) (μ : RandomizedLayeredBP (Fin 9) (Fin 9) (Fin 9)),
      μ.HasTimeSpace S T ∧ μ.IsOblivious ∧ μ.HasOneWayRandomness ∧
      μ.ComputesSetWithProb (npNonOccurringElements 3) (7 / 9)) ∧
    (∃ (S T : ℕ) (P : LayeredBranchingProgram (Fin 9) (Fin 9) (Fin 9)),
      P.HasTimeSpace S T ∧ P.IsOblivious ∧ P.ComputesSet (npNonOccurringElements 3) ∧
      (9 : ℝ) ^ 3 / (128 * 3) ≤ (T : ℝ) ^ 2 * ((S : ℝ) + Real.logb 2 (T : ℝ))) ∧
    (∃ X₁ X₂ : Fin 9 → Fin 9,
      (npNonOccurringElements 3 X₁).card = 6 ∧ npNonOccurringElements 3 X₂ = ∅) := by
  have hn : 1 < 9 := by norm_num
  have hp : Nat.Prime 3 := by decide
  have hdvd : 3 ∣ 9 := by norm_num
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨S, T, μ, _, _, hTS, hobl, h1w, hprob⟩ :=
      rand_oblivious_upper_bound_npNOE hn hp hdvd
    refine ⟨S, T, μ, hTS, hobl, h1w,
      RandomizedLayeredBP.computesSetWithProb_iff.mpr fun X ↦ ?_⟩
    have := (RandomizedLayeredBP.computesSetWithProb_iff.mp hprob) X
    norm_num at this ⊢
    exact this
  · -- Full-table deterministic oblivious BP reading all `9` coordinates into `Fin 9 → Fin 9`.
    let qFun : Fin 9 → Fin 9 := id
    let δFun : Fin 9 → (Fin 9 → Fin 9) → Fin 9 → (Fin 9 → Fin 9) :=
      fun t rec a ↦ Function.update rec t a
    let outFun : Fin 9 → (Fin 9 → Fin 9) → Fin 9 → List (Fin 9) :=
      fun t rec a ↦
        if t.val = 8 then (npNonOccurringElements 3 (Function.update rec t a)).toList else []
    let P := LayeredBranchingProgram.ofUniformState 9 (fun _ ↦ (0 : Fin 9))
      (fun t _ ↦ qFun t) δFun outFun
    have hcard36 : Fintype.card (Fin 9 → Fin 9) ≤ 2 ^ 36 := by
      rw [Fintype.card_fun, Fintype.card_fin]
      norm_num
    have hTS : P.HasTimeSpace 36 9 :=
      LayeredBranchingProgram.hasTimeSpace_ofUniformState _ _ _ _ _ hcard36 le_rfl
    have hobl : P.IsOblivious :=
      LayeredBranchingProgram.isOblivious_ofUniformState _ _ _ _ _
    have hcomp : P.ComputesSet (npNonOccurringElements 3) := by
      rw [LayeredBranchingProgram.computesSet_iff]
      intro X
      have hrec : ∀ (k : Fin 10) (i : Fin 9), i.val < k.val →
          LayeredBranchingProgram.uniformStateAt 9 (fun _ : Fin 9 ↦ (0 : Fin 9))
            (fun t _ ↦ t) δFun X k i = X i := by
        intro k
        induction k using Fin.induction with
        | zero => intro i hi; exact (Nat.not_lt_zero _ hi).elim
        | succ t ih =>
          intro i hi
          rw [LayeredBranchingProgram.uniformStateAt_succ]
          dsimp only [δFun]
          by_cases hit : i = t
          · subst hit; simp
          · rw [Function.update_of_ne hit]
            refine ih i ?_
            rw [Fin.val_castSucc]; rw [Fin.val_succ] at hi
            have := Fin.val_ne_of_ne hit; omega
      let t8 : Fin 9 := ⟨8, by norm_num⟩
      have hfinal : Function.update
          (LayeredBranchingProgram.uniformStateAt 9 (fun _ : Fin 9 ↦ (0 : Fin 9))
            (fun t _ ↦ t) δFun X t8.castSucc) t8 (X t8) = X := by
        funext i
        have h9 := hrec t8.succ i (by have := i.isLt; change i.val < 9; omega)
        rwa [LayeredBranchingProgram.uniformStateAt_succ] at h9
      ext c
      rw [LayeredBranchingProgram.mem_pathOutputs_ofUniformState]
      constructor
      · rintro ⟨t, ht⟩
        dsimp only [outFun, qFun, id] at ht
        split_ifs at ht with h8
        · have hteq : t = t8 := Fin.ext h8
          rw [hteq, hfinal, Finset.mem_toList] at ht
          exact ht
        · cases ht
      · intro hc
        refine ⟨t8, ?_⟩
        dsimp only [outFun, qFun, id]
        rw [ite_eq_left rfl, hfinal, Finset.mem_toList]
        exact hc
    exact ⟨36, 9, P, hTS, hobl, hcomp,
      det_oblivious_lower_bound_npNOE hn hp hdvd P hTS hobl hcomp⟩
  · -- `X₁ i = i / 3` maps onto `{0, 1, 2}` with multiplicity `3` (`6` non-occurring elements);
    -- `X₂ = id` has multiplicity `1` at `0` (not divisible by `3`, so output `∅`).
    let X₁ : Fin 9 → Fin 9 := fun i ↦ ⟨i.val / 3, by omega⟩
    have hprom₁ : AllCountsMultipleOf 3 X₁ := by
      rw [allCountsMultipleOf_iff]
      intro c
      rw [← card_filter_eq_occurrenceCount]
      revert c
      decide
    have hnoe₁ : (nonOccurringElements X₁).card = 6 := by
      have heq : nonOccurringElements X₁ = Finset.univ.filter fun c : Fin 9 ↦ 3 ≤ c.val := by
        ext c
        rw [mem_nonOccurringElements_iff, Finset.mem_filter]
        simp only [Finset.mem_univ, true_and]
        revert c
        decide
      rw [heq]
      decide
    have hnot₂ : ¬AllCountsMultipleOf 3 (id : Fin 9 → Fin 9) := by
      rw [allCountsMultipleOf_iff]
      intro h
      have h0 := h 0
      rw [← card_filter_eq_occurrenceCount] at h0
      have h1 : (Finset.univ.filter fun i : Fin 9 ↦ (id i : Fin 9) = 0).card = 1 := by decide
      rw [h1] at h0
      omega
    exact ⟨X₁, id,
      (congrArg Finset.card (npNonOccurringElements_of_allCountsMultipleOf hprom₁)).trans hnoe₁,
      npNonOccurringElements_of_not_allCountsMultipleOf hnot₂⟩

end Papers.arxiv_2306_15817
