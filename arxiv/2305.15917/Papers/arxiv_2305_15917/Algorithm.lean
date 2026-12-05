module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leif Eriksson, Victor Lagerkvist, "A Fast
   Algorithm for Consistency Checking Partially Ordered Time", arXiv:2305.15917,
   https://arxiv.org/abs/2305.15917. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_15917.Defs
public import Papers.arxiv_2305_15917.BasicLemmas
public import Papers.arxiv_2305_15917.Reduction
public import Papers.arxiv_2305_15917.PolyTimeBase
public import Papers.arxiv_2305_15917.PtopUnrank
public import Papers.arxiv_2305_15917.PolyTimeReduction
public import CslibFrontier.Computability.Complexity.FineGrained
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCountedIteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeBinaryPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Algorithm and Theorem 13 (`thm:potfinal`, `main.tex:804-815`)

This module combines the polynomial-time PTOP unranker (`unrankPTOP`), deterministic path-chain
reduction (`rTotalMat`), and total-order 3-consistency decider (`threeConsClosureMat`) via a
binary-counter polynomial-space exhaustive search (`decidableInTimeAndSpace_countedSearch`)
to prove:
- `pot_decidable_in_ptop_time_and_poly_space`: `POT` is decidable in time
  `O((n! / 2^(n / 2) + 1) * (L + 1)^e)` and polynomial space `O((L + 1)^e)`.
- `stirling_02601_counterexample`: refutation of the paper's stated constant `0.2601`
  (`1 / (e * √2) ≈ 0.2601300475 > 0.2601`).
- `pot_decidable_in_02602_time`: **Theorem 13 (`thm:potfinal`)** repaired to the valid upper
  bound `O*((0.2602 * n)^n)` in `Cslib.Complexity.DecidableInTimeO`.
-/

public section

namespace Papers.arxiv_2305_15917

open Cslib.Complexity Turing.MultiTapeTM

private local instance instInhabitedRawPotInstanceAlg : Inhabited RawPotInstance :=
  ⟨figure1Instance⟩

/-! ### Counted Polynomial-Space Exhaustive Search Combinator -/

private def countedSearchStep {α : Type} (check : α × ℕ → Bool) (s : (α × ℕ) × Bool) :
    (α × ℕ) × Bool :=
  ((s.1.1, s.1.2 + 1), s.2 || check s.1)

private theorem iterate_countedSearchStep {α : Type} (check : α × ℕ → Bool) (a : α) :
    ∀ k : ℕ, (countedSearchStep check)^[k] ((a, 0), false) =
      ((a, k), decide (∃ r < k, check (a, r) = true)) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [countedSearchStep]
    refine Prod.ext rfl ?_
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, decide_eq_true_iff]
    constructor
    · rintro (⟨r, hr, hcr⟩ | hck)
      · exact ⟨r, Nat.lt_succ_of_lt hr, hcr⟩
      · exact ⟨k, Nat.lt_succ_self k, hck⟩
    · rintro ⟨r, hr, hcr⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | rfl
      · exact Or.inl ⟨r, hlt, hcr⟩
      · exact Or.inr hcr

/-- General counted polynomial-space search combinator: if `count` (binary) and `check` are
polynomial-time computable, `{ a | ∃ r < count a, check (a, r) = true }` is decidable in
`O((count a + 1) * (|encA a| + 1)^e)` time and `O((|encA a| + 1)^e)` space. -/
public theorem decidableInTimeAndSpace_countedSearch {α : Type} [Inhabited α]
    {encA : α ↪ List Bool} {count : α → ℕ} {check : α × ℕ → Bool}
    (hcount : ComputableInPolyTime count encA encNat)
    (hcheck : ComputableInPolyTime check (encPair encA encNat) encBool) :
    ∃ e c : ℕ, DecidableInTimeAndSpace
      { a | ∃ r < count a, check (a, r) = true } encA
      (fun a => c * ((count a + 1) * ((encA a).length + 1) ^ e))
      (fun a => c * ((encA a).length + 1) ^ e) := by
  let encS := encPair (encPair encA encNat) encBool
  have hstep_poly : ComputableInPolyTime (countedSearchStep check) encS encS := by
    unfold countedSearchStep
    have h1 : ComputableInPolyTime (fun s : (α × ℕ) × Bool => s.1.1) encS encA := by fun_prop
    have h2 : ComputableInPolyTime (fun s : (α × ℕ) × Bool => s.1.2 + 1) encS encNat :=
      ComputableInPolyTime.binary_add' (by fun_prop) (ComputableInPolyTime.const 1)
    have h3 : ComputableInPolyTime (fun s : (α × ℕ) × Bool => s.2 || check s.1) encS encBool :=
      ComputableInPolyTime.bool_or.comp
        ((by fun_prop : ComputableInPolyTime (fun s : (α × ℕ) × Bool => s.2) encS encBool).prod
          (hcheck.comp (by fun_prop)))
    exact (h1.prod h2).prod h3
  obtain ⟨dc, _, hcount_deg⟩ := hcount.exists_degree
  obtain ⟨ds, _, hstep_deg⟩ := hstep_poly.exists_degree
  have hcount_inO := hcount_deg.inO
  have hstep_inO := hstep_deg.inO
  have hinit_poly : ComputableInPolyTime (fun a : α => ((a, 0), false)) encA encS :=
    ((by fun_prop : ComputableInPolyTime (fun a : α => a) encA encA).prod
      (ComputableInPolyTime.const 0)).prod (ComputableInPolyTime.const false)
  obtain ⟨di, _, hinit_deg⟩ := hinit_poly.exists_degree
  have hinit_inO := hinit_deg.inO
  have hcount_len : ∃ K : ℕ, ∀ a : α,
      (encNat (count a)).length ≤ K * ((encA a).length + 1) ^ dc := by
    obtain ⟨c₀, _, hlen⟩ := hcount_inO
    refine ⟨2 * c₀ + 1, fun a => ?_⟩
    have h1 := hlen a
    have hpos : 1 ≤ ((encA a).length + 1) ^ dc := Nat.one_le_pow _ _ (Nat.succ_pos _)
    nlinarith
  obtain ⟨Kc, hKc⟩ := hcount_len
  have hstate_len : ∀ a : α, ∀ k ≤ count a,
      (encS ((countedSearchStep check)^[k] ((a, 0), false))).length ≤
        4 * (encA a).length + 2 * (Kc * ((encA a).length + 1) ^ dc) + 8 := by
    intro a k hk
    rw [iterate_countedSearchStep]
    have hlen_k : (encNat k).length ≤ (encNat (count a)).length :=
      length_encNat_mono hk
    have := hKc a
    simp only [encS, length_encPair, encBool_apply, List.length_singleton]
    omega
  let B (a : α) : ℕ := 4 * (encA a).length + 2 * (Kc * ((encA a).length + 1) ^ dc) + 8
  let R (a : α) : ℕ := (B a + 1) ^ ds
  have hiter := ComputableInO.iterate hcount_inO hinit_inO hstep_inO
    (fun a k hk => Nat.pow_le_pow_left (Nat.add_le_add_right (hstate_len a k hk) 1) ds)
    (fun a k hk => Nat.pow_le_pow_left (Nat.add_le_add_right (hstate_len a k hk) 1) ds)
    hstate_len
  have hdec := hiter.snd'
  obtain ⟨c0, htm, -⟩ := hdec
  let e : ℕ := max (max dc di) ((dc + 1) * ds + 2 * dc + 2) + 2
  have hL1 : ∀ a : α, 1 ≤ (encA a).length + 1 := fun _ => Nat.succ_pos _
  have hpow_mono : ∀ (a : α) {k : ℕ}, k ≤ e →
      ((encA a).length + 1) ^ k ≤ ((encA a).length + 1) ^ e :=
    fun a _ hk => Nat.pow_le_pow_right (hL1 a) hk
  let K : ℕ := 2 * Kc + 13
  have hB_le : ∀ a : α, B a + 1 ≤ K * ((encA a).length + 1) ^ (dc + 1) := by
    intro a
    dsimp only [B, K]
    have h1 : (encA a).length ≤ ((encA a).length + 1) ^ (dc + 1) :=
      le_trans (Nat.le_succ _) (Nat.le_self_pow (Nat.succ_ne_zero _) _)
    have h2 : ((encA a).length + 1) ^ dc ≤ ((encA a).length + 1) ^ (dc + 1) :=
      Nat.pow_le_pow_right (hL1 a) (Nat.le_succ _)
    have h3 : (1 : ℕ) ≤ ((encA a).length + 1) ^ (dc + 1) := Nat.one_le_pow _ _ (hL1 a)
    nlinarith
  have hR_le : ∀ a : α, R a ≤ K ^ ds * ((encA a).length + 1) ^ ((dc + 1) * ds) := by
    intro a
    calc R a = (B a + 1) ^ ds := rfl
      _ ≤ (K * ((encA a).length + 1) ^ (dc + 1)) ^ ds := Nat.pow_le_pow_left (hB_le a) ds
      _ = K ^ ds * ((encA a).length + 1) ^ ((dc + 1) * ds) := by rw [mul_pow, ← pow_mul]
  have hclen_le : ∀ a : α, ((encNat (count a)).length + 1) ^ 2 ≤
      (Kc + 1) ^ 2 * ((encA a).length + 1) ^ (2 * dc) := by
    intro a
    have h1 : (encNat (count a)).length + 1 ≤ (Kc + 1) * ((encA a).length + 1) ^ dc := by
      have := hKc a
      have hpos : (1 : ℕ) ≤ ((encA a).length + 1) ^ dc := Nat.one_le_pow _ _ (hL1 a)
      nlinarith
    calc ((encNat (count a)).length + 1) ^ 2
        ≤ ((Kc + 1) * ((encA a).length + 1) ^ dc) ^ 2 := Nat.pow_le_pow_left h1 2
      _ = (Kc + 1) ^ 2 * ((encA a).length + 1) ^ (2 * dc) := by
          rw [mul_pow, ← pow_mul, mul_comm dc 2]
  have hA : ∀ a : α, a ∈ { a | ∃ r < count a, check (a, r) = true } ↔
      (((countedSearchStep check)^[count a] ((a, 0), false)).2) = true := by
    intro a
    rw [iterate_countedSearchStep]
    simp
  have h_e_dc : dc ≤ e := by dsimp only [e]; omega
  have h_e_di : di ≤ e := by dsimp only [e]; omega
  have h_e_dc1 : dc + 1 ≤ e := by dsimp only [e]; omega
  have h_e_ds : (dc + 1) * ds ≤ e := by dsimp only [e]; omega
  have h_e_2dc : 2 * dc ≤ e := by dsimp only [e]; omega
  let C : ℕ := c0 * (K ^ ds + K + (Kc + 1) ^ 2 + 10) + c0 + 1
  refine ⟨e, C, decidableInTimeAndSpace_iff.mpr ⟨_, ComputableInTimeAndSpace.mono htm
    (fun a => ?_) (fun a => ?_), hA⟩⟩
  · dsimp only [C]
    have h1 := hpow_mono a h_e_dc
    have h2 := hpow_mono a h_e_di
    have h3 := le_trans (hR_le a) (Nat.mul_le_mul_left _ (hpow_mono a h_e_ds))
    have h4 := le_trans (hB_le a) (Nat.mul_le_mul_left _ (hpow_mono a h_e_dc1))
    have h5 := le_trans (hclen_le a) (Nat.mul_le_mul_left _ (hpow_mono a h_e_2dc))
    have h6 : (1 : ℕ) ≤ ((encA a).length + 1) ^ e := Nat.one_le_pow _ _ (hL1 a)
    have h8 : ((encA a).length + 1) ^ e ≤ (count a + 1) * ((encA a).length + 1) ^ e :=
      Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    dsimp only [R, B] at h3 h4
    have hinner : ((encA a).length + 1) ^ dc + ((encA a).length + 1) ^ di +
        (count a + 1) *
          ((4 * (encA a).length + 2 * (Kc * ((encA a).length + 1) ^ dc) + 8 + 1) ^ ds +
            (4 * (encA a).length + 2 * (Kc * ((encA a).length + 1) ^ dc) + 8) +
            ((encNat (count a)).length + 1) ^ 2) + 1 ≤
        (K ^ ds + K + (Kc + 1) ^ 2 + 10) * ((count a + 1) * ((encA a).length + 1) ^ e) := by
      nlinarith
    have hmul := Nat.mul_le_mul_left c0 hinner
    have hge : c0 * ((K ^ ds + K + (Kc + 1) ^ 2 + 10) *
        ((count a + 1) * ((encA a).length + 1) ^ e)) ≤
        (c0 * (K ^ ds + K + (Kc + 1) ^ 2 + 10) + c0 + 1) *
          ((count a + 1) * ((encA a).length + 1) ^ e) := by
      rw [← mul_assoc]
      exact Nat.mul_le_mul_right _ (by omega)
    exact le_trans hmul hge
  · dsimp only [C]
    have h1 := hpow_mono a h_e_dc
    have h2 := hpow_mono a h_e_di
    have h3 := le_trans (hR_le a) (Nat.mul_le_mul_left _ (hpow_mono a h_e_ds))
    have h4 := le_trans (hB_le a) (Nat.mul_le_mul_left _ (hpow_mono a h_e_dc1))
    have h5 := le_trans (hKc a) (Nat.mul_le_mul_left _ (hpow_mono a h_e_dc))
    have h6 : (1 : ℕ) ≤ ((encA a).length + 1) ^ e := Nat.one_le_pow _ _ (hL1 a)
    dsimp only [R, B] at h3 h4
    have hinner : ((encA a).length + 1) ^ dc + ((encA a).length + 1) ^ di +
        (4 * (encA a).length + 2 * (Kc * ((encA a).length + 1) ^ dc) + 8 + 1) ^ ds +
        (4 * (encA a).length + 2 * (Kc * ((encA a).length + 1) ^ dc) + 8) +
        (encNat (count a)).length + 1 ≤
        (K ^ ds + K + (Kc + 1) ^ 2 + 10) * ((encA a).length + 1) ^ e := by
      nlinarith
    have hmul := Nat.mul_le_mul_left c0 hinner
    have hge : c0 * ((K ^ ds + K + (Kc + 1) ^ 2 + 10) * ((encA a).length + 1) ^ e) ≤
        (c0 * (K ^ ds + K + (Kc + 1) ^ 2 + 10) + c0 + 1) * ((encA a).length + 1) ^ e := by
      rw [← mul_assoc]
      exact Nat.mul_le_mul_right _ (by omega)
    exact le_trans hmul hge

/-! ### Stirling Constant Analysis (`0.2601` Counterexample and `0.2602` Upper Bound) -/

private theorem factorial_ge_div_exp_pow (n : ℕ) :
    ((n : ℝ) / Real.exp 1) ^ n ≤ (n.factorial : ℝ) := by
  have hsum := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ (n : ℝ) by positivity) (n + 1)
  have hsingle : (n : ℝ) ^ n / (n.factorial : ℝ) ≤
      ∑ k ∈ Finset.range (n + 1), (n : ℝ) ^ k / (k.factorial : ℝ) :=
    Finset.single_le_sum (f := fun k => (n : ℝ) ^ k / (k.factorial : ℝ))
      (fun k _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self n))
  have hle : (n : ℝ) ^ n / (n.factorial : ℝ) ≤ Real.exp (n : ℝ) := hsingle.trans hsum
  have hexp : Real.exp (n : ℝ) = (Real.exp 1) ^ n := by
    rw [← Real.exp_nat_mul, mul_one]
  rw [hexp] at hle
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hexp_pos : (0 : ℝ) < (Real.exp 1) ^ n := by positivity
  rw [div_pow, div_le_iff₀ hexp_pos]
  rw [div_le_iff₀ hfac_pos] at hle
  linarith

private theorem factorial_le_exp_mul_self :
    ∀ n : ℕ, 1 ≤ n → (n.factorial : ℝ) ≤ Real.exp 1 * (n : ℝ) * ((n : ℝ) / Real.exp 1) ^ n
  | 0, h => by omega
  | 1, _ => by
    simp only [Nat.factorial_one, Nat.cast_one, mul_one, pow_one]
    rw [mul_div_cancel₀ _ (Real.exp_ne_zero 1)]
  | n + 2, _ => by
    have ih := factorial_le_exp_mul_self (n + 1) (by omega)
    have hm_pos : (0 : ℝ) < (n + 1 : ℕ) := Nat.cast_pos.mpr (by omega)
    have hstep_exp : Real.exp 1 ≤ (((n + 2 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ (n + 2) := by
      have h1 : (1 : ℝ) + (-1 / ((n + 2 : ℕ) : ℝ)) ≤ Real.exp (-1 / ((n + 2 : ℕ) : ℝ)) := by
        linarith [Real.add_one_le_exp (-1 / ((n + 2 : ℕ) : ℝ))]
      have hfrac : (1 : ℝ) + (-1 / ((n + 2 : ℕ) : ℝ)) = ((n + 1 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ) := by
        push_cast; field_simp; ring
      rw [hfrac] at h1
      have hpow := pow_le_pow_left₀ (by positivity) h1 (n + 2)
      rw [← Real.exp_nat_mul] at hpow
      have hmul : (n + 2 : ℕ) * (-1 / ((n + 2 : ℕ) : ℝ)) = -1 := by
        field_simp
      rw [hmul, Real.exp_neg, div_pow] at hpow
      have hnum_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) ^ (n + 2) := by positivity
      have hden_pos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) ^ (n + 2) := by positivity
      have hexp_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
      rw [div_pow]
      rw [div_le_iff₀ hden_pos] at hpow
      rw [le_div_iff₀ hnum_pos]
      have h2 := mul_le_mul_of_nonneg_left hpow (le_of_lt hexp_pos)
      rwa [mul_inv_cancel_left₀ (ne_of_gt hexp_pos)] at h2
    have hfac : ((n + 2).factorial : ℝ) = ((n + 2 : ℕ) : ℝ) * ((n + 1).factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [hfac]
    have h1 := mul_le_mul_of_nonneg_left ih (show (0 : ℝ) ≤ (n + 2 : ℕ) by positivity)
    refine h1.trans ?_
    have hexp_ne : Real.exp 1 ≠ 0 := Real.exp_ne_zero 1
    have hkey : Real.exp 1 * ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) / Real.exp 1) ^ (n + 1) ≤
        Real.exp 1 * (((n + 2 : ℕ) : ℝ) / Real.exp 1) ^ (n + 2) := by
      rw [div_pow, div_pow, pow_succ (Real.exp 1)]
      have hpos_e : (0 : ℝ) < (Real.exp 1) ^ (n + 1) := by positivity
      have hmul_step : Real.exp 1 * ((n + 1 : ℕ) : ℝ) ^ (n + 2) ≤ ((n + 2 : ℕ) : ℝ) ^ (n + 2) := by
        rw [div_pow] at hstep_exp
        exact (le_div_iff₀ (by positivity)).mp hstep_exp
      calc Real.exp 1 * ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) ^ (n + 1) / (Real.exp 1) ^ (n + 1))
          = (Real.exp 1 * ((n + 1 : ℕ) : ℝ) ^ (n + 2)) / (Real.exp 1) ^ (n + 1) := by
            rw [pow_succ]; ring
        _ ≤ ((n + 2 : ℕ) : ℝ) ^ (n + 2) / (Real.exp 1) ^ (n + 1) :=
            div_le_div_of_nonneg_right hmul_step (le_of_lt hpos_e)
        _ = Real.exp 1 * (((n + 2 : ℕ) : ℝ) ^ (n + 2) / ((Real.exp 1) ^ (n + 1) * Real.exp 1)) := by
            field_simp
    have h2 := mul_le_mul_of_nonneg_left hkey (show (0 : ℝ) ≤ (n + 2 : ℕ) by positivity)
    linarith

private theorem sqrt2_lt_bound : Real.sqrt 2 < (14142135624 : ℝ) / 10000000000 := by
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

private theorem sqrt2_gt_bound : (14142135623 : ℝ) / 10000000000 < Real.sqrt 2 := by
  rw [Real.lt_sqrt (by norm_num)]
  norm_num

/-- **Disproof of the paper's `0.2601` Stirling constant (`main.tex:212, 266, 805`)**:
Because `1 / (e * √2) ≈ 0.2601300475 > 0.2601`, `(0.2601 * n)^n < n! / 2^(n / 2)` for every
`n ≥ 1`, and for any constant `C : ℝ`, `C * (0.2601 * n)^n < n! / 2^(n / 2)` for all
sufficiently large `n`. -/
public theorem stirling_02601_counterexample :
    (∀ n : ℕ, 1 ≤ n →
      ((2601 : ℝ) / 10000 * (n : ℝ)) ^ n < (n.factorial : ℝ) / (2 : ℝ) ^ (n / 2 : ℕ)) ∧
    (∀ C : ℝ, ∃ N : ℕ, ∀ n ≥ N,
      C * ((2601 : ℝ) / 10000 * (n : ℝ)) ^ n < (n.factorial : ℝ) / (2 : ℝ) ^ (n / 2 : ℕ)) := by
  have he_lt : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have hs_lt : Real.sqrt 2 < 1.4142135624 := by
    simpa [show (1.4142135624 : ℝ) = (14142135624 : ℝ) / 10000000000 by norm_num] using
      sqrt2_lt_bound
  have hprod_lt : (2601 : ℝ) / 10000 * (Real.exp 1 * Real.sqrt 2) < 1 := by
    have h1 : Real.exp 1 * Real.sqrt 2 < 2.7182818286 * 1.4142135624 :=
      mul_lt_mul'' he_lt hs_lt (le_of_lt (Real.exp_pos 1)) (Real.sqrt_nonneg 2)
    linarith
  have hbase_lt : (2601 : ℝ) / 10000 < 1 / (Real.exp 1 * Real.sqrt 2) := by
    rw [lt_div_iff₀ (by positivity)]
    exact hprod_lt
  have hpow_le : ∀ n : ℕ,
      ((1 / (Real.exp 1 * Real.sqrt 2)) * (n : ℝ)) ^ n ≤
        (n.factorial : ℝ) / (2 : ℝ) ^ (n / 2 : ℕ) := by
    intro n
    have hfac := factorial_ge_div_exp_pow n
    have htwo : (2 : ℝ) ^ (n / 2 : ℕ) ≤ (Real.sqrt 2) ^ n := by
      have hsq : (Real.sqrt 2) ^ (2 * (n / 2)) = (2 : ℝ) ^ (n / 2 : ℕ) := by
        rw [pow_mul, Real.sq_sqrt (by norm_num)]
      rw [← hsq]
      exact pow_le_pow_right₀ (by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num)
        (by omega)
    have hrew : ((1 / (Real.exp 1 * Real.sqrt 2)) * (n : ℝ)) ^ n =
        ((n : ℝ) / Real.exp 1) ^ n / (Real.sqrt 2) ^ n := by
      rw [mul_pow, div_pow, one_pow, mul_pow, one_div]
      ring
    rw [hrew]
    exact (div_le_div_of_nonneg_right hfac (by positivity)).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) htwo)
  constructor
  · intro n hn
    have hlt : ((2601 : ℝ) / 10000 * (n : ℝ)) ^ n <
        ((1 / (Real.exp 1 * Real.sqrt 2)) * (n : ℝ)) ^ n := by
      refine pow_lt_pow_left₀ ?_ (by positivity) (by omega)
      exact mul_lt_mul_of_pos_right hbase_lt (Nat.cast_pos.mpr (by omega))
    exact hlt.trans_le (hpow_le n)
  · intro C
    let r : ℝ := (1 / (Real.exp 1 * Real.sqrt 2)) / ((2601 : ℝ) / 10000)
    have hr_gt : 1 < r := by
      dsimp only [r]
      rw [one_lt_div (by norm_num)]
      exact hbase_lt
    let δ : ℝ := r - 1
    have hδ_pos : 0 < δ := by dsimp [δ]; linarith
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (max C 0 / δ)
    refine ⟨max N₀ 1, fun n hn => ?_⟩
    have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
    have hbern : 1 + (n : ℝ) * δ ≤ r ^ n := by
      have := one_add_mul_le_pow (show (-2 : ℝ) ≤ δ by linarith) n
      simpa [δ, add_sub_cancel] using this
    have hC_lt : C < r ^ n := by
      have h1 : max C 0 / δ < (n : ℝ) :=
        hN₀.trans_le (Nat.cast_le.mpr (le_trans (le_max_left _ _) hn))
      have h2 : max C 0 < (n : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp h1
      linarith [le_max_left C 0]
    have hpos_base : 0 < ((2601 : ℝ) / 10000 * (n : ℝ)) ^ n := by
      have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      positivity
    have hmul_eq : r ^ n * ((2601 : ℝ) / 10000 * (n : ℝ)) ^ n =
        ((1 / (Real.exp 1 * Real.sqrt 2)) * (n : ℝ)) ^ n := by
      rw [← mul_pow]
      congr 1
      dsimp only [r]
      field_simp
    calc C * ((2601 : ℝ) / 10000 * (n : ℝ)) ^ n
        < r ^ n * ((2601 : ℝ) / 10000 * (n : ℝ)) ^ n := mul_lt_mul_of_pos_right hC_lt hpos_base
      _ = ((1 / (Real.exp 1 * Real.sqrt 2)) * (n : ℝ)) ^ n := hmul_eq
      _ ≤ (n.factorial : ℝ) / (2 : ℝ) ^ (n / 2 : ℕ) := hpow_le n

/-- Valid repaired Stirling upper bound: `numPTOPs n ≤ 4 * (n + 1) * (0.2602 * n)^n` for all `n`. -/
public theorem numPTOPs_le_02602 (n : ℕ) :
    ((numPTOPs n : ℕ) : ℝ) ≤ 4 * ((n + 1 : ℕ) : ℝ) * ((2602 : ℝ) / 10000 * (n : ℝ)) ^ n := by
  rw [numPTOPs_eq_factorial_div_pow]
  have hdvd := two_pow_dvd_factorial n
  have hcast : ((n.factorial / 2 ^ (n / 2) : ℕ) : ℝ) =
    (n.factorial : ℝ) / (2 : ℝ) ^ (n / 2 : ℕ) := by
    rw [Nat.cast_div hdvd (by positivity), Nat.cast_pow, Nat.cast_ofNat]
  rw [hcast]
  rcases n with _ | n'
  · simp
  · set n := n' + 1
    have hn : 1 ≤ n := Nat.succ_pos _
    have hfac := factorial_le_exp_mul_self n hn
    have htwo : (Real.sqrt 2) ^ n / Real.sqrt 2 ≤ (2 : ℝ) ^ (n / 2 : ℕ) := by
      have hsq : (Real.sqrt 2) ^ (2 * (n / 2)) = (2 : ℝ) ^ (n / 2 : ℕ) := by
        rw [pow_mul, Real.sq_sqrt (by norm_num)]
      rw [← hsq, div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
      rw [← pow_succ]
      exact pow_le_pow_right₀ (by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num)
        (by omega)
    have h1 : (n.factorial : ℝ) / (2 : ℝ) ^ (n / 2 : ℕ) ≤
        Real.sqrt 2 * Real.exp 1 * (n : ℝ) * ((1 / (Real.exp 1 * Real.sqrt 2)) * (n : ℝ)) ^ n := by
      have hdiv := (div_le_div_of_nonneg_right hfac (by positivity)).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) htwo)
      refine hdiv.trans_eq ?_
      rw [mul_pow, div_pow, div_pow, one_pow, mul_pow]
      field_simp
    have he_gt : 2.7182818283 < Real.exp 1 := Real.exp_one_gt_d9
    have hs_gt : 1.4142135623 < Real.sqrt 2 := by
      simpa [show (1.4142135623 : ℝ) = (14142135623 : ℝ) / 10000000000 by norm_num] using
        sqrt2_gt_bound
    have hbase_le : 1 / (Real.exp 1 * Real.sqrt 2) ≤ (2602 : ℝ) / 10000 := by
      rw [div_le_iff₀ (by positivity)]
      have hprod : 2.7182818283 * 1.4142135623 < Real.exp 1 * Real.sqrt 2 :=
        mul_lt_mul'' he_gt hs_gt (by norm_num) (by norm_num)
      linarith
    have hcoeff : Real.sqrt 2 * Real.exp 1 ≤ 4 := by
      have he_lt : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
      have hs_lt : Real.sqrt 2 < 1.4142135624 := by
        simpa [show (1.4142135624 : ℝ) = (14142135624 : ℝ) / 10000000000 by norm_num] using
          sqrt2_lt_bound
      have := mul_lt_mul'' hs_lt he_lt (Real.sqrt_nonneg 2) (le_of_lt (Real.exp_pos 1))
      linarith
    have hpow_le : ((1 / (Real.exp 1 * Real.sqrt 2)) * (n : ℝ)) ^ n ≤
        ((2602 : ℝ) / 10000 * (n : ℝ)) ^ n :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hbase_le (by positivity)) n
    have hn_le : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
    calc (n.factorial : ℝ) / (2 : ℝ) ^ (n / 2 : ℕ)
        ≤ Real.sqrt 2 * Real.exp 1 * (n : ℝ) * ((1 / (Real.exp 1 * Real.sqrt 2)) * (n : ℝ)) ^ n :=
          h1
      _ ≤ 4 * ((n + 1 : ℕ) : ℝ) * ((2602 : ℝ) / 10000 * (n : ℝ)) ^ n := by
          have ha : Real.sqrt 2 * Real.exp 1 * (n : ℝ) ≤ 4 * ((n + 1 : ℕ) : ℝ) :=
            mul_le_mul hcoeff hn_le (by positivity) (by norm_num)
          exact mul_le_mul ha hpow_le (by positivity) (by positivity)

/-! ### Main POT Decider (`checkPtopIdx`) and Theorem 13 (`thm:potfinal`) -/

/-- Polynomial-time tester for PTOP index `r` on POT instance `I`: unranks PTOP `P`, runs
`rTotalMat` to obtain a total order `T`, and checks 3-consistency of `T ∘ I`. -/
public def checkPtopIdx (p : RawPotInstance × ℕ) : Bool :=
  let I := p.1
  let r := p.2
  let n := I.numVars
  let M₀ := matOfRaw I
  let cls := rTotalMat n M₀ (unrankPTOP n r)
  let M := threeConsClosureMat n (composePOMat n cls M₀)
  (List.range n).all fun i =>
    (List.range n).all fun j =>
      allRelIdxs.any fun rel => matGet n M i j rel

/-- `checkPtopIdx` is computable in polynomial time. -/
public theorem computableInPolyTime_checkPtopIdx :
    ComputableInPolyTime checkPtopIdx (encPair encRawPotInstance encNat) encBool := by
  unfold checkPtopIdx
  let encIn := encPair encRawPotInstance encNat
  have hI : ComputableInPolyTime (fun p : RawPotInstance × ℕ => p.1)
      encIn encRawPotInstance := by fun_prop
  have hr : ComputableInPolyTime (fun p : RawPotInstance × ℕ => p.2) encIn encNat := by fun_prop
  have hn : ComputableInPolyTime (fun p : RawPotInstance × ℕ => p.1.numVars) encIn encUnary :=
    ((by fun_prop : ComputableInPolyTime Prod.fst
        (encPair encUnary (encList encRawConstraint)) encUnary).comp
      (ComputableInPolyTime.of_eq
        (f := fun I : RawPotInstance => (I.numVars, I.constraints)) fun _ => rfl)).comp hI
  have hM0 : ComputableInPolyTime (fun p : RawPotInstance × ℕ => matOfRaw p.1) encIn encBits :=
    computableInPolyTime_matOfRaw.comp hI
  have hunr : ComputableInPolyTime (fun p : RawPotInstance × ℕ => unrankPTOP p.1.numVars p.2)
      encIn (encList encUnary) :=
    computableInPolyTime_unrankPTOP.comp (hn.prod hr)
  have hcls : ComputableInPolyTime
      (fun p : RawPotInstance × ℕ => rTotalMat p.1.numVars (matOfRaw p.1)
        (unrankPTOP p.1.numVars p.2)) encIn (encList encUnary) :=
    computableInPolyTime_rTotalMat.comp ((hn.prod hM0).prod hunr)
  have hM : ComputableInPolyTime
      (fun p : RawPotInstance × ℕ =>
        threeConsClosureMat p.1.numVars
          (composePOMat p.1.numVars
            (rTotalMat p.1.numVars (matOfRaw p.1) (unrankPTOP p.1.numVars p.2))
            (matOfRaw p.1))) encIn encBits :=
    computableInPolyTime_threeConsClosureMat.comp
      (hn.prod (computableInPolyTime_composePOMat.comp ((hn.prod hcls).prod hM0)))
  refine ComputableInPolyTime.allWithInput (ComputableInPolyTime.unary_range' hn) ?_
  refine ComputableInPolyTime.allWithInput
    (ComputableInPolyTime.unary_range' (hn.comp (by fun_prop))) ?_
  let enc2 := encPair (encPair encIn encUnary) encUnary
  refine ComputableInPolyTime.anyWithInput
    (ComputableInPolyTime.const (encIn := enc2) (encOut := encList encUnary) allRelIdxs) ?_
  let encT := encPair enc2 encUnary
  have tn : ComputableInPolyTime (fun t => t.1.1.1.1.numVars) encT encUnary :=
    hn.comp (by fun_prop)
  have tM : ComputableInPolyTime
      (fun t => threeConsClosureMat t.1.1.1.1.numVars
        (composePOMat t.1.1.1.1.numVars
          (rTotalMat t.1.1.1.1.numVars (matOfRaw t.1.1.1.1)
            (unrankPTOP t.1.1.1.1.numVars t.1.1.1.2))
          (matOfRaw t.1.1.1.1))) encT encBits :=
    hM.comp (by fun_prop)
  have ti : ComputableInPolyTime (fun t => t.1.1.2) encT encUnary := by fun_prop
  have tj : ComputableInPolyTime (fun t => t.1.2) encT encUnary := by fun_prop
  have tr : ComputableInPolyTime (fun t => t.2) encT encUnary := by fun_prop
  exact computableInPolyTime_matGet tn tM ti tj tr

private theorem toMultiRelNet_symm (I : RawPotInstance) (x y : Fin I.numVars) (r : PotRel) :
    r.inv ∈ I.toMultiRelNet y x ↔ r ∈ I.toMultiRelNet x y := by
  simp only [RawPotInstance.mem_toMultiRelNet_iff, PotRel.inv_inv]
  constructor <;> (intro h rc hrc; exact ⟨(h rc hrc).2, (h rc hrc).1⟩)

/-- Exact soundness and completeness of `checkPtopIdx`: `I ∈ PotLang` iff some PTOP index
`r < numPTOPs I.numVars` passes `checkPtopIdx`. -/
public theorem potLang_iff_exists_checkPtopIdx (I : RawPotInstance) :
    I ∈ PotLang ↔ ∃ r < numPTOPs I.numVars, checkPtopIdx (I, r) = true := by
  rw [← I.isConsistentMultiRelNet_iff_mem_potLang,
    isConsistentMultiRelNet_iff_exists_ptop_rTotal I.toMultiRelNet (toMultiRelNet_symm I)]
  have hcheck_iff : ∀ r : ℕ,
      checkPtopIdx (I, r) = true ↔
        let P₀ := poOfLayer fun i : Fin I.numVars => (unrankPTOP I.numVars r).getD i.val 0
        IsConsistentMultiRelNet
          (composePO (rTotal P₀ (isPTOP_unrankPTOP I.numVars r).1 I.toMultiRelNet)
            I.toMultiRelNet) := by
    intro r
    set n := I.numVars
    set M₀ := matOfRaw I
    set cls := rTotalMat n M₀ (unrankPTOP n r)
    set P₀ := poOfLayer fun i : Fin n => (unrankPTOP n r).getD i.val 0
    have hTOP₀ : IsTOP P₀ := (isPTOP_unrankPTOP n r).1
    have hcls_eq : poOfLayer (fun i : Fin n => cls.getD i.val 0) =
        rTotal P₀ hTOP₀ I.toMultiRelNet := by
      rw [← matToMrn_matOfRaw I]
      exact poOfLayer_rTotalMat_eq M₀ (unrankPTOP n r) hTOP₀
    have htot := rTotal_isTotal P₀ hTOP₀ I.toMultiRelNet
    have hdist : ∀ u v : Fin n, u ≠ v → cls.getD u.val 0 ≠ cls.getD v.val 0 := by
      intro u v huv heq
      apply htot u v
      rw [← hcls_eq, inducedRel_poOfLayer]
      simp only [huv, ↓reduceIte, heq, lt_self_iff_false]
    let : DecidableRel (poOfLayer fun i : Fin n => cls.getD i.val 0).le := Classical.decRel _
    let T : LinearOrder (Fin n) :=
      { poOfLayer (fun i : Fin n => cls.getD i.val 0) with
        le_total := fun u v => by
          by_cases h : u = v
          · exact Or.inl (Or.inl h)
          · rcases lt_or_gt_of_ne (hdist u v h) with hlt | hgt
            · exact Or.inl (Or.inr hlt)
            · exact Or.inr (Or.inr hgt)
        min := fun a b => if (poOfLayer fun i : Fin n => cls.getD i.val 0).le a b then a else b
        max := fun a b => if (poOfLayer fun i : Fin n => cls.getD i.val 0).le a b then b else a
        min_def := fun _ _ => rfl
        max_def := fun _ _ => rfl
        compare := fun a b =>
          if (poOfLayer fun i : Fin n => cls.getD i.val 0).le a b then
            if (poOfLayer fun i : Fin n => cls.getD i.val 0).le b a then .eq else .lt
          else .gt
        compare_eq_compareOfLessAndEq := fun a b => by
          dsimp only [compareOfLessAndEq]
          set P := poOfLayer fun i : Fin n => cls.getD i.val 0
          by_cases hab : P.le a b <;> by_cases hba : P.le b a
          · have heq := P.le_antisymm a b hab hba; subst heq; simp only [hab, ↓reduceIte, lt_irrefl]
          · have hlt : P.lt a b := (P.lt_iff_le_not_ge a b).mpr ⟨hab, hba⟩
            simp only [hab, hba, hlt, ↓reduceIte]
          · have hne : a ≠ b := fun h => hab (h ▸ P.le_refl a)
            have hnlt : ¬ P.lt a b := fun h => hab h.le
            simp only [hab, hne, hnlt, ↓reduceIte]
          · have htot' : P.le a b ∨ P.le b a := by
              by_cases h : a = b
              · exact Or.inl (Or.inl h)
              · rcases lt_or_gt_of_ne (hdist a b h) with hlt | hgt
                · exact Or.inl (Or.inr hlt)
                · exact Or.inr (Or.inr hgt)
            exact absurd htot' (by simp [hab, hba])
        toDecidableLE := inferInstance }
    have hT_eq : T.toPartialOrder = rTotal P₀ hTOP₀ I.toMultiRelNet := hcls_eq
    have hM_eq : matToMrn n (composePOMat n cls M₀) =
        composePO T.toPartialOrder I.toMultiRelNet := by
      rw [matToMrn_composePOMat, matToMrn_matOfRaw]
      rfl
    change checkPtopIdx (I, r) = true ↔
      IsConsistentMultiRelNet (composePO (rTotal P₀ hTOP₀ I.toMultiRelNet) I.toMultiRelNet)
    rw [← hT_eq, ← hM_eq, isConsistent_composePO_total_iff_threeConsClosureMat T
      (composePOMat n cls M₀) (by rw [hM_eq, composePO_idem])]
    unfold checkPtopIdx
    simp only [List.all_eq_true, List.mem_range, List.any_eq_true, PotRel.mem_allRelIdxs_iff]
    constructor
    · intro hall u v
      obtain ⟨rel, hrel, hget⟩ := hall u.val u.isLt v.val v.isLt
      refine ⟨PotRel.ofIdx rel, ?_⟩
      rw [mem_matToMrn_iff, PotRel.toIdx_ofIdx hrel]
      exact hget
    · intro hne i hi j hj
      obtain ⟨rel, hrel⟩ := hne ⟨i, hi⟩ ⟨j, hj⟩
      rw [mem_matToMrn_iff] at hrel
      exact ⟨rel.toIdx, rel.toIdx_lt_four, hrel⟩
  constructor
  · rintro ⟨P, hTOP, hPTOP, hcons⟩
    obtain ⟨r, hr_lt, hP_eq⟩ := unrankPTOP_surjective P hPTOP
    refine ⟨r, hr_lt, (hcheck_iff r).mpr ?_⟩
    dsimp only
    subst hP_eq
    exact hcons
  · rintro ⟨r, _, hchk⟩
    exact ⟨_, (isPTOP_unrankPTOP I.numVars r).1, isPTOP_unrankPTOP I.numVars r,
      (hcheck_iff r).mp hchk⟩

/-- **Theorem 13 (`thm:potfinal`, exact PTOP-count and polynomial-space form,
`main.tex:804-815`)**: `POT` is decidable in time
`O((n! / 2^(n / 2) + 1) * (L + 1)^e)` and polynomial space `O((L + 1)^e)`. -/
public theorem pot_decidable_in_ptop_time_and_poly_space :
    ∃ e c : ℕ, DecidableInTimeAndSpace PotLang encRawPotInstance
      (fun I => c * ((I.numVars.factorial / 2 ^ (I.numVars / 2) + 1) *
        ((encRawPotInstance I).length + 1) ^ e))
      (fun I => c * ((encRawPotInstance I).length + 1) ^ e) := by
  have hcount : ComputableInPolyTime (fun I : RawPotInstance => numPTOPs I.numVars)
      encRawPotInstance encNat :=
    computableInPolyTime_numPTOPs.comp
      ((by fun_prop : ComputableInPolyTime Prod.fst
          (encPair encUnary (encList encRawConstraint)) encUnary).comp
        (ComputableInPolyTime.of_eq
          (f := fun I : RawPotInstance => (I.numVars, I.constraints)) fun _ => rfl))
  obtain ⟨e, c, h⟩ := decidableInTimeAndSpace_countedSearch hcount computableInPolyTime_checkPtopIdx
  have hset : { I : RawPotInstance | ∃ r < numPTOPs I.numVars, checkPtopIdx (I, r) = true } =
      PotLang := by
    ext I
    exact (potLang_iff_exists_checkPtopIdx I).symm
  rw [hset] at h
  refine ⟨e, c, ?_⟩
  simpa only [numPTOPs_eq_factorial_div_pow] using h

/-- **Theorem 13 (`thm:potfinal`, repaired `0.2602` time bound, `main.tex:804-815`)**:
`POT` is decidable in `O*((0.2602 * n)^n)` time (repairing the paper's `0.2601` constant refuted by
`stirling_02601_counterexample`). -/
public theorem pot_decidable_in_02602_time :
    ∃ e : ℕ, DecidableInTimeO PotLang encRawPotInstance
      (fun I => (((2602 : ℝ) / 10000) * (I.numVars : ℝ)) ^ I.numVars *
        ((encRawPotInstance I).length + 1 : ℝ) ^ e) := by
  obtain ⟨e, c, h⟩ := pot_decidable_in_ptop_time_and_poly_space
  refine ⟨e + 1, 8 * c, _, _, fun I => ?_, h⟩
  have hfac := numPTOPs_le_02602 I.numVars
  rw [numPTOPs_eq_factorial_div_pow] at hfac
  have hn_le : (I.numVars : ℝ) ≤ (encRawPotInstance I).length := by
    exact_mod_cast numVars_le_length_encRawPotInstance I
  have hL1 : (1 : ℝ) ≤ (encRawPotInstance I).length + 1 := by
    have : (0 : ℝ) ≤ (encRawPotInstance I).length := Nat.cast_nonneg _
    linarith
  have hbase_nn : (0 : ℝ) ≤ (((2602 : ℝ) / 10000) * (I.numVars : ℝ)) ^ I.numVars := by positivity
  have hnum_le : ((I.numVars.factorial / 2 ^ (I.numVars / 2) + 1 : ℕ) : ℝ) ≤
      8 * ((encRawPotInstance I).length + 1 : ℝ) *
        (((2602 : ℝ) / 10000) * (I.numVars : ℝ)) ^ I.numVars := by
    have hL_ge : ((I.numVars + 1 : ℕ) : ℝ) ≤ (encRawPotInstance I).length + 1 := by
      push_cast; linarith
    rcases hn : I.numVars with _ | k
    · simp only [hn, Nat.factorial_zero, Nat.zero_div, pow_zero, Nat.div_one, Nat.cast_one,
        Nat.cast_zero, mul_zero, mul_one, Nat.cast_add] at hfac ⊢
      linarith
    · rw [hn] at hfac hL_ge
      have hpos_p : (1 : ℝ) ≤ ((Nat.factorial (k + 1) / 2 ^ ((k + 1) / 2) : ℕ) : ℝ) := by
        exact_mod_cast (by rw [← numPTOPs_eq_factorial_div_pow]; exact numPTOPs_pos (k + 1))
      push_cast at hfac hL_ge ⊢
      have h2 : ((Nat.factorial (k + 1) / 2 ^ ((k + 1) / 2) : ℕ) : ℝ) + 1 ≤
          8 * ((k + 1 : ℝ) + 1) * (((2602 : ℝ) / 10000) * (k + 1 : ℝ)) ^ (k + 1) := by
        have : ((Nat.factorial (k + 1) / 2 ^ ((k + 1) / 2) : ℕ) : ℝ) + 1 ≤
            2 * ((Nat.factorial (k + 1) / 2 ^ ((k + 1) / 2) : ℕ) : ℝ) := by linarith
        nlinarith [hfac]
      have h3 : 8 * ((k + 1 : ℝ) + 1) ≤ 8 * ((encRawPotInstance I).length + 1 : ℝ) := by
        linarith
      nlinarith
  have hpow_step : ((encRawPotInstance I).length + 1 : ℝ) ^ (e + 1) =
      ((encRawPotInstance I).length + 1 : ℝ) * ((encRawPotInstance I).length + 1 : ℝ) ^ e := by
    rw [pow_succ']
  push_cast
  have hc_nn : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have hpe_nn : (0 : ℝ) ≤ ((encRawPotInstance I).length + 1 : ℝ) ^ e := by positivity
  calc (c : ℝ) * ((((I.numVars.factorial / 2 ^ (I.numVars / 2) : ℕ) : ℝ) + 1) *
          ((encRawPotInstance I).length + 1 : ℝ) ^ e)
      = (c : ℝ) * (((I.numVars.factorial / 2 ^ (I.numVars / 2) : ℕ) : ℝ) + 1) *
          ((encRawPotInstance I).length + 1 : ℝ) ^ e := by ring
    _ ≤ (c : ℝ) * (8 * ((encRawPotInstance I).length + 1 : ℝ) *
          (((2602 : ℝ) / 10000) * (I.numVars : ℝ)) ^ I.numVars) *
          ((encRawPotInstance I).length + 1 : ℝ) ^ e := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by exact_mod_cast hnum_le) hc_nn) hpe_nn
    _ = (8 * (c : ℝ)) * ((((2602 : ℝ) / 10000) * (I.numVars : ℝ)) ^ I.numVars *
          ((encRawPotInstance I).length + 1 : ℝ) ^ (e + 1)) := by
        rw [hpow_step]; ring
    _ ≤ (8 * (c : ℝ)) * ((((2602 : ℝ) / 10000) * (I.numVars : ℝ)) ^ I.numVars *
          ((encRawPotInstance I).length + 1 : ℝ) ^ (e + 1)) + 8 * (c : ℝ) := by
        linarith

/-- Concrete unsatisfiable 2-variable POT instance (`x < y` and `x > y`), showing `PotLang` is
non-trivial (paired with `figure1Instance_mem_potLang`). -/
public def unsatPotInstance : RawPotInstance where
  numVars := 2
  constraints :=
    [ ⟨0, 1, true, false, false, false⟩,
      ⟨0, 1, false, true, false, false⟩ ]

/-- Joint non-vacuity and non-triviality witness for `PotLang`: Figure 1 is satisfiable while
`unsatPotInstance` is unsatisfiable. -/
public theorem potLang_nontrivial :
    figure1Instance ∈ PotLang ∧ unsatPotInstance.numVars = 2 ∧ unsatPotInstance ∉ PotLang := by
  refine ⟨figure1Instance_mem_potLang, rfl, ?_⟩
  intro hmem
  obtain ⟨g, _, hgm⟩ := (unsatPotInstance.isConsistentMultiRelNet_iff_mem_potLang).mpr hmem
  let i0 : Fin unsatPotInstance.numVars := ⟨0, by simp [unsatPotInstance]⟩
  let i1 : Fin unsatPotInstance.numVars := ⟨1, by simp [unsatPotInstance]⟩
  have h1 := ((unsatPotInstance.mem_toMultiRelNet_iff i0 i1 (g i0 i1)).mp (hgm i0 i1)
    ⟨0, 1, true, false, false, false⟩ (by simp [unsatPotInstance])).1 ⟨rfl, rfl⟩
  have h2 := ((unsatPotInstance.mem_toMultiRelNet_iff i0 i1 (g i0 i1)).mp (hgm i0 i1)
    ⟨0, 1, false, true, false, false⟩ (by simp [unsatPotInstance])).1 ⟨rfl, rfl⟩
  cases hr : g i0 i1 <;> simp [hr] at h1 h2

end Papers.arxiv_2305_15917
