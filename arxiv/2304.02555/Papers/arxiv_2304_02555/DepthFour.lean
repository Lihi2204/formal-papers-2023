module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mika Göös, Artur Riazanov, Anastasia
   Sofronova, Dmitry Sokolov, "Top-Down Lower Bounds for Depth-Four Circuits", arXiv:2304.02555,
   https://arxiv.org/abs/2304.02555. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.Circuit.Basic
public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Computability.Circuit.Boolean.AltFormula
public import CslibFrontier.Computability.Circuit.Boolean.Unbounded
public import CslibFrontier.Computability.Circuit.Depth
public import CslibFrontier.Foundations.Data.BitString.Parity
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2304_02555.Defs
import CslibFrontier.Foundations.Data.BitString.Support.Equiv
import CslibFrontier.Foundations.Data.BitString.Weight
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2304_02555.BlockUnpred
import Papers.arxiv_2304_02555.Normalize
import Papers.arxiv_2304_02555.Spreadify

/-!
# Top-Down Lower Bounds for Depth-Four Circuits

Formalizes the main theorem (`thm:main`, Section 3, `depth-4.tex:159-161, 279-362`) of *Top-Down
Lower Bounds for Depth-Four Circuits* (`arXiv:2304.02555`, `depth-4.tex`), both for alternating
depth-4 formulas (`AltFormula n 4`) and for arbitrary unbounded fan-in depth-4 DAG circuits
(`Circuit Unbounded.signature n 1` with `depthWith Unbounded.andOrCost ≤ 4` or `depth ≤ 4`).

## Main results

* `Papers.arxiv_2304_02555.depth_four_pi4_parity_lower_bound`: top-down `2^(n^(1/3 - ε))` layer
  fan-in lower bound for `Π₄` formulas computing `parity n`.
* `Papers.arxiv_2304_02555.depth_four_altFormula_parity_lower_bound`: Theorem `thm:main` for
  `AltFormula n 4` with either root operation `.and` or `.or`.
* `Papers.arxiv_2304_02555.depth_four_circuit_parity_lower_bound`: Theorem `thm:main`
  (`depth-4.tex:159-161`) for arbitrary unbounded fan-in DAG circuits of AND/OR depth at most `4`.
* `Papers.arxiv_2304_02555.depth_four_circuit_parity_lower_bound_depth`: corollary for circuits
  of total depth at most `4`.
* `Papers.arxiv_2304_02555.exists_depth_four_circuit_parity`: unconditional non-vacuity witness
  showing that depth-4 circuits computing `parity n` exist for every `n`.
-/

public section

namespace Papers.arxiv_2304_02555

open Finset Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean Cslib.Logic.PL

section TopDownLowerBound

/-- Cardinality of a Hamming ball of radius `d` is at most `(n + 1) ^ d`. -/
private theorem card_hammingBall_le {n : ℕ} (x : BitString n) (d : ℕ) :
    #{y : BitString n | hammingDist x y ≤ d} ≤ (n + 1) ^ d := by
  classical
  have hpart : #{y : BitString n | hammingDist x y ≤ d} =
      ∑ i ∈ range (d + 1), #(hammingSphere x i) := by
    have hdisj : (range (d + 1) : Set ℕ).PairwiseDisjoint (fun i => hammingSphere x i) := by
      intro i _ j _ hij
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro y hi hj
      rw [mem_hammingSphere] at hi hj
      exact hij (hi.symm.trans hj)
    rw [← card_biUnion hdisj]
    congr 1
    ext y
    simp only [mem_filter, mem_univ, true_and, mem_biUnion, mem_range, mem_hammingSphere]
    exact ⟨fun h => ⟨hammingDist x y, by omega, rfl⟩, fun ⟨i, hi, heq⟩ => by omega⟩
  rw [hpart]
  calc ∑ i ∈ range (d + 1), #(hammingSphere x i)
      = ∑ i ∈ range (d + 1), n.choose i := Finset.sum_congr rfl fun i _ => card_hammingSphere x i
    _ ≤ ∑ i ∈ range (d + 1), n ^ i * 1 ^ (d - i) * d.choose i := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hch : n.choose i ≤ n ^ i := Nat.choose_le_pow n i
        have hd1 : 1 ≤ d.choose i := Nat.choose_pos (by have := mem_range.mp hi; omega)
        simp only [one_pow, mul_one]
        exact hch.trans (Nat.le_mul_of_pos_right _ hd1)
    _ = (n + 1) ^ d := (add_pow n 1 d).symm

/-- If a clause `clauseF` rejects a set `Y''` of density `≥ 2^(-q)`, then the set `Q` of distinct
variables appearing in `clauseF` has cardinality `≤ q` (`depth-4.tex:360`). -/
private theorem card_clause_vars_le_of_rejected_density {n q : ℕ}
    (clauseF : AltFormula n 1) (Y'' : Finset (BitString n))
    (hrej : ∀ y ∈ Y'', AltFormula.eval .or clauseF y = false)
    (hden : (2 : ℝ) ^ (-(q : ℝ)) ≤ (#Y'' : ℝ) / (2 : ℝ) ^ n) :
    #(clauseF.toFinset.image Prod.fst) ≤ q := by
  classical
  set Q : Finset (Fin n) := clauseF.toFinset.image Prod.fst
  -- Inject Y'' into (↥Qᶜ → Bool): any two y₁, y₂ ∈ Y'' agree on every variable in Q.
  have hY_le : #Y'' ≤ 2 ^ (n - #Q) := by
    have hinj : #Y'' ≤ Fintype.card (↥Qᶜ → Bool) := by
      rw [← card_univ]
      refine Finset.card_le_card_of_injOn (fun y => Qᶜ.restrict y) (fun _ _ => mem_univ _) ?_
      intro y₁ hy₁ y₂ hy₂ heq
      funext i
      by_cases hiQ : i ∈ Q
      · obtain ⟨l, hl, rfl⟩ := mem_image.mp hiQ
        have hl_mem : l ∈ clauseF := List.mem_toFinset.mp hl
        have h1 : Literal.eval y₁ l = false := by
          have hfalse := hrej y₁ hy₁
          simp only [AltFormula.eval, List.any_eq_false] at hfalse
          exact Bool.eq_false_iff.mpr (fun ht => hfalse l hl_mem ht)
        have h2 : Literal.eval y₂ l = false := by
          have hfalse := hrej y₂ hy₂
          simp only [AltFormula.eval, List.any_eq_false] at hfalse
          exact Bool.eq_false_iff.mpr (fun ht => hfalse l hl_mem ht)
        simp only [Literal.eval] at h1 h2
        cases h1' : y₁ l.1 <;> cases h2' : y₂ l.1 <;> cases hl2 : l.2 <;> simp_all
      · exact congrFun heq ⟨i, mem_compl.mpr hiQ⟩
    have hcard_pi : Fintype.card (↥Qᶜ → Bool) = 2 ^ (n - #Q) := by
      simp [Fintype.card_pi, Fintype.card_fin]
    omega
  have hQ_le_n : #Q ≤ n := by
    have := card_le_univ Q
    simpa using this
  have hmul : (#Y'' : ℝ) * (2 : ℝ) ^ #Q ≤ (2 : ℝ) ^ n := by
    have hnat : #Y'' * 2 ^ #Q ≤ 2 ^ n := by
      calc #Y'' * 2 ^ #Q ≤ 2 ^ (n - #Q) * 2 ^ #Q := Nat.mul_le_mul_right _ hY_le
        _ = 2 ^ n := by rw [← pow_add, Nat.sub_add_cancel hQ_le_n]
    exact_mod_cast hnat
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have h2q_le : (2 : ℝ) ^ #Q ≤ (2 : ℝ) ^ q := by
    have h1 : (2 : ℝ) ^ (-(q : ℝ)) * (2 : ℝ) ^ n ≤ (#Y'' : ℝ) := (le_div_iff₀ h2n_pos).mp hden
    have h2 : (2 : ℝ) ^ (-(q : ℝ)) * (2 : ℝ) ^ n * (2 : ℝ) ^ #Q ≤ (2 : ℝ) ^ n :=
      (mul_le_mul_of_nonneg_right h1 (by positivity)).trans hmul
    have h3 : (2 : ℝ) ^ (-(q : ℝ)) * (2 : ℝ) ^ #Q ≤ 1 := by
      have : (2 : ℝ) ^ (-(q : ℝ)) * (2 : ℝ) ^ #Q * (2 : ℝ) ^ n ≤ 1 * (2 : ℝ) ^ n := by linarith
      exact le_of_mul_le_mul_right this h2n_pos
    have h4 : (2 : ℝ) ^ (-(q : ℝ)) * (2 : ℝ) ^ (q : ℝ) = 1 := by
      rw [← Real.rpow_add (by norm_num), neg_add_cancel, Real.rpow_zero]
    rw [← Real.rpow_natCast (2 : ℝ) q]
    have h5 := mul_le_mul_of_nonneg_right h3 (show (0 : ℝ) ≤ (2 : ℝ) ^ (q : ℝ) by positivity)
    have hrew : (2 : ℝ) ^ (-(q : ℝ)) * (2 : ℝ) ^ #Q * (2 : ℝ) ^ (q : ℝ) =
        ((2 : ℝ) ^ (-(q : ℝ)) * (2 : ℝ) ^ (q : ℝ)) * (2 : ℝ) ^ #Q := by ring
    rw [hrew, h4, one_mul, one_mul] at h5
    exact h5
  have hnat : 2 ^ #Q ≤ 2 ^ q := by exact_mod_cast h2q_le
  exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hnat

/-- Helper: if `n ≥ 512` and `(2 * B ^ (1 / α)) ^ 3 ≤ n` with `B ≥ 1`, `α > 0`, then
`B ≤ (⌊n^(1/3)⌋₊ : ℝ) ^ α`. -/
private theorem rpow_ge_of_floor_cbrt' {n : ℕ} (hn : 512 ≤ n) {B α : ℝ} (hB : 1 ≤ B) (hα : 0 < α)
    (hnB : (2 * B ^ (1 / α)) ^ (3 : ℕ) ≤ (n : ℝ)) :
    B ≤ ((⌊(n : ℝ) ^ ((1 : ℝ) / 3)⌋₊ : ℕ) : ℝ) ^ α := by
  have hbase_nn : 0 ≤ 2 * B ^ (1 / α) := by positivity
  have hcbrt : 2 * B ^ (1 / α) ≤ (n : ℝ) ^ ((1 : ℝ) / 3) := by
    have h1 := Real.rpow_le_rpow (by positivity) hnB (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rw [← Real.rpow_natCast, ← Real.rpow_mul hbase_nn] at h1
    norm_num at h1
    simpa [one_div] using h1
  have hn8 : (8 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 3) := by
    have h1 : (8 : ℝ) ^ (3 : ℕ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at h2
    norm_num at h2
    exact h2
  have hm8 : 8 ≤ ⌊(n : ℝ) ^ ((1 : ℝ) / 3)⌋₊ := Nat.le_floor hn8
  have hm_half : (n : ℝ) ^ ((1 : ℝ) / 3) / 2 ≤ ((⌊(n : ℝ) ^ ((1 : ℝ) / 3)⌋₊ : ℕ) : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((n : ℝ) ^ ((1 : ℝ) / 3))
    have hm8_r : (8 : ℝ) ≤ ((⌊(n : ℝ) ^ ((1 : ℝ) / 3)⌋₊ : ℕ) : ℝ) := by exact_mod_cast hm8
    linarith
  have hm_ge : B ^ (1 / α) ≤ ((⌊(n : ℝ) ^ ((1 : ℝ) / 3)⌋₊ : ℕ) : ℝ) := by linarith
  have hpow := Real.rpow_le_rpow (by positivity) hm_ge hα.le
  rw [← Real.rpow_mul (by linarith : 0 ≤ B), one_div_mul_cancel hα.ne', Real.rpow_one] at hpow
  exact hpow

/-- Elementary bound: for `c > 0` and `x ≥ 1`, `log₂(x + 1) ≤ (2 / c) * x ^ c + 2`. -/
private theorem logb_add_one_le_rpow {x c : ℝ} (hx : 1 ≤ x) (hc : 0 < c) :
    Real.logb 2 (x + 1) ≤ (2 / c) * x ^ c + 2 := by
  have hxpos : 0 < x := by linarith
  have h1 : Real.log (x + 1) ≤ Real.log (2 * x) :=
    Real.log_le_log (by linarith) (by linarith)
  have h2 : Real.log (2 * x) = Real.log 2 + Real.log x := Real.log_mul (by norm_num) hxpos.ne'
  have h3 : Real.log x ≤ x ^ c / c := by
    have hl := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hxpos c)
    rw [Real.log_rpow hxpos] at hl
    rw [le_div_iff₀ hc]
    linarith
  have hlog2_ge : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)
    rw [one_div, Real.log_inv] at h
    linarith
  rw [Real.logb, div_le_iff₀ (Real.log_pos (by norm_num))]
  have h4 : Real.log (x + 1) ≤ Real.log 2 + x ^ c / c := by linarith
  have h5 : x ^ c / c ≤ (2 / c) * x ^ c * Real.log 2 := by
    have : x ^ c / c = ((1 : ℝ) / 2) * ((2 / c) * x ^ c) := by ring
    nlinarith [show 0 ≤ (2 / c) * x ^ c by positivity]
  nlinarith

/-- Third and Final Steps of the top-down depth-4 parity lower bound (`depth-4.tex:319-362`):
given a CNF `cnfF` of length `≤ k` accepting a dense set `X` (where every `x ∈ X` has
`translateFamily Y x` being `(r, 1/4)`-satisfying) and rejecting `Y`, derive a contradiction via
block unpredictability (`thm:unpred`). -/
private theorem pi4_step3_contradiction {n m k r d : ℕ} {β c₁ : ℝ}
    (hβ_pos : 0 < β) (hβ_le : β ≤ (1 : ℝ) / 6) (hc₁_def : c₁ = β / 32)
    (hm8 : 8 ≤ m) (hm3_le_n : (m : ℝ) ^ (3 : ℕ) ≤ (n : ℝ))
    (hm112 : (112 : ℝ) ^ (6 : ℕ) ≤ (m : ℝ) ^ (β / 16))
    (hm_ge16 : ∀ {a : ℝ}, c₁ ≤ a → (16 : ℝ) ≤ (m : ℝ) ^ a)
    (hlogn1_le : Real.logb 2 ((n : ℝ) + 1) ≤ (1 : ℝ) / 4 * (m : ℝ) ^ (β / 16))
    (hk_pos : (0 : ℝ) < (k : ℝ))
    (hk_lt_m : (k : ℝ) < (2 : ℝ) ^ ((m : ℝ) ^ (1 - β)))
    (hr_def : r = ⌊(m : ℝ) ^ (1 + β / 16)⌋₊)
    (hd_def : d = ⌊(m : ℝ) ^ (1 - β / 2)⌋₊)
    (cnfF : AltFormula n 2) (hcnf_len : cnfF.length ≤ k)
    (X Y : Finset (BitString n)) (hX_ne : X.Nonempty)
    (hX_sat : ∀ x ∈ X, IsSatisfyingCount r (1 / 4) (translateFamily Y x))
    (hcnf_acc_X : ∀ x ∈ X, AltFormula.eval .and cnfF x = true)
    (hcnf_rej_Y : ∀ y ∈ Y, AltFormula.eval .and cnfF y = false)
    (hX_den_raw : 1 / (4 * (k : ℝ) ^ 2 * ((n : ℝ) + 1) ^ d) ≤ (#X : ℝ) / (2 : ℝ) ^ n) :
    False := by
  classical
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
  have hm_mono : ∀ {a b : ℝ}, a ≤ b → (m : ℝ) ^ a ≤ (m : ℝ) ^ b := fun h =>
    Real.rpow_le_rpow_of_exponent_le hm1 h
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (by positivity) hm3_le_n
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  set k' : ℝ := (m : ℝ) ^ (1 - β / 4)
  set q : ℕ := ⌊(m : ℝ) ^ (1 + β / 8)⌋₊
  have hk'_ge1 : 1 ≤ k' := Real.one_le_rpow hm1 (by linarith)
  have hX_den_k' : (2 : ℝ) ^ (-k') ≤ (#X : ℝ) / (2 : ℝ) ^ n := by
    have hprod_le : 4 * (k : ℝ) ^ 2 * ((n : ℝ) + 1) ^ d ≤ (2 : ℝ) ^ k' := by
      have hnd : ((n : ℝ) + 1) ^ d ≤ (2 : ℝ) ^ ((d : ℝ) * Real.logb 2 ((n : ℝ) + 1)) := by
        rw [mul_comm, Real.rpow_mul (by norm_num),
          Real.rpow_logb (by norm_num) (by norm_num) (by linarith), Real.rpow_natCast]
      have hd_le : (d : ℝ) ≤ (m : ℝ) ^ (1 - β / 2) := hd_def ▸ Nat.floor_le (by positivity)
      have hdlog : (d : ℝ) * Real.logb 2 ((n : ℝ) + 1) ≤ (1 : ℝ) / 4 * k' := by
        have h1 : (d : ℝ) * Real.logb 2 ((n : ℝ) + 1) ≤
            (m : ℝ) ^ (1 - β / 2) * ((1 : ℝ) / 4 * (m : ℝ) ^ (β / 16)) :=
          mul_le_mul hd_le hlogn1_le (Real.logb_nonneg (by norm_num) (by linarith)) (by positivity)
        have h2 : (m : ℝ) ^ (1 - β / 2) * (m : ℝ) ^ (β / 16) ≤ k' := by
          rw [← Real.rpow_add hm_pos]
          exact hm_mono (by linarith)
        linarith
      have h4k2 : 4 * (k : ℝ) ^ 2 ≤ (2 : ℝ) ^ (2 + 2 * (m : ℝ) ^ (1 - β)) := by
        have hsq : (k : ℝ) ^ 2 ≤ ((2 : ℝ) ^ ((m : ℝ) ^ (1 - β))) ^ (2 : ℕ) :=
          pow_le_pow_left₀ hk_pos.le hk_lt_m.le 2
        rw [← Real.rpow_natCast ((2 : ℝ) ^ ((m : ℝ) ^ (1 - β))),
          ← Real.rpow_mul (by norm_num)] at hsq
        have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
        calc 4 * (k : ℝ) ^ 2
            ≤ (2 : ℝ) ^ (2 : ℝ) * (2 : ℝ) ^ ((m : ℝ) ^ (1 - β) * 2) := by
              rw [← h4]; exact mul_le_mul_of_nonneg_left hsq (by norm_num)
          _ = (2 : ℝ) ^ (2 + 2 * (m : ℝ) ^ (1 - β)) := by
              rw [← Real.rpow_add (by norm_num)]; congr 1; ring
      have hexp_sum : 2 + 2 * (m : ℝ) ^ (1 - β) + (1 : ℝ) / 4 * k' ≤ k' := by
        have h16 : (16 : ℝ) ≤ (m : ℝ) ^ (3 * β / 4) := hm_ge16 (by linarith)
        have h16' : (16 : ℝ) ≤ k' := hm_ge16 (by linarith)
        have hmul : (m : ℝ) ^ (1 - β) * (m : ℝ) ^ (3 * β / 4) = k' := by
          rw [← Real.rpow_add hm_pos]; congr 1; ring
        have : (m : ℝ) ^ (1 - β) * 16 ≤ k' := by
          calc (m : ℝ) ^ (1 - β) * 16 ≤ (m : ℝ) ^ (1 - β) * (m : ℝ) ^ (3 * β / 4) :=
                mul_le_mul_of_nonneg_left h16 (by positivity)
            _ = k' := hmul
        linarith
      calc 4 * (k : ℝ) ^ 2 * ((n : ℝ) + 1) ^ d
          ≤ (2 : ℝ) ^ (2 + 2 * (m : ℝ) ^ (1 - β)) *
              (2 : ℝ) ^ ((d : ℝ) * Real.logb 2 ((n : ℝ) + 1)) :=
            mul_le_mul h4k2 hnd (by positivity) (by positivity)
        _ = (2 : ℝ) ^ (2 + 2 * (m : ℝ) ^ (1 - β) + (d : ℝ) * Real.logb 2 ((n : ℝ) + 1)) :=
            (Real.rpow_add (by norm_num) _ _).symm
        _ ≤ (2 : ℝ) ^ k' := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hinv : (2 : ℝ) ^ (-k') ≤ 1 / (4 * (k : ℝ) ^ 2 * ((n : ℝ) + 1) ^ d) := by
      rw [Real.rpow_neg (by norm_num), one_div]
      exact (inv_le_inv₀ (by positivity) (by positivity)).mpr hprod_le
    linarith
  have hr1 : 1 ≤ r := by
    rw [hr_def]
    refine Nat.le_floor ?_
    rw [Nat.cast_one]
    exact hm1.trans (by simpa using hm_mono (show (1 : ℝ) ≤ 1 + β / 16 by linarith))
  have hrn : r ≤ n := by
    have hle : (r : ℝ) ≤ (n : ℝ) := by
      calc (r : ℝ) ≤ (m : ℝ) ^ (1 + β / 16) := hr_def ▸ Nat.floor_le (by positivity)
        _ ≤ (m : ℝ) ^ (3 : ℝ) := hm_mono (by linarith)
        _ = (m : ℝ) ^ (3 : ℕ) := Real.rpow_natCast _ 3
        _ ≤ (n : ℝ) := hm3_le_n
    exact_mod_cast hle
  have hq1 : 1 ≤ q := by
    refine Nat.le_floor ?_
    rw [Nat.cast_one]
    exact hm1.trans (by simpa using hm_mono (show (1 : ℝ) ≤ 1 + β / 8 by linarith))
  have hunpred := block_unpredictability hr1 hrn hq1 X hX_ne (Or.inr hk'_ge1) hX_den_k'
  have hunpred_18 :
      (#{p ∈ X ×ˢ ((univ : Finset (Fin n)).powersetCard r) | HasBlockCertificate X p.2 q p.1} : ℝ) /
        ((#X : ℝ) * (n.choose r : ℝ)) ≤ 1 / 8 := by
    have hkqr_le : k' * (q : ℝ) * (r : ℝ) / (n : ℝ) ≤ ((1 : ℝ) / 112) ^ (6 : ℕ) := by
      have hnum : k' * (q : ℝ) * (r : ℝ) ≤ (m : ℝ) ^ (3 - β / 16) := by
        have hq_le : (q : ℝ) ≤ (m : ℝ) ^ (1 + β / 8) := Nat.floor_le (by positivity)
        have hr_le : (r : ℝ) ≤ (m : ℝ) ^ (1 + β / 16) := hr_def ▸ Nat.floor_le (by positivity)
        calc k' * (q : ℝ) * (r : ℝ)
            ≤ k' * (m : ℝ) ^ (1 + β / 8) * (m : ℝ) ^ (1 + β / 16) := by gcongr
          _ = (m : ℝ) ^ (3 - β / 16) := by
              simp only [k']
              rw [← Real.rpow_add hm_pos, ← Real.rpow_add hm_pos]
              congr 1; ring
      have hdiv : k' * (q : ℝ) * (r : ℝ) / (n : ℝ) ≤ ((m : ℝ) ^ (β / 16))⁻¹ := by
        calc k' * (q : ℝ) * (r : ℝ) / (n : ℝ)
            ≤ (m : ℝ) ^ (3 - β / 16) / (m : ℝ) ^ (3 : ℕ) :=
              div_le_div₀ (by positivity) hnum (by positivity) hm3_le_n
          _ = (m : ℝ) ^ (-(β / 16)) := by
              rw [← Real.rpow_natCast (m : ℝ) 3, ← Real.rpow_sub hm_pos]; congr 1; ring
          _ = ((m : ℝ) ^ (β / 16))⁻¹ := Real.rpow_neg hm_pos.le _
      have hinv : ((m : ℝ) ^ (β / 16))⁻¹ ≤ ((1 : ℝ) / 112) ^ (6 : ℕ) := by
        rw [one_div, inv_pow]
        exact (inv_le_inv₀ (by positivity) (by positivity)).mpr hm112
      linarith
    have hrpow : (k' * (q : ℝ) * (r : ℝ) / (n : ℝ)) ^ ((1 : ℝ) / 6) ≤ 1 / 112 := by
      have h1 := Real.rpow_le_rpow (by positivity) hkqr_le (by norm_num : (0 : ℝ) ≤ 1 / 6)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at h1
      norm_num at h1
      exact h1
    linarith
  set X' : Finset (BitString n) := X.filter fun x =>
    (#((univ.powersetCard r).filter fun R => HasBlockCertificate X R q x) : ℝ) /
      (n.choose r : ℝ) ≤ 1 / 4
  have hX'_card : (#X : ℝ) / 2 ≤ (#X' : ℝ) := by
    have hnr_pos : (0 : ℝ) < (n.choose r : ℝ) := by exact_mod_cast Nat.choose_pos hrn
    have hX_pos : (0 : ℝ) < (#X : ℝ) := by exact_mod_cast card_pos.mpr hX_ne
    have hsum_eq :
        (#{p ∈ X ×ˢ ((univ : Finset (Fin n)).powersetCard r) | HasBlockCertificate X p.2 q p.1} :
          ℝ) =
        ∑ x ∈ X, (#((univ.powersetCard r).filter fun R => HasBlockCertificate X R q x) : ℝ) := by
      have hnat : #{p ∈ X ×ˢ ((univ : Finset (Fin n)).powersetCard r) |
          HasBlockCertificate X p.2 q p.1} =
          ∑ x ∈ X, #((univ.powersetCard r).filter fun R => HasBlockCertificate X R q x) := by
        simp only [Finset.card_filter, Finset.sum_product]
      exact_mod_cast hnat
    have hbad_bound :
        (#(X.filter fun x => ¬((#((univ.powersetCard r).filter fun R =>
          HasBlockCertificate X R q x) : ℝ) / (n.choose r : ℝ) ≤ 1 / 4)) : ℝ) *
          ((1 : ℝ) / 4 * (n.choose r : ℝ)) ≤
        ∑ x ∈ X, (#((univ.powersetCard r).filter fun R => HasBlockCertificate X R q x) : ℝ) := by
      calc (#(X.filter fun x => ¬((#((univ.powersetCard r).filter fun R =>
            HasBlockCertificate X R q x) : ℝ) / (n.choose r : ℝ) ≤ 1 / 4)) : ℝ) *
            ((1 : ℝ) / 4 * (n.choose r : ℝ))
          = ∑ _x ∈ X.filter fun x => ¬((#((univ.powersetCard r).filter fun R =>
              HasBlockCertificate X R q x) : ℝ) / (n.choose r : ℝ) ≤ 1 / 4),
              ((1 : ℝ) / 4 * (n.choose r : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ x ∈ X.filter fun x => ¬((#((univ.powersetCard r).filter fun R =>
              HasBlockCertificate X R q x) : ℝ) / (n.choose r : ℝ) ≤ 1 / 4),
              (#((univ.powersetCard r).filter fun R => HasBlockCertificate X R q x) : ℝ) := by
            refine Finset.sum_le_sum fun x hx => ?_
            have hgt : (1 : ℝ) / 4 < (#((univ.powersetCard r).filter fun R =>
                HasBlockCertificate X R q x) : ℝ) / (n.choose r : ℝ) :=
              not_le.mp (mem_filter.mp hx).2
            exact ((lt_div_iff₀ hnr_pos).mp hgt).le
        _ ≤ ∑ x ∈ X, (#((univ.powersetCard r).filter fun R => HasBlockCertificate X R q x) : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
              fun _ _ _ => Nat.cast_nonneg _
    have hsum_le : ∑ x ∈ X, (#((univ.powersetCard r).filter fun R =>
        HasBlockCertificate X R q x) : ℝ) ≤ (1 : ℝ) / 8 * ((#X : ℝ) * (n.choose r : ℝ)) := by
      rw [← hsum_eq]
      exact (div_le_iff₀ (by positivity)).mp hunpred_18
    have hbad_le : (#(X.filter fun x => ¬((#((univ.powersetCard r).filter fun R =>
        HasBlockCertificate X R q x) : ℝ) / (n.choose r : ℝ) ≤ 1 / 4)) : ℝ) ≤ (#X : ℝ) / 2 := by
      have : (#(X.filter fun x => ¬((#((univ.powersetCard r).filter fun R =>
          HasBlockCertificate X R q x) : ℝ) / (n.choose r : ℝ) ≤ 1 / 4)) : ℝ) *
          ((1 : ℝ) / 4 * (n.choose r : ℝ)) ≤
          ((#X : ℝ) / 2) * ((1 : ℝ) / 4 * (n.choose r : ℝ)) := by linarith
      exact le_of_mul_le_mul_right this (by positivity)
    have hadd : (#X' : ℝ) + (#(X.filter fun x => ¬((#((univ.powersetCard r).filter fun R =>
        HasBlockCertificate X R q x) : ℝ) / (n.choose r : ℝ) ≤ 1 / 4)) : ℝ) = (#X : ℝ) := by
      exact_mod_cast Finset.card_filter_add_card_filter_not (s := X)
        (p := fun x => (#((univ.powersetCard r).filter fun R =>
          HasBlockCertificate X R q x) : ℝ) / (n.choose r : ℝ) ≤ 1 / 4)
    linarith
  have hgood_pair : ∀ x ∈ X', ∃ (R : Finset (Fin n)) (y : BitString n),
      #R = r ∧ y ∈ Y ∧ ¬HasBlockCertificate X R q x ∧ ∀ i, i ∉ R → y i = x i := by
    intro x hx
    have hxX : x ∈ X := (mem_filter.mp hx).1
    have hcert_le : (#((univ.powersetCard r).filter fun R =>
        HasBlockCertificate X R q x) : ℝ) / (n.choose r : ℝ) ≤ 1 / 4 := (mem_filter.mp hx).2
    have hsat := isSatisfyingCount_iff.mp (hX_sat x hxX)
    have hnr_pos : (0 : ℝ) < (n.choose r : ℝ) := by exact_mod_cast Nat.choose_pos hrn
    set S_hit := ((univ : Finset (Fin n)).powersetCard r).filter fun R =>
      ∃ A ∈ translateFamily Y x, A ⊆ R
    set S_cert := ((univ : Finset (Fin n)).powersetCard r).filter fun R =>
      HasBlockCertificate X R q x
    have hdiff_ne : (S_hit \ S_cert).Nonempty := by
      have hhit_ge : (3 : ℝ) / 4 * (n.choose r : ℝ) ≤ (#S_hit : ℝ) := by
        have := (le_div_iff₀ hnr_pos).mp hsat; linarith
      have hcert_le' : (#S_cert : ℝ) ≤ (1 : ℝ) / 4 * (n.choose r : ℝ) :=
        (div_le_iff₀ hnr_pos).mp hcert_le
      have hcard_lt : #S_cert < #S_hit := by
        have : (#S_cert : ℝ) < (#S_hit : ℝ) := by linarith
        exact_mod_cast this
      have hcard_pos : 0 < #(S_hit \ S_cert) := by
        have h1 : #S_hit ≤ #(S_hit \ S_cert) + #S_cert := by
          have := card_sdiff_add_card_inter S_hit S_cert
          have := card_le_card (inter_subset_right (s₁ := S_hit) (s₂ := S_cert))
          omega
        omega
      exact card_pos.mp hcard_pos
    obtain ⟨R, hR⟩ := hdiff_ne
    have hRhit := mem_filter.mp (mem_sdiff.mp hR).1
    have hRnot : ¬HasBlockCertificate X R q x := fun hc =>
      (mem_sdiff.mp hR).2 (mem_filter.mpr ⟨hRhit.1, hc⟩)
    obtain ⟨A, hA, hAR⟩ := hRhit.2
    obtain ⟨y, hyY, rfl⟩ := mem_translateFamily.mp hA
    exact ⟨R, y, (mem_powersetCard.mp hRhit.1).2, hyY, hRnot,
      supportEquiv_add_subset_iff.mp hAR⟩
  choose R_of y_of hR_card hy_mem hR_nocert hy_agree using hgood_pair
  let Y' : Finset (BitString n) := X'.attach.image fun x => y_of x.1 x.2
  have hY'_sub_Y : Y' ⊆ Y := by
    intro y hy
    obtain ⟨⟨x, hx⟩, _, rfl⟩ := mem_image.mp hy
    exact hy_mem x hx
  have hX'_le_Y' : #X' ≤ #Y' * (n + 1) ^ r := by
    have hcov : X' ⊆ Y'.biUnion fun y => univ.filter fun x => hammingDist y x ≤ r := by
      intro x hx
      refine mem_biUnion.mpr ⟨y_of x hx, mem_image.mpr ⟨⟨x, hx⟩, mem_attach _ _, rfl⟩, ?_⟩
      simp only [mem_filter, mem_univ, true_and]
      have hsub : supportEquiv (y_of x hx + x) ⊆ R_of x hx :=
        supportEquiv_add_subset_iff.mpr (hy_agree x hx)
      rw [hammingDist_eq_weight_add, ← card_supportEquiv]
      exact (card_le_card hsub).trans (hR_card x hx).le
    calc #X' ≤ ∑ y ∈ Y', #{x : BitString n | hammingDist y x ≤ r} :=
          (card_le_card hcov).trans card_biUnion_le
      _ ≤ ∑ _y ∈ Y', (n + 1) ^ r := Finset.sum_le_sum fun y _ => card_hammingBall_le y r
      _ = #Y' * (n + 1) ^ r := by rw [Finset.sum_const, smul_eq_mul]
  have hY'_ne : Y'.Nonempty := by
    have hX'_pos : 0 < #X' := by
      have : (0 : ℝ) < (#X : ℝ) / 2 := by
        have : (0 : ℝ) < (#X : ℝ) := by exact_mod_cast card_pos.mpr hX_ne
        linarith
      exact_mod_cast (show (0 : ℝ) < (#X' : ℝ) by linarith)
    by_contra hemp
    have hY'0 : #Y' = 0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hemp)
    rw [hY'0, zero_mul] at hX'_le_Y'
    omega
  have hcnf_ne : cnfF.toFinset.Nonempty := by
    obtain ⟨y, hy⟩ := hY'_ne
    have hfalse : AltFormula.eval .and cnfF y = false := hcnf_rej_Y y (hY'_sub_Y hy)
    simp only [AltFormula.eval, List.all_eq_false] at hfalse
    obtain ⟨clauseF, hC, _⟩ := hfalse
    exact ⟨clauseF, List.mem_toFinset.mpr hC⟩
  obtain ⟨clauseF, hcl_mem, hcl_max⟩ :=
    Finset.exists_max_image cnfF.toFinset
      (fun g => #(Y'.filter fun y => AltFormula.eval .or g y = false)) hcnf_ne
  have hcl_in : clauseF ∈ cnfF := List.mem_toFinset.mp hcl_mem
  set Y'' : Finset (BitString n) := Y'.filter fun y => AltFormula.eval .or clauseF y = false
  have hY'_le_Y'' : #Y' ≤ k * #Y'' := by
    have hcov : Y' ⊆ cnfF.toFinset.biUnion
        (fun g => Y'.filter fun y => AltFormula.eval .or g y = false) := by
      intro y hy
      have hfalse : AltFormula.eval .and cnfF y = false := hcnf_rej_Y y (hY'_sub_Y hy)
      simp only [AltFormula.eval, List.all_eq_false] at hfalse
      obtain ⟨g, hg, hgf⟩ := hfalse
      exact mem_biUnion.mpr ⟨g, List.mem_toFinset.mpr hg,
        mem_filter.mpr ⟨hy, Bool.eq_false_iff.mpr hgf⟩⟩
    calc #Y' ≤ ∑ g ∈ cnfF.toFinset, #(Y'.filter fun y => AltFormula.eval .or g y = false) :=
          (card_le_card hcov).trans card_biUnion_le
      _ ≤ ∑ _g ∈ cnfF.toFinset, #Y'' := Finset.sum_le_sum hcl_max
      _ = #cnfF.toFinset * #Y'' := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ k * #Y'' := Nat.mul_le_mul_right _ ((List.toFinset_card_le cnfF).trans hcnf_len)
  have hY''_den : (2 : ℝ) ^ (-(q : ℝ)) ≤ (#Y'' : ℝ) / (2 : ℝ) ^ n := by
    have hX'_le_Y''r : (#X : ℝ) / 2 ≤ (k : ℝ) * ((n : ℝ) + 1) ^ r * (#Y'' : ℝ) := by
      have h1 : (#X' : ℝ) ≤ (#Y' : ℝ) * ((n : ℝ) + 1) ^ r := by exact_mod_cast hX'_le_Y'
      have h2 : (#Y' : ℝ) ≤ (k : ℝ) * (#Y'' : ℝ) := by exact_mod_cast hY'_le_Y''
      have h3 : (#Y' : ℝ) * ((n : ℝ) + 1) ^ r ≤ (k : ℝ) * (#Y'' : ℝ) * ((n : ℝ) + 1) ^ r :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
      linarith
    have hraw : (2 : ℝ) ^ (-k') / (2 * (k : ℝ) * ((n : ℝ) + 1) ^ r) ≤ (#Y'' : ℝ) / (2 : ℝ) ^ n := by
      have h1 : (2 : ℝ) ^ (-k') / 2 ≤
          ((k : ℝ) * ((n : ℝ) + 1) ^ r) * ((#Y'' : ℝ) / (2 : ℝ) ^ n) := by
        have hdiv := div_le_div_of_nonneg_right hX'_le_Y''r h2n_pos.le
        rw [div_right_comm, mul_div_assoc] at hdiv
        linarith
      rw [div_le_iff₀ (by positivity)]
      have h2 : (2 : ℝ) ^ (-k') / 2 * (2 * (k : ℝ) * ((n : ℝ) + 1) ^ r) =
          (2 : ℝ) ^ (-k') * ((k : ℝ) * ((n : ℝ) + 1) ^ r) := by ring
      have h3 : (2 : ℝ) ^ (-k') ≤
          2 * ((k : ℝ) * ((n : ℝ) + 1) ^ r) * ((#Y'' : ℝ) / (2 : ℝ) ^ n) := by linarith
      linarith
    have hprod_le : (2 : ℝ) ^ k' * (2 * (k : ℝ) * ((n : ℝ) + 1) ^ r) ≤ (2 : ℝ) ^ (q : ℝ) := by
      have hnr : ((n : ℝ) + 1) ^ r ≤ (2 : ℝ) ^ ((r : ℝ) * Real.logb 2 ((n : ℝ) + 1)) := by
        rw [mul_comm, Real.rpow_mul (by norm_num),
          Real.rpow_logb (by norm_num) (by norm_num) (by linarith), Real.rpow_natCast]
      have hr_le : (r : ℝ) ≤ (m : ℝ) ^ (1 + β / 16) := hr_def ▸ Nat.floor_le (by positivity)
      have hrlog : (r : ℝ) * Real.logb 2 ((n : ℝ) + 1) ≤ (1 : ℝ) / 4 * (m : ℝ) ^ (1 + β / 8) := by
        have h1 : (r : ℝ) * Real.logb 2 ((n : ℝ) + 1) ≤
            (m : ℝ) ^ (1 + β / 16) * ((1 : ℝ) / 4 * (m : ℝ) ^ (β / 16)) :=
          mul_le_mul hr_le hlogn1_le (Real.logb_nonneg (by norm_num) (by linarith)) (by positivity)
        have h2 : (m : ℝ) ^ (1 + β / 16) * (m : ℝ) ^ (β / 16) = (m : ℝ) ^ (1 + β / 8) := by
          rw [← Real.rpow_add hm_pos]; congr 1; ring
        linarith
      have hq_ge : (m : ℝ) ^ (1 + β / 8) - 1 ≤ (q : ℝ) := by
        have hlt := Nat.lt_floor_add_one ((m : ℝ) ^ (1 + β / 8))
        linarith
      have hexp : k' + 1 + (m : ℝ) ^ (1 - β) + (1 : ℝ) / 4 * (m : ℝ) ^ (1 + β / 8) ≤ (q : ℝ) := by
        have h16_a : (16 : ℝ) ≤ (m : ℝ) ^ (3 * β / 8) := hm_ge16 (by linarith)
        have h16_b : (16 : ℝ) ≤ (m : ℝ) ^ (1 + β / 8) := hm_ge16 (by linarith)
        have hk'_small : k' * 16 ≤ (m : ℝ) ^ (1 + β / 8) := by
          calc k' * 16 ≤ k' * (m : ℝ) ^ (3 * β / 8) :=
                mul_le_mul_of_nonneg_left h16_a (by positivity)
            _ = (m : ℝ) ^ (1 + β / 8) := by
                simp only [k']; rw [← Real.rpow_add hm_pos]; congr 1; ring
        have hm1b_le_k' : (m : ℝ) ^ (1 - β) ≤ k' := hm_mono (by linarith)
        linarith
      have h2k : 2 * (k : ℝ) ≤ (2 : ℝ) ^ (1 + (m : ℝ) ^ (1 - β)) := by
        calc 2 * (k : ℝ)
            ≤ (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ ((m : ℝ) ^ (1 - β)) := by
              rw [Real.rpow_one]; linarith
          _ = (2 : ℝ) ^ (1 + (m : ℝ) ^ (1 - β)) := (Real.rpow_add (by norm_num) _ _).symm
      calc (2 : ℝ) ^ k' * (2 * (k : ℝ) * ((n : ℝ) + 1) ^ r)
          ≤ (2 : ℝ) ^ k' * ((2 : ℝ) ^ (1 + (m : ℝ) ^ (1 - β)) *
              (2 : ℝ) ^ ((r : ℝ) * Real.logb 2 ((n : ℝ) + 1))) := by
            gcongr
        _ = (2 : ℝ) ^ (k' + 1 + (m : ℝ) ^ (1 - β) + (r : ℝ) * Real.logb 2 ((n : ℝ) + 1)) := by
            rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]; congr 1; ring
        _ ≤ (2 : ℝ) ^ (q : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hstep : (2 : ℝ) ^ (-(q : ℝ)) ≤ (2 : ℝ) ^ (-k') / (2 * (k : ℝ) * ((n : ℝ) + 1) ^ r) := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_neg (by norm_num), div_eq_mul_inv,
        ← mul_inv, mul_comm ((2 : ℝ) ^ k')]
      exact (inv_le_inv₀ (by positivity) (by positivity)).mpr
        (by simpa [mul_comm] using hprod_le)
    linarith
  have hQ_le : #(clauseF.toFinset.image Prod.fst) ≤ q :=
    card_clause_vars_le_of_rejected_density clauseF Y'' (fun y hy => (mem_filter.mp hy).2) hY''_den
  have hY''_ne : Y''.Nonempty := by
    have hpos : (0 : ℝ) < (#Y'' : ℝ) / (2 : ℝ) ^ n :=
      lt_of_lt_of_le (by positivity) hY''_den
    have : (0 : ℝ) < (#Y'' : ℝ) := (div_pos_iff_of_pos_right h2n_pos).mp hpos
    exact card_pos.mp (by exact_mod_cast this)
  obtain ⟨y, hy''⟩ := hY''_ne
  have hy'_mem : y ∈ Y' := (mem_filter.mp hy'').1
  have hy_false : AltFormula.eval .or clauseF y = false := (mem_filter.mp hy'').2
  obtain ⟨⟨x, hx'⟩, _, rfl⟩ := mem_image.mp hy'_mem
  obtain ⟨x', hx'X, hagree⟩ := exists_eq_on_of_not_hasBlockCertificate
    (hR_nocert x hx') hQ_le (hy_agree x hx')
  have hx'_true : AltFormula.eval .or clauseF x' = true := by
    have htrue := hcnf_acc_X x' hx'X
    simp only [AltFormula.eval, List.all_eq_true] at htrue
    exact htrue clauseF hcl_in
  have hx'_eq_y : AltFormula.eval .or clauseF x' = AltFormula.eval .or clauseF (y_of x hx') := by
    rw [Bool.eq_iff_iff]
    simp only [AltFormula.eval, List.any_eq_true]
    refine exists_congr fun l => and_congr_right fun hl => ?_
    have hiQ : l.1 ∈ clauseF.toFinset.image Prod.fst :=
      mem_image.mpr ⟨l, List.mem_toFinset.mpr hl, rfl⟩
    simp only [Literal.eval, hagree l.1 hiQ]
  rw [hx'_eq_y, hy_false] at hx'_true
  exact Bool.noConfusion hx'_true

/-- **Top-Down Lower Bound for `Π₄` Formulas (`thm:main`, Section 3, `depth-4.tex:279-362`)**:
for every `ε > 0`, there exists `N` such that for all `n ≥ N`, every `Π₄` alternating formula
`piF : AltFormula n 4` computing `parity n` has layer fan-in at least `2 ^ (n ^ (1/3 - ε))`. -/
theorem depth_four_pi4_parity_lower_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (k : ℕ) (piF : AltFormula n 4),
      (∀ x, AltFormula.eval .and piF x = parity n x) →
      Pi4FanInAtMost k piF →
      (2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 3 - ε)) ≤ (k : ℝ) := by
  classical
  -- Shrink ε to ε₀ = min ε (1/12) and set β = 2 * ε₀ ∈ (0, 1/6].
  set ε₀ : ℝ := min ε ((1 : ℝ) / 12)
  have hε₀_pos : 0 < ε₀ := lt_min hε (by norm_num)
  have hε₀_le : ε₀ ≤ ε := min_le_left _ _
  have hε₀_le12 : ε₀ ≤ (1 : ℝ) / 12 := min_le_right _ _
  set β : ℝ := 2 * ε₀
  have hβ_pos : 0 < β := by positivity
  have hβ_le : β ≤ (1 : ℝ) / 6 := by linarith
  -- Obtain threshold N_sp from `lem:spreadify` (`spreadify`) with γ = β/2, δ = β/16, η = 1/4.
  obtain ⟨N_sp, hsp_thm⟩ := spreadify (γ := β / 2) (δ := β / 16) (η := 1 / 4)
    (by linarith) (by linarith) (by linarith) (by linarith) (by norm_num) (by norm_num)
  -- Thresholds for asymptotic inequalities on m = ⌊n^(1/3)⌋₊.
  let c₁ : ℝ := β / 32
  have hc₁ : 0 < c₁ := by positivity
  -- Need:
  -- (A) (2*m)^(1 - 3*ε₀) ≤ m^(1 - β)  <=>  2 ≤ m^ε₀ (since 1 - 3*ε₀ = 1 - β - ε₀)
  -- (B) m^(β/2) ≥ 4  (so 4 * 2^(m^(1-β)) ≤ 2^(m^(1-β/2)))
  -- (C) m^(β/16) ≥ 100 * (2 / c₁ + 4)  (beats log₂(n+1) ≤ (2/c₁) m^(3 c₁) + 2!)
  -- (D) m^(β/16) ≥ 112^6  (so 14 * (m^(-β/16))^(1/6) ≤ 1/8)
  let B_big : ℝ := max (112 ^ (6 : ℕ)) (max (100 * (2 / c₁ + 10)) 16)
  have hB_ge1 : 1 ≤ B_big := le_trans (by norm_num) (le_max_right _ _) |>.trans
    (le_max_right _ _)
  let M₁ : ℕ := ⌈(2 * B_big ^ (1 / c₁)) ^ (3 : ℕ)⌉₊
  let N : ℕ := max N_sp (max M₁ 512)
  refine ⟨N, fun n hn k piF hcomp hfan => ?_⟩
  by_contra hlt
  push Not at hlt
  have hn512 : 512 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  set m : ℕ := ⌊(n : ℝ) ^ ((1 : ℝ) / 3)⌋₊
  have hm_c₁ : B_big ≤ (m : ℝ) ^ c₁ :=
    rpow_ge_of_floor_cbrt' hn512 hB_ge1 hc₁
      ((Nat.le_ceil _).trans (by exact_mod_cast (show M₁ ≤ n by omega)))
  have hm8 : 8 ≤ m := by
    have h1 : (8 : ℝ) ^ (3 : ℕ) ≤ (n : ℝ) := by exact_mod_cast hn512
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at h2
    norm_num at h2
    exact Nat.le_floor h2
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
  have hm_le : (m : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 3) := Nat.floor_le (by positivity)
  have hm3_le_n : (m : ℝ) ^ (3 : ℕ) ≤ (n : ℝ) := by
    have h1 := pow_le_pow_left₀ hm_pos.le hm_le 3
    rw [← Real.rpow_natCast ((n : ℝ) ^ ((1 : ℝ) / 3)), ← Real.rpow_mul hn_pos.le] at h1
    norm_num at h1
    exact h1
  have hm_le_n : m ≤ n := by
    have : (m : ℝ) ≤ (n : ℝ) :=
      calc (m : ℝ) = (m : ℝ) ^ (1 : ℕ) := (pow_one _).symm
        _ ≤ (m : ℝ) ^ (3 : ℕ) := pow_le_pow_right₀ hm1 (by norm_num)
        _ ≤ (n : ℝ) := hm3_le_n
    exact_mod_cast this
  have hn_le_2m3 : (n : ℝ) ≤ (2 * (m : ℝ)) ^ (3 : ℕ) := by
    have hhalf : (n : ℝ) ^ ((1 : ℝ) / 3) ≤ 2 * (m : ℝ) := by
      have hlt := Nat.lt_floor_add_one ((n : ℝ) ^ ((1 : ℝ) / 3))
      have hm8_r : (8 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm8
      linarith
    have h1 := pow_le_pow_left₀ (by positivity) hhalf 3
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le] at h1
    norm_num at h1
    exact h1
  -- Bound log₂(n + 1) ≤ (1 / 4) * m^(β / 16) via c₁ = β / 32.
  have hlogn1_le : Real.logb 2 ((n : ℝ) + 1) ≤ (1 : ℝ) / 4 * (m : ℝ) ^ (β / 16) := by
    have h1 := logb_add_one_le_rpow hn1 (c := c₁ / 3) (by positivity)
    have hnc : (n : ℝ) ^ (c₁ / 3) ≤ 2 * (m : ℝ) ^ c₁ := by
      calc (n : ℝ) ^ (c₁ / 3)
          ≤ ((2 * (m : ℝ)) ^ (3 : ℕ)) ^ (c₁ / 3) :=
            Real.rpow_le_rpow hn_pos.le hn_le_2m3 (by positivity)
        _ = (2 * (m : ℝ)) ^ c₁ := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; congr 1; ring
        _ = (2 : ℝ) ^ c₁ * (m : ℝ) ^ c₁ := Real.mul_rpow (by norm_num) hm_pos.le
        _ ≤ 2 * (m : ℝ) ^ c₁ := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have : c₁ ≤ 1 := by simp only [c₁]; linarith
            calc (2 : ℝ) ^ c₁ ≤ (2 : ℝ) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) this
              _ = 2 := Real.rpow_one 2
    have hB2 : 100 * (2 / c₁ + 10) ≤ (m : ℝ) ^ c₁ :=
      (le_trans (le_max_left _ _) (le_max_right _ _)).trans hm_c₁
    have hmc1_ge1 : (1 : ℝ) ≤ (m : ℝ) ^ c₁ := hB_ge1.trans hm_c₁
    have hsq : (m : ℝ) ^ c₁ * (m : ℝ) ^ c₁ = (m : ℝ) ^ (β / 16) := by
      rw [← Real.rpow_add hm_pos]; congr 1; simp only [c₁]; ring
    have hcoeff : 2 / (c₁ / 3) * (2 * (m : ℝ) ^ c₁) + 2 ≤
        (1 : ℝ) / 4 * (100 * (2 / c₁ + 10)) * (m : ℝ) ^ c₁ := by
      have h12 : (12 : ℝ) / c₁ ≤ 50 / c₁ := div_le_div_of_nonneg_right (by norm_num) hc₁.le
      have ha : 2 / (c₁ / 3) * (2 * (m : ℝ) ^ c₁) ≤ (50 / c₁) * (m : ℝ) ^ c₁ := by
        have heq : 2 / (c₁ / 3) * (2 * (m : ℝ) ^ c₁) = (12 / c₁) * (m : ℝ) ^ c₁ := by ring
        rw [heq]; exact mul_le_mul_of_nonneg_right h12 (by positivity)
      have hb : (2 : ℝ) ≤ 250 * (m : ℝ) ^ c₁ := by linarith
      have hexp : (1 : ℝ) / 4 * (100 * (2 / c₁ + 10)) * (m : ℝ) ^ c₁ =
          (50 / c₁) * (m : ℝ) ^ c₁ + 250 * (m : ℝ) ^ c₁ := by ring
      linarith
    have hstep1 : Real.logb 2 ((n : ℝ) + 1) ≤
        (1 : ℝ) / 4 * (100 * (2 / c₁ + 10)) * (m : ℝ) ^ c₁ := by
      have : (2 / (c₁ / 3)) * (n : ℝ) ^ (c₁ / 3) ≤ (2 / (c₁ / 3)) * (2 * (m : ℝ) ^ c₁) :=
        mul_le_mul_of_nonneg_left hnc (by positivity)
      linarith
    calc Real.logb 2 ((n : ℝ) + 1)
        ≤ (1 : ℝ) / 4 * ((100 * (2 / c₁ + 10)) * (m : ℝ) ^ c₁) := by linarith
      _ ≤ (1 : ℝ) / 4 * ((m : ℝ) ^ c₁ * (m : ℝ) ^ c₁) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hB2 (by positivity)) (by norm_num)
      _ = (1 : ℝ) / 4 * (m : ℝ) ^ (β / 16) := by rw [hsq]
  -- Bound k < 2^(m^(1 - β)).
  have hk_lt_m : (k : ℝ) < (2 : ℝ) ^ ((m : ℝ) ^ (1 - β)) := by
    have h1 : (n : ℝ) ^ ((1 : ℝ) / 3 - ε) ≤ (n : ℝ) ^ ((1 : ℝ) / 3 - ε₀) :=
      Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
    have h2 : (n : ℝ) ^ ((1 : ℝ) / 3 - ε₀) ≤ (m : ℝ) ^ (1 - β) := by
      have hm_eps : (2 : ℝ) ≤ (m : ℝ) ^ ε₀ := by
        have h16 : (16 : ℝ) ≤ (m : ℝ) ^ c₁ :=
          (le_trans (le_max_right _ _) (le_max_right _ _)).trans hm_c₁
        have hexp : c₁ ≤ ε₀ := by simp only [c₁, β]; linarith
        have := Real.rpow_le_rpow_of_exponent_le hm1 hexp
        linarith
      calc (n : ℝ) ^ ((1 : ℝ) / 3 - ε₀)
          ≤ ((2 * (m : ℝ)) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3 - ε₀) :=
            Real.rpow_le_rpow hn_pos.le hn_le_2m3 (by linarith)
        _ = (2 * (m : ℝ)) ^ (1 - 3 * ε₀) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; congr 1; ring
        _ = (2 : ℝ) ^ (1 - 3 * ε₀) * (m : ℝ) ^ (1 - 3 * ε₀) :=
            Real.mul_rpow (by norm_num) hm_pos.le
        _ ≤ 2 * (m : ℝ) ^ (1 - 3 * ε₀) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            calc (2 : ℝ) ^ (1 - 3 * ε₀) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
              _ = 2 := Real.rpow_one 2
        _ ≤ (m : ℝ) ^ ε₀ * (m : ℝ) ^ (1 - 3 * ε₀) :=
            mul_le_mul_of_nonneg_right hm_eps (by positivity)
        _ = (m : ℝ) ^ (1 - β) := by rw [← Real.rpow_add hm_pos]; congr 1; simp only [β]; ring
    have h3 : (2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 3 - ε)) ≤ (2 : ℝ) ^ ((m : ℝ) ^ (1 - β)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (h1.trans h2)
    linarith
  have hfan' := pi4FanInAtMost_iff.mp hfan
  -- Helper: powers of m^c₁ are ≥ 16.
  have hm_c₁_ge16 : (16 : ℝ) ≤ (m : ℝ) ^ c₁ :=
    (le_trans (le_max_right _ _) (le_max_right _ _)).trans hm_c₁
  have hm_mono : ∀ {a b : ℝ}, a ≤ b → (m : ℝ) ^ a ≤ (m : ℝ) ^ b := fun hab =>
    Real.rpow_le_rpow_of_exponent_le hm1 hab
  have hm_ge16_of_ge : ∀ {a : ℝ}, c₁ ≤ a → (16 : ℝ) ≤ (m : ℝ) ^ a := fun ha =>
    hm_c₁_ge16.trans (hm_mono ha)
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  -- ==================== FIRST STEP ====================
  -- parity⁻¹(false) has size 2^(n-1) > 0, covered by {sigmaF⁻¹(false) : sigmaF ∈ piF}.
  set P0 : Finset (BitString n) := univ.filter fun x => parity n x = false
  have hP0_card : #P0 = 2 ^ (n - 1) := card_filter_parity_eq_false (by omega)
  have hP0_ne : P0.Nonempty := card_pos.mp (by rw [hP0_card]; positivity)
  have hpiF_ne : piF.toFinset.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hP0_ne
    have hfalse : AltFormula.eval .and piF x₀ = false := by
      rw [hcomp x₀]; exact (mem_filter.mp hx₀).2
    simp only [AltFormula.eval, List.all_eq_false] at hfalse
    obtain ⟨sigmaF, hS, _⟩ := hfalse
    exact ⟨sigmaF, List.mem_toFinset.mpr hS⟩
  obtain ⟨sigmaF, hsigma_mem, hsigma_max⟩ :=
    Finset.exists_max_image piF.toFinset
      (fun g => #(univ.filter fun x => AltFormula.eval .or g x = false)) hpiF_ne
  have hsigma_in : sigmaF ∈ piF := List.mem_toFinset.mp hsigma_mem
  set Y : Finset (BitString n) := univ.filter fun x => AltFormula.eval .or sigmaF x = false
  have hsigma_acc : ∀ x : BitString n, parity n x = true → AltFormula.eval .or sigmaF x = true := by
    intro x hpx
    have htrue : AltFormula.eval .and piF x = true := by rw [hcomp x, hpx]
    simp only [AltFormula.eval, List.all_eq_true] at htrue
    exact htrue sigmaF hsigma_in
  have hk_pos_nat : 1 ≤ k := by
    have : 1 ≤ piF.length := List.length_pos_of_mem hsigma_in
    omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos_nat
  have hY_card : 2 ^ (n - 1) ≤ k * #Y := by
    have hcov : P0 ⊆ piF.toFinset.biUnion
        (fun g => univ.filter fun x => AltFormula.eval .or g x = false) := by
      intro x hx
      have hfalse : AltFormula.eval .and piF x = false := by
        rw [hcomp x]; exact (mem_filter.mp hx).2
      simp only [AltFormula.eval, List.all_eq_false] at hfalse
      obtain ⟨g, hg, hgf⟩ := hfalse
      exact mem_biUnion.mpr ⟨g, List.mem_toFinset.mpr hg,
        mem_filter.mpr ⟨mem_univ x, Bool.eq_false_iff.mpr hgf⟩⟩
    calc 2 ^ (n - 1) = #P0 := hP0_card.symm
      _ ≤ ∑ g ∈ piF.toFinset, #(univ.filter fun x => AltFormula.eval .or g x = false) :=
          (card_le_card hcov).trans card_biUnion_le
      _ ≤ ∑ _g ∈ piF.toFinset, #Y := Finset.sum_le_sum hsigma_max
      _ = #piF.toFinset * #Y := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ k * #Y := Nat.mul_le_mul_right _ ((List.toFinset_card_le piF).trans hfan'.1)
  have hY_den : 1 / (2 * (k : ℝ)) ≤ (#Y : ℝ) / (2 : ℝ) ^ n := by
    have h2n_eq : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
      conv_lhs => rw [show n = n - 1 + 1 by omega, pow_succ, mul_comm]
    have hY_r : (2 : ℝ) ^ (n - 1) ≤ (k : ℝ) * (#Y : ℝ) := by exact_mod_cast hY_card
    rw [div_le_div_iff₀ (by positivity) h2n_pos, one_mul, h2n_eq]
    have h2Y : 2 * (2 : ℝ) ^ (n - 1) ≤ 2 * ((k : ℝ) * (#Y : ℝ)) :=
      mul_le_mul_of_nonneg_left hY_r (by norm_num)
    linarith
  -- ==================== SECOND STEP ====================
  obtain ⟨Z, hZ_card, hZ_dense⟩ := exists_locally_dense_set hm_le_n Y
  have hZ_local_exp : ∀ x ∈ Z, (2 : ℝ) ^ (-((m : ℝ) ^ (1 - β / 2))) ≤
      (#(hammingSphere x m ∩ Y) : ℝ) / (n.choose m : ℝ) := by
    intro x hx
    have h1 : 1 / (4 * (k : ℝ)) ≤ (#(hammingSphere x m ∩ Y) : ℝ) / (n.choose m : ℝ) := by
      have h2 := hZ_dense x hx
      have h3 : 1 / (4 * (k : ℝ)) = (1 / (2 * (k : ℝ))) / 2 := by ring
      linarith
    have h4k_le : 4 * (k : ℝ) ≤ (2 : ℝ) ^ ((m : ℝ) ^ (1 - β / 2)) := by
      have hgap : (m : ℝ) ^ (1 - β) + 2 ≤ (m : ℝ) ^ (1 - β / 2) := by
        have h16 : (16 : ℝ) ≤ (m : ℝ) ^ (β / 2) := hm_ge16_of_ge (by simp only [c₁]; linarith)
        have h1b : (1 : ℝ) ≤ (m : ℝ) ^ (1 - β) := Real.one_le_rpow hm1 (by linarith)
        have hmul : (m : ℝ) ^ (1 - β) * 16 ≤ (m : ℝ) ^ (1 - β / 2) :=
          (mul_le_mul_of_nonneg_left h16 (by positivity)).trans_eq
            (by rw [← Real.rpow_add hm_pos]; congr 1; ring)
        linarith
      calc 4 * (k : ℝ)
          ≤ (2 : ℝ) ^ (2 : ℝ) * (2 : ℝ) ^ ((m : ℝ) ^ (1 - β)) := by
            have : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
            rw [← this]; linarith
        _ = (2 : ℝ) ^ ((m : ℝ) ^ (1 - β) + 2) := by
            rw [← Real.rpow_add (by norm_num)]; congr 1; ring
        _ ≤ (2 : ℝ) ^ ((m : ℝ) ^ (1 - β / 2)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hgap
    have hinv : (2 : ℝ) ^ (-((m : ℝ) ^ (1 - β / 2))) ≤ 1 / (4 * (k : ℝ)) := by
      rw [Real.rpow_neg (by norm_num), one_div]
      exact (inv_le_inv₀ (by positivity) (by positivity)).mpr h4k_le
    linarith
  -- Apply `spreadify` to every x ∈ Z.
  set r : ℕ := ⌊(m : ℝ) ^ (1 + β / 16)⌋₊
  have hr_eq : r = ⌊((m : ℝ) ^ (1 + β / 16) / (n : ℝ)) * (n : ℝ)⌋₊ := by
    simp only [r, div_mul_cancel₀ _ hn_pos.ne']
  have hsp_all : ∀ x ∈ Z, ∃ x' : BitString n,
      parity n x' = true ∧
      (hammingDist x x' : ℝ) ≤ (m : ℝ) ^ (1 - β / 2) ∧
      IsSatisfyingCount r (1 / 4) (translateFamily Y x') := by
    intro x hx
    obtain ⟨x', hpar, hdist, hsat⟩ := hsp_thm n (by omega) x Y (hZ_local_exp x hx)
    rw [isSatisfying_iff, ← hr_eq] at hsat
    exact ⟨x', hpar, hdist, hsat⟩
  choose f_mir hf_par hf_dist hf_sat using hsp_all
  -- Define mirror set M = {f_mir x hx : x ∈ Z}.
  let M : Finset (BitString n) := Z.attach.image fun x => f_mir x.1 x.2
  set d : ℕ := ⌊(m : ℝ) ^ (1 - β / 2)⌋₊
  have hM_props : ∀ x' ∈ M, parity n x' = true ∧
      IsSatisfyingCount r (1 / 4) (translateFamily Y x') := by
    intro x' hx'
    obtain ⟨⟨x, hx⟩, _, rfl⟩ := mem_image.mp hx'
    exact ⟨hf_par x hx, hf_sat x hx⟩
  have hZ_le_M : #Z ≤ #M * (n + 1) ^ d := by
    have hcov : Z ⊆ M.biUnion fun x' => univ.filter fun x => hammingDist x' x ≤ d := by
      intro x hx
      refine mem_biUnion.mpr ⟨f_mir x hx, mem_image.mpr ⟨⟨x, hx⟩, mem_attach _ _, rfl⟩, ?_⟩
      simp only [mem_filter, mem_univ, true_and, hammingDist_comm]
      exact Nat.le_floor (hf_dist x hx)
    calc #Z ≤ ∑ x' ∈ M, #{x : BitString n | hammingDist x' x ≤ d} :=
          (card_le_card hcov).trans card_biUnion_le
      _ ≤ ∑ _x' ∈ M, (n + 1) ^ d := Finset.sum_le_sum fun x' _ => card_hammingBall_le x' d
      _ = #M * (n + 1) ^ d := by rw [Finset.sum_const, smul_eq_mul]
  have hM_ne : M.Nonempty := by
    have hY_pos : 0 < #Y := by
      have : 0 < 2 ^ (n - 1) := by positivity
      by_contra h0; simp [Nat.eq_zero_of_not_pos h0] at hY_card
    have hZ_pos : 0 < #Z := by
      have : (0 : ℝ) < (#Y : ℝ) / 2 := by
        have : (0 : ℝ) < (#Y : ℝ) := by exact_mod_cast hY_pos
        linarith
      exact_mod_cast (show (0 : ℝ) < (#Z : ℝ) by linarith)
    by_contra hemp
    have hM0 : #M = 0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hemp)
    rw [hM0, zero_mul] at hZ_le_M
    omega
  -- Step down sigmaF (`∨ ∘ ∧ ∘ ∨`, length ≤ k) to pick CNF `cnfF ∈ sigmaF`.
  have hsigma_ne : sigmaF.toFinset.Nonempty := by
    obtain ⟨x', hx'⟩ := hM_ne
    have htrue : AltFormula.eval .or sigmaF x' = true := hsigma_acc x' (hM_props x' hx').1
    simp only [AltFormula.eval, List.any_eq_true] at htrue
    obtain ⟨cnfF, hG, _⟩ := htrue
    exact ⟨cnfF, List.mem_toFinset.mpr hG⟩
  obtain ⟨cnfF, hcnf_mem, hcnf_max⟩ :=
    Finset.exists_max_image sigmaF.toFinset
      (fun g => #(M.filter fun x' => AltFormula.eval .and g x' = true)) hsigma_ne
  have hcnf_in : cnfF ∈ sigmaF := List.mem_toFinset.mp hcnf_mem
  set X : Finset (BitString n) := M.filter fun x' => AltFormula.eval .and cnfF x' = true
  have hX_sub_M : X ⊆ M := filter_subset _ M
  have hcnf_acc_X : ∀ x ∈ X, AltFormula.eval .and cnfF x = true := fun x hx => (mem_filter.mp hx).2
  have hcnf_rej_Y : ∀ y ∈ Y, AltFormula.eval .and cnfF y = false := by
    intro y hy
    have hfalse : AltFormula.eval .or sigmaF y = false := (mem_filter.mp hy).2
    simp only [AltFormula.eval, List.any_eq_false] at hfalse
    exact Bool.eq_false_iff.mpr (hfalse cnfF hcnf_in)
  have hM_le_X : #M ≤ k * #X := by
    have hcov : M ⊆ sigmaF.toFinset.biUnion
        (fun g => M.filter fun x' => AltFormula.eval .and g x' = true) := by
      intro x' hx'
      have htrue : AltFormula.eval .or sigmaF x' = true := hsigma_acc x' (hM_props x' hx').1
      simp only [AltFormula.eval, List.any_eq_true] at htrue
      obtain ⟨g, hg, hgt⟩ := htrue
      exact mem_biUnion.mpr ⟨g, List.mem_toFinset.mpr hg, mem_filter.mpr ⟨hx', hgt⟩⟩
    calc #M ≤ ∑ g ∈ sigmaF.toFinset, #(M.filter fun x' => AltFormula.eval .and g x' = true) :=
          (card_le_card hcov).trans card_biUnion_le
      _ ≤ ∑ _g ∈ sigmaF.toFinset, #X := Finset.sum_le_sum hcnf_max
      _ = #sigmaF.toFinset * #X := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ k * #X :=
          Nat.mul_le_mul_right _ ((List.toFinset_card_le sigmaF).trans (hfan'.2 sigmaF hsigma_in).1)
  have hX_den_raw : 1 / (4 * (k : ℝ) ^ 2 * ((n : ℝ) + 1) ^ d) ≤ (#X : ℝ) / (2 : ℝ) ^ n := by
    have hZ_le_Mr : (#Z : ℝ) ≤ (#M : ℝ) * ((n : ℝ) + 1) ^ d := by exact_mod_cast hZ_le_M
    have hM_le_Xr : (#M : ℝ) ≤ (k : ℝ) * (#X : ℝ) := by exact_mod_cast hM_le_X
    have hY_le_X : (#Y : ℝ) ≤ 2 * (k : ℝ) * ((n : ℝ) + 1) ^ d * (#X : ℝ) := by
      have h1 : (#M : ℝ) * ((n : ℝ) + 1) ^ d ≤ (k : ℝ) * (#X : ℝ) * ((n : ℝ) + 1) ^ d :=
        mul_le_mul_of_nonneg_right hM_le_Xr (by positivity)
      have h2 : (#Z : ℝ) ≤ (k : ℝ) * (#X : ℝ) * ((n : ℝ) + 1) ^ d := hZ_le_Mr.trans h1
      have heq : 2 * ((k : ℝ) * (#X : ℝ) * ((n : ℝ) + 1) ^ d) =
          2 * (k : ℝ) * ((n : ℝ) + 1) ^ d * (#X : ℝ) := by ring
      linarith
    have h2 : (1 / (2 * (k : ℝ))) ≤
        (2 * (k : ℝ) * ((n : ℝ) + 1) ^ d) * ((#X : ℝ) / (2 : ℝ) ^ n) := by
      have hdiv := div_le_div_of_nonneg_right hY_le_X h2n_pos.le
      rw [mul_div_assoc] at hdiv
      linarith
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 4 * (k : ℝ) ^ 2 * ((n : ℝ) + 1) ^ d)]
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 2 * (k : ℝ))
    have hl : 2 * (k : ℝ) * (1 / (2 * (k : ℝ))) = 1 := by field_simp [hk_pos.ne']
    have hr : 2 * (k : ℝ) * (2 * (k : ℝ) * ((n : ℝ) + 1) ^ d * ((#X : ℝ) / (2 : ℝ) ^ n)) =
        (#X : ℝ) / (2 : ℝ) ^ n * (4 * (k : ℝ) ^ 2 * ((n : ℝ) + 1) ^ d) := by ring
    linarith
  have hX_ne : X.Nonempty := by
    have hpos : (0 : ℝ) < (#X : ℝ) / (2 : ℝ) ^ n :=
      lt_of_lt_of_le (by positivity) hX_den_raw
    have : (0 : ℝ) < (#X : ℝ) := (div_pos_iff_of_pos_right h2n_pos).mp hpos
    exact card_pos.mp (by exact_mod_cast this)
  -- ==================== THIRD & FINAL STEPS ====================
  have hm112 : (112 : ℝ) ^ (6 : ℕ) ≤ (m : ℝ) ^ (β / 16) :=
    ((le_max_left _ _).trans hm_c₁).trans (hm_mono (by simp only [c₁]; linarith))
  exact pi4_step3_contradiction hβ_pos hβ_le rfl hm8 hm3_le_n hm112 hm_ge16_of_ge hlogn1_le
    hk_pos hk_lt_m rfl rfl cnfF ((hfan'.2 sigmaF hsigma_in).2 cnfF hcnf_in) X Y hX_ne
    (fun x hx => (hM_props x (hX_sub_M hx)).2) hcnf_acc_X hcnf_rej_Y hX_den_raw

/-- **Theorem 1 (`thm:main`, `depth-4.tex:159-161`)** for depth-4 alternating formulas
(`AltFormula n 4`, either root `.and` or `.or`): every depth-4 alternating formula computing
`parity n` has gate size at least `2 ^ (n ^ (1/3 - ε))` for all sufficiently large `n`. -/
theorem depth_four_altFormula_parity_lower_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (op : AltOp) (f : AltFormula n 4),
      (∀ x, AltFormula.eval op f x = parity n x) →
      (2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 3 - ε)) ≤ (AltFormula.size f : ℝ) := by
  obtain ⟨N, hN⟩ := depth_four_pi4_parity_lower_bound hε
  refine ⟨max N 1, fun n hn op f hcomp => ?_⟩
  have hfan : Pi4FanInAtMost (AltFormula.size f) f := pi4FanInAtMost_of_size_le le_rfl
  cases op with
  | and => exact hN n (by omega) (AltFormula.size f) f hcomp hfan
  | or =>
    obtain ⟨piF, hpiF, hpiF_fan⟩ := exists_pi4_of_sigma4_parity (by omega) f hcomp hfan
    exact hN n (by omega) (AltFormula.size f) piF hpiF hpiF_fan

/-- **Theorem 1 (`thm:main`, `depth-4.tex:159-161`)** for arbitrary unbounded fan-in DAG depth-4
circuits: for every `ε > 0`, there exists `N` such that for all `n ≥ N`, any circuit
`C : Circuit Unbounded.signature n 1` of AND/OR depth at most `4` computing `parity n` has size
at least `2 ^ (n ^ (1/3 - ε))`. -/
theorem depth_four_circuit_parity_lower_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (C : Circuit Unbounded.signature n 1),
      C.depthWith Unbounded.andOrCost ≤ 4 →
      C.Computes Unbounded.interpretation (single (parity n)) →
      (2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 3 - ε)) ≤ (C.size : ℝ) := by
  set ε' : ℝ := min (ε / 2) ((1 : ℝ) / 12)
  have hε' : 0 < ε' := lt_min (by positivity) (by norm_num)
  obtain ⟨N₀, hN₀⟩ := depth_four_pi4_parity_lower_bound hε'
  -- For sufficiently large n, 2^(n^(1/3 - ε')) ≥ (2^(n^(1/3 - ε)) + n + 1)^4.
  -- Choose threshold N₁ where n^(ε' ) ≥ 8 and n^(1/3 - ε) ≥ 4 * log₂(n + 1).
  let c : ℝ := min ε' ((1 : ℝ) / 6)
  have hc : 0 < c := lt_min hε' (by norm_num)
  let B : ℝ := max 32 (40 * (2 / c + 4))
  let N₁ : ℕ := ⌈B ^ (1 / c)⌉₊ + 16
  refine ⟨max N₀ N₁, fun n hn C hdepth hcomp => ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hn1_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  obtain ⟨piF, hpiF, hfan⟩ := exists_pi4_of_depth_four_circuit hn1 C hdepth hcomp
  have hlb := hN₀ n (by omega) ((C.size + n + 1) ^ 4) piF hpiF hfan
  by_contra hlt
  push Not at hlt
  have hnc : B ≤ (n : ℝ) ^ c := by
    have h1 : B ^ (1 / c) ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈B ^ (1 / c)⌉₊ ≤ n by omega))
    have h2 := Real.rpow_le_rpow (by positivity) h1 hc.le
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hc.ne', Real.rpow_one] at h2
    exact h2
  -- Show (C.size + n + 1)^4 < 2^(n^(1/3 - ε')).
  have hC_plus : ((C.size + n + 1 : ℕ) : ℝ) ≤ 2 * (2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 3 - ε)) +
      (n : ℝ) + 1 := by
    push_cast; linarith
  have hbase_le : ((C.size + n + 1 : ℕ) : ℝ) ≤
      (2 : ℝ) ^ (2 + (n : ℝ) ^ ((1 : ℝ) / 3 - ε) + Real.logb 2 ((n : ℝ) + 1)) := by
    have hn1_pow : (n : ℝ) + 1 = (2 : ℝ) ^ (Real.logb 2 ((n : ℝ) + 1)) :=
      (Real.rpow_logb (by norm_num) (by norm_num) (by linarith)).symm
    have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 3 - ε)) :=
      Real.one_le_rpow (by norm_num) (by positivity)
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
    calc ((C.size + n + 1 : ℕ) : ℝ)
        ≤ 2 * (2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 3 - ε)) + ((n : ℝ) + 1) := by linarith
      _ ≤ 4 * ((2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 3 - ε)) *
            (2 : ℝ) ^ (Real.logb 2 ((n : ℝ) + 1))) := by rw [← hn1_pow]; nlinarith
      _ = (2 : ℝ) ^ (2 + (n : ℝ) ^ ((1 : ℝ) / 3 - ε) + Real.logb 2 ((n : ℝ) + 1)) := by
          rw [h4, ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]; congr 1; ring
  have h4pow : (((C.size + n + 1) ^ 4 : ℕ) : ℝ) ≤
      (2 : ℝ) ^ (4 * (2 + (n : ℝ) ^ ((1 : ℝ) / 3 - ε) + Real.logb 2 ((n : ℝ) + 1))) := by
    have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) hbase_le 4
    rw [← Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at h1
    convert h1 using 2; ring
  have hexp_lt : 4 * (2 + (n : ℝ) ^ ((1 : ℝ) / 3 - ε) + Real.logb 2 ((n : ℝ) + 1)) <
      (n : ℝ) ^ ((1 : ℝ) / 3 - ε') := by
    have hlog := logb_add_one_le_rpow hn1_r hc
    have hnc_ge32 : (32 : ℝ) ≤ (n : ℝ) ^ c := (le_max_left _ _).trans hnc
    have hnc_geB : 40 * (2 / c + 4) ≤ (n : ℝ) ^ c := (le_max_right _ _).trans hnc
    have hn_16 : (n : ℝ) ^ c * (n : ℝ) ^ c ≤ (n : ℝ) ^ ((1 : ℝ) / 3 - ε') := by
      rw [← Real.rpow_add hn_pos]
      exact Real.rpow_le_rpow_of_exponent_le hn1_r
        (by have := min_le_left ε' ((1 : ℝ) / 12); have := min_le_right ε' ((1 : ℝ) / 12)
            have : c ≤ ε' := min_le_left _ _
            have : ε' ≤ (1 : ℝ) / 12 := min_le_right _ _; linarith)
    have h1 : 4 * (n : ℝ) ^ ((1 : ℝ) / 3 - ε) ≤
        (1 : ℝ) / 4 * (n : ℝ) ^ ((1 : ℝ) / 3 - ε') := by
      have hε_gap : c ≤ ε - ε' := by
        have : c ≤ ε' := min_le_left _ _
        have : ε' ≤ ε / 2 := min_le_left _ _; linarith
      have h16 : (16 : ℝ) ≤ (n : ℝ) ^ (ε - ε') :=
        (by linarith : (16 : ℝ) ≤ (n : ℝ) ^ c).trans
          (Real.rpow_le_rpow_of_exponent_le hn1_r hε_gap)
      have hmul : (n : ℝ) ^ ((1 : ℝ) / 3 - ε) * (n : ℝ) ^ (ε - ε') =
          (n : ℝ) ^ ((1 : ℝ) / 3 - ε') := by rw [← Real.rpow_add hn_pos]; congr 1; ring
      have := (mul_le_mul_of_nonneg_left h16
        (show 0 ≤ (n : ℝ) ^ ((1 : ℝ) / 3 - ε) by positivity)).trans_eq hmul
      linarith
    have h2 : 4 * (2 + Real.logb 2 ((n : ℝ) + 1)) <
        (1 : ℝ) / 2 * (n : ℝ) ^ ((1 : ℝ) / 3 - ε') := by
      have : 4 * (2 + ((2 / c) * (n : ℝ) ^ c + 2)) <
          (1 : ℝ) / 2 * (40 * (2 / c + 4) * (n : ℝ) ^ c) := by
        nlinarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hc.le]
      have := mul_le_mul_of_nonneg_right hnc_geB (show 0 ≤ (n : ℝ) ^ c by positivity)
      linarith
    have hpos : (0 : ℝ) < (n : ℝ) ^ ((1 : ℝ) / 3 - ε') := by positivity
    linarith
  have hstrict : (((C.size + n + 1) ^ 4 : ℕ) : ℝ) <
      (2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 3 - ε')) :=
    h4pow.trans_lt (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hexp_lt)
  linarith

/-- Corollary of **Theorem 1 (`thm:main`, `depth-4.tex:159-161`)** for circuits of total depth
`C.depth ≤ 4`. -/
theorem depth_four_circuit_parity_lower_bound_depth {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (C : Circuit Unbounded.signature n 1),
      C.depth ≤ 4 →
      C.Computes Unbounded.interpretation (single (parity n)) →
      (2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 3 - ε)) ≤ (C.size : ℝ) := by
  obtain ⟨N, hN⟩ := depth_four_circuit_parity_lower_bound hε
  refine ⟨N, fun n hn C hdepth hcomp => hN n hn C ?_ hcomp⟩
  exact (C.depthWith_le_depth Unbounded.andOrCost_le_one).trans hdepth

/-- **Joint-hypothesis non-vacuity witness**: for every `n : ℕ`, there exists an explicit
depth-4 alternating formula `AltFormula n 4` and an unbounded fan-in DAG circuit
`C : Circuit Unbounded.signature n 1` of AND/OR depth `≤ 4` (and total depth `≤ 3`) computing
`single (parity n)`. -/
theorem exists_depth_four_circuit_parity (n : ℕ) :
    (∃ piF : AltFormula n 4, ∀ x, AltFormula.eval .and piF x = parity n x) ∧
    (∃ C : Circuit Unbounded.signature n 1,
      C.depthWith Unbounded.andOrCost ≤ 4 ∧
      C.depth ≤ 4 ∧
      C.Computes Unbounded.interpretation (single (parity n))) := by
  let f2 : AltFormula n 2 := AltFormula.cnf (parity n)
  have hf2 : ∀ x, AltFormula.eval .and f2 x = parity n x := AltFormula.eval_cnf (parity n)
  let f4 : AltFormula n 4 := padBottom (padBottom f2)
  have hf4 : ∀ x, AltFormula.eval .and f4 x = parity n x := fun x => by
    rw [show f4 = padBottom (padBottom f2) from rfl, eval_padBottom, eval_padBottom, hf2]
  obtain ⟨C, hcomp, hdW, hd, _⟩ := AltFormula.exists_circuit .and f2
  refine ⟨⟨f4, hf4⟩, ⟨C, hdW.trans (by norm_num), hd.trans (by norm_num), ?_⟩⟩
  intro x
  funext j
  have h1 := congrFun (hcomp x) j
  simpa [single_apply, hf2] using h1

end TopDownLowerBound

end Papers.arxiv_2304_02555
