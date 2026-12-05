module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Gretta, Eric Price, "Sharp Noisy
   Binary Search with Monotonic Probabilities", arXiv:2311.00840,
   https://arxiv.org/abs/2311.00840. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_00840.Algorithm
public import Papers.arxiv_2311_00840.StrongConverse
public import Papers.arxiv_2311_00840.WeakConverse
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Literal Lower-Bound Disproofs and Joint Non-Vacuity Witnesses (Section 5)

Provides unconditional counterexample theorems on standard Lean axioms for two literal statements in
Section 5 of Lucas Gretta and Eric Price, *Sharp Noisy Binary Search with Monotonic Probabilities*
(`arXiv:2311.00840`) — whose sharp repaired counterparts are proved in `StrongConverse.lean` and
`WeakConverse.lean` — together
with non-degenerate intended-domain joint non-vacuity witnesses for the main theorems:

* `strongConverse_literal_disproof`: disproves the literal `1 - δ - O(1 / (γ² n ε⁴))` error term of
  Theorem `thm:ipnbslowerboundrevised` (`main.tex:334–342`, arising from substituting `n - 1` for
  blocklength `m` in `main.tex:1200`), by exhibiting a `3/4`–`1/4` mixture of full binary search
  with repetition and constant-depth `d`-level coarse binary search plus uniform guessing.
* `weakConverse_literal_disproof`: disproves the literal mis-parenthesized bound
  `(1 - δ)(lg(n - 2) - 1) / C_{τ, ε}` of Theorem `thm:ipnbscorollary` (`main.tex:376–383`,
  `main.tex:1217`) via the zero-query algorithm `RandQueryAlg.uniformDone` for every `n ≥ 5`.
* `nonVacuity_main_witness`, `nonVacuity_lowerBounds_witness`: concrete non-degenerate intended-
  domain witnesses (`n = 5`, `τ = 1 / 3`, `ε = 1 / 10`, `δ = 1 / 10`, strictly interior monotone
  coin biases) demonstrating joint satisfiability of all hypotheses of the headline theorems.
-/

public section

namespace Papers.arxiv_2311_00840

open scoped unitInterval ENNReal
open Cslib.Probability.PMF

/-! ### Naive Binary Search with Repetition (Counterexample Component) -/

/-- `steps`-round binary search with `k` repeated flips per midpoint coin, narrowing `[lo, hi)`
from `[0, 2^m)` by a factor of `2` at each step. -/
public noncomputable def naiveBSTreeAux {n : ℕ} (T : ℝ) (k : ℕ) :
    ℕ → ℕ → ℕ → QueryTree n (ℕ × ℕ)
  | 0, lo, hi => .done (lo, hi)
  | steps + 1, lo, hi =>
      let mid := (lo + hi) / 2
      if h : mid < n then
        (flipCountTree ⟨mid, h⟩ k).bind fun heads =>
          if T < (heads : ℝ) / (k : ℝ) then
            naiveBSTreeAux T k steps lo mid
          else
            naiveBSTreeAux T k steps mid hi
      else
        .done (lo, hi)

private theorem depth_naiveBSTreeAux_le {n : ℕ} (T : ℝ) (k : ℕ) :
    ∀ (steps lo hi : ℕ), (naiveBSTreeAux (n := n) T k steps lo hi).depth ≤ steps * k
  | 0, _, _ => by simp [naiveBSTreeAux]
  | steps + 1, lo, hi => by
    dsimp only [naiveBSTreeAux]
    split_ifs
    · refine (QueryTree.depth_bind_le _ _ (B := steps * k) fun heads => ?_).trans ?_
      · split_ifs <;> exact depth_naiveBSTreeAux_le T k steps _ _
      · rw [depth_flipCountTree]
        have : (steps + 1) * k = k + steps * k := by ring
        omega
    · simp

private theorem naiveBSTreeAux_fail_le {n : ℕ} {τ ε δ₀ : ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ < 1) (hε0 : 0 < ε) (hε : ε ≤ min τ (1 - τ) / 2)
    (hδ0 : 0 < δ₀) (hδ1 : δ₀ < 1)
    {k : ℕ} (hk : biasTestSamples τ ε (ε / 2) δ₀ ≤ k) (xStar : Fin (n - 1)) :
    ∀ (steps r lo hi : ℕ),
      lo ≤ xStar.1 → xStar.1 < hi → hi = lo + 2 ^ (steps + r) → hi ≤ n - 1 →
      (((naiveBSTreeAux (n := n) (τ - (ε + ε / 2) / 2) k steps lo hi).run
          (fixedNoiseProbs τ ε hτ0 hτ1 hε0 hε xStar)).toOuterMeasure
        {iv | ¬ (iv.1 ≤ xStar.1 ∧ xStar.1 < iv.2 ∧ iv.2 = iv.1 + 2 ^ r)}).toReal ≤
        (steps : ℝ) * δ₀
  | 0, r, lo, hi, hlo, hhi, hlen, _ => by
    simp only [naiveBSTreeAux, QueryTree.run_done, Nat.cast_zero, zero_mul]
    have hgood : lo ≤ xStar.1 ∧ xStar.1 < hi ∧ hi = lo + 2 ^ r := by
      refine ⟨hlo, hhi, ?_⟩
      simpa using hlen
    have hnot : (lo, hi) ∉
        {iv : ℕ × ℕ | ¬ (iv.1 ≤ xStar.1 ∧ xStar.1 < iv.2 ∧ iv.2 = iv.1 + 2 ^ r)} := fun h =>
      h hgood
    simp only [PMF.toOuterMeasure_pure_apply, hnot, ↓reduceIte, ENNReal.toReal_zero, le_rfl]
  | steps + 1, r, lo, hi, hlo, hhi, hlen, hhi_le => by
    dsimp only [naiveBSTreeAux]
    set p := fixedNoiseProbs τ ε hτ0 hτ1 hε0 hε xStar
    set T := τ - (ε + ε / 2) / 2
    have hpow : 2 ^ (steps + 1 + r) = 2 * 2 ^ (steps + r) := by
      rw [show steps + 1 + r = (steps + r) + 1 by omega, pow_succ]; ring
    set mid := (lo + hi) / 2
    have hmid_eq : mid = lo + 2 ^ (steps + r) := by
      dsimp [mid]; omega
    have hhi_mid : hi = mid + 2 ^ (steps + r) := by omega
    have hmid_lt : mid < n := by omega
    simp only [hmid_lt, ↓reduceDIte, Nat.cast_add, Nat.cast_one]
    have hε'0 : 0 < ε / 2 := by positivity
    have hε'lt : ε / 2 < ε := by linarith
    by_cases hside : xStar.1 < mid
    · -- `xStar < mid`, so coin `mid` has bias `τ + ε > τ - ε / 2`
      have hp_gt : τ - ε / 2 < (p ⟨mid, hmid_lt⟩ : ℝ) := by
        rw [fixedNoiseProbs_of_gt hτ0 hτ1 hε0 hε xStar hside]
        linarith
      have hbind := run_bind_fail_le p (flipCountTree ⟨mid, hmid_lt⟩ k)
        (fun heads => if T < (heads : ℝ) / (k : ℝ) then
          naiveBSTreeAux (n := n) T k steps lo mid else naiveBSTreeAux (n := n) T k steps mid hi)
        (fun heads => T < (heads : ℝ) / (k : ℝ))
        (fun iv => iv.1 ≤ xStar.1 ∧ xStar.1 < iv.2 ∧ iv.2 = iv.1 + 2 ^ r)
        (δ1 := δ₀) (δ2 := (steps : ℝ) * δ₀) (by positivity)
        (by
          have hset : {m : ℕ | ¬ (T < (m : ℝ) / (k : ℝ))} = {m : ℕ | (m : ℝ) / (k : ℝ) ≤ T} := by
            ext m; simp
          rw [hset]
          exact flipCountTree_lower_tail p ⟨mid, hmid_lt⟩ hτ0 hτ1 hε'0 hε'lt hε hδ0 hδ1 hp_gt hk)
        (fun heads hheads => by
          simp only [hheads, ↓reduceIte]
          exact naiveBSTreeAux_fail_le hτ0 hτ1 hε0 hε hδ0 hδ1 hk xStar steps r lo mid
            hlo hside hmid_eq (by omega))
      linarith
    · -- `mid ≤ xStar`, so coin `mid` has bias `τ - ε`
      have hmid_le : mid ≤ xStar.1 := not_lt.1 hside
      have hp_le : (p ⟨mid, hmid_lt⟩ : ℝ) ≤ τ - ε := by
        rw [fixedNoiseProbs_of_le hτ0 hτ1 hε0 hε xStar hmid_le]
      have hbind := run_bind_fail_le p (flipCountTree ⟨mid, hmid_lt⟩ k)
        (fun heads => if T < (heads : ℝ) / (k : ℝ) then
          naiveBSTreeAux (n := n) T k steps lo mid else naiveBSTreeAux (n := n) T k steps mid hi)
        (fun heads => (heads : ℝ) / (k : ℝ) ≤ T)
        (fun iv => iv.1 ≤ xStar.1 ∧ xStar.1 < iv.2 ∧ iv.2 = iv.1 + 2 ^ r)
        (δ1 := δ₀) (δ2 := (steps : ℝ) * δ₀) (by positivity)
        (by
          have hset : {m : ℕ | ¬ ((m : ℝ) / (k : ℝ) ≤ T)} = {m : ℕ | T < (m : ℝ) / (k : ℝ)} := by
            ext m; simp
          rw [hset]
          exact flipCountTree_upper_tail p ⟨mid, hmid_lt⟩ hτ0 hτ1 hε'0 hε'lt hε hδ0 hδ1 hp_le hk)
        (fun heads hheads => by
          have hnot : ¬ (T < (heads : ℝ) / (k : ℝ)) := not_lt.2 hheads
          simp only [hnot, ↓reduceIte]
          exact naiveBSTreeAux_fail_le hτ0 hτ1 hε0 hε hδ0 hδ1 hk xStar steps r mid hi
            hmid_le hhi hhi_mid hhi_le)
      linarith

/-! ### Disproof of Literal Theorem `thm:ipnbslowerboundrevised` -/

/-- **Disproof of literal Theorem `thm:ipnbslowerboundrevised`** (`main.tex:334–342`,
`main.tex:1200`):
For EVERY `0 < τ < 1`, `0 < ε ≤ min(τ, 1 - τ) / 2`, `0 < γ < 1`, and EVERY proposed constant
`K > 0` in the `O(1 / (γ² n ε⁴))` error term, there exist `n ≥ 3`, `0 < δ < 1 / 2`, and a
randomized algorithm `A : RandQueryAlg n (Fin (n - 1))` that succeeds with probability at least
`1 - δ` on EVERY `fixedNoiseInstance`, yet makes at least `(1 - γ) lg n / C_{τ, ε}` queries with
probability STRICTLY LESS than `1 - δ - K / (γ² n ε⁴)` on EVERY `fixedNoiseInstance`. -/
theorem strongConverse_literal_disproof {τ ε γ K : ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ < 1) (hε0 : 0 < ε) (hε : ε ≤ min τ (1 - τ) / 2)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hK : 0 < K) :
    ∃ (n : ℕ) (_hn : 3 ≤ n) (δ : ℝ) (_hδ0 : 0 < δ) (_hδ1 : δ < 1 / 2)
      (A : RandQueryAlg n (Fin (n - 1))),
      (∀ xStar : Fin (n - 1),
        1 - δ ≤ A.successProb (fixedNoiseProbs τ ε hτ0 hτ1 hε0 hε xStar) τ ε) ∧
      (∀ xStar : Fin (n - 1),
        A.probQueriesGe (fixedNoiseProbs τ ε hτ0 hτ1 hε0 hε xStar)
          ((1 - γ) * Real.logb 2 (n : ℝ) / bacCapacity τ ε) <
          1 - δ - K / (γ ^ 2 * (n : ℝ) * ε ^ 4)) := by
  classical
  have hcpos : 0 < bacCapacity τ ε := bacCapacity_pos hτ0 hτ1 hε0 hε
  -- Step 1: Choose fixed coarse-search depth `d ≥ 4` with `2^d > 16 + 8 K / (γ² ε⁴)`
  set targetD : ℝ := 16 + 8 * K / (γ ^ 2 * ε ^ 4)
  have htarget_pos : 0 < targetD := by dsimp [targetD]; positivity
  set d : ℕ := max 4 (Nat.ceil targetD)
  have hd_ge4 : 4 ≤ d := le_max_left _ _
  have hd_pos : 0 < d := by omega
  have h2d_gt : targetD < (2 : ℝ) ^ d := by
    have hlt : (d : ℝ) < (2 : ℝ) ^ d := by
      have : d < 2 ^ d := Nat.lt_two_pow_self
      exact_mod_cast this
    have hd_ge : targetD ≤ (d : ℝ) := (Nat.le_ceil targetD).trans (Nat.cast_le.2 (le_max_right _ _))
    linarith
  -- Step 2: Fixed flip count `r₂` for Branch 2 (independent of `n`), error per step ≤ `1 / (4 d)`
  set δ₂ : ℝ := 1 / (4 * (d : ℝ))
  have hδ₂_pos : 0 < δ₂ := by dsimp [δ₂]; positivity
  have hδ₂_lt1 : δ₂ < 1 := by
    dsimp [δ₂]; rw [div_lt_one (by positivity)]
    have : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_ge4
    linarith
  set r₂ : ℕ := biasTestSamples τ ε (ε / 2) δ₂
  -- Step 3: Choose `m ≥ d + 2` large enough that `d * r₂ < (1 - γ) * m / C_{τ, ε}`
  set m : ℕ := max (d + 2) (Nat.ceil (((d * r₂ : ℕ) : ℝ) * bacCapacity τ ε / (1 - γ)) + 1)
  have hm_ge : d + 2 ≤ m := le_max_left _ _
  have hm_pos : 0 < m := by omega
  set n : ℕ := 2 ^ m + 1
  have hn3 : 3 ≤ n := by
    have : 2 ^ 1 ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm_pos
    omega
  have hn_sub : n - 1 = 2 ^ m := Nat.add_sub_cancel (2 ^ m) 1
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (by omega)
  have hB2_depth_lt : ((d * r₂ : ℕ) : ℝ) < (1 - γ) * Real.logb 2 (n : ℝ) / bacCapacity τ ε := by
    have h1mg : 0 < 1 - γ := sub_pos.2 hγ1
    have hm_gt : ((d * r₂ : ℕ) : ℝ) * bacCapacity τ ε / (1 - γ) < (m : ℝ) := by
      have h1 : Nat.ceil (((d * r₂ : ℕ) : ℝ) * bacCapacity τ ε / (1 - γ)) + 1 ≤ m :=
        le_max_right _ _
      have h2 : ((d * r₂ : ℕ) : ℝ) * bacCapacity τ ε / (1 - γ) ≤
          (Nat.ceil (((d * r₂ : ℕ) : ℝ) * bacCapacity τ ε / (1 - γ)) : ℝ) := Nat.le_ceil _
      have h3 : (Nat.ceil (((d * r₂ : ℕ) : ℝ) * bacCapacity τ ε / (1 - γ)) : ℝ) + 1 ≤ (m : ℝ) := by
        exact_mod_cast h1
      linarith
    have hm_lt_log : (m : ℝ) < Real.logb 2 (n : ℝ) := by
      have hpow_lt : ((2 : ℝ) ^ m) < (n : ℝ) := by
        dsimp [n]; push_cast; linarith
      calc (m : ℝ) = Real.logb 2 ((2 : ℝ) ^ m) := by
            rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
        _ < Real.logb 2 (n : ℝ) := Real.logb_lt_logb one_lt_two (by positivity) hpow_lt
    have hmul : ((d * r₂ : ℕ) : ℝ) * bacCapacity τ ε < (1 - γ) * (m : ℝ) := by
      linarith [(div_lt_iff₀ h1mg).1 hm_gt]
    rw [lt_div_iff₀ hcpos]
    nlinarith
  -- Step 4: Construct Branch 1 (full `m`-step binary search, error ≤ `1 / n`)
  set T : ℝ := τ - (ε + ε / 2) / 2
  set δ₁ : ℝ := 1 / ((n : ℝ) * (m : ℝ))
  have hδ₁_pos : 0 < δ₁ := by dsimp [δ₁]; positivity
  have hδ₁_lt1 : δ₁ < 1 := by
    dsimp [δ₁]; rw [div_lt_one (by positivity)]
    have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
    have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
    nlinarith
  set r₁ : ℕ := biasTestSamples τ ε (ε / 2) δ₁
  let clamp (k : ℕ) : Fin (n - 1) := if h : k < n - 1 then ⟨k, h⟩ else ⟨0, by omega⟩
  let t1 : QueryTree n (Fin (n - 1)) :=
    (naiveBSTreeAux (n := n) T r₁ m 0 (n - 1)).map fun iv => clamp iv.1
  let B1 : RandQueryAlg n (Fin (n - 1)) := RandQueryAlg.ofTree t1
  -- Step 5: Construct Branch 2 (`d`-step binary search + uniform random offset in `Fin (2^(m-d))`)
  set L : ℕ := 2 ^ (m - d)
  have hL_pos : 0 < L := Nat.two_pow_pos (m - d)
  have hL_ne : Nonempty (Fin L) := ⟨⟨0, hL_pos⟩⟩
  let t2 (u : Fin L) : QueryTree n (Fin (n - 1)) :=
    (naiveBSTreeAux (n := n) T r₂ d 0 (n - 1)).map fun iv => clamp (iv.1 + u.1)
  let B2 : RandQueryAlg n (Fin (n - 1)) :=
    { dist := (@uniformOfFintype (Fin L) _ hL_ne).map t2
      finite_support := (Set.finite_univ.image t2).subset fun t ht => by
        rw [PMF.mem_support_map_iff] at ht
        rcases ht with ⟨u, _, rfl⟩
        exact ⟨u, Set.mem_univ u, rfl⟩ }
  -- Step 6: Mix `3/4` Branch 1 + `1/4` Branch 2
  let qMix : I := ⟨3 / 4, by norm_num⟩
  let A : RandQueryAlg n (Fin (n - 1)) := RandQueryAlg.mix qMix B1 B2
  set δ : ℝ := 1 / 4 - ((2 : ℝ) ^ d - 6) / (8 * (n : ℝ))
  have h2d_gt16 : (16 : ℝ) < (2 : ℝ) ^ d := by
    have : 0 < 8 * K / (γ ^ 2 * ε ^ 4) := by positivity
    linarith
  have h2d_le_n4 : 4 * (2 : ℝ) ^ d < (n : ℝ) := by
    have hpow : 2 ^ (d + 2) ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm_ge
    have hpowR : (2 : ℝ) ^ (d + 2) ≤ (2 : ℝ) ^ m := by exact_mod_cast hpow
    have h4 : (2 : ℝ) ^ (d + 2) = 4 * (2 : ℝ) ^ d := by rw [pow_add]; ring
    have hnR : (n : ℝ) = (2 : ℝ) ^ m + 1 := by dsimp [n]; push_cast; ring
    linarith
  have hδ0 : 0 < δ := by
    dsimp [δ]
    have hfrac : ((2 : ℝ) ^ d - 6) / (8 * (n : ℝ)) < 1 / 32 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have hδ1 : δ < 1 / 2 := by
    dsimp [δ]
    have hfrac : 0 < ((2 : ℝ) ^ d - 6) / (8 * (n : ℝ)) := div_pos (by linarith) (by positivity)
    linarith
  refine ⟨n, hn3, δ, hδ0, hδ1, A, ?_, ?_⟩
  · -- Success probability ≥ `1 - δ` on EVERY `fixedNoiseInstance`
    intro xStar
    set p := fixedNoiseProbs τ ε hτ0 hτ1 hε0 hε xStar
    -- Branch 1 succeeds w.p. ≥ `1 - 1 / n`
    have hB1_succ : 1 - 1 / (n : ℝ) ≤ B1.successProb p τ ε := by
      let E1 : Set (ℕ × ℕ) := {iv | iv.1 ≤ xStar.1 ∧ xStar.1 < iv.2 ∧ iv.2 = iv.1 + 2 ^ 0}
      have hfail1 : (((naiveBSTreeAux (n := n) T r₁ m 0 (n - 1)).run p).toOuterMeasure E1ᶜ).toReal ≤
          1 / (n : ℝ) := by
        have h := naiveBSTreeAux_fail_le hτ0 hτ1 hε0 hε hδ₁_pos hδ₁_lt1 (le_refl r₁)
          xStar m 0 0 (n - 1) (Nat.zero_le _) xStar.2 (by rw [hn_sub]; simp) le_rfl
        have hmδ₁ : (m : ℝ) * δ₁ = 1 / (n : ℝ) := by
          dsimp [δ₁]; field_simp [hnpos.ne', (Nat.cast_pos.2 hm_pos).ne']
        rw [hmδ₁] at h
        exact h
      have hcompl := toOuterMeasure_toReal_add_compl
        ((naiveBSTreeAux (n := n) T r₁ m 0 (n - 1)).run p) E1
      have hgood_prob : 1 - 1 / (n : ℝ) ≤
          (((naiveBSTreeAux (n := n) T r₁ m 0 (n - 1)).run p).toOuterMeasure E1).toReal := by
        linarith
      refine hgood_prob.trans ?_
      rw [RandQueryAlg.successProb_eq, RandQueryAlg.runWithCount_ofTree, toOuterMeasure_run_eq,
        show t1.run p = ((naiveBSTreeAux (n := n) T r₁ m 0 (n - 1)).run p).map
          (fun iv => clamp iv.1) by
          simp only [t1, QueryTree.run_eq_map_fst, QueryTree.runWithCount_map, PMF.map_comp]
          rfl,
        PMF.toOuterMeasure_map_apply]
      refine ENNReal.toReal_mono
        ((pmf_toOuterMeasure_le_one _ _).trans_lt ENNReal.one_lt_top).ne ?_
      refine MeasureTheory.measure_mono fun iv hiv => ?_
      change IsGoodInterval p τ ε (clamp iv.1)
      rw [isGoodInterval_fixedNoiseProbs_iff hτ0 hτ1 hε0 hε xStar]
      have hiv1 : iv.1 = xStar.1 := by simp [E1] at hiv; omega
      simp only [clamp, hiv1, xStar.2, ↓reduceDIte]
    -- Branch 2 succeeds w.p. ≥ `(1 / 2) * (2^d / n)`
    have hB2_succ : (1 / 2 : ℝ) * ((2 : ℝ) ^ d / (n : ℝ)) ≤ B2.successProb p τ ε := by
      have hfail2 := naiveBSTreeAux_fail_le hτ0 hτ1 hε0 hε hδ₂_pos hδ₂_lt1 (le_refl r₂)
        xStar d (m - d) 0 (n - 1) (Nat.zero_le _) xStar.2
        (by rw [hn_sub, show d + (m - d) = m by omega]; omega) le_rfl
      have hdδ₂ : (d : ℝ) * δ₂ = 1 / 4 := by
        dsimp [δ₂]; field_simp [(Nat.cast_pos.2 hd_pos).ne']
      rw [hdδ₂] at hfail2
      change (((naiveBSTreeAux (n := n) T r₂ d 0 (n - 1)).run p).toOuterMeasure
        {iv | ¬ (iv.1 ≤ xStar.1 ∧ xStar.1 < iv.2 ∧ iv.2 = iv.1 + L)}).toReal ≤ 1 / 4 at hfail2
      have hcompl := toOuterMeasure_toReal_add_compl
        ((naiveBSTreeAux (n := n) T r₂ d 0 (n - 1)).run p)
        {iv | iv.1 ≤ xStar.1 ∧ xStar.1 < iv.2 ∧ iv.2 = iv.1 + L}
      have hset : ({iv : ℕ × ℕ | iv.1 ≤ xStar.1 ∧ xStar.1 < iv.2 ∧ iv.2 = iv.1 + L})ᶜ =
          {iv | ¬ (iv.1 ≤ xStar.1 ∧ xStar.1 < iv.2 ∧ iv.2 = iv.1 + L)} := rfl
      rw [hset] at hcompl
      have hgood2 : (1 / 2 : ℝ) ≤
          (((naiveBSTreeAux (n := n) T r₂ d 0 (n - 1)).run p).toOuterMeasure
            {iv | iv.1 ≤ xStar.1 ∧ xStar.1 < iv.2 ∧ iv.2 = iv.1 + L}).toReal := by linarith
      -- Express `B2.successProb` as `(1 / L) * ∑ u : Fin L, Pr[iv.1 + u = xStar]`
      let μ2 := (naiveBSTreeAux (n := n) T r₂ d 0 (n - 1)).run p
      have hfin2 : μ2.support.Finite := support_run_finite p _
      let S2 := hfin2.toFinset
      have hB2_eq : B2.successProb p τ ε =
          (∑ u : Fin L, ∑ iv ∈ S2, if clamp (iv.1 + u.1) = xStar then (μ2 iv).toReal else 0) /
            (L : ℝ) := by
        rw [RandQueryAlg.successProb_eq]
        have hrunB2 : B2.runWithCount p =
            (@uniformOfFintype (Fin L) _ hL_ne).bind fun u => (t2 u).runWithCount p := by
          simp only [B2, RandQueryAlg.runWithCount_eq, PMF.bind_map, Function.comp_def]
        rw [hrunB2, PMF.toOuterMeasure_bind_apply, tsum_fintype,
          ENNReal.toReal_sum (fun _ _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
            ((pmf_toOuterMeasure_le_one _ _).trans_lt ENNReal.one_lt_top).ne)]
        have hterm : ∀ u : Fin L,
            ((@uniformOfFintype (Fin L) _ hL_ne) u *
              ((t2 u).runWithCount p).toOuterMeasure {z | IsGoodInterval p τ ε z.1}).toReal =
            (∑ iv ∈ S2, if clamp (iv.1 + u.1) = xStar then (μ2 iv).toReal else 0) / (L : ℝ) := by
          intro u
          rw [ENNReal.toReal_mul, uniformOfFintype_apply, Fintype.card_fin, ENNReal.toReal_inv,
            ENNReal.toReal_natCast, inv_mul_eq_div]
          congr 1
          rw [toOuterMeasure_run_eq]
          have ht2run : (t2 u).run p = μ2.map fun iv => clamp (iv.1 + u.1) := by
            simp only [t2, μ2, QueryTree.run_eq_map_fst, QueryTree.runWithCount_map, PMF.map_comp]
            rfl
          rw [ht2run, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply]
          have hts : ∑' iv, Set.indicator
                ((fun iv : ℕ × ℕ => clamp (iv.1 + u.1)) ⁻¹' {j | IsGoodInterval p τ ε j})
                (fun iv => μ2 iv) iv =
              ∑ iv ∈ S2, if clamp (iv.1 + u.1) = xStar then μ2 iv else 0 := by
            calc ∑' iv, Set.indicator
                  ((fun iv : ℕ × ℕ => clamp (iv.1 + u.1)) ⁻¹' {j | IsGoodInterval p τ ε j})
                  (fun iv => μ2 iv) iv
                = ∑' iv, if clamp (iv.1 + u.1) = xStar then μ2 iv else 0 :=
                  tsum_congr fun iv => by
                    have hiff : IsGoodInterval p τ ε (clamp (iv.1 + u.1)) ↔
                        clamp (iv.1 + u.1) = xStar :=
                      isGoodInterval_fixedNoiseProbs_iff hτ0 hτ1 hε0 hε xStar (clamp (iv.1 + u.1))
                    simp only [Set.indicator, Set.mem_preimage, Set.mem_ofPred_eq, hiff]
              _ = ∑ iv ∈ S2, if clamp (iv.1 + u.1) = xStar then μ2 iv else 0 := by
                    refine tsum_eq_sum fun iv hiv => ?_
                    rw [(μ2.apply_eq_zero_iff iv).2 fun hm => hiv (hfin2.mem_toFinset.2 hm)]
                    simp
          rw [hts, ENNReal.toReal_sum (fun _ _ => by split_ifs <;> simp [PMF.apply_ne_top])]
          refine Finset.sum_congr rfl fun iv _ => by split_ifs <;> simp
        simp_rw [hterm, ← Finset.sum_div]
      rw [hB2_eq, Finset.sum_comm]
      have hge_good : (μ2.toOuterMeasure
            {iv | iv.1 ≤ xStar.1 ∧ xStar.1 < iv.2 ∧ iv.2 = iv.1 + L}).toReal ≤
          ∑ iv ∈ S2, ∑ u : Fin L, if clamp (iv.1 + u.1) = xStar then (μ2 iv).toReal else 0 := by
        have hμ_eq : (μ2.toOuterMeasure
              {iv | iv.1 ≤ xStar.1 ∧ xStar.1 < iv.2 ∧ iv.2 = iv.1 + L}).toReal =
            ∑ iv ∈ S2, if iv.1 ≤ xStar.1 ∧ xStar.1 < iv.2 ∧ iv.2 = iv.1 + L then
              (μ2 iv).toReal else 0 := by
          rw [PMF.toOuterMeasure_apply]
          have hts : ∑' iv, Set.indicator
                {iv : ℕ × ℕ | iv.1 ≤ xStar.1 ∧ xStar.1 < iv.2 ∧ iv.2 = iv.1 + L}
                (fun iv => μ2 iv) iv =
              ∑ iv ∈ S2, if iv.1 ≤ xStar.1 ∧ xStar.1 < iv.2 ∧ iv.2 = iv.1 + L then
                μ2 iv else 0 := by
            calc _ = ∑' iv, if iv.1 ≤ xStar.1 ∧ xStar.1 < iv.2 ∧ iv.2 = iv.1 + L then
                    μ2 iv else 0 := tsum_congr fun iv => by
                  by_cases h : iv.1 ≤ xStar.1 ∧ xStar.1 < iv.2 ∧ iv.2 = iv.1 + L
                  · rw [Set.indicator_of_mem h, ite_eq_left h]
                  · rw [Set.indicator_of_notMem h, ite_eq_right h]
              _ = _ := tsum_eq_sum fun iv hiv => by
                  rw [(μ2.apply_eq_zero_iff iv).2 fun hm => hiv (hfin2.mem_toFinset.2 hm)]; simp
          rw [hts, ENNReal.toReal_sum (fun _ _ => by split_ifs <;> simp [PMF.apply_ne_top])]
          refine Finset.sum_congr rfl fun iv _ => by split_ifs <;> simp
        rw [hμ_eq]
        refine Finset.sum_le_sum fun iv _ => ?_
        by_cases hiv : iv.1 ≤ xStar.1 ∧ xStar.1 < iv.2 ∧ iv.2 = iv.1 + L
        · rw [ite_eq_left hiv]
          let u0 : Fin L := ⟨xStar.1 - iv.1, by omega⟩
          have hu0_eq : clamp (iv.1 + u0.1) = xStar := by
            have hadd : iv.1 + u0.1 = xStar.1 := by dsimp [u0]; omega
            simp only [clamp, hadd, xStar.2, ↓reduceDIte]
          have hsing := Finset.single_le_sum (f := fun u : Fin L =>
              if clamp (iv.1 + u.1) = xStar then (μ2 iv).toReal else 0)
            (fun u _ => by
              split_ifs
              · exact ENNReal.toReal_nonneg
              · exact le_rfl)
            (Finset.mem_univ u0)
          simpa [hu0_eq] using hsing
        · rw [ite_eq_right hiv]
          exact Finset.sum_nonneg fun u _ => by
            split_ifs
            · exact ENNReal.toReal_nonneg
            · exact le_rfl
      have hL_rel : (2 : ℝ) ^ d / (n : ℝ) ≤ 1 / (L : ℝ) := by
        have hL_eq : (L : ℝ) * (2 : ℝ) ^ d = (2 : ℝ) ^ m := by
          dsimp [L]; push_cast; rw [← pow_add, show m - d + d = m by omega]
        have hL_posR : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.2 hL_pos
        rw [div_le_div_iff₀ hnpos hL_posR]
        have hnR : (n : ℝ) = (2 : ℝ) ^ m + 1 := by dsimp [n]; push_cast; ring
        linarith
      have hL_posR : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.2 hL_pos
      calc (1 / 2 : ℝ) * ((2 : ℝ) ^ d / (n : ℝ))
          ≤ (1 / 2 : ℝ) * (1 / (L : ℝ)) := mul_le_mul_of_nonneg_left hL_rel (by norm_num)
        _ = (1 / 2 : ℝ) / (L : ℝ) := by ring
        _ ≤ (∑ iv ∈ S2, ∑ u : Fin L,
              if clamp (iv.1 + u.1) = xStar then (μ2 iv).toReal else 0) / (L : ℝ) :=
            div_le_div_of_nonneg_right (hgood2.trans hge_good) hL_posR.le
    -- Combine Branch 1 and Branch 2 in the `3/4`–`1/4` mixture
    rw [show A.successProb p τ ε = (3 / 4 : ℝ) * B1.successProb p τ ε +
        (1 - 3 / 4 : ℝ) * B2.successProb p τ ε from RandQueryAlg.successProb_mix qMix B1 B2 p τ ε]
    have hcomb : (3 / 4 : ℝ) * (1 - 1 / (n : ℝ)) +
        (1 - 3 / 4 : ℝ) * ((1 / 2 : ℝ) * ((2 : ℝ) ^ d / (n : ℝ))) =
        1 - δ := by dsimp [δ]; ring
    linarith
  · -- Query-tail probability ≤ `3/4 < 1 - δ - K / (γ² n ε⁴)` on EVERY `fixedNoiseInstance`
    intro xStar
    set p := fixedNoiseProbs τ ε hτ0 hτ1 hε0 hε xStar
    set B := (1 - γ) * Real.logb 2 (n : ℝ) / bacCapacity τ ε
    have hB2_max : B2.maxDepth ≤ d * r₂ := by
      refine RandQueryAlg.maxDepth_le B2 fun t ht => ?_
      simp only [B2, PMF.mem_support_map_iff] at ht
      rcases ht with ⟨u, _, rfl⟩
      simp only [t2, QueryTree.depth_map]
      exact depth_naiveBSTreeAux_le T r₂ d 0 (n - 1)
    have hB2_zero : B2.probQueriesGe p B = 0 :=
      RandQueryAlg.probQueriesGe_eq_zero_of_maxDepth_lt B2 p
        ((Nat.cast_le.2 hB2_max).trans_lt hB2_depth_lt)
    have hB1_le1 : B1.probQueriesGe p B ≤ 1 := RandQueryAlg.probQueriesGe_le_one B1 p B
    have hmix_le : A.probQueriesGe p B ≤ 3 / 4 := by
      rw [show A.probQueriesGe p B = (3 / 4 : ℝ) * B1.probQueriesGe p B +
          (1 - 3 / 4 : ℝ) * B2.probQueriesGe p B from RandQueryAlg.probQueriesGe_mix qMix B1 B2 p B,
        hB2_zero, mul_zero, add_zero]
      linarith
    have hgap : (3 / 4 : ℝ) < 1 - δ - K / (γ ^ 2 * (n : ℝ) * ε ^ 4) := by
      dsimp only [δ]
      have hnum : 8 * K / (γ ^ 2 * ε ^ 4) < (2 : ℝ) ^ d - 6 := by
        dsimp [targetD] at h2d_gt; linarith
      have hdiv := div_lt_div_of_pos_right hnum (show (0 : ℝ) < 8 * (n : ℝ) by positivity)
      have heq : (8 * K / (γ ^ 2 * ε ^ 4)) / (8 * (n : ℝ)) = K / (γ ^ 2 * (n : ℝ) * ε ^ 4) := by
        field_simp [hγ0.ne', hε0.ne', hnpos.ne']
      linarith
    exact lt_of_le_of_lt hmix_le hgap

/-! ### Disproof of Literal Theorem `thm:ipnbscorollary` -/

/-- **Disproof of literal Theorem `thm:ipnbscorollary`** (`main.tex:376–383`, `main.tex:1217`):
For EVERY `n ≥ 5`, `0 < τ < 1`, and `0 < ε ≤ min(τ, 1 - τ) / 2`, the zero-query algorithm
`RandQueryAlg.uniformDone` succeeds with probability `1 - δ = 1 / (n - 1)` on EVERY
`fixedNoiseInstance`, yet uses `0` queries in expectation — strictly less than the mis-parenthesized
literal expression `(1 - δ)(lg(n - 2) - 1) / C_{τ, ε} > 0`. -/
theorem weakConverse_literal_disproof {n : ℕ} (hn : 5 ≤ n) {τ ε : ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ < 1) (hε0 : 0 < ε) (hε : ε ≤ min τ (1 - τ) / 2) :
    ∃ (δ : ℝ) (_hδ0 : 0 < δ) (_hδ1 : δ < 1) (A : RandQueryAlg n (Fin (n - 1))),
      (∀ xStar : Fin (n - 1),
        1 - δ ≤ A.successProb (fixedNoiseProbs τ ε hτ0 hτ1 hε0 hε xStar) τ ε) ∧
      (∀ xStar : Fin (n - 1),
        A.expectedQueries (fixedNoiseProbs τ ε hτ0 hτ1 hε0 hε xStar) <
          (1 - δ) * (Real.logb 2 ((n - 2 : ℕ) : ℝ) - 1) / bacCapacity τ ε) := by
  have hMpos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
  have hMgt1 : (1 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 < n - 1 by omega)
  set δ : ℝ := 1 - 1 / ((n - 1 : ℕ) : ℝ)
  have hδ0 : 0 < δ := by
    dsimp [δ]; have : 1 / ((n - 1 : ℕ) : ℝ) < 1 := (div_lt_one hMpos).2 hMgt1; linarith
  have hδ1 : δ < 1 := by
    dsimp [δ]
    have hpos : 0 < 1 / ((n - 1 : ℕ) : ℝ) := by positivity
    linarith
  let A : RandQueryAlg n (Fin (n - 1)) := @RandQueryAlg.uniformDone n (n - 1) ⟨by omega⟩
  refine ⟨δ, hδ0, hδ1, A, ?_, ?_⟩
  · intro xStar
    rw [@RandQueryAlg.successProb_uniformDone_fixedNoise n ⟨by omega⟩ τ ε hτ0 hτ1 hε0 hε xStar]
    dsimp [δ]; linarith
  · intro xStar
    rw [@RandQueryAlg.expectedQueries_uniformDone n (n - 1) ⟨by omega⟩]
    have hcpos : 0 < bacCapacity τ ε := bacCapacity_pos hτ0 hτ1 hε0 hε
    have hlog_gt1 : 1 < Real.logb 2 ((n - 2 : ℕ) : ℝ) := by
      have h2lt : (2 : ℝ) < ((n - 2 : ℕ) : ℝ) := by exact_mod_cast (show 2 < n - 2 by omega)
      calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one one_lt_two).symm
        _ < Real.logb 2 ((n - 2 : ℕ) : ℝ) := Real.logb_lt_logb one_lt_two (by norm_num) h2lt
    have h1md : 0 < 1 - δ := by dsimp [δ]; positivity
    have hsub : 0 < Real.logb 2 ((n - 2 : ℕ) : ℝ) - 1 := sub_pos.2 hlog_gt1
    positivity

/-! ### Joint Non-Vacuity Witnesses on Non-Degenerate Intended-Domain Objects -/

/-- Concrete non-degenerate `MonotonicNBSInstance 5 (1 / 3)` with strictly interior monotone coin
biases `(0, 1/5, 1/3, 3/5, 1)`, witnessing joint satisfiability of `MonotonicNBSInstance`,
`IsGoodInterval`, `bayesianScreeningSearch_main`,
  and `sillyBayesianScreeningSearch_expected_queries`. -/
theorem nonVacuity_main_witness :
    ∃ (inst : MonotonicNBSInstance 5 (1 / 3)) (C₀ C₁ : ℝ),
      0 < C₀ ∧ 0 < C₁ ∧
      IsGoodInterval inst.probs (1 / 3) (1 / 10) ⟨1, by omega⟩ ∧
      ¬ IsGoodInterval inst.probs (1 / 3) (1 / 10) ⟨0, by omega⟩ ∧
      ((bayesianScreeningSearchTree inst.hn (1 / 3) (1 / 10) (1 / 10)).depth : ℝ) ≤
        (Real.logb 2 (5 : ℝ) +
          C₀ * ((Real.logb 2 (5 : ℝ)) ^ ((2 : ℝ) / 3) *
            (Real.logb 2 (1 / (1 / 10 : ℝ))) ^ ((1 : ℝ) / 3) +
            Real.logb 2 (1 / (1 / 10 : ℝ)))) /
          bacCapacity (1 / 3) (1 / 10) ∧
      1 - (1 / 10 : ℝ) ≤ (RandQueryAlg.ofTree
        (bayesianScreeningSearchTree inst.hn (1 / 3) (1 / 10) (1 / 10))).successProb
        inst.probs (1 / 3) (1 / 10) ∧
      (sillyBayesianScreeningSearch inst.hn (1 / 3) (1 / 10) (1 / 10)).expectedQueries inst.probs ≤
        (1 - (1 / 10 : ℝ)) / bacCapacity (1 / 3) (1 / 10) *
          (Real.logb 2 (5 : ℝ) +
            C₁ * ((Real.logb 2 (5 : ℝ)) ^ ((2 : ℝ) / 3) *
              (Real.logb 2 (Real.logb 2 (5 : ℝ) / (1 / 10 : ℝ))) ^ ((1 : ℝ) / 3) +
              Real.logb 2 (1 / (1 / 10 : ℝ)))) ∧
      1 - (1 / 10 : ℝ) ≤
        (sillyBayesianScreeningSearch inst.hn (1 / 3) (1 / 10) (1 / 10)).successProb
          inst.probs (1 / 3) (1 / 10) := by
  let probs5 : Fin 5 → I := fun i =>
    match i.1 with
    | 0 => ⟨0, by norm_num⟩
    | 1 => ⟨1 / 5, by norm_num⟩
    | 2 => ⟨1 / 3, by norm_num⟩
    | 3 => ⟨3 / 5, by norm_num⟩
    | _ => ⟨1, by norm_num⟩
  let inst : MonotonicNBSInstance 5 (1 / 3) :=
    { hn := by norm_num
      probs := probs5
      mono := by
        intro i j hij
        change (probs5 i : ℝ) ≤ (probs5 j : ℝ)
        fin_cases i <;> fin_cases j <;> simp [probs5] at hij ⊢ <;> norm_num
      hlo := by change (0 : ℝ) ≤ 1 / 3; norm_num
      hhi := by change (1 / 3 : ℝ) ≤ 1; norm_num }
  obtain ⟨C₀, hC₀, hmain⟩ := bayesianScreeningSearch_main
  obtain ⟨C₁, hC₁, hexp⟩ := sillyBayesianScreeningSearch_expected_queries
  have hτ0 : (0 : ℝ) < 1 / 3 := by norm_num
  have hτ1 : (1 / 3 : ℝ) < 1 := by norm_num
  have hε0 : (0 : ℝ) < 1 / 10 := by norm_num
  have hε : (1 / 10 : ℝ) ≤ min (1 / 3) (1 - 1 / 3) / 2 := by norm_num
  have hδ0 : (0 : ℝ) < 1 / 10 := by norm_num
  have hδ1 : (1 / 10 : ℝ) < 1 / 2 := by norm_num
  have hm := hmain inst hτ0 hτ1 hε0 hε hδ0 hδ1
  have he := hexp inst hτ0 hτ1 hε0 hε hδ0 hδ1
  have hgood1 : IsGoodInterval inst.probs (1 / 3) (1 / 10) ⟨1, by omega⟩ := by
    rw [isGoodInterval_iff_of_mono inst.mono hε0]
    change (1 / 5 : ℝ) < 1 / 3 + 1 / 10 ∧ 1 / 3 - 1 / 10 < (1 / 3 : ℝ)
    norm_num
  have hbad0 : ¬ IsGoodInterval inst.probs (1 / 3) (1 / 10) ⟨0, by omega⟩ := by
    rw [isGoodInterval_iff_of_mono inst.mono hε0]
    change ¬ ((0 : ℝ) < 1 / 3 + 1 / 10 ∧ 1 / 3 - 1 / 10 < (1 / 5 : ℝ))
    norm_num
  exact ⟨inst, C₀, C₁, hC₀, hC₁, hgood1, hbad0, hm.1, hm.2, he.1, he.2⟩

/-- Concrete non-degenerate joint non-vacuity witness for the Section 5 lower-bound theorems
(`strongConverse_repaired`, `weakConverse_fano`, `weakConverse_repaired`) instantiated on
`n = 5`, `τ = 1 / 3`, `ε = 1 / 10`, `δ = 1 / 10`, `γ = 1 / 4`, with `A =
  bayesianScreeningSearch`. -/
theorem nonVacuity_lowerBounds_witness :
    let hτ0 : (0 : ℝ) < 1 / 3 := by norm_num
    let hτ1 : (1 / 3 : ℝ) < 1 := by norm_num
    let hε0 : (0 : ℝ) < 1 / 10 := by norm_num
    let hε : (1 / 10 : ℝ) ≤ min (1 / 3) (1 - 1 / 3) / 2 := by norm_num
    ∃ A : RandQueryAlg 5 (Fin 4),
      (∀ xStar : Fin 4,
        1 - (1 / 10 : ℝ) ≤ A.successProb (fixedNoiseProbs (1 / 3) (1 / 10) hτ0 hτ1 hε0 hε xStar)
          (1 / 3) (1 / 10)) ∧
      (∃ xStar : Fin 4,
        1 - (1 / 10 : ℝ) - (4 : ℝ) ^ (-(1 / 4 : ℝ) / 2) -
            Real.exp (-(1 / 4 : ℝ) ^ 2 * Real.logb 2 (4 : ℝ) / 272) ≤
          A.probQueriesGe (fixedNoiseProbs (1 / 3) (1 / 10) hτ0 hτ1 hε0 hε xStar)
            ((1 - 1 / 4) * Real.logb 2 (4 : ℝ) / bacCapacity (1 / 3) (1 / 10))) ∧
      (Real.logb 2 (4 : ℝ) - binEntropyBits (1 / 10) -
          (1 / 10 : ℝ) * Real.logb 2 (3 : ℝ)) / bacCapacity (1 / 3) (1 / 10) ≤
        (∑ xStar : Fin 4,
          A.expectedQueries (fixedNoiseProbs (1 / 3) (1 / 10) hτ0 hτ1 hε0 hε xStar)) / (4 : ℝ) := by
  have hτ0 : (0 : ℝ) < 1 / 3 := by norm_num
  have hτ1 : (1 / 3 : ℝ) < 1 := by norm_num
  have hε0 : (0 : ℝ) < 1 / 10 := by norm_num
  have hε : (1 / 10 : ℝ) ≤ min (1 / 3) (1 - 1 / 3) / 2 := by norm_num
  have hδ0 : (0 : ℝ) < 1 / 10 := by norm_num
  have hδ1 : (1 / 10 : ℝ) < 1 / 2 := by norm_num
  obtain ⟨_, _, hmain⟩ := bayesianScreeningSearch_main
  let A : RandQueryAlg 5 (Fin 4) :=
    RandQueryAlg.ofTree (bayesianScreeningSearchTree (by norm_num : 2 ≤
      5) (1 / 3) (1 / 10) (1 / 10))
  have hsucc : ∀ xStar : Fin 4,
      1 - (1 / 10 : ℝ) ≤ A.successProb (fixedNoiseProbs (1 / 3) (1 / 10) hτ0 hτ1 hε0 hε xStar)
        (1 / 3) (1 / 10) := by
    intro xStar
    have h := (hmain (fixedNoiseInstance (n := 5) (by norm_num) (1 / 3) (1 / 10)
      hτ0 hτ1 hε0 hε xStar) hτ0 hτ1 hε0 hε hδ0 hδ1).2
    rwa [fixedNoiseInstance_probs] at h
  have hsc := (strongConverse_repaired (n := 5) (by norm_num) hτ0 hτ1 hε0 hε
    (show (0 : ℝ) < 1 / 4 by norm_num) (show (1 / 4 : ℝ) < 1 by norm_num) A hsucc).2
  have hwc := weakConverse_fano (n := 5) (by norm_num) hτ0 hτ1 hε0 hε (by norm_num) A hsucc
  refine ⟨A, hsucc, ?_, ?_⟩
  · simpa using hsc
  · simpa using hwc

end Papers.arxiv_2311_00840
