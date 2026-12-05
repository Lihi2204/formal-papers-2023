module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haim Kaplan, Matthew J. Katz, Rachel Saban,
   Micha Sharir, "The Unweighted and Weighted Reverse Shortest Path Problem for Disk Graphs",
   arXiv:2307.14663, https://arxiv.org/abs/2307.14663. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Papers.arxiv_2307_14663.ParametricSearch
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Randomized interval shrinking and Unweighted RSP optimization (`arXiv:2307.14663`, §§3.2–3.4)

This module formalizes:
1. Las Vegas randomized interval shrinking (`IntervalShrinker` over `PMF`) composed with the
   verified bifurcation search (`rspCombined`, `rspExpectedTime`, `rspCombined_spec`) and the
   balanced master theorems `rsp_master_five_fourths` (`O*(n^{5/4})`, `L = ⌈n^{1/2}⌉`) and
   `rsp_master_six_fifths` (`O*(n^{6/5})`, `L = ⌈n^{2/5}⌉`), which are reused by both the
   unweighted RSP theorem (Theorem 2) and the weighted RSP theorem (Theorem 5).
2. A concrete parametric BFS compiler `compileThresholdBFS` producing a `ParamProg Bool` whose
   critical values lie strictly in the graph family's critical set and whose `maxCost` is
   `O(n · opCost)`, instantiated for all four unweighted graph models:
   - proximity graphs (`compileProximityBFS`, `proximityCritValues`),
   - additively scaled intersection graphs (`compileAddScaleBFS`, `addScaleCritValues`),
   - multiplicatively scaled intersection graphs (`compileMulScaleBFS`, `mulScaleCritValues`),
   - unit disk graphs (`compileUnitDiskBFS`, `unitDiskCritValues`).
3. **Theorem 2** (`thm:gen-unweighted2`, `main.tex:567-571`): `gen_unweighted2`, proving exact
   Las Vegas `O*(n^{5/4})` randomized expected time for all arbitrary-disk variants and
   `O*(n^{6/5})` randomized expected time for unit disks.

## Main definitions

* `Papers.arxiv_2307_14663.IntervalShrinker`, `rspCombined`, `rspExpectedTime`: Las Vegas
  interval shrinking composed with balanced bifurcation.
* `Papers.arxiv_2307_14663.compileThresholdBFS`: general parametric BFS compiler into
  `ParamProg Bool`.
* `Papers.arxiv_2307_14663.compileProximityBFS`, `compileAddScaleBFS`, `compileMulScaleBFS`,
  `compileUnitDiskBFS`: compiled parametric decision programs for all four unweighted variants.

## Main results

* `Papers.arxiv_2307_14663.rspCombined_spec`: exact Las Vegas correctness and expected cost
  composition of interval shrinking + bifurcation.
* `Papers.arxiv_2307_14663.rsp_master_five_fourths`,
  `Papers.arxiv_2307_14663.rsp_master_six_fifths`: master `O*(n^{5/4})` and `O*(n^{6/5})`
  expected-time theorems.
* `Papers.arxiv_2307_14663.gen_unweighted2`: Theorem 2 (`thm:gen-unweighted2`,
  `main.tex:567-571`).
-/

public section

namespace Papers.arxiv_2307_14663

open Filter Asymptotics
open scoped NNReal ENNReal

/-! ### Randomized interval shrinking (`PMF`) and master `O*` RSP theorems -/

/-- A Las Vegas randomized interval-shrinking procedure (`main.tex:246-251, 347-393`): given
critical set `Crit`, true optimum `rStar`, and threshold `L`, draws a random bracket `(lo, hi)`
and random step cost `cost` from a `PMF` such that every outcome in the support brackets `rStar`
strictly inside `(lo, hi)` with at most `L` critical values in `(lo, hi)`. -/
structure IntervalShrinker (Crit : Finset ℝ) (rStar : ℝ) (L : ℕ) where
  /-- Joint distribution over `(lo, hi, cost)`. -/
  dist : PMF (ℝ × ℝ × ℕ)
  /-- Every outcome in the support strictly brackets `rStar`. -/
  brackets : ∀ x ∈ dist.support, x.1 < rStar ∧ rStar < x.2.1
  /-- Every outcome in the support retains at most `L` critical values strictly inside
  `(lo, hi)`. -/
  card_le : ∀ x ∈ dist.support,
    (Crit.filter (fun c => x.1 < c ∧ c < x.2.1)).card ≤ L

/-- A shrinker on `Crit` whose lower bracket endpoint is always nonnegative automatically lifts to
`insert 0 Crit` without increasing the critical-value count in `(lo, hi)`. -/
noncomputable def IntervalShrinker.ofNonneg {Crit : Finset ℝ} {rStar : ℝ} {L : ℕ}
    (sh : IntervalShrinker Crit rStar L)
    (hlo0 : ∀ x ∈ sh.dist.support, 0 ≤ x.1) :
    IntervalShrinker (insert (0 : ℝ) Crit) rStar L where
  dist := sh.dist
  brackets := sh.brackets
  card_le x hx := by
    have heq : (insert (0 : ℝ) Crit).filter (fun c => x.1 < c ∧ c < x.2.1) =
        Crit.filter (fun c => x.1 < c ∧ c < x.2.1) := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hc, h1, h2⟩
        · linarith [hlo0 x hx]
        · exact ⟨hc, h1, h2⟩
      · rintro ⟨hc, h1, h2⟩
        exact ⟨Or.inr hc, h1, h2⟩
    rw [heq]
    exact sh.card_le x hx

/-- Expected cost of an `IntervalShrinker` in `ℝ≥0∞`. -/
noncomputable def IntervalShrinker.expectedCost {Crit : Finset ℝ} {rStar : ℝ} {L : ℕ}
    (sh : IntervalShrinker Crit rStar L) : ℝ≥0∞ :=
  ∑' x : ℝ × ℝ × ℕ, sh.dist x * (x.2.2 : ℝ≥0∞)

/-- Expected cost of a deterministic (`PMF.pure`) interval shrinker equals its step cost. -/
theorem IntervalShrinker.expectedCost_of_pure {Crit : Finset ℝ} {rStar : ℝ} {L : ℕ}
    (sh : IntervalShrinker Crit rStar L) {lo hi : ℝ} {cost : ℕ}
    (hpure : sh.dist = PMF.pure (lo, hi, cost)) :
    sh.expectedCost = (cost : ℝ≥0∞) := by
  simp only [IntervalShrinker.expectedCost, hpure, PMF.pure_apply, ite_mul, one_mul, zero_mul,
    tsum_ite_eq]

/-- Combined Las Vegas RSP algorithm (interval shrinking followed by balanced bifurcation):
returns a `PMF` over `(outputValue, totalCost)`. -/
noncomputable def rspCombined {Crit : Finset ℝ} {rStar : ℝ} {L : ℕ}
    (sh : IntervalShrinker Crit rStar L) (n D : ℕ) (p₀ : ParamProg Bool) : PMF (ℝ × ℕ) :=
  sh.dist.map fun x =>
    let b := runBifurcation n L D x.1 x.2.1 p₀
    (b.1, x.2.2 + b.2)

/-- Expected total running time of `rspCombined` in `ℝ≥0∞`. -/
noncomputable def rspExpectedTime {Crit : Finset ℝ} {rStar : ℝ} {L : ℕ}
    (sh : IntervalShrinker Crit rStar L) (n D : ℕ) (p₀ : ParamProg Bool) : ℝ≥0∞ :=
  ∑' y : ℝ × ℕ, rspCombined sh n D p₀ y * (y.2 : ℝ≥0∞)

/-- Exact correctness and expected-time composition of `rspCombined`:
every outcome in the support outputs the exact optimum `rStar` (Las Vegas, probability 1), and
the expected total cost is at most
`sh.expectedCost + 200 * D * (√(L · (log₂ n + 1)) + log₂ n + 1)`. -/
theorem rspCombined_spec {Crit : Finset ℝ} {rStar : ℝ} {n L D : ℕ}
    (hn : 2 ≤ n) (hL_le : L ≤ n ^ 2) (hn_le_D : n ≤ D)
    {p₀ : ParamProg Bool} (hp₀ : p₀.AllCritsIn Crit) (hcost : p₀.maxCost ≤ D)
    (hdec : ∀ r : ℝ, p₀.eval r = true ↔ rStar ≤ r)
    (sh : IntervalShrinker Crit rStar L) :
    (∀ y ∈ (rspCombined sh n D p₀).support, y.1 = rStar) ∧
    rspExpectedTime sh n D p₀ ≤
      sh.expectedCost +
        ((200 * D * (Nat.sqrt (L * (Nat.log 2 n + 1)) + (Nat.log 2 n + 1)) : ℕ) : ℝ≥0∞) := by
  set B : ℕ := 200 * D * (Nat.sqrt (L * (Nat.log 2 n + 1)) + (Nat.log 2 n + 1))
  have hpoint : ∀ x ∈ sh.dist.support,
      (runBifurcation n L D x.1 x.2.1 p₀).1 = rStar ∧
      (runBifurcation n L D x.1 x.2.1 p₀).2 ≤ B := by
    intro x hx
    exact runBifurcation_spec hn hL_le hn_le_D hp₀ hcost hdec
      (sh.brackets x hx).1 (sh.brackets x hx).2 (sh.card_le x hx)
  refine ⟨?_, ?_⟩
  · intro y hy
    rw [rspCombined, PMF.support_map] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact (hpoint x hx).1
  · rw [rspExpectedTime, rspCombined]
    let f : ℝ × ℝ × ℕ → ℝ × ℕ := fun x =>
      let b := runBifurcation n L D x.1 x.2.1 p₀
      (b.1, x.2.2 + b.2)
    have hmap : ∑' y : ℝ × ℕ, (sh.dist.map f) y * (y.2 : ℝ≥0∞) =
        ∑' x : ℝ × ℝ × ℕ, sh.dist x * ((f x).2 : ℝ≥0∞) := by
      classical
      have hstep1 : ∑' y : ℝ × ℕ, (sh.dist.map f) y * (y.2 : ℝ≥0∞) =
          ∑' y : ℝ × ℕ, ∑' x : ℝ × ℝ × ℕ,
            (@ite ℝ≥0∞ (y = f x) (Classical.propDecidable _) (sh.dist x) 0) * (y.2 : ℝ≥0∞) := by
        congr 1; ext y
        rw [PMF.map_apply, ENNReal.tsum_mul_right]
      rw [hstep1, tsum_comm]
      congr 1; ext x
      have h1 : (fun y : ℝ × ℕ =>
            (@ite ℝ≥0∞ (y = f x) (Classical.propDecidable _) (sh.dist x) 0) * (y.2 : ℝ≥0∞)) =
          fun y => if y = f x then sh.dist x * ((f x).2 : ℝ≥0∞) else 0 := by
        ext y; split_ifs with h <;> simp [h]
      rw [h1, tsum_ite_eq]
    rw [hmap]
    calc ∑' x : ℝ × ℝ × ℕ, sh.dist x * ((f x).2 : ℝ≥0∞)
        ≤ ∑' x : ℝ × ℝ × ℕ, (sh.dist x * (x.2.2 : ℝ≥0∞) + sh.dist x * (B : ℝ≥0∞)) := by
          refine tsum_le_tsum fun x => ?_
          by_cases hx : x ∈ sh.dist.support
          · rw [← mul_add]
            have hle : (f x).2 ≤ x.2.2 + B := Nat.add_le_add_left (hpoint x hx).2 x.2.2
            have hle' : ((f x).2 : ℝ≥0∞) ≤ (x.2.2 : ℝ≥0∞) + (B : ℝ≥0∞) := by exact_mod_cast hle
            gcongr
          · have h0 : sh.dist x = 0 := by rwa [PMF.mem_support_iff, not_not] at hx
            simp [h0]
      _ = (∑' x, sh.dist x * (x.2.2 : ℝ≥0∞)) + (∑' x, sh.dist x * (B : ℝ≥0∞)) := tsum_add
      _ = sh.expectedCost + (B : ℝ≥0∞) := by
          rw [IntervalShrinker.expectedCost, ENNReal.tsum_mul_right, sh.dist.tsum_coe, one_mul]

/-- General parametric RSP master bound for arbitrary disks (`O*(n^{5/4})`,
`main.tex:506-512, 871-875`): given any family of critical-value decision programs of cost
`D(n) = O*(n)` and any interval shrinker achieving expected cost `O*(n^{3/2} / L^{1/2})`,
choosing `L(n) = ⌈n^{1/2}⌉` solves the RSP problem exactly (Las Vegas) in `O*(n^{5/4})`
randomized expected time. -/
theorem rsp_master_five_fourths {s : ℕ → ℝ} {D : ℕ → ℕ}
    (hs : IsSubpoly s) (hs0 : ∀ n, 0 ≤ s n)
    (hD_ge : ∀ n, 2 ≤ n → n ≤ D n)
    (hD_star : IsOStar (fun n => (D n : ℝ)) (fun n => (n : ℝ))) :
    let L : ℕ → ℕ := fun n => Nat.ceil ((n : ℝ) ^ (1 / 2 : ℝ))
    ∃ T : ℕ → ℝ, (∀ n, 0 ≤ T n) ∧ IsOStar T (fun n => (n : ℝ) ^ (5 / 4 : ℝ)) ∧
      ∀ (n : ℕ) (Crit : Finset ℝ) (rStar : ℝ) (p₀ : ParamProg Bool)
        (sh : IntervalShrinker Crit rStar (L n)),
        2 ≤ n → p₀.AllCritsIn Crit → p₀.maxCost ≤ D n →
        (∀ r : ℝ, p₀.eval r = true ↔ rStar ≤ r) →
        sh.expectedCost ≤ ENNReal.ofReal
          (s n * ((n : ℝ) ^ (3 / 2 : ℝ) / ((L n : ℝ) ^ (1 / 2 : ℝ)))) →
        (∀ y ∈ (rspCombined sh n (D n) p₀).support, y.1 = rStar) ∧
        rspExpectedTime sh n (D n) p₀ ≤ ENNReal.ofReal (T n) := by
  intro L
  let T : ℕ → ℝ := fun n =>
    s n * ((n : ℝ) ^ (3 / 2 : ℝ) / ((L n : ℝ) ^ (1 / 2 : ℝ))) +
      400 * (((L n : ℝ) ^ (1 / 2 : ℝ)) * (D n : ℝ) * ((Nat.log 2 n + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) +
        (D n : ℝ) * ((Nat.log 2 n + 1 : ℕ) : ℝ))
  refine ⟨T, fun n => by positivity [hs0 n], ?_, ?_⟩
  · have hbal := isOStar_balance_five_fourths hs hD_star
    have hterm2 := isOStar_mul_natLog_of_rpow_ge_one (α := 5 / 4) (by norm_num) hD_star
    refine isOStar_of_le (Eventually.of_forall fun n => by positivity [hs0 n])
      (Eventually.of_forall fun n => ?_)
      (isOStar_add (isOStar_const_mul_left 400 hbal) (isOStar_const_mul_left 400 hterm2))
    simp only [T, L]
    have h0 : 0 ≤ s n * ((n : ℝ) ^ (3 / 2 : ℝ) /
        ((Nat.ceil ((n : ℝ) ^ (1 / 2 : ℝ)) : ℝ) ^ (1 / 2 : ℝ))) := by positivity [hs0 n]
    linarith
  · intro n Crit rStar p₀ sh hn hp₀ hcost hdec hsh
    have hL_le : L n ≤ n ^ 2 := by
      have h1 : (n : ℝ) ^ (1 / 2 : ℝ) ≤ (n : ℝ) := by
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
        calc (n : ℝ) ^ (1 / 2 : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
          _ = (n : ℝ) := Real.rpow_one _
      exact (Nat.ceil_le.mpr h1).trans (Nat.le_self_pow (by norm_num) n)
    have hcomb := rspCombined_spec hn hL_le (hD_ge n hn) hp₀ hcost hdec sh
    refine ⟨hcomb.1, hcomb.2.trans ?_⟩
    have hsqrt_le : ((Nat.sqrt (L n * (Nat.log 2 n + 1)) : ℕ) : ℝ) ≤
        ((L n : ℝ) ^ (1 / 2 : ℝ)) * ((Nat.log 2 n + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by
      have hsq : ((Nat.sqrt (L n * (Nat.log 2 n + 1)) : ℕ) : ℝ) ^ 2 ≤
          (L n : ℝ) * ((Nat.log 2 n + 1 : ℕ) : ℝ) := by
        rw [sq]
        exact_mod_cast Nat.sqrt_le (L n * (Nat.log 2 n + 1))
      have h1 : ((Nat.sqrt (L n * (Nat.log 2 n + 1)) : ℕ) : ℝ) ≤
          Real.sqrt ((L n : ℝ) * ((Nat.log 2 n + 1 : ℕ) : ℝ)) :=
        Real.le_sqrt_of_sq_le hsq
      rw [Real.sqrt_eq_rpow, Real.mul_rpow (by positivity) (by positivity)] at h1
      exact h1
    have hB_real :
        ((200 * D n * (Nat.sqrt (L n * (Nat.log 2 n + 1)) + (Nat.log 2 n + 1)) : ℕ) : ℝ) ≤
        400 * (((L n : ℝ) ^ (1 / 2 : ℝ)) * (D n : ℝ) * ((Nat.log 2 n + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) +
          (D n : ℝ) * ((Nat.log 2 n + 1 : ℕ) : ℝ)) := by
      push_cast at hsqrt_le ⊢
      nlinarith [hsqrt_le, (show (0 : ℝ) ≤ (D n : ℝ) by positivity)]
    have hB_enn :
        ((200 * D n * (Nat.sqrt (L n * (Nat.log 2 n + 1)) + (Nat.log 2 n + 1)) : ℕ) : ℝ≥0∞) ≤
        ENNReal.ofReal (400 * (((L n : ℝ) ^ (1 / 2 : ℝ)) * (D n : ℝ) *
          ((Nat.log 2 n + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) +
          (D n : ℝ) * ((Nat.log 2 n + 1 : ℕ) : ℝ))) := by
      rw [← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal hB_real
    calc sh.expectedCost +
          ((200 * D n * (Nat.sqrt (L n * (Nat.log 2 n + 1)) + (Nat.log 2 n + 1)) : ℕ) : ℝ≥0∞)
        ≤ ENNReal.ofReal (s n * ((n : ℝ) ^ (3 / 2 : ℝ) / ((L n : ℝ) ^ (1 / 2 : ℝ)))) +
          ENNReal.ofReal (400 * (((L n : ℝ) ^ (1 / 2 : ℝ)) * (D n : ℝ) *
            ((Nat.log 2 n + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) +
            (D n : ℝ) * ((Nat.log 2 n + 1 : ℕ) : ℝ))) := add_le_add hsh hB_enn
      _ = ENNReal.ofReal (T n) := by
          rw [← ENNReal.ofReal_add (by positivity [hs0 n]) (by positivity)]

/-- General parametric RSP master bound for unit disks (`O*(n^{6/5})`,
`main.tex:555-565, 874-875`): given any family of critical-value decision programs of cost
`D(n) = O*(n)` and any interval shrinker achieving expected cost `O*(n^{4/3} / L^{1/3})`,
choosing `L(n) = ⌈n^{2/5}⌉` solves the RSP problem exactly (Las Vegas) in `O*(n^{6/5})`
randomized expected time. -/
theorem rsp_master_six_fifths {s : ℕ → ℝ} {D : ℕ → ℕ}
    (hs : IsSubpoly s) (hs0 : ∀ n, 0 ≤ s n)
    (hD_ge : ∀ n, 2 ≤ n → n ≤ D n)
    (hD_star : IsOStar (fun n => (D n : ℝ)) (fun n => (n : ℝ))) :
    let L : ℕ → ℕ := fun n => Nat.ceil ((n : ℝ) ^ (2 / 5 : ℝ))
    ∃ T : ℕ → ℝ, (∀ n, 0 ≤ T n) ∧ IsOStar T (fun n => (n : ℝ) ^ (6 / 5 : ℝ)) ∧
      ∀ (n : ℕ) (Crit : Finset ℝ) (rStar : ℝ) (p₀ : ParamProg Bool)
        (sh : IntervalShrinker Crit rStar (L n)),
        2 ≤ n → p₀.AllCritsIn Crit → p₀.maxCost ≤ D n →
        (∀ r : ℝ, p₀.eval r = true ↔ rStar ≤ r) →
        sh.expectedCost ≤ ENNReal.ofReal
          (s n * ((n : ℝ) ^ (4 / 3 : ℝ) / ((L n : ℝ) ^ (1 / 3 : ℝ)))) →
        (∀ y ∈ (rspCombined sh n (D n) p₀).support, y.1 = rStar) ∧
        rspExpectedTime sh n (D n) p₀ ≤ ENNReal.ofReal (T n) := by
  intro L
  let T : ℕ → ℝ := fun n =>
    s n * ((n : ℝ) ^ (4 / 3 : ℝ) / ((L n : ℝ) ^ (1 / 3 : ℝ))) +
      400 * (((L n : ℝ) ^ (1 / 2 : ℝ)) * (D n : ℝ) * ((Nat.log 2 n + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) +
        (D n : ℝ) * ((Nat.log 2 n + 1 : ℕ) : ℝ))
  refine ⟨T, fun n => by positivity [hs0 n], ?_, ?_⟩
  · have hbal := isOStar_balance_six_fifths hs hD_star
    have hterm2 := isOStar_mul_natLog_of_rpow_ge_one (α := 6 / 5) (by norm_num) hD_star
    refine isOStar_of_le (Eventually.of_forall fun n => by positivity [hs0 n])
      (Eventually.of_forall fun n => ?_)
      (isOStar_add (isOStar_const_mul_left 400 hbal) (isOStar_const_mul_left 400 hterm2))
    simp only [T, L]
    have h0 : 0 ≤ s n * ((n : ℝ) ^ (4 / 3 : ℝ) /
        ((Nat.ceil ((n : ℝ) ^ (2 / 5 : ℝ)) : ℝ) ^ (1 / 3 : ℝ))) := by positivity [hs0 n]
    linarith
  · intro n Crit rStar p₀ sh hn hp₀ hcost hdec hsh
    have hL_le : L n ≤ n ^ 2 := by
      have h1 : (n : ℝ) ^ (2 / 5 : ℝ) ≤ (n : ℝ) := by
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
        calc (n : ℝ) ^ (2 / 5 : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
          _ = (n : ℝ) := Real.rpow_one _
      exact (Nat.ceil_le.mpr h1).trans (Nat.le_self_pow (by norm_num) n)
    have hcomb := rspCombined_spec hn hL_le (hD_ge n hn) hp₀ hcost hdec sh
    refine ⟨hcomb.1, hcomb.2.trans ?_⟩
    have hsqrt_le : ((Nat.sqrt (L n * (Nat.log 2 n + 1)) : ℕ) : ℝ) ≤
        ((L n : ℝ) ^ (1 / 2 : ℝ)) * ((Nat.log 2 n + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by
      have hsq : ((Nat.sqrt (L n * (Nat.log 2 n + 1)) : ℕ) : ℝ) ^ 2 ≤
          (L n : ℝ) * ((Nat.log 2 n + 1 : ℕ) : ℝ) := by
        rw [sq]
        exact_mod_cast Nat.sqrt_le (L n * (Nat.log 2 n + 1))
      have h1 : ((Nat.sqrt (L n * (Nat.log 2 n + 1)) : ℕ) : ℝ) ≤
          Real.sqrt ((L n : ℝ) * ((Nat.log 2 n + 1 : ℕ) : ℝ)) :=
        Real.le_sqrt_of_sq_le hsq
      rw [Real.sqrt_eq_rpow, Real.mul_rpow (by positivity) (by positivity)] at h1
      exact h1
    have hB_real :
        ((200 * D n * (Nat.sqrt (L n * (Nat.log 2 n + 1)) + (Nat.log 2 n + 1)) : ℕ) : ℝ) ≤
        400 * (((L n : ℝ) ^ (1 / 2 : ℝ)) * (D n : ℝ) * ((Nat.log 2 n + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) +
          (D n : ℝ) * ((Nat.log 2 n + 1 : ℕ) : ℝ)) := by
      push_cast at hsqrt_le ⊢
      nlinarith [hsqrt_le, (show (0 : ℝ) ≤ (D n : ℝ) by positivity)]
    have hB_enn :
        ((200 * D n * (Nat.sqrt (L n * (Nat.log 2 n + 1)) + (Nat.log 2 n + 1)) : ℕ) : ℝ≥0∞) ≤
        ENNReal.ofReal (400 * (((L n : ℝ) ^ (1 / 2 : ℝ)) * (D n : ℝ) *
          ((Nat.log 2 n + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) +
          (D n : ℝ) * ((Nat.log 2 n + 1 : ℕ) : ℝ))) := by
      rw [← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal hB_real
    calc sh.expectedCost +
          ((200 * D n * (Nat.sqrt (L n * (Nat.log 2 n + 1)) + (Nat.log 2 n + 1)) : ℕ) : ℝ≥0∞)
        ≤ ENNReal.ofReal (s n * ((n : ℝ) ^ (4 / 3 : ℝ) / ((L n : ℝ) ^ (1 / 3 : ℝ)))) +
          ENNReal.ofReal (400 * (((L n : ℝ) ^ (1 / 2 : ℝ)) * (D n : ℝ) *
            ((Nat.log 2 n + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) +
            (D n : ℝ) * ((Nat.log 2 n + 1 : ℕ) : ℝ))) := add_le_add hsh hB_enn
      _ = ENNReal.ofReal (T n) := by
          rw [← ENNReal.ofReal_add (by positivity [hs0 n]) (by positivity)]

/-! ### General parametric BFS compiler (`compileThresholdBFS`) -/

/-- Repeatedly extracts threshold-adjacent neighbors of `i` in `U` (by minimum threshold value),
comparing the unknown parameter `r` against each minimum threshold and charging `opCost` ticks
per dynamic nearest-neighbor operation. -/
noncomputable def compileExpandThresh {n : ℕ} (opCost : ℕ)
    (hasThresh : Fin n → Fin n → Bool) (thresh : Fin n → Fin n → ℝ) (i : Fin n) :
    ℕ → Finset (Fin n) → List (Fin n) →
    (Finset (Fin n) → List (Fin n) → ParamProg Bool) → ParamProg Bool
  | 0, U, nextL, cont => ParamProg.ticks opCost (cont U nextL)
  | fuel + 1, U, nextL, cont =>
    let cand := U.filter (fun j => hasThresh i j = true)
    match minByFinset cand (thresh i) with
    | none => ParamProg.ticks opCost (cont U nextL)
    | some jStar =>
      let rest := compileExpandThresh opCost hasThresh thresh i fuel
        (U.erase jStar) (jStar :: nextL) cont
      ParamProg.ticks opCost (ParamProg.cmp (thresh i jStar) (cont U nextL) rest rest)

/-- Expands a single frontier vertex `i`: first removes all parameter-independent (`isFreeAdj`)
neighbors in `U`, then extracts all threshold-adjacent neighbors via `compileExpandThresh`. -/
noncomputable def compileExpandDisk {n : ℕ} (opCost : ℕ)
    (isFreeAdj hasThresh : Fin n → Fin n → Bool) (thresh : Fin n → Fin n → ℝ)
    (i : Fin n) (U : Finset (Fin n)) (nextL : List (Fin n))
    (cont : Finset (Fin n) → List (Fin n) → ParamProg Bool) : ParamProg Bool :=
  let freeSet := U.filter (fun j => isFreeAdj i j = true)
  let U₁ := U \ freeSet
  ParamProg.ticks (freeSet.card * opCost)
    (compileExpandThresh opCost hasThresh thresh i U₁.card U₁ (freeSet.toList ++ nextL) cont)

/-- Expands an entire BFS layer `curL` into `nextL`. -/
noncomputable def compileExpandLayer {n : ℕ} (opCost : ℕ)
    (isFreeAdj hasThresh : Fin n → Fin n → Bool) (thresh : Fin n → Fin n → ℝ) :
    List (Fin n) → Finset (Fin n) → List (Fin n) →
    (Finset (Fin n) → List (Fin n) → ParamProg Bool) → ParamProg Bool
  | [], U, nextL, cont => cont U nextL
  | i :: rest, U, nextL, cont =>
    compileExpandDisk opCost isFreeAdj hasThresh thresh i U nextL
      (fun U' nextL' => compileExpandLayer opCost isFreeAdj hasThresh thresh rest U' nextL' cont)

/-- Executes `remLayers` parametric BFS layers starting from frontier `curL` and unvisited set
`U`, returning `decide (t ∉ U_final)`. -/
noncomputable def compileBFSLayers {n : ℕ} (opCost : ℕ)
    (isFreeAdj hasThresh : Fin n → Fin n → Bool) (thresh : Fin n → Fin n → ℝ)
    (t : Fin n) : ℕ → List (Fin n) → Finset (Fin n) → ParamProg Bool
  | 0, _, U => .done (decide (t ∉ U))
  | rem + 1, curL, U =>
    compileExpandLayer opCost isFreeAdj hasThresh thresh curL U []
      (fun U' nextL' => compileBFSLayers opCost isFreeAdj hasThresh thresh t rem nextL' U')

/-- Full parametric BFS decision program for any threshold graph family: returns `false` on
`r < 0`, and runs `min k n` BFS layers from `s` to test `edist s t ≤ k` on `r ≥ 0`. -/
noncomputable def compileThresholdBFS {n : ℕ} (opCost : ℕ)
    (isFreeAdj hasThresh : Fin n → Fin n → Bool) (thresh : Fin n → Fin n → ℝ)
    (s t : Fin n) (k : ℕ) : ParamProg Bool :=
  let core := compileBFSLayers opCost isFreeAdj hasThresh thresh t (min k n) [s]
    (Finset.univ.erase s)
  ParamProg.cmp 0 (.done false) core core

private theorem compileExpandThresh_eval {n : ℕ} (opCost : ℕ)
    (hasThresh : Fin n → Fin n → Bool) (thresh : Fin n → Fin n → ℝ) (i : Fin n)
    (r : ℝ) :
    ∀ (fuel : ℕ) (U : Finset (Fin n)) (nextL : List (Fin n))
      (cont : Finset (Fin n) → List (Fin n) → ParamProg Bool),
      U.card ≤ fuel →
      let N := U.filter (fun j => hasThresh i j = true ∧ thresh i j ≤ r)
      ∃ nextL', (∀ x, x ∈ nextL' ↔ x ∈ nextL ∨ x ∈ N) ∧
        (compileExpandThresh opCost hasThresh thresh i fuel U nextL cont).eval r =
          (cont (U \ N) nextL').eval r := by
  intro fuel
  induction fuel with
  | zero =>
    intro U nextL cont hcard
    have hU : U = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    subst hU
    refine ⟨nextL, by simp, ?_⟩
    simp [compileExpandThresh, ParamProg.eval_ticks]
  | succ fuel ih =>
    intro U nextL cont hcard
    simp only [compileExpandThresh]
    set cand := U.filter (fun j => hasThresh i j = true)
    cases hmin : minByFinset cand (thresh i) with
    | none =>
      have hcand_empty : cand = ∅ := (minByFinset_eq_none_iff cand (thresh i)).mp hmin
      have hN_empty : U.filter (fun j => hasThresh i j = true ∧ thresh i j ≤ r) = ∅ := by
        ext j
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro hjU hht _
        have : j ∈ cand := Finset.mem_filter.mpr ⟨hjU, hht⟩
        rw [hcand_empty] at this
        exact Finset.notMem_empty j this
      refine ⟨nextL, by simp [hN_empty], ?_⟩
      rw [hN_empty, Finset.sdiff_empty, ParamProg.eval_ticks]
    | some jStar =>
      have hj_mem_cand : jStar ∈ cand := minByFinset_mem hmin
      have hj_U : jStar ∈ U := (Finset.mem_filter.mp hj_mem_cand).1
      have hj_ht : hasThresh i jStar = true := (Finset.mem_filter.mp hj_mem_cand).2
      have hj_min : ∀ y ∈ cand, thresh i jStar ≤ thresh i y := fun y hy => minByFinset_le hmin hy
      by_cases hlt : r < thresh i jStar
      · have hN_empty : U.filter (fun j => hasThresh i j = true ∧ thresh i j ≤ r) = ∅ := by
          ext j
          simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          intro hjU hht hle
          have hcand : j ∈ cand := Finset.mem_filter.mpr ⟨hjU, hht⟩
          linarith [hj_min j hcand]
        refine ⟨nextL, ?_, ?_⟩
        · simp [hN_empty]
        · rw [hN_empty, Finset.sdiff_empty, ParamProg.eval_ticks, ParamProg.eval_cmp_lt hlt]
      · have hle_r : thresh i jStar ≤ r := not_lt.mp hlt
        have hcard' : (U.erase jStar).card ≤ fuel := by
          have := Finset.card_erase_of_mem hj_U
          omega
        obtain ⟨nextL', hmem', heval'⟩ := ih (U.erase jStar) (jStar :: nextL) cont hcard'
        set N := U.filter (fun j => hasThresh i j = true ∧ thresh i j ≤ r)
        set N' := (U.erase jStar).filter (fun j => hasThresh i j = true ∧ thresh i j ≤ r)
        have hU_eq : (U.erase jStar) \ N' = U \ N := by
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_filter, N, N']
          by_cases hx : x = jStar
          · subst hx; simp [hj_U, hj_ht, hle_r]
          · simp [hx]
        refine ⟨nextL', ?_, ?_⟩
        · intro x
          rw [hmem', List.mem_cons]
          simp only [Finset.mem_filter, Finset.mem_erase, N, N']
          by_cases hx : x = jStar
          · subst hx; simp [hj_U, hj_ht, hle_r]
          · simp [hx]
        · rw [← hU_eq, ← heval', ParamProg.eval_ticks]
          rcases lt_or_eq_of_le hle_r with hgt | rfl
          · exact ParamProg.eval_cmp_gt hgt _ _ _
          · exact ParamProg.eval_cmp_eq _ _ _

private theorem compileExpandThresh_crits_cost {n : ℕ} {Crit : Finset ℝ} (opCost : ℕ)
    (hasThresh : Fin n → Fin n → Bool) (thresh : Fin n → Fin n → ℝ)
    (hCrit : ∀ u v, hasThresh u v = true → thresh u v ∈ Crit)
    (i : Fin n) (B : ℕ) :
    ∀ (fuel : ℕ) (U : Finset (Fin n)) (nextL : List (Fin n))
      (cont : Finset (Fin n) → List (Fin n) → ParamProg Bool),
      (∀ U' nextL', U' ⊆ U →
        (cont U' nextL').AllCritsIn Crit ∧
        (cont U' nextL').maxCost ≤ B + (nextL'.length + 2 * U'.card) * (opCost + 1)) →
      (compileExpandThresh opCost hasThresh thresh i fuel U nextL cont).AllCritsIn Crit ∧
      (compileExpandThresh opCost hasThresh thresh i fuel U nextL cont).maxCost ≤
        B + (opCost + 1) + (nextL.length + 2 * U.card) * (opCost + 1) := by
  intro fuel
  induction fuel with
  | zero =>
    intro U nextL cont hcont
    have h0 := hcont U nextL Finset.Subset.rfl
    simp only [compileExpandThresh, ParamProg.allCritsIn_ticks, ParamProg.maxCost_ticks]
    exact ⟨h0.1, by omega⟩
  | succ fuel ih =>
    intro U nextL cont hcont
    simp only [compileExpandThresh]
    set cand := U.filter (fun j => hasThresh i j = true)
    cases hmin : minByFinset cand (thresh i) with
    | none =>
      have h0 := hcont U nextL Finset.Subset.rfl
      rw [ParamProg.allCritsIn_ticks, ParamProg.maxCost_ticks]
      exact ⟨h0.1, by omega⟩
    | some jStar =>
      have hj_mem_cand : jStar ∈ cand := minByFinset_mem hmin
      have hj_U : jStar ∈ U := (Finset.mem_filter.mp hj_mem_cand).1
      have hj_ht : hasThresh i jStar = true := (Finset.mem_filter.mp hj_mem_cand).2
      have h0 := hcont U nextL Finset.Subset.rfl
      have hsub : U.erase jStar ⊆ U := Finset.erase_subset jStar U
      have hih := ih (U.erase jStar) (jStar :: nextL) cont
        (fun U' nextL' hU' => hcont U' nextL' (hU'.trans hsub))
      have hcard_pos : 1 ≤ U.card := Finset.one_le_card.mpr ⟨jStar, hj_U⟩
      have hcard_er : (U.erase jStar).card = U.card - 1 := Finset.card_erase_of_mem hj_U
      have hrest_cost :
          (compileExpandThresh opCost hasThresh thresh i fuel
            (U.erase jStar) (jStar :: nextL) cont).maxCost ≤
          B + (nextL.length + 2 * U.card) * (opCost + 1) := by
        have hlen : (jStar :: nextL).length = nextL.length + 1 := rfl
        have hpot : (jStar :: nextL).length + 2 * (U.erase jStar).card + 1 =
            nextL.length + 2 * U.card := by omega
        calc (compileExpandThresh opCost hasThresh thresh i fuel
              (U.erase jStar) (jStar :: nextL) cont).maxCost
            ≤ B + (opCost + 1) +
                ((jStar :: nextL).length + 2 * (U.erase jStar).card) * (opCost + 1) := hih.2
          _ = B + ((jStar :: nextL).length + 2 * (U.erase jStar).card + 1) * (opCost + 1) := by
              ring
          _ = B + (nextL.length + 2 * U.card) * (opCost + 1) := by rw [hpot]
      rw [ParamProg.allCritsIn_ticks, ParamProg.allCritsIn_cmp,
        ParamProg.maxCost_ticks, ParamProg.maxCost_cmp]
      refine ⟨⟨hCrit i jStar hj_ht, h0.1, hih.1, hih.1⟩, ?_⟩
      have hmax : max (cont U nextL).maxCost
          (max (compileExpandThresh opCost hasThresh thresh i fuel
            (U.erase jStar) (jStar :: nextL) cont).maxCost
            (compileExpandThresh opCost hasThresh thresh i fuel
              (U.erase jStar) (jStar :: nextL) cont).maxCost) ≤
          B + (nextL.length + 2 * U.card) * (opCost + 1) :=
        max_le h0.2 (max_le hrest_cost hrest_cost)
      omega

private theorem compileExpandDisk_eval {n : ℕ} (opCost : ℕ)
    (isFreeAdj hasThresh : Fin n → Fin n → Bool) (thresh : Fin n → Fin n → ℝ)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (r : ℝ)
    (hG : ∀ u v, G.Adj u v ↔
      isFreeAdj u v = true ∨ (hasThresh u v = true ∧ thresh u v ≤ r))
    (i : Fin n) (U : Finset (Fin n)) (nextL : List (Fin n))
    (cont : Finset (Fin n) → List (Fin n) → ParamProg Bool) :
    let N := U.filter (fun j => G.Adj i j)
    ∃ nextL', (∀ x, x ∈ nextL' ↔ x ∈ nextL ∨ x ∈ N) ∧
      (compileExpandDisk opCost isFreeAdj hasThresh thresh i U nextL cont).eval r =
        (cont (U \ N) nextL').eval r := by
  simp only [compileExpandDisk, ParamProg.eval_ticks]
  set freeSet := U.filter (fun j => isFreeAdj i j = true)
  set U₁ := U \ freeSet
  obtain ⟨nextL', hmem', heval'⟩ :=
    compileExpandThresh_eval opCost hasThresh thresh i r U₁.card U₁
      (freeSet.toList ++ nextL) cont le_rfl
  set N₁ := U₁.filter (fun j => hasThresh i j = true ∧ thresh i j ≤ r)
  set N := U.filter (fun j => G.Adj i j)
  have hU_eq : U₁ \ N₁ = U \ N := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_filter, hG, U₁, freeSet, N₁, N]
    tauto
  refine ⟨nextL', ?_, ?_⟩
  · intro x
    rw [hmem', List.mem_append, Finset.mem_toList]
    simp only [Finset.mem_filter, Finset.mem_sdiff, hG, U₁, freeSet, N₁, N]
    tauto
  · rw [heval', hU_eq]

private theorem compileExpandDisk_crits_cost {n : ℕ} {Crit : Finset ℝ} (opCost : ℕ)
    (isFreeAdj hasThresh : Fin n → Fin n → Bool) (thresh : Fin n → Fin n → ℝ)
    (hCrit : ∀ u v, hasThresh u v = true → thresh u v ∈ Crit)
    (i : Fin n) (B : ℕ) (U : Finset (Fin n)) (nextL : List (Fin n))
    (cont : Finset (Fin n) → List (Fin n) → ParamProg Bool)
    (hcont : ∀ U' nextL', U' ⊆ U →
      (cont U' nextL').AllCritsIn Crit ∧
      (cont U' nextL').maxCost ≤ B + (nextL'.length + 2 * U'.card) * (opCost + 1)) :
    (compileExpandDisk opCost isFreeAdj hasThresh thresh i U nextL cont).AllCritsIn Crit ∧
    (compileExpandDisk opCost isFreeAdj hasThresh thresh i U nextL cont).maxCost ≤
      B + (opCost + 1) + (nextL.length + 2 * U.card) * (opCost + 1) := by
  simp only [compileExpandDisk, ParamProg.allCritsIn_ticks, ParamProg.maxCost_ticks]
  set freeSet := U.filter (fun j => isFreeAdj i j = true)
  set U₁ := U \ freeSet
  have hsub : U₁ ⊆ U := Finset.sdiff_subset
  have hth := compileExpandThresh_crits_cost opCost hasThresh thresh hCrit i B U₁.card U₁
    (freeSet.toList ++ nextL) cont (fun U' nextL' hU' => hcont U' nextL' (hU'.trans hsub))
  refine ⟨hth.1, ?_⟩
  have hfree_sub : freeSet ⊆ U := Finset.filter_subset _ U
  have hcard_U₁ : U₁.card + freeSet.card = U.card := by
    have := Finset.card_sdiff_add_card_eq_card hfree_sub
    simpa [U₁] using this
  have hlen : (freeSet.toList ++ nextL).length = freeSet.card + nextL.length := by
    rw [List.length_append, Finset.length_toList]
  have hpot : freeSet.card + ((freeSet.toList ++ nextL).length + 2 * U₁.card) =
      nextL.length + 2 * U.card := by omega
  calc (compileExpandThresh opCost hasThresh thresh i U₁.card U₁
          (freeSet.toList ++ nextL) cont).maxCost + freeSet.card * opCost
      ≤ (B + (opCost + 1) + ((freeSet.toList ++ nextL).length + 2 * U₁.card) * (opCost + 1)) +
          freeSet.card * (opCost + 1) := by
        have h1 : freeSet.card * opCost ≤ freeSet.card * (opCost + 1) :=
          Nat.mul_le_mul_left _ (Nat.le_succ _)
        omega
    _ = B + (opCost + 1) +
          (freeSet.card + ((freeSet.toList ++ nextL).length + 2 * U₁.card)) * (opCost + 1) := by
        ring
    _ = B + (opCost + 1) + (nextL.length + 2 * U.card) * (opCost + 1) := by rw [hpot]

private theorem compileExpandLayer_eval {n : ℕ} (opCost : ℕ)
    (isFreeAdj hasThresh : Fin n → Fin n → Bool) (thresh : Fin n → Fin n → ℝ)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (r : ℝ)
    (hG : ∀ u v, G.Adj u v ↔
      isFreeAdj u v = true ∨ (hasThresh u v = true ∧ thresh u v ≤ r)) :
    ∀ (curL : List (Fin n)) (U : Finset (Fin n)) (nextL : List (Fin n))
      (cont : Finset (Fin n) → List (Fin n) → ParamProg Bool),
      let N := U.filter (fun j => ∃ u ∈ curL, G.Adj u j)
      ∃ nextL', (∀ x, x ∈ nextL' ↔ x ∈ nextL ∨ x ∈ N) ∧
        (compileExpandLayer opCost isFreeAdj hasThresh thresh curL U nextL cont).eval r =
          (cont (U \ N) nextL').eval r := by
  intro curL
  induction curL with
  | nil =>
    intro U nextL cont
    refine ⟨nextL, by simp, ?_⟩
    simp [compileExpandLayer]
  | cons i rest ih =>
    intro U nextL cont
    simp only [compileExpandLayer]
    obtain ⟨nextL₁, hmem₁, heval₁⟩ :=
      compileExpandDisk_eval opCost isFreeAdj hasThresh thresh G r hG i U nextL
        (fun U' nextL' => compileExpandLayer opCost isFreeAdj hasThresh thresh rest U' nextL' cont)
    set N_i := U.filter (fun j => G.Adj i j)
    obtain ⟨nextL₂, hmem₂, heval₂⟩ := ih (U \ N_i) nextL₁ cont
    set N_rest := (U \ N_i).filter (fun j => ∃ u ∈ rest, G.Adj u j)
    set N := U.filter (fun j => ∃ u ∈ i :: rest, G.Adj u j)
    have hU_eq : (U \ N_i) \ N_rest = U \ N := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_filter, List.mem_cons, N_i, N_rest, N]
      constructor
      · rintro ⟨⟨hxU, hni⟩, hnr⟩
        refine ⟨hxU, ?_⟩
        rintro ⟨_, u, rfl | hu, hadj⟩
        · exact hni ⟨hxU, hadj⟩
        · exact hnr ⟨⟨hxU, hni⟩, u, hu, hadj⟩
      · rintro ⟨hxU, hn⟩
        refine ⟨⟨hxU, fun ⟨_, hadj⟩ => hn ⟨hxU, i, Or.inl rfl, hadj⟩⟩, ?_⟩
        rintro ⟨_, u, hu, hadj⟩
        exact hn ⟨hxU, u, Or.inr hu, hadj⟩
    refine ⟨nextL₂, ?_, ?_⟩
    · intro x
      rw [hmem₂, hmem₁]
      simp only [Finset.mem_filter, Finset.mem_sdiff, List.mem_cons, N_i, N_rest, N]
      constructor
      · rintro ((hxL | ⟨hxU, hadj⟩) | ⟨⟨hxU, _⟩, u, hu, hadj⟩)
        · exact Or.inl hxL
        · exact Or.inr ⟨hxU, i, Or.inl rfl, hadj⟩
        · exact Or.inr ⟨hxU, u, Or.inr hu, hadj⟩
      · rintro (hxL | ⟨hxU, u, rfl | hu, hadj⟩)
        · exact Or.inl (Or.inl hxL)
        · exact Or.inl (Or.inr ⟨hxU, hadj⟩)
        · by_cases hi : G.Adj i x
          · exact Or.inl (Or.inr ⟨hxU, hi⟩)
          · exact Or.inr ⟨⟨hxU, fun ⟨_, h⟩ => hi h⟩, u, hu, hadj⟩
    · rw [heval₁, heval₂, hU_eq]

private theorem compileExpandLayer_crits_cost {n : ℕ} {Crit : Finset ℝ} (opCost : ℕ)
    (isFreeAdj hasThresh : Fin n → Fin n → Bool) (thresh : Fin n → Fin n → ℝ)
    (hCrit : ∀ u v, hasThresh u v = true → thresh u v ∈ Crit) :
    ∀ (curL : List (Fin n)) (U : Finset (Fin n)) (nextL : List (Fin n))
      (cont : Finset (Fin n) → List (Fin n) → ParamProg Bool),
      (∀ U' nextL', U' ⊆ U →
        (cont U' nextL').AllCritsIn Crit ∧
        (cont U' nextL').maxCost ≤ (nextL'.length + 2 * U'.card) * (opCost + 1)) →
      (compileExpandLayer opCost isFreeAdj hasThresh thresh curL U nextL cont).AllCritsIn Crit ∧
      (compileExpandLayer opCost isFreeAdj hasThresh thresh curL U nextL cont).maxCost ≤
        (curL.length + nextL.length + 2 * U.card) * (opCost + 1) := by
  intro curL
  induction curL with
  | nil =>
    intro U nextL cont hcont
    simpa [compileExpandLayer] using hcont U nextL Finset.Subset.rfl
  | cons i rest ih =>
    intro U nextL cont hcont
    simp only [compileExpandLayer]
    have hd := compileExpandDisk_crits_cost opCost isFreeAdj hasThresh thresh hCrit i
      (rest.length * (opCost + 1)) U nextL
      (fun U' nextL' => compileExpandLayer opCost isFreeAdj hasThresh thresh rest U' nextL' cont)
      (fun U' nextL' hU' => by
        have hr := ih U' nextL' cont (fun U'' nextL'' hU'' => hcont U'' nextL'' (hU''.trans hU'))
        refine ⟨hr.1, ?_⟩
        calc (compileExpandLayer opCost isFreeAdj hasThresh thresh rest U' nextL' cont).maxCost
            ≤ (rest.length + nextL'.length + 2 * U'.card) * (opCost + 1) := hr.2
          _ = rest.length * (opCost + 1) + (nextL'.length + 2 * U'.card) * (opCost + 1) := by ring)
    refine ⟨hd.1, ?_⟩
    calc (compileExpandDisk opCost isFreeAdj hasThresh thresh i U nextL
          (fun U' nextL' =>
            compileExpandLayer opCost isFreeAdj hasThresh thresh rest U' nextL' cont)).maxCost
        ≤ rest.length * (opCost + 1) + (opCost + 1) +
            (nextL.length + 2 * U.card) * (opCost + 1) := hd.2
      _ = ((i :: rest).length + nextL.length + 2 * U.card) * (opCost + 1) := by
          simp only [List.length_cons]; ring

private theorem edist_le_succ_iff {n : ℕ} (G : SimpleGraph (Fin n)) (s x : Fin n) (d : ℕ) :
    G.edist s x ≤ ((d + 1 : ℕ) : ℕ∞) ↔
      G.edist s x ≤ (d : ℕ∞) ∨ (¬ G.edist s x ≤ (d : ℕ∞) ∧
        ∃ u : Fin n, G.edist s u = (d : ℕ∞) ∧ G.Adj u x) := by
  constructor
  · intro hle
    by_cases hd : G.edist s x ≤ (d : ℕ∞)
    · exact Or.inl hd
    · refine Or.inr ⟨hd, ?_⟩
      obtain ⟨p, hp⟩ := (edist_le_iff_exists_walk G s x (d + 1)).mp hle
      have hlen : p.length = d + 1 := by
        by_contra hne
        have : p.length ≤ d := by omega
        exact hd ((edist_le_iff_exists_walk G s x d).mpr ⟨p, this⟩)
      cases hr : p.reverse with
      | nil =>
        have : p.length = 0 := by
          have := congrArg SimpleGraph.Walk.length hr
          simpa using this
        omega
      | @cons _ u _ hadj q =>
        have hq_len : q.reverse.length = d := by
          have := congrArg SimpleGraph.Walk.length hr
          simp only [SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_cons] at this ⊢
          omega
        have hu_le : G.edist s u ≤ (d : ℕ∞) :=
          (edist_le_iff_exists_walk G s u d).mpr ⟨q.reverse, hq_len.le⟩
        have hu_ge : (d : ℕ∞) ≤ G.edist s u := by
          by_contra hlt
          push Not at hlt
          have hne_top : G.edist s u ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top d) hu_le
          lift G.edist s u to ℕ using hne_top with m hm
          have hmd : m < d := by exact_mod_cast hlt
          obtain ⟨q', hq'⟩ := (edist_le_iff_exists_walk G s u m).mp (le_of_eq hm.symm)
          have hle_d : G.edist s x ≤ (d : ℕ∞) :=
            (edist_le_iff_exists_walk G s x d).mpr
              ⟨q'.concat hadj.symm, by rw [SimpleGraph.Walk.length_concat]; omega⟩
          exact hd hle_d
        exact ⟨u, le_antisymm hu_le hu_ge, hadj.symm⟩
  · rintro (hd | ⟨_, u, hu, hadj⟩)
    · exact hd.trans (by exact_mod_cast Nat.le_succ d)
    · obtain ⟨p, hp⟩ := (edist_le_iff_exists_walk G s u d).mp (le_of_eq hu)
      exact (edist_le_iff_exists_walk G s x (d + 1)).mpr
        ⟨p.concat hadj, by rw [SimpleGraph.Walk.length_concat]; omega⟩

private theorem compileBFSLayers_eval {n : ℕ} (opCost : ℕ)
    (isFreeAdj hasThresh : Fin n → Fin n → Bool) (thresh : Fin n → Fin n → ℝ)
    (G : SimpleGraph (Fin n)) (r : ℝ)
    (hG : ∀ u v, G.Adj u v ↔
      isFreeAdj u v = true ∨ (hasThresh u v = true ∧ thresh u v ≤ r))
    (s t : Fin n) :
    ∀ (rem d : ℕ) (curL : List (Fin n)) (U : Finset (Fin n)),
      (∀ x : Fin n, x ∉ U ↔ G.edist s x ≤ (d : ℕ∞)) →
      (∀ x : Fin n, x ∈ curL ↔ G.edist s x = (d : ℕ∞)) →
      ((compileBFSLayers opCost isFreeAdj hasThresh thresh t rem curL U).eval r = true ↔
        G.edist s t ≤ ((d + rem : ℕ) : ℕ∞)) := by
  classical
  intro rem
  induction rem with
  | zero =>
    intro d curL U hU _
    simp only [compileBFSLayers, ParamProg.eval_done, decide_eq_true_eq, Nat.add_zero]
    exact hU t
  | succ rem ih =>
    intro d curL U hU hL
    simp only [compileBFSLayers]
    obtain ⟨nextL', hmem', heval'⟩ :=
      compileExpandLayer_eval opCost isFreeAdj hasThresh thresh G r hG curL U []
        (fun U' nextL' => compileBFSLayers opCost isFreeAdj hasThresh thresh t rem nextL' U')
    rw [heval']
    set N := U.filter (fun j => ∃ u ∈ curL, G.Adj u j)
    have hU' : ∀ x : Fin n, x ∉ U \ N ↔ G.edist s x ≤ ((d + 1 : ℕ) : ℕ∞) := by
      intro x
      rw [edist_le_succ_iff]
      by_cases hxU : x ∈ U
      · simp only [Finset.mem_sdiff, Finset.mem_filter, hxU, true_and, not_not, N]
        have hgt : ¬ G.edist s x ≤ (d : ℕ∞) := fun hle => (hU x).mpr hle hxU
        constructor
        · rintro ⟨u, huL, hadj⟩
          exact Or.inr ⟨hgt, u, (hL u).mp huL, hadj⟩
        · rintro (hle | ⟨_, u, hu, hadj⟩)
          · exact absurd hle hgt
          · exact ⟨u, (hL u).mpr hu, hadj⟩
      · simp only [Finset.mem_sdiff, hxU, false_and, not_false_eq_true, true_iff]
        exact Or.inl ((hU x).mp hxU)
    have hL' : ∀ x : Fin n, x ∈ nextL' ↔ G.edist s x = ((d + 1 : ℕ) : ℕ∞) := by
      intro x
      rw [hmem']
      simp only [List.not_mem_nil, false_or, Finset.mem_filter, N]
      constructor
      · rintro ⟨hxU, u, huL, hadj⟩
        have hgt : ¬ G.edist s x ≤ (d : ℕ∞) := fun hle => (hU x).mpr hle hxU
        have hle : G.edist s x ≤ ((d + 1 : ℕ) : ℕ∞) :=
          (edist_le_succ_iff G s x d).mpr (Or.inr ⟨hgt, u, (hL u).mp huL, hadj⟩)
        have hne_top : G.edist s x ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle
        lift G.edist s x to ℕ using hne_top with m hm
        have h1 : m ≤ d + 1 := by exact_mod_cast hle
        have h2 : ¬ m ≤ d := fun h => hgt (by exact_mod_cast h)
        exact_mod_cast (show m = d + 1 by omega)
      · intro heq
        have hle : G.edist s x ≤ ((d + 1 : ℕ) : ℕ∞) := le_of_eq heq
        have hgt : ¬ G.edist s x ≤ (d : ℕ∞) := by
          rw [heq]; exact_mod_cast (show ¬ (d + 1 ≤ d) by omega)
        rcases (edist_le_succ_iff G s x d).mp hle with hd | ⟨_, u, hu, hadj⟩
        · exact absurd hd hgt
        · exact ⟨by by_contra hn; exact hgt ((hU x).mp hn), u, (hL u).mpr hu, hadj⟩
    have hres := ih (d + 1) nextL' (U \ N) hU' hL'
    rwa [show d + 1 + rem = d + (rem + 1) by omega] at hres

private theorem compileBFSLayers_crits_cost {n : ℕ} {Crit : Finset ℝ} (opCost : ℕ)
    (isFreeAdj hasThresh : Fin n → Fin n → Bool) (thresh : Fin n → Fin n → ℝ)
    (hCrit : ∀ u v, hasThresh u v = true → thresh u v ∈ Crit)
    (t : Fin n) :
    ∀ (rem : ℕ) (curL : List (Fin n)) (U : Finset (Fin n)),
      (compileBFSLayers opCost isFreeAdj hasThresh thresh t rem curL U).AllCritsIn Crit ∧
      (compileBFSLayers opCost isFreeAdj hasThresh thresh t rem curL U).maxCost ≤
        (curL.length + 2 * U.card) * (opCost + 1) := by
  intro rem
  induction rem with
  | zero =>
    intro curL U
    simp only [compileBFSLayers, ParamProg.maxCost_done]
    exact ⟨ParamProg.allCritsIn_done _ _, Nat.zero_le _⟩
  | succ rem ih =>
    intro curL U
    simp only [compileBFSLayers]
    have hl := compileExpandLayer_crits_cost opCost isFreeAdj hasThresh thresh hCrit curL U []
      (fun U' nextL' => compileBFSLayers opCost isFreeAdj hasThresh thresh t rem nextL' U')
      (fun U' nextL' _ => ih nextL' U')
    simpa using hl

private theorem edist_le_min_card_iff {n : ℕ} (G : SimpleGraph (Fin n)) (s t : Fin n) (k : ℕ) :
    G.edist s t ≤ ((min k n : ℕ) : ℕ∞) ↔ G.edist s t ≤ (k : ℕ∞) := by
  constructor
  · intro h
    exact h.trans (by exact_mod_cast Nat.min_le_left k n)
  · intro h
    obtain ⟨p, hp⟩ := (edist_le_iff_exists_walk G s t k).mp h
    let q := p.bypass
    have hq_le_k : q.length ≤ k := (SimpleGraph.Walk.length_bypass_le_length p).trans hp
    have hq_le_n : q.length ≤ n := by
      have hnd : q.support.Nodup := p.bypass_isPath.support_nodup
      have hlen : q.support.length ≤ Fintype.card (Fin n) := hnd.length_le_card
      simp only [SimpleGraph.Walk.length_support, Fintype.card_fin] at hlen
      omega
    exact (edist_le_iff_exists_walk G s t (min k n)).mpr ⟨q, le_min hq_le_k hq_le_n⟩

/-- Exact evaluation, critical-value containment, and `maxCost ≤ (2n + 1)(opCost + 1) + 1`
theorem for `compileThresholdBFS`. -/
theorem compileThresholdBFS_spec {n : ℕ} {Crit : Finset ℝ} (opCost : ℕ)
    (isFreeAdj hasThresh : Fin n → Fin n → Bool) (thresh : Fin n → Fin n → ℝ)
    (hCrit : ∀ u v, hasThresh u v = true → thresh u v ∈ Crit)
    (G : ℝ → SimpleGraph (Fin n))
    (hG : ∀ r : ℝ, 0 ≤ r → ∀ u v, (G r).Adj u v ↔
      isFreeAdj u v = true ∨ (hasThresh u v = true ∧ thresh u v ≤ r))
    (s t : Fin n) (k : ℕ) :
    let p := compileThresholdBFS opCost isFreeAdj hasThresh thresh s t k
    p.AllCritsIn (insert (0 : ℝ) Crit) ∧
    p.maxCost ≤ (2 * n + 1) * (opCost + 1) + 1 ∧
    ∀ r : ℝ, p.eval r = true ↔ 0 ≤ r ∧ (G r).edist s t ≤ (k : ℕ∞) := by
  have hCrit' : ∀ u v, hasThresh u v = true → thresh u v ∈ insert (0 : ℝ) Crit :=
    fun u v h => Finset.mem_insert_of_mem (hCrit u v h)
  have hcore := compileBFSLayers_crits_cost opCost isFreeAdj hasThresh thresh hCrit' t
    (min k n) [s] (Finset.univ.erase s)
  refine ⟨?_, ?_, ?_⟩
  · simp only [compileThresholdBFS, ParamProg.allCritsIn_cmp]
    exact ⟨Finset.mem_insert_self _ _, ParamProg.allCritsIn_done _ _, hcore.1, hcore.1⟩
  · simp only [compileThresholdBFS, ParamProg.maxCost_cmp, ParamProg.maxCost_done]
    have hcard : (Finset.univ.erase s : Finset (Fin n)).card ≤ n := by
      have := Finset.card_erase_le (s := (Finset.univ : Finset (Fin n))) (a := s)
      simp
    have hmax : (compileBFSLayers opCost isFreeAdj hasThresh thresh t (min k n) [s]
        (Finset.univ.erase s)).maxCost ≤ (2 * n + 1) * (opCost + 1) := by
      refine hcore.2.trans ?_
      refine Nat.mul_le_mul_right (opCost + 1) ?_
      simp only [List.length_singleton]
      omega
    have : max 0 (max (compileBFSLayers opCost isFreeAdj hasThresh thresh t (min k n) [s]
        (Finset.univ.erase s)).maxCost
        (compileBFSLayers opCost isFreeAdj hasThresh thresh t (min k n) [s]
          (Finset.univ.erase s)).maxCost) ≤ (2 * n + 1) * (opCost + 1) :=
      max_le (Nat.zero_le _) (max_le hmax hmax)
    omega
  · intro r
    simp only [compileThresholdBFS]
    by_cases hr0 : r < 0
    · rw [ParamProg.eval_cmp_lt hr0, ParamProg.eval_done]
      simp only [Bool.false_eq_true, false_iff, not_and]
      intro h0; linarith
    · have hr_nonneg : 0 ≤ r := not_lt.mp hr0
      have hU0 : ∀ x : Fin n, x ∉ Finset.univ.erase s ↔ (G r).edist s x ≤ ((0 : ℕ) : ℕ∞) := by
        intro x
        rw [Nat.cast_zero, nonpos_iff_eq_zero, SimpleGraph.edist_eq_zero_iff]
        simp [eq_comm]
      have hL0 : ∀ x : Fin n, x ∈ ([s] : List (Fin n)) ↔ (G r).edist s x = ((0 : ℕ) : ℕ∞) := by
        intro x
        rw [List.mem_singleton, Nat.cast_zero, SimpleGraph.edist_eq_zero_iff, eq_comm]
      have hev := compileBFSLayers_eval opCost isFreeAdj hasThresh thresh (G r) r (hG r hr_nonneg)
        s t (min k n) 0 [s] (Finset.univ.erase s) hU0 hL0
      simp only [zero_add, edist_le_min_card_iff] at hev
      rcases lt_or_eq_of_le hr_nonneg with hgt | rfl
      · rw [ParamProg.eval_cmp_gt hgt, hev]
        simp [hr_nonneg]
      · rw [ParamProg.eval_cmp_eq, hev]
        simp

/-! ### Compiled parametric decision programs for all four unweighted variants -/

/-- Default per-operation cost bound `(log₂ n + 1)^4` matching Theorem 1 (`O(n log^4 n)`). -/
def arbDiskOpCost (n : ℕ) : ℕ :=
  (Nat.log 2 n + 1) ^ 4

/-- Default per-operation cost bound `log₂ n + 1` matching Theorem 6 (`O(n log n)`). -/
def unitDiskOpCost (n : ℕ) : ℕ :=
  Nat.log 2 n + 1

/-- Decision program cost budget `D_arb(n) = (2n + 1)((log₂ n + 1)^4 + 1) + 1 = O*(n)`. -/
def arbDiskDecisionCost (n : ℕ) : ℕ :=
  (2 * n + 1) * (arbDiskOpCost n + 1) + 1

/-- Decision program cost budget `D_udg(n) = (2n + 1)(log₂ n + 2) + 1 = O*(n)`. -/
def unitDiskDecisionCost (n : ℕ) : ℕ :=
  (2 * n + 1) * (unitDiskOpCost n + 1) + 1

private theorem isOStar_arbDiskDecisionCost :
    IsOStar (fun n => (arbDiskDecisionCost n : ℝ)) (fun n => (n : ℝ)) := by
  have hsub : IsSubpoly (fun n => (((Nat.log 2 n + 1 : ℕ) : ℝ) ^ 4 + 1)) := by
    rw [isSubpoly_iff]
    intro ε hε
    have h1 := (isSubpoly_iff.mp (isSubpoly_natLog_add_one_pow 4)) ε hε
    have h2 : (fun _ : ℕ => (1 : ℝ)) =O[atTop] fun n : ℕ => (n : ℝ) ^ ε := by
      refine IsBigO.of_bound 1 ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
      exact Real.one_le_rpow hn1 hε.le
    exact h1.add h2
  refine isOStar_of_isBigO_mul_isSubpoly hsub (IsBigO.of_bound 4 ?_)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog1 : (1 : ℝ) ≤ ((Nat.log 2 n + 1 : ℕ) : ℝ) ^ 4 := by
    have : (1 : ℝ) ≤ ((Nat.log 2 n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
    exact one_le_pow₀ this
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  simp only [arbDiskDecisionCost, arbDiskOpCost]
  push_cast at hlog1 ⊢
  nlinarith

private theorem isOStar_unitDiskDecisionCost :
    IsOStar (fun n => (unitDiskDecisionCost n : ℝ)) (fun n => (n : ℝ)) := by
  have hsub : IsSubpoly (fun n => (((Nat.log 2 n + 1 : ℕ) : ℝ) + 1)) := by
    rw [isSubpoly_iff]
    intro ε hε
    have h1 : (fun n : ℕ => ((Nat.log 2 n + 1 : ℕ) : ℝ)) =O[atTop]
        fun n : ℕ => (n : ℝ) ^ ε := by
      simpa only [pow_one] using (isSubpoly_iff.mp (isSubpoly_natLog_add_one_pow 1)) ε hε
    have h2 : (fun _ : ℕ => (1 : ℝ)) =O[atTop] fun n : ℕ => (n : ℝ) ^ ε := by
      refine IsBigO.of_bound 1 ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
      exact Real.one_le_rpow hn1 hε.le
    exact h1.add h2
  refine isOStar_of_isBigO_mul_isSubpoly hsub (IsBigO.of_bound 4 ?_)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog1 : (1 : ℝ) ≤ ((Nat.log 2 n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  simp only [unitDiskDecisionCost, unitDiskOpCost]
  push_cast
  nlinarith

/-- Compiled parametric BFS decision program for unweighted proximity graphs
`proximityGraph D r`. -/
noncomputable def compileProximityBFS {n : ℕ} (D : Fin n → Disk) (s t : Fin n) (k : ℕ) :
    ParamProg Bool :=
  compileThresholdBFS (arbDiskOpCost n) (fun _ _ => false) (fun i j => decide (i ≠ j))
    (fun i j => Disk.diskDist (D i) (D j)) s t k

/-- Compiled parametric BFS decision program for additively scaled intersection graphs
`intersectionGraph (fun i => (D i).addScale α)`. -/
noncomputable def compileAddScaleBFS {n : ℕ} (D : Fin n → Disk) (s t : Fin n) (k : ℕ) :
    ParamProg Bool :=
  compileThresholdBFS (arbDiskOpCost n) (fun _ _ => false) (fun i j => decide (i ≠ j))
    (fun i j => (1 / 2 : ℝ) * Disk.diskDist (D i) (D j)) s t k

/-- Compiled parametric BFS decision program for multiplicatively scaled intersection graphs
`intersectionGraph (fun i => (D i).mulScale lam)`. -/
noncomputable def compileMulScaleBFS {n : ℕ} (D : Fin n → Disk) (s t : Fin n) (k : ℕ) :
    ParamProg Bool :=
  compileThresholdBFS (arbDiskOpCost n)
    (fun i j =>
      @decide (i ≠ j ∧ (D i).radius + (D j).radius = 0 ∧ dist (D i).center (D j).center = 0)
        (Classical.propDecidable _))
    (fun i j =>
      @decide (i ≠ j ∧ (0 : ℝ) < (D i).radius + (D j).radius) (Classical.propDecidable _))
    (fun i j => dist (D i).center (D j).center / ((D i).radius + (D j).radius)) s t k

/-- Compiled parametric BFS decision program for unweighted unit disk graphs `unitDiskGraph P r`. -/
noncomputable def compileUnitDiskBFS {n : ℕ} (P : Fin n → Point2D) (s t : Fin n) (k : ℕ) :
    ParamProg Bool :=
  compileThresholdBFS (unitDiskOpCost n) (fun _ _ => false) (fun i j => decide (i ≠ j))
    (fun i j => dist (P i) (P j)) s t k

/-- Specification of `compileProximityBFS`. -/
theorem compileProximityBFS_spec {n : ℕ} (D : Fin n → Disk) (s t : Fin n) (k : ℕ) :
    let p := compileProximityBFS D s t k
    p.AllCritsIn (insert (0 : ℝ) (proximityCritValues D)) ∧
    p.maxCost ≤ arbDiskDecisionCost n ∧
    ∀ r : ℝ, p.eval r = true ↔ 0 ≤ r ∧ (proximityGraph D r).edist s t ≤ (k : ℕ∞) := by
  refine compileThresholdBFS_spec (arbDiskOpCost n) _ _ _ ?_ (proximityGraph D) ?_ s t k
  · intro u v h
    exact diskDist_mem_proximityCritValues D (of_decide_eq_true h)
  · intro r _ u v
    rw [proximityGraph_adj_iff]
    simp

/-- Specification of `compileAddScaleBFS`. -/
theorem compileAddScaleBFS_spec {n : ℕ} (D : Fin n → Disk) (s t : Fin n) (k : ℕ) :
    let p := compileAddScaleBFS D s t k
    p.AllCritsIn (insert (0 : ℝ) (addScaleCritValues D)) ∧
    p.maxCost ≤ arbDiskDecisionCost n ∧
    ∀ r : ℝ, p.eval r = true ↔
      0 ≤ r ∧ (intersectionGraph (fun i => (D i).addScale r.toNNReal)).edist s t ≤ (k : ℕ∞) := by
  refine compileThresholdBFS_spec (arbDiskOpCost n) _ _ _ ?_
    (fun r => intersectionGraph (fun i => (D i).addScale r.toNNReal)) ?_ s t k
  · intro u v h
    exact half_diskDist_mem_addScaleCritValues D (of_decide_eq_true h)
  · intro r hr0 u v
    rw [intersectionGraph_adj_iff]
    simp only [Disk.addScale_center, Disk.addScale_radius, NNReal.coe_add, Real.coe_toNNReal r hr0,
      Bool.false_eq_true, false_or, decide_eq_true_eq, Disk.diskDist_eq_dist]
    constructor <;> rintro ⟨hne, hle⟩ <;> exact ⟨hne, by linarith⟩

/-- Specification of `compileMulScaleBFS`. -/
theorem compileMulScaleBFS_spec {n : ℕ} (D : Fin n → Disk) (s t : Fin n) (k : ℕ) :
    let p := compileMulScaleBFS D s t k
    p.AllCritsIn (insert (0 : ℝ) (mulScaleCritValues D)) ∧
    p.maxCost ≤ arbDiskDecisionCost n ∧
    ∀ r : ℝ, p.eval r = true ↔
      0 ≤ r ∧ (intersectionGraph (fun i => (D i).mulScale r.toNNReal)).edist s t ≤ (k : ℕ∞) := by
  refine compileThresholdBFS_spec (arbDiskOpCost n) _ _ _ ?_
    (fun r => intersectionGraph (fun i => (D i).mulScale r.toNNReal)) ?_ s t k
  · intro u v h
    have h' : u ≠ v ∧ (0 : ℝ) < (D u).radius + (D v).radius := by
      simpa [decide_eq_true_eq] using h
    exact div_mem_mulScaleCritValues D h'.1 h'.2
  · intro r hr0 u v
    rw [intersectionGraph_adj_iff]
    simp only [Disk.mulScale_center, Disk.mulScale_radius, NNReal.coe_mul, Real.coe_toNNReal r hr0,
      decide_eq_true_eq]
    by_cases hsum : (0 : ℝ) < (D u).radius + (D v).radius
    · have hne0 : (D u).radius + (D v).radius ≠ 0 := by
        intro h0
        have : ((D u).radius : ℝ) + ((D v).radius : ℝ) = 0 := by exact_mod_cast h0
        linarith
      constructor
      · rintro ⟨hne, hle⟩
        refine Or.inr ⟨⟨hne, hsum⟩, ?_⟩
        rw [div_le_iff₀ hsum]; linarith
      · rintro (⟨_, h0, _⟩ | ⟨⟨hne, _⟩, hle⟩)
        · exact absurd h0 hne0
        · rw [div_le_iff₀ hsum] at hle
          exact ⟨hne, by linarith⟩
    · have h0r : ((D u).radius : ℝ) + ((D v).radius : ℝ) = 0 := by
        linarith [(D u).radius.coe_nonneg, (D v).radius.coe_nonneg]
      have h0nn : (D u).radius + (D v).radius = 0 := by exact_mod_cast h0r
      have hru : ((D u).radius : ℝ) = 0 := by
        linarith [(D u).radius.coe_nonneg, (D v).radius.coe_nonneg]
      have hrv : ((D v).radius : ℝ) = 0 := by
        linarith [(D u).radius.coe_nonneg, (D v).radius.coe_nonneg]
      constructor
      · rintro ⟨hne, hle⟩
        refine Or.inl ⟨hne, h0nn, ?_⟩
        rw [hru, hrv] at hle
        exact le_antisymm (by linarith) dist_nonneg
      · rintro (⟨hne, _, hd0⟩ | ⟨⟨_, hpos⟩, _⟩)
        · exact ⟨hne, by rw [hd0, hru, hrv]; norm_num⟩
        · exact absurd hpos hsum

/-- Specification of `compileUnitDiskBFS`. -/
theorem compileUnitDiskBFS_spec {n : ℕ} (P : Fin n → Point2D) (s t : Fin n) (k : ℕ) :
    let p := compileUnitDiskBFS P s t k
    p.AllCritsIn (insert (0 : ℝ) (unitDiskCritValues P)) ∧
    p.maxCost ≤ unitDiskDecisionCost n ∧
    ∀ r : ℝ, p.eval r = true ↔ 0 ≤ r ∧ (unitDiskGraph P r).edist s t ≤ (k : ℕ∞) := by
  refine compileThresholdBFS_spec (unitDiskOpCost n) _ _ _ ?_ (unitDiskGraph P) ?_ s t k
  · intro u v h
    exact dist_mem_unitDiskCritValues P (of_decide_eq_true h)
  · intro r _ u v
    rw [unitDiskGraph_adj_iff]
    simp

/-! ### Existence of optima for additive and multiplicative scaling -/

/-- Attainment of the optimal RSP threshold for additively scaled disk intersection graphs. -/
theorem exists_optThreshold_unweighted_addScale {n : ℕ} (D : Fin n → Disk) (s t : Fin n) {k : ℕ}
    (hfeas : ∃ α : ℝ≥0, (intersectionGraph (fun i => (D i).addScale α)).edist s t ≤ (k : ℕ∞)) :
    ∃! αStar : ℝ, 0 ≤ αStar ∧ αStar ∈ insert (0 : ℝ) (addScaleCritValues D) ∧
      (intersectionGraph (fun i => (D i).addScale αStar.toNNReal)).edist s t ≤ (k : ℕ∞) ∧
      ∀ α : ℝ≥0, (intersectionGraph (fun i => (D i).addScale α)).edist s t ≤ (k : ℕ∞) →
        αStar ≤ (α : ℝ) := by
  obtain ⟨αStar, ⟨h0, hmem, hP, hmin⟩, huniq⟩ :=
    exists_optThreshold (addScaleCritValues D)
      (fun r => (intersectionGraph (fun i => (D i).addScale r.toNNReal)).edist s t ≤ (k : ℕ∞))
      (fun r₁ r₂ hr₁ h12 hno => by
        have hle : r₁.toNNReal ≤ r₂.toNNReal := Real.toNNReal_le_toNNReal h12
        have hno' : ∀ c ∈ addScaleCritValues D,
            ¬ ((r₁.toNNReal : ℝ) < c ∧ c ≤ (r₂.toNNReal : ℝ)) := by
          simpa [Real.coe_toNNReal r₁ hr₁, Real.coe_toNNReal r₂ (hr₁.trans h12)] using hno
        rw [intersectionGraph_addScale_eq_of_no_crit D hle hno'])
      (by
        obtain ⟨α, hα⟩ := hfeas
        exact ⟨(α : ℝ), α.coe_nonneg, by simpa using hα⟩)
  refine ⟨αStar, ⟨h0, hmem, hP, fun α hα => hmin α α.coe_nonneg (by simpa using hα)⟩, ?_⟩
  rintro α' ⟨h0', hmem', hP', hmin'⟩
  exact huniq α' ⟨h0', hmem', hP', fun r hr0 hrP => by
    simpa [Real.coe_toNNReal r hr0] using hmin' r.toNNReal hrP⟩

/-- Attainment of the optimal RSP threshold for multiplicatively scaled disk intersection graphs. -/
theorem exists_optThreshold_unweighted_mulScale {n : ℕ} (D : Fin n → Disk) (s t : Fin n) {k : ℕ}
    (hfeas : ∃ lam : ℝ≥0, (intersectionGraph (fun i => (D i).mulScale lam)).edist s t ≤ (k : ℕ∞)) :
    ∃! lamStar : ℝ, 0 ≤ lamStar ∧ lamStar ∈ insert (0 : ℝ) (mulScaleCritValues D) ∧
      (intersectionGraph (fun i => (D i).mulScale lamStar.toNNReal)).edist s t ≤ (k : ℕ∞) ∧
      ∀ lam : ℝ≥0, (intersectionGraph (fun i => (D i).mulScale lam)).edist s t ≤ (k : ℕ∞) →
        lamStar ≤ (lam : ℝ) := by
  obtain ⟨lamStar, ⟨h0, hmem, hP, hmin⟩, huniq⟩ :=
    exists_optThreshold (mulScaleCritValues D)
      (fun r => (intersectionGraph (fun i => (D i).mulScale r.toNNReal)).edist s t ≤ (k : ℕ∞))
      (fun r₁ r₂ hr₁ h12 hno => by
        have hle : r₁.toNNReal ≤ r₂.toNNReal := Real.toNNReal_le_toNNReal h12
        have hno' : ∀ c ∈ mulScaleCritValues D,
            ¬ ((r₁.toNNReal : ℝ) < c ∧ c ≤ (r₂.toNNReal : ℝ)) := by
          simpa [Real.coe_toNNReal r₁ hr₁, Real.coe_toNNReal r₂ (hr₁.trans h12)] using hno
        rw [intersectionGraph_mulScale_eq_of_no_crit D hle hno'])
      (by
        obtain ⟨lam, hlam⟩ := hfeas
        exact ⟨(lam : ℝ), lam.coe_nonneg, by simpa using hlam⟩)
  refine ⟨lamStar, ⟨h0, hmem, hP, fun lam hlam => hmin lam lam.coe_nonneg (by simpa using hlam)⟩,
    ?_⟩
  rintro lam' ⟨h0', hmem', hP', hmin'⟩
  exact huniq lam' ⟨h0', hmem', hP', fun r hr0 hrP => by
    simpa [Real.coe_toNNReal r hr0] using hmin' r.toNNReal hrP⟩

/-! ### Theorem 2 (`thm:gen-unweighted2`, `main.tex:567-571`) -/

/-- **Theorem 2** (`thm:gen-unweighted2`, `main.tex:567-571`): The reverse shortest path problem
for unweighted intersection or proximity graphs of arbitrary disks in the plane (proximity,
additive scaling, and multiplicative scaling variants) is solved exactly (Las Vegas) in
`O*(n^{5/4})` randomized expected time, and in the case of unit disks in `O*(n^{6/5})`
randomized expected time. -/
theorem gen_unweighted2 {s_arb s_udg : ℕ → ℝ}
    (hs_arb : IsSubpoly s_arb) (hs_arb0 : ∀ n, 0 ≤ s_arb n)
    (hs_udg : IsSubpoly s_udg) (hs_udg0 : ∀ n, 0 ≤ s_udg n) :
    let L_arb : ℕ → ℕ := fun n => Nat.ceil ((n : ℝ) ^ (1 / 2 : ℝ))
    let L_udg : ℕ → ℕ := fun n => Nat.ceil ((n : ℝ) ^ (2 / 5 : ℝ))
    (∃ T_arb : ℕ → ℝ, (∀ n, 0 ≤ T_arb n) ∧ IsOStar T_arb (fun n => (n : ℝ) ^ (5 / 4 : ℝ)) ∧
      (∀ (n : ℕ) (D : Fin n → Disk) (s t : Fin n) (k : ℕ) (rStar : ℝ)
        (sh : IntervalShrinker (insert (0 : ℝ) (proximityCritValues D)) rStar (L_arb n)),
        2 ≤ n → 0 ≤ rStar →
        (∀ r : ℝ, 0 ≤ r → ((proximityGraph D r).edist s t ≤ (k : ℕ∞) ↔ rStar ≤ r)) →
        sh.expectedCost ≤ ENNReal.ofReal
          (s_arb n * ((n : ℝ) ^ (3 / 2 : ℝ) / ((L_arb n : ℝ) ^ (1 / 2 : ℝ)))) →
        let p := compileProximityBFS D s t k
        (∀ y ∈ (rspCombined sh n (arbDiskDecisionCost n) p).support, y.1 = rStar) ∧
        rspExpectedTime sh n (arbDiskDecisionCost n) p ≤ ENNReal.ofReal (T_arb n)) ∧
      (∀ (n : ℕ) (D : Fin n → Disk) (s t : Fin n) (k : ℕ) (αStar : ℝ)
        (sh : IntervalShrinker (insert (0 : ℝ) (addScaleCritValues D)) αStar (L_arb n)),
        2 ≤ n → 0 ≤ αStar →
        (∀ α : ℝ≥0,
          ((intersectionGraph (fun i => (D i).addScale α)).edist s t ≤ (k : ℕ∞) ↔
            αStar ≤ (α : ℝ))) →
        sh.expectedCost ≤ ENNReal.ofReal
          (s_arb n * ((n : ℝ) ^ (3 / 2 : ℝ) / ((L_arb n : ℝ) ^ (1 / 2 : ℝ)))) →
        let p := compileAddScaleBFS D s t k
        (∀ y ∈ (rspCombined sh n (arbDiskDecisionCost n) p).support, y.1 = αStar) ∧
        rspExpectedTime sh n (arbDiskDecisionCost n) p ≤ ENNReal.ofReal (T_arb n)) ∧
      (∀ (n : ℕ) (D : Fin n → Disk) (s t : Fin n) (k : ℕ) (lamStar : ℝ)
        (sh : IntervalShrinker (insert (0 : ℝ) (mulScaleCritValues D)) lamStar (L_arb n)),
        2 ≤ n → 0 ≤ lamStar →
        (∀ lam : ℝ≥0,
          ((intersectionGraph (fun i => (D i).mulScale lam)).edist s t ≤ (k : ℕ∞) ↔
            lamStar ≤ (lam : ℝ))) →
        sh.expectedCost ≤ ENNReal.ofReal
          (s_arb n * ((n : ℝ) ^ (3 / 2 : ℝ) / ((L_arb n : ℝ) ^ (1 / 2 : ℝ)))) →
        let p := compileMulScaleBFS D s t k
        (∀ y ∈ (rspCombined sh n (arbDiskDecisionCost n) p).support, y.1 = lamStar) ∧
        rspExpectedTime sh n (arbDiskDecisionCost n) p ≤ ENNReal.ofReal (T_arb n))) ∧
    (∃ T_udg : ℕ → ℝ, (∀ n, 0 ≤ T_udg n) ∧ IsOStar T_udg (fun n => (n : ℝ) ^ (6 / 5 : ℝ)) ∧
      ∀ (n : ℕ) (P : Fin n → Point2D) (s t : Fin n) (k : ℕ) (rStar : ℝ)
        (sh : IntervalShrinker (insert (0 : ℝ) (unitDiskCritValues P)) rStar (L_udg n)),
        2 ≤ n → 0 ≤ rStar →
        (∀ r : ℝ, 0 ≤ r → ((unitDiskGraph P r).edist s t ≤ (k : ℕ∞) ↔ rStar ≤ r)) →
        sh.expectedCost ≤ ENNReal.ofReal
          (s_udg n * ((n : ℝ) ^ (4 / 3 : ℝ) / ((L_udg n : ℝ) ^ (1 / 3 : ℝ)))) →
        let p := compileUnitDiskBFS P s t k
        (∀ y ∈ (rspCombined sh n (unitDiskDecisionCost n) p).support, y.1 = rStar) ∧
        rspExpectedTime sh n (unitDiskDecisionCost n) p ≤ ENNReal.ofReal (T_udg n)) := by
  intro L_arb L_udg
  have hD_arb_ge : ∀ n, 2 ≤ n → n ≤ arbDiskDecisionCost n := fun n _ => by
    simp only [arbDiskDecisionCost, arbDiskOpCost]; nlinarith [Nat.zero_le ((Nat.log 2 n + 1) ^ 4)]
  have hD_udg_ge : ∀ n, 2 ≤ n → n ≤ unitDiskDecisionCost n := fun n _ => by
    simp only [unitDiskDecisionCost, unitDiskOpCost]; nlinarith [Nat.zero_le (Nat.log 2 n)]
  obtain ⟨T_arb, hT_arb0, hT_arb_star, hmaster_arb⟩ :=
    rsp_master_five_fourths hs_arb hs_arb0 hD_arb_ge isOStar_arbDiskDecisionCost
  obtain ⟨T_udg, hT_udg0, hT_udg_star, hmaster_udg⟩ :=
    rsp_master_six_fifths hs_udg hs_udg0 hD_udg_ge isOStar_unitDiskDecisionCost
  refine ⟨⟨T_arb, hT_arb0, hT_arb_star, ?_, ?_, ?_⟩, ⟨T_udg, hT_udg0, hT_udg_star, ?_⟩⟩
  · intro n D s t k rStar sh hn hr0 hiff hsh
    obtain ⟨hcrits, hcost, heval⟩ := compileProximityBFS_spec D s t k
    refine hmaster_arb n _ rStar (compileProximityBFS D s t k) sh hn hcrits hcost ?_ hsh
    intro r
    rw [heval r]
    constructor
    · rintro ⟨hr, hed⟩; exact (hiff r hr).mp hed
    · intro hle; exact ⟨hr0.trans hle, (hiff r (hr0.trans hle)).mpr hle⟩
  · intro n D s t k αStar sh hn hα0 hiff hsh
    obtain ⟨hcrits, hcost, heval⟩ := compileAddScaleBFS_spec D s t k
    refine hmaster_arb n _ αStar (compileAddScaleBFS D s t k) sh hn hcrits hcost ?_ hsh
    intro r
    rw [heval r]
    constructor
    · rintro ⟨hr, hed⟩
      simpa [Real.coe_toNNReal r hr] using (hiff r.toNNReal).mp hed
    · intro hle
      have hr : 0 ≤ r := hα0.trans hle
      exact ⟨hr, (hiff r.toNNReal).mpr (by simpa [Real.coe_toNNReal r hr] using hle)⟩
  · intro n D s t k lamStar sh hn hlam0 hiff hsh
    obtain ⟨hcrits, hcost, heval⟩ := compileMulScaleBFS_spec D s t k
    refine hmaster_arb n _ lamStar (compileMulScaleBFS D s t k) sh hn hcrits hcost ?_ hsh
    intro r
    rw [heval r]
    constructor
    · rintro ⟨hr, hed⟩
      simpa [Real.coe_toNNReal r hr] using (hiff r.toNNReal).mp hed
    · intro hle
      have hr : 0 ≤ r := hlam0.trans hle
      exact ⟨hr, (hiff r.toNNReal).mpr (by simpa [Real.coe_toNNReal r hr] using hle)⟩
  · intro n P s t k rStar sh hn hr0 hiff hsh
    obtain ⟨hcrits, hcost, heval⟩ := compileUnitDiskBFS_spec P s t k
    refine hmaster_udg n _ rStar (compileUnitDiskBFS P s t k) sh hn hcrits hcost ?_ hsh
    intro r
    rw [heval r]
    constructor
    · rintro ⟨hr, hed⟩; exact (hiff r hr).mp hed
    · intro hle; exact ⟨hr0.trans hle, (hiff r (hr0.trans hle)).mpr hle⟩

end Papers.arxiv_2307_14663
