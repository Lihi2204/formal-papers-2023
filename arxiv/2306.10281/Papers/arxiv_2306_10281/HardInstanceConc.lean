module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diptarka Chakraborty, Sourav Chakraborty,
   Gunjan Kumar, Kuldeep S. Meel, "Approximate Model Counting: Is SAT Oracle More Powerful than
   NP Oracle?", arXiv:2306.10281, https://arxiv.org/abs/2306.10281, DOI:
   https://doi.org/10.4230/LIPIcs.ICALP.2023.129. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2306_10281.HardInstance

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tracewise Concentration for the Hard Formula Family

This module formalizes the repaired tracewise concentration lemma (Lemma 3.4) for deterministic
semi-oblivious $q$-query counters on the hard formula
distribution under standard Lean axioms:

- `Papers.arxiv_2306_10281.prob_satisfiesTraceConc_ge`: with probability at least
  $1 - 4 \cdot 2^{3q^2 + 3q} n / n^{(\log n)^4 / 30}$ over $c \sim \mathrm{uniformHashPMF}\, n$,
  every level $\ell \in \mathrm{levelRange}\, n$ satisfies
  `D.SatisfiesTraceConc ℓ (hardFormula ... c)`.
- `Papers.arxiv_2306_10281.prob_satisfiesTraceConc_ge_log_cube`: the corresponding bound with
  denominator $n^{(\log n)^3}$ when $q \le (\log n)^3$ and $10 \le \log n$.

## Source correspondence

Formalizes the repaired Lemma 3.4 (`\label{lem:conc-ine}`, `mainfile.tex:573-609`) of Diptarka
Chakraborty, Sourav Chakraborty, Gunjan Kumar, and Kuldeep S. Meel, *Approximate Model Counting:
Is SAT Oracle More Powerful than NP Oracle?* (`arXiv:2306.10281v1`).

## Formalization Notes

In `mainfile.tex` (`\label{lem:conc-ine}`, lines 573--586), Lemma
3.4 states failure probability $2^{O(q^2)} / n^{(\log n)^4}$, which is refuted by
`conc_ine_exponent_four_counterexample` in `HardInstance`. Here we establish the repaired bound
with denominator $n^{(\log n)^4 / 10}$ (yielding both $n^{(\log n)^4 / 30}$ unconditionally and
$n^{(\log n)^3}$ for $10 \le \log n$).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Real

namespace Papers.arxiv_2306_10281

/-! ### 1. Deterministic Unpunctured Candidate Family (Step A) -/

section CandidateFamily

private abbrev CandParam (i : ℕ) : Type :=
  ((t : Fin i) → StepConfig t.val) × (Fin i → Fin i → Bool) × (Fin (i + 1) → Fin i → Bool)

private lemma one_add_add_two_pow_le (t : ℕ) : 1 + t + 2 ^ t ≤ 2 ^ (t + 1) := by
  induction t with
  | zero => norm_num
  | succ k ih =>
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    have h3 : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by ring
    omega

private lemma sum_range_succ_le_sq (i : ℕ) : (∑ t : Fin i, (t.val + 1)) ≤ i * i := by
  calc (∑ t : Fin i, (t.val + 1))
      ≤ ∑ _t : Fin i, i := Finset.sum_le_sum fun t _ ↦ by omega
    _ = i * i := by simp

private lemma card_candParam_le {q : ℕ} (i : Fin q) :
    Fintype.card (CandParam i.val) ≤ 2 ^ (3 * q ^ 2) := by
  have hi_le : i.val ≤ q := Nat.le_of_lt i.isLt
  have hi1_le : i.val + 1 ≤ q := i.isLt
  have h1 : Fintype.card ((t : Fin i.val) → StepConfig t.val) ≤ 2 ^ (q ^ 2) := by
    rw [Fintype.card_pi]
    calc (∏ t : Fin i.val, Fintype.card (StepConfig t.val))
        = ∏ t : Fin i.val, (1 + t.val + 2 ^ t.val) := by
          refine Finset.prod_congr rfl fun t _ ↦ card_stepConfig t.val
      _ ≤ ∏ t : Fin i.val, 2 ^ (t.val + 1) :=
          Finset.prod_le_prod fun t _ ↦ one_add_add_two_pow_le t.val
      _ = 2 ^ (∑ t : Fin i.val, (t.val + 1)) := by rw [Finset.prod_pow_eq_pow_sum]
      _ ≤ 2 ^ (i.val * i.val) := Nat.pow_le_pow_right (by norm_num) (sum_range_succ_le_sq i.val)
      _ ≤ 2 ^ (q ^ 2) := by
          rw [sq]; exact Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul hi_le hi_le)
  have h2 : Fintype.card (Fin i.val → Fin i.val → Bool) ≤ 2 ^ (q ^ 2) := by
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    rw [← pow_mul, sq]
    exact Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul hi_le hi_le)
  have h3 : Fintype.card (Fin (i.val + 1) → Fin i.val → Bool) ≤ 2 ^ (q ^ 2) := by
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    rw [← pow_mul, sq]
    exact Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul hi_le hi1_le)
  rw [Fintype.card_prod, Fintype.card_prod]
  calc Fintype.card ((t : Fin i.val) → StepConfig t.val) *
        (Fintype.card (Fin i.val → Fin i.val → Bool) *
          Fintype.card (Fin (i.val + 1) → Fin i.val → Bool))
      ≤ 2 ^ (q ^ 2) * (2 ^ (q ^ 2) * 2 ^ (q ^ 2)) :=
        Nat.mul_le_mul h1 (Nat.mul_le_mul h2 h3)
    _ = 2 ^ (3 * q ^ 2) := by ring

private noncomputable def candStepSets {n q : ℕ} (D : DetSemiObliviousCounter n q) (i : Fin q)
    (c : (r : Fin i.val) → StepConfig r.val)
    (sig : Fin i.val → Fin i.val → Bool)
    (E : Fin (i.val + 1) → Fin i.val → Bool) :
    (t : ℕ) → (ht : t ≤ i.val) → Finset (Fin n → Bool)
  | t, ht =>
    let Astar : Fin t → Finset (Fin n → Bool) := fun r ↦
      candStepSets D i c sig E r.val (Nat.le_of_lt (lt_of_lt_of_le r.isLt ht))
    let cPref : (r : Fin t) → StepConfig r.val := fun r ↦
      c ⟨r.val, lt_of_lt_of_le r.isLt ht⟩
    let rCount : (Fin t → Bool) → ℕ := fun b ↦
      (Finset.univ.filter fun m : Fin t ↦
        canonSampleRoot cPref m = some m ∧
        E ⟨t, Nat.lt_succ_of_le ht⟩ ⟨m.val, lt_of_lt_of_le m.isLt ht⟩ = true ∧
        (fun j : Fin t ↦
          sig ⟨m.val, lt_of_lt_of_le m.isLt ht⟩ ⟨j.val, lt_of_lt_of_le j.isLt ht⟩) = b).card
    let kPref := D.policy.kChoice ⟨t, lt_of_le_of_lt ht i.isLt⟩ cPref
    Finset.univ.biUnion fun b : Fin t → Bool ↦
      takeSmallestPerm (D.perm ⟨t, lt_of_le_of_lt ht i.isLt⟩) (atom Astar b)
        (kPref b + rCount b)
termination_by t => t
decreasing_by exact r.isLt

private noncomputable def candRootSet {n q : ℕ} (D : DetSemiObliviousCounter n q) (i : Fin q)
    (p : CandParam i.val) : Finset (Fin n → Bool) :=
  candStepSets D i p.1 p.2.1 p.2.2 i.val le_rfl

private noncomputable def candAtomSet {n q : ℕ} (D : DetSemiObliviousCounter n q) (i : Fin q)
    (p : CandParam i.val) (b : Fin i.val → Bool) : Finset (Fin n → Bool) :=
  candRootSet D i p ∩
    atom (fun r : Fin i.val ↦ candStepSets D i p.1 p.2.1 p.2.2 r.val (Nat.le_of_lt r.isLt)) b

private lemma candStepSets_congr {n q : ℕ} (D : DetSemiObliviousCounter n q) (i : Fin q)
    (c : (r : Fin i.val) → StepConfig r.val)
    {sig₁ sig₂ : Fin i.val → Fin i.val → Bool}
    {E₁ E₂ : Fin (i.val + 1) → Fin i.val → Bool}
    (t : ℕ) (ht : t ≤ i.val)
    (hsig : ∀ m j : Fin i.val, m.val < t → j.val < t → sig₁ m j = sig₂ m j)
    (hE : ∀ (s : Fin (i.val + 1)) (m : Fin i.val), s.val ≤ t → m.val < s.val → E₁ s m = E₂ s m) :
    candStepSets D i c sig₁ E₁ t ht = candStepSets D i c sig₂ E₂ t ht := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    rw [candStepSets.eq_1, candStepSets.eq_1]
    have hA : (fun r : Fin t ↦
          candStepSets D i c sig₁ E₁ r.val (Nat.le_of_lt (lt_of_lt_of_le r.isLt ht))) =
        (fun r : Fin t ↦
          candStepSets D i c sig₂ E₂ r.val (Nat.le_of_lt (lt_of_lt_of_le r.isLt ht))) := by
      funext r
      exact ih r.val r.isLt (Nat.le_of_lt (lt_of_lt_of_le r.isLt ht))
        (fun m j hm hj ↦ hsig m j (lt_trans hm r.isLt) (lt_trans hj r.isLt))
        (fun s m hs hm ↦ hE s m (le_trans hs (Nat.le_of_lt r.isLt)) hm)
    have hE_t : ∀ m : Fin t,
        E₁ ⟨t, Nat.lt_succ_of_le ht⟩ ⟨m.val, lt_of_lt_of_le m.isLt ht⟩ =
        E₂ ⟨t, Nat.lt_succ_of_le ht⟩ ⟨m.val, lt_of_lt_of_le m.isLt ht⟩ := fun m ↦
      hE ⟨t, Nat.lt_succ_of_le ht⟩ ⟨m.val, lt_of_lt_of_le m.isLt ht⟩ le_rfl m.isLt
    have hsig_t : ∀ m j : Fin t,
        sig₁ ⟨m.val, lt_of_lt_of_le m.isLt ht⟩ ⟨j.val, lt_of_lt_of_le j.isLt ht⟩ =
        sig₂ ⟨m.val, lt_of_lt_of_le m.isLt ht⟩ ⟨j.val, lt_of_lt_of_le j.isLt ht⟩ := fun m j ↦
      hsig ⟨m.val, lt_of_lt_of_le m.isLt ht⟩ ⟨j.val, lt_of_lt_of_le j.isLt ht⟩ m.isLt j.isLt
    simp only [hA]
    refine Finset.biUnion_congr rfl fun b _ ↦ ?_
    have hrCount : (Finset.univ.filter fun m : Fin t ↦
          canonSampleRoot (fun r : Fin t ↦ c ⟨r.val, lt_of_lt_of_le r.isLt ht⟩) m = some m ∧
          E₁ ⟨t, Nat.lt_succ_of_le ht⟩ ⟨m.val, lt_of_lt_of_le m.isLt ht⟩ = true ∧
          (fun j : Fin t ↦
            sig₁ ⟨m.val, lt_of_lt_of_le m.isLt ht⟩ ⟨j.val, lt_of_lt_of_le j.isLt ht⟩) = b).card =
        (Finset.univ.filter fun m : Fin t ↦
          canonSampleRoot (fun r : Fin t ↦ c ⟨r.val, lt_of_lt_of_le r.isLt ht⟩) m = some m ∧
          E₂ ⟨t, Nat.lt_succ_of_le ht⟩ ⟨m.val, lt_of_lt_of_le m.isLt ht⟩ = true ∧
          (fun j : Fin t ↦
            sig₂ ⟨m.val, lt_of_lt_of_le m.isLt ht⟩
              ⟨j.val, lt_of_lt_of_le j.isLt ht⟩) = b).card := by
      congr 1
      ext m
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hE_t m]
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨h1, h2, by funext j; rw [← hsig_t m j]; exact congrFun h3 j⟩
      · rintro ⟨h1, h2, h3⟩
        exact ⟨h1, h2, by funext j; rw [hsig_t m j]; exact congrFun h3 j⟩
    rw [hrCount]

private lemma runTracePrefix_takePrefix_ne_zero {n q : ℕ} (D : DetSemiObliviousCounter n q)
    (φ : BooleanCircuit.Formula (Fin n)) :
    ∀ (m : ℕ) (hm : m ≤ q) (tr : StepTrace n m),
      D.runTracePrefix φ m hm tr ≠ 0 →
      (∀ (t : ℕ) (ht : t ≤ m),
        D.runTracePrefix φ t (le_trans ht hm)
          (takePrefix tr.1 t ht, takePrefix tr.2 t ht) ≠ 0) ∧
      (∀ r : Fin m,
        tr.1 r = D.stepQuerySet ⟨r.val, lt_of_lt_of_le r.isLt hm⟩
          (takePrefix tr.1 r.val (Nat.le_of_lt r.isLt),
           takePrefix tr.2 r.val (Nat.le_of_lt r.isLt))) := by
  intro m hm
  induction m with
  | zero =>
    intro tr hpos
    refine ⟨fun t ht ↦ ?_, fun r ↦ Fin.elim0 r⟩
    have ht0 : t = 0 := by omega
    subst ht0
    have hEq : (takePrefix tr.1 0 (Nat.zero_le 0), takePrefix tr.2 0 (Nat.zero_le 0)) =
        (Fin.elim0, Fin.elim0) := by
      ext r <;> exact Fin.elim0 r
    rw [hEq, DetSemiObliviousCounter.runTracePrefix_zero, PMF.pure_apply]
    simp
  | succ m ih =>
    intro tr hpos
    have hpos0 := hpos
    rw [DetSemiObliviousCounter.runTracePrefix_succ, PMF.bind_apply] at hpos
    obtain ⟨tr₀, htr₀⟩ := not_forall.mp (mt tsum_eq_zero_iff.mpr hpos)
    have htr₀_pos : D.runTracePrefix φ m (Nat.le_of_succ_le hm) tr₀ ≠ 0 :=
      left_ne_zero_of_mul htr₀
    have hmap_pos := right_ne_zero_of_mul htr₀
    rw [PMF.map_apply] at hmap_pos
    obtain ⟨ai, hai⟩ := not_forall.mp (mt tsum_eq_zero_iff.mpr hmap_pos)
    by_cases hEq : tr = (Fin.snoc tr₀.1 (D.stepQuerySet ⟨m, hm⟩ tr₀), Fin.snoc tr₀.2 ai)
    · subst hEq
      obtain ⟨ih_pref, ih_q⟩ := ih (Nat.le_of_succ_le hm) tr₀ htr₀_pos
      refine ⟨fun t ht ↦ ?_, fun r ↦ ?_⟩
      · by_cases htm : t = m + 1
        · subst htm
          simpa only [takePrefix_self] using hpos0
        · have ht_le : t ≤ m := by omega
          have hpair : (takePrefix (Fin.snoc tr₀.1 (D.stepQuerySet ⟨m, hm⟩ tr₀)) t ht,
              takePrefix (Fin.snoc tr₀.2 ai) t ht) =
              (takePrefix tr₀.1 t ht_le, takePrefix tr₀.2 t ht_le) :=
            Prod.ext (takePrefix_snoc _ _ t ht_le) (takePrefix_snoc _ _ t ht_le)
          rw [hpair]
          exact ih_pref t ht_le
      · refine Fin.lastCases ?_ (fun r₀ ↦ ?_) r
        · simp only [Fin.snoc_last, Fin.val_last]
          have hpair : (takePrefix (Fin.snoc tr₀.1 (D.stepQuerySet ⟨m, hm⟩ tr₀)) m
                (Nat.le_succ m),
              takePrefix (Fin.snoc tr₀.2 ai) m (Nat.le_succ m)) = tr₀ := by
            ext1 <;> dsimp only <;> rw [takePrefix_snoc _ _ m le_rfl, takePrefix_self]
          rw [hpair]
        · simp only [Fin.snoc_castSucc, Fin.val_castSucc]
          have hpair : (takePrefix (Fin.snoc tr₀.1 (D.stepQuerySet ⟨m, hm⟩ tr₀)) r₀.val
                (Nat.le_of_lt r₀.castSucc.isLt),
              takePrefix (Fin.snoc tr₀.2 ai) r₀.val (Nat.le_of_lt r₀.castSucc.isLt)) =
              (takePrefix tr₀.1 r₀.val (Nat.le_of_lt r₀.isLt),
               takePrefix tr₀.2 r₀.val (Nat.le_of_lt r₀.isLt)) :=
            Prod.ext (takePrefix_snoc _ _ r₀.val (Nat.le_of_lt r₀.isLt))
              (takePrefix_snoc _ _ r₀.val (Nat.le_of_lt r₀.isLt))
          rw [hpair]
          exact ih_q r₀
    · rw [ite_eq_right hEq] at hai
      exact absurd rfl hai

private lemma seenSet_takePrefix_mono {n m : ℕ} (s : Fin m → Option (Fin n → Bool))
    {r t : ℕ} (hrt : r ≤ t) (ht : t ≤ m) :
    seenSet (takePrefix s r (le_trans hrt ht)) ⊆ seenSet (takePrefix s t ht) := by
  intro x hx
  obtain ⟨j, hj⟩ := mem_seenSet_iff.mp hx
  exact mem_seenSet_iff.mpr ⟨⟨j.val, lt_of_lt_of_le j.isLt hrt⟩, by simpa using hj⟩

private lemma atom_takePrefix_sdiff_eq {n q : ℕ} (D : DetSemiObliviousCounter n q)
    (φ : BooleanCircuit.Formula (Fin n)) (i : Fin q) (tr : StepTrace n i.val)
    (htr : D.runTracePrefix φ i.val (Nat.le_of_lt i.isLt) tr ≠ 0)
    (Ustar : (r : ℕ) → r ≤ i.val → Finset (Fin n → Bool))
    {s : ℕ} (hs : s ≤ i.val)
    (hU_eq : ∀ (r : ℕ) (hr : r < s),
      let hri : r < i.val := lt_of_lt_of_le hr hs
      let tr_r : StepTrace n r := (takePrefix tr.1 r (Nat.le_of_lt hri),
        takePrefix tr.2 r (Nat.le_of_lt hri))
      D.stepUnseenSet ⟨r, lt_trans hri i.isLt⟩ tr_r =
        Ustar r (Nat.le_of_lt hri) \ seenSet tr_r.2)
    (b : Fin s → Bool) :
    atom (takePrefix tr.1 s hs) b \ seenSet (takePrefix tr.2 s hs) =
      atom (fun r : Fin s ↦ Ustar r.val (Nat.le_of_lt (lt_of_lt_of_le r.isLt hs))) b \
        seenSet (takePrefix tr.2 s hs) := by
  have hpref := (runTracePrefix_takePrefix_ne_zero D φ i.val (Nat.le_of_lt i.isLt) tr htr).2
  ext y
  simp only [Finset.mem_sdiff, mem_atom_iff, takePrefix_apply]
  refine and_congr_left fun hyS ↦ ?_
  refine forall_congr' fun r ↦ ?_
  have hri : r.val < i.val := lt_of_lt_of_le r.isLt hs
  have hySr : y ∉ seenSet (takePrefix tr.2 r.val (Nat.le_of_lt hri)) := fun h ↦
    hyS (seenSet_takePrefix_mono tr.2 (Nat.le_of_lt r.isLt) hs h)
  have hq := hpref ⟨r.val, hri⟩
  rw [DetSemiObliviousCounter.stepQuerySet_def] at hq
  have hyO : y ∉ D.stepSelectedSet ⟨r.val, lt_trans hri i.isLt⟩
      (takePrefix tr.1 r.val (Nat.le_of_lt hri), takePrefix tr.2 r.val (Nat.le_of_lt hri)) := by
    intro h
    rw [DetSemiObliviousCounter.stepSelectedSet_def] at h
    exact hySr (selectedSeenSet_subset_seenSet _ _ h)
  have hyU : y ∈ tr.1 ⟨r.val, hri⟩ ↔ y ∈ Ustar r.val (Nat.le_of_lt hri) := by
    rw [hq, Finset.mem_union]
    constructor
    · intro hy
      have hyu := hy.resolve_left hyO
      rw [hU_eq r.val r.isLt, Finset.mem_sdiff] at hyu
      exact hyu.1
    · intro hyu
      refine Or.inr ?_
      rw [hU_eq r.val r.isLt, Finset.mem_sdiff]
      exact ⟨hyu, hySr⟩
  by_cases hy : y ∈ Ustar r.val (Nat.le_of_lt hri)
  · rw [decide_eq_true (hyU.mpr hy), decide_eq_true hy]
  · rw [decide_eq_false (mt hyU.mp hy), decide_eq_false hy]

private lemma configPrefix_takePrefix_eq {n m : ℕ} (tr : StepTrace n m) {t : ℕ} (ht : t ≤ m)
    (r : Fin t) :
    configPrefix (takePrefix tr.1 t ht, takePrefix tr.2 t ht) r =
      configPrefix tr ⟨r.val, lt_of_lt_of_le r.isLt ht⟩ := by
  have h1 : takePrefix (takePrefix tr.1 t ht) r.val (Nat.le_of_lt r.isLt) =
      takePrefix tr.1 r.val (Nat.le_of_lt (lt_of_lt_of_le r.isLt ht)) := by
    funext j; simp only [takePrefix_apply]
  have h2 : takePrefix (takePrefix tr.2 t ht) r.val (Nat.le_of_lt r.isLt) =
      takePrefix tr.2 r.val (Nat.le_of_lt (lt_of_lt_of_le r.isLt ht)) := by
    funext j; simp only [takePrefix_apply]
  simp only [configPrefix_def, takePrefix_apply, h1, h2]

private lemma exists_candParam_eq_stepUnseenSet {n q : ℕ} (D : DetSemiObliviousCounter n q)
    (φ : BooleanCircuit.Formula (Fin n)) (i : Fin q) (tr : StepTrace n i.val)
    (htr : D.runTracePrefix φ i.val (Nat.le_of_lt i.isLt) tr ≠ 0) :
    ∃ p : CandParam i.val,
      D.stepUnseenSet i tr = candRootSet D i p \ seenSet tr.2 ∧
      ∀ b : Fin i.val → Bool,
        D.stepUnseenSet i tr ∩ atom tr.1 b = candAtomSet D i p b \ seenSet tr.2 := by
  classical
  let c : (r : Fin i.val) → StepConfig r.val := configPrefix tr
  obtain ⟨hpref_nz, _⟩ :=
    runTracePrefix_takePrefix_ne_zero D φ i.val (Nat.le_of_lt i.isLt) tr htr
  have hbuild : ∀ (t : ℕ) (ht : t ≤ i.val + 1),
      ∃ (sig : Fin i.val → Fin i.val → Bool) (E : Fin (i.val + 1) → Fin i.val → Bool),
        (∀ (r : ℕ) (hr : r < t),
          let hri : r ≤ i.val := by omega
          let tr_r : StepTrace n r := (takePrefix tr.1 r hri, takePrefix tr.2 r hri)
          D.stepUnseenSet ⟨r, lt_of_le_of_lt hri i.isLt⟩ tr_r =
            candStepSets D i c sig E r hri \ seenSet tr_r.2) ∧
        (∀ m j : Fin i.val, m.val + 1 < t → j.val + 1 < t →
          sig m j = match tr.2 m with
            | none => false
            | some x => decide (x ∈ candStepSets D i c sig E j.val (Nat.le_of_lt j.isLt))) := by
    intro t ht
    induction t with
    | zero =>
      exact ⟨fun _ _ ↦ false, fun _ _ ↦ false, fun r hr ↦ absurd hr (Nat.not_lt_zero r),
        fun _ _ hm _ ↦ absurd hm (Nat.not_lt_zero _)⟩
    | succ t ih =>
      obtain ⟨sig₀, E₀, hU₀, hsig₀⟩ := ih (Nat.le_of_succ_le ht)
      have hti : t ≤ i.val := by omega
      let tr_t : StepTrace n t := (takePrefix tr.1 t hti, takePrefix tr.2 t hti)
      have htr_t_nz : D.runTracePrefix φ t (le_trans hti (Nat.le_of_lt i.isLt)) tr_t ≠ 0 :=
        hpref_nz t hti
      have hinv_t := D.runTracePrefix_support_invariant φ t
        (le_trans hti (Nat.le_of_lt i.isLt)) tr_t htr_t_nz
      let cPref : (r : Fin t) → StepConfig r.val := fun r ↦
        c ⟨r.val, lt_of_lt_of_le r.isLt hti⟩
      have hcPref_eq : configPrefix tr_t = cPref := by
        funext r; exact configPrefix_takePrefix_eq tr hti r
      let Astar : Fin t → Finset (Fin n → Bool) := fun r ↦
        candStepSets D i c sig₀ E₀ r.val (Nat.le_of_lt (lt_of_lt_of_le r.isLt hti))
      let perm_t : Equiv.Perm (Fin n → Bool) := D.perm ⟨t, lt_of_le_of_lt hti i.isLt⟩
      let kPref : (Fin t → Bool) → ℕ :=
        D.policy.kChoice ⟨t, lt_of_le_of_lt hti i.isLt⟩ cPref
      have hatom_eq : ∀ b : Fin t → Bool,
          atom tr_t.1 b \ seenSet tr_t.2 = atom Astar b \ seenSet tr_t.2 := fun b ↦
        atom_takePrefix_sdiff_eq D φ i tr htr (candStepSets D i c sig₀ E₀) hti hU₀ b
      have hk_le : ∀ b : Fin t → Bool, kPref b ≤ (atom Astar b \ seenSet tr_t.2).card := fun b ↦ by
        rw [← hatom_eq b, hinv_t.2.2.2 b, hcPref_eq]
        exact D.policy.kChoice_le ⟨t, lt_of_le_of_lt hti i.isLt⟩ cPref b
      let F : (Fin t → Bool) → Finset (Fin n → Bool) := fun b ↦
        (exists_shift_takeSmallestPerm_sdiff perm_t (atom Astar b) (seenSet tr_t.2)
          (hk_le b)).choose
      have hF_spec : ∀ b : Fin t → Bool,
          F b ⊆ atom Astar b ∩ seenSet tr_t.2 ∧
          kPref b + (F b).card ≤ (atom Astar b).card ∧
          takeSmallestPerm perm_t (atom Astar b \ seenSet tr_t.2) (kPref b) =
            takeSmallestPerm perm_t (atom Astar b) (kPref b + (F b).card) \ seenSet tr_t.2 :=
        fun b ↦ by
          have hs := (exists_shift_takeSmallestPerm_sdiff perm_t (atom Astar b) (seenSet tr_t.2)
            (hk_le b)).choose_spec
          exact ⟨hs.1, hs.2.1, hs.2.2.1⟩
      let sig₁ : Fin i.val → Fin i.val → Bool := fun m j ↦
        if hmj : m.val < t ∧ j.val < t ∧ (m.val + 1 = t ∨ j.val + 1 = t) then
          match tr.2 m with
          | none => false
          | some x => decide (x ∈ candStepSets D i c sig₀ E₀ j.val (Nat.le_of_lt j.isLt))
        else sig₀ m j
      let E₁ : Fin (i.val + 1) → Fin i.val → Bool := fun s m ↦
        if hsm : s.val = t ∧ m.val < t then
          match tr.2 m with
          | none => false
          | some x =>
            let bx : Fin t → Bool := fun j ↦ decide (x ∈ Astar j)
            decide (canonSampleRoot cPref ⟨m.val, hsm.2⟩ = some ⟨m.val, hsm.2⟩ ∧ x ∈ F bx)
        else E₀ s m
      have hcand_lt : ∀ (r : ℕ) (hr : r < t) (hri : r ≤ i.val),
          candStepSets D i c sig₁ E₁ r hri = candStepSets D i c sig₀ E₀ r hri := by
        intro r hr hri
        refine candStepSets_congr D i c r hri (fun m j hm hj ↦ ?_) (fun s m hs hm ↦ ?_)
        · have hnot : ¬ (m.val < t ∧ j.val < t ∧ (m.val + 1 = t ∨ j.val + 1 = t)) := by omega
          exact dite_eq_right hnot
        · have hnot : ¬ (s.val = t ∧ m.val < t) := by omega
          exact dite_eq_right hnot
      have hU₁_lt : ∀ (r : ℕ) (hr : r < t),
          let hri : r ≤ i.val := by omega
          let tr_r : StepTrace n r := (takePrefix tr.1 r hri, takePrefix tr.2 r hri)
          D.stepUnseenSet ⟨r, lt_of_le_of_lt hri i.isLt⟩ tr_r =
            candStepSets D i c sig₁ E₁ r hri \ seenSet tr_r.2 := by
        intro r hr hri
        rw [hcand_lt r hr hri]
        exact hU₀ r hr
      have hsig₁_ok : ∀ m j : Fin i.val, m.val + 1 < t + 1 → j.val + 1 < t + 1 →
          sig₁ m j = match tr.2 m with
            | none => false
            | some x =>
              decide (x ∈ candStepSets D i c sig₁ E₁ j.val (Nat.le_of_lt j.isLt)) := by
        intro m j hm hj
        have hjt : j.val < t := by omega
        rw [hcand_lt j.val hjt (Nat.le_of_lt j.isLt)]
        dsimp only [sig₁]
        by_cases hcond : m.val < t ∧ j.val < t ∧ (m.val + 1 = t ∨ j.val + 1 = t)
        · rw [dite_eq_left hcond]
        · rw [dite_eq_right hcond]
          exact hsig₀ m j (by omega) (by omega)
      have hAstar_eq : (fun r : Fin t ↦
            candStepSets D i c sig₁ E₁ r.val (Nat.le_of_lt (lt_of_lt_of_le r.isLt hti))) =
          Astar := by
        funext r
        exact hcand_lt r.val r.isLt (Nat.le_of_lt (lt_of_lt_of_le r.isLt hti))
      have hrCount_eq : ∀ b : Fin t → Bool,
          (Finset.univ.filter fun m : Fin t ↦
            canonSampleRoot cPref m = some m ∧
            E₁ ⟨t, Nat.lt_succ_of_le hti⟩ ⟨m.val, lt_of_lt_of_le m.isLt hti⟩ = true ∧
            (fun j : Fin t ↦
              sig₁ ⟨m.val, lt_of_lt_of_le m.isLt hti⟩ ⟨j.val, lt_of_lt_of_le j.isLt hti⟩) =
              b).card = (F b).card := by
        intro b
        let M := Finset.univ.filter fun m : Fin t ↦
          canonSampleRoot cPref m = some m ∧
          E₁ ⟨t, Nat.lt_succ_of_le hti⟩ ⟨m.val, lt_of_lt_of_le m.isLt hti⟩ = true ∧
          (fun j : Fin t ↦
            sig₁ ⟨m.val, lt_of_lt_of_le m.isLt hti⟩ ⟨j.val, lt_of_lt_of_le j.isLt hti⟩) = b
        have hsig_char : ∀ (m : Fin t) (x : Fin n → Bool),
            tr.2 ⟨m.val, lt_of_lt_of_le m.isLt hti⟩ = some x →
            (fun j : Fin t ↦
              sig₁ ⟨m.val, lt_of_lt_of_le m.isLt hti⟩ ⟨j.val, lt_of_lt_of_le j.isLt hti⟩) =
            fun j : Fin t ↦ decide (x ∈ Astar j) := by
          intro m x hmx
          funext j
          have hsig_mj := hsig₁_ok ⟨m.val, lt_of_lt_of_le m.isLt hti⟩
            ⟨j.val, lt_of_lt_of_le j.isLt hti⟩
            (Nat.add_lt_add_right m.isLt 1) (Nat.add_lt_add_right j.isLt 1)
          rw [hcand_lt j.val j.isLt (Nat.le_of_lt (lt_of_lt_of_le j.isLt hti))] at hsig_mj
          simpa [hmx, Astar] using hsig_mj
        have hE_char : ∀ (m : Fin t) (x : Fin n → Bool),
            tr.2 ⟨m.val, lt_of_lt_of_le m.isLt hti⟩ = some x →
            (E₁ ⟨t, Nat.lt_succ_of_le hti⟩ ⟨m.val, lt_of_lt_of_le m.isLt hti⟩ = true ↔
              canonSampleRoot cPref m = some m ∧ x ∈ F (fun j : Fin t ↦ decide (x ∈ Astar j))) := by
          intro m x hmx
          dsimp only [E₁]
          rw [dite_eq_left ⟨rfl, m.isLt⟩, hmx, decide_eq_true_eq]
        have hmem_some : ∀ m : Fin t, canonSampleRoot cPref m = some m →
            ∃ x : Fin n → Bool, tr.2 ⟨m.val, lt_of_lt_of_le m.isLt hti⟩ = some x := by
          intro m hm
          have hne : tr_t.2 m ≠ none := by
            intro hnone
            have hcn := (hinv_t.2.1 m).mpr hnone
            rw [hcPref_eq] at hcn
            rw [hm] at hcn
            simp at hcn
          cases hval : tr_t.2 m with
          | none => exact absurd hval hne
          | some x => exact ⟨x, by simpa [tr_t, takePrefix_apply] using hval⟩
        let f : (m : Fin t) → m ∈ M → Fin n → Bool := fun m hm ↦
          (hmem_some m (Finset.mem_filter.mp hm).2.1).choose
        have hf_eq : ∀ (m : Fin t) (hm : m ∈ M),
            tr.2 ⟨m.val, lt_of_lt_of_le m.isLt hti⟩ = some (f m hm) :=
          fun m hm ↦ (hmem_some m (Finset.mem_filter.mp hm).2.1).choose_spec
        refine Finset.card_bij f (fun m hm ↦ ?_) (fun m₁ hm₁ m₂ hm₂ hfeq ↦ ?_)
          (fun x hx ↦ ?_)
        · obtain ⟨_, hroot, hEm, hsigm⟩ := Finset.mem_filter.mp hm
          have heq := hf_eq m hm
          have hbx : (fun j : Fin t ↦ decide (f m hm ∈ Astar j)) = b := by
            rw [← hsig_char m (f m hm) heq]; exact hsigm
          have hEx := (hE_char m (f m hm) heq).mp hEm
          rw [hbx] at hEx
          exact hEx.2
        · have h1 := hf_eq m₁ hm₁
          have h2 := hf_eq m₂ hm₂
          rw [hfeq] at h1
          by_contra hne
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
          · have hmin := (hinv_t.2.2.1 m₂ m₂
              (by simpa [hcPref_eq] using (Finset.mem_filter.mp hm₂).2.1)).2.2.2 m₁ hlt
            apply hmin
            simp [tr_t, takePrefix_apply, h1, h2]
          · have hmin := (hinv_t.2.2.1 m₁ m₁
              (by simpa [hcPref_eq] using (Finset.mem_filter.mp hm₁).2.1)).2.2.2 m₂ hgt
            apply hmin
            simp [tr_t, takePrefix_apply, h1, h2]
        · have hx_atom : x ∈ atom Astar b := (Finset.mem_inter.mp ((hF_spec b).1 hx)).1
          have hx_seen : x ∈ seenSet tr_t.2 := (Finset.mem_inter.mp ((hF_spec b).1 hx)).2
          obtain ⟨r₀, hr₀⟩ := mem_seenSet_iff.mp hx_seen
          have hr₀_ne : tr_t.2 r₀ ≠ none := by rw [hr₀]; simp
          have hcn_ne : canonSampleRoot (configPrefix tr_t) r₀ ≠ none := by
            intro hc
            exact hr₀_ne ((hinv_t.2.1 r₀).mp hc)
          cases hcn : canonSampleRoot (configPrefix tr_t) r₀ with
          | none => exact absurd hcn hcn_ne
          | some m₀ =>
            obtain ⟨_, hm₀_eq, _, hm₀_min⟩ := hinv_t.2.2.1 r₀ m₀ hcn
            have hm₀_x : tr_t.2 m₀ = some x := hm₀_eq.trans hr₀
            have hm₀_tr : tr.2 ⟨m₀.val, lt_of_lt_of_le m₀.isLt hti⟩ = some x := by
              simpa [tr_t, takePrefix_apply] using hm₀_x
            have hx_not_prev : x ∉ seenSet (takePrefix tr_t.2 m₀.val (Nat.le_of_lt m₀.isLt)) := by
              intro hmem
              obtain ⟨r', hr'⟩ := mem_seenSet_iff.mp hmem
              have hr'_lt : r'.val < m₀.val := r'.isLt
              have hneq := hm₀_min ⟨r'.val, lt_trans hr'_lt m₀.isLt⟩ hr'_lt
              apply hneq
              rw [hm₀_x]
              simpa [takePrefix_apply] using hr'
            have hcfg_m₀ : configPrefix tr_t m₀ = .unseenAtom
                (fun j ↦ decide (x ∈ takePrefix tr_t.1 m₀.val (Nat.le_of_lt m₀.isLt) j)) := by
              rw [configPrefix_def]
              dsimp only
              rw [hm₀_x]
              exact stepConfigOfSample_some_of_notMem _ _ hx_not_prev
            have hm₀_root : canonSampleRoot cPref m₀ = some m₀ := by
              rw [← hcPref_eq, canonSampleRoot_def, hcfg_m₀]
            have hbx : (fun j : Fin t ↦ decide (x ∈ Astar j)) = b := by
              funext j; exact mem_atom_iff.mp hx_atom j
            have hm₀_E : E₁ ⟨t, Nat.lt_succ_of_le hti⟩ ⟨m₀.val, lt_of_lt_of_le m₀.isLt hti⟩ =
                true := by
              rw [hE_char m₀ x hm₀_tr, hbx]
              exact ⟨hm₀_root, hx⟩
            have hm₀_sig : (fun j : Fin t ↦
                sig₁ ⟨m₀.val, lt_of_lt_of_le m₀.isLt hti⟩ ⟨j.val, lt_of_lt_of_le j.isLt hti⟩) =
                b := by
              rw [hsig_char m₀ x hm₀_tr, hbx]
            have hm₀_M : m₀ ∈ M := Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, hm₀_root, hm₀_E, hm₀_sig⟩
            refine ⟨m₀, hm₀_M, ?_⟩
            have hfm := hf_eq m₀ hm₀_M
            rw [hm₀_tr] at hfm
            exact Option.some.inj hfm.symm
      refine ⟨sig₁, E₁, fun r hr ↦ ?_, hsig₁_ok⟩
      · by_cases hrt : r = t
        · subst r
          change D.stepUnseenSet ⟨t, lt_of_le_of_lt hti i.isLt⟩ tr_t =
            candStepSets D i c sig₁ E₁ t hti \ seenSet tr_t.2
          rw [DetSemiObliviousCounter.stepUnseenSet_def, unseenQuerySet_def, hcPref_eq]
          rw [candStepSets.eq_1]
          simp only [hAstar_eq]
          ext y
          simp only [Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨b, hyb⟩
            rw [hatom_eq b, (hF_spec b).2.2, Finset.mem_sdiff] at hyb
            refine ⟨⟨b, ?_⟩, hyb.2⟩
            rw [hrCount_eq b]
            exact hyb.1
          · rintro ⟨⟨b, hyb⟩, hyS⟩
            refine ⟨b, ?_⟩
            rw [hatom_eq b, (hF_spec b).2.2, Finset.mem_sdiff]
            rw [hrCount_eq b] at hyb
            exact ⟨hyb, hyS⟩
        · exact hU₁_lt r (by omega)
  obtain ⟨sig, E, hU, _⟩ := hbuild (i.val + 1) le_rfl
  let p : CandParam i.val := (c, sig, E)
  have hroot : D.stepUnseenSet i tr = candRootSet D i p \ seenSet tr.2 := by
    have hr := hU i.val (Nat.lt_succ_self i.val)
    have htr_self : (takePrefix tr.1 i.val le_rfl, takePrefix tr.2 i.val le_rfl) = tr :=
      Prod.ext (takePrefix_self _) (takePrefix_self _)
    simpa [candRootSet, p, htr_self] using hr
  refine ⟨p, hroot, fun b ↦ ?_⟩
  have htr_inv := D.runTracePrefix_support_invariant φ i.val (Nat.le_of_lt i.isLt) tr htr
  have hk_le : ∀ b', D.policy.kChoice i (configPrefix tr) b' ≤
      (atom tr.1 b' \ seenSet tr.2).card := fun b' ↦ by
    rw [htr_inv.2.2.2 b']
    exact D.policy.kChoice_le i (configPrefix tr) b'
  have hdisj : Disjoint (D.stepUnseenSet i tr) (seenSet tr.2) := by
    rw [DetSemiObliviousCounter.stepUnseenSet_def]
    exact (mem_candidateUnseenFamily_iff.mp (unseenQuerySet_mem_candidateUnseenFamily
      (D.perm i) hk_le)).1
  have hatom_i : atom tr.1 b \ seenSet tr.2 =
      atom (fun r : Fin i.val ↦ candStepSets D i c sig E r.val (Nat.le_of_lt r.isLt)) b \
        seenSet tr.2 := by
    have ha := atom_takePrefix_sdiff_eq D φ i tr htr (candStepSets D i c sig E) le_rfl
      (fun r hr ↦ hU r (lt_trans hr (Nat.lt_succ_self i.val))) b
    simpa [takePrefix_self] using ha
  calc D.stepUnseenSet i tr ∩ atom tr.1 b
      = D.stepUnseenSet i tr ∩ (atom tr.1 b \ seenSet tr.2) := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_sdiff]
        exact ⟨fun ⟨hx1, hx2⟩ ↦ ⟨hx1, hx2, Finset.disjoint_left.mp hdisj hx1⟩,
          fun ⟨hx1, hx2, _⟩ ↦ ⟨hx1, hx2⟩⟩
    _ = (candRootSet D i p \ seenSet tr.2) ∩
          (atom (fun r : Fin i.val ↦
              candStepSets D i p.1 p.2.1 p.2.2 r.val (Nat.le_of_lt r.isLt)) b \
            seenSet tr.2) := by rw [hroot, hatom_i]
    _ = candAtomSet D i p b \ seenSet tr.2 := by
        rw [candAtomSet]; ext x; simp only [Finset.mem_inter, Finset.mem_sdiff]; tauto

end CandidateFamily

/-! ### 2. Bennett-Type $k$-Wise Chernoff Bound and Three-Regime Set Concentration (Step B) -/

section SetConcentration

private lemma real_exp_0395_le : Real.exp (0.395 : ℝ) ≤ (1.485 : ℝ) := by
  have hb := Real.exp_bound (x := (0.395 : ℝ)) (by norm_num) (n := 5)
  rw [abs_le] at hb
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at hb
  norm_num at hb
  linarith

private lemma log_1485_ge : (0.395 : ℝ) ≤ Real.log (1.485 : ℝ) :=
  (Real.le_log_iff_exp_le (by norm_num)).mpr real_exp_0395_le

private lemma bennett_kwise_tail_le {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [Fintype ι] {k : ℕ} {X : ι → Ω → ℝ}
    (hIndep : IsTuplewiseIndepFun k X μ) (hk_card : k ≤ Fintype.card ι) (s : Finset ι)
    {γ : ℝ} (hγ : 0 < γ) (hm₀ : 0 < ∑ i ∈ s, ∫ ω, X i ω ∂μ)
    (hy6 : 6 ≤ γ * (∑ i ∈ s, ∫ ω, X i ω ∂μ) * Real.log (1 + γ))
    (hyk : γ * (∑ i ∈ s, ∫ ω, X i ω ∂μ) * Real.log (1 + γ) ≤ (k : ℝ))
    (hX : ∀ i ∈ s, Measurable (X i)) (h01 : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1) :
    μ.real {ω | γ * (∑ i ∈ s, ∫ ω', X i ω' ∂μ) ≤
        |∑ i ∈ s, X i ω - ∑ i ∈ s, ∫ ω', X i ω' ∂μ|} ≤
      2 * Real.exp 3 * (γ * (∑ i ∈ s, ∫ ω', X i ω' ∂μ) * Real.log (1 + γ)) *
        Real.exp (-((∑ i ∈ s, ∫ ω', X i ω' ∂μ) * ((1 + γ) * Real.log (1 + γ) - γ))) := by
  let m₀ : ℝ := ∑ i ∈ s, ∫ ω', X i ω' ∂μ
  let a : ℝ := γ * m₀
  let t : ℝ := Real.log (1 + γ)
  let y : ℝ := a * t
  have ha : 0 < a := mul_pos hγ hm₀
  have ht : 0 < t := Real.log_pos (by linarith)
  let m : ℕ := Nat.floor (y / 2)
  have hm : 1 ≤ m := Nat.le_floor (by dsimp [m, y, a, t]; linarith)
  have h2m_le_y : (2 * m : ℝ) ≤ y := by
    have hfl := Nat.floor_le (show 0 ≤ y / 2 by positivity)
    linarith
  have hy_sub_2 : y - 2 < (2 * m : ℝ) := by
    have hlt := Nat.sub_one_lt_floor (y / 2)
    linarith
  have h2m_le_k : 2 * m ≤ k := by
    have hr : ((2 * m : ℕ) : ℝ) ≤ (k : ℝ) := by push_cast; linarith
    exact_mod_cast hr
  have hIndep_m : ∀ u : Finset ι, u ⊆ s → u.card ≤ 2 * m → iIndepFun (fun i : u ↦ X i) μ :=
    fun u _ huc ↦ (hIndep.mono_of_le_card (huc.trans h2m_le_k) hk_card).iIndepFun_finset rfl
  let S : Ω → ℝ := fun ω ↦ ∑ i ∈ s, (X i ω - ∫ ω', X i ω' ∂μ)
  have hS_eq : ∀ ω, ∑ i ∈ s, X i ω - ∑ i ∈ s, ∫ ω', X i ω' ∂μ = S ω := fun ω ↦ by
    dsimp only [S]; rw [Finset.sum_sub_distrib]
  have hS_meas : Measurable (fun ω ↦ S ω ^ (2 * m)) :=
    (Finset.measurable_sum s fun i hi ↦ (hX i hi).sub measurable_const).pow_const (2 * m)
  have hS_int : Integrable (fun ω ↦ S ω ^ (2 * m)) μ := by
    refine Integrable.of_bound hS_meas.aestronglyMeasurable ((s.card : ℝ) ^ (2 * m)) ?_
    have hall : ∀ᵐ ω ∂μ, ∀ i ∈ s, X i ω ∈ Set.Icc (0 : ℝ) 1 :=
      (Filter.eventually_all_finset s).2 h01
    filter_upwards [hall] with ω hω
    rw [Real.norm_eq_abs, abs_pow]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ (2 * m)
    have hint_01 : ∀ i ∈ s, ∫ ω', X i ω' ∂μ ∈ Set.Icc (0 : ℝ) 1 := fun i hi ↦ by
      refine ⟨integral_nonneg_of_ae ((h01 i hi).mono fun _ h ↦ h.1), ?_⟩
      have hfi := Integrable.of_mem_Icc 0 1 (hX i hi).aemeasurable (h01 i hi)
      calc ∫ ω', X i ω' ∂μ ≤ ∫ _ : Ω, (1 : ℝ) ∂μ :=
            integral_mono_ae hfi (integrable_const 1) ((h01 i hi).mono fun _ h ↦ h.2)
        _ = 1 := by simp
    calc |S ω| ≤ ∑ i ∈ s, |X i ω - ∫ ω', X i ω' ∂μ| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ s, (1 : ℝ) := Finset.sum_le_sum fun i hi ↦ by
          have hm_i := hint_01 i hi
          exact abs_le.mpr ⟨by linarith [(hω i hi).1, hm_i.2], by linarith [(hω i hi).2, hm_i.1]⟩
      _ = (s.card : ℝ) := by simp
  have hS_nn : 0 ≤ᵐ[μ] fun ω ↦ S ω ^ (2 * m) :=
    Filter.Eventually.of_forall fun ω ↦ Even.pow_nonneg (even_two_mul m) (S ω)
  have hsub : {ω | a ≤ |∑ i ∈ s, X i ω - ∑ i ∈ s, ∫ ω', X i ω' ∂μ|} ⊆
      {ω | a ^ (2 * m) ≤ S ω ^ (2 * m)} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [hS_eq ω] at hω
    have hpow := pow_le_pow_left₀ ha.le hω (2 * m)
    rwa [Even.pow_abs (even_two_mul m)] at hpow
  have hmarkov := mul_meas_ge_le_integral_of_nonneg hS_nn hS_int (a ^ (2 * m))
  have ha_pow : 0 < a ^ (2 * m) := pow_pos ha (2 * m)
  have hdiv : μ.real {ω | a ≤ |∑ i ∈ s, X i ω - ∑ i ∈ s, ∫ ω', X i ω' ∂μ|} ≤
      (∫ ω, S ω ^ (2 * m) ∂μ) / a ^ (2 * m) := by
    refine (measureReal_mono hsub (measure_ne_top μ _)).trans ?_
    rw [le_div_iff₀ ha_pow, mul_comm]
    exact hmarkov
  have hmgf := integral_sum_sub_pow_even_le_mgf s X m ht hX h01 hIndep_m
  have hfac := factorial_le_exp_mul_pow (r := 2 * m) (by omega)
  have hcast : ((2 * m : ℕ) : ℝ) = (2 * m : ℝ) := by push_cast; rfl
  rw [hcast] at hfac
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hratio_le : ((2 * m : ℝ) / (Real.exp 1 * y)) ^ (2 * m) ≤ Real.exp (-(2 * m : ℝ)) := by
    have hsplit : (2 * m : ℝ) / (Real.exp 1 * y) = ((2 * m : ℝ) / y) * Real.exp (-1) := by
      rw [Real.exp_neg]; field_simp [he_pos.ne', ha.ne', ht.ne']
    have hle1 : (2 * m : ℝ) / y ≤ 1 := (div_le_one (mul_pos ha ht)).mpr h2m_le_y
    have hpow1 : ((2 * m : ℝ) / y) ^ (2 * m) ≤ 1 := pow_le_one₀ (by positivity) hle1
    rw [hsplit, mul_pow, ← Real.exp_nat_mul]
    have hexp_eq : ((2 * m : ℕ) : ℝ) * (-1 : ℝ) = -(2 * m : ℝ) := by push_cast; ring
    rw [hexp_eq]
    simpa using mul_le_mul_of_nonneg_right hpow1 (Real.exp_pos _).le
  have hexp_t : Real.exp t = 1 + γ := Real.exp_log (by linarith)
  have hrate_eq : -(y - m₀ * (Real.exp t - 1 - t)) = -(m₀ * ((1 + γ) * t - γ)) := by
    rw [hexp_t]; dsimp only [y, a]; ring
  have halg : 2 * (Real.exp 1 * (2 * m : ℝ) * ((2 * m : ℝ) / Real.exp 1) ^ (2 * m)) /
      (a * t) ^ (2 * m) =
      2 * Real.exp 1 * (2 * m : ℝ) * ((2 * m : ℝ) / (Real.exp 1 * y)) ^ (2 * m) := by
    simp only [div_pow, mul_pow, y]; field_simp [he_pos.ne', ha.ne', ht.ne']
  calc μ.real {ω | a ≤ |∑ i ∈ s, X i ω - ∑ i ∈ s, ∫ ω', X i ω' ∂μ|}
      ≤ (∫ ω, S ω ^ (2 * m) ∂μ) / a ^ (2 * m) := hdiv
    _ ≤ (2 * ((2 * m).factorial : ℝ) / t ^ (2 * m) *
          Real.exp (m₀ * (Real.exp t - 1 - t))) / a ^ (2 * m) :=
        div_le_div_of_nonneg_right hmgf ha_pow.le
    _ = 2 * ((2 * m).factorial : ℝ) / (a * t) ^ (2 * m) *
          Real.exp (m₀ * (Real.exp t - 1 - t)) := by rw [mul_pow]; ring
    _ ≤ 2 * (Real.exp 1 * (2 * m : ℝ) * ((2 * m : ℝ) / Real.exp 1) ^ (2 * m)) /
          (a * t) ^ (2 * m) * Real.exp (m₀ * (Real.exp t - 1 - t)) := by gcongr
    _ = 2 * Real.exp 1 * (2 * m : ℝ) * ((2 * m : ℝ) / (Real.exp 1 * y)) ^ (2 * m) *
          Real.exp (m₀ * (Real.exp t - 1 - t)) := by rw [halg]
    _ ≤ 2 * Real.exp 1 * y * Real.exp (-(2 * m : ℝ)) *
          Real.exp (m₀ * (Real.exp t - 1 - t)) := by
        have h1 : 2 * Real.exp 1 * (2 * m : ℝ) ≤ 2 * Real.exp 1 * y := by
          have : 0 ≤ 2 * Real.exp 1 := by positivity
          nlinarith
        exact mul_le_mul_of_nonneg_right (mul_le_mul h1 hratio_le (by positivity) (by positivity))
          (Real.exp_pos _).le
    _ = 2 * Real.exp 1 * y * Real.exp (-(2 * m : ℝ) + m₀ * (Real.exp t - 1 - t)) := by
        rw [mul_assoc (2 * Real.exp 1 * y), ← Real.exp_add]
    _ ≤ 2 * Real.exp 1 * y * Real.exp (2 - (y - m₀ * (Real.exp t - 1 - t))) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
    _ = 2 * Real.exp 3 * y * Real.exp (-(y - m₀ * (Real.exp t - 1 - t))) := by
        have hexp3 : Real.exp 1 * Real.exp (2 - (y - m₀ * (Real.exp t - 1 - t))) =
            Real.exp 3 * Real.exp (-(y - m₀ * (Real.exp t - 1 - t))) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        calc 2 * Real.exp 1 * y * Real.exp (2 - (y - m₀ * (Real.exp t - 1 - t)))
            = 2 * y * (Real.exp 1 * Real.exp (2 - (y - m₀ * (Real.exp t - 1 - t)))) := by ring
          _ = 2 * y * (Real.exp 3 * Real.exp (-(y - m₀ * (Real.exp t - 1 - t)))) := by rw [hexp3]
          _ = 2 * Real.exp 3 * y * Real.exp (-(y - m₀ * (Real.exp t - 1 - t))) := by ring
    _ = 2 * Real.exp 3 * y * Real.exp (-(m₀ * ((1 + γ) * t - γ))) := by rw [hrate_eq]

private noncomputable def badLow {n : ℕ} (hn : 1 ≤ n) (q ℓ : ℕ) (hℓ : ℓ ≤ n)
    (W : Finset (Fin n → Bool)) : Set (HashSeed n) :=
  {c : HashSeed n |
    expectedCount W ℓ < (1 + (q : ℝ)) / (n : ℝ) ^ ((Real.log (n : ℝ)) ^ (4 : ℕ)) ∧
    1 ≤ (W ∩ sol (hardFormula n ℓ hn hℓ c)).card}

private noncomputable def badMid {n : ℕ} (hn : 1 ≤ n) (ℓ : ℕ) (hℓ : ℓ ≤ n)
    (W : Finset (Fin n → Bool)) : Set (HashSeed n) :=
  {c : HashSeed n |
    (Real.log (n : ℝ)) ^ (5 : ℕ) ≤ expectedCount W ℓ ∧
    0.485 * expectedCount W ℓ ≤
      |((W ∩ sol (hardFormula n ℓ hn hℓ c)).card : ℝ) - expectedCount W ℓ|}

private noncomputable def badHigh {n : ℕ} (hn : 1 ≤ n) (q ℓ : ℕ) (hℓ : ℓ ≤ n)
    (W : Finset (Fin n → Bool)) : Set (HashSeed n) :=
  {c : HashSeed n |
    (1 + (q : ℝ)) / (n : ℝ) ^ ((Real.log (n : ℝ)) ^ (4 : ℕ)) ≤ expectedCount W ℓ ∧
    expectedCount W ℓ ≤ (Real.log (n : ℝ)) ^ (5 : ℕ) + (q : ℝ) ∧
    2 * (Real.log (n : ℝ)) ^ (5 : ℕ) < ((W ∩ sol (hardFormula n ℓ hn hℓ c)).card : ℝ)}

private lemma measureReal_badLow_le {n q ℓ : ℕ} (hn : 16 ≤ n) (hlog : 10 ≤ Real.log (n : ℝ))
    (hq : (q : ℝ) ≤ (Real.log (n : ℝ)) ^ (3 : ℕ)) (hℓ : ℓ ≤ n)
    (W : Finset (Fin n → Bool)) :
    (uniformHashPMF n (by omega)).toMeasure.real (badLow (by omega) q ℓ hℓ W) ≤
      Real.exp (-((Real.log (n : ℝ)) ^ (5 : ℕ)) / 10) := by
  let μ := (uniformHashPMF n (by omega)).toMeasure
  let L := Real.log (n : ℝ)
  by_cases hm : expectedCount W ℓ < (1 + (q : ℝ)) / (n : ℝ) ^ (L ^ (4 : ℕ))
  · have hpos : (0 : ℝ) < (n : ℝ) := by positivity
    let f : HashSeed n → ℝ := fun c ↦ ((W ∩ sol (hardFormula n ℓ (by omega) hℓ c)).card : ℝ)
    have hf_nn : 0 ≤ᵐ[μ] f := Filter.Eventually.of_forall fun _ ↦ Nat.cast_nonneg _
    have hf_int : Integrable f μ :=
      Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable ((2 ^ n : ℕ) : ℝ)
        (Filter.Eventually.of_forall fun c ↦ by
          dsimp [f]; rw [abs_of_nonneg (Nat.cast_nonneg _)]
          exact Nat.cast_le.mpr ((Finset.card_le_univ _).trans_eq (by simp)))
    have hmarkov := mul_meas_ge_le_integral_of_nonneg hf_nn hf_int 1
    have hint_eq : ∫ c, f c ∂μ = expectedCount W ℓ :=
      integral_card_inter_sol_hardFormula hn hℓ W
    have hsub : badLow (by omega) q ℓ hℓ W ⊆ {c | (1 : ℝ) ≤ f c} := fun c hc ↦ by
      simpa [badLow, f, Nat.one_le_cast] using hc.2
    have hreal_le : μ.real (badLow (by omega) q ℓ hℓ W) ≤
        (1 + (q : ℝ)) / (n : ℝ) ^ (L ^ (4 : ℕ)) := by
      have hm_mono := measureReal_mono hsub (measure_ne_top μ _)
      have hm1 : μ.real (badLow (by omega) q ℓ hℓ W) ≤ expectedCount W ℓ := by
        linarith [hmarkov, hint_eq]
      exact hm1.trans hm.le
    have h1q : 1 + (q : ℝ) ≤ Real.exp ((9 / 10 : ℝ) * L ^ (5 : ℕ)) := by
      have hL2 : (100 : ℝ) ≤ L ^ (2 : ℕ) :=
        (by norm_num : (100 : ℝ) ≤ (10 : ℝ) ^ (2 : ℕ)).trans (pow_le_pow_left₀ (by norm_num) hlog 2)
      have hL3 : (1000 : ℝ) ≤ L ^ (3 : ℕ) :=
        (by norm_num : (1000 : ℝ) ≤ (10 : ℝ) ^ (3 : ℕ)).trans
          (pow_le_pow_left₀ (by norm_num) hlog 3)
      have hpoly : 1 + (q : ℝ) ≤ (9 / 10 : ℝ) * L ^ (5 : ℕ) := by
        have hL5 : L ^ (3 : ℕ) * L ^ (2 : ℕ) = L ^ (5 : ℕ) := by ring
        nlinarith [pow_nonneg (by linarith : 0 ≤ L) 3]
      exact hpoly.trans (by linarith [Real.add_one_le_exp ((9 / 10 : ℝ) * L ^ (5 : ℕ))])
    have hrpow : (n : ℝ) ^ (L ^ (4 : ℕ)) = Real.exp (L ^ (5 : ℕ)) := by
      rw [Real.rpow_def_of_pos hpos, show L * L ^ (4 : ℕ) = L ^ (5 : ℕ) by ring]
    calc μ.real (badLow (by omega) q ℓ hℓ W)
        ≤ (1 + (q : ℝ)) / Real.exp (L ^ (5 : ℕ)) := hrpow ▸ hreal_le
      _ ≤ Real.exp ((9 / 10 : ℝ) * L ^ (5 : ℕ)) / Real.exp (L ^ (5 : ℕ)) :=
          div_le_div_of_nonneg_right h1q (Real.exp_pos _).le
      _ = Real.exp (-L ^ (5 : ℕ) / 10) := by
          rw [← Real.exp_sub]; congr 1; ring
  · have hemp : badLow (by omega) q ℓ hℓ W = ∅ := by
      ext c; simp only [badLow, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun h ↦ hm h.1
    rw [hemp, measureReal_empty]
    exact (Real.exp_pos _).le

private lemma measureReal_badMid_le {n ℓ : ℕ} (hn : 16 ≤ n) (hlog : 10 ≤ Real.log (n : ℝ))
    (hℓ : ℓ ≤ n) (W : Finset (Fin n → Bool)) :
    (uniformHashPMF n (by omega)).toMeasure.real (badMid (by omega) ℓ hℓ W) ≤
      Real.exp (-((Real.log (n : ℝ)) ^ (5 : ℕ)) / 10) := by
  let μ := (uniformHashPMF n (by omega)).toMeasure
  let L := Real.log (n : ℝ)
  by_cases hm : L ^ (5 : ℕ) ≤ expectedCount W ℓ
  · have hH := hashFamily_boolKWiseHash hn hℓ
    let X : (Fin n → Bool) → HashSeed n → ℝ := fun x c ↦
      if boolKWiseHash n ℓ (hashDegree n) (by omega) hℓ c.coeffs x = fun _ ↦ false then 1 else 0
    have hX_meas : ∀ x ∈ W, Measurable (X x) := fun _ _ _ _ ↦ trivial
    have hX_01 : ∀ x ∈ W, ∀ᵐ c ∂μ, X x c ∈ Set.Icc (0 : ℝ) 1 := fun _ _ ↦
      Filter.Eventually.of_forall fun c ↦ by dsimp [X]; split_ifs <;> norm_num
    have hIndep : IsTuplewiseIndepFun (hashDegree n) X μ :=
      hH.isTuplewiseIndepFun_indicator (fun _ ↦ false)
    have hk_card : hashDegree n ≤ Fintype.card (Fin n → Bool) := by
      simpa using hashDegree_le_two_pow hn
    have hsum_eq : ∀ c, ∑ x ∈ W, X x c =
        ((W ∩ sol (hardFormula n ℓ (by omega) hℓ c)).card : ℝ) := fun c ↦ by
      have hfilt : W ∩ sol (hardFormula n ℓ (by omega) hℓ c) =
          W.filter fun x ↦
            boolKWiseHash n ℓ (hashDegree n) (by omega) hℓ c.coeffs x = fun _ ↦ false := by
        ext x; simp [sol_hardFormula]
      rw [hfilt, Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun x _ ↦ by dsimp [X]; split_ifs <;> simp
    have hint_each : ∀ x, ∫ c, X x c ∂μ = ((2 ^ ℓ : ℝ))⁻¹ := fun x ↦ by
      have hi := hH.integral_indicator (fun _ _ _ ↦ trivial) x (fun _ ↦ false)
      simpa [X] using hi
    have hsum_int : ∑ x ∈ W, ∫ c, X x c ∂μ = expectedCount W ℓ := by
      simp_rw [hint_each, Finset.sum_const, nsmul_eq_mul, expectedCount_def, div_eq_mul_inv]
    have hL5_ge : (10 ^ 5 : ℝ) ≤ L ^ (5 : ℕ) := pow_le_pow_left₀ (by norm_num) hlog 5
    have hm₀_pos : 0 < ∑ x ∈ W, ∫ c, X x c ∂μ := by rw [hsum_int]; linarith
    have hsub : badMid (by omega) ℓ hℓ W ⊆
        {c | 0.485 * (∑ x ∈ W, ∫ c', X x c' ∂μ) ≤
          |∑ x ∈ W, X x c - ∑ x ∈ W, ∫ c', X x c' ∂μ|} := fun c hc ↦ by
      simpa [badMid, hsum_int, hsum_eq] using hc.2
    have hm₀_ge : (10 ^ 5 : ℝ) ≤ expectedCount W ℓ := hL5_ge.trans hm
    have hk_ge : L ^ (9 : ℕ) - 1 ≤ (hashDegree n : ℝ) := by
      rw [hashDegree_def]
      linarith [Nat.lt_floor_add_one (L ^ (9 : ℕ))]
    have hL9_ge : (10 ^ 9 : ℝ) ≤ L ^ (9 : ℕ) := pow_le_pow_left₀ (by norm_num) hlog 9
    let t : ℝ := Real.log (1 + 0.485)
    let y : ℝ := 0.485 * expectedCount W ℓ * t
    have ht_lb : (0.395 : ℝ) ≤ t := by
      have : (1 : ℝ) + 0.485 = 1.485 := by norm_num
      dsimp [t]; rw [this]; exact log_1485_ge
    have ht_ub : t ≤ (0.485 : ℝ) := by
      have hlog_ub := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 + 0.485)
      dsimp only [t]
      linarith
    by_cases hyk : y ≤ (hashDegree n : ℝ)
    · have hy6 : 6 ≤ 0.485 * (∑ x ∈ W, ∫ c, X x c ∂μ) * Real.log (1 + 0.485) := by
        dsimp only [y, t] at *; rw [hsum_int]; nlinarith
      have hyk' : 0.485 * (∑ x ∈ W, ∫ c, X x c ∂μ) * Real.log (1 + 0.485) ≤
          (hashDegree n : ℝ) := by
        rw [hsum_int]; exact hyk
      have hben := bennett_kwise_tail_le hIndep hk_card W (γ := 0.485) (by norm_num)
        hm₀_pos hy6 hyk' hX_meas hX_01
      rw [hsum_int] at hben hsub
      have hrate : (0.1015 : ℝ) * expectedCount W ℓ ≤
          expectedCount W ℓ * ((1 + 0.485) * t - 0.485) := by
        have hlin : (0.1015 : ℝ) ≤ (1 + 0.485) * t - 0.485 := by nlinarith
        rw [mul_comm (0.1015 : ℝ)]
        exact mul_le_mul_of_nonneg_left hlin (by linarith)
      have he3_ub : Real.exp 3 ≤ (21 : ℝ) := by
        have he1 := Real.exp_one_lt_d9.le.trans (by norm_num : (2.7182818286 : ℝ) ≤ 2.72)
        have h3 : Real.exp 3 = Real.exp 1 ^ (3 : ℕ) := by rw [← Real.exp_nat_mul]; norm_num
        rw [h3]
        exact (pow_le_pow_left₀ (Real.exp_pos 1).le he1 3).trans (by norm_num)
      have hy_ub : y ≤ (0.25 : ℝ) * expectedCount W ℓ := by
        dsimp [y]; nlinarith
      have hpre_le : 2 * Real.exp 3 * y ≤
          Real.exp ((0.0015 : ℝ) * expectedCount W ℓ) := by
        have hpow4 := Real.pow_div_factorial_le_exp ((0.0015 : ℝ) * expectedCount W ℓ)
          (by positivity) 4
        have h4fac : ((4 : ℕ).factorial : ℝ) = 24 := by norm_num
        rw [h4fac] at hpow4
        have hpoly : 2 * Real.exp 3 * y ≤
            ((0.0015 : ℝ) * expectedCount W ℓ) ^ 4 / 24 := by
          have hm3 : (10 ^ 15 : ℝ) ≤ expectedCount W ℓ ^ 3 := by
            have := pow_le_pow_left₀ (by norm_num) hm₀_ge 3
            linarith
          have h105 : (10.5 : ℝ) * expectedCount W ℓ ≤
              ((0.0015 : ℝ) * expectedCount W ℓ) ^ 4 / 24 := by
            rw [le_div_iff₀ (by norm_num)]
            nlinarith [show ((0.0015 : ℝ) * expectedCount W ℓ) ^ 4 =
              (0.0015 : ℝ) ^ 4 * (expectedCount W ℓ * expectedCount W ℓ ^ 3) by ring]
          have h2e : 2 * Real.exp 3 * y ≤ (10.5 : ℝ) * expectedCount W ℓ := by
            nlinarith [Real.exp_pos 3]
          exact h2e.trans h105
        exact hpoly.trans hpow4
      have hcomb : 2 * Real.exp 3 * y *
          Real.exp (-(expectedCount W ℓ * ((1 + 0.485) * t - 0.485))) ≤
          Real.exp (-L ^ (5 : ℕ) / 10) := calc
        2 * Real.exp 3 * y *
            Real.exp (-(expectedCount W ℓ * ((1 + 0.485) * t - 0.485)))
            ≤ Real.exp ((0.0015 : ℝ) * expectedCount W ℓ) *
                Real.exp (-(0.1015 : ℝ) * expectedCount W ℓ) :=
              mul_le_mul hpre_le (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le
                (by positivity)
        _ = Real.exp (-(0.1 : ℝ) * expectedCount W ℓ) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (-L ^ (5 : ℕ) / 10) := Real.exp_le_exp.mpr (by linarith)
      exact (measureReal_mono hsub (measure_ne_top μ _)).trans (hben.trans hcomb)
    · push Not at hyk
      let m : ℕ := hashDegree n / 4
      have hk_1e9 : 9 * 10 ^ 8 ≤ hashDegree n := by
        have hkR : (9 * 10 ^ 8 : ℝ) ≤ (hashDegree n : ℝ) := by linarith
        exact_mod_cast hkR
      have hm_ge1 : 1 ≤ m := by dsimp [m]; omega
      have hmk : 2 * m ≤ hashDegree n := by dsimp [m]; omega
      have hlim : (4 * m : ℝ) ≤ 0.485 ^ 2 * ∑ x ∈ W, ∫ c, X x c ∂μ := by
        rw [hsum_int]
        have h4m : (4 * m : ℝ) ≤ (hashDegree n : ℝ) := by
          exact_mod_cast (by dsimp [m]; omega : 4 * m ≤ hashDegree n)
        have hy_le : y ≤ 0.485 ^ 2 * expectedCount W ℓ := by
          dsimp [y]; nlinarith
        linarith
      have hlimk := hIndep.measureReal_abs_sum_sub_ge_le_limited_k hk_card W (γ := 0.485)
        (by norm_num) (by norm_num) hm_ge1 hmk hm₀_pos hlim hX_meas hX_01
      have hk_le_L9 : (hashDegree n : ℝ) ≤ L ^ (9 : ℕ) := by
        rw [hashDegree_def]; exact Nat.floor_le (by positivity)
      have hm_ge_L9 : L ^ (9 : ℕ) / 5 ≤ (m : ℝ) := by
        have h4m_nat : hashDegree n ≤ 4 * m + 3 := by dsimp [m]; omega
        have h4mR : (hashDegree n : ℝ) ≤ 4 * (m : ℝ) + 3 := by exact_mod_cast h4m_nat
        linarith
      have hpre_le : 2 * Real.exp 1 * (2 * m : ℝ) ≤ Real.exp (L ^ (9 : ℕ) / 20) := by
        have he1 : Real.exp 1 ≤ (2.72 : ℝ) := Real.exp_one_lt_d9.le.trans (by norm_num)
        have h2m_le : (2 * m : ℝ) ≤ L ^ (9 : ℕ) := by
          have : (2 * m : ℝ) ≤ (hashDegree n : ℝ) := by exact_mod_cast hmk
          linarith
        have hpow2 := Real.pow_div_factorial_le_exp (L ^ (9 : ℕ) / 20) (by positivity) 2
        have h2fac : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num
        rw [h2fac] at hpow2
        have hpoly : 2 * Real.exp 1 * (2 * m : ℝ) ≤ (L ^ (9 : ℕ) / 20) ^ 2 / 2 := by
          have hsq : 6 * L ^ (9 : ℕ) ≤ (L ^ (9 : ℕ) / 20) ^ 2 / 2 := by nlinarith
          nlinarith [pow_nonneg (by linarith : 0 ≤ L) 9]
        exact hpoly.trans hpow2
      have hL5_le_L9 : L ^ (5 : ℕ) ≤ L ^ (9 : ℕ) / 20 := by
        have hL4 : (20 : ℝ) ≤ L ^ (4 : ℕ) :=
          (by norm_num : (20 : ℝ) ≤ (10 : ℝ) ^ (4 : ℕ)).trans
            (pow_le_pow_left₀ (by norm_num) hlog 4)
        have hmul : 20 * L ^ (5 : ℕ) ≤ L ^ (4 : ℕ) * L ^ (5 : ℕ) :=
          mul_le_mul_of_nonneg_right hL4 (pow_nonneg (by linarith) 5)
        have hpow_eq : L ^ (4 : ℕ) * L ^ (5 : ℕ) = L ^ (9 : ℕ) := by ring
        linarith
      have hcomb : 2 * Real.exp 1 * (2 * m : ℝ) * Real.exp (-((m : ℝ) / 2)) ≤
          Real.exp (-L ^ (5 : ℕ) / 10) := calc
        2 * Real.exp 1 * (2 * m : ℝ) * Real.exp (-((m : ℝ) / 2))
            ≤ Real.exp (L ^ (9 : ℕ) / 20) * Real.exp (-(L ^ (9 : ℕ) / 10)) :=
              mul_le_mul hpre_le (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le
                (by positivity)
        _ = Real.exp (-(L ^ (9 : ℕ) / 20)) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (-L ^ (5 : ℕ) / 10) := Real.exp_le_exp.mpr (by linarith)
      exact (measureReal_mono hsub (measure_ne_top μ _)).trans (hlimk.trans hcomb)
  · have hemp : badMid (by omega) ℓ hℓ W = ∅ := by
      ext c; simp only [badMid, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun h ↦ hm h.1
    rw [hemp, measureReal_empty]
    exact (Real.exp_pos _).le

private lemma measureReal_badHigh_le {n q ℓ : ℕ} (hn : 16 ≤ n) (hlog : 10 ≤ Real.log (n : ℝ))
    (hq : (q : ℝ) ≤ (Real.log (n : ℝ)) ^ (3 : ℕ)) (hℓ : ℓ ≤ n)
    (W : Finset (Fin n → Bool)) :
    (uniformHashPMF n (by omega)).toMeasure.real (badHigh (by omega) q ℓ hℓ W) ≤
      Real.exp (-((Real.log (n : ℝ)) ^ (5 : ℕ)) / 10) := by
  let μ := (uniformHashPMF n (by omega)).toMeasure
  let L := Real.log (n : ℝ)
  let m₀ := expectedCount W ℓ
  by_cases hm : (1 + (q : ℝ)) / (n : ℝ) ^ (L ^ (4 : ℕ)) ≤ m₀ ∧ m₀ ≤ L ^ (5 : ℕ) + (q : ℝ)
  · have hm₀_pos : 0 < m₀ := lt_of_lt_of_le (by positivity) hm.1
    have hL2 : (100 : ℝ) ≤ L ^ (2 : ℕ) :=
      (by norm_num : (100 : ℝ) ≤ (10 : ℝ) ^ (2 : ℕ)).trans (pow_le_pow_left₀ (by norm_num) hlog 2)
    have hL5_pos : 0 < L ^ (5 : ℕ) := pow_pos (by linarith) 5
    have hq_le : (q : ℝ) ≤ 0.01 * L ^ (5 : ℕ) := by
      have h100 : 100 * (q : ℝ) ≤ L ^ (2 : ℕ) * L ^ (3 : ℕ) :=
        mul_le_mul hL2 hq (Nat.cast_nonneg q) (by positivity)
      have : L ^ (2 : ℕ) * L ^ (3 : ℕ) = L ^ (5 : ℕ) := by ring
      linarith
    have hm₀_ub : m₀ ≤ 1.01 * L ^ (5 : ℕ) := by linarith [hm.2]
    let γ : ℝ := (2 * L ^ (5 : ℕ) - m₀) / m₀
    have hγm : γ * m₀ = 2 * L ^ (5 : ℕ) - m₀ := div_mul_cancel₀ _ hm₀_pos.ne'
    have hγm_lb : 0.99 * L ^ (5 : ℕ) ≤ γ * m₀ := by linarith
    have hL5_ge : (10 ^ 5 : ℝ) ≤ L ^ (5 : ℕ) := pow_le_pow_left₀ (by norm_num) hlog 5
    have h400 : 400 ≤ γ * m₀ := by linarith
    have hk_ge : L ^ (9 : ℕ) - 1 ≤ (hashDegree n : ℝ) := by
      rw [hashDegree_def]; linarith [Nat.lt_floor_add_one (L ^ (9 : ℕ))]
    have hL9_ge : 10000 * L ^ (5 : ℕ) ≤ L ^ (9 : ℕ) := by
      have hL4 : (10000 : ℝ) ≤ L ^ (4 : ℕ) :=
        (by norm_num : (10000 : ℝ) ≤ (10 : ℝ) ^ (4 : ℕ)).trans
          (pow_le_pow_left₀ (by norm_num) hlog 4)
      have := mul_le_mul_of_nonneg_right hL4 hL5_pos.le
      have : L ^ (4 : ℕ) * L ^ (5 : ℕ) = L ^ (9 : ℕ) := by ring
      linarith
    have hγm_le_k : γ * m₀ ≤ (hashDegree n : ℝ) := by linarith
    have hH := hashFamily_boolKWiseHash hn hℓ
    let X : (Fin n → Bool) → HashSeed n → ℝ := fun x c ↦
      if boolKWiseHash n ℓ (hashDegree n) (by omega) hℓ c.coeffs x = fun _ ↦ false then 1 else 0
    have hX_meas : ∀ x ∈ W, Measurable (X x) := fun _ _ _ _ ↦ trivial
    have hX_01 : ∀ x ∈ W, ∀ᵐ c ∂μ, X x c ∈ Set.Icc (0 : ℝ) 1 := fun _ _ ↦
      Filter.Eventually.of_forall fun c ↦ by dsimp [X]; split_ifs <;> norm_num
    have hIndep : IsTuplewiseIndepFun (hashDegree n) X μ :=
      hH.isTuplewiseIndepFun_indicator (fun _ ↦ false)
    have hk_card : hashDegree n ≤ Fintype.card (Fin n → Bool) := by
      simpa using hashDegree_le_two_pow hn
    have hsum_eq : ∀ c, ∑ x ∈ W, X x c =
        ((W ∩ sol (hardFormula n ℓ (by omega) hℓ c)).card : ℝ) := fun c ↦ by
      have hfilt : W ∩ sol (hardFormula n ℓ (by omega) hℓ c) =
          W.filter fun x ↦
            boolKWiseHash n ℓ (hashDegree n) (by omega) hℓ c.coeffs x = fun _ ↦ false := by
        ext x; simp [sol_hardFormula]
      rw [hfilt, Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun x _ ↦ by dsimp [X]; split_ifs <;> simp
    have hint_each : ∀ x, ∫ c, X x c ∂μ = ((2 ^ ℓ : ℝ))⁻¹ := fun x ↦ by
      have hi := hH.integral_indicator (fun _ _ _ ↦ trivial) x (fun _ ↦ false)
      simpa [X] using hi
    have hsum_int : ∑ x ∈ W, ∫ c, X x c ∂μ = m₀ := by
      simp_rw [hint_each, Finset.sum_const, nsmul_eq_mul, m₀, expectedCount_def, div_eq_mul_inv]
    have hsub : badHigh (by omega) q ℓ hℓ W ⊆
        {c | γ * (∑ x ∈ W, ∫ c', X x c' ∂μ) ≤
          |∑ x ∈ W, X x c - ∑ x ∈ W, ∫ c', X x c' ∂μ|} := fun c hc ↦ by
      rw [Set.mem_ofPred_eq, hsum_int, hsum_eq, hγm]
      have hgt : 2 * L ^ (5 : ℕ) < ((W ∩ sol (hardFormula n ℓ (by omega) hℓ c)).card : ℝ) :=
        hc.2.2
      exact (le_abs_self _).trans' (by linarith)
    rw [hsum_int] at hsub
    by_cases hγ1 : 1 ≤ γ
    · have htail := hIndep.measureReal_abs_sum_sub_ge_le_exp_large hk_card W hγ1
        (hsum_int ▸ hm₀_pos) (hsum_int ▸ h400) (hsum_int ▸ hγm_le_k) hX_meas hX_01
      rw [hsum_int] at htail
      have hexp : Real.exp (-γ * m₀ / 3) ≤ Real.exp (-L ^ (5 : ℕ) / 10) :=
        Real.exp_le_exp.mpr (by linarith)
      exact (measureReal_mono hsub (measure_ne_top μ _)).trans (htail.trans hexp)
    · push Not at hγ1
      have hγ_lb : (0.98 : ℝ) ≤ γ := by
        dsimp [γ]
        rw [le_div_iff₀ hm₀_pos]
        nlinarith
      have hγ2_lb : 0.97 * L ^ (5 : ℕ) ≤ γ ^ 2 * m₀ := by nlinarith
      have h400' : 400 ≤ γ ^ 2 * m₀ := by linarith
      have hk' : γ ^ 2 * m₀ ≤ (hashDegree n : ℝ) := by
        have : γ ^ 2 * m₀ ≤ γ * m₀ := by nlinarith
        linarith
      have htail := hIndep.measureReal_abs_sum_sub_ge_le_exp_small hk_card W (by linarith)
        hγ1.le (hsum_int ▸ hm₀_pos) (hsum_int ▸ h400') (hsum_int ▸ hk') hX_meas hX_01
      rw [hsum_int] at htail
      have hexp : Real.exp (-γ ^ 2 * m₀ / 3) ≤ Real.exp (-L ^ (5 : ℕ) / 10) :=
        Real.exp_le_exp.mpr (by linarith)
      exact (measureReal_mono hsub (measure_ne_top μ _)).trans (htail.trans hexp)
  · have hemp : badHigh (by omega) q ℓ hℓ W = ∅ := by
      ext c; simp only [badHigh, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun h ↦ hm ⟨h.1, h.2.1⟩
    rw [hemp, measureReal_empty]
    exact (Real.exp_pos _).le

private lemma satisfiesSetConc_of_sdiff_noBad {n q ℓ : ℕ} (hn : 16 ≤ n)
    (hlog : 10 ≤ Real.log (n : ℝ)) (hq : (q : ℝ) ≤ (Real.log (n : ℝ)) ^ (3 : ℕ))
    (hℓ : ℓ ≤ n) (c : HashSeed n)
    {Wstar S : Finset (Fin n → Bool)} (hS : S.card ≤ q)
    (h1 : c ∉ badLow (by omega) q ℓ hℓ Wstar)
    (h2 : c ∉ badMid (by omega) ℓ hℓ Wstar)
    (h3 : c ∉ badHigh (by omega) q ℓ hℓ Wstar) :
    SatisfiesSetConc (hardFormula n ℓ (by omega) hℓ c) ℓ (Wstar \ S) := by
  let W := Wstar \ S
  let φ := hardFormula n ℓ (by omega) hℓ c
  let L := Real.log (n : ℝ)
  have hW_sub : W ⊆ Wstar := Finset.sdiff_subset
  have hWstar_sub : Wstar ⊆ W ∪ S := fun x hx ↦ by
    by_cases hxS : x ∈ S <;> simp [W, hx, hxS]
  have hcard_ub : Wstar.card ≤ W.card + q :=
    (Finset.card_le_card hWstar_sub).trans ((Finset.card_union_le _ _).trans (by omega))
  have h2l_pos : (0 : ℝ) < (2 : ℝ) ^ ℓ := by positivity
  have h2l_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ ℓ := one_le_pow₀ (by norm_num)
  have hexp_mono : expectedCount W ℓ ≤ expectedCount Wstar ℓ := by
    rw [expectedCount_def, expectedCount_def]
    exact div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hW_sub) h2l_pos.le
  have hexp_ub : expectedCount Wstar ℓ ≤ expectedCount W ℓ + (q : ℝ) / (2 : ℝ) ^ ℓ := by
    rw [expectedCount_def, expectedCount_def, ← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hcard_ub) h2l_pos.le
  have hq2l : (q : ℝ) / (2 : ℝ) ^ ℓ ≤ (q : ℝ) :=
    div_le_self (Nat.cast_nonneg q) h2l_ge1
  have hcard_inter_lb : ((Wstar ∩ sol φ).card : ℝ) ≤ ((W ∩ sol φ).card : ℝ) + (q : ℝ) := by
    have hsub : Wstar ∩ sol φ ⊆ (W ∩ sol φ) ∪ S := fun x hx ↦ by
      rw [Finset.mem_inter] at hx
      by_cases hxS : x ∈ S
      · exact Finset.mem_union_right _ hxS
      · exact Finset.mem_union_left _
          (Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hx.1, hxS⟩, hx.2⟩)
    exact_mod_cast (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))
  have hcard_inter_ub : ((W ∩ sol φ).card : ℝ) ≤ ((Wstar ∩ sol φ).card : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card (Finset.inter_subset_inter_right hW_sub))
  have hL2 : (100 : ℝ) ≤ L ^ (2 : ℕ) :=
    (by norm_num : (100 : ℝ) ≤ (10 : ℝ) ^ (2 : ℕ)).trans (pow_le_pow_left₀ (by norm_num) hlog 2)
  have hq_le : (q : ℝ) ≤ 0.01 * L ^ (5 : ℕ) := by
    have h100 := mul_le_mul hL2 hq (Nat.cast_nonneg q) (by positivity)
    have : L ^ (2 : ℕ) * L ^ (3 : ℕ) = L ^ (5 : ℕ) := by ring
    linarith
  rw [satisfiesSetConc_def]
  refine ⟨?_, ?_, ?_⟩
  · intro hlt
    by_cases hW0 : W = ∅
    · have hW_empty : Wstar \ S = ∅ := hW0
      simp [hW_empty]
    · have hW_pos : 1 ≤ W.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hW0)
      have h2l_lt : 1 / (2 : ℝ) ^ ℓ < ((n : ℝ) ^ (L ^ (4 : ℕ)))⁻¹ := by
        have h1 : 1 / (2 : ℝ) ^ ℓ ≤ expectedCount W ℓ := by
          rw [expectedCount_def]
          exact div_le_div_of_nonneg_right (by exact_mod_cast hW_pos) h2l_pos.le
        exact h1.trans_lt hlt
      have hstar_lt : expectedCount Wstar ℓ < (1 + (q : ℝ)) / (n : ℝ) ^ (L ^ (4 : ℕ)) := by
        have hq_inv : (q : ℝ) / (2 : ℝ) ^ ℓ ≤ (q : ℝ) * ((n : ℝ) ^ (L ^ (4 : ℕ)))⁻¹ := by
          rw [div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_left (by simpa [one_div] using h2l_lt.le) (Nat.cast_nonneg q)
        have hsum : expectedCount W ℓ + (q : ℝ) / (2 : ℝ) ^ ℓ <
            (1 + (q : ℝ)) * ((n : ℝ) ^ (L ^ (4 : ℕ)))⁻¹ := by linarith
        simpa only [← div_eq_mul_inv] using hexp_ub.trans_lt hsum
      have hnot_ge : ¬ 1 ≤ (Wstar ∩ sol φ).card := fun hge ↦ h1 ⟨hstar_lt, hge⟩
      have h0 : (Wstar ∩ sol φ).card = 0 := by omega
      have hW0' : (W ∩ sol φ).card ≤ (Wstar ∩ sol φ).card :=
        Finset.card_le_card (Finset.inter_subset_inter_right hW_sub)
      exact Nat.eq_zero_of_le_zero (hW0'.trans_eq h0)
  · intro hge
    have hstar_ge : L ^ (5 : ℕ) ≤ expectedCount Wstar ℓ := hge.trans hexp_mono
    have hnot_mid : |((Wstar ∩ sol φ).card : ℝ) - expectedCount Wstar ℓ| <
        0.485 * expectedCount Wstar ℓ := by
      by_contra hbad; push Not at hbad; exact h2 ⟨hstar_ge, hbad⟩
    obtain ⟨hlb, hub⟩ := abs_lt.mp hnot_mid
    have hq_star : (q : ℝ) ≤ 0.01 * expectedCount Wstar ℓ := by linarith
    have hq_W : (q : ℝ) ≤ 0.01 * expectedCount W ℓ := by linarith
    constructor
    · linarith
    · have hstar_ub : expectedCount Wstar ℓ ≤ 1.01 * expectedCount W ℓ := by linarith
      linarith
  · intro hle
    have hstar_le : expectedCount Wstar ℓ ≤ L ^ (5 : ℕ) + (q : ℝ) := by linarith
    by_cases hlow : expectedCount Wstar ℓ < (1 + (q : ℝ)) / (n : ℝ) ^ (L ^ (4 : ℕ))
    · have hnot_ge : ¬ 1 ≤ (Wstar ∩ sol φ).card := fun hge ↦ h1 ⟨hlow, hge⟩
      have h0 : (Wstar ∩ sol φ).card = 0 := by omega
      have hW0 : ((W ∩ sol φ).card : ℝ) ≤ 0 := by
        linarith [show ((Wstar ∩ sol φ).card : ℝ) = 0 by exact_mod_cast h0]
      linarith [pow_nonneg (by linarith : 0 ≤ L) 5]
    · push Not at hlow
      have hnot_hi : ((Wstar ∩ sol φ).card : ℝ) ≤ 2 * L ^ (5 : ℕ) := by
        by_contra hbad; push Not at hbad; exact h3 ⟨hlow, hstar_le, hbad⟩
      linarith

end SetConcentration

/-! ### 3. Union Bound and Main Lemma 3.4 Proofs (Step C) -/

section MainConcentration

private lemma prob_satisfiesTraceConc_ge_tenth (n q : ℕ) (hn : 16 ≤ n)
    (hlog : 10 ≤ Real.log (n : ℝ)) (D : DetSemiObliviousCounter n q) :
    let μ := (uniformHashPMF n (by omega)).toMeasure
    1 - 4 * (2 : ℝ) ^ (3 * q ^ 2 + 3 * q) * (n : ℝ) /
          (n : ℝ) ^ ((Real.log (n : ℝ)) ^ (4 : ℕ) / 10) ≤
      μ.real {c : HashSeed n | ∀ ℓ : ℕ, ∀ hℓ : ℓ ∈ levelRange n,
        D.SatisfiesTraceConc ℓ
          (hardFormula n ℓ (by omega) (le_of_mem_levelRange (by omega) hℓ) c)} := by
  intro μ
  let L := Real.log (n : ℝ)
  let good : Set (HashSeed n) := {c : HashSeed n | ∀ ℓ : ℕ, ∀ hℓ : ℓ ∈ levelRange n,
    D.SatisfiesTraceConc ℓ
      (hardFormula n ℓ (by omega) (le_of_mem_levelRange (by omega) hℓ) c)}
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  by_cases hq0 : q = 0
  · subst hq0
    have hgood_univ : good = Set.univ := by
      ext c
      simp only [good, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      intro ℓ hℓ
      rw [DetSemiObliviousCounter.satisfiesTraceConc_def]
      intro i
      exact Fin.elim0 i
    change 1 - 4 * (2 : ℝ) ^ (3 * 0 ^ 2 + 3 * 0) * (n : ℝ) /
        (n : ℝ) ^ (L ^ (4 : ℕ) / 10) ≤ μ.real good
    rw [hgood_univ, probReal_univ]
    have hnonneg : 0 ≤ 4 * (2 : ℝ) ^ (3 * 0 ^ 2 + 3 * 0) * (n : ℝ) /
        (n : ℝ) ^ (L ^ (4 : ℕ) / 10) := by positivity
    linarith
  · have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr hq0
    by_cases hq_le : (q : ℝ) ≤ L ^ (3 : ℕ)
    · let badW : Finset (Fin n → Bool) → (ℓ : ℕ) → ℓ ≤ n → Set (HashSeed n) := fun Wstar ℓ hℓn ↦
        badLow (by omega) q ℓ hℓn Wstar ∪ badMid (by omega) ℓ hℓn Wstar ∪
          badHigh (by omega) q ℓ hℓn Wstar
      have hbadW_le : ∀ (Wstar : Finset (Fin n → Bool)) (ℓ : ℕ) (hℓn : ℓ ≤ n),
          μ.real (badW Wstar ℓ hℓn) ≤ 3 * Real.exp (-L ^ (5 : ℕ) / 10) := fun Wstar ℓ hℓn ↦ by
        have h1 := measureReal_badLow_le hn hlog hq_le hℓn Wstar
        have h2 := measureReal_badMid_le hn hlog hℓn Wstar
        have h3 := measureReal_badHigh_le hn hlog hq_le hℓn Wstar
        have hu1 := measureReal_union_le (μ := μ)
          (badLow (by omega) q ℓ hℓn Wstar ∪ badMid (by omega) ℓ hℓn Wstar)
          (badHigh (by omega) q ℓ hℓn Wstar)
        have hu2 := measureReal_union_le (μ := μ)
          (badLow (by omega) q ℓ hℓn Wstar) (badMid (by omega) ℓ hℓn Wstar)
        dsimp only [badW]
        linarith
      let badCand : (i : Fin q) → CandParam i.val → (ℓ : ℕ) → ℓ ≤ n → Set (HashSeed n) :=
        fun i p ℓ hℓn ↦
          badW (candRootSet D i p) ℓ hℓn ∪ ⋃ b : Fin i.val → Bool, badW (candAtomSet D i p b) ℓ hℓn
      have hbadCand_le : ∀ (i : Fin q) (p : CandParam i.val) (ℓ : ℕ) (hℓn : ℓ ≤ n),
          μ.real (badCand i p ℓ hℓn) ≤
            3 * (1 + (2 : ℝ) ^ q) * Real.exp (-L ^ (5 : ℕ) / 10) := fun i p ℓ hℓn ↦ by
        have hbi : (⋃ b : Fin i.val → Bool, badW (candAtomSet D i p b) ℓ hℓn) =
            ⋃ b ∈ (Finset.univ : Finset (Fin i.val → Bool)), badW (candAtomSet D i p b) ℓ hℓn := by
          ext c; simp
        have hsum_b : μ.real (⋃ b : Fin i.val → Bool, badW (candAtomSet D i p b) ℓ hℓn) ≤
            (2 : ℝ) ^ q * (3 * Real.exp (-L ^ (5 : ℕ) / 10)) := by
          rw [hbi]
          refine (measureReal_biUnion_finset_le Finset.univ _).trans ?_
          refine (Finset.sum_le_sum fun b _ ↦ hbadW_le (candAtomSet D i p b) ℓ hℓn).trans ?_
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
            Fintype.card_fin, nsmul_eq_mul]
          have hpow : (2 : ℝ) ^ i.val ≤ (2 : ℝ) ^ q :=
            pow_le_pow_right₀ (by norm_num) (Nat.le_of_lt i.isLt)
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hpow) (by positivity)
        have hroot := hbadW_le (candRootSet D i p) ℓ hℓn
        have hu := measureReal_union_le (μ := μ) (badW (candRootSet D i p) ℓ hℓn)
          (⋃ b : Fin i.val → Bool, badW (candAtomSet D i p b) ℓ hℓn)
        dsimp only [badCand]
        linarith
      let badLevel : (ℓ : ℕ) → ℓ ≤ n → Set (HashSeed n) := fun ℓ hℓn ↦
        ⋃ i : Fin q, ⋃ p : CandParam i.val, badCand i p ℓ hℓn
      have hbadLevel_le : ∀ (ℓ : ℕ) (hℓn : ℓ ≤ n),
          μ.real (badLevel ℓ hℓn) ≤
            4 * (2 : ℝ) ^ (3 * q ^ 2 + 3 * q) * Real.exp (-L ^ (5 : ℕ) / 10) := fun ℓ hℓn ↦ by
        have hi_eq : (⋃ i : Fin q, ⋃ p : CandParam i.val, badCand i p ℓ hℓn) =
            ⋃ i ∈ (Finset.univ : Finset (Fin q)), ⋃ p : CandParam i.val, badCand i p ℓ hℓn := by
          ext c; simp
        have hinner : ∀ i : Fin q,
            μ.real (⋃ p : CandParam i.val, badCand i p ℓ hℓn) ≤
              (2 : ℝ) ^ (3 * q ^ 2) * (3 * (1 + (2 : ℝ) ^ q) * Real.exp (-L ^ (5 : ℕ) / 10)) := by
          intro i
          have hp_eq : (⋃ p : CandParam i.val, badCand i p ℓ hℓn) =
              ⋃ p ∈ (Finset.univ : Finset (CandParam i.val)), badCand i p ℓ hℓn := by
            ext c; simp
          rw [hp_eq]
          refine (measureReal_biUnion_finset_le Finset.univ _).trans ?_
          refine (Finset.sum_le_sum fun p _ ↦ hbadCand_le i p ℓ hℓn).trans ?_
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_candParam_le i) (by positivity)
        have houter : μ.real (badLevel ℓ hℓn) ≤
            (q : ℝ) * (2 : ℝ) ^ (3 * q ^ 2) *
              (3 * (1 + (2 : ℝ) ^ q) * Real.exp (-L ^ (5 : ℕ) / 10)) := by
          dsimp only [badLevel]; rw [hi_eq]
          refine (measureReal_biUnion_finset_le Finset.univ _).trans ?_
          refine (Finset.sum_le_sum fun i _ ↦ hinner i).trans ?_
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          linarith
        have hcoef : (q : ℝ) * (2 : ℝ) ^ (3 * q ^ 2) * (3 * (1 + (2 : ℝ) ^ q)) ≤
            4 * (2 : ℝ) ^ (3 * q ^ 2 + 3 * q) := by
          have hq_2q : q ≤ 2 ^ q := Nat.lt_two_pow_self.le
          have h2q_ge2 : 2 ≤ 2 ^ q :=
            (show 2 ≤ 2 ^ 1 by norm_num).trans (Nat.pow_le_pow_right (by norm_num) hq1)
          have hnat : q * (3 * (1 + 2 ^ q)) ≤ 4 * 2 ^ (3 * q) := calc
            q * (3 * (1 + 2 ^ q)) ≤ 2 ^ q * (3 * (2 ^ q + 2 ^ q)) :=
              Nat.mul_le_mul hq_2q
                (Nat.mul_le_mul_left 3 (Nat.add_le_add Nat.one_le_two_pow le_rfl))
            _ = 6 * (2 ^ q * 2 ^ q) := by ring
            _ ≤ 4 * 2 ^ q * (2 ^ q * 2 ^ q) := Nat.mul_le_mul_right _ (by omega)
            _ = 4 * (2 ^ q * 2 ^ q * 2 ^ q) := by ring
            _ = 4 * 2 ^ (3 * q) := by rw [← pow_add, ← pow_add]; congr 2; ring
          have hnatR : (q : ℝ) * (3 * (1 + (2 : ℝ) ^ q)) ≤ 4 * (2 : ℝ) ^ (3 * q) := by
            exact_mod_cast hnat
          calc (q : ℝ) * (2 : ℝ) ^ (3 * q ^ 2) * (3 * (1 + (2 : ℝ) ^ q))
              = (2 : ℝ) ^ (3 * q ^ 2) * ((q : ℝ) * (3 * (1 + (2 : ℝ) ^ q))) := by ring
            _ ≤ (2 : ℝ) ^ (3 * q ^ 2) * (4 * (2 : ℝ) ^ (3 * q)) :=
                mul_le_mul_of_nonneg_left hnatR (by positivity)
            _ = 4 * (2 : ℝ) ^ (3 * q ^ 2 + 3 * q) := by rw [pow_add]; ring
        calc μ.real (badLevel ℓ hℓn)
            ≤ (q : ℝ) * (2 : ℝ) ^ (3 * q ^ 2) *
                (3 * (1 + (2 : ℝ) ^ q) * Real.exp (-L ^ (5 : ℕ) / 10)) := houter
          _ = ((q : ℝ) * (2 : ℝ) ^ (3 * q ^ 2) * (3 * (1 + (2 : ℝ) ^ q))) *
                Real.exp (-L ^ (5 : ℕ) / 10) := by ring
          _ ≤ 4 * (2 : ℝ) ^ (3 * q ^ 2 + 3 * q) * Real.exp (-L ^ (5 : ℕ) / 10) :=
              mul_le_mul_of_nonneg_right hcoef (Real.exp_pos _).le
      let badAll : Set (HashSeed n) := ⋃ ℓ ∈ levelRange n,
        if hℓ : ℓ ∈ levelRange n then badLevel ℓ (le_of_mem_levelRange (by omega) hℓ) else ∅
      have hcompl_sub : goodᶜ ⊆ badAll := by
        intro c hc
        rw [Set.mem_compl_iff, Set.mem_ofPred_eq] at hc
        push Not at hc
        obtain ⟨ℓ, hℓ, hnot⟩ := hc
        rw [DetSemiObliviousCounter.satisfiesTraceConc_def] at hnot
        push Not at hnot
        obtain ⟨i, tr, htr, hfail⟩ := hnot
        have hℓn : ℓ ≤ n := le_of_mem_levelRange (by omega) hℓ
        obtain ⟨p, hroot, hatom⟩ := exists_candParam_eq_stepUnseenSet D _ i tr htr
        have hseen : (seenSet tr.2).card ≤ q := (card_seenSet_le tr.2).trans (Nat.le_of_lt i.isLt)
        refine Set.mem_biUnion hℓ ?_
        rw [dite_eq_left hℓ]
        refine Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨p, ?_⟩⟩
        by_cases hroot_ok :
            SatisfiesSetConc (hardFormula n ℓ (by omega) hℓn c) ℓ (D.stepUnseenSet i tr)
        · obtain ⟨b, hb_fail⟩ := hfail hroot_ok
          refine Set.mem_union_right _ (Set.mem_iUnion.mpr ⟨b, ?_⟩)
          rw [hatom b] at hb_fail
          by_contra hno
          apply hb_fail
          have hno1 : c ∉ badLow (by omega) q ℓ hℓn (candAtomSet D i p b) := fun h ↦
            hno (Set.mem_union_left _ (Set.mem_union_left _ h))
          have hno2 : c ∉ badMid (by omega) ℓ hℓn (candAtomSet D i p b) := fun h ↦
            hno (Set.mem_union_left _ (Set.mem_union_right _ h))
          have hno3 : c ∉ badHigh (by omega) q ℓ hℓn (candAtomSet D i p b) := fun h ↦
            hno (Set.mem_union_right _ h)
          exact satisfiesSetConc_of_sdiff_noBad hn hlog hq_le hℓn c hseen hno1 hno2 hno3
        · refine Set.mem_union_left _ ?_
          rw [hroot] at hroot_ok
          by_contra hno
          apply hroot_ok
          have hno1 : c ∉ badLow (by omega) q ℓ hℓn (candRootSet D i p) := fun h ↦
            hno (Set.mem_union_left _ (Set.mem_union_left _ h))
          have hno2 : c ∉ badMid (by omega) ℓ hℓn (candRootSet D i p) := fun h ↦
            hno (Set.mem_union_left _ (Set.mem_union_right _ h))
          have hno3 : c ∉ badHigh (by omega) q ℓ hℓn (candRootSet D i p) := fun h ↦
            hno (Set.mem_union_right _ h)
          exact satisfiesSetConc_of_sdiff_noBad hn hlog hq_le hℓn c hseen hno1 hno2 hno3
      have hbadAll_le : μ.real badAll ≤
          4 * (2 : ℝ) ^ (3 * q ^ 2 + 3 * q) * (n : ℝ) * Real.exp (-L ^ (5 : ℕ) / 10) := by
        refine (measureReal_biUnion_finset_le (levelRange n) _).trans ?_
        have hterm : ∀ ℓ ∈ levelRange n,
            μ.real (if hℓ : ℓ ∈ levelRange n then
                badLevel ℓ (le_of_mem_levelRange (by omega) hℓ) else ∅) ≤
              4 * (2 : ℝ) ^ (3 * q ^ 2 + 3 * q) * Real.exp (-L ^ (5 : ℕ) / 10) := fun ℓ hℓ ↦ by
          rw [dite_eq_left hℓ]
          exact hbadLevel_le ℓ (le_of_mem_levelRange (by omega) hℓ)
        refine (Finset.sum_le_sum hterm).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        have hcard : ((levelRange n).card : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast card_levelRange_le (by omega)
        calc ((levelRange n).card : ℝ) *
              (4 * (2 : ℝ) ^ (3 * q ^ 2 + 3 * q) * Real.exp (-L ^ (5 : ℕ) / 10))
            ≤ (n : ℝ) * (4 * (2 : ℝ) ^ (3 * q ^ 2 + 3 * q) * Real.exp (-L ^ (5 : ℕ) / 10)) :=
              mul_le_mul_of_nonneg_right hcard (by positivity)
          _ = 4 * (2 : ℝ) ^ (3 * q ^ 2 + 3 * q) * (n : ℝ) * Real.exp (-L ^ (5 : ℕ) / 10) := by ring
      have hexp_eq : Real.exp (-L ^ (5 : ℕ) / 10) = ((n : ℝ) ^ (L ^ (4 : ℕ) / 10))⁻¹ := by
        rw [Real.rpow_def_of_pos hn_pos, ← Real.exp_neg]
        congr 1; ring
      have hgood_compl : μ.real goodᶜ ≤
          4 * (2 : ℝ) ^ (3 * q ^ 2 + 3 * q) * (n : ℝ) / (n : ℝ) ^ (L ^ (4 : ℕ) / 10) := by
        have hmono := (measureReal_mono hcompl_sub (measure_ne_top μ _)).trans hbadAll_le
        rwa [hexp_eq, ← div_eq_mul_inv] at hmono
      rw [measureReal_compl MeasurableSet.of_discrete, probReal_univ] at hgood_compl
      linarith
    · push Not at hq_le
      have hL_pos : 0 < L := by linarith
      have hL6_lt : L ^ (6 : ℕ) < (q : ℝ) ^ (2 : ℕ) := by
        have h1 : (L ^ (3 : ℕ)) ^ (2 : ℕ) < (q : ℝ) ^ (2 : ℕ) :=
          pow_lt_pow_left₀ hq_le (pow_nonneg hL_pos.le 3) (by decide)
        linarith [show (L ^ (3 : ℕ)) ^ (2 : ℕ) = L ^ (6 : ℕ) by ring]
      have hL5_le : L ^ (5 : ℕ) / 10 ≤ L ^ (6 : ℕ) := by
        have : L ^ (5 : ℕ) ≤ 10 * L ^ (6 : ℕ) := by
          have : L ^ (5 : ℕ) * 1 ≤ L ^ (5 : ℕ) * (10 * L) :=
            mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hL_pos.le 5)
          linarith [show L ^ (5 : ℕ) * (10 * L) = 10 * L ^ (6 : ℕ) by ring]
        linarith
      have hlog2 : (0.69 : ℝ) ≤ Real.log 2 := Real.log_two_gt_d9.le.trans' (by norm_num)
      have hpow_le : (n : ℝ) ^ (L ^ (4 : ℕ) / 10) ≤ (2 : ℝ) ^ (3 * q ^ 2) := by
        rw [Real.rpow_def_of_pos hn_pos, ← Real.rpow_natCast 2 (3 * q ^ 2),
          Real.rpow_def_of_pos (by norm_num)]
        refine Real.exp_le_exp.mpr ?_
        have hlhs : L * (L ^ (4 : ℕ) / 10) = L ^ (5 : ℕ) / 10 := by ring
        have h1 : L ^ (5 : ℕ) / 10 ≤ (3 * q ^ 2 : ℝ) * Real.log 2 := by
          have hq2 : (q : ℝ) ^ (2 : ℕ) = ((q ^ 2 : ℕ) : ℝ) := by push_cast; ring
          nlinarith
        rw [hlhs]
        simpa [Nat.cast_mul, Nat.cast_pow, mul_comm (Real.log 2)] using h1
      have hbig : (n : ℝ) ^ (L ^ (4 : ℕ) / 10) ≤ 4 * (2 : ℝ) ^ (3 * q ^ 2 + 3 * q) * (n : ℝ) := by
        have h1 : (2 : ℝ) ^ (3 * q ^ 2) ≤ (2 : ℝ) ^ (3 * q ^ 2 + 3 * q) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        have h2 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
        nlinarith [show (0 : ℝ) < (2 : ℝ) ^ (3 * q ^ 2 + 3 * q) by positivity]
      have hdiv_ge1 : 1 ≤ 4 * (2 : ℝ) ^ (3 * q ^ 2 + 3 * q) * (n : ℝ) /
          (n : ℝ) ^ (L ^ (4 : ℕ) / 10) :=
        (one_le_div (Real.rpow_pos_of_pos hn_pos _)).mpr hbig
      exact (by linarith : 1 - 4 * (2 : ℝ) ^ (3 * q ^ 2 + 3 * q) * (n : ℝ) /
        (n : ℝ) ^ (L ^ (4 : ℕ) / 10) ≤ 0).trans measureReal_nonneg

/-- Repaired Lemma 3.4 (`\label{lem:conc-ine}`, `mainfile.tex:573-609`): with probability at least
`1 - 4 * 2 ^ (3 * q ^ 2 + 3 * q) * n / n ^ ((log n) ^ 4 / 30)` over `c ~ uniformHashPMF n`,
every level `ℓ ∈ levelRange n` satisfies `D.SatisfiesTraceConc ℓ (hardFormula ... c)`. -/
theorem prob_satisfiesTraceConc_ge (n q : ℕ) (hn : 16 ≤ n)
    (hlog : 10 ≤ Real.log (n : ℝ)) (D : DetSemiObliviousCounter n q) :
    let μ := (uniformHashPMF n (by omega)).toMeasure
    1 - 4 * (2 : ℝ) ^ (3 * q ^ 2 + 3 * q) * (n : ℝ) /
          (n : ℝ) ^ ((Real.log (n : ℝ)) ^ (4 : ℕ) / 30) ≤
      μ.real {c : HashSeed n | ∀ ℓ : ℕ, ∀ hℓ : ℓ ∈ levelRange n,
        D.SatisfiesTraceConc ℓ
          (hardFormula n ℓ (by omega) (le_of_mem_levelRange (by omega) hℓ) c)} := by
  have h10 := prob_satisfiesTraceConc_ge_tenth n q hn hlog D
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hexp : (Real.log (n : ℝ)) ^ (4 : ℕ) / 30 ≤ (Real.log (n : ℝ)) ^ (4 : ℕ) / 10 :=
    div_le_div_of_nonneg_left (pow_nonneg (by linarith) 4) (by norm_num) (by norm_num)
  have hpow : (n : ℝ) ^ ((Real.log (n : ℝ)) ^ (4 : ℕ) / 30) ≤
      (n : ℝ) ^ ((Real.log (n : ℝ)) ^ (4 : ℕ) / 10) :=
    Real.rpow_le_rpow_of_exponent_le hn1 hexp
  have hdiv : 4 * (2 : ℝ) ^ (3 * q ^ 2 + 3 * q) * (n : ℝ) /
        (n : ℝ) ^ ((Real.log (n : ℝ)) ^ (4 : ℕ) / 10) ≤
      4 * (2 : ℝ) ^ (3 * q ^ 2 + 3 * q) * (n : ℝ) /
        (n : ℝ) ^ ((Real.log (n : ℝ)) ^ (4 : ℕ) / 30) :=
    div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos (by positivity) _) hpow
  linarith

/-- Corollary of `prob_satisfiesTraceConc_ge_tenth` with denominator exponent `(log n) ^ 3` when
`10 ≤ log n` (note `(log n) ^ 3 ≤ (log n) ^ 4 / 10`). -/
theorem prob_satisfiesTraceConc_ge_log_cube (n q : ℕ) (hn : 16 ≤ n)
    (hlog : 10 ≤ Real.log (n : ℝ)) (D : DetSemiObliviousCounter n q) :
    let μ := (uniformHashPMF n (by omega)).toMeasure
    1 - 4 * (2 : ℝ) ^ (3 * q ^ 2 + 3 * q) * (n : ℝ) /
          (n : ℝ) ^ ((Real.log (n : ℝ)) ^ (3 : ℕ)) ≤
      μ.real {c : HashSeed n | ∀ ℓ : ℕ, ∀ hℓ : ℓ ∈ levelRange n,
        D.SatisfiesTraceConc ℓ
          (hardFormula n ℓ (by omega) (le_of_mem_levelRange (by omega) hℓ) c)} := by
  have h10 := prob_satisfiesTraceConc_ge_tenth n q hn hlog D
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hexp : (Real.log (n : ℝ)) ^ (3 : ℕ) ≤ (Real.log (n : ℝ)) ^ (4 : ℕ) / 10 := by
    have hmul : 10 * (Real.log (n : ℝ)) ^ (3 : ℕ) ≤
        Real.log (n : ℝ) * (Real.log (n : ℝ)) ^ (3 : ℕ) :=
      mul_le_mul_of_nonneg_right hlog (pow_nonneg (by linarith) 3)
    have heq : Real.log (n : ℝ) * (Real.log (n : ℝ)) ^ (3 : ℕ) = (Real.log (n : ℝ)) ^ (4 : ℕ) := by
      ring
    linarith
  have hpow : (n : ℝ) ^ ((Real.log (n : ℝ)) ^ (3 : ℕ)) ≤
      (n : ℝ) ^ ((Real.log (n : ℝ)) ^ (4 : ℕ) / 10) :=
    Real.rpow_le_rpow_of_exponent_le hn1 hexp
  have hdiv : 4 * (2 : ℝ) ^ (3 * q ^ 2 + 3 * q) * (n : ℝ) /
        (n : ℝ) ^ ((Real.log (n : ℝ)) ^ (4 : ℕ) / 10) ≤
      4 * (2 : ℝ) ^ (3 * q ^ 2 + 3 * q) * (n : ℝ) /
        (n : ℝ) ^ ((Real.log (n : ℝ)) ^ (3 : ℕ)) :=
    div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos (by positivity) _) hpow
  linarith

end MainConcentration

end Papers.arxiv_2306_10281

end
