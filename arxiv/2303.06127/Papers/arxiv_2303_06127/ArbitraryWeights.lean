module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Allan Borodin, Christodoulos Karavasilis,
   "Any-Order Online Interval Selection", arXiv:2303.06127, https://arxiv.org/abs/2303.06127.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_06127.Defs
public import Papers.arxiv_2303_06127.RandDefs
public import Cslib.Probability.PMF
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Any-Order Online Interval Selection: Arbitrary Weights

Formalization of Section 4 of Allan Borodin and Christodoulos Karavasilis,
*Any-Order Online Interval Selection* (`arXiv:2303.06127`, `main.tex:610-623`):

- Unconditional proof (under standard Lean axioms) that the barely-random 2-competitive
  single-length algorithm of Fung et al. (2014, Theorem 3.1) works in any arrival order
  (`fungParityRun`, `fungAlg`, `fung_two_competitive`, `main.tex:612`).
- Algorithm `ARB` (`arbAlg`) and the main theorem (`theorem_arb_2k_competitive`,
  `main.tex:614-621`): `2k`-competitiveness for any-order weighted interval selection with `k`
  distinct lengths.
- Unknown-lengths / unknown-`k` reservoir-sampling online variant (`arbReservoirAlg`,
  `arbReservoirAlg_eq_arbAlg`, `theorem_arb_reservoir_2k_competitive`, `main.tex:622`).
- Unweighted non-revoking randomized `2k`-competitive algorithm (`greedyOnLength`,
  `distinctLengthsSeq`, `greedyOnLengthIndex`, `classifyGreedyAlg`,
  `theorem_unweighted_no_revoke_2k`, `main.tex:622`).
-/

public section

namespace Papers.arxiv_2303_06127

open scoped ENNReal

/-! ### Grid-Point Partition & Fung et al. (2014) in Any Arrival Order (`main.tex:611-612`) -/

/-- Unique integer grid index `⌈I.start / L⌉` whose grid point `p * L` lies in `[I.start, I.finish)`
whenever `I.length = L > 0`. -/
public noncomputable def gridPoint (L : ℝ) (I : HalfOpenInterval) : ℤ :=
  ⌈I.start / L⌉

/-- Parity class (`Bool`) of `gridPoint L I`. -/
public noncomputable def gridParity (L : ℝ) (I : HalfOpenInterval) : Bool :=
  decide (gridPoint L I % 2 = 0)

/-- For an interval `I` of length `L > 0`, `gridPoint L I * L` lies inside `[I.start, I.finish)`. -/
public theorem gridPoint_mem_interval {L : ℝ} (hL : 0 < L) {I : HalfOpenInterval}
    (hlen : I.length = L) :
    I.start ≤ (gridPoint L I : ℝ) * L ∧ (gridPoint L I : ℝ) * L < I.finish := by
  have hfin : I.finish = I.start + L := by
    rw [HalfOpenInterval.length_eq] at hlen; linarith
  have hle : I.start / L ≤ (gridPoint L I : ℝ) := Int.le_ceil (I.start / L)
  have hlt : (gridPoint L I : ℝ) < I.start / L + 1 := Int.ceil_lt_add_one (I.start / L)
  constructor
  · have h1 := (div_le_iff₀ hL).mp hle
    exact h1
  · have h2 : (gridPoint L I : ℝ) * L < (I.start / L + 1) * L :=
      mul_lt_mul_of_pos_right hlt hL
    have h3 : (I.start / L + 1) * L = I.start + L := by field_simp [ne_of_gt hL]
    linarith

/-- Two length-`L` intervals with the same `gridPoint` necessarily conflict. -/
public theorem gridPoint_eq_implies_conflicts {L : ℝ} (hL : 0 < L) {I J : HalfOpenInterval}
    (hI : I.length = L) (hJ : J.length = L) (heq : gridPoint L I = gridPoint L J) :
    I.Conflicts J := by
  obtain ⟨hI1, hI2⟩ := gridPoint_mem_interval hL hI
  obtain ⟨hJ1, hJ2⟩ := gridPoint_mem_interval hL hJ
  rw [heq] at hI1 hI2
  rw [HalfOpenInterval.conflicts_iff]
  exact ⟨lt_of_le_of_lt hI1 hJ2, lt_of_le_of_lt hJ1 hI2⟩

/-- Two length-`L` intervals of the same `gridParity` with distinct `gridPoint`s are disjoint. -/
public theorem gridPoint_same_parity_ne_disjoint {L : ℝ} (hL : 0 < L) {I J : HalfOpenInterval}
    (hI : I.length = L) (hJ : J.length = L)
    (hpar : gridParity L I = gridParity L J) (hne : gridPoint L I ≠ gridPoint L J) :
    ¬ I.Conflicts J := by
  have hmod : gridPoint L I % 2 = gridPoint L J % 2 := by
    unfold gridParity at hpar
    have hiff : gridPoint L I % 2 = 0 ↔ gridPoint L J % 2 = 0 := by
      simpa using congrArg (· = true) hpar
    omega
  have hlower : ∀ (A : HalfOpenInterval), A.length = L →
      ((gridPoint L A - 1 : ℤ) : ℝ) * L < A.start := by
    intro A _
    have hlt : ((gridPoint L A - 1 : ℤ) : ℝ) < A.start / L := by
      by_contra hge
      push Not at hge
      have hceil : ⌈A.start / L⌉ ≤ gridPoint L A - 1 := Int.ceil_le.mpr hge
      unfold gridPoint at hceil
      omega
    have hmul := mul_lt_mul_of_pos_right hlt hL
    have hdiv : A.start / L * L = A.start := div_mul_cancel₀ _ (ne_of_gt hL)
    linarith
  have hupper : ∀ (A : HalfOpenInterval), A.length = L →
      A.finish ≤ ((gridPoint L A + 1 : ℤ) : ℝ) * L := by
    intro A hA
    obtain ⟨hA1, _⟩ := gridPoint_mem_interval hL hA
    have hfin : A.finish = A.start + L := by rw [HalfOpenInterval.length_eq] at hA; linarith
    push_cast
    linarith
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h2 : gridPoint L I + 1 ≤ gridPoint L J - 1 := by omega
    have h2r : ((gridPoint L I + 1 : ℤ) : ℝ) ≤ ((gridPoint L J - 1 : ℤ) : ℝ) := by
      exact_mod_cast h2
    have hfinI := hupper I hI
    have hstJ := hlower J hJ
    exact HalfOpenInterval.not_conflicts_of_finish_le_start (by nlinarith)
  · have h2 : gridPoint L J + 1 ≤ gridPoint L I - 1 := by omega
    have h2r : ((gridPoint L J + 1 : ℤ) : ℝ) ≤ ((gridPoint L I - 1 : ℤ) : ℝ) := by
      exact_mod_cast h2
    have hfinJ := hupper J hJ
    have hstI := hlower I hI
    exact fun hc ↦ HalfOpenInterval.not_conflicts_of_finish_le_start (by nlinarith) hc.symm

/-- Deterministic online step for the parity-`b` component of Fung et al. (2014): ignores intervals
not of length `L` and parity `b`; otherwise keeps the maximum-weight interval at each grid point. -/
public noncomputable def fungParityStep (L : ℝ) (b : Bool) (S : Finset WeightedInterval)
    (x : WeightedInterval) : Finset WeightedInterval := by
  classical
  exact
    if x.interval.length = L ∧ gridParity L x.interval = b then
      if ∀ y ∈ S, gridPoint L y.interval = gridPoint L x.interval → y.weight < x.weight then
        insert x (S.filter (fun y ↦ gridPoint L y.interval ≠ gridPoint L x.interval))
      else S
    else S

/-- Online execution of `fungParityStep L b` over an arrival sequence `inst` from state `S`. -/
public noncomputable def fungParityRunFrom (L : ℝ) (b : Bool) (S : Finset WeightedInterval) :
    List WeightedInterval → Finset WeightedInterval
  | [] => S
  | x :: xs => fungParityRunFrom L b (fungParityStep L b S x) xs

/-- Online execution of the deterministic parity-`b` component of Fung et al. from `∅`. -/
public noncomputable def fungParityRun (L : ℝ) (b : Bool) (inst : List WeightedInterval) :
    Finset WeightedInterval :=
  fungParityRunFrom L b ∅ inst

/-- Append law for `fungParityRunFrom`. -/
public theorem fungParityRunFrom_append (L : ℝ) (b : Bool) (S : Finset WeightedInterval)
    (l₁ l₂ : List WeightedInterval) :
    fungParityRunFrom L b S (l₁ ++ l₂) = fungParityRunFrom L b (fungParityRunFrom L b S l₁) l₂ := by
  induction l₁ generalizing S with
  | nil => rfl
  | cons x xs ih => exact ih (fungParityStep L b S x)

/-- Single-step append law for `fungParityRun`. -/
public theorem fungParityRun_append_singleton (L : ℝ) (b : Bool) (inst : List WeightedInterval)
    (x : WeightedInterval) :
    fungParityRun L b (inst ++ [x]) = fungParityStep L b (fungParityRun L b inst) x := by
  rw [fungParityRun, fungParityRunFrom_append L b ∅ inst [x]]
  rfl

/-- `fungParityStep` is unchanged if `x.interval.length ≠ L`. -/
public theorem fungParityStep_of_length_ne {L : ℝ} (b : Bool) (S : Finset WeightedInterval)
    {x : WeightedInterval} (hne : x.interval.length ≠ L) :
    fungParityStep L b S x = S := by
  classical
  unfold fungParityStep
  have hnot : ¬ (x.interval.length = L ∧ gridParity L x.interval = b) := fun h ↦ hne h.1
  simp only [hnot, ↓reduceIte]

/-- `fungParityRun` ignores intervals whose length is not `L`. -/
public theorem fungParityRun_filter_length (L : ℝ) (b : Bool) (inst : List WeightedInterval) :
    fungParityRun L b (inst.filter (fun x ↦ @decide (x.interval.length = L)
      (Classical.propDecidable _))) = fungParityRun L b inst := by
  induction inst using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs x ih =>
    rw [List.filter_append, List.filter_cons, List.filter_nil]
    by_cases hlen : x.interval.length = L
    · have hdec : @decide (x.interval.length = L) (Classical.propDecidable _) = true :=
        decide_eq_true hlen
      rw [hdec]
      simp only [↓reduceIte]
      rw [fungParityRun_append_singleton, fungParityRun_append_singleton, ih]
    · have hdec : @decide (x.interval.length = L) (Classical.propDecidable _) = false :=
        decide_eq_false hlen
      rw [hdec]
      simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil]
      rw [fungParityRun_append_singleton, fungParityStep_of_length_ne b _ hlen, ih]

/-- Core invariant of `fungParityRun L b inst`:
1. every chosen interval comes from `inst`, has length `L` and parity `b`;
2. distinct chosen intervals have distinct grid points (hence form a feasible set);
3. every interval `x ∈ inst` of length `L` and parity `b` is dominated at its grid point by some
   interval in `fungParityRun L b inst`. -/
private theorem fungParityRun_invariant (L : ℝ) (b : Bool)
    (inst : List WeightedInterval) :
    let S := fungParityRun L b inst
    (∀ y ∈ S, y ∈ inst ∧ y.interval.length = L ∧ gridParity L y.interval = b) ∧
    (∀ y₁ ∈ S, ∀ y₂ ∈ S, y₁ ≠ y₂ → gridPoint L y₁.interval ≠ gridPoint L y₂.interval) ∧
    (∀ x ∈ inst, x.interval.length = L → gridParity L x.interval = b →
      ∃ y ∈ S, gridPoint L y.interval = gridPoint L x.interval ∧ x.weight ≤ y.weight) := by
  classical
  induction inst using List.reverseRecOn with
  | nil =>
    refine ⟨fun _ h ↦ absurd h (Finset.notMem_empty _),
      fun _ h ↦ absurd h (Finset.notMem_empty _),
      fun _ h ↦ absurd h List.not_mem_nil⟩
  | append_singleton xs x ih =>
    rcases ih with ⟨hmem, huniq, hdom⟩
    dsimp only
    rw [fungParityRun_append_singleton]
    set S := fungParityRun L b xs
    unfold fungParityStep
    split_ifs with hmatch hgt
    · -- `x` is inserted, evicting any prior element at `gridPoint L x.interval`
      refine ⟨?_, ?_, ?_⟩
      · intro y hy
        rw [Finset.mem_insert, Finset.mem_filter] at hy
        rcases hy with rfl | ⟨hyS, _⟩
        · exact ⟨List.mem_append_right _ List.mem_cons_self, hmatch.1, hmatch.2⟩
        · obtain ⟨h1, h2, h3⟩ := hmem y hyS
          exact ⟨List.mem_append_left _ h1, h2, h3⟩
      · intro y₁ hy₁ y₂ hy₂ hne
        rw [Finset.mem_insert, Finset.mem_filter] at hy₁ hy₂
        rcases hy₁ with rfl | ⟨hy₁S, hgp₁⟩ <;> rcases hy₂ with rfl | ⟨hy₂S, hgp₂⟩
        · exact absurd rfl hne
        · exact Ne.symm hgp₂
        · exact hgp₁
        · exact huniq y₁ hy₁S y₂ hy₂S hne
      · intro z hz hzl hzp
        rw [List.mem_append, List.mem_singleton] at hz
        rcases hz with hzx | rfl
        · obtain ⟨y, hyS, hgp, hw⟩ := hdom z hzx hzl hzp
          by_cases hsame : gridPoint L y.interval = gridPoint L x.interval
          · refine ⟨x, Finset.mem_insert_self _ _, hsame.symm.trans hgp, ?_⟩
            have hlt := hgt y hyS hsame
            linarith
          · refine ⟨y, Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hyS, hsame⟩), hgp, hw⟩
        · exact ⟨z, Finset.mem_insert_self _ _, rfl, le_rfl⟩
    · -- `x` matches `(L, b)` but is dominated by an existing `y₀ ∈ S` at its grid point
      push Not at hgt
      obtain ⟨y₀, hy₀S, hy₀gp, hy₀w⟩ := hgt
      refine ⟨?_, huniq, ?_⟩
      · intro y hy
        obtain ⟨h1, h2, h3⟩ := hmem y hy
        exact ⟨List.mem_append_left _ h1, h2, h3⟩
      · intro z hz hzl hzp
        rw [List.mem_append, List.mem_singleton] at hz
        rcases hz with hzx | rfl
        · exact hdom z hzx hzl hzp
        · exact ⟨y₀, hy₀S, hy₀gp, hy₀w⟩
    · -- `x` does not match `(L, b)`
      refine ⟨?_, huniq, ?_⟩
      · intro y hy
        obtain ⟨h1, h2, h3⟩ := hmem y hy
        exact ⟨List.mem_append_left _ h1, h2, h3⟩
      · intro z hz hzl hzp
        rw [List.mem_append, List.mem_singleton] at hz
        rcases hz with hzx | rfl
        · exact hdom z hzx hzl hzp
        · exact absurd ⟨hzl, hzp⟩ hmatch

/-- `fungParityRun L b inst` always outputs a weighted-feasible solution for `inst`. -/
public theorem fungParityRun_isWeightedFeasibleFor {L : ℝ} (hL : 0 < L) (b : Bool)
    (inst : List WeightedInterval) :
    IsWeightedFeasibleFor inst (fungParityRun L b inst) := by
  obtain ⟨hmem, huniq, _⟩ := fungParityRun_invariant L b inst
  rw [isWeightedFeasibleFor_iff]
  refine ⟨fun y hy ↦ (hmem y hy).1, ?_⟩
  rw [isWeightedFeasible_iff]
  intro y₁ hy₁ y₂ hy₂ hne
  have h1 := hmem y₁ hy₁
  have h2 := hmem y₂ hy₂
  exact gridPoint_same_parity_ne_disjoint hL h1.2.1 h2.2.1 (h1.2.2.trans h2.2.2.symm)
    (huniq y₁ hy₁ y₂ hy₂ hne)

/-- Deterministic sum bound of the two parity runs of Fung et al. (2014) on any length-`L`
sub-instance in any arrival order (`main.tex:612`). -/
public theorem fungParityRun_sum_ge_optWeight {L : ℝ} (hL : 0 < L)
    (inst : List WeightedInterval) (hlen : ∀ x ∈ inst, x.interval.length = L) :
    optWeight inst ≤
      totalWeight (fungParityRun L false inst) + totalWeight (fungParityRun L true inst) := by
  classical
  obtain ⟨O, hO, hOeq⟩ := exists_opt_weighted inst
  obtain ⟨hOmem, hOfe⟩ := (isWeightedFeasibleFor_iff inst O).mp hO
  rw [← hOeq]
  have hbound : ∀ b : Bool,
      totalWeight (O.filter (fun x ↦ gridParity L x.interval = b)) ≤
      totalWeight (fungParityRun L b inst) := by
    intro b
    obtain ⟨hmem, huniq, hdom⟩ := fungParityRun_invariant L b inst
    let Ob := O.filter (fun x ↦ gridParity L x.interval = b)
    let Sb := fungParityRun L b inst
    have hex : ∀ x : WeightedInterval,
        ∃ y : WeightedInterval,
          x ∈ Ob →
            y ∈ Sb ∧ gridPoint L y.interval = gridPoint L x.interval ∧ x.weight ≤ y.weight := by
      intro x
      by_cases hx : x ∈ Ob
      · rw [Finset.mem_filter] at hx
        obtain ⟨y, hyS, hgp, hw⟩ := hdom x (hOmem x hx.1) (hlen x (hOmem x hx.1)) hx.2
        exact ⟨y, fun _ ↦ ⟨hyS, hgp, hw⟩⟩
      · exact ⟨x, fun h ↦ absurd h hx⟩
    choose f hf using hex
    have hinj : Set.InjOn f (Ob : Set WeightedInterval) := by
      intro x₁ hx₁ x₂ hx₂ heq
      have h1 := hf x₁ hx₁
      have h2 := hf x₂ hx₂
      have hgp : gridPoint L x₁.interval = gridPoint L x₂.interval := by
        rw [← h1.2.1, heq, h2.2.1]
      by_contra hne
      have hx₁O : x₁ ∈ O := (Finset.mem_filter.mp hx₁).1
      have hx₂O : x₂ ∈ O := (Finset.mem_filter.mp hx₂).1
      exact ((isWeightedFeasible_iff O).mp hOfe) x₁ hx₁O x₂ hx₂O hne
        (gridPoint_eq_implies_conflicts hL (hlen x₁ (hOmem x₁ hx₁O)) (hlen x₂ (hOmem x₂ hx₂O)) hgp)
    have hsub : Ob.image f ⊆ Sb := by
      intro y hy
      rw [Finset.mem_image] at hy
      rcases hy with ⟨x, hx, rfl⟩
      exact (hf x hx).1
    rw [totalWeight_eq, totalWeight_eq]
    calc
      ∑ x ∈ Ob, x.weight ≤ ∑ x ∈ Ob, (f x).weight :=
        Finset.sum_le_sum (fun x hx ↦ (hf x hx).2.2)
      _ = ∑ y ∈ Ob.image f, y.weight := (Finset.sum_image hinj).symm
      _ ≤ ∑ y ∈ Sb, y.weight :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun y _ _ ↦ y.weight_nonneg)
  have hpart : totalWeight O =
      totalWeight (O.filter (fun x ↦ gridParity L x.interval = false)) +
      totalWeight (O.filter (fun x ↦ gridParity L x.interval = true)) := by
    rw [totalWeight_eq, totalWeight_eq, totalWeight_eq,
      ← Finset.sum_filter_add_sum_filter_not O (fun x ↦ gridParity L x.interval = false)]
    congr 1
    apply Finset.sum_congr
    · ext x; simp only [Finset.mem_filter, Bool.eq_false_iff]; tauto
    · intro _ _; rfl
  rw [hpart]
  linarith [hbound false, hbound true]

/-- The barely-random `2`-competitive single-length weighted online algorithm of Fung et al.
(2014, Theorem 3.1) for any-order arrivals (`main.tex:612`): flips `1` fair coin `b : Bool` and
runs `fungParityRun L b`. -/
public noncomputable def fungAlg (L : ℝ) (inst : List WeightedInterval) :
    PMF (Finset WeightedInterval) :=
  (Cslib.Probability.PMF.uniformOfFintype Bool).map (fun b ↦ fungParityRun L b inst)

/-- Every outcome in the support of `fungAlg L inst` is a weighted-feasible solution for `inst`. -/
public theorem fungAlg_support_isWeightedFeasibleFor {L : ℝ} (hL : 0 < L)
    (inst : List WeightedInterval) (S : Finset WeightedInterval)
    (hS : S ∈ (fungAlg L inst).support) :
    IsWeightedFeasibleFor inst S := by
  unfold fungAlg at hS
  rw [PMF.mem_support_map_iff] at hS
  rcases hS with ⟨b, _, rfl⟩
  exact fungParityRun_isWeightedFeasibleFor hL b inst

/-- Exact expected weight formula for `fungAlg L inst`. -/
public theorem fungAlg_expectedWeight (L : ℝ) (inst : List WeightedInterval) :
    expectedWeight (fungAlg L inst) =
      (totalWeight (fungParityRun L false inst) + totalWeight (fungParityRun L true inst)) / 2 := by
  classical
  rw [expectedWeight_eq]
  have htsum : (∑' S : Finset WeightedInterval,
      ((fungAlg L inst) S) * ENNReal.ofReal (totalWeight S)) =
      ∑' b : Bool, (Cslib.Probability.PMF.uniformOfFintype Bool b) *
        ENNReal.ofReal (totalWeight (fungParityRun L b inst)) :=
    Cslib.Probability.PMF.tsum_map_mul (Cslib.Probability.PMF.uniformOfFintype Bool)
      (fun b ↦ fungParityRun L b inst) (fun S ↦ ENNReal.ofReal (totalWeight S))
  have hLHS : (∑' S : Finset WeightedInterval, ((fungAlg L inst) S).toReal * totalWeight S) =
      (∑' S : Finset WeightedInterval,
        ((fungAlg L inst) S) * ENNReal.ofReal (totalWeight S)).toReal := by
    rw [ENNReal.tsum_toReal_eq (fun S ↦
      ENNReal.mul_ne_top (PMF.apply_ne_top _ S) ENNReal.ofReal_ne_top)]
    congr 1; funext S
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (totalWeight_nonneg S)]
  rw [hLHS, htsum, tsum_fintype, Fintype.sum_bool]
  have huf : ∀ b : Bool, Cslib.Probability.PMF.uniformOfFintype Bool b = (2 : ℝ≥0∞)⁻¹ := by
    intro b
    rw [Cslib.Probability.PMF.uniformOfFintype_apply]
    simp
  rw [huf true, huf false,
    ENNReal.toReal_add (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top)
      (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top),
    ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (totalWeight_nonneg _), ENNReal.toReal_ofReal (totalWeight_nonneg _)]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  ring

/-- Fung et al. (2014, Theorem 3.1) for any-order arrivals (`main.tex:612`), proved unconditionally
under standard Lean axioms: `fungAlg L` is `2`-competitive on arbitrary-weight instances of uniform
length `L > 0`. -/
public theorem fung_two_competitive {L : ℝ} (hL : 0 < L)
    (inst : List WeightedInterval) (hlen : ∀ x ∈ inst, x.interval.length = L) :
    optWeight inst ≤ 2 * expectedWeight (fungAlg L inst) := by
  rw [fungAlg_expectedWeight]
  have hsum := fungParityRun_sum_ge_optWeight hL inst hlen
  linarith

/-! ### Algorithm `ARB` (`main.tex:612-621`) -/

/-- Algorithm `ARB` (`main.tex:612`): chooses one length `L ∈ Ls` uniformly at random and executes
`fungAlg L` on the stream (looking only at intervals of length `L`). -/
public noncomputable def arbAlg (Ls : Finset ℝ) (hne : Ls.Nonempty)
    (inst : List WeightedInterval) : PMF (Finset WeightedInterval) :=
  (Cslib.Probability.PMF.uniformOfFinset Ls hne).bind (fun L ↦ fungAlg L inst)

/-- Every outcome in the support of `arbAlg Ls hne inst` is a weighted-feasible solution. -/
public theorem arbAlg_support_isWeightedFeasibleFor {Ls : Finset ℝ} (hne : Ls.Nonempty)
    (hpos : ∀ L ∈ Ls, 0 < L) (inst : List WeightedInterval) (S : Finset WeightedInterval)
    (hS : S ∈ (arbAlg Ls hne inst).support) :
    IsWeightedFeasibleFor inst S := by
  unfold arbAlg at hS
  rw [PMF.mem_support_bind_iff] at hS
  rcases hS with ⟨L, hL, hSL⟩
  have hLmem : L ∈ Ls := (Cslib.Probability.PMF.mem_support_uniformOfFinset_iff hne L).mp hL
  exact fungAlg_support_isWeightedFeasibleFor (hpos L hLmem) inst S hSL

/-- Expected weight of `arbAlg Ls hne inst` is the uniform average of `expectedWeight (fungAlg L)`
over `L ∈ Ls`. -/
public theorem arbAlg_expectedWeight (Ls : Finset ℝ) (hne : Ls.Nonempty)
    (inst : List WeightedInterval) :
    expectedWeight (arbAlg Ls hne inst) =
      (∑ L ∈ Ls, expectedWeight (fungAlg L inst)) / (Ls.card : ℝ) := by
  classical
  rw [expectedWeight_eq]
  have hLHS : (∑' S : Finset WeightedInterval, ((arbAlg Ls hne inst) S).toReal * totalWeight S) =
      (∑' S : Finset WeightedInterval,
        ((arbAlg Ls hne inst) S) * ENNReal.ofReal (totalWeight S)).toReal := by
    rw [ENNReal.tsum_toReal_eq (fun S ↦
      ENNReal.mul_ne_top (PMF.apply_ne_top _ S) ENNReal.ofReal_ne_top)]
    congr 1; funext S
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (totalWeight_nonneg S)]
  rw [hLHS]
  unfold arbAlg
  rw [Cslib.Probability.PMF.tsum_bind_mul]
  have hinner : ∀ L : ℝ,
      (∑' S : Finset WeightedInterval, fungAlg L inst S * ENNReal.ofReal (totalWeight S)) =
      ENNReal.ofReal (expectedWeight (fungAlg L inst)) := by
    intro L
    have hmap := Cslib.Probability.PMF.tsum_map_mul (Cslib.Probability.PMF.uniformOfFintype Bool)
      (fun b ↦ fungParityRun L b inst) (fun S ↦ ENNReal.ofReal (totalWeight S))
    change (∑' S, ((Cslib.Probability.PMF.uniformOfFintype Bool).map
      (fun b ↦ fungParityRun L b inst) S) * ENNReal.ofReal (totalWeight S)) = _
    rw [hmap, tsum_fintype, Fintype.sum_bool, fungAlg_expectedWeight]
    have huf : ∀ b : Bool, Cslib.Probability.PMF.uniformOfFintype Bool b = (2 : ℝ≥0∞)⁻¹ := by
      intro b; rw [Cslib.Probability.PMF.uniformOfFintype_apply]; simp
    rw [huf true, huf false]
    have hne1 : (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal (totalWeight (fungParityRun L true inst)) ≠ ⊤ :=
      ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top
    have hne2 : (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal (totalWeight (fungParityRun L false inst)) ≠ ⊤ :=
      ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top
    have hsum_ne : (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal (totalWeight (fungParityRun L true inst)) +
        (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal (totalWeight (fungParityRun L false inst)) ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨hne1, hne2⟩
    rw [← ENNReal.ofReal_toReal hsum_ne]
    congr 1
    rw [ENNReal.toReal_add hne1 hne2, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (totalWeight_nonneg _), ENNReal.toReal_ofReal (totalWeight_nonneg _)]
    simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    ring
  simp_rw [hinner]
  have htsum_eq : (∑' L : ℝ, Cslib.Probability.PMF.uniformOfFinset Ls hne L *
      ENNReal.ofReal (expectedWeight (fungAlg L inst))) =
      ∑ L ∈ Ls, ((Ls.card : ℝ≥0∞)⁻¹ * ENNReal.ofReal (expectedWeight (fungAlg L inst))) := by
    rw [tsum_eq_sum (s := Ls)]
    · apply Finset.sum_congr rfl
      intro L hL
      rw [Cslib.Probability.PMF.uniformOfFinset_apply]
      simp [hL]
    · intro L hL
      rw [Cslib.Probability.PMF.uniformOfFinset_apply]
      simp [hL]
  rw [htsum_eq, ENNReal.toReal_sum (fun L _ ↦
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (by exact_mod_cast hne.card_pos.ne'))
      ENNReal.ofReal_ne_top)]
  have hexp_nn : ∀ L, 0 ≤ expectedWeight (fungAlg L inst) := fun L ↦ by
    rw [fungAlg_expectedWeight]
    linarith [totalWeight_nonneg (fungParityRun L false inst),
      totalWeight_nonneg (fungParityRun L true inst)]
  have hterm : ∀ L ∈ Ls,
      ((Ls.card : ℝ≥0∞)⁻¹ * ENNReal.ofReal (expectedWeight (fungAlg L inst))).toReal =
      expectedWeight (fungAlg L inst) / (Ls.card : ℝ) := by
    intro L _
    rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal (hexp_nn L), inv_mul_eq_div]
  rw [Finset.sum_congr rfl hterm, Finset.sum_div]

/-- Theorem (`main.tex:614-621`): Algorithm `ARB` achieves a competitive ratio of `2k` for
any-order online interval selection with `k` distinct lengths and arbitrary nonnegative weights. -/
public theorem theorem_arb_2k_competitive {Ls : Finset ℝ} (hne : Ls.Nonempty)
    (hpos : ∀ L ∈ Ls, 0 < L) (inst : List WeightedInterval)
    (hcov : ∀ x ∈ inst, x.interval.length ∈ Ls) :
    optWeight inst ≤ 2 * (Ls.card : ℝ) * expectedWeight (arbAlg Ls hne inst) := by
  classical
  obtain ⟨O, hO, hOeq⟩ := exists_opt_weighted inst
  obtain ⟨hOmem, hOfe⟩ := (isWeightedFeasibleFor_iff inst O).mp hO
  have hpart : optWeight inst =
      ∑ L ∈ Ls, totalWeight (O.filter (fun x ↦ x.interval.length = L)) := by
    rw [← hOeq, totalWeight_eq]
    simp_rw [totalWeight_eq]
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun x : WeightedInterval ↦ x.interval.length)
      (fun x hx ↦ hcov x (hOmem x hx))]
  have hle_each : ∀ L ∈ Ls,
      totalWeight (O.filter (fun x ↦ x.interval.length = L)) ≤
      2 * expectedWeight (fungAlg L inst) := by
    intro L hL
    let instL := inst.filter (fun x ↦ @decide (x.interval.length = L) (Classical.propDecidable _))
    have hO_L : IsWeightedFeasibleFor instL (O.filter (fun x ↦ x.interval.length = L)) := by
      rw [isWeightedFeasibleFor_iff]
      refine ⟨?_, hOfe.subset (Finset.filter_subset _ _)⟩
      intro x hx
      rw [Finset.mem_filter] at hx
      rw [List.mem_filter]
      exact ⟨hOmem x hx.1, decide_eq_true hx.2⟩
    have h1 : totalWeight (O.filter (fun x ↦ x.interval.length = L)) ≤ optWeight instL :=
      totalWeight_le_optWeight hO_L
    have h2 : optWeight instL ≤ 2 * expectedWeight (fungAlg L instL) := by
      apply fung_two_competitive (hpos L hL)
      intro x hx
      rw [List.mem_filter] at hx
      exact of_decide_eq_true hx.2
    have h3 : expectedWeight (fungAlg L instL) = expectedWeight (fungAlg L inst) := by
      rw [fungAlg_expectedWeight, fungAlg_expectedWeight,
        fungParityRun_filter_length, fungParityRun_filter_length]
    linarith
  have hsum : optWeight inst ≤ ∑ L ∈ Ls, (2 * expectedWeight (fungAlg L inst)) := by
    rw [hpart]
    exact Finset.sum_le_sum hle_each
  rw [← Finset.mul_sum] at hsum
  rw [arbAlg_expectedWeight]
  have hcard_pos : (0 : ℝ) < (Ls.card : ℝ) := Nat.cast_pos.mpr hne.card_pos
  have hcancel : 2 * (Ls.card : ℝ) * ((∑ L ∈ Ls, expectedWeight (fungAlg L inst)) / (Ls.card : ℝ)) =
      2 * ∑ L ∈ Ls, expectedWeight (fungAlg L inst) := by
    field_simp [ne_of_gt hcard_pos]
  linarith

/-! ### Unknown-Lengths / Unknown-`k` Reservoir-Sampling Variant (`main.tex:622`) -/

/-- Set of distinct interval lengths appearing in a weighted arrival sequence. -/
public noncomputable def weightedDistinctLengths (inst : List WeightedInterval) : Finset ℝ := by
  classical
  exact inst.toFinset.image (fun x ↦ x.interval.length)

/-- Membership characterization for `weightedDistinctLengths`. -/
public theorem mem_weightedDistinctLengths_iff (inst : List WeightedInterval) (L : ℝ) :
    L ∈ weightedDistinctLengths inst ↔ ∃ x ∈ inst, x.interval.length = L := by
  classical
  simp [weightedDistinctLengths]

private noncomputable def coinPMF (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF Bool :=
  PMF.ofFintype
    (fun b : Bool ↦ if b then ENNReal.ofReal p else ENNReal.ofReal (1 - p))
    (by
      rw [Fintype.sum_bool]
      simp only [↓reduceIte, Bool.false_eq_true]
      rw [← ENNReal.ofReal_add hp0 (by linarith)]
      norm_num)

/-- Online reservoir-sampling step (`main.tex:622`): tracks the set of lengths seen so far and a
currently active `(L, S)` pair for fixed parity bit `b`; when the `i`-th distinct length arrives,
restarts on that new length with probability `1 / i`. -/
public noncomputable def arbReservoirStep (b : Bool)
    (st : Finset ℝ × Option (ℝ × Finset WeightedInterval)) (x : WeightedInterval) :
    PMF (Finset ℝ × Option (ℝ × Finset WeightedInterval)) := by
  classical
  let seen := st.1
  let cur := st.2
  let Lx := x.interval.length
  exact
    if Lx ∈ seen then
      PMF.pure (seen, cur.map (fun p ↦ (p.1, fungParityStep p.1 b p.2 x)))
    else
      let seen' := insert Lx seen
      let p : ℝ := 1 / (seen'.card : ℝ)
      have hp0 : 0 ≤ p := by positivity
      have hp1 : p ≤ 1 := by
        have h1 : (1 : ℝ) ≤ (seen'.card : ℝ) := by
          exact_mod_cast (Finset.card_pos.mpr ⟨Lx, Finset.mem_insert_self _ _⟩)
        exact div_le_one_of_le₀ h1 (by positivity)
      (coinPMF p hp0 hp1).map (fun switch ↦
        if switch then (seen', some (Lx, fungParityStep Lx b ∅ x))
        else (seen', cur))

/-- Online execution of `arbReservoirStep b` over `inst` starting from `(∅, none)`. -/
public noncomputable def arbReservoirRunBit (b : Bool) :
    List WeightedInterval → PMF (Finset ℝ × Option (ℝ × Finset WeightedInterval))
  | [] => PMF.pure (∅, none)
  | x :: xs =>
    -- Fold left in arrival order
    xs.foldl (fun μ y ↦ μ.bind (fun st ↦ arbReservoirStep b st y))
      (arbReservoirStep b (∅, none) x)

/-- Append-singleton law for `arbReservoirRunBit`. -/
private theorem arbReservoirRunBit_append_singleton (b : Bool) (xs : List WeightedInterval)
    (x : WeightedInterval) :
    arbReservoirRunBit b (xs ++ [x]) =
      (arbReservoirRunBit b xs).bind (fun st ↦ arbReservoirStep b st x) := by
  cases xs with
  | nil =>
    simp [arbReservoirRunBit]
  | cons y ys =>
    simp only [List.cons_append, arbReservoirRunBit, List.foldl_append, List.foldl_cons,
      List.foldl_nil]

/-- Online unknown-length / unknown-`k` reservoir-sampling variant of `ARB` (`main.tex:622`):
chooses `1` random parity bit `b : Bool`, runs `arbReservoirRunBit b`, and outputs the active
solution (or `∅` on empty input). -/
public noncomputable def arbReservoirAlg (inst : List WeightedInterval) :
    PMF (Finset WeightedInterval) :=
  (Cslib.Probability.PMF.uniformOfFintype Bool).bind (fun b ↦
    (arbReservoirRunBit b inst).map (fun st ↦
      match st.2 with
      | none => ∅
      | some p => p.2))

private theorem weightedDistinctLengths_nonempty {inst : List WeightedInterval}
    (hne : inst ≠ []) : (weightedDistinctLengths inst).Nonempty := by
  obtain ⟨x, _, rfl⟩ := List.exists_cons_of_ne_nil hne
  exact ⟨x.interval.length, (mem_weightedDistinctLengths_iff _ _).mpr ⟨x, List.mem_cons_self, rfl⟩⟩

/-- Exact induction invariant for `arbReservoirRunBit b inst`: on any non-empty stream `inst`,
the state is uniformly distributed over `(Ls, some (L, fungParityRun L b inst))` for
`L ∈ weightedDistinctLengths inst`. -/
private theorem arbReservoirRunBit_eq_uniform (b : Bool) (inst : List WeightedInterval)
    (hLs : (weightedDistinctLengths inst).Nonempty) :
    arbReservoirRunBit b inst =
      (Cslib.Probability.PMF.uniformOfFinset (weightedDistinctLengths inst) hLs).map
        (fun L ↦ (weightedDistinctLengths inst, some (L, fungParityRun L b inst))) := by
  classical
  induction inst using List.reverseRecOn with
  | nil =>
    obtain ⟨L, hL⟩ := hLs
    obtain ⟨_, hx, _⟩ := (mem_weightedDistinctLengths_iff [] L).mp hL
    exact absurd hx List.not_mem_nil
  | append_singleton xs x ih =>
    by_cases hxs : xs = []
    · subst hxs
      have hLs_eq : weightedDistinctLengths [x] = {x.interval.length} := by
        ext L; simp [mem_weightedDistinctLengths_iff, eq_comm]
      have hcard1 : (insert x.interval.length (∅ : Finset ℝ)).card = 1 := by simp
      ext st
      simp only [List.nil_append, arbReservoirRunBit, List.foldl_nil, arbReservoirStep,
        Finset.notMem_empty, ↓reduceIte, PMF.map_apply]
      rw [tsum_fintype, Fintype.sum_bool]
      have hcoinT : coinPMF (1 / ((insert x.interval.length (∅ : Finset ℝ)).card : ℝ))
          (by positivity)
          (by
            have h1 : (1 : ℝ) ≤ ((insert x.interval.length (∅ : Finset ℝ)).card : ℝ) := by
              exact_mod_cast (Finset.card_pos.mpr ⟨x.interval.length, Finset.mem_insert_self _ _⟩)
            exact div_le_one_of_le₀ h1 (by positivity)) true = 1 := by
        simp [coinPMF]
      have hcoinF : coinPMF (1 / ((insert x.interval.length (∅ : Finset ℝ)).card : ℝ))
          (by positivity)
          (by
            have h1 : (1 : ℝ) ≤ ((insert x.interval.length (∅ : Finset ℝ)).card : ℝ) := by
              exact_mod_cast (Finset.card_pos.mpr ⟨x.interval.length, Finset.mem_insert_self _ _⟩)
            exact div_le_one_of_le₀ h1 (by positivity)) false = 0 := by
        simp [coinPMF]
      simp only [↓reduceIte, Bool.false_eq_true, hcoinT, hcoinF]
      have hrun1 : fungParityRun x.interval.length b [x] =
          fungParityStep x.interval.length b ∅ x := rfl
      have hins : insert x.interval.length (∅ : Finset ℝ) = weightedDistinctLengths [x] := by
        rw [hLs_eq]; ext L; simp
      rw [tsum_eq_single x.interval.length]
      · rw [Cslib.Probability.PMF.uniformOfFinset_apply]
        simp [hLs_eq, hrun1, hins]
      · intro L hneL
        have hnot : L ∉ weightedDistinctLengths [x] := by rw [hLs_eq]; simpa using hneL
        rw [Cslib.Probability.PMF.uniformOfFinset_apply]
        simp [hnot]
    · set Ls0 := weightedDistinctLengths xs
      have hLs0 : Ls0.Nonempty := weightedDistinctLengths_nonempty hxs
      have hih := ih hLs0
      set Ls1 := weightedDistinctLengths (xs ++ [x])
      have hLs1_eq : Ls1 = insert x.interval.length Ls0 := by
        ext L
        simp only [Ls1, Ls0, mem_weightedDistinctLengths_iff, Finset.mem_insert, List.mem_append,
          List.mem_singleton]
        constructor
        · rintro ⟨z, hz | rfl, rfl⟩
          · exact Or.inr ⟨z, hz, rfl⟩
          · exact Or.inl rfl
        · rintro (rfl | ⟨z, hz, rfl⟩)
          · exact ⟨x, Or.inr rfl, rfl⟩
          · exact ⟨z, Or.inl hz, rfl⟩
      rw [arbReservoirRunBit_append_singleton, hih, PMF.bind_map]
      by_cases hxmem : x.interval.length ∈ Ls0
      · have hLs_same : weightedDistinctLengths (xs ++ [x]) = Ls0 := by
          change Ls1 = Ls0; rw [hLs1_eq, Finset.insert_eq_of_mem hxmem]
        ext st
        simp only [PMF.bind_apply, PMF.map_apply, Function.comp_apply, arbReservoirStep, hxmem,
          ↓reduceIte, Option.map_some, PMF.pure_apply, fungParityRun_append_singleton]
        apply tsum_congr
        intro L
        by_cases hL0 : L ∈ Ls0
        · rw [Cslib.Probability.PMF.uniformOfFinset_apply,
            Cslib.Probability.PMF.uniformOfFinset_apply]
          simp [hLs_same, hL0]
        · rw [Cslib.Probability.PMF.uniformOfFinset_apply,
            Cslib.Probability.PMF.uniformOfFinset_apply]
          simp [hLs_same, hL0]
      · have hcard1 : Ls1.card = Ls0.card + 1 := by
          rw [hLs1_eq, Finset.card_insert_of_notMem hxmem]
        have hrun_new : fungParityRun x.interval.length b xs = ∅ := by
          have hinv := (fungParityRun_invariant x.interval.length b xs).1
          ext z
          simp only [Finset.notMem_empty, iff_false]
          intro hz
          obtain ⟨hzp, hzl, _⟩ := hinv z hz
          exact hxmem ((mem_weightedDistinctLengths_iff _ _).mpr ⟨z, hzp, hzl⟩)
        have hrun_new_app : fungParityRun x.interval.length b (xs ++ [x]) =
            fungParityStep x.interval.length b ∅ x := by
          rw [fungParityRun_append_singleton, hrun_new]
        have hrun_old_app : ∀ L ∈ Ls0,
            fungParityRun L b (xs ++ [x]) = fungParityRun L b xs := by
          intro L hL
          have hneL : x.interval.length ≠ L := fun heq ↦ hxmem (heq ▸ hL)
          rw [fungParityRun_append_singleton, fungParityStep_of_length_ne b _ hneL]
        ext st
        rw [PMF.bind_apply, PMF.map_apply]
        simp only [Function.comp_apply]
        let stNew : Finset ℝ × Option (ℝ × Finset WeightedInterval) :=
          (Ls1, some (x.interval.length, fungParityRun x.interval.length b (xs ++ [x])))
        have hstep_val : ∀ L ∈ Ls0,
            arbReservoirStep b (Ls0, some (L, fungParityRun L b xs)) x st =
              (if st = stNew then (Ls1.card : ℝ≥0∞)⁻¹ else 0) +
              (if st = (Ls1, some (L, fungParityRun L b (xs ++ [x])))
                then ((Ls0.card : ℝ≥0∞) / (Ls1.card : ℝ≥0∞)) else 0) := by
          intro L hL
          simp only [arbReservoirStep, hxmem, ↓reduceIte, PMF.map_apply]
          rw [tsum_fintype, Fintype.sum_bool]
          have hLs1_pos : (0 : ℝ) < (Ls1.card : ℝ) := by rw [hcard1]; positivity
          simp only [↓reduceIte, Bool.false_eq_true, coinPMF, PMF.ofFintype_apply,
            ← hLs1_eq, ← hrun_new_app, ← hrun_old_app L hL, stNew]
          have h1 : ENNReal.ofReal (1 / (Ls1.card : ℝ)) = (Ls1.card : ℝ≥0∞)⁻¹ := by
            rw [one_div, ENNReal.ofReal_inv_of_pos hLs1_pos, ENNReal.ofReal_natCast]
          have h2 : ENNReal.ofReal (1 - 1 / (Ls1.card : ℝ)) =
              (Ls0.card : ℝ≥0∞) / (Ls1.card : ℝ≥0∞) := by
            have hsub : 1 - 1 / (Ls1.card : ℝ) = (Ls0.card : ℝ) / (Ls1.card : ℝ) := by
              have hpos0 : (0 : ℝ) < (Ls0.card : ℝ) + 1 := by positivity
              rw [hcard1]; push_cast; field_simp [ne_of_gt hpos0]; ring
            rw [hsub, ENNReal.ofReal_div_of_pos hLs1_pos, ENNReal.ofReal_natCast,
              ENNReal.ofReal_natCast]
          rw [h1, h2]
        have hLHS_sum : (∑' L : ℝ, Cslib.Probability.PMF.uniformOfFinset Ls0 hLs0 L *
            arbReservoirStep b (Ls0, some (L, fungParityRun L b xs)) x st) =
            ∑ L ∈ Ls0, (Ls0.card : ℝ≥0∞)⁻¹ *
              ((if st = stNew then (Ls1.card : ℝ≥0∞)⁻¹ else 0) +
              (if st = (Ls1, some (L, fungParityRun L b (xs ++ [x])))
                then ((Ls0.card : ℝ≥0∞) / (Ls1.card : ℝ≥0∞)) else 0)) := by
          rw [tsum_eq_sum (s := Ls0)]
          · apply Finset.sum_congr rfl
            intro L hL
            rw [hstep_val L hL, Cslib.Probability.PMF.uniformOfFinset_apply]
            simp [hL]
          · intro L hL
            rw [Cslib.Probability.PMF.uniformOfFinset_apply]
            simp [hL]
        rw [hLHS_sum]
        have hLHS_split : (∑ L ∈ Ls0, (Ls0.card : ℝ≥0∞)⁻¹ *
              ((if st = stNew then (Ls1.card : ℝ≥0∞)⁻¹ else 0) +
              (if st = (Ls1, some (L, fungParityRun L b (xs ++ [x])))
                then ((Ls0.card : ℝ≥0∞) / (Ls1.card : ℝ≥0∞)) else 0))) =
            (if st = stNew then (Ls1.card : ℝ≥0∞)⁻¹ else 0) +
            ∑ L ∈ Ls0, (if st = (Ls1, some (L, fungParityRun L b (xs ++ [x])))
              then (Ls1.card : ℝ≥0∞)⁻¹ else 0) := by
          simp_rw [mul_add]
          rw [Finset.sum_add_distrib]
          have hcard0_ne : (Ls0.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast hLs0.card_pos.ne'
          have hcard0_top : (Ls0.card : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
          congr 1
          · rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
              ENNReal.mul_inv_cancel hcard0_ne hcard0_top, one_mul]
          · apply Finset.sum_congr rfl
            intro L _
            split_ifs
            · rw [div_eq_mul_inv, ← mul_assoc, ENNReal.inv_mul_cancel hcard0_ne hcard0_top, one_mul]
            · simp
        rw [hLHS_split]
        symm
        rw [tsum_eq_sum (s := Ls1)]
        · trans (∑ L ∈ Ls1, if st = (Ls1, some (L, fungParityRun L b (xs ++ [x])))
              then (Ls1.card : ℝ≥0∞)⁻¹ else 0)
          · apply Finset.sum_congr rfl
            intro L hL
            split_ifs
            · rw [Cslib.Probability.PMF.uniformOfFinset_apply]
              simp [Ls1, hL]
            · rfl
          · rw [hLs1_eq, Finset.sum_insert hxmem]
            simp only [← hLs1_eq, stNew]
        · intro L hL
          split_ifs
          · rw [Cslib.Probability.PMF.uniformOfFinset_apply]
            simp [Ls1, hL]
          · rfl

/-- Exact distributional equivalence (`main.tex:622`): on any non-empty weighted stream, the
unknown-lengths online reservoir algorithm `arbReservoirAlg` has the exact same output distribution
as `arbAlg` given the true set of lengths `weightedDistinctLengths inst`. -/
public theorem arbReservoirAlg_eq_arbAlg (inst : List WeightedInterval)
    (hLs : (weightedDistinctLengths inst).Nonempty) :
    arbReservoirAlg inst = arbAlg (weightedDistinctLengths inst) hLs inst := by
  classical
  set Ls := weightedDistinctLengths inst
  unfold arbReservoirAlg arbAlg fungAlg
  have hL : ∀ b : Bool,
      (arbReservoirRunBit b inst).map (fun st ↦ match st.2 with | none => ∅ | some p => p.2) =
      (Cslib.Probability.PMF.uniformOfFinset Ls hLs).map (fun L ↦ fungParityRun L b inst) := by
    intro b
    rw [arbReservoirRunBit_eq_uniform b inst hLs, PMF.map_comp]
    rfl
  simp_rw [hL]
  ext S
  simp only [PMF.bind_apply, PMF.map_apply]
  simp_rw [← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  apply tsum_congr; intro L
  apply tsum_congr; intro b
  split_ifs <;> ring

/-- Corollary (`main.tex:622`): the unknown-lengths / unknown-`k` online reservoir-sampling
variant `arbReservoirAlg` achieves competitive ratio `2k` for `k` distinct lengths. -/
public theorem theorem_arb_reservoir_2k_competitive (inst : List WeightedInterval) :
    optWeight inst ≤
      2 * ((weightedDistinctLengths inst).card : ℝ) * expectedWeight (arbReservoirAlg inst) := by
  by_cases hnil : inst = []
  · subst hnil
    have hopt0 : optWeight [] = 0 := by
      obtain ⟨S, hS, hEq⟩ := exists_opt_weighted []
      have hSmem := ((isWeightedFeasibleFor_iff [] S).mp hS).1
      have hSe : S = ∅ := by
        ext x; simp only [Finset.notMem_empty, iff_false]
        exact fun hx ↦ List.not_mem_nil (hSmem x hx)
      rw [← hEq, hSe, totalWeight_eq, Finset.sum_empty]
    simp [hopt0, weightedDistinctLengths]
  · have hLs : (weightedDistinctLengths inst).Nonempty := weightedDistinctLengths_nonempty hnil
    rw [arbReservoirAlg_eq_arbAlg inst hLs]
    apply theorem_arb_2k_competitive
    · intro L hL
      obtain ⟨x, _, rfl⟩ := (mem_weightedDistinctLengths_iff inst L).mp hL
      exact x.interval.length_pos
    · intro x hx
      exact (mem_weightedDistinctLengths_iff inst x.interval.length).mpr ⟨x, hx, rfl⟩

/-! ### Unweighted Non-Revoking `2k`-Competitive Randomized Algorithm (`main.tex:622`) -/

/-- Simple irrevocable greedy algorithm restricted to intervals of length `L`: accepts `I` iff
`I.length = L` and `I` conflicts with no already-accepted interval (`main.tex:622`). -/
public noncomputable def greedyOnLength (L : ℝ) : IrrevocableDetAlg where
  step _ S I := by
    classical
    exact if I.length = L ∧ ∀ J ∈ S, ¬ J.Conflicts I then insert I S else S
  step_subset _ S I _ J hJ := by
    classical
    split_ifs at hJ with h
    · rw [Finset.mem_insert] at hJ
      exact hJ
    · exact Or.inr hJ
  step_feasible _ S I hS := by
    classical
    split_ifs with h
    · rw [isFeasible_iff]
      intro A hA B hB hne
      rw [Finset.mem_insert] at hA hB
      rcases hA with rfl | hAS <;> rcases hB with rfl | hBS
      · exact absurd rfl hne
      · exact fun hc ↦ h.2 B hBS hc.symm
      · exact h.2 A hAS
      · exact hS.not_conflicts hAS hBS hne
    · exact hS
  irrevocable _ S I _ := by
    classical
    split_ifs
    · exact Finset.subset_insert I S
    · exact Finset.Subset.rfl

/-- Every length-`L` interval in `inst` conflicts with some interval chosen by
`greedyOnLength L`. -/
private theorem greedyOnLength_maximal (L : ℝ) (inst : List HalfOpenInterval)
    {I : HalfOpenInterval} (hI : I ∈ inst) (hIlen : I.length = L) :
    ∃ J ∈ (greedyOnLength L).toDetAlg.run inst, J.Conflicts I := by
  classical
  have hgen : ∀ (hist : List HalfOpenInterval) (S : Finset HalfOpenInterval)
      (xs : List HalfOpenInterval), IsFeasible S → I ∈ xs →
      ∃ J ∈ (greedyOnLength L).toDetAlg.runFrom hist S xs, J.Conflicts I := by
    intro hist S xs hS hIxs
    induction xs generalizing hist S with
    | nil => exact absurd hIxs List.not_mem_nil
    | cons x rest ih =>
      rw [List.mem_cons] at hIxs
      have hS1 : IsFeasible ((greedyOnLength L).toDetAlg.step hist S x) :=
        (greedyOnLength L).toDetAlg.step_feasible hist S x hS
      rcases hIxs with rfl | hrest
      · rw [DetAlg.runFrom_cons]
        by_cases hconf : ∃ J ∈ S, J.Conflicts I
        · rcases hconf with ⟨J, hJS, hc⟩
          have hJ1 : J ∈ (greedyOnLength L).toDetAlg.step hist S I :=
            (greedyOnLength L).irrevocable hist S I hS hJS
          exact ⟨J, (greedyOnLength L).subset_runFrom _ _ _ hS1 hJ1, hc⟩
        · push Not at hconf
          have hI1 : I ∈ (greedyOnLength L).toDetAlg.step hist S I := by
            change I ∈ (if I.length = L ∧ ∀ J ∈ S, ¬ J.Conflicts I then insert I S else S)
            have hcond : I.length = L ∧ ∀ J ∈ S, ¬ J.Conflicts I := ⟨hIlen, hconf⟩
            rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcond h)]
            exact Finset.mem_insert_self I S
          exact ⟨I, (greedyOnLength L).subset_runFrom _ _ _ hS1 hI1,
            HalfOpenInterval.conflicts_self I⟩
      · rw [DetAlg.runFrom_cons]
        exact ih (hist ++ [x]) ((greedyOnLength L).toDetAlg.step hist S x) hS1 hrest
  rw [DetAlg.run_eq]
  exact hgen [] ∅ inst isFeasible_empty hI

/-- Every interval output by `greedyOnLength L` has length `L`. -/
private theorem greedyOnLength_mem_length (L : ℝ) (inst : List HalfOpenInterval)
    {J : HalfOpenInterval} (hJ : J ∈ (greedyOnLength L).toDetAlg.run inst) :
    J.length = L := by
  classical
  have hgen : ∀ (hist : List HalfOpenInterval) (S : Finset HalfOpenInterval)
      (xs : List HalfOpenInterval), (∀ K ∈ S, K.length = L) →
      ∀ K ∈ (greedyOnLength L).toDetAlg.runFrom hist S xs, K.length = L := by
    intro hist S xs hS
    induction xs generalizing hist S with
    | nil =>
      intro K hK; rw [DetAlg.runFrom_nil] at hK; exact hS K hK
    | cons x rest ih =>
      intro K hK
      rw [DetAlg.runFrom_cons] at hK
      apply ih (hist ++ [x]) ((greedyOnLength L).toDetAlg.step hist S x) _ K hK
      intro M hM
      change M ∈ (if x.length = L ∧ ∀ J ∈ S, ¬ J.Conflicts x then insert x S else S) at hM
      split_ifs at hM with hacc
      · rw [Finset.mem_insert] at hM
        rcases hM with rfl | hMS
        · exact hacc.1
        · exact hS M hMS
      · exact hS M hM
  rw [DetAlg.run_eq] at hJ
  exact hgen [] ∅ inst (fun _ h ↦ absurd h (Finset.notMem_empty _)) J hJ

/-- Any interval `J` of length `L` conflicts with at most `2` pairwise-disjoint intervals of
length `L`. -/
private theorem card_conflicting_same_length_le_two {L : ℝ} {O : Finset HalfOpenInterval}
    (hO : IsFeasible O) (hOlen : ∀ I ∈ O, I.length = L)
    {J : HalfOpenInterval} (hJlen : J.length = L) [DecidablePred (J.Conflicts)] :
    (O.filter (fun I ↦ J.Conflicts I)).card ≤ 2 := by
  classical
  by_contra hgt
  push Not at hgt
  have h3 : 3 ≤ (O.filter (fun I ↦ J.Conflicts I)).card := hgt
  obtain ⟨s, hs_sub, hs_card⟩ := Finset.exists_subset_card_eq h3
  rw [Finset.card_eq_three] at hs_card
  rcases hs_card with ⟨A, B, C, hAB, hAC, hBC, rfl⟩
  have hget : ∀ X ∈ ({A, B, C} : Finset HalfOpenInterval),
      X ∈ O ∧ X.length = L ∧ J.Conflicts X := by
    intro X hX
    have hm := Finset.mem_filter.mp (hs_sub hX)
    exact ⟨hm.1, hOlen X hm.1, hm.2⟩
  obtain ⟨hAO, hAL, hAJ⟩ := hget A (by simp)
  obtain ⟨hBO, hBL, hBJ⟩ := hget B (by simp)
  obtain ⟨hCO, hCL, hCJ⟩ := hget C (by simp)
  have hdisj : ∀ {X Y : HalfOpenInterval}, X ∈ O → Y ∈ O → X ≠ Y →
      X.length = L → Y.length = L → X.start + L ≤ Y.start ∨ Y.start + L ≤ X.start := by
    intro X Y hXO hYO hne hXL hYL
    have hnc := (HalfOpenInterval.not_conflicts_iff X Y).mp (hO.not_conflicts hXO hYO hne)
    have hXf : X.finish = X.start + L := by rw [HalfOpenInterval.length_eq] at hXL; linarith
    have hYf : Y.finish = Y.start + L := by rw [HalfOpenInterval.length_eq] at hYL; linarith
    rcases hnc with h1 | h2
    · left; linarith
    · right; linarith
  have hJfin : J.finish = J.start + L := by rw [HalfOpenInterval.length_eq] at hJlen; linarith
  have hbounds : ∀ {X : HalfOpenInterval}, X.length = L → J.Conflicts X →
      J.start - L < X.start ∧ X.start < J.start + L := by
    intro X hXL hXJ
    rw [HalfOpenInterval.conflicts_iff] at hXJ
    have hXf : X.finish = X.start + L := by rw [HalfOpenInterval.length_eq] at hXL; linarith
    exact ⟨by linarith, by linarith⟩
  obtain ⟨hA1, hA2⟩ := hbounds hAL hAJ
  obtain ⟨hB1, hB2⟩ := hbounds hBL hBJ
  obtain ⟨hC1, hC2⟩ := hbounds hCL hCJ
  rcases hdisj hAO hBO hAB hAL hBL with h1 | h1 <;>
    rcases hdisj hAO hCO hAC hAL hCL with h2 | h2 <;>
    rcases hdisj hBO hCO hBC hBL hCL with h3 | h3 <;>
    linarith

/-- Greedy without revoking is `2`-competitive on single-length unweighted instances. -/
public theorem greedyOnLength_two_competitive (L : ℝ) (inst : List HalfOpenInterval)
    (hlen : ∀ I ∈ inst, I.length = L) :
    optSize inst ≤ 2 * ((greedyOnLength L).toDetAlg.run inst).card := by
  classical
  obtain ⟨O, hO, hOeq⟩ := exists_opt_isFeasibleFor inst
  rw [← hOeq]
  set S := (greedyOnLength L).toDetAlg.run inst
  have hcov : O ⊆ S.biUnion (fun J ↦ O.filter (fun I ↦ J.Conflicts I)) := by
    intro I hIO
    rw [Finset.mem_biUnion]
    obtain ⟨J, hJS, hc⟩ := greedyOnLength_maximal L inst (hO.mem hIO) (hlen I (hO.mem hIO))
    exact ⟨J, hJS, Finset.mem_filter.mpr ⟨hIO, hc⟩⟩
  refine le_trans (Finset.card_le_card hcov) (le_trans Finset.card_biUnion_le ?_)
  calc
    ∑ J ∈ S, (O.filter (fun I ↦ J.Conflicts I)).card ≤ ∑ _J ∈ S, 2 := by
      apply Finset.sum_le_sum
      intro J hJS
      exact card_conflicting_same_length_le_two hO.feasible
        (fun I hIO ↦ hlen I (hO.mem hIO)) (greedyOnLength_mem_length L inst hJS)
    _ = 2 * S.card := by simp [mul_comm]

private noncomputable def distinctLengthsStep (acc : List ℝ) (I : HalfOpenInterval) : List ℝ := by
  classical
  exact if I.length ∈ acc then acc else acc ++ [I.length]

/-- Ordered list of distinct interval lengths appearing in `inst`, in order of first arrival. -/
public noncomputable def distinctLengthsSeq (inst : List HalfOpenInterval) : List ℝ :=
  inst.foldl distinctLengthsStep []

private theorem distinctLengthsStep_nodup {acc : List ℝ} (hnd : acc.Nodup)
    (I : HalfOpenInterval) : (distinctLengthsStep acc I).Nodup := by
  classical
  unfold distinctLengthsStep
  split_ifs with h
  · exact hnd
  · exact hnd.append (List.nodup_singleton _) (by simpa using h)

private theorem foldl_distinctLengthsStep_nodup (ys : List HalfOpenInterval) {acc : List ℝ}
    (hnd : acc.Nodup) : (ys.foldl distinctLengthsStep acc).Nodup := by
  induction ys generalizing acc with
  | nil => exact hnd
  | cons y rest ih => exact ih (distinctLengthsStep_nodup hnd y)

private theorem distinctLengthsSeq_nodup (inst : List HalfOpenInterval) :
    (distinctLengthsSeq inst).Nodup :=
  foldl_distinctLengthsStep_nodup inst List.nodup_nil

private theorem mem_distinctLengthsStep_iff (acc : List ℝ) (I : HalfOpenInterval) (x : ℝ) :
    x ∈ distinctLengthsStep acc I ↔ x ∈ acc ∨ x = I.length := by
  classical
  unfold distinctLengthsStep
  split_ifs with h
  · constructor
    · exact Or.inl
    · rintro (hx | rfl)
      · exact hx
      · exact h
  · simp [List.mem_append]

private theorem mem_foldl_distinctLengthsStep_iff (ys : List HalfOpenInterval) (acc : List ℝ)
    (x : ℝ) :
    x ∈ ys.foldl distinctLengthsStep acc ↔ x ∈ acc ∨ ∃ I ∈ ys, I.length = x := by
  induction ys generalizing acc with
  | nil => simp
  | cons y rest ih =>
    rw [List.foldl_cons, ih, mem_distinctLengthsStep_iff]
    constructor
    · rintro ((hx | rfl) | ⟨I, hI, rfl⟩)
      · exact Or.inl hx
      · exact Or.inr ⟨y, List.mem_cons_self, rfl⟩
      · exact Or.inr ⟨I, List.mem_cons_of_mem y hI, rfl⟩
    · rintro (hx | ⟨I, hI, rfl⟩)
      · exact Or.inl (Or.inl hx)
      · rw [List.mem_cons] at hI
        rcases hI with rfl | hrest
        · exact Or.inl (Or.inr rfl)
        · exact Or.inr ⟨I, hrest, rfl⟩

/-- Membership characterization for `distinctLengthsSeq`. -/
public theorem mem_distinctLengthsSeq_iff (inst : List HalfOpenInterval) (L : ℝ) :
    L ∈ distinctLengthsSeq inst ↔ L ∈ distinctLengths inst := by
  unfold distinctLengthsSeq
  rw [mem_foldl_distinctLengthsStep_iff, mem_distinctLengths_iff]
  simp only [List.not_mem_nil, false_or]

/-- The length of `distinctLengthsSeq inst` equals `numDistinctLengths inst`. -/
public theorem distinctLengthsSeq_length (inst : List HalfOpenInterval) :
    (distinctLengthsSeq inst).length = numDistinctLengths inst := by
  classical
  have hset : (distinctLengthsSeq inst).toFinset = distinctLengths inst := by
    ext L
    rw [List.mem_toFinset, mem_distinctLengthsSeq_iff]
  rw [numDistinctLengths_eq, ← hset, List.toFinset_card_of_nodup (distinctLengthsSeq_nodup inst)]

private theorem getElem?_distinctLengthsStep_of_some {acc : List ℝ} {j : ℕ} {L : ℝ}
    (h : acc[j]? = some L) (I : HalfOpenInterval) :
    (distinctLengthsStep acc I)[j]? = some L := by
  classical
  unfold distinctLengthsStep
  split_ifs
  · exact h
  · have hj : j < acc.length := by
      by_contra hge
      rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at h
      simp at h
    rw [List.getElem?_append_left hj, h]

private theorem getElem?_foldl_distinctLengthsStep_of_some (ys : List HalfOpenInterval)
    {acc : List ℝ} {j : ℕ} {L : ℝ} (h : acc[j]? = some L) :
    (ys.foldl distinctLengthsStep acc)[j]? = some L := by
  induction ys generalizing acc with
  | nil => exact h
  | cons y rest ih => exact ih (getElem?_distinctLengthsStep_of_some h y)

private theorem distinctLengthsSeq_append (xs ys : List HalfOpenInterval) :
    distinctLengthsSeq (xs ++ ys) = ys.foldl distinctLengthsStep (distinctLengthsSeq xs) := by
  unfold distinctLengthsSeq
  rw [List.foldl_append]

private theorem getElem?_distinctLengthsSeq_prefix {xs ys : List HalfOpenInterval} {j : ℕ} {L : ℝ}
    (h : (distinctLengthsSeq xs)[j]? = some L) :
    (distinctLengthsSeq (xs ++ ys))[j]? = some L := by
  rw [distinctLengthsSeq_append]
  exact getElem?_foldl_distinctLengthsStep_of_some ys h

/-- Irrevocable greedy algorithm tracking the `j`-th distinct length in order of first arrival:
waits until the `(j + 1)`-th distinct length appears, locks onto it, and greedily accepts
non-conflicting intervals of that length without ever revoking (`main.tex:622`). -/
public noncomputable def greedyOnLengthIndex (j : ℕ) : IrrevocableDetAlg where
  step hist S I := by
    classical
    exact
      if (distinctLengthsSeq (hist ++ [I]))[j]? = some I.length ∧
          ∀ J ∈ S, ¬ J.Conflicts I then
        insert I S
      else S
  step_subset _ S I _ J hJ := by
    classical
    split_ifs at hJ with h
    · rw [Finset.mem_insert] at hJ
      exact hJ
    · exact Or.inr hJ
  step_feasible _ S I hS := by
    classical
    split_ifs with h
    · rw [isFeasible_iff]
      intro A hA B hB hne
      rw [Finset.mem_insert] at hA hB
      rcases hA with rfl | hAS <;> rcases hB with rfl | hBS
      · exact absurd rfl hne
      · exact fun hc ↦ h.2 B hBS hc.symm
      · exact h.2 A hAS
      · exact hS.not_conflicts hAS hBS hne
    · exact hS
  irrevocable _ S I _ := by
    classical
    split_ifs
    · exact Finset.subset_insert I S
    · exact Finset.Subset.rfl

private theorem greedyOnLengthIndex_run_eq_of_getElem? (inst : List HalfOpenInterval)
    {j : ℕ} {L : ℝ} (hj : (distinctLengthsSeq inst)[j]? = some L) :
    (greedyOnLengthIndex j).toDetAlg.run inst = (greedyOnLength L).toDetAlg.run inst := by
  classical
  have hgen : ∀ (hist : List HalfOpenInterval) (S : Finset HalfOpenInterval)
      (rest : List HalfOpenInterval),
      (distinctLengthsSeq (hist ++ rest))[j]? = some L →
      ((distinctLengthsSeq hist)[j]? = none → L ∉ distinctLengthsSeq hist ∧ S = ∅) →
      (∀ L', (distinctLengthsSeq hist)[j]? = some L' → L' = L) →
      (greedyOnLengthIndex j).toDetAlg.runFrom hist S rest =
        (greedyOnLength L).toDetAlg.runFrom hist S rest := by
    intro hist S rest htot hnone hsome
    induction rest generalizing hist S with
    | nil => simp [DetAlg.runFrom_nil]
    | cons I tail ih =>
      rw [DetAlg.runFrom_cons, DetAlg.runFrom_cons]
      have htot' : (distinctLengthsSeq ((hist ++ [I]) ++ tail))[j]? = some L := by
        simpa [List.append_assoc] using htot
      by_cases h0 : (distinctLengthsSeq hist)[j]? = none
      · obtain ⟨hL_not, rfl⟩ := hnone h0
        cases h1 : (distinctLengthsSeq (hist ++ [I]))[j]? with
        | some L'' =>
          have hpre := getElem?_distinctLengthsSeq_prefix (xs := hist ++ [I]) (ys := tail) h1
          rw [htot'] at hpre
          have hL'' : L'' = L := (Option.some.inj hpre).symm
          rw [hL''] at h1
          have hj_ge : (distinctLengthsSeq hist).length ≤ j := by
            by_contra hlt
            have hs := List.getElem?_eq_getElem (Nat.lt_of_not_le hlt)
            rw [h0] at hs
            simp at hs
          have hj_lt1 : j < (distinctLengthsSeq (hist ++ [I])).length := by
            by_contra hge
            rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at h1
            simp at h1
          have hstep_eq : distinctLengthsSeq (hist ++ [I]) =
              distinctLengthsStep (distinctLengthsSeq hist) I := by
            rw [distinctLengthsSeq_append]
            rfl
          have hnot_in : I.length ∉ distinctLengthsSeq hist := by
            intro hin
            have heq : distinctLengthsStep (distinctLengthsSeq hist) I =
                distinctLengthsSeq hist := by
              unfold distinctLengthsStep; simp [hin]
            rw [hstep_eq, heq] at hj_lt1
            omega
          have hlen_eq : distinctLengthsSeq (hist ++ [I]) =
              distinctLengthsSeq hist ++ [I.length] := by
            rw [hstep_eq]
            unfold distinctLengthsStep
            simp [hnot_in]
          have hj_eq : j = (distinctLengthsSeq hist).length := by
            rw [hlen_eq, List.length_append, List.length_singleton] at hj_lt1
            omega
          have hI_len : I.length = L := by
            rw [hlen_eq, hj_eq, List.getElem?_append_right le_rfl] at h1
            simpa using h1
          have hs1 : (greedyOnLengthIndex j).toDetAlg.step hist ∅ I = {I} := by
            change (if (distinctLengthsSeq (hist ++ [I]))[j]? = some I.length ∧
                ∀ J ∈ (∅ : Finset HalfOpenInterval), ¬ J.Conflicts I then insert I ∅ else ∅) = {I}
            rw [h1, hI_len]
            simp
          have hs2 : (greedyOnLength L).toDetAlg.step hist ∅ I = {I} := by
            change (if I.length = L ∧ ∀ J ∈ (∅ : Finset HalfOpenInterval), ¬ J.Conflicts I
              then insert I ∅ else ∅) = {I}
            rw [hI_len]
            simp
          rw [hs1, hs2]
          exact ih (hist ++ [I]) {I} htot' (fun hc ↦ by simp [h1] at hc)
            (fun L' hL' ↦ by rw [h1] at hL'; exact (Option.some.inj hL').symm)
        | none =>
          have hstep_eq : distinctLengthsSeq (hist ++ [I]) =
              distinctLengthsStep (distinctLengthsSeq hist) I := by
            rw [distinctLengthsSeq_append]
            rfl
          have hI_ne : I.length ≠ L := by
            intro heq
            have hseq1 : distinctLengthsSeq (hist ++ [I]) = distinctLengthsSeq hist ++ [L] := by
              rw [hstep_eq]
              unfold distinctLengthsStep
              rw [heq]
              simp [hL_not]
            let m := (distinctLengthsSeq hist).length
            have hm_lt : m < j := by
              have hlen_le : (distinctLengthsSeq (hist ++ [I])).length ≤ j := by
                by_contra hlt
                have hs := List.getElem?_eq_getElem (Nat.lt_of_not_le hlt)
                rw [h1] at hs
                simp at hs
              rw [hseq1, List.length_append, List.length_singleton] at hlen_le
              omega
            have hm_some : (distinctLengthsSeq (hist ++ [I]))[m]? = some L := by
              rw [hseq1, List.getElem?_append_right le_rfl]
              simp
            have hm_tot : (distinctLengthsSeq (hist ++ I :: tail))[m]? = some L := by
              have := getElem?_distinctLengthsSeq_prefix (xs := hist ++ [I]) (ys := tail) hm_some
              simpa [List.append_assoc] using this
            have hnd := distinctLengthsSeq_nodup (hist ++ I :: tail)
            have hm_len : m < (distinctLengthsSeq (hist ++ I :: tail)).length := by
              by_contra hge
              rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hm_tot
              simp at hm_tot
            have hj_len : j < (distinctLengthsSeq (hist ++ I :: tail)).length := by
              by_contra hge
              rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at htot
              simp at htot
            have hm_get : (distinctLengthsSeq (hist ++ I :: tail))[m] = L := by
              rw [List.getElem?_eq_getElem hm_len] at hm_tot
              exact Option.some.inj hm_tot
            have hj_get : (distinctLengthsSeq (hist ++ I :: tail))[j] = L := by
              rw [List.getElem?_eq_getElem hj_len] at htot
              exact Option.some.inj htot
            have heq_mj : m = j := (List.Nodup.getElem_inj_iff hnd).mp (hm_get.trans hj_get.symm)
            omega
          have hL_not1 : L ∉ distinctLengthsSeq (hist ++ [I]) := by
            rw [hstep_eq, mem_distinctLengthsStep_iff]
            rintro (h | h)
            · exact hL_not h
            · exact hI_ne h.symm
          have hs1 : (greedyOnLengthIndex j).toDetAlg.step hist ∅ I = ∅ := by
            change (if (distinctLengthsSeq (hist ++ [I]))[j]? = some I.length ∧
                ∀ J ∈ (∅ : Finset HalfOpenInterval), ¬ J.Conflicts I then insert I ∅ else ∅) = ∅
            simp [h1]
          have hs2 : (greedyOnLength L).toDetAlg.step hist ∅ I = ∅ := by
            change (if I.length = L ∧ ∀ J ∈ (∅ : Finset HalfOpenInterval), ¬ J.Conflicts I
              then insert I ∅ else ∅) = ∅
            simp [hI_ne]
          rw [hs1, hs2]
          exact ih (hist ++ [I]) ∅ htot' (fun _ ↦ ⟨hL_not1, rfl⟩)
            (fun L' hL' ↦ by simp [h1] at hL')
      · cases h0' : (distinctLengthsSeq hist)[j]? with
        | none => exact absurd h0' h0
        | some L' =>
          have hL' : L' = L := hsome L' h0'
          subst hL'
          have h1 : (distinctLengthsSeq (hist ++ [I]))[j]? = some L' :=
            getElem?_distinctLengthsSeq_prefix (xs := hist) (ys := [I]) h0'
          have hs_eq : (greedyOnLengthIndex j).toDetAlg.step hist S I =
              (greedyOnLength L').toDetAlg.step hist S I := by
            change (if (distinctLengthsSeq (hist ++ [I]))[j]? = some I.length ∧
                ∀ J ∈ S, ¬ J.Conflicts I then insert I S else S) =
              (if I.length = L' ∧ ∀ J ∈ S, ¬ J.Conflicts I then insert I S else S)
            rw [h1]
            have heq_cond : (some L' = some I.length) ↔ (I.length = L') := by
              rw [Option.some.injEq, eq_comm]
            simp only [heq_cond]
          rw [hs_eq]
          exact ih (hist ++ [I]) ((greedyOnLength L').toDetAlg.step hist S I) htot'
            (fun hc ↦ by simp [h1] at hc)
            (fun L'' hL'' ↦ by rw [h1] at hL''; exact (Option.some.inj hL'').symm)
  rw [DetAlg.run_eq, DetAlg.run_eq]
  exact hgen [] ∅ inst (by simpa using hj) (fun _ ↦ ⟨by simp [distinctLengthsSeq], rfl⟩)
    (fun _ h ↦ by simp [distinctLengthsSeq] at h)

/-- Classify-and-randomly-select irrevocable (no-revoking) randomized algorithm for unweighted
any-order interval selection (`main.tex:622`): requires only `k` (not the set of interval lengths),
picks `j ∈ Fin k` uniformly at random, and executes `greedyOnLengthIndex j`. -/
public noncomputable def classifyGreedyAlg (k : ℕ) (hk : 0 < k) :
    PMF IrrevocableDetAlg :=
  have : NeZero k := ⟨hk.ne'⟩
  (Cslib.Probability.PMF.uniformOfFintype (Fin k)).map (fun j ↦ greedyOnLengthIndex j.1)

/-- Theorem (`main.tex:622`): `classifyGreedyAlg k hk` is a `2k`-competitive randomized algorithm
for unweighted any-order interval selection with at most `k` distinct lengths that never revokes
accepted intervals (and needs to know only `k`, not the actual lengths). -/
public theorem theorem_unweighted_no_revoke_2k {k : ℕ} (hk : 0 < k)
    (inst : List HalfOpenInterval) (hlen : numDistinctLengths inst ≤ k) :
    (optSize inst : ℝ) ≤
      2 * (k : ℝ) *
        expectedCard ((classifyGreedyAlg k hk).map (fun A ↦ A.toDetAlg.run inst)) := by
  classical
  have : NeZero k := ⟨hk.ne'⟩
  let Ls := distinctLengths inst
  obtain ⟨O, hO, hOeq⟩ := exists_opt_isFeasibleFor inst
  have hcov : ∀ I ∈ inst, I.length ∈ Ls :=
    fun I hI ↦ (mem_distinctLengths_iff inst I.length).mpr ⟨I, hI, rfl⟩
  have hpart : optSize inst = ∑ L ∈ Ls, (O.filter (fun I ↦ I.length = L)).card := by
    rw [← hOeq]
    have hcard := Finset.card_eq_sum_card_fiberwise
      (f := fun I : HalfOpenInterval ↦ I.length) (s := O) (t := Ls)
      (fun I hI ↦ hcov I (hO.mem hI))
    simpa only [Finset.card_filter] using hcard
  have hgreedy_filter : ∀ L, (greedyOnLength L).toDetAlg.run
      (inst.filter (fun I ↦ @decide (I.length = L) (Classical.propDecidable _))) =
      (greedyOnLength L).toDetAlg.run inst := by
    intro L
    have hstep_eq : ∀ h₁ h₂ T z,
        (greedyOnLength L).toDetAlg.step h₁ T z = (greedyOnLength L).toDetAlg.step h₂ T z :=
      fun _ _ _ _ ↦ rfl
    have hhist_indep : ∀ h₁ h₂ T ys,
        (greedyOnLength L).toDetAlg.runFrom h₁ T ys =
        (greedyOnLength L).toDetAlg.runFrom h₂ T ys := by
      intro h₁ h₂ T ys
      induction ys generalizing h₁ h₂ T with
      | nil => simp [DetAlg.runFrom_nil]
      | cons z zs ihz =>
        rw [DetAlg.runFrom_cons, DetAlg.runFrom_cons, hstep_eq h₁ h₂ T z]
        exact ihz _ _ _
    have hstep_ne : ∀ hist S I, I.length ≠ L →
        (greedyOnLength L).toDetAlg.step hist S I = S := by
      intro hist S I hneL
      change (if I.length = L ∧ ∀ J ∈ S, ¬ J.Conflicts I then insert I S else S) = S
      have hnot : ¬ (I.length = L ∧ ∀ J ∈ S, ¬ J.Conflicts I) := fun h ↦ hneL h.1
      simp only [hnot, ↓reduceIte]
    have hgen : ∀ hist S xs,
        (greedyOnLength L).toDetAlg.runFrom hist S
          (xs.filter (fun I ↦ @decide (I.length = L) (Classical.propDecidable _))) =
        (greedyOnLength L).toDetAlg.runFrom hist S xs := by
      intro hist S xs
      induction xs generalizing hist S with
      | nil => simp [DetAlg.runFrom_nil]
      | cons x rest ih =>
        rw [List.filter_cons, DetAlg.runFrom_cons]
        by_cases hxl : x.length = L
        · have hdec : @decide (x.length = L) (Classical.propDecidable _) = true :=
            decide_eq_true hxl
          rw [hdec]
          simp only [↓reduceIte]
          rw [DetAlg.runFrom_cons]
          exact ih _ _
        · have hdec : @decide (x.length = L) (Classical.propDecidable _) = false :=
            decide_eq_false hxl
          rw [hdec]
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [hstep_ne hist S x hxl, hhist_indep hist (hist ++ [x]) S (rest.filter _)]
          exact ih _ _
    rw [DetAlg.run_eq, DetAlg.run_eq]
    exact hgen [] ∅ inst
  have hle_each : ∀ L ∈ Ls,
      (O.filter (fun I ↦ I.length = L)).card ≤ 2 * ((greedyOnLength L).toDetAlg.run inst).card := by
    intro L _
    let instL := inst.filter (fun I ↦ @decide (I.length = L) (Classical.propDecidable _))
    have hO_L : IsFeasibleFor instL (O.filter (fun I ↦ I.length = L)) := by
      refine IsFeasibleFor.mk ?_ (hO.feasible.subset (Finset.filter_subset _ _))
      intro I hI
      rw [Finset.mem_filter] at hI
      rw [List.mem_filter]
      exact ⟨hO.mem hI.1, decide_eq_true hI.2⟩
    have h1 := card_le_optSize_of_isFeasibleFor hO_L
    have h2 := greedyOnLength_two_competitive L instL (fun I hI ↦ by
      rw [List.mem_filter] at hI; exact of_decide_eq_true hI.2)
    rw [hgreedy_filter L] at h2
    exact le_trans h1 h2
  let seq := distinctLengthsSeq inst
  have hseq_len : seq.length ≤ k := by
    change (distinctLengthsSeq inst).length ≤ k
    rw [distinctLengthsSeq_length]
    exact hlen
  have hsum_seq : ∑ L ∈ Ls, ((greedyOnLength L).toDetAlg.run inst).card ≤
      ∑ j : Fin k, ((greedyOnLengthIndex j.1).toDetAlg.run inst).card := by
    have hLs_eq : Ls = seq.toFinset := by
      ext L; simp [Ls, seq, mem_distinctLengthsSeq_iff]
    rw [hLs_eq, List.sum_toFinset _ (distinctLengthsSeq_nodup inst)]
    have hmap : (seq.map (fun L ↦ ((greedyOnLength L).toDetAlg.run inst).card)).sum =
        ∑ i : Fin seq.length, ((greedyOnLength seq[i]).toDetAlg.run inst).card := by
      rw [← Fin.sum_univ_getElem
        (l := seq.map (fun L ↦ ((greedyOnLength L).toDetAlg.run inst).card))]
      exact Fintype.sum_equiv (finCongr (List.length_map _)) _ _ (fun i ↦ by simp)
    rw [hmap]
    let f : Fin seq.length → Fin k := fun i ↦ ⟨i.1, lt_of_lt_of_le i.2 hseq_len⟩
    have hf_inj : Function.Injective f := fun i₁ i₂ h ↦
      Fin.ext (congrArg (Fin.val : Fin k → ℕ) h)
    calc
      ∑ i : Fin seq.length, ((greedyOnLength seq[i]).toDetAlg.run inst).card
          = ∑ i : Fin seq.length, ((greedyOnLengthIndex i.1).toDetAlg.run inst).card := by
            apply Finset.sum_congr rfl
            intro i _
            have hget : seq[i.1]? = some seq[i] := List.getElem?_eq_getElem i.2
            rw [greedyOnLengthIndex_run_eq_of_getElem? inst hget]
      _ = ∑ j ∈ Finset.univ.image f, ((greedyOnLengthIndex j.1).toDetAlg.run inst).card := by
            rw [Finset.sum_image (fun i₁ _ i₂ _ h ↦ hf_inj h)]
      _ ≤ ∑ j : Fin k, ((greedyOnLengthIndex j.1).toDetAlg.run inst).card :=
            Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ Nat.zero_le _)
  have hexp : expectedCard ((classifyGreedyAlg k hk).map (fun A ↦ A.toDetAlg.run inst)) =
      (∑ j : Fin k, (((greedyOnLengthIndex j.1).toDetAlg.run inst).card : ℝ)) / (k : ℝ) := by
    have hcomp : (classifyGreedyAlg k hk).map (fun A ↦ A.toDetAlg.run inst) =
        (Cslib.Probability.PMF.uniformOfFintype (Fin k)).map
          (fun j : Fin k ↦ (greedyOnLengthIndex j.1).toDetAlg.run inst) := by
      rw [classifyGreedyAlg, PMF.map_comp]
      rfl
    rw [hcomp, expectedCard_eq]
    have hLHS : (∑' S : Finset HalfOpenInterval,
        (((Cslib.Probability.PMF.uniformOfFintype (Fin k)).map
          (fun j : Fin k ↦ (greedyOnLengthIndex j.1).toDetAlg.run inst) S).toReal *
          (S.card : ℝ))) =
        (∑' S : Finset HalfOpenInterval,
          ((Cslib.Probability.PMF.uniformOfFintype (Fin k)).map
            (fun j : Fin k ↦ (greedyOnLengthIndex j.1).toDetAlg.run inst) S) *
            (S.card : ℝ≥0∞)).toReal := by
      rw [ENNReal.tsum_toReal_eq (fun S ↦
        ENNReal.mul_ne_top (PMF.apply_ne_top _ S) (ENNReal.natCast_ne_top _))]
      congr 1; funext S
      rw [ENNReal.toReal_mul, ENNReal.toReal_natCast]
    rw [hLHS, Cslib.Probability.PMF.tsum_map_mul, tsum_fintype]
    have huf : ∀ j : Fin k,
        Cslib.Probability.PMF.uniformOfFintype (Fin k) j = (k : ℝ≥0∞)⁻¹ := by
      intro j
      rw [Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_fin]
    simp_rw [huf]
    rw [ENNReal.toReal_sum (fun j _ ↦
      ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (by exact_mod_cast hk.ne'))
        (ENNReal.natCast_ne_top _))]
    have hterm : ∀ j : Fin k,
        ((k : ℝ≥0∞)⁻¹ * (((greedyOnLengthIndex j.1).toDetAlg.run inst).card : ℝ≥0∞)).toReal =
        (((greedyOnLengthIndex j.1).toDetAlg.run inst).card : ℝ) / (k : ℝ) := by
      intro j
      rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
        inv_mul_eq_div]
    rw [Finset.sum_congr rfl (fun j _ ↦ hterm j), Finset.sum_div]
  have hsum_nat : optSize inst ≤
      2 * ∑ j : Fin k, ((greedyOnLengthIndex j.1).toDetAlg.run inst).card := by
    rw [hpart]
    calc
      ∑ L ∈ Ls, (O.filter (fun I ↦ I.length = L)).card
          ≤ ∑ L ∈ Ls, 2 * ((greedyOnLength L).toDetAlg.run inst).card :=
            Finset.sum_le_sum hle_each
      _ = 2 * ∑ L ∈ Ls, ((greedyOnLength L).toDetAlg.run inst).card :=
            (Finset.mul_sum Ls _ 2).symm
      _ ≤ 2 * ∑ j : Fin k, ((greedyOnLengthIndex j.1).toDetAlg.run inst).card :=
            Nat.mul_le_mul_left 2 hsum_seq
  have hsum_real : (optSize inst : ℝ) ≤
      2 * ∑ j : Fin k, (((greedyOnLengthIndex j.1).toDetAlg.run inst).card : ℝ) := by
    let g : Fin k → ℕ := fun j ↦ ((greedyOnLengthIndex j.1).toDetAlg.run inst).card
    have h1 : (optSize inst : ℝ) ≤ ((2 * ∑ j : Fin k, g j : ℕ) : ℝ) := Nat.cast_le.mpr hsum_nat
    have h2 : ((2 * ∑ j : Fin k, g j : ℕ) : ℝ) = 2 * ∑ j : Fin k, (g j : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum]
    linarith
  rw [hexp]
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  set S_sum : ℝ := ∑ j : Fin k, (((greedyOnLengthIndex j.1).toDetAlg.run inst).card : ℝ)
  have hcancel : 2 * (k : ℝ) * (S_sum / (k : ℝ)) = 2 * S_sum := by
    rw [mul_assoc, mul_div_cancel₀ S_sum (ne_of_gt hk_pos)]
  linarith

end Papers.arxiv_2303_06127

end
