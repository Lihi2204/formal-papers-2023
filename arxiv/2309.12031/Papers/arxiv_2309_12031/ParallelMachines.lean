module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sven Jäger, Philipp Warode, "Simple
   Approximation Algorithms for Minimizing the Total Weighted Completion Time of
   Precedence-Constrained Jobs", arXiv:2309.12031, https://arxiv.org/abs/2309.12031. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_12031.PathDecomp
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Non-Clairvoyant Scheduling on Identical Parallel Machines (Section 4)

Formalization of Section 4 (`non-clairvoyant parallel`) of `arXiv:2309.12031`:

* `IsAlg2Rule`, `exists_alg2Rule`: **Algorithm 2** (`alg2`), assigning processing rates `1` when
  `|F⁺(U)| ≤ m` (which coincides with `|F(U)| ≤ m` whenever all weights are positive) and
  otherwise setting `R_i = x^t(B, job i)` for any maximum `A`–`Z`-flow `x^t` at `π_t = piStar`.
* `maxChainRem`, `simulateFrom_inactiveTime_le_maxChainRem`, `alg2_inactiveTime_le_completion`:
  proof that the inactive time `λ_j^I` is bounded by the maximum total processing time of a
  precedence chain ending in `j`, and hence by `C_j^S` for any feasible parallel schedule `S`.
* `alg2_activeTime_le_two_mul_optFastSingle`: **Lemma 4.2** (`lem:active-time`), proving
  `∑ w_j μ_j^I ≤ 2 * ∑ w_j C_j^{OPT(I_1)}` for every valid Algorithm 2 max-flow selection.
* `alg2_three_competitive`: **Theorem 4.1** (`thm:non-clrv-P`), proving `3`-competitiveness on
  `m` identical parallel machines against every feasible preemptive schedule `S`.
* `example2_piStar`, `example2_completion_times`: **Example 2** (`exa:non-clairvoyant`),
  verifying `π_0 = 9/2`, the flow in Figure 2, and completion times `(9, 12, 18, 12, 21, 21)`.
-/

public section

namespace Papers.arxiv_2309_12031

open Finset Cslib.WeightedCut

/-! ### Algorithm 2 specification and existence -/

section Alg2Rule

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- Predicate characterizing **Algorithm 2** (`alg2`, `arXiv:2309.12031`, lines 271–283) on `m > 0`
identical parallel machines:
* When `|F⁺(U)| ≤ m` (which equals `|F(U)| ≤ m` whenever all jobs have positive weight), every job
  in `F⁺(U)` is processed at rate `1`.
* When `|F⁺(U)| > m`, the rates on `F(U)` are `R_i = x(B, job i)` for some maximum `A`–`Z`-flow `x`
  at the parametric threshold `π_t = piStar I U m hm`. -/
@[expose] def IsAlg2Rule (I : SchedulingInstance J) {m : ℕ} (hm : 0 < m)
    (rule : RateRule I m) : Prop :=
  ∀ U : Finset J, I.IsUpwardClosed U →
    if (I.posAvailable U).card ≤ m then
      ∀ i ∈ I.posAvailable U, rule.rate U i = 1
    else
      ∃ x : FlowNode J × FlowNode J → ℝ,
        IsFieldFlow (flowCap I U m (piStar I U m hm)) .srcA .sinkZ x ∧
        fieldNetOut x .srcA = (m : ℝ) ∧
        ∀ i ∈ I.available U, rule.rate U i = x (.midB, .job i)

/-- Every scheduling instance on `m > 0` identical parallel machines admits a non-clairvoyant
`RateRule` satisfying `IsAlg2Rule`. -/
theorem exists_alg2Rule (I : SchedulingInstance J) {m : ℕ} (hm : 0 < m) :
    ∃ rule : RateRule I m, IsAlg2Rule I hm rule := by
  classical
  let rawRate : Finset J → J → ℝ := fun U =>
    if hU : I.IsUpwardClosed U then
      if hle : (I.posAvailable U).card ≤ m then
        if hpos : (I.posAvailable U).Nonempty then
          fun j => if j ∈ I.posAvailable U then 1 else 0
        else if hF : (I.available U).Nonempty then
          fun j => if j = hF.choose then 1 else 0
        else fun _ => 0
      else
        let hFpos : m ≤ (I.posAvailable U).card := le_of_lt (lt_of_not_ge hle)
        let x := (exists_maxFlow_at_piStar I hU hm hFpos).choose
        fun j => if j ∈ I.available U then x (.midB, .job j) else 0
    else fun _ => 0
  have hrule_ok :
      (∀ U, I.IsUpwardClosed U → ∀ j, 0 ≤ rawRate U j) ∧
      (∀ U, I.IsUpwardClosed U → ∀ j, rawRate U j ≤ 1) ∧
      (∀ U, I.IsUpwardClosed U → ∑ j : J, rawRate U j ≤ m) ∧
      (∀ U, I.IsUpwardClosed U → ∀ j, j ∉ I.available U → rawRate U j = 0) ∧
      (∀ U, I.IsUpwardClosed U → U.Nonempty → ∃ i ∈ I.available U, 0 < rawRate U i) ∧
      (∀ U, I.IsUpwardClosed U →
        if (I.posAvailable U).card ≤ m then
          ∀ i ∈ I.posAvailable U, rawRate U i = 1
        else
          ∃ x : FlowNode J × FlowNode J → ℝ,
            IsFieldFlow (flowCap I U m (piStar I U m hm)) .srcA .sinkZ x ∧
            fieldNetOut x .srcA = (m : ℝ) ∧
            ∀ i ∈ I.available U, rawRate U i = x (.midB, .job i)) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro U hU j
      dsimp only [rawRate]
      rw [dite_eq_left hU]
      by_cases hle : (I.posAvailable U).card ≤ m
      · simp only [hle, ↓reduceDIte]
        by_cases hpos : (I.posAvailable U).Nonempty
        · simp only [hpos, ↓reduceDIte]; split_ifs <;> norm_num
        · simp only [hpos, ↓reduceDIte]
          by_cases hF : (I.available U).Nonempty
          · simp only [hF, ↓reduceDIte]; split_ifs <;> norm_num
          · simp [hF]
      · simp only [hle, ↓reduceDIte]
        by_cases hjF : j ∈ I.available U
        · simp only [hjF, ↓reduceIte]
          have hFpos : m ≤ (I.posAvailable U).card := le_of_lt (lt_of_not_ge hle)
          exact (exists_maxFlow_at_piStar I hU hm hFpos).choose_spec.1.nonneg .midB (.job j)
        · simp [hjF]
    · intro U hU j
      dsimp only [rawRate]
      rw [dite_eq_left hU]
      by_cases hle : (I.posAvailable U).card ≤ m
      · simp only [hle, ↓reduceDIte]
        by_cases hpos : (I.posAvailable U).Nonempty
        · simp only [hpos, ↓reduceDIte]; split_ifs <;> norm_num
        · simp only [hpos, ↓reduceDIte]
          by_cases hF : (I.available U).Nonempty
          · simp only [hF, ↓reduceDIte]; split_ifs <;> norm_num
          · simp [hF]
      · simp only [hle, ↓reduceDIte]
        by_cases hjF : j ∈ I.available U
        · simp only [hjF, ↓reduceIte]
          have hFpos : m ≤ (I.posAvailable U).card := le_of_lt (lt_of_not_ge hle)
          have hx := (exists_maxFlow_at_piStar I hU hm hFpos).choose_spec
          have hprop := maxFlow_at_piStar_properties I hU hm hFpos hx.1 hx.2
          have h1 := (hprop.1 j hjF).2
          simpa [hjF] using h1
        · simp [hjF]
    · intro U hU
      dsimp only [rawRate]
      rw [dite_eq_left hU]
      by_cases hle : (I.posAvailable U).card ≤ m
      · simp only [hle, ↓reduceDIte]
        by_cases hpos : (I.posAvailable U).Nonempty
        · simp only [hpos, ↓reduceDIte]
          rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
          exact_mod_cast hle
        · simp only [hpos, ↓reduceDIte]
          by_cases hF : (I.available U).Nonempty
          · simp only [hF, ↓reduceDIte]
            rw [Finset.sum_eq_single hF.choose (fun x _ hx => by simp [hx])
              (fun h => absurd (Finset.mem_univ _) h)]
            simp only [↓reduceIte]
            exact_mod_cast hm
          · simp [hF]
      · simp only [hle, ↓reduceDIte]
        have hFpos : m ≤ (I.posAvailable U).card := le_of_lt (lt_of_not_ge hle)
        have hx := (exists_maxFlow_at_piStar I hU hm hFpos).choose_spec
        have hprop := maxFlow_at_piStar_properties I hU hm hFpos hx.1 hx.2
        rw [← Finset.sum_subset (Finset.subset_univ (I.available U)) (fun x _ hxn => by simp [hxn])]
        exact le_of_eq (by simpa using hprop.2.1)
    · intro U hU j hjF
      dsimp only [rawRate]
      rw [dite_eq_left hU]
      by_cases hle : (I.posAvailable U).card ≤ m
      · simp only [hle, ↓reduceDIte]
        by_cases hpos : (I.posAvailable U).Nonempty
        · simp only [hpos, ↓reduceDIte]
          have hnot : j ∉ I.posAvailable U := fun h => hjF (I.posAvailable_subset_available U h)
          simp [hnot]
        · simp only [hpos, ↓reduceDIte]
          by_cases hF : (I.available U).Nonempty
          · simp only [hF, ↓reduceDIte]
            have hne : j ≠ hF.choose := fun h => hjF (h ▸ hF.choose_spec)
            simp [hne]
          · simp [hF]
      · simp [hle, hjF]
    · intro U hU hne
      dsimp only [rawRate]
      rw [dite_eq_left hU]
      by_cases hle : (I.posAvailable U).card ≤ m
      · simp only [hle, ↓reduceDIte]
        by_cases hpos : (I.posAvailable U).Nonempty
        · simp only [hpos, ↓reduceDIte]
          obtain ⟨i, hi⟩ := hpos
          exact ⟨i, I.posAvailable_subset_available U hi, by simp [hi]⟩
        · simp only [hpos, ↓reduceDIte]
          have hF : (I.available U).Nonempty := I.available_nonempty hne
          simp only [hF, ↓reduceDIte]
          exact ⟨hF.choose, hF.choose_spec, by simp⟩
      · simp only [hle, ↓reduceDIte]
        have hFpos : m ≤ (I.posAvailable U).card := le_of_lt (lt_of_not_ge hle)
        have hx := (exists_maxFlow_at_piStar I hU hm hFpos).choose_spec
        have hprop := maxFlow_at_piStar_properties I hU hm hFpos hx.1 hx.2
        by_contra hall
        push Not at hall
        have hsum0 : ∑ i ∈ I.available U,
            (if i ∈ I.available U
              then (exists_maxFlow_at_piStar I hU hm hFpos).choose (.midB, .job i)
              else 0) ≤ 0 :=
          Finset.sum_nonpos fun i hi => hall i hi
        have hsum_eq : ∑ i ∈ I.available U,
            (if i ∈ I.available U
              then (exists_maxFlow_at_piStar I hU hm hFpos).choose (.midB, .job i)
              else 0) = (m : ℝ) := hprop.2.1
        have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
        linarith
    · intro U hU
      dsimp only [rawRate]
      rw [dite_eq_left hU]
      by_cases hle : (I.posAvailable U).card ≤ m
      · simp only [hle, ↓reduceIte, ↓reduceDIte]
        intro i hi
        have hpos : (I.posAvailable U).Nonempty := ⟨i, hi⟩
        simp [hpos, hi]
      · simp only [hle, ↓reduceIte, ↓reduceDIte]
        have hFpos : m ≤ (I.posAvailable U).card := le_of_lt (lt_of_not_ge hle)
        exact ⟨(exists_maxFlow_at_piStar I hU hm hFpos).choose,
          (exists_maxFlow_at_piStar I hU hm hFpos).choose_spec.1,
          (exists_maxFlow_at_piStar I hU hm hFpos).choose_spec.2,
          fun i hi => by simp [hi]⟩
  exact ⟨⟨rawRate, hrule_ok.1, hrule_ok.2.1, hrule_ok.2.2.1, hrule_ok.2.2.2.1, hrule_ok.2.2.2.2.1⟩,
    hrule_ok.2.2.2.2.2⟩

end Alg2Rule

/-! ### Inactive time bound via critical precedence chains -/

section InactiveBound

/-- Predecessors of `j` inside `U`, using classical decidability on `I.prec`. -/
noncomputable def predSet {J : Type*} (I : SchedulingInstance J) (U : Finset J) (j : J) :
    Finset J := by
  classical exact U.filter fun k => I.prec k j

theorem mem_predSet {J : Type*} {I : SchedulingInstance J} {U : Finset J} {j k : J} :
    k ∈ predSet I U j ↔ k ∈ U ∧ I.prec k j := by
  classical simp [predSet]

variable {J : Type*} [Fintype J]

/-- Maximum remaining total processing time of a precedence chain inside `U` ending at `j`,
defined by well-founded recursion on `I.prec`. -/
noncomputable def maxChainRem (I : SchedulingInstance J) (U : Finset J) (rem : J → ℝ) : J → ℝ :=
  I.wellFounded_prec.fix fun j ih =>
    rem j +
      if h : (predSet I U j).Nonempty then
        ((predSet I U j).attach.image fun x =>
          ih x.1 (mem_predSet.mp x.2).2).max' (by simpa using h)
      else 0

theorem maxChainRem_eq (I : SchedulingInstance J) (U : Finset J) (rem : J → ℝ) (j : J) :
    maxChainRem I U rem j =
      rem j +
        if h : (predSet I U j).Nonempty then
          ((predSet I U j).image (maxChainRem I U rem)).max' (h.image _)
        else 0 := by
  conv_lhs => unfold maxChainRem
  rw [WellFounded.fix_eq]
  congr 1
  split_ifs with h
  · congr 1
    ext y
    simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    exact ⟨fun ⟨a, ha, heq⟩ => ⟨a, ha, heq⟩, fun ⟨a, ha, heq⟩ => ⟨a, ha, heq⟩⟩
  · rfl

theorem maxChainRem_of_available {I : SchedulingInstance J} {U : Finset J} {rem : J → ℝ}
    {j : J} (hjF : j ∈ I.available U) :
    maxChainRem I U rem j = rem j := by
  rw [maxChainRem_eq]
  have hemp : ¬ (predSet I U j).Nonempty := by
    rintro ⟨k, hk⟩
    have h1 := mem_predSet.mp hk
    exact (I.mem_available.mp hjF).2 k h1.1 h1.2
  simp [hemp]

theorem maxChainRem_pred_le {I : SchedulingInstance J} {U : Finset J} {rem : J → ℝ}
    {k j : J} (hkU : k ∈ U) (hkj : I.prec k j) :
    rem j + maxChainRem I U rem k ≤ maxChainRem I U rem j := by
  rw [maxChainRem_eq I U rem j]
  have hne : (predSet I U j).Nonempty := ⟨k, mem_predSet.mpr ⟨hkU, hkj⟩⟩
  rw [dite_eq_left hne]
  have hle : maxChainRem I U rem k ≤
      ((predSet I U j).image (maxChainRem I U rem)).max' (hne.image _) :=
    Finset.le_max' _ _ (Finset.mem_image.mpr ⟨k, mem_predSet.mpr ⟨hkU, hkj⟩, rfl⟩)
  linarith

theorem maxChainRem_nonneg {I : SchedulingInstance J} {U : Finset J} {rem : J → ℝ}
    (hrem : ∀ i ∈ U, 0 ≤ rem i) {j : J} (hjU : j ∈ U) :
    0 ≤ maxChainRem I U rem j := by
  induction j using I.wellFounded_prec.induction with
  | h x ih =>
    rw [maxChainRem_eq]
    by_cases hne : (predSet I U x).Nonempty
    · rw [dite_eq_left hne]
      have ⟨k, hk⟩ := hne
      have hkf := mem_predSet.mp hk
      have hk0 := ih k hkf.2 hkf.1
      have hle : maxChainRem I U rem k ≤
          ((predSet I U x).image (maxChainRem I U rem)).max' (hne.image _) :=
        Finset.le_max' _ _ (Finset.mem_image.mpr ⟨k, hk, rfl⟩)
      linarith [hrem x hjU]
    · rw [dite_eq_right hne]
      linarith [hrem x hjU]

theorem maxChainRem_mono {I : SchedulingInstance J} {U' U : Finset J} (hsub : U' ⊆ U)
    {rem' rem : J → ℝ} (hrem_le : ∀ i ∈ U', rem' i ≤ rem i)
    (hrem_nn : ∀ i ∈ U, 0 ≤ rem i) {j : J} (hjU' : j ∈ U') :
    maxChainRem I U' rem' j ≤ maxChainRem I U rem j := by
  induction j using I.wellFounded_prec.induction with
  | h x ih =>
    rw [maxChainRem_eq I U' rem' x, maxChainRem_eq I U rem x]
    have hxle := hrem_le x hjU'
    by_cases hne' : (predSet I U' x).Nonempty <;> by_cases hne : (predSet I U x).Nonempty
    · rw [dite_eq_left hne', dite_eq_left hne]
      have hmax :
          ((predSet I U' x).image (maxChainRem I U' rem')).max' (hne'.image _) ≤
          ((predSet I U x).image (maxChainRem I U rem)).max' (hne.image _) := by
        refine Finset.max'_le _ _ _ fun y hy => ?_
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hy
        have hkf := mem_predSet.mp hk
        exact (ih k hkf.2 hkf.1).trans
          (Finset.le_max' _ _ (Finset.mem_image.mpr
            ⟨k, mem_predSet.mpr ⟨hsub hkf.1, hkf.2⟩, rfl⟩))
      linarith
    · exfalso
      have ⟨k, hk⟩ := hne'
      have hkf := mem_predSet.mp hk
      exact hne ⟨k, mem_predSet.mpr ⟨hsub hkf.1, hkf.2⟩⟩
    · rw [dite_eq_right hne', dite_eq_left hne]
      have ⟨k, hk⟩ := hne
      have hkf := mem_predSet.mp hk
      have hk0 : 0 ≤ maxChainRem I U rem k := maxChainRem_nonneg hrem_nn hkf.1
      have hle : maxChainRem I U rem k ≤
          ((predSet I U x).image (maxChainRem I U rem)).max' (hne.image _) :=
        Finset.le_max' _ _ (Finset.mem_image.mpr ⟨k, hk, rfl⟩)
      linarith
    · rw [dite_eq_right hne', dite_eq_right hne]
      linarith

/-- Key decrease step for inactive jobs: if `j ∉ activeSet I U r` (so every available ancestor
`i ∈ F(U)` of `j` runs at rate `1`), then advancing time by `Δ` decreases `maxChainRem` at every
unfinished ancestor of `j` by at least `Δ`. -/
theorem maxChainRem_step_inactive [DecidableEq J] {I : SchedulingInstance J} {U : Finset J}
    {rem r : J → ℝ} {j₀ : J} {Δ : ℝ}
    (hj₀F : j₀ ∈ I.available U) (hrem_j₀ : r j₀ * Δ = rem j₀)
    (hr_le : ∀ i, r i ≤ 1)
    {j : J} (hjU : j ∈ U) (hinact : j ∉ activeSet I U r) :
    let U' := U.erase j₀
    let rem' : J → ℝ := fun i => if i ∈ I.available U then rem i - r i * Δ else rem i
    ∀ x ∈ U', I.Reachable x j → maxChainRem I U' rem' x + Δ ≤ maxChainRem I U rem x := by
  intro U' rem' x
  have hr_one : ∀ i ∈ I.available U, I.Reachable i j → r i = 1 := by
    intro i hiF hij
    have hnotlt : ¬ r i < 1 := fun hlt =>
      hinact (mem_activeSet.mpr ⟨hjU, i, hiF, hij, hlt⟩)
    exact le_antisymm (hr_le i) (not_lt.mp hnotlt)
  induction x using I.wellFounded_prec.induction with
  | h x ih =>
    intro hxU' hxj
    have hxU : x ∈ U := Finset.mem_of_mem_erase hxU'
    by_cases hxF : x ∈ I.available U
    · have hrx : r x = 1 := hr_one x hxF hxj
      have hxF' : x ∈ I.available U' := by
        refine I.mem_available.mpr ⟨hxU', fun k hkU' => ?_⟩
        exact (I.mem_available.mp hxF).2 k (Finset.mem_of_mem_erase hkU')
      rw [maxChainRem_of_available hxF', maxChainRem_of_available hxF]
      simp [rem', hxF, hrx]
    · have hrem'x : rem' x = rem x := by simp [rem', hxF]
      rw [maxChainRem_eq I U' rem' x, hrem'x]
      by_cases hne' : (predSet I U' x).Nonempty
      · rw [dite_eq_left hne']
        have hmax :
            ((predSet I U' x).image (maxChainRem I U' rem')).max' (hne'.image _) +
              Δ ≤ maxChainRem I U rem x - rem x := by
          have hle : ∀ y ∈ (predSet I U' x).image (maxChainRem I U' rem'),
              y ≤ maxChainRem I U rem x - rem x - Δ := by
            intro y hy
            obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hy
            have hkf := mem_predSet.mp hk
            have hkj : I.Reachable k j := I.reachable_trans (I.reachable_of_prec hkf.2) hxj
            have ihk := ih k hkf.2 hkf.1 hkj
            have hpred := maxChainRem_pred_le (rem := rem) (Finset.mem_of_mem_erase hkf.1) hkf.2
            linarith
          have hm := Finset.max'_le _ (hne'.image _) _ hle
          linarith
        linarith
      · rw [dite_eq_right hne']
        have hj₀x : I.prec j₀ x := by
          have hex : ∃ k ∈ U, I.prec k x := by
            by_contra hnone; push Not at hnone
            exact hxF (I.mem_available.mpr ⟨hxU, hnone⟩)
          obtain ⟨k, hkU, hkx⟩ := hex
          by_cases hkj₀ : k = j₀
          · exact hkj₀ ▸ hkx
          · exact absurd ⟨k, mem_predSet.mpr ⟨Finset.mem_erase.mpr ⟨hkj₀, hkU⟩, hkx⟩⟩ hne'
        have hrj₀ : r j₀ = 1 :=
          hr_one j₀ hj₀F (I.reachable_trans (I.reachable_of_prec hj₀x) hxj)
        have hremj₀_eq : rem j₀ = Δ := by rw [← hrem_j₀, hrj₀, one_mul]
        have hpred := maxChainRem_pred_le (rem := rem) (I.available_subset U hj₀F) hj₀x
        rw [maxChainRem_of_available hj₀F, hremj₀_eq] at hpred
        linarith

/-- For every `j ∈ U`, there exists a precedence chain `c` in `U` ending at `j` whose sum of
`rem` values equals `maxChainRem I U rem j`. -/
theorem exists_chain_sum_eq_maxChainRem (I : SchedulingInstance J) (U : Finset J)
    (rem : J → ℝ) {j : J} (hjU : j ∈ U) :
    ∃ c : List J, c.IsChain I.prec ∧ c.getLast? = some j ∧ (∀ x ∈ c, x ∈ U) ∧
      (c.map rem).sum = maxChainRem I U rem j := by
  induction j using I.wellFounded_prec.induction with
  | h x ih =>
    rw [maxChainRem_eq]
    by_cases hne : (predSet I U x).Nonempty
    · rw [dite_eq_left hne]
      have hmem := Finset.max'_mem
        ((predSet I U x).image (maxChainRem I U rem)) (hne.image _)
      obtain ⟨k, hk, hkeq⟩ := Finset.mem_image.mp hmem
      have hkf := mem_predSet.mp hk
      obtain ⟨c, hch, hlast, hcU, hsum⟩ := ih k hkf.2 hkf.1
      refine ⟨c ++ [x], ?_, by simp, ?_, ?_⟩
      · exact hch.append (List.isChain_singleton x) fun a ha b hb => by
          rw [hlast] at ha
          simp only [Option.mem_def, Option.some.injEq] at ha
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
          subst ha; subst hb; exact hkf.2
      · intro y hy
        rcases List.mem_append.mp hy with hyc | hyx
        · exact hcU y hyc
        · rw [List.mem_singleton.mp hyx]; exact hjU
      · simp only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, hsum,
          hkeq]
        ring
    · rw [dite_eq_right hne]
      refine ⟨[x], List.isChain_singleton x, by simp, ?_, by simp⟩
      intro y hy; rw [List.mem_singleton.mp hy]; exact hjU

/-- **Inactive time bound** (`arXiv:2309.12031`, Section 4, line 361): for any `RateRule I m`,
the inactive time `λ_j` of every job `j ∈ U` is bounded by `maxChainRem I U rem j`. -/
theorem simulateFrom_inactiveTime_le_maxChainRem [DecidableEq J] (I : SchedulingInstance J)
    {m : ℕ} (rule : RateRule I m) {U : Finset J} (hU : I.IsUpwardClosed U)
    {rem : J → ℝ} (hrem : ∀ i ∈ U, 0 ≤ rem i) :
    ∀ j ∈ U, (simulateFrom I rule U hU 0 rem).inactiveTime j ≤ maxChainRem I U rem j := by
  suffices h : ∀ (n : ℕ) (U : Finset J) (hU : I.IsUpwardClosed U), U.card = n →
      ∀ (rem : J → ℝ), (∀ i ∈ U, 0 ≤ rem i) →
        ∀ j ∈ U, (simulateFrom I rule U hU 0 rem).inactiveTime j ≤ maxChainRem I U rem j from
    h U.card U hU rfl rem hrem
  intro n
  induction n with
  | zero =>
    intro U _ hcard _ _ j hj
    have hU0 : U = ∅ := Finset.card_eq_zero.mp hcard
    subst hU0; exact absurd hj (Finset.notMem_empty j)
  | succ n ih =>
    intro U hU hcard rem hrem j hjU
    have hne : U.Nonempty := Finset.card_pos.mp (by omega)
    have hs := simulateFrom_nonempty I rule hU hne 0 hrem
    dsimp only at hs
    set ev := nextEvent I U rem (rule.rate U) (rule.exists_pos_rate U hU hne)
    set r := rule.rate U
    set j₀ := ev.1
    set Δ := ev.2
    have hspec := nextEvent_spec (rule.exists_pos_rate U hU hne) hrem (rule.rate_nonneg U hU)
    dsimp only at hspec
    change j₀ ∈ I.available U ∧ 0 ≤ Δ ∧ (∀ i ∈ I.available U, r i * Δ ≤ rem i) ∧
      r j₀ * Δ = rem j₀ ∧ (0 < Δ → 0 < r j₀) at hspec
    have hj₀F : j₀ ∈ I.available U := hspec.1
    have hj₀U : j₀ ∈ U := I.available_subset U hj₀F
    set U' := U.erase j₀
    have hU'card : U'.card = n := by rw [Finset.card_erase_of_mem hj₀U, hcard]; omega
    let hU' := I.isUpwardClosed_erase hU hj₀F
    set rem' : J → ℝ := fun i => if i ∈ I.available U then rem i - r i * Δ else rem i
    have hrem' : ∀ i ∈ U', 0 ≤ rem' i := by
      intro i hi
      dsimp only [rem']
      split_ifs with hiF
      · linarith [hspec.2.2.1 i hiF]
      · exact hrem i (Finset.mem_of_mem_erase hi)
    have hshift := simulateFrom_shift I rule hU' Δ hrem'
    have hsinact : (simulateFrom I rule U hU 0 rem).inactiveTime = fun k =>
        if k = j₀ then (if k ∈ activeSet I U r then 0 else Δ)
        else (if k ∈ activeSet I U r then 0 else Δ) +
          (simulateFrom I rule U' hU' (0 + Δ) rem').inactiveTime k := hs.2.2.2
    rw [hsinact]
    dsimp only
    by_cases hjj₀ : j = j₀
    · subst hjj₀
      simp only [↓reduceIte]
      by_cases hact : j₀ ∈ activeSet I U r
      · simp only [hact, ↓reduceIte]
        exact maxChainRem_nonneg hrem hj₀U
      · simp only [hact, ↓reduceIte]
        have hrj : r j₀ = 1 := by
          have hnotlt : ¬ r j₀ < 1 := fun hlt =>
            hact (mem_activeSet.mpr ⟨hj₀U, j₀, hj₀F, I.reachable_refl j₀, hlt⟩)
          exact le_antisymm (rule.rate_le_one U hU j₀) (not_lt.mp hnotlt)
        rw [maxChainRem_of_available hj₀F, ← hspec.2.2.2.1, hrj, one_mul]
    · simp only [hjj₀, ↓reduceIte]
      have hjU' : j ∈ U' := Finset.mem_erase.mpr ⟨hjj₀, hjU⟩
      rw [zero_add, hshift.2.2 j hjU']
      have hIH := ih U' hU' hU'card rem' hrem' j hjU'
      by_cases hact : j ∈ activeSet I U r
      · simp only [hact, ↓reduceIte, zero_add]
        have hmono : maxChainRem I U' rem' j ≤ maxChainRem I U rem j :=
          maxChainRem_mono (Finset.erase_subset _ _) (fun i hi => by
            dsimp only [rem']
            split_ifs
            · linarith [mul_nonneg (rule.rate_nonneg U hU i) hspec.2.1]
            · exact le_rfl) hrem hjU'
        exact hIH.trans hmono
      · simp only [hact, ↓reduceIte]
        have hstep := maxChainRem_step_inactive hj₀F hspec.2.2.2.1
          (rule.rate_le_one U hU) hjU hact j hjU' (I.reachable_refl j)
        linarith

/-- For any `RateRule I m` and any feasible parallel schedule `S : ParallelMachineSchedule I m`,
every job's inactive time satisfies `λ_j^I ≤ C_j^S`. -/
theorem simulate_inactiveTime_le_completion [DecidableEq J] (I : SchedulingInstance J) {m : ℕ}
    (rule : RateRule I m) (S : ParallelMachineSchedule I m) (j : J) :
    (simulate I rule).inactiveTime j ≤ S.completion j := by
  rw [simulate_eq_simulateFrom]
  have h1 := simulateFrom_inactiveTime_le_maxChainRem I rule I.isUpwardClosed_univ
    (fun i _ => I.p_nonneg i) j (Finset.mem_univ j)
  obtain ⟨c, hc, hlast, _, hsum⟩ := exists_chain_sum_eq_maxChainRem I Finset.univ I.p
    (Finset.mem_univ j)
  have h2 := S.chain_sum_le_completion hc hlast
  exact h1.trans (hsum ▸ h2)

end InactiveBound

/-! ### Lemma 4.2 (`lem:active-time`) and Theorem 4.1 (`thm:non-clrv-P`) -/

section Theorem41

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- Core induction of **Lemma 4.2** (`lem:active-time`, `arXiv:2309.12031`, lines 369–433):
on any upward-closed subset `U` with remaining processing times `rem ≥ 0`, every Algorithm 2 rule
satisfies `∑_{j ∈ U} w_j μ_j(U, rem) ≤ 2 * ∑_{j ∈ U} w_j ((1 / m) * ∑_{k ≤_ord j} rem_k)` for
every topological ordering `ord` of `U`. -/
theorem simulateFrom_activeTime_le_two_mul_topo (I : SchedulingInstance J)
    {m : ℕ} (hm : 0 < m) (rule : RateRule I m) (hrule : IsAlg2Rule I hm rule)
    {U : Finset J} (hU : I.IsUpwardClosed U) {rem : J → ℝ} (hrem : ∀ i ∈ U, 0 ≤ rem i)
    (ord : J → ℕ)
    (hinj : ∀ x ∈ U, ∀ y ∈ U, ord x = ord y → x = y)
    (hord : ∀ x ∈ U, ∀ y ∈ U, I.prec x y → ord x < ord y) :
    ∑ j ∈ U, I.w j * (simulateFrom I rule U hU 0 rem).activeTime j ≤
      2 * ∑ j ∈ U, I.w j * ((∑ k ∈ U with ord k ≤ ord j, rem k) / (m : ℝ)) := by
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  suffices h : ∀ (n : ℕ) (U : Finset J) (hU : I.IsUpwardClosed U), U.card = n →
      ∀ (rem : J → ℝ), (∀ i ∈ U, 0 ≤ rem i) →
        ∀ (ord : J → ℕ), (∀ x ∈ U, ∀ y ∈ U, ord x = ord y → x = y) →
        (∀ x ∈ U, ∀ y ∈ U, I.prec x y → ord x < ord y) →
        ∑ j ∈ U, I.w j * (simulateFrom I rule U hU 0 rem).activeTime j ≤
          2 * ∑ j ∈ U, I.w j * ((∑ k ∈ U with ord k ≤ ord j, rem k) / (m : ℝ)) from
    h U.card U hU rfl rem hrem ord hinj hord
  intro n
  induction n with
  | zero =>
    intro U _ hcard _ _ _ _ _
    have hU0 : U = ∅ := Finset.card_eq_zero.mp hcard
    subst hU0
    simp
  | succ n ih =>
    intro U hU hcard rem hrem ord hinj hord
    have hne : U.Nonempty := Finset.card_pos.mp (by omega)
    have hs := simulateFrom_nonempty I rule hU hne 0 hrem
    dsimp only at hs
    set ev := nextEvent I U rem (rule.rate U) (rule.exists_pos_rate U hU hne)
    set r := rule.rate U
    set j₀ := ev.1
    set Δ := ev.2
    have hspec := nextEvent_spec (rule.exists_pos_rate U hU hne) hrem (rule.rate_nonneg U hU)
    dsimp only at hspec
    change j₀ ∈ I.available U ∧ 0 ≤ Δ ∧ (∀ i ∈ I.available U, r i * Δ ≤ rem i) ∧
      r j₀ * Δ = rem j₀ ∧ (0 < Δ → 0 < r j₀) at hspec
    have hj₀F : j₀ ∈ I.available U := hspec.1
    have hj₀U : j₀ ∈ U := I.available_subset U hj₀F
    have hΔ0 : 0 ≤ Δ := hspec.2.1
    set U' := U.erase j₀
    have hU'card : U'.card = n := by rw [Finset.card_erase_of_mem hj₀U, hcard]; omega
    let hU' := I.isUpwardClosed_erase hU hj₀F
    set rem' : J → ℝ := fun i => if i ∈ I.available U then rem i - r i * Δ else rem i
    have hrem' : ∀ i ∈ U', 0 ≤ rem' i := by
      intro i hi
      dsimp only [rem']
      split_ifs with hiF
      · linarith [hspec.2.2.1 i hiF]
      · exact hrem i (Finset.mem_of_mem_erase hi)
    have hshift := simulateFrom_shift I rule hU' Δ hrem'
    set A0 := activeSet I U r
    have hsact : (simulateFrom I rule U hU 0 rem).activeTime = fun k =>
        if k = j₀ then (if k ∈ A0 then Δ else 0)
        else (if k ∈ A0 then Δ else 0) +
          (simulateFrom I rule U' hU' (0 + Δ) rem').activeTime k := hs.2.2.1
    -- Step 1: Decompose LHS active-time sum (`main.tex:378`).
    have hLHS : ∑ j ∈ U, I.w j * (simulateFrom I rule U hU 0 rem).activeTime j =
        I.subsetWeight A0 * Δ +
          ∑ j ∈ U', I.w j * (simulateFrom I rule U' hU' 0 rem').activeTime j := by
      rw [hsact, ← Finset.add_sum_erase _ _ hj₀U]
      simp only [↓reduceIte, zero_add]
      have hsumU' : ∑ j ∈ U', I.w j *
          (if j = j₀ then (if j ∈ A0 then Δ else 0)
            else (if j ∈ A0 then Δ else 0) + (simulateFrom I rule U' hU' Δ rem').activeTime j) =
          ∑ j ∈ U', I.w j * (if j ∈ A0 then Δ else 0) +
            ∑ j ∈ U', I.w j * (simulateFrom I rule U' hU' 0 rem').activeTime j := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
        have hsh : (simulateFrom I rule U' hU' Δ rem').activeTime j =
            (simulateFrom I rule U' hU' 0 rem').activeTime j := hshift.2.1 j hj
        simp only [hjne, ↓reduceIte]
        rw [hsh]
        ring
      rw [hsumU']
      have hA_eq : I.w j₀ * (if j₀ ∈ A0 then Δ else 0) +
          ∑ j ∈ U', I.w j * (if j ∈ A0 then Δ else 0) = I.subsetWeight A0 * Δ := by
        rw [Finset.add_sum_erase U (fun j => I.w j * (if j ∈ A0 then Δ else 0)) hj₀U]
        have hsubA : A0 ⊆ U := fun j hj => (mem_activeSet.mp hj).1
        rw [← Finset.sum_subset hsubA (fun j _ hjA => by simp [hjA])]
        rw [I.subsetWeight_eq_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j hjA => by simp [hjA]
      linarith
    -- Step 2: Apply IH on `U'`.
    have hIH := ih U' hU' hU'card rem' hrem' ord
      (fun x hx y hy => hinj x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy))
      (fun x hx y hy => hord x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy))
    -- Step 3: Split topological fast-machine sum into `U'` plus shortening term (`main.tex:405`).
    have hshorten_U' : ∀ j ∈ U',
        (∑ k ∈ U with ord k ≤ ord j, rem k) - (∑ k ∈ U' with ord k ≤ ord j, rem' k) =
          ∑ k ∈ I.available U with ord k ≤ ord j, r k * Δ := by
      intro j hj
      have hdiff_k : ∀ k ∈ U,
          rem k - (if k = j₀ then 0 else rem' k) =
            if k ∈ I.available U then r k * Δ else 0 := by
        intro k _
        by_cases hkj₀ : k = j₀
        · subst hkj₀; simp [hj₀F, hspec.2.2.2.1]
        · simp only [hkj₀, ↓reduceIte, rem']; split_ifs <;> ring
      have hU'_eq : ∑ k ∈ U' with ord k ≤ ord j, rem' k =
          ∑ k ∈ U with ord k ≤ ord j, (if k = j₀ then 0 else rem' k) := by
        rw [Finset.sum_filter, Finset.sum_filter, ← Finset.add_sum_erase _ _ hj₀U]
        simp only [↓reduceIte, ite_self, zero_add]
        refine Finset.sum_congr rfl fun k hk => by simp [(Finset.mem_erase.mp hk).1]
      rw [hU'_eq, ← Finset.sum_sub_distrib]
      calc ∑ k ∈ U with ord k ≤ ord j, (rem k - if k = j₀ then 0 else rem' k)
          = ∑ k ∈ U with ord k ≤ ord j, (if k ∈ I.available U then r k * Δ else 0) :=
            Finset.sum_congr rfl fun k hk => hdiff_k k (Finset.mem_filter.mp hk).1
        _ = ∑ k ∈ I.available U with ord k ≤ ord j, r k * Δ := by
            rw [Finset.sum_filter, Finset.sum_filter]
            rw [← Finset.sum_subset (I.available_subset U) (fun k _ hkF => by simp [hkF])]
            exact Finset.sum_congr rfl fun k hkF => by simp [hkF]
    have hshorten_j₀ :
        ∑ k ∈ I.available U with ord k ≤ ord j₀, r k * Δ ≤
          ∑ k ∈ U with ord k ≤ ord j₀, rem k := by
      calc ∑ k ∈ I.available U with ord k ≤ ord j₀, r k * Δ
          ≤ ∑ k ∈ I.available U with ord k ≤ ord j₀, rem k :=
            Finset.sum_le_sum fun k hk => hspec.2.2.1 k (Finset.mem_filter.mp hk).1
        _ ≤ ∑ k ∈ U with ord k ≤ ord j₀, rem k :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.filter_subset_filter _ (I.available_subset U))
              fun k hk _ => hrem k (Finset.mem_filter.mp hk).1
    have hRHS_split :
        ∑ j ∈ U', I.w j * ((∑ k ∈ U' with ord k ≤ ord j, rem' k) / (m : ℝ)) +
          ∑ j ∈ U, I.w j * ((∑ k ∈ I.available U with ord k ≤ ord j, r k * Δ) / (m : ℝ)) ≤
        ∑ j ∈ U, I.w j * ((∑ k ∈ U with ord k ≤ ord j, rem k) / (m : ℝ)) := by
      rw [← Finset.add_sum_erase U
        (fun j => I.w j * ((∑ k ∈ U with ord k ≤ ord j, rem k) / (m : ℝ))) hj₀U]
      rw [← Finset.add_sum_erase U
        (fun j => I.w j * ((∑ k ∈ I.available U with ord k ≤ ord j, r k * Δ) / (m : ℝ))) hj₀U]
      have hsum_eq :
          ∑ j ∈ U', I.w j * ((∑ k ∈ U' with ord k ≤ ord j, rem' k) / (m : ℝ)) +
          ∑ j ∈ U', I.w j * ((∑ k ∈ I.available U with ord k ≤ ord j, r k * Δ) / (m : ℝ)) =
          ∑ j ∈ U', I.w j * ((∑ k ∈ U with ord k ≤ ord j, rem k) / (m : ℝ)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hdiff := hshorten_U' j hj
        have hadd : (∑ k ∈ U' with ord k ≤ ord j, rem' k) / (m : ℝ) +
            (∑ k ∈ I.available U with ord k ≤ ord j, r k * Δ) / (m : ℝ) =
            (∑ k ∈ U with ord k ≤ ord j, rem k) / (m : ℝ) := by
          rw [← add_div]
          congr 1
          linarith
        rw [← mul_add, hadd]
      have hj₀_term : I.w j₀ * ((∑ k ∈ I.available U with ord k ≤ ord j₀, r k * Δ) / (m : ℝ)) ≤
          I.w j₀ * ((∑ k ∈ U with ord k ≤ ord j₀, rem k) / (m : ℝ)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hshorten_j₀ hmpos.le) (I.w_nonneg j₀)
      linarith
    -- Step 4: Case split on `|F⁺(U)| ≤ m` vs `|F⁺(U)| > m`.
    have halg := hrule U hU
    by_cases hcardF : (I.posAvailable U).card ≤ m
    · simp only [hcardF, ↓reduceIte] at halg
      have hwA0 : I.subsetWeight A0 = 0 := by
        rw [I.subsetWeight_eq_sum]
        refine Finset.sum_eq_zero fun j hjA => ?_
        obtain ⟨hjU, i, hiF, hij, hrlt⟩ := mem_activeSet.mp hjA
        by_contra hwnz
        have hwj : 0 < I.w j := lt_of_le_of_ne (I.w_nonneg j) (Ne.symm hwnz)
        have hiPos : i ∈ I.posAvailable U := I.mem_posAvailable.mpr ⟨hiF, j, hjU, hij, hwj⟩
        have := halg i hiPos
        linarith
      have hshort_nn : 0 ≤ ∑ j ∈ U, I.w j *
          ((∑ k ∈ I.available U with ord k ≤ ord j, r k * Δ) / (m : ℝ)) :=
        Finset.sum_nonneg fun j _ =>
          mul_nonneg (I.w_nonneg j) (div_nonneg
            (Finset.sum_nonneg fun k _ => mul_nonneg (rule.rate_nonneg U hU k) hΔ0) hmpos.le)
      rw [hwA0, zero_mul, zero_add] at hLHS
      linarith
    · simp only [hcardF, ↓reduceIte] at halg
      obtain ⟨x, hx, hval, hrate_x⟩ := halg
      have hFpos : m ≤ (I.posAvailable U).card := le_of_lt (lt_of_not_ge hcardF)
      set π := piStar I U m hm
      have hπpos : 0 < π := piStar_pos I hU hm hFpos
      have hprops := maxFlow_at_piStar_properties I hU hm hFpos hx hval
      -- Note `r` agrees with `R_x` on all `j : J`.
      have hr_eq_Rx : r = fun i => if i ∈ I.available U then x (.midB, .job i) else 0 := by
        ext i
        by_cases hiF : i ∈ I.available U
        · simp [r, hiF, hrate_x i hiF]
        · simp [r, hiF, rule.rate_zero_of_not_available U hU i hiF]
      have hsum_r : ∑ i ∈ I.available U, r i = (m : ℝ) := by
        have := hprops.2.1
        rw [← hr_eq_Rx] at this
        exact this
      have hA_bound : I.subsetWeight A0 ≤ π * (m : ℝ) := by
        have := hprops.2.2.2.2.2
        rw [← hr_eq_Rx] at this
        exact this
      -- Path decomposition `c i j` (`main.tex:408-425`).
      obtain ⟨c, hc_nn, hc_reach, hc_B, hc_Z⟩ := flow_routing_decomp I U m hx
      have hord_reach : ∀ a ∈ U, ∀ b ∈ U, I.Reachable a b → ord a ≤ ord b := by
        intro a ha b hb hab
        have hrel := I.reachable_iff.mp hab
        clear hab
        induction hrel with
        | refl => exact le_rfl
        | @tail p q hap hpq ih' =>
          have hpU : p ∈ U :=
            SchedulingInstance.IsUpwardClosed.mem_of_reachable I hU ha (I.reachable_iff.mpr hap)
          exact (ih' hpU).trans (hord p hpU q hb hpq).le
      -- Lower-bound the shortening term by `(1 / 2) * w(A0) * Δ` (`main.tex:406-432`).
      have hshort_lb :
          (1 / 2 : ℝ) * I.subsetWeight A0 * Δ ≤
            ∑ j ∈ U, I.w j * ((∑ k ∈ I.available U with ord k ≤ ord j, r k * Δ) / (m : ℝ)) := by
        let wtilde : J → ℝ := fun i => π * r i
        have hstep1 :
            π * ∑ j ∈ U, x (.job j, .sinkZ) *
              ((∑ k ∈ I.available U with ord k ≤ ord j, r k * Δ) / (m : ℝ)) ≤
            ∑ j ∈ U, I.w j * ((∑ k ∈ I.available U with ord k ≤ ord j, r k * Δ) / (m : ℝ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun j hjU => ?_
          have hxj : π * x (.job j, .sinkZ) ≤ I.w j :=
            (le_div_iff₀' hπpos).mp (hprops.2.2.2.1 j hjU)
          have hnn_inner : 0 ≤ (∑ k ∈ I.available U with ord k ≤ ord j, r k * Δ) / (m : ℝ) :=
            div_nonneg (Finset.sum_nonneg fun k _ => mul_nonneg (rule.rate_nonneg U hU k) hΔ0)
              hmpos.le
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right hxj hnn_inner
        have hstep2 :
            π * ∑ i ∈ I.available U, x (.midB, .job i) *
              ((∑ k ∈ I.available U with ord k ≤ ord i, r k * Δ) / (m : ℝ)) ≤
            π * ∑ j ∈ U, x (.job j, .sinkZ) *
              ((∑ k ∈ I.available U with ord k ≤ ord j, r k * Δ) / (m : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ hπpos.le
          have hLrew : ∑ i ∈ I.available U, x (.midB, .job i) *
              ((∑ k ∈ I.available U with ord k ≤ ord i, r k * Δ) / (m : ℝ)) =
              ∑ i ∈ I.available U, ∑ j ∈ U, c i j *
                ((∑ k ∈ I.available U with ord k ≤ ord i, r k * Δ) / (m : ℝ)) := by
            refine Finset.sum_congr rfl fun i hiF => ?_
            rw [hc_B i hiF, Finset.sum_mul]
          have hRrew : ∑ j ∈ U, x (.job j, .sinkZ) *
              ((∑ k ∈ I.available U with ord k ≤ ord j, r k * Δ) / (m : ℝ)) =
              ∑ i ∈ I.available U, ∑ j ∈ U, c i j *
                ((∑ k ∈ I.available U with ord k ≤ ord j, r k * Δ) / (m : ℝ)) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j hjU => ?_
            rw [hc_Z j hjU, Finset.sum_mul]
          rw [hLrew, hRrew]
          refine Finset.sum_le_sum fun i hiF => Finset.sum_le_sum fun j hjU => ?_
          by_cases hcpos : 0 < c i j
          · refine mul_le_mul_of_nonneg_left ?_ hcpos.le
            refine div_le_div_of_nonneg_right ?_ hmpos.le
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_
              fun k _ _ => mul_nonneg (rule.rate_nonneg U hU k) hΔ0
            intro k hk
            simp only [Finset.mem_filter] at hk ⊢
            have hij : I.Reachable i j := hc_reach i hiF j hjU hcpos
            have hord_ij : ord i ≤ ord j := hord_reach i (I.available_subset U hiF) j hjU hij
            exact ⟨hk.1, hk.2.trans hord_ij⟩
          · have hc0 : c i j = 0 := le_antisymm (not_lt.mp hcpos) (hc_nn i hiF j hjU)
            simp [hc0]
        have hstep3 :
            π * ∑ i ∈ I.available U, x (.midB, .job i) *
              ((∑ k ∈ I.available U with ord k ≤ ord i, r k * Δ) / (m : ℝ)) =
            (Δ / (π * (m : ℝ))) *
              ∑ i ∈ I.available U,
                wtilde i * (∑ k ∈ I.available U with ord k ≤ ord i, wtilde k) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i hiF => ?_
          rw [← hrate_x i hiF]
          have hinner : (∑ k ∈ I.available U with ord k ≤ ord i, r k * Δ) / (m : ℝ) =
              (Δ / (π * (m : ℝ))) * ∑ k ∈ I.available U with ord k ≤ ord i, wtilde k := by
            rw [Finset.mul_sum, Finset.sum_div]
            refine Finset.sum_congr rfl fun k _ => ?_
            dsimp only [wtilde]
            field_simp [hπpos.ne', hmpos.ne']
          rw [hinner]
          dsimp only [wtilde]
          ring
        have hquad := half_sq_sum_le_triangular_sum (I.available U) wtilde ord
          (fun a ha b hb => hinj a (I.available_subset U ha) b (I.available_subset U hb))
        have hsum_wtilde : ∑ i ∈ I.available U, wtilde i = π * (m : ℝ) := by
          dsimp only [wtilde]
          rw [← Finset.mul_sum, hsum_r]
        rw [hsum_wtilde] at hquad
        have hfac : 0 ≤ Δ / (π * (m : ℝ)) := div_nonneg hΔ0 (mul_pos hπpos hmpos).le
        have hstep4 : (1 / 2 : ℝ) * (π * (m : ℝ)) * Δ ≤
            (Δ / (π * (m : ℝ))) *
              ∑ i ∈ I.available U,
                wtilde i * (∑ k ∈ I.available U with ord k ≤ ord i, wtilde k) := by
          have hmul := mul_le_mul_of_nonneg_left hquad hfac
          have hsimp : (Δ / (π * (m : ℝ))) * ((1 / 2 : ℝ) * (π * (m : ℝ)) ^ 2) =
              (1 / 2 : ℝ) * (π * (m : ℝ)) * Δ := by
            field_simp [hπpos.ne', hmpos.ne']
          linarith
        have hstep5 : (1 / 2 : ℝ) * I.subsetWeight A0 * Δ ≤ (1 / 2 : ℝ) * (π * (m : ℝ)) * Δ := by
          have := mul_le_mul_of_nonneg_right hA_bound hΔ0
          linarith
        linarith
      linarith

/-- **Lemma 4.2** (`lem:active-time`, `arXiv:2309.12031`, Section 4): for any valid Algorithm 2
rule on `m > 0` identical parallel machines, the total weighted active time satisfies
`∑_j w_j μ_j^I ≤ 2 * ∑_j w_j C_j^{OPT(I_1)}`. -/
theorem alg2_activeTime_le_two_mul_optFastSingle (I : SchedulingInstance J)
    {m : ℕ} (hm : 0 < m) (rule : RateRule I m) (hrule : IsAlg2Rule I hm rule) :
    ∑ j : J, I.w j * (simulate I rule).activeTime j ≤ 2 * I.optFastSingle m := by
  obtain ⟨σ, htopo, hopt⟩ := I.exists_topoOrder_eq_optFastSingle (m : ℝ)
  have hbound := simulateFrom_activeTime_le_two_mul_topo I hm rule hrule
    I.isUpwardClosed_univ (fun i _ => I.p_nonneg i) (fun j => (σ.symm j).val)
    (fun x _ y _ h => σ.symm.injective (Fin.ext h))
    (fun x _ y _ h => SchedulingInstance.IsTopoOrder.prec_lt I htopo h)
  have htopo_eq : ∀ j : J,
      (∑ k ∈ Finset.univ with (σ.symm k).val ≤ (σ.symm j).val, I.p k) / (m : ℝ) =
      I.topoCompletion m σ j := by
    intro j
    rw [I.topoCompletion_eq_div]
    congr 1
    refine Finset.sum_bij (fun k _ => σ.symm k) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact Fin.le_iff_val_le_val.mpr hk
    · intro k₁ _ k₂ _ h; exact σ.symm.injective h
    · intro a ha
      refine ⟨σ a, ?_, σ.symm_apply_apply a⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      simpa using Fin.le_iff_val_le_val.mp ha
    · intro k _; simp
  calc ∑ j : J, I.w j * (simulate I rule).activeTime j
      ≤ 2 * ∑ j : J, I.w j *
          ((∑ k ∈ Finset.univ with (σ.symm k).val ≤ (σ.symm j).val, I.p k) / (m : ℝ)) := by
        simpa [simulate_eq_simulateFrom] using hbound
    _ = 2 * I.weightedCompletionTime (I.topoCompletion m σ) := by
        rw [I.weightedCompletionTime_eq_sum]
        congr 1
        exact Finset.sum_congr rfl fun j _ => by rw [htopo_eq j]
    _ = 2 * I.optFastSingle m := by rw [hopt]

/-- **Theorem 4.1** (`thm:non-clrv-P`, `arXiv:2309.12031`, Section 4):
Using Algorithm 2 at time `0` and at the first `n - 1` job completion times is a `3`-competitive
non-clairvoyant strategy for total weighted completion time minimization on `m` identical parallel
machines. -/
theorem alg2_three_competitive (I : SchedulingInstance J)
    {m : ℕ} (hm : 0 < m) (rule : RateRule I m) (hrule : IsAlg2Rule I hm rule)
    (S : ParallelMachineSchedule I m) :
    (simulateSchedule I rule).objective ≤ 3 * S.objective := by
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hsplit : (simulateSchedule I rule).objective =
      (∑ j : J, I.w j * (simulate I rule).inactiveTime j) +
      (∑ j : J, I.w j * (simulate I rule).activeTime j) := by
    rw [FeasibleSchedule.objective_eq_sum, simulateSchedule_completion, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hadd := simulateFrom_active_add_inactive I rule I.isUpwardClosed_univ 0
      (fun i _ => I.p_nonneg i) j (Finset.mem_univ j)
    rw [simulate_eq_simulateFrom, hadd]
    ring
  have hinact : ∑ j : J, I.w j * (simulate I rule).inactiveTime j ≤ S.objective := by
    rw [FeasibleSchedule.objective_eq_sum]
    exact Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (simulate_inactiveTime_le_completion I rule S j) (I.w_nonneg j)
  have hact : ∑ j : J, I.w j * (simulate I rule).activeTime j ≤ 2 * I.optFastSingle m :=
    alg2_activeTime_le_two_mul_optFastSingle I hm rule hrule
  have hfast : I.optFastSingle m ≤ S.objective := I.optFastSingle_le_objective hmpos S
  linarith

end Theorem41

/-! ### Example 2 (`exa:non-clairvoyant`) -/

section Example2

/-- Instance from **Example 2** (`exa:non-clairvoyant`, `arXiv:2309.12031`, lines 285–350):
`m = 3` machines, 6 jobs (indexed `0..5` in `Fin 6`) with `p = (9, 9, 12, 12, 9, 3)`,
`w = (1, 1, 1, 6, 5, 1)`, and precedence arcs `{(0,4), (1,4), (1,5), (2,5), (3,5)}`. -/
@[expose] def example2Instance : SchedulingInstance (Fin 6) where
  p := ![9, 9, 12, 12, 9, 3]
  w := ![1, 1, 1, 6, 5, 1]
  prec i j := (i = 0 ∧ j = 4) ∨ (i = 1 ∧ j = 4) ∨ (i = 1 ∧ j = 5) ∨
    (i = 2 ∧ j = 5) ∨ (i = 3 ∧ j = 5)
  p_nonneg j := by fin_cases j <;> norm_num
  w_nonneg j := by fin_cases j <;> norm_num
  acyclic j h := by
    have hlt : ∀ {a b : Fin 6},
        Relation.TransGen (fun i j : Fin 6 =>
          (i = 0 ∧ j = 4) ∨ (i = 1 ∧ j = 4) ∨ (i = 1 ∧ j = 5) ∨
          (i = 2 ∧ j = 5) ∨ (i = 3 ∧ j = 5)) a b → a.val < b.val := by
      intro a b hab
      induction hab with
      | single h1 =>
        rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
      | @tail x y _ h2 ih =>
        have hstep : x.val < y.val := by
          rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
        exact Nat.lt_trans ih hstep
    exact Nat.lt_irrefl j.val (hlt h)

theorem example2Instance_p : example2Instance.p = ![9, 9, 12, 12, 9, 3] := rfl

theorem example2Instance_w : example2Instance.w = ![1, 1, 1, 6, 5, 1] := rfl

theorem example2Instance_prec (i j : Fin 6) :
    example2Instance.prec i j ↔
      (i = 0 ∧ j = 4) ∨ (i = 1 ∧ j = 4) ∨ (i = 1 ∧ j = 5) ∨
      (i = 2 ∧ j = 5) ∨ (i = 3 ∧ j = 5) := Iff.rfl

/-- Explicit maximum `A`–`Z`-flow `x^0` from Figure 2 of `arXiv:2309.12031` (lines 310–325)
for `example2Instance` at `π_0 = 9/2`. -/
@[expose] noncomputable def example2Flow : FlowNode (Fin 6) × FlowNode (Fin 6) → ℝ
  | (.srcA, .midB) => 3
  | (.midB, .job j) =>
    match j.val with
    | 0 => 1
    | 1 => 2 / 3
    | 2 => 1 / 3
    | 3 => 1
    | _ => 0
  | (.job a, .job b) =>
    match a.val, b.val with
    | 0, 4 => 7 / 9
    | 1, 4 => 1 / 3
    | 1, 5 => 1 / 9
    | 2, 5 => 1 / 9
    | _, _ => 0
  | (.job j, .sinkZ) =>
    match j.val with
    | 0 => 2 / 9
    | 1 => 2 / 9
    | 2 => 2 / 9
    | 3 => 1
    | 4 => 10 / 9
    | 5 => 2 / 9
    | _ => 0
  | _ => 0

/-- Flow values on arcs leaving `midB` in `example2Flow`. -/
theorem example2Flow_midB_job (j : Fin 6) :
    example2Flow (.midB, .job j) =
      match j.val with
      | 0 => 1
      | 1 => 2 / 3
      | 2 => 1 / 3
      | 3 => 1
      | _ => 0 := rfl

/-- **Example 2 verification** (`exa:non-clairvoyant`, `arXiv:2309.12031`, lines 329 & 349):
at `t = 0`, `π_0 = 9/2` and `example2Flow` is a maximum `A`–`Z`-flow of value `3` giving rates
`R_1 = 1, R_2 = 2/3, R_3 = 1/3, R_4 = 1`. -/
theorem example2_piStar_and_flow :
    piStar example2Instance Finset.univ 3 (by decide) = 9 / 2 ∧
    IsFieldFlow (flowCap example2Instance Finset.univ 3 (9 / 2)) .srcA .sinkZ example2Flow ∧
    fieldNetOut example2Flow .srcA = 3 := by
  classical
  set I := example2Instance
  have hF0 : I.available Finset.univ = {0, 1, 2, 3} := by
    ext x
    fin_cases x <;>
      simp [SchedulingInstance.mem_available, I, example2Instance, Fin.forall_fin_succ]
  let eNode : FlowNode (Fin 6) ≃ Fin 3 ⊕ Fin 6 :=
    { toFun := fun
        | .srcA => Sum.inl 0
        | .midB => Sum.inl 1
        | .sinkZ => Sum.inl 2
        | .job j => Sum.inr j
      invFun := fun
        | Sum.inl 0 => .srcA
        | Sum.inl 1 => .midB
        | Sum.inl 2 => .sinkZ
        | Sum.inr j => .job j
      left_inv := fun x => by cases x <;> rfl
      right_inv := fun y => by
        cases y with
        | inl k => fin_cases k <;> rfl
        | inr j => rfl }
  have hsum_node : ∀ g : FlowNode (Fin 6) → ℝ,
      ∑ x : FlowNode (Fin 6), g x =
      g .srcA + g .midB + g .sinkZ +
        (g (.job 0) + g (.job 1) + g (.job 2) + g (.job 3) + g (.job 4) + g (.job 5)) := by
    intro g
    rw [← Equiv.sum_comp eNode.symm, Fintype.sum_sum_type, Fin.sum_univ_three, Fin.sum_univ_six]
    simp [eNode, add_assoc]
  -- Check feasibility and value of `example2Flow` at `π = 9/2`.
  have hfeas : IsFieldFlow (flowCap I Finset.univ 3 (9 / 2)) .srcA .sinkZ example2Flow := by
    refine ⟨?_, ?_, ?_⟩
    · intro u v
      cases u with
      | job a => cases v with
        | job b => fin_cases a <;> fin_cases b <;> norm_num [example2Flow]
        | _ => fin_cases a <;> norm_num [example2Flow]
      | _ => cases v with
        | job b => fin_cases b <;> norm_num [example2Flow]
        | _ => norm_num [example2Flow]
    · intro u v
      cases u with
      | job a => cases v with
        | job b =>
          by_cases hab : I.prec a b
          · rw [flowCap_job_job I Finset.univ 3 (9 / 2) (Finset.mem_univ _) (Finset.mem_univ _) hab]
            fin_cases a <;> fin_cases b <;> norm_num [example2Flow]
          · rw [flowCap_eq_zero_of_not_arc (u := .job a) (v := .job b) I Finset.univ 3 (9 / 2)
              (fun h => hab h.2.2)]
            fin_cases a <;> fin_cases b <;>
              first
              | (norm_num [example2Flow]; done)
              | (exfalso; exact hab (by dsimp only [I, example2Instance]; decide))
        | sinkZ =>
          (fin_cases a <;>
            (rw [flowCap_job_sinkZ I Finset.univ 3 (9 / 2) (Finset.mem_univ _)];
              simp [I, example2Instance, example2Flow])) <;> norm_num
        | srcA =>
          fin_cases a <;>
            (rw [flowCap_eq_zero_of_not_arc I Finset.univ 3 (9 / 2)
              (not_isFlowArc_job_srcA I Finset.univ _)];
              norm_num [example2Flow])
        | midB =>
          fin_cases a <;>
            (rw [flowCap_eq_zero_of_not_arc I Finset.univ 3 (9 / 2)
              (not_isFlowArc_job_midB I Finset.univ _)];
              norm_num [example2Flow])
      | srcA => cases v with
        | midB => rw [flowCap_srcA_midB]; norm_num [example2Flow]
        | srcA =>
          rw [flowCap_eq_zero_of_not_arc I Finset.univ 3 (9 / 2)
            (not_isFlowArc_srcA_srcA I Finset.univ)]
          norm_num [example2Flow]
        | sinkZ =>
          rw [flowCap_eq_zero_of_not_arc I Finset.univ 3 (9 / 2)
            (not_isFlowArc_srcA_sinkZ I Finset.univ)]
          norm_num [example2Flow]
        | job b =>
          rw [flowCap_eq_zero_of_not_arc I Finset.univ 3 (9 / 2)
            (not_isFlowArc_srcA_job I Finset.univ b)]
          norm_num [example2Flow]
      | midB => cases v with
        | job b =>
          by_cases hb : b ∈ I.available Finset.univ
          · rw [flowCap_midB_job I Finset.univ 3 (9 / 2) hb]
            fin_cases b <;> norm_num [example2Flow]
          · rw [flowCap_eq_zero_of_not_arc (u := .midB) (v := .job b) I Finset.univ 3 (9 / 2) hb]
            fin_cases b <;>
              first
              | (norm_num [example2Flow]; done)
              | (exfalso; rw [hF0] at hb; exact hb (by decide))
        | srcA =>
          rw [flowCap_eq_zero_of_not_arc I Finset.univ 3 (9 / 2)
            (not_isFlowArc_midB_srcA I Finset.univ)]
          norm_num [example2Flow]
        | midB =>
          rw [flowCap_eq_zero_of_not_arc I Finset.univ 3 (9 / 2)
            (not_isFlowArc_midB_midB I Finset.univ)]
          norm_num [example2Flow]
        | sinkZ =>
          rw [flowCap_eq_zero_of_not_arc I Finset.univ 3 (9 / 2)
            (not_isFlowArc_midB_sinkZ I Finset.univ)]
          norm_num [example2Flow]
      | sinkZ =>
        rw [flowCap_eq_zero_of_not_arc I Finset.univ 3 (9 / 2)
          (not_isFlowArc_sinkZ I Finset.univ v)]
        cases v <;> norm_num [example2Flow]
    · intro v hvs hvt
      rw [hsum_node, hsum_node]
      cases v with
      | srcA => exact absurd rfl hvs
      | sinkZ => exact absurd rfl hvt
      | midB => norm_num [example2Flow]
      | job a => fin_cases a <;> norm_num [example2Flow]
  have hval : fieldNetOut example2Flow .srcA = 3 := by
    rw [fieldNetOut_eq_sub_sum, hsum_node, hsum_node]
    norm_num [example2Flow]
  have hFpos : 3 ≤ (I.posAvailable Finset.univ).card := by
    rw [I.posAvailable_eq_available_of_pos
      (fun j _ => by fin_cases j <;> norm_num [I, example2Instance]), hF0]
    decide
  have hpi_ge : (9 / 2 : ℝ) ≤ piStar I Finset.univ 3 (by decide) := by
    have hcut_eq : minRealCutBetween (flowCap I Finset.univ 3 (9 / 2)) .srcA .sinkZ = 3 := by
      apply le_antisymm
      · have h3 : (3 : ℝ) = ((3 : ℕ) : ℝ) := by norm_num
        rw [h3, ← cutWeight_singleton_srcA I Finset.univ 3 (9 / 2)]
        exact minRealCutBetween_le_cutWeight _ (by simp) (by simp)
      · rw [le_minRealCutBetween_iff _ (fun h => by cases h)]
        intro X hA hZ
        exact hval ▸ hfeas.fieldNetOut_le_cutWeight hA hZ
    exact (minRealCutBetween_eq_m_iff I I.isUpwardClosed_univ (by decide)
      hFpos (by norm_num)).mp hcut_eq
  have hpi_le : piStar I Finset.univ 3 (by decide) ≤ (9 / 2 : ℝ) := by
    let S : Finset (Fin 6) := {0, 1, 2, 4, 5}
    have hSup : IsUpwardClosedIn I Finset.univ S := by
      refine ⟨Finset.subset_univ S, fun u hu v _ huv => ?_⟩
      fin_cases u <;> fin_cases v <;> simp [S, I, example2Instance] at hu huv ⊢
    have hdiff : I.available Finset.univ \ S = {3} := by
      rw [hF0]; ext x; fin_cases x <;> simp [S]
    have hSmem : S ∈ candidateCuts I Finset.univ 3 :=
      mem_candidateCuts.mpr ⟨hSup, by rw [hdiff]; decide⟩
    have hle := piStar_le_cutRatio I Finset.univ (by decide) hSmem
    have hrat : cutRatio I Finset.univ 3 S = 9 / 2 := by
      rw [cutRatio_eq, I.subsetWeight_eq_sum, hdiff]
      simp [S, I, example2Instance]
      norm_num
    linarith
  exact ⟨le_antisymm hpi_le hpi_ge, hfeas, hval⟩

end Example2

end Papers.arxiv_2309_12031
