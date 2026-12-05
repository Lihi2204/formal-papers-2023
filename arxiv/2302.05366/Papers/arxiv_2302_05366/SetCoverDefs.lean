module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuval Emek, Yuval Gil, Maciej Pacut, Stefan
   Schmid, "Online Algorithms with Randomly Infused Advice", arXiv:2302.05366,
   https://arxiv.org/abs/2302.05366. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_05366.Model
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Online Set Cover Model, Fractional Algorithm (`lemma:fractional`), and `RandSC` + `O_{boost}`

This module provides the unweighted online set cover definitions for Section 5 (`sec:set-cover`,
`main.tex:755-813`) and Section 6.1 (`main.tex:823-893`) of `arXiv:2302.05366`:

1. **Online Set Cover game & laziness**: `SetCoverInstance`, `coveringSets`, `boughtCover`,
   `IsFeasibleCover`, `IsLazySetCoverRIA`, `setCoverGame`, `optCover`, and
   `setCoverGame_optCost_eq`.
2. **Independent Bernoulli subset selection (`indepSelectPMF`)**: exact marginal expectation,
   joint avoidance probability, and probability-1 inclusion lemmas.
3. **Stage 1 — Fractional set cover (`lemma:fractional`, `main.tex:773-778`)**: `fracStep`,
   `runFrac`, `fracSetCover_feasible`, and `fractional_set_cover_competitive` (`∑ x_S ≤
   2 * (Nat.log 2 d + 1) * OPT`), plus the adaptive trajectory version `replayFrac`.
4. **Stages 2–3 — `RandSC` + `O_{boost}` & Las Vegas completion**: `randSCAlg`, `oracleBoost`,
   `randSCLasVegasAlg`, and `oracleBoostLasVegas`.

The probabilistic feasibility and competitiveness theorems (`lemma:rand-sc`, `theorem:randsc`,
`intro-theorem:primal-dual`) are proved in `Papers.arxiv_2302_05366.SetCover`.
-/

open scoped ENNReal

public section

namespace Papers.arxiv_2302_05366

/-! ### Set cover instance, laziness, and request-answer game -/

section SetCoverGame

/-- An unweighted set cover instance over universe `U` and set-index type `I` (`main.tex:757`):
every element of `U` belongs to at least one set in the family. -/
@[ext]
structure SetCoverInstance (U I : Type) where
  /-- Maps each set index `i : I` to the finite subset `S_i ⊆ U` it covers. -/
  sets : I → Finset U
  /-- Full coverage of the universe (`S_1 ∪ ... ∪ S_m = U`). -/
  covers_all : ∀ e : U, ∃ i : I, e ∈ sets i

/-- Collection `F(e)` of set indices covering element `e` (`main.tex:757`). -/
@[expose]
def SetCoverInstance.coveringSets {U I : Type} [Fintype I] [DecidableEq U]
    (inst : SetCoverInstance U I) (e : U) : Finset I :=
  Finset.univ.filter (fun i => e ∈ inst.sets i)

/-- Membership in `inst.coveringSets e` is equivalent to `e ∈ inst.sets i`. -/
theorem SetCoverInstance.mem_coveringSets_iff {U I : Type} [Fintype I] [DecidableEq U]
    (inst : SetCoverInstance U I) {e : U} {i : I} :
    i ∈ inst.coveringSets e ↔ e ∈ inst.sets i := by
  simp [SetCoverInstance.coveringSets]

/-- Every element has a nonempty covering family `F(e)`. -/
theorem SetCoverInstance.coveringSets_nonempty {U I : Type} [Fintype I] [DecidableEq U]
    (inst : SetCoverInstance U I) (e : U) : (inst.coveringSets e).Nonempty := by
  obtain ⟨i, hi⟩ := inst.covers_all e
  exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩

/-- Element `e` is covered by the collection of selected sets `C`. -/
@[expose]
def SetCoverInstance.IsCovered {U I : Type}
    (inst : SetCoverInstance U I) (C : Finset I) (e : U) : Prop :=
  ∃ i ∈ C, e ∈ inst.sets i

instance {U I : Type} [DecidableEq U] (inst : SetCoverInstance U I) (C : Finset I) (e : U) :
    Decidable (inst.IsCovered C e) :=
  inferInstanceAs (Decidable (∃ i ∈ C, e ∈ inst.sets i))

/-- No element is covered by the empty cover `∅`. -/
theorem SetCoverInstance.not_isCovered_empty {U I : Type}
    (inst : SetCoverInstance U I) (e : U) : ¬ inst.IsCovered ∅ e := by
  rintro ⟨i, hi, _⟩
  exact Finset.notMem_empty i hi

/-- Cumulative union of sets bought across an answer list `ans`. -/
@[expose]
def boughtCover {I : Type} [DecidableEq I] (ans : List (Finset I)) : Finset I :=
  ans.foldr (· ∪ ·) ∅

/-- `boughtCover` of the empty answer list is `∅`. -/
theorem boughtCover_nil {I : Type} [DecidableEq I] :
    boughtCover ([] : List (Finset I)) = ∅ :=
  rfl

/-- `boughtCover` of `A :: as` is `A ∪ boughtCover as`. -/
theorem boughtCover_cons {I : Type} [DecidableEq I] (A : Finset I) (as : List (Finset I)) :
    boughtCover (A :: as) = A ∪ boughtCover as :=
  rfl

/-- `boughtCover` distributes over list append. -/
theorem boughtCover_append {I : Type} [DecidableEq I] (l₁ l₂ : List (Finset I)) :
    boughtCover (l₁ ++ l₂) = boughtCover l₁ ∪ boughtCover l₂ := by
  induction l₁ with
  | nil => simp [boughtCover]
  | cons A as ih =>
    change A ∪ boughtCover (as ++ l₂) = (A ∪ boughtCover as) ∪ boughtCover l₂
    rw [ih, Finset.union_assoc]

/-- `boughtCover` of a singleton answer `[A]` is `A`. -/
theorem boughtCover_singleton {I : Type} [DecidableEq I] (A : Finset I) :
    boughtCover [A] = A := by
  simp [boughtCover]

/-- A set collection `C` is a feasible cover for request sequence `σ` if it covers every element
appearing in `σ`. -/
@[expose]
def SetCoverInstance.IsFeasibleCover {U I : Type}
    (inst : SetCoverInstance U I) (σ : List U) (C : Finset I) : Prop :=
  ∀ e ∈ σ, inst.IsCovered C e

instance {U I : Type} [DecidableEq U] (inst : SetCoverInstance U I) (σ : List U) (C : Finset I) :
    Decidable (inst.IsFeasibleCover σ C) :=
  inferInstanceAs (Decidable (∀ e ∈ σ, inst.IsCovered C e))

/-- Any cover is feasible for the empty request sequence. -/
theorem SetCoverInstance.isFeasibleCover_nil {U I : Type}
    (inst : SetCoverInstance U I) (C : Finset I) : inst.IsFeasibleCover [] C := by
  intro _ h
  cases h

/-- Feasibility unfolds elementwise across `σ`. -/
theorem SetCoverInstance.isFeasibleCover_iff {U I : Type}
    (inst : SetCoverInstance U I) {σ : List U} {C : Finset I} :
    inst.IsFeasibleCover σ C ↔ ∀ e ∈ σ, inst.IsCovered C e :=
  Iff.rfl

/-- Maximum element degree `d = max_{e ∈ U} |F(e)|` of `inst`. -/
@[expose]
def SetCoverInstance.maxDeg {U I : Type} [Fintype U] [Fintype I] [DecidableEq U]
    (inst : SetCoverInstance U I) : ℕ :=
  Finset.univ.sup (fun e => (inst.coveringSets e).card)

/-- `inst.maxDeg ≤ d` iff every element has degree at most `d`. -/
theorem SetCoverInstance.maxDeg_le_iff {U I : Type} [Fintype U] [Fintype I] [DecidableEq U]
    (inst : SetCoverInstance U I) {d : ℕ} :
    inst.maxDeg ≤ d ↔ ∀ e : U, (inst.coveringSets e).card ≤ d := by
  simp [SetCoverInstance.maxDeg]

/-- Every element's degree is at most `inst.maxDeg`. -/
theorem SetCoverInstance.card_coveringSets_le_maxDeg {U I : Type} [Fintype U] [Fintype I]
    [DecidableEq U] (inst : SetCoverInstance U I) (e : U) :
    (inst.coveringSets e).card ≤ inst.maxDeg :=
  Finset.le_sup (f := fun x => (inst.coveringSets x).card) (Finset.mem_univ e)

/-- Online set cover as a request-answer minimization game (`main.tex:757`): each answer is a
`Finset I` of sets bought in that round; infeasible schedules have cost `⊤`, and feasible schedules
pay the number of distinct sets bought `(boughtCover ans).card`. -/
noncomputable abbrev setCoverGame {U I : Type} [DecidableEq I]
    (inst : SetCoverInstance U I) : RAGame where
  Req := U
  Ans := Finset I
  cost σ ans := by
    classical
    exact if ans.length = σ.length ∧ inst.IsFeasibleCover σ (boughtCover ans) then
      ((boughtCover ans).card : ℝ≥0∞)
    else
      ⊤

/-- On a feasible schedule of matching length, `setCoverGame` cost is `(boughtCover ans).card`. -/
theorem setCoverGame_cost_of_feasible {U I : Type} [DecidableEq I]
    (inst : SetCoverInstance U I) {σ : List U} {ans : List (Finset I)}
    (hlen : ans.length = σ.length) (hfeas : inst.IsFeasibleCover σ (boughtCover ans)) :
    (setCoverGame inst).cost σ ans = ((boughtCover ans).card : ℝ≥0∞) := by
  classical
  simp [hlen, hfeas]

/-- On an infeasible schedule, `setCoverGame` cost is `⊤`. -/
theorem setCoverGame_cost_of_not_feasible {U I : Type} [DecidableEq I]
    (inst : SetCoverInstance U I) {σ : List U} {ans : List (Finset I)}
    (hnot : ¬ inst.IsFeasibleCover σ (boughtCover ans)) :
    (setCoverGame inst).cost σ ans = ⊤ := by
  classical
  simp [hnot]

/-- Lower bound on `setCoverGame` cost: every schedule pays at least `(boughtCover ans).card`. -/
theorem card_boughtCover_le_setCoverGame_cost {U I : Type} [DecidableEq I]
    (inst : SetCoverInstance U I) (σ : List U) (ans : List (Finset I)) :
    ((boughtCover ans).card : ℝ≥0∞) ≤ (setCoverGame inst).cost σ ans := by
  classical
  dsimp only [setCoverGame]
  split_ifs
  · exact le_rfl
  · exact le_top

/-- A set cover RIA algorithm and oracle are lazy (`main.tex:762`, `main.tex:869`) if:
1. whenever the arriving element `e` is already covered by `boughtCover pastAns`, both output `∅`;
2. whenever `e` is uncovered, every supported answer buys only sets in `F(e)`. -/
@[expose]
def IsLazySetCoverRIA {U I : Type} [Fintype I] [DecidableEq U] [DecidableEq I]
    (inst : SetCoverInstance U I) (A : PMFRIAAlg U (Finset I))
    (O : PMFOracle U (Finset I)) : Prop :=
  ∀ pastReqs e futReqs pastAns,
    (inst.IsCovered (boughtCover pastAns) e →
      A.randStep pastReqs e pastAns = PMF.pure ∅ ∧
      O.oracleStep pastReqs e futReqs pastAns = PMF.pure ∅) ∧
    (¬ inst.IsCovered (boughtCover pastAns) e →
      (∀ S ∈ (A.randStep pastReqs e pastAns).support, S ⊆ inst.coveringSets e) ∧
      (∀ S ∈ (O.oracleStep pastReqs e futReqs pastAns).support, S ⊆ inst.coveringSets e))

/-- An optimal offline set cover `A* ⊆ I` minimizing cardinality among all feasible covers. -/
noncomputable def SetCoverInstance.optCover {U I : Type} [Fintype I]
    (inst : SetCoverInstance U I) (σ : List U) : Finset I := by
  classical
  exact (Finset.exists_min_image
    ((Finset.univ : Finset (Finset I)).filter (fun C => inst.IsFeasibleCover σ C))
    Finset.card
    ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun e _ => by
      obtain ⟨i, hi⟩ := inst.covers_all e
      exact ⟨i, Finset.mem_univ i, hi⟩⟩⟩).choose

/-- `inst.optCover σ` is feasible for `σ` and has minimal cardinality among all feasible covers. -/
theorem SetCoverInstance.optCover_spec {U I : Type} [Fintype I]
    (inst : SetCoverInstance U I) (σ : List U) :
    inst.IsFeasibleCover σ (inst.optCover σ) ∧
      ∀ C : Finset I, inst.IsFeasibleCover σ C → (inst.optCover σ).card ≤ C.card := by
  classical
  unfold optCover
  set feas := (Finset.univ : Finset (Finset I)).filter (fun C => inst.IsFeasibleCover σ C)
  have hne : feas.Nonempty := ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun e _ => by
    obtain ⟨i, hi⟩ := inst.covers_all e
    exact ⟨i, Finset.mem_univ i, hi⟩⟩⟩
  have hspec := (Finset.exists_min_image feas Finset.card hne).choose_spec
  refine ⟨(Finset.mem_filter.mp hspec.1).2, fun C hC => ?_⟩
  exact hspec.2 C (Finset.mem_filter.mpr ⟨Finset.mem_univ C, hC⟩)

/-- For the empty sequence, `optCover` is empty. -/
theorem SetCoverInstance.optCover_nil {U I : Type} [Fintype I]
    (inst : SetCoverInstance U I) : inst.optCover [] = ∅ := by
  have hle := (inst.optCover_spec []).2 ∅ (by simp [SetCoverInstance.IsFeasibleCover])
  exact Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hle)

/-- For any nonempty sequence `σ`, `1 ≤ (inst.optCover σ).card`. -/
theorem SetCoverInstance.one_le_card_optCover {U I : Type} [Fintype I]
    (inst : SetCoverInstance U I) {σ : List U} (hσ : σ ≠ []) :
    1 ≤ (inst.optCover σ).card := by
  obtain ⟨e, rs, rfl⟩ := List.exists_cons_of_ne_nil hσ
  obtain ⟨i, hiC, _⟩ := (inst.optCover_spec (e :: rs)).1 e List.mem_cons_self
  exact Finset.card_pos.mpr ⟨i, hiC⟩

/-- The offline optimum `(setCoverGame inst).optCost σ` equals `(inst.optCover σ).card`. -/
theorem setCoverGame_optCost_eq {U I : Type} [Fintype I] [DecidableEq I]
    (inst : SetCoverInstance U I) (σ : List U) :
    (setCoverGame inst).optCost σ = ((inst.optCover σ).card : ℝ≥0∞) := by
  apply le_antisymm
  · cases σ with
    | nil =>
      rw [inst.optCover_nil, Finset.card_empty, Nat.cast_zero]
      calc (setCoverGame inst).optCost []
          ≤ (setCoverGame inst).cost [] [] := RAGame.optCost_le _ rfl
        _ = 0 := by simp [SetCoverInstance.IsFeasibleCover, boughtCover]
    | cons e rs =>
      let ans : List (Finset I) := inst.optCover (e :: rs) :: List.replicate rs.length ∅
      have hlen : ans.length = (e :: rs).length := by simp [ans]
      have hcov : boughtCover ans = inst.optCover (e :: rs) := by
        have hrep : ∀ k, boughtCover (List.replicate k (∅ : Finset I)) = ∅ := by
          intro k; induction k with
          | zero => rfl
          | succ k ih =>
            change ∅ ∪ boughtCover (List.replicate k (∅ : Finset I)) = ∅
            rw [ih, Finset.union_empty]
        change inst.optCover (e :: rs) ∪ boughtCover (List.replicate rs.length ∅) = _
        rw [hrep, Finset.union_empty]
      have hfeas : inst.IsFeasibleCover (e :: rs) (boughtCover ans) := by
        rw [hcov]; exact (inst.optCover_spec (e :: rs)).1
      calc (setCoverGame inst).optCost (e :: rs)
          ≤ (setCoverGame inst).cost (e :: rs) ans := RAGame.optCost_le _ hlen
        _ = ((inst.optCover (e :: rs)).card : ℝ≥0∞) := by
            dsimp only [setCoverGame]
            simp only [hlen, hfeas, and_self, ↓reduceIte]
            rw [hcov]
  · refine RAGame.le_optCost _ fun ans hlen => ?_
    dsimp only [setCoverGame]
    by_cases hfeas : inst.IsFeasibleCover σ (boughtCover ans)
    · simp only [hlen, hfeas, and_self, ↓reduceIte]
      exact Nat.cast_le.mpr ((inst.optCover_spec σ).2 (boughtCover ans) hfeas)
    · simp only [hlen, hfeas, and_false, ↓reduceIte]
      exact le_top

end SetCoverGame

/-! ### Independent Bernoulli subset selection PMF -/

section IndepSelectPMF

private theorem sum_powerset_prod_eq_prod_add {I : Type} [DecidableEq I]
    (F : Finset I) (a b : I → ℝ≥0∞) :
    (∑ A ∈ F.powerset, (∏ i ∈ A, a i) * ∏ i ∈ F \ A, b i) = ∏ i ∈ F, (a i + b i) := by
  induction F using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · have h1 : (∑ A ∈ s.powerset, (∏ i ∈ A, a i) * ∏ i ∈ insert x s \ A, b i) =
          b x * ∑ A ∈ s.powerset, (∏ i ∈ A, a i) * ∏ i ∈ s \ A, b i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun A hA => ?_
        have hxA : x ∉ A := fun h => hx (Finset.mem_powerset.mp hA h)
        have hsd : insert x s \ A = insert x (s \ A) := by
          ext y
          simp only [Finset.mem_sdiff, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hy, hnot⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hy, hnot⟩
          · rintro (rfl | ⟨hy, hnot⟩)
            · exact ⟨Or.inl rfl, hxA⟩
            · exact ⟨Or.inr hy, hnot⟩
        rw [hsd, Finset.prod_insert (by simp [hx]), mul_left_comm]
      have h2 : (∑ A ∈ s.powerset.image (insert x), (∏ i ∈ A, a i) * ∏ i ∈ insert x s \ A, b i) =
          a x * ∑ A ∈ s.powerset, (∏ i ∈ A, a i) * ∏ i ∈ s \ A, b i := by
        rw [Finset.sum_image, Finset.mul_sum]
        · refine Finset.sum_congr rfl fun A hA => ?_
          have hxA : x ∉ A := fun h => hx (Finset.mem_powerset.mp hA h)
          have hsd : insert x s \ insert x A = s \ A := by
            ext y
            simp only [Finset.mem_sdiff, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | hy, hnot⟩
              · exact absurd (Or.inl rfl) hnot
              · exact ⟨hy, fun h => hnot (Or.inr h)⟩
            · rintro ⟨hy, hnot⟩
              refine ⟨Or.inr hy, ?_⟩
              rintro (rfl | h')
              · exact hx hy
              · exact hnot h'
          rw [hsd, Finset.prod_insert hxA, mul_assoc]
        · intro A₁ hA₁ A₂ hA₂ heq
          have hx1 : x ∉ A₁ := fun h => hx (Finset.mem_powerset.mp hA₁ h)
          have hx2 : x ∉ A₂ := fun h => hx (Finset.mem_powerset.mp hA₂ h)
          have := congrArg (fun t => t.erase x) heq
          simpa [Finset.erase_insert hx1, Finset.erase_insert hx2] using this
      rw [h1, h2, ← add_mul, add_comm (b x), ih, Finset.prod_insert hx]
    · rw [Finset.disjoint_left]
      intro A hA hA'
      rcases Finset.mem_image.mp hA' with ⟨B, _, rfl⟩
      exact hx (Finset.mem_powerset.mp hA (Finset.mem_insert_self x B))

/-- Probability distribution on `Finset I` that independently includes each `i ∈ F` with
probability `p i ∈ [0, 1]`. -/
noncomputable def indepSelectPMF {I : Type} [DecidableEq I] (F : Finset I) (p : I → ℝ)
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) : PMF (Finset I) :=
  ⟨fun A =>
      if A ⊆ F then
        (∏ i ∈ A, ENNReal.ofReal (p i)) * ∏ i ∈ F \ A, ENNReal.ofReal (1 - p i)
      else 0, by
    have htsum : (∑' A : Finset I,
        if A ⊆ F then
          (∏ i ∈ A, ENNReal.ofReal (p i)) * ∏ i ∈ F \ A, ENNReal.ofReal (1 - p i)
        else 0) = 1 := by
      rw [tsum_eq_sum (s := F.powerset) (fun A hA => by
        simp [Finset.mem_powerset] at hA; simp [hA])]
      calc (∑ A ∈ F.powerset,
              if A ⊆ F then
                (∏ i ∈ A, ENNReal.ofReal (p i)) * ∏ i ∈ F \ A, ENNReal.ofReal (1 - p i)
              else 0)
          = ∑ A ∈ F.powerset,
              (∏ i ∈ A, ENNReal.ofReal (p i)) * ∏ i ∈ F \ A, ENNReal.ofReal (1 - p i) :=
            Finset.sum_congr rfl fun A hA => by simp [Finset.mem_powerset.mp hA]
        _ = ∏ i ∈ F, (ENNReal.ofReal (p i) + ENNReal.ofReal (1 - p i)) :=
            sum_powerset_prod_eq_prod_add F _ _
        _ = ∏ _i ∈ F, (1 : ℝ≥0∞) := Finset.prod_congr rfl fun i _ => by
            rw [← ENNReal.ofReal_add (hp0 i) (sub_nonneg.mpr (hp1 i))]; norm_num
        _ = 1 := Finset.prod_const_one
    rw [← htsum]
    exact CompleteLattice.summable.hasSum⟩

/-- Pointwise probability mass of `indepSelectPMF`. -/
theorem indepSelectPMF_apply {I : Type} [DecidableEq I] (F : Finset I) (p : I → ℝ)
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) (A : Finset I) :
    indepSelectPMF F p hp0 hp1 A =
      if A ⊆ F then
        (∏ i ∈ A, ENNReal.ofReal (p i)) * ∏ i ∈ F \ A, ENNReal.ofReal (1 - p i)
      else 0 := by
  rfl

/-- Every subset in the support of `indepSelectPMF F p` is a subset of `F`. -/
theorem indepSelectPMF_support_subset {I : Type} [DecidableEq I] {F : Finset I} {p : I → ℝ}
    {hp0 : ∀ i, 0 ≤ p i} {hp1 : ∀ i, p i ≤ 1} {A : Finset I}
    (hA : A ∈ (indepSelectPMF F p hp0 hp1).support) : A ⊆ F := by
  by_contra hnot
  have h0 : indepSelectPMF F p hp0 hp1 A = 0 := by simp [indepSelectPMF_apply, hnot]
  exact (PMF.mem_support_iff _ _).mp hA h0

/-- Any element `i ∈ F` with `p i = 1` belongs to every subset in the support of
`indepSelectPMF F p`. -/
theorem mem_of_prob_one_indepSelectPMF {I : Type} [DecidableEq I] {F : Finset I} {p : I → ℝ}
    {hp0 : ∀ i, 0 ≤ p i} {hp1 : ∀ i, p i ≤ 1} {i : I} (hiF : i ∈ F) (hpi : p i = 1)
    {A : Finset I} (hA : A ∈ (indepSelectPMF F p hp0 hp1).support) : i ∈ A := by
  by_contra hiA
  have hsub := indepSelectPMF_support_subset hA
  have hisd : i ∈ F \ A := Finset.mem_sdiff.mpr ⟨hiF, hiA⟩
  have hprod0 : (∏ j ∈ F \ A, ENNReal.ofReal (1 - p j)) = 0 :=
    Finset.prod_eq_zero hisd (by simp [hpi])
  have h0 : indepSelectPMF F p hp0 hp1 A = 0 := by simp [indepSelectPMF_apply, hsub, hprod0]
  exact (PMF.mem_support_iff _ _).mp hA h0

/-- Marginal inclusion probability: `P[i ∈ A] = ENNReal.ofReal (p i)` for `i ∈ F`. -/
theorem tsum_indepSelectPMF_mem {I : Type} [DecidableEq I] (F : Finset I) (p : I → ℝ)
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) {i : I} (hiF : i ∈ F) :
    (∑' A, indepSelectPMF F p hp0 hp1 A * if i ∈ A then (1 : ℝ≥0∞) else 0) =
      ENNReal.ofReal (p i) := by
  rw [tsum_eq_sum (s := F.powerset) (fun A hA => by
    simp [Finset.mem_powerset] at hA; simp [indepSelectPMF_apply, hA])]
  have hFeq : F = insert i (F.erase i) := (Finset.insert_erase hiF).symm
  have hi_er : i ∉ F.erase i := Finset.notMem_erase i F
  conv_lhs => rw [hFeq, Finset.powerset_insert]
  rw [Finset.sum_union]
  · have hno : (∑ A ∈ (F.erase i).powerset,
        indepSelectPMF (insert i (F.erase i)) p hp0 hp1 A * if i ∈ A then 1 else 0) = 0 := by
      refine Finset.sum_eq_zero fun A hA => ?_
      have hiA : i ∉ A := fun h => hi_er (Finset.mem_powerset.mp hA h)
      simp [hiA]
    rw [hno, zero_add, Finset.sum_image]
    · calc (∑ B ∈ (F.erase i).powerset,
              indepSelectPMF (insert i (F.erase i)) p hp0 hp1 (insert i B) *
                if i ∈ insert i B then 1 else 0)
          = ∑ B ∈ (F.erase i).powerset,
              ENNReal.ofReal (p i) *
                ((∏ j ∈ B, ENNReal.ofReal (p j)) *
                  ∏ j ∈ F.erase i \ B, ENNReal.ofReal (1 - p j)) := by
            refine Finset.sum_congr rfl fun B hB => ?_
            have hiB : i ∉ B := fun h => hi_er (Finset.mem_powerset.mp hB h)
            have hsub : insert i B ⊆ insert i (F.erase i) :=
              Finset.insert_subset_insert i (Finset.mem_powerset.mp hB)
            have hsd : insert i (F.erase i) \ insert i B = F.erase i \ B := by
              ext y; simp only [Finset.mem_sdiff, Finset.mem_insert]
              constructor
              · rintro ⟨rfl | hy, hnot⟩
                · exact absurd (Or.inl rfl) hnot
                · exact ⟨hy, fun h => hnot (Or.inr h)⟩
              · rintro ⟨hy, hnot⟩
                refine ⟨Or.inr hy, ?_⟩
                rintro (rfl | h')
                · exact hi_er hy
                · exact hnot h'
            simp only [indepSelectPMF_apply, hsub, ↓reduceIte, Finset.mem_insert_self, mul_one,
              Finset.prod_insert hiB, hsd, mul_assoc]
        _ = ENNReal.ofReal (p i) * ∏ j ∈ F.erase i,
              (ENNReal.ofReal (p j) + ENNReal.ofReal (1 - p j)) := by
            rw [← Finset.mul_sum, sum_powerset_prod_eq_prod_add]
        _ = ENNReal.ofReal (p i) := by
            have h1 : (∏ j ∈ F.erase i, (ENNReal.ofReal (p j) + ENNReal.ofReal (1 - p j))) = 1 :=
              (Finset.prod_congr rfl fun j _ => by
                rw [← ENNReal.ofReal_add (hp0 j) (sub_nonneg.mpr (hp1 j))]; norm_num).trans
                Finset.prod_const_one
            rw [h1, mul_one]
    · intro B₁ hB₁ B₂ hB₂ heq
      have hi1 : i ∉ B₁ := fun h => hi_er (Finset.mem_powerset.mp hB₁ h)
      have hi2 : i ∉ B₂ := fun h => hi_er (Finset.mem_powerset.mp hB₂ h)
      have := congrArg (fun t => t.erase i) heq
      simpa [Finset.erase_insert hi1, Finset.erase_insert hi2] using this
  · rw [Finset.disjoint_left]
    intro A hA hA'
    rcases Finset.mem_image.mp hA' with ⟨B, _, rfl⟩
    exact hi_er (Finset.mem_powerset.mp hA (Finset.mem_insert_self i B))

/-- Expected cardinality of `A \ T` under `indepSelectPMF F p` equals `∑ i ∈ F \ T, p i`. -/
theorem tsum_indepSelectPMF_card_sdiff {I : Type} [DecidableEq I] (F T : Finset I) (p : I → ℝ)
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) :
    (∑' A, indepSelectPMF F p hp0 hp1 A * ((A \ T).card : ℝ≥0∞)) =
      ∑ i ∈ F \ T, ENNReal.ofReal (p i) := by
  rw [tsum_eq_sum (s := F.powerset) (fun A hA => by
    simp [Finset.mem_powerset] at hA; simp [indepSelectPMF_apply, hA])]
  have hcard : ∀ A ∈ F.powerset, ((A \ T).card : ℝ≥0∞) =
      ∑ i ∈ F \ T, if i ∈ A then (1 : ℝ≥0∞) else 0 := by
    intro A hA
    have hsub : A \ T ⊆ F \ T := Finset.sdiff_subset_sdiff (Finset.mem_powerset.mp hA) le_rfl
    have heq : A \ T = (F \ T).filter (fun i => i ∈ A) := by
      ext i; simp only [Finset.mem_sdiff, Finset.mem_filter]
      exact ⟨fun ⟨h1, h2⟩ => ⟨⟨Finset.mem_powerset.mp hA h1, h2⟩, h1⟩,
        fun ⟨⟨_, h2⟩, h1⟩ => ⟨h1, h2⟩⟩
    rw [heq, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp
  calc (∑ A ∈ F.powerset, indepSelectPMF F p hp0 hp1 A * ((A \ T).card : ℝ≥0∞))
      = ∑ A ∈ F.powerset, ∑ i ∈ F \ T,
          indepSelectPMF F p hp0 hp1 A * if i ∈ A then (1 : ℝ≥0∞) else 0 :=
        Finset.sum_congr rfl fun A hA => by rw [hcard A hA, Finset.mul_sum]
    _ = ∑ i ∈ F \ T, ∑ A ∈ F.powerset,
          indepSelectPMF F p hp0 hp1 A * if i ∈ A then (1 : ℝ≥0∞) else 0 := Finset.sum_comm
    _ = ∑ i ∈ F \ T, ENNReal.ofReal (p i) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have htsum := tsum_indepSelectPMF_mem F p hp0 hp1 (Finset.mem_sdiff.mp hi).1
        rw [tsum_eq_sum (s := F.powerset) (fun A hA => by
          simp [Finset.mem_powerset] at hA; simp [indepSelectPMF_apply, hA])] at htsum
        exact htsum

/-- Joint avoidance probability: `P[Disjoint A G] = ∏ i ∈ F ∩ G, (1 - p i)`. -/
theorem tsum_indepSelectPMF_disjoint {I : Type} [DecidableEq I] (F G : Finset I) (p : I → ℝ)
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) :
    (∑' A, indepSelectPMF F p hp0 hp1 A * if Disjoint A G then (1 : ℝ≥0∞) else 0) =
      ∏ i ∈ F ∩ G, ENNReal.ofReal (1 - p i) := by
  rw [tsum_eq_sum (s := (F \ G).powerset) (fun A hA => by
    by_cases hsub : A ⊆ F
    · have hnd : ¬ Disjoint A G := by
        intro hd
        apply hA
        rw [Finset.mem_powerset]
        intro x hx
        exact Finset.mem_sdiff.mpr ⟨hsub hx, Finset.disjoint_left.mp hd hx⟩
      simp [hnd]
    · simp [indepSelectPMF_apply, hsub])]
  calc (∑ A ∈ (F \ G).powerset,
          indepSelectPMF F p hp0 hp1 A * if Disjoint A G then (1 : ℝ≥0∞) else 0)
      = (∏ i ∈ F ∩ G, ENNReal.ofReal (1 - p i)) *
          ∑ A ∈ (F \ G).powerset,
            (∏ i ∈ A, ENNReal.ofReal (p i)) *
              ∏ i ∈ (F \ G) \ A, ENNReal.ofReal (1 - p i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun A hA => ?_
        have hsub_sdiff : A ⊆ F \ G := Finset.mem_powerset.mp hA
        have hsub : A ⊆ F := hsub_sdiff.trans Finset.sdiff_subset
        have hdisj : Disjoint A G :=
          Finset.disjoint_left.mpr fun x hx => (Finset.mem_sdiff.mp (hsub_sdiff hx)).2
        have hpart : F \ A = (F ∩ G) ∪ ((F \ G) \ A) := by
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]
          by_cases hxG : x ∈ G
          · constructor
            · rintro ⟨hxF, _⟩; exact Or.inl ⟨hxF, hxG⟩
            · rintro (⟨hxF, _⟩ | ⟨⟨_, h⟩, _⟩)
              · exact ⟨hxF, fun hxA => Finset.disjoint_left.mp hdisj hxA hxG⟩
              · exact absurd hxG h
          · constructor
            · rintro ⟨hxF, hxA⟩; exact Or.inr ⟨⟨hxF, hxG⟩, hxA⟩
            · rintro (⟨_, h⟩ | ⟨⟨hxF, _⟩, hxA⟩)
              · exact absurd h hxG
              · exact ⟨hxF, hxA⟩
        have hdisj_part : Disjoint (F ∩ G) ((F \ G) \ A) := by
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx2).1).2 (Finset.mem_inter.mp hx1).2
        simp only [indepSelectPMF_apply, hsub, ↓reduceIte, hdisj, mul_one, hpart,
          Finset.prod_union hdisj_part]
        ring
    _ = (∏ i ∈ F ∩ G, ENNReal.ofReal (1 - p i)) *
          ∏ i ∈ F \ G, (ENNReal.ofReal (p i) + ENNReal.ofReal (1 - p i)) := by
        rw [sum_powerset_prod_eq_prod_add]
    _ = ∏ i ∈ F ∩ G, ENNReal.ofReal (1 - p i) := by
        have h1 : (∏ i ∈ F \ G, (ENNReal.ofReal (p i) + ENNReal.ofReal (1 - p i))) = 1 :=
          (Finset.prod_congr rfl fun i _ => by
            rw [← ENNReal.ofReal_add (hp0 i) (sub_nonneg.mpr (hp1 i))]; norm_num).trans
            Finset.prod_const_one
        rw [h1, mul_one]

end IndepSelectPMF

/-! ### Stage 1: Fractional set cover algorithm (`lemma:fractional`, `main.tex:773-778`) -/

section FractionalSetCover

variable {U I : Type} [Fintype I] [DecidableEq U] [DecidableEq I]

/-- Single fractional update step (`main.tex:773`): if `∑_{S ∈ F(e)} x_S < 1`, replaces `x_S` by
`2 * x_S + 1 / |F(e)|` for every `S ∈ F(e)`. -/
@[expose]
noncomputable def fracStep (inst : SetCoverInstance U I) (x : I → ℝ) (e : U) : I → ℝ :=
  if (∑ i ∈ inst.coveringSets e, x i) < 1 then
    fun i =>
      if i ∈ inst.coveringSets e then
        2 * x i + 1 / ((inst.coveringSets e).card : ℝ)
      else x i
  else x

/-- When `e` is already fractionally covered (`1 ≤ ∑_{i ∈ F(e)} x i`), `fracStep` is the
identity. -/
theorem fracStep_of_ge_one (inst : SetCoverInstance U I) {x : I → ℝ} {e : U}
    (hge : 1 ≤ ∑ i ∈ inst.coveringSets e, x i) : fracStep inst x e = x := by
  simp [fracStep, not_lt.mpr hge]

/-- When `∑_{i ∈ F(e)} x i < 1`, `fracStep` increments each `i ∈ F(e)` by `x i + 1 / |F(e)|`. -/
theorem fracStep_sub_of_lt_one (inst : SetCoverInstance U I) {x : I → ℝ} {e : U}
    (hlt : (∑ i ∈ inst.coveringSets e, x i) < 1) (i : I) :
    fracStep inst x e i - x i =
      if i ∈ inst.coveringSets e then x i + 1 / ((inst.coveringSets e).card : ℝ) else 0 := by
  unfold fracStep
  simp only [hlt, ↓reduceIte]
  split_ifs <;> ring

/-- Full fractional set cover run starting from `x = 0`. -/
@[expose]
noncomputable def runFrac (inst : SetCoverInstance U I) (σ : List U) : I → ℝ :=
  σ.foldl (fracStep inst) (fun _ => 0)

/-- Adaptive fractional trajectory replayed inside `RandSC` (`main.tex:783`): performs a fractional
update on `e` iff `e` is uncovered by both the current integral cover `C` and the current
fractional solution `x`. -/
@[expose]
noncomputable def replayFracGo (inst : SetCoverInstance U I) (C : Finset I) (x : I → ℝ) :
    List U → List (Finset I) → I → ℝ
  | [], _ => x
  | _, [] => x
  | e :: es, A :: as =>
      let x' := if inst.IsCovered C e then x else fracStep inst x e
      replayFracGo inst (C ∪ A) x' es as

/-- `replayFracGo` unfolds one step on nonempty request and answer lists. -/
theorem replayFracGo_cons (inst : SetCoverInstance U I) (C : Finset I) (x : I → ℝ)
    (e : U) (es : List U) (A : Finset I) (as : List (Finset I)) :
    replayFracGo inst C x (e :: es) (A :: as) =
      replayFracGo inst (C ∪ A) (if inst.IsCovered C e then x else fracStep inst x e) es as :=
  rfl

/-- Replays the adaptive fractional solution of `RandSC` along `(pastReqs, pastAns)`. -/
@[expose]
noncomputable def replayFrac (inst : SetCoverInstance U I) (pastReqs : List U)
    (pastAns : List (Finset I)) : I → ℝ :=
  replayFracGo inst ∅ (fun _ => 0) pastReqs pastAns

/-- `replayFrac` equals `replayFracGo` starting from `∅` and `0`. -/
theorem replayFrac_eq_replayFracGo (inst : SetCoverInstance U I) (pastReqs : List U)
    (pastAns : List (Finset I)) :
    replayFrac inst pastReqs pastAns = replayFracGo inst ∅ (fun _ => 0) pastReqs pastAns :=
  rfl

/-- `replayFrac` on empty histories is the zero vector. -/
theorem replayFrac_nil (inst : SetCoverInstance U I) :
    replayFrac inst [] [] = fun _ => 0 :=
  rfl

/-- Appending one round `(e, A)` to `replayFrac` advances it by one conditional `fracStep`. -/
theorem replayFrac_append_singleton (inst : SetCoverInstance U I)
    (pastReqs : List U) (pastAns : List (Finset I)) (hlen : pastAns.length = pastReqs.length)
    (e : U) (A : Finset I) :
    replayFrac inst (pastReqs ++ [e]) (pastAns ++ [A]) =
      if inst.IsCovered (boughtCover pastAns) e then
        replayFrac inst pastReqs pastAns
      else
        fracStep inst (replayFrac inst pastReqs pastAns) e := by
  have hgo : ∀ (l₁ : List U) (l₂ : List (Finset I)) (C : Finset I) (x : I → ℝ),
      l₂.length = l₁.length →
      replayFracGo inst C x (l₁ ++ [e]) (l₂ ++ [A]) =
        if inst.IsCovered (C ∪ boughtCover l₂) e then
          replayFracGo inst C x l₁ l₂
        else
          fracStep inst (replayFracGo inst C x l₁ l₂) e := by
    intro l₁
    induction l₁ with
    | nil =>
      intro l₂ C x h
      cases l₂ with
      | nil => simp [replayFracGo, boughtCover]
      | cons _ _ => simp at h
    | cons r rs ih =>
      intro l₂ C x h
      cases l₂ with
      | nil => simp at h
      | cons B bs =>
        simp only [List.length_cons, Nat.succ.injEq] at h
        simp only [List.cons_append, replayFracGo]
        have hrec := ih bs (C ∪ B)
          (if inst.IsCovered C r then x else fracStep inst x r) h
        have hun : C ∪ boughtCover (B :: bs) = C ∪ B ∪ boughtCover bs := by
          change C ∪ (B ∪ boughtCover bs) = _
          exact (Finset.union_assoc C B _).symm
        rw [hun]
        convert hrec using 2
  simpa [replayFrac] using hgo pastReqs pastAns ∅ (fun _ => 0) hlen

/-- `fracStep` preserves non-negativity and never decreases any coordinate. -/
theorem fracStep_nonneg_and_le (inst : SetCoverInstance U I) {x : I → ℝ}
    (hx : ∀ i, 0 ≤ x i) (e : U) (i : I) :
    0 ≤ fracStep inst x e i ∧ x i ≤ fracStep inst x e i := by
  unfold fracStep
  by_cases hlt : (∑ j ∈ inst.coveringSets e, x j) < 1
  · simp only [hlt, ↓reduceIte]
    by_cases hi : i ∈ inst.coveringSets e
    · simp only [hi, ↓reduceIte]
      have hpos : (0 : ℝ) ≤ 1 / ((inst.coveringSets e).card : ℝ) := by positivity
      exact ⟨by linarith [hx i], by linarith [hx i]⟩
    · simp only [hi, ↓reduceIte]
      exact ⟨hx i, le_rfl⟩
  · simp only [hlt, ↓reduceIte]
    exact ⟨hx i, le_rfl⟩

/-- After `fracStep inst x e`, element `e` is fractionally covered (`∑_{i ∈ F(e)} x' i ≥ 1`). -/
theorem one_le_sum_fracStep (inst : SetCoverInstance U I) {x : I → ℝ}
    (hx : ∀ i, 0 ≤ x i) (e : U) :
    1 ≤ ∑ i ∈ inst.coveringSets e, fracStep inst x e i := by
  unfold fracStep
  split_ifs with hlt
  · have hcard_pos : (0 : ℝ) < ((inst.coveringSets e).card : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr (inst.coveringSets_nonempty e))
    have hsum : (∑ i ∈ inst.coveringSets e,
        if i ∈ inst.coveringSets e then 2 * x i + 1 / ((inst.coveringSets e).card : ℝ) else x i) =
        2 * (∑ i ∈ inst.coveringSets e, x i) + 1 := by
      calc (∑ i ∈ inst.coveringSets e,
              if i ∈ inst.coveringSets e then
                2 * x i + 1 / ((inst.coveringSets e).card : ℝ)
              else x i)
          = ∑ i ∈ inst.coveringSets e, (2 * x i + 1 / ((inst.coveringSets e).card : ℝ)) :=
            Finset.sum_congr rfl fun i hi => by simp [hi]
        _ = (∑ i ∈ inst.coveringSets e, 2 * x i) +
              ∑ _i ∈ inst.coveringSets e, (1 / ((inst.coveringSets e).card : ℝ)) :=
            Finset.sum_add_distrib
        _ = 2 * (∑ i ∈ inst.coveringSets e, x i) +
              ((inst.coveringSets e).card : ℝ) * (1 / ((inst.coveringSets e).card : ℝ)) := by
            rw [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
        _ = 2 * (∑ i ∈ inst.coveringSets e, x i) + 1 := by
            rw [mul_one_div_cancel (ne_of_gt hcard_pos)]
    rw [hsum]
    have hnn : 0 ≤ ∑ i ∈ inst.coveringSets e, x i := Finset.sum_nonneg fun i _ => hx i
    linarith
  · exact le_of_not_gt hlt

/-- `runFrac` produces a feasible fractional cover for every element in `σ`. -/
theorem fracSetCover_feasible (inst : SetCoverInstance U I) (σ : List U) :
    (∀ i, 0 ≤ runFrac inst σ i) ∧
      ∀ e ∈ σ, 1 ≤ ∑ i ∈ inst.coveringSets e, runFrac inst σ i := by
  have hfold : ∀ (l : List U) (x : I → ℝ), (∀ i, 0 ≤ x i) →
      (∀ i, 0 ≤ l.foldl (fracStep inst) x i) ∧
      (∀ i, x i ≤ l.foldl (fracStep inst) x i) ∧
      (∀ e ∈ l, 1 ≤ ∑ i ∈ inst.coveringSets e, l.foldl (fracStep inst) x i) := by
    intro l
    induction l with
    | nil => intro x hx; exact ⟨hx, fun _ => le_rfl, fun _ h => by simp at h⟩
    | cons r rs ih =>
      intro x hx
      have hstep : ∀ i, 0 ≤ fracStep inst x r i := fun i => (fracStep_nonneg_and_le inst hx r i).1
      obtain ⟨hnn, hle, hcov⟩ := ih (fracStep inst x r) hstep
      refine ⟨hnn, fun i => (fracStep_nonneg_and_le inst hx r i).2.trans (hle i), fun e he => ?_⟩
      rcases List.mem_cons.mp he with rfl | hrs
      · exact (one_le_sum_fracStep inst hx e).trans
          (Finset.sum_le_sum fun i _ => hle i)
      · exact hcov e hrs
  obtain ⟨hnn, _, hcov⟩ := hfold σ (fun _ => 0) (fun _ => le_rfl)
  exact ⟨hnn, hcov⟩

/-- Core potential invariant for `fracStep` (shared by both `runFrac` and `replayFrac`):
any sequence of `fracStep` updates (possibly skipping arbitrary elements) on elements covered by
`A*` with degrees `≤ d` keeps `∑ x_i ≤ 2 * (Nat.log 2 d + 1) * |A*|`. -/
theorem fracStep_invariant (inst : SetCoverInstance U I) {Astar : Finset I} {d : ℕ}
    (hd : 1 ≤ d) {x : I → ℝ} {cnt : I → ℕ}
    (hx : ∀ i, 0 ≤ x i)
    (hpow : ∀ i ∈ Astar, ((2 ^ cnt i - 1 : ℕ) : ℝ) / (d : ℝ) ≤ x i)
    (hsum : (∑ i : I, x i) ≤ 2 * ∑ i ∈ Astar, (cnt i : ℝ))
    (hcnt : ∀ i ∈ Astar, cnt i ≤ Nat.log 2 d + 1)
    {e : U} (hdeg : (inst.coveringSets e).card ≤ d) (hcov : inst.IsCovered Astar e) :
    ∃ cnt' : I → ℕ,
      (∀ i, 0 ≤ fracStep inst x e i) ∧
      (∀ i ∈ Astar, ((2 ^ cnt' i - 1 : ℕ) : ℝ) / (d : ℝ) ≤ fracStep inst x e i) ∧
      (∑ i : I, fracStep inst x e i) ≤ 2 * ∑ i ∈ Astar, (cnt' i : ℝ) ∧
      (∀ i ∈ Astar, cnt' i ≤ Nat.log 2 d + 1) := by
  by_cases hlt : (∑ i ∈ inst.coveringSets e, x i) < 1
  · refine ⟨fun i => if i ∈ inst.coveringSets e then cnt i + 1 else cnt i, ?_, ?_, ?_, ?_⟩
    · exact fun i => (fracStep_nonneg_and_le inst hx e i).1
    · intro i hiA
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
      have hcard_pos : (0 : ℝ) < ((inst.coveringSets e).card : ℝ) :=
        Nat.cast_pos.mpr (Finset.card_pos.mpr (inst.coveringSets_nonempty e))
      have hinv : 1 / (d : ℝ) ≤ 1 / ((inst.coveringSets e).card : ℝ) :=
        one_div_le_one_div_of_le hcard_pos (Nat.cast_le.mpr hdeg)
      unfold fracStep
      simp only [hlt, ↓reduceIte]
      split_ifs with hiF
      · have h1 : 1 ≤ 2 ^ cnt i := Nat.one_le_two_pow
        have h2 : ((2 ^ (cnt i + 1) - 1 : ℕ) : ℝ) = 2 * ((2 ^ cnt i - 1 : ℕ) : ℝ) + 1 := by
          have hnat : 2 ^ (cnt i + 1) - 1 = 2 * (2 ^ cnt i - 1) + 1 := by
            rw [pow_succ]; omega
          exact_mod_cast hnat
        calc ((2 ^ (cnt i + 1) - 1 : ℕ) : ℝ) / (d : ℝ)
            = 2 * (((2 ^ cnt i - 1 : ℕ) : ℝ) / (d : ℝ)) + 1 / (d : ℝ) := by rw [h2]; ring
          _ ≤ 2 * x i + 1 / ((inst.coveringSets e).card : ℝ) :=
              add_le_add (mul_le_mul_of_nonneg_left (hpow i hiA) (by norm_num)) hinv
      · exact hpow i hiA
    · have hcard_pos : (0 : ℝ) < ((inst.coveringSets e).card : ℝ) :=
        Nat.cast_pos.mpr (Finset.card_pos.mpr (inst.coveringSets_nonempty e))
      have hsum_inc : (∑ i : I, fracStep inst x e i) =
          (∑ i : I, x i) + (∑ i ∈ inst.coveringSets e, x i) + 1 := by
        have hdiff : ∀ i : I, fracStep inst x e i =
            x i + if i ∈ inst.coveringSets e then x i + 1 / ((inst.coveringSets e).card : ℝ)
              else 0 := by
          intro i; unfold fracStep; simp only [hlt, ↓reduceIte]; split_ifs <;> ring
        simp_rw [hdiff, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter,
          Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
          mul_one_div_cancel (ne_of_gt hcard_pos), add_assoc]
      obtain ⟨iStar, hiStarA, hiStarE⟩ := hcov
      have hiStarF : iStar ∈ inst.coveringSets e :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ iStar, hiStarE⟩
      have hcnt_inc : (∑ i ∈ Astar, (cnt i : ℝ)) + 1 ≤
          ∑ i ∈ Astar, ((if i ∈ inst.coveringSets e then cnt i + 1 else cnt i : ℕ) : ℝ) := by
        have hterm : ∀ i ∈ Astar,
            ((cnt i : ℝ) + if i = iStar then 1 else 0) ≤
              ((if i ∈ inst.coveringSets e then cnt i + 1 else cnt i : ℕ) : ℝ) := by
          intro i _
          by_cases h1 : i = iStar
          · subst h1; simp [hiStarF]
          · simp only [h1, ↓reduceIte, add_zero]
            split_ifs <;> push_cast <;> linarith
        have hsum_ind := Finset.sum_le_sum hterm
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Astar iStar] at hsum_ind
        simpa [hiStarA] using hsum_ind
      linarith
    · intro i hiA
      dsimp only
      split_ifs with hiF
      · have hxi_le : x i ≤ ∑ j ∈ inst.coveringSets e, x j :=
          Finset.single_le_sum (fun j _ => hx j) hiF
        have hxi_lt : x i < 1 := lt_of_le_of_lt hxi_le hlt
        have hpow_lt : ((2 ^ cnt i - 1 : ℕ) : ℝ) / (d : ℝ) < 1 :=
          lt_of_le_of_lt (hpow i hiA) hxi_lt
        have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
        have hmul_lt : ((2 ^ cnt i - 1 : ℕ) : ℝ) < (d : ℝ) := (div_lt_one hd_pos).mp hpow_lt
        have hnat_lt : 2 ^ cnt i - 1 < d := by exact_mod_cast hmul_lt
        have hle_d : 2 ^ cnt i ≤ d := by
          have := Nat.one_le_two_pow (n := cnt i)
          omega
        have hlog : cnt i ≤ Nat.log 2 d :=
          (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr hle_d
        omega
      · exact hcnt i hiA
  · refine ⟨cnt, fun i => (fracStep_nonneg_and_le inst hx e i).1, ?_, ?_, hcnt⟩
    · intro i hiA; unfold fracStep; simp only [hlt, ↓reduceIte]; exact hpow i hiA
    · unfold fracStep; simp only [hlt, ↓reduceIte]; exact hsum

/-- **Lemma `lemma:fractional` (`main.tex:776-778`)**:
The fractional set cover algorithm (`runFrac`) is `2 * (Nat.log 2 d + 1)`-competitive
(`O(log d)`-competitive) against any feasible offline cover `A*` of `σ`, where `d` upper-bounds
the maximum element degree along `σ`. -/
theorem fractional_set_cover_competitive (inst : SetCoverInstance U I) (σ : List U)
    {Astar : Finset I} (hfeas : inst.IsFeasibleCover σ Astar)
    {d : ℕ} (hd : 1 ≤ d) (hdeg : ∀ e ∈ σ, (inst.coveringSets e).card ≤ d) :
    (∑ i : I, runFrac inst σ i) ≤ 2 * ((Nat.log 2 d + 1 : ℕ) : ℝ) * (Astar.card : ℝ) := by
  have hfold : ∀ (l : List U) (x : I → ℝ) (cnt : I → ℕ),
      (∀ e ∈ l, (inst.coveringSets e).card ≤ d) →
      (∀ e ∈ l, inst.IsCovered Astar e) →
      (∀ i, 0 ≤ x i) →
      (∀ i ∈ Astar, ((2 ^ cnt i - 1 : ℕ) : ℝ) / (d : ℝ) ≤ x i) →
      (∑ i : I, x i) ≤ 2 * ∑ i ∈ Astar, (cnt i : ℝ) →
      (∀ i ∈ Astar, cnt i ≤ Nat.log 2 d + 1) →
      (∑ i : I, l.foldl (fracStep inst) x i) ≤
        2 * ((Nat.log 2 d + 1 : ℕ) : ℝ) * (Astar.card : ℝ) := by
    intro l
    induction l with
    | nil =>
      intro x cnt _ _ _ _ hsum hcnt
      calc (∑ i : I, x i)
          ≤ 2 * ∑ i ∈ Astar, (cnt i : ℝ) := hsum
        _ ≤ 2 * ∑ _i ∈ Astar, ((Nat.log 2 d + 1 : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun i hi => Nat.cast_le.mpr (hcnt i hi)) (by norm_num)
        _ = 2 * ((Nat.log 2 d + 1 : ℕ) : ℝ) * (Astar.card : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
    | cons e es ih =>
      intro x cnt hdegl hcovl hx hpow hsum hcnt
      obtain ⟨cnt', hx', hpow', hsum', hcnt'⟩ :=
        fracStep_invariant inst hd hx hpow hsum hcnt
          (hdegl e List.mem_cons_self) (hcovl e List.mem_cons_self)
      exact ih (fracStep inst x e) cnt'
        (fun r hr => hdegl r (List.mem_cons_of_mem e hr))
        (fun r hr => hcovl r (List.mem_cons_of_mem e hr))
        hx' hpow' hsum' hcnt'
  exact hfold σ (fun _ => 0) (fun _ => 0) hdeg hfeas
    (fun _ => le_rfl) (fun _ _ => by simp) (by simp) (fun _ _ => Nat.zero_le _)

/-- Deterministic fractional budget bound along ANY adaptive `RandSC` trajectory `(σ, ans)`:
`∑ i, replayFrac inst σ ans i ≤ 2 * (Nat.log 2 d + 1) * |A*|`. -/
theorem replayFrac_sum_le (inst : SetCoverInstance U I) (σ : List U) (ans : List (Finset I))
    {Astar : Finset I} (hfeas : inst.IsFeasibleCover σ Astar)
    {d : ℕ} (hd : 1 ≤ d) (hdeg : ∀ e ∈ σ, (inst.coveringSets e).card ≤ d) :
    (∀ i, 0 ≤ replayFrac inst σ ans i) ∧
      (∑ i : I, replayFrac inst σ ans i) ≤
        2 * ((Nat.log 2 d + 1 : ℕ) : ℝ) * (Astar.card : ℝ) := by
  classical
  have hgo : ∀ (l₁ : List U) (l₂ : List (Finset I)) (C : Finset I) (x : I → ℝ) (cnt : I → ℕ),
      (∀ e ∈ l₁, (inst.coveringSets e).card ≤ d) →
      (∀ e ∈ l₁, inst.IsCovered Astar e) →
      (∀ i, 0 ≤ x i) →
      (∀ i ∈ Astar, ((2 ^ cnt i - 1 : ℕ) : ℝ) / (d : ℝ) ≤ x i) →
      (∑ i : I, x i) ≤ 2 * ∑ i ∈ Astar, (cnt i : ℝ) →
      (∀ i ∈ Astar, cnt i ≤ Nat.log 2 d + 1) →
      (∀ i, 0 ≤ replayFracGo inst C x l₁ l₂ i) ∧
        (∑ i : I, replayFracGo inst C x l₁ l₂ i) ≤
          2 * ((Nat.log 2 d + 1 : ℕ) : ℝ) * (Astar.card : ℝ) := by
    intro l₁
    induction l₁ with
    | nil =>
      intro l₂ C x cnt _ _ hx _ hsum hcnt
      refine ⟨hx, ?_⟩
      calc (∑ i : I, x i)
          ≤ 2 * ∑ i ∈ Astar, (cnt i : ℝ) := hsum
        _ ≤ 2 * ∑ _i ∈ Astar, ((Nat.log 2 d + 1 : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun i hi => Nat.cast_le.mpr (hcnt i hi)) (by norm_num)
        _ = 2 * ((Nat.log 2 d + 1 : ℕ) : ℝ) * (Astar.card : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
    | cons e es ih =>
      intro l₂ C x cnt hdegl hcovl hx hpow hsum hcnt
      cases l₂ with
      | nil =>
        refine ⟨hx, ?_⟩
        calc (∑ i : I, x i)
            ≤ 2 * ∑ i ∈ Astar, (cnt i : ℝ) := hsum
          _ ≤ 2 * ∑ _i ∈ Astar, ((Nat.log 2 d + 1 : ℕ) : ℝ) :=
              mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum fun i hi => Nat.cast_le.mpr (hcnt i hi)) (by norm_num)
          _ = 2 * ((Nat.log 2 d + 1 : ℕ) : ℝ) * (Astar.card : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul]; ring
      | cons A as =>
        simp only [replayFracGo]
        split_ifs with hc
        · exact ih as (C ∪ A) x cnt
            (fun r hr => hdegl r (List.mem_cons_of_mem e hr))
            (fun r hr => hcovl r (List.mem_cons_of_mem e hr))
            hx hpow hsum hcnt
        · obtain ⟨cnt', hx', hpow', hsum', hcnt'⟩ :=
            fracStep_invariant inst hd hx hpow hsum hcnt
              (hdegl e List.mem_cons_self) (hcovl e List.mem_cons_self)
          exact ih as (C ∪ A) (fracStep inst x e) cnt'
            (fun r hr => hdegl r (List.mem_cons_of_mem e hr))
            (fun r hr => hcovl r (List.mem_cons_of_mem e hr))
            hx' hpow' hsum' hcnt'
  exact hgo σ ans ∅ (fun _ => 0) (fun _ => 0) hdeg hfeas
    (fun _ => le_rfl) (fun _ _ => by simp) (by simp) (fun _ _ => Nat.zero_le _)

end FractionalSetCover

/-! ### Stages 2–3: `RandSC`, `O_{boost}`, and Las Vegas completion -/

section RandSCDefs

variable {U I : Type} [Fintype U] [Fintype I] [DecidableEq U] [DecidableEq I]

/-- Rounding selection probability `p_S = min 1 (max 0 (c * log n * (x_S + 1 / |F(e)|)))`
(`main.tex:783`). -/
@[expose]
noncomputable def randSCProb (inst : SetCoverInstance U I) (c : ℝ) (x : I → ℝ) (e : U)
    (i : I) : ℝ :=
  min 1 (max 0 (c * Real.log (Fintype.card U) * (x i + 1 / ((inst.coveringSets e).card : ℝ))))

omit [DecidableEq I] in
/-- `randSCProb` always lies in `[0, 1]`. -/
theorem randSCProb_mem_Icc (inst : SetCoverInstance U I) (c : ℝ) (x : I → ℝ) (e : U) (i : I) :
    0 ≤ randSCProb inst c x e i ∧ randSCProb inst c x e i ≤ 1 := by
  unfold randSCProb
  exact ⟨le_min zero_le_one (le_max_left 0 _), min_le_left _ _⟩

omit [DecidableEq I] in
/-- `randSCProb` is bounded above by the unclamped linear term whenever that term is
non-negative. -/
theorem randSCProb_le_of_nonneg (inst : SetCoverInstance U I) {c : ℝ} {x : I → ℝ} {e : U} {i : I}
    (hnn : 0 ≤ c * Real.log (Fintype.card U) * (x i + 1 / ((inst.coveringSets e).card : ℝ))) :
    randSCProb inst c x e i ≤
      c * Real.log (Fintype.card U) * (x i + 1 / ((inst.coveringSets e).card : ℝ)) := by
  unfold randSCProb
  exact (min_le_right _ _).trans (le_of_eq (max_eq_right hnn))

/-- Boosted selection probability used by `O_{boost}` (`main.tex:799`): `1` for `S ∈ A*`, and
`randSCProb` for `S ∉ A*`. -/
@[expose]
noncomputable def boostProb (inst : SetCoverInstance U I) (c : ℝ) (x : I → ℝ) (e : U)
    (Astar : Finset I) (i : I) : ℝ :=
  if i ∈ Astar then 1 else randSCProb inst c x e i

/-- `boostProb` equals `1` on sets in `Astar`. -/
theorem boostProb_of_mem (inst : SetCoverInstance U I) (c : ℝ) (x : I → ℝ) (e : U)
    {Astar : Finset I} {i : I} (hi : i ∈ Astar) :
    boostProb inst c x e Astar i = 1 := by
  simp [boostProb, hi]

/-- `boostProb` equals `randSCProb` outside `Astar`. -/
theorem boostProb_of_notMem (inst : SetCoverInstance U I) (c : ℝ) (x : I → ℝ) (e : U)
    {Astar : Finset I} {i : I} (hi : i ∉ Astar) :
    boostProb inst c x e Astar i = randSCProb inst c x e i := by
  simp [boostProb, hi]

/-- `boostProb` dominates `randSCProb` everywhere. -/
theorem randSCProb_le_boostProb (inst : SetCoverInstance U I) (c : ℝ) (x : I → ℝ) (e : U)
    (Astar : Finset I) (i : I) :
    randSCProb inst c x e i ≤ boostProb inst c x e Astar i := by
  unfold boostProb
  split_ifs
  · exact (randSCProb_mem_Icc inst c x e i).2
  · exact le_rfl

/-- `boostProb` always lies in `[0, 1]`. -/
theorem boostProb_mem_Icc (inst : SetCoverInstance U I) (c : ℝ) (x : I → ℝ) (e : U)
    (Astar : Finset I) (i : I) :
    0 ≤ boostProb inst c x e Astar i ∧ boostProb inst c x e Astar i ≤ 1 := by
  unfold boostProb
  split_ifs
  · exact ⟨zero_le_one, le_rfl⟩
  · exact randSCProb_mem_Icc inst c x e i

/-- Monte Carlo `RandSC` algorithm (`main.tex:783-786`) as a randomness-oblivious `PMFRIAAlg`. -/
@[expose]
noncomputable def randSCAlg (inst : SetCoverInstance U I) (c : ℝ) : PMFRIAAlg U (Finset I) where
  randStep pastReqs e pastAns := by
    classical
    let C := boughtCover pastAns
    let x := replayFrac inst pastReqs pastAns
    exact if inst.IsCovered C e ∨ 1 ≤ ∑ i ∈ inst.coveringSets e, x i then
      PMF.pure ∅
    else
      indepSelectPMF (inst.coveringSets e) (randSCProb inst c x e)
        (fun i => (randSCProb_mem_Icc inst c x e i).1)
        (fun i => (randSCProb_mem_Icc inst c x e i).2)

/-- `randSCAlg` outputs `PMF.pure ∅` whenever `e` is already covered or fractionally saturated. -/
theorem randSCAlg_step_skip (inst : SetCoverInstance U I) (c : ℝ)
    {pastReqs : List U} {e : U} {pastAns : List (Finset I)}
    (hskip : inst.IsCovered (boughtCover pastAns) e ∨
      1 ≤ ∑ i ∈ inst.coveringSets e, replayFrac inst pastReqs pastAns i) :
    (randSCAlg inst c).randStep pastReqs e pastAns = PMF.pure ∅ := by
  classical
  simp [randSCAlg, hskip]

/-- On an active round, `randSCAlg` samples via `indepSelectPMF` with probabilities `randSCProb`. -/
theorem randSCAlg_step_active (inst : SetCoverInstance U I) (c : ℝ)
    {pastReqs : List U} {e : U} {pastAns : List (Finset I)}
    (hncov : ¬ inst.IsCovered (boughtCover pastAns) e)
    (hlt : (∑ i ∈ inst.coveringSets e, replayFrac inst pastReqs pastAns i) < 1) :
    (randSCAlg inst c).randStep pastReqs e pastAns =
      indepSelectPMF (inst.coveringSets e) (randSCProb inst c (replayFrac inst pastReqs pastAns) e)
        (fun i => (randSCProb_mem_Icc inst c (replayFrac inst pastReqs pastAns) e i).1)
        (fun i => (randSCProb_mem_Icc inst c (replayFrac inst pastReqs pastAns) e i).2) := by
  classical
  simp [randSCAlg, hncov, not_le.mpr hlt]

/-- Randomized boosting oracle `O_{boost}` (`main.tex:799-801`) for `RandSC`. -/
@[expose]
noncomputable def oracleBoost (inst : SetCoverInstance U I) (c : ℝ) :
    PMFOracle U (Finset I) where
  oracleStep pastReqs e futReqs pastAns := by
    classical
    let C := boughtCover pastAns
    let x := replayFrac inst pastReqs pastAns
    let Astar := inst.optCover (pastReqs ++ [e] ++ futReqs)
    exact if inst.IsCovered C e ∨ 1 ≤ ∑ i ∈ inst.coveringSets e, x i then
      PMF.pure ∅
    else
      indepSelectPMF (inst.coveringSets e) (boostProb inst c x e Astar)
        (fun i => (boostProb_mem_Icc inst c x e Astar i).1)
        (fun i => (boostProb_mem_Icc inst c x e Astar i).2)

/-- `oracleBoost` outputs `PMF.pure ∅` whenever `e` is already covered or fractionally saturated. -/
theorem oracleBoost_step_skip (inst : SetCoverInstance U I) (c : ℝ)
    {pastReqs : List U} {e : U} {futReqs : List U} {pastAns : List (Finset I)}
    (hskip : inst.IsCovered (boughtCover pastAns) e ∨
      1 ≤ ∑ i ∈ inst.coveringSets e, replayFrac inst pastReqs pastAns i) :
    (oracleBoost inst c).oracleStep pastReqs e futReqs pastAns = PMF.pure ∅ := by
  classical
  simp [oracleBoost, hskip]

/-- On an active round, `oracleBoost` samples via `indepSelectPMF` with `boostProb`. -/
theorem oracleBoost_step_active (inst : SetCoverInstance U I) (c : ℝ)
    {pastReqs : List U} {e : U} {futReqs : List U} {pastAns : List (Finset I)}
    (hncov : ¬ inst.IsCovered (boughtCover pastAns) e)
    (hlt : (∑ i ∈ inst.coveringSets e, replayFrac inst pastReqs pastAns i) < 1) :
    (oracleBoost inst c).oracleStep pastReqs e futReqs pastAns =
      indepSelectPMF (inst.coveringSets e)
        (boostProb inst c (replayFrac inst pastReqs pastAns) e
          (inst.optCover (pastReqs ++ [e] ++ futReqs)))
        (fun i => (boostProb_mem_Icc inst c (replayFrac inst pastReqs pastAns) e
          (inst.optCover (pastReqs ++ [e] ++ futReqs)) i).1)
        (fun i => (boostProb_mem_Icc inst c (replayFrac inst pastReqs pastAns) e
          (inst.optCover (pastReqs ++ [e] ++ futReqs)) i).2) := by
  classical
  simp [oracleBoost, hncov, not_le.mpr hlt]

/-- `randSCAlg` with `oracleBoost` is a lazy set cover RIA algorithm. -/
theorem isLazySetCoverRIA_randSC (inst : SetCoverInstance U I) (c : ℝ) :
    IsLazySetCoverRIA inst (randSCAlg inst c) (oracleBoost inst c) := by
  classical
  intro pastReqs e futReqs pastAns
  refine ⟨fun hcov => ?_, fun hncov => ?_⟩
  · simp [randSCAlg, oracleBoost, hcov]
  · refine ⟨fun S hS => ?_, fun S hS => ?_⟩
    · simp only [randSCAlg] at hS
      split_ifs at hS with h
      · simp only [PMF.support_pure, Set.mem_singleton_iff] at hS
        subst hS; exact Finset.empty_subset _
      · exact indepSelectPMF_support_subset hS
    · simp only [oracleBoost] at hS
      split_ifs at hS with h
      · simp only [PMF.support_pure, Set.mem_singleton_iff] at hS
        subst hS; exact Finset.empty_subset _
      · exact indepSelectPMF_support_subset hS

/-- Deterministic fallback covering set in `F(e)` used by the Las Vegas completion of `RandSC`
(`main.tex:788`, footnote 3). -/
noncomputable def fallbackSet (inst : SetCoverInstance U I) (e : U) : I :=
  (inst.coveringSets_nonempty e).choose

omit [Fintype U] [DecidableEq I] in
/-- `fallbackSet inst e` belongs to `inst.coveringSets e` and covers `e`. -/
theorem fallbackSet_mem (inst : SetCoverInstance U I) (e : U) :
    fallbackSet inst e ∈ inst.coveringSets e ∧ e ∈ inst.sets (fallbackSet inst e) := by
  have hm := (inst.coveringSets_nonempty e).choose_spec
  exact ⟨hm, (Finset.mem_filter.mp hm).2⟩

/-- Las Vegas completion step (`main.tex:788`, footnote 3): if `e` is not covered by `C ∪ A`,
inserts `fallbackSet inst e` into `A`. -/
@[expose]
noncomputable def lasVegasComplete (inst : SetCoverInstance U I) (C : Finset I) (e : U)
    (A : Finset I) : Finset I :=
  if inst.IsCovered (C ∪ A) e then A else insert (fallbackSet inst e) A

omit [Fintype U] in
/-- When `C ∪ A` already covers `e`, `lasVegasComplete` leaves `A` unchanged. -/
theorem lasVegasComplete_of_covered (inst : SetCoverInstance U I) {C A : Finset I} {e : U}
    (h : inst.IsCovered (C ∪ A) e) : lasVegasComplete inst C e A = A := by
  simp [lasVegasComplete, h]

omit [Fintype U] in
/-- When `C ∪ A` does not cover `e`, `lasVegasComplete` inserts `fallbackSet inst e`. -/
theorem lasVegasComplete_of_not_covered (inst : SetCoverInstance U I) {C A : Finset I} {e : U}
    (h : ¬ inst.IsCovered (C ∪ A) e) :
    lasVegasComplete inst C e A = insert (fallbackSet inst e) A := by
  simp [lasVegasComplete, h]

/-- Las Vegas completion of `RandSC` (`main.tex:788`, footnote 3). -/
@[expose]
noncomputable def randSCLasVegasAlg (inst : SetCoverInstance U I) (c : ℝ) :
    PMFRIAAlg U (Finset I) where
  randStep pastReqs e pastAns :=
    ((randSCAlg inst c).randStep pastReqs e pastAns).map
      (lasVegasComplete inst (boughtCover pastAns) e)

/-- Las Vegas completion of `oracleBoost` (`main.tex:788`, footnote 3). -/
@[expose]
noncomputable def oracleBoostLasVegas (inst : SetCoverInstance U I) (c : ℝ) :
    PMFOracle U (Finset I) where
  oracleStep pastReqs e futReqs pastAns :=
    ((oracleBoost inst c).oracleStep pastReqs e futReqs pastAns).map
      (lasVegasComplete inst (boughtCover pastAns) e)

/-- The Las Vegas completion of `RandSC` + `O_{boost}` remains 100% lazy. -/
theorem isLazySetCoverRIA_randSCLasVegas (inst : SetCoverInstance U I) (c : ℝ) :
    IsLazySetCoverRIA inst (randSCLasVegasAlg inst c) (oracleBoostLasVegas inst c) := by
  classical
  intro pastReqs e futReqs pastAns
  have hlazy := isLazySetCoverRIA_randSC inst c pastReqs e futReqs pastAns
  refine ⟨fun hcov => ?_, fun hncov => ?_⟩
  · obtain ⟨hA, hO⟩ := hlazy.1 hcov
    have hlv : lasVegasComplete inst (boughtCover pastAns) e ∅ = ∅ := by
      simp [lasVegasComplete, hcov]
    constructor
    · simp only [randSCLasVegasAlg, hA]
      ext x; simp [PMF.pure_apply, hlv]
    · simp only [oracleBoostLasVegas, hO]
      ext x; simp [PMF.pure_apply, hlv]
  · obtain ⟨hA, hO⟩ := hlazy.2 hncov
    refine ⟨fun S hS => ?_, fun S hS => ?_⟩
    · simp only [randSCLasVegasAlg, PMF.mem_support_map_iff] at hS
      rcases hS with ⟨A, hAsup, rfl⟩
      unfold lasVegasComplete
      split_ifs
      · exact hA A hAsup
      · exact Finset.insert_subset (fallbackSet_mem inst e).1 (hA A hAsup)
    · simp only [oracleBoostLasVegas, PMF.mem_support_map_iff] at hS
      rcases hS with ⟨A, hAsup, rfl⟩
      unfold lasVegasComplete
      split_ifs
      · exact hO A hAsup
      · exact Finset.insert_subset (fallbackSet_mem inst e).1 (hO A hAsup)

end RandSCDefs

end Papers.arxiv_2302_05366
