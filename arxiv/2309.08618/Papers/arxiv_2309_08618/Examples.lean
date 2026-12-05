module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chuyu Xiong, "Superpositioner -- A
   non-logical computation model", arXiv:2309.08618, https://arxiv.org/abs/2309.08618. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_08618.IntrinsicStructure
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases

/-!
# Concrete Superpositioner Examples, Truth Tables, and Intrinsic Function Classifications

This module formalizes all concrete superpositioners, truth tables, transformation monoid
closures, intrinsic function classifications, disposition examples, and constructed-function
examples in §§2–4 of Chuyu Xiong, *"Superpositioner -- A non-logical computation model"*
(`arXiv:2309.08618`), under standard Lean axioms:

* **例 3.1 (`content.tex:61-84`)**: classification of the 4 unary Boolean functions
  $\{1, 0, b, \neg b\}$, properties of the generation-inhibition function `shengKe` (生克函数), and
  $\mathbb{Z}/5\mathbb{Z}$ cyclic equivariance of `wuXingSuperpositioner` (五行叠加体).
* **例 3.2, Table 1 & 例 3.5 (`content.tex:109-123, 191-193`)**: odd/even length characterization
  of `reflexiveSuperpositioner` (单点/自反叠加体), full Table 1 verification, exact 2-element
  intrinsic function set $\{b, \neg b\}$, and Bernoulli dispositioners realizing probability $p$
  for $\neg b$ and $1 - p$ for $b$.
* **例 3.3, Table 2 & 例 3.6 (`content.tex:125-143, 175-176, 196-200`)**: full Table 2
  verification for `yinYangSuperpositioner` (阴阳叠加体), exact 7-element transformation monoid,
  exact per-node intrinsic function sets of sizes 4 (at $b_1$) and 3 (at $b_2$), exact 7-element
  total intrinsic function set inside the 16-element space `BooleanFunction 2`, the reentry
  sliding chain $b_1 \to b_1 \land b_2 \to b_1 \land \neg b_2 \to 0$ at node $b_1$, and exact
  counts for `yangYangSuperpositioner` (4 state maps, 2 functions per node, 3 distinct intrinsic
  functions across nodes; see `README.md` `## Formalization Notes` on `content.tex:143`) and
  `yinYinSuperpositioner` (6 state maps, 3 distinct intrinsic functions).
* **例 3.4 & Table 3 (`content.tex:87, 145-167`)**: step-by-step traces, closed-form reentry
  maps, node-$b_1$ intrinsic functions, and full 56-cell Table 3 verification for
  `pqrSuperpositioner` (PQR叠加体).
* **例 4.1 (`content.tex:242-246`)**: exact sets of Boolean functions constructed from feed-in
  functions on `reflexiveSuperpositioner` ($\{f, \neg f\}$) and `yinYangSuperpositioner`
  ($\{f, f \land g, f \land \neg g, 0, g, f \oplus g, \neg f \land g\}$).
-/

public section

namespace Papers.arxiv_2309_08618

open Cslib
open scoped NNReal

/-! ### Reusable Monoid-Closure & Finite Bit-Vector Helpers -/

private theorem stateMaps_eq_of_closed {N : ℕ} (C : Superpositioner N)
    (M : Set (BitString N → BitString N))
    (hsub : M ⊆ C.stateMaps)
    (hid : id ∈ M)
    (hstep : ∀ (j : Fin N) {h : BitString N → BitString N}, h ∈ M → (C.stepMap j ∘ h) ∈ M) :
    C.stateMaps = M := by
  refine Set.Subset.antisymm ?_ hsub
  intro f hf
  obtain ⟨w, rfl⟩ := (C.mem_stateMaps_iff f).mp hf
  clear hf
  induction w with
  | nil => exact hid
  | cons j w ih => exact hstep j ih

private theorem mem_stateMaps_of_schedule {N : ℕ} (C : Superpositioner N)
    (w : List (Fin N)) {h : BitString N → BitString N} (hw : C.evalSchedule w = h) :
    h ∈ C.stateMaps :=
  (C.mem_stateMaps_iff h).mpr ⟨w, hw⟩

private theorem bitString1_eq (b : BitString 1) : b = ![b 0] := by
  ext i
  fin_cases i
  rfl

private theorem stateMap2_eq {f g : BitString 2 → BitString 2}
    (h : ∀ (x y : Bool) (i : Fin 2), f ![x, y] i = g ![x, y] i) : f = g := by
  ext b i
  have hb : b = ![b 0, b 1] := by ext k; fin_cases k <;> rfl
  rw [hb]
  exact h (b 0) (b 1) i

private theorem boolFn2_eq {f g : BooleanFunction 2}
    (h : ∀ x y : Bool, f ![x, y] = g ![x, y]) : f = g := by
  ext b
  have hb : b = ![b 0, b 1] := by ext k; fin_cases k <;> rfl
  rw [hb]
  exact h (b 0) (b 1)

/-! ### 例 3.1 (`content.tex:63`): Unary Boolean Functions -/

/-- There are exactly 4 unary Boolean functions `B → B`: constant `1`, constant `0`, identity `b`,
and negation `¬b` (例 3.1, `content.tex:63`). -/
theorem univ_booleanFunction_one :
    (Set.univ : Set (BooleanFunction 1)) =
      {fun _ ↦ true, fun _ ↦ false, fun b ↦ b 0, fun b ↦ !(b 0)} := by
  ext g
  simp only [Set.mem_univ, Set.mem_insert_iff, Set.mem_singleton_iff, true_iff]
  have hg : ∀ b : BitString 1, g b = g ![b 0] := fun b ↦ congrArg g (bitString1_eq b)
  cases h0 : g ![false] <;> cases h1 : g ![true]
  · right; left; ext b; rw [hg b]; cases b 0 <;> simp [h0, h1]
  · right; right; left; ext b; rw [hg b]; cases b 0 <;> simp [h0, h1]
  · right; right; right; ext b; rw [hg b]; cases b 0 <;> simp [h0, h1]
  · left; ext b; rw [hg b]; cases b 0 <;> simp [h0, h1]

/-- Cardinality of `BooleanFunction 1` is `4` (例 3.1, `content.tex:63`). -/
theorem card_booleanFunction_one : Fintype.card (BooleanFunction 1) = 4 :=
  card_booleanFunction 1

/-! ### 例 3.2, Table 1 & 例 3.5 (`content.tex:109-123, 191-193`): Reflexive Superpositioner -/

/-- Schedule evaluation on `reflexiveSuperpositioner` negates `b 0` on odd-length schedules and
fixes `b 0` on even-length schedules (例 3.2, `content.tex:110`). -/
theorem reflexiveSuperpositioner_evalSchedule (w : List (Fin 1)) (b : BitString 1) :
    reflexiveSuperpositioner.evalSchedule w b 0 =
      if w.length % 2 = 1 then !(b 0) else b 0 := by
  induction w with
  | nil => simp
  | cons j w ih =>
    have hj : j = 0 := Subsingleton.elim j 0
    subst hj
    simp only [Superpositioner.evalSchedule_cons, Superpositioner.stepMap_self,
      reflexiveSuperpositioner_reentry, ih, List.length_cons]
    have hmod : (w.length + 1) % 2 = 1 ↔ w.length % 2 = 0 := by omega
    by_cases hw : w.length % 2 = 1
    · have hw' : (w.length + 1) % 2 ≠ 1 := by omega
      simp [hw, hw']
    · have hw0 : w.length % 2 = 0 := by omega
      have hw' : (w.length + 1) % 2 = 1 := hmod.mpr hw0
      simp [hw, hw']

/-- Odd-length reentry configurations on `reflexiveSuperpositioner` dispose to `¬b`
(例 3.2, `content.tex:110`). -/
theorem reflexiveSuperpositioner_dispose_of_odd {S : ReentrySeq 1} (hodd : Odd S.length) :
    reflexiveSuperpositioner.dispose S = fun b ↦ !(b 0) := by
  have htail : S.tail.length % 2 ≠ 1 := by
    have h1 := Nat.odd_iff.mp hodd
    rw [S.length_eq] at h1
    omega
  ext b
  simp [reflexiveSuperpositioner_evalSchedule, htail]

/-- Even-length reentry configurations on `reflexiveSuperpositioner` dispose to `b`
(例 3.2, `content.tex:110`). -/
theorem reflexiveSuperpositioner_dispose_of_even {S : ReentrySeq 1} (heven : Even S.length) :
    reflexiveSuperpositioner.dispose S = fun b ↦ b 0 := by
  have htail : S.tail.length % 2 = 1 := by
    have h0 := Nat.even_iff.mp heven
    rw [S.length_eq] at h0
    omega
  ext b
  simp [reflexiveSuperpositioner_evalSchedule, htail]

/-- Verification of Table 1 (表 1, `content.tex:111-120`) for `reflexiveSuperpositioner` across
configurations `(1)`, `(1,1)`, `(1,1,1)`, `(1,1,1,1)`, `(1,1,1,1,1)` on inputs `1` and `0`. -/
theorem table1_reflexiveSuperpositioner :
    ([0, 1, 2, 3, 4].map fun k ↦
      reflexiveSuperpositioner.dispose (ReentrySeq.replicateSucc 0 k) ![true]) =
        [false, true, false, true, false] ∧
    ([0, 1, 2, 3, 4].map fun k ↦
      reflexiveSuperpositioner.dispose (ReentrySeq.replicateSucc 0 k) ![false]) =
        [true, false, true, false, true] := by
  decide

/-- The intrinsic function set of `reflexiveSuperpositioner` is `{b, ¬b}`
(例 3.2, `content.tex:123`). -/
theorem reflexiveSuperpositioner_intrinsicFunctions :
    reflexiveSuperpositioner.intrinsicFunctions = {fun b ↦ b 0, fun b ↦ !(b 0)} := by
  ext g
  rw [Superpositioner.mem_intrinsicFunctions_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro (⟨j, rfl⟩ | ⟨S, rfl⟩)
    · have hj : j = 0 := Subsingleton.elim j 0
      subst hj
      exact Or.inl rfl
    · rcases Nat.even_or_odd S.length with heven | hodd
      · exact Or.inl (reflexiveSuperpositioner_dispose_of_even heven)
      · exact Or.inr (reflexiveSuperpositioner_dispose_of_odd hodd)
  · rintro (rfl | rfl)
    · exact Or.inl ⟨0, rfl⟩
    · refine Or.inr ⟨ReentrySeq.singleton 0, ?_⟩
      ext b
      simp

/-- `reflexiveSuperpositioner` has exactly 2 intrinsic functions (`content.tex:123`). -/
theorem reflexiveSuperpositioner_ncard_intrinsicFunctions :
    reflexiveSuperpositioner.intrinsicFunctions.ncard = 2 := by
  rw [reflexiveSuperpositioner_intrinsicFunctions, Set.ncard_pair]
  intro h
  have hval := congrFun h ![false]
  simp at hval

/-- **Example 3.5 (自反叠加体的解叠, `content.tex:191-193`)**: for any probability `p : ℝ≥0` with
`p ≤ 1`, there exists a dispositioner on `reflexiveSuperpositioner` selecting `¬b` with
probability `p` and `b` with probability `1 - p`. -/
theorem reflexiveSuperpositioner_bernoulli_dispositioner (p : ℝ≥0) (hp : p ≤ 1) :
    ∃ D : Dispositioner reflexiveSuperpositioner,
      D.outputDistribution (fun b ↦ !(b 0)) = p ∧
      D.outputDistribution (fun b ↦ b 0) = (1 - p : ℝ≥0) := by
  have hp_enn : (p : ENNReal) ≤ 1 := ENNReal.coe_le_one_iff.mpr hp
  let coin : PMF Bool := PMF.ofFintype (fun c : Bool ↦ if c then (p : ENNReal) else 1 - p) (by
    rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true]
    exact add_tsub_cancel_of_le hp_enn)
  let chooseCfg : Bool → ExtendedReentrySeq 1 := fun c ↦
    if c then .seq (ReentrySeq.singleton 0) else .zero 0
  let D : Dispositioner reflexiveSuperpositioner := ⟨PMF.map chooseCfg coin⟩
  have hdisp_sing : reflexiveSuperpositioner.dispose (ReentrySeq.singleton 0) =
      fun b ↦ !(b 0) := by
    ext b; simp
  have hne : (fun b : BitString 1 ↦ !(b 0)) ≠ (fun b : BitString 1 ↦ b 0) := by
    intro h
    have hval := congrFun h ![false]
    simp at hval
  refine ⟨D, ?_, ?_⟩
  · rw [Dispositioner.outputDistribution_eq_map, PMF.map_comp, PMF.map_apply]
    rw [tsum_eq_single true]
    · simp [chooseCfg, coin, hdisp_sing]
    · intro c hc
      cases c
      · simp [chooseCfg, hne]
      · exact absurd rfl hc
  · rw [Dispositioner.outputDistribution_eq_map, PMF.map_comp, PMF.map_apply]
    rw [tsum_eq_single false]
    · simp [chooseCfg, coin, ENNReal.coe_sub]
    · intro c hc
      cases c
      · exact absurd rfl hc
      · simp [chooseCfg, hdisp_sing, hne.symm]

/-! ### 例 3.3, Table 2 & 例 3.6 (`content.tex:125-143, 175-176, 196-200`): Yin-Yang, Yang-Yang,
  Yin-Yin -/

/-- Verification of all 24 entries of Table 2 (表 2, `content.tex:128-139`) for
`yinYangSuperpositioner` across schedules `(1)`, `(2)`, `(2,1)`, `(1,2)`, `(1,2,1)`, `(2,1,2)`
and inputs `(1,1)`, `(1,0)`, `(0,1)`, `(0,0)`. -/
theorem table2_yinYangSuperpositioner :
    let schedules : List (ReentrySeq 2) :=
      [.singleton 0, .singleton 1, .ofPair 1 0, .ofPair 0 1, .ofTriple 0 1 0, .ofTriple 1 0 1]
    let inputs : List (BitString 2) :=
      [![true, true], ![true, false], ![false, true], ![false, false]]
    (inputs.map fun b ↦ schedules.map fun S ↦
      (yinYangSuperpositioner.evalConfig S b 0, yinYangSuperpositioner.evalConfig S b 1)) =
    [[(true, true), (true, false), (true, false), (false, false), (false, false), (false, false)],
     [(false, false), (true, true), (false, false), (true, true), (false, false), (true, false)],
     [(false, true), (false, true), (false, true), (false, true), (false, true), (false, true)],
     [(false, false), (false, false), (false, false), (false, false), (false, false),
      (false, false)]] := by
  decide

private def yinYangMapSet : Set (BitString 2 → BitString 2) :=
  {id,
   fun b ↦ ![b 0 && b 1, b 1],
   fun b ↦ ![b 0, xor (b 0) (b 1)],
   fun b ↦ ![b 0 && b 1, !(b 0) && b 1],
   fun b ↦ ![b 0 && !(b 1), xor (b 0) (b 1)],
   fun b ↦ ![false, !(b 0) && b 1],
   fun b ↦ ![b 0 && !(b 1), !(b 0) && b 1]}

private theorem yinYangSuperpositioner_stateMaps_eq :
    yinYangSuperpositioner.stateMaps = yinYangMapSet := by
  refine stateMaps_eq_of_closed yinYangSuperpositioner yinYangMapSet ?_ (Or.inl rfl) ?_
  · rintro h (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact mem_stateMaps_of_schedule _ [] rfl
    · exact mem_stateMaps_of_schedule _ [0] (stateMap2_eq (by decide))
    · exact mem_stateMaps_of_schedule _ [1] (stateMap2_eq (by decide))
    · exact mem_stateMaps_of_schedule _ [1, 0] (stateMap2_eq (by decide))
    · exact mem_stateMaps_of_schedule _ [0, 1] (stateMap2_eq (by decide))
    · exact mem_stateMaps_of_schedule _ [0, 1, 0] (stateMap2_eq (by decide))
    · exact mem_stateMaps_of_schedule _ [1, 0, 1] (stateMap2_eq (by decide))
  · intro j h hh
    simp only [yinYangMapSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hh ⊢
    fin_cases j
    · rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inr (Or.inl (stateMap2_eq (by decide)))
      · exact Or.inr (Or.inl (stateMap2_eq (by decide)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (stateMap2_eq (by decide))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (stateMap2_eq (by decide)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (stateMap2_eq (by decide))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (stateMap2_eq (by decide)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (stateMap2_eq (by decide)))))))
    · rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inr (Or.inr (Or.inl (stateMap2_eq (by decide))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (stateMap2_eq (by decide)))))
      · exact Or.inl (stateMap2_eq (by decide))
      · exact Or.inr (Or.inl (stateMap2_eq (by decide)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (stateMap2_eq (by decide)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (stateMap2_eq (by decide)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (stateMap2_eq (by decide))))))

/-- At node `b_1` (`0 : Fin 2`), `yinYangSuperpositioner` has the exact 4-element intrinsic
function set `{b_1, b_1 ∧ b_2, b_1 ∧ ¬b_2, 0}` (`content.tex:141, 175`). -/
theorem yinYangSuperpositioner_intrinsicFunctionsAt_zero :
    yinYangSuperpositioner.intrinsicFunctionsAt 0 =
      {fun b ↦ b 0, fun b ↦ b 0 && b 1, fun b ↦ b 0 && !(b 1), fun _ ↦ false} := by
  rw [Superpositioner.intrinsicFunctionsAt_eq_schedule_coord]
  ext g
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨w, rfl⟩
    have hw : yinYangSuperpositioner.evalSchedule w ∈ yinYangMapSet := by
      rw [← yinYangSuperpositioner_stateMaps_eq]
      exact mem_stateMaps_of_schedule _ w rfl
    rcases hw with h | h | h | h | h | h | h <;> rw [h]
    · left; rfl
    · right; left; rfl
    · left; rfl
    · right; left; rfl
    · right; right; left; rfl
    · right; right; right; rfl
    · right; right; left; rfl
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨[], rfl⟩
    · exact ⟨[0], boolFn2_eq (by decide)⟩
    · exact ⟨[0, 1], boolFn2_eq (by decide)⟩
    · exact ⟨[0, 1, 0], boolFn2_eq (by decide)⟩

/-- At node `b_2` (`1 : Fin 2`), `yinYangSuperpositioner` has the exact 3-element intrinsic
function set `{b_2, b_1 ⊕ b_2, ¬b_1 ∧ b_2}` (`content.tex:141, 176`). -/
theorem yinYangSuperpositioner_intrinsicFunctionsAt_one :
    yinYangSuperpositioner.intrinsicFunctionsAt 1 =
      {fun b ↦ b 1, fun b ↦ xor (b 0) (b 1), fun b ↦ !(b 0) && b 1} := by
  rw [Superpositioner.intrinsicFunctionsAt_eq_schedule_coord]
  ext g
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨w, rfl⟩
    have hw : yinYangSuperpositioner.evalSchedule w ∈ yinYangMapSet := by
      rw [← yinYangSuperpositioner_stateMaps_eq]
      exact mem_stateMaps_of_schedule _ w rfl
    rcases hw with h | h | h | h | h | h | h <;> rw [h]
    · left; rfl
    · left; rfl
    · right; left; rfl
    · right; right; rfl
    · right; left; rfl
    · right; right; rfl
    · right; right; rfl
  · rintro (rfl | rfl | rfl)
    · exact ⟨[], rfl⟩
    · exact ⟨[1], boolFn2_eq (by decide)⟩
    · exact ⟨[1, 0], boolFn2_eq (by decide)⟩

/-- `yinYangSuperpositioner` has exactly 4 intrinsic functions at node `b_1` and 3 at node `b_2`
(`content.tex:141, 175-176`). -/
theorem yinYangSuperpositioner_ncard_per_node :
    (yinYangSuperpositioner.intrinsicFunctionsAt 0).ncard = 4 ∧
    (yinYangSuperpositioner.intrinsicFunctionsAt 1).ncard = 3 := by
  rw [yinYangSuperpositioner_intrinsicFunctionsAt_zero,
    yinYangSuperpositioner_intrinsicFunctionsAt_one]
  constructor
  · rw [Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_pair]
    · intro h; have := congrFun h ![true, false]; simp at this
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨fun h ↦ by have := congrFun h ![true, true]; simp at this,
             fun h ↦ by have := congrFun h ![true, true]; simp at this⟩
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨fun h ↦ by have := congrFun h ![true, false]; simp at this,
             fun h ↦ by have := congrFun h ![true, true]; simp at this,
             fun h ↦ by have := congrFun h ![true, false]; simp at this⟩
  · rw [Set.ncard_insert_of_notMem, Set.ncard_pair]
    · intro h; have := congrFun h ![true, false]; simp at this
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨fun h ↦ by have := congrFun h ![true, false]; simp at this,
             fun h ↦ by have := congrFun h ![true, true]; simp at this⟩

/-- Exact 7-element intrinsic function set of `yinYangSuperpositioner`:
`{b_1, b_1 ∧ b_2, b_1 ∧ ¬b_2, 0, b_2, b_1 ⊕ b_2, ¬b_1 ∧ b_2}`
(例 3.3 & 例 3.6, `content.tex:141, 197`). -/
theorem yinYangSuperpositioner_intrinsicFunctions :
    yinYangSuperpositioner.intrinsicFunctions =
      {fun b ↦ b 0, fun b ↦ b 0 && b 1, fun b ↦ b 0 && !(b 1), fun _ ↦ false,
       fun b ↦ b 1, fun b ↦ xor (b 0) (b 1), fun b ↦ !(b 0) && b 1} := by
  rw [Superpositioner.intrinsicFunctions_eq_iUnion_intrinsicFunctionsAt]
  ext g
  simp only [Set.mem_iUnion, Fin.exists_fin_two,
    yinYangSuperpositioner_intrinsicFunctionsAt_zero,
    yinYangSuperpositioner_intrinsicFunctionsAt_one,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

/-- `yinYangSuperpositioner` has exactly 7 intrinsic functions out of all
`Fintype.card (BooleanFunction 2) = 16` two-variable Boolean functions
(`content.tex:141, 197`). -/
theorem yinYangSuperpositioner_ncard_intrinsicFunctions :
    yinYangSuperpositioner.intrinsicFunctions.ncard = 7 ∧
    Fintype.card (BooleanFunction 2) = 16 := by
  refine ⟨?_, card_booleanFunction 2⟩
  have hunion : yinYangSuperpositioner.intrinsicFunctions =
      yinYangSuperpositioner.intrinsicFunctionsAt 0 ∪
        yinYangSuperpositioner.intrinsicFunctionsAt 1 := by
    rw [Superpositioner.intrinsicFunctions_eq_iUnion_intrinsicFunctionsAt]
    ext g
    simp [Fin.exists_fin_two]
  have hdisj : Disjoint (yinYangSuperpositioner.intrinsicFunctionsAt 0)
      (yinYangSuperpositioner.intrinsicFunctionsAt 1) := by
    rw [Set.disjoint_iff]
    rintro g ⟨hg0, hg1⟩
    rw [yinYangSuperpositioner_intrinsicFunctionsAt_zero] at hg0
    rw [yinYangSuperpositioner_intrinsicFunctionsAt_one] at hg1
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg0 hg1
    rcases hg0 with rfl | rfl | rfl | rfl <;> rcases hg1 with h | h | h
    · have := congrFun h ![true, false]; simp at this
    · have := congrFun h ![false, true]; simp at this
    · have := congrFun h ![true, false]; simp at this
    · have := congrFun h ![false, true]; simp at this
    · have := congrFun h ![true, true]; simp at this
    · have := congrFun h ![true, true]; simp at this
    · have := congrFun h ![true, false]; simp at this
    · have := congrFun h ![false, true]; simp at this
    · have := congrFun h ![true, false]; simp at this
    · have := congrFun h ![false, true]; simp at this
    · have := congrFun h ![false, true]; simp at this
    · have := congrFun h ![false, true]; simp at this
  rw [hunion, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
    yinYangSuperpositioner_ncard_per_node.1, yinYangSuperpositioner_ncard_per_node.2]

/-- **Example 3.6 (阴阳叠加体的解叠, `content.tex:196-200, 299`)**: extending the reentry
configuration at node `b_1` slides continuously from `b_1` (`zero 0`) through `b_1 ∧ b_2`
(`(1)`) and `b_1 ∧ ¬b_2` (`(1, 2)`) to the constant `0` function (`(1, 2, 1)`). -/
theorem yinYangSuperpositioner_sliding_chain :
    yinYangSuperpositioner.disposeExt (.zero 0) = (fun b ↦ b 0) ∧
    yinYangSuperpositioner.dispose (.singleton 0) = (fun b ↦ b 0 && b 1) ∧
    yinYangSuperpositioner.dispose (.ofPair 0 1) = (fun b ↦ b 0 && !(b 1)) ∧
    yinYangSuperpositioner.dispose (.ofTriple 0 1 0) = (fun _ ↦ false) := by
  exact ⟨rfl, boolFn2_eq (by decide), boolFn2_eq (by decide), boolFn2_eq (by decide)⟩

/-! ### Yang-Yang & Yin-Yin Superpositioners (`content.tex:67-68, 143`) -/

private def yangYangMapSet : Set (BitString 2 → BitString 2) :=
  {id,
   fun b ↦ ![b 0 && b 1, b 1],
   fun b ↦ ![b 0, b 0 && b 1],
   fun b ↦ ![b 0 && b 1, b 0 && b 1]}

private theorem yangYangSuperpositioner_stateMaps_eq :
    yangYangSuperpositioner.stateMaps = yangYangMapSet := by
  refine stateMaps_eq_of_closed yangYangSuperpositioner yangYangMapSet ?_ (Or.inl rfl) ?_
  · rintro h (rfl | rfl | rfl | rfl)
    · exact mem_stateMaps_of_schedule _ [] rfl
    · exact mem_stateMaps_of_schedule _ [0] (stateMap2_eq (by decide))
    · exact mem_stateMaps_of_schedule _ [1] (stateMap2_eq (by decide))
    · exact mem_stateMaps_of_schedule _ [0, 1] (stateMap2_eq (by decide))
  · intro j h hh
    simp only [yangYangMapSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hh ⊢
    fin_cases j <;> (rcases hh with rfl | rfl | rfl | rfl)
    · exact Or.inr (Or.inl (stateMap2_eq (by decide)))
    · exact Or.inr (Or.inl (stateMap2_eq (by decide)))
    · exact Or.inr (Or.inr (Or.inr (stateMap2_eq (by decide))))
    · exact Or.inr (Or.inr (Or.inr (stateMap2_eq (by decide))))
    · exact Or.inr (Or.inr (Or.inl (stateMap2_eq (by decide))))
    · exact Or.inr (Or.inr (Or.inr (stateMap2_eq (by decide))))
    · exact Or.inr (Or.inr (Or.inl (stateMap2_eq (by decide))))
    · exact Or.inr (Or.inr (Or.inr (stateMap2_eq (by decide))))

/-- Exact intrinsic function set `{b_1, b_2, b_1 ∧ b_2}` of `yangYangSuperpositioner`. -/
theorem yangYangSuperpositioner_intrinsicFunctions :
    yangYangSuperpositioner.intrinsicFunctions =
      {fun b ↦ b 0, fun b ↦ b 1, fun b ↦ b 0 && b 1} := by
  rw [Superpositioner.intrinsicFunctions_eq_stateMap_coords, yangYangSuperpositioner_stateMaps_eq]
  ext g
  simp only [Set.mem_ofPred_eq, yangYangMapSet, Set.mem_insert_iff, Set.mem_singleton_iff,
    Fin.exists_fin_two]
  constructor
  · rintro ⟨h, (rfl | rfl | rfl | rfl), rfl | rfl⟩
    · left; rfl
    · right; left; rfl
    · right; right; rfl
    · right; left; rfl
    · left; rfl
    · right; right; rfl
    · right; right; rfl
    · right; right; rfl
  · rintro (rfl | rfl | rfl)
    · exact ⟨id, Or.inl rfl, Or.inl rfl⟩
    · exact ⟨id, Or.inl rfl, Or.inr rfl⟩
    · exact ⟨fun b ↦ ![b 0 && b 1, b 1], Or.inr (Or.inl rfl), Or.inl rfl⟩

/-- Formalization-note characterization for `yangYangSuperpositioner` (`content.tex:143`):
`yangYangSuperpositioner` induces 4 distinct state-space maps on `B^2` and 2 intrinsic functions
at each of nodes `b_1` and `b_2` (`2 + 2 = 4` node-indexed pairs), whose union has **3** (not 4)
distinct Boolean functions because `b_1 ∧ b_2` is shared between both nodes. -/
theorem yangYangSuperpositioner_counts :
    yangYangSuperpositioner.stateMaps.ncard = 4 ∧
    (yangYangSuperpositioner.intrinsicFunctionsAt 0).ncard = 2 ∧
    (yangYangSuperpositioner.intrinsicFunctionsAt 1).ncard = 2 ∧
    yangYangSuperpositioner.intrinsicFunctions.ncard = 3 ∧
    yangYangSuperpositioner.intrinsicFunctions.ncard ≠ 4 := by
  have hat0 : yangYangSuperpositioner.intrinsicFunctionsAt 0 =
      {fun b ↦ b 0, fun b ↦ b 0 && b 1} := by
    rw [Superpositioner.intrinsicFunctionsAt_eq_schedule_coord]
    ext g
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨w, rfl⟩
      have hw : yangYangSuperpositioner.evalSchedule w ∈ yangYangMapSet := by
        rw [← yangYangSuperpositioner_stateMaps_eq]
        exact mem_stateMaps_of_schedule _ w rfl
      rcases hw with h | h | h | h <;> rw [h]
      · left; rfl
      · right; rfl
      · left; rfl
      · right; rfl
    · rintro (rfl | rfl)
      · exact ⟨[], rfl⟩
      · exact ⟨[0], boolFn2_eq (by decide)⟩
  have hat1 : yangYangSuperpositioner.intrinsicFunctionsAt 1 =
      {fun b ↦ b 1, fun b ↦ b 0 && b 1} := by
    rw [Superpositioner.intrinsicFunctionsAt_eq_schedule_coord]
    ext g
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨w, rfl⟩
      have hw : yangYangSuperpositioner.evalSchedule w ∈ yangYangMapSet := by
        rw [← yangYangSuperpositioner_stateMaps_eq]
        exact mem_stateMaps_of_schedule _ w rfl
      rcases hw with h | h | h | h <;> rw [h]
      · left; rfl
      · left; rfl
      · right; rfl
      · right; rfl
    · rintro (rfl | rfl)
      · exact ⟨[], rfl⟩
      · exact ⟨[1], boolFn2_eq (by decide)⟩
  have hcard3 : yangYangSuperpositioner.intrinsicFunctions.ncard = 3 := by
    rw [yangYangSuperpositioner_intrinsicFunctions, Set.ncard_insert_of_notMem, Set.ncard_pair]
    · intro h; have := congrFun h ![false, true]; simp at this
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨fun h ↦ by have := congrFun h ![true, false]; simp at this,
             fun h ↦ by have := congrFun h ![true, false]; simp at this⟩
  refine ⟨?_, ?_, ?_, hcard3, by omega⟩
  · rw [yangYangSuperpositioner_stateMaps_eq, yangYangMapSet,
      Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_pair]
    · intro h; have := congrArg (fun m ↦ m ![true, false] 0) h; simp at this
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨fun h ↦ by have := congrArg (fun m ↦ m ![true, false] 0) h; simp at this,
             fun h ↦ by have := congrArg (fun m ↦ m ![false, true] 1) h; simp at this⟩
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨fun h ↦ by have := congrArg (fun m ↦ m ![true, false] 0) h; simp at this,
             fun h ↦ by have := congrArg (fun m ↦ m ![false, true] 1) h; simp at this,
             fun h ↦ by have := congrArg (fun m ↦ m ![true, false] 0) h; simp at this⟩
  · rw [hat0, Set.ncard_pair]
    intro h; have := congrFun h ![true, false]; simp at this
  · rw [hat1, Set.ncard_pair]
    intro h; have := congrFun h ![false, true]; simp at this

private def yinYinMapSet : Set (BitString 2 → BitString 2) :=
  {id,
   fun b ↦ ![xor (b 0) (b 1), b 1],
   fun b ↦ ![b 0, xor (b 0) (b 1)],
   fun b ↦ ![xor (b 0) (b 1), b 0],
   fun b ↦ ![b 1, xor (b 0) (b 1)],
   fun b ↦ ![b 1, b 0]}

/-- Exact intrinsic function set `{b_1, b_2, b_1 ⊕ b_2}` of `yinYinSuperpositioner`
(`content.tex:143`). -/
theorem yinYinSuperpositioner_intrinsicFunctions :
    yinYinSuperpositioner.intrinsicFunctions =
      {fun b ↦ b 0, fun b ↦ b 1, fun b ↦ xor (b 0) (b 1)} := by
  have hmaps : yinYinSuperpositioner.stateMaps = yinYinMapSet := by
    refine stateMaps_eq_of_closed yinYinSuperpositioner yinYinMapSet ?_ (Or.inl rfl) ?_
    · rintro h (rfl | rfl | rfl | rfl | rfl | rfl)
      · exact mem_stateMaps_of_schedule _ [] rfl
      · exact mem_stateMaps_of_schedule _ [0] (stateMap2_eq (by decide))
      · exact mem_stateMaps_of_schedule _ [1] (stateMap2_eq (by decide))
      · exact mem_stateMaps_of_schedule _ [1, 0] (stateMap2_eq (by decide))
      · exact mem_stateMaps_of_schedule _ [0, 1] (stateMap2_eq (by decide))
      · exact mem_stateMaps_of_schedule _ [0, 1, 0] (stateMap2_eq (by decide))
    · intro j h hh
      simp only [yinYinMapSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hh ⊢
      fin_cases j <;> (rcases hh with rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inl (stateMap2_eq (by decide)))
      · exact Or.inl (stateMap2_eq (by decide))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (stateMap2_eq (by decide))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (stateMap2_eq (by decide))))))
      · exact Or.inr (Or.inr (Or.inl (stateMap2_eq (by decide))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (stateMap2_eq (by decide)))))
      · exact Or.inr (Or.inr (Or.inl (stateMap2_eq (by decide))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (stateMap2_eq (by decide)))))
      · exact Or.inl (stateMap2_eq (by decide))
      · exact Or.inr (Or.inl (stateMap2_eq (by decide)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (stateMap2_eq (by decide))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (stateMap2_eq (by decide))))))
  rw [Superpositioner.intrinsicFunctions_eq_stateMap_coords, hmaps]
  ext g
  simp only [Set.mem_ofPred_eq, yinYinMapSet, Set.mem_insert_iff, Set.mem_singleton_iff,
    Fin.exists_fin_two]
  constructor
  · rintro ⟨h, (rfl | rfl | rfl | rfl | rfl | rfl), rfl | rfl⟩
    · left; rfl
    · right; left; rfl
    · right; right; rfl
    · right; left; rfl
    · left; rfl
    · right; right; rfl
    · right; right; rfl
    · left; rfl
    · right; left; rfl
    · right; right; rfl
    · right; left; rfl
    · left; rfl
  · rintro (rfl | rfl | rfl)
    · exact ⟨id, Or.inl rfl, Or.inl rfl⟩
    · exact ⟨id, Or.inl rfl, Or.inr rfl⟩
    · exact ⟨fun b ↦ ![xor (b 0) (b 1), b 1], Or.inr (Or.inl rfl), Or.inl rfl⟩

/-! ### 例 3.4 & Table 3 (`content.tex:87, 145-167`): PQR Superpositioner -/

/-- Sensitivity of PQR readout to reentry order and multiplicity on `(1, 1, 1)`
(`content.tex:87`): applying `f_1` then `f_3` (`S = (3, 1)`) yields `(1, 1, 0)`, whereas applying
`f_3`, then `f_2`, then `f_1` (`S = (1, 2, 3)`) yields `(0, 0, 0)`. -/
theorem pqrSuperpositioner_order_sensitivity :
    pqrSuperpositioner.evalConfig (.ofPair 2 0) ![true, true, true] = ![true, true, false] ∧
    pqrSuperpositioner.evalConfig (.ofTriple 0 1 2) ![true, true, true] =
      ![false, false, false] := by
  constructor <;> (ext i; fin_cases i <;> decide)

/-- Closed-form reentry map formulas for `pqrSuperpositioner` under `S = (1, 3)` and `S = (3, 2)`
(`content.tex:167`), plus `S = (1, 2, 3)` and `S = (3, 1)`. -/
theorem pqrSuperpositioner_symbolic_maps (b : BitString 3) :
    pqrSuperpositioner.evalConfig (.ofPair 0 2) b = ![b 0 || b 1, b 1, xor (b 0) (b 1)] ∧
    pqrSuperpositioner.evalConfig (.ofPair 2 1) b = ![b 0, b 2, xor (b 0) (b 2)] ∧
    pqrSuperpositioner.evalConfig (.ofTriple 0 1 2) b =
      ![xor (b 0) (b 1), xor (b 0) (b 1), xor (b 0) (b 1)] ∧
    pqrSuperpositioner.evalConfig (.ofPair 2 0) b = ![b 1 || b 2, b 1, !(b 1) && b 2] := by
  have hb : b = ![b 0, b 1, b 2] := by ext k; fin_cases k <;> rfl
  revert hb
  generalize b 0 = x, b 1 = y, b 2 = z
  rintro rfl
  revert x y z
  decide

/-- Verification of all 56 entries of Table 3 (表 3, `content.tex:148-163`) for
`pqrSuperpositioner` across schedules `(1)`, `(2)`, `(3)`, `(1,3)`, `(3,2)`, `(1,2,3)`, `(3,1)`
and all 8 three-bit inputs. -/
theorem table3_pqrSuperpositioner :
    let schedules : List (ReentrySeq 3) :=
      [.singleton 0, .singleton 1, .singleton 2, .ofPair 0 2, .ofPair 2 1,
       .ofTriple 0 1 2, .ofPair 2 0]
    let inputs : List (BitString 3) :=
      [![true, true, true], ![true, true, false], ![true, false, true], ![true, false, false],
       ![false, true, true], ![false, true, false], ![false, false, true], ![false, false, false]]
    (inputs.map fun b ↦ schedules.map fun S ↦
      (pqrSuperpositioner.evalConfig S b 0,
       pqrSuperpositioner.evalConfig S b 1,
       pqrSuperpositioner.evalConfig S b 2)) =
    [[(true, true, true), (true, true, true), (true, true, false), (true, true, false),
      (true, true, false), (false, false, false), (true, true, false)],
     [(true, true, false), (true, false, false), (true, true, false), (true, true, false),
      (true, false, true), (false, false, false), (true, true, false)],
     [(true, false, true), (true, true, true), (true, false, true), (true, false, true),
      (true, true, false), (true, true, true), (true, false, true)],
     [(false, false, false), (true, false, false), (true, false, true), (true, false, true),
      (true, false, true), (true, true, true), (false, false, false)],
     [(true, true, true), (false, true, true), (false, true, true), (true, true, true),
      (false, true, true), (true, true, true), (true, true, false)],
     [(true, true, false), (false, false, false), (false, true, true), (true, true, true),
      (false, false, false), (true, true, true), (true, true, false)],
     [(true, false, true), (false, true, true), (false, false, false), (false, false, false),
      (false, true, true), (false, false, false), (true, false, true)],
     [(false, false, false), (false, false, false), (false, false, false), (false, false, false),
      (false, false, false), (false, false, false), (false, false, false)]] := by
  decide

/-- Node `b_1` of `pqrSuperpositioner` realizes `b_1`, `b_2 ∨ b_3`, `b_1 ∨ b_2`
(`= b_2 ∨ (b_1 ⊕ b_2)`), and `b_1 ⊕ b_2` (`content.tex:167`). -/
theorem pqrSuperpositioner_node_zero_examples :
    (fun b : BitString 3 ↦ b 0) ∈ pqrSuperpositioner.intrinsicFunctionsAt 0 ∧
    (fun b : BitString 3 ↦ b 1 || b 2) ∈ pqrSuperpositioner.intrinsicFunctionsAt 0 ∧
    (fun b : BitString 3 ↦ b 0 || b 1) ∈ pqrSuperpositioner.intrinsicFunctionsAt 0 ∧
    (fun b : BitString 3 ↦ xor (b 0) (b 1)) ∈ pqrSuperpositioner.intrinsicFunctionsAt 0 := by
  refine ⟨pqrSuperpositioner.coord_mem_intrinsicFunctionsAt 0,
    pqrSuperpositioner.reentry_mem_intrinsicFunctionsAt 0, ?_, ?_⟩
  · rw [Superpositioner.mem_intrinsicFunctionsAt_iff]
    refine Or.inr ⟨.ofPair 0 2, rfl, ?_⟩
    ext b
    exact congrFun (pqrSuperpositioner_symbolic_maps b).1 0
  · rw [Superpositioner.mem_intrinsicFunctionsAt_iff]
    refine Or.inr ⟨.ofTriple 0 1 2, rfl, ?_⟩
    ext b
    exact congrFun (pqrSuperpositioner_symbolic_maps b).2.2.1 0

/-! ### 例 3.1 (`content.tex:75-84`): Generation-Inhibition & Wu-Xing Superpositioner -/

/-- Generation, inhibition, and balance laws for `shengKe` (生克函数, `content.tex:83`):
`y = true, z = false` forces `true` (`y` generates `x`); `y = false, z = true` forces `false`
(`z` inhibits `x`); and `y = z` preserves `x`. -/
theorem shengKe_laws (x y : Bool) :
    shengKe x true false = true ∧
    shengKe x false true = false ∧
    shengKe x y y = x := by
  cases x <;> cases y <;> decide

/-- Explicit verification of the 5 reentry equations of `wuXingSuperpositioner`
(五行叠加体, `content.tex:76-81`). -/
theorem wuXingSuperpositioner_equations (b : BitString 5) :
    wuXingSuperpositioner.reentry 0 b = shengKe (b 0) (b 3) (b 4) ∧
    wuXingSuperpositioner.reentry 1 b = shengKe (b 1) (b 4) (b 0) ∧
    wuXingSuperpositioner.reentry 2 b = shengKe (b 2) (b 0) (b 1) ∧
    wuXingSuperpositioner.reentry 3 b = shengKe (b 3) (b 1) (b 2) ∧
    wuXingSuperpositioner.reentry 4 b = shengKe (b 4) (b 2) (b 3) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Cyclic $\mathbb{Z}/5\mathbb{Z}$ equivariance of `wuXingSuperpositioner`: rotating node labels
by `i ↦ (i + 1) mod 5` conjugates `stepMap` accordingly. -/
theorem wuXingSuperpositioner_cyclic_equivariance (i : Fin 5) (b : BitString 5) :
    let rot : Fin 5 → Fin 5 := fun k ↦ ⟨(k.val + 1) % 5, by omega⟩
    wuXingSuperpositioner.reentry i (b ∘ rot) = wuXingSuperpositioner.reentry (rot i) b := by
  fin_cases i <;> rfl

/-! ### 例 4.1 (`content.tex:242-246`): Constructing Boolean Functions on Superpositioners -/

/-- **Example 4.1a (`content.tex:243`)**: for any `M`-bit Boolean function `f`, the Boolean
functions constructed on `reflexiveSuperpositioner` from `![f]` are `{f, ¬f}`, and both are
already realized by positive-length reentry configurations `(1, 1)` and `(1)`. -/
theorem reflexiveSuperpositioner_constructedFunctions {M : ℕ} (f : BooleanFunction M) :
    reflexiveSuperpositioner.constructedFunctions ![f] = {f, fun x ↦ !(f x)} ∧
    reflexiveSuperpositioner.construct (.ofPair 0 0) ![f] = f ∧
    reflexiveSuperpositioner.construct (.singleton 0) ![f] = (fun x ↦ !(f x)) := by
  refine ⟨?_, ?_, ?_⟩
  · ext h
    simp only [Superpositioner.mem_constructedFunctions_iff,
      reflexiveSuperpositioner_intrinsicFunctions, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨g, rfl | rfl, rfl⟩
      · left; rfl
      · right; rfl
    · rintro (rfl | rfl)
      · exact ⟨fun b ↦ b 0, Or.inl rfl, rfl⟩
      · exact ⟨fun b ↦ !(b 0), Or.inr rfl, rfl⟩
  · have hev : Even (ReentrySeq.ofPair (0 : Fin 1) 0).length := ⟨1, rfl⟩
    ext x
    rw [Superpositioner.construct_apply, reflexiveSuperpositioner_dispose_of_even hev]
    rfl
  · ext x
    simp

/-- **Example 4.1b (`content.tex:245`)**: for any two `M`-bit Boolean functions `f, g`, the
Boolean functions constructed on `yinYangSuperpositioner` from `![f, g]` are
`{f, f ∧ g, f ∧ ¬g, 0, g, f ⊕ g, ¬f ∧ g}`. -/
theorem yinYangSuperpositioner_constructedFunctions {M : ℕ} (f g : BooleanFunction M) :
    yinYangSuperpositioner.constructedFunctions ![f, g] =
      {f, fun x ↦ f x && g x, fun x ↦ f x && !(g x), fun _ ↦ false,
       g, fun x ↦ xor (f x) (g x), fun x ↦ !(f x) && g x} := by
  ext h
  simp only [Superpositioner.mem_constructedFunctions_iff,
    yinYangSuperpositioner_intrinsicFunctions, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨φ, rfl | rfl | rfl | rfl | rfl | rfl | rfl, rfl⟩
    · left; rfl
    · right; left; rfl
    · right; right; left; rfl
    · right; right; right; left; rfl
    · right; right; right; right; left; rfl
    · right; right; right; right; right; left; rfl
    · right; right; right; right; right; right; rfl
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨fun b ↦ b 0, Or.inl rfl, rfl⟩
    · exact ⟨fun b ↦ b 0 && b 1, Or.inr (Or.inl rfl), rfl⟩
    · exact ⟨fun b ↦ b 0 && !(b 1), Or.inr (Or.inr (Or.inl rfl)), rfl⟩
    · exact ⟨fun _ ↦ false, Or.inr (Or.inr (Or.inr (Or.inl rfl))), rfl⟩
    · exact ⟨fun b ↦ b 1, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), rfl⟩
    · exact ⟨fun b ↦ xor (b 0) (b 1),
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), rfl⟩
    · exact ⟨fun b ↦ !(b 0) && b 1,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))), rfl⟩

end Papers.arxiv_2309_08618
