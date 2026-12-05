module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuhao Zhou, Stavros Tripakis,
   "Compositional Inductive Invariant Based Verification of Neural Network Controlled Systems",
   arXiv:2312.10842, https://arxiv.org/abs/2312.10842. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Foundations.Relation.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Logic.Relation
public import Papers.arxiv_2312_10842.Algorithm
public import Papers.arxiv_2312_10842.Compositional
public import Papers.arxiv_2312_10842.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Concrete Systems, Bridge Counterexamples, Hyperrectangle Splitting, and 2D Maze Case Studies

This module formalizes all concrete mathematical examples, counterexamples, and case-study models
from Zhou and Tripakis (`arXiv:2312.10842`), together with non-degenerate ReLU NNCS witnesses for
Theorems 1–4 and Algorithm 1:

- **Figure 1(a)** (`fig:mod-4-sts-example`, `main.tex:145-158, 185`): Mod-4 counter STS,
  inductiveness and invariance of `0 ≤ s ≤ 3` and `s ≥ 0`, and exact reachable set.
- **Figure 1(b) & Section 3.1** (`fig:mod-4-nnsts-example`, `main.tex:160-174, 282-325`): Mod-4
  counter with NN controller, proof that naive bridge predicates are incomplete (both for the
  exact relational `Next_NNC` of `main.tex:288` and for a functional `NNCS`), verification of the
  generalized bridge predicate (`main.tex:308-322`), and finite execution of Algorithm 1.
- **Section 4.1** (`main.tex:538-541`): Hyperrectangles and binary midpoint splitting along any
  dimension or all `d` dimensions (`2^d` nonempty sub-hyperrectangles covering the parent box),
  including the `[1, 2] ↦ [1, 3/2], [3/2, 2]` example.
- **Section 4.2** (`sec2Dmazes`, `main.tex:546-603`): Deterministic and non-deterministic 2D maze
  NNCSs, verification of Conditions (`eq:indinv_initial`) and (`eq:indinv_safety`) for the paper's
  `Init`, `IndInv`, and `Safe` hyperrectangles, and non-degenerate 2-layer ReLU `FeedForwardNN`
  controllers witnessing both compositional safety verification (Theorems 1, 3, Algorithm 1) and
  compositional falsification (Theorem 4, Algorithm 1).
-/

public section

namespace Papers.arxiv_2312_10842

/-! ### Figure 1(a): Mod-4 Counter STS (`main.tex:145-158, 185`) -/

/-- Safety and inductive invariant predicate `0 ≤ s ≤ 3` for the Mod-4 counter (`main.tex:154`). -/
def mod4Safe (s : ℤ) : Prop :=
  0 ≤ s ∧ s ≤ 3

/-- Characterization of `mod4Safe`. -/
theorem mod4Safe_iff (s : ℤ) : mod4Safe s ↔ 0 ≤ s ∧ s ≤ 3 :=
  Iff.rfl

/-- Mod-4 counter STS (Figure 1(a), `fig:mod-4-sts-example`, `main.tex:149-155`). -/
def mod4Counter : STS ℤ where
  init s := s = 0
  next s s' := (s = 3 → s' = 0) ∧ (s ≠ 3 → s' = s + 1)

/-- The Mod-4 counter transition relation is deadlock-free (`Relation.Serial`). -/
theorem mod4Counter_serial : Relation.Serial mod4Counter.next where
  serial s := by
    by_cases h : s = 3
    · exact ⟨0, fun _ ↦ rfl, fun hne ↦ False.elim (hne h)⟩
    · exact ⟨s + 1, fun heq ↦ False.elim (h heq), fun _ ↦ rfl⟩

/-- `0 ≤ s ≤ 3` is an inductive invariant stronger than `mod4Safe` for `mod4Counter`
(`main.tex:185`). -/
theorem mod4Counter_safe_isInductiveInvariant :
    mod4Counter.IsInductiveInvariant mod4Safe mod4Safe := by
  refine ⟨?_, ?_, fun _ h ↦ h⟩
  · intro s hs
    change s = 0 at hs
    rw [hs, mod4Safe_iff]
    omega
  · rw [STS.isInductive_iff]
    intro s s' hs hnext
    rw [mod4Safe_iff] at hs ⊢
    rcases hnext with ⟨h3, hne⟩
    by_cases h : s = 3
    · have hs' : s' = 0 := h3 h
      omega
    · have hs' : s' = s + 1 := hne h
      omega

/-- `0 ≤ s ≤ 3` is an invariant of `mod4Counter` (`main.tex:185`). -/
theorem mod4Counter_safe_isInvariant : mod4Counter.IsInvariant mod4Safe :=
  mod4Counter_safe_isInductiveInvariant.isInvariant_safe

/-- `s ≥ 0` is an invariant of `mod4Counter` (`main.tex:185`). -/
theorem mod4Counter_nonneg_isInvariant : mod4Counter.IsInvariant (fun s ↦ 0 ≤ s) :=
  mod4Counter_safe_isInvariant.mono fun _ h ↦ ((mod4Safe_iff _).mp h).1

/-- Exact reachable set of `mod4Counter`: `Reach(mod4Counter) = {s | 0 ≤ s ∧ s ≤ 3}`. -/
theorem mod4Counter_reachableSet_eq : mod4Counter.reachableSet = {s | mod4Safe s} := by
  have _ : Relation.Serial mod4Counter.next := mod4Counter_serial
  have hsub : mod4Counter.reachableSet ⊆ {s | mod4Safe s} :=
    fun s hs ↦ (STS.isInvariant_iff ..).mp mod4Counter_safe_isInvariant s hs
  apply Set.Subset.antisymm hsub
  rw [mod4Counter.reachableSet_eq_reflTransGen_of_serial]
  intro s hs
  rw [Set.mem_ofPred_eq, mod4Safe_iff] at hs
  refine ⟨0, rfl, ?_⟩
  have h01 : mod4Counter.next 0 1 := ⟨by omega, fun _ ↦ rfl⟩
  have h12 : mod4Counter.next 1 2 := ⟨by omega, fun _ ↦ rfl⟩
  have h23 : mod4Counter.next 2 3 := ⟨by omega, fun _ ↦ rfl⟩
  have hcases : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by omega
  rcases hcases with rfl | rfl | rfl | rfl
  · exact .refl
  · exact Relation.ReflTransGen.single h01
  · exact (Relation.ReflTransGen.single h01).tail h12
  · exact ((Relation.ReflTransGen.single h01).tail h12).tail h23

/-! ### Figure 1(b) & Section 3.1: Mod-4 NNCS, Naive Bridge Incompleteness, Generalized Bridge -/

/-- Environment transition relation `Next_ENV` for the Mod-4 NNCS (Figure 1(b), `main.tex:167-168`):
`(a ≥ 0 → s' = 0) ∧ (a < 0 → s' = s + 1)`. -/
def mod4EnvNext (s : ℤ) (a : ℝ) (s' : ℤ) : Prop :=
  (0 ≤ a → s' = 0) ∧ (a < 0 → s' = s + 1)

/-- Characterization of `mod4EnvNext`. -/
theorem mod4EnvNext_iff (s : ℤ) (a : ℝ) (s' : ℤ) :
    mod4EnvNext s a s' ↔ (0 ≤ a → s' = 0) ∧ (a < 0 → s' = s + 1) :=
  Iff.rfl

/-- `mod4EnvNext` is deadlock-free for every state `s` and action `a`. -/
theorem mod4EnvNext_deadlock_free (s : ℤ) (a : ℝ) : ∃ s', mod4EnvNext s a s' := by
  by_cases ha : 0 ≤ a
  · exact ⟨0, fun _ ↦ rfl, fun hlt ↦ False.elim ((not_lt_of_ge ha) hlt)⟩
  · exact ⟨s + 1, fun hge ↦ False.elim (ha hge), fun _ ↦ rfl⟩

/-- Mod-4 counter with NN controller `fNN : ℤ → ℝ` (Figure 1(b), `fig:mod-4-nnsts-example`,
`main.tex:162-171`). -/
def mod4NNCS (fNN : ℤ → ℝ) : NNCS ℤ ℝ where
  init s := s = 0
  fNN := fNN
  nextEnv := mod4EnvNext
  deadlock_free := mod4EnvNext_deadlock_free

/-- The paper's relational `Next_NNC` for the Mod-4 counterexample (`main.tex:288`):
`((0 ≤ s ≤ 2) ∧ a = -1) ∨ (s = 3 ∧ a = 1) ∨ ((s < 0 ∨ s > 3) ∧ (a = -1 ∨ a = 1))`. -/
def mod4RelationalNextNNC (s : ℤ) (a : ℝ) : Prop :=
  ((0 ≤ s ∧ s ≤ 2) ∧ a = -1) ∨ (s = 3 ∧ a = 1) ∨ ((s < 0 ∨ s > 3) ∧ (a = -1 ∨ a = 1))

/-- Characterization of `mod4RelationalNextNNC`. -/
theorem mod4RelationalNextNNC_iff (s : ℤ) (a : ℝ) :
    mod4RelationalNextNNC s a ↔
      ((0 ≤ s ∧ s ≤ 2) ∧ a = -1) ∨ (s = 3 ∧ a = 1) ∨ ((s < 0 ∨ s > 3) ∧ (a = -1 ∨ a = 1)) :=
  Iff.rfl

/-- STS formed by conjoining `mod4RelationalNextNNC` and `mod4EnvNext` (`main.tex:286-291`). -/
def mod4RelationalSTS : STS ℤ where
  init s := s = 0
  next s s' := ∃ a, mod4RelationalNextNNC s a ∧ mod4EnvNext s a s'

/-- `mod4RelationalSTS` is deadlock-free (`Relation.Serial`). -/
theorem mod4RelationalSTS_serial : Relation.Serial mod4RelationalSTS.next where
  serial s := by
    by_cases h1 : 0 ≤ s ∧ s ≤ 2
    · obtain ⟨s', hs'⟩ := mod4EnvNext_deadlock_free s (-1)
      exact ⟨s', -1, Or.inl ⟨h1, rfl⟩, hs'⟩
    · by_cases h2 : s = 3
      · obtain ⟨s', hs'⟩ := mod4EnvNext_deadlock_free s 1
        exact ⟨s', 1, Or.inr (Or.inl ⟨h2, rfl⟩), hs'⟩
      · obtain ⟨s', hs'⟩ := mod4EnvNext_deadlock_free s 1
        exact ⟨s', 1, Or.inr (Or.inr ⟨by omega, Or.inr rfl⟩), hs'⟩

/-- `0 ≤ s ≤ 3` is monolithically inductive for `mod4RelationalNextNNC` and `mod4EnvNext`
(`main.tex:291`). -/
theorem mod4Relational_inductive :
    MonolithicInductive mod4RelationalNextNNC mod4EnvNext mod4Safe := by
  rw [monolithicInductive_iff]
  intro s a s' hs hnnc henv
  rw [mod4Safe_iff] at hs ⊢
  rw [mod4RelationalNextNNC_iff] at hnnc
  rw [mod4EnvNext_iff] at henv
  rcases hnnc with ⟨⟨h0, h2⟩, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hout, _⟩
  · have hs' : s' = s + 1 := henv.2 (by norm_num)
    omega
  · have hs' : s' = 0 := henv.1 (by norm_num)
    omega
  · omega

/-- Exact reachable set of `mod4RelationalSTS` is `{s | 0 ≤ s ≤ 3}` (`main.tex:290`). -/
theorem mod4RelationalSTS_reachableSet_eq :
    mod4RelationalSTS.reachableSet = {s | mod4Safe s} := by
  have _ : Relation.Serial mod4RelationalSTS.next := mod4RelationalSTS_serial
  have hind : mod4RelationalSTS.IsInductive mod4Safe := by
    rw [STS.isInductive_iff]
    intro s s' hs ⟨a, hnnc, henv⟩
    exact (monolithicInductive_iff ..).mp mod4Relational_inductive s a s' hs hnnc henv
  have hinv : mod4RelationalSTS.IsInvariant mod4Safe :=
    STS.isInvariant_of_init_and_inductive (fun s hs ↦ by
      change s = 0 at hs; rw [hs, mod4Safe_iff]; omega) hind
  apply Set.Subset.antisymm (fun s hs ↦ (STS.isInvariant_iff ..).mp hinv s hs)
  rw [mod4RelationalSTS.reachableSet_eq_reflTransGen_of_serial]
  intro s hs
  rw [Set.mem_ofPred_eq, mod4Safe_iff] at hs
  refine ⟨0, rfl, ?_⟩
  have hstep : ∀ k : ℤ, 0 ≤ k → k ≤ 2 → mod4RelationalSTS.next k (k + 1) := by
    intro k hk0 hk2
    refine ⟨-1, (mod4RelationalNextNNC_iff ..).mpr (Or.inl ⟨⟨hk0, hk2⟩, rfl⟩), ?_⟩
    rw [mod4EnvNext_iff]
    exact ⟨fun h ↦ by linarith, fun _ ↦ rfl⟩
  have hcases : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by omega
  rcases hcases with rfl | rfl | rfl | rfl
  · exact .refl
  · exact Relation.ReflTransGen.single (hstep 0 (by omega) (by omega))
  · exact (Relation.ReflTransGen.single (hstep 0 (by omega) (by omega))).tail
      (hstep 1 (by omega) (by omega))
  · exact ((Relation.ReflTransGen.single (hstep 0 (by omega) (by omega))).tail
      (hstep 1 (by omega) (by omega))).tail (hstep 2 (by omega) (by omega))

/-- The strongest naive bridge predicate `a = 1 ∨ a = -1` for the Mod-4 example
(`main.tex:292-294`). -/
def mod4StrongestNaiveBridge (a : ℝ) : Prop :=
  a = 1 ∨ a = -1

/-- `a = 1 ∨ a = -1` satisfies Condition (`eq:nnc_check`) (`main.tex:292`). -/
theorem mod4StrongestNaiveBridge_nncCheck :
    NncCheck mod4RelationalNextNNC mod4Safe (fun _ a ↦ mod4StrongestNaiveBridge a) := by
  rw [nncCheck_iff]
  intro s a hs hnnc
  rw [mod4Safe_iff] at hs
  rw [mod4RelationalNextNNC_iff] at hnnc
  rcases hnnc with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨hout, _⟩
  · exact Or.inr rfl
  · exact Or.inl rfl
  · omega

/-- `a = 1 ∨ a = -1` is the strongest naive bridge predicate satisfying Condition (`eq:nnc_check`)
(`main.tex:293-294`). -/
theorem mod4StrongestNaiveBridge_strongest {B : ℝ → Prop}
    (hnnc : NncCheck mod4RelationalNextNNC mod4Safe (fun _ a ↦ B a)) :
    ∀ a, mod4StrongestNaiveBridge a → B a := by
  rintro a (rfl | rfl)
  · exact (nncCheck_iff ..).mp hnnc 3 1 ((mod4Safe_iff 3).mpr ⟨by omega, by omega⟩)
      ((mod4RelationalNextNNC_iff 3 1).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  · exact (nncCheck_iff ..).mp hnnc 0 (-1) ((mod4Safe_iff 0).mpr ⟨by omega, by omega⟩)
      ((mod4RelationalNextNNC_iff 0 (-1)).mpr (Or.inl ⟨⟨by omega, by omega⟩, rfl⟩))

/-- `a = 1 ∨ a = -1` violates Condition (`eq:env_check`) at `(s, a, s') = (3, -1, 4)`
(`main.tex:296-301`). -/
theorem mod4StrongestNaiveBridge_not_envCheck :
    ¬EnvCheck mod4EnvNext mod4Safe (fun _ a ↦ mod4StrongestNaiveBridge a) := by
  rw [envCheck_iff]
  intro henv
  have h4 : mod4Safe 4 := henv 3 (-1) 4 (Or.inr rfl)
    ((mod4EnvNext_iff 3 (-1) 4).mpr ⟨fun h ↦ by linarith, fun _ ↦ by omega⟩)
  rw [mod4Safe_iff] at h4
  omega

/-- **Incompleteness of naive bridge predicates** (Section 3.1, `main.tex:282-302`):
for the Mod-4 example with `mod4RelationalNextNNC`, `0 ≤ s ≤ 3` is inductive, yet no naive
bridge predicate satisfies both Conditions (`eq:nnc_check`) and (`eq:env_check`). -/
theorem no_naive_bridge_mod4Relational :
    ¬∃ bridge : ℤ → ℝ → Prop,
      IsNaiveBridge bridge ∧
      NncCheck mod4RelationalNextNNC mod4Safe bridge ∧
      EnvCheck mod4EnvNext mod4Safe bridge := by
  rintro ⟨bridge, hnaive, hnnc, henv⟩
  obtain ⟨B, hB⟩ := (isNaiveBridge_iff ..).mp hnaive
  have hnncB : NncCheck mod4RelationalNextNNC mod4Safe (fun _ a ↦ B a) := by
    rw [nncCheck_iff]
    intro s a hs hrel
    exact (hB s a).mp ((nncCheck_iff ..).mp hnnc s a hs hrel)
  have hBm1 : B (-1) := mod4StrongestNaiveBridge_strongest hnncB (-1) (Or.inr rfl)
  have h4 : mod4Safe 4 := (envCheck_iff ..).mp henv 3 (-1) 4 ((hB 3 (-1)).mpr hBm1)
    ((mod4EnvNext_iff 3 (-1) 4).mpr ⟨fun h ↦ by linarith, fun _ ↦ by omega⟩)
  rw [mod4Safe_iff] at h4
  omega

/-- Concrete functional Mod-4 NNCS with `f_NN(s) = if s = 3 then 1 else -1` (Figure 1(b)). -/
def mod4ControllerNNCS : NNCS ℤ ℝ :=
  mod4NNCS (fun s ↦ if s = 3 then 1 else -1)

/-- `0 ≤ s ≤ 3` is an inductive invariant of the functional `mod4ControllerNNCS`. -/
theorem mod4ControllerNNCS_inductive : mod4ControllerNNCS.toSTS.IsInductive mod4Safe := by
  rw [← monolithicInductive_iff_isInductive, monolithicInductive_iff]
  intro s a s' hs hnnc henv
  rw [mod4Safe_iff] at hs ⊢
  rw [mod4ControllerNNCS.nextNNC_iff] at hnnc
  change a = (if s = 3 then (1 : ℝ) else -1) at hnnc
  change mod4EnvNext s a s' at henv
  rw [mod4EnvNext_iff] at henv
  by_cases h3 : s = 3
  · simp only [h3, ↓reduceIte] at hnnc
    have hs' : s' = 0 := henv.1 (by linarith)
    omega
  · simp only [h3, ↓reduceIte] at hnnc
    have hs' : s' = s + 1 := henv.2 (by linarith)
    omega

/-- Incompleteness of naive bridge predicates also holds for the functional `mod4ControllerNNCS`
(`main.tex:221, 282-302`). -/
theorem no_naive_bridge_mod4NNCS :
    ¬∃ bridge : ℤ → ℝ → Prop,
      IsNaiveBridge bridge ∧
      NncCheck mod4ControllerNNCS.nextNNC mod4Safe bridge ∧
      EnvCheck mod4ControllerNNCS.nextEnv mod4Safe bridge := by
  rintro ⟨bridge, hnaive, hnnc, henv⟩
  obtain ⟨B, hB⟩ := (isNaiveBridge_iff ..).mp hnaive
  have h0m1 : mod4ControllerNNCS.nextNNC 0 (-1) := by
    rw [mod4ControllerNNCS.nextNNC_iff]
    change (-1 : ℝ) = if (0 : ℤ) = 3 then 1 else -1
    simp only [OfNat.zero_ne_ofNat, ↓reduceIte]
  have hBm1 : B (-1) :=
    (hB 0 (-1)).mp ((nncCheck_iff ..).mp hnnc 0 (-1) ((mod4Safe_iff 0).mpr ⟨by omega, by omega⟩)
      h0m1)
  have h4 : mod4Safe 4 := (envCheck_iff ..).mp henv 3 (-1) 4 ((hB 3 (-1)).mpr hBm1)
    ((mod4EnvNext_iff 3 (-1) 4).mpr ⟨fun h ↦ by linarith, fun _ ↦ by omega⟩)
  rw [mod4Safe_iff] at h4
  omega

/-- The paper's generalized bridge predicate `((0 ≤ s ≤ 2) ∧ a = -1) ∨ (s = 3 ∧ a = 1)`
(`main.tex:308`). -/
def mod4GenBridge (s : ℤ) (a : ℝ) : Prop :=
  ((0 ≤ s ∧ s ≤ 2) ∧ a = -1) ∨ (s = 3 ∧ a = 1)

/-- Characterization of `mod4GenBridge`. -/
theorem mod4GenBridge_iff (s : ℤ) (a : ℝ) :
    mod4GenBridge s a ↔ ((0 ≤ s ∧ s ≤ 2) ∧ a = -1) ∨ (s = 3 ∧ a = 1) :=
  Iff.rfl

/-- `mod4GenBridge` satisfies Conditions (`eq:nnc_check`) and (`eq:env_check`) for
`mod4RelationalNextNNC` (Equations (9)–(10), `main.tex:311-322`). -/
theorem mod4GenBridge_valid_relational :
    NncCheck mod4RelationalNextNNC mod4Safe mod4GenBridge ∧
      EnvCheck mod4EnvNext mod4Safe mod4GenBridge := by
  constructor
  · rw [nncCheck_iff]
    intro s a hs hnnc
    rw [mod4Safe_iff] at hs
    rw [mod4RelationalNextNNC_iff] at hnnc
    rw [mod4GenBridge_iff]
    rcases hnnc with h1 | h2 | ⟨hout, _⟩
    · exact Or.inl h1
    · exact Or.inr h2
    · omega
  · rw [envCheck_iff]
    intro s a s' hbr henv
    rw [mod4GenBridge_iff] at hbr
    rw [mod4EnvNext_iff] at henv
    rw [mod4Safe_iff]
    rcases hbr with ⟨⟨h0, h2⟩, rfl⟩ | ⟨rfl, rfl⟩
    · have hs' : s' = s + 1 := henv.2 (by norm_num)
      omega
    · have hs' : s' = 0 := henv.1 (by norm_num)
      omega

/-- `mod4GenBridge` also satisfies Conditions (`eq:nnc_check`) and (`eq:env_check`) for the
functional `mod4ControllerNNCS`. -/
theorem mod4GenBridge_valid_nncs :
    NncCheck mod4ControllerNNCS.nextNNC mod4Safe mod4GenBridge ∧
      EnvCheck mod4ControllerNNCS.nextEnv mod4Safe mod4GenBridge := by
  refine ⟨?_, mod4GenBridge_valid_relational.2⟩
  rw [nncCheck_iff]
  intro s a hs hnnc
  rw [mod4Safe_iff] at hs
  rw [mod4ControllerNNCS.nextNNC_iff] at hnnc
  change a = (if s = 3 then (1 : ℝ) else -1) at hnnc
  rw [mod4GenBridge_iff]
  by_cases h3 : s = 3
  · simp only [h3, ↓reduceIte] at hnnc
    exact Or.inr ⟨h3, hnnc⟩
  · simp only [h3, ↓reduceIte] at hnnc
    exact Or.inl ⟨⟨hs.1, by omega⟩, hnnc⟩

/-- Concrete execution of Algorithm 1 on `mod4ControllerNNCS` terminating in `.verifiedDone`
by splitting `0 ≤ s ≤ 3` into `0 ≤ s ≤ 2` and `s = 3`. -/
theorem mod4ControllerNNCS_alg_verified :
    ∃ bridge : ℤ → ℝ → Prop,
      Relation.ReflTransGen
        (AlgStep mod4ControllerNNCS.nextNNC mod4ControllerNNCS.nextEnv mod4Safe)
        (initialAlgState mod4Safe) (.verifiedDone bridge) := by
  let p₁ : ℤ → Prop := fun s ↦ 0 ≤ s ∧ s ≤ 2
  let p₂ : ℤ → Prop := fun s ↦ s = 3
  let ψ₁ : ℝ → Prop := fun a ↦ a = -1
  let ψ₂ : ℝ → Prop := fun a ↦ a = 1
  let ψ₀ : ℝ → Prop := fun a ↦ a = 1 ∨ a = -1
  have hpost0 : ψ₀ ∈ allPosts mod4ControllerNNCS.nextNNC mod4Safe := by
    rw [mem_allPosts_iff]
    intro s a hnnc _
    rw [mod4ControllerNNCS.nextNNC_iff] at hnnc
    change a = (if s = 3 then (1 : ℝ) else -1) at hnnc
    by_cases h3 : s = 3
    · simp only [h3, ↓reduceIte] at hnnc; exact Or.inl hnnc
    · simp only [h3, ↓reduceIte] at hnnc; exact Or.inr hnnc
  have hnot_env0 :
      ¬∀ s a s', mod4Safe s → ψ₀ a → mod4ControllerNNCS.nextEnv s a s' → mod4Safe s' := by
    intro h
    have h4 : mod4Safe 4 := h 3 (-1) 4 ((mod4Safe_iff 3).mpr ⟨by omega, by omega⟩) (Or.inr rfl)
      ((mod4EnvNext_iff 3 (-1) 4).mpr ⟨fun h0 ↦ by linarith, fun _ ↦ by omega⟩)
    rw [mod4Safe_iff] at h4
    omega
  have hnot_fals0 : ¬FalsifyingEnvCheck mod4ControllerNNCS.nextEnv mod4Safe mod4Safe ψ₀ := by
    rw [falsifyingEnvCheck_iff]
    intro h
    exact h 3 1 0 ((mod4Safe_iff 3).mpr ⟨by omega, by omega⟩) (Or.inl rfl)
      ((mod4EnvNext_iff 3 1 0).mpr ⟨fun _ ↦ rfl, fun hlt ↦ by linarith⟩)
      ((mod4Safe_iff 0).mpr ⟨by omega, by omega⟩)
  have hcover : ∀ s, mod4Safe s ↔ ∃ q ∈ [p₁, p₂], q s := by
    intro s
    simp only [mod4Safe_iff, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
      exists_eq_left, p₁, p₂]
    omega
  have hsat : ∀ q ∈ [p₁, p₂], ∃ s, q s := by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact ⟨0, by omega, by omega⟩
    · exact ⟨3, rfl⟩
  have hstep1 : AlgStep mod4ControllerNNCS.nextNNC mod4ControllerNNCS.nextEnv mod4Safe
      (initialAlgState mod4Safe) (.running [] [p₁, p₂]) := by
    rw [initialAlgState_eq]
    simpa only [List.nil_append] using
      AlgStep.split [] [] [] mod4Safe ψ₀ [p₁, p₂] hpost0 hnot_env0 hnot_fals0 hcover hsat
  have hpost1 : ψ₁ ∈ allPosts mod4ControllerNNCS.nextNNC p₁ := by
    rw [mem_allPosts_iff]
    intro s a hnnc hp1
    rw [mod4ControllerNNCS.nextNNC_iff] at hnnc
    change a = (if s = 3 then (1 : ℝ) else -1) at hnnc
    have hne : s ≠ 3 := by omega
    simp only [hne, ↓reduceIte] at hnnc
    exact hnnc
  have henv1 : ∀ s a s', p₁ s → ψ₁ a → mod4ControllerNNCS.nextEnv s a s' → mod4Safe s' := by
    intro s a s' hp1 hψ1 henv
    change a = -1 at hψ1
    change mod4EnvNext s a s' at henv
    rw [mod4EnvNext_iff] at henv
    have hs' : s' = s + 1 := henv.2 (by linarith)
    rw [mod4Safe_iff]
    omega
  have hstep2 : AlgStep mod4ControllerNNCS.nextNNC mod4ControllerNNCS.nextEnv mod4Safe
      (.running [] [p₁, p₂]) (.running [(p₁, ψ₁)] [p₂]) := by
    simpa only [List.nil_append] using
      AlgStep.verify [] [] [p₂] p₁ ψ₁ hpost1 henv1
  have hpost2 : ψ₂ ∈ allPosts mod4ControllerNNCS.nextNNC p₂ := by
    rw [mem_allPosts_iff]
    intro s a hnnc hp2
    rw [mod4ControllerNNCS.nextNNC_iff] at hnnc
    change a = (if s = 3 then (1 : ℝ) else -1) at hnnc
    change s = 3 at hp2
    simp only [hp2, ↓reduceIte] at hnnc
    exact hnnc
  have henv2 : ∀ s a s', p₂ s → ψ₂ a → mod4ControllerNNCS.nextEnv s a s' → mod4Safe s' := by
    intro s a s' _ hψ2 henv
    change a = 1 at hψ2
    change mod4EnvNext s a s' at henv
    rw [mod4EnvNext_iff] at henv
    have hs' : s' = 0 := henv.1 (by linarith)
    rw [mod4Safe_iff]
    omega
  have hstep3 : AlgStep mod4ControllerNNCS.nextNNC mod4ControllerNNCS.nextEnv mod4Safe
      (.running [(p₁, ψ₁)] [p₂]) (.running [(p₂, ψ₂), (p₁, ψ₁)] []) :=
    AlgStep.verify [(p₁, ψ₁)] [] [] p₂ ψ₂ hpost2 henv2
  have hstep4 : AlgStep mod4ControllerNNCS.nextNNC mod4ControllerNNCS.nextEnv mod4Safe
      (.running [(p₂, ψ₂), (p₁, ψ₁)] []) (.verifiedDone (bridgeOf [(p₂, ψ₂), (p₁, ψ₁)])) :=
    AlgStep.finish [(p₂, ψ₂), (p₁, ψ₁)]
  exact ⟨bridgeOf [(p₂, ψ₂), (p₁, ψ₁)],
    (((Relation.ReflTransGen.single hstep1).tail hstep2).tail hstep3).tail hstep4⟩

/-! ### Section 4.1: Hyperrectangles and Binary Midpoint Splitting (`main.tex:538-541`) -/

/-- A closed axis-aligned hyperrectangle `∏ᵢ [lo i, hi i]` in `ℝ^d` (`main.tex:538-541`). -/
@[ext]
structure Hyperrectangle (d : ℕ) where
  /-- Coordinatewise lower bounds. -/
  lo : Fin d → ℝ
  /-- Coordinatewise upper bounds. -/
  hi : Fin d → ℝ
  /-- Nonemptiness condition `lo i ≤ hi i` in every dimension. -/
  le : ∀ i, lo i ≤ hi i

namespace Hyperrectangle

/-- State predicate for membership in a hyperrectangle `B`. -/
def mem {d : ℕ} (B : Hyperrectangle d) (x : Fin d → ℝ) : Prop :=
  ∀ i : Fin d, B.lo i ≤ x i ∧ x i ≤ B.hi i

/-- Characterization of `B.mem x`. -/
theorem mem_iff {d : ℕ} (B : Hyperrectangle d) (x : Fin d → ℝ) :
    B.mem x ↔ ∀ i : Fin d, B.lo i ≤ x i ∧ x i ≤ B.hi i :=
  Iff.rfl

/-- Every hyperrectangle is satisfiable (nonempty), witnessed by its lower corner `B.lo`. -/
theorem nonempty {d : ℕ} (B : Hyperrectangle d) : ∃ x, B.mem x :=
  ⟨B.lo, fun i ↦ ⟨le_rfl, B.le i⟩⟩

/-- Binary midpoint split of hyperrectangle `B` along dimension `k` (`main.tex:540`),
dividing `[lo k, hi k]` into `[lo k, (lo k + hi k) / 2]` and `[(lo k + hi k) / 2, hi k]`. -/
noncomputable def splitDim {d : ℕ} (B : Hyperrectangle d) (k : Fin d) :
    Hyperrectangle d × Hyperrectangle d :=
  ( { lo := B.lo
      hi := Function.update B.hi k ((B.lo k + B.hi k) / 2)
      le := fun i ↦ by
        by_cases h : i = k
        · subst h
          simp only [Function.update_self]
          have := B.le i
          linarith
        · simp only [Function.update_of_ne h]
          exact B.le i },
    { lo := Function.update B.lo k ((B.lo k + B.hi k) / 2)
      hi := B.hi
      le := fun i ↦ by
        by_cases h : i = k
        · subst h
          simp only [Function.update_self]
          have := B.le i
          linarith
        · simp only [Function.update_of_ne h]
          exact B.le i } )

/-- Binary midpoint splitting along dimension `k` exactly covers `B` (`p ↔ p₁ ∨ p₂`). -/
theorem splitDim_cover {d : ℕ} (B : Hyperrectangle d) (k : Fin d) (x : Fin d → ℝ) :
    B.mem x ↔ (B.splitDim k).1.mem x ∨ (B.splitDim k).2.mem x := by
  rw [mem_iff, mem_iff, mem_iff]
  constructor
  · intro hx
    by_cases hm : x k ≤ (B.lo k + B.hi k) / 2
    · left
      intro i
      by_cases hi : i = k
      · subst hi
        exact ⟨(hx i).1, by simp only [splitDim, Function.update_self]; exact hm⟩
      · exact ⟨(hx i).1, by simp only [splitDim, Function.update_of_ne hi]; exact (hx i).2⟩
    · right
      intro i
      by_cases hi : i = k
      · subst hi
        exact ⟨by simp only [splitDim, Function.update_self]; linarith, (hx i).2⟩
      · exact ⟨by simp only [splitDim, Function.update_of_ne hi]; exact (hx i).1, (hx i).2⟩
  · rintro (h1 | h2) i
    · by_cases hi : i = k
      · subst hi
        have hki := h1 i
        simp only [splitDim, Function.update_self] at hki
        have := B.le i
        exact ⟨hki.1, by linarith⟩
      · have hki := h1 i
        simp only [splitDim, Function.update_of_ne hi] at hki
        exact hki
    · by_cases hi : i = k
      · subst hi
        have hki := h2 i
        simp only [splitDim, Function.update_self] at hki
        have := B.le i
        exact ⟨by linarith, hki.2⟩
      · have hki := h2 i
        simp only [splitDim, Function.update_of_ne hi] at hki
        exact hki

/-- Splitting the 1D interval `[1, 2]` yields `[1, 3/2]` and `[3/2, 2]` (`main.tex:540`). -/
theorem splitDim_unitInterval_example :
    let B : Hyperrectangle 1 := ⟨fun _ ↦ 1, fun _ ↦ 2, fun _ ↦ by norm_num⟩
    (B.splitDim 0).1.lo 0 = 1 ∧ (B.splitDim 0).1.hi 0 = 3 / 2 ∧
      (B.splitDim 0).2.lo 0 = 3 / 2 ∧ (B.splitDim 0).2.hi 0 = 2 := by
  refine ⟨rfl, ?_, ?_, rfl⟩ <;>
    simp only [splitDim, Function.update_self] <;> norm_num

/-- Recursively split a hyperrectangle along a list of dimensions `ks`. -/
noncomputable def splitAlongDims {d : ℕ} :
    List (Fin d) → Hyperrectangle d → List (Hyperrectangle d)
  | [], B => [B]
  | k :: ks, B => splitAlongDims ks (B.splitDim k).1 ++ splitAlongDims ks (B.splitDim k).2

/-- Splitting along `ks` produces `2 ^ ks.length` sub-hyperrectangles. -/
theorem splitAlongDims_length {d : ℕ} (ks : List (Fin d)) (B : Hyperrectangle d) :
    (splitAlongDims ks B).length = 2 ^ ks.length := by
  induction ks generalizing B with
  | nil => simp [splitAlongDims]
  | cons k ks ih =>
    simp only [splitAlongDims, List.length_append, List.length_cons, ih, pow_succ]
    omega

/-- The sub-hyperrectangles produced by `splitAlongDims ks B` exactly cover `B`. -/
theorem splitAlongDims_cover {d : ℕ} (ks : List (Fin d)) (B : Hyperrectangle d)
    (x : Fin d → ℝ) :
    B.mem x ↔ ∃ C ∈ splitAlongDims ks B, C.mem x := by
  induction ks generalizing B with
  | nil =>
    simp only [splitAlongDims, List.mem_singleton, exists_eq_left]
  | cons k ks ih =>
    rw [B.splitDim_cover k x, ih (B.splitDim k).1, ih (B.splitDim k).2]
    simp only [splitAlongDims, List.mem_append]
    constructor
    · rintro (⟨C, hC, hx⟩ | ⟨C, hC, hx⟩)
      · exact ⟨C, Or.inl hC, hx⟩
      · exact ⟨C, Or.inr hC, hx⟩
    · rintro ⟨C, hC | hC, hx⟩
      · exact Or.inl ⟨C, hC, hx⟩
      · exact Or.inr ⟨C, hC, hx⟩

/-- Full binary midpoint split across all `d` dimensions (`2^d` sub-hyperrectangles,
`main.tex:540`). -/
noncomputable def splitAll {d : ℕ} (B : Hyperrectangle d) : List (Hyperrectangle d) :=
  splitAlongDims (List.finRange d) B

/-- `splitAll B` yields `2^d` nonempty sub-hyperrectangles whose union equals `B` (valid for
Line 15 of Algorithm 1). -/
theorem splitAll_spec {d : ℕ} (B : Hyperrectangle d) :
    (B.splitAll).length = 2 ^ d ∧
      (∀ x, B.mem x ↔ ∃ C ∈ B.splitAll, C.mem x) ∧
      (∀ C ∈ B.splitAll, ∃ x, C.mem x) :=
  ⟨by rw [splitAll, splitAlongDims_length, List.length_finRange],
   fun x ↦ splitAlongDims_cover (List.finRange d) B x,
   fun C _ ↦ C.nonempty⟩

end Hyperrectangle

/-! ### Section 4.2: Deterministic and Non-Deterministic 2D Maze Case Studies (`main.tex:546`) -/

/-- Initial state hyperrectangle `0.3 ≤ x ≤ 0.4 ∧ 0.6 ≤ y ≤ 0.7` for the 2D maze
(`main.tex:555`). -/
noncomputable def mazeInitBox : Hyperrectangle 2 where
  lo i := if i = 0 then 3 / 10 else 6 / 10
  hi i := if i = 0 then 4 / 10 else 7 / 10
  le i := by fin_cases i <;> norm_num

/-- Candidate inductive invariant hyperrectangle `0.25 ≤ x ≤ 0.95 ∧ 0.55 ≤ y ≤ 0.95` for the 2D
maze (`main.tex:561, 597`). -/
noncomputable def mazeIndInvBox : Hyperrectangle 2 where
  lo i := if i = 0 then 25 / 100 else 55 / 100
  hi i := if i = 0 then 95 / 100 else 95 / 100
  le i := by fin_cases i <;> norm_num

/-- Safety region hyperrectangle `0.22 ≤ x ≤ 0.98 ∧ 0.54 ≤ y ≤ 0.98` for the 2D maze
(`main.tex:557`). -/
noncomputable def mazeSafeBox : Hyperrectangle 2 where
  lo i := if i = 0 then 22 / 100 else 54 / 100
  hi i := if i = 0 then 98 / 100 else 98 / 100
  le i := by fin_cases i <;> norm_num

/-- Condition (`eq:indinv_initial`) holds for the 2D maze candidate inductive invariant
(`main.tex:561`). -/
theorem maze_init_imp_indInv (x : Fin 2 → ℝ) (hx : mazeInitBox.mem x) :
    mazeIndInvBox.mem x := by
  rw [Hyperrectangle.mem_iff] at hx ⊢
  intro i
  have hi := hx i
  fin_cases i <;> dsimp [mazeInitBox, mazeIndInvBox] at hi ⊢ <;> constructor <;> linarith

/-- Condition (`eq:indinv_safety`) holds for the 2D maze candidate inductive invariant
(`main.tex:561`). -/
theorem maze_indInv_imp_safe (x : Fin 2 → ℝ) (hx : mazeIndInvBox.mem x) :
    mazeSafeBox.mem x := by
  rw [Hyperrectangle.mem_iff] at hx ⊢
  intro i
  have hi := hx i
  fin_cases i <;> dsimp [mazeIndInvBox, mazeSafeBox] at hi ⊢ <;> constructor <;> linarith

/-- Deterministic 2D maze NNCS (`main.tex:552-558`): `x' = x + 0.1 a`, `y' = y + 0.1 b`. -/
noncomputable def detMazeNNCS (fNN : (Fin 2 → ℝ) → (Fin 2 → ℝ)) :
    NNCS (Fin 2 → ℝ) (Fin 2 → ℝ) where
  init := mazeInitBox.mem
  fNN := fNN
  nextEnv s a s' := s' 0 = s 0 + (1 / 10) * a 0 ∧ s' 1 = s 1 + (1 / 10) * a 1
  deadlock_free s a := ⟨fun i ↦ s i + (1 / 10) * a i, rfl, rfl⟩

/-- Non-deterministic 2D maze NNCS (`main.tex:593-595`):
`x' = x + 0.1 c a`, `y' = y + 0.1 c b` for some `c ∈ [0.5, 1.0]`. -/
noncomputable def ndetMazeNNCS (fNN : (Fin 2 → ℝ) → (Fin 2 → ℝ)) :
    NNCS (Fin 2 → ℝ) (Fin 2 → ℝ) where
  init := mazeInitBox.mem
  fNN := fNN
  nextEnv s a s' :=
    ∃ c : ℝ, (1 / 2 : ℝ) ≤ c ∧ c ≤ 1 ∧
      s' 0 = s 0 + (1 / 10) * c * a 0 ∧ s' 1 = s 1 + (1 / 10) * c * a 1
  deadlock_free s a :=
    ⟨fun i ↦ s i + (1 / 10) * 1 * a i, 1, by norm_num, le_rfl, rfl, rfl⟩

/-- Inductiveness for the non-deterministic 2D maze implies inductiveness for the deterministic
2D maze with the same controller `fNN` (taking noise factor `c = 1`). -/
theorem ndetMaze_inductive_imp_detMaze_inductive (fNN : (Fin 2 → ℝ) → (Fin 2 → ℝ))
    {indInv : (Fin 2 → ℝ) → Prop}
    (hndet : (ndetMazeNNCS fNN).toSTS.IsInductive indInv) :
    (detMazeNNCS fNN).toSTS.IsInductive indInv := by
  rw [← monolithicInductive_iff_isInductive, monolithicInductive_iff] at hndet ⊢
  intro s a s' hs hnnc henv
  rw [(detMazeNNCS fNN).nextNNC_iff] at hnnc
  refine hndet s a s' hs ((ndetMazeNNCS fNN).nextNNC_iff s a |>.mpr hnnc) ?_
  refine ⟨1, by norm_num, le_rfl, ?_, ?_⟩
  · simpa only [mul_one] using henv.1
  · simpa only [mul_one] using henv.2

/-! ### Non-Degenerate 2-Layer ReLU `FeedForwardNN` Witnesses for Theorems 1–4 & Algorithm 1 -/

/-- Concrete 2-layer ReLU `FeedForwardNN 2` (`2 → 2 → 2`, hidden ReLU, affine output) computing
`(x, y) ↦ (ReLU(0.85 - x), ReLU(0.85 - y))`, navigating the 2D maze toward the goal region
`[0.8, 0.9] × [0.8, 0.9]` while keeping `mazeIndInvBox` invariant under noisy dynamics.
Exposed so `.width` reduces to `2` in dependent types. -/
@[expose]
noncomputable def safeMazeReLUNN : FeedForwardNN 2 :=
  FeedForwardNN.ofReLU
    (width := fun _ ↦ 2)
    (weight := fun i ↦ if i = 0 then -(1 : Matrix (Fin 2) (Fin 2) ℝ) else 1)
    (bias := fun i ↦ if i = 0 then fun _ ↦ 85 / 100 else fun _ ↦ 0)
    (outAct := id)

/-- Closed-form evaluation of `safeMazeReLUNN`: `f_NN(s)_i = ReLU(0.85 - s_i)`. -/
theorem safeMazeReLUNN_eval (s : Fin 2 → ℝ) (i : Fin 2) :
    safeMazeReLUNN.eval s i = relu (85 / 100 - s i) := by
  have h1 : safeMazeReLUNN.evalPrefix s (Fin.succ 0) = fun j ↦ relu (85 / 100 - s j) := by
    refine (safeMazeReLUNN.evalPrefix_succ s 0).trans ?_
    funext j
    have h0 : safeMazeReLUNN.evalPrefix s (Fin.castSucc 0) = s :=
      safeMazeReLUNN.evalPrefix_zero s
    rw [h0]
    change relu (Matrix.mulVec (-(1 : Matrix (Fin 2) (Fin 2) ℝ)) s j + 85 / 100) =
      relu (85 / 100 - s j)
    rw [Matrix.neg_mulVec, Matrix.one_mulVec]
    change relu (-s j + 85 / 100) = relu (85 / 100 - s j)
    ring_nf
  have h2 := safeMazeReLUNN.eval_succ s
  have hlast : (Fin.last 1 : Fin 2).castSucc = Fin.succ 0 := rfl
  rw [h2, hlast, h1]
  change Matrix.mulVec (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun j ↦ relu (85 / 100 - s j)) i + 0 =
    relu (85 / 100 - s i)
  rw [Matrix.one_mulVec, add_zero]

/-- `safeMazeReLUNN.eval` agrees with `TauCeti.Neuromanifold.MLPSpec.realize`. -/
theorem safeMazeReLUNN_eq_mlpSpec_realize (s : Fin 2 → ℝ) :
    safeMazeReLUNN.eval s =
      safeMazeReLUNN.toMLPSpec.realize safeMazeReLUNN.toMLPParameters s :=
  safeMazeReLUNN.eval_eq_mlpSpec_realize (fun _ ↦ rfl) s

/-- **Intended-domain compositional verification witness (Theorems 1, 2, 3 & Section 4.2)**:
for the non-deterministic 2D maze driven by the 2-layer ReLU controller `safeMazeReLUNN`,
there is a 4-piece decomposed generalized bridge predicate satisfying Theorems 3 and 1, proving
that `mazeIndInvBox` is inductive and `mazeSafeBox` is an invariant of `ndetMazeNNCS`. -/
theorem safeMazeReLUNN_ndet_safe_via_compositional :
    let M := ndetMazeNNCS safeMazeReLUNN.eval
    (∃ bridge : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop,
      NncCheck M.nextNNC mazeIndInvBox.mem bridge ∧
      EnvCheck M.nextEnv mazeIndInvBox.mem bridge) ∧
    M.toSTS.IsInductive mazeIndInvBox.mem ∧
    M.toSTS.IsInvariant mazeSafeBox.mem := by
  intro M
  let ps : Fin 4 → (Fin 2 → ℝ) → Prop
    | ⟨0, _⟩ => fun s ↦ (25 / 100 ≤ s 0 ∧ s 0 ≤ 85 / 100) ∧ (55 / 100 ≤ s 1 ∧ s 1 ≤ 85 / 100)
    | ⟨1, _⟩ => fun s ↦ (25 / 100 ≤ s 0 ∧ s 0 ≤ 85 / 100) ∧ (85 / 100 ≤ s 1 ∧ s 1 ≤ 95 / 100)
    | ⟨2, _⟩ => fun s ↦ (85 / 100 ≤ s 0 ∧ s 0 ≤ 95 / 100) ∧ (55 / 100 ≤ s 1 ∧ s 1 ≤ 85 / 100)
    | ⟨3, _⟩ => fun s ↦ (85 / 100 ≤ s 0 ∧ s 0 ≤ 95 / 100) ∧ (85 / 100 ≤ s 1 ∧ s 1 ≤ 95 / 100)
  let ψs : Fin 4 → (Fin 2 → ℝ) → Prop
    | ⟨0, _⟩ => fun a ↦ (0 ≤ a 0 ∧ a 0 ≤ 6 / 10) ∧ (0 ≤ a 1 ∧ a 1 ≤ 3 / 10)
    | ⟨1, _⟩ => fun a ↦ (0 ≤ a 0 ∧ a 0 ≤ 6 / 10) ∧ a 1 = 0
    | ⟨2, _⟩ => fun a ↦ a 0 = 0 ∧ (0 ≤ a 1 ∧ a 1 ≤ 3 / 10)
    | ⟨3, _⟩ => fun a ↦ a 0 = 0 ∧ a 1 = 0
  have hmem_iff : ∀ s : Fin 2 → ℝ,
      mazeIndInvBox.mem s ↔
        (25 / 100 ≤ s 0 ∧ s 0 ≤ 95 / 100) ∧ (55 / 100 ≤ s 1 ∧ s 1 ≤ 95 / 100) := by
    intro s
    rw [Hyperrectangle.mem_iff]
    constructor
    · intro h
      exact ⟨h 0, h 1⟩
    · rintro ⟨h0, h1⟩ i
      fin_cases i
      · exact h0
      · exact h1
  have hdecomp4 : IsDecomposition mazeIndInvBox.mem ps := by
    rw [isDecomposition_iff]
    intro s
    rw [hmem_iff]
    constructor
    · rintro ⟨j, hj⟩
      fin_cases j
      · rcases hj with ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
        exact ⟨⟨hx0, by linarith⟩, ⟨hy0, by linarith⟩⟩
      · rcases hj with ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
        exact ⟨⟨hx0, by linarith⟩, ⟨by linarith, hy1⟩⟩
      · rcases hj with ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
        exact ⟨⟨by linarith, hx1⟩, ⟨hy0, by linarith⟩⟩
      · rcases hj with ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
        exact ⟨⟨by linarith, hx1⟩, ⟨by linarith, hy1⟩⟩
    · rintro ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
      by_cases hx : s 0 ≤ 85 / 100 <;> by_cases hy : s 1 ≤ 85 / 100
      · exact ⟨⟨0, by omega⟩, ⟨hx0, hx⟩, ⟨hy0, hy⟩⟩
      · exact ⟨⟨1, by omega⟩, ⟨hx0, hx⟩, ⟨by linarith, hy1⟩⟩
      · exact ⟨⟨2, by omega⟩, ⟨by linarith, hx1⟩, ⟨hy0, hy⟩⟩
      · exact ⟨⟨3, by omega⟩, ⟨by linarith, hx1⟩, ⟨by linarith, hy1⟩⟩
  have hpost4 : ∀ j : Fin 4, ψs j ∈ allPosts M.nextNNC (ps j) := by
    intro j
    rw [mem_allPosts_iff]
    intro s a hnnc hpj
    rw [M.nextNNC_iff] at hnnc
    have ha0 : a 0 = relu (85 / 100 - s 0) := by
      rw [hnnc]; exact safeMazeReLUNN_eval s 0
    have ha1 : a 1 = relu (85 / 100 - s 1) := by
      rw [hnnc]; exact safeMazeReLUNN_eval s 1
    fin_cases j
    · rcases hpj with ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
      exact ⟨⟨ha0 ▸ relu_nonneg _, by rw [ha0, relu_of_nonneg (by linarith)]; linarith⟩,
             ⟨ha1 ▸ relu_nonneg _, by rw [ha1, relu_of_nonneg (by linarith)]; linarith⟩⟩
    · rcases hpj with ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
      exact ⟨⟨ha0 ▸ relu_nonneg _, by rw [ha0, relu_of_nonneg (by linarith)]; linarith⟩,
             by rw [ha1, relu_of_nonpos (by linarith)]⟩
    · rcases hpj with ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
      exact ⟨by rw [ha0, relu_of_nonpos (by linarith)],
             ⟨ha1 ▸ relu_nonneg _, by rw [ha1, relu_of_nonneg (by linarith)]; linarith⟩⟩
    · rcases hpj with ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
      exact ⟨by rw [ha0, relu_of_nonpos (by linarith)],
             by rw [ha1, relu_of_nonpos (by linarith)]⟩
  have henv4 : ∀ j : Fin 4, ∀ s a s',
      ps j s → ψs j a → M.nextEnv s a s' → mazeIndInvBox.mem s' := by
    intro j s a s' hpj hψj henv
    obtain ⟨c, hc0, hc1, hs0', hs1'⟩ := henv
    rw [hmem_iff]
    fin_cases j
    · rcases hpj with ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
      rcases hψj with ⟨⟨ha0, ha0'⟩, ⟨ha1, ha1'⟩⟩
      have hmul0 : 0 ≤ c * a 0 ∧ c * a 0 ≤ 6 / 10 :=
        ⟨mul_nonneg (by linarith) ha0, by nlinarith⟩
      have hmul1 : 0 ≤ c * a 1 ∧ c * a 1 ≤ 3 / 10 :=
        ⟨mul_nonneg (by linarith) ha1, by nlinarith⟩
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    · rcases hpj with ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
      rcases hψj with ⟨⟨ha0, ha0'⟩, ha1⟩
      have hmul0 : 0 ≤ c * a 0 ∧ c * a 0 ≤ 6 / 10 :=
        ⟨mul_nonneg (by linarith) ha0, by nlinarith⟩
      exact ⟨⟨by linarith, by linarith⟩, ⟨by rw [ha1] at hs1'; linarith,
        by rw [ha1] at hs1'; linarith⟩⟩
    · rcases hpj with ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
      rcases hψj with ⟨ha0, ⟨ha1, ha1'⟩⟩
      have hmul1 : 0 ≤ c * a 1 ∧ c * a 1 ≤ 3 / 10 :=
        ⟨mul_nonneg (by linarith) ha1, by nlinarith⟩
      exact ⟨⟨by rw [ha0] at hs0'; linarith, by rw [ha0] at hs0'; linarith⟩,
        ⟨by linarith, by linarith⟩⟩
    · rcases hpj with ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
      rcases hψj with ⟨ha0, ha1⟩
      exact ⟨⟨by rw [ha0] at hs0'; linarith, by rw [ha0] at hs0'; linarith⟩,
        ⟨by rw [ha1] at hs1'; linarith, by rw [ha1] at hs1'; linarith⟩⟩
  have hnnc : NncCheck M.nextNNC mazeIndInvBox.mem (disjBridge ps ψs) :=
    nnc_check_valid_by_construction hdecomp4 hpost4
  have henv : EnvCheck M.nextEnv mazeIndInvBox.mem (disjBridge ps ψs) :=
    envCheck_disjBridge_iff.mpr henv4
  exact ⟨⟨disjBridge ps ψs, hnnc, henv⟩,
    nncs_inductive_of_bridge M hnnc henv,
    nncs_safe_of_bridge M maze_init_imp_indInv hnnc henv maze_indInv_imp_safe⟩

/-- Concrete unsafe 2-layer ReLU `FeedForwardNN 2` (`2 → 2 → 2`, hidden ReLU, affine output)
computing `(x, y) ↦ (ReLU(x) + 1, ReLU(y) + 1)`, which violates `mazeIndInvBox` near the upper
boundary `x = 0.95`. Exposed so `.width` reduces to `2` in dependent types. -/
@[expose]
def unsafeMazeReLUNN : FeedForwardNN 2 :=
  FeedForwardNN.ofReLU
    (width := fun _ ↦ 2)
    (weight := fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ))
    (bias := fun i ↦ if i = 0 then fun _ ↦ 0 else fun _ ↦ 1)
    (outAct := id)

/-- Closed-form evaluation of `unsafeMazeReLUNN`: `f_NN(s)_i = ReLU(s_i) + 1`. -/
theorem unsafeMazeReLUNN_eval (s : Fin 2 → ℝ) (i : Fin 2) :
    unsafeMazeReLUNN.eval s i = relu (s i) + 1 := by
  have h1 : unsafeMazeReLUNN.evalPrefix s (Fin.succ 0) = fun j ↦ relu (s j) := by
    refine (unsafeMazeReLUNN.evalPrefix_succ s 0).trans ?_
    funext j
    have h0 : unsafeMazeReLUNN.evalPrefix s (Fin.castSucc 0) = s :=
      unsafeMazeReLUNN.evalPrefix_zero s
    rw [h0]
    change relu (Matrix.mulVec (1 : Matrix (Fin 2) (Fin 2) ℝ) s j + 0) = relu (s j)
    rw [Matrix.one_mulVec, add_zero]
  have h2 := unsafeMazeReLUNN.eval_succ s
  have hlast : (Fin.last 1 : Fin 2).castSucc = Fin.succ 0 := rfl
  rw [h2, hlast, h1]
  change Matrix.mulVec (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun j ↦ relu (s j)) i + 1 = relu (s i) + 1
  rw [Matrix.one_mulVec]

/-- **Intended-domain compositional falsification witness (Theorem 4 & Algorithm 1)**:
for the non-deterministic 2D maze driven by the 2-layer ReLU controller `unsafeMazeReLUNN`,
there is a satisfiable sub-hyperrectangle `fState ⊆ mazeIndInvBox` and output predicate `fPred`
satisfying all hypotheses of Theorem 4 (`falsifying_predicate`), disproving inductiveness of
`mazeIndInvBox`. -/
theorem unsafeMazeReLUNN_ndet_falsified_via_thm4 :
    let M := ndetMazeNNCS unsafeMazeReLUNN.eval
    ∃ (fState : (Fin 2 → ℝ) → Prop) (fPred : (Fin 2 → ℝ) → Prop),
      (∃ s, fState s) ∧
      (∀ s, fState s → mazeIndInvBox.mem s) ∧
      FalsifyingNncCheck M.nextNNC fState fPred ∧
      FalsifyingEnvCheck M.nextEnv mazeIndInvBox.mem fState fPred ∧
      ¬M.toSTS.IsInductive mazeIndInvBox.mem := by
  intro M
  let fBox : Hyperrectangle 2 :=
    ⟨fun i ↦ if i = 0 then 92 / 100 else 55 / 100,
     fun i ↦ if i = 0 then 95 / 100 else 95 / 100,
     by intro i; fin_cases i <;> norm_num⟩
  let fPred : (Fin 2 → ℝ) → Prop := fun a ↦ 1 ≤ a 0
  have hsat : ∃ s, fBox.mem s := fBox.nonempty
  have himp : ∀ s, fBox.mem s → mazeIndInvBox.mem s := by
    intro s hs
    rw [Hyperrectangle.mem_iff] at hs ⊢
    intro i
    have hi := hs i
    fin_cases i <;> dsimp [fBox, mazeIndInvBox] at hi ⊢ <;> constructor <;> linarith
  have hnnc : FalsifyingNncCheck M.nextNNC fBox.mem fPred := by
    rw [falsifyingNncCheck_iff]
    intro s a _ hrel
    rw [M.nextNNC_iff] at hrel
    have ha0 : a 0 = relu (s 0) + 1 := by
      rw [hrel]; exact unsafeMazeReLUNN_eval s 0
    have hr := relu_nonneg (s 0)
    change 1 ≤ a 0
    linarith
  have henv : FalsifyingEnvCheck M.nextEnv mazeIndInvBox.mem fBox.mem fPred := by
    rw [falsifyingEnvCheck_iff]
    intro s a s' hs ha henv hs'
    obtain ⟨c, hc0, _, hs0', _⟩ := henv
    rw [Hyperrectangle.mem_iff] at hs hs'
    have h0 := hs 0
    have h0' := hs' 0
    dsimp [fBox, mazeIndInvBox] at h0 h0'
    change 1 ≤ a 0 at ha
    nlinarith
  exact ⟨fBox.mem, fPred, hsat, himp, hnnc, henv,
    not_isInductive_of_falsifying M hsat himp hnnc henv⟩

end Papers.arxiv_2312_10842
