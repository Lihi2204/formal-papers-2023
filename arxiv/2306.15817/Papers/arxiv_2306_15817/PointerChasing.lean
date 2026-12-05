module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huacheng Yu, Wei Zhan, "Randomized vs.
   Deterministic Separation in Time-Space Tradeoffs of Multi-Output Functions",
   arXiv:2306.15817, https://arxiv.org/abs/2306.15817. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_15817.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pointer Chasing and Unbalanced Expanders (`\label{sect:2pc}`, Theorems 4.1 & 4.2)

This module formalizes Section 4.1 (`main.tex:274-325`) of Yu and Zhan (`arXiv:2306.15817`) under
standard Lean axioms:

* `thm_guv` (Theorem 4.1, `main.tex:280-282`): explicit
  Guruswami–Umans–Vadhan unbalanced `(k, 1)`-expanders `guvExpander α n k` on
  `Fin n × Fin m` with `|Γ_{α, n, k}| = Õ(n)` and `m = Õ(k^(1 + α))`, proved unconditionally
  via the Parvaresh–Vardy construction in `PaperLib`.
* `exists_oblivious_twoPC_of_expanderMatching`: explicit compilation of Algorithm 1
  (`\label{alg1}`, `main.tex:296-315`) converting any deterministic oblivious branching program
  for `(α, n, k)`-ExpanderMatching into a deterministic oblivious multi-output branching program
  for `2-StepPointerChasing`.
* `thm_2pc` (Theorem 4.2, `main.tex:290-322`): black-box time-space tradeoff
  reduction from `2-PC` (`S' = Õ(S)`, `T' = Õ(√(n^(3 + α) / S))`) to `(α, n, k)`-ExpanderMatching
  (`S₀ = Õ(1)`, `T₀ = Õ(k)`).
* `thm_2pc_separation_barrier` (`main.tex:324`): direct contrapositive corollary showing that any
  `T² · S ≥ Ω(n^(3 + ε))` deterministic oblivious lower bound for `2-PC` implies a super-linear
  deterministic oblivious time-space lower bound for `(ε / 2, n, k)`-ExpanderMatching.
* `thm_2pc_nonvacuity`: unconditional non-degenerate witness verifying Algorithm 1 on `n ≥ 4`.
-/

public section

namespace Papers.arxiv_2306_15817

open PaperLib

/-! ### Theorem 4.1: Guruswami–Umans–Vadhan unbalanced expanders -/

/-- **Theorem 4.1 (`\label{thm:guv}`, `main.tex:280-282`, Guruswami–Umans–Vadhan 2009).**
For every constant `α > 0`, there exist `C > 0` and polylogarithmic exponents `d₁ d₂ : ℕ` such
that for every `n : ℕ` and `k ≤ n`, the explicitly constructed bipartite graph
`guvExpander α n k ⊆ Fin n × Fin (guvRightSize α n k)` is a `(k, 1)`-expander with
`|guvExpander α n k| ≤ C · n · (log₂(n + 2))^d₁ = Õ(n)` and
`m = guvRightSize α n k ≤ C · (log₂(n + 2))^d₂ · k^(1 + α) = Õ(k^(1 + α))`. -/
theorem thm_guv {α : ℝ} (hα : 0 < α) :
    ∃ (C : ℝ) (d₁ d₂ : ℕ), 0 < C ∧
      ∀ (n k : ℕ), k ≤ n →
        IsBipartiteExpander (guvExpander α n k) k 1 ∧
        ((guvExpander α n k).card : ℝ) ≤ C * (n : ℝ) * (Real.logb 2 ((n : ℝ) + 2)) ^ d₁ ∧
        (guvRightSize α n k : ℝ) ≤
          C * (Real.logb 2 ((n : ℝ) + 2)) ^ d₂ * (k : ℝ) ^ (1 + α) :=
  PaperLib.exists_polylog_bounds_guvExpander hα

/-! ### Compositional oblivious instruction lists and compilation to `LayeredBranchingProgram` -/

/-- One oblivious instruction over a uniform finite register state `σ`: queries a fixed input
coordinate `query : ι`, updates the register state via `update`, and emits `emit`. -/
private structure OblivInstr (σ ι D Out : Type*) where
  query : ι
  update : σ → D → σ
  emit : σ → D → List Out

/-- Execute a list of oblivious instructions from initial state `s` on input `f : ι → D`,
returning `(finalState, emittedOutputs)`. -/
private def execObliv {σ ι D Out : Type*} (f : ι → D) :
    List (OblivInstr σ ι D Out) → σ → σ × List Out
  | [], s => (s, [])
  | cmd :: rest, s =>
    let d := f cmd.query
    let r := execObliv f rest (cmd.update s d)
    (r.1, cmd.emit s d ++ r.2)

@[simp]
private theorem execObliv_nil {σ ι D Out : Type*} (f : ι → D) (s : σ) :
    execObliv f ([] : List (OblivInstr σ ι D Out)) s = (s, []) :=
  rfl

@[simp]
private theorem execObliv_cons {σ ι D Out : Type*} (f : ι → D)
    (cmd : OblivInstr σ ι D Out) (rest : List (OblivInstr σ ι D Out)) (s : σ) :
    execObliv f (cmd :: rest) s =
      let r := execObliv f rest (cmd.update s (f cmd.query))
      (r.1, cmd.emit s (f cmd.query) ++ r.2) :=
  rfl

private theorem execObliv_append {σ ι D Out : Type*} (f : ι → D)
    (p₁ p₂ : List (OblivInstr σ ι D Out)) (s : σ) :
    execObliv f (p₁ ++ p₂) s =
      let r₁ := execObliv f p₁ s
      let r₂ := execObliv f p₂ r₁.1
      (r₂.1, r₁.2 ++ r₂.2) := by
  induction p₁ generalizing s with
  | nil => simp
  | cons cmd rest ih =>
    simp [ih, List.append_assoc]

/-- If every sub-program `g a` leaves the state satisfying a pure state transformation
`(gState a s)` and emits nothing, then `l.flatMap g` folds `gState` and emits nothing. -/
private theorem execObliv_flatMap_silent {α σ ι D Out : Type*} (f : ι → D)
    (l : List α) (g : α → List (OblivInstr σ ι D Out)) (gState : α → σ → σ)
    (hg : ∀ a s, execObliv f (g a) s = (gState a s, [])) (s : σ) :
    execObliv f (l.flatMap g) s = (l.foldl (fun st a ↦ gState a st) s, []) := by
  induction l generalizing s with
  | nil => rfl
  | cons a rest ih =>
    rw [List.flatMap_cons, execObliv_append, hg a s]
    simpa using ih (gState a s)

/-- Membership in the emitted list of `l.flatMap g` when each `g a` starts from an arbitrary
state and its emission predicate depends only on `a` (preserving a state invariant `Inv`). -/
private theorem mem_execObliv_flatMap_iff {α σ ι D Out : Type*} (f : ι → D)
    (l : List α) (g : α → List (OblivInstr σ ι D Out)) (Inv : σ → Prop)
    (Emit : α → Out → Prop)
    (hpres : ∀ a ∈ l, ∀ s, Inv s → Inv (execObliv f (g a) s).1)
    (hemit : ∀ a ∈ l, ∀ s o, Inv s → (o ∈ (execObliv f (g a) s).2 ↔ Emit a o)) :
    ∀ {s : σ}, Inv s → ∀ o : Out,
      o ∈ (execObliv f (l.flatMap g) s).2 ↔ ∃ a ∈ l, Emit a o := by
  induction l with
  | nil =>
    intro s _ o
    simp
  | cons a rest ih =>
    intro s hs o
    have ha : a ∈ a :: rest := List.mem_cons_self
    have hpres' : ∀ b ∈ rest, ∀ st, Inv st → Inv (execObliv f (g b) st).1 :=
      fun b hb ↦ hpres b (List.mem_cons_of_mem a hb)
    have hemit' : ∀ b ∈ rest, ∀ st x, Inv st → (x ∈ (execObliv f (g b) st).2 ↔ Emit b x) :=
      fun b hb ↦ hemit b (List.mem_cons_of_mem a hb)
    rw [List.flatMap_cons, execObliv_append, List.mem_append,
      hemit a ha s o hs, ih hpres' hemit' (hpres a ha s hs) o, List.exists_mem_cons_iff]

/-- Invariant preservation across `l.flatMap g`. -/
private theorem inv_execObliv_flatMap {α σ ι D Out : Type*} (f : ι → D)
    (l : List α) (g : α → List (OblivInstr σ ι D Out)) (Inv : σ → Prop)
    (hpres : ∀ a ∈ l, ∀ s, Inv s → Inv (execObliv f (g a) s).1) :
    ∀ {s : σ}, Inv s → Inv (execObliv f (l.flatMap g) s).1 := by
  induction l with
  | nil => exact fun hs ↦ hs
  | cons a rest ih =>
    intro s hs
    rw [List.flatMap_cons, execObliv_append]
    exact ih (fun b hb ↦ hpres b (List.mem_cons_of_mem a hb))
      (hpres a List.mem_cons_self s hs)

/-- Length upper bound for `l.flatMap g` when each block has length at most `B`. -/
private theorem length_flatMap_le {α β : Type*} (l : List α) (g : α → List β) (B : ℕ)
    (hB : ∀ a ∈ l, (g a).length ≤ B) :
    (l.flatMap g).length ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul, add_comm _ B]
    exact Nat.add_le_add (hB a List.mem_cons_self)
      (ih fun b hb ↦ hB b (List.mem_cons_of_mem a hb))

/-- Compile an oblivious instruction list `prog` over uniform finite state `σ` into a
deterministic oblivious `LayeredBranchingProgram`. -/
private noncomputable def compileObliv {σ ι D Out : Type*} [Fintype σ]
    (init : σ) (prog : List (OblivInstr σ ι D Out)) :
    LayeredBranchingProgram ι D Out :=
  LayeredBranchingProgram.ofUniformState prog.length init
    (fun t _ ↦ (prog.get t).query)
    (fun t s d ↦ (prog.get t).update s d)
    (fun t s d ↦ (prog.get t).emit s d)

private theorem isOblivious_compileObliv {σ ι D Out : Type*} [Fintype σ]
    (init : σ) (prog : List (OblivInstr σ ι D Out)) :
    (compileObliv init prog).IsOblivious :=
  LayeredBranchingProgram.isOblivious_ofUniformState _ _ _ _ _

private theorem hasTimeSpace_compileObliv {σ ι D Out : Type*} [Fintype σ]
    {S T : ℕ} (init : σ) (prog : List (OblivInstr σ ι D Out))
    (hS : Fintype.card σ ≤ 2 ^ S) (hT : prog.length ≤ T) :
    (compileObliv init prog).HasTimeSpace S T :=
  LayeredBranchingProgram.hasTimeSpace_ofUniformState _ _ _ _ _ hS hT

private theorem execObliv_drop_eq {σ ι D Out : Type*} (f : ι → D)
    (prog : List (OblivInstr σ ι D Out)) (init : σ) :
    ∀ (d : ℕ),
      let st := LayeredBranchingProgram.uniformStateAt prog.length init
        (fun t _ ↦ (prog.get t).query) (fun t s d ↦ (prog.get t).update s d) f
      ∀ o : Out,
        o ∈ (execObliv f (prog.drop (prog.length - d))
          (st ⟨prog.length - d, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩)).2 ↔
        ∃ (t : Fin prog.length), prog.length - d ≤ t.val ∧
          o ∈ (prog.get t).emit (st t.castSucc) (f (prog.get t).query) := by
  intro d st o
  induction d with
  | zero =>
    have h0 : prog.drop (prog.length - 0) = [] := by simp
    rw [h0, execObliv_nil]
    simp only [Nat.sub_zero, List.not_mem_nil, false_iff, not_exists, not_and]
    intro t ht; exact absurd t.isLt (not_lt_of_ge ht)
  | succ d ih =>
    by_cases hlt : d < prog.length
    · have hsub : prog.length - (d + 1) < prog.length := by omega
      let t₀ : Fin prog.length := ⟨prog.length - (d + 1), hsub⟩
      have hnext : prog.length - (d + 1) + 1 = prog.length - d := by omega
      have hdrop : prog.drop (prog.length - (d + 1)) =
        prog.get t₀ :: prog.drop (prog.length - d) := by
        rw [← hnext]; exact List.drop_eq_getElem_cons hsub
      have hst_next : (prog.get t₀).update (st t₀.castSucc) (f (prog.get t₀).query) =
          st ⟨prog.length - d, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩ := by
        have hsucc : t₀.succ = ⟨prog.length - d, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩ :=
          Fin.ext hnext
        rw [← hsucc]
        exact (LayeredBranchingProgram.uniformStateAt_succ prog.length init
          (fun t _ ↦ (prog.get t).query) (fun t s d ↦ (prog.get t).update s d) f t₀).symm
      rw [hdrop, execObliv_cons, List.mem_append]
      change o ∈ (prog.get t₀).emit (st t₀.castSucc) (f (prog.get t₀).query) ∨
        o ∈ (execObliv f (prog.drop (prog.length - d))
          ((prog.get t₀).update (st t₀.castSucc) (f (prog.get t₀).query))).2 ↔ _
      rw [hst_next, ih]
      constructor
      · rintro (h0 | ⟨t, ht, h⟩)
        · exact ⟨t₀, le_rfl, h0⟩
        · exact ⟨t, by omega, h⟩
      · rintro ⟨t, ht, h⟩
        by_cases heq : t = t₀
        · subst heq; exact Or.inl h
        · have hne : t.val ≠ t₀.val := fun e ↦ heq (Fin.ext e)
          exact Or.inr ⟨t, by dsimp [t₀] at hne; omega, h⟩
    · have heq : prog.length - (d + 1) = prog.length - d := by omega
      simpa only [heq] using ih

private theorem mem_pathOutputs_compileObliv {σ ι D Out : Type*} [Fintype σ] [DecidableEq Out]
    (init : σ) (prog : List (OblivInstr σ ι D Out)) (f : ι → D) (o : Out) :
    o ∈ (compileObliv init prog).pathOutputs f ↔ o ∈ (execObliv f prog init).2 := by
  rw [compileObliv, LayeredBranchingProgram.mem_pathOutputs_ofUniformState]
  have h0 := execObliv_drop_eq f prog init prog.length o
  let st := LayeredBranchingProgram.uniformStateAt prog.length init
    (fun t _ ↦ (prog.get t).query) (fun t s d ↦ (prog.get t).update s d) f
  have hinit : st ⟨0, Nat.lt_succ_of_le (Nat.zero_le _)⟩ = init :=
    LayeredBranchingProgram.uniformStateAt_zero _ _ _ _ _
  simp only [Nat.sub_self, List.drop_zero, Nat.zero_le, true_and] at h0
  change _ ∈ (execObliv f prog (st ⟨0, _⟩)).2 ↔ _ at h0
  rw [hinit] at h0
  exact h0.symm

/-! ### Algorithm 1 (`\label{alg1}`, `main.tex:296-315`) compilation -/

/-- Register state of Algorithm 1: `uReg i ∈ [n] ∪ {⊥}` stores the `(α, n, k)`-ExpanderMatching
answer for slot `i ∈ [S]`, `fuReg i ∈ [n] ∪ {⊥}` stores its attached image `f(u_i)`, and
`subSt ∈ Fin W` runs each oblivious ExpanderMatching instance sequentially. -/
private abbrev Alg1State (n S W : ℕ) :=
  (Fin S → Option (Fin n)) × (Fin S → Option (Fin n)) × Fin W

/-- Execute an oblivious `Q : TerminalBranchingProgram (Fin n) (Fin n) (Option (Fin n))` in the
`subSt` register and store its output into `uReg i` (clearing `fuReg i` to `none`). -/
private def runOblivTerminalSlot {n S W : ℕ} (hn : 1 ≤ n) (hWpos : 0 < W)
    (i : Fin S) (Q : TerminalBranchingProgram (Fin n) (Fin n) (Option (Fin n)))
    (hQ : Q.IsOblivious) (hW : ∀ t, Q.width t ≤ W) :
    List (OblivInstr (Alg1State n S W) (Fin n) (Fin n) (Fin n × Fin n)) :=
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let x₀ : Fin n := ⟨0, hn⟩
  let initCmd : OblivInstr (Alg1State n S W) (Fin n) (Fin n) (Fin n × Fin n) :=
    { query := x₀
      update := fun s _ ↦ (s.1, s.2.1, Q.start.castLE (hW 0))
      emit := fun _ _ ↦ [] }
  let bodyCmds : List (OblivInstr (Alg1State n S W) (Fin n) (Fin n) (Fin n × Fin n)) :=
    (List.finRange Q.time).map fun t ↦
      { query := Q.obliviousQuery hQ t
        update := fun s d ↦ (s.1, s.2.1, Q.stepUniform W hW t s.2.2 d)
        emit := fun _ _ ↦ [] }
  let storeCmd : OblivInstr (Alg1State n S W) (Fin n) (Fin n) (Fin n × Fin n) :=
    { query := x₀
      update := fun s _ ↦
        (Function.update s.1 i (Q.outputUniform W none s.2.2),
         Function.update s.2.1 i none,
         ⟨0, hWpos⟩)
      emit := fun _ _ ↦ [] }
  [initCmd] ++ bodyCmds ++ [storeCmd]

private theorem execObliv_runOblivTerminalSlot {n S W : ℕ} (hn : 1 ≤ n) (hWpos : 0 < W)
    (i : Fin S) (Q : TerminalBranchingProgram (Fin n) (Fin n) (Option (Fin n)))
    (hQ : Q.IsOblivious) (hW : ∀ t, Q.width t ≤ W)
    (f : Fin n → Fin n) (s : Alg1State n S W) :
    execObliv f (runOblivTerminalSlot hn hWpos i Q hQ hW) s =
      ((Function.update s.1 i (Q.eval f), Function.update s.2.1 i none, ⟨0, hWpos⟩), []) := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let stepCmd : Fin Q.time → OblivInstr (Alg1State n S W) (Fin n) (Fin n) (Fin n × Fin n) :=
    fun t ↦
      { query := Q.obliviousQuery hQ t
        update := fun st d ↦ (st.1, st.2.1, Q.stepUniform W hW t st.2.2 d)
        emit := fun _ _ ↦ [] }
  have hbody : ∀ (d : ℕ),
      execObliv f (((List.finRange Q.time).drop (Q.time - d)).map stepCmd)
        (s.1, s.2.1,
          (Q.stateAt f ⟨Q.time - d, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩).castLE (hW _)) =
      ((s.1, s.2.1, (Q.stateAt f (Fin.last Q.time)).castLE (hW _)), []) := by
    intro d
    induction d with
    | zero =>
      have hdrop : (List.finRange Q.time).drop (Q.time - 0) = [] := by
        simp [List.drop_eq_nil_of_le]
      rw [hdrop, List.map_nil, execObliv_nil]; rfl
    | succ d ih =>
      by_cases hlt : d < Q.time
      · have hsub : Q.time - (d + 1) < (List.finRange Q.time).length := by
          rw [List.length_finRange]; omega
        let t₀ : Fin Q.time := ⟨Q.time - (d + 1), by omega⟩
        rw [List.drop_eq_getElem_cons hsub, List.map_cons, execObliv_cons]
        have hget : (List.finRange Q.time)[Q.time - (d + 1)] = t₀ := by simp [t₀]
        rw [hget]
        dsimp only [stepCmd]
        have hstep := Q.stepUniform_obliviousQuery hQ W hW f t₀
        have hsucc : t₀.succ = ⟨Q.time - d, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩ := by
          ext; dsimp [t₀]; omega
        have hstep' : Q.stepUniform W hW t₀
            ((Q.stateAt f ⟨Q.time - (d + 1),
              Nat.lt_succ_of_le (Nat.sub_le Q.time (d + 1))⟩).castLE (hW _))
            (f (Q.obliviousQuery hQ t₀)) =
            (Q.stateAt f ⟨Q.time - d,
              Nat.lt_succ_of_le (Nat.sub_le Q.time d)⟩).castLE (hW _) := by
          refine hstep.trans (Fin.ext ?_)
          simp only [Fin.val_castLE]
          exact congrArg (fun idx ↦ (Q.stateAt f idx).val) hsucc
        have hidx_next : Q.time - (d + 1) + 1 = Q.time - d := by omega
        rw [hstep', hidx_next, ih, List.nil_append]
      · have h1 : Q.time - (d + 1) = 0 := by omega
        have h2 : Q.time - d = 0 := by omega
        have hf1 : (⟨Q.time - (d + 1), Nat.lt_succ_of_le (Nat.sub_le Q.time (d + 1))⟩ :
            Fin (Q.time + 1)) = 0 := Fin.ext h1
        have hf2 : (⟨Q.time - d, Nat.lt_succ_of_le (Nat.sub_le Q.time d)⟩ :
            Fin (Q.time + 1)) = 0 := Fin.ext h2
        have hcast : (Q.stateAt f ⟨Q.time - (d + 1),
            Nat.lt_succ_of_le (Nat.sub_le Q.time (d + 1))⟩).castLE (hW _) =
            (Q.stateAt f ⟨Q.time - d,
            Nat.lt_succ_of_le (Nat.sub_le Q.time d)⟩).castLE (hW _) :=
          Fin.ext (by simp only [Fin.val_castLE]; rw [hf1, hf2])
        have hd_eq : List.drop (Q.time - (d + 1)) (List.finRange Q.time) =
            List.drop (Q.time - d) (List.finRange Q.time) := by rw [h1, h2]
        rw [hcast, hd_eq]
        exact ih
  dsimp only [runOblivTerminalSlot]
  rw [List.append_assoc, execObliv_append, execObliv_cons, execObliv_nil]
  dsimp only [List.append_nil]
  rw [execObliv_append]
  have h0 := hbody Q.time
  have hstart : (Q.stateAt f ⟨Q.time - Q.time,
      Nat.lt_succ_of_le (Nat.sub_le Q.time Q.time)⟩).castLE (hW _) =
      Q.start.castLE (hW 0) := by
    have hz : (⟨Q.time - Q.time, Nat.lt_succ_of_le (Nat.sub_le Q.time Q.time)⟩ :
        Fin (Q.time + 1)) = 0 := Fin.ext (Nat.sub_self Q.time)
    refine Fin.ext ?_
    simp only [Fin.val_castLE]
    rw [hz, TerminalBranchingProgram.stateAt_zero]
  rw [hstart] at h0
  simp only [Nat.sub_self, List.drop_zero] at h0
  rw [h0]
  dsimp only [execObliv_cons, execObliv_nil, List.nil_append]
  rw [Q.outputUniform_stateAt W hW none f]

private theorem length_runOblivTerminalSlot {n S W : ℕ} (hn : 1 ≤ n) (hWpos : 0 < W)
    (i : Fin S) (Q : TerminalBranchingProgram (Fin n) (Fin n) (Option (Fin n)))
    (hQ : Q.IsOblivious) (hW : ∀ t, Q.width t ≤ W) :
    (runOblivTerminalSlot hn hWpos i Q hQ hW).length = Q.time + 2 := by
  simp [runOblivTerminalSlot]

/-- **Concrete Algorithm 1 compilation (`\label{alg1}`, `main.tex:296-321`).**
For any `α : ℝ`, `n, S, k ≥ 1` with `k ≤ n`, and any deterministic oblivious `(S₀, T₀)`-program
`P` computing `(α, n, k)`-ExpanderMatching, Algorithm 1 yields a deterministic oblivious
layered branching program computing `2-StepPointerChasing` on `Fin n → Fin n` in space
`2 · S · (⌊log₂(n + 1)⌋ + 1) + S₀` and time
`⌈⌈n / k⌉ / S⌉ · (m · S · (T₀ + k + 2) + |Γ_{α, n, k}|)`. -/
theorem exists_oblivious_twoPC_of_expanderMatching (α : ℝ) {n S k S₀ T₀ : ℕ}
    (hn : 1 ≤ n) (hS : 1 ≤ S) (hk : 1 ≤ k) (hkn : k ≤ n)
    (P : TerminalBranchingProgram (Fin k ⊕ Unit)
      (Fin n ⊕ Fin (guvRightSize α n k)) (Option (Fin n)))
    (hPTS : P.HasTimeSpace S₀ T₀) (hPobl : P.IsOblivious)
    (hPcomp : ComputesExpanderMatching α n k P) :
    ∃ Q : LayeredBranchingProgram (Fin n) (Fin n) (Fin n × Fin n),
      Q.HasTimeSpace
        (2 * S * (Nat.log 2 (n + 1) + 1) + S₀)
        ((((n + k - 1) / k + S - 1) / S) *
          (guvRightSize α n k * S * (T₀ + k + 2) + (guvExpander α n k).card)) ∧
      Q.IsOblivious ∧
      Q.ComputesVec (twoStepPointerChasing (n := n)) := by
  let m : ℕ := guvRightSize α n k
  let Γ : Finset (Fin n × Fin m) := guvExpander α n k
  have hΓ_exp : IsBipartiteVertexExpander Γ k 1 :=
    PaperLib.isBipartiteVertexExpander_guvExpander α hkn
  let W : ℕ := 2 ^ S₀
  have hWpos : 0 < W := Nat.two_pow_pos S₀
  rcases (TerminalBranchingProgram.hasTimeSpace_iff P).mp hPTS with ⟨hPT, hPW⟩
  let x₀ : Fin n := ⟨0, hn⟩
  let j₀ : Fin k := ⟨0, hk⟩
  -- Partition `Fin n` into `nBlocks = ⌈n / k⌉` padded blocks `blockFn b : Fin k → Fin n`.
  let nBlocks : ℕ := (n + k - 1) / k
  let nStages : ℕ := (nBlocks + S - 1) / S
  let blockFn : ℕ → Fin k → Fin n := fun b j ↦
    if h : b * k + j.val < n then ⟨b * k + j.val, h⟩ else x₀
  -- Specialize `P` to `(f ∘ blockFn b, y)` for each block `b` and right vertex `y : Fin m`.
  let specP : ℕ → Fin m → TerminalBranchingProgram (Fin n) (Fin n) (Option (Fin n)) :=
    fun b y ↦
      ((P.fixRight (fun () ↦ Sum.inr y) j₀).mapDomain Sum.inl).rename (blockFn b)
  have hspec_obl : ∀ b y, (specP b y).IsOblivious := fun _ _ ↦
    TerminalBranchingProgram.isOblivious_rename _ _
      (TerminalBranchingProgram.isOblivious_mapDomain _ _
        (TerminalBranchingProgram.isOblivious_fixRight _ _ hPobl))
  have hspec_W : ∀ b y t, (specP b y).width t ≤ W := fun _ _ t ↦ hPW t
  have hspec_eval : ∀ b y (f : Fin n → Fin n),
      (specP b y).eval f = expanderMatching α n k (f ∘ blockFn b) y := by
    intro b y f
    dsimp only [specP]
    rw [TerminalBranchingProgram.eval_rename, TerminalBranchingProgram.eval_mapDomain,
      TerminalBranchingProgram.eval_fixRight, ← hPcomp (f ∘ blockFn b) y]
    congr 1; funext z; cases z with | inl j => rfl | inr u => cases u; rfl
  -- Three inner loops of Algorithm 1 for fixed `(stg, y)`.
  let clearSlot : Fin S → List (OblivInstr (Alg1State n S W) (Fin n) (Fin n) (Fin n × Fin n)) :=
    fun i ↦
      [{ query := x₀
         update := fun s _ ↦ (Function.update s.1 i none, Function.update s.2.1 i none, ⟨0, hWpos⟩)
         emit := fun _ _ ↦ [] }]
  let loopA : ℕ → Fin m → List (OblivInstr (Alg1State n S W) (Fin n) (Fin n) (Fin n × Fin n)) :=
    fun stg y ↦
      (List.finRange S).flatMap fun i ↦
        if stg * S + i.val < nBlocks then
          runOblivTerminalSlot hn hWpos i (specP (stg * S + i.val) y)
            (hspec_obl _ _) (hspec_W _ _)
        else
          clearSlot i
  let nbrSet : Fin m → Finset (Fin n) := fun y ↦ Finset.univ.filter fun v ↦ (v, y) ∈ Γ
  let loopB : Fin m → List (OblivInstr (Alg1State n S W) (Fin n) (Fin n) (Fin n × Fin n)) :=
    fun y ↦
      (nbrSet y).toList.map fun v ↦
        { query := v
          update := fun s d ↦
            (s.1, (fun i ↦ if s.1 i = some v then some d else s.2.1 i), s.2.2)
          emit := fun _ _ ↦ [] }
  let loopC : ℕ → List (OblivInstr (Alg1State n S W) (Fin n) (Fin n) (Fin n × Fin n)) :=
    fun stg ↦
      (List.finRange S).flatMap fun i ↦
        if stg * S + i.val < nBlocks then
          (List.finRange k).map fun j ↦
            let x := blockFn (stg * S + i.val) j
            { query := x
              update := fun s _ ↦ s
              emit := fun s d ↦
                match s.1 i, s.2.1 i with
                | some u, some w => if d = u then [(x, w)] else []
                | _, _ => [] }
        else []
  let iterProg : ℕ → Fin m →
      List (OblivInstr (Alg1State n S W) (Fin n) (Fin n) (Fin n × Fin n)) :=
    fun stg y ↦ loopA stg y ++ loopB y ++ loopC stg
  let stageProg : ℕ → List (OblivInstr (Alg1State n S W) (Fin n) (Fin n) (Fin n × Fin n)) :=
    fun stg ↦ (List.finRange m).flatMap (iterProg stg)
  let fullProg : List (OblivInstr (Alg1State n S W) (Fin n) (Fin n) (Fin n × Fin n)) :=
    (List.range nStages).flatMap stageProg
  let initSt : Alg1State n S W := (fun _ ↦ none, fun _ ↦ none, ⟨0, hWpos⟩)
  let Q := compileObliv initSt fullProg
  -- 1. Space bound: `|(Option (Fin n))^S × (Option (Fin n))^S × Fin W| ≤ 2^(2 S L + S₀)`.
  have hspace : Fintype.card (Alg1State n S W) ≤
      2 ^ (2 * S * (Nat.log 2 (n + 1) + 1) + S₀) := by
    let L := Nat.log 2 (n + 1) + 1
    have hn1 : n + 1 ≤ 2 ^ L := (Nat.lt_pow_succ_log_self Nat.one_lt_two (n + 1)).le
    simp only [Alg1State, Fintype.card_prod, Fintype.card_pi, Fintype.card_option,
      Fintype.card_fin, Finset.prod_const, Finset.card_univ]
    calc (n + 1) ^ S * ((n + 1) ^ S * W)
        = (n + 1) ^ (2 * S) * 2 ^ S₀ := by dsimp [W]; rw [two_mul, pow_add]; ring
      _ ≤ (2 ^ L) ^ (2 * S) * 2 ^ S₀ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hn1 _)
      _ = 2 ^ (2 * S * L + S₀) := by rw [← pow_mul, mul_comm L (2 * S), ← pow_add]
  -- 2. Time bound: `fullProg.length ≤ nStages * (m * S * (T₀ + k + 2) + Γ.card)`.
  have hsum_nbrs : (∑ y : Fin m, (nbrSet y).card) = Γ.card := by
    let byRight : Fin m → Finset (Fin n × Fin m) := fun y ↦ (nbrSet y).map
      ⟨fun v ↦ (v, y), fun _ _ h ↦ (Prod.mk.inj h).1⟩
    have hcard : ∀ y : Fin m, (nbrSet y).card = (byRight y).card := fun y ↦
      (Finset.card_map _).symm
    simp_rw [hcard]
    rw [← Finset.card_biUnion]
    · congr 1; ext ⟨v, y⟩
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, byRight, Finset.mem_map,
        nbrSet, Finset.mem_filter]
      exact ⟨fun ⟨_, _, hv', heq⟩ ↦ by cases heq; exact hv', fun hvy ↦ ⟨y, v, hvy, rfl⟩⟩
    · intro y₁ _ y₂ _ hne
      refine Finset.disjoint_left.mpr fun p h1 h2 ↦ ?_
      simp only [byRight, Finset.mem_map] at h1 h2
      rcases h1 with ⟨_, _, rfl⟩
      rcases h2 with ⟨_, _, heq⟩
      exact hne (Prod.mk.inj heq).2.symm
  have htime : fullProg.length ≤ nStages * (m * S * (T₀ + k + 2) + Γ.card) := by
    refine (length_flatMap_le (List.range nStages) stageProg
      (m * S * (T₀ + k + 2) + Γ.card) fun stg _ ↦ ?_).trans_eq (by rw [List.length_range])
    have hA_len : ∀ y : Fin m, (loopA stg y).length ≤ S * (T₀ + 2) := fun y ↦ by
      refine (length_flatMap_le (List.finRange S) _ (T₀ + 2) fun i _ ↦ ?_).trans_eq
        (by rw [List.length_finRange])
      split_ifs
      · rw [length_runOblivTerminalSlot]
        change P.time + 2 ≤ T₀ + 2
        omega
      · simp [clearSlot]
    have hC_len : (loopC stg).length ≤ S * k := by
      refine (length_flatMap_le (List.finRange S) _ k fun i _ ↦ ?_).trans_eq
        (by rw [List.length_finRange])
      split_ifs <;> simp
    have hflat_sum : ∀ l : List (Fin m),
        (l.flatMap (iterProg stg)).length ≤
          l.length * (S * (T₀ + k + 2)) + (l.map fun y ↦ (nbrSet y).card).sum := by
      intro l
      induction l with
      | nil => simp
      | cons y rest ih =>
        rw [List.flatMap_cons, List.length_append, List.length_cons, List.map_cons, List.sum_cons,
          Nat.succ_mul]
        have hiter : (iterProg stg y).length ≤ S * (T₀ + k + 2) + (nbrSet y).card := by
          dsimp only [iterProg]
          rw [List.length_append, List.length_append]
          have hB : (loopB y).length = (nbrSet y).card := by simp [loopB]
          have hA := hA_len y
          have hsk : S * (T₀ + 2) + S * k = S * (T₀ + k + 2) := by ring
          omega
        omega
    have hstg := hflat_sum (List.finRange m)
    have hsum_list : ((List.finRange m).map fun y ↦ (nbrSet y).card).sum = Γ.card := by
      rw [← hsum_nbrs, Fin.sum_univ_def]
    rw [List.length_finRange, hsum_list, ← mul_assoc] at hstg
    exact hstg
  refine ⟨Q, hasTimeSpace_compileObliv initSt fullProg hspace htime,
    isOblivious_compileObliv initSt fullProg, ?_⟩
  -- 3. Correctness: analyze `loopA`, `loopB`, and `loopC` on any input `f : Fin n → Fin n`.
  rw [LayeredBranchingProgram.computesVec_iff]
  intro f
  let targetU : ℕ → Fin m → Fin S → Option (Fin n) := fun stg y i ↦
    if stg * S + i.val < nBlocks then
      expanderMatching α n k (f ∘ blockFn (stg * S + i.val)) y
    else none
  have htarget_edge : ∀ stg y i u, targetU stg y i = some u → u ∈ nbrSet y := by
    intro stg y i u hu
    dsimp only [targetU] at hu
    by_cases hb : stg * S + i.val < nBlocks
    · rw [ite_eq_left hb] at hu
      have hcardL : (Finset.univ.image (f ∘ blockFn (stg * S + i.val))).card ≤ k :=
        Finset.card_image_le.trans_eq (by simp)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ u,
        PaperLib.mem_of_lexMinMatchingInv_eq_some hΓ_exp hcardL
          ((expanderMatching_eq α n k _ y).symm.trans hu)⟩
    · rw [ite_eq_right hb] at hu
      cases hu
  -- Analysis of Loop A: sets `s.1 = targetU stg y`, `s.2.1 = fun _ ↦ none`, emits `[]`.
  have hexecA : ∀ stg y s,
      execObliv f (loopA stg y) s = ((targetU stg y, fun _ ↦ none, ⟨0, hWpos⟩), []) := by
    intro stg y s
    let gState : Fin S → Alg1State n S W → Alg1State n S W := fun i st ↦
      (Function.update st.1 i (targetU stg y i), Function.update st.2.1 i none, ⟨0, hWpos⟩)
    have hslot : ∀ i st, execObliv f
        (if stg * S + i.val < nBlocks then
          runOblivTerminalSlot hn hWpos i (specP (stg * S + i.val) y)
            (hspec_obl _ _) (hspec_W _ _)
        else clearSlot i) st = (gState i st, []) := by
      intro i st
      by_cases hb : stg * S + i.val < nBlocks
      · rw [ite_eq_left hb, execObliv_runOblivTerminalSlot, hspec_eval]
        simp [gState, targetU, hb]
      · rw [ite_eq_right hb]
        simp [clearSlot, gState, targetU, hb]
    rw [execObliv_flatMap_silent f (List.finRange S) _ gState hslot s]
    have hfold : ∀ (l : List (Fin S)) (st : Alg1State n S W),
        let r := l.foldl (fun acc i ↦ gState i acc) st
        (∀ i : Fin S, r.1 i = if i ∈ l then targetU stg y i else st.1 i) ∧
        (∀ i : Fin S, r.2.1 i = if i ∈ l then none else st.2.1 i) ∧
        (l ≠ [] → r.2.2 = ⟨0, hWpos⟩) := by
      intro l
      induction l with
      | nil => intro st; simp
      | cons a rest ih =>
        intro st
        rw [List.foldl_cons]
        obtain ⟨h1, h2, h3⟩ := ih (gState a st)
        refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun _ ↦ ?_⟩
        · rw [h1 i]
          by_cases hir : i ∈ rest
          · simp [hir]
          · by_cases hia : i = a
            · subst hia; simp [hir, gState]
            · simp [hir, hia, gState]
        · rw [h2 i]
          by_cases hir : i ∈ rest
          · simp [hir]
          · by_cases hia : i = a
            · subst hia; simp [hir, gState]
            · simp [hir, hia, gState]
        · by_cases hne : rest = []
          · subst hne; simp [gState]
          · exact h3 hne
    have hneS : List.finRange S ≠ [] := by
      intro he
      have := congrArg List.length he
      simp at this; omega
    obtain ⟨h1, h2, h3⟩ := hfold (List.finRange S) s
    refine Prod.ext (Prod.ext (funext fun i ↦ ?_) (Prod.ext (funext fun i ↦ ?_) (h3 hneS))) rfl
    · simpa [List.mem_finRange] using h1 i
    · simpa [List.mem_finRange] using h2 i
  -- Analysis of Loop B: attaches `some (f u)` to every slot `i` whose `uReg i = some u ∈ nbrSet y`.
  have hexecB : ∀ (y : Fin m) (uReg : Fin S → Option (Fin n)) (sub : Fin W),
      execObliv f (loopB y) (uReg, fun _ ↦ none, sub) =
        ((uReg,
          (fun i ↦ match uReg i with
            | some u => if u ∈ nbrSet y then some (f u) else none
            | none => none),
          sub), []) := by
    intro y uReg sub
    have hlist : ∀ (vs : List (Fin n)) (fuReg : Fin S → Option (Fin n)),
        execObliv f (vs.map fun v ↦
          ({ query := v
             update := fun s d ↦
               (s.1, (fun i ↦ if s.1 i = some v then some d else s.2.1 i), s.2.2)
             emit := fun _ _ ↦ [] } :
            OblivInstr (Alg1State n S W) (Fin n) (Fin n) (Fin n × Fin n)))
          (uReg, fuReg, sub) =
        ((uReg,
          (fun i ↦ match uReg i with
            | some u => if u ∈ vs then some (f u) else fuReg i
            | none => fuReg i),
          sub), []) := by
      intro vs
      induction vs with
      | nil =>
        intro fuReg
        simp only [List.map_nil, execObliv_nil, List.not_mem_nil, ↓reduceIte]
        refine Prod.ext (Prod.ext rfl (Prod.ext (funext fun i ↦ ?_) rfl)) rfl
        cases hu : uReg i <;> simp [hu]
      | cons v rest ih =>
        intro fuReg
        rw [List.map_cons, execObliv_cons, ih]
        simp only [List.nil_append, Prod.mk.injEq, and_true, true_and]
        funext i
        cases hu : uReg i with
        | none => simp
        | some u =>
          by_cases hur : u ∈ rest
          · simp [hur]
          · by_cases huv : u = v
            · subst huv; simp [hur]
            · simp [hur, huv]
    simpa [loopB, Finset.mem_toList] using hlist (nbrSet y).toList (fun _ ↦ none)
  -- Analysis of Loop C on the post-Loop-B state: emits `(x, f (f x))` iff `targetU stg y i = some
  -- (f x)`.
  have hexecC : ∀ (stg : ℕ) (y : Fin m) (st : Alg1State n S W),
      st.1 = targetU stg y →
      (∀ i u, targetU stg y i = some u → st.2.1 i = some (f u)) →
      ∀ p : Fin n × Fin n,
        p ∈ (execObliv f (loopC stg) st).2 ↔
          ∃ (i : Fin S), stg * S + i.val < nBlocks ∧
            ∃ (j : Fin k), blockFn (stg * S + i.val) j = p.1 ∧
              targetU stg y i = some (f p.1) ∧ p.2 = f (f p.1) := by
    intro stg y st hst1 hst2 p
    let slotCmds : Fin S → List (OblivInstr (Alg1State n S W) (Fin n) (Fin n) (Fin n × Fin n)) :=
      fun i ↦
        if stg * S + i.val < nBlocks then
          (List.finRange k).map fun j ↦
            let x := blockFn (stg * S + i.val) j
            { query := x
              update := fun s _ ↦ s
              emit := fun s d ↦
                match s.1 i, s.2.1 i with
                | some u, some w => if d = u then [(x, w)] else []
                | _, _ => [] }
        else []
    have hmap_k : ∀ (i : Fin S) (q : Fin n × Fin n) (js : List (Fin k)),
        (execObliv f (js.map fun j ↦
          let x := blockFn (stg * S + i.val) j
          ({ query := x
             update := fun s _ ↦ s
             emit := fun s d ↦
               match s.1 i, s.2.1 i with
               | some u, some w => if d = u then [(x, w)] else []
               | _, _ => [] } :
            OblivInstr (Alg1State n S W) (Fin n) (Fin n) (Fin n × Fin n))) st).1 = st ∧
          (q ∈ (execObliv f (js.map fun j ↦
            let x := blockFn (stg * S + i.val) j
            ({ query := x
               update := fun s _ ↦ s
               emit := fun s d ↦
                 match s.1 i, s.2.1 i with
                 | some u, some w => if d = u then [(x, w)] else []
                 | _, _ => [] } :
              OblivInstr (Alg1State n S W) (Fin n) (Fin n) (Fin n × Fin n))) st).2 ↔
            ∃ j ∈ js, blockFn (stg * S + i.val) j = q.1 ∧
              targetU stg y i = some (f q.1) ∧ q.2 = f (f q.1)) := by
      intro i q js
      induction js with
      | nil => simp
      | cons j rest ih =>
        simp only [List.map_cons, execObliv_cons]
        refine ⟨ih.1, ?_⟩
        rw [List.mem_append, ih.2, List.exists_mem_cons_iff]
        refine or_congr_left ?_
        rw [hst1]
        cases htu : targetU stg y i with
        | none => simp
        | some u =>
          rw [hst2 i u htu]
          dsimp only
          by_cases hdu : f (blockFn (stg * S + i.val) j) = u
          · rw [ite_eq_left hdu, List.mem_singleton, Prod.ext_iff]
            exact ⟨fun ⟨hx, hy⟩ ↦ ⟨hx.symm, by rw [hx, hdu], hy.trans (by rw [hx, hdu])⟩,
              fun ⟨hx, _, hy⟩ ↦ by rw [hx] at hdu; exact ⟨hx.symm, hy.trans (congrArg f hdu)⟩⟩
          · rw [ite_eq_right hdu]
            simp only [List.not_mem_nil, false_iff, not_and]
            intro hx hsome _
            rw [hx] at hdu
            exact hdu (Option.some.inj hsome).symm
    have hmem := mem_execObliv_flatMap_iff f (List.finRange S) slotCmds (fun s ↦ s = st)
      (fun i q ↦ stg * S + i.val < nBlocks ∧
        ∃ j : Fin k, blockFn (stg * S + i.val) j = q.1 ∧
          targetU stg y i = some (f q.1) ∧ q.2 = f (f q.1))
      (fun i _ s hs ↦ by
        subst hs
        dsimp only [slotCmds]
        split_ifs
        · exact (hmap_k i p (List.finRange k)).1
        · rfl)
      (fun i _ s q hs ↦ by
        subst hs
        by_cases hb : stg * S + i.val < nBlocks
        · simpa [slotCmds, hb, List.mem_finRange] using (hmap_k i q (List.finRange k)).2
        · simp [slotCmds, hb])
      rfl p
    simpa [loopC, slotCmds, List.mem_finRange] using hmem
  -- Combine `iterProg`, `stageProg`, and `fullProg`!
  have hmem_iter : ∀ stg y s p,
      p ∈ (execObliv f (iterProg stg y) s).2 ↔
        ∃ i : Fin S, stg * S + i.val < nBlocks ∧
          ∃ j : Fin k, blockFn (stg * S + i.val) j = p.1 ∧
            targetU stg y i = some (f p.1) ∧ p.2 = f (f p.1) := by
    intro stg y s p
    dsimp only [iterProg]
    rw [List.append_assoc, execObliv_append, hexecA stg y s]
    dsimp only [List.nil_append]
    rw [execObliv_append, hexecB y (targetU stg y) ⟨0, hWpos⟩]
    dsimp only [List.nil_append]
    refine hexecC stg y _ rfl (fun i u hu ↦ ?_) p
    simp [hu, htarget_edge stg y i u hu]
  intro x w
  rw [mem_pathOutputs_compileObliv]
  have hfull := mem_execObliv_flatMap_iff (s := initSt) f (List.range nStages) stageProg
    (fun _ ↦ True)
    (fun stg p ↦ ∃ y : Fin m, ∃ i : Fin S, stg * S + i.val < nBlocks ∧
      ∃ j : Fin k, blockFn (stg * S + i.val) j = p.1 ∧
        targetU stg y i = some (f p.1) ∧ p.2 = f (f p.1))
    (fun _ _ _ _ ↦ trivial)
    (fun stg _ s p _ ↦ by
      simpa [List.mem_finRange] using
        mem_execObliv_flatMap_iff (s := s) f (List.finRange m) (iterProg stg) (fun _ ↦ True)
          (fun y q ↦ ∃ i : Fin S, stg * S + i.val < nBlocks ∧
            ∃ j : Fin k, blockFn (stg * S + i.val) j = q.1 ∧
              targetU stg y i = some (f q.1) ∧ q.2 = f (f q.1))
          (fun _ _ _ _ ↦ trivial) (fun y _ st q _ ↦ hmem_iter stg y st q) trivial p)
    trivial (x, w)
  rw [hfull, twoStepPointerChasing_apply]
  constructor
  · rintro ⟨_, _, _, _, _, _, _, _, hw⟩
    exact hw
  · rintro rfl
    let b : ℕ := x.val / k
    let j : Fin k := ⟨x.val % k, Nat.mod_lt x.val hk⟩
    have hbj : b * k + j.val = x.val := by
      dsimp [b, j]; rw [mul_comm _ k]; exact Nat.div_add_mod x.val k
    have hb_lt : b < nBlocks := by
      dsimp [b, nBlocks]
      have hdm : k * ((n + k - 1) / k) + (n + k - 1) % k = n + k - 1 :=
        Nat.div_add_mod (n + k - 1) k
      have hmod : (n + k - 1) % k < k := Nat.mod_lt _ hk
      have hxlt : x.val < n := x.isLt
      exact (Nat.div_lt_iff_lt_mul hk).mpr (by rw [mul_comm]; omega)
    have hblock_x : blockFn b j = x := by
      dsimp [blockFn]; rw [dite_eq_left (hbj.symm ▸ x.isLt)]; exact Fin.ext hbj
    let stg : ℕ := b / S
    let i : Fin S := ⟨b % S, Nat.mod_lt b hS⟩
    have hstgi : stg * S + i.val = b := by
      dsimp [stg, i]; rw [mul_comm _ S]; exact Nat.div_add_mod b S
    have hstg_lt : stg < nStages := by
      dsimp [stg, nStages]
      have hdm : S * nStages + (nBlocks + S - 1) % S = nBlocks + S - 1 :=
        Nat.div_add_mod (nBlocks + S - 1) S
      have hmod : (nBlocks + S - 1) % S < S := Nat.mod_lt _ hS
      have h2 : S * (b / S) ≤ b := Nat.mul_div_le b S
      have hcover : b < S * nStages := by omega
      exact (Nat.div_lt_iff_lt_mul hS).mpr (by rwa [mul_comm])
    let Lset : Finset (Fin n) := Finset.univ.image (f ∘ blockFn b)
    have hLcard : Lset.card ≤ k := Finset.card_image_le.trans_eq (by simp)
    have hfx_mem : f x ∈ Lset :=
      Finset.mem_image.mpr ⟨j, Finset.mem_univ j, by simp [Function.comp_apply, hblock_x]⟩
    obtain ⟨y, hy⟩ := PaperLib.exists_lexMinMatchingInv_eq_some hΓ_exp hLcard hfx_mem
    refine ⟨stg, List.mem_range.mpr hstg_lt, y, i, hstgi.symm ▸ hb_lt, j,
      hstgi.symm ▸ hblock_x, ?_, rfl⟩
    dsimp only [targetU]
    rw [hstgi, ite_eq_left hb_lt, expanderMatching_eq]
    exact hy

/-! ### Theorem 4.2 and separation barrier corollary (`main.tex:324`) -/

/-- **Theorem 4.2 (`\label{thm:2pc}`, `main.tex:290-322`).**
For every constant `α > 0`, if `(α, n, k)`-ExpanderMatching can be solved by deterministic
oblivious branching programs with space `Õ(1)` and time `Õ(k)`, then for every `n ≥ 1` and
`1 ≤ S ≤ n`, there is a deterministic oblivious branching program solving `2-StepPointerChasing`
with space `Õ(S)` and time `Õ(√(n^(3 + α) / S))`. -/
theorem thm_2pc {α : ℝ} (hα : 0 < α)
    (hEM : ∃ (C_S C_T : ℝ) (d_S d_T : ℕ), 0 < C_S ∧ 0 < C_T ∧
      ∀ (n k : ℕ), 1 ≤ n → 1 ≤ k → k ≤ n →
        ∃ (S₀ T₀ : ℕ)
          (P : TerminalBranchingProgram (Fin k ⊕ Unit)
            (Fin n ⊕ Fin (guvRightSize α n k)) (Option (Fin n))),
          P.HasTimeSpace S₀ T₀ ∧
          P.IsOblivious ∧
          ComputesExpanderMatching α n k P ∧
          (S₀ : ℝ) ≤ C_S * (Real.logb 2 ((n : ℝ) + 2)) ^ d_S ∧
          (T₀ : ℝ) ≤ C_T * (k : ℝ) * (Real.logb 2 ((n : ℝ) + 2)) ^ d_T) :
    ∃ (C_S' C_T' : ℝ) (d_S' d_T' : ℕ), 0 < C_S' ∧ 0 < C_T' ∧
      ∀ (n S : ℕ), 1 ≤ n → 1 ≤ S → S ≤ n →
        ∃ (S' T' : ℕ) (Q : LayeredBranchingProgram (Fin n) (Fin n) (Fin n × Fin n)),
          Q.HasTimeSpace S' T' ∧
          Q.IsOblivious ∧
          Q.ComputesVec (twoStepPointerChasing (n := n)) ∧
          (S' : ℝ) ≤ C_S' * (S : ℝ) * (Real.logb 2 ((n : ℝ) + 2)) ^ d_S' ∧
          (T' : ℝ) ≤ C_T' * Real.sqrt ((n : ℝ) ^ (3 + α) / (S : ℝ)) *
            (Real.logb 2 ((n : ℝ) + 2)) ^ d_T' := by
  obtain ⟨C_S, C_T, d_S, d_T, hCS, hCT, hEM_prog⟩ := hEM
  obtain ⟨C_G, d₁, d₂, hCG, hGUV⟩ := thm_guv hα
  let d_S' : ℕ := max 1 d_S
  let d_T' : ℕ := max d₁ (d₂ + d_T)
  let C_S' : ℝ := 4 + C_S
  let C_T' : ℝ := 4 * C_G * (C_T + 3) + 8 * C_G
  refine ⟨C_S', C_T', d_S', d_T', by positivity, by positivity, fun n S hn hS hSn ↦ ?_⟩
  -- Choose block size `k = ⌊√(n / S)⌋` (`1 ≤ k ≤ n`, `k² S ≤ n ≤ 4 k² S`).
  let k : ℕ := Nat.sqrt (n / S)
  have hdiv_pos : 1 ≤ n / S := (Nat.le_div_iff_mul_le hS).mpr (by simpa using hSn)
  have hk1 : 1 ≤ k := Nat.le_sqrt.mpr (by simpa using hdiv_pos)
  have hk2_S : k * k * S ≤ n :=
    (Nat.le_div_iff_mul_le hS).mp (Nat.sqrt_le (n / S))
  have hkS_le_n : k * S ≤ n := by
    calc k * S = 1 * (k * S) := (one_mul _).symm
      _ ≤ k * (k * S) := Nat.mul_le_mul_right _ hk1
      _ = k * k * S := (mul_assoc k k S).symm
      _ ≤ n := hk2_S
  have hkn : k ≤ n := by
    calc k = k * 1 := (mul_one k).symm
      _ ≤ k * S := Nat.mul_le_mul_left k hS
      _ ≤ n := hkS_le_n
  have hn_le_4k2S : n ≤ 4 * (k * k * S) := by
    have hlt : n / S < (k + 1) * (k + 1) := Nat.lt_succ_sqrt (n / S)
    have hle : (k + 1) * (k + 1) ≤ 4 * (k * k) := by nlinarith
    have hdm : S * (n / S) + n % S = n := Nat.div_add_mod n S
    have hmod : n % S < S := Nat.mod_lt n hS
    have hmul : S * (n / S + 1) ≤ S * (4 * (k * k)) := Nat.mul_le_mul_left S (by omega)
    nlinarith
  obtain ⟨S₀, T₀, P, hPTS, hPobl, hPcomp, hS₀, hT₀⟩ := hEM_prog n k hn hk1 hkn
  obtain ⟨Q, hQTS, hQobl, hQcomp⟩ :=
    exists_oblivious_twoPC_of_expanderMatching α hn hS hk1 hkn P hPTS hPobl hPcomp
  obtain ⟨_, hΓ_card, hm_card⟩ := hGUV n k hkn
  let S' : ℕ := 2 * S * (Nat.log 2 (n + 1) + 1) + S₀
  let nBlocks : ℕ := (n + k - 1) / k
  let nStages : ℕ := (nBlocks + S - 1) / S
  let T' : ℕ := nStages * (guvRightSize α n k * S * (T₀ + k + 2) + (guvExpander α n k).card)
  refine ⟨S', T', Q, hQTS, hQobl, hQcomp, ?_, ?_⟩
  -- Common logarithm bounds: `log₂(n + 2) ≥ 1` and `Nat.log 2 (n + 1) + 1 ≤ 2 * log₂(n + 2)`.
  · have hlog1 : (1 : ℝ) ≤ Real.logb 2 ((n : ℝ) + 2) := by
      calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
        _ ≤ Real.logb 2 ((n : ℝ) + 2) :=
            Real.logb_le_logb_of_le (by norm_num) (by norm_num)
              (by linarith [show (1 : ℝ) ≤ n by exact_mod_cast hn])
    have hnatlog : (Nat.log 2 (n + 1) : ℝ) ≤ Real.logb 2 ((n : ℝ) + 2) := by
      have hpow : (2 : ℝ) ^ Nat.log 2 (n + 1) ≤ (n : ℝ) + 2 := by
        have h1 : ((2 ^ Nat.log 2 (n + 1) : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
          exact_mod_cast Nat.pow_log_le_self 2 (Nat.succ_ne_zero n)
        rw [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one] at h1
        linarith
      calc (Nat.log 2 (n + 1) : ℝ) = Real.logb 2 ((2 : ℝ) ^ Nat.log 2 (n + 1)) := by
            rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
        _ ≤ Real.logb 2 ((n : ℝ) + 2) :=
            Real.logb_le_logb_of_le (by norm_num) (by positivity) hpow
    have hSr : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
    have hp1 : (Real.logb 2 ((n : ℝ) + 2)) ^ 1 ≤ (Real.logb 2 ((n : ℝ) + 2)) ^ d_S' :=
      pow_le_pow_right₀ hlog1 (le_max_left 1 d_S)
    have hp2 : (Real.logb 2 ((n : ℝ) + 2)) ^ d_S ≤ (Real.logb 2 ((n : ℝ) + 2)) ^ d_S' :=
      pow_le_pow_right₀ hlog1 (le_max_right 1 d_S)
    have hterm1 : (2 * (S : ℝ) * ((Nat.log 2 (n + 1) : ℝ) + 1)) ≤
        4 * (S : ℝ) * (Real.logb 2 ((n : ℝ) + 2)) ^ d_S' := by
      have : (Nat.log 2 (n + 1) : ℝ) + 1 ≤ 2 * (Real.logb 2 ((n : ℝ) + 2)) ^ d_S' := by
        rw [pow_one] at hp1; linarith
      nlinarith
    have hterm2 : (S₀ : ℝ) ≤ C_S * (S : ℝ) * (Real.logb 2 ((n : ℝ) + 2)) ^ d_S' := by
      calc (S₀ : ℝ) ≤ C_S * (Real.logb 2 ((n : ℝ) + 2)) ^ d_S := hS₀
        _ ≤ C_S * (Real.logb 2 ((n : ℝ) + 2)) ^ d_S' :=
            mul_le_mul_of_nonneg_left hp2 hCS.le
        _ = C_S * 1 * (Real.logb 2 ((n : ℝ) + 2)) ^ d_S' := by ring
        _ ≤ C_S * (S : ℝ) * (Real.logb 2 ((n : ℝ) + 2)) ^ d_S' := by gcongr
    have hScast : (S' : ℝ) = 2 * (S : ℝ) * ((Nat.log 2 (n + 1) : ℝ) + 1) + (S₀ : ℝ) := by
      dsimp [S']; push_cast; ring
    rw [hScast]
    dsimp [C_S']
    linarith
  -- Time bound: `nStages ≤ 4 * n / (k * S)`, and both sum terms are `≤ Õ(√(n^(3 + α) / S))`.
  · have hlog1 : (1 : ℝ) ≤ Real.logb 2 ((n : ℝ) + 2) := by
      calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
        _ ≤ Real.logb 2 ((n : ℝ) + 2) :=
            Real.logb_le_logb_of_le (by norm_num) (by norm_num)
              (by linarith [show (1 : ℝ) ≤ n by exact_mod_cast hn])
    have hnr : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hSr : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
    have hkr : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    have hnStages_bound : nStages * (k * S) ≤ 4 * n := by
      have hb : nBlocks * k ≤ 2 * n := by
        have h1 : nBlocks * k ≤ n + k - 1 := Nat.div_mul_le_self (n + k - 1) k
        omega
      have hs : nStages * S ≤ nBlocks + S := by
        exact (Nat.div_mul_le_self (nBlocks + S - 1) S).trans (Nat.sub_le _ _)
      calc nStages * (k * S) = (nStages * S) * k := by ring
        _ ≤ (nBlocks + S) * k := Nat.mul_le_mul_right k hs
        _ = nBlocks * k + k * S := by ring
        _ ≤ 2 * n + n := Nat.add_le_add hb hkS_le_n
        _ ≤ 4 * n := by omega
    have hnStages_r : (nStages : ℝ) ≤ 4 * (n : ℝ) / ((k : ℝ) * (S : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      exact_mod_cast hnStages_bound
    -- Convert `√(n^(3 + α) / S) = n^((3 + α) / 2) / S^(1 / 2)`.
    have htarget_eq : Real.sqrt ((n : ℝ) ^ (3 + α) / (S : ℝ)) =
        (n : ℝ) ^ ((3 + α) / 2) / Real.sqrt (S : ℝ) := by
      rw [Real.sqrt_div (by positivity), Real.sqrt_eq_rpow ((n : ℝ) ^ (3 + α)),
        ← Real.rpow_mul (by positivity)]
      congr 2; ring
    -- First bound: `n * k^α ≤ √(n^(3 + α) / S)` (since `k ≤ √(n / S)` and `S ≥ 1`).
    have hk_le_sqrt : (k : ℝ) ≤ Real.sqrt ((n : ℝ) / (S : ℝ)) := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [le_div_iff₀ (by positivity)]
      have hcast : ((k * k * S : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk2_S
      push_cast at hcast
      nlinarith
    have hnk1α : (n : ℝ) * (k : ℝ) ^ (1 + α) ≤ Real.sqrt ((n : ℝ) ^ (3 + α) / (S : ℝ)) := by
      have hS_pow : (S : ℝ) ^ ((1 : ℝ) / 2) ≤ (S : ℝ) ^ ((1 + α) / 2) :=
        Real.rpow_le_rpow_of_exponent_le hSr (by linarith)
      calc (n : ℝ) * (k : ℝ) ^ (1 + α)
          ≤ (n : ℝ) * (Real.sqrt ((n : ℝ) / (S : ℝ))) ^ (1 + α) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (by positivity) hk_le_sqrt (by linarith)) (by positivity)
        _ = (n : ℝ) ^ ((3 + α) / 2) / (S : ℝ) ^ ((1 + α) / 2) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
              Real.div_rpow (by positivity) (by positivity), mul_div_assoc',
              ← Real.rpow_one_add' (by positivity) (by linarith)]
            congr 2 <;> ring
        _ ≤ (n : ℝ) ^ ((3 + α) / 2) / (S : ℝ) ^ ((1 : ℝ) / 2) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hS_pow
        _ = Real.sqrt ((n : ℝ) ^ (3 + α) / (S : ℝ)) := by
            rw [htarget_eq, Real.sqrt_eq_rpow]
    -- Second bound: `n² / (k · S) ≤ 2 · √(n³ / S) ≤ 2 · √(n^(3 + α) / S)`.
    have hn2_div : (n : ℝ) ^ 2 / ((k : ℝ) * (S : ℝ)) ≤
        2 * Real.sqrt ((n : ℝ) ^ (3 + α) / (S : ℝ)) := by
      have hsqrt_le : Real.sqrt ((n : ℝ) ^ 3 / (S : ℝ)) ≤
          Real.sqrt ((n : ℝ) ^ (3 + α) / (S : ℝ)) := by
        refine Real.sqrt_le_sqrt (div_le_div_of_nonneg_right ?_ (by positivity))
        rw [← Real.rpow_natCast (n : ℝ) 3]
        exact Real.rpow_le_rpow_of_exponent_le hnr (by push_cast; linarith)
      have h1 : (n : ℝ) ^ 2 / ((k : ℝ) * (S : ℝ)) ≤ 2 * Real.sqrt ((n : ℝ) ^ 3 / (S : ℝ)) := by
        rw [div_le_iff₀ (by positivity)]
        have hsq : ((n : ℝ) ^ 2) ^ 2 ≤ (2 * Real.sqrt ((n : ℝ) ^ 3 / (S : ℝ)) *
            ((k : ℝ) * (S : ℝ))) ^ 2 := by
          have hr : (n : ℝ) ≤ 4 * ((k : ℝ) * (k : ℝ) * (S : ℝ)) := by
            exact_mod_cast hn_le_4k2S
          calc ((n : ℝ) ^ 2) ^ 2 = (n : ℝ) ^ 3 * (n : ℝ) := by ring
            _ ≤ (n : ℝ) ^ 3 * (4 * ((k : ℝ) * (k : ℝ) * (S : ℝ))) :=
                mul_le_mul_of_nonneg_left hr (by positivity)
            _ = 4 * ((n : ℝ) ^ 3 / (S : ℝ)) * ((k : ℝ) * (S : ℝ)) ^ 2 := by
                field_simp [show (S : ℝ) ≠ 0 by positivity]
            _ = (2 * Real.sqrt ((n : ℝ) ^ 3 / (S : ℝ)) * ((k : ℝ) * (S : ℝ))) ^ 2 := by
                rw [mul_pow (2 * _), mul_pow 2, Real.sq_sqrt (by positivity)]; ring
        exact le_of_sq_le_sq hsq (by positivity)
      exact h1.trans (mul_le_mul_of_nonneg_left hsqrt_le (by norm_num))
    -- Assemble both terms of `T'`.
    set L : ℝ := Real.logb 2 ((n : ℝ) + 2)
    have hT0k2 : ((T₀ + k + 2 : ℕ) : ℝ) ≤ (C_T + 3) * (k : ℝ) * L ^ d_T := by
      have hLdT : (1 : ℝ) ≤ L ^ d_T := one_le_pow₀ hlog1
      have h1 : (k : ℝ) + 2 ≤ 3 * (k : ℝ) * L ^ d_T := by nlinarith
      push_cast; linarith
    have hpart1 : (nStages : ℝ) * ((guvRightSize α n k : ℝ) * (S : ℝ) * ((T₀ + k + 2 : ℕ) : ℝ)) ≤
        4 * C_G * (C_T + 3) * Real.sqrt ((n : ℝ) ^ (3 + α) / (S : ℝ)) * L ^ d_T' := by
      have hLd : L ^ (d₂ + d_T) ≤ L ^ d_T' := pow_le_pow_right₀ hlog1 (le_max_right _ _)
      calc (nStages : ℝ) * ((guvRightSize α n k : ℝ) * (S : ℝ) * ((T₀ + k + 2 : ℕ) : ℝ))
          ≤ (4 * (n : ℝ) / ((k : ℝ) * (S : ℝ))) *
              ((C_G * L ^ d₂ * (k : ℝ) ^ (1 + α)) * (S : ℝ) *
                ((C_T + 3) * (k : ℝ) * L ^ d_T)) := by
            gcongr
        _ = 4 * C_G * (C_T + 3) * ((n : ℝ) * (k : ℝ) ^ (1 + α)) * L ^ (d₂ + d_T) := by
            rw [pow_add]
            field_simp [show (k : ℝ) ≠ 0 by positivity, show (S : ℝ) ≠ 0 by positivity]
        _ ≤ 4 * C_G * (C_T + 3) * Real.sqrt ((n : ℝ) ^ (3 + α) / (S : ℝ)) * L ^ d_T' := by
            gcongr
    have hpart2 : (nStages : ℝ) * ((guvExpander α n k).card : ℝ) ≤
        8 * C_G * Real.sqrt ((n : ℝ) ^ (3 + α) / (S : ℝ)) * L ^ d_T' := by
      have hLd : L ^ d₁ ≤ L ^ d_T' := pow_le_pow_right₀ hlog1 (le_max_left _ _)
      calc (nStages : ℝ) * ((guvExpander α n k).card : ℝ)
          ≤ (4 * (n : ℝ) / ((k : ℝ) * (S : ℝ))) * (C_G * (n : ℝ) * L ^ d₁) := by gcongr
        _ = 4 * C_G * ((n : ℝ) ^ 2 / ((k : ℝ) * (S : ℝ))) * L ^ d₁ := by ring
        _ ≤ 4 * C_G * (2 * Real.sqrt ((n : ℝ) ^ (3 + α) / (S : ℝ))) * L ^ d_T' := by gcongr
        _ = 8 * C_G * Real.sqrt ((n : ℝ) ^ (3 + α) / (S : ℝ)) * L ^ d_T' := by ring
    have hTcast : (T' : ℝ) =
        (nStages : ℝ) * ((guvRightSize α n k : ℝ) * (S : ℝ) * ((T₀ + k + 2 : ℕ) : ℝ)) +
        (nStages : ℝ) * ((guvExpander α n k).card : ℝ) := by
      dsimp [T']; push_cast; ring
    rw [hTcast]
    dsimp [C_T']
    linarith

/-- **Direct Barrier Corollary of Theorem 4.2 (`main.tex:324`).**
If deterministic oblivious branching programs solving `2-StepPointerChasing` exhibited any
polynomial separation `T² · S ≥ Ω(n^(3 + ε))` (`ε > 0`) above the randomized oblivious
tradeoff `T² · S = Õ(n³)` (Proposition 4.1), then setting `α = ε / 2 > 0`, no deterministic
oblivious branching program family can solve `(α, n, k)`-ExpanderMatching in polylogarithmic
space `Õ(1)` and near-linear time `Õ(k)` (yielding a super-linear time lower bound in
polylogarithmic space for the single-output problem `(α, n, k)`-ExpanderMatching). -/
theorem thm_2pc_separation_barrier {ε : ℝ} (hε : 0 < ε)
    (hsep : ∃ (c : ℝ) (n₀ : ℕ), 0 < c ∧
      ∀ n ≥ n₀, ∀ (S T : ℕ) (Q : LayeredBranchingProgram (Fin n) (Fin n) (Fin n × Fin n)),
        Q.HasTimeSpace S T →
        Q.IsOblivious →
        Q.ComputesVec (twoStepPointerChasing (n := n)) →
        c * (n : ℝ) ^ (3 + ε) ≤ (T : ℝ) ^ 2 * (S : ℝ)) :
    ¬∃ (C_S C_T : ℝ) (d_S d_T : ℕ), 0 < C_S ∧ 0 < C_T ∧
      ∀ (n k : ℕ), 1 ≤ n → 1 ≤ k → k ≤ n →
        ∃ (S₀ T₀ : ℕ)
          (P : TerminalBranchingProgram (Fin k ⊕ Unit)
            (Fin n ⊕ Fin (guvRightSize (ε / 2) n k)) (Option (Fin n))),
          P.HasTimeSpace S₀ T₀ ∧
          P.IsOblivious ∧
          ComputesExpanderMatching (ε / 2) n k P ∧
          (S₀ : ℝ) ≤ C_S * (Real.logb 2 ((n : ℝ) + 2)) ^ d_S ∧
          (T₀ : ℝ) ≤ C_T * (k : ℝ) * (Real.logb 2 ((n : ℝ) + 2)) ^ d_T := by
  intro hEM
  have hα : 0 < ε / 2 := half_pos hε
  obtain ⟨c, n₀, hc, hlb⟩ := hsep
  obtain ⟨C_S', C_T', d_S', d_T', hCS', hCT', hub⟩ := thm_2pc hα hEM
  let D : ℕ := 2 * d_T' + d_S'
  let K : ℝ := C_T' ^ 2 * C_S' / c
  have hK_pos : 0 < K := by positivity
  -- Evaluate at `n = 2 ^ M` for a sufficiently large `M : ℕ` so `(2 ^ M) ^ (ε / 2) > K * (2 M)^D`.
  let step : ℕ := ⌈2 * ((D : ℝ) + 1) / ε⌉₊ + 1
  let B : ℕ := max 2 (max n₀ (⌈K * ((2 * step : ℕ) : ℝ) ^ D⌉₊ + 1))
  let M : ℕ := step * B
  have hstep_pos : 1 ≤ step := Nat.succ_le_succ (Nat.zero_le _)
  have hB_ge2 : 2 ≤ B := le_max_left 2 _
  have hM_ge2 : 2 ≤ M := by
    calc 2 = 1 * 2 := (one_mul 2).symm
      _ ≤ step * B := Nat.mul_le_mul hstep_pos hB_ge2
  let n : ℕ := 2 ^ M
  have hn_ge_M : M ≤ n := (Nat.lt_two_pow_self (n := M)).le
  have hn_ge_n₀ : n₀ ≤ n := by
    calc n₀ ≤ B := (le_max_left n₀ _).trans (le_max_right 2 _)
      _ = 1 * B := (one_mul B).symm
      _ ≤ M := Nat.mul_le_mul_right B hstep_pos
      _ ≤ n := hn_ge_M
  have hn1 : 1 ≤ n := Nat.one_le_two_pow
  obtain ⟨S', T', Q, hQTS, hQobl, hQcomp, hS', hT'⟩ := hub n 1 hn1 le_rfl hn1
  have hlow := hlb n hn_ge_n₀ S' T' Q hQTS hQobl hQcomp
  -- Combine lower bound and upper bound at `S = 1`: `(n : ℝ)^(ε / 2) ≤ K * (log₂(n + 2))^D`.
  have hnr_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_le : Real.logb 2 ((n : ℝ) + 2) ≤ 2 * (M : ℝ) := by
    have hle : (n : ℝ) + 2 ≤ (2 : ℝ) ^ (2 * M) := by
      have h1 : n + 2 ≤ 2 ^ (2 * M) := by
        have h4 : 4 ≤ n := by
          calc 4 = 2 ^ 2 := by norm_num
            _ ≤ 2 ^ M := Nat.pow_le_pow_right (by norm_num) hM_ge2
        have hsq : 2 ^ (2 * M) = n * n := by dsimp [n]; rw [two_mul, pow_add]
        rw [hsq]; nlinarith
      exact_mod_cast h1
    calc Real.logb 2 ((n : ℝ) + 2) ≤ Real.logb 2 ((2 : ℝ) ^ (2 * M)) :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity) hle
      _ = 2 * (M : ℝ) := by
          rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one, Nat.cast_mul,
            Nat.cast_ofNat]
  have hlog_nn : 0 ≤ Real.logb 2 ((n : ℝ) + 2) :=
    Real.logb_nonneg (by norm_num) (by linarith [hnr_pos])
  have hT2 : (T' : ℝ) ^ 2 ≤
      C_T' ^ 2 * (n : ℝ) ^ (3 + ε / 2) * (Real.logb 2 ((n : ℝ) + 2)) ^ (2 * d_T') := by
    have h1 : (T' : ℝ) ≤
        C_T' * Real.sqrt ((n : ℝ) ^ (3 + ε / 2)) * (Real.logb 2 ((n : ℝ) + 2)) ^ d_T' := by
      simpa using hT'
    calc (T' : ℝ) ^ 2
        ≤ (C_T' * Real.sqrt ((n : ℝ) ^ (3 + ε / 2)) *
            (Real.logb 2 ((n : ℝ) + 2)) ^ d_T') ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg T') h1 2
      _ = C_T' ^ 2 * (n : ℝ) ^ (3 + ε / 2) * (Real.logb 2 ((n : ℝ) + 2)) ^ (2 * d_T') := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, mul_comm d_T' 2]
  have hprod : (T' : ℝ) ^ 2 * (S' : ℝ) ≤
      C_T' ^ 2 * C_S' * (n : ℝ) ^ (3 + ε / 2) * (2 * (M : ℝ)) ^ D := by
    have hS1 : (S' : ℝ) ≤ C_S' * (Real.logb 2 ((n : ℝ) + 2)) ^ d_S' := by simpa using hS'
    calc (T' : ℝ) ^ 2 * (S' : ℝ)
        ≤ (C_T' ^ 2 * (n : ℝ) ^ (3 + ε / 2) * (Real.logb 2 ((n : ℝ) + 2)) ^ (2 * d_T')) *
            (C_S' * (Real.logb 2 ((n : ℝ) + 2)) ^ d_S') :=
          mul_le_mul hT2 hS1 (Nat.cast_nonneg S') (by positivity)
      _ = C_T' ^ 2 * C_S' * (n : ℝ) ^ (3 + ε / 2) * (Real.logb 2 ((n : ℝ) + 2)) ^ D := by
          dsimp [D]; rw [pow_add]; ring
      _ ≤ C_T' ^ 2 * C_S' * (n : ℝ) ^ (3 + ε / 2) * (2 * (M : ℝ)) ^ D := by gcongr
  have hsplit : (n : ℝ) ^ (3 + ε) = (n : ℝ) ^ (3 + ε / 2) * (n : ℝ) ^ (ε / 2) := by
    rw [← Real.rpow_add hnr_pos]; congr 1; ring
  have hle_K : (n : ℝ) ^ (ε / 2) ≤ K * (2 * (M : ℝ)) ^ D := by
    have h1 : c * ((n : ℝ) ^ (3 + ε / 2) * (n : ℝ) ^ (ε / 2)) ≤
        C_T' ^ 2 * C_S' * (n : ℝ) ^ (3 + ε / 2) * (2 * (M : ℝ)) ^ D := by
      rw [← hsplit]; exact hlow.trans hprod
    have h2 : (n : ℝ) ^ (3 + ε / 2) * (c * (n : ℝ) ^ (ε / 2)) ≤
        (n : ℝ) ^ (3 + ε / 2) * (C_T' ^ 2 * C_S' * (2 * (M : ℝ)) ^ D) := by linarith
    have h3 : c * (n : ℝ) ^ (ε / 2) ≤ C_T' ^ 2 * C_S' * (2 * (M : ℝ)) ^ D :=
      le_of_mul_le_mul_left h2 (by positivity)
    dsimp [K]
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    linarith
  -- Yet `(n : ℝ)^(ε / 2) = 2^(M · ε / 2) ≥ 2^((D + 1) · B) = (2^B)^(D + 1) > B^(D + 1) > K (2M)^D`!
  have hexp_ge : ((D : ℝ) + 1) * (B : ℝ) ≤ (M : ℝ) * (ε / 2) := by
    have hst : 2 * ((D : ℝ) + 1) / ε ≤ (step : ℝ) :=
      (Nat.le_ceil _).trans (by dsimp [step]; push_cast; linarith)
    have hst' : (D : ℝ) + 1 ≤ (step : ℝ) * (ε / 2) := by
      rw [div_le_iff₀ hε] at hst; linarith
    have hcast : (M : ℝ) = (step : ℝ) * (B : ℝ) := by dsimp [M]; push_cast; rfl
    rw [hcast]
    calc ((D : ℝ) + 1) * (B : ℝ) ≤ ((step : ℝ) * (ε / 2)) * (B : ℝ) :=
          mul_le_mul_of_nonneg_right hst' (Nat.cast_nonneg B)
      _ = (step : ℝ) * (B : ℝ) * (ε / 2) := by ring
  have hB_lt_2B : (B : ℝ) ≤ (2 : ℝ) ^ B := by exact_mod_cast (Nat.lt_two_pow_self (n := B)).le
  have hK_lt_B : K * ((2 * step : ℕ) : ℝ) ^ D < (B : ℝ) := by
    have h1 : ⌈K * ((2 * step : ℕ) : ℝ) ^ D⌉₊ + 1 ≤ B :=
      (le_max_right n₀ _).trans (le_max_right 2 _)
    have h2 : K * ((2 * step : ℕ) : ℝ) ^ D ≤ (⌈K * ((2 * step : ℕ) : ℝ) ^ D⌉₊ : ℝ) :=
      Nat.le_ceil _
    have h1r : (⌈K * ((2 * step : ℕ) : ℝ) ^ D⌉₊ : ℝ) + 1 ≤ (B : ℝ) := by exact_mod_cast h1
    linarith
  have hstrict : K * (2 * (M : ℝ)) ^ D < (n : ℝ) ^ (ε / 2) := by
    have h2M : 2 * (M : ℝ) = ((2 * step : ℕ) : ℝ) * (B : ℝ) := by
      dsimp [M]; push_cast; ring
    calc K * (2 * (M : ℝ)) ^ D
        = (K * ((2 * step : ℕ) : ℝ) ^ D) * (B : ℝ) ^ D := by rw [h2M, mul_pow]; ring
      _ < (B : ℝ) * (B : ℝ) ^ D :=
          mul_lt_mul_of_pos_right hK_lt_B (by positivity)
      _ = (B : ℝ) ^ (D + 1) := (pow_succ' (B : ℝ) D).symm
      _ ≤ ((2 : ℝ) ^ B) ^ (D + 1) := pow_le_pow_left₀ (by positivity) hB_lt_2B (D + 1)
      _ = (2 : ℝ) ^ (((D : ℝ) + 1) * (B : ℝ)) := by
          rw [← pow_mul, ← Real.rpow_natCast (2 : ℝ) (B * (D + 1))]
          congr 1; push_cast; ring
      _ ≤ (2 : ℝ) ^ ((M : ℝ) * (ε / 2)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_ge
      _ = (n : ℝ) ^ (ε / 2) := by
          have hn_cast : (n : ℝ) = (2 : ℝ) ^ (M : ℝ) := by
            dsimp [n]; rw [Real.rpow_natCast, Nat.cast_pow, Nat.cast_ofNat]
          rw [hn_cast, ← Real.rpow_mul (by norm_num)]
  exact (not_lt_of_ge hle_K) hstrict

/-- **Unconditional Non-Degenerate Witness for Algorithm 1 / Theorem 4.2.**
For every constant `α > 0`, every `n ≥ 4`, and every space parameter `1 ≤ S ≤ n`, instantiating
Algorithm 1 (`exists_oblivious_twoPC_of_expanderMatching`) with an explicit `(k + 1)`-query
deterministic oblivious branching program for `(α, n, k)`-ExpanderMatching produces a genuine
deterministic oblivious layered branching program computing `2-StepPointerChasing` on all
`n ^ n` non-trivial functions `f : Fin n → Fin n` (with non-trivial GUV expander matching). -/
theorem thm_2pc_nonvacuity {α : ℝ} (hα : 0 < α) {n S : ℕ} (hn : 4 ≤ n) (hS : 1 ≤ S)
    (hSn : S ≤ n) :
    let k := Nat.sqrt (n / S)
    IsBipartiteExpander (guvExpander α n k) k 1 ∧
      1 ≤ k ∧ k ≤ n ∧ 1 ≤ guvRightSize α n k ∧
      (∃ P : TerminalBranchingProgram (Fin k ⊕ Unit)
          (Fin n ⊕ Fin (guvRightSize α n k)) (Option (Fin n)),
        P.IsOblivious ∧ ComputesExpanderMatching α n k P ∧ P.time = k + 1) ∧
      (∃ Q : LayeredBranchingProgram (Fin n) (Fin n) (Fin n × Fin n),
        Q.IsOblivious ∧ Q.ComputesVec (twoStepPointerChasing (n := n))) := by
  have _ := hα
  intro k
  have hdiv_pos : 1 ≤ n / S := (Nat.le_div_iff_mul_le hS).mpr (by simpa using hSn)
  have hk1 : 1 ≤ k := Nat.le_sqrt.mpr (by simpa using hdiv_pos)
  have hkn : k ≤ n := (Nat.sqrt_le_self (n / S)).trans (Nat.div_le_self n S)
  have hexp : IsBipartiteExpander (guvExpander α n k) k 1 :=
    PaperLib.isBipartiteVertexExpander_guvExpander α hkn
  let m := guvRightSize α n k
  have hm1 : 1 ≤ m := by
    let s0 : Finset (Fin n) := {⟨0, by omega⟩}
    have hs0 : s0.card ≤ k := by simpa [s0] using hk1
    obtain ⟨M, _⟩ := hexp.exists_matching le_rfl hs0
    have hlt := (M ⟨⟨0, by omega⟩, Finset.mem_singleton_self _⟩).isLt
    omega
  -- Build an explicit `(k + 1)`-step oblivious program reading all `k` elements of `L` and `y`.
  let St := (Fin k → Fin n) × Fin m
  let x₀ : Fin n := ⟨0, by omega⟩
  let y₀ : Fin m := ⟨0, hm1⟩
  let e := Fintype.equivFin St
  let P : TerminalBranchingProgram (Fin k ⊕ Unit) (Fin n ⊕ Fin m) (Option (Fin n)) :=
    { time := k + 1
      width := fun _ ↦ Fintype.card St
      start := e (fun _ ↦ x₀, y₀)
      query := fun t _ ↦ if h : t.val < k then Sum.inl ⟨t.val, h⟩ else Sum.inr ()
      step := fun t v d ↦
        let s := e.symm v
        e (if h : t.val < k then
             match d with
             | Sum.inl u => (Function.update s.1 ⟨t.val, h⟩ u, s.2)
             | Sum.inr _ => s
           else
             match d with
             | Sum.inl _ => s
             | Sum.inr y => (s.1, y))
      output := fun v ↦ expanderMatching α n k (e.symm v).1 (e.symm v).2 }
  have hPobl : P.IsOblivious := (TerminalBranchingProgram.isOblivious_iff P).mpr fun _ _ _ ↦ rfl
  have hPcomp : ComputesExpanderMatching α n k P := by
    intro L y
    have hpref : ∀ (r : ℕ) (hr : r ≤ k),
        let s := e.symm (P.stateAt (expanderMatchingInput L y) ⟨r,
          Nat.lt_succ_of_le (hr.trans (Nat.le_succ k))⟩)
        (∀ j : Fin k, j.val < r → s.1 j = L j) ∧ s.2 = y₀ := by
      intro r hr
      induction r with
      | zero =>
        change (∀ j : Fin k, j.val < 0 → (e.symm (P.stateAt _ 0)).1 j = L j) ∧
          (e.symm (P.stateAt _ 0)).2 = y₀
        rw [TerminalBranchingProgram.stateAt_zero]; simp [P]
      | succ r ih =>
        obtain ⟨ih1, ih2⟩ := ih (Nat.le_of_succ_le hr)
        have hrlt : r < k := hr
        let tr : Fin (k + 1) := ⟨r, Nat.lt_succ_of_lt hrlt⟩
        have hst : P.stateAt (expanderMatchingInput L y)
            ⟨r + 1, Nat.lt_succ_of_le (hr.trans (Nat.le_succ k))⟩ =
            P.stateAt (expanderMatchingInput L y) tr.succ := rfl
        rw [hst, TerminalBranchingProgram.stateAt_succ]
        have htr : tr.val < k := hrlt
        dsimp only [P]
        have hinp : expanderMatchingInput L y (Sum.inl ⟨tr.val, htr⟩) =
            Sum.inl (L ⟨r, hrlt⟩) := rfl
        simp only [Equiv.symm_apply_apply, htr, ↓reduceDIte, hinp]
        refine ⟨fun j hj ↦ ?_, ih2⟩
        by_cases hjr : j.val = r
        · have hje : j = ⟨r, hrlt⟩ := Fin.ext hjr
          subst hje; exact Function.update_self _ _ _
        · have hne : j ≠ ⟨r, hrlt⟩ := fun he ↦ hjr (congrArg Fin.val he)
          rw [Function.update_of_ne hne]
          exact ih1 j (by omega)
    obtain ⟨hk_all, _⟩ := hpref k le_rfl
    have hL_eq : (e.symm (P.stateAt (expanderMatchingInput L y)
        ⟨k, Nat.lt_succ_of_le (Nat.le_succ k)⟩)).1 = L :=
      funext fun j ↦ hk_all j j.isLt
    let tk : Fin (k + 1) := ⟨k, Nat.lt_succ_self k⟩
    have hev : P.eval (expanderMatchingInput L y) =
        P.output (P.stateAt (expanderMatchingInput L y) tk.succ) := rfl
    rw [hev, TerminalBranchingProgram.stateAt_succ]
    have hnk : ¬(tk.val < k) := Nat.lt_irrefl k
    dsimp only [P]
    have hinp : expanderMatchingInput L y (Sum.inr ()) = Sum.inr y := rfl
    simp only [e.symm_apply_apply, hnk, ↓reduceDIte, hinp]
    exact congrArg (fun g ↦ expanderMatching α n k g y) hL_eq
  let S₀ : ℕ := Nat.log 2 (Fintype.card St) + 1
  have hPTS : P.HasTimeSpace S₀ (k + 1) :=
    (TerminalBranchingProgram.hasTimeSpace_iff P).mpr
      ⟨le_rfl, fun _ ↦ (Nat.lt_pow_succ_log_self Nat.one_lt_two _).le⟩
  obtain ⟨Q, _, hQobl, hQcomp⟩ :=
    exists_oblivious_twoPC_of_expanderMatching α (by omega) hS hk1 hkn P hPTS hPobl hPcomp
  exact ⟨hexp, hk1, hkn, hm1, ⟨P, hPobl, hPcomp, rfl⟩, ⟨Q, hQobl, hQcomp⟩⟩

end Papers.arxiv_2306_15817
