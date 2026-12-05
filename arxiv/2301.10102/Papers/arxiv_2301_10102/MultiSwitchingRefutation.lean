module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin Lyu, "Improved Pseudorandom Generators
   for $\mathsf{AC}^0$ Circuits", arXiv:2301.10102, https://arxiv.org/abs/2301.10102. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_10102.SingleSwitchingWitness
import Mathlib.Tactic.Ring

/-!
# Multi-Switching Refutations and Global Witness Searcher (Section 6.1–6.2)

Formalizes the first half of Section 6 of Lyu's paper:
- Global multi-round prewitnesses (`GlobalPWStep`, `GlobalExecRound`) and execution
  (`runGlobalWitnessAux`) with invariants (`runGlobalWitnessAux_invariants`) and
  **Remark 2 / unique completion** (`runGlobalWitnessAux_unique`).
- Canonical common decision-tree builder (`buildJointRefTree`) and **Lemma 6 / Corollary 1**
  (`exists_powerful_refutation`): whenever a family `Gs` of `k`-DNFs has no common `w`-truncated
  depth-`≤ t` partial decision tree under `ρ`, there exists a valid global witness of
  `1 ≤ R ≤ ⌈t / w⌉` rounds querying `t ≤ S ≤ t + k - 1` distinct free variables.
- Finite pools (`GlobalRoundStepsPool`, `GlobalPrewitnessPool`, `GlobalCompletionFor`,
  `GlobalCompleteWitnessPool`) and the decoupled global witness searcher (`globalWitnessSearcher`,
  Algorithm 4) with **Lemma 7** (`globalWitnessSearcher_uniform_prob_eq`).
-/

public section

namespace Papers.arxiv_2301_10102

/-! ### Global Multi-Round Prewitnesses and Execution (`runGlobalWitnessAux`) -/

/-- Single inner step of a global multi-switching prewitness: `(step, β)` where `step : PWStep k`
is a single-DNF witness step `(u, B, α)` and `β : Fin (step.1.val + 1) → Bool` is the common
partial decision-tree branch assignment. -/
abbrev GlobalPWStep (k : ℕ) : Type :=
  Sigma fun step : PWStep k => Fin (step.1.val + 1) → Bool

/-- One outer execution round `(i, js, gs)` of a global witness on `Gs : List (DNF n)`. -/
abbrev GlobalExecRound {n : ℕ} (Gs : List (DNF n)) (k : ℕ) : Type :=
  Sigma fun i : Fin Gs.length => List (Fin (Gs.get i).length) × List (GlobalPWStep k)

/-- Execute a multi-round global witness on `Gs` starting from `σ`: in each round `(i, js, gs)`,
verify `(js, gs.map Sigma.fst)` via `runDNFWitnessAux` on `Gs.get i`, then advance `σ` to
`applyLitBits L_c β_bits σ` along the `β` branch. -/
@[expose] def runGlobalWitnessAux {n k : ℕ} (Gs : List (DNF n)) :
    List (GlobalExecRound Gs k) → Restriction n →
      Option (Restriction n × List (Literal n))
  | [], σ => some (σ, [])
  | ⟨i, js, gs⟩ :: rest, σ =>
    match runDNFWitnessAux (Gs.get i) js (gs.map Sigma.fst) σ with
    | none => none
    | some (_, L_c) =>
      let β_bits := (gs.map fun g => List.ofFn g.2).flatten
      let σ_next := applyLitBits L_c β_bits σ
      match runGlobalWitnessAux Gs rest σ_next with
      | none => none
      | some (σ_fin, L_rest) => some (σ_fin, L_c ++ L_rest)

/-- Base case of `runGlobalWitnessAux` on the empty round list. -/
@[simp] theorem runGlobalWitnessAux_nil {n k : ℕ} (Gs : List (DNF n)) (σ : Restriction n) :
    runGlobalWitnessAux (k := k) Gs [] σ = some (σ, []) := rfl

/-- Step equation for `runGlobalWitnessAux` on a cons round list. -/
theorem runGlobalWitnessAux_cons {n k : ℕ} (Gs : List (DNF n))
    (i : Fin Gs.length) (js : List (Fin (Gs.get i).length)) (gs : List (GlobalPWStep k))
    (rest : List (GlobalExecRound Gs k)) (σ : Restriction n) :
    runGlobalWitnessAux Gs (⟨i, js, gs⟩ :: rest) σ =
      match runDNFWitnessAux (Gs.get i) js (gs.map Sigma.fst) σ with
      | none => none
      | some (_, L_c) =>
        match runGlobalWitnessAux Gs rest
            (applyLitBits L_c ((gs.map fun g => List.ofFn g.2).flatten) σ) with
        | none => none
        | some (σ_fin, L_rest) => some (σ_fin, L_c ++ L_rest) := rfl

/-- Total length of the flattened `β` branch bits equals the sum of step sizes. -/
theorem global_beta_bits_length {k : ℕ} (gs : List (GlobalPWStep k)) :
    ((gs.map fun g => List.ofFn g.2).flatten).length =
      ((gs.map Sigma.fst).map fun s => s.1.val + 1).sum := by
  induction gs with
  | nil => simp
  | cons g tl ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_ofFn,
      List.sum_cons]
    rw [ih]

/-- Invariants of a successful `runGlobalWitnessAux` execution: total queried length,
pairwise distinct variables, all free in `σ`, and matching `js`/`gs` lengths per round. -/
theorem runGlobalWitnessAux_invariants {n k : ℕ} {Gs : List (DNF n)}
    (hwidth : ∀ G ∈ Gs, G.WidthAtMost k)
    (hnodup : ∀ G ∈ Gs, ∀ T ∈ G, (T.map litVar).Nodup) :
    ∀ (rds : List (GlobalExecRound Gs k)) (σ σ_fin : Restriction n) (L_all : List (Literal n)),
      runGlobalWitnessAux Gs rds σ = some (σ_fin, L_all) →
      L_all.length = (rds.map fun rd => (rd.2.2.map fun g => g.1.1.val + 1).sum).sum ∧
      (L_all.map litVar).Nodup ∧
      (∀ v ∈ L_all.map litVar, σ v = none) ∧
      (∀ rd ∈ rds, rd.2.1.length = rd.2.2.length) := by
  intro rds
  induction rds with
  | nil =>
    intro σ σ_fin L_all hr
    simp only [runGlobalWitnessAux, Option.some.injEq, Prod.mk.injEq] at hr
    rcases hr with ⟨rfl, rfl⟩
    exact ⟨rfl, List.nodup_nil, fun _ h => False.elim (List.not_mem_nil h),
      fun _ h => False.elim (List.not_mem_nil h)⟩
  | cons rd rest ih =>
    rcases rd with ⟨i, js, gs⟩
    intro σ σ_fin L_all hr
    dsimp only [runGlobalWitnessAux] at hr
    cases h1 : runDNFWitnessAux (Gs.get i) js (gs.map Sigma.fst) σ with
    | none => rw [h1] at hr; cases hr
    | some o₁ =>
      rcases o₁ with ⟨τ_c, L_c⟩
      rw [h1] at hr
      dsimp only at hr
      set β_bits := (gs.map fun g => List.ofFn g.2).flatten
      set σ_next := applyLitBits L_c β_bits σ
      cases h2 : runGlobalWitnessAux Gs rest σ_next with
      | none => rw [h2] at hr; cases hr
      | some o₂ =>
        rcases o₂ with ⟨σ_f, L_rest⟩
        rw [h2, Option.some.injEq, Prod.mk.injEq] at hr
        rcases hr with ⟨rfl, rfl⟩
        have hGi : Gs.get i ∈ Gs := List.get_mem Gs i
        obtain ⟨hjs_len, hLc_len, hLc_nd, hLc_free, _, _⟩ :=
          runDNFWitnessAux_invariants (hwidth _ hGi) (hnodup _ hGi)
            (gs.map Sigma.fst) js σ τ_c L_c h1
        rw [List.length_map] at hjs_len
        have hβ_len : β_bits.length = L_c.length := by
          rw [global_beta_bits_length, hLc_len]
        obtain ⟨hLr_len, hLr_nd, hLr_free, hrest_js⟩ := ih σ_next σ_f L_rest h2
        have hdisj : ∀ v ∈ L_rest.map litVar, v ∉ L_c.map litVar := fun v hv =>
          ((applyLitBits_free_iff L_c β_bits σ v hβ_len).mp (hLr_free v hv)).2
        have hfree_orig : ∀ v ∈ L_rest.map litVar, σ v = none := fun v hv =>
          ((applyLitBits_free_iff L_c β_bits σ v hβ_len).mp (hLr_free v hv)).1
        refine ⟨?_, ?_, ?_, ?_⟩
        · simp only [List.length_append, List.map_cons, List.sum_cons]
          rw [hLc_len, List.map_map, Function.comp_def, hLr_len]
        · rw [List.map_append]
          exact List.nodup_append.mpr ⟨hLc_nd, hLr_nd, fun u hu w hw heq => by
            subst heq; exact hdisj u hw hu⟩
        · intro v hv
          rw [List.map_append, List.mem_append] at hv
          rcases hv with hv1 | hv2
          · exact hLc_free v hv1
          · exact hfree_orig v hv2
        · intro rd' hrd'
          rcases List.mem_cons.mp hrd' with rfl | hmem
          · exact hjs_len
          · exact hrest_js rd' hmem

/-- **Unique Completion of Global Prewitnesses (Remark 2, Section 6.2)**:
if two global executions share the same `(i, gs)` prewitness sequence and both succeed from `σ`,
their term-index sequences are identical (`rds₁ = rds₂`). -/
theorem runGlobalWitnessAux_unique {n k : ℕ} (Gs : List (DNF n)) :
    ∀ (rds₁ rds₂ : List (GlobalExecRound Gs k)) (σ : Restriction n)
      (o₁ o₂ : Restriction n × List (Literal n)),
      rds₁.map (fun rd => (rd.1, rd.2.2)) = rds₂.map (fun rd => (rd.1, rd.2.2)) →
      runGlobalWitnessAux Gs rds₁ σ = some o₁ →
      runGlobalWitnessAux Gs rds₂ σ = some o₂ →
      rds₁ = rds₂ := by
  intro rds₁
  induction rds₁ with
  | nil =>
    intro rds₂ _ _ _ hmap _ _
    cases rds₂ <;> simp at hmap
    rfl
  | cons rd₁ tl₁ ih =>
    rcases rd₁ with ⟨i₁, js₁, gs₁⟩
    intro rds₂ σ o₁ o₂ hmap hr₁ hr₂
    cases rds₂ with
    | nil => simp at hmap
    | cons rd₂ tl₂ =>
      rcases rd₂ with ⟨i₂, js₂, gs₂⟩
      simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at hmap
      rcases hmap with ⟨⟨rfl, rfl⟩, hmap_tl⟩
      dsimp only [runGlobalWitnessAux] at hr₁ hr₂
      cases hd₁ : runDNFWitnessAux (Gs.get i₁) js₁ (gs₁.map Sigma.fst) σ with
      | none => rw [hd₁] at hr₁; cases hr₁
      | some c₁ =>
        cases hd₂ : runDNFWitnessAux (Gs.get i₁) js₂ (gs₁.map Sigma.fst) σ with
        | none => rw [hd₂] at hr₂; cases hr₂
        | some c₂ =>
          have hjs : js₁ = js₂ :=
            runDNFWitnessAux_unique_js (Gs.get i₁) (gs₁.map Sigma.fst) js₁ js₂ σ c₁ c₂ hd₁ hd₂
          subst hjs
          have hc_eq : c₁ = c₂ := Option.some.inj (hd₁.symm.trans hd₂)
          subst hc_eq
          rw [hd₁] at hr₁ hr₂
          dsimp only at hr₁ hr₂
          set σ_next := applyLitBits c₁.2 ((gs₁.map fun g => List.ofFn g.2).flatten) σ
          cases hg₁ : runGlobalWitnessAux Gs tl₁ σ_next with
          | none => rw [hg₁] at hr₁; cases hr₁
          | some r₁ =>
            cases hg₂ : runGlobalWitnessAux Gs tl₂ σ_next with
            | none => rw [hg₂] at hr₂; cases hr₂
            | some r₂ =>
              exact congrArg (⟨i₁, js₁, gs₁⟩ :: ·) (ih tl₂ σ_next r₁ r₂ hmap_tl hg₁ hg₂)

/-! ### Powerful Refutation Lemma (`exists_powerful_refutation`, Lemma 6 & Corollary 1) -/

/-- Pair a single-DNF prewitness `ps : List (PWStep k)` with a flat `bs : List Bool` of matching
total length `(ps.map (·.1.val + 1)).sum` to produce `List (GlobalPWStep k)`. -/
@[expose] def pairStepsWithBits {k : ℕ} :
    (ps : List (PWStep k)) → (bs : List Bool) →
      bs.length = (ps.map fun s => s.1.val + 1).sum → List (GlobalPWStep k)
  | [], _, _ => []
  | step :: ps_tl, bs, hlen =>
    let s := step.1.val + 1
    have hs_le : s ≤ bs.length := by
      simp only [List.map_cons, List.sum_cons] at hlen
      omega
    let β₀ : Fin s → Bool := fun idx => bs[idx.val]'(lt_of_lt_of_le idx.isLt hs_le)
    ⟨step, β₀⟩ :: pairStepsWithBits ps_tl (bs.drop s) (by
      simp only [List.map_cons, List.sum_cons] at hlen
      rw [List.length_drop]
      omega)

/-- Specification of `pairStepsWithBits`: preserves length, first projections, and flat bits. -/
theorem pairStepsWithBits_spec {k : ℕ} :
    ∀ (ps : List (PWStep k)) (bs : List Bool)
      (hlen : bs.length = (ps.map fun s => s.1.val + 1).sum),
      (pairStepsWithBits ps bs hlen).length = ps.length ∧
      (pairStepsWithBits ps bs hlen).map Sigma.fst = ps ∧
      ((pairStepsWithBits ps bs hlen).map fun g => List.ofFn g.2).flatten = bs := by
  intro ps
  induction ps with
  | nil =>
    intro bs hlen
    simp only [List.map_nil, List.sum_nil, List.length_eq_zero_iff] at hlen
    subst hlen
    exact ⟨rfl, rfl, rfl⟩
  | cons step ps_tl ih =>
    intro bs hlen
    dsimp only [pairStepsWithBits]
    set s := step.1.val + 1
    have hs_le : s ≤ bs.length := by
      simp only [List.map_cons, List.sum_cons] at hlen; omega
    have hdrop_len : (bs.drop s).length = (ps_tl.map fun x => x.1.val + 1).sum := by
      simp only [List.map_cons, List.sum_cons] at hlen
      rw [List.length_drop]; omega
    obtain ⟨ih1, ih2, ih3⟩ := ih (bs.drop s) hdrop_len
    simp only [List.length_cons, List.map_cons, List.flatten_cons]
    refine ⟨congrArg (· + 1) ih1, congrArg (step :: ·) ih2, ?_⟩
    change (List.ofFn fun idx : Fin s => bs[idx.val]'(lt_of_lt_of_le idx.isLt hs_le)) ++
        ((pairStepsWithBits ps_tl (bs.drop s) hdrop_len).map fun g => List.ofFn g.2).flatten = bs
    rw [ih3]
    have hofFn_take :
        (List.ofFn fun idx : Fin s => bs[idx.val]'(lt_of_lt_of_le idx.isLt hs_le)) =
          bs.take s := by
      apply List.ext_getElem
      · rw [List.length_ofFn, List.length_take_of_le hs_le]
      · intro idx _ _
        rw [List.getElem_ofFn, List.getElem_take]
    rw [hofFn_take, List.take_append_drop]

/-- Complete binary query tree over `L : List (Literal n)` feeding query answers `bs` to `cont`. -/
@[expose] def fullQueryTree {n : ℕ} :
    List (Literal n) → (List Bool → DecisionTree n) → DecisionTree n
  | [], cont => cont []
  | l :: ls, cont =>
    Cslib.DecisionTree.node l.1
      (fullQueryTree ls (fun bs => cont (false :: bs)))
      (fullQueryTree ls (fun bs => cont (true :: bs)))

/-- Base case of `fullQueryTree` on the empty literal list. -/
@[simp] theorem fullQueryTree_nil {n : ℕ} (cont : List Bool → DecisionTree n) :
    fullQueryTree [] cont = cont [] := rfl

/-- Recursive step of `fullQueryTree` on a cons literal list. -/
@[simp] theorem fullQueryTree_cons {n : ℕ} (l : Literal n) (ls : List (Literal n))
    (cont : List Bool → DecisionTree n) :
    fullQueryTree (l :: ls) cont =
      Cslib.DecisionTree.node l.1
        (fullQueryTree ls (fun bs => cont (false :: bs)))
        (fullQueryTree ls (fun bs => cont (true :: bs))) := rfl

/-- Depth bound for `fullQueryTree`. -/
theorem fullQueryTree_depth_le {n : ℕ} :
    ∀ (L : List (Literal n)) (cont : List Bool → DecisionTree n) (d : ℕ),
      (∀ bs : List Bool, bs.length = L.length → (cont bs).depth ≤ d) →
      (fullQueryTree L cont).depth ≤ L.length + d := by
  intro L
  induction L with
  | nil =>
    intro cont d hcont
    simpa [fullQueryTree] using hcont [] rfl
  | cons l ls ih =>
    intro cont d hcont
    simp only [fullQueryTree, Cslib.DecisionTree.depth_node, List.length_cons]
    have hlo := ih (fun bs => cont (false :: bs)) d
      (fun bs hbs => hcont (false :: bs) (by simp [hbs]))
    have hhi := ih (fun bs => cont (true :: bs)) d
      (fun bs hbs => hcont (true :: bs) (by simp [hbs]))
    omega

/-- Leaf membership characterization for `dtLeavesAux (fullQueryTree L cont)`. -/
theorem dtLeavesAux_fullQueryTree_mem {n : ℕ} :
    ∀ (L : List (Literal n)) (cont : List Bool → DecisionTree n)
      (α : Restriction n) (pathLits : List (Literal n)),
      (L.map litVar).Nodup →
      (∀ v ∈ L.map litVar, α v = none) →
      ∀ leaf ∈ dtLeavesAux (fullQueryTree L cont) α pathLits,
        ∃ (bs : List Bool) (pl' : List (Literal n)),
          bs.length = L.length ∧
          leaf ∈ dtLeavesAux (cont bs) (applyLitBits L bs α) pl' := by
  intro L
  induction L with
  | nil =>
    intro cont α pathLits _ _ leaf hleaf
    exact ⟨[], pathLits, rfl, hleaf⟩
  | cons l ls ih =>
    intro cont α pathLits hnd hfree leaf hleaf
    rw [List.map_cons, List.nodup_cons] at hnd
    have hαl : α l.1 = none := hfree l.1 List.mem_cons_self
    rw [fullQueryTree_cons, dtLeavesAux_node] at hleaf
    rw [hαl] at hleaf
    dsimp only at hleaf
    rcases List.mem_append.mp hleaf with hlo | hhi
    · have hfree_lo : ∀ v ∈ ls.map litVar, Function.update α l.1 (some false) v = none := by
        intro v hv
        have hvl : v ≠ l.1 := fun heq => hnd.1 (by subst heq; exact hv)
        rw [Function.update_of_ne hvl]
        exact hfree v (List.mem_cons_of_mem _ hv)
      obtain ⟨bs, pl', hbs_len, hmem⟩ :=
        ih (fun bs => cont (false :: bs)) (Function.update α l.1 (some false))
          ((l.1, false) :: pathLits) hnd.2 hfree_lo leaf hlo
      exact ⟨false :: bs, pl', by simp [hbs_len], by simpa [applyLitBits_cons_cons] using hmem⟩
    · have hfree_hi : ∀ v ∈ ls.map litVar, Function.update α l.1 (some true) v = none := by
        intro v hv
        have hvl : v ≠ l.1 := fun heq => hnd.1 (by subst heq; exact hv)
        rw [Function.update_of_ne hvl]
        exact hfree v (List.mem_cons_of_mem _ hv)
      obtain ⟨bs, pl', hbs_len, hmem⟩ :=
        ih (fun bs => cont (true :: bs)) (Function.update α l.1 (some true))
          ((l.1, true) :: pathLits) hnd.2 hfree_hi leaf hhi
      exact ⟨true :: bs, pl', by simp [hbs_len], by simpa [applyLitBits_cons_cons] using hmem⟩

/-- When every variable in `L` is free in `ρ`, `compRestr ρ` commutes with `applyLitBits L bs`. -/
theorem compRestr_applyLitBits_of_free {n : ℕ} (ρ : Restriction n) :
    ∀ (L : List (Literal n)) (bs : List Bool) (α : Restriction n),
      (∀ v ∈ L.map litVar, ρ v = none) →
      compRestr ρ (applyLitBits L bs α) = applyLitBits L bs (compRestr ρ α) := by
  intro L
  induction L with
  | nil => intro _ _ _; rfl
  | cons l ls ih =>
    intro bs α hρ_free
    cases bs with
    | nil => rfl
    | cons b rest =>
      rw [applyLitBits_cons_cons, applyLitBits_cons_cons,
        ih rest (Function.update α l.1 (some b))
          (fun v hv => hρ_free v (List.mem_cons_of_mem _ hv))]
      congr 1
      funext u
      by_cases hul : u = l.1
      · subst hul
        have hρl : ρ l.1 = none := hρ_free l.1 List.mem_cons_self
        simp [hρl]
      · simp [compRestr_eval, hul]

/-- Choose one non-collapsed formula `i : Fin Gs.length` and its canonical single-DNF witness
`(js_c, ps_c, τ_c, L_c)` of target depth `min w rem` when `∃ i, w + 1 ≤ depth`. -/
private noncomputable def chooseJointRefStep {n k : ℕ} (hk1 : 1 ≤ k) (w : ℕ) (hw1 : 1 ≤ w)
    (Gs : List (DNF n)) (hwidth : ∀ G ∈ Gs, G.WidthAtMost k)
    (rem : ℕ) (hrem : 1 ≤ rem) (σ : Restriction n)
    (hex_i : ∃ i : Fin Gs.length, w + 1 ≤ (dnfCDT n (Gs.get i) σ).depth) :
    Sigma fun i : Fin Gs.length =>
      List (Fin (Gs.get i).length) × List (PWStep k) × Restriction n × List (Literal n) :=
  let i := Classical.choose hex_i
  have hdepth_i : w + 1 ≤ (dnfCDT n (Gs.get i) σ).depth := Classical.choose_spec hex_i
  let target := min w rem
  have htarget_pos : 0 < target := by dsimp only [target]; omega
  have htarget_d : target - 0 ≤ (dnfCDT n (Gs.get i) σ).depth := by dsimp only [target]; omega
  let hex := exists_runDNFWitnessAux_of_depth_ge hk1 (hwidth (Gs.get i) (List.get_mem Gs i))
    n 0 target σ htarget_pos htarget_d
  let js_c := Classical.choose hex
  let hex2 := Classical.choose_spec hex
  let ps_c := Classical.choose hex2
  let hex3 := Classical.choose_spec hex2
  let τ_c := Classical.choose hex3
  let hex4 := Classical.choose_spec hex3
  let L_c := Classical.choose hex4
  ⟨i, js_c, ps_c, τ_c, L_c⟩

private theorem chooseJointRefStep_spec {n k : ℕ} (hk1 : 1 ≤ k) (w : ℕ) (hw1 : 1 ≤ w)
    (Gs : List (DNF n)) (hwidth : ∀ G ∈ Gs, G.WidthAtMost k)
    (rem : ℕ) (hrem : 1 ≤ rem) (σ : Restriction n)
    (hex_i : ∃ i : Fin Gs.length, w + 1 ≤ (dnfCDT n (Gs.get i) σ).depth) :
    let st := chooseJointRefStep hk1 w hw1 Gs hwidth rem hrem σ hex_i
    1 ≤ st.2.2.1.length ∧
    st.2.2.1.length ≤ min w rem ∧
    min w rem ≤ (st.2.2.1.map fun s => s.1.val + 1).sum ∧
    (st.2.2.1.map fun s => s.1.val + 1).sum ≤ min w rem + k - 1 ∧
    runDNFWitnessAux (Gs.get st.1) st.2.1 st.2.2.1 σ = some (st.2.2.2.1, st.2.2.2.2) := by
  dsimp only [chooseJointRefStep]
  have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec (exists_runDNFWitnessAux_of_depth_ge hk1
      (hwidth (Gs.get (Classical.choose hex_i)) (List.get_mem Gs _))
      n 0 (min w rem) σ (by omega)
      (by have := Classical.choose_spec hex_i; omega)))))
  simpa only [Nat.sub_zero] using hspec

/-- Canonical joint decision-tree builder (Algorithm 3) for Lemma 6. -/
noncomputable def buildJointRefTree {n k : ℕ} (hk1 : 1 ≤ k) (w : ℕ) (hw1 : 1 ≤ w)
    (Gs : List (DNF n)) (hwidth : ∀ G ∈ Gs, G.WidthAtMost k) :
    ℕ → ℕ → Restriction n → DecisionTree n
  | 0, _, _ => .leaf false
  | fuel + 1, rem, σ =>
    if hrem : 1 ≤ rem then
      if hex_i : ∃ i : Fin Gs.length, w + 1 ≤ (dnfCDT n (Gs.get i) σ).depth then
        let st := chooseJointRefStep hk1 w hw1 Gs hwidth rem hrem σ hex_i
        let L_c := st.2.2.2.2
        if rem ≤ L_c.length then
          fullQueryTree (L_c.take rem) (fun _ => .leaf false)
        else
          fullQueryTree L_c (fun bs =>
            buildJointRefTree hk1 w hw1 Gs hwidth fuel (rem - L_c.length)
              (applyLitBits L_c bs σ))
      else
        .leaf false
    else
      .leaf false

/-- **Powerful Refutation Lemma (Lemma 6 & Corollary 1 of Section 6.1)**:
if `Gs` has no common `w`-truncated depth-`≤ t` decision tree under `ρ`, then `Gs` admits
a multi-round global witness `rds` starting at `ρ` with `1 ≤ rds.length ≤ ⌈t / w⌉` rounds
and total queried coordinate count `t ≤ L_all.length ≤ t + k - 1`. -/
theorem exists_powerful_refutation {n k w t : ℕ} (hk1 : 1 ≤ k) (hw1 : 1 ≤ w) (ht1 : 1 ≤ t)
    {Gs : List (DNF n)} (hwidth : ∀ G ∈ Gs, G.WidthAtMost k)
    (hnodup : ∀ G ∈ Gs, ∀ T ∈ G, (T.map litVar).Nodup)
    (ρ : Restriction n)
    (hfail : ¬∃ T : DecisionTree n, T.depth ≤ t ∧
      ∀ leaf ∈ dtLeaves T, ∀ G ∈ Gs,
        dtDepth (restrictFunc (restrictFunc (fun x => Cslib.Logic.PL.DNF.eval x G) ρ) leaf.1) ≤
          w) :
    ∃ (rds : List (GlobalExecRound Gs k)) (σ_fin : Restriction n) (L_all : List (Literal n)),
      1 ≤ rds.length ∧
      rds.length ≤ ceilDiv t w ∧
      t ≤ L_all.length ∧
      L_all.length ≤ t + k - 1 ∧
      (∀ rd ∈ rds, 1 ≤ rd.2.2.length ∧ rd.2.2.length ≤ t) ∧
      runGlobalWitnessAux Gs rds ρ = some (σ_fin, L_all) := by
  classical
  have hdepth_tree : ∀ (fuel rem : ℕ) (σ : Restriction n),
      (buildJointRefTree hk1 w hw1 Gs hwidth fuel rem σ).depth ≤ rem := by
    intro fuel
    induction fuel with
    | zero => intro rem _; simp [buildJointRefTree, Cslib.DecisionTree.depth_leaf]
    | succ fuel ih =>
      intro rem σ
      unfold buildJointRefTree
      by_cases hrem : 1 ≤ rem
      · simp only [hrem, ↓reduceDIte]
        by_cases hex_i : ∃ i : Fin Gs.length, w + 1 ≤ (dnfCDT n (Gs.get i) σ).depth
        · simp only [hex_i, ↓reduceDIte]
          let st := chooseJointRefStep hk1 w hw1 Gs hwidth rem hrem σ hex_i
          let L_c := st.2.2.2.2
          change (if rem ≤ L_c.length then
              fullQueryTree (L_c.take rem) (fun _ => .leaf false)
            else
              fullQueryTree L_c (fun bs =>
                buildJointRefTree hk1 w hw1 Gs hwidth fuel (rem - L_c.length)
                  (applyLitBits L_c bs σ))).depth ≤ rem
          by_cases hle_rem : rem ≤ L_c.length
          · simp only [hle_rem, ↓reduceIte]
            have hd := fullQueryTree_depth_le (L_c.take rem) (fun _ => .leaf false) 0
              (fun _ _ => by simp [Cslib.DecisionTree.depth_leaf])
            rw [List.length_take_of_le hle_rem] at hd
            omega
          · simp only [hle_rem, ↓reduceIte]
            have hd := fullQueryTree_depth_le L_c
              (fun bs => buildJointRefTree hk1 w hw1 Gs hwidth fuel (rem - L_c.length)
                (applyLitBits L_c bs σ))
              (rem - L_c.length)
              (fun bs _ => ih (rem - L_c.length) _)
            omega
        · simp only [hex_i, ↓reduceDIte, Cslib.DecisionTree.depth_leaf]
          exact Nat.zero_le rem
      · simp only [hrem, ↓reduceDIte, Cslib.DecisionTree.depth_leaf]
        exact Nat.zero_le rem
  let T₀ := buildJointRefTree hk1 w hw1 Gs hwidth t t ρ
  have hT₀_depth : T₀.depth ≤ t := hdepth_tree t t ρ
  have hex_bad_leaf : ∃ leaf ∈ dtLeaves T₀, ∃ G ∈ Gs,
      w < dtDepth (restrictFunc
        (restrictFunc (fun x => Cslib.Logic.PL.DNF.eval x G) ρ) leaf.1) := by
    by_contra hgood
    push Not at hgood
    exact hfail ⟨T₀, hT₀_depth, hgood⟩
  have hextract : ∀ (fuel rem : ℕ) (α : Restriction n) (pl : List (Literal n)),
      1 ≤ rem → rem ≤ fuel → rem ≤ t →
      (∃ leaf ∈ dtLeavesAux (buildJointRefTree hk1 w hw1 Gs hwidth fuel rem (compRestr ρ α)) α pl,
        ∃ G ∈ Gs,
          w < dtDepth
            (restrictFunc (restrictFunc (fun x => Cslib.Logic.PL.DNF.eval x G) ρ) leaf.1)) →
      ∃ (rds : List (GlobalExecRound Gs k)) (σ_fin : Restriction n) (L_all : List (Literal n)),
        1 ≤ rds.length ∧
        (rds.length - 1) * w < rem ∧
        rem ≤ L_all.length ∧
        L_all.length ≤ rem + k - 1 ∧
        (∀ rd ∈ rds, 1 ≤ rd.2.2.length ∧ rd.2.2.length ≤ t) ∧
        runGlobalWitnessAux Gs rds (compRestr ρ α) = some (σ_fin, L_all) := by
    intro fuel
    induction fuel with
    | zero =>
      intro rem _ _ hrem hrf _ _
      omega
    | succ fuel ih =>
      intro rem α pl hrem hrf hrt hex_lf
      rcases hex_lf with ⟨leaf, hleaf, G_bad, hG_bad, hw_lt⟩
      unfold buildJointRefTree at hleaf
      simp only [hrem, ↓reduceDIte] at hleaf
      by_cases hex_i : ∃ i : Fin Gs.length, w + 1 ≤ (dnfCDT n (Gs.get i) (compRestr ρ α)).depth
      · simp only [hex_i, ↓reduceDIte] at hleaf
        let st := chooseJointRefStep hk1 w hw1 Gs hwidth rem hrem (compRestr ρ α) hex_i
        let i := st.1
        let js_c := st.2.1
        let ps_c := st.2.2.1
        let τ_c := st.2.2.2.1
        let L_c := st.2.2.2.2
        change leaf ∈ dtLeavesAux (if rem ≤ L_c.length then
            fullQueryTree (L_c.take rem) (fun _ => .leaf false)
          else
            fullQueryTree L_c (fun bs =>
              buildJointRefTree hk1 w hw1 Gs hwidth fuel (rem - L_c.length)
                (applyLitBits L_c bs (compRestr ρ α)))) α pl at hleaf
        obtain ⟨hps1, hps_hi, hsum_lo, hsum_hi, hrun_c⟩ :=
          chooseJointRefStep_spec hk1 w hw1 Gs hwidth rem hrem (compRestr ρ α) hex_i
        change 1 ≤ ps_c.length at hps1
        change ps_c.length ≤ min w rem at hps_hi
        change min w rem ≤ (ps_c.map fun s => s.1.val + 1).sum at hsum_lo
        change (ps_c.map fun s => s.1.val + 1).sum ≤ min w rem + k - 1 at hsum_hi
        change runDNFWitnessAux (Gs.get i) js_c ps_c (compRestr ρ α) = some (τ_c, L_c) at hrun_c
        have hGi : Gs.get i ∈ Gs := List.get_mem Gs i
        obtain ⟨_, hLc_len, hLc_nd, hLc_free, _, _⟩ :=
          runDNFWitnessAux_invariants (hwidth _ hGi) (hnodup _ hGi)
            ps_c js_c (compRestr ρ α) τ_c L_c hrun_c
        have hps_le_t : ps_c.length ≤ t := by omega
        by_cases hle_rem : rem ≤ L_c.length
        · let bs₀ := List.replicate L_c.length false
          have hbs₀_len : bs₀.length = (ps_c.map fun s => s.1.val + 1).sum := by
            rw [List.length_replicate, hLc_len]
          let gs_c := pairStepsWithBits ps_c bs₀ hbs₀_len
          obtain ⟨hgs_len, hgs_fst, hgs_bits⟩ := pairStepsWithBits_spec ps_c bs₀ hbs₀_len
          refine ⟨[⟨i, js_c, gs_c⟩], applyLitBits L_c bs₀ (compRestr ρ α), L_c,
            by simp, by simp; omega, hle_rem, ?_, ?_, ?_⟩
          · omega
          · intro rd hrd
            simp only [List.mem_singleton] at hrd
            subst hrd
            dsimp only
            rw [hgs_len]
            exact ⟨hps1, hps_le_t⟩
          · dsimp only [runGlobalWitnessAux]
            rw [hgs_fst, hrun_c]
            dsimp only
            rw [hgs_bits, List.append_nil]
        · simp only [hle_rem, ↓reduceIte] at hleaf
          have hw_le_Lc : w ≤ L_c.length := by omega
          have hLc_pos : 1 ≤ L_c.length := by omega
          have hρ_free : ∀ v ∈ L_c.map litVar, ρ v = none := by
            intro v hv
            have hc_none := hLc_free v hv
            rw [compRestr_eval] at hc_none
            cases hρv : ρ v with
            | none => rfl
            | some _ => rw [hρv] at hc_none; cases hc_none
          have hα_free : ∀ v ∈ L_c.map litVar, α v = none := by
            intro v hv
            have hc_none := hLc_free v hv
            rw [compRestr_eval] at hc_none
            rw [hρ_free v hv] at hc_none
            exact hc_none
          obtain ⟨bs, pl', hbs_len, hleaf_child⟩ :=
            dtLeavesAux_fullQueryTree_mem L_c _ α pl hLc_nd hα_free leaf hleaf
          rw [← compRestr_applyLitBits_of_free ρ L_c bs α hρ_free] at hleaf_child
          obtain ⟨rds_tl, σ_fin, L_rest, hrds1, hmul_tl, hlo_tl, hhi_tl, hrd_tl, hrun_tl⟩ :=
            ih (rem - L_c.length) (applyLitBits L_c bs α) pl'
              (by omega) (by omega) (by omega) ⟨leaf, hleaf_child, G_bad, hG_bad, hw_lt⟩
          have hbs_sum : bs.length = (ps_c.map fun s => s.1.val + 1).sum := by
            rw [hbs_len, hLc_len]
          let gs_c := pairStepsWithBits ps_c bs hbs_sum
          obtain ⟨hgs_len, hgs_fst, hgs_bits⟩ := pairStepsWithBits_spec ps_c bs hbs_sum
          refine ⟨⟨i, js_c, gs_c⟩ :: rds_tl, σ_fin, L_c ++ L_rest,
            by simp, ?_, ?_, ?_, ?_, ?_⟩
          · simp only [List.length_cons, Nat.add_sub_cancel]
            have hsplit : rds_tl.length * w = (rds_tl.length - 1) * w + w := by
              have hsub := Nat.sub_add_cancel hrds1
              calc
                rds_tl.length * w = (rds_tl.length - 1 + 1) * w := by rw [hsub]
                _ = (rds_tl.length - 1) * w + w := by ring
            omega
          · rw [List.length_append]; omega
          · rw [List.length_append]; omega
          · intro rd hrd
            rcases List.mem_cons.mp hrd with rfl | hmem
            · dsimp only; rw [hgs_len]; exact ⟨hps1, hps_le_t⟩
            · exact hrd_tl rd hmem
          · dsimp only [runGlobalWitnessAux]
            rw [hgs_fst, hrun_c]
            dsimp only
            rw [hgs_bits, ← compRestr_applyLitBits_of_free ρ L_c bs α hρ_free, hrun_tl]
      · simp only [hex_i, ↓reduceDIte, dtLeavesAux_leaf, List.mem_singleton] at hleaf
        subst hleaf
        exfalso
        obtain ⟨i_bad, hi_bad⟩ := List.mem_iff_get.mp hG_bad
        have hle_w : (dnfCDT n (Gs.get i_bad) (compRestr ρ α)).depth ≤ w := by
          by_contra hgt
          exact hex_i ⟨i_bad, by omega⟩
        have heval_cdt : (dnfCDT n (Gs.get i_bad) (compRestr ρ α)).eval =
            restrictFunc
              (restrictFunc (fun x => Cslib.Logic.PL.DNF.eval x (Gs.get i_bad)) ρ) α := by
          rw [restrictFunc_compRestr]
          exact dnfCDT_eval_eq n (compRestr ρ α)
            (by simpa using (compRestr ρ α).free.card_le_univ)
        have hdt_le := le_trans
          (Cslib.DecisionTree.complexity_le_depth (Cslib.DecisionTree.computes_iff.mpr heval_cdt))
          hle_w
        rw [hi_bad] at hdt_le
        exact absurd hdt_le (not_le.mpr hw_lt)
  have hcomp_none : compRestr ρ (fun _ => none) = ρ := by
    funext i
    rw [compRestr_eval]
    cases ρ i <;> rfl
  obtain ⟨rds, σ_fin, L_all, hrds1, hmul_lt, hlo, hhi, hrd_bds, hrun⟩ :=
    hextract t t (fun _ => none) [] ht1 le_rfl le_rfl
      (by simpa [T₀, dtLeaves_eq_aux, hcomp_none] using hex_bad_leaf)
  rw [hcomp_none] at hrun
  have hrds_ceil : rds.length ≤ ceilDiv t w := by
    have h1 := le_ceilDiv_of_mul_lt hw1 hmul_lt
    omega
  exact ⟨rds, σ_fin, L_all, hrds1, hrds_ceil, hlo, hhi, hrd_bds, hrun⟩

/-! ### Finite Global Prewitness / Witness Pools and Global Witness Searcher (Lemma 7) -/

/-- Finite pool of inner-step sequences for a single global round (`1 ≤ r ≤ t` inner steps). -/
abbrev GlobalRoundStepsPool (t k : ℕ) : Type :=
  Sigma fun r : Fin t => Fin (r.val + 1) → GlobalPWStep k

/-- Finite pool of multi-round global prewitnesses (`1 ≤ R ≤ R_max` outer rounds, each naming
a formula index `i_c : Fin M_len` and an inner-step sequence in `GlobalRoundStepsPool t k`). -/
abbrev GlobalPrewitnessPool (M_len R_max t k : ℕ) : Type :=
  Sigma fun R_idx : Fin R_max => Fin (R_idx.val + 1) → Fin M_len × GlobalRoundStepsPool t k

/-- Convert a `GlobalRoundStepsPool` element to a list of `GlobalPWStep k`. -/
@[expose] def globalRoundStepsList {t k : ℕ} (rs : GlobalRoundStepsPool t k) :
    List (GlobalPWStep k) :=
  List.ofFn rs.2

/-- Explicit list formula for `globalRoundStepsList`. -/
theorem globalRoundStepsList_eq_ofFn {t k : ℕ} (rs : GlobalRoundStepsPool t k) :
    globalRoundStepsList rs = List.ofFn rs.2 := rfl

/-- Total number of queried variables specified by a `GlobalPrewitnessPool` element `P`. -/
@[expose] def globalPrewitnessSize {M_len R_max t k : ℕ}
    (P : GlobalPrewitnessPool M_len R_max t k) : ℕ :=
  ((List.ofFn P.2).map fun rd =>
    ((globalRoundStepsList rd.2).map fun g => g.1.1.val + 1).sum).sum

/-- Explicit sum formula for `globalPrewitnessSize`. -/
theorem globalPrewitnessSize_eq_sum {M_len R_max t k : ℕ}
    (P : GlobalPrewitnessPool M_len R_max t k) :
    globalPrewitnessSize P =
      ((List.ofFn P.2).map fun rd =>
        ((globalRoundStepsList rd.2).map fun g => g.1.1.val + 1).sum).sum := rfl

/-- Finite pool of term-index completions for a fixed global prewitness `P` on `Gs`. -/
abbrev GlobalCompletionFor {n R_max t k : ℕ} (Gs : List (DNF n))
    (P : GlobalPrewitnessPool Gs.length R_max t k) : Type :=
  ∀ c : Fin (P.1.val + 1), Fin ((P.2 c).2.1.val + 1) → Fin (Gs.get (P.2 c).1).length

/-- Assemble `(P, jss)` into `List (GlobalExecRound Gs k)` for `runGlobalWitnessAux`. -/
@[expose] def mkGlobalExecRounds {n R_max t k : ℕ} (Gs : List (DNF n))
    (P : GlobalPrewitnessPool Gs.length R_max t k)
    (jss : GlobalCompletionFor Gs P) : List (GlobalExecRound Gs k) :=
  List.ofFn fun c : Fin (P.1.val + 1) =>
    ⟨(P.2 c).1, List.ofFn (jss c), globalRoundStepsList (P.2 c).2⟩

/-- Explicit list formula for `mkGlobalExecRounds`. -/
theorem mkGlobalExecRounds_eq_ofFn {n R_max t k : ℕ} (Gs : List (DNF n))
    (P : GlobalPrewitnessPool Gs.length R_max t k)
    (jss : GlobalCompletionFor Gs P) :
    mkGlobalExecRounds Gs P jss =
      List.ofFn fun c : Fin (P.1.val + 1) =>
        ⟨(P.2 c).1, List.ofFn (jss c), globalRoundStepsList (P.2 c).2⟩ := rfl

/-- Projection of `mkGlobalExecRounds` to `(formulaIdx, gs)` depends only on `P`. -/
theorem mkGlobalExecRounds_prewitness_map {n R_max t k : ℕ} (Gs : List (DNF n))
    (P : GlobalPrewitnessPool Gs.length R_max t k)
    (jss : GlobalCompletionFor Gs P) :
    (mkGlobalExecRounds Gs P jss).map (fun rd => (rd.1, rd.2.2)) =
      List.ofFn (fun c : Fin (P.1.val + 1) => ((P.2 c).1, globalRoundStepsList (P.2 c).2)) := by
  unfold mkGlobalExecRounds
  rw [List.map_ofFn]
  rfl

/-- Total queried size of `mkGlobalExecRounds Gs P jss` equals `globalPrewitnessSize P`. -/
theorem mkGlobalExecRounds_size_eq {n R_max t k : ℕ} (Gs : List (DNF n))
    (P : GlobalPrewitnessPool Gs.length R_max t k)
    (jss : GlobalCompletionFor Gs P) :
    ((mkGlobalExecRounds Gs P jss).map fun rd =>
        (rd.2.2.map fun g => g.1.1.val + 1).sum).sum =
      globalPrewitnessSize P := by
  unfold mkGlobalExecRounds globalPrewitnessSize
  rw [List.map_ofFn, List.map_ofFn]
  rfl

/-- Finite pool of all candidate global complete witnesses `(P, jss)` on `Gs`. -/
abbrev GlobalCompleteWitnessPool {n : ℕ} (Gs : List (DNF n)) (R_max t k : ℕ) : Type :=
  Sigma fun P : GlobalPrewitnessPool Gs.length R_max t k => GlobalCompletionFor Gs P

/-- Decoupled Global Witness Searcher (Algorithm 4, Section 6.2):
takes only `z : Assignment n` and prewitness rounds `prs`, recovering the unique list of
term-index vectors (or `none`). -/
@[expose] def globalWitnessSearcher {n k : ℕ} (Gs : List (DNF n)) :
    (prs : List (Fin Gs.length × List (GlobalPWStep k))) → Assignment n →
      Option (List (List ℕ))
  | [], _ => some []
  | (i, gs) :: prs_tl, z =>
    match witnessSearcher (Gs.get i) (gs.map Sigma.fst) z with
    | none => none
    | some js_c =>
      let L_pos := (List.zipWith
        (fun j g => selectPosLits k g.1.2.1.val ((Gs.get i).get j)) js_c gs).flatten
      let β_bits := (gs.map fun g => List.ofFn g.2).flatten
      let z_next := (applyLitBits L_pos β_bits (fun _ => none)).fill z
      match globalWitnessSearcher Gs prs_tl z_next with
      | none => none
      | some rest => some ((js_c.map Fin.val) :: rest)

/-- Selected literals reconstructed from `(js, gs)` match the execution trace `o.2`. -/
theorem selectPosLits_zipWith_eq_of_run {n k : ℕ} {G : DNF n} (hwidth : G.WidthAtMost k) :
    ∀ (gs : List (GlobalPWStep k)) (js : List (Fin G.length)) (σ : Restriction n)
      (o : Restriction n × List (Literal n)),
      runDNFWitnessAux G js (gs.map Sigma.fst) σ = some o →
      (List.zipWith (fun j g => selectPosLits k g.1.2.1.val (G.get j)) js gs).flatten = o.2 := by
  intro gs
  induction gs with
  | nil =>
    intro js σ o hr
    cases js with
    | nil =>
      rcases o with ⟨σ_o, L_o⟩
      simp only [List.map_nil, runDNFWitnessAux_nil_nil, Option.some.injEq, Prod.mk.injEq] at hr
      rw [← hr.2]; rfl
    | cons _ _ => simp at hr
  | cons g gs_tl ih =>
    intro js σ o hr
    cases js with
    | nil => simp at hr
    | cons j js_tl =>
      simp only [List.map_cons] at hr
      rw [runDNFWitnessAux_cons_cons] at hr
      split_ifs at hr with hc
      cases htl : runDNFWitnessAux G js_tl (gs_tl.map Sigma.fst)
          (applyLitBits (termFreeLits σ (G.get j)) (List.ofFn g.1.2.2) σ) with
      | none => rw [htl] at hr; cases hr
      | some o_tl =>
        rw [htl, Option.some.injEq] at hr
        subst hr
        simp only [List.zipWith_cons_cons, List.flatten_cons]
        have hTk : (G.get j).length ≤ k := hwidth _ (List.get_mem G j)
        rw [← hc.2.1, selectPosLits_relPosSet_eq σ (G.get j) hTk, ih js_tl _ o_tl htl]

/-- Exact characterization of when `globalWitnessSearcher` returns the true term-index list. -/
theorem globalWitnessSearcher_eq_some_iff {n k : ℕ} {Gs : List (DNF n)}
    (hwidth : ∀ G ∈ Gs, G.WidthAtMost k)
    (hnodup : ∀ G ∈ Gs, ∀ T ∈ G, (T.map litVar).Nodup) :
    ∀ (rds : List (GlobalExecRound Gs k)) (σ σ_fin : Restriction n) (L_all : List (Literal n)),
      runGlobalWitnessAux Gs rds σ = some (σ_fin, L_all) →
      ∀ y : Assignment n,
        globalWitnessSearcher Gs (rds.map fun rd => (rd.1, rd.2.2)) (σ.fill y) =
          some (rds.map fun rd => rd.2.1.map Fin.val) ↔
        ∀ l ∈ L_all, y l.1 = l.2 := by
  intro rds
  induction rds with
  | nil =>
    intro σ σ_fin L_all hr y
    simp only [runGlobalWitnessAux, Option.some.injEq, Prod.mk.injEq] at hr
    rcases hr with ⟨rfl, rfl⟩
    simp [globalWitnessSearcher]
  | cons rd rds_tl ih =>
    rcases rd with ⟨i, js, gs⟩
    intro σ σ_fin L_all hr y
    dsimp only [runGlobalWitnessAux] at hr
    cases hd : runDNFWitnessAux (Gs.get i) js (gs.map Sigma.fst) σ with
    | none => rw [hd] at hr; cases hr
    | some o_c =>
      rcases o_c with ⟨τ_c, L_c⟩
      rw [hd] at hr
      dsimp only at hr
      set β_bits := (gs.map fun g => List.ofFn g.2).flatten
      set σ_next := applyLitBits L_c β_bits σ
      cases hg : runGlobalWitnessAux Gs rds_tl σ_next with
      | none => rw [hg] at hr; cases hr
      | some o_tl =>
        rcases o_tl with ⟨σ_f, L_rest⟩
        rw [hg, Option.some.injEq, Prod.mk.injEq] at hr
        rcases hr with ⟨rfl, rfl⟩
        have hGi : Gs.get i ∈ Gs := List.get_mem Gs i
        obtain ⟨_, hLc_len, hLc_nd, _, _, _⟩ :=
          runDNFWitnessAux_invariants (hwidth _ hGi) (hnodup _ hGi)
            (gs.map Sigma.fst) js σ τ_c L_c hd
        have hβ_len : β_bits.length = L_c.length := by
          rw [global_beta_bits_length, hLc_len]
        have hws_iff := witnessSearcher_eq_some_iff (hwidth _ hGi) (hnodup _ hGi) hd y
        have hLpos_eq :
            (List.zipWith (fun j g => selectPosLits k g.1.2.1.val ((Gs.get i).get j))
              js gs).flatten = L_c :=
          selectPosLits_zipWith_eq_of_run (hwidth _ hGi) gs js σ (τ_c, L_c) hd
        have hz_next :
            (applyLitBits L_c β_bits (fun _ => none)).fill (σ.fill y) = σ_next.fill y :=
          applyLitBits_none_apply_eq L_c β_bits σ y hLc_nd hβ_len
        have hih := ih σ_next σ_f L_rest hg y
        simp only [List.map_cons, globalWitnessSearcher]
        constructor
        · intro hsearch
          cases hw1 : witnessSearcher (Gs.get i) (gs.map Sigma.fst) (σ.fill y) with
          | none => rw [hw1] at hsearch; cases hsearch
          | some js_found =>
            rw [hw1] at hsearch
            dsimp only at hsearch
            cases hw2 : globalWitnessSearcher Gs (rds_tl.map fun rd => (rd.1, rd.2.2))
                ((applyLitBits
                  ((List.zipWith (fun j g => selectPosLits k g.1.2.1.val ((Gs.get i).get j))
                    js_found gs).flatten)
                  β_bits (fun _ => none)).fill (σ.fill y)) with
            | none => rw [hw2] at hsearch; cases hsearch
            | some rest_found =>
              rw [hw2, Option.some.injEq, List.cons.injEq] at hsearch
              rcases hsearch with ⟨hjs_vals, hrest_eq⟩
              have hjs_eq : js_found = js :=
                List.map_injective_iff.mpr Fin.val_injective hjs_vals
              subst hjs_eq; subst hrest_eq
              have hsat_c := hws_iff.mp hw1
              rw [hLpos_eq, hz_next] at hw2
              have hsat_tl := hih.mp hw2
              intro l hl
              rcases List.mem_append.mp hl with h1 | h2
              · exact hsat_c l h1
              · exact hsat_tl l h2
        · intro hall
          have hsat_c : ∀ l ∈ L_c, y l.1 = l.2 :=
            fun l hl => hall l (List.mem_append_left _ hl)
          have hsat_tl : ∀ l ∈ L_rest, y l.1 = l.2 :=
            fun l hl => hall l (List.mem_append_right _ hl)
          rw [hws_iff.mpr hsat_c]
          dsimp only
          rw [hLpos_eq, hz_next, hih.mpr hsat_tl]

/-- **Lemma 7 (`Pr_{y ~ U_n} = 2^{-S}`)**:
`globalWitnessSearcher` recovers the exact term-index vectors with uniform probability
`(1 / 2) ^ S` where `S` is the total number of queried variables. -/
theorem globalWitnessSearcher_uniform_prob_eq {n k : ℕ} {Gs : List (DNF n)}
    (hwidth : ∀ G ∈ Gs, G.WidthAtMost k)
    (hnodup : ∀ G ∈ Gs, ∀ T ∈ G, (T.map litVar).Nodup)
    {rds : List (GlobalExecRound Gs k)} {σ σ_fin : Restriction n} {L_all : List (Literal n)}
    (hrun : runGlobalWitnessAux Gs rds σ = some (σ_fin, L_all)) :
    ((Finset.univ.filter fun y : Assignment n =>
        globalWitnessSearcher Gs (rds.map fun rd => (rd.1, rd.2.2)) (σ.fill y) =
          some (rds.map fun rd => rd.2.1.map Fin.val)).card : ℝ) / (2 ^ n : ℝ) =
      (1 / 2 : ℝ) ^ ((rds.map fun rd => (rd.2.2.map fun g => g.1.1.val + 1).sum).sum) := by
  classical
  obtain ⟨hlen_L, hnd_L, _, _⟩ :=
    runGlobalWitnessAux_invariants hwidth hnodup rds σ σ_fin L_all hrun
  have hfilt :
      (Finset.univ.filter fun y : Assignment n =>
          globalWitnessSearcher Gs (rds.map fun rd => (rd.1, rd.2.2)) (σ.fill y) =
            some (rds.map fun rd => rd.2.1.map Fin.val)) =
        (Finset.univ.filter fun y : Assignment n => ∀ l ∈ L_all, y l.1 = l.2) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact globalWitnessSearcher_eq_some_iff hwidth hnodup rds σ σ_fin L_all hrun y
  rw [hfilt, ← hlen_L]
  exact subcube_lit_prob_eq hnd_L

end Papers.arxiv_2301_10102
