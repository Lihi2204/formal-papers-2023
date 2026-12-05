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

public import Papers.arxiv_2301_10102.Primitives
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Single-Switching Witnesses, Prewitnesses, and the Decoupled Witness Searcher

Formalizes the witness machinery from Section 5 of Lyu's paper:
- Relative-position literal extraction (`relPosSet`, `selectPosLits`).
- Witness and prewitness steps (`PWStep`, `PrewitnessPool`, Definitions 4 and 5).
- Execution of complete witnesses (`runDNFWitnessAux`), unique completion
  (`runDNFWitnessAux_unique_js`, Remark 1), and extraction from deep canonical trees
  (`exists_runDNFWitnessAux_of_depth_ge`).
- The decoupled witness searcher (Algorithm 2, `witnessSearcher`) and its exact `2^{-s}`
  uniform recovery probability (`witnessSearcher_uniform_prob_eq`, Lemma 5).
- Hybrid restrictions (`mkHybridRestr`) and outside-`Λ` kill/keep CNF clauses
  (`killOutClause`, `keepOutClauses`).
-/

public section

namespace Papers.arxiv_2301_10102

/-! ### Relative-Position Literal Selection -/

/-- Relative-position subset `B ⊆ Fin k` of free literals in `T` under `σ`. -/
@[expose] def relPosSet {n : ℕ} (σ : Restriction n) (T : Term n) (k : ℕ) : Finset (Fin k) :=
  Finset.univ.filter fun u : Fin k => ∃ h : u.val < T.length, σ (T[u.val]'h).1 = none

/-- Extract literals of `L` at relative positions `(pos + idx) ∈ B`. -/
@[expose] def selectPosLitsAux {n : ℕ} (k : ℕ) (B : Finset (Fin k)) :
    ℕ → List (Literal n) → List (Literal n)
  | _, [] => []
  | pos, l :: tl =>
    if decide (∃ h : pos < k, (⟨pos, h⟩ : Fin k) ∈ B) then
      l :: selectPosLitsAux k B (pos + 1) tl
    else
      selectPosLitsAux k B (pos + 1) tl

/-- Extract literals of `T` whose relative positions belong to `B ⊆ Fin k`. -/
@[expose] def selectPosLits {n : ℕ} (k : ℕ) (B : Finset (Fin k)) (T : Term n) :
    List (Literal n) :=
  selectPosLitsAux k B 0 T

/-- Exact length of `selectPosLitsAux`. -/
theorem selectPosLitsAux_length {n : ℕ} (k : ℕ) (B : Finset (Fin k)) :
    ∀ (L : List (Literal n)) (pos : ℕ), pos + L.length ≤ k →
      (selectPosLitsAux k B pos L).length =
        (B.filter fun u : Fin k => pos ≤ u.val ∧ u.val < pos + L.length).card := by
  intro L
  induction L with
  | nil =>
    intro pos _
    simp only [selectPosLitsAux, List.length_nil, Nat.add_zero]
    have hemp : (B.filter fun u : Fin k => pos ≤ u.val ∧ u.val < pos) = ∅ := by
      ext u; simp
    rw [hemp, Finset.card_empty]
  | cons l tl ih =>
    intro pos hle
    simp only [List.length_cons] at hle ⊢
    have hpk : pos < k := by omega
    have hih := ih (pos + 1) (by omega)
    dsimp only [selectPosLitsAux]
    by_cases hmem : (⟨pos, hpk⟩ : Fin k) ∈ B
    · have hex : ∃ h : pos < k, (⟨pos, h⟩ : Fin k) ∈ B := ⟨hpk, hmem⟩
      simp only [decide_eq_true hex, ↓reduceIte, List.length_cons, hih]
      have hfilt : (B.filter fun u : Fin k => pos ≤ u.val ∧ u.val < pos + (tl.length + 1)) =
          insert (⟨pos, hpk⟩ : Fin k)
            (B.filter fun u : Fin k => pos + 1 ≤ u.val ∧ u.val < pos + 1 + tl.length) := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨huB, h1, h2⟩
          by_cases heq : u.val = pos
          · exact Or.inl (Fin.ext (show u.val = (⟨pos, hpk⟩ : Fin k).val from heq))
          · exact Or.inr ⟨huB, by omega, by omega⟩
        · rintro (rfl | ⟨huB, h1, h2⟩)
          · exact ⟨hmem, le_rfl, by dsimp only; omega⟩
          · exact ⟨huB, by omega, by omega⟩
      have hnot : (⟨pos, hpk⟩ : Fin k) ∉
          B.filter (fun u : Fin k => pos + 1 ≤ u.val ∧ u.val < pos + 1 + tl.length) := by
        simp
      rw [hfilt, Finset.card_insert_of_notMem hnot]
    · have hnex : ¬∃ h : pos < k, (⟨pos, h⟩ : Fin k) ∈ B := by
        rintro ⟨_, hm⟩; exact hmem hm
      simp only [decide_eq_false hnex, Bool.false_eq_true, ↓reduceIte, hih]
      congr 1
      ext u
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨huB, h1, h2⟩
        exact ⟨huB, by omega, by omega⟩
      · rintro ⟨huB, h1, h2⟩
        have hne : u.val ≠ pos := fun heq =>
          hmem ((Fin.ext (show u.val = (⟨pos, hpk⟩ : Fin k).val from heq)) ▸ huB)
        exact ⟨huB, by omega, by omega⟩

/-- Selecting `relPosSet σ T k` from `T` recovers `termFreeLits σ T`. -/
theorem selectPosLits_relPosSet_eq {n : ℕ} (σ : Restriction n) (T : Term n) {k : ℕ}
    (hTk : T.length ≤ k) :
    selectPosLits k (relPosSet σ T k) T = termFreeLits σ T := by
  unfold selectPosLits
  rw [termFreeLits_eq_filter]
  suffices ∀ (L : List (Literal n)) (pos : ℕ),
      T.drop pos = L → pos + L.length ≤ k →
      selectPosLitsAux k (relPosSet σ T k) pos L =
        L.filter (fun l => decide (σ l.1 = none)) from
    this T 0 rfl (by omega)
  intro L
  induction L with
  | nil => intro _ _ _; rfl
  | cons l tl ih =>
    intro pos hdrop hle
    simp only [List.length_cons] at hle
    have hpos_lt : pos < T.length := by
      by_contra hge
      have hd : T.drop pos = [] := List.drop_eq_nil_of_le (by omega)
      rw [hd] at hdrop
      cases hdrop
    have hget : T[pos]'hpos_lt = l := by
      have hd : ∀ (M : List (Literal n)) (p : ℕ) (hp : p < M.length),
          M.drop p = l :: tl → M[p]'hp = l := by
        intro M
        induction M with
        | nil => intro p hp; simp at hp
        | cons a ms ihm =>
          intro p hp hdp
          cases p with
          | zero => simp only [List.drop_zero, List.cons.injEq] at hdp; exact hdp.1
          | succ p' =>
            simp only [List.drop_succ_cons] at hdp
            exact ihm p' (by simp at hp; omega) hdp
      exact hd T pos hpos_lt hdrop
    have hiff : (∃ h : pos < k, (⟨pos, h⟩ : Fin k) ∈ relPosSet σ T k) ↔ σ l.1 = none := by
      constructor
      · rintro ⟨_, hm⟩
        rcases (Finset.mem_filter.mp hm).2 with ⟨h', hnone⟩
        rwa [hget] at hnone
      · intro hnone
        refine ⟨by omega, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos_lt, ?_⟩⟩
        rwa [hget]
    have hdrop_tl : T.drop (pos + 1) = tl := by
      rw [← List.drop_drop, hdrop]
      rfl
    dsimp only [selectPosLitsAux]
    rw [List.filter_cons]
    by_cases hnone : σ l.1 = none
    · simp only [decide_eq_true (hiff.mpr hnone), decide_eq_true hnone, ↓reduceIte,
        ih (pos + 1) hdrop_tl (by omega)]
    · have hnf : ¬∃ h : pos < k, (⟨pos, h⟩ : Fin k) ∈ relPosSet σ T k := fun h =>
        hnone (hiff.mp h)
      simp only [decide_eq_false hnf, decide_eq_false hnone, Bool.false_eq_true, ↓reduceIte,
        ih (pos + 1) hdrop_tl (by omega)]

/-- Cardinality of `relPosSet σ T k` equals `(termFreeLits σ T).length`. -/
theorem card_relPosSet_eq_length {n : ℕ} (σ : Restriction n) (T : Term n) {k : ℕ}
    (hTk : T.length ≤ k) :
    (relPosSet σ T k).card = (termFreeLits σ T).length := by
  rw [← selectPosLits_relPosSet_eq σ T hTk, selectPosLits,
    selectPosLitsAux_length k (relPosSet σ T k) T 0 (by omega)]
  congr 1
  ext u
  simp only [Finset.mem_filter, zero_le, zero_add, true_and]
  exact ⟨fun hu => ⟨hu, (Finset.mem_filter.mp hu).2.1⟩, fun h => h.1⟩

/-! ### Prewitnesses, Complete Witnesses, and Unique Completion (Defs 4–5, Remark 1) -/

/-- Single prewitness round `(u, B, α)` for a width-`k` DNF: step size `u.val + 1 ∈ [1, k]`,
relative-position subset `B ⊆ Fin k` of size `u.val + 1`, and query bit responses `α`. -/
abbrev PWStep (k : ℕ) : Type :=
  Sigma fun u : Fin k =>
    ((Finset.univ : Finset (Fin k)).powersetCard (u.val + 1)) × (Fin (u.val + 1) → Bool)

/-- Finite pool of candidate `t`-prewitnesses (`1 ≤ r ≤ t` rounds; Definition 5). -/
abbrev PrewitnessPool (t k : ℕ) : Type :=
  Sigma fun r : Fin t => Fin (r.val + 1) → PWStep k

/-- List of steps of a prewitness `P`. -/
@[expose] def prewitnessSteps {t k : ℕ} (P : PrewitnessPool t k) : List (PWStep k) :=
  List.ofFn P.2

/-- Explicit list formula for `prewitnessSteps`. -/
theorem prewitnessSteps_eq_ofFn {t k : ℕ} (P : PrewitnessPool t k) :
    prewitnessSteps P = List.ofFn P.2 := rfl

/-- Total number of queried variables recorded by a prewitness `P`. -/
@[expose] def prewitnessSize {t k : ℕ} (P : PrewitnessPool t k) : ℕ :=
  ((prewitnessSteps P).map fun s => s.1.val + 1).sum

/-- Sum formula for `prewitnessSize`. -/
theorem prewitnessSize_eq_sum {t k : ℕ} (P : PrewitnessPool t k) :
    prewitnessSize P = ((prewitnessSteps P).map fun s => s.1.val + 1).sum := rfl

/-- Execute a complete witness `(js, ps)` on `G` starting from restriction `ρ`,
returning `some (ρ_final, queriedLits)` iff all `dnfCDT` transcript conditions hold
(Definition 4). -/
@[expose] def runDNFWitnessAux {n k : ℕ} (G : DNF n) :
    List (Fin G.length) → List (PWStep k) → Restriction n →
      Option (Restriction n × List (Literal n))
  | [], [], ρ => some (ρ, [])
  | j :: js, step :: ps, ρ =>
    if firstAliveTerm G ρ = some j ∧
        relPosSet ρ (G.get j) k = step.2.1.val ∧
        (ps = [] ∨
          evalAllLitMatch (termFreeLits ρ (G.get j)) (List.ofFn step.2.2) = false) then
      let L := termFreeLits ρ (G.get j)
      let bs := List.ofFn step.2.2
      let ρ_next := applyLitBits L bs ρ
      match runDNFWitnessAux G js ps ρ_next with
      | none => none
      | some (ρ_fin, L_rest) => some (ρ_fin, L ++ L_rest)
    else
      none
  | _, _, _ => none

/-- Base case of `runDNFWitnessAux` on empty lists. -/
@[simp] theorem runDNFWitnessAux_nil_nil {n k : ℕ} (G : DNF n) (ρ : Restriction n) :
    runDNFWitnessAux (k := k) G [] [] ρ = some (ρ, []) := rfl

/-- Mismatched-length empty/cons case of `runDNFWitnessAux`. -/
@[simp] theorem runDNFWitnessAux_nil_cons {n k : ℕ} (G : DNF n) (step : PWStep k)
    (ps : List (PWStep k)) (ρ : Restriction n) :
    runDNFWitnessAux G [] (step :: ps) ρ = none := rfl

/-- Mismatched-length cons/empty case of `runDNFWitnessAux`. -/
@[simp] theorem runDNFWitnessAux_cons_nil {n k : ℕ} (G : DNF n) (j : Fin G.length)
    (js : List (Fin G.length)) (ρ : Restriction n) :
    runDNFWitnessAux (k := k) G (j :: js) [] ρ = none := rfl

/-- Step equation for `runDNFWitnessAux` on non-empty lists. -/
theorem runDNFWitnessAux_cons_cons {n k : ℕ} (G : DNF n) (j : Fin G.length)
    (js : List (Fin G.length)) (step : PWStep k) (ps : List (PWStep k)) (ρ : Restriction n) :
    runDNFWitnessAux G (j :: js) (step :: ps) ρ =
      if firstAliveTerm G ρ = some j ∧
          relPosSet ρ (G.get j) k = step.2.1.val ∧
          (ps = [] ∨
            evalAllLitMatch (termFreeLits ρ (G.get j)) (List.ofFn step.2.2) = false) then
        match runDNFWitnessAux G js ps
            (applyLitBits (termFreeLits ρ (G.get j)) (List.ofFn step.2.2) ρ) with
        | none => none
        | some (ρ_fin, L_rest) => some (ρ_fin, termFreeLits ρ (G.get j) ++ L_rest)
      else
        none := rfl

/-- **Unique Completion of Prewitnesses** (Remark 1 of Lyu §5):
at most one term-index list `js` completes a prewitness `ps` under any restriction `ρ`. -/
theorem runDNFWitnessAux_unique_js {n k : ℕ} (G : DNF n) :
    ∀ (ps : List (PWStep k)) (js₁ js₂ : List (Fin G.length)) (ρ : Restriction n)
      (out₁ out₂ : Restriction n × List (Literal n)),
      runDNFWitnessAux G js₁ ps ρ = some out₁ →
      runDNFWitnessAux G js₂ ps ρ = some out₂ →
      js₁ = js₂ := by
  intro ps
  induction ps with
  | nil =>
    intro js₁ js₂ ρ out₁ out₂ h1 h2
    cases js₁ <;> cases js₂ <;> simp [runDNFWitnessAux] at h1 h2
    rfl
  | cons step ps ih =>
    intro js₁ js₂ ρ out₁ out₂ h1 h2
    cases js₁ with
    | nil => simp [runDNFWitnessAux] at h1
    | cons j₁ tl₁ =>
      cases js₂ with
      | nil => simp [runDNFWitnessAux] at h2
      | cons j₂ tl₂ =>
        dsimp only [runDNFWitnessAux] at h1 h2
        split_ifs at h1 with hc1
        split_ifs at h2 with hc2
        have hj : j₁ = j₂ := Option.some.inj (hc1.1.symm.trans hc2.1)
        subst hj
        cases hr1 : runDNFWitnessAux G tl₁ ps
            (applyLitBits (termFreeLits ρ (G.get j₁)) (List.ofFn step.2.2) ρ) with
        | none => rw [hr1] at h1; cases h1
        | some o₁ =>
          cases hr2 : runDNFWitnessAux G tl₂ ps
              (applyLitBits (termFreeLits ρ (G.get j₁)) (List.ofFn step.2.2) ρ) with
          | none => rw [hr2] at h2; cases h2
          | some o₂ =>
            exact congrArg (j₁ :: ·) (ih tl₁ tl₂ _ o₁ o₂ hr1 hr2)

/-- Applying a mismatching bit vector `bs` kills term `T`. -/
theorem termKilled_applyLitBits_of_evalAllLitMatch_false {n : ℕ} {T : Term n}
    (hnodup : (T.map litVar).Nodup) {ρ : Restriction n} {bs : List Bool}
    (hlen : bs.length = (termFreeLits ρ T).length)
    (hfalse : evalAllLitMatch (termFreeLits ρ T) bs = false) :
    termKilled (applyLitBits (termFreeLits ρ T) bs ρ) T = true := by
  set L := termFreeLits ρ T
  have hL_sub : ∀ l ∈ L, l ∈ T := fun l hl => (List.mem_filter.mp hl).1
  have hL_nodup : (L.map litVar).Nodup :=
    ((List.filter_sublist).map litVar).nodup hnodup
  suffices ∀ (M : List (Literal n)) (cs : List Bool) (σ : Restriction n),
      (M.map litVar).Nodup →
      (∀ l ∈ M, l ∈ T) →
      cs.length = M.length →
      evalAllLitMatch M cs = false →
      termKilled (applyLitBits M cs σ) T = true from
    this L bs ρ hL_nodup hL_sub hlen hfalse
  intro M
  induction M with
  | nil =>
    intro cs _ _ _ _ hf
    simp at hf
  | cons l ls ih =>
    intro cs σ hM_nodup hM_sub hcs_len hf
    cases cs with
    | nil => simp at hcs_len
    | cons b rest =>
      rw [List.map_cons, List.nodup_cons] at hM_nodup
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hcs_len
      rw [evalAllLitMatch_cons_cons, Bool.and_eq_false_iff] at hf
      rw [applyLitBits_cons_cons]
      rcases hf with hb_bad | hrest_bad
      · have hpres : ∀ (K : List (Literal n)) (ds : List Bool) (τ : Restriction n),
            l.1 ∉ K.map litVar →
            applyLitBits K ds τ l.1 = τ l.1 := by
          intro K
          induction K with
          | nil => intro _ _ _; rfl
          | cons m ms ihK =>
            intro ds τ hnot
            cases ds with
            | nil => rfl
            | cons d ds' =>
              rw [List.map_cons, List.mem_cons, not_or] at hnot
              rw [applyLitBits_cons_cons, ihK ds' _ hnot.2, Function.update_of_ne hnot.1]
        have hval : applyLitBits ls rest (Function.update σ l.1 (some b)) l.1 = some b := by
          rw [hpres ls rest _ hM_nodup.1, Function.update_self]
        rw [termKilled_eq_any, List.any_eq_true]
        refine ⟨l, hM_sub l List.mem_cons_self, ?_⟩
        rw [litKilled_of_some hval]
        cases b <;> cases hp : l.2 <;> simp_all
      · exact ih rest (Function.update σ l.1 (some b)) hM_nodup.2
          (fun m hm => hM_sub m (List.mem_cons_of_mem l hm)) hcs_len hrest_bad

/-- Structural invariants of `runDNFWitnessAux`: queried variables are distinct, free in `ρ`,
have exact length `∑ s_c`, and `js` is strictly increasing. -/
theorem runDNFWitnessAux_invariants {n k : ℕ} {G : DNF n}
    (hwidth : G.WidthAtMost k) (hnodup : ∀ T ∈ G, (T.map litVar).Nodup) :
    ∀ (ps : List (PWStep k)) (js : List (Fin G.length)) (ρ : Restriction n)
      (ρ_fin : Restriction n) (L_all : List (Literal n)),
      runDNFWitnessAux G js ps ρ = some (ρ_fin, L_all) →
      js.length = ps.length ∧
      L_all.length = (ps.map fun s => s.1.val + 1).sum ∧
      (L_all.map litVar).Nodup ∧
      (∀ v ∈ L_all.map litVar, ρ v = none) ∧
      List.IsChain (· < ·) js ∧
      RestrExtends ρ ρ_fin := by
  intro ps
  induction ps with
  | nil =>
    intro js ρ ρ_fin L_all hrun
    cases js with
    | nil =>
      simp only [runDNFWitnessAux, Option.some.injEq, Prod.mk.injEq] at hrun
      rcases hrun with ⟨rfl, rfl⟩
      exact ⟨rfl, rfl, List.nodup_nil, fun _ h => False.elim (List.not_mem_nil h),
        List.IsChain.nil, restrExtends_refl ρ⟩
    | cons _ _ => simp [runDNFWitnessAux] at hrun
  | cons step ps ih =>
    intro js ρ ρ_fin L_all hrun
    cases js with
    | nil => simp [runDNFWitnessAux] at hrun
    | cons j js_tl =>
      dsimp only [runDNFWitnessAux] at hrun
      split_ifs at hrun with hc
      rcases hc with ⟨halive, hrel, hcont⟩
      set L := termFreeLits ρ (G.get j)
      set bs := List.ofFn step.2.2
      set ρ_next := applyLitBits L bs ρ
      have hTG : G.get j ∈ G := List.get_mem G j
      have hTk : (G.get j).length ≤ k := hwidth _ hTG
      have hTnodup : ((G.get j).map litVar).Nodup := hnodup _ hTG
      have hBcard : step.2.1.val.card = step.1.val + 1 :=
        (Finset.mem_powersetCard.mp step.2.1.2).2
      have hL_len : L.length = step.1.val + 1 := by
        rw [← card_relPosSet_eq_length ρ (G.get j) hTk, hrel, hBcard]
      have hbs_len : bs.length = L.length := by simp [bs, hL_len]
      have hL_nodup : (L.map litVar).Nodup :=
        ((List.filter_sublist).map litVar).nodup hTnodup
      have hL_free : ∀ v ∈ L.map litVar, ρ v = none := by
        intro v hv
        rcases List.mem_map.mp hv with ⟨l, hl, rfl⟩
        simpa using (List.mem_filter.mp hl).2
      cases hrec : runDNFWitnessAux G js_tl ps ρ_next with
      | none => rw [hrec] at hrun; cases hrun
      | some out_tl =>
        rcases out_tl with ⟨ρ_f, L_rest⟩
        rw [hrec, Option.some.injEq, Prod.mk.injEq] at hrun
        rcases hrun with ⟨rfl, rfl⟩
        obtain ⟨hlen_js, hlen_L, hnodup_rest, hfree_rest, hchain_tl, hext_rest⟩ :=
          ih js_tl ρ_next ρ_f L_rest hrec
        have hext_1 : RestrExtends ρ ρ_next := by
          have happ_ext : ∀ (M : List (Literal n)) (cs : List Bool) (σ : Restriction n),
              (M.map litVar).Nodup →
              (∀ v ∈ M.map litVar, σ v = none) →
              RestrExtends σ (applyLitBits M cs σ) := by
            intro M
            induction M with
            | nil => intro _ _ _ _ _ _ h; exact h
            | cons m ms ihM =>
              intro cs σ hnd hfree u val hu
              cases cs with
              | nil => exact hu
              | cons c cs' =>
                rw [List.map_cons, List.nodup_cons] at hnd
                rw [applyLitBits_cons_cons]
                have hum : u ≠ m.1 := fun heq => by
                  rw [heq, hfree m.1 List.mem_cons_self] at hu
                  cases hu
                refine ihM cs' (Function.update σ m.1 (some c)) hnd.2 ?_ u val
                  (by simp [Function.update_of_ne hum, hu])
                intro w hw
                have hwm : w ≠ m.1 := fun heq => hnd.1 (by subst heq; exact hw)
                simp [Function.update_of_ne hwm, hfree w (List.mem_cons_of_mem _ hw)]
          exact happ_ext L bs ρ hL_nodup hL_free
        have hdisj : ∀ v ∈ L_rest.map litVar, v ∉ L.map litVar := fun v hv =>
          ((applyLitBits_free_iff L bs ρ v hbs_len).mp (hfree_rest v hv)).2
        have hfree_orig : ∀ v ∈ L_rest.map litVar, ρ v = none := fun v hv =>
          ((applyLitBits_free_iff L bs ρ v hbs_len).mp (hfree_rest v hv)).1
        refine ⟨by simp [hlen_js], ?_, ?_, ?_, ?_, restrExtends_trans hext_1 hext_rest⟩
        · simp [List.length_append, hL_len, hlen_L]
        · rw [List.map_append]
          exact List.nodup_append.mpr ⟨hL_nodup, hnodup_rest, fun u hu w hw heq => by
            subst heq; exact hdisj u hw hu⟩
        · intro v hv
          rw [List.map_append, List.mem_append] at hv
          rcases hv with hv1 | hv2
          · exact hL_free v hv1
          · exact hfree_orig v hv2
        · cases js_tl with
          | nil => exact List.IsChain.singleton j
          | cons j₂ tl₂ =>
            have hps_ne : ps ≠ [] := by
              intro hnil; rw [hnil] at hlen_js; simp at hlen_js
            have hf_match : evalAllLitMatch L bs = false := by
              rcases hcont with hnil | hf
              · exact absurd hnil hps_ne
              · exact hf
            have hkilled_j : termKilled ρ_next (G.get j) = true :=
              termKilled_applyLitBits_of_evalAllLitMatch_false hTnodup hbs_len hf_match
            rcases (firstAliveTerm_some_iff G ρ j).mp halive with ⟨_, hprev_j⟩
            cases ps with
            | nil => exact absurd rfl hps_ne
            | cons step₂ ps_tl =>
              dsimp only [runDNFWitnessAux] at hrec
              split_ifs at hrec with hc2
              rcases (firstAliveTerm_some_iff G ρ_next j₂).mp hc2.1 with ⟨hnk_j2, _⟩
              have hj_lt_j2 : j < j₂ := by
                by_contra hge
                have hle_j : j₂ ≤ j := by omega
                rcases lt_or_eq_of_le hle_j with hlt | rfl
                · have hk := termKilled_mono hext_1 (hprev_j j₂ hlt)
                  rw [hk] at hnk_j2; cases hnk_j2
                · rw [hkilled_j] at hnk_j2; cases hnk_j2
              exact List.IsChain.cons_cons hj_lt_j2 hchain_tl

/-- Extract a complete witness of size in `[t - queried, t - queried + k - 1]` whenever
`dnfCDT fuel G ρ` has depth at least `t - queried`. -/
theorem exists_runDNFWitnessAux_of_depth_ge {n k : ℕ} (hk1 : 1 ≤ k) {G : DNF n}
    (hwidth : G.WidthAtMost k) :
    ∀ (fuel queried t : ℕ) (ρ : Restriction n),
      queried < t →
      t - queried ≤ (dnfCDT fuel G ρ).depth →
      ∃ (js : List (Fin G.length)) (ps : List (PWStep k))
        (ρ_fin : Restriction n) (L_all : List (Literal n)),
        1 ≤ ps.length ∧
        ps.length ≤ t - queried ∧
        t - queried ≤ (ps.map fun s => s.1.val + 1).sum ∧
        (ps.map fun s => s.1.val + 1).sum ≤ (t - queried) + k - 1 ∧
        runDNFWitnessAux G js ps ρ = some (ρ_fin, L_all) := by
  intro fuel
  induction fuel with
  | zero =>
    intro queried t ρ hq hdepth
    rw [dnfCDT_zero_depth] at hdepth
    omega
  | succ fuel ih =>
    intro queried t ρ hq hdepth
    rw [dnfCDT_succ] at hdepth
    cases halive : firstAliveTerm G ρ with
    | none =>
      rw [halive] at hdepth
      simp only [Cslib.DecisionTree.depth_leaf] at hdepth
      omega
    | some j =>
      rw [halive] at hdepth
      dsimp only at hdepth
      set L := termFreeLits ρ (G.get j) with hL_def
      have hTG : G.get j ∈ G := List.get_mem G j
      have hTk : (G.get j).length ≤ k := hwidth _ hTG
      cases hemp : L.isEmpty
      · simp only [hemp, Bool.false_eq_true, ↓reduceIte] at hdepth
        have hL_pos : 1 ≤ L.length := by
          cases hL : L with
          | nil => simp [hL] at hemp
          | cons _ _ => simp
        have hL_le_k : L.length ≤ k := le_trans (List.length_filter_le _ _) hTk
        let u₀ : Fin k := ⟨L.length - 1, by omega⟩
        have hu₀ : u₀.val + 1 = L.length := by dsimp only [u₀]; omega
        have hB_card : (relPosSet ρ (G.get j) k).card = u₀.val + 1 := by
          rw [hu₀, card_relPosSet_eq_length ρ (G.get j) hTk]
        let B₀ : (Finset.univ : Finset (Fin k)).powersetCard (u₀.val + 1) :=
          ⟨relPosSet ρ (G.get j) k, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hB_card⟩⟩
        by_cases hfin : t ≤ queried + L.length
        · let α₀ : Fin (u₀.val + 1) → Bool := fun _ => false
          let step₀ : PWStep k := ⟨u₀, (B₀, α₀)⟩
          refine ⟨[j], [step₀], applyLitBits L (List.ofFn α₀) ρ, L,
            by simp, by simp; omega, ?_, ?_, ?_⟩
          · simp [step₀, hu₀]; omega
          · simp [step₀, hu₀]; omega
          · dsimp only [runDNFWitnessAux]
            have hc : firstAliveTerm G ρ = some j ∧
                relPosSet ρ (G.get j) k = step₀.2.1.val ∧
                (([] : List (PWStep k)) = [] ∨
                  evalAllLitMatch (termFreeLits ρ (G.get j)) (List.ofFn step₀.2.2) = false) :=
              ⟨halive, rfl, Or.inl rfl⟩
            simp only [hc]
            change some (applyLitBits L (List.ofFn α₀) ρ, L ++ []) =
              some (applyLitBits L (List.ofFn α₀) ρ, L)
            rw [List.append_nil]
        · have hlt_d : L.length < t - queried := by omega
          obtain ⟨bs, hbs_len, hbs_f, hbs_d⟩ :=
            queryLitBlock_depth_gt_exists L (dnfCDT fuel G) true ρ (t - queried) hlt_d hdepth
          let α₀ : Fin (u₀.val + 1) → Bool := fun idx =>
            bs[idx.val]'(by rw [hbs_len, ← hu₀]; exact idx.isLt)
          have hofFn_α₀ : List.ofFn α₀ = bs := by
            apply List.ext_getElem (by rw [List.length_ofFn, hu₀, hbs_len])
            intro idx _ _
            rw [List.getElem_ofFn]
          have hq' : queried + L.length < t := by omega
          have hbs_d' : t - (queried + L.length) ≤ (dnfCDT fuel G (applyLitBits L bs ρ)).depth := by
            omega
          obtain ⟨js_tl, ps_tl, ρ_fin, L_rest, hps1, hps_hi, hsum_lo, hsum_hi, hrec⟩ :=
            ih (queried + L.length) t (applyLitBits L bs ρ) hq' hbs_d'
          let step₀ : PWStep k := ⟨u₀, (B₀, α₀)⟩
          refine ⟨j :: js_tl, step₀ :: ps_tl, ρ_fin, L ++ L_rest,
            by simp, ?_, ?_, ?_, ?_⟩
          · simp only [List.length_cons]; omega
          · simp only [List.map_cons, List.sum_cons, step₀, hu₀]; omega
          · simp only [List.map_cons, List.sum_cons, step₀, hu₀]; omega
          · dsimp only [runDNFWitnessAux]
            have hall_f :
                evalAllLitMatch (termFreeLits ρ (G.get j)) (List.ofFn step₀.2.2) = false := by
              change evalAllLitMatch (termFreeLits ρ (G.get j)) (List.ofFn α₀) = false
              rw [hofFn_α₀]
              simpa [L] using hbs_f
            have hc : firstAliveTerm G ρ = some j ∧
                relPosSet ρ (G.get j) k = step₀.2.1.val ∧
                (ps_tl = [] ∨
                  evalAllLitMatch (termFreeLits ρ (G.get j)) (List.ofFn step₀.2.2) = false) :=
              ⟨halive, rfl, Or.inr hall_f⟩
            simp only [hc]
            change (match runDNFWitnessAux G js_tl ps_tl (applyLitBits L (List.ofFn α₀) ρ) with
              | none => none
              | some (ρ_f, L_r) => some (ρ_f, L ++ L_r)) = some (ρ_fin, L ++ L_rest)
            rw [hofFn_α₀, hrec]
      · simp only [hemp, ↓reduceIte, Cslib.DecisionTree.depth_leaf] at hdepth
        omega

/-! ### Decoupled Witness Searcher (Algorithm 2 & Lemma 5) -/

/-- First term index `j ≥ minIdx` in `G` satisfied by full assignment `z`. -/
@[expose] def firstSatTermAfter {n : ℕ} (G : DNF n) (minIdx : ℕ) (z : Assignment n) :
    Option (Fin G.length) :=
  ((List.finRange G.length).filter fun j =>
    decide (minIdx ≤ j.val) && Cslib.Logic.PL.Term.eval z (G.get j)).head?

/-- On `ρ.fill y`, `firstSatTermAfter` finds `firstAliveTerm G ρ = some j` iff `y` satisfies
all free literals of `G.get j`. -/
theorem firstSatTermAfter_eq_some_of_alive {n : ℕ} (G : DNF n) (minIdx : ℕ)
    (ρ : Restriction n) (y : Assignment n) (j : Fin G.length)
    (hmin : minIdx ≤ j.val)
    (halive : firstAliveTerm G ρ = some j) :
    (firstSatTermAfter G minIdx (ρ.fill y) = some j ↔
      ∀ l ∈ termFreeLits ρ (G.get j), y l.1 = l.2) ∧
    (∀ j' : Fin G.length, firstSatTermAfter G minIdx (ρ.fill y) = some j' →
      j' = j → ∀ l ∈ termFreeLits ρ (G.get j), y l.1 = l.2) := by
  rcases (firstAliveTerm_some_iff G ρ j).mp halive with ⟨hnk_j, hkill_lt⟩
  have hlt_false : ∀ j' : Fin G.length, j' < j →
      Cslib.Logic.PL.Term.eval (ρ.fill y) (G.get j') = false :=
    fun j' hj' => eval_term_fill_of_killed (hkill_lt j' hj') y
  have hj_eval_iff : Cslib.Logic.PL.Term.eval (ρ.fill y) (G.get j) = true ↔
      ∀ l ∈ termFreeLits ρ (G.get j), y l.1 = l.2 := by
    rw [eval_term_fill_of_not_killed hnk_j y, Cslib.Logic.PL.Term.eval_eq_true_iff]
  have hhead_iff : firstSatTermAfter G minIdx (ρ.fill y) = some j ↔
      Cslib.Logic.PL.Term.eval (ρ.fill y) (G.get j) = true := by
    unfold firstSatTermAfter
    set pred : Fin G.length → Bool := fun j' =>
      decide (minIdx ≤ j'.val) && Cslib.Logic.PL.Term.eval (ρ.fill y) (G.get j')
    have hpred_lt : ∀ j' : Fin G.length, j' < j → pred j' = false := by
      intro j' hj'
      dsimp only [pred]
      rw [hlt_false j' hj', Bool.and_false]
    constructor
    · intro hhead
      have hmem : j ∈ (List.finRange G.length).filter pred := List.mem_of_head? hhead
      have hpj : pred j = true := (List.mem_filter.mp hmem).2
      dsimp only [pred] at hpj
      exact (Bool.and_eq_true _ _).mp hpj |>.2
    · intro hev
      have hpj : pred j = true := by
        dsimp only [pred]
        rw [decide_eq_true hmin, hev, Bool.and_self]
      have hsorted_head : ∀ L : List (Fin G.length),
          List.Pairwise (· < ·) L → j ∈ L →
          (L.filter pred).head? = some j := by
        intro L
        induction L with
        | nil => intro _ hm; cases hm
        | cons a tl ihl =>
          intro hpw hm
          rw [List.pairwise_cons] at hpw
          rw [List.filter_cons]
          rcases List.mem_cons.mp hm with rfl | hmem_tl
          · simp [hpj]
          · have halt : a < j := hpw.1 j hmem_tl
            simp only [hpred_lt a halt, Bool.false_eq_true, ↓reduceIte]
            exact ihl hpw.2 hmem_tl
      have hpw_fin : List.Pairwise (· < ·) (List.finRange G.length) := by
        rw [List.pairwise_iff_getElem]
        intro a b ha hb hab
        simp [List.getElem_finRange, Fin.lt_def, hab]
      exact hsorted_head (List.finRange G.length) hpw_fin (List.mem_finRange j)
  refine ⟨hhead_iff.trans hj_eval_iff, ?_⟩
  rintro _ h rfl
  exact hj_eval_iff.mp (hhead_iff.mp h)

/-- Decoupled Witness Searcher `S'(z, ps)` (Algorithm 2 of Lyu §5.2):
takes only `z : Assignment n` and `ps : List (PWStep k)` (independent of `ρ` and `Λ`). -/
@[expose] def witnessSearcherAux {n k : ℕ} (G : DNF n) (minIdx : ℕ) :
    List (PWStep k) → Assignment n → Option (List (Fin G.length))
  | [], _ => some []
  | step :: ps, z =>
    match firstSatTermAfter G minIdx z with
    | none => none
    | some j =>
      let L_pos := selectPosLits k step.2.1.val (G.get j)
      let bs := List.ofFn step.2.2
      let z_next := (applyLitBits L_pos bs (fun _ => none)).fill z
      match witnessSearcherAux G (j.val + 1) ps z_next with
      | none => none
      | some js_rest => some (j :: js_rest)

/-- Top-level decoupled Witness Searcher starting from term index `0`. -/
@[expose] def witnessSearcher {n k : ℕ} (G : DNF n) (ps : List (PWStep k))
    (z : Assignment n) : Option (List (Fin G.length)) :=
  witnessSearcherAux G 0 ps z

/-- Filling `applyLitBits L bs (fun _ => none)` into `ρ.fill y` equals
`(applyLitBits L bs ρ).fill y` for nodup `L`. -/
theorem applyLitBits_none_apply_eq {n : ℕ} :
    ∀ (L : List (Literal n)) (bs : List Bool) (ρ : Restriction n) (y : Assignment n),
      (L.map litVar).Nodup →
      bs.length = L.length →
      (applyLitBits L bs (fun _ => none)).fill (ρ.fill y) =
        (applyLitBits L bs ρ).fill y := by
  intro L
  induction L with
  | nil =>
    intro _ _ _ _ _
    funext i
    simp [Cslib.BitString.PartialAssignment.fill]
  | cons l ls ih =>
    intro bs ρ y hnd hlen
    cases bs with
    | nil => simp at hlen
    | cons b rest =>
      rw [List.map_cons, List.nodup_cons] at hnd
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      rw [applyLitBits_cons_cons, applyLitBits_cons_cons]
      have hpres : ∀ (M : List (Literal n)) (cs : List Bool) (σ : Restriction n) (v : Fin n),
          v ∉ M.map litVar → applyLitBits M cs σ v = σ v := by
        intro M
        induction M with
        | nil => intro _ _ _ _; rfl
        | cons m ms ihM =>
          intro cs σ v hnot
          cases cs with
          | nil => rfl
          | cons c cs' =>
            rw [List.map_cons, List.mem_cons, not_or] at hnot
            rw [applyLitBits_cons_cons, ihM cs' _ v hnot.2, Function.update_of_ne hnot.1]
      have h1 := ih rest (Function.update ρ l.1 (some b)) y hnd.2 hlen
      rw [← h1]
      funext v
      by_cases hvl : v = l.1
      · rw [hvl]
        unfold Cslib.BitString.PartialAssignment.fill
        rw [hpres ls rest _ l.1 hnd.1, hpres ls rest _ l.1 hnd.1,
          Function.update_self, Function.update_self]
        simp only [Option.getD_some, Option.getD_none]
      · unfold Cslib.BitString.PartialAssignment.fill
        by_cases hv_ls : v ∈ ls.map litVar
        · have hsame : ∀ (M : List (Literal n)) (cs : List Bool) (σ₁ σ₂ : Restriction n),
              (M.map litVar).Nodup → cs.length = M.length → v ∈ M.map litVar →
              applyLitBits M cs σ₁ v = applyLitBits M cs σ₂ v := by
            intro M
            induction M with
            | nil => intro _ _ _ _ _ hm; cases hm
            | cons m ms ihM =>
              intro cs σ₁ σ₂ hndM hlenM hm
              cases cs with
              | nil => simp at hlenM
              | cons c cs' =>
                rw [List.map_cons, List.nodup_cons] at hndM
                simp only [List.length_cons, Nat.add_right_cancel_iff] at hlenM
                rw [applyLitBits_cons_cons, applyLitBits_cons_cons]
                rcases List.mem_cons.mp hm with hvm | hvms
                · rw [hvm, hpres ms cs' _ m.1 hndM.1, hpres ms cs' _ m.1 hndM.1,
                    Function.update_self, Function.update_self]
                · exact ihM cs' _ _ hndM.2 hlenM hvms
          rw [hsame ls rest _ _ hnd.2 hlen hv_ls]
          cases hval : applyLitBits ls rest (fun _ => none) v with
          | none =>
            exfalso
            exact ((applyLitBits_free_iff ls rest (fun _ => none) v hlen).mp hval).2 hv_ls
          | some c => rfl
        · rw [hpres ls rest _ v hv_ls, hpres ls rest _ v hv_ls,
            Function.update_of_ne hvl, Function.update_of_ne hvl]

/-- **Exact Searcher Characterization** (Lemma 5 of Lyu §5.2):
if `(js, ps)` is a valid witness for `ρ` with queried literals `L_all`, then for every
`y : Assignment n`, `witnessSearcher G ps (ρ.fill y) = some js ↔ ∀ l ∈ L_all, y l.1 = l.2`. -/
theorem witnessSearcher_eq_some_iff {n k : ℕ} {G : DNF n}
    (hwidth : G.WidthAtMost k) (hnodup : ∀ T ∈ G, (T.map litVar).Nodup)
    {js : List (Fin G.length)} {ps : List (PWStep k)} {ρ ρ_fin : Restriction n}
    {L_all : List (Literal n)}
    (hrun : runDNFWitnessAux G js ps ρ = some (ρ_fin, L_all)) (y : Assignment n) :
    witnessSearcher G ps (ρ.fill y) = some js ↔ ∀ l ∈ L_all, y l.1 = l.2 := by
  unfold witnessSearcher
  suffices ∀ (ps' : List (PWStep k)) (js' : List (Fin G.length)) (minIdx : ℕ)
      (σ σ_fin : Restriction n) (M_all : List (Literal n)),
      runDNFWitnessAux G js' ps' σ = some (σ_fin, M_all) →
      (∀ j₀ ∈ js'.head?, minIdx ≤ j₀.val) →
      (witnessSearcherAux G minIdx ps' (σ.fill y) = some js' ↔
        ∀ l ∈ M_all, y l.1 = l.2) from
    this ps js 0 ρ ρ_fin L_all hrun (fun _ _ => Nat.zero_le _)
  intro ps'
  induction ps' with
  | nil =>
    intro js' minIdx σ σ_fin M_all hr _
    cases js' with
    | nil =>
      simp only [runDNFWitnessAux, Option.some.injEq, Prod.mk.injEq] at hr
      rcases hr with ⟨rfl, rfl⟩
      simp [witnessSearcherAux]
    | cons _ _ => simp [runDNFWitnessAux] at hr
  | cons step ps_tl ih =>
    intro js' minIdx σ σ_fin M_all hr hmin
    cases js' with
    | nil => simp [runDNFWitnessAux] at hr
    | cons j js_tl =>
      have hchain := (runDNFWitnessAux_invariants hwidth hnodup
        (step :: ps_tl) (j :: js_tl) σ σ_fin M_all hr).2.2.2.2.1
      dsimp only [runDNFWitnessAux] at hr
      split_ifs at hr with hc
      rcases hc with ⟨halive, hrel, _⟩
      set L := termFreeLits σ (G.get j)
      set bs := List.ofFn step.2.2
      set σ_next := applyLitBits L bs σ
      have hTG : G.get j ∈ G := List.get_mem G j
      have hTk : (G.get j).length ≤ k := hwidth _ hTG
      have hTnodup : ((G.get j).map litVar).Nodup := hnodup _ hTG
      have hL_nodup : (L.map litVar).Nodup :=
        ((List.filter_sublist).map litVar).nodup hTnodup
      have hBcard : step.2.1.val.card = step.1.val + 1 :=
        (Finset.mem_powersetCard.mp step.2.1.2).2
      have hL_len : bs.length = L.length := by
        rw [List.length_ofFn, ← card_relPosSet_eq_length σ (G.get j) hTk, hrel, hBcard]
      have hsel_eq : selectPosLits k step.2.1.val (G.get j) = L := by
        rw [← hrel, selectPosLits_relPosSet_eq σ (G.get j) hTk]
      have hz_next_eq :
          (applyLitBits (selectPosLits k step.2.1.val (G.get j)) bs (fun _ => none)).fill
              (σ.fill y) =
            σ_next.fill y := by
        rw [hsel_eq]
        exact applyLitBits_none_apply_eq L bs σ y hL_nodup hL_len
      cases hrec : runDNFWitnessAux G js_tl ps_tl σ_next with
      | none => rw [hrec] at hr; cases hr
      | some out_tl =>
        rcases out_tl with ⟨σ_f, L_rest⟩
        rw [hrec, Option.some.injEq, Prod.mk.injEq] at hr
        rcases hr with ⟨rfl, rfl⟩
        have hmin_j : minIdx ≤ j.val := hmin j rfl
        have hsat_iff := (firstSatTermAfter_eq_some_of_alive G minIdx σ y j hmin_j halive).1
        have hmin_next : ∀ j₂ ∈ js_tl.head?, j.val + 1 ≤ j₂.val := by
          intro j₂ hj₂
          cases js_tl with
          | nil => cases hj₂
          | cons j₂' tl₂ =>
            change some j₂' = some j₂ at hj₂
            cases hj₂
            cases hchain with
            | cons_cons hlt _ => exact hlt
        have hih := ih js_tl (j.val + 1) σ_next σ_f L_rest hrec hmin_next
        dsimp only [witnessSearcherAux]
        constructor
        · intro hws
          cases hfs : firstSatTermAfter G minIdx (σ.fill y) with
          | none => rw [hfs] at hws; cases hws
          | some j_found =>
            rw [hfs] at hws
            dsimp only at hws
            cases hw_tl : witnessSearcherAux G (j_found.val + 1) ps_tl
                ((applyLitBits (selectPosLits k step.2.1.val (G.get j_found))
                  (List.ofFn step.2.2) (fun _ => none)).fill (σ.fill y)) with
            | none => rw [hw_tl] at hws; cases hws
            | some js_found =>
              rw [hw_tl, Option.some.injEq, List.cons.injEq] at hws
              rcases hws with ⟨rfl, rfl⟩
              have hL_sat : ∀ l ∈ L, y l.1 = l.2 := hsat_iff.mp hfs
              rw [hz_next_eq] at hw_tl
              have hrest_sat := hih.mp hw_tl
              intro l hl
              rcases List.mem_append.mp hl with hl1 | hl2
              · exact hL_sat l hl1
              · exact hrest_sat l hl2
        · intro hall
          have hL_sat : ∀ l ∈ L, y l.1 = l.2 :=
            fun l hl => hall l (List.mem_append_left _ hl)
          have hrest_sat : ∀ l ∈ L_rest, y l.1 = l.2 :=
            fun l hl => hall l (List.mem_append_right _ hl)
          rw [hsat_iff.mpr hL_sat]
          dsimp only
          change (match witnessSearcherAux G (j.val + 1) ps_tl
              ((applyLitBits (selectPosLits k step.2.1.val (G.get j)) bs (fun _ => none)).fill
                (σ.fill y)) with
            | none => none
            | some js_r => some (j :: js_r)) = some (j :: js_tl)
          rw [hz_next_eq, hih.mpr hrest_sat]

/-- Exact subcube probability: for any `L : List (Literal n)` with `(L.map litVar).Nodup`,
`#{y : Assignment n | ∀ l ∈ L, y l.1 = l.2} / 2^n = (1 / 2) ^ L.length`. -/
theorem subcube_lit_prob_eq {n : ℕ} {L : List (Literal n)}
    (hnd : (L.map litVar).Nodup) :
    ((Finset.univ.filter fun y : Assignment n => ∀ l ∈ L, y l.1 = l.2).card : ℝ) /
      (2 ^ n : ℝ) = (1 / 2 : ℝ) ^ L.length := by
  let U : Finset (Fin n) := (L.map litVar).toFinset
  have hU_card : U.card = L.length := by
    rw [List.toFinset_card_of_nodup hnd, List.length_map]
  let pat : Fin n → Bool := termSatAssign L
  have hiff : ∀ y : Assignment n,
      (∀ l ∈ L, y l.1 = l.2) ↔ subcubeConj U pat y = true := by
    intro y
    rw [subcubeConj_eval, decide_eq_true_eq]
    constructor
    · intro h i hiU
      rcases List.mem_map.mp (List.mem_toFinset.mp hiU) with ⟨l, hl, rfl⟩
      rw [h l hl]
      dsimp only [pat]
      exact (termSatAssign_eq_of_nodup hnd hl).symm
    · intro h l hl
      have hiU : l.1 ∈ U := List.mem_toFinset.mpr (List.mem_map_of_mem hl)
      rw [h l.1 hiU]
      exact termSatAssign_eq_of_nodup hnd hl
  have hfilt :
      (Finset.univ.filter fun y : Assignment n => ∀ l ∈ L, y l.1 = l.2) =
        (Finset.univ.filter fun y : Assignment n => subcubeConj U pat y = true) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hiff y
  rw [hfilt]
  have hfc0 := fourierCoeff_subcubeConj_ind U pat ∅
  simp only [Finset.empty_subset, ↓reduceIte, Finset.prod_empty, mul_one, hU_card] at hfc0
  rw [fourierCoeff_eq_cslib, Cslib.BitString.fourierCoeff_eq_sum, Fintype.card_fin] at hfc0
  simp only [Cslib.BitString.chi_empty, mul_one, ← Finset.sum_filter, Finset.sum_const,
    nsmul_eq_mul] at hfc0
  rwa [one_div_pow]

/-- **Lyu Lemma 5 (`Pr_{y ~ U_n} = 2^{-s}`)**:
on uniformly random `y : Assignment n`, `witnessSearcher G ps (ρ.fill y)` recovers `some js`
with probability *exactly* `(1 / 2) ^ s` where `s = (ps.map (·.1.val + 1)).sum`. -/
theorem witnessSearcher_uniform_prob_eq {n k : ℕ} {G : DNF n}
    (hwidth : G.WidthAtMost k) (hnodup : ∀ T ∈ G, (T.map litVar).Nodup)
    {js : List (Fin G.length)} {ps : List (PWStep k)} {ρ ρ_fin : Restriction n}
    {L_all : List (Literal n)}
    (hrun : runDNFWitnessAux G js ps ρ = some (ρ_fin, L_all)) :
    ((Finset.univ.filter fun y : Assignment n =>
        witnessSearcher G ps (ρ.fill y) = some js).card : ℝ) / (2 ^ n : ℝ) =
      (1 / 2 : ℝ) ^ ((ps.map fun s => s.1.val + 1).sum) := by
  obtain ⟨_, hlen_L, hnd_L, _, _, _⟩ :=
    runDNFWitnessAux_invariants hwidth hnodup ps js ρ ρ_fin L_all hrun
  have hfilt :
      (Finset.univ.filter fun y : Assignment n =>
          witnessSearcher G ps (ρ.fill y) = some js) =
        (Finset.univ.filter fun y : Assignment n =>
          ∀ l ∈ L_all, y l.1 = l.2) := by
    ext y
    simp [witnessSearcher_eq_some_iff hwidth hnodup hrun y]
  rw [hfilt, ← hlen_L]
  exact subcube_lit_prob_eq hnd_L

/-! ### Hybrid Restrictions and Outside-`Λ` Kill/Keep Clauses -/

/-- Hybrid restriction `mkHybridRestr Λ γ x`: coordinates fixed in `γ` take `γ i`;
remaining coordinates inside `Λ` stay free (`none`); coordinates outside `Λ` take `some (x i)`. -/
@[expose] def mkHybridRestr {n : ℕ} (Λ : Finset (Fin n)) (γ : Restriction n)
    (x : Assignment n) : Restriction n :=
  fun i =>
    match γ i with
    | some b => some b
    | none => if i ∈ Λ then none else some (x i)

/-- Coordinatewise characterization of `mkHybridRestr Λ γ x`. -/
theorem mkHybridRestr_eval {n : ℕ} (Λ : Finset (Fin n)) (γ : Restriction n)
    (x : Assignment n) (i : Fin n) :
    mkHybridRestr Λ γ x i =
      match γ i with
      | some b => some b
      | none => if i ∈ Λ then none else some (x i) := rfl

/-- With empty `γ`, `mkHybridRestr Λ (fun _ => none) x = setStrRestr Λ x`. -/
theorem mkHybridRestr_none {n : ℕ} (Λ : Finset (Fin n)) (x : Assignment n) :
    mkHybridRestr Λ (fun _ => none) x = setStrRestr Λ x := rfl

/-- `applyLitBits` commutes into the `γ` slot of `mkHybridRestr`. -/
theorem mkHybridRestr_applyLitBits {n : ℕ} (Λ : Finset (Fin n)) :
    ∀ (L : List (Literal n)) (bs : List Bool) (γ : Restriction n) (x : Assignment n),
      applyLitBits L bs (mkHybridRestr Λ γ x) = mkHybridRestr Λ (applyLitBits L bs γ) x := by
  intro L
  induction L with
  | nil => intro _ _ _; rfl
  | cons l ls ih =>
    intro bs γ x
    cases bs with
    | nil => rfl
    | cons b rest =>
      rw [applyLitBits_cons_cons, applyLitBits_cons_cons,
        ← ih rest (Function.update γ l.1 (some b)) x]
      congr 1
      funext i
      by_cases hil : i = l.1
      · subst hil; simp [mkHybridRestr]
      · simp [mkHybridRestr, hil]

/-- Free-variable predicate of `mkHybridRestr Λ γ x` is independent of `x`. -/
theorem mkHybridRestr_eq_none_indep {n : ℕ} (Λ : Finset (Fin n)) (γ : Restriction n)
    (x y : Assignment n) (i : Fin n) :
    (mkHybridRestr Λ γ x i = none) ↔ (mkHybridRestr Λ γ y i = none) := by
  unfold mkHybridRestr
  cases γ i with
  | some _ => simp
  | none => by_cases hi : i ∈ Λ <;> simp [hi]

/-- `relPosSet (mkHybridRestr Λ γ x) T k` is independent of `x`. -/
theorem relPosSet_mkHybridRestr_indep {n : ℕ} (Λ : Finset (Fin n)) (γ : Restriction n)
    (T : Term n) (k : ℕ) (x : Assignment n) :
    relPosSet (mkHybridRestr Λ γ x) T k =
      relPosSet (mkHybridRestr Λ γ (fun _ => false)) T k := by
  ext u
  simp only [relPosSet, Finset.mem_filter, Finset.mem_univ, true_and]
  exact exists_congr fun h => mkHybridRestr_eq_none_indep Λ γ x (fun _ => false) (T[u.val]'h).1

/-- `termFreeLits (mkHybridRestr Λ γ x) T` is independent of `x`. -/
theorem termFreeLits_mkHybridRestr_indep {n : ℕ} (Λ : Finset (Fin n)) (γ : Restriction n)
    (T : Term n) (x : Assignment n) :
    termFreeLits (mkHybridRestr Λ γ x) T =
      termFreeLits (mkHybridRestr Λ γ (fun _ => false)) T := by
  simp only [termFreeLits_eq_filter]
  refine List.filter_congr fun l _ => ?_
  simp [mkHybridRestr_eq_none_indep Λ γ x (fun _ => false) l.1]

/-- Single disjunctive clause falsifying `T \ Λ` (`(T \ Λ)^¬`). -/
@[expose] def killOutClause {n : ℕ} (Λ : Finset (Fin n)) (T : Term n) : Clause n :=
  (T.filter fun l => decide (l.1 ∉ Λ)).map litNeg

/-- Unit clauses keeping every literal of `T \ Λ` consistent (`{[l] : l ∈ T \ Λ}`). -/
@[expose] def keepOutClauses {n : ℕ} (Λ : Finset (Fin n)) (T : Term n) : CNF n :=
  (T.filter fun l => decide (l.1 ∉ Λ)).map fun l => [l]

/-- Length of `keepOutClauses Λ T` is at most `T.length`. -/
theorem keepOutClauses_length_le {n : ℕ} (Λ : Finset (Fin n)) (T : Term n) :
    (keepOutClauses Λ T).length ≤ T.length := by
  unfold keepOutClauses
  rw [List.length_map]
  exact List.length_filter_le _ _

/-- Term killing under `mkHybridRestr Λ γ x` decomposes into `γ`-killing OR `killOutClause`. -/
theorem termKilled_mkHybridRestr_iff {n : ℕ} {Λ : Finset (Fin n)} {γ : Restriction n}
    (hγ_dom : ∀ i : Fin n, γ i ≠ none → i ∈ Λ) (T : Term n) (x : Assignment n) :
    termKilled (mkHybridRestr Λ γ x) T =
      (termKilled γ T || Cslib.Logic.PL.Clause.eval x (killOutClause Λ T)) := by
  unfold killOutClause
  simp only [termKilled_eq_any]
  apply Bool.eq_iff_iff.mpr
  rw [Bool.or_eq_true, Cslib.Logic.PL.Clause.eval_eq_true_iff]
  simp only [List.any_eq_true, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨l, hlT, hlk⟩
    rcases (litKilled_eq_true_iff _ l).mp hlk with ⟨b, hρb, hne⟩
    unfold mkHybridRestr at hρb
    cases hγl : γ l.1 with
    | some b' =>
      rw [hγl, Option.some.injEq] at hρb
      subst hρb
      exact Or.inl ⟨l, hlT, (litKilled_eq_true_iff γ l).mpr ⟨b', hγl, hne⟩⟩
    | none =>
      rw [hγl] at hρb
      by_cases hlΛ : l.1 ∈ Λ
      · simp only [hlΛ, ↓reduceIte] at hρb; cases hρb
      · simp only [hlΛ, ↓reduceIte, Option.some.injEq] at hρb
        subst hρb
        refine Or.inr ⟨litNeg l, ⟨l, ⟨hlT, hlΛ⟩, rfl⟩, ?_⟩
        rw [litNeg_fst, litNeg_snd]
        cases hp : l.2 <;> cases hx : x l.1 <;> simp_all
  · rintro (⟨l, hlT, hlk⟩ | ⟨l', ⟨l, ⟨hlT, hlΛ⟩, rfl⟩, hneg⟩)
    · refine ⟨l, hlT, ?_⟩
      rcases (litKilled_eq_true_iff γ l).mp hlk with ⟨b, hγl, hne⟩
      refine (litKilled_eq_true_iff _ l).mpr ⟨b, ?_, hne⟩
      unfold mkHybridRestr
      rw [hγl]
    · refine ⟨l, hlT, ?_⟩
      have hγ_none : γ l.1 = none := by
        by_contra hne
        exact hlΛ (hγ_dom l.1 hne)
      refine (litKilled_eq_true_iff _ l).mpr ⟨x l.1, ?_, ?_⟩
      · unfold mkHybridRestr
        simp only [hγ_none, hlΛ, ↓reduceIte]
      · rw [litNeg_fst, litNeg_snd] at hneg
        cases hp : l.2 <;> cases hx : x l.1 <;> simp_all

/-- Term survival under `mkHybridRestr Λ γ x` decomposes into `γ`-survival AND `keepOutClauses`. -/
theorem not_termKilled_mkHybridRestr_iff {n : ℕ} {Λ : Finset (Fin n)} {γ : Restriction n}
    (hγ_dom : ∀ i : Fin n, γ i ≠ none → i ∈ Λ) (T : Term n) (x : Assignment n) :
    (termKilled (mkHybridRestr Λ γ x) T = false) ↔
      (termKilled γ T = false ∧ Cslib.Logic.PL.CNF.eval x (keepOutClauses Λ T) = true) := by
  rw [termKilled_mkHybridRestr_iff hγ_dom T x, Bool.or_eq_false_iff]
  refine and_congr_right fun _ => ?_
  unfold keepOutClauses killOutClause
  rw [Cslib.Logic.PL.CNF.eval_map_eq_true_iff, Bool.eq_false_iff, ne_eq,
    Cslib.Logic.PL.Clause.eval_eq_true_iff]
  constructor
  · intro hnot l hl
    rw [Cslib.Logic.PL.Clause.eval_eq_true_iff]
    refine ⟨l, List.mem_singleton_self l, ?_⟩
    by_contra hne
    apply hnot
    refine ⟨litNeg l, List.mem_map_of_mem hl, ?_⟩
    rw [litNeg_fst, litNeg_snd]
    cases hp : l.2 <;> cases hx : x l.1 <;> simp_all
  · intro hall
    rintro ⟨l', hl', hev⟩
    rcases List.mem_map.mp hl' with ⟨l, hl, rfl⟩
    have h1 := (Cslib.Logic.PL.Clause.eval_eq_true_iff x [l]).mp (hall l hl)
    rcases h1 with ⟨u, hu, hu_ev⟩
    rw [List.mem_singleton] at hu
    subst hu
    rw [litNeg_fst, litNeg_snd] at hev
    cases hp : u.2 <;> cases hx : x u.1 <;> simp_all

/-- No assignment satisfies both `killOutClause Λ T` and `keepOutClauses Λ T`. -/
theorem contradiction_kill_and_keep {n : ℕ} (Λ : Finset (Fin n)) (T : Term n) (x : Assignment n) :
    ¬(Cslib.Logic.PL.Clause.eval x (killOutClause Λ T) = true ∧
      Cslib.Logic.PL.CNF.eval x (keepOutClauses Λ T) = true) := by
  rintro ⟨hkill, hkeep⟩
  unfold killOutClause at hkill
  unfold keepOutClauses at hkeep
  rw [Cslib.Logic.PL.Clause.eval_eq_true_iff] at hkill
  rw [Cslib.Logic.PL.CNF.eval_map_eq_true_iff] at hkeep
  rcases hkill with ⟨l', hl', hev⟩
  rcases List.mem_map.mp hl' with ⟨l, hl, rfl⟩
  rcases (Cslib.Logic.PL.Clause.eval_eq_true_iff x [l]).mp (hkeep l hl) with ⟨u, hu, huev⟩
  rw [List.mem_singleton] at hu
  subst hu
  rw [litNeg_fst, litNeg_snd] at hev
  cases hp : u.2 <;> cases hx : x u.1 <;> simp_all

end Papers.arxiv_2301_10102
