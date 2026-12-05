module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lara Bargmann, Heike Wehrheim, "Lifting the
   Reasoning Level in Generic Weak Memory Verification (Extended Version)", arXiv:2309.01433,
   https://arxiv.org/abs/2309.01433. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_01433.SCModel

/-!
# Non-SC View-Based Weak Memory Model and Nontriviality Witnesses

Constructs a genuine non-SC modification-order view-based weak memory model (`viewSystem`)
inspired by the C11-RAR view semantics referenced in `arXiv:2309.01433` (Section 3.1 Examples),
proving:

- `viewSystem_hasLocalSemantics` and `viewSystem_all_axioms`: satisfies `HasLocalSemantics` and
  all 15 axioms (**C1**–**C4**, **SV1**–**SV2**, **RW1**–**RW7**, **FNC**, **MP**).
- `viewSystem_nontrivial_weak_state`: exhibits a reachable weak-memory state after `x :=_1 1`
  where Thread 1 holds `[x = 1]_1`, Thread 2 is NOT view-maximal on `x` (`vmax ≠ Set.univ`),
  Thread 2 can simultaneously observe both `0` and `1` for `x`, and view advancement provides a
  genuine non-identity `β`-step (`β ≠ SetRel.id`).
- `viewSystem_wrc_valid_and_inhabited`: joint non-vacuity witness for Lemma 5 (`th:proofoutline`)
  on the non-SC weak memory model.
-/

public section

namespace Papers.arxiv_2309_01433

universe u v w z

section ViewModel

variable {Tid : Type z} {VarG : Type u} {VarL : Type v} {Val : Type w}

/-- State of the view-based weak memory model: each shared variable `x` maintains a nonempty
modification-order history `writes x : List Val`, and each thread `t` holds a valid view index
`view t x < (writes x).length`. -/
@[ext]
structure ViewMemState (Tid : Type z) (VarG : Type u) (Val : Type w) where
  /-- Nonempty modification-order write history for each shared variable. -/
  writes : VarG → List Val
  /-- Current view index of each thread on each shared variable. -/
  view : Tid → VarG → ℕ
  /-- Every variable's write history is nonempty. -/
  writes_pos : ∀ x, 0 < (writes x).length
  /-- Every thread's view index is strictly within the write history. -/
  view_lt : ∀ t x, view t x < (writes x).length

/-- Initial view-memory state where every variable has history `[v₀]` and every thread has view
index `0`. -/
def ViewMemState.init (v₀ : Val) : ViewMemState Tid VarG Val where
  writes _ := [v₀]
  view _ _ := 0
  writes_pos _ := by simp
  view_lt _ _ := by simp

/-- View-advancement relation `β_mem`: preserves `writes` and weakly increases every thread's
view on every variable. -/
def viewAdvanceRel : SetRel (ViewMemState Tid VarG Val) (ViewMemState Tid VarG Val) :=
  { p | p.2.writes = p.1.writes ∧ ∀ t x, p.1.view t x ≤ p.2.view t x }

private def ViewReadStep [DecidableEq Tid] [DecidableEq VarG]
    (t : Tid) (x : VarG) (v : Val) (m₁ m₂ : ViewMemState Tid VarG Val) : Prop :=
  m₂.writes = m₁.writes ∧
  ∃ i : ℕ, ∃ hi : i < (m₁.writes x).length,
    m₁.view t x ≤ i ∧ (m₁.writes x)[i]'hi = v ∧
    m₂.view = Function.update m₁.view t (Function.update (m₁.view t) x i)

private def ViewWriteStep [DecidableEq Tid] [DecidableEq VarG]
    (t : Tid) (x : VarG) (v : Val) (m₁ m₂ : ViewMemState Tid VarG Val) : Prop :=
  m₂.writes = Function.update m₁.writes x (m₁.writes x ++ [v]) ∧
  m₂.view = Function.update m₁.view t (Function.update (m₁.view t) x (m₁.writes x).length)

private def ViewWriteSyncStep [DecidableEq Tid] [DecidableEq VarG]
    (t : Tid) (x : VarG) (v : Val) (m₁ m₂ : ViewMemState Tid VarG Val) : Prop :=
  m₂.writes = Function.update m₁.writes x (m₁.writes x ++ [v]) ∧
  ∀ u z, m₂.view u z =
    if z = x then (if u = t then (m₁.writes x).length else m₁.view u x)
    else max (m₁.view u z) (m₁.view t z)

private def ViewFenceStep
    (t : Tid) (m₁ m₂ : ViewMemState Tid VarG Val) : Prop :=
  m₂.writes = m₁.writes ∧
  ∀ u z, m₂.view u z = max (m₁.view u z) (m₁.view t z)

private def ViewWriteInterf [DecidableEq VarG]
    (t : Tid) (x : VarG) (v : Val) (m₁ m₂ : ViewMemState Tid VarG Val) : Prop :=
  m₂.writes = Function.update m₁.writes x (m₁.writes x ++ [v]) ∧
  (∀ u z, z ≠ x → m₂.view u z = m₁.view u z) ∧
  m₂.view t x = (m₁.writes x).length ∧
  (∀ u, m₁.view u x ≤ m₂.view u x)

/-- View-based weak memory model (non-SC modification-order model with per-thread views,
release-flushing synchronized writes `wr^WS`, and barriers `fence`). -/
def viewMemoryModel [DecidableEq Tid] [DecidableEq VarG] (v₀ : Val) :
    MemoryModel Tid VarG Val (ViewMemState Tid VarG Val) where
  step t
    | .rd x v => { p | ViewReadStep t x v p.1 p.2 }
    | .rdRS x v => { p | ViewReadStep t x v p.1 p.2 }
    | .wr x v => { p | ViewWriteStep t x v p.1 p.2 }
    | .wrWS x v => { p | ViewWriteSyncStep t x v p.1 p.2 }
    | .fence => { p | ViewFenceStep t p.1 p.2 }
  init := { ViewMemState.init v₀ }
  vmax t
    | .rd x _ => { m | m.view t x + 1 = (m.writes x).length }
    | .rdRS x _ => { m | m.view t x + 1 = (m.writes x).length }
    | .wr x _ => { m | m.view t x + 1 = (m.writes x).length }
    | .wrWS x _ => { m | m.view t x + 1 = (m.writes x).length }
    | .fence => Set.univ
  interf t
    | .rd _ _ => SetRel.id
    | .rdRS _ _ => SetRel.id
    | .wr x v => { p | ViewWriteInterf t x v p.1 p.2 }
    | .wrWS x v => { p | ViewWriteInterf t x v p.1 p.2 }
    | .fence => SetRel.id

/-- Weak-memory `WeakMemoryTS` lifted from `viewMemoryModel v₀`. -/
def viewSystem [DecidableEq Tid] [DecidableEq VarG] [DecidableEq VarL] (v₀ : Val) :
    WeakMemoryTS Tid VarG VarL Val ((VarL → Val) × ViewMemState Tid VarG Val) :=
  (viewMemoryModel (Tid := Tid) (VarG := VarG) v₀).toWeakMemoryTS

/-- `viewSystem` satisfies `HasLocalSemantics`. -/
theorem viewSystem_hasLocalSemantics [DecidableEq Tid] [DecidableEq VarG] [DecidableEq VarL]
    (v₀ : Val) :
    (viewSystem (Tid := Tid) (VarG := VarG) (VarL := VarL) v₀).HasLocalSemantics :=
  MemoryModel.hasLocalSemantics _

private def ViewMemState.join (m₁ m₂ : ViewMemState Tid VarG Val) (hw : m₁.writes = m₂.writes) :
    ViewMemState Tid VarG Val where
  writes := m₁.writes
  view u z := max (m₁.view u z) (m₂.view u z)
  writes_pos := m₁.writes_pos
  view_lt u z := max_lt (m₁.view_lt u z) (hw ▸ m₂.view_lt u z)

private def ViewMemState.setView [DecidableEq Tid] [DecidableEq VarG]
    (m : ViewMemState Tid VarG Val) (t : Tid) (x : VarG) (i : ℕ) (hi : i < (m.writes x).length) :
    ViewMemState Tid VarG Val where
  writes := m.writes
  view := Function.update m.view t (Function.update (m.view t) x i)
  writes_pos := m.writes_pos
  view_lt u z := by
    by_cases hu : u = t
    · subst hu
      by_cases hz : z = x
      · subst hz; simpa using hi
      · simpa [Function.update_of_ne hz] using m.view_lt u z
    · simpa [Function.update_of_ne hu] using m.view_lt u z

private def ViewMemState.appendWrite [DecidableEq Tid] [DecidableEq VarG]
    (m : ViewMemState Tid VarG Val) (t : Tid) (x : VarG) (v : Val) :
    ViewMemState Tid VarG Val where
  writes := Function.update m.writes x (m.writes x ++ [v])
  view := Function.update m.view t (Function.update (m.view t) x (m.writes x).length)
  writes_pos z := by
    by_cases hz : z = x
    · subst hz; simp
    · simpa [Function.update_of_ne hz] using m.writes_pos z
  view_lt u z := by
    by_cases hz : z = x
    · subst hz
      by_cases hu : u = t
      · subst hu; simp
      · simpa [Function.update_of_ne hu] using Nat.lt_succ_of_lt (m.view_lt u z)
    · by_cases hu : u = t
      · subst hu; simpa [Function.update_of_ne hz] using m.view_lt u z
      · simpa [Function.update_of_ne hu, Function.update_of_ne hz] using m.view_lt u z

private def ViewMemState.appendWriteSync [DecidableEq Tid] [DecidableEq VarG]
    (m : ViewMemState Tid VarG Val) (t : Tid) (x : VarG) (v : Val) :
    ViewMemState Tid VarG Val where
  writes := Function.update m.writes x (m.writes x ++ [v])
  view u z :=
    if z = x then (if u = t then (m.writes x).length else m.view u x)
    else max (m.view u z) (m.view t z)
  writes_pos z := by
    by_cases hz : z = x
    · subst hz; simp
    · simpa [Function.update_of_ne hz] using m.writes_pos z
  view_lt u z := by
    by_cases hz : z = x
    · subst hz
      by_cases hu : u = t
      · subst hu; simp
      · simpa [hu] using Nat.lt_succ_of_lt (m.view_lt u z)
    · simp only [hz, ↓reduceIte, Function.update_of_ne hz]
      exact max_lt (m.view_lt u z) (m.view_lt t z)

private def ViewMemState.doFence (m : ViewMemState Tid VarG Val) (t : Tid) :
    ViewMemState Tid VarG Val where
  writes := m.writes
  view u z := max (m.view u z) (m.view t z)
  writes_pos := m.writes_pos
  view_lt u z := max_lt (m.view_lt u z) (m.view_lt t z)

private theorem viewAdvance_subset_beta [DecidableEq Tid] [DecidableEq VarG] [DecidableEq VarL]
    (v₀ : Val) :
    ({ p : ((VarL → Val) × ViewMemState Tid VarG Val) ×
           ((VarL → Val) × ViewMemState Tid VarG Val) |
      (p.1.2, p.2.2) ∈ viewAdvanceRel } : SetRel _ _) ⊆
      (viewSystem (Tid := Tid) (VarG := VarG) (VarL := VarL) v₀).beta := by
  refine (viewMemoryModel (Tid := Tid) (VarG := VarG) v₀).liftRel_subset_beta
    (Rm := viewAdvanceRel) ?_ ?_
  · intro t a ⟨m₁, m₃⟩ ⟨m₂, ⟨hw12, hv12⟩, hstep⟩
    change m₂.writes = m₁.writes at hw12
    change ∀ u z, m₁.view u z ≤ m₂.view u z at hv12
    have hread : ∀ x v, ViewReadStep t x v m₂ m₃ →
        ∃ m₂', ViewReadStep t x v m₁ m₂' ∧ (m₂', m₃) ∈ viewAdvanceRel := by
      rintro x v ⟨hw23, i, hi, hle, hget, hv23⟩
      have hi₁ : i < (m₁.writes x).length := hw12 ▸ hi
      have hget₁ : (m₁.writes x)[i]'hi₁ = v := by
        have hwx : m₂.writes x = m₁.writes x := congrFun hw12 x
        simpa [hwx] using hget
      let m₂' := m₁.setView t x i hi₁
      refine ⟨m₂', ⟨rfl, i, hi₁, (hv12 t x).trans hle, hget₁, rfl⟩,
        ⟨hw23.trans hw12, fun u z ↦ ?_⟩⟩
      rw [hv23]
      by_cases hu : u = t
      · subst hu
        by_cases hz : z = x
        · subst hz; simp [m₂', ViewMemState.setView]
        · simp [m₂', ViewMemState.setView, Function.update_of_ne hz, hv12 u z]
      · simp [m₂', ViewMemState.setView, Function.update_of_ne hu, hv12 u z]
    cases a with
    | rd x v => exact hread x v hstep
    | rdRS x v => exact hread x v hstep
    | wr x v =>
        have hs : ViewWriteStep t x v m₂ m₃ := hstep
        rcases hs with ⟨hw23, hv23⟩
        let m₂' := m₁.appendWrite t x v
        refine ⟨m₂', ⟨rfl, rfl⟩,
          ⟨by simp [m₂', ViewMemState.appendWrite, hw23, hw12], fun u z ↦ ?_⟩⟩
        rw [hv23]
        by_cases hu : u = t
        · subst hu
          by_cases hz : z = x
          · subst hz; simp [m₂', ViewMemState.appendWrite, hw12]
          · simp [m₂', ViewMemState.appendWrite, Function.update_of_ne hz, hv12 u z]
        · simp [m₂', ViewMemState.appendWrite, Function.update_of_ne hu, hv12 u z]
    | wrWS x v =>
        have hs : ViewWriteSyncStep t x v m₂ m₃ := hstep
        rcases hs with ⟨hw23, hv23⟩
        let m₂' := m₁.appendWriteSync t x v
        refine ⟨m₂', ⟨rfl, fun _ _ ↦ rfl⟩,
          ⟨by simp [m₂', ViewMemState.appendWriteSync, hw23, hw12], fun u z ↦ ?_⟩⟩
        rw [hv23 u z]
        by_cases hz : z = x
        · subst hz
          by_cases hu : u = t
          · subst hu; simp [m₂', ViewMemState.appendWriteSync, hw12]
          · simp [m₂', ViewMemState.appendWriteSync, hu, hv12 u z]
        · simp only [m₂', ViewMemState.appendWriteSync, hz, ↓reduceIte]
          exact max_le_max (hv12 u z) (hv12 t z)
    | fence =>
        have hs : ViewFenceStep t m₂ m₃ := hstep
        rcases hs with ⟨hw23, hv23⟩
        let m₂' := m₁.doFence t
        refine ⟨m₂', ⟨rfl, fun _ _ ↦ rfl⟩, ⟨hw23.trans hw12, fun u z ↦ ?_⟩⟩
        rw [hv23 u z]
        exact max_le_max (hv12 u z) (hv12 t z)
  · intro t a m hmax m' ⟨hw, hv⟩
    change m'.writes = m.writes at hw
    change ∀ u z, m.view u z ≤ m'.view u z at hv
    have hpres : ∀ x, m.view t x + 1 = (m.writes x).length →
        m'.view t x + 1 = (m'.writes x).length := by
      intro x hx
      have hlt := m'.view_lt t x
      have hle := hv t x
      rw [hw] at hlt ⊢
      omega
    cases a with
    | fence => trivial
    | rd x _ => exact hpres x hmax
    | rdRS x _ => exact hpres x hmax
    | wr x _ => exact hpres x hmax
    | wrWS x _ => exact hpres x hmax

private theorem view_sv1_wr [DecidableEq Tid] [DecidableEq VarG]
    (v₀ : Val) {a : MemAct VarG Val} {y : VarG} {v : Val} {t t' : Tid}
    (hvar : a.var ≠ some y)
    {m₁ m₂ m₃ : ViewMemState Tid VarG Val}
    (hi : ViewWriteInterf t' y v m₁ m₂)
    (hstep : (m₂, m₃) ∈ (viewMemoryModel v₀).step t a) :
    ∃ m₂', (m₁, m₂') ∈ (viewMemoryModel v₀).step t a ∧
      ViewWriteInterf t' y v m₂' m₃ := by
  rcases hi with ⟨hw12, hv12_other, hv12_ty, hv12_y⟩
  have hread : ∀ x u, x ≠ y → ViewReadStep t x u m₂ m₃ →
      ∃ m₂', ViewReadStep t x u m₁ m₂' ∧ ViewWriteInterf t' y v m₂' m₃ := by
    rintro x u hxy ⟨hw23, i, hi, hle, hget, hv23⟩
    have hw_x : m₂.writes x = m₁.writes x := by rw [hw12, Function.update_of_ne hxy]
    have hi₁ : i < (m₁.writes x).length := hw_x ▸ hi
    have hget₁ : (m₁.writes x)[i]'hi₁ = u := by simpa [hw_x] using hget
    let m₂' := m₁.setView t x i hi₁
    refine ⟨m₂', ⟨rfl, i, hi₁, (hv12_other t x hxy) ▸ hle, hget₁, rfl⟩,
      ⟨hw23.trans hw12, ?_, ?_, ?_⟩⟩
    · intro w z hz
      rw [hv23]
      by_cases hw_t : w = t
      · subst hw_t
        by_cases hzx : z = x
        · subst hzx; simp [m₂', ViewMemState.setView]
        · simp [m₂', ViewMemState.setView, Function.update_of_ne hzx, hv12_other w z hz]
      · simp [m₂', ViewMemState.setView, Function.update_of_ne hw_t, hv12_other w z hz]
    · rw [hv23]
      by_cases ht : t' = t
      · subst ht; simp [m₂', ViewMemState.setView, Function.update_of_ne hxy.symm, hv12_ty]
      · simp [m₂', ViewMemState.setView, Function.update_of_ne ht, hv12_ty]
    · intro w
      rw [hv23]
      by_cases ht : w = t
      · subst ht; simp [m₂', ViewMemState.setView, Function.update_of_ne hxy.symm, hv12_y w]
      · simp [m₂', ViewMemState.setView, Function.update_of_ne ht, hv12_y w]
  cases a with
  | rd x u => exact hread x u (fun h ↦ hvar (by simp [h])) hstep
  | rdRS x u => exact hread x u (fun h ↦ hvar (by simp [h])) hstep
  | wr x u =>
      have hne : x ≠ y := fun h ↦ hvar (by simp [h])
      have hs : ViewWriteStep t x u m₂ m₃ := hstep
      rcases hs with ⟨hw23, hv23⟩
      have hw_x : m₂.writes x = m₁.writes x := by rw [hw12, Function.update_of_ne hne]
      let m₂' := m₁.appendWrite t x u
      refine ⟨m₂', ⟨rfl, rfl⟩, ⟨?_, ?_, ?_, ?_⟩⟩
      · rw [hw23, hw12, Function.update_of_ne hne]
        simp only [m₂', ViewMemState.appendWrite, Function.update_of_ne hne.symm]
        exact Function.update_comm hne.symm _ _ _
      · intro w z hz
        rw [hv23]
        by_cases hw_t : w = t
        · subst hw_t
          by_cases hzx : z = x
          · subst hzx; simp [m₂', ViewMemState.appendWrite, hw_x]
          · simp [m₂', ViewMemState.appendWrite, Function.update_of_ne hzx, hv12_other w z hz]
        · simp [m₂', ViewMemState.appendWrite, Function.update_of_ne hw_t, hv12_other w z hz]
      · rw [hv23]
        simp only [m₂', ViewMemState.appendWrite, Function.update_of_ne hne.symm]
        by_cases ht : t' = t
        · subst ht; simp [Function.update_of_ne hne.symm, hv12_ty]
        · simp [Function.update_of_ne ht, hv12_ty]
      · intro w
        rw [hv23]
        by_cases ht : w = t
        · subst ht; simp [m₂', ViewMemState.appendWrite, Function.update_of_ne hne.symm, hv12_y w]
        · simp [m₂', ViewMemState.appendWrite, Function.update_of_ne ht, hv12_y w]
  | wrWS x u =>
      have hne : x ≠ y := fun h ↦ hvar (by simp [h])
      have hs : ViewWriteSyncStep t x u m₂ m₃ := hstep
      rcases hs with ⟨hw23, hv23⟩
      have hw_x : m₂.writes x = m₁.writes x := by rw [hw12, Function.update_of_ne hne]
      let m₂' := m₁.appendWriteSync t x u
      refine ⟨m₂', ⟨rfl, fun _ _ ↦ rfl⟩, ⟨?_, ?_, ?_, ?_⟩⟩
      · rw [hw23, hw12, Function.update_of_ne hne]
        simp only [m₂', ViewMemState.appendWriteSync, Function.update_of_ne hne.symm]
        exact Function.update_comm hne.symm _ _ _
      · intro w z hz
        rw [hv23 w z]
        by_cases hzx : z = x
        · subst hzx
          by_cases hw_t : w = t
          · subst hw_t; simp [m₂', ViewMemState.appendWriteSync, hw_x]
          · simp [m₂', ViewMemState.appendWriteSync, hw_t, hv12_other w z hz]
        · simp [m₂', ViewMemState.appendWriteSync, hzx, hv12_other w z hz, hv12_other t z hz]
      · have hlt3 := m₃.view_lt t' y
        have hw3y : m₃.writes y = m₁.writes y ++ [v] := by
          rw [hw23, Function.update_of_ne hne.symm, hw12, Function.update_self]
        rw [hw3y, List.length_append, List.length_singleton] at hlt3
        have hge3 : (m₁.writes y).length ≤ m₃.view t' y := by
          rw [hv23 t' y]; simp only [hne.symm, ↓reduceIte, ← hv12_ty]; exact le_max_left _ _
        simp only [m₂', ViewMemState.appendWriteSync, Function.update_of_ne hne.symm]
        omega
      · intro w
        rw [hv23 w y]
        simp only [m₂', ViewMemState.appendWriteSync, hne.symm, ↓reduceIte]
        exact max_le_max (hv12_y w) (hv12_y t)
  | fence =>
      have hs : ViewFenceStep t m₂ m₃ := hstep
      rcases hs with ⟨hw23, hv23⟩
      let m₂' := m₁.doFence t
      refine ⟨m₂', ⟨rfl, fun _ _ ↦ rfl⟩, ⟨hw23.trans hw12, ?_, ?_, ?_⟩⟩
      · intro w z hz
        rw [hv23 w z]
        simp [m₂', ViewMemState.doFence, hv12_other w z hz, hv12_other t z hz]
      · have hlt3 := m₃.view_lt t' y
        have hw3y : m₃.writes y = m₁.writes y ++ [v] := by
          rw [hw23, hw12, Function.update_self]
        rw [hw3y, List.length_append, List.length_singleton] at hlt3
        have hge3 : (m₁.writes y).length ≤ m₃.view t' y := by
          rw [hv23 t' y, ← hv12_ty]
          exact le_max_left _ _
        simp only [m₂', ViewMemState.doFence]
        omega
      · intro w
        rw [hv23 w y]
        exact max_le_max (hv12_y w) (hv12_y t)

private theorem viewSystem_mem_definiteVal_of_maxView [DecidableEq Tid] [DecidableEq VarG]
    [DecidableEq VarL] (v₀ : Val) {x : VarG} {t : Tid} {ρ : VarL → Val}
    {m : ViewMemState Tid VarG Val} {v : Val}
    (hmax : m.view t x + 1 = (m.writes x).length)
    (hval : (m.writes x)[m.view t x]'(m.view_lt t x) = v) :
    (ρ, m) ∈ (viewSystem (Tid := Tid) (VarG := VarG) (VarL := VarL) v₀).definiteVal x v t := by
  let M := viewMemoryModel (Tid := Tid) (VarG := VarG) v₀
  rw [WeakMemoryTS.mem_definiteVal_iff]
  intro u hu
  rw [WeakMemoryTS.mem_impossibleVal_iff]
  intro a ha ⟨ρ', m'⟩ htr
  obtain ⟨hstep, _⟩ := (M.mem_trans_iff).mp htr
  dsimp only at hstep
  have hrv := Act.mem_RdOnVal_iff.mp ha
  cases a with
  | rd xr rr vr =>
      have h1 : xr = x := Option.some.inj (by simpa using hrv.2.2)
      have h2 : vr = u := Option.some.inj (by simpa using hrv.2.1)
      subst h1 h2
      rw [Act.toMemAct_rd] at hstep
      have hs : ViewReadStep t xr vr m m' := hstep
      rcases hs with ⟨_, i, hi', hle, hget, _⟩
      have hieq : i = m.view t xr := by omega
      subst hieq
      exact hu (hget.symm.trans hval)
  | rdRS xr rr vr =>
      have h1 : xr = x := Option.some.inj (by simpa using hrv.2.2)
      have h2 : vr = u := Option.some.inj (by simpa using hrv.2.1)
      subst h1 h2
      rw [Act.toMemAct_rdRS] at hstep
      have hs : ViewReadStep t xr vr m m' := hstep
      rcases hs with ⟨_, i, hi', hle, hget, _⟩
      have hieq : i = m.view t xr := by omega
      subst hieq
      exact hu (hget.symm.trans hval)
  | wr _ _ => simp at hrv
  | wrWS _ _ => simp at hrv
  | fence => simp at hrv

private theorem viewSystem_mem_maxVal_of_maxView [DecidableEq Tid] [DecidableEq VarG]
    [DecidableEq VarL] (v₀ : Val) {x : VarG} {t : Tid} {ρ : VarL → Val}
    {m : ViewMemState Tid VarG Val} {v : Val}
    (hmax : m.view t x + 1 = (m.writes x).length)
    (hval : (m.writes x)[m.view t x]'(m.view_lt t x) = v) :
    (ρ, m) ∈ (viewSystem (Tid := Tid) (VarG := VarG) (VarL := VarL) v₀).maxVal x v t := by
  let M := viewMemoryModel (Tid := Tid) (VarG := VarG) v₀
  rw [WeakMemoryTS.mem_maxVal_iff]
  refine ⟨viewSystem_mem_definiteVal_of_maxView v₀ hmax hval, ?_⟩
  rw [WeakMemoryTS.mem_maxView_iff]
  intro a ha
  have hax : a.var = some x := Act.mem_ActOn.mp ha
  dsimp only [viewSystem]
  rw [M.mem_vmax_iff]
  cases a with
  | rd xa _ _ =>
      have hxa : xa = x := Option.some.inj (by simpa using hax)
      subst hxa; rw [Act.toMemAct_rd]; exact hmax
  | rdRS xa _ _ =>
      have hxa : xa = x := Option.some.inj (by simpa using hax)
      subst hxa; rw [Act.toMemAct_rdRS]; exact hmax
  | wr xa _ =>
      have hxa : xa = x := Option.some.inj (by simpa using hax)
      subst hxa; rw [Act.toMemAct_wr]; exact hmax
  | wrWS xa _ =>
      have hxa : xa = x := Option.some.inj (by simpa using hax)
      subst hxa; rw [Act.toMemAct_wrWS]; exact hmax
  | fence => simp at hax

/-- The non-SC view-based weak memory model satisfies all 15 axioms (`C1`–`C4`, `SV1`–`SV2`,
`RW1`–`RW7`, `FNC`, `MP`). -/
theorem viewSystem_all_axioms [DecidableEq Tid] [DecidableEq VarG] [DecidableEq VarL]
    [Nonempty VarL] (v₀ : Val) :
    let TS := viewSystem (Tid := Tid) (VarG := VarG) (VarL := VarL) v₀
    TS.AxiomC1 ∧ TS.AxiomC2 ∧ TS.AxiomC3 ∧ TS.AxiomC4 ∧
    TS.AxiomSV1 ∧ TS.AxiomSV2 ∧
    TS.AxiomRW1 ∧ TS.AxiomRW2 ∧ TS.AxiomRW3 ∧ TS.AxiomRW4 ∧
    TS.AxiomRW5 ∧ TS.AxiomRW6 ∧ TS.AxiomRW7 ∧
    TS.AxiomFNC ∧ TS.AxiomMP := by
  intro TS
  let M := viewMemoryModel (Tid := Tid) (VarG := VarG) v₀
  have hbeta : ∀ {σ₁ σ₂ : (VarL → Val) × ViewMemState Tid VarG Val},
      σ₂.2.writes = σ₁.2.writes → (∀ u z, σ₁.2.view u z ≤ σ₂.2.view u z) →
      (σ₁, σ₂) ∈ TS.beta :=
    fun hw hv ↦ viewAdvance_subset_beta v₀ ⟨hw, hv⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- C1
    rw [WeakMemoryTS.axiomC1_iff]
    intro t a ⟨ρ, m⟩ hm
    have hmeq : m = ViewMemState.init v₀ := (M.mem_init_iff).mp hm
    subst hmeq
    dsimp only [TS, viewSystem]
    rw [M.mem_vmax_iff]
    cases a <;> simp [M, viewMemoryModel, ViewMemState.init]
  · -- C2
    rw [WeakMemoryTS.axiomC2_iff]
    intro ⟨ρ, m⟩ ⟨ρ', m'⟩ t t' a hvmax htr
    have hvmax' := (M.mem_vmax_iff).mp hvmax
    obtain ⟨hstep, hreg⟩ := (M.mem_trans_iff).mp htr
    dsimp only at hvmax' hstep hreg
    cases a with
    | rd x r v =>
        rw [Act.toMemAct_rd] at hvmax' hstep
        have hs : ViewReadStep t x v m m' := hstep
        rcases hs with ⟨hw, i, hi, hle, hget, _⟩
        change m.view t x + 1 = (m.writes x).length at hvmax'
        have hlt_t' : m.view t' x ≤ i := by have := m.view_lt t' x; omega
        let m'' := m.setView t' x i hi
        let mjoin := m'.join m'' hw
        refine ⟨(ρ', mjoin), hbeta rfl (fun u z ↦ le_max_left _ _),
          ⟨(ρ', m''), (M.mem_trans_iff).mpr
            ⟨by rw [Act.toMemAct_rd]; exact ⟨rfl, i, hi, hlt_t', hget, rfl⟩, hreg⟩,
            hbeta hw (fun u z ↦ le_max_right _ _)⟩⟩
    | rdRS x r v =>
        rw [Act.toMemAct_rdRS] at hvmax' hstep
        have hs : ViewReadStep t x v m m' := hstep
        rcases hs with ⟨hw, i, hi, hle, hget, _⟩
        change m.view t x + 1 = (m.writes x).length at hvmax'
        have hlt_t' : m.view t' x ≤ i := by have := m.view_lt t' x; omega
        let m'' := m.setView t' x i hi
        let mjoin := m'.join m'' hw
        refine ⟨(ρ', mjoin), hbeta rfl (fun u z ↦ le_max_left _ _),
          ⟨(ρ', m''), (M.mem_trans_iff).mpr
            ⟨by rw [Act.toMemAct_rdRS]; exact ⟨rfl, i, hi, hlt_t', hget, rfl⟩, hreg⟩,
            hbeta hw (fun u z ↦ le_max_right _ _)⟩⟩
    | wr x v =>
        rw [Act.toMemAct_wr] at hstep
        have hs : ViewWriteStep t x v m m' := hstep
        rcases hs with ⟨hw, _⟩
        let m'' := m.appendWrite t' x v
        let mjoin := m'.join m'' hw
        refine ⟨(ρ', mjoin), hbeta rfl (fun u z ↦ le_max_left _ _),
          ⟨(ρ', m''), (M.mem_trans_iff).mpr ⟨by rw [Act.toMemAct_wr]; exact ⟨rfl, rfl⟩, hreg⟩,
            hbeta hw (fun u z ↦ le_max_right _ _)⟩⟩
    | wrWS x v =>
        rw [Act.toMemAct_wrWS] at hstep
        have hs : ViewWriteSyncStep t x v m m' := hstep
        rcases hs with ⟨hw, _⟩
        let m'' := m.appendWriteSync t' x v
        let mjoin := m'.join m'' hw
        refine ⟨(ρ', mjoin), hbeta rfl (fun u z ↦ le_max_left _ _),
          ⟨(ρ', m''), (M.mem_trans_iff).mpr
            ⟨by rw [Act.toMemAct_wrWS]; exact ⟨rfl, fun _ _ ↦ rfl⟩, hreg⟩,
            hbeta hw (fun u z ↦ le_max_right _ _)⟩⟩
    | fence =>
        rw [Act.toMemAct_fence] at hstep
        have hs : ViewFenceStep t m m' := hstep
        rcases hs with ⟨hw, _⟩
        let m'' := m.doFence t'
        let mjoin := m'.join m'' hw
        refine ⟨(ρ', mjoin), hbeta rfl (fun u z ↦ le_max_left _ _),
          ⟨(ρ', m''), (M.mem_trans_iff).mpr
            ⟨by rw [Act.toMemAct_fence]; exact ⟨rfl, fun _ _ ↦ rfl⟩, hreg⟩,
            hbeta hw (fun u z ↦ le_max_right _ _)⟩⟩
  · -- C3
    rw [WeakMemoryTS.axiomC3_iff]
    intro t a ⟨⟨ρ, m⟩, ⟨ρ', m'⟩⟩ htr
    obtain ⟨hstep, _⟩ := (M.mem_trans_iff).mp htr
    dsimp only at hstep
    cases a with
    | rd x r v =>
        rw [Act.toMemAct_rd] at hstep
        have hs : ViewReadStep t x v m m' := hstep
        rcases hs with ⟨hw, i, _, hle, _, hv'⟩
        refine ⟨(ρ, m), hbeta rfl (fun _ _ ↦ le_rfl),
          ⟨(ρ, m), (M.mem_interf_iff).mpr (by rw [Act.toMemAct_rd]; exact rfl),
            hbeta hw (fun u z ↦ ?_)⟩⟩
        rw [hv']
        by_cases hu : u = t
        · subst hu
          by_cases hz : z = x
          · subst hz; simpa using hle
          · simp [Function.update_of_ne hz]
        · simp [Function.update_of_ne hu]
    | rdRS x r v =>
        rw [Act.toMemAct_rdRS] at hstep
        have hs : ViewReadStep t x v m m' := hstep
        rcases hs with ⟨hw, i, _, hle, _, hv'⟩
        refine ⟨(ρ, m), hbeta rfl (fun _ _ ↦ le_rfl),
          ⟨(ρ, m), (M.mem_interf_iff).mpr (by rw [Act.toMemAct_rdRS]; exact rfl),
            hbeta hw (fun u z ↦ ?_)⟩⟩
        rw [hv']
        by_cases hu : u = t
        · subst hu
          by_cases hz : z = x
          · subst hz; simpa using hle
          · simp [Function.update_of_ne hz]
        · simp [Function.update_of_ne hu]
    | wr x v =>
        rw [Act.toMemAct_wr] at hstep
        have hs : ViewWriteStep t x v m m' := hstep
        rcases hs with ⟨hw, hv'⟩
        have hinterf : ViewWriteInterf t x v m m' := by
          refine ⟨hw, ?_, by simp [hv'], ?_⟩
          · intro u z hz
            rw [hv']
            by_cases hu : u = t
            · subst hu; simp [Function.update_of_ne hz]
            · simp [Function.update_of_ne hu]
          · intro u
            rw [hv']
            by_cases hu : u = t
            · subst hu; simpa using Nat.le_of_lt (m.view_lt u x)
            · simp [Function.update_of_ne hu]
        exact ⟨(ρ, m), hbeta rfl (fun _ _ ↦ le_rfl),
          ⟨(ρ', m'), (M.mem_interf_iff).mpr (by rw [Act.toMemAct_wr]; exact hinterf),
            hbeta rfl (fun _ _ ↦ le_rfl)⟩⟩
    | wrWS x v =>
        rw [Act.toMemAct_wrWS] at hstep
        have hs : ViewWriteSyncStep t x v m m' := hstep
        rcases hs with ⟨hw, hv'⟩
        let m₁ := m.appendWrite t x v
        have hinterf : ViewWriteInterf t x v m m₁ := by
          refine ⟨rfl, ?_, by simp [m₁, ViewMemState.appendWrite], ?_⟩
          · intro u z hz
            by_cases hu : u = t
            · subst hu; simp [m₁, ViewMemState.appendWrite, Function.update_of_ne hz]
            · simp [m₁, ViewMemState.appendWrite, Function.update_of_ne hu]
          · intro u
            by_cases hu : u = t
            · subst hu; simpa [m₁, ViewMemState.appendWrite] using Nat.le_of_lt (m.view_lt u x)
            · simp [m₁, ViewMemState.appendWrite, Function.update_of_ne hu]
        refine ⟨(ρ, m), hbeta rfl (fun _ _ ↦ le_rfl),
          ⟨(ρ, m₁), (M.mem_interf_iff).mpr (by rw [Act.toMemAct_wrWS]; exact hinterf),
            hbeta hw (fun u z ↦ ?_)⟩⟩
        rw [hv' u z]
        by_cases hz : z = x
        · subst hz
          by_cases hu : u = t
          · subst hu; simp [m₁, ViewMemState.appendWrite]
          · simp [m₁, ViewMemState.appendWrite, hu]
        · by_cases hu : u = t
          · subst hu
            simp [m₁, ViewMemState.appendWrite, hz]
          · simp [m₁, ViewMemState.appendWrite, hz, Function.update_of_ne hu]
    | fence =>
        rw [Act.toMemAct_fence] at hstep
        have hs : ViewFenceStep t m m' := hstep
        rcases hs with ⟨hw, hv'⟩
        refine ⟨(ρ, m), hbeta rfl (fun _ _ ↦ le_rfl),
          ⟨(ρ, m), (M.mem_interf_iff).mpr (by rw [Act.toMemAct_fence]; exact rfl),
            hbeta hw (fun u z ↦ ?_)⟩⟩
        rw [hv' u z]
        exact le_max_left _ _
  · -- C4
    rw [WeakMemoryTS.axiomC4_iff]
    intro t a b ⟨ρ, m⟩ hvmax ⟨ρ', m'⟩ hinterf
    have hvmax' := (M.mem_vmax_iff).mp hvmax
    have hi := (M.mem_interf_iff).mp hinterf
    dsimp only at hvmax' hi
    dsimp only [TS, viewSystem]
    rw [M.mem_vmax_iff]
    have hcheck : ∀ y v, ViewWriteInterf t y v m m' → m' ∈ M.vmax t a.toMemAct := by
      rintro y v ⟨hw, hv_other, hv_ty, _⟩
      have hx : ∀ x, m.view t x + 1 = (m.writes x).length →
          m'.view t x + 1 = (m'.writes x).length := by
        intro x hxm
        by_cases hxy : x = y
        · subst hxy; simp [hw, hv_ty]
        · rw [hv_other t x hxy, hw, Function.update_of_ne hxy]; exact hxm
      cases a with
      | fence => rw [Act.toMemAct_fence]; trivial
      | rd x _ _ => rw [Act.toMemAct_rd] at hvmax' ⊢; exact hx x hvmax'
      | rdRS x _ _ => rw [Act.toMemAct_rdRS] at hvmax' ⊢; exact hx x hvmax'
      | wr x _ => rw [Act.toMemAct_wr] at hvmax' ⊢; exact hx x hvmax'
      | wrWS x _ => rw [Act.toMemAct_wrWS] at hvmax' ⊢; exact hx x hvmax'
    cases b with
    | rd _ _ _ => rw [Act.toMemAct_rd] at hi; exact (hi : m = m') ▸ hvmax'
    | rdRS _ _ _ => rw [Act.toMemAct_rdRS] at hi; exact (hi : m = m') ▸ hvmax'
    | fence => rw [Act.toMemAct_fence] at hi; exact (hi : m = m') ▸ hvmax'
    | wr y v => rw [Act.toMemAct_wr] at hi; exact hcheck y v hi
    | wrWS y v => rw [Act.toMemAct_wrWS] at hi; exact hcheck y v hi
  · -- SV1
    rw [WeakMemoryTS.axiomSV1_iff]
    intro a b t t' hvar ⟨⟨ρ₁, m₁⟩, ⟨ρ₃, m₃⟩⟩ ⟨⟨ρ₂, m₂⟩, hinterf, htr⟩
    have hi := (M.mem_interf_iff).mp hinterf
    obtain ⟨hstep, _⟩ := (M.mem_trans_iff).mp htr
    dsimp only at hi hstep
    cases b with
    | rd _ _ _ =>
        rw [Act.toMemAct_rd] at hi
        have hm : m₂ = m₁ := hi.symm
        exact ⟨(a.updateReg ρ₁, m₃), (M.mem_trans_iff).mpr ⟨hm ▸ hstep, rfl⟩,
          (M.mem_interf_iff).mpr (by rw [Act.toMemAct_rd]; exact rfl)⟩
    | rdRS _ _ _ =>
        rw [Act.toMemAct_rdRS] at hi
        have hm : m₂ = m₁ := hi.symm
        exact ⟨(a.updateReg ρ₁, m₃), (M.mem_trans_iff).mpr ⟨hm ▸ hstep, rfl⟩,
          (M.mem_interf_iff).mpr (by rw [Act.toMemAct_rdRS]; exact rfl)⟩
    | fence =>
        rw [Act.toMemAct_fence] at hi
        have hm : m₂ = m₁ := hi.symm
        exact ⟨(a.updateReg ρ₁, m₃), (M.mem_trans_iff).mpr ⟨hm ▸ hstep, rfl⟩,
          (M.mem_interf_iff).mpr (by rw [Act.toMemAct_fence]; exact rfl)⟩
    | wr y v =>
        rw [Act.toMemAct_wr] at hi
        obtain ⟨m₂', h1, h2⟩ := view_sv1_wr v₀ (by simpa using hvar) hi hstep
        exact ⟨(a.updateReg ρ₁, m₂'), (M.mem_trans_iff).mpr ⟨h1, rfl⟩,
          (M.mem_interf_iff).mpr (by rw [Act.toMemAct_wr]; exact h2)⟩
    | wrWS y v =>
        rw [Act.toMemAct_wrWS] at hi
        obtain ⟨m₂', h1, h2⟩ := view_sv1_wr v₀ (by simpa using hvar) hi hstep
        exact ⟨(a.updateReg ρ₁, m₂'), (M.mem_trans_iff).mpr ⟨h1, rfl⟩,
          (M.mem_interf_iff).mpr (by rw [Act.toMemAct_wrWS]; exact h2)⟩
  · -- SV2
    rw [WeakMemoryTS.axiomSV2_iff]
    intro a b t t' hvar ⟨ρ, m⟩ hvmax ⟨ρ', m'⟩ hinterf
    have hvmax' := (M.mem_vmax_iff).mp hvmax
    have hi := (M.mem_interf_iff).mp hinterf
    dsimp only at hvmax' hi
    dsimp only [TS, viewSystem]
    rw [M.mem_vmax_iff]
    have hcheck : ∀ y v, b.var = some y → ViewWriteInterf t' y v m m' →
        m' ∈ M.vmax t a.toMemAct := by
      rintro y v hby ⟨hw, hv_other, _, _⟩
      have hx : ∀ x, x ≠ y → m.view t x + 1 = (m.writes x).length →
          m'.view t x + 1 = (m'.writes x).length := by
        intro x hxy hxm
        rw [hv_other t x hxy, hw, Function.update_of_ne hxy]; exact hxm
      cases a with
      | fence => rw [Act.toMemAct_fence]; trivial
      | rd x _ _ =>
          rw [Act.toMemAct_rd] at hvmax' ⊢
          exact hx x (fun h ↦ hvar (by simp [h, hby])) hvmax'
      | rdRS x _ _ =>
          rw [Act.toMemAct_rdRS] at hvmax' ⊢
          exact hx x (fun h ↦ hvar (by simp [h, hby])) hvmax'
      | wr x _ =>
          rw [Act.toMemAct_wr] at hvmax' ⊢
          exact hx x (fun h ↦ hvar (by simp [h, hby])) hvmax'
      | wrWS x _ =>
          rw [Act.toMemAct_wrWS] at hvmax' ⊢
          exact hx x (fun h ↦ hvar (by simp [h, hby])) hvmax'
    cases b with
    | rd _ _ _ => rw [Act.toMemAct_rd] at hi; exact (hi : m = m') ▸ hvmax'
    | rdRS _ _ _ => rw [Act.toMemAct_rdRS] at hi; exact (hi : m = m') ▸ hvmax'
    | fence => rw [Act.toMemAct_fence] at hi; exact (hi : m = m') ▸ hvmax'
    | wr y v => rw [Act.toMemAct_wr] at hi; exact hcheck y v (Act.var_wr y v) hi
    | wrWS y v => rw [Act.toMemAct_wrWS] at hi; exact hcheck y v (Act.var_wrWS y v) hi
  · -- RW1
    rw [WeakMemoryTS.axiomRW1_iff]
    intro t t' x a_r a_w ha_r ha_w hval ⟨⟨ρ₁, m₁⟩, ⟨ρ₃, m₃⟩⟩ ⟨⟨ρ₂, m₂⟩, hinterf, htr⟩
    have hi := (M.mem_interf_iff).mp hinterf
    obtain ⟨hstep, _⟩ := (M.mem_trans_iff).mp htr
    dsimp only at hi hstep
    have hr := Act.mem_RdOn_iff.mp ha_r
    have hw := Act.mem_WrOn_iff.mp ha_w
    have hcomm_rw1 : ∀ vw vr, vr ≠ vw → ViewWriteInterf t' x vw m₁ m₂ → ViewReadStep t x vr m₂ m₃ →
        ∃ m₂', ViewReadStep t x vr m₁ m₂' ∧ ViewWriteInterf t' x vw m₂' m₃ := by
      rintro vw vr hne ⟨hw12, hv12_other, hv12_tx, hv12_x⟩ ⟨hw23, i, hi, hle, hget, hv23⟩
      have hw2x : m₂.writes x = m₁.writes x ++ [vw] := by rw [hw12, Function.update_self]
      have hlen2 : (m₂.writes x).length = (m₁.writes x).length + 1 := by simp [hw2x]
      have hilt : i < (m₁.writes x).length := by
        have hle_len : i ≤ (m₁.writes x).length := by omega
        rcases Nat.lt_or_eq_of_le hle_len with hlt | rfl
        · exact hlt
        · exfalso
          have heq : (m₂.writes x)[(m₁.writes x).length]'hi = vw := by simp [hw2x]
          exact hne (hget.symm.trans heq)
      have hget1 : (m₁.writes x)[i]'hilt = vr := by
        have h1 : (m₁.writes x ++ [vw])[i]'(by simp; omega) = (m₁.writes x)[i]'hilt :=
          List.getElem_append_left hilt
        have h2 : (m₂.writes x)[i]'hi = (m₁.writes x ++ [vw])[i]'(by simp; omega) := by
          simp [hw2x]
        exact h1.symm.trans (h2.symm.trans hget)
      have htt' : t' ≠ t := by intro h; subst h; omega
      let m₂' := m₁.setView t x i hilt
      refine ⟨m₂', ⟨rfl, i, hilt, (hv12_x t).trans hle, hget1, rfl⟩,
        ⟨hw23.trans hw12, ?_, ?_, ?_⟩⟩
      · intro u z hz
        rw [hv23]
        by_cases hu : u = t
        · subst hu; simp [m₂', ViewMemState.setView, Function.update_of_ne hz, hv12_other u z hz]
        · simp [m₂', ViewMemState.setView, Function.update_of_ne hu, hv12_other u z hz]
      · rw [hv23, Function.update_of_ne htt']; exact hv12_tx
      · intro u
        rw [hv23]
        by_cases hu : u = t
        · subst hu; simp [m₂', ViewMemState.setView]
        · simp [m₂', ViewMemState.setView, Function.update_of_ne hu, hv12_x u]
    cases a_w with
    | wr xw vw =>
        have hxw : xw = x := Option.some.inj (by simpa using hw.2)
        subst hxw
        rw [Act.toMemAct_wr] at hi
        cases a_r with
        | rd xr rr vr =>
            have hxr : xr = xw := Option.some.inj (by simpa using hr.2)
            subst hxr
            rw [Act.toMemAct_rd] at hstep
            obtain ⟨m₂', h1, h2⟩ := hcomm_rw1 vw vr (fun h ↦ hval (by simp [h])) hi hstep
            exact ⟨(Function.update ρ₁ rr vr, m₂'),
              (M.mem_trans_iff).mpr ⟨by rw [Act.toMemAct_rd]; exact h1, by simp⟩,
              (M.mem_interf_iff).mpr (by rw [Act.toMemAct_wr]; exact h2)⟩
        | rdRS xr rr vr =>
            have hxr : xr = xw := Option.some.inj (by simpa using hr.2)
            subst hxr
            rw [Act.toMemAct_rdRS] at hstep
            obtain ⟨m₂', h1, h2⟩ := hcomm_rw1 vw vr (fun h ↦ hval (by simp [h])) hi hstep
            exact ⟨(Function.update ρ₁ rr vr, m₂'),
              (M.mem_trans_iff).mpr ⟨by rw [Act.toMemAct_rdRS]; exact h1, by simp⟩,
              (M.mem_interf_iff).mpr (by rw [Act.toMemAct_wr]; exact h2)⟩
        | wr _ _ => exact False.elim (Act.wr_not_mem_Rd _ _ hr.1)
        | wrWS _ _ => exact False.elim (Act.wrWS_not_mem_Rd _ _ hr.1)
        | fence => exact False.elim (Act.fence_not_mem_Rd hr.1)
    | wrWS xw vw =>
        have hxw : xw = x := Option.some.inj (by simpa using hw.2)
        subst hxw
        rw [Act.toMemAct_wrWS] at hi
        cases a_r with
        | rd xr rr vr =>
            have hxr : xr = xw := Option.some.inj (by simpa using hr.2)
            subst hxr
            rw [Act.toMemAct_rd] at hstep
            obtain ⟨m₂', h1, h2⟩ := hcomm_rw1 vw vr (fun h ↦ hval (by simp [h])) hi hstep
            exact ⟨(Function.update ρ₁ rr vr, m₂'),
              (M.mem_trans_iff).mpr ⟨by rw [Act.toMemAct_rd]; exact h1, by simp⟩,
              (M.mem_interf_iff).mpr (by rw [Act.toMemAct_wrWS]; exact h2)⟩
        | rdRS xr rr vr =>
            have hxr : xr = xw := Option.some.inj (by simpa using hr.2)
            subst hxr
            rw [Act.toMemAct_rdRS] at hstep
            obtain ⟨m₂', h1, h2⟩ := hcomm_rw1 vw vr (fun h ↦ hval (by simp [h])) hi hstep
            exact ⟨(Function.update ρ₁ rr vr, m₂'),
              (M.mem_trans_iff).mpr ⟨by rw [Act.toMemAct_rdRS]; exact h1, by simp⟩,
              (M.mem_interf_iff).mpr (by rw [Act.toMemAct_wrWS]; exact h2)⟩
        | wr _ _ => exact False.elim (Act.wr_not_mem_Rd _ _ hr.1)
        | wrWS _ _ => exact False.elim (Act.wrWS_not_mem_Rd _ _ hr.1)
        | fence => exact False.elim (Act.fence_not_mem_Rd hr.1)
    | rd _ _ _ => exact False.elim (Act.rd_not_mem_Wr _ _ _ hw.1)
    | rdRS _ _ _ => exact False.elim (Act.rdRS_not_mem_Wr _ _ _ hw.1)
    | fence => exact False.elim (Act.fence_not_mem_Wr hw.1)
  · -- RW2
    rw [WeakMemoryTS.axiomRW2_iff]
    intro a t t' x a_r _ ha_r ⟨⟨ρ₁, m₁⟩, ⟨ρ₃, m₃⟩⟩ ⟨⟨ρ₂, m₂⟩, hinterf, htr⟩
    have hi := (M.mem_interf_iff).mp hinterf
    obtain ⟨hstep, _⟩ := (M.mem_trans_iff).mp htr
    dsimp only at hi hstep
    have hr := (Act.mem_RdOn_iff.mp ha_r).1
    cases a_r with
    | rd _ _ _ =>
        rw [Act.toMemAct_rd] at hi
        have hm : m₂ = m₁ := hi.symm
        exact ⟨(a.updateReg ρ₁, m₃), (M.mem_trans_iff).mpr ⟨hm ▸ hstep, rfl⟩,
          (M.mem_interf_iff).mpr (by rw [Act.toMemAct_rd]; exact rfl)⟩
    | rdRS _ _ _ =>
        rw [Act.toMemAct_rdRS] at hi
        have hm : m₂ = m₁ := hi.symm
        exact ⟨(a.updateReg ρ₁, m₃), (M.mem_trans_iff).mpr ⟨hm ▸ hstep, rfl⟩,
          (M.mem_interf_iff).mpr (by rw [Act.toMemAct_rdRS]; exact rfl)⟩
    | wr _ _ => exact False.elim (Act.wr_not_mem_Rd _ _ hr)
    | wrWS _ _ => exact False.elim (Act.wrWS_not_mem_Rd _ _ hr)
    | fence => exact False.elim (Act.fence_not_mem_Rd hr)
  · -- RW3
    rw [WeakMemoryTS.axiomRW3_iff]
    intro a t t' x a_r _ ha_r ⟨ρ, m⟩ hvmax ⟨ρ', m'⟩ hinterf
    have hi := (M.mem_interf_iff).mp hinterf
    have hvmax' := (M.mem_vmax_iff).mp hvmax
    dsimp only at hi hvmax'
    have hr := (Act.mem_RdOn_iff.mp ha_r).1
    dsimp only [TS, viewSystem]
    rw [M.mem_vmax_iff]
    cases a_r with
    | rd _ _ _ => rw [Act.toMemAct_rd] at hi; exact (hi : m = m') ▸ hvmax'
    | rdRS _ _ _ => rw [Act.toMemAct_rdRS] at hi; exact (hi : m = m') ▸ hvmax'
    | wr _ _ => exact False.elim (Act.wr_not_mem_Rd _ _ hr)
    | wrWS _ _ => exact False.elim (Act.wrWS_not_mem_Rd _ _ hr)
    | fence => exact False.elim (Act.fence_not_mem_Rd hr)
  · -- RW4
    rw [WeakMemoryTS.axiomRW4_iff]
    intro x t ⟨ρ, m⟩ _
    obtain ⟨r₀⟩ := ‹Nonempty VarL›
    let i := m.view t x
    have hi : i < (m.writes x).length := m.view_lt t x
    let v := (m.writes x)[i]'hi
    refine SetRel.mem_dom.mpr ⟨(Function.update ρ r₀ v, m.setView t x i hi), ?_⟩
    exact TS.mem_transSet_iff.mpr
      ⟨.rd x r₀ v, Act.mem_RdOn_iff.mpr ⟨Act.rd_mem_Rd x r₀ v, Act.var_rd x r₀ v⟩,
        (M.mem_trans_iff).mpr
          ⟨by rw [Act.toMemAct_rd]; exact ⟨rfl, i, hi, le_rfl, rfl, rfl⟩, by simp⟩⟩
  · -- RW5
    rw [WeakMemoryTS.axiomRW5_iff]
    intro x t a_w v ha_w ⟨ρ, m⟩ _ ⟨ρ', m'⟩ htr
    obtain ⟨r₀⟩ := ‹Nonempty VarL›
    obtain ⟨hstep, _⟩ := (M.mem_trans_iff).mp htr
    dsimp only at hstep
    have hw := Act.mem_WrOnVal_iff.mp ha_w
    have hready : ∃ hi : m'.view t x < (m'.writes x).length, (m'.writes x)[m'.view t x]'hi = v := by
      cases a_w with
      | wr xw vw =>
          have h1 : xw = x := Option.some.inj (by simpa using hw.2.2)
          have h2 : vw = v := Option.some.inj (by simpa using hw.2.1)
          subst h1 h2
          rw [Act.toMemAct_wr] at hstep
          have hs : ViewWriteStep t xw vw m m' := hstep
          rcases hs with ⟨hw', hv'⟩
          refine ⟨m'.view_lt t xw, ?_⟩
          have hwx : m'.writes xw = m.writes xw ++ [vw] := by rw [hw', Function.update_self]
          have hvx : m'.view t xw = (m.writes xw).length := by simp [hv']
          simp [hwx, hvx]
      | wrWS xw vw =>
          have h1 : xw = x := Option.some.inj (by simpa using hw.2.2)
          have h2 : vw = v := Option.some.inj (by simpa using hw.2.1)
          subst h1 h2
          rw [Act.toMemAct_wrWS] at hstep
          have hs : ViewWriteSyncStep t xw vw m m' := hstep
          rcases hs with ⟨hw', hv'⟩
          refine ⟨m'.view_lt t xw, ?_⟩
          have hwx : m'.writes xw = m.writes xw ++ [vw] := by rw [hw', Function.update_self]
          have hvx : m'.view t xw = (m.writes xw).length := by simp [hv' t xw]
          simp [hwx, hvx]
      | rd _ _ _ => simp at hw
      | rdRS _ _ _ => simp at hw
      | fence => simp at hw
    obtain ⟨hi, hget⟩ := hready
    refine SetRel.mem_dom.mpr
      ⟨(Function.update ρ' r₀ v, m'.setView t x (m'.view t x) hi), ?_⟩
    exact TS.mem_transSet_iff.mpr
      ⟨.rd x r₀ v, Act.rd_mem_RdOnVal x r₀ v,
        (M.mem_trans_iff).mpr
          ⟨by rw [Act.toMemAct_rd]; exact ⟨rfl, m'.view t x, hi, le_rfl, hget, rfl⟩, by simp⟩⟩
  · -- RW6
    rw [WeakMemoryTS.axiomRW6_iff]
    intro x t ⟨ρ, m⟩ hmv
    have hmax : m.view t x + 1 = (m.writes x).length := by
      have h := (M.mem_vmax_iff).mp ((TS.mem_maxView_iff.mp hmv) (.wr x v₀) (Act.wr_mem_ActOn x v₀))
      rw [Act.toMemAct_wr] at h
      exact h
    exact Set.mem_iUnion.mpr ⟨(m.writes x)[m.view t x]'(m.view_lt t x),
      viewSystem_mem_definiteVal_of_maxView v₀ hmax rfl⟩
  · -- RW7
    rw [WeakMemoryTS.axiomRW7_iff]
    intro x a_w a_r a t t' ha_w ha_r ha hval htt' ⟨ρ, m⟩ ⟨_, hdis⟩
      ⟨ρ', m'⟩ htr_w ⟨ρ'', m''⟩ htr_r
    obtain ⟨hstep_w, _⟩ := (M.mem_trans_iff).mp htr_w
    obtain ⟨hstep_r, _⟩ := (M.mem_trans_iff).mp htr_r
    dsimp only at hstep_w hstep_r
    have hw := Act.mem_WrOn_iff.mp ha_w
    have hr := Act.mem_RdOn_iff.mp ha_r
    have hax : a.var = some x := Act.mem_ActOn.mp ha
    have hmax_check : ∀ v,
        (m'.writes = Function.update m.writes x (m.writes x ++ [v]) ∧
         m.view t' x ≤ m'.view t' x) →
        ViewReadStep t' x v m' m'' →
        (∀ i (hi : i < (m.writes x).length), m.view t' x ≤ i → (m.writes x)[i]'hi ≠ v) →
        m''.view t' x + 1 = (m''.writes x).length := by
      rintro v ⟨hw', hv_le⟩ ⟨hw'', i, hi, hle, hget, hv''⟩ hno_old
      have hw'x : m'.writes x = m.writes x ++ [v] := by rw [hw', Function.update_self]
      have hlen' : (m'.writes x).length = (m.writes x).length + 1 := by simp [hw'x]
      have hieq : i = (m.writes x).length := by
        have hle_len : i ≤ (m.writes x).length := by omega
        rcases Nat.lt_or_eq_of_le hle_len with hlt | rfl
        · exfalso
          have h1 : (m.writes x ++ [v])[i]'(by simp; omega) = (m.writes x)[i]'hlt :=
            List.getElem_append_left hlt
          have h2 : (m'.writes x)[i]'hi = (m.writes x ++ [v])[i]'(by simp; omega) := by
            simp [hw'x]
          exact hno_old i hlt (hv_le.trans hle) (h1.symm.trans (h2.symm.trans hget))
        · rfl
      rw [hv'', hw'', hlen', hieq]
      simp
    have hfinal : m''.view t' x + 1 = (m''.writes x).length → (ρ'', m'') ∈ TS.vmax t' a := by
      intro h
      dsimp only [TS, viewSystem]
      rw [M.mem_vmax_iff]
      cases a with
      | rd xa _ _ =>
          have hxa : xa = x := Option.some.inj (by simpa using hax)
          subst hxa; rw [Act.toMemAct_rd]; exact h
      | rdRS xa _ _ =>
          have hxa : xa = x := Option.some.inj (by simpa using hax)
          subst hxa; rw [Act.toMemAct_rdRS]; exact h
      | wr xa _ =>
          have hxa : xa = x := Option.some.inj (by simpa using hax)
          subst hxa; rw [Act.toMemAct_wr]; exact h
      | wrWS xa _ =>
          have hxa : xa = x := Option.some.inj (by simpa using hax)
          subst hxa; rw [Act.toMemAct_wrWS]; exact h
      | fence => simp at hax
    apply hfinal
    cases a_w with
    | wr xw vw =>
        have hxw : xw = x := Option.some.inj (by simpa using hw.2)
        subst hxw
        rw [Act.toMemAct_wr] at hstep_w
        have hsw : ViewWriteStep t xw vw m m' := hstep_w
        rcases hsw with ⟨hw', hv'⟩
        have hv_le : m.view t' xw ≤ m'.view t' xw := by rw [hv', Function.update_of_ne htt'.symm]
        cases a_r with
        | rd xr rr vr =>
            have hxr : xr = xw := Option.some.inj (by simpa using hr.2)
            have hvr : vr = vw := (Option.some.inj (by simpa using hval)).symm
            subst hxr hvr
            rw [Act.toMemAct_rd] at hstep_r
            exact hmax_check vr ⟨hw', hv_le⟩ hstep_r fun i hi hle hget ↦
              (mem_dis_iff.mp hdis (σ' := (Function.update ρ rr vr, m.setView t' xr i hi)))
                ((M.mem_trans_iff).mpr
                  ⟨by rw [Act.toMemAct_rd]; exact ⟨rfl, i, hi, hle, hget, rfl⟩,
                    by simp [Act.updateReg_rd]⟩)
        | rdRS xr rr vr =>
            have hxr : xr = xw := Option.some.inj (by simpa using hr.2)
            have hvr : vr = vw := (Option.some.inj (by simpa using hval)).symm
            subst hxr hvr
            rw [Act.toMemAct_rdRS] at hstep_r
            exact hmax_check vr ⟨hw', hv_le⟩ hstep_r fun i hi hle hget ↦
              (mem_dis_iff.mp hdis (σ' := (Function.update ρ rr vr, m.setView t' xr i hi)))
                ((M.mem_trans_iff).mpr
                  ⟨by rw [Act.toMemAct_rdRS]; exact ⟨rfl, i, hi, hle, hget, rfl⟩,
                    by simp [Act.updateReg_rdRS]⟩)
        | wr _ _ => exact False.elim (Act.wr_not_mem_Rd _ _ hr.1)
        | wrWS _ _ => exact False.elim (Act.wrWS_not_mem_Rd _ _ hr.1)
        | fence => exact False.elim (Act.fence_not_mem_Rd hr.1)
    | wrWS xw vw =>
        have hxw : xw = x := Option.some.inj (by simpa using hw.2)
        subst hxw
        rw [Act.toMemAct_wrWS] at hstep_w
        have hsw : ViewWriteSyncStep t xw vw m m' := hstep_w
        rcases hsw with ⟨hw', hv'⟩
        have hv_le : m.view t' xw ≤ m'.view t' xw := by
          rw [hv' t' xw]; simp [htt'.symm]
        cases a_r with
        | rd xr rr vr =>
            have hxr : xr = xw := Option.some.inj (by simpa using hr.2)
            have hvr : vr = vw := (Option.some.inj (by simpa using hval)).symm
            subst hxr hvr
            rw [Act.toMemAct_rd] at hstep_r
            exact hmax_check vr ⟨hw', hv_le⟩ hstep_r fun i hi hle hget ↦
              (mem_dis_iff.mp hdis (σ' := (Function.update ρ rr vr, m.setView t' xr i hi)))
                ((M.mem_trans_iff).mpr
                  ⟨by rw [Act.toMemAct_rd]; exact ⟨rfl, i, hi, hle, hget, rfl⟩,
                    by simp [Act.updateReg_rd]⟩)
        | rdRS xr rr vr =>
            have hxr : xr = xw := Option.some.inj (by simpa using hr.2)
            have hvr : vr = vw := (Option.some.inj (by simpa using hval)).symm
            subst hxr hvr
            rw [Act.toMemAct_rdRS] at hstep_r
            exact hmax_check vr ⟨hw', hv_le⟩ hstep_r fun i hi hle hget ↦
              (mem_dis_iff.mp hdis (σ' := (Function.update ρ rr vr, m.setView t' xr i hi)))
                ((M.mem_trans_iff).mpr
                  ⟨by rw [Act.toMemAct_rdRS]; exact ⟨rfl, i, hi, hle, hget, rfl⟩,
                    by simp [Act.updateReg_rdRS]⟩)
        | wr _ _ => exact False.elim (Act.wr_not_mem_Rd _ _ hr.1)
        | wrWS _ _ => exact False.elim (Act.wrWS_not_mem_Rd _ _ hr.1)
        | fence => exact False.elim (Act.fence_not_mem_Rd hr.1)
    | rd _ _ _ => exact False.elim (Act.rd_not_mem_Wr _ _ _ hw.1)
    | rdRS _ _ _ => exact False.elim (Act.rdRS_not_mem_Wr _ _ _ hw.1)
    | fence => exact False.elim (Act.fence_not_mem_Wr hw.1)
  · -- FNC
    rw [WeakMemoryTS.axiomFNC_iff]
    intro a t t' ⟨ρ, m⟩ hvmax ⟨ρ', m'⟩ htr
    have hvmax' := (M.mem_vmax_iff).mp hvmax
    obtain ⟨hstep, _⟩ := (M.mem_trans_iff).mp htr
    dsimp only at hvmax' hstep
    rw [Act.toMemAct_fence] at hstep
    have hs : ViewFenceStep t m m' := hstep
    rcases hs with ⟨hw, hv'⟩
    dsimp only [TS, viewSystem]
    rw [M.mem_vmax_iff]
    have hcheck : ∀ x, m.view t x + 1 = (m.writes x).length →
        m'.view t' x + 1 = (m'.writes x).length := by
      intro x hx
      have hlt := m'.view_lt t' x
      have hge : m.view t x ≤ m'.view t' x := by rw [hv' t' x]; exact le_max_right _ _
      rw [hw] at hlt ⊢
      omega
    cases a with
    | fence => rw [Act.toMemAct_fence]; trivial
    | rd x _ _ => rw [Act.toMemAct_rd] at hvmax' ⊢; exact hcheck x hvmax'
    | rdRS x _ _ => rw [Act.toMemAct_rdRS] at hvmax' ⊢; exact hcheck x hvmax'
    | wr x _ => rw [Act.toMemAct_wr] at hvmax' ⊢; exact hcheck x hvmax'
    | wrWS x _ => rw [Act.toMemAct_wrWS] at hvmax' ⊢; exact hcheck x hvmax'
  · -- MP
    rw [WeakMemoryTS.axiomMP_iff]
    intro a_w a_r b t t' hsync hvar _ hbvar _ ⟨ρ, m⟩ ⟨hvmax_b, _⟩
      ⟨ρ', m'⟩ htr_w ⟨ρ'', m''⟩ htr_r
    have hvmax_b' := (M.mem_vmax_iff).mp hvmax_b
    obtain ⟨hstep_w, _⟩ := (M.mem_trans_iff).mp htr_w
    obtain ⟨hstep_r, _⟩ := (M.mem_trans_iff).mp htr_r
    dsimp only at hvmax_b' hstep_w hstep_r
    rcases Act.isSyncPair_iff.mp hsync with ⟨⟨x, v, rfl⟩, ⟨xr, rr, vr, rfl⟩⟩
    have hxr : x = xr := Option.some.inj (by simpa using hvar)
    subst hxr
    rw [Act.toMemAct_wrWS] at hstep_w
    rw [Act.toMemAct_rdRS] at hstep_r
    have hsw : ViewWriteSyncStep t x v m m' := hstep_w
    have hsr : ViewReadStep t' x vr m' m'' := hstep_r
    rcases hsw with ⟨hw', hv'⟩
    rcases hsr with ⟨hw'', _, _, _, _, hv''⟩
    dsimp only [TS, viewSystem]
    rw [M.mem_vmax_iff]
    have hcheck : ∀ y, y ≠ x → m.view t y + 1 = (m.writes y).length →
        m''.view t' y + 1 = (m''.writes y).length := by
      intro y hyx hy
      have hlt'' := m''.view_lt t' y
      have hwy : m''.writes y = m.writes y := by
        rw [hw'', hw', Function.update_of_ne hyx]
      have hvy'' : m''.view t' y = m'.view t' y := by
        rw [hv'', Function.update_self, Function.update_of_ne hyx]
      have hge : m.view t y ≤ m'.view t' y := by
        rw [hv' t' y]; simp only [hyx, ↓reduceIte]; exact le_max_right _ _
      rw [hwy] at hlt'' ⊢
      rw [hvy''] at hlt'' ⊢
      omega
    cases b with
    | fence => rw [Act.toMemAct_fence]; trivial
    | rd y _ _ =>
        rw [Act.toMemAct_rd] at hvmax_b' ⊢
        exact hcheck y (fun h ↦ hbvar (by simp [h])) hvmax_b'
    | rdRS y _ _ =>
        rw [Act.toMemAct_rdRS] at hvmax_b' ⊢
        exact hcheck y (fun h ↦ hbvar (by simp [h])) hvmax_b'
    | wr y _ =>
        rw [Act.toMemAct_wr] at hvmax_b' ⊢
        exact hcheck y (fun h ↦ hbvar (by simp [h])) hvmax_b'
    | wrWS y _ =>
        rw [Act.toMemAct_wrWS] at hvmax_b' ⊢
        exact hcheck y (fun h ↦ hbvar (by simp [h])) hvmax_b'

/-- Non-SC weak-memory witness on `viewSystem` (matching Section 3.1 Examples): after Thread 1
writes `x := 1` from the initial state, the resulting state `σ₁` satisfies:
1. `[x = 1]_1` (Thread 1 is view-maximal on `x` and definitely reads `1`),
2. `σ₁ ∉ x_{↑2}` (Thread 2 is NOT view-maximal on `x`, so `vmax ≠ Set.univ`),
3. Thread 2 can simultaneously read BOTH `0` and `1` for `x`, and
4. Advancing Thread 2's view is a genuine non-identity `β`-step (`β ≠ SetRel.id`). -/
theorem viewSystem_nontrivial_weak_state :
    let TS := viewSystem (Tid := Fin 3) (VarG := Fin 2) (VarL := Fin 3) (0 : ℕ)
    ∃ σ₁ σ₂,
      σ₁ ∈ TS.maxVal 0 1 wrcT1 ∧
      σ₁ ∉ TS.maxView 0 wrcT2 ∧
      (∃ σr₀, (σ₁, σr₀) ∈ TS.trans wrcT2 (.rd 0 0 0)) ∧
      (∃ σr₁, (σ₁, σr₁) ∈ TS.trans wrcT2 (.rd 0 0 1)) ∧
      (σ₁, σ₂) ∈ TS.beta ∧ σ₁ ≠ σ₂ := by
  intro TS
  let M := viewMemoryModel (Tid := Fin 3) (VarG := Fin 2) (0 : ℕ)
  let m₀ : ViewMemState (Fin 3) (Fin 2) ℕ := ViewMemState.init 0
  let m₁ : ViewMemState (Fin 3) (Fin 2) ℕ := m₀.appendWrite wrcT1 0 1
  let m₂ : ViewMemState (Fin 3) (Fin 2) ℕ := m₁.setView wrcT2 0 1 (by
    simp [m₁, m₀, ViewMemState.appendWrite, ViewMemState.init])
  let ρ₀ : Fin 3 → ℕ := fun _ ↦ 0
  have hm1_v2 : m₁.view wrcT2 0 = 0 := by
    simp [m₁, m₀, ViewMemState.appendWrite, ViewMemState.init]
  refine ⟨(ρ₀, m₁), (ρ₀, m₂), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `[x = 1]_1`
    refine viewSystem_mem_maxVal_of_maxView 0
      (by simp [m₁, m₀, ViewMemState.appendWrite, ViewMemState.init]) ?_
    simp [m₁, m₀, ViewMemState.appendWrite, ViewMemState.init]
  · -- `σ₁ ∉ x_{↑2}`
    intro hmv
    have h := (M.mem_vmax_iff).mp ((TS.mem_maxView_iff.mp hmv) (.wr 0 0) (Act.wr_mem_ActOn 0 0))
    rw [Act.toMemAct_wr] at h
    change m₁.view wrcT2 0 + 1 = (m₁.writes 0).length at h
    rw [hm1_v2] at h
    simp [m₁, m₀, ViewMemState.appendWrite, ViewMemState.init] at h
  · -- Thread 2 can read `0`
    refine ⟨(Function.update ρ₀ 0 0, m₁.setView wrcT2 0 0 (by
      simp [m₁, m₀, ViewMemState.appendWrite, ViewMemState.init])),
      (M.mem_trans_iff).mpr ⟨by
        rw [Act.toMemAct_rd]
        exact ⟨rfl, 0,
          by simp [m₁, m₀, ViewMemState.appendWrite, ViewMemState.init],
          by simp [hm1_v2],
          by simp [m₁, m₀, ViewMemState.appendWrite, ViewMemState.init], rfl⟩,
        by simp⟩⟩
  · -- Thread 2 can also read `1`
    refine ⟨(Function.update ρ₀ 0 1, m₂),
      (M.mem_trans_iff).mpr ⟨by
        rw [Act.toMemAct_rd]
        exact ⟨rfl, 1,
          by simp [m₁, m₀, ViewMemState.appendWrite, ViewMemState.init],
          by simp [hm1_v2],
          by simp [m₁, m₀, ViewMemState.appendWrite, ViewMemState.init], rfl⟩,
        by simp⟩⟩
  · -- `(σ₁, σ₂) ∈ β`
    refine viewAdvance_subset_beta 0 ⟨rfl, fun u z ↦ ?_⟩
    by_cases hu : u = wrcT2
    · subst hu
      by_cases hz : z = 0
      · subst hz
        rw [hm1_v2]
        simp [m₂, ViewMemState.setView]
      · simp [m₂, ViewMemState.setView, Function.update_of_ne hz]
    · simp [m₂, ViewMemState.setView, Function.update_of_ne hu]
  · -- `σ₁ ≠ σ₂`
    intro heq
    have hv := congrArg (fun σ ↦ σ.2.view wrcT2 0) heq
    rw [hm1_v2] at hv
    simp [m₂, ViewMemState.setView] at hv

/-- Joint non-vacuity witness on the non-SC view-based weak memory model: the initial state
satisfies `wrcPre` and the WRC proof outline is valid on `viewSystem`. -/
theorem viewSystem_wrc_valid_and_inhabited :
    let TS := viewSystem (Tid := Fin 3) (VarG := Fin 2) (VarL := Fin 3) (0 : ℕ)
    TS.ValidProofOutline (wrcOutline TS 0 1 0 1 2 0 1) ∧
    ((fun _ ↦ (0 : ℕ)), ViewMemState.init 0) ∈ wrcPre TS 0 1 0 1 0 := by
  intro TS
  obtain ⟨_, hC2, hC3, hC4, hSV1, hSV2, _, hRW2, hRW3, _, hRW5, hRW6, hRW7, _, hMP⟩ :=
    viewSystem_all_axioms (Tid := Fin 3) (VarG := Fin 2) (VarL := Fin 3) (0 : ℕ)
  refine ⟨wrc_proofOutline_valid TS 0 1 0 1 2 0 1 (viewSystem_hasLocalSemantics 0)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    hC2 hC3 hC4 hSV1 hSV2 hRW2 hRW3 hRW5 hRW6 hRW7 hMP, ?_⟩
  rw [mem_wrcPre_iff]
  have hzero : ∀ (x : Fin 2) (t : Fin 3),
      ((fun _ : Fin 3 ↦ (0 : ℕ)), ViewMemState.init (Tid := Fin 3) (VarG := Fin 2) 0) ∈
        TS.maxVal x 0 t :=
    fun x t ↦ viewSystem_mem_maxVal_of_maxView 0
      (by simp [ViewMemState.init]) (by simp [ViewMemState.init])
  exact ⟨hzero 0 wrcT1, hzero 0 wrcT2, hzero 1 wrcT3,
    by simp [TS, viewSystem], by simp [TS, viewSystem]⟩

end ViewModel

end Papers.arxiv_2309_01433
