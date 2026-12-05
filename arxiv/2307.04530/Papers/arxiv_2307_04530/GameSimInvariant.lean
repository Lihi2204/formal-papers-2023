module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolay Vereshchagin, "On information
   content in certain objects", arXiv:2307.04530 (v1), https://arxiv.org/abs/2307.04530v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_04530.GameSimGlobal

/-!
# Per-Game Simulation Invariant and Basic Step Lemmas

This module defines the per-game inductive invariant `SimGameInvData` relating `simGameAt` to
ghost counters `SimGhost` and Alice word lists, and establishes its initialization, monotonicity
with respect to emitted pairs, coordinate/budget bounds, and word-insertion preservation (`addYWord`
and `addXWord`).
-/

public section

namespace Papers.arxiv_2307_04530
open Computability PaperLib.Computability

/-! ## Helper List & Sublist Lemmas -/

theorem mem_take_of_lt {α : Type*} {l : List α} {i n : ℕ} (hin : i < n)
    (hi : i < l.length) (d : α) :
    l.getD i d ∈ l.take n := by
  have heq : l.getD i d = l[i] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  rw [heq, List.mem_iff_getElem]
  exact ⟨i, by rw [List.length_take]; omega, List.getElem_take⟩

private theorem nodup_append_of_disjoint {α : Type*} {l₁ l₂ : List α}
    (h₁ : l₁.Nodup) (h₂ : l₂.Nodup) (hdisj : ∀ x ∈ l₁, x ∉ l₂) :
    (l₁ ++ l₂).Nodup :=
  List.nodup_append.mpr ⟨h₁, h₂, fun x hx₁ _ hx₂ hxy ↦ hdisj x hx₁ (hxy ▸ hx₂)⟩

theorem length_of_mem_freeProgs_take {e m i : ℕ} {p : List Bool}
    (hp : p ∈ (freeProgs e m).take i) : p.length = m :=
  (mem_freeProgs.mp (List.mem_of_mem_take hp)).1

theorem not_prefix_of_mem_freeProgs_take {e m i : ℕ} {p : List Bool}
    (hp : p ∈ (freeProgs e m).take i) : ¬ List.replicate e false <+: p :=
  (mem_freeProgs.mp (List.mem_of_mem_take hp)).2

theorem idxOf_lt_of_mem_take {α : Type*} [DecidableEq α] {l : List α} {n : ℕ} {x : α}
    (hnodup : l.Nodup) (hx : x ∈ l.take n) : l.idxOf x < n := by
  have h1 : (l.take n).idxOf x < (l.take n).length := List.idxOf_lt_length_of_mem hx
  have h2 : (l.take n).idxOf x < n := lt_of_lt_of_le h1 (List.length_take_le n l)
  have hlt_l : (l.take n).idxOf x < l.length := by
    have : (l.take n).length ≤ l.length := List.length_take_le' n l
    omega
  have hget : (l.take n)[(l.take n).idxOf x] = x := List.getElem_idxOf h1
  rw [List.getElem_take] at hget
  have hidx_eq : l.idxOf x = (l.take n).idxOf x := by
    conv_lhs => rw [← hget]
    exact hnodup.idxOf_getElem ((l.take n).idxOf x) hlt_l
  rw [hidx_eq]
  exact h2

private lemma dedupCells_eq (l : List (ℕ × ℕ)) :
    dedupCells l = l.foldr (fun c acc ↦ if c ∈ acc then acc else c :: acc) [] := rfl

private lemma nodup_dedupAux (l : List (ℕ × ℕ)) :
    (l.foldr (fun c acc ↦ if c ∈ acc then acc else c :: acc) []).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    dsimp [List.foldr]
    split_ifs with h
    · exact ih
    · exact List.nodup_cons.mpr ⟨h, ih⟩

theorem nodup_dedupCells (l : List (ℕ × ℕ)) : (dedupCells l).Nodup := by
  rw [dedupCells_eq]
  exact nodup_dedupAux l

/-! ## Per-Game Simulation Invariant -/

/-- Per-game invariant relating game `k` at step `t` to its ghost counters and Alice word lists. -/
structure SimGameInvData (reg : SimRegime) (cW cT : Nat.Partrec.Code) (k t : ℕ)
    (g : SimGameData) (gh : SimGhost) (aliceX aliceY : List (List Bool))
    (emitU emitV : List (List Bool × List Bool)) : Prop where
  hxPos_eq :
    g.xPos = gh.aliceRight + gh.bobHoriz + (if reg.useDiag g.c then gh.bobVert else 0)
  hyPos_eq : g.yPos = gh.aliceUp + gh.bobVert
  haliceX_nodup : aliceX.Nodup
  haliceY_nodup : aliceY.Nodup
  haliceX_sub_xWords : ∀ w ∈ aliceX, w ∈ g.xWords
  haliceY_sub_yWords : ∀ w ∈ aliceY, w ∈ g.yWords
  hxWords_nodup : g.xWords.Nodup
  hyWords_nodup : g.yWords.Nodup
  hxWords_len_le :
    g.xWords.length ≤ aliceX.length + gh.bobHoriz + (if reg.useDiag g.c then gh.bobVert else 0)
  hyWords_len_le : g.yWords.length ≤ aliceY.length + gh.bobVert
  haliceX_sub :
    ∀ w ∈ aliceX,
      w ∈ aliceCWWords cW (if reg.isTransp g.c then g.n - reg.e else g.n + g.c - reg.e) t ∨
      w ∈ aliceEmitWords (if reg.isTransp g.c ∨ reg.sameMachine then emitU else emitV) g.n
  haliceY_sub :
    ∀ w ∈ aliceY,
      w ∈ aliceCWWords cW (g.n - reg.e) t ∨ w ∈ aliceEmitWords emitU g.n
  hx_axis :
    if reg.xIsH g.c then
      (∀ w ∈ g.xWords, w.length = g.n + g.c) ∧
      (∀ idx < g.xPos, (wordsOfLength (g.n + g.c)).getD idx [] ∈ g.xWords) ∧
      gh.aliceRight ≤ aliceX.length
    else
      g.xWords.length = g.xPos ∧ gh.aliceRight = aliceX.length
  hy_axis :
    if reg.yIsH g.c then
      (∀ w ∈ g.yWords, w.length = g.n) ∧
      (∀ idx < g.yPos, (wordsOfLength g.n).getD idx [] ∈ g.yWords) ∧
      gh.aliceUp ≤ aliceY.length
    else
      g.yWords.length = g.yPos ∧ gh.aliceUp = aliceY.length
  htransp_xy : reg.isTransp g.c = true → ∀ w ∈ g.xWords, w.length = g.n → w ∈ g.yWords
  hredProgs_nodup : g.redProgs.Nodup
  hredProgs_sub : ∀ q ∈ g.redProgs, q ∈ progsLengthLt g.s
  hredCells_sub :
    ∀ cell ∈ g.redCells, ∃ q ∈ g.redProgs, cell ∈ collectReds reg cT g.n g.c t q
  hredCells_len : (dedupCells g.redCells).length ≤ g.redProgs.length * 2 ^ (g.n + g.c)
  hanchor :
    let f := reg.fOf g.c
    let useDiag := reg.useDiag g.c
    let Δ := Nat.sqrt ((2 ^ (g.n + g.c)) * (2 ^ g.s) / f) + 1
    match g.anchor with
    | none =>
      gh.bobVert = 0 ∧ gh.bobHoriz = 0 ∧ g.redProgs = [] ∧ g.redCells = []
    | some (ax, ay) =>
      0 < g.redProgs.length ∧
      ax ≤ g.xPos ∧
      g.curJ < Δ ∧
      (∀ j' < Δ,
        staircaseRedCount g.redCells ax ay f g.curJ ≤
          staircaseRedCount g.redCells ax ay f j') ∧
      gh.bobHoriz + stairPotH f g.xPos g.yPos ax ay g.curJ ≤
        (g.redProgs.length - 1) * ((2 ^ (g.n + g.c)) * (2 ^ g.s) / Δ) +
          redCountBelow (dedupCells g.redCells) ax ay f g.curJ (g.xPos - ax) +
          gh.aliceUp * f ∧
      gh.prevBobVert ≤ gh.bobVert ∧
      gh.prevBobHoriz ≤ gh.bobHoriz ∧
      gh.prevAliceRight ≤ gh.aliceRight ∧
      gh.prevBobVert ≤
        ((if useDiag then 2 else 1) * (gh.prevBobHoriz + gh.prevAliceRight)) / f +
          (if useDiag then 2 else 1) * ((g.redProgs.length - 1) * (Δ - 1)) ∧
      ay ≤ gh.prevBobVert + gh.aliceUp ∧
      ax = gh.prevBobHoriz + gh.prevAliceRight + (if useDiag then gh.prevBobVert else 0) ∧
      gh.bobVert - gh.prevBobVert ≤ (g.xPos - ax) / f + g.curJ
  hused_le :
    if reg.isTransp g.c then
      g.usedX + g.usedY ≤ gh.bobHoriz + gh.bobVert
    else
      g.usedY ≤ gh.bobVert ∧ g.usedX ≤ gh.bobHoriz + (if reg.useDiag g.c then gh.bobVert else 0)
  hbobVert_le : gh.bobVert ≤ simKv reg k
  hbobHoriz_le : gh.bobHoriz ≤ simKh reg k
  haliceUp_le : gh.aliceUp ≤ simMv reg k
  haliceRight_le : gh.aliceRight ≤ simMh reg k

/-! ## Cardinality, Monotonicity, and Budget Lemmas -/

private lemma aliceX_length_le_of_sub {reg : SimRegime} {cW : Nat.Partrec.Code}
    {t : ℕ} {g : SimGameData} {emitU emitV : List (List Bool × List Bool)}
    {aliceX : List (List Bool)}
    (hnodup : aliceX.Nodup)
    (hsub : ∀ w ∈ aliceX,
      w ∈ aliceCWWords cW (if reg.isTransp g.c then g.n - reg.e else g.n + g.c - reg.e) t ∨
      w ∈ aliceEmitWords (if reg.isTransp g.c ∨ reg.sameMachine then emitU else emitV) g.n)
    (hemitU : (emitU.map Prod.fst).Nodup) (hemitV : (emitV.map Prod.fst).Nodup) :
    aliceX.length ≤
      (2 ^ (if reg.isTransp g.c then g.n - reg.e else g.n + g.c - reg.e) - 1) +
        (2 ^ (g.n - 7) - 1) := by
  classical
  let cw := aliceCWWords cW (if reg.isTransp g.c then g.n - reg.e else g.n + g.c - reg.e) t
  let em := aliceEmitWords (if reg.isTransp g.c ∨ reg.sameMachine then emitU else emitV) g.n
  have hsub_fin : aliceX.toFinset ⊆ cw.toFinset ∪ em.toFinset := by
    intro w hw
    rw [List.mem_toFinset] at hw
    rw [Finset.mem_union, List.mem_toFinset, List.mem_toFinset]
    exact hsub w hw
  have hem_nodup :
      ((if reg.isTransp g.c ∨ reg.sameMachine then emitU else emitV).map Prod.fst).Nodup := by
    split_ifs <;> assumption
  calc aliceX.length
      = aliceX.toFinset.card := (List.toFinset_card_of_nodup hnodup).symm
    _ ≤ (cw.toFinset ∪ em.toFinset).card := Finset.card_le_card hsub_fin
    _ ≤ cw.toFinset.card + em.toFinset.card := Finset.card_union_le _ _
    _ ≤ cw.length + em.length := Nat.add_le_add (List.toFinset_card_le _) (List.toFinset_card_le _)
    _ ≤ (2 ^ (if reg.isTransp g.c then g.n - reg.e else g.n + g.c - reg.e) - 1) +
          (2 ^ (g.n - 7) - 1) :=
        Nat.add_le_add (length_aliceCWWords_le _ _ _) (length_aliceEmitWords_le hem_nodup _)

private lemma aliceY_length_le_of_sub {reg : SimRegime} {cW : Nat.Partrec.Code}
    {t : ℕ} {g : SimGameData} {emitU : List (List Bool × List Bool)}
    {aliceY : List (List Bool)}
    (hnodup : aliceY.Nodup)
    (hsub : ∀ w ∈ aliceY,
      w ∈ aliceCWWords cW (g.n - reg.e) t ∨ w ∈ aliceEmitWords emitU g.n)
    (hemitU : (emitU.map Prod.fst).Nodup) :
    aliceY.length ≤ (2 ^ (g.n - reg.e) - 1) + (2 ^ (g.n - 7) - 1) := by
  classical
  let cw := aliceCWWords cW (g.n - reg.e) t
  let em := aliceEmitWords emitU g.n
  have hsub_fin : aliceY.toFinset ⊆ cw.toFinset ∪ em.toFinset := by
    intro w hw
    rw [List.mem_toFinset] at hw
    rw [Finset.mem_union, List.mem_toFinset, List.mem_toFinset]
    exact hsub w hw
  calc aliceY.length
      = aliceY.toFinset.card := (List.toFinset_card_of_nodup hnodup).symm
    _ ≤ (cw.toFinset ∪ em.toFinset).card := Finset.card_le_card hsub_fin
    _ ≤ cw.toFinset.card + em.toFinset.card := Finset.card_union_le _ _
    _ ≤ cw.length + em.length := Nat.add_le_add (List.toFinset_card_le _) (List.toFinset_card_le _)
    _ ≤ (2 ^ (g.n - reg.e) - 1) + (2 ^ (g.n - 7) - 1) :=
        Nat.add_le_add (length_aliceCWWords_le _ _ _) (length_aliceEmitWords_le hemitU _)

private lemma cw_add_emit_le_simMv (reg : SimRegime) (k : ℕ) :
    (2 ^ (reg.nAt k - reg.e) - 1) + (2 ^ (reg.nAt k - 7) - 1) ≤ simMv reg k := by
  rw [simMv_def]
  have he : reg.e ≤ 7 := by cases reg <;> simp [SimRegime.e_def]
  have hn := SimRegime.nAt_ge reg k
  have hpow1 : 2 ^ (reg.nAt k - 7) ≤ 2 ^ (reg.nAt k - reg.e) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hpos1 : 0 < 2 ^ (reg.nAt k - reg.e) := Nat.pow_pos (by decide)
  have hpos2 : 0 < 2 ^ (reg.nAt k - 7) := Nat.pow_pos (by decide)
  omega

private lemma cw_add_emit_le_simMh (reg : SimRegime) (k : ℕ) :
    (2 ^ (if reg.isTransp (reg.cAt k) then reg.nAt k - reg.e else reg.nAt k + reg.cAt k - reg.e) -
      1) + (2 ^ (reg.nAt k - 7) - 1) ≤ simMh reg k := by
  rw [simMh_def]
  have he : reg.e ≤ 7 := by cases reg <;> simp [SimRegime.e_def]
  have hn := SimRegime.nAt_ge reg k
  set b := if reg.isTransp (reg.cAt k) then reg.nAt k - reg.e else reg.nAt k + reg.cAt k - reg.e
  have hle1 : b ≤ reg.nAt k + reg.cAt k - reg.e := by
    dsimp [b]
    split_ifs <;> omega
  have hpow1 : 2 ^ b ≤ 2 ^ (reg.nAt k + reg.cAt k - reg.e) :=
    Nat.pow_le_pow_right (by decide) hle1
  have hpow2 : 2 ^ (reg.nAt k - 7) ≤ 2 ^ (reg.nAt k + reg.cAt k - reg.e) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hpos1 : 0 < 2 ^ b := Nat.pow_pos (by decide)
  have hpos2 : 0 < 2 ^ (reg.nAt k - 7) := Nat.pow_pos (by decide)
  omega

theorem collectReds_mono {reg : SimRegime} {cT : Nat.Partrec.Code}
    {n c t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) {q : List Bool} {cell : ℕ × ℕ}
    (hcell : cell ∈ collectReds reg cT n c t₁ q) :
    cell ∈ collectReds reg cT n c t₂ q := by
  rw [collectReds_def, List.mem_filterMap] at hcell ⊢
  rcases hcell with ⟨idx, hidx, hbind⟩
  refine ⟨idx, hidx, ?_⟩
  rcases Option.bind_eq_some_iff.mp hbind with ⟨out, hout, hred⟩
  rw [Option.bind_eq_some_iff]
  exact ⟨out, evalPlainStep_mono ht hout, hred⟩

theorem length_collectReds_le (reg : SimRegime) (cT : Nat.Partrec.Code)
    (n c t : ℕ) (q : List Bool) :
    (collectReds reg cT n c t q).length ≤ 2 ^ (n + c) := by
  rw [collectReds_def]
  exact (List.length_filterMap_le _ _).trans (by simp [length_redInputs])

theorem simGameInvData_mono_emit {reg : SimRegime} {cW cT : Nat.Partrec.Code}
    {k t : ℕ} {g : SimGameData} {gh : SimGhost} {aliceX aliceY : List (List Bool)}
    {emitU₁ emitV₁ emitU₂ emitV₂ : List (List Bool × List Bool)}
    (hinv : SimGameInvData reg cW cT k t g gh aliceX aliceY emitU₁ emitV₁)
    (hU : emitU₁ <+: emitU₂) (hV : emitV₁ <+: emitV₂) :
    SimGameInvData reg cW cT k (t + 1) g gh aliceX aliceY emitU₂ emitV₂ := by
  refine
    { hxPos_eq := hinv.hxPos_eq
      hyPos_eq := hinv.hyPos_eq
      haliceX_nodup := hinv.haliceX_nodup
      haliceY_nodup := hinv.haliceY_nodup
      haliceX_sub_xWords := hinv.haliceX_sub_xWords
      haliceY_sub_yWords := hinv.haliceY_sub_yWords
      hxWords_nodup := hinv.hxWords_nodup
      hyWords_nodup := hinv.hyWords_nodup
      hxWords_len_le := hinv.hxWords_len_le
      hyWords_len_le := hinv.hyWords_len_le
      haliceX_sub := fun w hw ↦ ?_
      haliceY_sub := fun w hw ↦ ?_
      hx_axis := hinv.hx_axis
      hy_axis := hinv.hy_axis
      htransp_xy := hinv.htransp_xy
      hredProgs_nodup := hinv.hredProgs_nodup
      hredProgs_sub := hinv.hredProgs_sub
      hredCells_sub := fun cell hcell ↦ ?_
      hredCells_len := hinv.hredCells_len
      hanchor := hinv.hanchor
      hused_le := hinv.hused_le
      hbobVert_le := hinv.hbobVert_le
      hbobHoriz_le := hinv.hbobHoriz_le
      haliceUp_le := hinv.haliceUp_le
      haliceRight_le := hinv.haliceRight_le }
  · rcases hinv.haliceX_sub w hw with hcw | hem
    · exact Or.inl (mem_aliceCWWords_mono (Nat.le_succ t) hcw)
    · refine Or.inr (mem_aliceEmitWords_of_prefix ?_ hem)
      split_ifs <;> assumption
  · rcases hinv.haliceY_sub w hw with hcw | hem
    · exact Or.inl (mem_aliceCWWords_mono (Nat.le_succ t) hcw)
    · exact Or.inr (mem_aliceEmitWords_of_prefix hU hem)
  · rcases hinv.hredCells_sub cell hcell with ⟨q, hq, hcol⟩
    exact ⟨q, hq, collectReds_mono (Nat.le_succ t) hcol⟩

theorem simGameInvData_init (reg : SimRegime) (cW cT : Nat.Partrec.Code) (k : ℕ) :
    SimGameInvData reg cW cT k 0 (initSimGameData reg k) initSimGhost [] [] [] [] := by
  refine
    { hxPos_eq := by simp [initSimGameData_def, initSimGhost_def]
      hyPos_eq := by simp [initSimGameData_def, initSimGhost_def]
      haliceX_nodup := List.nodup_nil
      haliceY_nodup := List.nodup_nil
      haliceX_sub_xWords := fun _ h ↦ by cases h
      haliceY_sub_yWords := fun _ h ↦ by cases h
      hxWords_nodup := by simp [initSimGameData_def]
      hyWords_nodup := by simp [initSimGameData_def]
      hxWords_len_le := by simp [initSimGameData_def]
      hyWords_len_le := by simp [initSimGameData_def]
      haliceX_sub := fun _ h ↦ by cases h
      haliceY_sub := fun _ h ↦ by cases h
      hx_axis := ?_
      hy_axis := ?_
      htransp_xy := fun _ _ h ↦ by simp [initSimGameData_def] at h
      hredProgs_nodup := by simp [initSimGameData_def]
      hredProgs_sub := fun _ h ↦ by simp [initSimGameData_def] at h
      hredCells_sub := fun _ h ↦ by simp [initSimGameData_def] at h
      hredCells_len := by simp [initSimGameData_def, dedupCells_nil]
      hanchor := by simp [initSimGameData_def, initSimGhost_def]
      hused_le := ?_
      hbobVert_le := by simp [initSimGhost_def]
      hbobHoriz_le := by simp [initSimGhost_def]
      haliceUp_le := by simp [initSimGhost_def]
      haliceRight_le := by simp [initSimGhost_def] }
  · split_ifs
    · refine ⟨fun _ h ↦ by simp [initSimGameData_def] at h, fun idx hidx ↦ ?_,
        by simp [initSimGhost_def]⟩
      simp [initSimGameData_def] at hidx
    · simp [initSimGameData_def, initSimGhost_def]
  · split_ifs
    · refine ⟨fun _ h ↦ by simp [initSimGameData_def] at h, fun idx hidx ↦ ?_,
        by simp [initSimGhost_def]⟩
      simp [initSimGameData_def] at hidx
    · simp [initSimGameData_def, initSimGhost_def]
  · split_ifs <;> simp [initSimGameData_def, initSimGhost_def]

theorem simGameInvData_aliceRight_step {reg : SimRegime} {cW cT : Nat.Partrec.Code}
    {k t : ℕ} {g g' : SimGameData} {gh : SimGhost} {aliceX aliceX' aliceY : List (List Bool)}
    {emitU emitV : List (List Bool × List Bool)}
    (hinv : SimGameInvData reg cW cT k t g gh aliceX aliceY emitU emitV)
    (hemitU : (emitU.map Prod.fst).Nodup) (hemitV : (emitV.map Prod.fst).Nodup)
    (hgn : g.n = reg.nAt k) (hgc : g.c = reg.cAt k)
    (hxPos' : g'.xPos = g.xPos + 1) (hyPos' : g'.yPos = g.yPos)
    (husedX' : g'.usedX = g.usedX) (husedY' : g'.usedY = g.usedY)
    (hredProgs' : g'.redProgs = g.redProgs) (hredCells' : g'.redCells = g.redCells)
    (hanchor' : g'.anchor = g.anchor) (hcurJ' : g'.curJ = g.curJ)
    (hgn' : g'.n = g.n) (hgc' : g'.c = g.c) (hgs' : g'.s = g.s)
    (hxWords_nodup' : g'.xWords.Nodup) (hyWords_nodup' : g'.yWords.Nodup)
    (hxWords_len_le' :
      g'.xWords.length ≤
        aliceX'.length + gh.bobHoriz + (if reg.useDiag g'.c then gh.bobVert else 0))
    (hyWords_len_le' : g'.yWords.length ≤ aliceY.length + gh.bobVert)
    (haliceX_nodup' : aliceX'.Nodup)
    (haliceX_src' :
      ∀ u ∈ aliceX',
        u ∈ aliceCWWords cW (if reg.isTransp g'.c then g'.n - reg.e else g'.n + g'.c - reg.e) t ∨
        u ∈ aliceEmitWords (if reg.isTransp g'.c ∨ reg.sameMachine then emitU else emitV) g'.n)
    (haliceX_sub' : ∀ u ∈ aliceX', u ∈ g'.xWords)
    (haliceY_sub' : ∀ u ∈ aliceY, u ∈ g'.yWords)
    (hx_axis' :
      if reg.xIsH g'.c then
        (∀ u ∈ g'.xWords, u.length = g'.n + g'.c) ∧
        (∀ idx < g'.xPos, (wordsOfLength (g'.n + g'.c)).getD idx [] ∈ g'.xWords) ∧
        gh.aliceRight + 1 ≤ aliceX'.length
      else
        g'.xWords.length = g'.xPos ∧ gh.aliceRight + 1 = aliceX'.length)
    (hy_axis' :
      if reg.yIsH g'.c then
        (∀ u ∈ g'.yWords, u.length = g'.n) ∧
        (∀ idx < g'.yPos, (wordsOfLength g'.n).getD idx [] ∈ g'.yWords) ∧
        gh.aliceUp ≤ aliceY.length
      else
        g'.yWords.length = g'.yPos ∧ gh.aliceUp = aliceY.length)
    (htransp' : reg.isTransp g'.c = true → ∀ u ∈ g'.xWords, u.length = g'.n → u ∈ g'.yWords) :
    SimGameInvData reg cW cT k t g' { gh with aliceRight := gh.aliceRight + 1 }
      aliceX' aliceY emitU emitV := by
  have hf0 : 0 < reg.fOf g.c := by
    cases reg <;> simp only [SimRegime.fOf_def]
    · positivity
    · positivity
    · positivity
    · split_ifs <;> positivity
  have haliceRight_le' : gh.aliceRight + 1 ≤ simMh reg k := by
    have haX_len := aliceX_length_le_of_sub haliceX_nodup' haliceX_src' hemitU hemitV
    have hcw := cw_add_emit_le_simMh reg k
    rw [hgn', hgc', hgn, hgc] at haX_len
    by_cases hxish : reg.xIsH g'.c
    · simp only [hxish, ↓reduceIte] at hx_axis'
      omega
    · simp only [hxish, Bool.false_eq_true, ↓reduceIte] at hx_axis'
      omega
  refine
    { hxPos_eq := by dsimp only; rw [hxPos', hinv.hxPos_eq, hgc']; omega
      hyPos_eq := by dsimp only; rw [hyPos', hinv.hyPos_eq]
      haliceX_nodup := haliceX_nodup'
      haliceY_nodup := hinv.haliceY_nodup
      haliceX_sub_xWords := haliceX_sub'
      haliceY_sub_yWords := haliceY_sub'
      hxWords_nodup := hxWords_nodup'
      hyWords_nodup := hyWords_nodup'
      hxWords_len_le := hxWords_len_le'
      hyWords_len_le := hyWords_len_le'
      haliceX_sub := haliceX_src'
      haliceY_sub := by rw [hgn']; exact hinv.haliceY_sub
      hx_axis := hx_axis'
      hy_axis := hy_axis'
      htransp_xy := htransp'
      hredProgs_nodup := by rw [hredProgs']; exact hinv.hredProgs_nodup
      hredProgs_sub := by rw [hredProgs', hgs']; exact hinv.hredProgs_sub
      hredCells_sub := by rw [hredCells', hredProgs', hgn', hgc']; exact hinv.hredCells_sub
      hredCells_len := by rw [hredCells', hredProgs', hgn', hgc']; exact hinv.hredCells_len
      hanchor := ?_
      hused_le := by rw [hgc', husedX', husedY']; exact hinv.hused_le
      hbobVert_le := hinv.hbobVert_le
      hbobHoriz_le := hinv.hbobHoriz_le
      haliceUp_le := hinv.haliceUp_le
      haliceRight_le := haliceRight_le' }
  have hanc := hinv.hanchor
  dsimp only at hanc ⊢
  rw [hgn', hgc', hgs', hanchor', hcurJ', hredProgs', hredCells', hxPos', hyPos']
  cases hga : g.anchor with
  | none =>
    rw [hga] at hanc
    exact hanc
  | some anc =>
    rcases anc with ⟨ax, ay⟩
    rw [hga] at hanc
    rcases hanc with ⟨h1, h2, h3, hmin, h5, h6, h7, h8, h9, h10, h11, h12⟩
    have hdiv_mono : (g.xPos - ax) / reg.fOf g.c ≤ (g.xPos + 1 - ax) / reg.fOf g.c :=
      Nat.div_le_div_right (by omega)
    have hpot := @stairPotH_aliceRight (reg.fOf g.c) g.xPos g.yPos ax ay g.curJ hf0 h2
    have hrc := redCountBelow_mono (reds := dedupCells g.redCells) (ax := ax) (ay := ay)
      (f := reg.fOf g.c) (j := g.curJ) (show g.xPos - ax ≤ g.xPos + 1 - ax by omega)
    refine ⟨h1, by omega, h3, hmin, by omega, h6, h7, by omega, h9, h10, h11, by omega⟩

theorem simGameInvData_aliceUp_step {reg : SimRegime} {cW cT : Nat.Partrec.Code}
    {k t : ℕ} {g g' : SimGameData} {gh : SimGhost} {aliceX aliceY aliceY' : List (List Bool)}
    {emitU emitV : List (List Bool × List Bool)}
    (hinv : SimGameInvData reg cW cT k t g gh aliceX aliceY emitU emitV)
    (hemitU : (emitU.map Prod.fst).Nodup)
    (hgn : g.n = reg.nAt k)
    (hxPos' : g'.xPos = g.xPos) (hyPos' : g'.yPos = g.yPos + 1)
    (husedX' : g'.usedX = g.usedX) (husedY' : g'.usedY = g.usedY)
    (hredProgs' : g'.redProgs = g.redProgs) (hredCells' : g'.redCells = g.redCells)
    (hanchor' : g'.anchor = g.anchor) (hcurJ' : g'.curJ = g.curJ)
    (hgn' : g'.n = g.n) (hgc' : g'.c = g.c) (hgs' : g'.s = g.s)
    (hxWords_nodup' : g'.xWords.Nodup) (hyWords_nodup' : g'.yWords.Nodup)
    (hxWords_len_le' :
      g'.xWords.length ≤ aliceX.length + gh.bobHoriz + (if reg.useDiag g'.c then gh.bobVert else 0))
    (hyWords_len_le' : g'.yWords.length ≤ aliceY'.length + gh.bobVert)
    (haliceY_nodup' : aliceY'.Nodup)
    (haliceY_src' :
      ∀ u ∈ aliceY', u ∈ aliceCWWords cW (g'.n - reg.e) t ∨ u ∈ aliceEmitWords emitU g'.n)
    (haliceX_sub' : ∀ u ∈ aliceX, u ∈ g'.xWords)
    (haliceY_sub' : ∀ u ∈ aliceY', u ∈ g'.yWords)
    (hx_axis' :
      if reg.xIsH g'.c then
        (∀ u ∈ g'.xWords, u.length = g'.n + g'.c) ∧
        (∀ idx < g'.xPos, (wordsOfLength (g'.n + g'.c)).getD idx [] ∈ g'.xWords) ∧
        gh.aliceRight ≤ aliceX.length
      else
        g'.xWords.length = g'.xPos ∧ gh.aliceRight = aliceX.length)
    (hy_axis' :
      if reg.yIsH g'.c then
        (∀ u ∈ g'.yWords, u.length = g'.n) ∧
        (∀ idx < g'.yPos, (wordsOfLength g'.n).getD idx [] ∈ g'.yWords) ∧
        gh.aliceUp + 1 ≤ aliceY'.length
      else
        g'.yWords.length = g'.yPos ∧ gh.aliceUp + 1 = aliceY'.length)
    (htransp' : reg.isTransp g'.c = true → ∀ u ∈ g'.xWords, u.length = g'.n → u ∈ g'.yWords) :
    SimGameInvData reg cW cT k t g' { gh with aliceUp := gh.aliceUp + 1 }
      aliceX aliceY' emitU emitV := by
  have haliceUp_le' : gh.aliceUp + 1 ≤ simMv reg k := by
    have haY_len := aliceY_length_le_of_sub haliceY_nodup' haliceY_src' hemitU
    have hcw := cw_add_emit_le_simMv reg k
    rw [hgn', hgn] at haY_len
    by_cases hyish : reg.yIsH g'.c
    · simp only [hyish, ↓reduceIte] at hy_axis'
      omega
    · simp only [hyish, Bool.false_eq_true, ↓reduceIte] at hy_axis'
      omega
  refine
    { hxPos_eq := by dsimp only; rw [hxPos', hinv.hxPos_eq, hgc']
      hyPos_eq := by dsimp only; rw [hyPos', hinv.hyPos_eq]; omega
      haliceX_nodup := hinv.haliceX_nodup
      haliceY_nodup := haliceY_nodup'
      haliceX_sub_xWords := haliceX_sub'
      haliceY_sub_yWords := haliceY_sub'
      hxWords_nodup := hxWords_nodup'
      hyWords_nodup := hyWords_nodup'
      hxWords_len_le := hxWords_len_le'
      hyWords_len_le := hyWords_len_le'
      haliceX_sub := by rw [hgn', hgc']; exact hinv.haliceX_sub
      haliceY_sub := haliceY_src'
      hx_axis := hx_axis'
      hy_axis := hy_axis'
      htransp_xy := htransp'
      hredProgs_nodup := by rw [hredProgs']; exact hinv.hredProgs_nodup
      hredProgs_sub := by rw [hredProgs', hgs']; exact hinv.hredProgs_sub
      hredCells_sub := by rw [hredCells', hredProgs', hgn', hgc']; exact hinv.hredCells_sub
      hredCells_len := by rw [hredCells', hredProgs', hgn', hgc']; exact hinv.hredCells_len
      hanchor := ?_
      hused_le := by rw [hgc', husedX', husedY']; exact hinv.hused_le
      hbobVert_le := hinv.hbobVert_le
      hbobHoriz_le := hinv.hbobHoriz_le
      haliceUp_le := haliceUp_le'
      haliceRight_le := hinv.haliceRight_le }
  have hanc := hinv.hanchor
  dsimp only at hanc ⊢
  rw [hgn', hgc', hgs', hanchor', hcurJ', hredProgs', hredCells', hxPos', hyPos']
  cases hga : g.anchor with
  | none =>
    rw [hga] at hanc
    exact hanc
  | some anc =>
    rcases anc with ⟨ax, ay⟩
    rw [hga] at hanc
    rcases hanc with ⟨h1, h2, h3, hmin, h5, h6, h7, h8, h9, h10, h11, h12⟩
    have hpot := stairPotH_aliceUp (reg.fOf g.c) g.xPos g.yPos ax ay g.curJ
    have hmul : (gh.aliceUp + 1) * reg.fOf g.c = gh.aliceUp * reg.fOf g.c + reg.fOf g.c := by
      rw [Nat.add_mul, Nat.one_mul]
    have hbh' : gh.bobHoriz + stairPotH (reg.fOf g.c) g.xPos (g.yPos + 1) ax ay g.curJ ≤
        (g.redProgs.length - 1) *
          ((2 ^ (g.n + g.c)) * (2 ^ g.s) /
            (Nat.sqrt ((2 ^ (g.n + g.c)) * (2 ^ g.s) / reg.fOf g.c) + 1)) +
          redCountBelow (dedupCells g.redCells) ax ay (reg.fOf g.c) g.curJ (g.xPos - ax) +
          (gh.aliceUp + 1) * reg.fOf g.c := by
      rw [hmul]
      omega
    refine ⟨h1, h2, h3, hmin, hbh', h6, h7, h8, h9, by omega, h11, h12⟩

theorem xPos_lt_of_inv {reg : SimRegime} {cW cT : Nat.Partrec.Code} {k t : ℕ}
    {g : SimGameData} {gh : SimGhost} {aliceX aliceY : List (List Bool)}
    {emitU emitV : List (List Bool × List Bool)}
    (hinv : SimGameInvData reg cW cT k t g gh aliceX aliceY emitU emitV)
    (hgn : g.n = reg.nAt k) (hgc : g.c = reg.cAt k) :
    g.xPos < 2 ^ (g.n + g.c + 1) ∧
    (reg.xIsH g.c = true → g.xPos < 2 ^ (g.n + g.c)) ∧
    (reg.isTransp g.c = true → g.xPos < 2 ^ (g.n + 1)) := by
  have hb := simRegime_game_bounds reg k
  have hxpos := hinv.hxPos_eq
  have hbv := hinv.hbobVert_le
  have hbh := hinv.hbobHoriz_le
  have har := hinv.haliceRight_le
  rw [hgn, hgc]
  rw [hgc] at hxpos
  refine ⟨?_, ?_, ?_⟩
  · by_cases hud : reg.useDiag (reg.cAt k) = true
    · simp only [hud, ↓reduceIte] at hxpos hb
      omega
    · simp only [hud, Bool.false_eq_true, ↓reduceIte] at hxpos hb
      omega
  · intro hxish
    have hud : reg.useDiag (reg.cAt k) = false := by
      cases reg <;> simp [SimRegime.xIsH_def] at hxish
      · simp [SimRegime.useDiag_def]
      · simp [SimRegime.useDiag_def]; omega
    simp only [hud, Bool.false_eq_true, ↓reduceIte] at hxpos hb
    omega
  · intro htr
    have hud : reg.useDiag (reg.cAt k) = true := by
      cases reg <;> simp only [SimRegime.isTransp_def, Bool.false_eq_true] at htr
      simp [SimRegime.useDiag_def, htr]
    have hc0 : reg.cAt k = 0 := by
      cases reg <;>
        simp only [SimRegime.isTransp_def, Bool.false_eq_true, decide_eq_true_eq] at htr
      exact htr
    have hmh_eq : simMh reg k = simMv reg k := by
      simp [simMh_def, simMv_def, hc0]
    simp only [hud, ↓reduceIte] at hxpos
    exact lt_of_le_of_lt (by omega) (hb.2.2.2.2.2.2.2.2.1 htr)

theorem yPos_lt_of_inv {reg : SimRegime} {cW cT : Nat.Partrec.Code} {k t : ℕ}
    {g : SimGameData} {gh : SimGhost} {aliceX aliceY : List (List Bool)}
    {emitU emitV : List (List Bool × List Bool)}
    (hinv : SimGameInvData reg cW cT k t g gh aliceX aliceY emitU emitV)
    (hgn : g.n = reg.nAt k) :
    g.yPos < 2 ^ g.n := by
  have hb := simRegime_game_bounds reg k
  have hypos := hinv.hyPos_eq
  have hbv := hinv.hbobVert_le
  have hau := hinv.haliceUp_le
  rw [hgn]
  omega

private lemma redCountBelow_eq (reds : List (ℕ × ℕ)) (ax ay f j i : ℕ) :
    redCountBelow reds ax ay f j i =
      (List.range i).countP (fun k ↦ decide ((ax + k, ay + k / f + j) ∈ reds)) := rfl

theorem redCountBelow_succ_of_mem' {reds : List (ℕ × ℕ)} {ax ay f j i : ℕ}
    (h : (ax + i, ay + i / f + j) ∈ reds) :
    redCountBelow reds ax ay f j (i + 1) = redCountBelow reds ax ay f j i + 1 := by
  rw [redCountBelow_eq, redCountBelow_eq, List.range_succ, List.countP_append,
    List.countP_cons, List.countP_nil]
  simp [h]

theorem length_redProgs_le_pow {s : ℕ} {redProgs : List (List Bool)}
    (hnodup : redProgs.Nodup) (hsub : ∀ q ∈ redProgs, q ∈ progsLengthLt s) :
    redProgs.length ≤ 2 ^ s := by
  classical
  have hsub_fin : redProgs.toFinset ⊆ (progsLengthLt s).toFinset := fun q hq ↦
    List.mem_toFinset.mpr (hsub q (List.mem_toFinset.mp hq))
  calc redProgs.length
      = redProgs.toFinset.card := (List.toFinset_card_of_nodup hnodup).symm
    _ ≤ (progsLengthLt s).toFinset.card := Finset.card_le_card hsub_fin
    _ ≤ (progsLengthLt s).length := List.toFinset_card_le _
    _ = 2 ^ s - 1 := length_progsLengthLt s
    _ ≤ 2 ^ s := Nat.sub_le _ _

theorem redCountBelow_le_of_redCells {n c s f Δ : ℕ}
    {redProgs : List (List Bool)} {redCells : List (ℕ × ℕ)}
    (hΔ : 0 < Δ)
    (hlen : (dedupCells redCells).length ≤ redProgs.length * 2 ^ (n + c))
    (hprogs : redProgs.length ≤ 2 ^ s)
    (ax ay j i : ℕ)
    (hmin : ∀ j' < Δ,
      staircaseRedCount redCells ax ay f j ≤ staircaseRedCount redCells ax ay f j') :
    redCountBelow (dedupCells redCells) ax ay f j i ≤
      (2 ^ (n + c)) * (2 ^ s) / Δ := by
  have hrc_eq : redCountBelow (dedupCells redCells) ax ay f j i =
      redCountBelow redCells ax ay f j i := by
    rw [redCountBelow_eq, redCountBelow_eq]
    congr 1
    ext k
    simp [mem_dedupCells]
  rw [hrc_eq]
  calc redCountBelow redCells ax ay f j i
      ≤ staircaseRedCount redCells ax ay f j :=
          redCountBelow_le_staircaseRedCount redCells ax ay f j i
    _ ≤ (dedupCells redCells).length / Δ :=
          staircaseRedCount_le_card_div redCells ax ay f Δ j hΔ hmin
    _ ≤ (redProgs.length * 2 ^ (n + c)) / Δ := Nat.div_le_div_right hlen
    _ ≤ ((2 ^ s) * 2 ^ (n + c)) / Δ :=
          Nat.div_le_div_right (Nat.mul_le_mul_right _ hprogs)
    _ = (2 ^ (n + c)) * (2 ^ s) / Δ := by rw [Nat.mul_comm]

theorem bob_budget_of_bounds {reg : SimRegime} {k : ℕ}
    {declCount bh bv au ar : ℕ}
    (hdecl : declCount ≤ 2 ^ (reg.sOf (reg.nAt k)))
    (hau : au ≤ simMv reg k) (har : ar ≤ simMh reg k)
    (hbh : bh ≤ declCount *
      ((2 ^ (reg.nAt k + reg.cAt k)) * (2 ^ (reg.sOf (reg.nAt k))) /
        (Nat.sqrt ((2 ^ (reg.nAt k + reg.cAt k)) * (2 ^ (reg.sOf (reg.nAt k))) /
          reg.fOf (reg.cAt k)) + 1)) + au * reg.fOf (reg.cAt k))
    (hbv : bv ≤ ((if reg.useDiag (reg.cAt k) then 2 else 1) * (bh + ar)) /
      reg.fOf (reg.cAt k) +
      (if reg.useDiag (reg.cAt k) then 2 else 1) *
        (declCount * Nat.sqrt ((2 ^ (reg.nAt k + reg.cAt k)) * (2 ^ (reg.sOf (reg.nAt k))) /
          reg.fOf (reg.cAt k)))) :
    bv ≤ simKv reg k ∧ bh ≤ simKh reg k := by
  have hb := simRegime_game_bounds reg k
  set n := reg.nAt k
  set c := reg.cAt k
  set s := reg.sOf n
  set f := reg.fOf c
  set useDiag := reg.useDiag c
  set r := 2 ^ (n + c)
  set p := 2 ^ s
  have hf0 : 0 < f := by cases useDiag <;> omega
  have hr0 : 0 < r := Nat.pow_pos (by decide)
  have hp0 : 0 < p := Nat.pow_pos (by decide)
  have hbh' : bh ≤ p * (r * p / (Nat.sqrt (r * p / f) + 1)) + simMv reg k * f := by
    have h1 := Nat.mul_le_mul_right (r * p / (Nat.sqrt (r * p / f) + 1)) hdecl
    have h2 := Nat.mul_le_mul_right f hau
    omega
  have hbv' : bv ≤ ((if useDiag then 2 else 1) * (bh + simMh reg k)) / f +
      (if useDiag then 2 else 1) * (p * Nat.sqrt (r * p / f)) := by
    have h1 : ((if useDiag then 2 else 1) * (bh + ar)) / f ≤
        ((if useDiag then 2 else 1) * (bh + simMh reg k)) / f :=
      Nat.div_le_div_right (Nat.mul_le_mul_left _ (Nat.add_le_add_left har bh))
    have h2 : (if useDiag then 2 else 1) * (declCount * Nat.sqrt (r * p / f)) ≤
        (if useDiag then 2 else 1) * (p * Nat.sqrt (r * p / f)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hdecl)
    omega
  have hkh : ((simKh reg k : ℕ) : ℝ) / f - simMv reg k ≥
      Real.sqrt ((r : ℝ) * (p : ℝ) ^ 3 / f) := by
    simpa [r, p, f, n, c, s] using hb.2.1
  have hkv : ((simKv reg k : ℕ) : ℝ) - (if useDiag then 2 else 1) * simMv reg k -
      (if useDiag then 2 else 1) * ((simMh reg k : ℕ) : ℝ) / f ≥
      (if useDiag then 4 else 2) * Real.sqrt ((r : ℝ) * (p : ℝ) ^ 3 / f) := by
    simpa [r, p, f, useDiag, n, c, s] using hb.2.2.1
  exact red_bob_budget_real_bound useDiag r p f (simMv reg k) (simMh reg k)
    (simKv reg k) (simKh reg k) bh bv hf0 hr0 hp0 hbh' hbv' hkh hkv

/-! ## Word Insertion Invariant Preservation -/

theorem addYWord_inv {reg : SimRegime} {cW cT : Nat.Partrec.Code} {k t : ℕ}
    {g : SimGameData} {gh : SimGhost} {aliceX aliceY : List (List Bool)}
    {emitU emitV : List (List Bool × List Bool)}
    (hinv : SimGameInvData reg cW cT k t g gh aliceX aliceY emitU emitV)
    (hemitU : (emitU.map Prod.fst).Nodup) (hemitV : (emitV.map Prod.fst).Nodup)
    (hgn : g.n = reg.nAt k) (hgc : g.c = reg.cAt k)
    {w : List Bool}
    (hw_src : w ∈ aliceCWWords cW (g.n - reg.e) t ∨ w ∈ aliceEmitWords emitU g.n) :
    ∃ gh' aliceX' aliceY',
      SimGameInvData reg cW cT k t (addYWord reg g w) gh' aliceX' aliceY' emitU emitV := by
  rw [addYWord_def]
  by_cases htr : reg.isTransp g.c = true
  · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h htr))]
    by_cases hxw : w ∈ g.xWords
    · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hxw))]
      exact ⟨gh, aliceX, aliceY, hinv⟩
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hxw]
      have hxish : reg.xIsH g.c = false := by
        cases reg <;>
          simp only [SimRegime.isTransp_def, Bool.false_eq_true, decide_eq_true_eq] at htr
        simp [SimRegime.xIsH_def, htr]
      have hyish : reg.yIsH g.c = true := by
        cases reg <;>
          simp only [SimRegime.isTransp_def, Bool.false_eq_true, decide_eq_true_eq] at htr
        simp [SimRegime.yIsH_def, htr]
      have hxax := hinv.hx_axis
      simp only [hxish, Bool.false_eq_true, ↓reduceIte] at hxax
      have hyax := hinv.hy_axis
      simp only [hyish, ↓reduceIte] at hyax
      have hnot_aX : w ∉ aliceX := fun h ↦ hxw (hinv.haliceX_sub_xWords w h)
      by_cases hywlen : w.length = g.n ∧ w ∉ g.yWords
      · dsimp only
        rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hywlen))]
        have hnot_aY : w ∉ aliceY := fun h ↦ hywlen.2 (hinv.haliceY_sub_yWords w h)
        let g1 : SimGameData := { g with yWords := w :: g.yWords }
        have hinv1 : SimGameInvData reg cW cT k t g1 gh aliceX (w :: aliceY) emitU emitV :=
          { hinv with
            haliceY_nodup := List.nodup_cons.mpr ⟨hnot_aY, hinv.haliceY_nodup⟩
            haliceY_sub_yWords := fun u hu ↦ by
              rcases List.mem_cons.mp hu with rfl | hu
              · exact List.mem_cons_self
              · exact List.mem_cons.mpr (Or.inr (hinv.haliceY_sub_yWords u hu))
            hyWords_nodup := List.nodup_cons.mpr ⟨hywlen.2, hinv.hyWords_nodup⟩
            hyWords_len_le := by
              have h1 := hinv.hyWords_len_le
              dsimp only [g1]
              simp only [List.length_cons]
              omega
            haliceY_sub := fun u hu ↦ by
              rcases List.mem_cons.mp hu with rfl | hu
              · exact hw_src
              · exact hinv.haliceY_sub u hu
            hy_axis := by
              dsimp only [g1]
              simp only [hyish, ↓reduceIte]
              refine ⟨fun u hu ↦ ?_, fun idx hidx ↦ ?_, ?_⟩
              · rcases List.mem_cons.mp hu with rfl | hu
                · exact hywlen.1
                · exact hyax.1 u hu
              · exact List.mem_cons.mpr (Or.inr (hyax.2.1 idx hidx))
              · simp only [List.length_cons]
                omega
            htransp_xy := fun ht u hu hulen ↦
              List.mem_cons.mpr (Or.inr (hinv.htransp_xy ht u hu hulen)) }
        refine ⟨{ gh with aliceRight := gh.aliceRight + 1 }, w :: aliceX, w :: aliceY, ?_⟩
        refine simGameInvData_aliceRight_step hinv1 hemitU hemitV hgn hgc rfl rfl rfl rfl rfl rfl
          rfl rfl rfl rfl rfl (List.nodup_cons.mpr ⟨hxw, hinv.hxWords_nodup⟩)
          (List.nodup_cons.mpr ⟨hywlen.2, hinv.hyWords_nodup⟩)
          (by
            have h1 := hinv.hxWords_len_le
            dsimp only
            simp only [List.length_cons]
            omega)
          (by
            have h1 := hinv.hyWords_len_le
            dsimp only [g1]
            simp only [List.length_cons]
            omega)
          (List.nodup_cons.mpr ⟨hnot_aX, hinv.haliceX_nodup⟩) ?_ ?_ ?_ ?_ ?_ ?_
        · intro u hu
          rcases List.mem_cons.mp hu with rfl | hu
          · simp only [htr, ↓reduceIte]
            exact hw_src
          · exact hinv.haliceX_sub u hu
        · intro u hu
          rcases List.mem_cons.mp hu with rfl | hu
          · exact List.mem_cons_self
          · exact List.mem_cons.mpr (Or.inr (hinv.haliceX_sub_xWords u hu))
        · intro u hu
          rcases List.mem_cons.mp hu with rfl | hu
          · exact List.mem_cons_self
          · exact List.mem_cons.mpr (Or.inr (hinv.haliceY_sub_yWords u hu))
        · simp only [hxish, Bool.false_eq_true, ↓reduceIte, List.length_cons]
          omega
        · simp only [hyish, ↓reduceIte]
          refine ⟨fun u hu ↦ ?_, fun idx hidx ↦ ?_, ?_⟩
          · rcases List.mem_cons.mp hu with rfl | hu
            · exact hywlen.1
            · exact hyax.1 u hu
          · exact List.mem_cons.mpr (Or.inr (hyax.2.1 idx hidx))
          · simp only [List.length_cons]
            omega
        · intro ht u hu hulen
          rcases List.mem_cons.mp hu with rfl | hu
          · exact List.mem_cons_self
          · exact List.mem_cons.mpr (Or.inr (hinv.htransp_xy ht u hu hulen))
      · dsimp only
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hywlen]
        refine ⟨{ gh with aliceRight := gh.aliceRight + 1 }, w :: aliceX, aliceY, ?_⟩
        refine simGameInvData_aliceRight_step hinv hemitU hemitV hgn hgc rfl rfl rfl rfl rfl rfl
          rfl rfl rfl rfl rfl (List.nodup_cons.mpr ⟨hxw, hinv.hxWords_nodup⟩) hinv.hyWords_nodup
          (by
            have h1 := hinv.hxWords_len_le
            dsimp only
            simp only [List.length_cons]
            omega)
          hinv.hyWords_len_le
          (List.nodup_cons.mpr ⟨hnot_aX, hinv.haliceX_nodup⟩) ?_ ?_ hinv.haliceY_sub_yWords ?_ ?_ ?_
        · intro u hu
          rcases List.mem_cons.mp hu with rfl | hu
          · simp only [htr, ↓reduceIte]
            exact hw_src
          · exact hinv.haliceX_sub u hu
        · intro u hu
          rcases List.mem_cons.mp hu with rfl | hu
          · exact List.mem_cons_self
          · exact List.mem_cons.mpr (Or.inr (hinv.haliceX_sub_xWords u hu))
        · simp only [hxish, Bool.false_eq_true, ↓reduceIte, List.length_cons]
          omega
        · simp only [hyish, ↓reduceIte]
          exact hyax
        · intro ht u hu hulen
          rcases List.mem_cons.mp hu with rfl | hu
          · by_contra hny
            exact hywlen ⟨hulen, hny⟩
          · exact hinv.htransp_xy ht u hu hulen
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h htr]
    by_cases hyh : reg.yIsH g.c = true
    · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hyh))]
      by_cases hywlen : w.length = g.n ∧ w ∉ g.yWords
      · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hywlen))]
        have hyax := hinv.hy_axis
        simp only [hyh, ↓reduceIte] at hyax
        have hnot_aY : w ∉ aliceY := fun h ↦ hywlen.2 (hinv.haliceY_sub_yWords w h)
        refine ⟨gh, aliceX, w :: aliceY, ?_⟩
        exact
          { hinv with
            haliceY_nodup := List.nodup_cons.mpr ⟨hnot_aY, hinv.haliceY_nodup⟩
            haliceY_sub_yWords := fun u hu ↦ by
              rcases List.mem_cons.mp hu with rfl | hu
              · exact List.mem_cons_self
              · exact List.mem_cons.mpr (Or.inr (hinv.haliceY_sub_yWords u hu))
            hyWords_nodup := List.nodup_cons.mpr ⟨hywlen.2, hinv.hyWords_nodup⟩
            hyWords_len_le := by
              have h1 := hinv.hyWords_len_le
              dsimp only
              simp only [List.length_cons]
              omega
            haliceY_sub := fun u hu ↦ by
              rcases List.mem_cons.mp hu with rfl | hu
              · exact hw_src
              · exact hinv.haliceY_sub u hu
            hy_axis := by
              simp only [hyh, ↓reduceIte]
              refine ⟨fun u hu ↦ ?_, fun idx hidx ↦ ?_, ?_⟩
              · rcases List.mem_cons.mp hu with rfl | hu
                · exact hywlen.1
                · exact hyax.1 u hu
              · exact List.mem_cons.mpr (Or.inr (hyax.2.1 idx hidx))
              · simp only [List.length_cons]
                omega
            htransp_xy := fun ht ↦ absurd ht htr }
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hywlen]
        exact ⟨gh, aliceX, aliceY, hinv⟩
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hyh]
      by_cases hyw : w ∉ g.yWords
      · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hyw))]
        have hyax := hinv.hy_axis
        simp only [hyh, Bool.false_eq_true, ↓reduceIte] at hyax
        have hnot_aY : w ∉ aliceY := fun h ↦ hyw (hinv.haliceY_sub_yWords w h)
        refine ⟨{ gh with aliceUp := gh.aliceUp + 1 }, aliceX, w :: aliceY, ?_⟩
        refine simGameInvData_aliceUp_step hinv hemitU hgn rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
          rfl hinv.hxWords_nodup (List.nodup_cons.mpr ⟨hyw, hinv.hyWords_nodup⟩)
          hinv.hxWords_len_le
          (by
            have h1 := hinv.hyWords_len_le
            dsimp only
            simp only [List.length_cons]
            omega)
          (List.nodup_cons.mpr ⟨hnot_aY, hinv.haliceY_nodup⟩) ?_ hinv.haliceX_sub_xWords ?_ ?_ ?_ ?_
        · intro u hu
          rcases List.mem_cons.mp hu with rfl | hu
          · exact hw_src
          · exact hinv.haliceY_sub u hu
        · intro u hu
          rcases List.mem_cons.mp hu with rfl | hu
          · exact List.mem_cons_self
          · exact List.mem_cons.mpr (Or.inr (hinv.haliceY_sub_yWords u hu))
        · exact hinv.hx_axis
        · dsimp only
          simp only [hyh, Bool.false_eq_true, ↓reduceIte, List.length_cons]
          omega
        · intro ht
          exact absurd ht htr
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hyw]
        exact ⟨gh, aliceX, aliceY, hinv⟩

theorem addXWord_inv {reg : SimRegime} {cW cT : Nat.Partrec.Code} {k t : ℕ}
    {g : SimGameData} {gh : SimGhost} {aliceX aliceY : List (List Bool)}
    {emitU emitV : List (List Bool × List Bool)}
    (hinv : SimGameInvData reg cW cT k t g gh aliceX aliceY emitU emitV)
    (hemitU : (emitU.map Prod.fst).Nodup) (hemitV : (emitV.map Prod.fst).Nodup)
    (hgn : g.n = reg.nAt k) (hgc : g.c = reg.cAt k)
    (hnot_tr : reg.isTransp g.c = false)
    {w : List Bool}
    (hw_src : w ∈ aliceCWWords cW (g.n + g.c - reg.e) t ∨
      w ∈ aliceEmitWords (if reg.sameMachine then emitU else emitV) g.n) :
    ∃ gh' aliceX' aliceY',
      SimGameInvData reg cW cT k t (addXWord reg g w) gh' aliceX' aliceY' emitU emitV := by
  have hw_src' :
      w ∈ aliceCWWords cW (if reg.isTransp g.c then g.n - reg.e else g.n + g.c - reg.e) t ∨
      w ∈ aliceEmitWords (if reg.isTransp g.c ∨ reg.sameMachine then emitU else emitV) g.n := by
    simpa [hnot_tr] using hw_src
  rw [addXWord_def]
  by_cases hxh : reg.xIsH g.c = true
  · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hxh))]
    by_cases hxlen : w.length = g.n + g.c ∧ w ∉ g.xWords
    · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hxlen))]
      have hxax := hinv.hx_axis
      simp only [hxh, ↓reduceIte] at hxax
      have hnot_aX : w ∉ aliceX := fun h ↦ hxlen.2 (hinv.haliceX_sub_xWords w h)
      refine ⟨gh, w :: aliceX, aliceY, ?_⟩
      exact
        { hinv with
          haliceX_nodup := List.nodup_cons.mpr ⟨hnot_aX, hinv.haliceX_nodup⟩
          haliceX_sub_xWords := fun u hu ↦ by
            rcases List.mem_cons.mp hu with rfl | hu
            · exact List.mem_cons_self
            · exact List.mem_cons.mpr (Or.inr (hinv.haliceX_sub_xWords u hu))
          hxWords_nodup := List.nodup_cons.mpr ⟨hxlen.2, hinv.hxWords_nodup⟩
          hxWords_len_le := by
            have h1 := hinv.hxWords_len_le
            dsimp only
            simp only [List.length_cons]
            omega
          haliceX_sub := fun u hu ↦ by
            rcases List.mem_cons.mp hu with rfl | hu
            · exact hw_src'
            · exact hinv.haliceX_sub u hu
          hx_axis := by
            simp only [hxh, ↓reduceIte]
            refine ⟨fun u hu ↦ ?_, fun idx hidx ↦ ?_, ?_⟩
            · rcases List.mem_cons.mp hu with rfl | hu
              · exact hxlen.1
              · exact hxax.1 u hu
            · exact List.mem_cons.mpr (Or.inr (hxax.2.1 idx hidx))
            · simp only [List.length_cons]
              omega
          htransp_xy := fun ht ↦ absurd ht (by simp [hnot_tr]) }
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hxlen]
      exact ⟨gh, aliceX, aliceY, hinv⟩
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hxh]
    by_cases hxw : w ∉ g.xWords
    · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hxw))]
      have hxax := hinv.hx_axis
      simp only [hxh, Bool.false_eq_true, ↓reduceIte] at hxax
      have hnot_aX : w ∉ aliceX := fun h ↦ hxw (hinv.haliceX_sub_xWords w h)
      refine ⟨{ gh with aliceRight := gh.aliceRight + 1 }, w :: aliceX, aliceY, ?_⟩
      refine simGameInvData_aliceRight_step hinv hemitU hemitV hgn hgc rfl rfl rfl rfl rfl rfl
        rfl rfl rfl rfl rfl (List.nodup_cons.mpr ⟨hxw, hinv.hxWords_nodup⟩) hinv.hyWords_nodup
        (by
          have h1 := hinv.hxWords_len_le
          dsimp only
          simp only [List.length_cons]
          omega)
        hinv.hyWords_len_le
        (List.nodup_cons.mpr ⟨hnot_aX, hinv.haliceX_nodup⟩) ?_ ?_ hinv.haliceY_sub_yWords ?_ ?_ ?_
      · intro u hu
        rcases List.mem_cons.mp hu with rfl | hu
        · exact hw_src'
        · exact hinv.haliceX_sub u hu
      · intro u hu
        rcases List.mem_cons.mp hu with rfl | hu
        · exact List.mem_cons_self
        · exact List.mem_cons.mpr (Or.inr (hinv.haliceX_sub_xWords u hu))
      · dsimp only
        simp only [hxh, Bool.false_eq_true, ↓reduceIte, List.length_cons]
        omega
      · exact hinv.hy_axis
      · intro ht
        exact absurd ht (by simp [hnot_tr])
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hxw]
      exact ⟨gh, aliceX, aliceY, hinv⟩

end Papers.arxiv_2307_04530
