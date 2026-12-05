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

public import Papers.arxiv_2307_04530.GameSimInvariant

/-!
# Scanner and Bob Step Invariant Preservation

This module establishes preservation of `SimGameInvData` under `stepCScannerRed`, `stepCScanner`,
`stepBobMove`, and `stepGameAtom`, together with program emission provenance bounds for
`Papers.arxiv_2307_04530.GameSimMachines`.
-/

public section

namespace Papers.arxiv_2307_04530
open Computability PaperLib.Computability

private lemma stepCScannerRed_inv {reg : SimRegime} {cW cT : Nat.Partrec.Code} {k t : ℕ}
    {g : SimGameData} {gh : SimGhost} {aliceX aliceY : List (List Bool)}
    {emitU emitV : List (List Bool × List Bool)}
    (hinv : SimGameInvData reg cW cT k t g gh aliceX aliceY emitU emitV)
    (hgn : g.n = reg.nAt k) (hgc : g.c = reg.cAt k)
    (hgs : g.s = reg.sOf (reg.nAt k)) :
    ∃ gh',
      SimGameInvData reg cW cT k t (stepCScannerRed reg cT t g) gh' aliceX aliceY emitU emitV := by
  rw [stepCScannerRed_def]
  dsimp only
  cases hfind : (progsLengthLt g.s).find? fun q ↦
      !decide (q ∈ g.redProgs) &&
        (redInputs reg g.n g.c).all fun inp ↦ (evalPlainStep cT q inp t).isSome with
  | none => exact ⟨gh, hinv⟩
  | some q =>
    have hq_mem : q ∈ progsLengthLt g.s := List.mem_of_find?_eq_some hfind
    have hq_not : q ∉ g.redProgs := by
      have hpred := List.find?_some hfind
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hpred
      exact hpred.1
    set newReds := collectReds reg cT g.n g.c t q
    set reds' := dedupCells (newReds ++ g.redCells)
    set f := reg.fOf g.c
    set Δ := Nat.sqrt ((2 ^ (g.n + g.c)) * (2 ^ g.s) / f) + 1
    set j' := bestStaircase reds' g.xPos g.yPos f Δ
    have hΔ : 0 < Δ := Nat.succ_pos _
    have hj'_spec := bestStaircase_lt_and_le reds' g.xPos g.yPos f Δ hΔ
    have hj'_lt : j' < Δ := hj'_spec.1
    have hj'_min : ∀ j'' < Δ,
        staircaseRedCount reds' g.xPos g.yPos f j' ≤
          staircaseRedCount reds' g.xPos g.yPos f j'' := hj'_spec.2
    have hreds_sub' :
        ∀ cell ∈ reds', ∃ r ∈ q :: g.redProgs, cell ∈ collectReds reg cT g.n g.c t r := by
      intro cell hcell
      rw [mem_dedupCells, List.mem_append] at hcell
      rcases hcell with hnew | hold
      · exact ⟨q, List.mem_cons_self, hnew⟩
      · rcases hinv.hredCells_sub cell hold with ⟨r, hr, hcol⟩
        exact ⟨r, List.mem_cons.mpr (Or.inr hr), hcol⟩
    have hreds_len' :
        (dedupCells reds').length ≤ (q :: g.redProgs).length * 2 ^ (g.n + g.c) := by
      classical
      let U := (dedupCells reds').toFinset
      let N := newReds.toFinset
      let O := (dedupCells g.redCells).toFinset
      have hsub : U ⊆ N ∪ O := by
        intro c hc
        simp only [U, N, O, Finset.mem_union, List.mem_toFinset] at hc ⊢
        rw [mem_dedupCells] at hc
        rw [mem_dedupCells]
        simpa only [reds', mem_dedupCells, List.mem_append] using hc
      have hU : U.card = (dedupCells reds').length :=
        List.toFinset_card_of_nodup (nodup_dedupCells _)
      have hO : O.card = (dedupCells g.redCells).length :=
        List.toFinset_card_of_nodup (nodup_dedupCells _)
      have hN : N.card ≤ 2 ^ (g.n + g.c) :=
        (List.toFinset_card_le newReds).trans (length_collectReds_le reg cT g.n g.c t q)
      have hO_le : O.card ≤ g.redProgs.length * 2 ^ (g.n + g.c) := by
        rw [hO]
        exact hinv.hredCells_len
      calc (dedupCells reds').length
          = U.card := hU.symm
        _ ≤ (N ∪ O).card := Finset.card_le_card hsub
        _ ≤ N.card + O.card := Finset.card_union_le N O
        _ ≤ 2 ^ (g.n + g.c) + g.redProgs.length * 2 ^ (g.n + g.c) := Nat.add_le_add hN hO_le
        _ = (q :: g.redProgs).length * 2 ^ (g.n + g.c) := by
              rw [List.length_cons, Nat.add_comm g.redProgs.length 1, Nat.add_mul, Nat.one_mul]
    have hf0 : 0 < f := by
      cases reg <;> simp only [f, SimRegime.fOf_def]
      · positivity
      · positivity
      · positivity
      · split_ifs <;> positivity
    have huseDiag : (if reg.useDiag g.c then 1 else 0) < f := by
      simpa [hgc, f] using (simRegime_game_bounds reg k).1
    have hredProgs_le : g.redProgs.length ≤ 2 ^ g.s :=
      length_redProgs_le_pow hinv.hredProgs_nodup hinv.hredProgs_sub
    have hprev_bh : gh.bobHoriz ≤
        g.redProgs.length * ((2 ^ (g.n + g.c)) * (2 ^ g.s) / Δ) + gh.aliceUp * f := by
      have hanc := hinv.hanchor
      dsimp only at hanc
      cases hga : g.anchor with
      | none =>
        rw [hga] at hanc
        omega
      | some anc =>
        rcases anc with ⟨ax0, ay0⟩
        rw [hga] at hanc
        rcases hanc with ⟨hpos0, hax0, _, hmin0, hbh0, _⟩
        have hrc0 :
            redCountBelow (dedupCells g.redCells) ax0 ay0 f g.curJ (g.xPos - ax0) ≤
              (2 ^ (g.n + g.c)) * (2 ^ g.s) / Δ :=
          redCountBelow_le_of_redCells (n := g.n) (c := g.c) (s := g.s) (f := f)
            (Δ := Δ) hΔ hinv.hredCells_len hredProgs_le ax0 ay0 g.curJ (g.xPos - ax0) hmin0
        have hmul0 : (g.redProgs.length - 1) * ((2 ^ (g.n + g.c)) * (2 ^ g.s) / Δ) +
            (2 ^ (g.n + g.c)) * (2 ^ g.s) / Δ =
            g.redProgs.length * ((2 ^ (g.n + g.c)) * (2 ^ g.s) / Δ) := by
          have h1 : (g.redProgs.length - 1) * ((2 ^ (g.n + g.c)) * (2 ^ g.s) / Δ) +
              1 * ((2 ^ (g.n + g.c)) * (2 ^ g.s) / Δ) =
              ((g.redProgs.length - 1) + 1) * ((2 ^ (g.n + g.c)) * (2 ^ g.s) / Δ) :=
            (Nat.add_mul _ _ _).symm
          rw [Nat.one_mul, Nat.sub_add_cancel hpos0] at h1
          exact h1
        change gh.bobHoriz + stairPotH f g.xPos g.yPos ax0 ay0 g.curJ ≤
          (g.redProgs.length - 1) * ((2 ^ (g.n + g.c)) * (2 ^ g.s) / Δ) +
            redCountBelow (dedupCells g.redCells) ax0 ay0 f g.curJ (g.xPos - ax0) +
            gh.aliceUp * f at hbh0
        omega
    have hprev_bv : gh.bobVert ≤
        ((if reg.useDiag g.c then 2 else 1) * (gh.bobHoriz + gh.aliceRight)) / f +
          (if reg.useDiag g.c then 2 else 1) * (g.redProgs.length * (Δ - 1)) := by
      have hanc := hinv.hanchor
      dsimp only at hanc
      cases hga : g.anchor with
      | none =>
        rw [hga] at hanc
        simp [hanc.1]
      | some anc =>
        rcases anc with ⟨ax0, ay0⟩
        rw [hga] at hanc
        rcases hanc with ⟨hpos0, hax0, hj0, _, _, hbv0, hbh0, har0, hpbv, hay0, hax0_eq, hbv_diff⟩
        exact bobVert_step_of_decl huseDiag hpos0 hj0 hinv.hxPos_eq hax0 hbv0 hbh0 har0 hpbv
          hax0_eq hbv_diff
    let gh' : SimGhost :=
      { gh with
        prevBobVert := gh.bobVert
        prevBobHoriz := gh.bobHoriz
        prevAliceRight := gh.aliceRight }
    refine ⟨gh', ?_⟩
    exact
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
        haliceX_sub := hinv.haliceX_sub
        haliceY_sub := hinv.haliceY_sub
        hx_axis := hinv.hx_axis
        hy_axis := hinv.hy_axis
        htransp_xy := hinv.htransp_xy
        hredProgs_nodup := List.nodup_cons.mpr ⟨hq_not, hinv.hredProgs_nodup⟩
        hredProgs_sub := fun r hr ↦ by
          rcases List.mem_cons.mp hr with rfl | hr
          · exact hq_mem
          · exact hinv.hredProgs_sub r hr
        hredCells_sub := hreds_sub'
        hredCells_len := hreds_len'
        hanchor := by
          dsimp only [gh']
          change 0 < (q :: g.redProgs).length ∧ g.xPos ≤ g.xPos ∧ j' < Δ ∧
            (∀ j'' < Δ,
              staircaseRedCount reds' g.xPos g.yPos f j' ≤
                staircaseRedCount reds' g.xPos g.yPos f j'') ∧
            gh.bobHoriz + stairPotH f g.xPos g.yPos g.xPos g.yPos j' ≤
              ((q :: g.redProgs).length - 1) * ((2 ^ (g.n + g.c)) * (2 ^ g.s) / Δ) +
                redCountBelow (dedupCells reds') g.xPos g.yPos f j' (g.xPos - g.xPos) +
                gh.aliceUp * f ∧
            gh.bobVert ≤ gh.bobVert ∧
            gh.bobHoriz ≤ gh.bobHoriz ∧
            gh.aliceRight ≤ gh.aliceRight ∧
            gh.bobVert ≤
              ((if reg.useDiag g.c then 2 else 1) * (gh.bobHoriz + gh.aliceRight)) / f +
                (if reg.useDiag g.c then 2 else 1) *
                  (((q :: g.redProgs).length - 1) * (Δ - 1)) ∧
            g.yPos ≤ gh.bobVert + gh.aliceUp ∧
            g.xPos = gh.bobHoriz + gh.aliceRight + (if reg.useDiag g.c then gh.bobVert else 0) ∧
            gh.bobVert - gh.bobVert ≤ (g.xPos - g.xPos) / f + j'
          rw [List.length_cons, Nat.add_sub_cancel, Nat.sub_self, Nat.zero_div, Nat.add_zero]
          have hpot0 : stairPotH f g.xPos g.yPos g.xPos g.yPos j' = 0 := by
            apply stairPotH_eq_zero_of_le
            rw [Nat.sub_self, Nat.zero_div, Nat.add_zero]
            exact Nat.le_add_right _ _
          have hay_le' : g.yPos ≤ gh.bobVert + gh.aliceUp := by
            have := hinv.hyPos_eq
            omega
          have hax_eq' : g.xPos =
              gh.bobHoriz + gh.aliceRight + (if reg.useDiag g.c then gh.bobVert else 0) := by
            have := hinv.hxPos_eq
            omega
          refine ⟨Nat.succ_pos _, le_rfl, hj'_lt, hj'_min, ?_, le_rfl, le_rfl, le_rfl, hprev_bv,
            hay_le', hax_eq', by omega⟩
          rw [hpot0]
          omega
        hused_le := hinv.hused_le
        hbobVert_le := hinv.hbobVert_le
        hbobHoriz_le := hinv.hbobHoriz_le
        haliceUp_le := hinv.haliceUp_le
        haliceRight_le := hinv.haliceRight_le }

private lemma stepCScanner_inv {reg : SimRegime} {cW cT : Nat.Partrec.Code} {k t : ℕ}
    {g : SimGameData} {gh : SimGhost} {aliceX aliceY : List (List Bool)}
    {emitU emitV : List (List Bool × List Bool)}
    (hinv : SimGameInvData reg cW cT k t g gh aliceX aliceY emitU emitV)
    (hemitU : (emitU.map Prod.fst).Nodup) (hemitV : (emitV.map Prod.fst).Nodup)
    (hgn : g.n = reg.nAt k) (hgc : g.c = reg.cAt k) (hgs : g.s = reg.sOf (reg.nAt k)) :
    ∃ gh' aliceX' aliceY',
      SimGameInvData reg cW cT k t (stepCScanner reg cW cT t g emitU emitV)
        gh' aliceX' aliceY' emitU emitV := by
  rw [stepCScanner_def]
  dsimp only
  split_ifs with h0 h1 h2 h3
  · rw [stepCScannerYCW_def]
    dsimp only
    split_ifs with hlen0
    · exact ⟨gh, aliceX, aliceY, hinv⟩
    · set progs := progsLengthLt (g.n - reg.e)
      set q := progs.getD (g.yCWIdx % progs.length) []
      have hidx : g.yCWIdx % progs.length < progs.length :=
        Nat.mod_lt _ (Nat.pos_of_ne_zero hlen0)
      have hq_mem : q ∈ progs := by
        have heq : q = progs[g.yCWIdx % progs.length] := by
          rw [show q = progs.getD (g.yCWIdx % progs.length) [] from rfl,
            List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some]
        exact heq ▸ List.getElem_mem hidx
      let g1 : SimGameData := { g with yCWIdx := g.yCWIdx + 1 }
      have hinv1 : SimGameInvData reg cW cT k t g1 gh aliceX aliceY emitU emitV :=
        { hinv with hxPos_eq := hinv.hxPos_eq }
      cases hev : evalPlainStep cW q [] t with
      | none => exact ⟨gh, aliceX, aliceY, hinv1⟩
      | some w =>
        have hw_src : w ∈ aliceCWWords cW (g1.n - reg.e) t ∨ w ∈ aliceEmitWords emitU g1.n := by
          left
          rw [aliceCWWords_def, List.mem_filterMap]
          exact ⟨q, hq_mem, hev⟩
        exact addYWord_inv hinv1 hemitU hemitV hgn hgc hw_src
  · rw [stepCScannerXCW_def]
    dsimp only
    by_cases htr : reg.isTransp g.c = true
    · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h htr))]
      exact ⟨gh, aliceX, aliceY, hinv⟩
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h htr]
      have hnot_tr : reg.isTransp g.c = false := Bool.eq_false_iff.mpr htr
      split_ifs with hlen0
      · exact ⟨gh, aliceX, aliceY, hinv⟩
      · set progs := progsLengthLt (g.n + g.c - reg.e)
        set q := progs.getD (g.xCWIdx % progs.length) []
        have hidx : g.xCWIdx % progs.length < progs.length :=
          Nat.mod_lt _ (Nat.pos_of_ne_zero hlen0)
        have hq_mem : q ∈ progs := by
          have heq : q = progs[g.xCWIdx % progs.length] := by
            rw [show q = progs.getD (g.xCWIdx % progs.length) [] from rfl,
              List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some]
          exact heq ▸ List.getElem_mem hidx
        let g1 : SimGameData := { g with xCWIdx := g.xCWIdx + 1 }
        have hinv1 : SimGameInvData reg cW cT k t g1 gh aliceX aliceY emitU emitV :=
          { hinv with hxPos_eq := hinv.hxPos_eq }
        cases hev : evalPlainStep cW q [] t with
        | none => exact ⟨gh, aliceX, aliceY, hinv1⟩
        | some w =>
          have hw_src : w ∈ aliceCWWords cW (g1.n + g1.c - reg.e) t ∨
              w ∈ aliceEmitWords (if reg.sameMachine then emitU else emitV) g1.n := by
            left
            rw [aliceCWWords_def, List.mem_filterMap]
            exact ⟨q, hq_mem, hev⟩
          exact addXWord_inv hinv1 hemitU hemitV hgn hgc hnot_tr hw_src
  · rw [stepCScannerYEmit_def]
    dsimp only
    split_ifs with hlt
    · set rel := emitU.filter (fun px ↦ decide (px.1.length < g.n - 7))
      have hlt' : g.yEmitIdx < rel.length := hlt
      set px := rel.getD g.yEmitIdx ([], [])
      have hpx_mem : px ∈ rel := by
        have heq : px = rel[g.yEmitIdx] := by
          rw [show px = rel.getD g.yEmitIdx ([], []) from rfl,
            List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt', Option.getD_some]
        exact heq ▸ List.getElem_mem hlt'
      let g1 : SimGameData := { g with yEmitIdx := g.yEmitIdx + 1 }
      have hinv1 : SimGameInvData reg cW cT k t g1 gh aliceX aliceY emitU emitV :=
        { hinv with hxPos_eq := hinv.hxPos_eq }
      have hw_src : px.2 ∈ aliceCWWords cW (g1.n - reg.e) t ∨ px.2 ∈ aliceEmitWords emitU g1.n := by
        right
        rw [aliceEmitWords_def, List.mem_map]
        exact ⟨px, hpx_mem, rfl⟩
      exact addYWord_inv hinv1 hemitU hemitV hgn hgc hw_src
    · exact ⟨gh, aliceX, aliceY, hinv⟩
  · rw [stepCScannerXEmit_def]
    dsimp only
    by_cases htr : reg.isTransp g.c = true
    · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h htr))]
      exact ⟨gh, aliceX, aliceY, hinv⟩
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h htr]
      have hnot_tr : reg.isTransp g.c = false := Bool.eq_false_iff.mpr htr
      set srcEmit := if reg.sameMachine then emitU else emitV
      set rel := srcEmit.filter (fun px ↦ decide (px.1.length < g.n - 7))
      by_cases hlt : g.xEmitIdx < rel.length
      · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hlt))]
        set px := rel.getD g.xEmitIdx ([], [])
        have hpx_mem : px ∈ rel := by
          have heq : px = rel[g.xEmitIdx] := by
            rw [show px = rel.getD g.xEmitIdx ([], []) from rfl,
              List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
          exact heq ▸ List.getElem_mem hlt
        let g1 : SimGameData := { g with xEmitIdx := g.xEmitIdx + 1 }
        have hinv1 : SimGameInvData reg cW cT k t g1 gh aliceX aliceY emitU emitV :=
          { hinv with hxPos_eq := hinv.hxPos_eq }
        have hw_src : px.2 ∈ aliceCWWords cW (g1.n + g1.c - reg.e) t ∨
            px.2 ∈ aliceEmitWords (if reg.sameMachine then emitU else emitV) g1.n := by
          right
          rw [aliceEmitWords_def, List.mem_map]
          exact ⟨px, hpx_mem, rfl⟩
        exact addXWord_inv hinv1 hemitU hemitV hgn hgc hnot_tr hw_src
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt]
        exact ⟨gh, aliceX, aliceY, hinv⟩
  · obtain ⟨gh', hinv'⟩ := stepCScannerRed_inv hinv hgn hgc hgs
    exact ⟨gh', aliceX, aliceY, hinv'⟩

private lemma stepBobMove_inv {reg : SimRegime} {cW cT : Nat.Partrec.Code} {k t : ℕ}
    {g : SimGameData} {gh : SimGhost} {aliceX aliceY : List (List Bool)}
    {emitU emitV : List (List Bool × List Bool)}
    (hinv : SimGameInvData reg cW cT k t g gh aliceX aliceY emitU emitV)
    (hgn : g.n = reg.nAt k) (hgc : g.c = reg.cAt k) (hgs : g.s = reg.sOf (reg.nAt k))
    (hxish_false : reg.xIsH g.c = true → (wordsOfLength (g.n + g.c)).getD g.xPos [] ∉ g.xWords)
    (hyish_false : reg.yIsH g.c = true → (wordsOfLength g.n).getD g.yPos [] ∉ g.yWords)
    {b : Bool} {ax ay : ℕ} (hanc_some : g.anchor = some (ax, ay))
    (hb_spec :
      let f := reg.fOf g.c
      let yT := ay + (g.xPos - ax) / f + g.curJ
      (b = true → g.yPos < yT) ∧
      (b = false → yT < g.yPos ∨ (yT = g.yPos ∧ (g.xPos, g.yPos) ∈ g.redCells))) :
    let res := stepBobMove reg g b
    ∃ gh',
      SimGameInvData reg cW cT k t res.1 gh' aliceX aliceY emitU emitV ∧
      (∀ px ∈ res.2.1,
        if reg.isTransp g.c then
          px.1 ∈ (freeProgs reg.e (g.n - 1)).take (res.1.usedX + res.1.usedY) ∧
          ¬ List.replicate reg.e false <+: px.1 ∧
          px.2 ∈ res.1.xWords ∧
          g.usedX + g.usedY ≤ (freeProgs reg.e (g.n - 1)).idxOf px.1 ∧
          (freeProgs reg.e (g.n - 1)).idxOf px.1 < res.1.usedX + res.1.usedY
        else
          (px.1 ∈ (freeProgs reg.e (g.n - 1)).take res.1.usedY ∧
            ¬ List.replicate reg.e false <+: px.1 ∧
            px.2 ∈ res.1.yWords ∧
            g.usedY ≤ (freeProgs reg.e (g.n - 1)).idxOf px.1 ∧
            (freeProgs reg.e (g.n - 1)).idxOf px.1 < res.1.usedY) ∨
          (reg.sameMachine = true ∧
            px.1 ∈ (freeProgs reg.e (g.n + g.c - 1)).take res.1.usedX ∧
            ¬ List.replicate reg.e false <+: px.1 ∧
            px.2 ∈ res.1.xWords ∧
            g.usedX ≤ (freeProgs reg.e (g.n + g.c - 1)).idxOf px.1 ∧
            (freeProgs reg.e (g.n + g.c - 1)).idxOf px.1 < res.1.usedX)) ∧
      (∀ px ∈ res.2.2,
        reg.sameMachine = false ∧
        px.1 ∈ (freeProgs reg.e (g.n + g.c - 1)).take res.1.usedX ∧
        ¬ List.replicate reg.e false <+: px.1 ∧
        px.2 ∈ res.1.xWords ∧
        g.usedX ≤ (freeProgs reg.e (g.n + g.c - 1)).idxOf px.1 ∧
        (freeProgs reg.e (g.n + g.c - 1)).idxOf px.1 < res.1.usedX) := by
  have hxpos_lt := xPos_lt_of_inv hinv hgn hgc
  have hypos_lt := yPos_lt_of_inv hinv hgn
  have hbounds := simRegime_game_bounds reg k
  have hf0 : 0 < reg.fOf g.c := by
    cases reg <;> simp only [SimRegime.fOf_def]
    · positivity
    · positivity
    · positivity
    · split_ifs <;> positivity
  have huseDiag : (if reg.useDiag g.c then 1 else 0) < reg.fOf g.c := by
    simpa [hgc] using hbounds.1
  have hanc := hinv.hanchor
  dsimp only at hanc
  rw [hanc_some] at hanc
  rcases hanc with ⟨hpos0, hax_le, hj_lt, hmin, hbh_pot, hbv_ge, hbh_ge, har_ge, hpbv, hay_le,
    hax_eq,
    hbv_diff⟩
  have hredProgs_le : g.redProgs.length ≤ 2 ^ g.s :=
    length_redProgs_le_pow hinv.hredProgs_nodup hinv.hredProgs_sub
  set Δ := Nat.sqrt ((2 ^ (g.n + g.c)) * (2 ^ g.s) / reg.fOf g.c) + 1
  have hΔ : 0 < Δ := Nat.succ_pos _
  have hrc_le : redCountBelow (dedupCells g.redCells) ax ay (reg.fOf g.c) g.curJ (g.xPos - ax) ≤
      (2 ^ (g.n + g.c)) * (2 ^ g.s) / Δ :=
    redCountBelow_le_of_redCells (n := g.n) (c := g.c) (s := g.s) (f := reg.fOf g.c)
      (Δ := Δ) hΔ hinv.hredCells_len hredProgs_le ax ay g.curJ (g.xPos - ax) hmin
  have hmul_le : (g.redProgs.length - 1) * ((2 ^ (g.n + g.c)) * (2 ^ g.s) / Δ) +
      (2 ^ (g.n + g.c)) * (2 ^ g.s) / Δ =
      g.redProgs.length * ((2 ^ (g.n + g.c)) * (2 ^ g.s) / Δ) := by
    have h1 : (g.redProgs.length - 1) * ((2 ^ (g.n + g.c)) * (2 ^ g.s) / Δ) +
        1 * ((2 ^ (g.n + g.c)) * (2 ^ g.s) / Δ) =
        ((g.redProgs.length - 1) + 1) * ((2 ^ (g.n + g.c)) * (2 ^ g.s) / Δ) :=
      (Nat.add_mul _ _ _).symm
    rw [Nat.one_mul, Nat.sub_add_cancel hpos0] at h1
    exact h1
  have getD_mem_take_idx {e m i : ℕ} (hi : i < (freeProgs e m).length) :
      let p := (freeProgs e m).getD i []
      p ∈ (freeProgs e m).take (i + 1) ∧ ¬ List.replicate e false <+: p ∧
      (freeProgs e m).idxOf p = i := by
    have heq : (freeProgs e m).getD i [] = (freeProgs e m)[i] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    refine ⟨mem_take_of_lt (Nat.lt_succ_self i) hi [], ?_, ?_⟩
    · exact not_prefix_of_mem_freeProgs_take (mem_take_of_lt (Nat.lt_succ_self i) hi [])
    · rw [heq]
      exact (nodup_freeProgs e m).idxOf_getElem i hi
  rw [stepBobMove_def]
  dsimp only
  cases b with
  | true =>
    have hb_lt := hb_spec.1 rfl
    have hbv1_pot : gh.bobVert + 1 - gh.prevBobVert ≤
        (g.xPos + (if reg.useDiag g.c then 1 else 0) - ax) / reg.fOf g.c + g.curJ := by
      have hsub_le : (g.xPos - ax) / reg.fOf g.c ≤
          (g.xPos + (if reg.useDiag g.c then 1 else 0) - ax) / reg.fOf g.c :=
        Nat.div_le_div_right (by omega)
      have hbv_diff' : gh.bobVert - gh.prevBobVert ≤ (g.xPos - ax) / reg.fOf g.c + g.curJ :=
        hbv_diff
      have hy_lt' : g.yPos < ay + (g.xPos - ax) / reg.fOf g.c + g.curJ := hb_lt
      have hypos_eq' := hinv.hyPos_eq
      have hay_le' := hay_le
      omega
    have hbv1_eq_xPos :
        g.xPos + (if reg.useDiag g.c then 1 else 0) =
          gh.aliceRight + gh.bobHoriz + (if reg.useDiag g.c then gh.bobVert + 1 else 0) := by
      rw [hinv.hxPos_eq]
      cases reg.useDiag g.c <;> simp; omega
    have hbv1_tot : gh.bobVert + 1 ≤
        ((if reg.useDiag g.c then 2 else 1) * (gh.bobHoriz + gh.aliceRight)) / reg.fOf g.c +
          (if reg.useDiag g.c then 2 else 1) * (g.redProgs.length * (Δ - 1)) :=
      bobVert_step_of_decl huseDiag hpos0 hj_lt hbv1_eq_xPos (by omega) (by omega) hbh_ge har_ge
        hpbv hax_eq hbv1_pot
    have hbh0_tot : gh.bobHoriz ≤
        g.redProgs.length * ((2 ^ (g.n + g.c)) * (2 ^ g.s) / Δ) + gh.aliceUp * reg.fOf g.c := by
      omega
    have hbud1 : gh.bobVert + 1 ≤ simKv reg k ∧ gh.bobHoriz ≤ simKh reg k := by
      have hmul_sub : g.redProgs.length * (Δ - 1) =
          g.redProgs.length * Nat.sqrt ((2 ^ (g.n + g.c)) * (2 ^ g.s) / reg.fOf g.c) := by
        simp [Δ]
      have hbv1_tot' := hbv1_tot
      rw [hmul_sub] at hbv1_tot'
      have h1 : g.redProgs.length ≤ 2 ^ (reg.sOf (reg.nAt k)) := hgs ▸ hredProgs_le
      have h2 : gh.bobHoriz ≤
          g.redProgs.length * ((2 ^ (reg.nAt k + reg.cAt k)) * (2 ^ (reg.sOf (reg.nAt k))) /
            (Nat.sqrt ((2 ^ (reg.nAt k + reg.cAt k)) * (2 ^ (reg.sOf (reg.nAt k))) /
              reg.fOf (reg.cAt k)) + 1)) + gh.aliceUp * reg.fOf (reg.cAt k) := by
        have hbh0' := hbh0_tot
        simp only [hgn, hgc, hgs, Δ] at hbh0'
        exact hbh0'
      have h3 : gh.bobVert + 1 ≤
          ((if reg.useDiag (reg.cAt k) then 2 else 1) * (gh.bobHoriz + gh.aliceRight)) /
            reg.fOf (reg.cAt k) +
          (if reg.useDiag (reg.cAt k) then 2 else 1) *
            (g.redProgs.length * Nat.sqrt ((2 ^ (reg.nAt k + reg.cAt k)) *
              (2 ^ (reg.sOf (reg.nAt k))) / reg.fOf (reg.cAt k))) := by
        have hbv1'' := hbv1_tot'
        simp only [hgn, hgc, hgs] at hbv1''
        exact hbv1''
      exact bob_budget_of_bounds h1 hinv.haliceUp_le hinv.haliceRight_le h2 h3
    have hpot_after : ∀ dx : ℕ,
        stairPotH (reg.fOf g.c) (g.xPos + dx) (g.yPos + 1) ax ay g.curJ = 0 := fun dx ↦
      stairPotH_eq_zero_of_le (stairPotH_bobVert hax_le hb_lt)
    have hused := hinv.hused_le
    have hpY_idx_lt : (if reg.isTransp g.c then g.usedX + g.usedY else g.usedY) <
        (freeProgs reg.e (g.n - 1)).length := by
      by_cases htr : reg.isTransp g.c = true
      · simp only [htr, ↓reduceIte] at hused ⊢
        have htr_b := hbounds.2.2.2.2.2.1 (hgc ▸ htr)
        have : gh.bobHoriz ≤ simKh reg k := hbud1.2
        have : gh.bobVert + 1 ≤ simKv reg k := hbud1.1
        rw [← hgn] at htr_b
        omega
      · simp only [htr, Bool.false_eq_true, ↓reduceIte] at hused ⊢
        have hkv_b := hbounds.2.2.2.1
        rw [← hgn] at hkv_b
        omega
    have hpY_spec := getD_mem_take_idx hpY_idx_lt
    set pY := (freeProgs reg.e (g.n - 1)).getD
      (if reg.isTransp g.c then g.usedX + g.usedY else g.usedY) []
    set yCurr := (wordsOfLength g.n).getD g.yPos []
    have hyCurr_mem : yCurr ∈ wordsOfLength g.n := by
      have hlen : g.yPos < (wordsOfLength g.n).length := by
        rw [length_wordsOfLength]; exact hypos_lt
      have heq : yCurr = (wordsOfLength g.n)[g.yPos] := by
        rw [show yCurr = (wordsOfLength g.n).getD g.yPos [] from rfl,
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some]
      exact heq ▸ List.getElem_mem hlen
    have hyCurr_len : yCurr.length = g.n := mem_wordsOfLength.mp hyCurr_mem
    simp only [↓reduceIte]
    by_cases hyish : reg.yIsH g.c = true
    · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hyish))]
      by_cases hud : reg.useDiag g.c = true
      · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hud))]
        by_cases hcond : (!reg.isTransp g.c && decide (yCurr ∈ g.xWords)) = true
        · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hcond))]
          have htr_false : reg.isTransp g.c = false := by
            cases htr : reg.isTransp g.c
            · rfl
            · simp [htr] at hcond
          have hnot_yW : yCurr ∉ g.yWords := hyish_false hyish
          have hud_true : reg.useDiag g.c = true := hud
          have hxish_false : reg.xIsH g.c = false := by
            cases reg <;> simp [SimRegime.useDiag_def] at hud <;> simp [SimRegime.xIsH_def, hud]
          have hxWords_len_lt : g.xWords.length < 2 ^ (g.n + g.c + 1) := by
            have hxax := hinv.hx_axis
            simp only [hxish_false, Bool.false_eq_true, ↓reduceIte] at hxax
            omega
          have hxFresh := freshWord_mem_and_not_mem hxWords_len_lt
          have hpX_idx_lt : g.usedX < (freeProgs reg.e (g.n + g.c - 1)).length := by
            simp only [htr_false, Bool.false_eq_true, ↓reduceIte] at hused
            have hb_x := hbounds.2.2.2.2.1
            simp only [← hgn, ← hgc, hud_true, ↓reduceIte] at hb_x
            have hused_x : g.usedX ≤ gh.bobHoriz + gh.bobVert := by
              simpa only [hud_true, ↓reduceIte] using hused.2
            have hbv_le : gh.bobVert + 1 ≤ simKv reg k := hbud1.1
            have hbh_le : gh.bobHoriz ≤ simKh reg k := hbud1.2
            omega
          have hpX_spec := getD_mem_take_idx hpX_idx_lt
          set pX := (freeProgs reg.e (g.n + g.c - 1)).getD g.usedX []
          have hyax := hinv.hy_axis
          simp only [hyish, ↓reduceIte] at hyax
          have hxax := hinv.hx_axis
          simp only [hxish_false, Bool.false_eq_true, ↓reduceIte] at hxax
          refine ⟨{ gh with bobVert := gh.bobVert + 1 }, ?_, ?_, ?_⟩
          · exact
              { hxPos_eq := by
                  dsimp only
                  have hx_eq := hinv.hxPos_eq
                  simp only [hud_true, ↓reduceIte] at hx_eq
                  rw [hud_true, ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl))]
                  omega
                hyPos_eq := by
                  dsimp only
                  rw [hinv.hyPos_eq]
                  omega
                haliceX_nodup := hinv.haliceX_nodup
                haliceY_nodup := hinv.haliceY_nodup
                haliceX_sub_xWords := fun u hu ↦
                  List.mem_cons.mpr (Or.inr (hinv.haliceX_sub_xWords u hu))
                haliceY_sub_yWords := fun u hu ↦
                  List.mem_cons.mpr (Or.inr (hinv.haliceY_sub_yWords u hu))
                hxWords_nodup := List.nodup_cons.mpr ⟨hxFresh.2, hinv.hxWords_nodup⟩
                hyWords_nodup := List.nodup_cons.mpr ⟨hnot_yW, hinv.hyWords_nodup⟩
                hxWords_len_le := by
                  dsimp only
                  have h1 := hinv.hxWords_len_le
                  simp only [List.length_cons, hud_true, ↓reduceIte] at h1 ⊢
                  omega
                hyWords_len_le := by
                  dsimp only
                  have h1 := hinv.hyWords_len_le
                  simp only [List.length_cons]
                  omega
                haliceX_sub := hinv.haliceX_sub
                haliceY_sub := hinv.haliceY_sub
                hx_axis := by
                  simp only [hxish_false, Bool.false_eq_true, ↓reduceIte]
                  rw [List.length_cons, hxax.1, hxax.2]
                  exact ⟨rfl, rfl⟩
                hy_axis := by
                  simp only [hyish, ↓reduceIte]
                  refine ⟨fun u hu ↦ ?_, fun idx hidx ↦ ?_, hyax.2.2⟩
                  · rcases List.mem_cons.mp hu with rfl | hu
                    · exact hyCurr_len
                    · exact hyax.1 u hu
                  · rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hidx) with hlt | rfl
                    · exact List.mem_cons.mpr (Or.inr (hyax.2.1 idx hlt))
                    · exact List.mem_cons_self
                htransp_xy := fun ht ↦ absurd ht (by simp [htr_false])
                hredProgs_nodup := hinv.hredProgs_nodup
                hredProgs_sub := hinv.hredProgs_sub
                hredCells_sub := hinv.hredCells_sub
                hredCells_len := hinv.hredCells_len
                hanchor := by
                  dsimp only
                  rw [hanc_some]
                  have hbv1_pot' : gh.bobVert + 1 - gh.prevBobVert ≤
                      (g.xPos + 1 - ax) / reg.fOf g.c + g.curJ := by
                    simpa only [hud_true, ↓reduceIte] using hbv1_pot
                  have hrc_eq : redCountBelow (dedupCells g.redCells) ax ay (reg.fOf g.c)
                      g.curJ (g.xPos + 1 - ax) ≥
                      redCountBelow (dedupCells g.redCells) ax ay (reg.fOf g.c)
                        g.curJ (g.xPos - ax) :=
                    redCountBelow_mono (by omega)
                  have hbh_pot_d : gh.bobHoriz +
                    stairPotH (reg.fOf g.c) g.xPos g.yPos ax ay g.curJ ≤
                      (g.redProgs.length - 1) * ((2 ^ (g.n + g.c)) * (2 ^ g.s) /
                        ((2 ^ (g.n + g.c) * 2 ^ g.s / reg.fOf g.c).sqrt + 1)) +
                      redCountBelow (dedupCells g.redCells) ax ay (reg.fOf g.c) g.curJ
                        (g.xPos - ax) + gh.aliceUp * reg.fOf g.c := hbh_pot
                  refine ⟨hpos0, by omega, hj_lt, hmin, ?_, by omega, hbh_ge, har_ge, hpbv,
                    hay_le, hax_eq, hbv1_pot'⟩
                  rw [hpot_after 1]
                  omega
                hused_le := by
                  simp only [htr_false, Bool.false_eq_true, ↓reduceIte, hud_true] at hused ⊢
                  omega
                hbobVert_le := hbud1.1
                hbobHoriz_le := hbud1.2
                haliceUp_le := hinv.haliceUp_le
                haliceRight_le := hinv.haliceRight_le }
          · intro px hpx
            simp only [htr_false, Bool.false_eq_true, ↓reduceIte] at hpY_spec ⊢
            rcases List.mem_cons.mp hpx with rfl | hpx
            · left
              refine ⟨?_, hpY_spec.2.1, List.mem_cons_self, hpY_spec.2.2 ▸ le_rfl, ?_⟩
              · dsimp only; exact hpY_spec.1
              · rw [hpY_spec.2.2]; exact Nat.lt_succ_self _
            · rcases List.mem_cons.mp hpx with rfl | hpx
              · right
                have hsame : reg.sameMachine = true := by
                  cases reg <;> simp [SimRegime.useDiag_def] at hud <;>
                    simp [SimRegime.sameMachine_def]
                refine ⟨hsame, ?_, hpX_spec.2.1, List.mem_cons_self, hpX_spec.2.2 ▸ le_rfl, ?_⟩
                · dsimp only; exact hpX_spec.1
                · rw [hpX_spec.2.2]; exact Nat.lt_succ_self _
              · cases hpx
          · intro px hpx; cases hpx
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcond]
          have hud_true : reg.useDiag g.c = true := hud
          have hnot_yW : yCurr ∉ g.yWords := hyish_false hyish
          have hyax := hinv.hy_axis
          simp only [hyish, ↓reduceIte] at hyax
          have hxish_false : reg.xIsH g.c = false := by
            cases reg <;> simp [SimRegime.useDiag_def] at hud <;> simp [SimRegime.xIsH_def, hud]
          have hxax := hinv.hx_axis
          simp only [hxish_false, Bool.false_eq_true, ↓reduceIte] at hxax
          have hyCurr_not_xW : yCurr ∉ g.xWords := by
            intro hmem
            by_cases htr : reg.isTransp g.c = true
            · exact hnot_yW (hinv.htransp_xy htr yCurr hmem hyCurr_len)
            · simp [htr, hmem] at hcond
          refine ⟨{ gh with bobVert := gh.bobVert + 1 }, ?_, ?_, ?_⟩
          · exact
              { hxPos_eq := by
                  dsimp only
                  have hx_eq := hinv.hxPos_eq
                  simp only [hud_true, ↓reduceIte] at hx_eq
                  rw [hud_true, ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl))]
                  omega
                hyPos_eq := by dsimp only; rw [hinv.hyPos_eq]; omega
                haliceX_nodup := hinv.haliceX_nodup
                haliceY_nodup := hinv.haliceY_nodup
                haliceX_sub_xWords := fun u hu ↦ by
                  split_ifs
                  · exact hinv.haliceX_sub_xWords u hu
                  · exact List.mem_cons.mpr (Or.inr (hinv.haliceX_sub_xWords u hu))
                haliceY_sub_yWords := fun u hu ↦
                  List.mem_cons.mpr (Or.inr (hinv.haliceY_sub_yWords u hu))
                hxWords_nodup := by
                  split_ifs
                  · exact hinv.hxWords_nodup
                  · exact List.nodup_cons.mpr ⟨hyCurr_not_xW, hinv.hxWords_nodup⟩
                hyWords_nodup := List.nodup_cons.mpr ⟨hnot_yW, hinv.hyWords_nodup⟩
                hxWords_len_le := by
                  dsimp only
                  have h1 := hinv.hxWords_len_le
                  simp only [hud_true, ↓reduceIte] at h1 ⊢
                  by_cases hmem : decide (yCurr ∈ g.xWords) = true
                  · simp only [hmem, ↓reduceIte]; omega
                  · have hmem' : decide (yCurr ∈ g.xWords) = false := Bool.eq_false_iff.mpr hmem
                    simp only [hmem', Bool.false_eq_true, ↓reduceIte, List.length_cons]
                    omega
                hyWords_len_le := by
                  dsimp only
                  have h1 := hinv.hyWords_len_le
                  simp only [List.length_cons]
                  omega
                haliceX_sub := hinv.haliceX_sub
                haliceY_sub := hinv.haliceY_sub
                hx_axis := by
                  simp only [hxish_false, Bool.false_eq_true, ↓reduceIte]
                  rw [ite_eq_right_iff.mpr
                    (fun h ↦ False.elim (hyCurr_not_xW (of_decide_eq_true h)))]
                  rw [List.length_cons, hxax.1, hxax.2]
                  exact ⟨rfl, rfl⟩
                hy_axis := by
                  simp only [hyish, ↓reduceIte]
                  refine ⟨fun u hu ↦ ?_, fun idx hidx ↦ ?_, hyax.2.2⟩
                  · rcases List.mem_cons.mp hu with rfl | hu
                    · exact hyCurr_len
                    · exact hyax.1 u hu
                  · rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hidx) with hlt | rfl
                    · exact List.mem_cons.mpr (Or.inr (hyax.2.1 idx hlt))
                    · exact List.mem_cons_self
                htransp_xy := fun ht u hu hulen ↦ by
                  dsimp only at hu
                  simp only [decide_eq_true_eq, hyCurr_not_xW, ↓reduceIte] at hu
                  rcases List.mem_cons.mp hu with rfl | hu
                  · exact List.mem_cons_self
                  · exact List.mem_cons.mpr (Or.inr (hinv.htransp_xy ht u hu hulen))
                hredProgs_nodup := hinv.hredProgs_nodup
                hredProgs_sub := hinv.hredProgs_sub
                hredCells_sub := hinv.hredCells_sub
                hredCells_len := hinv.hredCells_len
                hanchor := by
                  dsimp only
                  rw [hanc_some]
                  have hbv1_pot' : gh.bobVert + 1 - gh.prevBobVert ≤
                      (g.xPos + 1 - ax) / reg.fOf g.c + g.curJ := by
                    simpa only [hud_true, ↓reduceIte] using hbv1_pot
                  have hrc_eq : redCountBelow (dedupCells g.redCells) ax ay (reg.fOf g.c)
                      g.curJ (g.xPos + 1 - ax) ≥
                      redCountBelow (dedupCells g.redCells) ax ay (reg.fOf g.c)
                        g.curJ (g.xPos - ax) :=
                    redCountBelow_mono (by omega)
                  have hbh_pot_d : gh.bobHoriz +
                    stairPotH (reg.fOf g.c) g.xPos g.yPos ax ay g.curJ ≤
                      (g.redProgs.length - 1) * ((2 ^ (g.n + g.c)) * (2 ^ g.s) /
                        ((2 ^ (g.n + g.c) * 2 ^ g.s / reg.fOf g.c).sqrt + 1)) +
                      redCountBelow (dedupCells g.redCells) ax ay (reg.fOf g.c) g.curJ
                        (g.xPos - ax) + gh.aliceUp * reg.fOf g.c := hbh_pot
                  refine ⟨hpos0, by omega, hj_lt, hmin, ?_, by omega, hbh_ge, har_ge, hpbv,
                    hay_le, hax_eq, hbv1_pot'⟩
                  rw [hpot_after 1]
                  omega
                hused_le := by
                  dsimp only
                  split_ifs at hused ⊢ <;> omega
                hbobVert_le := hbud1.1
                hbobHoriz_le := hbud1.2
                haliceUp_le := hinv.haliceUp_le
                haliceRight_le := hinv.haliceRight_le }
          · intro px hpx
            rcases List.mem_cons.mp hpx with rfl | hpx
            · by_cases htr : reg.isTransp g.c = true
              · simp only [htr, ↓reduceIte] at hpY_spec ⊢
                simp only [decide_eq_true_eq, hyCurr_not_xW, ↓reduceIte]
                refine ⟨?_, hpY_spec.2.1, List.mem_cons_self, ?_, ?_⟩
                · simpa only [Nat.add_assoc] using hpY_spec.1
                · rw [hpY_spec.2.2]
                · rw [hpY_spec.2.2]; omega
              · simp only [htr, Bool.false_eq_true, ↓reduceIte] at hpY_spec ⊢
                left
                refine ⟨?_, hpY_spec.2.1, List.mem_cons_self, hpY_spec.2.2 ▸ le_rfl, ?_⟩
                · exact hpY_spec.1
                · rw [hpY_spec.2.2]; exact Nat.lt_succ_self _
            · cases hpx
          · intro px hpx; cases hpx
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hud]
        have hud_false : reg.useDiag g.c = false := Bool.eq_false_iff.mpr hud
        have htr_false : reg.isTransp g.c = false := by
          cases reg <;> simp [SimRegime.useDiag_def] at hud <;> simp [SimRegime.isTransp_def, hud]
        have hnot_yW : yCurr ∉ g.yWords := hyish_false hyish
        have hyax := hinv.hy_axis
        simp only [hyish, ↓reduceIte] at hyax
        simp only [htr_false, Bool.false_eq_true, ↓reduceIte] at hpY_spec hused
        refine ⟨{ gh with bobVert := gh.bobVert + 1 }, ?_, ?_, ?_⟩
        · exact
            { hxPos_eq := by
                dsimp only
                have hx_eq := hinv.hxPos_eq
                simp only [hud_false, Bool.false_eq_true, ↓reduceIte] at hx_eq ⊢
                exact hx_eq
              hyPos_eq := by dsimp only; rw [hinv.hyPos_eq]; omega
              haliceX_nodup := hinv.haliceX_nodup
              haliceY_nodup := hinv.haliceY_nodup
              haliceX_sub_xWords := hinv.haliceX_sub_xWords
              haliceY_sub_yWords := fun u hu ↦
                List.mem_cons.mpr (Or.inr (hinv.haliceY_sub_yWords u hu))
              hxWords_nodup := hinv.hxWords_nodup
              hyWords_nodup := List.nodup_cons.mpr ⟨hnot_yW, hinv.hyWords_nodup⟩
              hxWords_len_le := by
                dsimp only
                have h1 := hinv.hxWords_len_le
                simp only [hud_false, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
                omega
              hyWords_len_le := by
                dsimp only
                have h1 := hinv.hyWords_len_le
                simp only [List.length_cons]
                omega
              haliceX_sub := hinv.haliceX_sub
              haliceY_sub := hinv.haliceY_sub
              hx_axis := hinv.hx_axis
              hy_axis := by
                simp only [hyish, ↓reduceIte]
                refine ⟨fun u hu ↦ ?_, fun idx hidx ↦ ?_, hyax.2.2⟩
                · rcases List.mem_cons.mp hu with rfl | hu
                  · exact hyCurr_len
                  · exact hyax.1 u hu
                · rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hidx) with hlt | rfl
                  · exact List.mem_cons.mpr (Or.inr (hyax.2.1 idx hlt))
                  · exact List.mem_cons_self
              htransp_xy := fun ht ↦ absurd ht (by simp [htr_false])
              hredProgs_nodup := hinv.hredProgs_nodup
              hredProgs_sub := hinv.hredProgs_sub
              hredCells_sub := hinv.hredCells_sub
              hredCells_len := hinv.hredCells_len
              hanchor := by
                dsimp only
                rw [hanc_some]
                have hbv1_pot' : gh.bobVert + 1 - gh.prevBobVert ≤
                    (g.xPos - ax) / reg.fOf g.c + g.curJ := by
                  simpa only [hud_false, Bool.false_eq_true, ↓reduceIte,
                    Nat.add_zero] using hbv1_pot
                have hbh_le' : gh.bobHoriz ≤
                    (g.redProgs.length - 1) * ((2 ^ (g.n + g.c)) * (2 ^ g.s) / Δ) +
                      redCountBelow (dedupCells g.redCells) ax ay (reg.fOf g.c) g.curJ
                        (g.xPos - ax) + gh.aliceUp * reg.fOf g.c :=
                  Nat.le_trans (Nat.le_add_right _ _) hbh_pot
                have hpot0 : stairPotH (reg.fOf g.c) g.xPos (g.yPos + 1) ax ay g.curJ = 0 := by
                  simpa only [Nat.add_zero] using hpot_after 0
                refine ⟨hpos0, hax_le, hj_lt, hmin, ?_, by omega, hbh_ge, har_ge, hpbv, hay_le,
                  hax_eq, hbv1_pot'⟩
                rw [hpot0]
                omega
              hused_le := by
                simp only [htr_false, Bool.false_eq_true, ↓reduceIte, hud_false] at hused ⊢
                omega
              hbobVert_le := hbud1.1
              hbobHoriz_le := hbud1.2
              haliceUp_le := hinv.haliceUp_le
              haliceRight_le := hinv.haliceRight_le }
        · intro px hpx
          simp only [htr_false, Bool.false_eq_true, ↓reduceIte]
          rcases List.mem_cons.mp hpx with rfl | hpx
          · left
            refine ⟨hpY_spec.1, hpY_spec.2.1, List.mem_cons_self, hpY_spec.2.2 ▸ le_rfl, ?_⟩
            rw [hpY_spec.2.2]
            exact Nat.lt_succ_self _
          · cases hpx
        · intro px hpx; cases hpx
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hyish]
      have htr_false : reg.isTransp g.c = false := by
        cases reg <;> simp [SimRegime.yIsH_def] at hyish <;> simp [SimRegime.isTransp_def, hyish]
      have hud_false : reg.useDiag g.c = false := by
        cases reg <;> simp [SimRegime.yIsH_def] at hyish <;> simp [SimRegime.useDiag_def, hyish]
      have hyax := hinv.hy_axis
      simp only [hyish, Bool.false_eq_true, ↓reduceIte] at hyax
      have hyWords_len_lt : g.yWords.length < 2 ^ (g.n + g.c + 1) := by
        have h1 : g.yPos < 2 ^ g.n := hypos_lt
        have h2 : 2 ^ g.n ≤ 2 ^ (g.n + g.c + 1) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      have hyFresh := freshWord_mem_and_not_mem hyWords_len_lt
      simp only [htr_false, Bool.false_eq_true, ↓reduceIte] at hpY_spec hused
      refine ⟨{ gh with bobVert := gh.bobVert + 1 }, ?_, ?_, ?_⟩
      · exact
          { hxPos_eq := by
              dsimp only
              have hx_eq := hinv.hxPos_eq
              simp only [hud_false, Bool.false_eq_true, ↓reduceIte] at hx_eq ⊢
              exact hx_eq
            hyPos_eq := by dsimp only; rw [hinv.hyPos_eq]; omega
            haliceX_nodup := hinv.haliceX_nodup
            haliceY_nodup := hinv.haliceY_nodup
            haliceX_sub_xWords := hinv.haliceX_sub_xWords
            haliceY_sub_yWords := fun u hu ↦
              List.mem_cons.mpr (Or.inr (hinv.haliceY_sub_yWords u hu))
            hxWords_nodup := hinv.hxWords_nodup
            hyWords_nodup := List.nodup_cons.mpr ⟨hyFresh.2, hinv.hyWords_nodup⟩
            hxWords_len_le := by
              dsimp only
              have h1 := hinv.hxWords_len_le
              simp only [hud_false, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
              omega
            hyWords_len_le := by
              dsimp only
              have h1 := hinv.hyWords_len_le
              simp only [List.length_cons]
              omega
            haliceX_sub := hinv.haliceX_sub
            haliceY_sub := hinv.haliceY_sub
            hx_axis := hinv.hx_axis
            hy_axis := by
              simp only [hyish, Bool.false_eq_true, ↓reduceIte]
              rw [List.length_cons, hyax.1, hyax.2]
              exact ⟨rfl, rfl⟩
            htransp_xy := fun ht ↦ absurd ht (by simp [htr_false])
            hredProgs_nodup := hinv.hredProgs_nodup
            hredProgs_sub := hinv.hredProgs_sub
            hredCells_sub := hinv.hredCells_sub
            hredCells_len := hinv.hredCells_len
            hanchor := by
              dsimp only
              rw [hanc_some]
              have hbv1_pot' : gh.bobVert + 1 - gh.prevBobVert ≤
                  (g.xPos - ax) / reg.fOf g.c + g.curJ := by
                simpa only [hud_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] using hbv1_pot
              have hbh_le' : gh.bobHoriz ≤
                  (g.redProgs.length - 1) * ((2 ^ (g.n + g.c)) * (2 ^ g.s) / Δ) +
                    redCountBelow (dedupCells g.redCells) ax ay (reg.fOf g.c) g.curJ
                      (g.xPos - ax) + gh.aliceUp * reg.fOf g.c :=
                Nat.le_trans (Nat.le_add_right _ _) hbh_pot
              have hpot0 : stairPotH (reg.fOf g.c) g.xPos (g.yPos + 1) ax ay g.curJ = 0 := by
                simpa only [Nat.add_zero] using hpot_after 0
              refine ⟨hpos0, hax_le, hj_lt, hmin, ?_, by omega, hbh_ge, har_ge, hpbv, hay_le,
                hax_eq, hbv1_pot'⟩
              rw [hpot0]
              omega
            hused_le := by
              simp only [htr_false, Bool.false_eq_true, ↓reduceIte, hud_false] at hused ⊢
              omega
            hbobVert_le := hbud1.1
            hbobHoriz_le := hbud1.2
            haliceUp_le := hinv.haliceUp_le
            haliceRight_le := hinv.haliceRight_le }
      · intro px hpx
        simp only [htr_false, Bool.false_eq_true, ↓reduceIte]
        rcases List.mem_cons.mp hpx with rfl | hpx
        · left
          refine ⟨hpY_spec.1, hpY_spec.2.1, List.mem_cons_self, hpY_spec.2.2 ▸ le_rfl, ?_⟩
          rw [hpY_spec.2.2]
          exact Nat.lt_succ_self _
        · cases hpx
      · intro px hpx; cases hpx
  | false =>
    have hb_ge := hb_spec.2 rfl
    have hpot_step : 1 + stairPotH (reg.fOf g.c) (g.xPos + 1) g.yPos ax ay g.curJ ≤
        stairPotH (reg.fOf g.c) g.xPos g.yPos ax ay g.curJ +
          (if (g.xPos, g.yPos) ∈ g.redCells then 1 else 0) := by
      rcases hb_ge with hlt | ⟨heq, hmem⟩
      · rw [stairPotH_bobRight_of_lt hf0 hax_le hlt]
        omega
      · have hs1 := @stairPotH_aliceRight (reg.fOf g.c) g.xPos g.yPos ax ay g.curJ hf0 hax_le
        have hzero : stairPotH (reg.fOf g.c) g.xPos g.yPos ax ay g.curJ = 0 :=
          stairPotH_eq_zero_of_le (by omega)
        simp only [hmem, ↓reduceIte]
        omega
    have hbh_pot' :
        gh.bobHoriz + 1 + stairPotH (reg.fOf g.c) (g.xPos + 1) g.yPos ax ay g.curJ ≤
          (g.redProgs.length - 1) * ((2 ^ (g.n + g.c)) * (2 ^ g.s) / Δ) +
            redCountBelow (dedupCells g.redCells) ax ay (reg.fOf g.c) g.curJ (g.xPos + 1 - ax) +
            gh.aliceUp * reg.fOf g.c := by
      rcases hb_ge with hlt | ⟨heq, hmem⟩
      · have hpot_eq := stairPotH_bobRight_of_lt hf0 hax_le hlt
        have hrc_mono := redCountBelow_mono (reds := dedupCells g.redCells) (ax := ax) (ay := ay)
          (f := reg.fOf g.c) (j := g.curJ) (show g.xPos - ax ≤ g.xPos + 1 - ax by omega)
        omega
      · have hs1 := @stairPotH_aliceRight (reg.fOf g.c) g.xPos g.yPos ax ay g.curJ hf0 hax_le
        have hzero : stairPotH (reg.fOf g.c) g.xPos g.yPos ax ay g.curJ = 0 :=
          stairPotH_eq_zero_of_le (by omega)
        have hcell : (ax + (g.xPos - ax), ay + (g.xPos - ax) / reg.fOf g.c + g.curJ) ∈
            dedupCells g.redCells := by
          rw [mem_dedupCells]
          have h1 : ax + (g.xPos - ax) = g.xPos := by omega
          have h2 : ay + (g.xPos - ax) / reg.fOf g.c + g.curJ = g.yPos := by omega
          rw [h1, h2]
          exact hmem
        have hrc_s := redCountBelow_succ_of_mem' hcell
        rw [show g.xPos + 1 - ax = (g.xPos - ax) + 1 by omega]
        omega
    have hbh1_tot : gh.bobHoriz + 1 ≤
        g.redProgs.length * ((2 ^ (g.n + g.c)) * (2 ^ g.s) / Δ) + gh.aliceUp * reg.fOf g.c := by
      have hrc1 := redCountBelow_le_of_redCells (n := g.n) (c := g.c) (s := g.s) (f := reg.fOf g.c)
        (Δ := Δ) hΔ hinv.hredCells_len hredProgs_le ax ay g.curJ (g.xPos + 1 - ax) hmin
      omega
    have hbv_pot' : gh.bobVert - gh.prevBobVert ≤
        (g.xPos + 1 - ax) / reg.fOf g.c + g.curJ := by
      have hdiv_le : (g.xPos - ax) / reg.fOf g.c ≤ (g.xPos + 1 - ax) / reg.fOf g.c :=
        Nat.div_le_div_right (by omega)
      omega
    have hbv0_eq_xPos :
        g.xPos + 1 = gh.aliceRight + (gh.bobHoriz + 1) +
          (if reg.useDiag g.c then gh.bobVert else 0) := by
      rw [hinv.hxPos_eq]
      omega
    have hbv0_tot : gh.bobVert ≤
        ((if reg.useDiag g.c then 2 else 1) * ((gh.bobHoriz + 1) + gh.aliceRight)) /
          reg.fOf g.c +
          (if reg.useDiag g.c then 2 else 1) * (g.redProgs.length * (Δ - 1)) :=
      bobVert_step_of_decl huseDiag hpos0 hj_lt hbv0_eq_xPos (by omega) hbv_ge (by omega) har_ge
        hpbv hax_eq hbv_pot'
    have hbud1 : gh.bobVert ≤ simKv reg k ∧ gh.bobHoriz + 1 ≤ simKh reg k := by
      have hmul_sub : g.redProgs.length * (Δ - 1) =
          g.redProgs.length * Nat.sqrt ((2 ^ (g.n + g.c)) * (2 ^ g.s) / reg.fOf g.c) := by
        simp [Δ]
      have hbv0_tot' := hbv0_tot
      rw [hmul_sub] at hbv0_tot'
      have h1 : g.redProgs.length ≤ 2 ^ (reg.sOf (reg.nAt k)) := hgs ▸ hredProgs_le
      have h2 : gh.bobHoriz + 1 ≤
          g.redProgs.length * ((2 ^ (reg.nAt k + reg.cAt k)) * (2 ^ (reg.sOf (reg.nAt k))) /
            (Nat.sqrt ((2 ^ (reg.nAt k + reg.cAt k)) * (2 ^ (reg.sOf (reg.nAt k))) /
              reg.fOf (reg.cAt k)) + 1)) + gh.aliceUp * reg.fOf (reg.cAt k) := by
        have hbh1' := hbh1_tot
        simp only [hgn, hgc, hgs, Δ] at hbh1'
        exact hbh1'
      have h3 : gh.bobVert ≤
          ((if reg.useDiag (reg.cAt k) then 2 else 1) * ((gh.bobHoriz + 1) + gh.aliceRight)) /
            reg.fOf (reg.cAt k) +
          (if reg.useDiag (reg.cAt k) then 2 else 1) *
            (g.redProgs.length * Nat.sqrt ((2 ^ (reg.nAt k + reg.cAt k)) *
              (2 ^ (reg.sOf (reg.nAt k))) / reg.fOf (reg.cAt k))) := by
        have hbv0'' := hbv0_tot'
        simp only [hgn, hgc, hgs] at hbv0''
        exact hbv0''
      exact bob_budget_of_bounds h1 hinv.haliceUp_le hinv.haliceRight_le h2 h3
    have hused := hinv.hused_le
    have hpX_idx_lt :
        (if reg.isTransp g.c then g.usedX + g.usedY else g.usedX) <
          (freeProgs reg.e (g.n + g.c - 1)).length := by
      by_cases htr : reg.isTransp g.c = true
      · simp only [htr, ↓reduceIte] at hused ⊢
        have htr_b := hbounds.2.2.2.2.2.1 (hgc ▸ htr)
        have hc0 : g.c = 0 := by
          cases reg <;> simp only [SimRegime.isTransp_def, decide_eq_true_eq] at htr <;>
            first | exact absurd htr (by decide) | exact htr
        have : gh.bobHoriz + 1 ≤ simKh reg k := hbud1.2
        have : gh.bobVert ≤ simKv reg k := hbud1.1
        rw [← hgn] at htr_b
        rw [hc0, Nat.add_zero]
        omega
      · simp only [htr, Bool.false_eq_true, ↓reduceIte] at hused ⊢
        have hb_x := hbounds.2.2.2.2.1
        have hbh1 : gh.bobHoriz + 1 ≤ simKh reg k := hbud1.2
        have hbv1 : gh.bobVert ≤ simKv reg k := hbud1.1
        rw [← hgn, ← hgc] at hb_x
        have h1 : g.usedX < (freeProgs reg.e (g.n + g.c - 1)).length := by
          by_cases hud : reg.useDiag g.c = true
          · simp only [hud, ↓reduceIte] at hused hb_x; omega
          · have hud' : reg.useDiag g.c = false := Bool.eq_false_iff.mpr hud
            simp only [hud', Bool.false_eq_true, ↓reduceIte] at hused hb_x; omega
        exact h1
    have hpX_spec := getD_mem_take_idx hpX_idx_lt
    set pX := (freeProgs reg.e (g.n + g.c - 1)).getD
      (if reg.isTransp g.c then g.usedX + g.usedY else g.usedX) []
    have hnot_wX :
        (if reg.xIsH g.c then (wordsOfLength (g.n + g.c)).getD g.xPos []
          else freshWord (g.n + g.c + 1) g.xWords) ∉ g.xWords ∧
        (reg.xIsH g.c = true →
          ((wordsOfLength (g.n + g.c)).getD g.xPos [] ∈ wordsOfLength (g.n + g.c)) ∧
          ((wordsOfLength (g.n + g.c)).getD g.xPos []).length = g.n + g.c) := by
      by_cases hxish : reg.xIsH g.c = true
      · simp only [hxish, ↓reduceIte]
        have hlen : g.xPos < (wordsOfLength (g.n + g.c)).length := by
          rw [length_wordsOfLength]; exact hxpos_lt.2.1 hxish
        have heq : (wordsOfLength (g.n + g.c)).getD g.xPos [] =
            (wordsOfLength (g.n + g.c))[g.xPos] := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some]
        have hmem : (wordsOfLength (g.n + g.c)).getD g.xPos [] ∈ wordsOfLength (g.n + g.c) :=
          heq ▸ List.getElem_mem hlen
        exact ⟨hxish_false hxish, fun _ ↦ ⟨hmem, mem_wordsOfLength.mp hmem⟩⟩
      · simp only [hxish, Bool.false_eq_true, ↓reduceIte]
        have hxWords_len_lt : g.xWords.length < 2 ^ (g.n + g.c + 1) := by
          have hxax := hinv.hx_axis
          simp only [hxish, Bool.false_eq_true, ↓reduceIte] at hxax
          omega
        exact ⟨(freshWord_mem_and_not_mem hxWords_len_lt).2, fun h ↦ absurd h (by simp)⟩
    have hwX_transp :
        reg.isTransp g.c = true →
        (if reg.xIsH g.c then (wordsOfLength (g.n + g.c)).getD g.xPos []
          else freshWord (g.n + g.c + 1) g.xWords).length ≠ g.n := by
      intro htr
      have hxish : reg.xIsH g.c = false := by
        cases reg <;> simp [SimRegime.isTransp_def] at htr; simp [SimRegime.xIsH_def, htr]
      simp only [hxish, Bool.false_eq_true, ↓reduceIte, length_freshWord]
      omega
    have hinv' :
        SimGameInvData reg cW cT k t
          { g with
            xPos := g.xPos + 1
            xWords :=
              (if reg.xIsH g.c then (wordsOfLength (g.n + g.c)).getD g.xPos []
                else freshWord (g.n + g.c + 1) g.xWords) :: g.xWords
            usedX := g.usedX + 1 }
          { gh with bobHoriz := gh.bobHoriz + 1 } aliceX aliceY emitU emitV :=
      { hxPos_eq := by dsimp only; rw [hinv.hxPos_eq]; omega
        hyPos_eq := hinv.hyPos_eq
        haliceX_nodup := hinv.haliceX_nodup
        haliceY_nodup := hinv.haliceY_nodup
        haliceX_sub_xWords := fun u hu ↦ List.mem_cons.mpr (Or.inr (hinv.haliceX_sub_xWords u hu))
        haliceY_sub_yWords := hinv.haliceY_sub_yWords
        hxWords_nodup := List.nodup_cons.mpr ⟨hnot_wX.1, hinv.hxWords_nodup⟩
        hyWords_nodup := hinv.hyWords_nodup
        hxWords_len_le := by
          dsimp only
          have h1 := hinv.hxWords_len_le
          simp only [List.length_cons]
          omega
        hyWords_len_le := hinv.hyWords_len_le
        haliceX_sub := hinv.haliceX_sub
        haliceY_sub := hinv.haliceY_sub
        hx_axis := by
          by_cases hxish : reg.xIsH g.c = true
          · simp only [hxish, ↓reduceIte]
            have hxax := hinv.hx_axis
            simp only [hxish, ↓reduceIte] at hxax
            refine ⟨fun u hu ↦ ?_, fun idx hidx ↦ ?_, hxax.2.2⟩
            · rcases List.mem_cons.mp hu with rfl | hu
              · exact (hnot_wX.2 hxish).2
              · exact hxax.1 u hu
            · rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hidx) with hlt | rfl
              · exact List.mem_cons.mpr (Or.inr (hxax.2.1 idx hlt))
              · exact List.mem_cons_self
          · simp only [hxish, Bool.false_eq_true, ↓reduceIte]
            have hxax := hinv.hx_axis
            simp only [hxish, Bool.false_eq_true, ↓reduceIte] at hxax
            rw [List.length_cons, hxax.1, hxax.2]
            exact ⟨rfl, rfl⟩
        hy_axis := hinv.hy_axis
        htransp_xy := fun ht u hu hulen ↦ by
          rcases List.mem_cons.mp hu with rfl | hu
          · exact absurd hulen (hwX_transp ht)
          · exact hinv.htransp_xy ht u hu hulen
        hredProgs_nodup := hinv.hredProgs_nodup
        hredProgs_sub := hinv.hredProgs_sub
        hredCells_sub := hinv.hredCells_sub
        hredCells_len := hinv.hredCells_len
        hanchor := by
          dsimp only
          rw [hanc_some]
          exact ⟨hpos0, by omega, hj_lt, hmin, hbh_pot', hbv_ge, by omega, har_ge, hpbv, hay_le,
            hax_eq, hbv_pot'⟩
        hused_le := by
          dsimp only
          split_ifs at hused ⊢ <;> omega
        hbobVert_le := hbud1.1
        hbobHoriz_le := hbud1.2
        haliceUp_le := hinv.haliceUp_le
        haliceRight_le := hinv.haliceRight_le }
    by_cases hsame : reg.sameMachine = true
    · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hsame))]
      refine ⟨{ gh with bobHoriz := gh.bobHoriz + 1 }, hinv', ?_, fun _ h ↦ by { cases h }⟩
      intro px hpx
      rcases List.mem_cons.mp hpx with rfl | hpx
      · by_cases htr : reg.isTransp g.c = true
        · simp only [htr, ↓reduceIte] at hpX_spec ⊢
          have hc0 : g.c = 0 := by
            cases reg <;> simp only [SimRegime.isTransp_def, decide_eq_true_eq] at htr <;>
              first | exact absurd htr (by decide) | exact htr
          have hpX_take : pX ∈ (freeProgs reg.e (g.n - 1)).take ((g.usedX + 1) + g.usedY) := by
            simpa only [hc0, Nat.add_zero, show g.usedX + g.usedY + 1 =
              g.usedX + 1 + g.usedY by omega]
              using hpX_spec.1
          have hpX_idx : (freeProgs reg.e (g.n - 1)).idxOf pX = g.usedX + g.usedY := by
            simpa only [hc0, Nat.add_zero] using hpX_spec.2.2
          have hpX_le : g.usedX + g.usedY ≤ (freeProgs reg.e (g.n - 1)).idxOf pX := by
            rw [hpX_idx]
          have hpX_lt : (freeProgs reg.e (g.n - 1)).idxOf pX < (g.usedX + 1) + g.usedY := by
            rw [hpX_idx]; omega
          refine ⟨hpX_take, hpX_spec.2.1, List.mem_cons_self, hpX_le, ?_⟩
          simp only [hc0, Nat.add_zero]
          exact hpX_lt
        · simp only [htr, Bool.false_eq_true, ↓reduceIte] at hpX_spec ⊢
          right
          refine ⟨hsame, hpX_spec.1, hpX_spec.2.1, List.mem_cons_self, ?_, ?_⟩
          · rw [hpX_spec.2.2]
          · rw [hpX_spec.2.2]; exact Nat.lt_succ_self _
      · cases hpx
    · have hsame_f : reg.sameMachine = false := Bool.eq_false_iff.mpr hsame
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hsame)]
      refine ⟨{ gh with bobHoriz := gh.bobHoriz + 1 }, hinv', fun _ h ↦ by { cases h }, ?_⟩
      intro px hpx
      rcases List.mem_cons.mp hpx with rfl | hpx
      · have htr_false : reg.isTransp g.c = false := by
          cases reg <;> simp [SimRegime.sameMachine_def] at hsame <;>
            simp [SimRegime.isTransp_def]
        simp only [htr_false, Bool.false_eq_true, ↓reduceIte] at hpX_spec
        refine ⟨hsame_f, hpX_spec.1, hpX_spec.2.1, List.mem_cons_self, ?_, ?_⟩
        · rw [hpX_spec.2.2]
        · rw [hpX_spec.2.2]; exact Nat.lt_succ_self _
      · cases hpx

private lemma stepCScanner_mono (reg : SimRegime) (cW cT : Nat.Partrec.Code) (t : ℕ)
    (g : SimGameData) (emitU emitV : List (List Bool × List Bool)) :
    let g' := stepCScanner reg cW cT t g emitU emitV
    g.usedX ≤ g'.usedX ∧ g.usedY ≤ g'.usedY ∧
    (∀ w ∈ g.xWords, w ∈ g'.xWords) ∧ (∀ w ∈ g.yWords, w ∈ g'.yWords) := by
  dsimp only
  have haddY (g₀ : SimGameData) (w : List Bool) :
      g₀.usedX ≤ (addYWord reg g₀ w).usedX ∧ g₀.usedY ≤ (addYWord reg g₀ w).usedY ∧
      (∀ u ∈ g₀.xWords, u ∈ (addYWord reg g₀ w).xWords) ∧
      (∀ u ∈ g₀.yWords, u ∈ (addYWord reg g₀ w).yWords) := by
    rw [addYWord_def]
    split_ifs <;> exact ⟨le_rfl, le_rfl, fun _ h ↦ by simp [h], fun _ h ↦ by simp [h]⟩
  have haddX (g₀ : SimGameData) (w : List Bool) :
      g₀.usedX ≤ (addXWord reg g₀ w).usedX ∧ g₀.usedY ≤ (addXWord reg g₀ w).usedY ∧
      (∀ u ∈ g₀.xWords, u ∈ (addXWord reg g₀ w).xWords) ∧
      (∀ u ∈ g₀.yWords, u ∈ (addXWord reg g₀ w).yWords) := by
    rw [addXWord_def]
    split_ifs <;> exact ⟨le_rfl, le_rfl, fun _ h ↦ by simp [h], fun _ h ↦ by simp [h]⟩
  rw [stepCScanner_def]
  dsimp only
  split_ifs
  · rw [stepCScannerYCW_def]; dsimp only
    split_ifs
    · exact ⟨le_rfl, le_rfl, fun _ h ↦ h, fun _ h ↦ h⟩
    · rcases evalPlainStep _ _ _ _ with _ | w
      · exact ⟨le_rfl, le_rfl, fun _ h ↦ h, fun _ h ↦ h⟩
      · exact haddY { g with yCWIdx := g.yCWIdx + 1 } w
  · rw [stepCScannerXCW_def]; dsimp only
    split_ifs
    · exact ⟨le_rfl, le_rfl, fun _ h ↦ h, fun _ h ↦ h⟩
    · exact ⟨le_rfl, le_rfl, fun _ h ↦ h, fun _ h ↦ h⟩
    · rcases evalPlainStep _ _ _ _ with _ | w
      · exact ⟨le_rfl, le_rfl, fun _ h ↦ h, fun _ h ↦ h⟩
      · exact haddX { g with xCWIdx := g.xCWIdx + 1 } w
  · rw [stepCScannerYEmit_def]; dsimp only
    split_ifs
    · exact haddY { g with yEmitIdx := g.yEmitIdx + 1 } _
    · exact ⟨le_rfl, le_rfl, fun _ h ↦ h, fun _ h ↦ h⟩
  · rw [stepCScannerXEmit_def]; dsimp only
    split_ifs
    · exact ⟨le_rfl, le_rfl, fun _ h ↦ h, fun _ h ↦ h⟩
    · exact haddX { g with xEmitIdx := g.xEmitIdx + 1 } _
    · exact ⟨le_rfl, le_rfl, fun _ h ↦ h, fun _ h ↦ h⟩
    · exact haddX { g with xEmitIdx := g.xEmitIdx + 1 } _
    · exact ⟨le_rfl, le_rfl, fun _ h ↦ h, fun _ h ↦ h⟩
  · rw [stepCScannerRed_def]; dsimp only
    rcases List.find? _ _ with _ | q <;> exact ⟨le_rfl, le_rfl, fun _ h ↦ h, fun _ h ↦ h⟩

private lemma stepBobMove_mono (reg : SimRegime) (g : SimGameData) (b : Bool) :
    let g' := (stepBobMove reg g b).1
    g.usedX ≤ g'.usedX ∧ g.usedY ≤ g'.usedY ∧
    (∀ w ∈ g.xWords, w ∈ g'.xWords) ∧ (∀ w ∈ g.yWords, w ∈ g'.yWords) := by
  dsimp only
  rw [stepBobMove_def]
  dsimp only
  cases b
  · by_cases hsame : reg.sameMachine = true
    · simp only [hsame, ↓reduceIte]
      exact ⟨Nat.le_succ _, le_rfl, fun _ h ↦ List.mem_cons.mpr (Or.inr h), fun _ h ↦ h⟩
    · simp only [hsame, Bool.false_eq_true, ↓reduceIte]
      exact ⟨Nat.le_succ _, le_rfl, fun _ h ↦ List.mem_cons.mpr (Or.inr h), fun _ h ↦ h⟩
  · by_cases hyish : reg.yIsH g.c = true
    · simp only [hyish, ↓reduceIte]
      by_cases hud : reg.useDiag g.c = true
      · simp only [hud, ↓reduceIte]
        by_cases hcond :
            (!reg.isTransp g.c && decide ((wordsOfLength g.n).getD g.yPos [] ∈ g.xWords)) = true
        · simp only [hcond, ↓reduceIte]
          exact ⟨Nat.le_succ _, Nat.le_succ _,
            fun _ h ↦ List.mem_cons.mpr (Or.inr h), fun _ h ↦ List.mem_cons.mpr (Or.inr h)⟩
        · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
          by_cases hmem : decide ((wordsOfLength g.n).getD g.yPos [] ∈ g.xWords) = true
          · simp only [hmem, ↓reduceIte]
            exact ⟨le_rfl, Nat.le_succ _, fun _ h ↦ h, fun _ h ↦ List.mem_cons.mpr (Or.inr h)⟩
          · simp only [hmem, Bool.false_eq_true, ↓reduceIte]
            exact ⟨le_rfl, Nat.le_succ _,
              fun _ h ↦ List.mem_cons.mpr (Or.inr h), fun _ h ↦ List.mem_cons.mpr (Or.inr h)⟩
      · simp only [hud, Bool.false_eq_true, ↓reduceIte]
        exact ⟨le_rfl, Nat.le_succ _, fun _ h ↦ h, fun _ h ↦ List.mem_cons.mpr (Or.inr h)⟩
    · simp only [hyish, Bool.false_eq_true, ↓reduceIte]
      exact ⟨le_rfl, Nat.le_succ _, fun _ h ↦ h, fun _ h ↦ List.mem_cons.mpr (Or.inr h)⟩

theorem stepGameAtom_inv {reg : SimRegime} {cW cT : Nat.Partrec.Code} {k t : ℕ}
    {g : SimGameData} {gh : SimGhost} {aliceX aliceY : List (List Bool)}
    {emitU emitV : List (List Bool × List Bool)}
    (hinv : SimGameInvData reg cW cT k t g gh aliceX aliceY emitU emitV)
    (hemitU : (emitU.map Prod.fst).Nodup) (hemitV : (emitV.map Prod.fst).Nodup)
    (hgn : g.n = reg.nAt k) (hgc : g.c = reg.cAt k) (hgs : g.s = reg.sOf (reg.nAt k)) :
    let res := stepGameAtom reg cW cT t g emitU emitV
    ∃ gh' aliceX' aliceY',
      SimGameInvData reg cW cT k t res.1 gh' aliceX' aliceY' emitU emitV ∧
      (∀ px ∈ res.2.1,
        if reg.isTransp g.c then
          px.1 ∈ (freeProgs reg.e (g.n - 1)).take (res.1.usedX + res.1.usedY) ∧
          ¬ List.replicate reg.e false <+: px.1 ∧
          px.2 ∈ res.1.xWords ∧
          g.usedX + g.usedY ≤ (freeProgs reg.e (g.n - 1)).idxOf px.1 ∧
          (freeProgs reg.e (g.n - 1)).idxOf px.1 < res.1.usedX + res.1.usedY
        else
          (px.1 ∈ (freeProgs reg.e (g.n - 1)).take res.1.usedY ∧
            ¬ List.replicate reg.e false <+: px.1 ∧
            px.2 ∈ res.1.yWords ∧
            g.usedY ≤ (freeProgs reg.e (g.n - 1)).idxOf px.1 ∧
            (freeProgs reg.e (g.n - 1)).idxOf px.1 < res.1.usedY) ∨
          (reg.sameMachine = true ∧
            px.1 ∈ (freeProgs reg.e (g.n + g.c - 1)).take res.1.usedX ∧
            ¬ List.replicate reg.e false <+: px.1 ∧
            px.2 ∈ res.1.xWords ∧
            g.usedX ≤ (freeProgs reg.e (g.n + g.c - 1)).idxOf px.1 ∧
            (freeProgs reg.e (g.n + g.c - 1)).idxOf px.1 < res.1.usedX)) ∧
      (∀ px ∈ res.2.2,
        reg.sameMachine = false ∧
        px.1 ∈ (freeProgs reg.e (g.n + g.c - 1)).take res.1.usedX ∧
        ¬ List.replicate reg.e false <+: px.1 ∧
        px.2 ∈ res.1.xWords ∧
        g.usedX ≤ (freeProgs reg.e (g.n + g.c - 1)).idxOf px.1 ∧
        (freeProgs reg.e (g.n + g.c - 1)).idxOf px.1 < res.1.usedX) ∧
      g.usedX ≤ res.1.usedX ∧ g.usedY ≤ res.1.usedY ∧
      (∀ w ∈ g.xWords, w ∈ res.1.xWords) ∧ (∀ w ∈ g.yWords, w ∈ res.1.yWords) := by
  have hxpos_lt := xPos_lt_of_inv hinv hgn hgc
  have hypos_lt := yPos_lt_of_inv hinv hgn
  rw [stepGameAtom_def]
  dsimp only
  by_cases hxcond :
      (reg.xIsH g.c && decide ((wordsOfLength (g.n + g.c)).getD g.xPos [] ∈ g.xWords)) = true
  · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hxcond))]
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hxcond
    have hxish : reg.xIsH g.c = true := hxcond.1
    have hxmem : (wordsOfLength (g.n + g.c)).getD g.xPos [] ∈ g.xWords := hxcond.2
    have hxax := hinv.hx_axis
    simp only [hxish, ↓reduceIte] at hxax
    have hud_false : reg.useDiag g.c = false := by
      cases reg <;> simp [SimRegime.xIsH_def] at hxish
      · simp [SimRegime.useDiag_def]
      · simp [SimRegime.useDiag_def]; omega
    have hlen_x : g.xPos < (wordsOfLength (g.n + g.c)).length := by
      rw [length_wordsOfLength]; exact hxpos_lt.2.1 hxish
    have hx_sub : gh.aliceRight + 1 ≤ aliceX.length := by
      classical
      let fMap : ℕ → List Bool := fun idx ↦ (wordsOfLength (g.n + g.c)).getD idx []
      have hinj : Set.InjOn fMap (Finset.range (g.xPos + 1) : Set ℕ) := by
        intro i hi j hj hij
        simp only [Finset.coe_range, Set.mem_Iio] at hi hj
        have hi_lt : i < (wordsOfLength (g.n + g.c)).length := by omega
        have hj_lt : j < (wordsOfLength (g.n + g.c)).length := by omega
        have heqi : fMap i = (wordsOfLength (g.n + g.c))[i] := by
          dsimp [fMap]
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_lt, Option.getD_some]
        have heqj : fMap j = (wordsOfLength (g.n + g.c))[j] := by
          dsimp [fMap]
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_lt, Option.getD_some]
        rw [heqi, heqj] at hij
        exact (nodup_wordsOfLength (g.n + g.c)).getElem_inj_iff.mp hij
      have himg : Set.MapsTo fMap (Finset.range (g.xPos + 1) : Set ℕ)
          (g.xWords.toFinset : Set (List Bool)) := by
        intro idx hidx
        simp only [Finset.coe_range, Set.mem_Iio] at hidx
        simp only [Finset.mem_coe, List.mem_toFinset, fMap]
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hidx) with hlt | rfl
        · exact hxax.2.1 idx hlt
        · exact hxmem
      have hcard : g.xPos + 1 ≤ g.xWords.length := by
        calc g.xPos + 1
            = (Finset.range (g.xPos + 1)).card := (Finset.card_range _).symm
          _ ≤ g.xWords.toFinset.card := Finset.card_le_card_of_injOn fMap himg hinj
          _ = g.xWords.length := List.toFinset_card_of_nodup hinv.hxWords_nodup
      have hlen_le := hinv.hxWords_len_le
      have hxpos_eq := hinv.hxPos_eq
      simp only [hud_false, Bool.false_eq_true, ↓reduceIte] at hlen_le hxpos_eq
      omega
    refine ⟨{ gh with aliceRight := gh.aliceRight + 1 }, aliceX, aliceY, ?_,
      fun _ h ↦ by { cases h }, fun _ h ↦ by { cases h },
      le_rfl, le_rfl, fun _ h ↦ h, fun _ h ↦ h⟩
    refine simGameInvData_aliceRight_step hinv hemitU hemitV hgn hgc rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl hinv.hxWords_nodup hinv.hyWords_nodup hinv.hxWords_len_le
      hinv.hyWords_len_le hinv.haliceX_nodup hinv.haliceX_sub
      hinv.haliceX_sub_xWords hinv.haliceY_sub_yWords ?_ hinv.hy_axis hinv.htransp_xy
    dsimp only
    simp only [hxish, ↓reduceIte]
    refine ⟨hxax.1, fun idx hidx ↦ ?_, hx_sub⟩
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hidx) with hlt | rfl
    · exact hxax.2.1 idx hlt
    · exact hxmem
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hxcond]
    by_cases hycond :
        (reg.yIsH g.c && decide ((wordsOfLength g.n).getD g.yPos [] ∈ g.yWords)) = true
    · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hycond))]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hycond
      have hyish : reg.yIsH g.c = true := hycond.1
      have hymem : (wordsOfLength g.n).getD g.yPos [] ∈ g.yWords := hycond.2
      have hyax := hinv.hy_axis
      simp only [hyish, ↓reduceIte] at hyax
      have hlen_y : g.yPos < (wordsOfLength g.n).length := by
        rw [length_wordsOfLength]; exact hypos_lt
      have hy_sub : gh.aliceUp + 1 ≤ aliceY.length := by
        classical
        let fMap : ℕ → List Bool := fun idx ↦ (wordsOfLength g.n).getD idx []
        have hinj : Set.InjOn fMap (Finset.range (g.yPos + 1) : Set ℕ) := by
          intro i hi j hj hij
          simp only [Finset.coe_range, Set.mem_Iio] at hi hj
          have hi_lt : i < (wordsOfLength g.n).length := by omega
          have hj_lt : j < (wordsOfLength g.n).length := by omega
          have heqi : fMap i = (wordsOfLength g.n)[i] := by
            dsimp [fMap]
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_lt, Option.getD_some]
          have heqj : fMap j = (wordsOfLength g.n)[j] := by
            dsimp [fMap]
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_lt, Option.getD_some]
          rw [heqi, heqj] at hij
          exact (nodup_wordsOfLength g.n).getElem_inj_iff.mp hij
        have himg : Set.MapsTo fMap (Finset.range (g.yPos + 1) : Set ℕ)
            (g.yWords.toFinset : Set (List Bool)) := by
          intro idx hidx
          simp only [Finset.coe_range, Set.mem_Iio] at hidx
          simp only [Finset.mem_coe, List.mem_toFinset, fMap]
          rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hidx) with hlt | rfl
          · exact hyax.2.1 idx hlt
          · exact hymem
        have hcard : g.yPos + 1 ≤ g.yWords.length := by
          calc g.yPos + 1
              = (Finset.range (g.yPos + 1)).card := (Finset.card_range _).symm
            _ ≤ g.yWords.toFinset.card := Finset.card_le_card_of_injOn fMap himg hinj
            _ = g.yWords.length := List.toFinset_card_of_nodup hinv.hyWords_nodup
        have hlen_le := hinv.hyWords_len_le
        have hypos_eq := hinv.hyPos_eq
        omega
      refine ⟨{ gh with aliceUp := gh.aliceUp + 1 }, aliceX, aliceY, ?_,
        fun _ h ↦ by { cases h }, fun _ h ↦ by { cases h },
        le_rfl, le_rfl, fun _ h ↦ h, fun _ h ↦ h⟩
      refine simGameInvData_aliceUp_step hinv hemitU hgn rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        hinv.hxWords_nodup hinv.hyWords_nodup hinv.hxWords_len_le hinv.hyWords_len_le
        hinv.haliceY_nodup hinv.haliceY_sub hinv.haliceX_sub_xWords
        hinv.haliceY_sub_yWords hinv.hx_axis ?_ hinv.htransp_xy
      dsimp only
      simp only [hyish, ↓reduceIte]
      refine ⟨hyax.1, fun idx hidx ↦ ?_, hy_sub⟩
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hidx) with hlt | rfl
      · exact hyax.2.1 idx hlt
      · exact hymem
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hycond]
      simp only [Bool.and_eq_true, decide_eq_true_eq, not_and] at hxcond hycond
      cases hbm : oneStepBobMove g.redCells g.anchor (reg.fOf g.c) g.curJ g.xPos g.yPos with
      | none =>
        obtain ⟨gh', aliceX', aliceY', hinv'⟩ :=
          stepCScanner_inv hinv hemitU hemitV hgn hgc hgs
        exact ⟨gh', aliceX', aliceY', hinv',
          fun _ h ↦ by { cases h }, fun _ h ↦ by { cases h },
          stepCScanner_mono reg cW cT t g emitU emitV⟩
      | some b =>
        cases hga : g.anchor with
        | none =>
          rw [oneStepBobMove_def, hga] at hbm
          cases hbm
        | some anc =>
          rcases anc with ⟨ax, ay⟩
          rw [oneStepBobMove_def, hga] at hbm
          dsimp only at hbm
          have hb_spec :
              let f := reg.fOf g.c
              let yT := ay + (g.xPos - ax) / f + g.curJ
              (b = true → g.yPos < yT) ∧
              (b = false → yT < g.yPos ∨ (yT = g.yPos ∧ (g.xPos, g.yPos) ∈ g.redCells)) := by
            by_cases h1 : g.yPos < ay + (g.xPos - ax) / reg.fOf g.c + g.curJ
            · simp only [h1, ↓reduceIte] at hbm
              have hb : b = true := by cases hbm; rfl
              subst hb
              exact ⟨fun _ ↦ h1, fun h ↦ by { cases h }⟩
            · simp only [h1, ↓reduceIte] at hbm
              by_cases h2 : ay + (g.xPos - ax) / reg.fOf g.c + g.curJ < g.yPos
              · simp only [h2, ↓reduceIte] at hbm
                have hb : b = false := by cases hbm; rfl
                subst hb
                exact ⟨fun h ↦ by { cases h }, fun _ ↦ Or.inl h2⟩
              · simp only [h2, ↓reduceIte] at hbm
                by_cases h3 : (g.xPos, g.yPos) ∈ g.redCells
                · simp only [h3, ↓reduceIte] at hbm
                  have hb : b = false := by cases hbm; rfl
                  subst hb
                  exact ⟨fun h ↦ by { cases h }, fun _ ↦ Or.inr ⟨by omega, h3⟩⟩
                · simp only [h3, ↓reduceIte] at hbm
                  cases hbm
          obtain ⟨gh', hinv', hU', hV'⟩ :=
            stepBobMove_inv hinv hgn hgc hgs hxcond hycond hga hb_spec
          exact ⟨gh', aliceX, aliceY, hinv', hU', hV', stepBobMove_mono reg g b⟩

end Papers.arxiv_2307_04530
