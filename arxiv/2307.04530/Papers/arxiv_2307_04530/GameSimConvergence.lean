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

public import Papers.arxiv_2307_04530.GameSimWords

/-!
# Per-Game Convergence, Limit Characterization, and Diagonalization

This module completes the analysis of `runSim reg cW cT`: it proves completeness of the tracked
word lists `g.yWords` and `g.xWords` after stabilization, identifies the converged board
coordinates `(g.xPos, g.yPos)` with the exact target and conditioning objects
($N^U_n, N^V_{n+c}, H^U_n, H^V_{n+c}, N^U_{n+c}, H^U_{n+c}$), and establishes the total-complexity
lower bound `reg.sOf (reg.nAt k) ≤ totalComplexityCondOn (evalPlainCode cT) target cond`.

## Main declarations

* `simTarget`, `simCond`: the target and conditioning encodings for game `k` in regime `reg`.
* `simGame_yWords_eq`, `simGame_xWords_eq`: completeness and soundness of `g.yWords` and
  `g.xWords` at stabilization time `T`.
* `simGame_limit_coords`: exact correspondence between `(g.xPos, g.yPos)` and `redInputs` /
  `redCellOf` for `simTarget` and `simCond`.
* `simGame_avoid_red_limit`: diagonalization lower bound against all short total `cT`-programs.
-/

public section

namespace Papers.arxiv_2307_04530
open Computability PaperLib.Computability

private lemma list_filter_prefix_length_le {α : Type*} {l₁ l₂ : List α} (p : α → Bool)
    (hpref : l₁ <+: l₂) : (l₁.filter p).length ≤ (l₂.filter p).length := by
  obtain ⟨r, rfl⟩ := hpref
  rw [List.filter_append, List.length_append]
  exact Nat.le_add_right _ _

private lemma list_filter_prefix_getD {α : Type*} {l₁ l₂ : List α} (p : α → Bool)
    (hpref : l₁ <+: l₂) {i : ℕ} (hi : i < (l₁.filter p).length) (d : α) :
    (l₂.filter p).getD i d = (l₁.filter p).getD i d := by
  obtain ⟨r, rfl⟩ := hpref
  rw [List.filter_append, List.getD_eq_getElem?_getD, List.getElem?_append_left hi,
    ← List.getD_eq_getElem?_getD]

private lemma list_find?_eq_some_of_getElem {α : Type*} (l : List α) (p : α → Bool) :
    ∀ {i : ℕ} (hi : i < l.length), p l[i] = true →
      (∀ j < i, ∀ (hj : j < l.length), p l[j] = false) →
      l.find? p = some l[i] := by
  induction l with
  | nil => intro i hi; simp at hi
  | cons x xs ih =>
    intro i hi hpi hprev
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero] at hpi ⊢
      simp [hpi]
    | succ i =>
      have h0 : p x = false := hprev 0 (Nat.zero_lt_succ i) (by simp)
      simp only [List.find?_cons, h0]
      exact ih (Nat.lt_of_succ_lt_succ hi) hpi fun j hj hj' ↦
        hprev (j + 1) (Nat.succ_lt_succ hj) (Nat.succ_lt_succ hj')

/-! ## Word-List Completeness at Stabilization -/

/-- Exact completeness and soundness of `g.yWords` (and `g.xWords` in the transposed `.nh`
`c = 0` case) at stabilization time `T`. -/
theorem simGame_yWords_eq {reg : SimRegime} {cW cT : Nat.Partrec.Code}
    {k T : ℕ} (hT : ∀ t' ≥ T, GameCoreEq (simGameAt reg cW cT k t') (simGameAt reg cW cT k T)) :
    let g := simGameAt reg cW cT k T
    let n := reg.nAt k
    (∀ w : List Bool,
      plainComplexityOn (simMachineU reg cW cT) w < n →
      (reg.isTransp g.c = true → w ∈ g.xWords) ∧
      (reg.yIsH g.c = true → w.length = n → w ∈ g.yWords) ∧
      (reg.yIsH g.c = false → w ∈ g.yWords)) ∧
    (∀ w ∈ g.yWords, plainComplexityOn (simMachineU reg cW cT) w < n) ∧
    (reg.isTransp g.c = true →
      ∀ w ∈ g.xWords, plainComplexityOn (simMachineU reg cW cT) w < n) := by
  intro g n
  have hgn : g.n = n := (simGameAt_params reg cW cT k T).1
  have hgc : g.c = reg.cAt k := (simGameAt_params reg cW cT k T).2.1
  have hn_ge := SimRegime.nAt_ge reg k
  have he_le : reg.e ≤ n := by
    cases reg <;> simp [SimRegime.e_def] <;> dsimp only at hn_ge <;> omega
  have hL_pos : 0 < (progsLengthLt (n - reg.e)).length := by
    rw [length_progsLengthLt]
    have : 2 ^ 1 ≤ 2 ^ (n - reg.e) := Nat.pow_le_pow_right (by decide) (by
      cases reg <;> simp [SimRegime.e_def] <;> dsimp only at hn_ge <;> omega)
    omega
  have hsound := simGame_words_sound reg cW cT k T
  refine ⟨?_, hsound.1, ?_⟩
  · intro w hw
    rw [simMachineU_plainComplexity_lt_iff he_le] at hw
    rcases hw with ⟨q, hq, hmem⟩ | ⟨t₀, p, hplen, hmem⟩
    · obtain ⟨t₁, ht₁_mem⟩ := exists_mem_evalPlainStep_of_mem_evalPlainCode hmem
      have ha : (progsLengthLt (n - reg.e)).idxOf q < (progsLengthLt (n - reg.e)).length :=
        List.idxOf_lt_length_of_mem hq
      obtain ⟨t₂, ht₂_ge, ht₂_k, ht₂_r, ht₂_mod⟩ := eventually_yCWIdx_mod_eq hT
        (by rw [hgn]; exact hL_pos) (max T t₁)
        ((progsLengthLt (n - reg.e)).idxOf q) (le_max_left _ _) (by rw [hgn]; exact ha)
      have hcore2 := hT t₂ (by omega)
      have hsub := simGameAt_sub_core_eq hT (by omega : T ≤ t₂) ht₂_k
      rw [(stepCScanner_of_sub).1 ht₂_r, stepCScannerYCW_def] at hsub
      dsimp only at hsub
      have hne0 : (progsLengthLt ((simGameAt reg cW cT k t₂).n - reg.e)).length ≠ 0 := by
        rw [(simGameAt_params reg cW cT k t₂).1]; exact Nat.ne_of_gt hL_pos
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne0] at hsub
      have hq_eq : (progsLengthLt ((simGameAt reg cW cT k t₂).n - reg.e)).getD
          ((simGameAt reg cW cT k t₂).yCWIdx %
            (progsLengthLt ((simGameAt reg cW cT k t₂).n - reg.e)).length) [] = q := by
        have hgnt2 : (simGameAt reg cW cT k t₂).n = n := (simGameAt_params reg cW cT k t₂).1
        rw [hgn] at ht₂_mod
        rw [hgnt2, ht₂_mod, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha,
          Option.getD_some, List.getElem_idxOf ha]
      have hstep2 : evalPlainStep cW q [] t₂ = some w :=
        evalPlainStep_mono (by omega : t₁ ≤ t₂) ht₁_mem
      rw [hq_eq, hstep2] at hsub
      have hadd := ((addYWord_with_yCWIdx reg (simGameAt reg cW cT k t₂) w _).symm).trans hsub
      have hinv2 := (simGameInvData_at reg cW cT k t₂).choose_spec.choose_spec.choose_spec
      have htr2 := hinv2.htransp_xy
      have hgnt2 : (simGameAt reg cW cT k t₂).n = n := (simGameAt_params reg cW cT k t₂).1
      have hgct2 : (simGameAt reg cW cT k t₂).c = reg.cAt k := (simGameAt_params reg cW cT k t₂).2.1
      have hcore2' := (GameCoreEq_def _ _).mp hcore2
      refine ⟨fun ht ↦ ?_, fun hyh hwl ↦ ?_, fun hyn ↦ ?_⟩
      · have hx := addYWord_stable_mem_x hadd (by rw [hgct2, ← hgc]; exact ht)
        rwa [hcore2'.2.2.2.2.2.1] at hx
      · have hsm := addYWord_stable_mem htr2 hadd (Or.inl (by rw [hgnt2]; exact hwl))
        have hy := hsm.2.1 (by rw [hgct2, ← hgc]; exact hyh)
        rwa [hcore2'.2.2.2.2.2.2.1] at hy
      · have hsm := addYWord_stable_mem htr2 hadd (Or.inr (by rw [hgct2, ← hgc]; exact hyn))
        have hy := hsm.2.2 (by rw [hgct2, ← hgc]; exact hyn)
        rwa [hcore2'.2.2.2.2.2.2.1] at hy
    · have hvalid := validEmissionPair_simEmitU reg cW cT t₀ hmem
      rw [ValidEmissionPair_def] at hvalid
      rcases hvalid with ⟨_, k₁, _, hk₁⟩
      have hlen1 := length_bounds_of_validEmissionPair_at hk₁
      have hn1 := SimRegime.nAt_ge reg k₁
      by_cases hk_lt : k₁ < k
      · have hsep := SimRegime.nAt_add_cAt_add_le reg hk_lt
        have hlt7 : p.length < n - 7 := by dsimp only [n] at *; omega
        let t₁ := max T t₀
        have hmem1 : (p, w) ∈ simEmitU reg cW cT t₁ :=
          simEmitU_mono_sub (le_max_right _ _) hmem
        have hmem_filt : (p, w) ∈ (simEmitU reg cW cT t₁).filter fun px ↦
            decide (px.1.length < (simGameAt reg cW cT k T).n - 7) :=
          List.mem_filter.mpr ⟨hmem1, decide_eq_true (by rw [hgn]; exact hlt7)⟩
        let rel := (simEmitU reg cW cT t₁).filter fun px ↦
          decide (px.1.length < (simGameAt reg cW cT k T).n - 7)
        let idx := rel.idxOf (p, w)
        have hidx_lt : idx < rel.length := List.idxOf_lt_length_of_mem hmem_filt
        obtain ⟨t₂, ht₂_ge, hyemit_ge⟩ :=
          eventually_yEmit_ge hT t₁ (le_max_left _ _) (idx + 1) (Nat.succ_le_of_lt hidx_lt)
        have hinv_e := simGameAt_yEmitIdx_inv reg cW cT k t₂ idx (by omega)
        have hcore2 := (GameCoreEq_def _ _).mp (hT t₂ (by omega))
        have hpref12 : simEmitU reg cW cT t₁ <+: simEmitU reg cW cT t₂ :=
          simEmitU_prefix_le ht₂_ge
        have hgnt2 : (simGameAt reg cW cT k t₂).n = (simGameAt reg cW cT k T).n := hcore2.1
        have hgct2 : (simGameAt reg cW cT k t₂).c = (simGameAt reg cW cT k T).c := hcore2.2.1
        have hget_rel : (((simEmitU reg cW cT t₂).filter fun px ↦
            decide (px.1.length < (simGameAt reg cW cT k t₂).n - 7)).getD idx ([], [])).2 = w := by
          rw [hgnt2, list_filter_prefix_getD _ hpref12 hidx_lt ([], []),
            List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_lt, Option.getD_some,
            List.getElem_idxOf hidx_lt]
        dsimp only at hinv_e
        rw [hget_rel, hgct2, hgnt2, hcore2.2.2.2.2.2.1, hcore2.2.2.2.2.2.2.1, hgn] at hinv_e
        exact hinv_e.2
      · by_cases hk_gt : k < k₁
        · have hsep := SimRegime.nAt_add_cAt_add_le reg hk_gt
          dsimp only [n] at *; omega
        · have hk₁_eq : k₁ = k := by omega
          have hmono_t₀ := simGameAt_mono_le (reg := reg) (cW := cW) (cT := cT) (k := k)
            (le_max_right T t₀)
          have hcore_max := (GameCoreEq_def _ _).mp (hT (max T t₀) (le_max_left _ _))
          dsimp only at hk₁
          rw [hk₁_eq, ← hgc] at hk₁
          simp only [↓reduceIte] at hk₁
          by_cases htr : reg.isTransp g.c = true
          · simp only [htr, ↓reduceIte] at hk₁
            have hxw_T : w ∈ g.xWords :=
              hcore_max.2.2.2.2.2.1 ▸ hmono_t₀.2.2.2.2.2.2.2.1 _ hk₁.2
            have hyw_T : w.length = n → w ∈ g.yWords := fun hwl ↦
              (simGameInvData_at reg cW cT k T).choose_spec.choose_spec.choose_spec.htransp_xy
                htr w hxw_T (by rw [hgn]; exact hwl)
            exact ⟨fun _ ↦ hxw_T, fun _ hwl ↦ hyw_T hwl, fun hyf ↦ by
              cases reg <;> simp [SimRegime.isTransp_def] at htr
              simp [SimRegime.yIsH_def, htr] at hyf⟩
          · simp only [htr, Bool.false_eq_true, ↓reduceIte] at hk₁
            rcases hk₁ with ⟨_, hw⟩ | ⟨hsame, hp, _⟩
            · have hyw_T : w ∈ g.yWords :=
                hcore_max.2.2.2.2.2.2.1 ▸ hmono_t₀.2.2.2.2.2.2.2.2 _ hw
              exact ⟨fun h ↦ absurd h htr, fun _ _ ↦ hyw_T, fun _ ↦ hyw_T⟩
            · have hp_len := length_of_mem_freeProgs_take hp
              have hc_pos : 0 < reg.cAt k := by
                cases reg with
                | nn | hh => simp [SimRegime.sameMachine_def] at hsame
                | hn => simp [SimRegime.cAt_def]
                | nh =>
                  rw [hgc, SimRegime.isTransp_def] at htr
                  simp only [decide_eq_true_eq] at htr
                  exact Nat.pos_of_ne_zero htr
              omega
  · intro htr w hw
    have hs := hsound.2 w hw
    cases reg with
    | nn | hh | hn =>
      rw [SimRegime.isTransp_def] at htr
      cases htr
    | nh =>
      rw [hgc, SimRegime.isTransp_def] at htr
      have hc0 : SimRegime.nh.cAt k = 0 := by simpa using htr
      change plainComplexityOn (simMachineU .nh cW cT) w < (SimRegime.nh.nAt k : ℕ∞)
      change plainComplexityOn (if SimRegime.nh.sameMachine then simMachineU .nh cW cT
        else simMachineV .nh cW cT) w < ↑(SimRegime.nh.nAt k) + ↑(SimRegime.nh.cAt k) at hs
      simpa [SimRegime.sameMachine_def, hc0] using hs

/-- Exact completeness (when non-transposed) and soundness of `g.xWords` at stabilization time `T`.
-/
theorem simGame_xWords_eq {reg : SimRegime} {cW cT : Nat.Partrec.Code}
    {k T : ℕ} (hT : ∀ t' ≥ T, GameCoreEq (simGameAt reg cW cT k t') (simGameAt reg cW cT k T)) :
    let g := simGameAt reg cW cT k T
    let n := reg.nAt k
    let c := reg.cAt k
    let M := if reg.sameMachine then simMachineU reg cW cT else simMachineV reg cW cT
    (reg.isTransp g.c = false →
      ∀ w : List Bool,
        plainComplexityOn M w < n + c →
        (reg.xIsH g.c = true → w.length = n + c → w ∈ g.xWords) ∧
        (reg.xIsH g.c = false → w ∈ g.xWords)) ∧
    (∀ w ∈ g.xWords, plainComplexityOn M w < n + c) := by
  intro g n c M
  have hgn : g.n = n := (simGameAt_params reg cW cT k T).1
  have hgc : g.c = reg.cAt k := (simGameAt_params reg cW cT k T).2.1
  have hn_ge := SimRegime.nAt_ge reg k
  have he_le : reg.e ≤ n + c := by
    cases reg <;> simp [SimRegime.e_def] <;> dsimp only at hn_ge <;> omega
  have hL_pos : 0 < (progsLengthLt (n + c - reg.e)).length := by
    rw [length_progsLengthLt]
    have : 2 ^ 1 ≤ 2 ^ (n + c - reg.e) := Nat.pow_le_pow_right (by decide) (by
      cases reg <;> simp [SimRegime.e_def] <;> dsimp only at hn_ge <;> omega)
    omega
  have hsound := simGame_words_sound reg cW cT k T
  refine ⟨?_, hsound.2⟩
  intro hnt w hw
  have hsplit : (∃ q ∈ progsLengthLt (n + c - reg.e), w ∈ evalPlainCode cW q []) ∨
      (∃ t₀ : ℕ, ∃ p : List Bool, p.length < n + c ∧
        (p, w) ∈ (if reg.sameMachine then simEmitU reg cW cT t₀ else simEmitV reg cW cT t₀)) := by
    rw [← Nat.cast_add] at hw
    by_cases hs : reg.sameMachine = true
    · simp only [M, hs, ↓reduceIte] at hw ⊢
      rwa [simMachineU_plainComplexity_lt_iff he_le] at hw
    · have hsf : reg.sameMachine = false := Bool.eq_false_iff.mpr hs
      simp only [M, hsf, Bool.false_eq_true, ↓reduceIte] at hw ⊢
      rwa [simMachineV_plainComplexity_lt_iff he_le] at hw
  rcases hsplit with ⟨q, hq, hmem⟩ | ⟨t₀, p, hplen, hmem⟩
  · obtain ⟨t₁, ht₁_mem⟩ := exists_mem_evalPlainStep_of_mem_evalPlainCode hmem
    have ha : (progsLengthLt (n + c - reg.e)).idxOf q <
        (progsLengthLt (n + c - reg.e)).length := List.idxOf_lt_length_of_mem hq
    obtain ⟨t₂, ht₂_ge, ht₂_k, ht₂_r, ht₂_mod⟩ := eventually_xCWIdx_mod_eq hT hnt
      (by rw [hgn, hgc]; exact hL_pos) (max T t₁)
      ((progsLengthLt (n + c - reg.e)).idxOf q) (le_max_left _ _) (by rw [hgn, hgc]; exact ha)
    have hcore2 := (GameCoreEq_def _ _).mp (hT t₂ (by omega))
    have hsub := simGameAt_sub_core_eq hT (by omega : T ≤ t₂) ht₂_k
    rw [(stepCScanner_of_sub).2.1 ht₂_r, stepCScannerXCW_def] at hsub
    dsimp only at hsub
    have hgnt2 : (simGameAt reg cW cT k t₂).n = n := (simGameAt_params reg cW cT k t₂).1
    have hgct2 : (simGameAt reg cW cT k t₂).c = c := (simGameAt_params reg cW cT k t₂).2.1
    have htr2 : reg.isTransp (simGameAt reg cW cT k t₂).c = false := by
      rw [hgct2]; change reg.isTransp (reg.cAt k) = false; rw [← hgc]; exact hnt
    have hne0 : (progsLengthLt ((simGameAt reg cW cT k t₂).n +
        (simGameAt reg cW cT k t₂).c - reg.e)).length ≠ 0 := by
      rw [hgnt2, hgct2]; exact Nat.ne_of_gt hL_pos
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by rw [htr2]; simp)] at hsub
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne0] at hsub
    have hq_eq : (progsLengthLt ((simGameAt reg cW cT k t₂).n +
        (simGameAt reg cW cT k t₂).c - reg.e)).getD
        ((simGameAt reg cW cT k t₂).xCWIdx %
          (progsLengthLt ((simGameAt reg cW cT k t₂).n +
            (simGameAt reg cW cT k t₂).c - reg.e)).length) [] = q := by
      rw [hgn, hgc] at ht₂_mod
      rw [hgnt2, hgct2, ht₂_mod, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha,
        Option.getD_some, List.getElem_idxOf ha]
    have hstep2 : evalPlainStep cW q [] t₂ = some w :=
      evalPlainStep_mono (by omega : t₁ ≤ t₂) ht₁_mem
    rw [hq_eq, hstep2] at hsub
    have hadd := ((addXWord_with_xCWIdx reg (simGameAt reg cW cT k t₂) w _).symm).trans hsub
    refine ⟨fun hxh hwl ↦ ?_, fun hxn ↦ ?_⟩
    · have hx := addXWord_stable_mem hadd (Or.inl (by rw [hgnt2, hgct2]; exact hwl))
      rwa [hcore2.2.2.2.2.2.1] at hx
    · have hxn' : reg.xIsH (simGameAt reg cW cT k t₂).c = false := by
        rw [hgct2]; change reg.xIsH (reg.cAt k) = false; rw [← hgc]; exact hxn
      have hx := addXWord_stable_mem hadd (Or.inr hxn')
      rwa [hcore2.2.2.2.2.2.1] at hx
  · have hvalid : ValidEmissionPair reg cW cT t₀ reg.sameMachine (p, w) := by
      by_cases hs : reg.sameMachine = true
      · simp only [hs, ↓reduceIte] at hmem
        simpa [hs] using validEmissionPair_simEmitU reg cW cT t₀ hmem
      · have hsf : reg.sameMachine = false := Bool.eq_false_iff.mpr hs
        simp only [hsf, Bool.false_eq_true, ↓reduceIte] at hmem
        simpa [hsf] using validEmissionPair_simEmitV reg cW cT t₀ hmem
    rw [ValidEmissionPair_def] at hvalid
    rcases hvalid with ⟨_, k₁, _, hk₁⟩
    have hlen1 := length_bounds_of_validEmissionPair_at hk₁
    have hn1 := SimRegime.nAt_ge reg k₁
    by_cases hk_lt : k₁ < k
    · have hsep := SimRegime.nAt_add_cAt_add_le reg hk_lt
      have hlt7 : p.length < n - 7 := by dsimp only [n] at *; omega
      let t₁ := max T t₀
      let src := fun t' ↦
        if reg.sameMachine then simEmitU reg cW cT t' else simEmitV reg cW cT t'
      have hmem1 : (p, w) ∈ src t₁ := by
        dsimp only [src]
        split_ifs at hmem ⊢
        · exact simEmitU_mono_sub (le_max_right _ _) hmem
        · exact simEmitV_mono_sub (le_max_right _ _) hmem
      let rel := (src t₁).filter fun px ↦
        decide (px.1.length < (simGameAt reg cW cT k T).n - 7)
      have hmem_filt : (p, w) ∈ rel :=
        List.mem_filter.mpr ⟨hmem1, decide_eq_true (by rw [hgn]; exact hlt7)⟩
      let idx := rel.idxOf (p, w)
      have hidx_lt : idx < rel.length := List.idxOf_lt_length_of_mem hmem_filt
      obtain ⟨t₂, ht₂_ge, hxemit_ge⟩ :=
        eventually_xEmit_ge hT hnt t₁ (le_max_left _ _) (idx + 1) (Nat.succ_le_of_lt hidx_lt)
      have hinv_e := simGameAt_xEmitIdx_inv reg cW cT k t₂ idx (by omega)
      have hcore2 := (GameCoreEq_def _ _).mp (hT t₂ (by omega))
      have hpref12 : src t₁ <+: src t₂ := by
        dsimp only [src]
        split_ifs
        · exact simEmitU_prefix_le ht₂_ge
        · exact simEmitV_prefix_le ht₂_ge
      have hgnt2 : (simGameAt reg cW cT k t₂).n = (simGameAt reg cW cT k T).n := hcore2.1
      have hgct2 : (simGameAt reg cW cT k t₂).c = (simGameAt reg cW cT k T).c := hcore2.2.1
      have hget_rel : (((src t₂).filter fun px ↦
          decide (px.1.length < (simGameAt reg cW cT k t₂).n - 7)).getD idx ([], [])).2 = w := by
        rw [hgnt2, list_filter_prefix_getD _ hpref12 hidx_lt ([], []),
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_lt, Option.getD_some,
          List.getElem_idxOf hidx_lt]
      dsimp only [src] at hget_rel
      dsimp only at hinv_e
      rw [hget_rel, hgct2, hgnt2, hcore2.2.2.2.2.2.1, hgn, hgc] at hinv_e
      have hinv_e' := hinv_e.2.2
      refine ⟨fun hxh hwl ↦ hinv_e'.1 (by rwa [← hgc]) hwl,
        fun hxn ↦ hinv_e'.2 (by rwa [← hgc])⟩
    · by_cases hk_gt : k < k₁
      · have hsep := SimRegime.nAt_add_cAt_add_le reg hk_gt
        dsimp only [n, c] at *; omega
      · have hk₁_eq : k₁ = k := by omega
        have hmono_t₀ := simGameAt_mono_le (reg := reg) (cW := cW) (cT := cT) (k := k)
          (le_max_right T t₀)
        have hcore_max := (GameCoreEq_def _ _).mp (hT (max T t₀) (le_max_left _ _))
        dsimp only at hk₁
        rw [hk₁_eq] at hk₁
        by_cases hs : reg.sameMachine = true
        · simp only [hs, ↓reduceIte] at hk₁ hmem
          rw [← hgc, hnt] at hk₁
          simp only [Bool.false_eq_true, ↓reduceIte] at hk₁
          rcases hk₁ with ⟨hp, _⟩ | ⟨_, _, hw⟩
          · have hplen_y : p.length = reg.nAt k - 1 := length_of_mem_freeProgs_take hp
            have hspec := emitU_yBranch_spec reg cW cT k t₀ hmem hplen_y
            cases reg with
            | nn | hh => simp [SimRegime.sameMachine_def] at hs
            | hn =>
              have hxw_T : w ∈ g.xWords :=
                hcore_max.2.2.2.2.2.1 ▸ hmono_t₀.2.2.2.2.2.2.2.1 _ (hspec.1 rfl)
              exact ⟨fun _ _ ↦ hxw_T, fun _ ↦ hxw_T⟩
            | nh =>
              have hc_pos : 0 < SimRegime.nh.cAt k := by
                rw [hgc, SimRegime.isTransp_def] at hnt
                simp only [decide_eq_false_iff_not] at hnt
                exact Nat.pos_of_ne_zero hnt
              have hwl := hspec.2 rfl hc_pos
              dsimp only at hwl
              have hxish_t : SimRegime.nh.xIsH g.c = true := by
                rw [hgc, SimRegime.xIsH_def]
                exact decide_eq_true hc_pos
              exact ⟨fun _ hwl' ↦ by dsimp only [n, c] at hwl'; omega,
                fun hxf ↦ by simp [hxish_t] at hxf⟩
          · have hxw_T : w ∈ g.xWords :=
              hcore_max.2.2.2.2.2.1 ▸ hmono_t₀.2.2.2.2.2.2.2.1 _ hw
            exact ⟨fun _ _ ↦ hxw_T, fun _ ↦ hxw_T⟩
        · have hsf : reg.sameMachine = false := Bool.eq_false_iff.mpr hs
          simp only [hsf, Bool.false_eq_true, ↓reduceIte] at hk₁
          have hxw_T : w ∈ g.xWords :=
            hcore_max.2.2.2.2.2.1 ▸ hmono_t₀.2.2.2.2.2.2.2.1 _ hk₁.2.2
          exact ⟨fun _ _ ↦ hxw_T, fun _ ↦ hxw_T⟩

/-! ## Target/Conditioning Encodings, Limit Coordinates, and Diagonalization -/

/-- Canonical target object encoding `encH U n` or `encN U n` for game `k` of `reg`. -/
noncomputable def simTarget (reg : SimRegime) (cW cT : Nat.Partrec.Code) (k : ℕ) : List Bool :=
  let U := simMachineU reg cW cT
  if reg.targetIsH then encH U (reg.nAt k) else encN U (reg.nAt k)

theorem simTarget_def (reg : SimRegime) (cW cT : Nat.Partrec.Code) (k : ℕ) :
    simTarget reg cW cT k =
      let U := simMachineU reg cW cT
      if reg.targetIsH then encH U (reg.nAt k) else encN U (reg.nAt k) := by rfl

/-- Canonical conditioning object encoding `encH M (n + c)` or `encN M (n + c)` for game `k`. -/
noncomputable def simCond (reg : SimRegime) (cW cT : Nat.Partrec.Code) (k : ℕ) : List Bool :=
  let M := if reg.sameMachine then simMachineU reg cW cT else simMachineV reg cW cT
  if reg.condIsH then encH M (reg.nAt k + reg.cAt k) else encN M (reg.nAt k + reg.cAt k)

theorem simCond_def (reg : SimRegime) (cW cT : Nat.Partrec.Code) (k : ℕ) :
    simCond reg cW cT k =
      let M := if reg.sameMachine then simMachineU reg cW cT else simMachineV reg cW cT
      if reg.condIsH then encH M (reg.nAt k + reg.cAt k) else encN M (reg.nAt k + reg.cAt k) := by
  rfl

private lemma simpleWordCount_eq_of_nodup_iff {M : List Bool → List Bool →. List Bool}
    {m pos : ℕ} {words : List (List Bool)}
    (hnodup : words.Nodup) (hlen : words.length = pos)
    (hiff : ∀ w : List Bool, w ∈ words ↔ plainComplexityOn M w < m) :
    pos = simpleWordCount M m := by
  classical
  have hfin : words.toFinset = (simpleWordList M m).toFinset := by
    ext w
    simp [hiff w]
  calc pos = words.length := hlen.symm
    _ = words.toFinset.card := (List.toFinset_card_of_nodup hnodup).symm
    _ = (simpleWordList M m).toFinset.card := by rw [hfin]
    _ = (simpleWordList M m).length := List.toFinset_card_of_nodup (nodup_simpleWordList M m)
    _ = simpleWordCount M m := by rw [simpleWordCount_def]

private lemma lexFirstIncompressible_eq_of_axis {M : List Bool → List Bool →. List Bool}
    {m pos : ℕ} {words : List (List Bool)}
    (hlt : pos < (wordsOfLength m).length)
    (hprev : ∀ idx < pos, (wordsOfLength m).getD idx [] ∈ words)
    (hcurr : (wordsOfLength m).getD pos [] ∉ words)
    (hiff : ∀ w : List Bool, w.length = m → (w ∈ words ↔ plainComplexityOn M w < m)) :
    lexFirstIncompressible M m = (wordsOfLength m).getD pos [] ∧
      (wordsOfLength m).idxOf (lexFirstIncompressible M m) = pos := by
  have hfind : ((wordsOfLength m).find? fun w ↦ cdecide ((m : ℕ∞) ≤ plainComplexityOn M w)) =
      some ((wordsOfLength m)[pos]) := by
    refine list_find?_eq_some_of_getElem (wordsOfLength m)
      (fun w ↦ cdecide ((m : ℕ∞) ≤ plainComplexityOn M w)) hlt ?_ ?_
    · rw [cdecide_eq_true_iff]
      by_contra hlt_c
      push Not at hlt_c
      have hwlen : (wordsOfLength m)[pos].length = m :=
        mem_wordsOfLength.mp (List.getElem_mem hlt)
      have hmem : (wordsOfLength m).getD pos [] ∈ words := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
        exact (hiff _ hwlen).mpr hlt_c
      exact hcurr hmem
    · intro j hj hjlen
      rw [cdecide_eq_false_iff, not_le]
      have hwlen : (wordsOfLength m)[j].length = m :=
        mem_wordsOfLength.mp (List.getElem_mem hjlen)
      have hmem : (wordsOfLength m)[j] ∈ words := by
        have hget := hprev j hj
        rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjlen, Option.getD_some] at hget
      exact (hiff _ hwlen).mp hmem
  have hlex : lexFirstIncompressible M m = (wordsOfLength m).getD pos [] := by
    rw [lexFirstIncompressible_def, hfind, Option.getD_some, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hlt, Option.getD_some]
  refine ⟨hlex, ?_⟩
  rw [hlex, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
  exact (nodup_wordsOfLength m).idxOf_getElem pos hlt

/-- At stabilization time `T`, the board coordinates `(g.xPos, g.yPos)` coincide with the exact
conditioning index and `redCellOf` target index of `(simTarget, simCond)`. -/
theorem simGame_limit_coords {reg : SimRegime} {cW cT : Nat.Partrec.Code}
    {k T : ℕ} (hT : ∀ t' ≥ T, GameCoreEq (simGameAt reg cW cT k t') (simGameAt reg cW cT k T)) :
    let g := simGameAt reg cW cT k T
    let n := reg.nAt k
    let c := reg.cAt k
    let condIdx := if reg.isTransp g.c then g.yPos else g.xPos
    condIdx < 2 ^ (n + c) ∧
    (redInputs reg n c).getD condIdx [] = simCond reg cW cT k ∧
    redCellOf reg n c condIdx (simTarget reg cW cT k) = some (g.xPos, g.yPos) := by
  intro g n c condIdx
  obtain ⟨gh, aX, aY, hinv⟩ := simGameInvData_at reg cW cT k T
  obtain ⟨hgn, hgc, _⟩ := simGameAt_params reg cW cT k T
  obtain ⟨t₀, ht₀_ge, ht₀_k, _⟩ := exists_pair_step_eq k T 0 (by omega)
  have hcore_step : GameCoreEq
      (stepGameAtom reg cW cT t₀ (simGameAt reg cW cT k t₀)
        (simEmitU reg cW cT t₀) (simEmitV reg cW cT t₀)).1
      (simGameAt reg cW cT k t₀) := by
    have h1 := (hT (t₀ + 1) (by omega)).trans (hT t₀ ht₀_ge).symm
    have hstep : simGameAt reg cW cT k (t₀ + 1) =
        (stepGameAtom reg cW cT t₀ (simGameAt reg cW cT k t₀)
          (simEmitU reg cW cT t₀) (simEmitV reg cW cT t₀)).1 := by
      have hs := simGameAt_succ_self reg cW cT t₀
      rwa [ht₀_k] at hs
    rwa [← hstep]
  have hsub_imp := stepGameAtom_sub_eq_implies hcore_step
  have hcore0 := (GameCoreEq_def _ _).mp (hT t₀ ht₀_ge)
  have hx_not_mem : reg.xIsH g.c = true → (wordsOfLength (n + c)).getD g.xPos [] ∉ g.xWords := by
    intro hxish hmem
    apply hsub_imp.1
    refine ⟨?_, ?_⟩
    · rw [hcore0.2.1]; exact hxish
    · rw [hcore0.1, hcore0.2.1, hcore0.2.2.2.1, hcore0.2.2.2.2.2.1, hgn, hgc]; exact hmem
  have hy_not_mem : reg.yIsH g.c = true → (wordsOfLength n).getD g.yPos [] ∉ g.yWords := by
    intro hyish hmem
    apply hsub_imp.2.1
    refine ⟨?_, ?_⟩
    · rw [hcore0.2.1]; exact hyish
    · rw [hcore0.1, hcore0.2.2.2.2.1, hcore0.2.2.2.2.2.2.1, hgn]; exact hmem
  have hyW := simGame_yWords_eq hT
  have hxW := simGame_xWords_eq hT
  let U := simMachineU reg cW cT
  let M := if reg.sameMachine then simMachineU reg cW cT else simMachineV reg cW cT
  have hy_N : reg.yIsH g.c = false → g.yPos = simpleWordCount U n := by
    intro hyn
    refine simpleWordCount_eq_of_nodup_iff hinv.hyWords_nodup ?_ ?_
    · have ha := hinv.hy_axis
      rw [ite_eq_right_iff.mpr fun h ↦ Bool.noConfusion (hyn.symm.trans h)] at ha
      exact ha.1
    · intro w
      exact ⟨fun hw ↦ hyW.2.1 w hw, fun hw ↦ (hyW.1 w hw).2.2 hyn⟩
  have hy_H : reg.yIsH g.c = true →
      lexFirstIncompressible U n = (wordsOfLength n).getD g.yPos [] ∧
        (wordsOfLength n).idxOf (lexFirstIncompressible U n) = g.yPos := by
    intro hyh
    have ha := hinv.hy_axis
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hyh h] at ha
    rw [hgn] at ha
    have hlt : g.yPos < (wordsOfLength n).length := by
      rw [length_wordsOfLength]
      have hy_lt := yPos_lt_of_inv hinv hgn
      rwa [hgn] at hy_lt
    exact lexFirstIncompressible_eq_of_axis hlt ha.2.1 (hy_not_mem hyh) fun w hwl ↦
      ⟨fun hw ↦ hyW.2.1 w hw, fun hw ↦ (hyW.1 w hw).2.1 hyh hwl⟩
  have hx_N_nt : reg.isTransp g.c = false → reg.xIsH g.c = false →
      g.xPos = simpleWordCount M (n + c) := by
    intro hnt hxn
    refine simpleWordCount_eq_of_nodup_iff hinv.hxWords_nodup ?_ ?_
    · have ha := hinv.hx_axis
      rw [ite_eq_right_iff.mpr fun h ↦ Bool.noConfusion (hxn.symm.trans h)] at ha
      exact ha.1
    · intro w
      exact ⟨fun hw ↦ hxW.2 w hw, fun hw ↦ (hxW.1 hnt w hw).2 hxn⟩
  have hx_H_nt : reg.isTransp g.c = false → reg.xIsH g.c = true →
      lexFirstIncompressible M (n + c) = (wordsOfLength (n + c)).getD g.xPos [] ∧
        (wordsOfLength (n + c)).idxOf (lexFirstIncompressible M (n + c)) = g.xPos := by
    intro hnt hxh
    have ha := hinv.hx_axis
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hxh h] at ha
    rw [hgn, hgc] at ha
    have hlt : g.xPos < (wordsOfLength (n + c)).length := by
      rw [length_wordsOfLength]
      have hx_lt := (xPos_lt_of_inv hinv hgn hgc).2.1 hxh
      rwa [hgn, hgc] at hx_lt
    exact lexFirstIncompressible_eq_of_axis hlt ha.2.1 (hx_not_mem hxh) fun w hwl ↦
      ⟨fun hw ↦ hxW.2 w hw, fun hw ↦ (hxW.1 hnt w hw).1 hxh hwl⟩
  have hx_N_tr : reg.isTransp g.c = true → g.xPos = simpleWordCount U n := by
    intro htr
    have hxn : reg.xIsH g.c = false := by
      cases reg <;> simp [SimRegime.isTransp_def] at htr ⊢
      simp [SimRegime.xIsH_def, htr]
    refine simpleWordCount_eq_of_nodup_iff hinv.hxWords_nodup ?_ ?_
    · have ha := hinv.hx_axis
      rw [ite_eq_right_iff.mpr fun h ↦ Bool.noConfusion (hxn.symm.trans h)] at ha
      exact ha.1
    · intro w
      exact ⟨fun hw ↦ hyW.2.2 htr w hw, fun hw ↦ (hyW.1 w hw).1 htr⟩
  cases reg with
  | nn =>
    have htr : SimRegime.nn.isTransp g.c = false := by simp [SimRegime.isTransp_def]
    have hxn : SimRegime.nn.xIsH g.c = false := by simp [SimRegime.xIsH_def]
    have hyn : SimRegime.nn.yIsH g.c = false := by simp [SimRegime.yIsH_def]
    have hx_eq := hx_N_nt htr hxn
    have hy_eq := hy_N hyn
    have hlt_x : g.xPos < 2 ^ (n + c) := by
      rw [hx_eq]
      have hpos : 0 < 2 ^ (n + c) := Nat.pow_pos (by decide)
      have := simpleWordCount_le M (n + c)
      omega
    refine ⟨by simp [condIdx, htr, hlt_x], ?_, ?_⟩
    · simp only [condIdx, htr, Bool.false_eq_true, ↓reduceIte, redInputs_def,
        SimRegime.condIsH_def, simCond_def, SimRegime.sameMachine_def, encN_def]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hlt_x),
        Option.getD_some, List.getElem_map, List.getElem_range]
      have hM : M = simMachineV SimRegime.nn cW cT := by
        simp [M, SimRegime.sameMachine_def]
      rw [hM] at hx_eq
      change encodeObj g.xPos (n + c) =
        encodeObj (simpleWordCount (simMachineV SimRegime.nn cW cT) (n + c)) (n + c)
      exact congrArg (encodeObj · (n + c)) hx_eq
    · simp only [condIdx, htr, Bool.false_eq_true, ↓reduceIte, redCellOf_def,
        SimRegime.targetIsH_def, simTarget_def, encN_def, decodeObj_encodeObj]
      simp only [↓reduceIte, SimRegime.isTransp_def, Bool.false_eq_true]
      dsimp only [Option.map]
      rw [← hy_eq]
      change (if decide (SimRegime.nn.nAt k = n) = true then some g.yPos else none).map
        (fun targetIdx ↦ (g.xPos, targetIdx)) = some (g.xPos, g.yPos)
      rw [decide_eq_true (rfl : SimRegime.nn.nAt k = n)]
      rfl
  | hh =>
    have htr : SimRegime.hh.isTransp g.c = false := by simp [SimRegime.isTransp_def]
    have hxh : SimRegime.hh.xIsH g.c = true := by simp [SimRegime.xIsH_def]
    have hyh : SimRegime.hh.yIsH g.c = true := by simp [SimRegime.yIsH_def]
    obtain ⟨hx_w, _⟩ := hx_H_nt htr hxh
    obtain ⟨_, hy_idx⟩ := hy_H hyh
    have hlt_x : g.xPos < 2 ^ (n + c) := by
      have h1 := (xPos_lt_of_inv hinv hgn hgc).2.1 hxh
      rwa [hgn, hgc] at h1
    refine ⟨by simp [condIdx, htr, hlt_x], ?_, ?_⟩
    · simp only [condIdx, htr, Bool.false_eq_true, ↓reduceIte, redInputs_def,
        SimRegime.condIsH_def, simCond_def, SimRegime.sameMachine_def, encH_def]
      have hlt_w : g.xPos < (wordsOfLength (n + c)).length := by
        rw [length_wordsOfLength]; exact hlt_x
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hlt_w),
        Option.getD_some, List.getElem_map]
      have hw_get : (wordsOfLength (n + c))[g.xPos] = (wordsOfLength (n + c)).getD g.xPos [] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_w, Option.getD_some]
      rw [hw_get]
      have hM : M = simMachineV SimRegime.hh cW cT := by
        simp [M, SimRegime.sameMachine_def]
      rw [hM] at hx_w
      change encodeObj ((wordsOfLength (n + c)).getD g.xPos []) (n + c) =
        encodeObj (lexFirstIncompressible (simMachineV SimRegime.hh cW cT) (n + c)) (n + c)
      exact congrArg (encodeObj · (n + c)) hx_w.symm
    · simp only [condIdx, htr, Bool.false_eq_true, ↓reduceIte, redCellOf_def,
        SimRegime.targetIsH_def, simTarget_def, encH_def, decodeObj_encodeObj]
      simp only [↓reduceIte, SimRegime.isTransp_def, Bool.false_eq_true]
      dsimp only [Option.map]
      have hmem_lex : lexFirstIncompressible (simMachineU SimRegime.hh cW cT)
          (SimRegime.hh.nAt k) ∈ wordsOfLength n :=
        mem_wordsOfLength_lexFirstIncompressible (simMachineU SimRegime.hh cW cT)
          (SimRegime.hh.nAt k)
      change (if (decide (SimRegime.hh.nAt k = n) &&
          decide (lexFirstIncompressible (simMachineU SimRegime.hh cW cT) (SimRegime.hh.nAt k) ∈
            wordsOfLength n)) = true then some ((wordsOfLength n).idxOf
              (lexFirstIncompressible (simMachineU SimRegime.hh cW cT) (SimRegime.hh.nAt k)))
          else none).map (fun targetIdx ↦ (g.xPos, targetIdx)) = some (g.xPos, g.yPos)
      rw [decide_eq_true (rfl : SimRegime.hh.nAt k = n), decide_eq_true hmem_lex]
      change some (g.xPos, (wordsOfLength n).idxOf (lexFirstIncompressible U n)) =
        some (g.xPos, g.yPos)
      rw [hy_idx]
  | hn =>
    have htr : SimRegime.hn.isTransp g.c = false := by simp [SimRegime.isTransp_def]
    have hxn : SimRegime.hn.xIsH g.c = false := by simp [SimRegime.xIsH_def]
    have hyh : SimRegime.hn.yIsH g.c = true := by simp [SimRegime.yIsH_def]
    have hx_eq := hx_N_nt htr hxn
    obtain ⟨_, hy_idx⟩ := hy_H hyh
    have hlt_x : g.xPos < 2 ^ (n + c) := by
      rw [hx_eq]
      have hpos : 0 < 2 ^ (n + c) := Nat.pow_pos (by decide)
      have := simpleWordCount_le M (n + c)
      omega
    refine ⟨by simp [condIdx, htr, hlt_x], ?_, ?_⟩
    · simp only [condIdx, htr, Bool.false_eq_true, ↓reduceIte, redInputs_def,
        SimRegime.condIsH_def, simCond_def, SimRegime.sameMachine_def, encN_def]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hlt_x),
        Option.getD_some, List.getElem_map, List.getElem_range]
      have hM : M = simMachineU SimRegime.hn cW cT := by
        simp [M, SimRegime.sameMachine_def]
      rw [hM] at hx_eq
      change encodeObj g.xPos (n + c) =
        encodeObj (simpleWordCount (simMachineU SimRegime.hn cW cT) (n + c)) (n + c)
      exact congrArg (encodeObj · (n + c)) hx_eq
    · simp only [condIdx, htr, Bool.false_eq_true, ↓reduceIte, redCellOf_def,
        SimRegime.targetIsH_def, simTarget_def, encH_def, decodeObj_encodeObj]
      simp only [↓reduceIte, SimRegime.isTransp_def, Bool.false_eq_true]
      dsimp only [Option.map]
      have hmem_lex : lexFirstIncompressible (simMachineU SimRegime.hn cW cT)
          (SimRegime.hn.nAt k) ∈ wordsOfLength n :=
        mem_wordsOfLength_lexFirstIncompressible (simMachineU SimRegime.hn cW cT)
          (SimRegime.hn.nAt k)
      change (if (decide (SimRegime.hn.nAt k = n) &&
          decide (lexFirstIncompressible (simMachineU SimRegime.hn cW cT) (SimRegime.hn.nAt k) ∈
            wordsOfLength n)) = true then some ((wordsOfLength n).idxOf
              (lexFirstIncompressible (simMachineU SimRegime.hn cW cT) (SimRegime.hn.nAt k)))
          else none).map (fun targetIdx ↦ (g.xPos, targetIdx)) = some (g.xPos, g.yPos)
      rw [decide_eq_true (rfl : SimRegime.hn.nAt k = n), decide_eq_true hmem_lex]
      change some (g.xPos, (wordsOfLength n).idxOf (lexFirstIncompressible U n)) =
        some (g.xPos, g.yPos)
      rw [hy_idx]
  | nh =>
    by_cases hc0 : c = 0
    · have hgc0 : g.c = 0 := by rw [hgc]; exact hc0
      have htr : SimRegime.nh.isTransp g.c = true := by simp [SimRegime.isTransp_def, hgc0]
      have hyh : SimRegime.nh.yIsH g.c = true := by simp [SimRegime.yIsH_def, hgc0]
      have hx_eq := hx_N_tr htr
      obtain ⟨hy_w, _⟩ := hy_H hyh
      have hlt_y : g.yPos < 2 ^ (n + c) := by
        have h1 := yPos_lt_of_inv hinv hgn
        rw [hgn] at h1
        rw [hc0, Nat.add_zero]
        exact h1
      refine ⟨by simp [condIdx, htr, hlt_y], ?_, ?_⟩
      · simp only [condIdx, htr, ↓reduceIte, redInputs_def, SimRegime.condIsH_def, simCond_def,
          SimRegime.sameMachine_def, encH_def]
        have hlt_w : g.yPos < (wordsOfLength (n + c)).length := by
          rw [length_wordsOfLength]; exact hlt_y
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hlt_w),
          Option.getD_some, List.getElem_map]
        have hw_get : (wordsOfLength (n + c))[g.yPos] = (wordsOfLength (n + c)).getD g.yPos [] := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_w, Option.getD_some]
        rw [hw_get]
        have hnc : SimRegime.nh.nAt k + SimRegime.nh.cAt k = n := by
          change n + c = n; rw [hc0, Nat.add_zero]
        rw [hnc]
        change encodeObj ((wordsOfLength n).getD g.yPos []) n =
          encodeObj (lexFirstIncompressible U n) n
        exact congrArg (encodeObj · n) hy_w.symm
      · simp only [condIdx, htr, ↓reduceIte, redCellOf_def, SimRegime.targetIsH_def, simTarget_def,
          encN_def]
        simp only [Bool.false_eq_true, ↓reduceIte, decodeObj_encodeObj, decide_true,
          SimRegime.isTransp_def, hc0]
        dsimp only [Option.map]
        rw [← hx_eq]
        change (if decide (SimRegime.nh.nAt k = n) = true then some g.xPos else none).map
          (fun targetIdx ↦ (targetIdx, g.yPos)) = some (g.xPos, g.yPos)
        rw [decide_eq_true (rfl : SimRegime.nh.nAt k = n)]
        rfl
    · have hgc_ne : g.c ≠ 0 := by rw [hgc]; exact hc0
      have htr : SimRegime.nh.isTransp g.c = false := by simp [SimRegime.isTransp_def, hgc_ne]
      have hxh : SimRegime.nh.xIsH g.c = true := by
        simp [SimRegime.xIsH_def, Nat.pos_of_ne_zero hgc_ne]
      have hyn : SimRegime.nh.yIsH g.c = false := by simp [SimRegime.yIsH_def, hgc_ne]
      obtain ⟨hx_w, _⟩ := hx_H_nt htr hxh
      have hy_eq := hy_N hyn
      have hlt_x : g.xPos < 2 ^ (n + c) := by
        have h1 := (xPos_lt_of_inv hinv hgn hgc).2.1 hxh
        rwa [hgn, hgc] at h1
      refine ⟨by simp [condIdx, htr, hlt_x], ?_, ?_⟩
      · simp only [condIdx, htr, Bool.false_eq_true, ↓reduceIte, redInputs_def,
          SimRegime.condIsH_def, simCond_def, SimRegime.sameMachine_def, encH_def]
        have hlt_w : g.xPos < (wordsOfLength (n + c)).length := by
          rw [length_wordsOfLength]; exact hlt_x
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hlt_w),
          Option.getD_some, List.getElem_map]
        have hw_get : (wordsOfLength (n + c))[g.xPos] = (wordsOfLength (n + c)).getD g.xPos [] := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_w, Option.getD_some]
        rw [hw_get]
        have hM : M = simMachineU SimRegime.nh cW cT := by
          simp [M, SimRegime.sameMachine_def]
        rw [hM] at hx_w
        change encodeObj ((wordsOfLength (n + c)).getD g.xPos []) (n + c) =
          encodeObj (lexFirstIncompressible (simMachineU SimRegime.nh cW cT) (n + c)) (n + c)
        exact congrArg (encodeObj · (n + c)) hx_w.symm
      · simp only [condIdx, htr, Bool.false_eq_true, ↓reduceIte, redCellOf_def,
          SimRegime.targetIsH_def, simTarget_def, encN_def, decodeObj_encodeObj]
        simp only [↓reduceIte, SimRegime.isTransp_def, hc0,
          decide_false, Bool.false_eq_true]
        rw [← hy_eq]
        change (if decide (n = n) = true then some g.yPos else none).map
          (fun targetIdx ↦ (g.xPos, targetIdx)) = some (g.xPos, g.yPos)
        simp only [decide_true, ↓reduceIte, Option.map_some]

private lemma stepGameAtom_redCells_sub {reg : SimRegime} {cW cT : Nat.Partrec.Code} {t : ℕ}
    {g : SimGameData} {emitU emitV : List (List Bool × List Bool)} :
    ∀ cell ∈ g.redCells, cell ∈ (stepGameAtom reg cW cT t g emitU emitV).1.redCells := by
  intro cell hcell
  rw [stepGameAtom_def]; dsimp only
  split_ifs
  · exact hcell
  · exact hcell
  · rcases oneStepBobMove _ _ _ _ _ _ with _ | b
    · rw [stepCScanner_def]; dsimp only
      split_ifs
      · rw [stepCScannerYCW_def]; dsimp only
        split_ifs
        · exact hcell
        · rcases evalPlainStep _ _ _ _ with _ | w
          · exact hcell
          · change cell ∈ (addYWord _ _ _).redCells; rw [addYWord_def]; split_ifs <;> exact hcell
      · rw [stepCScannerXCW_def]; dsimp only
        split_ifs
        · exact hcell
        · exact hcell
        · rcases evalPlainStep _ _ _ _ with _ | w
          · exact hcell
          · change cell ∈ (addXWord _ _ _).redCells; rw [addXWord_def]; split_ifs <;> exact hcell
      · rw [stepCScannerYEmit_def]; dsimp only
        split_ifs
        · rw [addYWord_def]; split_ifs <;> exact hcell
        · exact hcell
      · rw [stepCScannerXEmit_def]; dsimp only
        split_ifs
        · exact hcell
        · rw [addXWord_def]; split_ifs <;> exact hcell
        · exact hcell
        · rw [addXWord_def]; split_ifs <;> exact hcell
        · exact hcell
      · rw [stepCScannerRed_def]; dsimp only
        rcases List.find? _ _ with _ | q
        · exact hcell
        · exact (mem_dedupCells _ _).mpr (List.mem_append_right _ hcell)
    · change cell ∈ (stepBobMove _ _ _).1.redCells; rw [stepBobMove_def]; dsimp only
      cases b <;> split_ifs <;> exact hcell

private lemma simGameAt_redCells_mono {reg : SimRegime} {cW cT : Nat.Partrec.Code}
    {k t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) {cell : ℕ × ℕ}
    (hcell : cell ∈ (simGameAt reg cW cT k t₁).redCells) :
    cell ∈ (simGameAt reg cW cT k t₂).redCells := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
  clear ht
  induction d with
  | zero => exact hcell
  | succ d ih =>
    rw [show t₁ + (d + 1) = (t₁ + d) + 1 by omega]
    by_cases hk : k = (t₁ + d).unpair.1
    · rw [hk, simGameAt_succ_self]
      exact stepGameAtom_redCells_sub cell (hk ▸ ih)
    · rw [simGameAt_succ_ne reg cW cT hk]
      exact ih

private lemma mem_redCells_of_mem_redProgs (reg : SimRegime) (cW cT : Nat.Partrec.Code)
    (k t : ℕ) :
    ∀ q ∈ (simGameAt reg cW cT k t).redProgs,
      ∃ t_q ≤ t,
        (∀ inp ∈ redInputs reg (reg.nAt k) (reg.cAt k),
          (evalPlainStep cT q inp t_q).isSome = true) ∧
        ∀ cell ∈ collectReds reg cT (reg.nAt k) (reg.cAt k) t_q q,
          cell ∈ (simGameAt reg cW cT k t).redCells := by
  induction t with
  | zero =>
    intro q hq
    simp [simGameAt_zero, initSimGameData_def] at hq
  | succ t ih =>
    intro q hq
    by_cases hk : k = t.unpair.1
    · subst hk
      have hgn : (simGameAt reg cW cT t.unpair.1 t).n = reg.nAt t.unpair.1 :=
        (simGameAt_params reg cW cT t.unpair.1 t).1
      have hgc : (simGameAt reg cW cT t.unpair.1 t).c = reg.cAt t.unpair.1 :=
        (simGameAt_params reg cW cT t.unpair.1 t).2.1
      have hq' := hq
      rw [simGameAt_succ_self, stepGameAtom_def] at hq'
      dsimp only at hq'
      split_ifs at hq'
      · obtain ⟨tq, htq_le, hinp, hcol⟩ := ih q hq'
        refine ⟨tq, by omega, hinp, fun cell hc ↦ ?_⟩
        rw [simGameAt_succ_self]
        exact stepGameAtom_redCells_sub cell (hcol cell hc)
      · obtain ⟨tq, htq_le, hinp, hcol⟩ := ih q hq'
        refine ⟨tq, by omega, hinp, fun cell hc ↦ ?_⟩
        rw [simGameAt_succ_self]
        exact stepGameAtom_redCells_sub cell (hcol cell hc)
      · rcases hbm : oneStepBobMove _ _ _ _ _ _ with _ | b
        · rw [hbm] at hq'
          dsimp only at hq'
          rw [stepCScanner_def] at hq'
          dsimp only at hq'
          split_ifs at hq'
          · rw [stepCScannerYCW_def] at hq'; dsimp only at hq'
            split_ifs at hq'
            · obtain ⟨tq, htq_le, hinp, hcol⟩ := ih q hq'
              refine ⟨tq, by omega, hinp, fun cell hc ↦ ?_⟩
              rw [simGameAt_succ_self]
              exact stepGameAtom_redCells_sub cell (hcol cell hc)
            · rcases hstep : evalPlainStep _ _ _ _ with _ | w
              · rw [hstep] at hq'
                obtain ⟨tq, htq_le, hinp, hcol⟩ := ih q hq'
                refine ⟨tq, by omega, hinp, fun cell hc ↦ ?_⟩
                rw [simGameAt_succ_self]
                exact stepGameAtom_redCells_sub cell (hcol cell hc)
              · rw [hstep] at hq'
                change q ∈ (addYWord _ _ _).redProgs at hq'
                rw [addYWord_def] at hq'; split_ifs at hq' <;>
                  (obtain ⟨tq, htq_le, hinp, hcol⟩ := ih q hq'
                   refine ⟨tq, by omega, hinp, fun cell hc ↦ ?_⟩
                   rw [simGameAt_succ_self]
                   exact stepGameAtom_redCells_sub cell (hcol cell hc))
          · rw [stepCScannerXCW_def] at hq'; dsimp only at hq'
            split_ifs at hq'
            · obtain ⟨tq, htq_le, hinp, hcol⟩ := ih q hq'
              refine ⟨tq, by omega, hinp, fun cell hc ↦ ?_⟩
              rw [simGameAt_succ_self]
              exact stepGameAtom_redCells_sub cell (hcol cell hc)
            · obtain ⟨tq, htq_le, hinp, hcol⟩ := ih q hq'
              refine ⟨tq, by omega, hinp, fun cell hc ↦ ?_⟩
              rw [simGameAt_succ_self]
              exact stepGameAtom_redCells_sub cell (hcol cell hc)
            · rcases hstep : evalPlainStep _ _ _ _ with _ | w
              · rw [hstep] at hq'
                obtain ⟨tq, htq_le, hinp, hcol⟩ := ih q hq'
                refine ⟨tq, by omega, hinp, fun cell hc ↦ ?_⟩
                rw [simGameAt_succ_self]
                exact stepGameAtom_redCells_sub cell (hcol cell hc)
              · rw [hstep] at hq'
                change q ∈ (addXWord _ _ _).redProgs at hq'
                rw [addXWord_def] at hq'; split_ifs at hq' <;>
                  (obtain ⟨tq, htq_le, hinp, hcol⟩ := ih q hq'
                   refine ⟨tq, by omega, hinp, fun cell hc ↦ ?_⟩
                   rw [simGameAt_succ_self]
                   exact stepGameAtom_redCells_sub cell (hcol cell hc))
          · rw [stepCScannerYEmit_def] at hq'; dsimp only at hq'
            split_ifs at hq'
            · change q ∈ (addYWord _ _ _).redProgs at hq'
              rw [addYWord_def] at hq'; split_ifs at hq' <;>
                (obtain ⟨tq, htq_le, hinp, hcol⟩ := ih q hq'
                 refine ⟨tq, by omega, hinp, fun cell hc ↦ ?_⟩
                 rw [simGameAt_succ_self]
                 exact stepGameAtom_redCells_sub cell (hcol cell hc))
            · obtain ⟨tq, htq_le, hinp, hcol⟩ := ih q hq'
              refine ⟨tq, by omega, hinp, fun cell hc ↦ ?_⟩
              rw [simGameAt_succ_self]
              exact stepGameAtom_redCells_sub cell (hcol cell hc)
          · rw [stepCScannerXEmit_def] at hq'; dsimp only at hq'
            split_ifs at hq'
            · obtain ⟨tq, htq_le, hinp, hcol⟩ := ih q hq'
              refine ⟨tq, by omega, hinp, fun cell hc ↦ ?_⟩
              rw [simGameAt_succ_self]
              exact stepGameAtom_redCells_sub cell (hcol cell hc)
            · change q ∈ (addXWord _ _ _).redProgs at hq'
              rw [addXWord_def] at hq'; split_ifs at hq' <;>
                (obtain ⟨tq, htq_le, hinp, hcol⟩ := ih q hq'
                 refine ⟨tq, by omega, hinp, fun cell hc ↦ ?_⟩
                 rw [simGameAt_succ_self]
                 exact stepGameAtom_redCells_sub cell (hcol cell hc))
            · obtain ⟨tq, htq_le, hinp, hcol⟩ := ih q hq'
              refine ⟨tq, by omega, hinp, fun cell hc ↦ ?_⟩
              rw [simGameAt_succ_self]
              exact stepGameAtom_redCells_sub cell (hcol cell hc)
            · change q ∈ (addXWord _ _ _).redProgs at hq'
              rw [addXWord_def] at hq'; split_ifs at hq' <;>
                (obtain ⟨tq, htq_le, hinp, hcol⟩ := ih q hq'
                 refine ⟨tq, by omega, hinp, fun cell hc ↦ ?_⟩
                 rw [simGameAt_succ_self]
                 exact stepGameAtom_redCells_sub cell (hcol cell hc))
            · obtain ⟨tq, htq_le, hinp, hcol⟩ := ih q hq'
              refine ⟨tq, by omega, hinp, fun cell hc ↦ ?_⟩
              rw [simGameAt_succ_self]
              exact stepGameAtom_redCells_sub cell (hcol cell hc)
          · rename_i h0 h1 h2 h3
            rw [stepCScannerRed_def] at hq'
            dsimp only at hq'
            rcases hfind : (progsLengthLt (simGameAt reg cW cT t.unpair.1 t).s).find? (fun q' ↦
                !decide (q' ∈ (simGameAt reg cW cT t.unpair.1 t).redProgs) &&
                  (redInputs reg (simGameAt reg cW cT t.unpair.1 t).n
                    (simGameAt reg cW cT t.unpair.1 t).c).all
                      fun inp ↦ (evalPlainStep cT q' inp t).isSome) with _ | q'
            · rw [hfind] at hq'
              obtain ⟨tq, htq_le, hinp, hcol⟩ := ih q hq'
              refine ⟨tq, by omega, hinp, fun cell hc ↦ ?_⟩
              rw [simGameAt_succ_self]
              exact stepGameAtom_redCells_sub cell (hcol cell hc)
            · rw [hfind] at hq'
              rcases List.mem_cons.mp hq' with rfl | hq_old
              · have hpred := List.find?_some hfind
                simp only [Bool.and_eq_true, List.all_eq_true] at hpred
                refine ⟨t, Nat.le_succ t, ?_, fun cell hc ↦ ?_⟩
                · intro inp hinp
                  exact hpred.2 inp (by rwa [hgn, hgc])
                · rw [simGameAt_succ_self, stepGameAtom_def]
                  dsimp only
                  rename_i hnx hny
                  simp only [hnx, Bool.false_eq_true, ↓reduceIte, hny, hbm, stepCScanner_def,
                    h0, h1, h2, h3, stepCScannerRed_def, hfind]
                  rw [mem_dedupCells, List.mem_append, hgn, hgc]
                  exact Or.inl hc
              · obtain ⟨tq, htq_le, hinp, hcol⟩ := ih q hq_old
                refine ⟨tq, by omega, hinp, fun cell hc ↦ ?_⟩
                rw [simGameAt_succ_self]
                exact stepGameAtom_redCells_sub cell (hcol cell hc)
        · rw [hbm] at hq'
          dsimp only at hq'
          rw [stepBobMove_def] at hq'
          dsimp only at hq'
          cases b <;> split_ifs at hq' <;>
            (obtain ⟨tq, htq_le, hinp, hcol⟩ := ih q hq'
             refine ⟨tq, by omega, hinp, fun cell hc ↦ ?_⟩
             rw [simGameAt_succ_self]
             exact stepGameAtom_redCells_sub cell (hcol cell hc))
    · rw [simGameAt_succ_ne reg cW cT hk] at hq ⊢
      obtain ⟨tq, htq_le, hinp, hcol⟩ := ih q hq
      exact ⟨tq, by omega, hinp, hcol⟩

/-- Diagonalization lower bound: no total `cT`-program of length `< reg.sOf (reg.nAt k)` can map
`simCond reg cW cT k` to `simTarget reg cW cT k`. -/
theorem simGame_avoid_red_limit (reg : SimRegime) (cW cT : Nat.Partrec.Code) (k : ℕ) :
    (reg.sOf (reg.nAt k) : ℕ∞) ≤
      totalComplexityCondOn (evalPlainCode cT) (simTarget reg cW cT k) (simCond reg cW cT k) := by
  by_contra hlt
  push Not at hlt
  rw [totalComplexityCondOn_lt_iff (F := evalPlainCode cT)] at hlt
  rcases hlt with ⟨q, hqlen, hqmem, hqtot⟩
  have hq_mem_progs : q ∈ progsLengthLt (reg.sOf (reg.nAt k)) :=
    mem_progsLengthLt.mpr (Nat.cast_lt.mp hqlen)
  have htime : ∃ t₀ : ℕ, ∀ inp ∈ redInputs reg (reg.nAt k) (reg.cAt k),
      (evalPlainStep cT q inp t₀).isSome = true := by
    classical
    let stepOf : List Bool → ℕ := fun inp ↦
      if h : (evalPlainCode cT q inp).Dom then
        Nat.find (exists_mem_evalPlainStep_of_mem_evalPlainCode (Part.get_mem h))
      else 0
    refine ⟨(redInputs reg (reg.nAt k) (reg.cAt k)).toFinset.sup stepOf, fun inp hinp ↦ ?_⟩
    have hdom : (evalPlainCode cT q inp).Dom := hqtot inp
    have hstep_le : stepOf inp ≤
        (redInputs reg (reg.nAt k) (reg.cAt k)).toFinset.sup stepOf :=
      Finset.le_sup (List.mem_toFinset.mpr hinp)
    have hspec : (evalPlainCode cT q inp).get hdom ∈
        evalPlainStep cT q inp (Nat.find (exists_mem_evalPlainStep_of_mem_evalPlainCode
          (Part.get_mem hdom))) :=
      Nat.find_spec (exists_mem_evalPlainStep_of_mem_evalPlainCode (Part.get_mem hdom))
    have hstep_eq : stepOf inp =
        Nat.find (exists_mem_evalPlainStep_of_mem_evalPlainCode (Part.get_mem hdom)) := by
      dsimp only [stepOf]
      exact dite_eq_left_of_eq_true (eq_true hdom)
    rw [← hstep_eq] at hspec
    have hmono := evalPlainStep_mono hstep_le hspec
    rw [hmono]
    rfl
  obtain ⟨t₀, ht₀⟩ := htime
  obtain ⟨T, _, hT⟩ := simGame_stabilizes reg cW cT k
  obtain ⟨t₁, ht₁_ge, ht₁_k, ht₁_r⟩ := exists_pair_step_eq k (max T t₀) 4 (by omega)
  have hcore_red := (GameCoreEq_def _ _).mp (simGameAt_sub_core_eq hT (by omega : T ≤ t₁) ht₁_k)
  rw [(stepCScanner_of_sub).2.2.2.2 ht₁_r] at hcore_red
  have hred_eq : (stepCScannerRed reg cT t₁ (simGameAt reg cW cT k t₁)).redProgs =
      (simGameAt reg cW cT k t₁).redProgs := hcore_red.2.2.2.2.2.2.2.1
  obtain ⟨hgn1, hgc1, hgs1⟩ := simGameAt_params reg cW cT k t₁
  have hq_redProgs : q ∈ (simGameAt reg cW cT k t₁).redProgs := by
    by_contra hnq
    obtain ⟨inp, hinp, hnone⟩ := stepCScannerRed_none_of_core_eq hred_eq q
      (by rwa [hgs1]) hnq
    rw [hgn1, hgc1] at hinp
    have h1 := ht₀ inp hinp
    rcases Option.isSome_iff_exists.mp h1 with ⟨out, hout⟩
    have hout1 := evalPlainStep_mono (by omega : t₀ ≤ t₁) hout
    rw [hout1] at hnone
    simp at hnone
  obtain ⟨tq, _, hq_steps, hq_cells⟩ := mem_redCells_of_mem_redProgs reg cW cT k t₁ q hq_redProgs
  have hlim := simGame_limit_coords hT
  have hcore1 := (GameCoreEq_def _ _).mp (hT t₁ (by omega : T ≤ t₁))
  let g := simGameAt reg cW cT k T
  let g₁ := simGameAt reg cW cT k t₁
  let condIdx := if reg.isTransp g.c then g.yPos else g.xPos
  have hcond_lt : condIdx < (redInputs reg (reg.nAt k) (reg.cAt k)).length := by
    rw [length_redInputs]
    exact hlim.1
  have hinp_mem : simCond reg cW cT k ∈ redInputs reg (reg.nAt k) (reg.cAt k) := by
    rw [← hlim.2.1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hcond_lt,
      Option.getD_some]
    exact List.getElem_mem hcond_lt
  have hq_some : (evalPlainStep cT q (simCond reg cW cT k) tq).isSome = true :=
    hq_steps _ hinp_mem
  rcases Option.isSome_iff_exists.mp hq_some with ⟨out, hout⟩
  have heq_target : out = simTarget reg cW cT k :=
    Part.mem_unique (mem_evalPlainCode_of_mem_evalPlainStep hout) hqmem
  have hcell_col : (g.xPos, g.yPos) ∈ collectReds reg cT (reg.nAt k) (reg.cAt k) tq q := by
    rw [collectReds_def, List.mem_filterMap]
    refine ⟨condIdx, List.mem_range.mpr hcond_lt, ?_⟩
    change (evalPlainStep cT q ((redInputs reg (reg.nAt k) (reg.cAt k)).getD condIdx []) tq).bind
      (fun out ↦ redCellOf reg (reg.nAt k) (reg.cAt k) condIdx out) = some (g.xPos, g.yPos)
    rw [hlim.2.1, hout]
    dsimp only [Option.bind]
    rw [heq_target]
    exact hlim.2.2
  have hcell_g1 : (g₁.xPos, g₁.yPos) ∈ g₁.redCells := by
    have h1 := hq_cells (g.xPos, g.yPos) hcell_col
    rwa [← hcore1.2.2.2.1, ← hcore1.2.2.2.2.1] at h1
  have hsub1 : GameCoreEq (stepGameAtom reg cW cT t₁ g₁
      (simEmitU reg cW cT t₁) (simEmitV reg cW cT t₁)).1 g₁ := by
    have hs := (hT (t₁ + 1) (by omega)).trans (hT t₁ (by omega : T ≤ t₁)).symm
    have hstep : simGameAt reg cW cT k (t₁ + 1) =
        (stepGameAtom reg cW cT t₁ g₁
          (simEmitU reg cW cT t₁) (simEmitV reg cW cT t₁)).1 := by
      have hs' := simGameAt_succ_self reg cW cT t₁
      rwa [ht₁_k] at hs'
    rwa [← hstep]
  have hbm := (stepGameAtom_sub_eq_implies hsub1).2.2
  obtain ⟨gh₁, aX₁, aY₁, hinv₁⟩ := simGameInvData_at reg cW cT k t₁
  have hanc := hinv₁.hanchor
  dsimp only at hanc
  rcases hanc_eq : g₁.anchor with _ | ⟨ax, ay⟩
  · rw [hanc_eq] at hanc
    rw [hanc.2.2.1] at hq_redProgs
    cases hq_redProgs
  · rw [oneStepBobMove_def, hanc_eq] at hbm
    dsimp only at hbm
    by_cases h1 : g₁.yPos < ay + (g₁.xPos - ax) / reg.fOf g₁.c + g₁.curJ
    · simp [h1] at hbm
    · simp only [h1, ↓reduceIte] at hbm
      by_cases h2 : ay + (g₁.xPos - ax) / reg.fOf g₁.c + g₁.curJ < g₁.yPos
      · simp [h2] at hbm
      · simp [h2, hcell_g1] at hbm

end Papers.arxiv_2307_04530
