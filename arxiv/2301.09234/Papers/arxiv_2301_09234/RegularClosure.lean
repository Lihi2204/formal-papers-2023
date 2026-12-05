module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandra Kiefer, Lê Thành Dũng Nguyên,
   Cécilia Pradic, "Refutations of pebble minimization via output languages", arXiv:2301.09234,
   https://arxiv.org/abs/2301.09234. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_09234.Composition
public import Cslib.Computability.Languages.RegularLanguage
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod

/-!
# Regular Language Bridges and Closure Combinators for 2DFTs

This module bridges `SimpleDFA` with Mathlib/Cslib's `Language.IsRegular`, proves that regular
languages are closed under inverse images of regular functions, and provides standard closure
combinators for regular functions (`id`, `flatMap`, `map`, `reverse`, `const_of_ne_nil`, `append`,
`piecewise_regular`) and regular images (`image`, `union`).

## Main results

* `Papers.arxiv_2301_09234.isRegular_iff_simpleDFA`: equivalence between `Language.IsRegular`
  and finite-state `SimpleDFA` recognition.
* `Papers.arxiv_2301_09234.IsRegularFun.preimage_isRegular`: regular languages are closed under
  inverse images of regular functions.
* `Papers.arxiv_2301_09234.IsRegularFun.append` and
  `Papers.arxiv_2301_09234.IsRegularFun.piecewise_regular`: concatenation and regular case splits
  preserve regularity.
* `Papers.arxiv_2301_09234.IsRegularImage.image` and
  `Papers.arxiv_2301_09234.IsRegularImage.union`: closure of regular images under regular
  functions and binary union.
-/

public section

namespace Papers.arxiv_2301_09234

private theorem runAux_step {Q Γ Δ : Type*} (T : TwoWayDFT Q Γ Δ) (w : List Γ) (k : ℕ)
    {c : Q × Fin (w.length + 2)} {q' : Q} {p' : Fin (w.length + 2)}
    {out res : List (Δ × Fin w.length)}
    (hst : T.stepCfg w c = some (q', p', out))
    (hr : T.runAux w k (q', p') = some res) :
    T.runAux w (k + 1) c = some (out ++ res) := by
  rw [TwoWayDFT.runAux_succ, hst]; dsimp only; rw [hr]; rfl

private theorem runAux_step_nil {Q Γ Δ : Type*} (T : TwoWayDFT Q Γ Δ) (w : List Γ) (k : ℕ)
    {c : Q × Fin (w.length + 2)} {q' : Q} {p' : Fin (w.length + 2)}
    {res : List (Δ × Fin w.length)}
    (hst : T.stepCfg w c = some (q', p', []))
    (hr : T.runAux w k (q', p') = some res) :
    T.runAux w (k + 1) c = some res :=
  runAux_step T w k hst hr

/-! ## Bridge between `SimpleDFA` and `Language.IsRegular` -/

private theorem flts_mtr_eq_foldl {Q Γ : Type*} (flts : Cslib.FLTS Q Γ) (q : Q) (w : List Γ) :
    flts.mtr q w = List.foldl flts.tr q w := by
  induction w using List.reverseRecOn with
  | nil => exact flts.mtr_nil_eq
  | append_singleton u a ih =>
    rw [flts.mtr_concat_eq, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]

/-- Equivalence between `Language.IsRegular` and finite-state `SimpleDFA` recognition. -/
theorem isRegular_iff_simpleDFA {Γ : Type*} {L : Language Γ} :
    L.IsRegular ↔
      ∃ (Q : Type) (_ : Fintype Q) (D : SimpleDFA Q Γ) (acc : Q → Bool),
        ∀ w, w ∈ L ↔ acc (D.run w) = true := by
  classical
  rw [Cslib.Language.IsRegular.iff_dfa]
  constructor
  · rintro ⟨Q, hfin, dfa, hlang⟩
    have := Fintype.ofFinite Q
    refine ⟨Q, inferInstance, ⟨dfa.start, dfa.tr⟩, fun q => decide (q ∈ dfa.accept), fun w => ?_⟩
    rw [← hlang, Cslib.Automata.Acceptor.mem_language]
    change dfa.mtr dfa.start w ∈ dfa.accept ↔
      decide (List.foldl dfa.tr dfa.start w ∈ dfa.accept) = true
    rw [flts_mtr_eq_foldl, decide_eq_true_eq]
  · rintro ⟨Q, _, D, acc, hspec⟩
    refine ⟨Q, inferInstance, ⟨⟨⟨D.step⟩, D.start⟩, {q | acc q = true}⟩, ?_⟩
    ext w
    rw [Cslib.Automata.Acceptor.mem_language, hspec w]
    change (Cslib.FLTS.mtr ⟨D.step⟩ D.start w ∈ {q | acc q = true}) ↔ acc (D.run w) = true
    rw [flts_mtr_eq_foldl]
    rfl

/-! ## Inverse images of regular languages under regular functions -/

private inductive PreimageState (Q P : Type*) where
  | sim (q : Q) (p : P)
  | done (p : P)
  deriving DecidableEq

private def preimageStateEquiv (Q P : Type*) : PreimageState Q P ≃ (Q × P) ⊕ P where
  toFun
    | .sim q p => .inl (q, p)
    | .done p => .inr p
  invFun
    | .inl (q, p) => .sim q p
    | .inr p => .done p
  left_inv s := by cases s <;> rfl
  right_inv s := by rcases s with ⟨q, p⟩ | p <;> rfl

/-- Regular languages are closed under inverse images of regular functions. -/
theorem IsRegularFun.preimage_isRegular {Γ Δ : Type*} {f : List Γ → List Δ} {L : Language Δ}
    (hf : IsRegularFun f) (hL : L.IsRegular) :
    Language.IsRegular (show Language Γ from f ⁻¹' (L : Set (List Δ))) := by
  classical
  rcases hf with ⟨Q, _, T, htot, hfeq⟩
  obtain ⟨P, _, D, acc, hD⟩ := isRegular_iff_simpleDFA.1 hL
  let _ : Fintype (PreimageState Q P) := Fintype.ofEquiv _ (preimageStateEquiv Q P).symm
  let U : TwoWayDFT (PreimageState Q P) Γ Unit :=
    { start := .sim T.start D.start
      deltaLeft := fun
        | .sim q p =>
          match T.deltaLeft q with
          | .halt => .step (.done p) .right
          | .step _ .left => .step (.done p) .right
          | .step q' m => .step (.sim q' p) m
        | .done p => .step (.done p) .right
      deltaSym := fun
        | .sim q p, c =>
          match T.deltaSym q c with
          | .halt => .step (.done p) .right []
          | .step q' m out => .step (.sim q' (List.foldl D.step p out)) m []
        | .done p, _ => .step (.done p) .right []
      deltaRight := fun
        | .sim q p =>
          match T.deltaRight q with
          | .halt => .step (.done p) .stay
          | .step _ .right => .step (.done p) .stay
          | .step q' m => .step (.sim q' p) m
        | .done _ => .halt }
  have hwalk : ∀ (w : List Γ) (p : P) (d i : ℕ) (hi : i ≤ w.length + 1)
      (hd : w.length + 1 - i = d),
      U.runAux w (d + 1) (.done p, ⟨i, by omega⟩) = some [] ∧
      (.done p, Fin.last (w.length + 1)) ∈ U.traceCfg w (d + 1) (.done p, ⟨i, by omega⟩) ∧
      (∀ p', (.done p', Fin.last (w.length + 1)) ∈ U.traceCfg w (d + 1) (.done p, ⟨i, by omega⟩) →
        p' = p) := by
    intro w p d
    induction d with
    | zero =>
      intro i hi hd
      have hlast : (⟨i, by omega⟩ : Fin (w.length + 2)) = Fin.last (w.length + 1) :=
        Fin.ext (by simp; omega)
      rw [hlast]
      have hst : U.stepCfg w (.done p, Fin.last (w.length + 1)) = none := by
        rw [U.stepCfg_right]
      have hnt : U.nextCfg w (.done p, Fin.last (w.length + 1)) = none := by
        simp [TwoWayDFT.nextCfg_eq, hst]
      refine ⟨by rw [TwoWayDFT.runAux_succ, hst], ?_, ?_⟩
      · simp [TwoWayDFT.traceCfg_succ, hnt]
      · intro p' hm
        simp only [TwoWayDFT.traceCfg_succ, hnt, List.mem_singleton, Prod.mk.injEq] at hm
        exact PreimageState.done.inj hm.1
    | succ d ihd =>
      intro i hi hd
      have hst : U.stepCfg w (.done p, ⟨i, by omega⟩) =
          some (.done p, ⟨i + 1, by omega⟩, []) := by
        by_cases hi0 : i = 0
        · subst hi0
          rw [show (⟨0, by omega⟩ : Fin (w.length + 2)) = 0 from rfl, U.stepCfg_left]
          dsimp only [U]
          rw [movePos_right_of_lt (show (0 : Fin (w.length + 2)).1 + 1 < w.length + 2 by simp)]
          rfl
        · let idx : Fin w.length := ⟨i - 1, by omega⟩
          have hidx : (⟨i, by omega⟩ : Fin (w.length + 2)) = ⟨idx.1 + 1, by omega⟩ :=
            Fin.ext (by simp [idx]; omega)
          rw [hidx, U.stepCfg_sym]; dsimp only [U]
          rw [movePos_right_of_lt (show (⟨idx.1 + 1, by omega⟩ : Fin (w.length + 2)).1 + 1 <
            w.length + 2 by simp [idx]; omega)]
          simp only [Option.map_some, List.map_nil, Option.some.injEq, Prod.mk.injEq, true_and,
            and_true]
          exact Fin.ext (by simp [idx]; omega)
      have hnt : U.nextCfg w (.done p, ⟨i, by omega⟩) = some (.done p, ⟨i + 1, by omega⟩) := by
        simp [TwoWayDFT.nextCfg_eq, hst]
      obtain ⟨hr, hm, hu⟩ := ihd (i + 1) (by omega) (by omega)
      refine ⟨runAux_step_nil U w (d + 1) hst hr, ?_, ?_⟩
      · rw [TwoWayDFT.traceCfg_succ, hnt]; exact List.mem_cons_of_mem _ hm
      · intro p' hm'
        rw [TwoWayDFT.traceCfg_succ, hnt, List.mem_cons] at hm'
        rcases hm' with heq | hm'
        · have := congrArg (fun x => x.2.1) heq; simp at this; omega
        · exact hu p' hm'
  have hsim : ∀ (w : List Γ) (k : ℕ) (q : Q) (pos : Fin (w.length + 2)) (p : P)
      (res : List (Δ × Fin w.length)),
      T.runAux w k (q, pos) = some res →
      ∃ k', U.runAux w k' (.sim q p, pos) = some [] ∧
        (.done (List.foldl D.step p (res.map Prod.fst)), Fin.last (w.length + 1)) ∈
          U.traceCfg w k' (.sim q p, pos) ∧
        (∀ p', (.done p', Fin.last (w.length + 1)) ∈ U.traceCfg w k' (.sim q p, pos) →
          p' = List.foldl D.step p (res.map Prod.fst)) := by
    intro w k
    induction k with
    | zero => intro q pos p res h; simp [TwoWayDFT.runAux_zero] at h
    | succ k ih =>
      intro q pos p res h
      rw [TwoWayDFT.runAux_succ] at h
      by_cases hp0 : pos.1 = 0
      · have hpeq : pos = 0 := Fin.ext hp0; subst hpeq
        rw [T.stepCfg_left] at h
        cases hdl : T.deltaLeft q with
        | halt =>
          rw [hdl] at h; cases h
          obtain ⟨hr, hm, hu⟩ := hwalk w p (w.length + 1 - 1) 1 (by omega) rfl
          have hst : U.stepCfg w (.sim q p, 0) = some (.done p, ⟨1, by omega⟩, []) := by
            rw [U.stepCfg_left]; dsimp only [U]; rw [hdl]; dsimp only
            rw [movePos_right_of_lt (show (0 : Fin (w.length + 2)).1 + 1 < w.length + 2 by simp)]
            rfl
          have hnt : U.nextCfg w (.sim q p, 0) = some (.done p, ⟨1, by omega⟩) := by
            simp [TwoWayDFT.nextCfg_eq, hst]
          refine ⟨w.length + 1 + 1, runAux_step_nil U w (w.length + 1) hst (by simpa using hr),
            ?_, ?_⟩
          · rw [TwoWayDFT.traceCfg_succ, hnt]; exact List.mem_cons_of_mem _ (by simpa using hm)
          · intro p' hm'
            rw [TwoWayDFT.traceCfg_succ, hnt, List.mem_cons] at hm'
            rcases hm' with heq | hm'
            · cases congrArg Prod.fst heq
            · exact hu p' (by simpa using hm')
        | step q' m =>
          rw [hdl] at h; dsimp only at h
          cases m with
          | left =>
            rw [movePos_left_zero] at h; cases h
            obtain ⟨hr, hm, hu⟩ := hwalk w p (w.length + 1 - 1) 1 (by omega) rfl
            have hst : U.stepCfg w (.sim q p, 0) = some (.done p, ⟨1, by omega⟩, []) := by
              rw [U.stepCfg_left]; dsimp only [U]; rw [hdl]; dsimp only
              rw [movePos_right_of_lt (show (0 : Fin (w.length + 2)).1 + 1 < w.length + 2 by simp)]
              rfl
            have hnt : U.nextCfg w (.sim q p, 0) = some (.done p, ⟨1, by omega⟩) := by
              simp [TwoWayDFT.nextCfg_eq, hst]
            refine ⟨w.length + 1 + 1, runAux_step_nil U w (w.length + 1) hst (by simpa using hr),
              ?_, ?_⟩
            · rw [TwoWayDFT.traceCfg_succ, hnt]; exact List.mem_cons_of_mem _ (by simpa using hm)
            · intro p' hm'
              rw [TwoWayDFT.traceCfg_succ, hnt, List.mem_cons] at hm'
              rcases hm' with heq | hm'
              · cases congrArg Prod.fst heq
              · exact hu p' (by simpa using hm')
          | stay =>
            rw [movePos_stay] at h
            simp only [Option.map_some, List.nil_append, Option.map_eq_some_iff] at h
            rcases h with ⟨res', hres', rfl⟩
            obtain ⟨k', hr, hm, hu⟩ := ih q' 0 p res' hres'
            have hst : U.stepCfg w (.sim q p, 0) = some (.sim q' p, 0, []) := by
              rw [U.stepCfg_left]; dsimp only [U]; rw [hdl]; dsimp only; rw [movePos_stay]; rfl
            have hnt : U.nextCfg w (.sim q p, 0) = some (.sim q' p, 0) := by
              simp [TwoWayDFT.nextCfg_eq, hst]
            refine ⟨k' + 1, runAux_step_nil U w k' hst hr, ?_, ?_⟩
            · rw [TwoWayDFT.traceCfg_succ, hnt]; exact List.mem_cons_of_mem _ hm
            · intro p' hm'
              rw [TwoWayDFT.traceCfg_succ, hnt, List.mem_cons] at hm'
              rcases hm' with heq | hm'
              · cases congrArg Prod.fst heq
              · exact hu p' hm'
          | right =>
            rw [movePos_right_of_lt (show (0 : Fin (w.length + 2)).1 + 1 < w.length + 2 by simp)]
              at h
            simp only [Option.map_some, List.nil_append, Option.map_eq_some_iff] at h
            rcases h with ⟨res', hres', rfl⟩
            obtain ⟨k', hr, hm, hu⟩ := ih q' ⟨1, by omega⟩ p res' hres'
            have hst : U.stepCfg w (.sim q p, 0) = some (.sim q' p, ⟨1, by omega⟩, []) := by
              rw [U.stepCfg_left]; dsimp only [U]; rw [hdl]; dsimp only
              rw [movePos_right_of_lt (show (0 : Fin (w.length + 2)).1 + 1 < w.length + 2 by simp)]
              rfl
            have hnt : U.nextCfg w (.sim q p, 0) = some (.sim q' p, ⟨1, by omega⟩) := by
              simp [TwoWayDFT.nextCfg_eq, hst]
            refine ⟨k' + 1, runAux_step_nil U w k' hst hr, ?_, ?_⟩
            · rw [TwoWayDFT.traceCfg_succ, hnt]; exact List.mem_cons_of_mem _ hm
            · intro p' hm'
              rw [TwoWayDFT.traceCfg_succ, hnt, List.mem_cons] at hm'
              rcases hm' with heq | hm'
              · cases congrArg Prod.fst heq
              · exact hu p' hm'
      · by_cases hp1 : pos.1 ≤ w.length
        · let i : Fin w.length := ⟨pos.1 - 1, by omega⟩
          have hpeq : pos = ⟨i.1 + 1, by omega⟩ := Fin.ext (by simp [i]; omega)
          rw [hpeq] at h ⊢
          rw [T.stepCfg_sym] at h
          cases hds : T.deltaSym q w[i] with
          | halt =>
            rw [hds] at h; cases h
            obtain ⟨hr, hm, hu⟩ := hwalk w p (w.length + 1 - (i.1 + 2)) (i.1 + 2) (by omega) rfl
            have hst : U.stepCfg w (.sim q p, ⟨i.1 + 1, by omega⟩) =
                some (.done p, ⟨i.1 + 2, by omega⟩, []) := by
              rw [U.stepCfg_sym]; dsimp only [U]; rw [hds]; dsimp only
              rw [movePos_right_of_lt (show (⟨i.1 + 1, by omega⟩ : Fin (w.length + 2)).1 + 1 <
                w.length + 2 by dsimp; omega)]
              rfl
            have hnt : U.nextCfg w (.sim q p, ⟨i.1 + 1, by omega⟩) =
                some (.done p, ⟨i.1 + 2, by omega⟩) := by
              simp [TwoWayDFT.nextCfg_eq, hst]
            refine ⟨(w.length + 1 - (i.1 + 2)) + 2, runAux_step_nil U w _ hst hr, ?_, ?_⟩
            · rw [TwoWayDFT.traceCfg_succ, hnt]; exact List.mem_cons_of_mem _ hm
            · intro p' hm'
              rw [TwoWayDFT.traceCfg_succ, hnt, List.mem_cons] at hm'
              rcases hm' with heq | hm'
              · cases congrArg Prod.fst heq
              · exact hu p' hm'
          | step q' m out =>
            rw [hds] at h; dsimp only at h
            cases hm_pos : movePos (⟨i.1 + 1, by omega⟩ : Fin (w.length + 2)) m with
            | none =>
              exfalso; cases m with
              | left =>
                rw [movePos_left_of_pos (show 0 < (⟨i.1 + 1, by omega⟩ : Fin (w.length + 2)).1 by
                  simp)] at hm_pos; cases hm_pos
              | stay => rw [movePos_stay] at hm_pos; cases hm_pos
              | right =>
                rw [movePos_right_of_lt (show (⟨i.1 + 1, by omega⟩ : Fin (w.length + 2)).1 + 1 <
                  w.length + 2 by dsimp; omega)] at hm_pos; cases hm_pos
            | some pos' =>
              rw [hm_pos] at h; simp only [Option.map_some, Option.map_eq_some_iff] at h
              rcases h with ⟨res', hres', rfl⟩
              have hfold : List.foldl D.step p ((out.map (·, i) ++ res').map Prod.fst) =
                  List.foldl D.step (List.foldl D.step p out) (res'.map Prod.fst) := by
                simp [List.map_append, List.map_map, Function.comp_def, List.foldl_append]
              obtain ⟨k', hr, hm, hu⟩ := ih q' pos' (List.foldl D.step p out) res' hres'
              have hst : U.stepCfg w (.sim q p, ⟨i.1 + 1, by omega⟩) =
                  some (.sim q' (List.foldl D.step p out), pos', []) := by
                rw [U.stepCfg_sym]; dsimp only [U]; rw [hds]; dsimp only; rw [hm_pos]; rfl
              have hnt : U.nextCfg w (.sim q p, ⟨i.1 + 1, by omega⟩) =
                  some (.sim q' (List.foldl D.step p out), pos') := by
                simp [TwoWayDFT.nextCfg_eq, hst]
              refine ⟨k' + 1, runAux_step_nil U w k' hst hr, ?_, ?_⟩
              · rw [hfold, TwoWayDFT.traceCfg_succ, hnt]; exact List.mem_cons_of_mem _ hm
              · intro p' hm'
                rw [TwoWayDFT.traceCfg_succ, hnt, List.mem_cons] at hm'
                rcases hm' with heq | hm'
                · cases congrArg Prod.fst heq
                · rw [hfold]; exact hu p' hm'
        · have hpeq : pos = Fin.last (w.length + 1) := Fin.ext (by simp only [Fin.val_last]; omega)
          subst hpeq
          rw [T.stepCfg_right] at h
          cases hdr : T.deltaRight q with
          | halt =>
            rw [hdr] at h; cases h
            obtain ⟨hr, hm, hu⟩ := hwalk w p 0 (w.length + 1) (le_refl _) (Nat.sub_self _)
            change U.runAux w 1 (.done p, Fin.last (w.length + 1)) = some [] at hr
            change (.done p, Fin.last (w.length + 1)) ∈
              U.traceCfg w 1 (.done p, Fin.last (w.length + 1)) at hm
            change ∀ p', (.done p', Fin.last (w.length + 1)) ∈
              U.traceCfg w 1 (.done p, Fin.last (w.length + 1)) → p' = p at hu
            have hst : U.stepCfg w (.sim q p, Fin.last (w.length + 1)) =
                some (.done p, Fin.last (w.length + 1), []) := by
              rw [U.stepCfg_right]; dsimp only [U]; rw [hdr]; dsimp only; rw [movePos_stay]; rfl
            have hnt : U.nextCfg w (.sim q p, Fin.last (w.length + 1)) =
                some (.done p, Fin.last (w.length + 1)) := by
              simp [TwoWayDFT.nextCfg_eq, hst]
            refine ⟨2, runAux_step_nil U w 1 hst hr, ?_, ?_⟩
            · rw [TwoWayDFT.traceCfg_succ, hnt]; exact List.mem_cons_of_mem _ hm
            · intro p' hm'
              rw [TwoWayDFT.traceCfg_succ, hnt, List.mem_cons] at hm'
              rcases hm' with heq | hm'
              · cases congrArg Prod.fst heq
              · exact hu p' hm'
          | step q' m =>
            rw [hdr] at h; dsimp only at h
            cases m with
            | right =>
              rw [movePos_right_last] at h; cases h
              obtain ⟨hr, hm, hu⟩ := hwalk w p 0 (w.length + 1) (le_refl _) (Nat.sub_self _)
              change U.runAux w 1 (.done p, Fin.last (w.length + 1)) = some [] at hr
              change (.done p, Fin.last (w.length + 1)) ∈
                U.traceCfg w 1 (.done p, Fin.last (w.length + 1)) at hm
              change ∀ p', (.done p', Fin.last (w.length + 1)) ∈
                U.traceCfg w 1 (.done p, Fin.last (w.length + 1)) → p' = p at hu
              have hst : U.stepCfg w (.sim q p, Fin.last (w.length + 1)) =
                  some (.done p, Fin.last (w.length + 1), []) := by
                rw [U.stepCfg_right]; dsimp only [U]; rw [hdr]; dsimp only; rw [movePos_stay]; rfl
              have hnt : U.nextCfg w (.sim q p, Fin.last (w.length + 1)) =
                  some (.done p, Fin.last (w.length + 1)) := by
                simp [TwoWayDFT.nextCfg_eq, hst]
              refine ⟨2, runAux_step_nil U w 1 hst hr, ?_, ?_⟩
              · rw [TwoWayDFT.traceCfg_succ, hnt]; exact List.mem_cons_of_mem _ hm
              · intro p' hm'
                rw [TwoWayDFT.traceCfg_succ, hnt, List.mem_cons] at hm'
                rcases hm' with heq | hm'
                · cases congrArg Prod.fst heq
                · exact hu p' hm'
            | stay =>
              rw [movePos_stay] at h
              simp only [Option.map_some, List.nil_append, Option.map_eq_some_iff] at h
              rcases h with ⟨res', hres', rfl⟩
              obtain ⟨k', hr, hm, hu⟩ := ih q' (Fin.last (w.length + 1)) p res' hres'
              have hst : U.stepCfg w (.sim q p, Fin.last (w.length + 1)) =
                  some (.sim q' p, Fin.last (w.length + 1), []) := by
                rw [U.stepCfg_right]; dsimp only [U]; rw [hdr]; dsimp only; rw [movePos_stay]; rfl
              have hnt : U.nextCfg w (.sim q p, Fin.last (w.length + 1)) =
                  some (.sim q' p, Fin.last (w.length + 1)) := by
                simp [TwoWayDFT.nextCfg_eq, hst]
              refine ⟨k' + 1, runAux_step_nil U w k' hst hr, ?_, ?_⟩
              · rw [TwoWayDFT.traceCfg_succ, hnt]; exact List.mem_cons_of_mem _ hm
              · intro p' hm'
                rw [TwoWayDFT.traceCfg_succ, hnt, List.mem_cons] at hm'
                rcases hm' with heq | hm'
                · cases congrArg Prod.fst heq
                · exact hu p' hm'
            | left =>
              rw [movePos_left_of_pos (show 0 < (Fin.last (w.length + 1)).1 by simp)] at h
              simp only [Option.map_some, Fin.val_last, Nat.add_sub_cancel, List.nil_append,
                Option.map_eq_some_iff] at h
              rcases h with ⟨res', hres', rfl⟩
              obtain ⟨k', hr, hm, hu⟩ := ih q' ⟨w.length, by omega⟩ p res' hres'
              have hst : U.stepCfg w (.sim q p, Fin.last (w.length + 1)) =
                  some (.sim q' p, ⟨w.length, by omega⟩, []) := by
                rw [U.stepCfg_right]; dsimp only [U]; rw [hdr]; dsimp only
                rw [movePos_left_of_pos (show 0 < (Fin.last (w.length + 1)).1 by simp)]
                simp
              have hnt : U.nextCfg w (.sim q p, Fin.last (w.length + 1)) =
                  some (.sim q' p, ⟨w.length, by omega⟩) := by
                simp [TwoWayDFT.nextCfg_eq, hst]
              refine ⟨k' + 1, runAux_step_nil U w k' hst hr, ?_, ?_⟩
              · rw [TwoWayDFT.traceCfg_succ, hnt]; exact List.mem_cons_of_mem _ hm
              · intro p' hm'
                rw [TwoWayDFT.traceCfg_succ, hnt, List.mem_cons] at hm'
                rcases hm' with heq | hm'
                · cases congrArg Prod.fst heq
                · exact hu p' hm'
  have htrace_eq_of_runAux :
      ∀ (w : List Γ) (k₁ k₂ : ℕ) (c : PreimageState Q P × Fin (w.length + 2)),
      (U.runAux w k₁ c).isSome → (U.runAux w k₂ c).isSome →
      U.traceCfg w k₁ c = U.traceCfg w k₂ c := by
    intro w k₁
    induction k₁ with
    | zero => intro k₂ c h1; simp [TwoWayDFT.runAux_zero] at h1
    | succ k₁ ih =>
      intro k₂ c h1 h2
      cases k₂ with
      | zero => simp [TwoWayDFT.runAux_zero] at h2
      | succ k₂ =>
        simp only [TwoWayDFT.traceCfg_succ]
        cases hn : U.nextCfg w c with
        | none => rfl
        | some c' =>
          simp only [TwoWayDFT.nextCfg_eq, Option.map_eq_some_iff] at hn
          obtain ⟨⟨q', p', out⟩, hst, hp⟩ := hn
          have hceq : (q', p') = c' := hp
          rw [← hceq]
          simp only [TwoWayDFT.runAux_succ, hst, Option.isSome_map] at h1 h2
          exact congrArg (c :: ·) (ih k₂ (q', p') h1 h2)
  rw [isRegular_iff_simpleDFA]
  refine ⟨TwoWayDFT.LeftBehavior (PreimageState Q P), inferInstance, U.leftDFA,
    fun behL => (TwoWayDFT.unfoldOpt (U.nextVisitRight behL.2)
      (Fintype.card (PreimageState Q P)) behL.1).any (fun
        | .done p => acc p
        | .sim _ _ => false), fun w => ?_⟩
  change f w ∈ L ↔ _
  rw [hD (f w), ← hfeq w]
  have hT := T.runAux_card_isSome w (htot w)
  rcases Option.isSome_iff_exists.1 hT with ⟨res, hres⟩
  have hev : T.eval w = res.map Prod.fst := by
    rw [T.eval_eq_map_fst, T.evalOrigin_eq_of_runAux w hres]
  rw [hev]
  obtain ⟨k', hUr, hUm, hUu⟩ := hsim w _ T.start 0 D.start res hres
  have hU_halts : U.HaltsOn w := ⟨k', by rw [hUr]; rfl⟩
  obtain ⟨kmin, hkmin, hmin⟩ := U.exists_minimal_fuel w hU_halts
  have htr_same : U.traceCfg w kmin (U.start, 0) = U.traceCfg w k' (U.start, 0) :=
    htrace_eq_of_runAux w kmin k' (U.start, 0) hkmin (by rw [hUr]; rfl)
  have hvis_eq : TwoWayDFT.unfoldOpt (U.nextVisitRight (U.leftDFA.run w).2)
      (Fintype.card (PreimageState Q P)) (U.leftDFA.run w).1 =
      U.localVisitsAt w (Fin.last (w.length + 1)) := by
    simp [TwoWayDFT.localVisitsAt_eq, SimpleDFA.stateAt_last]
  dsimp only
  rw [hvis_eq, List.any_eq_true]
  constructor
  · intro hacc
    refine ⟨.done (D.run (res.map Prod.fst)), ?_, hacc⟩
    rw [U.mem_localVisitsAt_iff_mem_trace w hkmin hmin, htr_same]
    exact hUm
  · rintro ⟨s, hs, hacc⟩
    rw [U.mem_localVisitsAt_iff_mem_trace w hkmin hmin, htr_same] at hs
    cases s with
    | sim _ _ => cases hacc
    | done p' =>
      have hp' := hUu p' hs
      rw [SimpleDFA.run_eq_foldl, ← hp']; exact hacc

/-! ## Standard combinators for regular functions and regular images -/

/-- Every string homomorphism `List.flatMap g` is regular. -/
theorem IsRegularFun.flatMap {Γ Δ : Type*} (g : Γ → List Δ) :
    IsRegularFun (List.flatMap g) := by
  let T : TwoWayDFT Unit Γ Δ :=
    { start := ()
      deltaLeft := fun () => .step () .right
      deltaSym := fun () c => .step () .right (g c)
      deltaRight := fun () => .halt }
  have hrun : ∀ (w : List Γ) (d i : ℕ) (hi : i ≤ w.length) (hd : w.length - i = d),
      ∃ res, T.runAux w (d + 1) ((), ⟨i + 1, by omega⟩) = some res ∧
        res.map Prod.fst = (w.drop i).flatMap g := by
    intro w d
    induction d with
    | zero =>
      intro i hi hd
      have hiw : i = w.length := by omega
      subst hiw
      refine ⟨[], ?_, by simp⟩
      have hlast : (⟨w.length + 1, by omega⟩ : Fin (w.length + 2)) = Fin.last (w.length + 1) := rfl
      rw [hlast, TwoWayDFT.runAux_succ, T.stepCfg_right]
    | succ d ih =>
      intro i hi hd
      have hilt : i < w.length := by omega
      let idx : Fin w.length := ⟨i, hilt⟩
      obtain ⟨res', hres', hmap'⟩ := ih (i + 1) (by omega) (by omega)
      have hst : T.stepCfg w ((), ⟨idx.1 + 1, by omega⟩) =
          some ((), ⟨i + 2, by omega⟩, (g w[i]).map (·, idx)) := by
        rw [T.stepCfg_sym]; dsimp only [T]
        rw [movePos_right_of_lt (show (⟨idx.1 + 1, by omega⟩ : Fin (w.length + 2)).1 + 1 <
          w.length + 2 by simp [idx]; omega)]
        rfl
      refine ⟨(g w[i]).map (·, idx) ++ res', ?_, ?_⟩
      · exact runAux_step T w (d + 1) hst hres'
      · rw [List.map_append, List.map_map, hmap', ← List.cons_getElem_drop_succ (h := hilt),
          List.flatMap_cons]
        simp [Function.comp_def]
  have hrun0 : ∀ w : List Γ, ∃ res, T.runAux w (w.length + 2) (T.start, 0) = some res ∧
      res.map Prod.fst = w.flatMap g := by
    intro w
    obtain ⟨res, hres, hmap⟩ := hrun w w.length 0 (Nat.zero_le _) (Nat.sub_zero _)
    have hst : T.stepCfg w ((), 0) = some ((), ⟨1, by omega⟩, []) := by
      rw [T.stepCfg_left]; dsimp only [T]
      rw [movePos_right_of_lt (show (0 : Fin (w.length + 2)).1 + 1 < w.length + 2 by simp)]
      rfl
    refine ⟨res, ?_, by simpa using hmap⟩
    exact runAux_step_nil T w (w.length + 1) hst hres
  refine ⟨Unit, inferInstance, T, fun w => ?_, fun w => ?_⟩
  · obtain ⟨res, hres, _⟩ := hrun0 w; exact ⟨w.length + 2, by rw [hres]; rfl⟩
  · obtain ⟨res, hres, hmap⟩ := hrun0 w
    rw [T.eval_eq_map_fst, T.evalOrigin_eq_of_runAux w hres, hmap]

/-- Every letter-to-letter homomorphism `List.map g` is regular. -/
theorem IsRegularFun.map {Γ Δ : Type*} (g : Γ → Δ) : IsRegularFun (List.map g) := by
  have h : List.map g = List.flatMap (fun a => [g a]) := by
    funext w; induction w <;> simp [*]
  rw [h]; exact IsRegularFun.flatMap (fun a => [g a])

/-- The identity function `id : List Γ → List Γ` is regular. -/
theorem IsRegularFun.id {Γ : Type*} : IsRegularFun (_root_.id : List Γ → List Γ) := by
  have h : (_root_.id : List Γ → List Γ) = List.map _root_.id := by
    funext w; exact (List.map_id w).symm
  rw [h]; exact IsRegularFun.map _root_.id

/-- String reversal `List.reverse` is regular. -/
theorem IsRegularFun.reverse {Γ : Type*} : IsRegularFun (List.reverse : List Γ → List Γ) := by
  rcases IsRegularFun.id (Γ := Γ) with ⟨Q, _, U, htot, hU⟩
  obtain ⟨Q', _, V, hV_tot, hV_eq⟩ := Lookahead2DFT.exists_twoWayDFT_of_reverse U htot
  refine ⟨Q', inferInstance, V, hV_tot, fun w => ?_⟩
  rw [V.eval_eq_map_fst, hV_eq w, List.map_map]
  change (U.evalOrigin w.reverse).map Prod.fst = w.reverse
  rw [← U.eval_eq_map_fst, hU w.reverse]; rfl

/-- The constant-on-nonempty function `fun w => if w = [] then [] else c` is regular. -/
theorem IsRegularFun.const_of_ne_nil {Γ Δ : Type*} (c : List Δ) :
    IsRegularFun (fun w : List Γ => if w = [] then [] else c) := by
  let T : TwoWayDFT Bool Γ Δ :=
    { start := false
      deltaLeft := fun _ => .step false .right
      deltaSym := fun b _ => if b then .halt else .step true .stay c
      deltaRight := fun _ => .halt }
  have hcons_run : ∀ (a : Γ) (ws : List Γ),
      T.runAux (a :: ws) 3 (T.start, 0) = some (c.map (·, ⟨0, by simp⟩)) := by
    intro a ws
    have hst0 : T.stepCfg (a :: ws) (false, 0) = some (false, ⟨1, by simp⟩, []) := by
      rw [T.stepCfg_left]; dsimp only [T]
      rw [movePos_right_of_lt (show (0 : Fin ((a :: ws).length + 2)).1 + 1 <
        (a :: ws).length + 2 by simp)]; rfl
    have hst1 : T.stepCfg (a :: ws) (false, ⟨1, by simp⟩) =
        some (true, ⟨1, by simp⟩, c.map (·, ⟨0, by simp⟩)) := by
      have := T.stepCfg_sym (a :: ws) false ⟨0, by simp⟩
      simpa [T, movePos_stay] using this
    have hst2 : T.stepCfg (a :: ws) (true, ⟨1, by simp⟩) = none := by
      have := T.stepCfg_sym (a :: ws) true ⟨0, by simp⟩
      simpa [T] using this
    have hr2 : T.runAux (a :: ws) 1 (true, ⟨1, by simp⟩) = some [] := by
      rw [TwoWayDFT.runAux_succ, hst2]
    have hr1 : T.runAux (a :: ws) 2 (false, ⟨1, by simp⟩) = some (c.map (·, ⟨0, by simp⟩)) := by
      simpa using runAux_step T (a :: ws) 1 hst1 hr2
    exact runAux_step_nil T (a :: ws) 2 hst0 hr1
  refine ⟨Bool, inferInstance, T, ?_, ?_⟩
  · intro w
    cases w with
    | nil =>
      refine ⟨2, ?_⟩
      have hst0 : T.stepCfg [] (false, 0) = some (false, Fin.last 1, []) := by
        rw [T.stepCfg_left]; dsimp only [T]
        rw [movePos_right_of_lt (show (0 : Fin 2).1 + 1 < 2 by simp)]; rfl
      have hst1 : T.stepCfg [] (false, Fin.last 1) = none := T.stepCfg_right [] false
      have hr1 : T.runAux [] 1 (false, Fin.last 1) = some [] := by
        rw [TwoWayDFT.runAux_succ, hst1]
      have hr0 := runAux_step_nil T [] 1 hst0 hr1
      rw [show T.start = false from rfl, hr0]; rfl
    | cons a ws => exact ⟨3, by rw [hcons_run]; rfl⟩
  · intro w
    cases w with
    | nil => simp [TwoWayDFT.eval_nil]
    | cons a ws =>
      rw [T.eval_eq_map_fst, T.evalOrigin_eq_of_runAux (a :: ws) (hcons_run a ws)]
      simp [List.map_map, Function.comp_def]

/-- Pointwise concatenation of two regular functions is regular. -/
theorem IsRegularFun.append {Γ Δ : Type*} {f₁ f₂ : List Γ → List Δ}
    (hf₁ : IsRegularFun f₁) (hf₂ : IsRegularFun f₂) :
    IsRegularFun (fun w => f₁ w ++ f₂ w) := by
  classical
  rcases hf₁ with ⟨Q₁, _, T₁, htot₁, h1⟩
  rcases hf₂ with ⟨Q₂, _, T₂, htot₂, h2⟩
  let Q := (Q₁ ⊕ Unit) ⊕ Q₂
  let in1 (q : Q₁) : Q := .inl (.inl q)
  let rew : Q := .inl (.inr ())
  let in2 (q : Q₂) : Q := .inr q
  let T : TwoWayDFT Q Γ Δ :=
    { start := in1 T₁.start
      deltaLeft := fun
        | .inl (.inl q) =>
          match T₁.deltaLeft q with
          | .halt => .step (in2 T₂.start) .stay
          | .step _ .left => .step (in2 T₂.start) .stay
          | .step q' m => .step (in1 q') m
        | .inl (.inr ()) => .step (in2 T₂.start) .stay
        | .inr q =>
          match T₂.deltaLeft q with
          | .halt => .halt
          | .step q' m => .step (in2 q') m
      deltaSym := fun
        | .inl (.inl q), c =>
          match T₁.deltaSym q c with
          | .halt => .step rew .left []
          | .step q' m out => .step (in1 q') m out
        | .inl (.inr ()), _ => .step rew .left []
        | .inr q, c =>
          match T₂.deltaSym q c with
          | .halt => .halt
          | .step q' m out => .step (in2 q') m out
      deltaRight := fun
        | .inl (.inl q) =>
          match T₁.deltaRight q with
          | .halt => .step rew .left
          | .step _ .right => .step rew .left
          | .step q' m => .step (in1 q') m
        | .inl (.inr ()) => .step rew .left
        | .inr q =>
          match T₂.deltaRight q with
          | .halt => .halt
          | .step q' m => .step (in2 q') m }
  have hsim2 : ∀ (w : List Γ) (k : ℕ) (q : Q₂) (p : Fin (w.length + 2))
      (res : List (Δ × Fin w.length)),
      T₂.runAux w k (q, p) = some res → T.runAux w k (in2 q, p) = some res := by
    intro w k
    induction k with
    | zero => intro q p res h; simp [TwoWayDFT.runAux_zero] at h
    | succ k ih =>
      intro q p res h
      rw [TwoWayDFT.runAux_succ] at h ⊢
      have hst : T.stepCfg w (in2 q, p) =
          (T₂.stepCfg w (q, p)).map fun r => (in2 r.1, r.2.1, r.2.2) := by
        by_cases hp0 : p.1 = 0
        · rw [show p = 0 from Fin.ext hp0, T.stepCfg_left, T₂.stepCfg_left]; dsimp only [T, in2]
          cases T₂.deltaLeft q with
          | halt => rfl
          | step q' m => dsimp only; cases movePos (0 : Fin (w.length + 2)) m <;> rfl
        · by_cases hp1 : p.1 ≤ w.length
          · let i : Fin w.length := ⟨p.1 - 1, by omega⟩
            rw [show p = ⟨i.1 + 1, by omega⟩ from Fin.ext (by simp [i]; omega),
              T.stepCfg_sym, T₂.stepCfg_sym]; dsimp only [T, in2]
            cases T₂.deltaSym q w[i] with
            | halt => rfl
            | step q' m out =>
              dsimp only
              cases movePos (⟨i.1 + 1, by omega⟩ : Fin (w.length + 2)) m <;> rfl
          · rw [show p = Fin.last (w.length + 1) from Fin.ext (by simp only [Fin.val_last]; omega),
              T.stepCfg_right, T₂.stepCfg_right]; dsimp only [T, in2]
            cases T₂.deltaRight q with
            | halt => rfl
            | step q' m => dsimp only; cases movePos (Fin.last (w.length + 1)) m <;> rfl
      rw [hst]
      cases hs : T₂.stepCfg w (q, p) with
      | none => rw [hs] at h; exact h
      | some r =>
        rcases r with ⟨q', p', out⟩
        rw [hs] at h; simp only [Option.map_eq_some_iff] at h
        rcases h with ⟨res', hres', rfl⟩
        simp [ih q' p' res' hres']
  have hrew : ∀ (w : List Γ) (i : ℕ) (hi : i ≤ w.length + 1) {k₂ : ℕ}
      {res₂ : List (Δ × Fin w.length)},
      T.runAux w k₂ (in2 T₂.start, 0) = some res₂ →
      T.runAux w (i + 1 + k₂) (rew, ⟨i, by omega⟩) = some res₂ := by
    intro w i
    induction i with
    | zero =>
      intro _ k₂ res₂ h2'
      have hst : T.stepCfg w (rew, 0) = some (in2 T₂.start, 0, []) := by
        rw [T.stepCfg_left]; dsimp only [T, rew]; rw [movePos_stay]; rfl
      rw [show (0 + 1 + k₂) = k₂ + 1 by omega,
        show (⟨0, by omega⟩ : Fin (w.length + 2)) = 0 from rfl]
      exact runAux_step_nil T w k₂ hst h2'
    | succ i ihi =>
      intro hi k₂ res₂ h2'
      have hst : T.stepCfg w (rew, ⟨i + 1, by omega⟩) = some (rew, ⟨i, by omega⟩, []) := by
        by_cases hiw : i + 1 ≤ w.length
        · let idx : Fin w.length := ⟨i, by omega⟩
          rw [show (⟨i + 1, by omega⟩ : Fin (w.length + 2)) = ⟨idx.1 + 1, by omega⟩ from rfl,
            T.stepCfg_sym]; dsimp only [T, rew]
          rw [movePos_left_of_pos (show 0 < (⟨idx.1 + 1, by omega⟩ : Fin (w.length + 2)).1 by simp)]
          rfl
        · have hlast : (⟨i + 1, by omega⟩ : Fin (w.length + 2)) = Fin.last (w.length + 1) :=
            Fin.ext (by simp; omega)
          rw [hlast, T.stepCfg_right]; dsimp only [T, rew]
          rw [movePos_left_of_pos (show 0 < (Fin.last (w.length + 1)).1 by simp)]
          simp only [Option.map_some, Fin.val_last, Nat.add_sub_cancel, Option.some.injEq,
            Prod.mk.injEq, true_and, and_true]
          exact Fin.ext (by simp; omega)
      rw [show i + 1 + 1 + k₂ = (i + 1 + k₂) + 1 by omega]
      exact runAux_step_nil T w (i + 1 + k₂) hst (ihi (by omega) h2')
  have hsim1 : ∀ (w : List Γ) (k₁ : ℕ) (q : Q₁) (p : Fin (w.length + 2))
      (res₁ : List (Δ × Fin w.length)) {k₂ : ℕ} {res₂ : List (Δ × Fin w.length)},
      T₁.runAux w k₁ (q, p) = some res₁ →
      T.runAux w k₂ (in2 T₂.start, 0) = some res₂ →
      ∃ k, T.runAux w k (in1 q, p) = some (res₁ ++ res₂) := by
    intro w k₁
    induction k₁ with
    | zero => intro q p res₁ _ _ h; simp [TwoWayDFT.runAux_zero] at h
    | succ k₁ ih =>
      intro q p res₁ k₂ res₂ h1' h2'
      rw [TwoWayDFT.runAux_succ] at h1'
      by_cases hp0 : p.1 = 0
      · have hpeq : p = 0 := Fin.ext hp0; subst hpeq
        rw [T₁.stepCfg_left] at h1'
        cases hdl : T₁.deltaLeft q with
        | halt =>
          rw [hdl] at h1'; cases h1'
          refine ⟨k₂ + 1, ?_⟩
          have hst : T.stepCfg w (in1 q, 0) = some (in2 T₂.start, 0, []) := by
            rw [T.stepCfg_left]; dsimp only [T, in1]; rw [hdl]; dsimp only; rw [movePos_stay]; rfl
          exact runAux_step_nil T w k₂ hst h2'
        | step q' m =>
          rw [hdl] at h1'; dsimp only at h1'
          cases m with
          | left =>
            rw [movePos_left_zero] at h1'; cases h1'
            refine ⟨k₂ + 1, ?_⟩
            have hst : T.stepCfg w (in1 q, 0) = some (in2 T₂.start, 0, []) := by
              rw [T.stepCfg_left]; dsimp only [T, in1]; rw [hdl]; dsimp only; rw [movePos_stay]; rfl
            exact runAux_step_nil T w k₂ hst h2'
          | stay =>
            rw [movePos_stay] at h1'
            simp only [Option.map_some, List.nil_append, Option.map_eq_some_iff] at h1'
            rcases h1' with ⟨res', hres', rfl⟩
            obtain ⟨k, hk⟩ := ih q' 0 res' hres' h2'
            have hst : T.stepCfg w (in1 q, 0) = some (in1 q', 0, []) := by
              rw [T.stepCfg_left]; dsimp only [T, in1]; rw [hdl]; dsimp only; rw [movePos_stay]; rfl
            exact ⟨k + 1, runAux_step_nil T w k hst hk⟩
          | right =>
            rw [movePos_right_of_lt (show (0 : Fin (w.length + 2)).1 + 1 < w.length + 2 by simp)]
              at h1'
            simp only [Option.map_some, List.nil_append, Option.map_eq_some_iff] at h1'
            rcases h1' with ⟨res', hres', rfl⟩
            obtain ⟨k, hk⟩ := ih q' ⟨1, by omega⟩ res' hres' h2'
            have hst : T.stepCfg w (in1 q, 0) = some (in1 q', ⟨1, by omega⟩, []) := by
              rw [T.stepCfg_left]; dsimp only [T, in1]; rw [hdl]; dsimp only
              rw [movePos_right_of_lt (show (0 : Fin (w.length + 2)).1 + 1 < w.length + 2 by simp)]
              rfl
            exact ⟨k + 1, runAux_step_nil T w k hst hk⟩
      · by_cases hp1 : p.1 ≤ w.length
        · let i : Fin w.length := ⟨p.1 - 1, by omega⟩
          have hpeq : p = ⟨i.1 + 1, by omega⟩ := Fin.ext (by simp [i]; omega)
          rw [hpeq] at h1' ⊢
          rw [T₁.stepCfg_sym] at h1'
          cases hds : T₁.deltaSym q w[i] with
          | halt =>
            rw [hds] at h1'; cases h1'
            have hst : T.stepCfg w (in1 q, ⟨i.1 + 1, by omega⟩) =
                some (rew, ⟨i.1, by omega⟩, []) := by
              rw [T.stepCfg_sym]; dsimp only [T, in1]; rw [hds]; dsimp only
              rw [movePos_left_of_pos (show 0 < (⟨i.1 + 1, by omega⟩ : Fin (w.length + 2)).1 by
                simp)]
              rfl
            exact ⟨i.1 + 1 + k₂ + 1,
              runAux_step_nil T w (i.1 + 1 + k₂) hst (hrew w i.1 (by omega) h2')⟩
          | step q' m out =>
            rw [hds] at h1'; dsimp only at h1'
            cases hm : movePos (⟨i.1 + 1, by omega⟩ : Fin (w.length + 2)) m with
            | none =>
              exfalso; cases m with
              | left =>
                rw [movePos_left_of_pos (show 0 < (⟨i.1 + 1, by omega⟩ : Fin (w.length + 2)).1 by
                  simp)] at hm; cases hm
              | stay => rw [movePos_stay] at hm; cases hm
              | right =>
                rw [movePos_right_of_lt (show (⟨i.1 + 1, by omega⟩ : Fin (w.length + 2)).1 + 1 <
                  w.length + 2 by dsimp; omega)] at hm; cases hm
            | some p' =>
              rw [hm] at h1'; simp only [Option.map_some, Option.map_eq_some_iff] at h1'
              rcases h1' with ⟨res', hres', rfl⟩
              obtain ⟨k, hk⟩ := ih q' p' res' hres' h2'
              have hst : T.stepCfg w (in1 q, ⟨i.1 + 1, by omega⟩) =
                  some (in1 q', p', out.map (·, i)) := by
                rw [T.stepCfg_sym]; dsimp only [T, in1]; rw [hds]; dsimp only; rw [hm]; rfl
              exact ⟨k + 1, by rw [List.append_assoc]; exact runAux_step T w k hst hk⟩
        · have hpeq : p = Fin.last (w.length + 1) := Fin.ext (by simp only [Fin.val_last]; omega)
          subst hpeq
          rw [T₁.stepCfg_right] at h1'
          cases hdr : T₁.deltaRight q with
          | halt =>
            rw [hdr] at h1'; cases h1'
            have hst : T.stepCfg w (in1 q, Fin.last (w.length + 1)) =
                some (rew, ⟨w.length, by omega⟩, []) := by
              rw [T.stepCfg_right]; dsimp only [T, in1]; rw [hdr]; dsimp only
              rw [movePos_left_of_pos (show 0 < (Fin.last (w.length + 1)).1 by simp)]
              simp
            exact ⟨w.length + 1 + k₂ + 1,
              runAux_step_nil T w (w.length + 1 + k₂) hst (hrew w w.length (by omega) h2')⟩
          | step q' m =>
            rw [hdr] at h1'; dsimp only at h1'
            cases m with
            | right =>
              rw [movePos_right_last] at h1'; cases h1'
              have hst : T.stepCfg w (in1 q, Fin.last (w.length + 1)) =
                  some (rew, ⟨w.length, by omega⟩, []) := by
                rw [T.stepCfg_right]; dsimp only [T, in1]; rw [hdr]; dsimp only
                rw [movePos_left_of_pos (show 0 < (Fin.last (w.length + 1)).1 by simp)]
                simp
              exact ⟨w.length + 1 + k₂ + 1,
                runAux_step_nil T w (w.length + 1 + k₂) hst (hrew w w.length (by omega) h2')⟩
            | stay =>
              rw [movePos_stay] at h1'
              simp only [Option.map_some, List.nil_append, Option.map_eq_some_iff] at h1'
              rcases h1' with ⟨res', hres', rfl⟩
              obtain ⟨k, hk⟩ := ih q' (Fin.last (w.length + 1)) res' hres' h2'
              have hst : T.stepCfg w (in1 q, Fin.last (w.length + 1)) =
                  some (in1 q', Fin.last (w.length + 1), []) := by
                rw [T.stepCfg_right]; dsimp only [T, in1]; rw [hdr]; dsimp only
                rw [movePos_stay]; rfl
              exact ⟨k + 1, runAux_step_nil T w k hst hk⟩
            | left =>
              rw [movePos_left_of_pos (show 0 < (Fin.last (w.length + 1)).1 by simp)] at h1'
              simp only [Option.map_some, Fin.val_last, Nat.add_sub_cancel, List.nil_append,
                Option.map_eq_some_iff] at h1'
              rcases h1' with ⟨res', hres', rfl⟩
              obtain ⟨k, hk⟩ := ih q' ⟨w.length, by omega⟩ res' hres' h2'
              have hst : T.stepCfg w (in1 q, Fin.last (w.length + 1)) =
                  some (in1 q', ⟨w.length, by omega⟩, []) := by
                rw [T.stepCfg_right]; dsimp only [T, in1]; rw [hdr]; dsimp only
                rw [movePos_left_of_pos (show 0 < (Fin.last (w.length + 1)).1 by simp)]
                simp
              exact ⟨k + 1, runAux_step_nil T w k hst hk⟩
  have hmain : ∀ w, ∃ k, T.runAux w k (T.start, 0) = some (T₁.evalOrigin w ++ T₂.evalOrigin w) := by
    intro w
    rcases Option.isSome_iff_exists.1 (T₁.runAux_card_isSome w (htot₁ w)) with ⟨r₁, hr₁⟩
    rcases Option.isSome_iff_exists.1 (T₂.runAux_card_isSome w (htot₂ w)) with ⟨r₂, hr₂⟩
    rw [T₁.evalOrigin_eq_of_runAux w hr₁, T₂.evalOrigin_eq_of_runAux w hr₂]
    exact hsim1 w _ T₁.start 0 r₁ hr₁ (hsim2 w _ T₂.start 0 r₂ hr₂)
  refine ⟨Q, inferInstance, T, fun w => ?_, fun w => ?_⟩
  · obtain ⟨k, hk⟩ := hmain w; exact ⟨k, by rw [hk]; rfl⟩
  · obtain ⟨k, hk⟩ := hmain w
    rw [T.eval_eq_map_fst, T.evalOrigin_eq_of_runAux w hk, List.map_append, ← T₁.eval_eq_map_fst,
      ← T₂.eval_eq_map_fst, h1 w, h2 w]

/-- Regular-domain case split of two regular functions is regular. -/
theorem IsRegularFun.piecewise_regular {Γ Δ : Type*} {L : Language Γ}
    [DecidablePred (· ∈ L)] {f₁ f₂ : List Γ → List Δ}
    (hL : L.IsRegular) (hf₁ : IsRegularFun f₁) (hf₂ : IsRegularFun f₂) :
    IsRegularFun (fun w => if w ∈ L then f₁ w else f₂ w) := by
  classical
  obtain ⟨P, _, D, acc, hD⟩ := isRegular_iff_simpleDFA.1 hL
  rcases hf₁ with ⟨Q₁, _, T₁, htot₁, h1⟩
  rcases hf₂ with ⟨Q₂, _, T₂, htot₂, h2⟩
  let Q := (P ⊕ Bool) ⊕ (Q₁ ⊕ Q₂)
  let scan (p : P) : Q := .inl (.inl p)
  let ret (b : Bool) : Q := .inl (.inr b)
  let in1 (q : Q₁) : Q := .inr (.inl q)
  let in2 (q : Q₂) : Q := .inr (.inr q)
  let T : TwoWayDFT Q Γ Δ :=
    { start := scan D.start
      deltaLeft := fun
        | .inl (.inl p) => .step (scan p) .right
        | .inl (.inr b) => .step (if b then in1 T₁.start else in2 T₂.start) .stay
        | .inr (.inl q) =>
          match T₁.deltaLeft q with | .halt => .halt | .step q' m => .step (in1 q') m
        | .inr (.inr q) =>
          match T₂.deltaLeft q with | .halt => .halt | .step q' m => .step (in2 q') m
      deltaSym := fun
        | .inl (.inl p), c => .step (scan (D.step p c)) .right []
        | .inl (.inr b), _ => .step (ret b) .left []
        | .inr (.inl q), c =>
          match T₁.deltaSym q c with | .halt => .halt | .step q' m out => .step (in1 q') m out
        | .inr (.inr q), c =>
          match T₂.deltaSym q c with | .halt => .halt | .step q' m out => .step (in2 q') m out
      deltaRight := fun
        | .inl (.inl p) => .step (ret (acc p)) .left
        | .inl (.inr b) => .step (ret b) .left
        | .inr (.inl q) =>
          match T₁.deltaRight q with | .halt => .halt | .step q' m => .step (in1 q') m
        | .inr (.inr q) =>
          match T₂.deltaRight q with | .halt => .halt | .step q' m => .step (in2 q') m }
  have hsim1 : ∀ (w : List Γ) (k : ℕ) (q : Q₁) (p : Fin (w.length + 2))
      (res : List (Δ × Fin w.length)),
      T₁.runAux w k (q, p) = some res → T.runAux w k (in1 q, p) = some res := by
    intro w k
    induction k with
    | zero => intro q p res h; simp [TwoWayDFT.runAux_zero] at h
    | succ k ih =>
      intro q p res h
      rw [TwoWayDFT.runAux_succ] at h ⊢
      have hst : T.stepCfg w (in1 q, p) =
          (T₁.stepCfg w (q, p)).map fun r => (in1 r.1, r.2.1, r.2.2) := by
        by_cases hp0 : p.1 = 0
        · rw [show p = 0 from Fin.ext hp0, T.stepCfg_left, T₁.stepCfg_left]; dsimp only [T, in1]
          cases T₁.deltaLeft q with
          | halt => rfl
          | step q' m => dsimp only; cases movePos (0 : Fin (w.length + 2)) m <;> rfl
        · by_cases hp1 : p.1 ≤ w.length
          · let i : Fin w.length := ⟨p.1 - 1, by omega⟩
            rw [show p = ⟨i.1 + 1, by omega⟩ from Fin.ext (by simp [i]; omega),
              T.stepCfg_sym, T₁.stepCfg_sym]; dsimp only [T, in1]
            cases T₁.deltaSym q w[i] with
            | halt => rfl
            | step q' m out =>
              dsimp only
              cases movePos (⟨i.1 + 1, by omega⟩ : Fin (w.length + 2)) m <;> rfl
          · rw [show p = Fin.last (w.length + 1) from Fin.ext (by simp only [Fin.val_last]; omega),
              T.stepCfg_right, T₁.stepCfg_right]; dsimp only [T, in1]
            cases T₁.deltaRight q with
            | halt => rfl
            | step q' m => dsimp only; cases movePos (Fin.last (w.length + 1)) m <;> rfl
      rw [hst]
      cases hs : T₁.stepCfg w (q, p) with
      | none => rw [hs] at h; exact h
      | some r =>
        rcases r with ⟨q', p', out⟩
        rw [hs] at h; simp only [Option.map_eq_some_iff] at h
        rcases h with ⟨res', hres', rfl⟩; simp [ih q' p' res' hres']
  have hsim2 : ∀ (w : List Γ) (k : ℕ) (q : Q₂) (p : Fin (w.length + 2))
      (res : List (Δ × Fin w.length)),
      T₂.runAux w k (q, p) = some res → T.runAux w k (in2 q, p) = some res := by
    intro w k
    induction k with
    | zero => intro q p res h; simp [TwoWayDFT.runAux_zero] at h
    | succ k ih =>
      intro q p res h
      rw [TwoWayDFT.runAux_succ] at h ⊢
      have hst : T.stepCfg w (in2 q, p) =
          (T₂.stepCfg w (q, p)).map fun r => (in2 r.1, r.2.1, r.2.2) := by
        by_cases hp0 : p.1 = 0
        · rw [show p = 0 from Fin.ext hp0, T.stepCfg_left, T₂.stepCfg_left]; dsimp only [T, in2]
          cases T₂.deltaLeft q with
          | halt => rfl
          | step q' m => dsimp only; cases movePos (0 : Fin (w.length + 2)) m <;> rfl
        · by_cases hp1 : p.1 ≤ w.length
          · let i : Fin w.length := ⟨p.1 - 1, by omega⟩
            rw [show p = ⟨i.1 + 1, by omega⟩ from Fin.ext (by simp [i]; omega),
              T.stepCfg_sym, T₂.stepCfg_sym]; dsimp only [T, in2]
            cases T₂.deltaSym q w[i] with
            | halt => rfl
            | step q' m out =>
              dsimp only
              cases movePos (⟨i.1 + 1, by omega⟩ : Fin (w.length + 2)) m <;> rfl
          · rw [show p = Fin.last (w.length + 1) from Fin.ext (by simp only [Fin.val_last]; omega),
              T.stepCfg_right, T₂.stepCfg_right]; dsimp only [T, in2]
            cases T₂.deltaRight q with
            | halt => rfl
            | step q' m => dsimp only; cases movePos (Fin.last (w.length + 1)) m <;> rfl
      rw [hst]
      cases hs : T₂.stepCfg w (q, p) with
      | none => rw [hs] at h; exact h
      | some r =>
        rcases r with ⟨q', p', out⟩
        rw [hs] at h; simp only [Option.map_eq_some_iff] at h
        rcases h with ⟨res', hres', rfl⟩; simp [ih q' p' res' hres']
  have hret : ∀ (w : List Γ) (b : Bool) (i : ℕ) (hi : i ≤ w.length) {k : ℕ}
      {res : List (Δ × Fin w.length)},
      T.runAux w k (if b then in1 T₁.start else in2 T₂.start, 0) = some res →
      T.runAux w (i + 1 + k) (ret b, ⟨i, by omega⟩) = some res := by
    intro w b i
    induction i with
    | zero =>
      intro _ k res hr
      have hst : T.stepCfg w (ret b, 0) =
          some (if b then in1 T₁.start else in2 T₂.start, 0, []) := by
        rw [T.stepCfg_left]; dsimp only [T, ret]; rw [movePos_stay]; rfl
      rw [show 0 + 1 + k = k + 1 by omega, show (⟨0, by omega⟩ : Fin (w.length + 2)) = 0 from rfl]
      exact runAux_step_nil T w k hst hr
    | succ i ihi =>
      intro hi k res hr
      let idx : Fin w.length := ⟨i, by omega⟩
      have hst : T.stepCfg w (ret b, ⟨idx.1 + 1, by omega⟩) =
          some (ret b, ⟨i, by omega⟩, []) := by
        rw [T.stepCfg_sym]; dsimp only [T, ret]
        rw [movePos_left_of_pos (show 0 < (⟨idx.1 + 1, by omega⟩ : Fin (w.length + 2)).1 by simp)]
        rfl
      rw [show i + 1 + 1 + k = (i + 1 + k) + 1 by omega,
        show (⟨i + 1, by omega⟩ : Fin (w.length + 2)) = ⟨idx.1 + 1, by omega⟩ from rfl]
      exact runAux_step_nil T w (i + 1 + k) hst (ihi (by omega) hr)
  have hscan : ∀ (w : List Γ) (d i : ℕ) (hi : i ≤ w.length) (hd : w.length - i = d)
      {k : ℕ} {res : List (Δ × Fin w.length)},
      T.runAux w k (ret (acc (D.run w)), ⟨w.length, by omega⟩) = some res →
      T.runAux w (d + 1 + k) (scan (D.run (w.take i)), ⟨i + 1, by omega⟩) = some res := by
    intro w d
    induction d with
    | zero =>
      intro i hi hd k res hr
      have hiw : i = w.length := by omega
      subst hiw
      have hlast : (⟨w.length + 1, by omega⟩ : Fin (w.length + 2)) = Fin.last (w.length + 1) := rfl
      have hst : T.stepCfg w (scan (D.run w), Fin.last (w.length + 1)) =
          some (ret (acc (D.run w)), ⟨w.length, by omega⟩, []) := by
        rw [T.stepCfg_right]; dsimp only [T, scan]
        rw [movePos_left_of_pos (show 0 < (Fin.last (w.length + 1)).1 by simp)]
        simp
      rw [show 0 + 1 + k = k + 1 by omega, hlast, List.take_length]
      exact runAux_step_nil T w k hst hr
    | succ d ihd =>
      intro i hi hd k res hr
      have hilt : i < w.length := by omega
      let idx : Fin w.length := ⟨i, hilt⟩
      have hstep_run : D.step (D.run (w.take i)) w[i] = D.run (w.take (i + 1)) := by
        rw [list_take_succ_eq w hilt, SimpleDFA.run_append_singleton]
      have hst : T.stepCfg w (scan (D.run (w.take i)), ⟨idx.1 + 1, by omega⟩) =
          some (scan (D.run (w.take (i + 1))), ⟨i + 2, by omega⟩, []) := by
        rw [T.stepCfg_sym]; dsimp only [T, scan]
        rw [movePos_right_of_lt (show (⟨idx.1 + 1, by omega⟩ : Fin (w.length + 2)).1 + 1 <
          w.length + 2 by simp [idx]; omega)]
        simp only [Option.map_some, List.map_nil, Option.some.injEq, Prod.mk.injEq, and_true]
        exact ⟨congrArg scan hstep_run, rfl⟩
      rw [show d + 1 + 1 + k = (d + 1 + k) + 1 by omega,
        show (⟨i + 1, by omega⟩ : Fin (w.length + 2)) = ⟨idx.1 + 1, by omega⟩ from rfl]
      exact runAux_step_nil T w (d + 1 + k) hst (ihd (i + 1) (by omega) (by omega) hr)
  have hmain : ∀ w, ∃ k, T.runAux w k (T.start, 0) =
      some (if w ∈ L then T₁.evalOrigin w else T₂.evalOrigin w) := by
    intro w
    have hst0 : T.stepCfg w (scan D.start, 0) = some (scan D.start, ⟨1, by omega⟩, []) := by
      rw [T.stepCfg_left]; dsimp only [T, scan]
      rw [movePos_right_of_lt (show (0 : Fin (w.length + 2)).1 + 1 < w.length + 2 by simp)]; rfl
    by_cases hw : w ∈ L
    · have hacc : acc (D.run w) = true := (hD w).1 hw
      rcases Option.isSome_iff_exists.1 (T₁.runAux_card_isSome w (htot₁ w)) with ⟨r₁, hr₁⟩
      have hT1 := hsim1 w _ T₁.start 0 r₁ hr₁
      have hret1 := hret w true w.length (le_refl _) (by simpa using hT1)
      have hsc := hscan w w.length 0 (Nat.zero_le _) (Nat.sub_zero _) (by simpa [hacc] using hret1)
      refine ⟨w.length + 1 + (w.length + 1 + Fintype.card Q₁ * (w.length + 2)) + 1, ?_⟩
      simp only [List.take_zero, SimpleDFA.run_nil] at hsc
      rw [show T.start = scan D.start from rfl, runAux_step_nil T w _ hst0 hsc]
      simp only [hw, ↓reduceIte, T₁.evalOrigin_eq_of_runAux w hr₁]
    · have hacc : acc (D.run w) = false := Bool.eq_false_iff.2 (fun h => hw ((hD w).2 h))
      rcases Option.isSome_iff_exists.1 (T₂.runAux_card_isSome w (htot₂ w)) with ⟨r₂, hr₂⟩
      have hT2 := hsim2 w _ T₂.start 0 r₂ hr₂
      have hret2 := hret w false w.length (le_refl _) (by simpa using hT2)
      have hsc := hscan w w.length 0 (Nat.zero_le _) (Nat.sub_zero _) (by simpa [hacc] using hret2)
      refine ⟨w.length + 1 + (w.length + 1 + Fintype.card Q₂ * (w.length + 2)) + 1, ?_⟩
      simp only [List.take_zero, SimpleDFA.run_nil] at hsc
      rw [show T.start = scan D.start from rfl, runAux_step_nil T w _ hst0 hsc]
      simp only [hw, ↓reduceIte, T₂.evalOrigin_eq_of_runAux w hr₂]
  refine ⟨Q, inferInstance, T, fun w => ?_, fun w => ?_⟩
  · obtain ⟨k, hk⟩ := hmain w; exact ⟨k, by rw [hk]; rfl⟩
  · obtain ⟨k, hk⟩ := hmain w
    rw [T.eval_eq_map_fst, T.evalOrigin_eq_of_runAux w hk]
    by_cases hw : w ∈ L <;>
      simp [hw, ← T₁.eval_eq_map_fst, ← T₂.eval_eq_map_fst, h1, h2]

/-- The image of a regular image under a regular function is a regular image. -/
theorem IsRegularImage.image {Γ Δ : Type*} {L : Set (List Γ)} {g : List Γ → List Δ}
    (hL : IsRegularImage L) (hg : IsRegularFun g) : IsRegularImage (g '' L) := by
  rcases hL with ⟨A, _, f, hf, rfl⟩
  refine ⟨A, inferInstance, g ∘ f, hf.comp hg, ?_⟩
  ext y; simp

/-- Regular images are closed under binary union. -/
theorem IsRegularImage.union {Δ : Type*} {L₁ L₂ : Set (List Δ)}
    (h₁ : IsRegularImage L₁) (h₂ : IsRegularImage L₂) : IsRegularImage (L₁ ∪ L₂) := by
  classical
  rcases h₁ with ⟨Γ₁, _, f₁, hf₁, rfl⟩
  rcases h₂ with ⟨Γ₂, _, f₂, hf₂, rfl⟩
  let L_left : Language (Γ₁ ⊕ Γ₂) := {w | ∀ c ∈ w, Sum.isLeft c = true}
  let L_right : Language (Γ₁ ⊕ Γ₂) := {w | ∀ c ∈ w, Sum.isRight c = true}
  have hL_left : L_left.IsRegular := by
    rw [isRegular_iff_simpleDFA]
    refine ⟨Bool, inferInstance, ⟨true, fun b c => b && Sum.isLeft c⟩, id, fun w => ?_⟩
    have hfold : ∀ (b : Bool) (u : List (Γ₁ ⊕ Γ₂)),
        List.foldl (fun b c => b && Sum.isLeft c) b u = true ↔
          b = true ∧ ∀ c ∈ u, Sum.isLeft c = true := by
      intro b u
      induction u generalizing b with
      | nil => simp
      | cons a us ih =>
        simp only [List.foldl_cons, ih, Bool.and_eq_true, List.mem_cons, forall_eq_or_imp]
        tauto
    change (∀ c ∈ w, Sum.isLeft c = true) ↔ List.foldl _ true w = true
    rw [hfold]; simp
  have hL_right : L_right.IsRegular := by
    rw [isRegular_iff_simpleDFA]
    refine ⟨Bool, inferInstance, ⟨true, fun b c => b && Sum.isRight c⟩, id, fun w => ?_⟩
    have hfold : ∀ (b : Bool) (u : List (Γ₁ ⊕ Γ₂)),
        List.foldl (fun b c => b && Sum.isRight c) b u = true ↔
          b = true ∧ ∀ c ∈ u, Sum.isRight c = true := by
      intro b u
      induction u generalizing b with
      | nil => simp
      | cons a us ih =>
        simp only [List.foldl_cons, ih, Bool.and_eq_true, List.mem_cons, forall_eq_or_imp]
        tauto
    change (∀ c ∈ w, Sum.isRight c = true) ↔ List.foldl _ true w = true
    rw [hfold]; simp
  let proj₁ : List (Γ₁ ⊕ Γ₂) → List Γ₁ := List.flatMap (fun | .inl a => [a] | .inr _ => [])
  let proj₂ : List (Γ₁ ⊕ Γ₂) → List Γ₂ := List.flatMap (fun | .inl _ => [] | .inr b => [b])
  have hproj₁ : ∀ l : List Γ₁, proj₁ (l.map Sum.inl) = l := by
    intro l; induction l with | nil => rfl | cons x xs ih => simp [proj₁, ih]
  have hproj₂ : ∀ l : List Γ₂, proj₂ (l.map Sum.inr) = l := by
    intro l; induction l with | nil => rfl | cons x xs ih => simp [proj₂, ih]
  have hf₁' : IsRegularFun (f₁ ∘ proj₁) := (IsRegularFun.flatMap _).comp hf₁
  have hf₂' : IsRegularFun (f₂ ∘ proj₂) := (IsRegularFun.flatMap _).comp hf₂
  have hnil : IsRegularFun (fun _ : List (Γ₁ ⊕ Γ₂) => ([] : List Δ)) := by
    have h : (fun _ : List (Γ₁ ⊕ Γ₂) => ([] : List Δ)) = List.flatMap (fun _ => []) := by
      funext w; induction w with | nil => rfl | cons _ _ ih => exact ih
    rw [h]; exact IsRegularFun.flatMap _
  have hcomb : IsRegularFun (fun w =>
      if w ∈ L_left then (f₁ ∘ proj₁) w
      else if w ∈ L_right then (f₂ ∘ proj₂) w else []) :=
    IsRegularFun.piecewise_regular hL_left hf₁'
      (IsRegularFun.piecewise_regular hL_right hf₂' hnil)
  refine ⟨Γ₁ ⊕ Γ₂, inferInstance, _, hcomb, ?_⟩
  ext y
  simp only [Set.mem_range, Set.mem_union]
  constructor
  · rintro ⟨w, rfl⟩
    by_cases hw1 : w ∈ L_left
    · simp only [hw1, ↓reduceIte]; exact Or.inl ⟨proj₁ w, rfl⟩
    · by_cases hw2 : w ∈ L_right
      · simp only [hw1, hw2, ↓reduceIte]; exact Or.inr ⟨proj₂ w, rfl⟩
      · simp only [hw1, hw2, ↓reduceIte]; exact Or.inl ⟨[], hf₁.map_nil⟩
  · rintro (⟨u, rfl⟩ | ⟨v, rfl⟩)
    · refine ⟨u.map Sum.inl, ?_⟩
      have hu : u.map Sum.inl ∈ L_left := by
        intro c hc; rcases List.mem_map.1 hc with ⟨a, _, rfl⟩; rfl
      simp only [hu, ↓reduceIte, Function.comp_apply, hproj₁]
    · cases v with
      | nil =>
        refine ⟨[], ?_⟩
        have h0 : ([] : List (Γ₁ ⊕ Γ₂)) ∈ L_left := by intro c hc; cases hc
        simp only [h0, ↓reduceIte, Function.comp_apply, proj₁, List.flatMap_nil, hf₁.map_nil,
          hf₂.map_nil]
      | cons b vs =>
        refine ⟨(b :: vs).map Sum.inr, ?_⟩
        have hv1 : (b :: vs).map Sum.inr ∉ L_left := by
          intro h
          have := h (.inr b) (by simp)
          simp at this
        have hv2 : (b :: vs).map Sum.inr ∈ L_right := by
          intro c hc; rcases List.mem_map.1 hc with ⟨x, _, rfl⟩; rfl
        simp only [hv1, hv2, ↓reduceIte, Function.comp_apply, hproj₂]

end Papers.arxiv_2301_09234
