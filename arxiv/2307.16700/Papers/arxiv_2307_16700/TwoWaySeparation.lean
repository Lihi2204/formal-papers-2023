module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giovanni Pighizzini, Luca Prigioniero,
   "Forgetting 1-Limited Automata", arXiv:2307.16700, https://arxiv.org/abs/2307.16700, DOI:
   https://doi.org/10.4204/EPTCS.388.10. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Card
public import Papers.arxiv_2307_16700.Defs

import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Relation
import Papers.arxiv_2307_16700.Fooling

/-!
# Forgetting 1-Limited vs. Two-Way Automata (Section 6.1) and Non-Vacuity Witnesses

This module formalizes the exponential separation between `2DFA` and `ForgettingLA` in Section 6
of `arXiv:2307.16700`, together with explicit joint-hypothesis non-vacuity witnesses for the core
`ForgettingLA` and `TwoWayFA` carriers:

- `langE`: the language `E_n = { w ∈ {a, b}* | ∃ x ∈ {a, b}^n, ∃ y z, w = x y = z x }`.
- `langE_twdfa_upperbound`, `langE_fla_lowerbound`, `theorem_ten_twdfa_vs_fla`:
  **Theorem 10 (`th:2DFA->F`, line 1036)** — `E_n` is accepted by a `2DFA` with `9 * n` (`O(n)`)
  states (for `n > 0`), while every `ForgettingLA` accepting `E_n` requires at least `2 ^ n`
  states (via Lemma 1, `fla_card_ge_of_foolingSet`).
- `nonvacuity_forgettingLA` & `nonvacuity_twoWayFA`: non-degenerate joint-hypothesis witnesses.
-/

public section

namespace Papers.arxiv_2307_16700

/-! ### 1. The language `E_n` and Theorem 10 (`th:2DFA->F`) -/

/-- Language `E_n = { w ∈ {a, b}* | ∃ x ∈ {a, b}^n, ∃ y z, w = x y = z x }` (line 995):
binary words whose length-`n` prefix equals their length-`n` suffix. -/
def langE (n : ℕ) : Language BinSym :=
  { w | ∃ x y z : List BinSym, x.length = n ∧ w = x ++ y ∧ w = z ++ x }

theorem mem_langE_iff {n : ℕ} {w : List BinSym} :
    w ∈ langE n ↔
      ∃ hlen : n ≤ w.length,
        ∀ i : Fin n,
          w[i.val]'(by have := i.isLt; omega) =
            w[w.length - n + i.val]'(by have := i.isLt; omega) := by
  constructor
  · rintro ⟨x, y, z, hxlen, hxy, hzx⟩
    have hlen : n ≤ w.length := by rw [hxy, List.length_append, hxlen]; omega
    refine ⟨hlen, fun i => ?_⟩
    have h1 : w[i.val]'(by have := i.isLt; omega) = x[i.val]'(by have := i.isLt; omega) := by
      have hget : w[i.val]'(by have := i.isLt; omega) =
          (x ++ y)[i.val]'(by rw [← hxy]; have := i.isLt; omega) := by
        simp [hxy]
      rw [hget, List.getElem_append_left (by have := i.isLt; omega)]
    have hzlen : z.length = w.length - n := by
      have : w.length = z.length + n := by rw [hzx, List.length_append, hxlen]
      omega
    have h2 : w[w.length - n + i.val]'(by have := i.isLt; omega) =
        x[i.val]'(by have := i.isLt; omega) := by
      simp only [hzx, List.length_append, hxlen, Nat.add_sub_cancel]
      rw [List.getElem_append_right (by omega)]
      simp
    exact h1.trans h2.symm
  · rintro ⟨hlen, heq⟩
    refine ⟨w.take n, w.drop n, w.take (w.length - n), List.length_take_of_le hlen,
      (List.take_append_drop n w).symm, ?_⟩
    apply List.ext_getElem
    · simp [List.length_take, List.length_append]; omega
    · intro k hk1 hk2
      by_cases hlt : k < w.length - n
      · rw [List.getElem_append_left (by simp [List.length_take]; omega), List.getElem_take]
      · have hle : (w.take (w.length - n)).length ≤ k := by simp [List.length_take]; omega
        rw [List.getElem_append_right hle, List.getElem_take]
        have hlen_t : (w.take (w.length - n)).length = w.length - n :=
          List.length_take_of_le (by omega)
        have hi_lt : k - (w.length - n) < n := by omega
        have h := heq ⟨k - (w.length - n), hi_lt⟩
        have hidx : w.length - n + (k - (w.length - n)) = k := by omega
        have hsymm : w[w.length - n + (k - (w.length - n))]'(by omega) =
            w[k - (w.length - n)]'(by omega) := h.symm
        simp only [hlen_t]
        exact (by simpa [hidx] using hsymm)

/-- State space of the `9 * n`-state `2DFA` recognizing `langE n` (`n > 0`). -/
private inductive EState (n : ℕ) : Type
  | walkL (k : Fin n)
  | backL (s : BinSym) (c : Fin n)
  | crossR (s : BinSym) (c : Fin n)
  | findR (s : BinSym) (d : Fin n)
  | backR (c : Fin n)
  | crossL (k : Fin n)
  deriving DecidableEq

private def eStateEquiv (n : ℕ) :
    EState n ≃
      (Fin n ⊕ (BinSym × Fin n) ⊕ (BinSym × Fin n)) ⊕
      ((BinSym × Fin n) ⊕ Fin n ⊕ Fin n) where
  toFun
    | .walkL k => .inl (.inl k)
    | .backL s c => .inl (.inr (.inl (s, c)))
    | .crossR s c => .inl (.inr (.inr (s, c)))
    | .findR s d => .inr (.inl (s, d))
    | .backR c => .inr (.inr (.inl c))
    | .crossL k => .inr (.inr (.inr k))
  invFun
    | .inl (.inl k) => .walkL k
    | .inl (.inr (.inl (s, c))) => .backL s c
    | .inl (.inr (.inr (s, c))) => .crossR s c
    | .inr (.inl (s, d)) => .findR s d
    | .inr (.inr (.inl c)) => .backR c
    | .inr (.inr (.inr k)) => .crossL k
  left_inv := by rintro (_ | _ | _ | _ | _ | _) <;> rfl
  right_inv := by rintro ((_ | _ | _) | (_ | _ | _)) <;> rfl

private instance (n : ℕ) : Fintype (EState n) := Fintype.ofEquiv _ (eStateEquiv n).symm

private lemma card_eState (n : ℕ) : Fintype.card (EState n) = 9 * n := by
  rw [Fintype.card_congr (eStateEquiv n)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, card_binSym]
  omega

/-- **Theorem 10 (`th:2DFA->F`, `2DFA` upper bound)**: for every `n > 0`, `langE n` is accepted
by a `2DFA` with `9 * n` (`O(n)`) states. -/
theorem langE_twdfa_upperbound {n : ℕ} (hn : 0 < n) :
    ∃ (Q : Type) (_ : Fintype Q) (M : TwoWayFA BinSym Q),
      Fintype.card Q = 9 * n ∧ M.IsDeterministic ∧ M.accepts = langE n := by
  let M : TwoWayFA BinSym (EState n) :=
    { start := .walkL ⟨0, hn⟩
      accept := { .backR ⟨0, hn⟩ }
      δ := fun st sym => match st, sym with
        | .walkL k, .input s =>
          if hk : 0 < k.val then { (.walkL ⟨k.val - 1, by have := k.isLt; omega⟩, .right) }
          else { (.backL s ⟨0, hn⟩, .left) }
        | .walkL _, _ => ∅
        | .backL s c, .input _ =>
          if hc : c.val + 1 < n then { (.backL s ⟨c.val + 1, hc⟩, .left) } else ∅
        | .backL s c, .lend => { (.crossR s c, .right) }
        | .backL _ _, .rend => ∅
        | .crossR s c, .input _ => { (.crossR s c, .right) }
        | .crossR s c, .rend => { (.findR s ⟨n - 1 - c.val, by have := c.isLt; omega⟩, .left) }
        | .crossR _ _, .lend => ∅
        | .findR s d, .input t =>
          if hd : 0 < d.val then { (.findR s ⟨d.val - 1, by have := d.isLt; omega⟩, .left) }
          else if t = s then { (.backR ⟨0, hn⟩, .right) } else ∅
        | .findR _ _, _ => ∅
        | .backR c, .input _ =>
          if hc : c.val + 1 < n then { (.backR ⟨c.val + 1, hc⟩, .right) } else ∅
        | .backR c, .rend =>
          if hc : c.val = 0 then { (.backR ⟨0, hn⟩, .right) }
          else { (.crossL ⟨n - c.val, by have := c.isLt; omega⟩, .left) }
        | .backR _, .lend => ∅
        | .crossL k, .input _ => { (.crossL k, .left) }
        | .crossL k, .lend => { (.walkL k, .right) }
        | .crossL _, .rend => ∅ }
  have hdet : M.IsDeterministic := by
    rw [TwoWayFA.isDeterministic_iff]
    intro st sym
    cases st <;> cases sym <;> dsimp only [M] <;> (try split_ifs) <;>
      first | exact Set.subsingleton_singleton | exact Set.subsingleton_empty
  have hdet_step : ∀ {w : List BinSym} {c c₁ c₂ : TWConfig (EState n)},
      M.Step w c c₁ → M.Step w c c₂ → c₁ = c₂ := by
    intro w c c₁ c₂ h1 h2
    obtain ⟨d₁, hsd1⟩ := TwoWayFA.step_iff.mp h1
    obtain ⟨d₂, hsd2⟩ := TwoWayFA.step_iff.mp h2
    rw [TwoWayFA.stepDir_iff] at hsd1 hsd2
    have heq := TwoWayFA.isDeterministic_iff.mp hdet c.state (twoWayTape w c.pos)
      hsd1.2.1 hsd2.2.1
    have hst := (Prod.mk.inj heq).1
    have hd := (Prod.mk.inj heq).2
    subst hd
    have hpos : c₁.pos = c₂.pos := by cases d₁ <;> dsimp only at hsd1 hsd2 <;> omega
    exact TWConfig.ext hst hpos
  have hdet_acc_iff : ∀ {w : List BinSym} {c₁ c₂ : TWConfig (EState n)},
      M.Reaches w c₁ c₂ → c₂.pos ≤ w.length + 1 →
      ((∃ c, M.Reaches w c₁ c ∧ M.IsAccepting w c) ↔
        (∃ c, M.Reaches w c₂ c ∧ M.IsAccepting w c)) := by
    intro w c₁ c₂ h12 hp2
    constructor
    · rintro ⟨c, h1c, hacc_c⟩
      have hpos_acc : c.pos = w.length + 2 := (TwoWayFA.isAccepting_iff.mp hacc_c).1
      suffices h : ∀ a b, M.Reaches w a b → M.Reaches w a c → b.pos ≤ w.length + 1 →
          M.Reaches w b c from ⟨c, h c₁ c₂ h12 h1c hp2, hacc_c⟩
      intro a b hab
      induction hab using Relation.ReflTransGen.head_induction_on with
      | refl => intro hac _; exact hac
      | @head a a' hstep hrest ih =>
        intro hac hb_le
        rcases Relation.ReflTransGen.cases_head hac with rfl | ⟨_, hstep', hrest'⟩
        · obtain ⟨_, hsd⟩ := TwoWayFA.step_iff.mp hstep
          rw [TwoWayFA.stepDir_iff] at hsd; omega
        · have heq := hdet_step hstep hstep'; subst heq; exact ih hrest' hb_le
    · rintro ⟨c, h2c, hacc_c⟩; exact ⟨c, h12.trans h2c, hacc_c⟩
  -- Deterministic sweep helper lemmas
  have hwalkL : ∀ (w : List BinSym) (k : ℕ) (hk : k < n) (t : ℕ) (htk : t ≤ k) (htw : t ≤ w.length),
      M.Reaches w ⟨.walkL ⟨k, hk⟩, 1⟩ ⟨.walkL ⟨k - t, by omega⟩, t + 1⟩ := by
    intro w k hk t
    induction t with
    | zero => intro _ _; exact .refl
    | succ t iht =>
      intro htk htw
      refine .tail (iht (by omega) (by omega)) (TwoWayFA.step_iff.mpr ⟨.right,
        TwoWayFA.stepDir_iff.mpr ⟨by dsimp only; omega, ?_, rfl⟩⟩)
      dsimp only; rw [twoWayTape_of_le w (by omega) (by omega)]
      dsimp only [M]; rw [dite_eq_left (by omega : 0 < k - t), Set.mem_singleton_iff]
      exact Prod.ext (congrArg EState.walkL (Fin.ext (by dsimp only; omega))) rfl
  have hbackL : ∀ (w : List BinSym) (s : BinSym) (k : ℕ) (hk : k < n) (hkw : k ≤ w.length)
      (t : ℕ) (ht : t ≤ k),
      M.Reaches w ⟨.backL s ⟨0, hn⟩, k⟩ ⟨.backL s ⟨t, by omega⟩, k - t⟩ := by
    intro w s k hk hkw t
    induction t with
    | zero => intro _; exact .refl
    | succ t iht =>
      intro ht
      refine .tail (iht (by omega)) (TwoWayFA.step_iff.mpr ⟨.left,
        TwoWayFA.stepDir_iff.mpr ⟨by dsimp only; omega, ?_,
          ⟨by dsimp only; omega, by dsimp only; omega⟩⟩⟩)
      dsimp only; rw [twoWayTape_of_le w (by omega) (by omega)]
      dsimp only [M]; rw [dite_eq_left (by omega : t + 1 < n), Set.mem_singleton_iff]
  have hcrossR : ∀ (w : List BinSym) (s : BinSym) (c : Fin n) (t : ℕ) (ht : t ≤ w.length),
      M.Reaches w ⟨.crossR s c, 1⟩ ⟨.crossR s c, t + 1⟩ := by
    intro w s c t
    induction t with
    | zero => intro _; exact .refl
    | succ t iht =>
      intro ht
      refine .tail (iht (by omega)) (TwoWayFA.step_iff.mpr ⟨.right,
        TwoWayFA.stepDir_iff.mpr ⟨by dsimp only; omega, ?_, rfl⟩⟩)
      dsimp only; rw [twoWayTape_of_le w (by omega) (by omega)]; simp [M]
  have hfindR : ∀ (w : List BinSym) (s : BinSym) (d : ℕ) (hd : d < n) (t : ℕ)
      (htd : t ≤ d) (htw : t ≤ w.length),
      M.Reaches w ⟨.findR s ⟨d, hd⟩, w.length⟩ ⟨.findR s ⟨d - t, by omega⟩, w.length - t⟩ := by
    intro w s d hd t
    induction t with
    | zero => intro _ _; exact .refl
    | succ t iht =>
      intro htd htw
      refine .tail (iht (by omega) (by omega)) (TwoWayFA.step_iff.mpr ⟨.left,
        TwoWayFA.stepDir_iff.mpr ⟨by dsimp only; omega, ?_,
          ⟨by dsimp only; omega, by dsimp only; omega⟩⟩⟩)
      dsimp only; rw [twoWayTape_of_le w (by omega) (by omega)]
      dsimp only [M]; rw [dite_eq_left (by omega : 0 < d - t), Set.mem_singleton_iff]
      exact Prod.ext (congrArg (EState.findR s) (Fin.ext (by dsimp only; omega))) rfl
  have hbackR : ∀ (w : List BinSym) (d : ℕ) (hd : d < n) (hdw : d ≤ w.length)
      (t : ℕ) (ht : t ≤ d),
      M.Reaches w ⟨.backR ⟨0, hn⟩, w.length + 1 - d⟩
        ⟨.backR ⟨t, by omega⟩, w.length + 1 - d + t⟩ := by
    intro w d hd hdw t
    induction t with
    | zero => intro _; exact .refl
    | succ t iht =>
      intro ht
      refine .tail (iht (by omega)) (TwoWayFA.step_iff.mpr ⟨.right,
        TwoWayFA.stepDir_iff.mpr ⟨by dsimp only; omega, ?_, by dsimp only; omega⟩⟩)
      dsimp only; rw [twoWayTape_of_le w (by omega) (by omega)]
      dsimp only [M]; rw [dite_eq_left (by omega : t + 1 < n), Set.mem_singleton_iff]
  have hcrossL : ∀ (w : List BinSym) (k : Fin n) (t : ℕ) (ht : t ≤ w.length),
      M.Reaches w ⟨.crossL k, w.length⟩ ⟨.crossL k, w.length - t⟩ := by
    intro w k t
    induction t with
    | zero => intro _; exact .refl
    | succ t iht =>
      intro ht
      refine .tail (iht (by omega)) (TwoWayFA.step_iff.mpr ⟨.left,
        TwoWayFA.stepDir_iff.mpr ⟨by dsimp only; omega, ?_,
          ⟨by dsimp only; omega, by dsimp only; omega⟩⟩⟩)
      dsimp only; rw [twoWayTape_of_le w (by omega) (by omega)]; simp [M]
  refine ⟨EState n, inferInstance, M, card_eState n, hdet, ?_⟩
  ext w
  rw [TwoWayFA.mem_accepts, mem_langE_iff]
  by_cases hlen : n ≤ w.length
  · -- Main case `n ≤ w.length`: prove by backward induction on `n - 1 - k` that starting at
    -- `(walkL k, 1)` accepts iff `∀ j ≥ k, w[j] = w[w.length - n + j]`.
    have hloop : ∀ (dist k : ℕ) (hk : k < n), n - 1 - k = dist →
        ((∃ c, M.Reaches w ⟨.walkL ⟨k, hk⟩, 1⟩ c ∧ M.IsAccepting w c) ↔
          ∀ j : Fin n, k ≤ j.val →
            w[j.val]'(by have := j.isLt; omega) =
              w[w.length - n + j.val]'(by have := j.isLt; omega)) := by
      intro dist
      induction dist with
      | zero =>
        intro k hk hdist
        have hk_last : k = n - 1 := by omega
        have hr1 := hwalkL w k hk k le_rfl (by omega)
        simp only [Nat.sub_self] at hr1
        let s : BinSym := w[k]'(by omega)
        have hst1 : M.Step w ⟨.walkL ⟨0, hn⟩, k + 1⟩ ⟨.backL s ⟨0, hn⟩, k⟩ := by
          rw [TwoWayFA.step_iff]
          refine ⟨.left, TwoWayFA.stepDir_iff.mpr
            ⟨by dsimp only; omega, ?_, ⟨by dsimp only; omega, by dsimp only; omega⟩⟩⟩
          dsimp only; rw [twoWayTape_of_le w (by omega) (by omega)]
          simp [M, s]
        have hr2 := hbackL w s k hk (by omega) k le_rfl
        rw [Nat.sub_self] at hr2
        have hst2 : M.Step w ⟨.backL s ⟨k, hk⟩, 0⟩ ⟨.crossR s ⟨k, hk⟩, 1⟩ := by
          rw [TwoWayFA.step_iff]; refine ⟨.right, TwoWayFA.stepDir_iff.mpr ⟨Nat.zero_le _, ?_, rfl⟩⟩
          dsimp only; rw [twoWayTape_zero]; simp [M]
        have hr3 := hcrossR w s ⟨k, hk⟩ w.length le_rfl
        have hst3 : M.Step w ⟨.crossR s ⟨k, hk⟩, w.length + 1⟩
            ⟨.findR s ⟨n - 1 - k, by omega⟩, w.length⟩ := by
          rw [TwoWayFA.step_iff]
          refine ⟨.left, TwoWayFA.stepDir_iff.mpr
            ⟨le_rfl, ?_, ⟨by dsimp only; omega, by dsimp only; omega⟩⟩⟩
          dsimp only; rw [twoWayTape_rend w (by omega)]; simp [M]
        have hreach_cmp : M.Reaches w ⟨.walkL ⟨k, hk⟩, 1⟩ ⟨.findR s ⟨0, hn⟩, w.length⟩ := by
          have h0 : (⟨n - 1 - k, by omega⟩ : Fin n) = ⟨0, hn⟩ := Fin.ext (by dsimp only; omega)
          rw [h0] at hst3
          exact hr1.trans ((Relation.ReflTransGen.single hst1).trans
            (hr2.trans ((Relation.ReflTransGen.single hst2).trans
              (hr3.trans (Relation.ReflTransGen.single hst3)))))
        rw [hdet_acc_iff hreach_cmp (by dsimp only; omega)]
        constructor
        · rintro ⟨c, hreach, hacc_c⟩
          rcases Relation.ReflTransGen.cases_head hreach with rfl | ⟨_, hstep, _⟩
          · have := (TwoWayFA.isAccepting_iff.mp hacc_c).1; dsimp only at this; omega
          · obtain ⟨_, hsd⟩ := TwoWayFA.step_iff.mp hstep
            rw [TwoWayFA.stepDir_iff] at hsd; dsimp only at hsd
            rw [twoWayTape_of_le w (by omega) le_rfl] at hsd
            have hδ := hsd.2.1; dsimp only [M] at hδ
            simp only [lt_self_iff_false, ↓reduceDIte] at hδ
            split_ifs at hδ with hts
            · intro j hj
              have hjk : j.val = k := by have := j.isLt; omega
              have hidx : w.length - n + j.val = w.length - 1 := by omega
              have h1 : w[j.val]'(by have := j.isLt; omega) = s := by simp [s, hjk]
              have h2 : w[w.length - n + j.val]'(by have := j.isLt; omega) =
                  w[w.length - 1]'(by omega) := by simp [hidx]
              rw [h1, h2, hts]
            · exact hδ.elim
        · intro hall
          have heq_k := hall ⟨k, hk⟩ le_rfl
          have hidx : w.length - n + k = w.length - 1 := by omega
          have hts : w[w.length - 1]'(by omega) = s := by
            simpa [s, hidx] using heq_k.symm
          have hst4 : M.Step w ⟨.findR s ⟨0, hn⟩, w.length⟩ ⟨.backR ⟨0, hn⟩, w.length + 1⟩ := by
            rw [TwoWayFA.step_iff]
            refine ⟨.right, TwoWayFA.stepDir_iff.mpr ⟨by dsimp only; omega, ?_, rfl⟩⟩
            dsimp only; rw [twoWayTape_of_le w (by omega) le_rfl]; simp [M, hts]
          have hst5 : M.Step w ⟨.backR ⟨0, hn⟩, w.length + 1⟩ ⟨.backR ⟨0, hn⟩, w.length + 2⟩ := by
            rw [TwoWayFA.step_iff]; refine ⟨.right, TwoWayFA.stepDir_iff.mpr ⟨le_rfl, ?_, rfl⟩⟩
            dsimp only; rw [twoWayTape_rend w (by omega)]; simp [M]
          exact ⟨_, (Relation.ReflTransGen.single hst4).tail hst5,
            TwoWayFA.isAccepting_iff.mpr ⟨rfl, rfl⟩⟩
      | succ dist ih =>
        intro k hk hdist
        have hk_lt : k + 1 < n := by omega
        have hih := ih (k + 1) hk_lt (by omega)
        let d := n - 1 - k
        have hd_pos : 0 < d := by omega
        have hd_lt : d < n := by omega
        have hr1 := hwalkL w k hk k le_rfl (by omega)
        simp only [Nat.sub_self] at hr1
        let s : BinSym := w[k]'(by omega)
        have hst1 : M.Step w ⟨.walkL ⟨0, hn⟩, k + 1⟩ ⟨.backL s ⟨0, hn⟩, k⟩ := by
          rw [TwoWayFA.step_iff]
          refine ⟨.left, TwoWayFA.stepDir_iff.mpr
            ⟨by dsimp only; omega, ?_, ⟨by dsimp only; omega, by dsimp only; omega⟩⟩⟩
          dsimp only; rw [twoWayTape_of_le w (by omega) (by omega)]; simp [M, s]
        have hr2 := hbackL w s k hk (by omega) k le_rfl
        rw [Nat.sub_self] at hr2
        have hst2 : M.Step w ⟨.backL s ⟨k, hk⟩, 0⟩ ⟨.crossR s ⟨k, hk⟩, 1⟩ := by
          rw [TwoWayFA.step_iff]; refine ⟨.right, TwoWayFA.stepDir_iff.mpr ⟨Nat.zero_le _, ?_, rfl⟩⟩
          dsimp only; rw [twoWayTape_zero]; simp [M]
        have hr3 := hcrossR w s ⟨k, hk⟩ w.length le_rfl
        have hst3 : M.Step w ⟨.crossR s ⟨k, hk⟩, w.length + 1⟩ ⟨.findR s ⟨d, hd_lt⟩, w.length⟩ := by
          rw [TwoWayFA.step_iff]
          refine ⟨.left, TwoWayFA.stepDir_iff.mpr
            ⟨le_rfl, ?_, ⟨by dsimp only; omega, by dsimp only; omega⟩⟩⟩
          dsimp only; rw [twoWayTape_rend w (by omega)]; simp [M, d]
        have hr4 := hfindR w s d hd_lt d le_rfl (by omega)
        simp only [Nat.sub_self] at hr4
        have hreach_cmp : M.Reaches w ⟨.walkL ⟨k, hk⟩, 1⟩ ⟨.findR s ⟨0, hn⟩, w.length - d⟩ :=
          hr1.trans ((Relation.ReflTransGen.single hst1).trans
            (hr2.trans ((Relation.ReflTransGen.single hst2).trans
              (hr3.trans ((Relation.ReflTransGen.single hst3).trans hr4)))))
        rw [hdet_acc_iff hreach_cmp (by dsimp only; omega)]
        have hpos_cmp : 1 ≤ w.length - d ∧ w.length - d ≤ w.length := by omega
        have hidx_cmp : w.length - d - 1 = w.length - n + k := by omega
        have hreach_next : M.Reaches w ⟨.backR ⟨0, hn⟩, w.length - d + 1⟩
            ⟨.walkL ⟨k + 1, hk_lt⟩, 1⟩ := by
          have hr5 := hbackR w d hd_lt (by omega) d le_rfl
          have hp5a : w.length + 1 - d = w.length - d + 1 := by omega
          have hp5b : w.length - d + 1 + d = w.length + 1 := by omega
          rw [hp5a, hp5b] at hr5
          have hst5 : M.Step w ⟨.backR ⟨d, hd_lt⟩, w.length + 1⟩
              ⟨.crossL ⟨k + 1, hk_lt⟩, w.length⟩ := by
            rw [TwoWayFA.step_iff]
            refine ⟨.left, TwoWayFA.stepDir_iff.mpr
              ⟨le_rfl, ?_, ⟨by dsimp only; omega, by dsimp only; omega⟩⟩⟩
            dsimp only; rw [twoWayTape_rend w (by omega)]
            dsimp only [M]; rw [dite_eq_right (by omega : ¬ d = 0), Set.mem_singleton_iff]
            exact Prod.ext (congrArg EState.crossL (Fin.ext (by dsimp only; omega))) rfl
          have hr6 := hcrossL w ⟨k + 1, hk_lt⟩ w.length le_rfl
          rw [Nat.sub_self] at hr6
          have hst6 : M.Step w ⟨.crossL ⟨k + 1, hk_lt⟩, 0⟩ ⟨.walkL ⟨k + 1, hk_lt⟩, 1⟩ := by
            rw [TwoWayFA.step_iff]
            refine ⟨.right, TwoWayFA.stepDir_iff.mpr ⟨Nat.zero_le _, ?_, rfl⟩⟩
            dsimp only; rw [twoWayTape_zero]; simp [M]
          exact hr5.trans ((Relation.ReflTransGen.single hst5).trans
            (hr6.trans (Relation.ReflTransGen.single hst6)))
        constructor
        · rintro ⟨c, hreach, hacc_c⟩
          rcases Relation.ReflTransGen.cases_head hreach with rfl | ⟨c_mid, hstep, hrest⟩
          · have := (TwoWayFA.isAccepting_iff.mp hacc_c).1; dsimp only at this; omega
          · obtain ⟨d', hsd⟩ := TwoWayFA.step_iff.mp hstep
            rw [TwoWayFA.stepDir_iff] at hsd; dsimp only at hsd
            rw [twoWayTape_of_le w hpos_cmp.1 hpos_cmp.2] at hsd
            have hδ := hsd.2.1; have hmv := hsd.2.2; dsimp only [M] at hδ
            simp only [lt_self_iff_false, ↓reduceDIte] at hδ
            split_ifs at hδ with hts
            · simp only [Set.mem_singleton_iff, Prod.mk.injEq] at hδ
              rcases hδ with ⟨hmid_s, rfl⟩
              have hmid_eq : c_mid = ⟨.backR ⟨0, hn⟩, w.length - d + 1⟩ :=
                TWConfig.ext hmid_s hmv
              rw [hmid_eq] at hrest
              have hrest_all := hih.mp
                ((hdet_acc_iff hreach_next (by dsimp only; omega)).mp ⟨c, hrest, hacc_c⟩)
              intro j hj
              by_cases hjk : j.val = k
              · have h1 : w[j.val]'(by have := j.isLt; omega) = s := by simp [s, hjk]
                have h2 : w[w.length - n + j.val]'(by have := j.isLt; omega) =
                    w[w.length - d - 1]'(by omega) := by simp [hjk, hidx_cmp]
                rw [h1, h2, hts]
              · exact hrest_all j (by omega)
            · exact hδ.elim
        · intro hall
          have heq_k := hall ⟨k, hk⟩ le_rfl
          have hts : w[w.length - d - 1]'(by omega) = s := by
            simpa [s, hidx_cmp] using heq_k.symm
          have hst4 : M.Step w ⟨.findR s ⟨0, hn⟩, w.length - d⟩
              ⟨.backR ⟨0, hn⟩, w.length - d + 1⟩ := by
            rw [TwoWayFA.step_iff]
            refine ⟨.right, TwoWayFA.stepDir_iff.mpr ⟨by dsimp only; omega, ?_, rfl⟩⟩
            dsimp only; rw [twoWayTape_of_le w hpos_cmp.1 hpos_cmp.2]; simp [M, hts]
          obtain ⟨c, hrc, hacc_c⟩ := hih.mpr (fun j hj => hall j (by omega))
          exact ⟨c, (Relation.ReflTransGen.single hst4).trans (hreach_next.trans hrc), hacc_c⟩
    have hinit_eq : M.initCfg = ⟨.walkL ⟨0, hn⟩, 1⟩ :=
      TWConfig.ext (TwoWayFA.initCfg_state M) (TwoWayFA.initCfg_pos M)
    rw [hinit_eq, hloop (n - 1) 0 hn (by omega)]
    simp [hlen]
  · -- Short word `w.length < n`: `M` must reject
    rw [iff_false_right (fun h => hlen h.1)]
    have hinit_eq : M.initCfg = ⟨.walkL ⟨0, hn⟩, 1⟩ :=
      TWConfig.ext (TwoWayFA.initCfg_state M) (TwoWayFA.initCfg_pos M)
    rw [hinit_eq]
    by_cases hw0 : w.length = 0
    · rintro ⟨c, hreach, hacc_c⟩
      rcases Relation.ReflTransGen.cases_head hreach with rfl | ⟨_, hstep, _⟩
      · have := (TwoWayFA.isAccepting_iff.mp hacc_c).1; dsimp only at this; omega
      · obtain ⟨_, hsd⟩ := TwoWayFA.step_iff.mp hstep
        rw [TwoWayFA.stepDir_iff] at hsd; dsimp only at hsd
        rw [twoWayTape_rend w (by omega)] at hsd
        exact hsd.2.1.elim
    · let s : BinSym := w[0]'(by omega)
      have hst1 : M.Step w ⟨.walkL ⟨0, hn⟩, 1⟩ ⟨.backL s ⟨0, hn⟩, 0⟩ := by
        rw [TwoWayFA.step_iff]
        refine ⟨.left, TwoWayFA.stepDir_iff.mpr
          ⟨by dsimp only; omega, ?_, ⟨by dsimp only; omega, rfl⟩⟩⟩
        dsimp only; rw [twoWayTape_of_le w le_rfl (by omega)]; simp [M, s]
      have hst2 : M.Step w ⟨.backL s ⟨0, hn⟩, 0⟩ ⟨.crossR s ⟨0, hn⟩, 1⟩ := by
        rw [TwoWayFA.step_iff]; refine ⟨.right, TwoWayFA.stepDir_iff.mpr ⟨Nat.zero_le _, ?_, rfl⟩⟩
        dsimp only; rw [twoWayTape_zero]; simp [M]
      have hr3 := hcrossR w s ⟨0, hn⟩ w.length le_rfl
      have hst3 : M.Step w ⟨.crossR s ⟨0, hn⟩, w.length + 1⟩
          ⟨.findR s ⟨n - 1, by omega⟩, w.length⟩ := by
        rw [TwoWayFA.step_iff]
        refine ⟨.left, TwoWayFA.stepDir_iff.mpr
          ⟨le_rfl, ?_, ⟨by dsimp only; omega, by dsimp only; omega⟩⟩⟩
        dsimp only; rw [twoWayTape_rend w (by omega)]; simp [M]
      have hr4 := hfindR w s (n - 1) (by omega) w.length (by omega) le_rfl
      rw [Nat.sub_self] at hr4
      have hreach_dead : M.Reaches w ⟨.walkL ⟨0, hn⟩, 1⟩
          ⟨.findR s ⟨n - 1 - w.length, by omega⟩, 0⟩ :=
        (Relation.ReflTransGen.single hst1).trans
          ((Relation.ReflTransGen.single hst2).trans
            (hr3.trans ((Relation.ReflTransGen.single hst3).trans hr4)))
      rw [hdet_acc_iff hreach_dead (Nat.zero_le _)]
      rintro ⟨c, hreach, hacc_c⟩
      rcases Relation.ReflTransGen.cases_head hreach with rfl | ⟨_, hstep, _⟩
      · have := (TwoWayFA.isAccepting_iff.mp hacc_c).1; dsimp only at this; omega
      · obtain ⟨_, hsd⟩ := TwoWayFA.step_iff.mp hstep
        rw [TwoWayFA.stepDir_iff] at hsd; dsimp only at hsd
        rw [twoWayTape_zero] at hsd
        exact hsd.2.1.elim

/-- **Theorem 10 (`th:2DFA->F`, `F-1-LA` lower bound)**: every `ForgettingLA` accepting `langE n`
has at least `2 ^ n` states (using Lemma 1, `fla_card_ge_of_foolingSet`, on
`X = { (x, x) | x ∈ {a, b}^n }`). -/
theorem langE_fla_lowerbound {Q : Type*} [Fintype Q] {n : ℕ}
    (M : ForgettingLA BinSym Q) (hM : M.accepts = langE n) :
    2 ^ n ≤ Fintype.card Q := by
  let x : (Fin n → BinSym) → List BinSym := fun f => List.ofFn f
  have hle := fla_card_ge_of_foolingSet M hM n x x
    (fun f => List.length_ofFn)
    (fun f => ⟨x f, x f, x f, List.length_ofFn, rfl, rfl⟩)
    (fun f g hne => by
      left
      rintro ⟨u, y, z, hulen, hxy, hzx⟩
      have h1 : x f = u := by
        have htake := congrArg (List.take n) hxy
        rw [List.take_left' (by simp [x]), List.take_left' hulen] at htake
        exact htake
      have h2 : x g = u := by
        have hdrop := congrArg (List.drop n) hzx
        have hzlen : z.length = n := by
          have := congrArg List.length hzx
          simp only [x, List.length_append, List.length_ofFn, hulen] at this
          omega
        rw [List.drop_left' (by simp [x]), List.drop_left' hzlen] at hdrop
        exact hdrop
      exact hne (List.ofFn_injective (h1.trans h2.symm)))
  rw [Fintype.card_fun, card_binSym, Fintype.card_fin] at hle
  exact hle

/-- **Theorem 10 (`th:2DFA->F`, combined statement, line 1036)**: for every `n > 0`, `langE n` is
accepted by a `2DFA` with `9 * n` (`O(n)`) states, while every `ForgettingLA` accepting `langE n`
has at least `2 ^ n` states. -/
theorem theorem_ten_twdfa_vs_fla {n : ℕ} (hn : 0 < n) :
    (∃ (Q : Type) (_ : Fintype Q) (M : TwoWayFA BinSym Q),
      Fintype.card Q = 9 * n ∧ M.IsDeterministic ∧ M.accepts = langE n) ∧
    (∀ (Q : Type*) [Fintype Q] (M : ForgettingLA BinSym Q),
      M.accepts = langE n → 2 ^ n ≤ Fintype.card Q) :=
  ⟨langE_twdfa_upperbound hn, fun _ _ M hM => langE_fla_lowerbound M hM⟩


/-! ### 2. Explicit Joint Non-Vacuity Witnesses for `ForgettingLA` and `TwoWayFA` -/

/-- Joint non-vacuity witness for the core `ForgettingLA` carrier and predicates
(`IsDeterministic`, `IsSweeping`, `NondetOnlyFirstSweep`) on a non-degenerate two-state automaton
accepting `{ w | 2 ∣ |w|_a }`. -/
theorem nonvacuity_forgettingLA :
    ∃ (Q : Type) (_ : Fintype Q) (M : ForgettingLA BinSym Q),
      2 ≤ Fintype.card Q ∧ M.IsDeterministic ∧ M.IsSweeping ∧ M.NondetOnlyFirstSweep ∧
      [.a, .a] ∈ M.accepts ∧ [.a] ∉ M.accepts := by
  let M2 : ForgettingLA BinSym (Fin 2) :=
    { start := ⟨0, by omega⟩
      accept := {⟨0, by omega⟩}
      δ := fun q s => match s with
        | .input .a => { (⟨(q.val + 1) % 2, Nat.mod_lt _ (by omega)⟩, .right) }
        | .input .b => { (q, .right) }
        | .rend => if q = ⟨0, by omega⟩ then { (⟨0, by omega⟩, .right) } else ∅
        | .lend => ∅
        | .forgot => ∅ }
  have hdet2 : M2.IsDeterministic := by
    rw [ForgettingLA.isDeterministic_iff]
    intro q s
    cases s with
    | input x => cases x <;> exact Set.subsingleton_singleton
    | rend =>
      dsimp only [M2]; split_ifs
      · exact Set.subsingleton_singleton
      · exact Set.subsingleton_empty
    | lend => exact Set.subsingleton_empty
    | forgot => exact Set.subsingleton_empty
  have hsweep2 : M2.IsSweeping := by
    rw [ForgettingLA.isSweeping_iff]
    intro w c₁ c₂ c₃ d₁ d₂ _ h12 h23 _ _
    rw [ForgettingLA.stepDir_iff] at h12 h23
    have hdir : ∀ (c c' : FConfig BinSym (Fin 2)) (d : Dir),
        (c'.state, d) ∈ M2.δ c.state (c.tape c.pos) → d = .right := by
      intro c c' d hm
      cases hsym : c.tape c.pos with
      | input x =>
        rw [hsym] at hm; cases x <;>
          (simp only [M2, Set.mem_singleton_iff, Prod.mk.injEq] at hm; exact hm.2)
      | rend =>
        rw [hsym] at hm; dsimp only [M2] at hm; split_ifs at hm
        · simp only [Set.mem_singleton_iff, Prod.mk.injEq] at hm; exact hm.2
        · exact hm.elim
      | lend => rw [hsym] at hm; exact hm.elim
      | forgot => rw [hsym] at hm; exact hm.elim
    exact (hdir _ _ _ h12.2.1).trans (hdir _ _ _ h23.2.1).symm
  have hnondet2 : M2.NondetOnlyFirstSweep := by
    rw [ForgettingLA.nondetOnlyFirstSweep_iff]
    intro _ _ _ _ _ _ _; exact (ForgettingLA.isDeterministic_iff.mp hdet2) _ _
  have hacc_aa : [.a, .a] ∈ M2.accepts := by
    rw [ForgettingLA.mem_accepts]
    let w : List BinSym := [.a, .a]
    have h1 : M2.Step w (M2.initCfg w) ⟨⟨1, by omega⟩, 2, frozenTape w 1⟩ := by
      rw [ForgettingLA.step_iff]
      refine ⟨.right, ForgettingLA.stepDir_iff.mpr ⟨by simp [w], ?_, by simp, ?_⟩⟩
      · rw [ForgettingLA.initCfg_state, ForgettingLA.initCfg_pos, ForgettingLA.initCfg_tape,
          initTape_eq_frozenTape_zero, frozenTape_of_gt w (by simp [w]) (by omega)]
        simp [M2, w]
      · rw [ForgettingLA.initCfg_pos, ForgettingLA.initCfg_tape, initTape_eq_frozenTape_zero]
        rw [ite_eq_left ⟨le_rfl, by simp [w]⟩, frozenTape_update_succ w (by simp [w])]
    have h2 : M2.Step w ⟨⟨1, by omega⟩, 2, frozenTape w 1⟩ ⟨⟨0, by omega⟩, 3, frozenTape w 2⟩ := by
      rw [ForgettingLA.step_iff]
      refine ⟨.right, ForgettingLA.stepDir_iff.mpr ⟨by simp [w], ?_, rfl, ?_⟩⟩
      · dsimp only; rw [frozenTape_of_gt w (by simp [w]) (by omega)]; simp [M2, w]
      · dsimp only
        rw [ite_eq_left ⟨by omega, by simp [w]⟩, frozenTape_update_succ w (by simp [w])]
    have h3 : M2.Step w ⟨⟨0, by omega⟩, 3, frozenTape w 2⟩ ⟨⟨0, by omega⟩, 4, frozenTape w 2⟩ := by
      rw [ForgettingLA.step_iff]
      refine ⟨.right, ForgettingLA.stepDir_iff.mpr ⟨by simp [w], ?_, rfl, ?_⟩⟩
      · dsimp only; rw [frozenTape_rend w 2 (by simp [w])]; simp [M2]
      · dsimp only; rw [ite_eq_right (by simp [w])]
    exact ⟨_, ((Relation.ReflTransGen.single h1).tail h2).tail h3,
      ForgettingLA.isAccepting_iff.mpr ⟨rfl, rfl⟩⟩
  have hrej_a : [.a] ∉ M2.accepts := by
    rw [ForgettingLA.mem_accepts]
    rintro ⟨c, hreach, hacc_c⟩
    let w : List BinSym := [.a]
    have hpos_acc : c.pos = 3 := (ForgettingLA.isAccepting_iff.mp hacc_c).1
    have h1 : M2.Step w (M2.initCfg w) ⟨⟨1, by omega⟩, 2, frozenTape w 1⟩ := by
      rw [ForgettingLA.step_iff]
      refine ⟨.right, ForgettingLA.stepDir_iff.mpr ⟨by simp [w], ?_, by simp, ?_⟩⟩
      · rw [ForgettingLA.initCfg_state, ForgettingLA.initCfg_pos, ForgettingLA.initCfg_tape,
          initTape_eq_frozenTape_zero, frozenTape_of_gt w (by simp [w]) (by omega)]
        simp [M2, w]
      · rw [ForgettingLA.initCfg_pos, ForgettingLA.initCfg_tape, initTape_eq_frozenTape_zero]
        rw [ite_eq_left ⟨le_rfl, by simp [w]⟩, frozenTape_update_succ w (by simp [w])]
    rcases Relation.ReflTransGen.cases_head hreach with h0 | ⟨c₁, hs1, hr1⟩
    · rw [← h0] at hpos_acc; simp at hpos_acc
    · have heq1 := ForgettingLA.step_deterministic hdet2 hs1 h1
      subst heq1
      rcases Relation.ReflTransGen.cases_head hr1 with h1' | ⟨c₂, hs2, _⟩
      · rw [← h1'] at hpos_acc; simp at hpos_acc
      · obtain ⟨_, hsd⟩ := ForgettingLA.step_iff.mp hs2
        have hmem := (ForgettingLA.stepDir_iff.mp hsd).2.1
        dsimp only at hmem; rw [frozenTape_rend w 1 (by simp [w])] at hmem
        simp [M2] at hmem
  exact ⟨Fin 2, inferInstance, M2, by simp, hdet2, hsweep2, hnondet2, hacc_aa, hrej_a⟩

/-- Joint non-vacuity witness for the `TwoWayFA` carrier and predicates (`IsDeterministic`,
`IsSweeping`) on a non-degenerate two-state sweeping `2DFA` accepting `{ w | 2 ∣ |w|_a }`. -/
theorem nonvacuity_twoWayFA :
    ∃ (Q : Type) (_ : Fintype Q) (M : TwoWayFA BinSym Q),
      2 ≤ Fintype.card Q ∧ M.IsDeterministic ∧ M.IsSweeping ∧
      [.a, .a] ∈ M.accepts ∧ [.a] ∉ M.accepts := by
  let M2 : TwoWayFA BinSym (Fin 2) :=
    { start := ⟨0, by omega⟩
      accept := {⟨0, by omega⟩}
      δ := fun q s => match s with
        | .input .a => { (⟨(q.val + 1) % 2, Nat.mod_lt _ (by omega)⟩, .right) }
        | .input .b => { (q, .right) }
        | .rend => if q = ⟨0, by omega⟩ then { (⟨0, by omega⟩, .right) } else ∅
        | .lend => ∅ }
  have hdet2 : M2.IsDeterministic := by
    rw [TwoWayFA.isDeterministic_iff]
    intro q s
    cases s with
    | input x => cases x <;> exact Set.subsingleton_singleton
    | rend =>
      dsimp only [M2]; split_ifs
      · exact Set.subsingleton_singleton
      · exact Set.subsingleton_empty
    | lend => exact Set.subsingleton_empty
  have hsweep2 : M2.IsSweeping := by
    rw [TwoWayFA.isSweeping_iff]
    intro w c₁ c₂ c₃ d₁ d₂ _ h12 h23 _ _
    rw [TwoWayFA.stepDir_iff] at h12 h23
    have hdir : ∀ (c c' : TWConfig (Fin 2)) (d : Dir),
        (c'.state, d) ∈ M2.δ c.state (twoWayTape w c.pos) → d = .right := by
      intro c c' d hm
      cases hsym : twoWayTape w c.pos with
      | input x =>
        rw [hsym] at hm; cases x <;>
          (simp only [M2, Set.mem_singleton_iff, Prod.mk.injEq] at hm; exact hm.2)
      | rend =>
        rw [hsym] at hm; dsimp only [M2] at hm; split_ifs at hm
        · simp only [Set.mem_singleton_iff, Prod.mk.injEq] at hm; exact hm.2
        · exact hm.elim
      | lend => rw [hsym] at hm; exact hm.elim
    exact (hdir _ _ _ h12.2.1).trans (hdir _ _ _ h23.2.1).symm
  have hacc_aa : [.a, .a] ∈ M2.accepts := by
    rw [TwoWayFA.mem_accepts]
    let w : List BinSym := [.a, .a]
    have h1 : M2.Step w (M2.initCfg) ⟨⟨1, by omega⟩, 2⟩ := by
      rw [TwoWayFA.step_iff]
      refine ⟨.right, TwoWayFA.stepDir_iff.mpr ⟨by simp [w], ?_, by simp⟩⟩
      rw [TwoWayFA.initCfg_state, TwoWayFA.initCfg_pos, twoWayTape_of_le w le_rfl (by simp [w])]
      simp [M2, w]
    have h2 : M2.Step w ⟨⟨1, by omega⟩, 2⟩ ⟨⟨0, by omega⟩, 3⟩ := by
      rw [TwoWayFA.step_iff]
      refine ⟨.right, TwoWayFA.stepDir_iff.mpr ⟨by simp [w], ?_, rfl⟩⟩
      dsimp only; rw [twoWayTape_of_le w (by omega) (by simp [w])]; simp [M2, w]
    have h3 : M2.Step w ⟨⟨0, by omega⟩, 3⟩ ⟨⟨0, by omega⟩, 4⟩ := by
      rw [TwoWayFA.step_iff]
      refine ⟨.right, TwoWayFA.stepDir_iff.mpr ⟨by simp [w], ?_, rfl⟩⟩
      dsimp only; rw [twoWayTape_rend w (by simp [w])]; simp [M2]
    exact ⟨_, ((Relation.ReflTransGen.single h1).tail h2).tail h3,
      TwoWayFA.isAccepting_iff.mpr ⟨rfl, rfl⟩⟩
  have hrej_a : [.a] ∉ M2.accepts := by
    rw [TwoWayFA.mem_accepts]
    rintro ⟨c, hreach, hacc_c⟩
    let w : List BinSym := [.a]
    have hpos_acc : c.pos = 3 := (TwoWayFA.isAccepting_iff.mp hacc_c).1
    have h1 : M2.Step w (M2.initCfg) ⟨⟨1, by omega⟩, 2⟩ := by
      rw [TwoWayFA.step_iff]
      refine ⟨.right, TwoWayFA.stepDir_iff.mpr ⟨by simp [w], ?_, by simp⟩⟩
      rw [TwoWayFA.initCfg_state, TwoWayFA.initCfg_pos, twoWayTape_of_le w le_rfl (by simp [w])]
      simp [M2, w]
    have hstep_det : ∀ {a b₁ b₂ : TWConfig (Fin 2)},
        M2.Step w a b₁ → M2.Step w a b₂ → b₁ = b₂ := by
      intro a b₁ b₂ hs1 hs2
      obtain ⟨d₁, hsd1⟩ := TwoWayFA.step_iff.mp hs1
      obtain ⟨d₂, hsd2⟩ := TwoWayFA.step_iff.mp hs2
      rw [TwoWayFA.stepDir_iff] at hsd1 hsd2
      have heq := (TwoWayFA.isDeterministic_iff.mp hdet2) a.state (twoWayTape w a.pos)
        hsd1.2.1 hsd2.2.1
      have hst := (Prod.mk.inj heq).1
      have hd := (Prod.mk.inj heq).2
      subst hd
      have hpos : b₁.pos = b₂.pos := by
        cases d₁ <;> (have h1 := hsd1.2.2; have h2 := hsd2.2.2; dsimp only at h1 h2; omega)
      cases b₁; cases b₂; simp_all
    rcases Relation.ReflTransGen.cases_head hreach with h0 | ⟨c₁, hs1, hr1⟩
    · rw [← h0] at hpos_acc; simp at hpos_acc
    · have heq1 := hstep_det hs1 h1
      subst heq1
      rcases Relation.ReflTransGen.cases_head hr1 with h1' | ⟨c₂, hs2, _⟩
      · rw [← h1'] at hpos_acc; simp at hpos_acc
      · obtain ⟨_, hsd⟩ := TwoWayFA.step_iff.mp hs2
        have hmem := (TwoWayFA.stepDir_iff.mp hsd).2.1
        dsimp only at hmem; rw [twoWayTape_rend w (by simp [w])] at hmem
        simp [M2] at hmem
  exact ⟨Fin 2, inferInstance, M2, by simp, hdet2, hsweep2, hacc_aa, hrej_a⟩

end Papers.arxiv_2307_16700
