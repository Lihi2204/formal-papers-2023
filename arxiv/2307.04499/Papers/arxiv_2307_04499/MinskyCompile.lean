module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Grange, Mathieu Lehaut, "First order
   synthesis for data words revisited", arXiv:2307.04499, https://arxiv.org/abs/2307.04499.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_04499.Minsky

import Mathlib.Computability.Primrec.List
import Mathlib.Logic.Relation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Computability.Primrec.List

/-!
# Compilation of three-counter programs to two-counter Minsky machines

Compiles deterministic three-counter programs (`CM3Prog`) into valid two-counter Minsky machines via
the Gödel prime-power encoding `2^{c₀} · 3^{c₁} · 5^{c₂}`, proving halting equivalence
(`cm3ToMinsky_halts_iff`), validity (`cm3ToMinsky_valid`), and primitive recursiveness
(`primrec_cm3ToMinsky`).
-/

public section

namespace Papers.arxiv_2307_04499

/-! ### Compilation of `CM3Prog` to `MinskyMachine` via `2^{c₀} · 3^{c₁} · 5^{c₂}` -/

private def cm3Prime : Fin 3 → ℕ
  | ⟨0, _⟩ => 2
  | ⟨1, _⟩ => 3
  | ⟨2, _⟩ => 5

private def cm3Encode (c0 c1 c2 : ℕ) : ℕ := 2 ^ c0 * 3 ^ c1 * 5 ^ c2

private lemma cm3Encode_pos (c0 c1 c2 : ℕ) : 0 < cm3Encode c0 c1 c2 := by
  unfold cm3Encode; positivity

private lemma cm3Encode_mul_prime (c0 c1 c2 : ℕ) (c : Fin 3) :
    match c with
    | ⟨0, _⟩ => cm3Encode (c0 + 1) c1 c2 = cm3Prime c * cm3Encode c0 c1 c2
    | ⟨1, _⟩ => cm3Encode c0 (c1 + 1) c2 = cm3Prime c * cm3Encode c0 c1 c2
    | ⟨2, _⟩ => cm3Encode c0 c1 (c2 + 1) = cm3Prime c * cm3Encode c0 c1 c2 := by
  fin_cases c <;> simp only [cm3Encode, cm3Prime, pow_succ] <;> ring

private lemma dvd_cm3Encode_iff (c0 c1 c2 : ℕ) (c : Fin 3) :
    (cm3Prime c ∣ cm3Encode c0 c1 c2) ↔
      match c with
      | ⟨0, _⟩ => 0 < c0
      | ⟨1, _⟩ => 0 < c1
      | ⟨2, _⟩ => 0 < c2 := by
  fin_cases c
  · simp only [cm3Prime, cm3Encode]
    constructor
    · intro hdvd
      by_contra h0
      have hc0 : c0 = 0 := by omega
      subst hc0
      simp only [pow_zero, one_mul] at hdvd
      have hcop : Nat.Coprime 2 (3 ^ c1 * 5 ^ c2) :=
        ((by decide : Nat.Coprime 2 3).pow_right c1).mul_right
          ((by decide : Nat.Coprime 2 5).pow_right c2)
      have h1 : 2 ∣ 1 := hcop.dvd_of_dvd_mul_left (by simpa [mul_one] using hdvd)
      omega
    · intro hpos
      have hc0 : c0 ≠ 0 := by omega
      obtain ⟨c0', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc0
      exact ⟨2 ^ c0' * 3 ^ c1 * 5 ^ c2, by rw [pow_succ]; ring⟩
  · simp only [cm3Prime, cm3Encode]
    constructor
    · intro hdvd
      by_contra h0
      have hc1 : c1 = 0 := by omega
      subst hc1
      simp only [pow_zero, mul_one] at hdvd
      have hcop : Nat.Coprime 3 (2 ^ c0 * 5 ^ c2) :=
        ((by decide : Nat.Coprime 3 2).pow_right c0).mul_right
          ((by decide : Nat.Coprime 3 5).pow_right c2)
      have h1 : 3 ∣ 1 := hcop.dvd_of_dvd_mul_left (by simpa [mul_one] using hdvd)
      omega
    · intro hpos
      have hc1 : c1 ≠ 0 := by omega
      obtain ⟨c1', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc1
      exact ⟨2 ^ c0 * 3 ^ c1' * 5 ^ c2, by rw [pow_succ]; ring⟩
  · simp only [cm3Prime, cm3Encode]
    constructor
    · intro hdvd
      by_contra h0
      have hc2 : c2 = 0 := by omega
      subst hc2
      simp only [pow_zero, mul_one] at hdvd
      have hcop : Nat.Coprime 5 (2 ^ c0 * 3 ^ c1) :=
        ((by decide : Nat.Coprime 5 2).pow_right c0).mul_right
          ((by decide : Nat.Coprime 5 3).pow_right c1)
      have h1 : 5 ∣ 1 := hcop.dvd_of_dvd_mul_left (by simpa [mul_one] using hdvd)
      omega
    · intro hpos
      have hc2 : c2 ≠ 0 := by omega
      obtain ⟨c2', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc2
      exact ⟨2 ^ c0 * 3 ^ c1 * 5 ^ c2', by rw [pow_succ]; ring⟩

/-- Deterministic two-counter program instructions. -/
private inductive CM2Instr : Type
  | halt : CM2Instr
  | inc (c : Bool) (next : ℕ) : CM2Instr
  | branch (c : Bool) (onDec : ℕ) (onZero : ℕ) : CM2Instr
  deriving DecidableEq

private abbrev CM2Prog : Type := List CM2Instr

private def cm2Step (P : CM2Prog) (cfg : MinskyConfig) : Option MinskyConfig :=
  match P[cfg.1]? with
  | some .halt => none
  | some (.inc false next) => some (next, cfg.2.1 + 1, cfg.2.2)
  | some (.inc true next) => some (next, cfg.2.1, cfg.2.2 + 1)
  | some (.branch false onDec onZero) =>
    match cfg.2.1 with
    | 0 => some (onZero, 0, cfg.2.2)
    | v + 1 => some (onDec, v, cfg.2.2)
  | some (.branch true onDec onZero) =>
    match cfg.2.2 with
    | 0 => some (onZero, cfg.2.1, 0)
    | v + 1 => some (onDec, cfg.2.1, v)
  | none => none

/-- Block size per `CM3` state in the compiled `CM2Prog` (each state gets 24 consecutive states;
state `0` is boot, state `1` is the unique halting state, and `CM3` state `q` starts at
`2 + 24 * q`). -/
private def cm2Slot (q : ℕ) : ℕ := 2 + 24 * q

private def cm2InstrBlock (q : ℕ) (ins : CM3Instr) : List CM2Instr :=
  let b := cm2Slot q
  let pad := fun (l : List CM2Instr) => l ++ List.replicate (24 - l.length) .halt
  match ins with
  | .halt =>
    -- Jump unconditionally to global halt state `1` (using `c₁ = 0`).
    pad [.branch true 1 1]
  | .inc c next =>
    let p := cm3Prime c
    let tgt := cm2Slot next
    -- Slots:
    -- 0: branch c0 → dec → 1, zero → 7 (copy c1 back to c0)
    -- 1..p: p copies of `inc c1` jumping to 2, ..., p, 0
    -- 7: branch c1 → dec → 8, zero → tgt
    -- 8: inc c0 → 7
    let incChain : List CM2Instr :=
      (List.range 6).map fun i =>
        if i + 1 < p then .inc true (b + 2 + i)
        else if i + 1 = p then .inc true b
        else .halt
    pad ([.branch false (b + 1) (b + 7)] ++ incChain ++
      [.branch true (b + 8) tgt, .inc false (b + 7)])
  | .branch c onDec onZero =>
    let p := cm3Prime c
    let tDec := cm2Slot onDec
    let tZero := cm2Slot onZero
    -- Slots:
    -- 0: branch c0 → dec → 1, zero → 6 (divisible! copy c1 → c0 and jump to tDec)
    -- 1..(p-1): for r = 1..p-1, slot r is `branch c0 (b+r+1) (b+10+r)`
    --   (at r = p - 1, onDec jumps to `b + 5` = inc c1 → b)
    -- 5: inc c1 → b
    -- 6: branch c1 → dec → 7, zero → tDec
    -- 7: inc c0 → 6
    -- 8: branch c1 → dec → 16, zero → tZero (restore loop: multiply c1 by p into c0)
    -- 9: halt (unused)
    -- 10: halt (unused)
    -- 11..14: for r = 1..4, add r to c0: slot (10 + r) is
    --   `inc c0 (if r = 1 then b+8 else b+10+r-1)`
    -- 15: halt (unused)
    -- 16..20: multiply-restore body: p copies of `inc c0` ending at `b + 8`
    let divSteps : List CM2Instr :=
      (List.range 4).map fun idx =>
        let r := idx + 1
        if r + 1 < p then .branch false (b + r + 1) (b + 10 + r)
        else if r + 1 = p then .branch false (b + 5) (b + 10 + r)
        else .halt
    let addRem : List CM2Instr :=
      (List.range 4).map fun idx =>
        let r := idx + 1
        if r = 1 then .inc false (b + 8) else .inc false (b + 10 + idx)
    let mulRestore : List CM2Instr :=
      (List.range 5).map fun idx =>
        if idx + 1 < p then .inc false (b + 17 + idx)
        else if idx + 1 = p then .inc false (b + 8)
        else .halt
    pad ([.branch false (b + 1) (b + 6)] ++ divSteps ++
      [.inc true b, .branch true (b + 7) tDec, .inc false (b + 6),
       .branch true (b + 16) tZero, .halt, .halt] ++
      addRem ++ [.halt] ++ mulRestore)

private lemma cm2InstrBlock_length (q : ℕ) (ins : CM3Instr) :
    (cm2InstrBlock q ins).length = 24 := by
  cases ins with
  | halt => simp [cm2InstrBlock]
  | inc c next => simp [cm2InstrBlock]
  | branch c onDec onZero => simp [cm2InstrBlock]

private def compileCM3toCM2 (P : CM3Prog) : CM2Prog :=
  [.inc false (cm2Slot 0), .halt] ++
    (List.range P.length).flatMap fun q => cm2InstrBlock q (P[q]?.getD .halt)

private lemma compileCM3toCM2_length (P : CM3Prog) :
    (compileCM3toCM2 P).length = 2 + 24 * P.length := by
  unfold compileCM3toCM2
  rw [List.length_append, List.length_cons, List.length_cons, List.length_nil, List.length_flatMap]
  have hmap : ((List.range P.length).map fun q =>
      (cm2InstrBlock q (P[q]?.getD .halt)).length) = List.replicate P.length 24 := by
    refine List.ext_getElem (by simp) fun i hi _ => ?_
    simp only [List.getElem_map, List.getElem_replicate, cm2InstrBlock_length]
  rw [hmap, List.sum_replicate_nat]
  omega

private lemma flatMap_cm2InstrBlock_length (P : CM3Prog) (m : ℕ) :
    ((List.range m).flatMap fun k => cm2InstrBlock k (P[k]?.getD .halt)).length = 24 * m := by
  rw [List.length_flatMap]
  have hmap : ((List.range m).map fun k => (cm2InstrBlock k (P[k]?.getD .halt)).length) =
      List.replicate m 24 :=
    List.ext_getElem (by simp) fun i _ _ => by
      simp only [List.getElem_map, List.getElem_replicate, cm2InstrBlock_length]
  rw [hmap, List.sum_replicate_nat]
  ring

private lemma compileCM3toCM2_getElem_slot (P : CM3Prog) {q j : ℕ} (hq : q < P.length)
    (hj : j < 24) :
    (compileCM3toCM2 P)[cm2Slot q + j]? = some ((cm2InstrBlock q P[q])[j]'(by
      rw [cm2InstrBlock_length]; exact hj)) := by
  unfold compileCM3toCM2 cm2Slot
  rw [List.getElem?_append_right (by simp; omega)]
  have hsub : 2 + 24 * q + j - ([CM2Instr.inc false (2 + 24 * 0), CM2Instr.halt]).length =
      24 * q + j := by simp; omega
  rw [hsub]
  suffices ∀ m, q < m → m ≤ P.length →
      ((List.range m).flatMap fun k => cm2InstrBlock k (P[k]?.getD .halt))[24 * q + j]? =
      some ((cm2InstrBlock q P[q])[j]'(by rw [cm2InstrBlock_length]; exact hj)) from
    this P.length hq le_rfl
  intro m hqm hmP
  induction m with
  | zero => omega
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    have hlen_m := flatMap_cm2InstrBlock_length P m
    by_cases hqlt : q < m
    · rw [List.getElem?_append_left (by rw [hlen_m]; omega)]
      exact ih hqlt (Nat.le_of_lt hmP)
    · have hqm_eq : q = m := by omega
      subst hqm_eq
      rw [List.getElem?_append_right (by rw [hlen_m]; omega)]
      have hsub2 : 24 * q + j - 24 * q = j := by omega
      rw [hlen_m, hsub2, List.getElem?_eq_getElem hq, Option.getD_some,
        List.getElem?_eq_getElem (by rw [cm2InstrBlock_length]; exact hj)]

/-- Convert a deterministic `CM2Prog` into a `MinskyMachine` with halting state `1`. -/
private def cm2ProgToMinsky (P : CM2Prog) : MinskyMachine where
  numStates := P.length
  initState := 0
  haltState := 1
  trans := (List.range P.length).flatMap fun q =>
    match P[q]?.getD .halt with
    | .halt => []
    | .inc c next => [⟨q, .inc c, next⟩]
    | .branch c onDec onZero => [⟨q, .dec c, onDec⟩, ⟨q, .zero c, onZero⟩]

private lemma minskyStep_cm2Prog_iff (P : CM2Prog) (c c' : MinskyConfig) :
    (∃ t, MinskyStep (cm2ProgToMinsky P) t c c') ↔ cm2Step P c = some c' := by
  rcases c with ⟨q, v0, v1⟩
  rcases c' with ⟨q', v0', v1'⟩
  constructor
  · rintro ⟨t, hst⟩
    rw [minskyStep_iff] at hst
    rcases hst with ⟨htmem, hsrc, hdst, hop⟩
    dsimp only at hsrc hdst
    subst hsrc; subst hdst
    unfold cm2ProgToMinsky at htmem
    simp only [List.mem_flatMap, List.mem_range] at htmem
    obtain ⟨k, hk, htk⟩ := htmem
    rw [List.getElem?_eq_getElem hk, Option.getD_some] at htk
    unfold cm2Step
    cases hins : P[k] with
    | halt => rw [hins] at htk; cases htk
    | inc b next =>
      rw [hins] at htk
      simp only [List.mem_singleton] at htk
      subst htk
      rw [List.getElem?_eq_getElem hk, hins]
      dsimp only at hop
      cases b <;> rcases hop with ⟨h0, h1⟩ <;> simp [h0, h1]
    | branch b onDec onZero =>
      rw [hins] at htk
      simp only [List.mem_cons, List.not_mem_nil, or_false] at htk
      rcases htk with rfl | rfl
      · rw [List.getElem?_eq_getElem hk, hins]
        dsimp only at hop
        cases b <;> rcases hop with ⟨h0, h1⟩ <;> simp [h0, h1]
      · rw [List.getElem?_eq_getElem hk, hins]
        dsimp only at hop
        cases b
        · rcases hop with ⟨h0, h0', h1⟩; simp [h0, h0', h1]
        · rcases hop with ⟨h1, h0, h1'⟩; simp [h0, h1, h1']
  · intro hstep
    unfold cm2Step at hstep
    cases hget : P[q]? with
    | none => rw [hget] at hstep; cases hstep
    | some ins =>
      rw [hget] at hstep
      have hq : q < P.length := by
        by_contra hge
        rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hget; cases hget
      have hmem_base : ∀ t, t ∈ (match ins with
          | .halt => []
          | .inc c next => [MinskyTrans.mk q (.inc c) next]
          | .branch c onDec onZero => [⟨q, .dec c, onDec⟩, ⟨q, .zero c, onZero⟩]) →
          t ∈ (cm2ProgToMinsky P).trans := fun t ht => by
        unfold cm2ProgToMinsky
        refine List.mem_flatMap.mpr ⟨q, List.mem_range.mpr hq, ?_⟩
        simpa [hget] using ht
      cases ins with
      | halt => cases hstep
      | inc b next =>
        cases b <;> simp only [Option.some.injEq, Prod.mk.injEq] at hstep <;>
          rcases hstep with ⟨rfl, rfl, rfl⟩
        · exact ⟨⟨q, .inc false, next⟩, (minskyStep_iff _ _ _ _).mpr
            ⟨hmem_base _ (by simp), rfl, rfl, rfl, rfl⟩⟩
        · exact ⟨⟨q, .inc true, next⟩, (minskyStep_iff _ _ _ _).mpr
            ⟨hmem_base _ (by simp), rfl, rfl, rfl, rfl⟩⟩
      | branch b onDec onZero =>
        cases b
        · cases v0 with
          | zero =>
            simp only [Option.some.injEq, Prod.mk.injEq] at hstep
            rcases hstep with ⟨rfl, rfl, rfl⟩
            exact ⟨⟨q, .zero false, onZero⟩, (minskyStep_iff _ _ _ _).mpr
              ⟨hmem_base _ (by simp), rfl, rfl, rfl, rfl, rfl⟩⟩
          | succ v =>
            simp only [Option.some.injEq, Prod.mk.injEq] at hstep
            rcases hstep with ⟨rfl, rfl, rfl⟩
            exact ⟨⟨q, .dec false, onDec⟩, (minskyStep_iff _ _ _ _).mpr
              ⟨hmem_base _ (by simp), rfl, rfl, rfl, rfl⟩⟩
        · cases v1 with
          | zero =>
            simp only [Option.some.injEq, Prod.mk.injEq] at hstep
            rcases hstep with ⟨rfl, rfl, rfl⟩
            exact ⟨⟨q, .zero true, onZero⟩, (minskyStep_iff _ _ _ _).mpr
              ⟨hmem_base _ (by simp), rfl, rfl, rfl, rfl, rfl⟩⟩
          | succ v =>
            simp only [Option.some.injEq, Prod.mk.injEq] at hstep
            rcases hstep with ⟨rfl, rfl, rfl⟩
            exact ⟨⟨q, .dec true, onDec⟩, (minskyStep_iff _ _ _ _).mpr
              ⟨hmem_base _ (by simp), rfl, rfl, rfl, rfl⟩⟩

/-! ### Correctness of `compileCM3toCM2` -/

private lemma cm2_copy_loop (P2 : CM2Prog) (q0 q1 tgt : ℕ) (Inv : ℕ → Prop)
    (h0 : P2[q0]? = some (.branch true q1 tgt))
    (h1 : P2[q1]? = some (.inc false q0))
    (hI0 : Inv q0) (hI1 : Inv q1) :
    ∀ k a,
      ∃ m > 0, detSteps (cm2Step P2) m (q0, a, k) (tgt, a + k, 0) ∧
        ∀ j < m, ∀ cfg, detSteps (cm2Step P2) j (q0, a, k) cfg → Inv cfg.1 := by
  intro k
  induction k with
  | zero =>
    intro a
    refine ⟨1, Nat.zero_lt_one, ⟨(tgt, a, 0), by simp [cm2Step, h0], rfl⟩, fun j hj cfg hst => ?_⟩
    have hj0 : j = 0 := by omega
    subst hj0; cases hst; exact hI0
  | succ k ih =>
    intro a
    obtain ⟨m, hmpos, hm, hno⟩ := ih (a + 1)
    have hs1 : cm2Step P2 (q0, a, k + 1) = some (q1, a, k) := by simp [cm2Step, h0]
    have hs2 : cm2Step P2 (q1, a, k) = some (q0, a + 1, k) := by simp [cm2Step, h1]
    refine ⟨m + 2, by omega, ?_, ?_⟩
    · have h2 : detSteps (cm2Step P2) 2 (q0, a, k + 1) (q0, a + 1, k) :=
        ⟨(q1, a, k), hs1, ⟨(q0, a + 1, k), hs2, rfl⟩⟩
      have htot := detSteps_add h2 hm
      have ha_eq : a + 1 + k = a + (k + 1) := by omega
      have hm_eq : 2 + m = m + 2 := by omega
      rwa [ha_eq, hm_eq] at htot
    · intro j hj cfg hst
      rcases j with _ | (_ | j')
      · cases hst; exact hI0
      · obtain ⟨c1, h1', hrest⟩ := hst
        rw [hs1, Option.some.injEq] at h1'; subst h1'; cases hrest; exact hI1
      · obtain ⟨c1, h1', c2, h2', hrest⟩ := hst
        rw [hs1, Option.some.injEq] at h1'; subst h1'
        rw [hs2, Option.some.injEq] at h2'; subst h2'
        exact hno j' (by omega) cfg hrest

private lemma cm2_mul_loop (P2 : CM2Prog) (b p : ℕ)
    (hp : p = 2 ∨ p = 3 ∨ p = 5)
    (hbranch : P2[b]? = some (.branch false (b + 1) (b + 7)))
    (hchain : ∀ i < p, P2[b + 1 + i]? =
      some (.inc true (if i + 1 < p then b + 2 + i else b))) :
    ∀ n y,
      ∃ m > 0, detSteps (cm2Step P2) m (b, n, y) (b + 7, 0, y + p * n) ∧
        ∀ j < m, ∀ cfg, detSteps (cm2Step P2) j (b, n, y) cfg → b ≤ cfg.1 ∧ cfg.1 < b + 24 := by
  have hchain_run : ∀ n y,
      ∃ m > 0, detSteps (cm2Step P2) m (b + 1, n, y) (b, n, y + p) ∧
        ∀ j < m, ∀ cfg, detSteps (cm2Step P2) j (b + 1, n, y) cfg →
          b ≤ cfg.1 ∧ cfg.1 < b + 24 := by
    intro n y
    suffices ∀ r ≤ p,
        ∃ m, m = p - r ∧
          detSteps (cm2Step P2) m (if r < p then b + 1 + r else b, n, y + r) (b, n, y + p) ∧
          ∀ j < m, ∀ cfg,
            detSteps (cm2Step P2) j (if r < p then b + 1 + r else b, n, y + r) cfg →
              b ≤ cfg.1 ∧ cfg.1 < b + 24 by
      have hppos : 0 < p := by omega
      obtain ⟨m, hm, hst, hno⟩ := this 0 (Nat.zero_le p)
      simp only [hppos, ite_true, add_zero] at hst hno
      exact ⟨m, by omega, hst, hno⟩
    intro r hr
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hr
    induction d generalizing r with
    | zero =>
      have hrp : r = p := by omega
      subst hrp
      exact ⟨0, by omega, by simp, fun j hj => by omega⟩
    | succ d ih =>
      have hrlt : r < p := by omega
      obtain ⟨m, hm, hst, hno⟩ := ih (r + 1) (by omega) (by omega)
      have hs : cm2Step P2 (b + 1 + r, n, y + r) =
          some (if r + 1 < p then b + 1 + (r + 1) else b, n, y + (r + 1)) := by
        have hc := hchain r hrlt
        simp only [cm2Step, hc]
        congr 2; split_ifs <;> omega
      refine ⟨m + 1, by omega, ?_, ?_⟩
      · simp only [hrlt, ite_true]
        exact ⟨_, hs, hst⟩
      · intro j hj cfg hst'
        simp only [hrlt, ite_true] at hst'
        cases j with
        | zero => cases hst'; dsimp only; omega
        | succ j' =>
          obtain ⟨c1, h1', hrest⟩ := hst'
          rw [hs, Option.some.injEq] at h1'; subst h1'
          exact hno j' (by omega) cfg hrest
  intro n
  induction n with
  | zero =>
    intro y
    refine ⟨1, Nat.zero_lt_one, ⟨(b + 7, 0, y), by simp [cm2Step, hbranch], rfl⟩,
      fun j hj cfg hst => ?_⟩
    have hj0 : j = 0 := by omega
    subst hj0; cases hst; dsimp only; omega
  | succ n ih =>
    intro y
    obtain ⟨m1, hm1p, hm1, hno1⟩ := hchain_run n y
    obtain ⟨m2, hm2p, hm2, hno2⟩ := ih (y + p)
    have hs0 : cm2Step P2 (b, n + 1, y) = some (b + 1, n, y) := by simp [cm2Step, hbranch]
    have hstep1 : detSteps (cm2Step P2) (1 + m1) (b, n + 1, y) (b, n, y + p) :=
      detSteps_add ⟨(b + 1, n, y), hs0, rfl⟩ hm1
    refine ⟨1 + m1 + m2, by omega, ?_, ?_⟩
    · have htot := detSteps_add hstep1 hm2
      have hring : y + p + p * n = y + p * (n + 1) := by ring
      simpa [hring] using htot
    · intro j hj cfg hst
      by_cases hj0 : j = 0
      · subst hj0; cases hst; dsimp only; omega
      · obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
        obtain ⟨c1, h1', hrest⟩ := hst
        rw [hs0, Option.some.injEq] at h1'; subst h1'
        by_cases hjlt : j' < m1
        · exact hno1 j' hjlt cfg hrest
        · obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hjlt)
          rw [hr] at hrest
          obtain ⟨mid, h1, h2⟩ := detSteps_split hrest
          have hmid : mid = (b, n, y + p) := detSteps_unique h1 hm1
          subst hmid
          exact hno2 r (by omega) cfg h2

private lemma cm2_restore_mul (P2 : CM2Prog) (b p tZero : ℕ)
    (hp : p = 2 ∨ p = 3 ∨ p = 5)
    (hbranch : P2[b + 8]? = some (.branch true (b + 16) tZero))
    (hchain : ∀ i < p, P2[b + 16 + i]? =
      some (.inc false (if i + 1 < p then b + 17 + i else b + 8))) :
    ∀ k a,
      ∃ m > 0, detSteps (cm2Step P2) m (b + 8, a, k) (tZero, a + p * k, 0) ∧
        ∀ j < m, ∀ cfg, detSteps (cm2Step P2) j (b + 8, a, k) cfg →
          b ≤ cfg.1 ∧ cfg.1 < b + 24 := by
  have hchain_run : ∀ a k,
      ∃ m > 0, detSteps (cm2Step P2) m (b + 16, a, k) (b + 8, a + p, k) ∧
        ∀ j < m, ∀ cfg, detSteps (cm2Step P2) j (b + 16, a, k) cfg →
          b ≤ cfg.1 ∧ cfg.1 < b + 24 := by
    intro a k
    suffices ∀ r ≤ p,
        ∃ m, m = p - r ∧
          detSteps (cm2Step P2) m (if r < p then b + 16 + r else b + 8, a + r, k)
            (b + 8, a + p, k) ∧
          ∀ j < m, ∀ cfg,
            detSteps (cm2Step P2) j (if r < p then b + 16 + r else b + 8, a + r, k) cfg →
              b ≤ cfg.1 ∧ cfg.1 < b + 24 by
      obtain ⟨m, hm, hst, hno⟩ := this 0 (Nat.zero_le p)
      have hppos : 0 < p := by omega
      simp only [hppos, ite_true, add_zero] at hst hno
      exact ⟨m, by omega, hst, hno⟩
    intro r hr
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hr
    induction d generalizing r with
    | zero =>
      have hrp : r = p := by omega
      subst hrp
      exact ⟨0, by omega, by simp, fun j hj => by omega⟩
    | succ d ih =>
      have hrlt : r < p := by omega
      obtain ⟨m, hm, hst, hno⟩ := ih (r + 1) (by omega) (by omega)
      have hs : cm2Step P2 (b + 16 + r, a + r, k) =
          some (if r + 1 < p then b + 16 + (r + 1) else b + 8, a + (r + 1), k) := by
        have hc := hchain r hrlt
        simp only [cm2Step, hc]
        congr 2; split_ifs <;> omega
      refine ⟨m + 1, by omega, ?_, ?_⟩
      · simp only [hrlt, ite_true]
        exact ⟨_, hs, hst⟩
      · intro j hj cfg hst'
        simp only [hrlt, ite_true] at hst'
        cases j with
        | zero => cases hst'; dsimp only; omega
        | succ j' =>
          obtain ⟨c1, h1', hrest⟩ := hst'
          rw [hs, Option.some.injEq] at h1'; subst h1'
          exact hno j' (by omega) cfg hrest
  intro k
  induction k with
  | zero =>
    intro a
    refine ⟨1, Nat.zero_lt_one, ⟨(tZero, a, 0), by simp [cm2Step, hbranch], rfl⟩,
      fun j hj cfg hst => ?_⟩
    have hj0 : j = 0 := by omega
    subst hj0; cases hst; dsimp only; omega
  | succ k ih =>
    intro a
    obtain ⟨m1, hm1p, hm1, hno1⟩ := hchain_run a k
    obtain ⟨m2, hm2p, hm2, hno2⟩ := ih (a + p)
    have hs0 : cm2Step P2 (b + 8, a, k + 1) = some (b + 16, a, k) := by simp [cm2Step, hbranch]
    have hstep1 : detSteps (cm2Step P2) (1 + m1) (b + 8, a, k + 1) (b + 8, a + p, k) :=
      detSteps_add ⟨(b + 16, a, k), hs0, rfl⟩ hm1
    refine ⟨1 + m1 + m2, by omega, ?_, ?_⟩
    · have htot := detSteps_add hstep1 hm2
      have hring : a + p + p * k = a + p * (k + 1) := by ring
      simpa [hring] using htot
    · intro j hj cfg hst
      by_cases hj0 : j = 0
      · subst hj0; cases hst; dsimp only; omega
      · obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
        obtain ⟨c1, h1', hrest⟩ := hst
        rw [hs0, Option.some.injEq] at h1'; subst h1'
        by_cases hjlt : j' < m1
        · exact hno1 j' hjlt cfg hrest
        · obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hjlt)
          rw [hr] at hrest
          obtain ⟨mid, h1, h2⟩ := detSteps_split hrest
          have hmid : mid = (b + 8, a + p, k) := detSteps_unique h1 hm1
          subst hmid
          exact hno2 r (by omega) cfg h2

private lemma cm2_div_loop (P2 : CM2Prog) (b p : ℕ)
    (hp : p = 2 ∨ p = 3 ∨ p = 5)
    (h0 : P2[b]? = some (.branch false (b + 1) (b + 6)))
    (hsteps : ∀ r, 1 ≤ r → r < p →
      P2[b + r]? = some (.branch false (if r + 1 < p then b + r + 1 else b + 5) (b + 10 + r)))
    (hinc1 : P2[b + 5]? = some (.inc true b)) :
    ∀ q r y, r < p →
      ∃ m > 0,
        detSteps (cm2Step P2) m (b, p * q + r, y)
          (if r = 0 then (b + 6, 0, y + q) else (b + 10 + r, 0, y + q)) ∧
        ∀ j < m, ∀ cfg, detSteps (cm2Step P2) j (b, p * q + r, y) cfg →
          b ≤ cfg.1 ∧ cfg.1 < b + 24 := by
  have hdec_chain : ∀ rem y,
      ∀ s, 1 ≤ s → s ≤ p → p ≤ rem →
        ∃ m, m = p - s ∧
          detSteps (cm2Step P2) m (if s < p then b + s else b + 5, rem - s, y)
            (b + 5, rem - p, y) ∧
          ∀ j < m, ∀ cfg,
            detSteps (cm2Step P2) j (if s < p then b + s else b + 5, rem - s, y) cfg →
              b ≤ cfg.1 ∧ cfg.1 < b + 24 := by
    intro rem y s hs1 hsp hprem
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hsp
    induction d generalizing s with
    | zero =>
      have hseq : s = p := by omega
      subst hseq
      exact ⟨0, by omega, by simp, fun j hj => by omega⟩
    | succ d ih =>
      have hslt : s < p := by omega
      obtain ⟨m, hm, hst, hno⟩ := ih (s + 1) (by omega) (by omega) (by omega)
      have hrem_pos : rem - s = (rem - (s + 1)) + 1 := by omega
      have hs : cm2Step P2 (b + s, rem - s, y) =
          some (if s + 1 < p then b + (s + 1) else b + 5, rem - (s + 1), y) := by
        have hc := hsteps s hs1 hslt
        rw [hrem_pos]
        simp only [cm2Step, hc]
        by_cases hlt' : s + 1 < p <;> simp [hlt', Nat.add_assoc]
      refine ⟨m + 1, by omega, ?_, ?_⟩
      · simp only [hslt, ite_true]
        exact ⟨_, hs, hst⟩
      · intro j hj cfg hst'
        simp only [hslt, ite_true] at hst'
        cases j with
        | zero => cases hst'; dsimp only; omega
        | succ j' =>
          obtain ⟨c1, h1', hrest⟩ := hst'
          rw [hs, Option.some.injEq] at h1'; subst h1'
          exact hno j' (by omega) cfg hrest
  have hrem_hit : ∀ r y, 1 ≤ r → r < p →
      ∃ m > 0, detSteps (cm2Step P2) m (b, r, y) (b + 10 + r, 0, y) ∧
        ∀ j < m, ∀ cfg, detSteps (cm2Step P2) j (b, r, y) cfg →
          b ≤ cfg.1 ∧ cfg.1 < b + 24 := by
    intro r y hr1 hrp
    suffices ∀ s, 1 ≤ s → s ≤ r →
        ∃ m > 0, detSteps (cm2Step P2) m (b + s, r - s, y) (b + 10 + r, 0, y) ∧
          ∀ j < m, ∀ cfg, detSteps (cm2Step P2) j (b + s, r - s, y) cfg →
            b ≤ cfg.1 ∧ cfg.1 < b + 24 by
      obtain ⟨m, hmp, hst, hno⟩ := this 1 le_rfl hr1
      have hrpos : r = (r - 1) + 1 := by omega
      have hs0 : cm2Step P2 (b, r, y) = some (b + 1, r - 1, y) := by
        rw [hrpos]; simp [cm2Step, h0]
      refine ⟨m + 1, by omega, ⟨_, hs0, hst⟩, fun j hj cfg hst' => ?_⟩
      cases j with
      | zero => cases hst'; dsimp only; omega
      | succ j' =>
        obtain ⟨c1, h1', hrest⟩ := hst'
        rw [hs0, Option.some.injEq] at h1'; subst h1'
        exact hno j' (by omega) cfg hrest
    intro s hs1 hsr
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hsr
    induction d generalizing s with
    | zero =>
      have hsr_eq : s = r := by omega
      subst hsr_eq
      have hc := hsteps s hs1 hrp
      have hs_last : cm2Step P2 (b + s, 0, y) = some (b + 10 + s, 0, y) := by
        simp [cm2Step, hc]
      have h1step : detSteps (cm2Step P2) 1 (b + s, s - s, y) (b + 10 + s, 0, y) := by
        rw [Nat.sub_self]; exact ⟨_, hs_last, rfl⟩
      refine ⟨1, Nat.zero_lt_one, h1step, fun j hj cfg hst => ?_⟩
      have hj0 : j = 0 := by omega
      subst hj0; cases hst; dsimp only; omega
    | succ d ih =>
      have hslt : s < r := by omega
      have hs1lt : s + 1 < p := by omega
      obtain ⟨m, hmp, hst, hno⟩ := ih (s + 1) (by omega) (by omega) (by omega)
      have hc := hsteps s hs1 (by omega)
      have hpos : r - s = (r - (s + 1)) + 1 := by omega
      have hs_step : cm2Step P2 (b + s, r - s, y) = some (b + (s + 1), r - (s + 1), y) := by
        rw [hpos]; simp [cm2Step, hc, hs1lt, Nat.add_assoc]
      refine ⟨m + 1, by omega, ⟨_, hs_step, hst⟩, fun j hj cfg hst' => ?_⟩
      cases j with
      | zero => cases hst'; dsimp only; omega
      | succ j' =>
        obtain ⟨c1, h1', hrest⟩ := hst'
        rw [hs_step, Option.some.injEq] at h1'; subst h1'
        exact hno j' (by omega) cfg hrest
  intro q
  induction q with
  | zero =>
    intro r y hrp
    by_cases hr0 : r = 0
    · subst hr0
      have h1step : detSteps (cm2Step P2) 1 (b, p * 0 + 0, y) (b + 6, 0, y + 0) := by
        simpa using (⟨(b + 6, 0, y), by simp [cm2Step, h0], rfl⟩ :
          detSteps (cm2Step P2) 1 (b, 0, y) (b + 6, 0, y))
      refine ⟨1, Nat.zero_lt_one, by simpa using h1step, fun j hj cfg hst => ?_⟩
      have hj0 : j = 0 := by omega
      subst hj0; cases hst; dsimp only; omega
    · simp only [mul_zero, zero_add, hr0, ite_false, add_zero]
      exact hrem_hit r y (by omega) hrp
  | succ q ih =>
    intro r y hrp
    have hrem_ge : p ≤ p * (q + 1) + r := by
      calc p = p * 1 + 0 := by ring
        _ ≤ p * (q + 1) + r := Nat.add_le_add (Nat.mul_le_mul_left p (by omega)) (Nat.zero_le r)
    have h1lt : 1 < p := by omega
    obtain ⟨m1, hm1eq, hm1, hno1⟩ := hdec_chain (p * (q + 1) + r) y 1 le_rfl (by omega) (by omega)
    have hsubp : p * (q + 1) + r - p = p * q + r := by
      have : p * (q + 1) + r = p * q + r + p := by ring
      omega
    have hpos : p * (q + 1) + r = (p * (q + 1) + r - 1) + 1 := by omega
    have hs0 : cm2Step P2 (b, p * (q + 1) + r, y) = some (b + 1, p * (q + 1) + r - 1, y) := by
      rw [hpos]; simp [cm2Step, h0]
    have hsinc : cm2Step P2 (b + 5, p * q + r, y) = some (b, p * q + r, y + 1) := by
      simp [cm2Step, hinc1]
    simp only [h1lt, ite_true, hsubp] at hm1 hno1
    have hround : detSteps (cm2Step P2) (1 + m1 + 1) (b, p * (q + 1) + r, y)
        (b, p * q + r, y + 1) :=
      detSteps_add (detSteps_add ⟨_, hs0, rfl⟩ hm1) ⟨_, hsinc, rfl⟩
    obtain ⟨m2, hm2p, hm2, hno2⟩ := ih r (y + 1) hrp
    refine ⟨1 + m1 + 1 + m2, by omega, ?_, ?_⟩
    · have htot := detSteps_add hround hm2
      have heq_y : y + 1 + q = y + (q + 1) := by omega
      simpa [heq_y] using htot
    · intro j hj cfg hst
      by_cases hj0 : j = 0
      · subst hj0; cases hst; dsimp only; omega
      · obtain ⟨j1, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
        obtain ⟨c1, h1', hrest1⟩ := hst
        rw [hs0, Option.some.injEq] at h1'; subst h1'
        by_cases hj1 : j1 < m1
        · exact hno1 j1 hj1 cfg hrest1
        · obtain ⟨j2, hj2eq⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hj1)
          rw [hj2eq] at hrest1
          obtain ⟨mid1, ha, hb'⟩ := detSteps_split hrest1
          have hmid1 : mid1 = (b + 5, p * q + r, y) := detSteps_unique ha hm1
          subst hmid1
          cases j2 with
          | zero => cases hb'; dsimp only; omega
          | succ j3 =>
            obtain ⟨c2, h2', hrest2⟩ := hb'
            rw [hsinc, Option.some.injEq] at h2'; subst h2'
            exact hno2 j3 (by omega) cfg hrest2

private lemma cm2_add_rem (P2 : CM2Prog) (b : ℕ)
    (hadd : ∀ r, 1 ≤ r → r ≤ 4 →
      P2[b + 10 + r]? = some (.inc false (if r = 1 then b + 8 else b + 10 + (r - 1)))) :
    ∀ r, 1 ≤ r → r ≤ 4 → ∀ a k,
      ∃ m > 0, detSteps (cm2Step P2) m (b + 10 + r, a, k) (b + 8, a + r, k) ∧
        ∀ j < m, ∀ cfg, detSteps (cm2Step P2) j (b + 10 + r, a, k) cfg →
          b ≤ cfg.1 ∧ cfg.1 < b + 24 := by
  intro r hr1 hr4
  induction r with
  | zero => omega
  | succ r ih =>
    intro a k
    by_cases hr0 : r = 0
    · subst hr0
      have hs : cm2Step P2 (b + 10 + 1, a, k) = some (b + 8, a + 1, k) := by
        simp [cm2Step, hadd 1 le_rfl (by omega)]
      refine ⟨1, Nat.zero_lt_one, ⟨_, hs, rfl⟩, fun j hj cfg hst => ?_⟩
      have hj0 : j = 0 := by omega
      subst hj0; cases hst; dsimp only; omega
    · have hs : cm2Step P2 (b + 10 + (r + 1), a, k) = some (b + 10 + r, a + 1, k) := by
        have hc := hadd (r + 1) (by omega) hr4
        simp [cm2Step, hc, hr0]
      obtain ⟨m, hmp, hst, hno⟩ := ih (by omega) (by omega) (a + 1) k
      refine ⟨m + 1, by omega, ?_, ?_⟩
      · have : a + 1 + r = a + (r + 1) := by omega
        rw [← this]; exact ⟨_, hs, hst⟩
      · intro j hj cfg hst'
        cases j with
        | zero => cases hst'; dsimp only; omega
        | succ j' =>
          obtain ⟨c1, h1', hrest⟩ := hst'
          rw [hs, Option.some.injEq] at h1'; subst h1'
          exact hno j' (by omega) cfg hrest

/-- Compile a three-counter program into a two-counter `MinskyMachine`. -/
def cm3ToMinsky (P : CM3Prog) : MinskyMachine :=
  cm2ProgToMinsky (compileCM3toCM2 P)

/-- Compiled three-counter programs yield valid two-counter Minsky machines. -/
theorem cm3ToMinsky_valid (P : CM3Prog) (hP : cm3ProgValid P) : (cm3ToMinsky P).Valid := by
  unfold cm3ToMinsky
  rw [cm3ProgValid_iff] at hP
  have hlen := compileCM3toCM2_length P
  have hPpos := hP.1
  rw [MinskyMachine.valid_iff]
  refine ⟨by simp [cm2ProgToMinsky, hlen], by simp [cm2ProgToMinsky, hlen]; omega,
    by simp [cm2ProgToMinsky], ?_⟩
  intro t ht
  unfold cm2ProgToMinsky at ht
  simp only [List.mem_flatMap, List.mem_range] at ht
  obtain ⟨s, hs, hts⟩ := ht
  rw [List.getElem?_eq_getElem hs, Option.getD_some] at hts
  have htsrc : t.src = s := by
    cases hins : (compileCM3toCM2 P)[s] with
    | halt => rw [hins] at hts; cases hts
    | inc _ _ =>
      rw [hins] at hts; simp only [List.mem_singleton] at hts; rw [hts]
    | branch _ _ _ =>
      rw [hins] at hts; simp only [List.mem_cons, List.not_mem_nil, or_false] at hts
      rcases hts with rfl | rfl <;> rfl
  have hne1 : s ≠ 1 := by
    intro h1; subst h1
    have hget1 : (compileCM3toCM2 P)[1] = CM2Instr.halt := by simp [compileCM3toCM2]
    rw [hget1] at hts; cases hts
  refine ⟨by simpa [cm2ProgToMinsky, htsrc] using hs, ?_,
    by simpa [cm2ProgToMinsky, htsrc] using hne1⟩
  by_cases hs0 : s = 0
  · subst hs0
    have hget0 : (compileCM3toCM2 P)[0] = CM2Instr.inc false (cm2Slot 0) := by
      simp [compileCM3toCM2]
    rw [hget0] at hts
    simp only [List.mem_singleton] at hts
    subst hts
    simp only [cm2ProgToMinsky, hlen, cm2Slot]; omega
  · have hs2 : 2 ≤ s := by omega
    let q := (s - 2) / 24
    let j := (s - 2) % 24
    have hq : q < P.length := by rw [hlen] at hs; omega
    have hj : j < 24 := Nat.mod_lt _ (by omega)
    have hsq : cm2Slot q + j = s := by unfold cm2Slot; omega
    have hget_s := compileCM3toCM2_getElem_slot P hq hj
    rw [hsq, List.getElem?_eq_getElem hs, Option.some.injEq] at hget_s
    rw [hget_s] at hts
    have hPq := hP.2 q hq
    rw [List.getElem?_eq_getElem hq, Option.getD_some] at hPq
    have hslot_lt : ∀ q' < P.length, cm2Slot q' < (compileCM3toCM2 P).length := fun q' hq' => by
      rw [hlen]; unfold cm2Slot; omega
    have hlocal_lt : ∀ k < 24, cm2Slot q + k < (compileCM3toCM2 P).length := fun k hk => by
      rw [hlen]; unfold cm2Slot; omega
    have hlocal2 : ∀ a b, a + b < 24 → cm2Slot q + a + b < (compileCM3toCM2 P).length :=
      fun a b h => by rw [hlen]; unfold cm2Slot; omega
    set x := (cm2InstrBlock q P[q])[j]'(by rw [cm2InstrBlock_length]; exact hj)
    have hx : x ∈ cm2InstrBlock q P[q] := List.getElem_mem _
    have hdst_of : ∀ ins, x = ins →
        (match ins with
        | .halt => True
        | .inc _ next => next < (compileCM3toCM2 P).length
        | .branch _ d z => d < (compileCM3toCM2 P).length ∧ z < (compileCM3toCM2 P).length) →
        t.dst < (cm2ProgToMinsky (compileCM3toCM2 P)).numStates := by
      intro ins hins_eq hbd
      rw [hins_eq] at hts
      cases ins with
      | halt => cases hts
      | inc _ next => simp only [List.mem_singleton] at hts; subst hts; exact hbd
      | branch _ d z =>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hts
        rcases hts with rfl | rfl <;> [exact hbd.1; exact hbd.2]
    cases hins : P[q] with
    | halt =>
      rw [hins] at hx
      unfold cm2InstrBlock at hx
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_replicate] at hx
      rcases hx with h | ⟨_, h⟩
      · exact hdst_of _ h ⟨by rw [hlen]; omega, by rw [hlen]; omega⟩
      · exact hdst_of _ h trivial
    | inc c next =>
      rw [hins] at hPq hx
      unfold cm2InstrBlock at hx
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
        List.mem_range, List.mem_replicate] at hx
      rcases hx with ((h | ⟨i, hi, h⟩) | (h | h)) | ⟨_, h⟩
      · exact hdst_of _ h ⟨hlocal_lt 1 (by omega), hlocal_lt 7 (by omega)⟩
      · refine hdst_of _ h.symm ?_
        split_ifs
        · exact hlocal2 2 i (by omega)
        · exact hlocal_lt 0 (by omega)
        · trivial
      · exact hdst_of _ h ⟨hlocal_lt 8 (by omega), hslot_lt next hPq⟩
      · exact hdst_of _ h (hlocal_lt 7 (by omega))
      · exact hdst_of _ h trivial
    | branch c onDec onZero =>
      rw [hins] at hPq hx
      unfold cm2InstrBlock at hx
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
        List.mem_range, List.mem_replicate] at hx
      rcases hx with ((((((h | ⟨i, hi, h⟩) | (h | h | h | h | h | h)) | ⟨i, hi, h⟩) | h) |
        ⟨i, hi, h⟩) | ⟨_, h⟩)
      · exact hdst_of _ h ⟨hlocal_lt 1 (by omega), hlocal_lt 6 (by omega)⟩
      · refine hdst_of _ h.symm ?_
        split_ifs
        · exact ⟨hlocal2 (i + 1) 1 (by omega), hlocal2 10 (i + 1) (by omega)⟩
        · exact ⟨hlocal_lt 5 (by omega), hlocal2 10 (i + 1) (by omega)⟩
        · trivial
      · exact hdst_of _ h (hlocal_lt 0 (by omega))
      · exact hdst_of _ h ⟨hlocal_lt 7 (by omega), hslot_lt onDec hPq.1⟩
      · exact hdst_of _ h (hlocal_lt 6 (by omega))
      · exact hdst_of _ h ⟨hlocal_lt 16 (by omega), hslot_lt onZero hPq.2⟩
      · exact hdst_of _ h trivial
      · exact hdst_of _ h trivial
      · refine hdst_of _ h.symm ?_
        split_ifs
        · exact hlocal_lt 8 (by omega)
        · exact hlocal2 10 i (by omega)
      · exact hdst_of _ h trivial
      · refine hdst_of _ h.symm ?_
        split_ifs
        · exact hlocal2 17 i (by omega)
        · exact hlocal_lt 8 (by omega)
        · trivial
      · exact hdst_of _ h trivial

/-- Halting equivalence for the `CM3 → MinskyMachine` compilation. -/
theorem cm3ToMinsky_halts_iff (P : CM3Prog) (hP : cm3ProgValid P) :
    (cm3ToMinsky P).Halts ↔
      ∃ k cfg, detSteps (cm3Step P) k (0, 0, 0, 0) cfg ∧ cm3IsHalt P cfg := by
  unfold cm3ToMinsky
  rw [cm3ProgValid_iff] at hP
  set P2 := compileCM3toCM2 P
  have hminsky_iff : (cm2ProgToMinsky P2).Halts ↔
      ∃ k cfg, detSteps (cm2Step P2) k (0, 0, 0) cfg ∧ cfg.1 = 1 := by
    have hrt : ∀ c c',
        Relation.ReflTransGen (fun x y => ∃ t, MinskyStep (cm2ProgToMinsky P2) t x y) c c' ↔
          ∃ k, detSteps (cm2Step P2) k c c' := by
      intro c c'
      constructor
      · intro h
        induction h with
        | refl => exact ⟨0, rfl⟩
        | tail _ hs ih =>
          obtain ⟨k, hk⟩ := ih
          exact ⟨k + 1, detSteps_add hk ⟨_, (minskyStep_cm2Prog_iff P2 _ _).mp hs, rfl⟩⟩
      · rintro ⟨k, hk⟩
        induction k generalizing c with
        | zero => cases hk; exact Relation.ReflTransGen.refl
        | succ k ih =>
          obtain ⟨c1, hs, hr⟩ := hk
          exact Relation.ReflTransGen.head ((minskyStep_cm2Prog_iff P2 _ _).mpr hs) (ih c1 hr)
    rw [MinskyMachine.halts_iff]
    constructor
    · rintro ⟨v0, v1, h⟩
      obtain ⟨k, hk⟩ := (hrt _ _).mp h
      exact ⟨k, (1, v0, v1), hk, rfl⟩
    · rintro ⟨k, ⟨q, v0, v1⟩, hk, hq⟩
      dsimp only at hq; subst hq
      exact ⟨v0, v1, (hrt _ _).mpr ⟨k, hk⟩⟩
  rw [hminsky_iff]
  -- Boot step: `(0, 0, 0) ↦ (cm2Slot 0, 1, 0)`.
  have hboot : cm2Step P2 (0, 0, 0) = some (cm2Slot 0, 1, 0) := by
    simp [cm2Step, P2, compileCM3toCM2]
  have hboot_iff : (∃ k cfg, detSteps (cm2Step P2) k (0, 0, 0) cfg ∧ cfg.1 = 1) ↔
      (∃ k cfg, detSteps (cm2Step P2) k (cm2Slot 0, 1, 0) cfg ∧ cfg.1 = 1) := by
    constructor
    · rintro ⟨k, cfg, hk, hq1⟩
      cases k with
      | zero => cases hk; simp at hq1
      | succ k' =>
        obtain ⟨c1, h1, hr⟩ := hk
        rw [hboot, Option.some.injEq] at h1; subst h1
        exact ⟨k', cfg, hr, hq1⟩
    · rintro ⟨k, cfg, hk, hq1⟩
      exact ⟨k + 1, cfg, ⟨_, hboot, hk⟩, hq1⟩
  rw [hboot_iff]
  -- Use `det_sim_halts_iff` on reachable `CM3` configs (with state `< P.length`).
  have hstep_lt : ∀ (cfg cfg' : CM3Cfg), cfg.1 < P.length → cm3Step P cfg = some cfg' →
      cfg'.1 < P.length := by
    intro cfg cfg' hq h
    rw [cm3Step_eq, List.getElem?_eq_getElem hq] at h
    have hPq := hP.2 cfg.1 hq
    rw [List.getElem?_eq_getElem hq, Option.getD_some] at hPq
    cases hins : P[cfg.1] with
    | halt => rw [hins] at h; cases h
    | inc c next =>
      rw [hins] at h hPq; simp only [Option.some.injEq] at h; subst h
      rw [cm3Set_fst]; exact hPq
    | branch c onDec onZero =>
      rw [hins] at h hPq
      dsimp only at h hPq
      split at h
      · simp only [Option.some.injEq] at h; subst h; exact hPq.2
      · simp only [Option.some.injEq] at h; subst h; rw [cm3Set_fst]; exact hPq.1
  let ReachCfg := { cfg : CM3Cfg // cfg.1 < P.length }
  let f : ReachCfg → Option ReachCfg := fun ⟨cfg, hq⟩ =>
    match h : cm3Step P cfg with
    | none => none
    | some cfg' => some ⟨cfg', hstep_lt cfg cfg' hq h⟩
  let enc : ReachCfg → MinskyConfig := fun ⟨⟨q, c0, c1, c2⟩, _⟩ =>
    (cm2Slot q, cm3Encode c0 c1 c2, 0)
  have hf_eq_some : ∀ (a a' : ReachCfg), f a = some a' ↔ cm3Step P a.1 = some a'.1 := by
    intro ⟨cfg, hq⟩ ⟨cfg', hq'⟩
    dsimp only [f]
    split
    · rename_i hs; simp [hs]
    · rename_i x hs
      simp only [hs, Option.some.injEq]
      exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  have hf_eq_none : ∀ (a : ReachCfg), f a = none ↔ cm3Step P a.1 = none := by
    intro ⟨cfg, hq⟩
    dsimp only [f]
    split
    · rename_i hs; simp [hs]
    · rename_i x hs; simp [hs]
  have hf_iff : (∃ k a, detSteps f k ⟨(0, 0, 0, 0), hP.1⟩ a ∧ f a = none) ↔
      (∃ k cfg, detSteps (cm3Step P) k (0, 0, 0, 0) cfg ∧ cm3IsHalt P cfg) := by
    have hsteps_eq : ∀ k (a : ReachCfg) (cfg : CM3Cfg),
        (∃ hq, detSteps f k a ⟨cfg, hq⟩) ↔ detSteps (cm3Step P) k a.1 cfg := by
      intro k
      induction k with
      | zero =>
        intro a cfg
        constructor
        · rintro ⟨_, h⟩; exact congrArg Subtype.val h
        · intro h; exact ⟨h ▸ a.2, Subtype.ext h⟩
      | succ k ih =>
        intro a cfg
        constructor
        · rintro ⟨hq, a', hfa, hr⟩
          exact ⟨a'.1, (hf_eq_some a a').mp hfa, (ih a' cfg).mp ⟨hq, hr⟩⟩
        · rintro ⟨c1, hs, hr⟩
          let a' : ReachCfg := ⟨c1, hstep_lt a.1 c1 a.2 hs⟩
          obtain ⟨hq, hrf⟩ := (ih a' cfg).mpr hr
          exact ⟨hq, a', (hf_eq_some a a').mpr hs, hrf⟩
    constructor
    · rintro ⟨k, a, hst, hnone⟩
      have hs := (hf_eq_none a).mp hnone
      refine ⟨k, a.1, (hsteps_eq k _ _).mp ⟨a.2, hst⟩, ?_⟩
      rw [cm3Step_eq, List.getElem?_eq_getElem a.2] at hs
      cases hins : P[a.1.1] with
      | halt => rw [cm3IsHalt_iff, List.getElem?_eq_getElem a.2, hins]
      | inc _ _ => rw [hins] at hs; cases hs
      | branch c _ _ => rw [hins] at hs; dsimp only at hs; split at hs <;> cases hs
    · rintro ⟨k, cfg, hst, hhalt⟩
      obtain ⟨hq, hfk⟩ := (hsteps_eq k ⟨(0, 0, 0, 0), hP.1⟩ cfg).mpr hst
      refine ⟨k, ⟨cfg, hq⟩, hfk, (hf_eq_none ⟨cfg, hq⟩).mpr ?_⟩
      rw [cm3IsHalt_iff] at hhalt
      rw [cm3Step_eq, hhalt]
  rw [← hf_iff]
  have henc0 : enc ⟨(0, 0, 0, 0), hP.1⟩ = (cm2Slot 0, 1, 0) := by
    simp [enc, cm3Encode]
  rw [← henc0]
  symm
  let isHalt2 : MinskyConfig → Prop := fun cfg =>
    cfg.1 = 1 ∨ ∃ q, P[q]? = some .halt ∧ cfg.1 = cm2Slot q
  have hhalt2_iff : (∃ k b, detSteps (cm2Step P2) k (enc ⟨(0, 0, 0, 0), hP.1⟩) b ∧ b.1 = 1) ↔
      (∃ k b, detSteps (cm2Step P2) k (enc ⟨(0, 0, 0, 0), hP.1⟩) b ∧ isHalt2 b) := by
    constructor
    · rintro ⟨k, b, hk, hb⟩; exact ⟨k, b, hk, .inl hb⟩
    · rintro ⟨k, b, hk, h1 | ⟨q, hPq, hqb⟩⟩
      · exact ⟨k, b, hk, h1⟩
      · have hq : q < P.length := by
          by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hPq; cases hPq
        have hget := compileCM3toCM2_getElem_slot P hq (j := 0) (by omega)
        rw [List.getElem?_eq_getElem hq, Option.some.injEq] at hPq
        simp only [hPq, cm2InstrBlock, add_zero] at hget
        have hstep : cm2Step P2 b = some (1, b.2.1, b.2.2) ∨
            ∃ v, b.2.2 = v + 1 ∧ cm2Step P2 b = some (1, b.2.1, v) := by
          unfold cm2Step; rw [hqb, hget]
          cases hb2 : b.2.2 with
          | zero => left; rfl
          | succ v => right; exact ⟨v, rfl, rfl⟩
        rcases hstep with hs | ⟨v, _, hs⟩
        · exact ⟨k + 1, (1, b.2.1, b.2.2), detSteps_add hk ⟨_, hs, rfl⟩, rfl⟩
        · exact ⟨k + 1, (1, b.2.1, v), detSteps_add hk ⟨_, hs, rfl⟩, rfl⟩
  rw [hhalt2_iff]
  refine det_sim_halts_iff f (cm2Step P2) enc isHalt2 ?_ ?_ ⟨(0, 0, 0, 0), hP.1⟩
  · intro ⟨cfg, hq⟩ hnone
    have hs := (hf_eq_none ⟨cfg, hq⟩).mp hnone
    right
    refine ⟨cfg.1, ?_, rfl⟩
    rw [cm3Step_eq, List.getElem?_eq_getElem hq] at hs
    cases hins : P[cfg.1] with
    | halt => rw [List.getElem?_eq_getElem hq, hins]
    | inc _ _ => rw [hins] at hs; cases hs
    | branch c _ _ => rw [hins] at hs; dsimp only at hs; split at hs <;> cases hs
  · intro ⟨⟨q, c0, c1, c2⟩, hq⟩ ⟨⟨q', c0', c1', c2'⟩, hq'⟩ hfa
    have hstep : cm3Step P (q, c0, c1, c2) = some (q', c0', c1', c2') :=
      (hf_eq_some ⟨(q, c0, c1, c2), hq⟩ ⟨(q', c0', c1', c2'), hq'⟩).mp hfa
    have hno_halt_of_range : ∀ {cfg : MinskyConfig},
        cm2Slot q ≤ cfg.1 → cfg.1 < cm2Slot q + 24 → P[q] ≠ .halt → ¬ isHalt2 cfg := by
      intro cfg hlo hhi hne hH
      rcases hH with h1 | ⟨q0, hPq0, hq0⟩
      · unfold cm2Slot at hlo; omega
      · have hqeq : q0 = q := by unfold cm2Slot at hlo hhi hq0; omega
        subst hqeq
        rw [List.getElem?_eq_getElem hq, Option.some.injEq] at hPq0
        exact hne hPq0
    rw [cm3Step_eq] at hstep
    rw [List.getElem?_eq_getElem hq] at hstep
    cases hins : P[q] with
    | halt => rw [hins] at hstep; cases hstep
    | inc c next =>
      rw [hins] at hstep
      have hne_halt : P[q] ≠ .halt := by rw [hins]; intro h; cases h
      set p := cm3Prime c
      have hp : p = 2 ∨ p = 3 ∨ p = 5 := by fin_cases c <;> simp [p, cm3Prime]
      have hslot_get : ∀ j (hj : j < 24), P2[cm2Slot q + j]? =
          some ((cm2InstrBlock q (.inc c next))[j]'(by rw [cm2InstrBlock_length]; exact hj)) :=
        fun j hj => by simpa [hins] using compileCM3toCM2_getElem_slot P hq hj
      have hm_branch : P2[cm2Slot q]? = some (.branch false (cm2Slot q + 1) (cm2Slot q + 7)) := by
        simpa [cm2InstrBlock] using hslot_get 0 (by omega)
      have hm_chain : ∀ i < p, P2[cm2Slot q + 1 + i]? =
          some (.inc true (if i + 1 < p then cm2Slot q + 2 + i else cm2Slot q)) := by
        intro i hi
        have hlt24 : 1 + i < 24 := by omega
        have h := hslot_get (1 + i) hlt24
        have hi6 : i < 6 := by omega
        have h1 : cm2Slot q + (1 + i) = cm2Slot q + 1 + i := by omega
        rw [h1] at h
        rw [h]; congr 1
        unfold cm2InstrBlock
        rw [List.getElem_append_left (by simp; omega)]
        rw [List.getElem_append_left (by simp; omega)]
        rw [List.getElem_append_right (by simp)]
        simp only [List.length_singleton, Nat.add_sub_cancel_left, List.getElem_map,
          List.getElem_range]
        split_ifs with h1' h2' <;> first | rfl | omega
      have hcopy0 : P2[cm2Slot q + 7]? = some (.branch true (cm2Slot q + 8) (cm2Slot next)) :=
        hslot_get 7 (by omega)
      have hcopy1 : P2[cm2Slot q + 8]? = some (.inc false (cm2Slot q + 7)) :=
        hslot_get 8 (by omega)
      obtain ⟨m1, hm1p, hm1, hno1⟩ := cm2_mul_loop P2 (cm2Slot q) p hp hm_branch hm_chain
        (cm3Encode c0 c1 c2) 0
      obtain ⟨m2, hm2p, hm2, hno2⟩ :=
        cm2_copy_loop P2 (cm2Slot q + 7) (cm2Slot q + 8) (cm2Slot next)
          (fun x => cm2Slot q ≤ x ∧ x < cm2Slot q + 24) hcopy0 hcopy1 ⟨by omega, by omega⟩
          ⟨by omega, by omega⟩ (p * cm3Encode c0 c1 c2) 0
      have htarget :
          enc ⟨(q', c0', c1', c2'), hq'⟩ = (cm2Slot next, p * cm3Encode c0 c1 c2, 0) := by
        have hmul := cm3Encode_mul_prime c0 c1 c2 c
        rcases c with ⟨_ | _ | _ | _, hc⟩
        · have hc0 : (⟨0, hc⟩ : Fin 3) = 0 := rfl
          simp only [hc0, cm3Set_zero, cm3Get_zero, Option.some.injEq, Prod.mk.injEq] at hstep
          rcases hstep with ⟨rfl, rfl, rfl, rfl⟩; simp only [enc, p] at hmul ⊢; rw [hmul]
        · have hc1 : (⟨1, hc⟩ : Fin 3) = 1 := rfl
          simp only [hc1, cm3Set_one, cm3Get_one, Option.some.injEq, Prod.mk.injEq] at hstep
          rcases hstep with ⟨rfl, rfl, rfl, rfl⟩; simp only [enc, p] at hmul ⊢; rw [hmul]
        · have hc2 : (⟨2, hc⟩ : Fin 3) = 2 := rfl
          simp only [hc2, cm3Set_two, cm3Get_two, Option.some.injEq, Prod.mk.injEq] at hstep
          rcases hstep with ⟨rfl, rfl, rfl, rfl⟩; simp only [enc, p] at hmul ⊢; rw [hmul]
        · omega
      have hm1' : detSteps (cm2Step P2) m1 (cm2Slot q, cm3Encode c0 c1 c2, 0)
          (cm2Slot q + 7, 0, p * cm3Encode c0 c1 c2) := by simpa [zero_add] using hm1
      have hm2' : detSteps (cm2Step P2) m2 (cm2Slot q + 7, 0, p * cm3Encode c0 c1 c2)
          (cm2Slot next, p * cm3Encode c0 c1 c2, 0) := by simpa [zero_add] using hm2
      refine ⟨m1 + m2, by omega, htarget.symm ▸ detSteps_add hm1' hm2', fun j hj cfg hst => ?_⟩
      have hrange := detSteps_add_inv hm1' hm2' hno1 hno2 j hj cfg hst
      exact hno_halt_of_range hrange.1 hrange.2 hne_halt
    | branch c onDec onZero =>
      rw [hins] at hstep
      have hne_halt : P[q] ≠ .halt := by rw [hins]; intro h; cases h
      set p := cm3Prime c
      have hp : p = 2 ∨ p = 3 ∨ p = 5 := by fin_cases c <;> simp [p, cm3Prime]
      have hslot_get : ∀ j (hj : j < 24), P2[cm2Slot q + j]? =
          some ((cm2InstrBlock q (.branch c onDec onZero))[j]'(by
            rw [cm2InstrBlock_length]; exact hj)) :=
        fun j hj => by simpa [hins] using compileCM3toCM2_getElem_slot P hq hj
      have hdiv0 : P2[cm2Slot q]? = some (.branch false (cm2Slot q + 1) (cm2Slot q + 6)) := by
        simpa [cm2InstrBlock] using hslot_get 0 (by omega)
      have hdiv_steps : ∀ r, 1 ≤ r → r < p →
          P2[cm2Slot q + r]? = some (.branch false
            (if r + 1 < p then cm2Slot q + r + 1 else cm2Slot q + 5) (cm2Slot q + 10 + r)) := by
        intro r hr1 hrp
        have h := hslot_get r (by omega)
        rw [h]; congr 1
        unfold cm2InstrBlock
        have hr5 : r < 5 := by omega
        simp only [List.append_assoc]
        rw [List.getElem_append_right (by simp; omega)]
        simp only [List.length_singleton]
        rw [List.getElem_append_left (by simp; omega)]
        simp only [List.getElem_map, List.getElem_range]
        have hrsub : r - 1 + 1 = r := by omega
        simp only [hrsub]
        split_ifs with h1' h2' <;> first | rfl | omega
      have hinc1 : P2[cm2Slot q + 5]? = some (.inc true (cm2Slot q)) :=
        hslot_get 5 (by omega)
      have hcopy0 : P2[cm2Slot q + 6]? = some (.branch true (cm2Slot q + 7) (cm2Slot onDec)) :=
        hslot_get 6 (by omega)
      have hcopy1 : P2[cm2Slot q + 7]? = some (.inc false (cm2Slot q + 6)) :=
        hslot_get 7 (by omega)
      have hrest0 : P2[cm2Slot q + 8]? = some (.branch true (cm2Slot q + 16) (cm2Slot onZero)) :=
        hslot_get 8 (by omega)
      have hadd_rem : ∀ r, 1 ≤ r → r ≤ 4 →
          P2[cm2Slot q + 10 + r]? = some (.inc false
            (if r = 1 then cm2Slot q + 8 else cm2Slot q + 10 + (r - 1))) := by
        intro r hr1 hr4
        have h := hslot_get (10 + r) (by omega)
        have heq : cm2Slot q + (10 + r) = cm2Slot q + 10 + r := by omega
        rw [heq] at h
        rw [h]; congr 1; unfold cm2InstrBlock
        simp only [List.append_assoc]
        rw [List.getElem_append_right (by simp; omega)]
        rw [List.getElem_append_right (by simp; omega)]
        rw [List.getElem_append_right (by simp; omega)]
        rw [List.getElem_append_left (by simp; omega)]
        simp only [List.length_cons, List.length_nil, List.length_map, List.length_range,
          List.getElem_map, List.getElem_range]
        have hidx : 10 + r - 1 - 4 - 6 = r - 1 := by omega
        have hidx1 : r - 1 + 1 = r := by omega
        simp only [hidx, hidx1]
        split_ifs <;> rfl
      have hrest_chain : ∀ i < p, P2[cm2Slot q + 16 + i]? =
          some (.inc false (if i + 1 < p then cm2Slot q + 17 + i else cm2Slot q + 8)) := by
        intro i hi
        have h := hslot_get (16 + i) (by omega)
        have heq : cm2Slot q + (16 + i) = cm2Slot q + 16 + i := by omega
        rw [heq] at h
        rw [h]; congr 1; unfold cm2InstrBlock
        simp only [List.append_assoc]
        rw [List.getElem_append_right (by simp; omega)]
        rw [List.getElem_append_right (by simp; omega)]
        rw [List.getElem_append_right (by simp; omega)]
        rw [List.getElem_append_right (by simp; omega)]
        rw [List.getElem_append_right (by simp; omega)]
        rw [List.getElem_append_left (by simp; omega)]
        simp only [List.length_cons, List.length_nil, List.length_map, List.length_range,
          List.getElem_map, List.getElem_range]
        have hidx : 16 + i - 1 - 4 - 6 - 4 - 1 = i := by omega
        simp only [hidx]
        split_ifs with h1' h2' <;> first | rfl | omega
      dsimp only at hstep
      split at hstep
      · rename_i hget
        simp only [Option.some.injEq, Prod.mk.injEq] at hstep
        rcases hstep with ⟨rfl, rfl, rfl, rfl⟩
        have hndvd : ¬ p ∣ cm3Encode c0 c1 c2 := by
          rw [dvd_cm3Encode_iff c0 c1 c2 c]
          rcases c with ⟨_ | _ | _ | _, hc⟩
          · have hc0 : (⟨0, hc⟩ : Fin 3) = 0 := rfl
            simp only [hc0, cm3Get_zero] at hget; omega
          · have hc1 : (⟨1, hc⟩ : Fin 3) = 1 := rfl
            simp only [hc1, cm3Get_one] at hget; omega
          · have hc2 : (⟨2, hc⟩ : Fin 3) = 2 := rfl
            simp only [hc2, cm3Get_two] at hget; omega
          · omega
        set N := cm3Encode c0 c1 c2
        set qv := N / p
        set rv := N % p
        have hppos : 0 < p := by omega
        have hrv_lt : rv < p := Nat.mod_lt N hppos
        have hrv_ne : rv ≠ 0 := fun hz => hndvd (Nat.dvd_of_mod_eq_zero hz)
        have hN_eq : p * qv + rv = N := Nat.div_add_mod N p
        obtain ⟨m1, hm1p, hm1, hno1⟩ :=
          cm2_div_loop P2 (cm2Slot q) p hp hdiv0 hdiv_steps hinc1 qv rv 0 hrv_lt
        simp only [hrv_ne, ite_false, zero_add, hN_eq] at hm1 hno1
        obtain ⟨m2, hm2p, hm2, hno2⟩ :=
          cm2_add_rem P2 (cm2Slot q) hadd_rem rv (by omega) (by omega) 0 qv
        simp only [zero_add] at hm2 hno2
        obtain ⟨m3, hm3p, hm3, hno3⟩ :=
          cm2_restore_mul P2 (cm2Slot q) p (cm2Slot onZero) hp hrest0 hrest_chain qv rv
        have hN_eq' : rv + p * qv = N := by omega
        rw [hN_eq'] at hm3
        refine ⟨m1 + m2 + m3, by omega,
          detSteps_add (detSteps_add hm1 hm2) hm3, fun j hj cfg hst => ?_⟩
        have hinv12 := detSteps_add_inv hm1 hm2 hno1 hno2
        have hrange := detSteps_add_inv (detSteps_add hm1 hm2) hm3 hinv12 hno3 j hj cfg hst
        exact hno_halt_of_range hrange.1 hrange.2 hne_halt
      · rename_i v hget
        have hmul_eq : cm3Encode c0 c1 c2 = p * cm3Encode c0' c1' c2' ∧ q' = onDec := by
          rcases c with ⟨_ | _ | _ | _, hc⟩
          · have hc0 : (⟨0, hc⟩ : Fin 3) = 0 := rfl
            simp only [hc0, cm3Get_zero] at hget
            simp only [hc0, cm3Set_zero, Option.some.injEq, Prod.mk.injEq] at hstep
            rcases hstep with ⟨rfl, rfl, rfl, rfl⟩
            have h := cm3Encode_mul_prime v c1 c2 0
            exact ⟨by simpa [p, hget] using h, rfl⟩
          · have hc1 : (⟨1, hc⟩ : Fin 3) = 1 := rfl
            simp only [hc1, cm3Get_one] at hget
            simp only [hc1, cm3Set_one, Option.some.injEq, Prod.mk.injEq] at hstep
            rcases hstep with ⟨rfl, rfl, rfl, rfl⟩
            have h := cm3Encode_mul_prime c0 v c2 1
            exact ⟨by simpa [p, hget] using h, rfl⟩
          · have hc2 : (⟨2, hc⟩ : Fin 3) = 2 := rfl
            simp only [hc2, cm3Get_two] at hget
            simp only [hc2, cm3Set_two, Option.some.injEq, Prod.mk.injEq] at hstep
            rcases hstep with ⟨rfl, rfl, rfl, rfl⟩
            have h := cm3Encode_mul_prime c0 c1 v 2
            exact ⟨by simpa [p, hget] using h, rfl⟩
          · omega
        rcases hmul_eq with ⟨hN_eq, rfl⟩
        obtain ⟨m1, hm1p, hm1, hno1⟩ :=
          cm2_div_loop P2 (cm2Slot q) p hp hdiv0 hdiv_steps hinc1 (cm3Encode c0' c1' c2') 0 0
            (by omega)
        simp only [add_zero, ite_true, zero_add, ← hN_eq] at hm1 hno1
        obtain ⟨m2, hm2p, hm2, hno2⟩ :=
          cm2_copy_loop P2 (cm2Slot q + 6) (cm2Slot q + 7) (cm2Slot q')
            (fun x => cm2Slot q ≤ x ∧ x < cm2Slot q + 24) hcopy0 hcopy1 ⟨by omega, by omega⟩
            ⟨by omega, by omega⟩ (cm3Encode c0' c1' c2') 0
        simp only [zero_add] at hm2 hno2
        refine ⟨m1 + m2, by omega, detSteps_add hm1 hm2, fun j hj cfg hst => ?_⟩
        have hrange := detSteps_add_inv hm1 hm2 hno1 hno2 j hj cfg hst
        exact hno_halt_of_range hrange.1 hrange.2 hne_halt

/-! ### Primitive recursiveness of `cm3ToMinsky` -/

private def cm2InstrEquiv : CM2Instr ≃ Unit ⊕ (Bool × ℕ) ⊕ (Bool × ℕ × ℕ) where
  toFun
    | .halt => .inl ()
    | .inc c next => .inr (.inl (c, next))
    | .branch c onDec onZero => .inr (.inr (c, onDec, onZero))
  invFun
    | .inl () => .halt
    | .inr (.inl (c, next)) => .inc c next
    | .inr (.inr (c, onDec, onZero)) => .branch c onDec onZero
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨⟩ | ⟨c, next⟩ | ⟨c, d, z⟩ <;> rfl

private instance instPrimcodableCM2Instr : Primcodable CM2Instr :=
  Primcodable.ofEquiv _ cm2InstrEquiv

private lemma primrec_cm2Slot {α : Type*} [Primcodable α] {fq : α → ℕ} (hq : Primrec fq) :
    Primrec fun a => cm2Slot (fq a) :=
  Primrec.nat_add.comp (Primrec.const 2) (Primrec.nat_mul.comp (Primrec.const 24) hq)

private lemma primrec_cm2Inc {α : Type*} [Primcodable α] {fc : α → Bool} {fn : α → ℕ}
    (hc : Primrec fc) (hn : Primrec fn) : Primrec fun a => CM2Instr.inc (fc a) (fn a) :=
  (Primrec.of_equiv_symm (e := cm2InstrEquiv)).comp
    (Primrec.sumInr.comp (Primrec.sumInl.comp (Primrec.pair hc hn)))

private lemma primrec_cm2Branch {α : Type*} [Primcodable α] {fc : α → Bool} {fd fz : α → ℕ}
    (hc : Primrec fc) (hd : Primrec fd) (hz : Primrec fz) :
    Primrec fun a => CM2Instr.branch (fc a) (fd a) (fz a) :=
  (Primrec.of_equiv_symm (e := cm2InstrEquiv)).comp
    (Primrec.sumInr.comp (Primrec.sumInr.comp (Primrec.pair hc (Primrec.pair hd hz))))

private lemma primrec_cm2InstrBlock : Primrec₂ cm2InstrBlock := by
  have hpad : ∀ {α : Type} [Primcodable α] {fl : α → List CM2Instr}, Primrec fl →
      Primrec fun a => fl a ++ List.replicate (24 - (fl a).length) CM2Instr.halt := fun hl =>
    Primrec.list_append.comp hl
      (Primrec.list_replicate.comp (Primrec.nat_sub.comp (Primrec.const 24)
        (Primrec.list_length.comp hl)) (Primrec.const CM2Instr.halt))
  have hprime : Primrec cm3Prime := Primrec.dom_finite cm3Prime
  have hInc : Primrec fun p : ℕ × (Fin 3 × ℕ) => cm2InstrBlock p.1 (.inc p.2.1 p.2.2) := by
    let P := ℕ × (Fin 3 × ℕ)
    have hb := primrec_cm2Slot (fq := fun p : P => p.1) Primrec.fst
    have hp : Primrec fun p : P => cm3Prime p.2.1 := hprime.comp (Primrec.fst.comp Primrec.snd)
    have htgt : Primrec fun p : P => cm2Slot p.2.2 :=
      primrec_cm2Slot (Primrec.snd.comp (Primrec.snd : Primrec (Prod.snd : P → Fin 3 × ℕ)))
    have hchain : Primrec fun p : P =>
        (List.range 6).map fun i =>
          if i + 1 < cm3Prime p.2.1 then CM2Instr.inc true (cm2Slot p.1 + 2 + i)
          else if i + 1 = cm3Prime p.2.1 then CM2Instr.inc true (cm2Slot p.1)
          else CM2Instr.halt := by
      refine Primrec.list_map (Primrec.const (List.range 6)) ?_
      have hi1 := Primrec.succ.comp (Primrec.snd : Primrec (Prod.snd : P × ℕ → ℕ))
      have hp' := hp.comp (Primrec.fst : Primrec (Prod.fst : P × ℕ → P))
      have hb' := hb.comp (Primrec.fst : Primrec (Prod.fst : P × ℕ → P))
      exact (Primrec.ite (Primrec.nat_lt.comp hi1 hp')
        (primrec_cm2Inc (Primrec.const true)
          (Primrec.nat_add.comp (Primrec.nat_add.comp hb' (Primrec.const 2)) Primrec.snd))
        (Primrec.ite (Primrec.eq.comp hi1 hp')
          (primrec_cm2Inc (Primrec.const true) hb') (Primrec.const .halt))).to₂
    have hhead : Primrec fun p : P =>
        [CM2Instr.branch false (cm2Slot p.1 + 1) (cm2Slot p.1 + 7)] :=
      Primrec.list_cons.comp
        (primrec_cm2Branch (Primrec.const false) (Primrec.nat_add.comp hb (Primrec.const 1))
          (Primrec.nat_add.comp hb (Primrec.const 7)))
        (Primrec.const [])
    have htail : Primrec fun p : P =>
        [CM2Instr.branch true (cm2Slot p.1 + 8) (cm2Slot p.2.2),
         CM2Instr.inc false (cm2Slot p.1 + 7)] :=
      Primrec.list_cons.comp
        (primrec_cm2Branch (Primrec.const true) (Primrec.nat_add.comp hb (Primrec.const 8)) htgt)
        (Primrec.list_cons.comp
          (primrec_cm2Inc (Primrec.const false) (Primrec.nat_add.comp hb (Primrec.const 7)))
          (Primrec.const []))
    exact hpad (Primrec.list_append.comp (Primrec.list_append.comp hhead hchain) htail)
  have hBr : Primrec fun p : ℕ × (Fin 3 × ℕ × ℕ) =>
      cm2InstrBlock p.1 (.branch p.2.1 p.2.2.1 p.2.2.2) := by
    let P := ℕ × (Fin 3 × ℕ × ℕ)
    have hb := primrec_cm2Slot (fq := fun p : P => p.1) Primrec.fst
    have hp : Primrec fun p : P => cm3Prime p.2.1 := hprime.comp (Primrec.fst.comp Primrec.snd)
    have htDec : Primrec fun p : P => cm2Slot p.2.2.1 :=
      primrec_cm2Slot (Primrec.fst.comp (Primrec.snd.comp
        (Primrec.snd : Primrec (Prod.snd : P → Fin 3 × ℕ × ℕ))))
    have htZero : Primrec fun p : P => cm2Slot p.2.2.2 :=
      primrec_cm2Slot (Primrec.snd.comp (Primrec.snd.comp
        (Primrec.snd : Primrec (Prod.snd : P → Fin 3 × ℕ × ℕ))))
    have hdivSteps : Primrec fun p : P =>
        (List.range 4).map fun idx =>
          let r := idx + 1
          if r + 1 < cm3Prime p.2.1 then
            CM2Instr.branch false (cm2Slot p.1 + r + 1) (cm2Slot p.1 + 10 + r)
          else if r + 1 = cm3Prime p.2.1 then
            CM2Instr.branch false (cm2Slot p.1 + 5) (cm2Slot p.1 + 10 + r)
          else CM2Instr.halt := by
      refine Primrec.list_map (Primrec.const (List.range 4)) ?_
      have hr := Primrec.succ.comp (Primrec.snd : Primrec (Prod.snd : P × ℕ → ℕ))
      have hr1 := Primrec.succ.comp hr
      have hp' := hp.comp (Primrec.fst : Primrec (Prod.fst : P × ℕ → P))
      have hb' := hb.comp (Primrec.fst : Primrec (Prod.fst : P × ℕ → P))
      have hrem := Primrec.nat_add.comp (Primrec.nat_add.comp hb' (Primrec.const 10)) hr
      exact (Primrec.ite (Primrec.nat_lt.comp hr1 hp')
        (primrec_cm2Branch (Primrec.const false)
          (Primrec.nat_add.comp (Primrec.nat_add.comp hb' hr) (Primrec.const 1)) hrem)
        (Primrec.ite (Primrec.eq.comp hr1 hp')
          (primrec_cm2Branch (Primrec.const false)
            (Primrec.nat_add.comp hb' (Primrec.const 5)) hrem)
          (Primrec.const .halt))).to₂
    have haddRem : Primrec fun p : P =>
        (List.range 4).map fun idx =>
          if idx + 1 = 1 then CM2Instr.inc false (cm2Slot p.1 + 8)
          else CM2Instr.inc false (cm2Slot p.1 + 10 + idx) := by
      refine Primrec.list_map (Primrec.const (List.range 4)) ?_
      have hb' := hb.comp (Primrec.fst : Primrec (Prod.fst : P × ℕ → P))
      exact (Primrec.ite (Primrec.eq.comp (Primrec.succ.comp Primrec.snd) (Primrec.const 1))
        (primrec_cm2Inc (Primrec.const false) (Primrec.nat_add.comp hb' (Primrec.const 8)))
        (primrec_cm2Inc (Primrec.const false)
          (Primrec.nat_add.comp (Primrec.nat_add.comp hb' (Primrec.const 10)) Primrec.snd))).to₂
    have hmulRest : Primrec fun p : P =>
        (List.range 5).map fun idx =>
          if idx + 1 < cm3Prime p.2.1 then CM2Instr.inc false (cm2Slot p.1 + 17 + idx)
          else if idx + 1 = cm3Prime p.2.1 then CM2Instr.inc false (cm2Slot p.1 + 8)
          else CM2Instr.halt := by
      refine Primrec.list_map (Primrec.const (List.range 5)) ?_
      have hi1 := Primrec.succ.comp (Primrec.snd : Primrec (Prod.snd : P × ℕ → ℕ))
      have hp' := hp.comp (Primrec.fst : Primrec (Prod.fst : P × ℕ → P))
      have hb' := hb.comp (Primrec.fst : Primrec (Prod.fst : P × ℕ → P))
      exact (Primrec.ite (Primrec.nat_lt.comp hi1 hp')
        (primrec_cm2Inc (Primrec.const false)
          (Primrec.nat_add.comp (Primrec.nat_add.comp hb' (Primrec.const 17)) Primrec.snd))
        (Primrec.ite (Primrec.eq.comp hi1 hp')
          (primrec_cm2Inc (Primrec.const false) (Primrec.nat_add.comp hb' (Primrec.const 8)))
          (Primrec.const .halt))).to₂
    have h0 := Primrec.list_cons.comp
      (primrec_cm2Branch (Primrec.const false) (Primrec.nat_add.comp hb (Primrec.const 1))
        (Primrec.nat_add.comp hb (Primrec.const 6)))
      (Primrec.const [])
    have hmid :=
      Primrec.list_cons.comp (primrec_cm2Inc (Primrec.const true) hb)
        (Primrec.list_cons.comp
          (primrec_cm2Branch (Primrec.const true) (Primrec.nat_add.comp hb (Primrec.const 7)) htDec)
          (Primrec.list_cons.comp
            (primrec_cm2Inc (Primrec.const false) (Primrec.nat_add.comp hb (Primrec.const 6)))
            (Primrec.list_cons.comp
              (primrec_cm2Branch (Primrec.const true)
                (Primrec.nat_add.comp hb (Primrec.const 16)) htZero)
              (Primrec.const [.halt, .halt]))))
    have hbody := Primrec.list_append.comp
      (Primrec.list_append.comp
        (Primrec.list_append.comp
          (Primrec.list_append.comp (Primrec.list_append.comp h0 hdivSteps) hmid)
          haddRem)
        (Primrec.const [.halt]))
      hmulRest
    exact hpad hbody
  exact (CM3Instr.primrec_casesOn (f := fun p : ℕ × CM3Instr => p.2) Primrec.snd
    (Primrec.const (cm2InstrBlock 0 CM3Instr.halt))
    (hInc.comp (Primrec.pair (Primrec.fst.comp Primrec.fst) Primrec.snd)).to₂
    (hBr.comp (Primrec.pair (Primrec.fst.comp Primrec.fst) Primrec.snd)).to₂).of_eq fun p => by
      cases p.2 <;> rfl

/-- `cm3ToMinsky` is primitive recursive. -/
theorem primrec_cm3ToMinsky : Primrec cm3ToMinsky := by
  have hcomp : Primrec compileCM3toCM2 := by
    refine Primrec.list_append.comp
      (Primrec.const [CM2Instr.inc false (cm2Slot 0), CM2Instr.halt]) ?_
    refine Primrec.list_flatMap (Primrec.list_range.comp Primrec.list_length) ?_
    have hins := Primrec.option_getD.comp
      (Primrec.list_getElem?.comp Primrec.fst Primrec.snd) (Primrec.const CM3Instr.halt)
    exact (primrec_cm2InstrBlock.comp Primrec.snd hins).to₂
  have hmkTrans : Primrec fun p : ℕ × CM2Instr =>
      match p.2 with
      | .halt => ([] : List MinskyTrans)
      | .inc c next => [⟨p.1, .inc c, next⟩]
      | .branch c onDec onZero => [⟨p.1, .dec c, onDec⟩, ⟨p.1, .zero c, onZero⟩] := by
    have h1 : Primrec fun p : ℕ × (Bool × ℕ) => [MinskyTrans.mk p.1 (.inc p.2.1) p.2.2] :=
      Primrec.list_cons.comp
        (MinskyTrans.primrec_mk Primrec.fst (MinskyOp.primrec_inc (Primrec.fst.comp Primrec.snd))
          (Primrec.snd.comp Primrec.snd))
        (Primrec.const [])
    have h2 : Primrec fun p : ℕ × (Bool × ℕ × ℕ) =>
        [MinskyTrans.mk p.1 (.dec p.2.1) p.2.2.1, MinskyTrans.mk p.1 (.zero p.2.1) p.2.2.2] :=
      Primrec.list_cons.comp
        (MinskyTrans.primrec_mk Primrec.fst (MinskyOp.primrec_dec (Primrec.fst.comp Primrec.snd))
          (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
        (Primrec.list_cons.comp
          (MinskyTrans.primrec_mk Primrec.fst (MinskyOp.primrec_zero (Primrec.fst.comp Primrec.snd))
            (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
          (Primrec.const []))
    have hright : Primrec₂ fun (p : ℕ × (Unit ⊕ (Bool × ℕ) ⊕ (Bool × ℕ × ℕ)))
        (r : (Bool × ℕ) ⊕ (Bool × ℕ × ℕ)) =>
        Sum.casesOn (motive := fun _ => List MinskyTrans) r
          (fun x => [MinskyTrans.mk p.1 (.inc x.1) x.2])
          (fun y => [MinskyTrans.mk p.1 (.dec y.1) y.2.1,
            MinskyTrans.mk p.1 (.zero y.1) y.2.2]) := by
      change Primrec fun q : (ℕ × (Unit ⊕ (Bool × ℕ) ⊕ (Bool × ℕ × ℕ))) ×
          ((Bool × ℕ) ⊕ (Bool × ℕ × ℕ)) =>
        Sum.casesOn (motive := fun _ => List MinskyTrans) q.2
          (fun x => [MinskyTrans.mk q.1.1 (.inc x.1) x.2])
          (fun y => [MinskyTrans.mk q.1.1 (.dec y.1) y.2.1,
            MinskyTrans.mk q.1.1 (.zero y.1) y.2.2])
      exact Primrec.sumCasesOn Primrec.snd
        (h1.comp (Primrec.pair (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)).to₂
        (h2.comp (Primrec.pair (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)).to₂
    have hsum : Primrec fun p : ℕ × (Unit ⊕ (Bool × ℕ) ⊕ (Bool × ℕ × ℕ)) =>
        match cm2InstrEquiv.symm p.2 with
        | .halt => ([] : List MinskyTrans)
        | .inc c next => [⟨p.1, .inc c, next⟩]
        | .branch c onDec onZero => [⟨p.1, .dec c, onDec⟩, ⟨p.1, .zero c, onZero⟩] := by
      refine (Primrec.sumCasesOn
        (f := fun p : ℕ × (Unit ⊕ (Bool × ℕ) ⊕ (Bool × ℕ × ℕ)) => p.2)
        Primrec.snd (Primrec.const []).to₂ hright).of_eq fun p => ?_
      rcases p with ⟨q, ⟨⟩ | ⟨c, n⟩ | ⟨c, d, z⟩⟩ <;> rfl
    exact (hsum.comp (Primrec.pair Primrec.fst
      ((Primrec.of_equiv (e := cm2InstrEquiv)).comp Primrec.snd))).of_eq fun p => by
        cases p.2 <;> rfl
  have htoM : Primrec cm2ProgToMinsky := by
    have htrans : Primrec fun P : CM2Prog => (cm2ProgToMinsky P).trans := by
      refine Primrec.list_flatMap (Primrec.list_range.comp Primrec.list_length) ?_
      have hins := Primrec.option_getD.comp
        (Primrec.list_getElem?.comp Primrec.fst Primrec.snd) (Primrec.const CM2Instr.halt)
      exact (hmkTrans.comp (Primrec.pair Primrec.snd hins)).to₂
    exact MinskyMachine.primrec_mk Primrec.list_length (Primrec.const 0) (Primrec.const 1) htrans
  exact htoM.comp hcomp

end Papers.arxiv_2307_04499
