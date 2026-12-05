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
public import Mathlib.Computability.RE
import Papers.arxiv_2307_04499.MinskyCompile
import CslibFrontier.Computability.Machines.Turing.SingleTape.TM0Universal
import CslibFrontier.Computability.Machines.Turing.SingleTape.TM0Restrict
import Mathlib.Computability.Halting
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Undecidability of the Halting Problem for 2-Counter Minsky Machines

This module compiles the universal finite-state Post–Turing machine `Turing.TM0.Universal.M₀'`
and its input tape `Turing.TM0.Universal.input n` into a 3-counter machine (`CM3Prog`) by
base-`|Γ|` encoding of the left and right half-tapes into counters `0` and `1` (using counter `2`
as scratch), then applies `cm3ToMinsky` from `MinskyCompile` to obtain a valid 2-counter
`MinskyMachine`. Combining this primitive-recursive reduction with `ComputablePred.halting_problem`
establishes the undecidability of `MinskyMachine.Halts` and any predicate agreeing with it on valid
machines.

## Main results

* `Papers.arxiv_2307_04499.not_computablePred_of_valid_minsky_reduction`: any predicate agreeing
  with `MinskyMachine.Halts` on valid machines via a primitive-recursive reduction is undecidable.
* `Papers.arxiv_2307_04499.not_computablePred_minsky_halts`: the halting problem for 2-counter
  Minsky machines is undecidable.
-/

public section

namespace Papers.arxiv_2307_04499

open Turing Turing.TM0 Turing.TM0.Universal Turing.PartrecToTM2

/-! ### Universal `TM0` alphabet and state encodings -/

private abbrev ΓU := TM2to1.Γ' PartrecToTM2.K' (fun _ => PartrecToTM2.Γ')

private noncomputable abbrev SU :=
  (Turing.TM0.Universal.S₀ : Set (TM1to0.Λ' Turing.TM0.Universal.M₁))

private lemma exists_symBase :
    ∃ b : ℕ, ∃ _ : 2 ≤ b, ∃ e : ΓU ≃ Fin b, e default = ⟨0, by omega⟩ := by
  classical
  have hlt : 1 < Fintype.card ΓU := by
    refine Fintype.one_lt_card_iff.mpr ⟨(false, fun _ => none), (true, fun _ => none), ?_⟩
    intro h
    have := congrArg Prod.fst h
    simp at this
  have h2 : 2 ≤ Fintype.card ΓU := by omega
  let e0 := Fintype.equivFin ΓU
  let e : ΓU ≃ Fin (Fintype.card ΓU) := e0.trans (Equiv.swap (e0 default) ⟨0, by omega⟩)
  refine ⟨Fintype.card ΓU, h2, e, ?_⟩
  change Equiv.swap (e0 default) ⟨0, by omega⟩ (e0 default) = ⟨0, by omega⟩
  exact Equiv.swap_apply_left _ _

private lemma exists_stateCard : ∃ s : ℕ, 0 < s ∧ Nonempty (SU ≃ Fin s) := by
  classical
  exact ⟨Fintype.card SU, Fintype.card_pos, ⟨Fintype.equivFin SU⟩⟩

private noncomputable def symBase : ℕ := Classical.choose exists_symBase

private lemma two_le_symBase : 2 ≤ symBase :=
  Classical.choose (Classical.choose_spec exists_symBase)

private lemma zero_lt_symBase : 0 < symBase := by have := two_le_symBase; omega

private noncomputable def eΓ : ΓU ≃ Fin symBase :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec exists_symBase))

private lemma eΓ_default : eΓ default = ⟨0, zero_lt_symBase⟩ :=
  Classical.choose_spec (Classical.choose_spec (Classical.choose_spec exists_symBase))

private noncomputable def stateCard : ℕ := Classical.choose exists_stateCard

private lemma zero_lt_stateCard : 0 < stateCard := (Classical.choose_spec exists_stateCard).1

private noncomputable def eS : SU ≃ Fin stateCard :=
  Classical.choice (Classical.choose_spec exists_stateCard).2

private noncomputable def encSym (a : ΓU) : ℕ := (eΓ a).val
private noncomputable def encState (q : SU) : ℕ := (eS q).val

private lemma encSym_lt (a : ΓU) : encSym a < symBase := (eΓ a).isLt
private lemma encState_lt (q : SU) : encState q < stateCard := (eS q).isLt

private lemma encSym_default : encSym default = 0 := by
  unfold encSym; rw [eΓ_default]

private lemma eΓ_symm_encSym (a : ΓU) : eΓ.symm ⟨encSym a, encSym_lt a⟩ = a := by simp [encSym]

private noncomputable def decSym (r : ℕ) : ΓU :=
  if h : r < symBase then eΓ.symm ⟨r, h⟩ else default

private lemma decSym_encSym (a : ΓU) : decSym (encSym a) = a := by
  simp [decSym, encSym_lt, eΓ_symm_encSym]

private noncomputable def encList (L : List ΓU) : ℕ :=
  L.foldr (fun a acc => encSym a + symBase * acc) 0

private lemma encList_nil : encList [] = 0 := rfl
private lemma encList_cons (a : ΓU) (L : List ΓU) :
    encList (a :: L) = encSym a + symBase * encList L := rfl

private lemma encList_append_default (L : List ΓU) :
    encList (L ++ [default]) = encList L := by
  induction L with
  | nil => simp [encList, encSym_default]
  | cons a L ih => simp [encList_cons, ih]

private lemma encList_append_replicate (L : List ΓU) (n : ℕ) :
    encList (L ++ List.replicate n default) = encList L := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ', ← List.append_assoc, encList_append_default, ih]

private lemma encList_mod (L : List ΓU) : encList L % symBase = encSym L.headI := by
  cases L with
  | nil => simp [encList_nil, encSym_default]
  | cons a L =>
    rw [encList_cons, List.headI_cons, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (encSym_lt a)]

private lemma encList_div (L : List ΓU) : encList L / symBase = encList L.tail := by
  cases L with
  | nil => simp [encList_nil]
  | cons a L =>
    rw [encList_cons, List.tail_cons, Nat.add_mul_div_left _ _ zero_lt_symBase,
      Nat.div_eq_of_lt (encSym_lt a), zero_add]

private noncomputable def encBlank (l : Turing.ListBlank ΓU) : ℕ :=
  l.liftOn encList fun _ _ ⟨n, h⟩ => by subst h; exact (encList_append_replicate _ n).symm

private lemma encBlank_mk (L : List ΓU) : encBlank (Turing.ListBlank.mk L) = encList L := rfl

private noncomputable def encRev (L : List ΓU) : ℕ :=
  L.foldl (fun acc a => symBase * acc + encSym a) 0

private lemma encRev_reverse (L : List ΓU) : encRev L.reverse = encList L := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    unfold encRev at ih ⊢
    rw [List.reverse_cons, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil, encList_cons, ih]
    omega

/-! ### `CM3` helper configurations and arithmetic subroutines -/

private def finOfBool (c : Bool) : Fin 3 := if c then 1 else 0

private def mkCfg (c : Bool) (q v other s : ℕ) : CM3Cfg :=
  if c then (q, other, v, s) else (q, v, other, s)

private lemma cm3Get_mkCfg_self (c : Bool) (q v other s : ℕ) :
    cm3Get (mkCfg c q v other s) (finOfBool c) = v := by
  cases c <;> simp [mkCfg, finOfBool, cm3Get_zero, cm3Get_one]

private lemma cm3Set_mkCfg_self (c : Bool) (q q' v v' other s : ℕ) :
    cm3Set (mkCfg c q v other s) q' (finOfBool c) v' = mkCfg c q' v' other s := by
  cases c <;> simp [mkCfg, finOfBool, cm3Set_zero, cm3Set_one]

private lemma cm3Get_mkCfg_two (c : Bool) (q v other s : ℕ) :
    cm3Get (mkCfg c q v other s) 2 = s := by
  cases c <;> simp [mkCfg, cm3Get_two]

private lemma cm3Set_mkCfg_two (c : Bool) (q q' v other s s' : ℕ) :
    cm3Set (mkCfg c q v other s) q' 2 s' = mkCfg c q' v other s' := by
  cases c <;> simp [mkCfg, cm3Set_two]

private lemma mkCfg_fst (c : Bool) (q v other s : ℕ) : (mkCfg c q v other s).1 = q := by
  cases c <;> rfl

private lemma detSteps_one_inv {α : Type*} {f : α → Option α} {P : α → Prop} {a : α} (ha : P a) :
    ∀ j < 1, ∀ b, detSteps f j a b → P b := by
  intro j hj b hst
  have hj0 : j = 0 := by omega
  subst hj0; cases hst; exact ha

private lemma cm3Step_inc_self {P : CM3Prog} {c : Bool} {q v other s next : ℕ}
    (h : P[q]? = some (.inc (finOfBool c) next)) :
    cm3Step P (mkCfg c q v other s) = some (mkCfg c next (v + 1) other s) := by
  rw [cm3Step_eq, mkCfg_fst, h]; dsimp only
  rw [cm3Get_mkCfg_self, cm3Set_mkCfg_self]

private lemma cm3Step_inc_two {P : CM3Prog} {c : Bool} {q v other s next : ℕ}
    (h : P[q]? = some (.inc 2 next)) :
    cm3Step P (mkCfg c q v other s) = some (mkCfg c next v other (s + 1)) := by
  rw [cm3Step_eq, mkCfg_fst, h]; dsimp only
  rw [cm3Get_mkCfg_two, cm3Set_mkCfg_two]

private lemma cm3Step_branch_self_zero {P : CM3Prog} {c : Bool} {q other s onDec onZero : ℕ}
    (h : P[q]? = some (.branch (finOfBool c) onDec onZero)) :
    cm3Step P (mkCfg c q 0 other s) = some (mkCfg c onZero 0 other s) := by
  rw [cm3Step_eq, mkCfg_fst, h]; dsimp only
  rw [cm3Get_mkCfg_self]; cases c <;> rfl

private lemma cm3Step_branch_self_succ {P : CM3Prog} {c : Bool} {q v other s onDec onZero : ℕ}
    (h : P[q]? = some (.branch (finOfBool c) onDec onZero)) :
    cm3Step P (mkCfg c q (v + 1) other s) = some (mkCfg c onDec v other s) := by
  rw [cm3Step_eq, mkCfg_fst, h]; dsimp only
  rw [cm3Get_mkCfg_self]
  exact congrArg some (cm3Set_mkCfg_self c q onDec (v + 1) v other s)

private lemma cm3Step_branch_two_zero {P : CM3Prog} {c : Bool} {q v other onDec onZero : ℕ}
    (h : P[q]? = some (.branch 2 onDec onZero)) :
    cm3Step P (mkCfg c q v other 0) = some (mkCfg c onZero v other 0) := by
  rw [cm3Step_eq, mkCfg_fst, h]; dsimp only
  rw [cm3Get_mkCfg_two]; cases c <;> rfl

private lemma cm3Step_branch_two_succ {P : CM3Prog} {c : Bool} {q v other s onDec onZero : ℕ}
    (h : P[q]? = some (.branch 2 onDec onZero)) :
    cm3Step P (mkCfg c q v other (s + 1)) = some (mkCfg c onDec v other s) := by
  rw [cm3Step_eq, mkCfg_fst, h]; dsimp only
  rw [cm3Get_mkCfg_two]
  exact congrArg some (cm3Set_mkCfg_two c q onDec v other (s + 1) s)

private lemma cm3_copy_two_to_self (P : CM3Prog) (c : Bool) (q0 q1 tgt : ℕ)
    (h0 : P[q0]? = some (.branch 2 q1 tgt))
    (h1 : P[q1]? = some (.inc (finOfBool c) q0))
    (s v other : ℕ) :
    ∃ m, 0 < m ∧
      detSteps (cm3Step P) m (mkCfg c q0 v other s) (mkCfg c tgt (v + s) other 0) ∧
      ∀ j < m, ∀ cfg, detSteps (cm3Step P) j (mkCfg c q0 v other s) cfg →
        cfg.1 = q0 ∨ cfg.1 = q1 := by
  induction s generalizing v with
  | zero =>
    exact ⟨1, by omega, ⟨_, cm3Step_branch_two_zero h0, rfl⟩,
      detSteps_one_inv (P := fun cfg : CM3Cfg => cfg.1 = q0 ∨ cfg.1 = q1)
        (Or.inl (mkCfg_fst ..))⟩
  | succ s ih =>
    obtain ⟨m, hmp, hm, hinv⟩ := ih (v + 1)
    have h2 : detSteps (cm3Step P) 2 (mkCfg c q0 v other (s + 1))
        (mkCfg c q0 (v + 1) other s) :=
      ⟨_, cm3Step_branch_two_succ h0, _, cm3Step_inc_self h1, rfl⟩
    have h2inv : ∀ j < 2, ∀ cfg, detSteps (cm3Step P) j (mkCfg c q0 v other (s + 1)) cfg →
        cfg.1 = q0 ∨ cfg.1 = q1 := by
      intro j hj cfg hst
      rcases j with _ | _ | j
      · cases hst; exact Or.inl (mkCfg_fst ..)
      · obtain ⟨c1, hs1, hr1⟩ := hst
        rw [cm3Step_branch_two_succ h0, Option.some.injEq] at hs1; subst hs1
        cases hr1; exact Or.inr (mkCfg_fst ..)
      · omega
    have hadd : v + 1 + s = v + (s + 1) := by omega
    rw [hadd] at hm
    exact ⟨2 + m, by omega, detSteps_add h2 hm, detSteps_add_inv h2 hm h2inv hinv⟩

/-- Fixed length `2 * symBase + 3` of `mulAddBlock`. -/
private noncomputable def mulAddLen : ℕ := 2 * symBase + 3

/-- `CM3` block computing `c := symBase * c + d` (using counter `2` as scratch) and jumping to
`tgt`. Contains no `.halt` instructions. -/
private noncomputable def mulAddBlock (base : ℕ) (c : Bool) (d tgt : ℕ) : CM3Prog :=
  [.branch (finOfBool c) (base + 1) (base + symBase + 1 + (symBase - d))] ++
  ((List.range symBase).map fun i =>
    .inc 2 (if i + 1 < symBase then base + 2 + i else base)) ++
  ((List.range symBase).map fun i =>
    .inc 2 (base + symBase + 2 + i)) ++
  [.branch 2 (base + 2 * symBase + 2) tgt,
   .inc (finOfBool c) (base + 2 * symBase + 1)]

private lemma mulAddBlock_length (base : ℕ) (c : Bool) (d tgt : ℕ) :
    (mulAddBlock base c d tgt).length = mulAddLen := by
  simp only [mulAddBlock, mulAddLen, List.length_append, List.length_cons, List.length_nil,
    List.length_map, List.length_range]
  omega

private lemma mulAddBlock_no_halt (base : ℕ) (c : Bool) (d tgt : ℕ) :
    ∀ x ∈ mulAddBlock base c d tgt, x ≠ .halt := by
  intro x hx
  unfold mulAddBlock at hx
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
    List.mem_range] at hx
  rcases hx with (((h | ⟨_, _, h⟩) | ⟨_, _, h⟩) | (h | h))
  · subst h; simp
  · rw [← h]; simp
  · rw [← h]; simp
  · subst h; simp
  · subst h; simp

private lemma mulAddBlock_targets (base : ℕ) (c : Bool) (d tgt hi : ℕ)
    (hblock : base + mulAddLen ≤ hi) (htgt : tgt < hi) :
    ∀ x ∈ mulAddBlock base c d tgt,
      match x with
      | .halt => True
      | .inc _ next => next < hi
      | .branch _ onDec onZero => onDec < hi ∧ onZero < hi := by
  intro x hx
  have hb := two_le_symBase
  unfold mulAddBlock at hx
  unfold mulAddLen at hblock
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
    List.mem_range] at hx
  rcases hx with (((h | ⟨i, hlt, h⟩) | ⟨i, hlt, h⟩) | (h | h))
  · subst h; exact ⟨by omega, by omega⟩
  · rw [← h]; dsimp only; split_ifs <;> omega
  · rw [← h]; dsimp only; omega
  · subst h; exact ⟨by omega, htgt⟩
  · subst h; omega

private lemma mulAddBlock_getElem (base : ℕ) (c : Bool) (d tgt j : ℕ) (hj : j < mulAddLen) :
    (mulAddBlock base c d tgt)[j]? =
      if j = 0 then some (.branch (finOfBool c) (base + 1) (base + symBase + 1 + (symBase - d)))
      else if j ≤ symBase then
        some (.inc 2 (if j < symBase then base + 1 + j else base))
      else if j ≤ 2 * symBase then
        some (.inc 2 (base + j + 1))
      else if j = 2 * symBase + 1 then
        some (.branch 2 (base + 2 * symBase + 2) tgt)
      else
        some (.inc (finOfBool c) (base + 2 * symBase + 1)) := by
  unfold mulAddBlock
  unfold mulAddLen at hj
  have h1 : ([CM3Instr.branch (finOfBool c) (base + 1)
      (base + symBase + 1 + (symBase - d))]).length = 1 := rfl
  have h2 : ((List.range symBase).map fun i =>
      CM3Instr.inc 2 (if i + 1 < symBase then base + 2 + i else base)).length = symBase := by simp
  have h3 : ((List.range symBase).map fun i =>
      CM3Instr.inc 2 (base + symBase + 2 + i)).length = symBase := by simp
  by_cases hj0 : j = 0
  · subst hj0; simp
  · by_cases hj1 : j ≤ symBase
    · rw [List.getElem?_append_left (by simp [h2, h3]; omega),
        List.getElem?_append_left (by simp [h2]; omega),
        List.getElem?_append_right (by simp [h1]; omega)]
      simp only [h1, List.getElem?_map, List.getElem?_range (by omega : j - 1 < symBase),
        Option.map_some, hj0, ite_false, hj1, ite_true]
      refine congrArg (some ∘ CM3Instr.inc 2) ?_
      rw [show j - 1 + 1 = j by omega]; split_ifs <;> omega
    · by_cases hj2 : j ≤ 2 * symBase
      · rw [List.getElem?_append_left (by simp [h2, h3]; omega),
          List.getElem?_append_right (by simp [h2]; omega)]
        simp only [List.length_append, h1, h2, List.getElem?_map,
          List.getElem?_range (by omega : j - (1 + symBase) < symBase),
          Option.map_some, hj0, hj1, ite_false, hj2, ite_true]
        refine congrArg (some ∘ CM3Instr.inc 2) ?_; omega
      · rw [List.getElem?_append_right (by simp [h2, h3]; omega)]
        simp only [List.length_append, h1, h2, h3, hj0, hj1, hj2, ite_false]
        by_cases hj3 : j = 2 * symBase + 1
        · subst hj3; have heq : 2 * symBase + 1 - (1 + symBase + symBase) = 0 := by omega
          simp [heq]
        · have hj4 : j = 2 * symBase + 2 := by omega
          subst hj4; have heq : 2 * symBase + 2 - (1 + symBase + symBase) = 1 := by omega
          simp [heq]

private lemma cm3_mulAddBlock_exec (P : CM3Prog) (base : ℕ) (c : Bool) (d tgt : ℕ)
    (hd : d ≤ symBase)
    (hget : ∀ j < mulAddLen, P[base + j]? = (mulAddBlock base c d tgt)[j]?)
    (v other : ℕ) :
    ∃ m, 0 < m ∧
      detSteps (cm3Step P) m (mkCfg c base v other 0)
        (mkCfg c tgt (symBase * v + d) other 0) ∧
      ∀ j < m, ∀ cfg, detSteps (cm3Step P) j (mkCfg c base v other 0) cfg →
        base ≤ cfg.1 ∧ cfg.1 < base + mulAddLen := by
  have hb := two_le_symBase
  have hlen : mulAddLen = 2 * symBase + 3 := rfl
  let InR : CM3Cfg → Prop := fun cfg => base ≤ cfg.1 ∧ cfg.1 < base + mulAddLen
  have hslot : ∀ j < mulAddLen, P[base + j]? =
      if j = 0 then some (.branch (finOfBool c) (base + 1) (base + symBase + 1 + (symBase - d)))
      else if j ≤ symBase then some (.inc 2 (if j < symBase then base + 1 + j else base))
      else if j ≤ 2 * symBase then some (.inc 2 (base + j + 1))
      else if j = 2 * symBase + 1 then some (.branch 2 (base + 2 * symBase + 2) tgt)
      else some (.inc (finOfBool c) (base + 2 * symBase + 1)) := fun j hj => by
    rw [hget j hj, mulAddBlock_getElem base c d tgt j hj]
  have hadd_b : ∀ r ≤ symBase, 0 < r → ∀ u s,
      ∃ m, 0 < m ∧
        detSteps (cm3Step P) m (mkCfg c (base + (symBase + 1 - r)) u other s)
          (mkCfg c base u other (s + r)) ∧
        ∀ j < m, ∀ cfg, detSteps (cm3Step P) j
            (mkCfg c (base + (symBase + 1 - r)) u other s) cfg → InR cfg := by
    intro r
    induction r with
    | zero => intro _ hpos; omega
    | succ r ih =>
      intro hr _ u s
      set idx := symBase - r
      have hidx_eq : symBase + 1 - (r + 1) = idx := by omega
      rw [hidx_eq]
      have hPidx := hslot idx (by omega)
      simp only [show idx ≠ 0 by omega, ite_false, show idx ≤ symBase by omega, ite_true] at hPidx
      rcases r with _ | r'
      · have hidx_b : idx = symBase := by omega
        simp only [hidx_b, lt_self_iff_false, ite_false] at hPidx
        exact ⟨1, by omega, ⟨_, cm3Step_inc_two hPidx, rfl⟩,
          detSteps_one_inv (P := InR) (by simp only [InR, mkCfg_fst]; omega)⟩
      · have hidx_lt : idx < symBase := by omega
        simp only [hidx_lt, ite_true] at hPidx
        have hnx : base + 1 + idx = base + (symBase + 1 - (r' + 1)) := by omega
        rw [hnx] at hPidx
        have h1 : detSteps (cm3Step P) 1 (mkCfg c (base + idx) u other s)
            (mkCfg c (base + (symBase + 1 - (r' + 1))) u other (s + 1)) :=
          ⟨_, cm3Step_inc_two hPidx, rfl⟩
        obtain ⟨m, hmp, hm, hinv⟩ := ih (by omega) (by omega) u (s + 1)
        have hadd : s + 1 + (r' + 1) = s + (r' + 2) := by omega
        rw [hadd] at hm
        have h1inv := detSteps_one_inv (f := cm3Step P) (P := InR)
          (a := mkCfg c (base + idx) u other s) (by simp only [InR, mkCfg_fst]; omega)
        exact ⟨1 + m, by omega, detSteps_add h1 hm, detSteps_add_inv h1 hm h1inv hinv⟩
  have hmul_phase : ∀ u s,
      ∃ m, detSteps (cm3Step P) m (mkCfg c base u other s)
          (mkCfg c (base + symBase + 1 + (symBase - d)) 0 other (s + symBase * u)) ∧
        ∀ j < m, ∀ cfg, detSteps (cm3Step P) j (mkCfg c base u other s) cfg → InR cfg := by
    intro u
    induction u with
    | zero =>
      intro s
      have h0 : P[base]? = some (.branch (finOfBool c) (base + 1)
          (base + symBase + 1 + (symBase - d))) := by simpa using hslot 0 (by omega)
      exact ⟨1, ⟨_, cm3Step_branch_self_zero h0, by simp⟩,
        detSteps_one_inv (P := InR) (by simp only [InR, mkCfg_fst]; omega)⟩
    | succ u ih =>
      intro s
      have h0 : P[base]? = some (.branch (finOfBool c) (base + 1)
          (base + symBase + 1 + (symBase - d))) := by simpa using hslot 0 (by omega)
      have h1 : detSteps (cm3Step P) 1 (mkCfg c base (u + 1) other s)
          (mkCfg c (base + 1) u other s) := ⟨_, cm3Step_branch_self_succ h0, rfl⟩
      obtain ⟨m2, _, hm2, hinv2⟩ := hadd_b symBase le_rfl (by omega) u s
      have hbase1 : base + (symBase + 1 - symBase) = base + 1 := by omega
      rw [hbase1] at hm2 hinv2
      obtain ⟨m3, hm3, hinv3⟩ := ih (s + symBase)
      have harith : s + symBase + symBase * u = s + symBase * (u + 1) := by ring
      rw [harith] at hm3
      have h12 := detSteps_add h1 hm2
      have hinv12 := detSteps_add_inv h1 hm2
        (detSteps_one_inv (P := InR) (by simp only [InR, mkCfg_fst]; omega)) hinv2
      exact ⟨1 + m2 + m3, detSteps_add h12 hm3, detSteps_add_inv h12 hm3 hinv12 hinv3⟩
  have hadd_d : ∀ r ≤ symBase, ∀ s,
      ∃ m, detSteps (cm3Step P) m (mkCfg c (base + symBase + 1 + (symBase - r)) 0 other s)
          (mkCfg c (base + 2 * symBase + 1) 0 other (s + r)) ∧
        ∀ j < m, ∀ cfg, detSteps (cm3Step P) j
            (mkCfg c (base + symBase + 1 + (symBase - r)) 0 other s) cfg → InR cfg := by
    intro r
    induction r with
    | zero =>
      intro _ s
      have heq : base + symBase + 1 + (symBase - 0) = base + 2 * symBase + 1 := by omega
      rw [heq]; exact ⟨0, by simp, fun j hj => by omega⟩
    | succ r ih =>
      intro hr s
      set idx := symBase + 1 + (symBase - (r + 1))
      have hPidx := hslot idx (by omega)
      simp only [show idx ≠ 0 by omega, show ¬ idx ≤ symBase by omega,
        show idx ≤ 2 * symBase by omega, ite_false, ite_true] at hPidx
      have hpos_eq : base + symBase + 1 + (symBase - (r + 1)) = base + idx := by omega
      have hnx_eq : base + idx + 1 = base + symBase + 1 + (symBase - r) := by omega
      rw [hpos_eq]; rw [hnx_eq] at hPidx
      have h1 : detSteps (cm3Step P) 1 (mkCfg c (base + idx) 0 other s)
          (mkCfg c (base + symBase + 1 + (symBase - r)) 0 other (s + 1)) :=
        ⟨_, cm3Step_inc_two hPidx, rfl⟩
      obtain ⟨m2, hm2, hinv2⟩ := ih (by omega) (s + 1)
      have harith : s + 1 + r = s + (r + 1) := by omega
      rw [harith] at hm2
      exact ⟨1 + m2, detSteps_add h1 hm2,
        detSteps_add_inv h1 hm2 (detSteps_one_inv (P := InR) (by simp only [InR, mkCfg_fst]; omega))
          hinv2⟩
  have hcopy0' : P[base + 2 * symBase + 1]? = some (.branch 2 (base + 2 * symBase + 2) tgt) := by
    have := hslot (2 * symBase + 1) (by omega)
    simp only [show 2 * symBase + 1 ≠ 0 by omega, show ¬ 2 * symBase + 1 ≤ symBase by omega,
      show ¬ 2 * symBase + 1 ≤ 2 * symBase by omega, ite_false, ite_true] at this
    simpa [Nat.add_assoc] using this
  have hcopy1' : P[base + 2 * symBase + 2]? =
      some (.inc (finOfBool c) (base + 2 * symBase + 1)) := by
    have := hslot (2 * symBase + 2) (by omega)
    simp only [show 2 * symBase + 2 ≠ 0 by omega, show ¬ 2 * symBase + 2 ≤ symBase by omega,
      show ¬ 2 * symBase + 2 ≤ 2 * symBase by omega,
      show 2 * symBase + 2 ≠ 2 * symBase + 1 by omega, ite_false] at this
    simpa [Nat.add_assoc] using this
  obtain ⟨m1, hm1, hinv1⟩ := hmul_phase v 0
  simp only [zero_add] at hm1
  obtain ⟨m2, hm2, hinv2⟩ := hadd_d d hd (symBase * v)
  obtain ⟨m3, hm3p, hm3, hinv3⟩ :=
    cm3_copy_two_to_self P c (base + 2 * symBase + 1) (base + 2 * symBase + 2) tgt
      hcopy0' hcopy1' (symBase * v + d) 0 other
  simp only [zero_add] at hm3
  have hinv3' : ∀ j < m3, ∀ cfg,
      detSteps (cm3Step P) j (mkCfg c (base + 2 * symBase + 1) 0 other (symBase * v + d)) cfg →
        InR cfg := fun j hj cfg hst => by
    rcases hinv3 j hj cfg hst with hq | hq <;> exact ⟨by omega, by omega⟩
  have h12 := detSteps_add hm1 hm2
  have hinv12 := detSteps_add_inv hm1 hm2 hinv1 hinv2
  exact ⟨m1 + m2 + m3, by omega, detSteps_add h12 hm3, detSteps_add_inv h12 hm3 hinv12 hinv3'⟩

/-- Fixed length `3 * symBase + 1` of `divModBlock`. -/
private noncomputable def divModLen : ℕ := 3 * symBase + 1

/-- `CM3` block computing `c := c / symBase` (using counter `2` as scratch) and branching to
`tgts (c % symBase)`. Contains no `.halt` instructions. -/
private noncomputable def divModBlock (base : ℕ) (c : Bool) (tgts : ℕ → ℕ) : CM3Prog :=
  ((List.range symBase).map fun r =>
    .branch (finOfBool c) (if r + 1 < symBase then base + r + 1 else base + symBase)
      (base + symBase + 1 + 2 * r)) ++
  [.inc 2 base] ++
  ((List.range symBase).flatMap fun r =>
    [.branch 2 (base + symBase + 2 + 2 * r) (tgts r),
     .inc (finOfBool c) (base + symBase + 1 + 2 * r)])

private lemma divModBlock_length (base : ℕ) (c : Bool) (tgts : ℕ → ℕ) :
    (divModBlock base c tgts).length = divModLen := by
  have hflat : ((List.range symBase).flatMap fun r =>
      [CM3Instr.branch 2 (base + symBase + 2 + 2 * r) (tgts r),
       CM3Instr.inc (finOfBool c) (base + symBase + 1 + 2 * r)]).length = 2 * symBase := by
    rw [List.length_flatMap]
    have : ((List.range symBase).map fun _ => 2) = List.replicate symBase 2 := by
      simp [List.map_const']
    simp [this, mul_comm]
  simp only [divModBlock, divModLen, List.length_append, List.length_map, List.length_range,
    List.length_cons, List.length_nil, hflat]
  omega

private lemma divModBlock_no_halt (base : ℕ) (c : Bool) (tgts : ℕ → ℕ) :
    ∀ x ∈ divModBlock base c tgts, x ≠ .halt := by
  intro x hx
  unfold divModBlock at hx
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
    List.mem_range, List.mem_flatMap] at hx
  rcases hx with ((⟨_, _, h⟩ | h) | ⟨_, _, h | h⟩)
  · rw [← h]; simp
  · subst h; simp
  · subst h; simp
  · subst h; simp

private lemma divModBlock_targets (base : ℕ) (c : Bool) (tgts : ℕ → ℕ) (hi : ℕ)
    (hblock : base + divModLen ≤ hi) (htgts : ∀ r < symBase, tgts r < hi) :
    ∀ x ∈ divModBlock base c tgts,
      match x with
      | .halt => True
      | .inc _ next => next < hi
      | .branch _ onDec onZero => onDec < hi ∧ onZero < hi := by
  intro x hx
  have hb := two_le_symBase
  unfold divModBlock at hx
  unfold divModLen at hblock
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
    List.mem_range, List.mem_flatMap] at hx
  rcases hx with ((⟨r, hr, h⟩ | h) | ⟨r, hr, h | h⟩)
  · rw [← h]; dsimp only; split_ifs <;> exact ⟨by omega, by omega⟩
  · subst h; omega
  · subst h; exact ⟨by omega, htgts r hr⟩
  · subst h; omega

private lemma flatMap_pair_getElem {α : Type*} (f g : ℕ → α) (n k : ℕ) (hk : k < 2 * n) :
    ((List.range n).flatMap fun r => [f r, g r])[k]? =
      if k % 2 = 0 then some (f (k / 2)) else some (g (k / 2)) := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have hlen : ((List.range n).flatMap fun r => [f r, g r]).length = 2 * n := by
      rw [List.length_flatMap]
      have : ((List.range n).map fun _ => 2) = List.replicate n 2 := by simp [List.map_const']
      simp [this, mul_comm]
    by_cases hlt : k < 2 * n
    · rw [List.getElem?_append_left (by omega)]; exact ih k hlt
    · rw [List.getElem?_append_right (by omega), hlen]
      have hk_cases : k = 2 * n ∨ k = 2 * n + 1 := by omega
      rcases hk_cases with rfl | rfl
      · simp
      · have hmod : (2 * n + 1) % 2 = 1 := by omega
        have hdiv : (2 * n + 1) / 2 = n := by omega
        simp [hmod, hdiv]

private lemma divModBlock_getElem_lt (base : ℕ) (c : Bool) (tgts : ℕ → ℕ)
    (r : ℕ) (hr : r < symBase) :
    (divModBlock base c tgts)[r]? =
      some (.branch (finOfBool c) (if r + 1 < symBase then base + r + 1 else base + symBase)
        (base + symBase + 1 + 2 * r)) := by
  unfold divModBlock
  rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simp; omega),
    List.getElem?_map, List.getElem?_range hr, Option.map_some]

private lemma divModBlock_getElem_mid (base : ℕ) (c : Bool) (tgts : ℕ → ℕ) :
    (divModBlock base c tgts)[symBase]? = some (.inc 2 base) := by
  unfold divModBlock
  rw [List.getElem?_append_left (by simp), List.getElem?_append_right (by simp)]
  simp

private lemma divModBlock_getElem_copy0 (base : ℕ) (c : Bool) (tgts : ℕ → ℕ)
    (r : ℕ) (hr : r < symBase) :
    (divModBlock base c tgts)[symBase + 1 + 2 * r]? =
      some (.branch 2 (base + symBase + 2 + 2 * r) (tgts r)) := by
  unfold divModBlock
  rw [List.getElem?_append_right (by simp)]
  have hsub : symBase + 1 + 2 * r - (((List.range symBase).map fun r =>
      CM3Instr.branch (finOfBool c) (if r + 1 < symBase then base + r + 1 else base + symBase)
        (base + symBase + 1 + 2 * r)) ++ [CM3Instr.inc 2 base]).length = 2 * r := by simp
  rw [hsub, flatMap_pair_getElem _ _ symBase (2 * r) (by omega)]; simp

private lemma divModBlock_getElem_copy1 (base : ℕ) (c : Bool) (tgts : ℕ → ℕ)
    (r : ℕ) (hr : r < symBase) :
    (divModBlock base c tgts)[symBase + 2 + 2 * r]? =
      some (.inc (finOfBool c) (base + symBase + 1 + 2 * r)) := by
  unfold divModBlock
  rw [List.getElem?_append_right (by simp; omega)]
  have hsub : symBase + 2 + 2 * r - (((List.range symBase).map fun r =>
      CM3Instr.branch (finOfBool c) (if r + 1 < symBase then base + r + 1 else base + symBase)
        (base + symBase + 1 + 2 * r)) ++ [CM3Instr.inc 2 base]).length = 2 * r + 1 := by
    simp; omega
  rw [hsub, flatMap_pair_getElem _ _ symBase (2 * r + 1) (by omega)]
  have hmod : (2 * r + 1) % 2 = 1 := by omega
  have hdiv : (2 * r + 1) / 2 = r := by omega
  simp [hmod, hdiv]

private lemma cm3_divModBlock_exec (P : CM3Prog) (base : ℕ) (c : Bool) (tgts : ℕ → ℕ)
    (hget : ∀ j < divModLen, P[base + j]? = (divModBlock base c tgts)[j]?)
    (n other : ℕ) :
    ∃ m, 0 < m ∧
      detSteps (cm3Step P) m (mkCfg c base n other 0)
        (mkCfg c (tgts (n % symBase)) (n / symBase) other 0) ∧
      ∀ j < m, ∀ cfg, detSteps (cm3Step P) j (mkCfg c base n other 0) cfg →
        base ≤ cfg.1 ∧ cfg.1 < base + divModLen := by
  have hb := two_le_symBase
  have hlen : divModLen = 3 * symBase + 1 := rfl
  let InR : CM3Cfg → Prop := fun cfg => base ≤ cfg.1 ∧ cfg.1 < base + divModLen
  have hdec_chain : ∀ k r, r + k ≤ symBase → ∀ rem s,
      ∃ m, detSteps (cm3Step P) m (mkCfg c (base + r) (rem + k) other s)
          (mkCfg c (base + (r + k)) rem other s) ∧
        ∀ j < m, ∀ cfg, detSteps (cm3Step P) j (mkCfg c (base + r) (rem + k) other s) cfg →
          InR cfg := by
    intro k
    induction k with
    | zero => intro r _ rem s; exact ⟨0, by simp, fun j hj => by omega⟩
    | succ k ih =>
      intro r hrk rem s
      have hr : r < symBase := by omega
      have hPr : P[base + r]? = some (.branch (finOfBool c) (base + (r + 1))
          (base + symBase + 1 + 2 * r)) := by
        rw [hget r (by omega), divModBlock_getElem_lt base c tgts r hr]
        congr 2; split_ifs <;> omega
      have hstep : cm3Step P (mkCfg c (base + r) (rem + (k + 1)) other s) =
          some (mkCfg c (base + (r + 1)) (rem + k) other s) := by
        have : rem + (k + 1) = (rem + k) + 1 := by omega
        rw [this]; exact cm3Step_branch_self_succ hPr
      have h1 : detSteps (cm3Step P) 1 (mkCfg c (base + r) (rem + (k + 1)) other s)
          (mkCfg c (base + (r + 1)) (rem + k) other s) := ⟨_, hstep, rfl⟩
      obtain ⟨m2, hm2, hinv2⟩ := ih (r + 1) (by omega) rem s
      have heq : r + 1 + k = r + (k + 1) := by omega
      rw [heq] at hm2
      exact ⟨1 + m2, detSteps_add h1 hm2,
        detSteps_add_inv h1 hm2 (detSteps_one_inv (P := InR) (by simp only [InR, mkCfg_fst]; omega))
          hinv2⟩
  have hdiv_loop : ∀ qv rv s,
      ∃ m, detSteps (cm3Step P) m (mkCfg c base (symBase * qv + rv) other s)
          (mkCfg c base rv other (s + qv)) ∧
        ∀ j < m, ∀ cfg, detSteps (cm3Step P) j (mkCfg c base (symBase * qv + rv) other s) cfg →
          InR cfg := by
    intro qv
    induction qv with
    | zero => intro rv s; exact ⟨0, by simp, fun j hj => by omega⟩
    | succ qv ih =>
      intro rv s
      obtain ⟨m1, hm1, hinv1⟩ := hdec_chain symBase 0 (by omega) (symBase * qv + rv) s
      have heq1 : symBase * qv + rv + symBase = symBase * (qv + 1) + rv := by ring
      simp only [add_zero, zero_add, heq1] at hm1 hinv1
      have hmid : P[base + symBase]? = some (.inc 2 base) := by
        rw [hget symBase (by omega), divModBlock_getElem_mid]
      have h2 : detSteps (cm3Step P) 1 (mkCfg c (base + symBase) (symBase * qv + rv) other s)
          (mkCfg c base (symBase * qv + rv) other (s + 1)) := ⟨_, cm3Step_inc_two hmid, rfl⟩
      obtain ⟨m3, hm3, hinv3⟩ := ih rv (s + 1)
      have harith : s + 1 + qv = s + (qv + 1) := by omega
      rw [harith] at hm3
      have h12 := detSteps_add hm1 h2
      have hinv12 := detSteps_add_inv hm1 h2 hinv1
        (detSteps_one_inv (P := InR) (by simp only [InR, mkCfg_fst]; omega))
      exact ⟨m1 + 1 + m3, detSteps_add h12 hm3, detSteps_add_inv h12 hm3 hinv12 hinv3⟩
  set qv := n / symBase
  set rv := n % symBase
  have hrv : rv < symBase := Nat.mod_lt n zero_lt_symBase
  have hn_eq : symBase * qv + rv = n := Nat.div_add_mod n symBase
  obtain ⟨m1, hm1, hinv1⟩ := hdiv_loop qv rv 0
  rw [hn_eq, zero_add] at hm1
  rw [hn_eq] at hinv1
  obtain ⟨m2, hm2, hinv2⟩ := hdec_chain rv 0 (by omega) 0 qv
  simp only [add_zero, zero_add] at hm2 hinv2
  have hPrv : P[base + rv]? = some (.branch (finOfBool c)
      (if rv + 1 < symBase then base + rv + 1 else base + symBase)
      (base + symBase + 1 + 2 * rv)) := by
    rw [hget rv (by omega), divModBlock_getElem_lt base c tgts rv hrv]
  have h3 : detSteps (cm3Step P) 1 (mkCfg c (base + rv) 0 other qv)
      (mkCfg c (base + symBase + 1 + 2 * rv) 0 other qv) :=
    ⟨_, cm3Step_branch_self_zero hPrv, rfl⟩
  have hcopy0 : P[base + symBase + 1 + 2 * rv]? =
      some (.branch 2 (base + symBase + 2 + 2 * rv) (tgts rv)) := by
    have := hget (symBase + 1 + 2 * rv) (by omega)
    rw [divModBlock_getElem_copy0 base c tgts rv hrv] at this; simpa [Nat.add_assoc] using this
  have hcopy1 : P[base + symBase + 2 + 2 * rv]? =
      some (.inc (finOfBool c) (base + symBase + 1 + 2 * rv)) := by
    have := hget (symBase + 2 + 2 * rv) (by omega)
    rw [divModBlock_getElem_copy1 base c tgts rv hrv] at this; simpa [Nat.add_assoc] using this
  obtain ⟨m4, hm4p, hm4, hinv4⟩ :=
    cm3_copy_two_to_self P c (base + symBase + 1 + 2 * rv) (base + symBase + 2 + 2 * rv)
      (tgts rv) hcopy0 hcopy1 qv 0 other
  simp only [zero_add] at hm4
  have hinv4' : ∀ j < m4, ∀ cfg,
      detSteps (cm3Step P) j (mkCfg c (base + symBase + 1 + 2 * rv) 0 other qv) cfg → InR cfg :=
    fun j hj cfg hst => by rcases hinv4 j hj cfg hst with hq | hq <;> exact ⟨by omega, by omega⟩
  have h12 := detSteps_add hm1 hm2
  have hinv12 := detSteps_add_inv hm1 hm2 hinv1 hinv2
  have h123 := detSteps_add h12 h3
  have hinv123 := detSteps_add_inv h12 h3 hinv12
    (detSteps_one_inv (P := InR) (by simp only [InR, mkCfg_fst]; omega))
  exact ⟨m1 + m2 + 1 + m4, by omega, detSteps_add h123 hm4,
    detSteps_add_inv h123 hm4 hinv123 hinv4'⟩

/-! ### Constant universal `CM3` simulator `baseCM3` -/

private noncomputable def slotSize : ℕ := mulAddLen + divModLen
private noncomputable def tmIdx (q : SU) (a : ΓU) : ℕ := encState q * symBase + encSym a
private noncomputable def tmSlot (q : SU) (a : ΓU) : ℕ := slotSize * tmIdx q a

private lemma tmIdx_lt (q : SU) (a : ΓU) : tmIdx q a < stateCard * symBase := by
  unfold tmIdx
  have hq := encState_lt q
  have ha := encSym_lt a
  have h1 : (encState q + 1) * symBase ≤ stateCard * symBase := Nat.mul_le_mul_right symBase hq
  nlinarith

private lemma tmSlot_add_lt (q : SU) (a : ΓU) :
    tmSlot q a + slotSize ≤ slotSize * (stateCard * symBase) := by
  unfold tmSlot
  have h1 : slotSize * (tmIdx q a + 1) ≤ slotSize * (stateCard * symBase) :=
    Nat.mul_le_mul_left slotSize (tmIdx_lt q a)
  linarith

private lemma slotSize_ge_two : 2 ≤ slotSize := by
  have hb := two_le_symBase; unfold slotSize mulAddLen divModLen; omega

private noncomputable def tmBlock (q : SU) (a : ΓU) : CM3Prog :=
  let base := tmSlot q a
  match M₀' q a with
  | none => List.replicate slotSize CM3Instr.halt
  | some (q', .write a') =>
      [.inc 2 (base + 1), .branch 2 (tmSlot q' a') (tmSlot q' a')] ++
        List.replicate (slotSize - 2) CM3Instr.halt
  | some (q', .move .right) =>
      mulAddBlock base false (encSym a) (base + mulAddLen) ++
        divModBlock (base + mulAddLen) true (fun r => tmSlot q' (decSym r))
  | some (q', .move .left) =>
      mulAddBlock base true (encSym a) (base + mulAddLen) ++
        divModBlock (base + mulAddLen) false (fun r => tmSlot q' (decSym r))

private lemma tmBlock_length (q : SU) (a : ΓU) : (tmBlock q a).length = slotSize := by
  have hs2 := slotSize_ge_two
  unfold tmBlock; split
  · simp
  · simp; omega
  · simp [mulAddBlock_length, divModBlock_length, slotSize]
  · simp [mulAddBlock_length, divModBlock_length, slotSize]

private noncomputable def baseCM3Block (idx : ℕ) : CM3Prog :=
  if h : idx < stateCard * symBase then
    tmBlock (eS.symm ⟨idx / symBase, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact h)⟩)
      (eΓ.symm ⟨idx % symBase, Nat.mod_lt idx zero_lt_symBase⟩)
  else
    List.replicate slotSize CM3Instr.halt

private lemma baseCM3Block_length (idx : ℕ) : (baseCM3Block idx).length = slotSize := by
  unfold baseCM3Block; split_ifs
  · exact tmBlock_length _ _
  · simp

private lemma baseCM3Block_tmIdx (q : SU) (a : ΓU) : baseCM3Block (tmIdx q a) = tmBlock q a := by
  have hlt := tmIdx_lt q a
  unfold baseCM3Block; simp only [hlt, ↓reduceDIte]
  have hdiv : tmIdx q a / symBase = encState q := by
    unfold tmIdx
    rw [mul_comm (encState q) symBase, Nat.mul_add_div zero_lt_symBase,
      Nat.div_eq_of_lt (encSym_lt a), add_zero]
  have hmod : tmIdx q a % symBase = encSym a := by
    unfold tmIdx
    rw [mul_comm (encState q) symBase, Nat.mul_add_mod, Nat.mod_eq_of_lt (encSym_lt a)]
  have hq : eS.symm ⟨tmIdx q a / symBase,
      Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hlt)⟩ = q := by
    have : (⟨tmIdx q a / symBase, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hlt)⟩ :
        Fin stateCard) = eS q := Fin.ext hdiv
    rw [this]; exact eS.symm_apply_apply q
  have ha : eΓ.symm ⟨tmIdx q a % symBase, Nat.mod_lt _ zero_lt_symBase⟩ = a := by
    have : (⟨tmIdx q a % symBase, Nat.mod_lt _ zero_lt_symBase⟩ : Fin symBase) = eΓ a :=
      Fin.ext hmod
    rw [this]; exact eΓ.symm_apply_apply a
  rw [hq, ha]

private noncomputable def baseCM3 : CM3Prog :=
  (List.range (stateCard * symBase)).flatMap baseCM3Block

private lemma flatMap_fixed_length {α : Type*} (f : ℕ → List α) (L : ℕ)
    (hf : ∀ i, (f i).length = L) (n : ℕ) : ((List.range n).flatMap f).length = L * n := by
  rw [List.length_flatMap]
  have hmap : ((List.range n).map fun i => (f i).length) = List.replicate n L := by
    simp [hf, List.map_const']
  rw [hmap, List.sum_replicate_nat, mul_comm]

private lemma flatMap_fixed_getElem {α : Type*} (f : ℕ → List α) (L : ℕ)
    (hf : ∀ i, (f i).length = L) (n idx j : ℕ) (hidx : idx < n) (hj : j < L) :
    ((List.range n).flatMap f)[L * idx + j]? = (f idx)[j]? := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have hlen := flatMap_fixed_length f L hf n
    by_cases hlt : idx < n
    · rw [List.getElem?_append_left]
      · exact ih hlt
      · rw [hlen]; have : L * (idx + 1) ≤ L * n := Nat.mul_le_mul_left L hlt; linarith
    · have heq : idx = n := by omega
      subst heq; rw [List.getElem?_append_right (by omega), hlen, Nat.add_sub_cancel_left]

private lemma baseCM3_length : baseCM3.length = slotSize * (stateCard * symBase) :=
  flatMap_fixed_length baseCM3Block slotSize baseCM3Block_length (stateCard * symBase)

private lemma baseCM3_getElem_slot (q : SU) (a : ΓU) (j : ℕ) (hj : j < slotSize) :
    baseCM3[tmSlot q a + j]? = (tmBlock q a)[j]? := by
  unfold baseCM3 tmSlot
  rw [flatMap_fixed_getElem baseCM3Block slotSize baseCM3Block_length _ (tmIdx q a) j
    (tmIdx_lt q a) hj, baseCM3Block_tmIdx]

private lemma baseCM3_valid : cm3ProgValid baseCM3 := by
  rw [cm3ProgValid_iff, baseCM3_length]
  have hs2 := slotSize_ge_two
  have htot : 0 < slotSize * (stateCard * symBase) :=
    Nat.mul_pos (by omega) (Nat.mul_pos zero_lt_stateCard zero_lt_symBase)
  refine ⟨htot, fun i hi => ?_⟩
  set x := baseCM3[i]?.getD .halt
  have hmem : x ∈ baseCM3 := by
    change baseCM3[i]?.getD .halt ∈ baseCM3
    rw [List.getElem?_eq_getElem (by rw [baseCM3_length]; exact hi), Option.getD_some]
    exact List.getElem_mem _
  unfold baseCM3 at hmem; rw [List.mem_flatMap] at hmem
  obtain ⟨idx, hidx_mem, hx⟩ := hmem
  rw [List.mem_range] at hidx_mem
  unfold baseCM3Block at hx; simp only [hidx_mem, ↓reduceDIte] at hx
  set q := eS.symm ⟨idx / symBase, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hidx_mem)⟩
  set a := eΓ.symm ⟨idx % symBase, Nat.mod_lt idx zero_lt_symBase⟩
  have hslot_lt : ∀ q' a', tmSlot q' a' < slotSize * (stateCard * symBase) := fun q' a' => by
    have := tmSlot_add_lt q' a'; omega
  have hslot_le := tmSlot_add_lt q a
  have hss : slotSize = mulAddLen + divModLen := rfl
  have hdm : 0 < divModLen := by unfold divModLen; omega
  unfold tmBlock at hx; split at hx
  · rw [List.mem_replicate] at hx; rw [hx.2]; trivial
  · rename_i q' a' _
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_replicate] at hx
    rcases hx with (h | h) | ⟨_, h⟩
    · rw [h]; dsimp only; omega
    · rw [h]; exact ⟨hslot_lt q' a', hslot_lt q' a'⟩
    · rw [h]; trivial
  · rename_i q' _
    rw [List.mem_append] at hx
    rcases hx with hx | hx
    · exact mulAddBlock_targets (tmSlot q a) false (encSym a) (tmSlot q a + mulAddLen) _
        (by omega) (by omega) x hx
    · exact divModBlock_targets (tmSlot q a + mulAddLen) true (fun r => tmSlot q' (decSym r)) _
        (by omega) (fun r _ => hslot_lt q' (decSym r)) x hx
  · rename_i q' _
    rw [List.mem_append] at hx
    rcases hx with hx | hx
    · exact mulAddBlock_targets (tmSlot q a) true (encSym a) (tmSlot q a + mulAddLen) _
        (by omega) (by omega) x hx
    · exact divModBlock_targets (tmSlot q a + mulAddLen) false (fun r => tmSlot q' (decSym r)) _
        (by omega) (fun r _ => hslot_lt q' (decSym r)) x hx

private lemma baseCM3_move_step {q q' : SU} {a : ΓU} {c : Bool} {v1 v2 : ℕ}
    (htb : tmBlock q a =
      mulAddBlock (tmSlot q a) c (encSym a) (tmSlot q a + mulAddLen) ++
        divModBlock (tmSlot q a + mulAddLen) (!c) (fun r => tmSlot q' (decSym r))) :
    ∃ m, 0 < m ∧
      detSteps (cm3Step baseCM3) m (mkCfg c (tmSlot q a) v1 v2 0)
        (mkCfg (!c) (tmSlot q' (decSym (v2 % symBase))) (v2 / symBase)
          (symBase * v1 + encSym a) 0) ∧
      ∀ j < m, ∀ cfg, detSteps (cm3Step baseCM3) j (mkCfg c (tmSlot q a) v1 v2 0) cfg →
        ¬ cm3IsHalt baseCM3 cfg := by
  have hgetM : ∀ j < mulAddLen, baseCM3[tmSlot q a + j]? =
      (mulAddBlock (tmSlot q a) c (encSym a) (tmSlot q a + mulAddLen))[j]? := by
    intro j hj
    rw [baseCM3_getElem_slot q a j (by unfold slotSize; omega), htb,
      List.getElem?_append_left (by rw [mulAddBlock_length]; exact hj)]
  have hgetD : ∀ j < divModLen, baseCM3[tmSlot q a + mulAddLen + j]? =
      (divModBlock (tmSlot q a + mulAddLen) (!c) (fun r => tmSlot q' (decSym r)))[j]? := by
    intro j hj
    have h1 := baseCM3_getElem_slot q a (mulAddLen + j) (by unfold slotSize; omega)
    rw [← Nat.add_assoc] at h1
    rw [h1, htb, List.getElem?_append_right (by rw [mulAddBlock_length]; omega),
      mulAddBlock_length, Nat.add_sub_cancel_left]
  obtain ⟨m1, hm1p, hm1, hinv1⟩ :=
    cm3_mulAddBlock_exec baseCM3 (tmSlot q a) c (encSym a) (tmSlot q a + mulAddLen)
      (Nat.le_of_lt (encSym_lt a)) hgetM v1 v2
  obtain ⟨m2, hm2p, hm2, hinv2⟩ :=
    cm3_divModBlock_exec baseCM3 (tmSlot q a + mulAddLen) (!c)
      (fun r => tmSlot q' (decSym r)) hgetD v2 (symBase * v1 + encSym a)
  have hswap : mkCfg c (tmSlot q a + mulAddLen) (symBase * v1 + encSym a) v2 0 =
      mkCfg (!c) (tmSlot q a + mulAddLen) v2 (symBase * v1 + encSym a) 0 := by cases c <;> rfl
  rw [hswap] at hm1
  refine ⟨m1 + m2, by omega, detSteps_add hm1 hm2, fun j hj cfg hst hH => ?_⟩
  rw [cm3IsHalt_iff] at hH
  have hno : ∀ {x}, tmSlot q a ≤ x → x < tmSlot q a + slotSize → baseCM3[x]? ≠ some .halt := by
    intro x hlo hhi hEq
    set j0 := x - tmSlot q a
    have hx : x = tmSlot q a + j0 := by omega
    rw [hx, baseCM3_getElem_slot q a j0 (by omega)] at hEq
    have hmem : CM3Instr.halt ∈ tmBlock q a := by
      have hj0 : j0 < (tmBlock q a).length := by rw [tmBlock_length]; omega
      rw [List.getElem?_eq_getElem hj0, Option.some.injEq] at hEq
      rw [← hEq]; exact List.getElem_mem _
    rw [htb, List.mem_append] at hmem
    rcases hmem with hm | hm
    · exact mulAddBlock_no_halt _ _ _ _ _ hm rfl
    · exact divModBlock_no_halt _ _ _ _ hm rfl
  have hinv1' : ∀ j < m1, ∀ cfg, detSteps (cm3Step baseCM3) j (mkCfg c (tmSlot q a) v1 v2 0) cfg →
      tmSlot q a ≤ cfg.1 ∧ cfg.1 < tmSlot q a + slotSize := fun j hj cfg h => by
    have := hinv1 j hj cfg h; unfold slotSize; omega
  have hinv2' : ∀ j < m2, ∀ cfg,
      detSteps (cm3Step baseCM3) j
        (mkCfg (!c) (tmSlot q a + mulAddLen) v2 (symBase * v1 + encSym a) 0) cfg →
        tmSlot q a ≤ cfg.1 ∧ cfg.1 < tmSlot q a + slotSize := fun j hj cfg h => by
    have := hinv2 j hj cfg h; unfold slotSize; omega
  have hrange := detSteps_add_inv hm1 hm2 hinv1' hinv2' j hj cfg hst
  exact hno hrange.1 hrange.2 hH

/-- `baseCM3` faithfully simulates `M₀'` from any input tape `l`. -/
private lemma baseCM3_halts_iff (l : List ΓU) :
    (∃ k cfg, detSteps (cm3Step baseCM3) k (tmSlot default l.headI, 0, encList l.tail, 0) cfg ∧
      cm3IsHalt baseCM3 cfg) ↔
    TM0.Halts M₀' l := by
  let enc : TM0.Cfg ΓU SU → CM3Cfg := fun c =>
    (tmSlot c.q c.Tape.head, encBlank c.Tape.left, encBlank c.Tape.right, 0)
  have hinit : enc (TM0.init l) = (tmSlot default l.headI, 0, encList l.tail, 0) := by
    rw [TM0.init_eq]; simp [enc, TM0.cfgOf, encBlank_mk, encList_nil]
  have hreaches : TM0.Halts M₀' l ↔
      ∃ k c, detSteps (TM0.step M₀') k (TM0.init l) c ∧ TM0.step M₀' c = none := by
    unfold TM0.Halts; constructor
    · rintro ⟨c, hr, hnone⟩
      have hdet : ∀ a b, Relation.ReflTransGen (fun x y => TM0.step M₀' x = some y) a b →
          ∃ k, detSteps (TM0.step M₀') k a b := by
        intro a b h; induction h with
        | refl => exact ⟨0, rfl⟩
        | tail _ hs ih => obtain ⟨k, hk⟩ := ih; exact ⟨k + 1, detSteps_add hk ⟨_, hs, rfl⟩⟩
      obtain ⟨k, hk⟩ := hdet _ _ hr; exact ⟨k, c, hk, hnone⟩
    · rintro ⟨k, c, hk, hnone⟩; refine ⟨c, ?_, hnone⟩
      have hrt : ∀ k a b, detSteps (TM0.step M₀') k a b →
          Relation.ReflTransGen (fun x y => TM0.step M₀' x = some y) a b := by
        intro k; induction k with
        | zero => intro a b h; cases h; exact Relation.ReflTransGen.refl
        | succ k ih => intro a b ⟨c1, hs, hr⟩; exact Relation.ReflTransGen.head hs (ih c1 b hr)
      exact hrt k _ _ hk
  rw [hreaches, ← hinit]; symm
  refine det_sim_halts_iff (TM0.step M₀') (cm3Step baseCM3) enc (cm3IsHalt baseCM3) ?_ ?_
    (TM0.init l)
  · intro c hnone
    obtain ⟨q, a, L, R, rfl⟩ := TM0.exists_cfgOf c
    have hMq : M₀' q a = none := by
      cases h : M₀' q a with
      | none => rfl
      | some x =>
        rcases x with ⟨q', stmt⟩
        cases stmt with
        | write b => rw [TM0.step_of_eq_write h] at hnone; cases hnone
        | move dir =>
          cases dir
          · rw [TM0.step_of_eq_left h] at hnone; cases hnone
          · rw [TM0.step_of_eq_right h] at hnone; cases hnone
    rw [cm3IsHalt_iff]; change baseCM3[tmSlot q a]? = some .halt
    have hget := baseCM3_getElem_slot q a 0 (by have := slotSize_ge_two; omega)
    simp only [add_zero] at hget
    rw [hget]; unfold tmBlock; rw [hMq, List.getElem?_replicate]
    have hs := slotSize_ge_two; simp [show 0 < slotSize by omega]
  · intro c c' hstep
    obtain ⟨q, a, L, R, rfl⟩ := TM0.exists_cfgOf c
    cases hMq : M₀' q a with
    | none => rw [TM0.step_of_eq_none hMq] at hstep; cases hstep
    | some x =>
      rcases x with ⟨q', stmt⟩
      cases stmt with
      | write a' =>
        rw [TM0.step_of_eq_write hMq, Option.some.injEq] at hstep; subst hstep
        have hs2 := slotSize_ge_two
        have h0 : baseCM3[tmSlot q a]? = some (.inc 2 (tmSlot q a + 1)) := by
          have := baseCM3_getElem_slot q a 0 (by omega)
          simp only [add_zero] at this; rw [this]; unfold tmBlock; rw [hMq]; rfl
        have h1 : baseCM3[tmSlot q a + 1]? = some (.branch 2 (tmSlot q' a') (tmSlot q' a')) := by
          have := baseCM3_getElem_slot q a 1 (by omega)
          rw [this]; unfold tmBlock; rw [hMq]; rfl
        have hst0 : cm3Step baseCM3 (tmSlot q a, encList L, encList R, 0) =
            some (tmSlot q a + 1, encList L, encList R, 1) := by
          rw [cm3Step_eq, h0]; simp [cm3Get_two, cm3Set_two]
        have hst1 : cm3Step baseCM3 (tmSlot q a + 1, encList L, encList R, 1) =
            some (tmSlot q' a', encList L, encList R, 0) := by
          rw [cm3Step_eq, h1]; simp [cm3Get_two, cm3Set_two]
        refine ⟨2, by omega, ⟨_, hst0, _, hst1, rfl⟩, fun j hj cfg hst hH => ?_⟩
        rw [cm3IsHalt_iff] at hH
        dsimp only [enc, TM0.cfgOf, encBlank_mk] at hst
        rcases j with _ | _ | j
        · cases hst; rw [h0] at hH; cases hH
        · obtain ⟨c1, hs1, hr1⟩ := hst
          rw [hst0, Option.some.injEq] at hs1; subst hs1; cases hr1; rw [h1] at hH; cases hH
        · omega
      | move dir =>
        cases dir with
        | right =>
          rw [TM0.step_of_eq_right hMq, Option.some.injEq] at hstep; subst hstep
          have htb : tmBlock q a =
              mulAddBlock (tmSlot q a) false (encSym a) (tmSlot q a + mulAddLen) ++
                divModBlock (tmSlot q a + mulAddLen) true (fun r => tmSlot q' (decSym r)) := by
            unfold tmBlock; rw [hMq]
          have hmv := baseCM3_move_step (c := false) (v1 := encList L) (v2 := encList R) htb
          have hL : symBase * encList L + encSym a = encList (a :: L) := by
            rw [encList_cons]; omega
          have hRm : decSym (encList R % symBase) = R.headI := by rw [encList_mod, decSym_encSym]
          have hRd : encList R / symBase = encList R.tail := encList_div R
          simpa [enc, TM0.cfgOf, encBlank_mk, mkCfg, hL, hRm, hRd] using hmv
        | left =>
          rw [TM0.step_of_eq_left hMq, Option.some.injEq] at hstep; subst hstep
          have htb : tmBlock q a =
              mulAddBlock (tmSlot q a) true (encSym a) (tmSlot q a + mulAddLen) ++
                divModBlock (tmSlot q a + mulAddLen) false (fun r => tmSlot q' (decSym r)) := by
            unfold tmBlock; rw [hMq]
          have hmv := baseCM3_move_step (c := true) (v1 := encList R) (v2 := encList L) htb
          have hR : symBase * encList R + encSym a = encList (a :: R) := by
            rw [encList_cons]; omega
          have hLm : decSym (encList L % symBase) = L.headI := by rw [encList_mod, decSym_encSym]
          have hLd : encList L / symBase = encList L.tail := encList_div L
          simpa [enc, TM0.cfgOf, encBlank_mk, mkCfg, hR, hLm, hLd] using hmv

/-! ### Shifting `baseCM3` and prepending the input tape loader -/

private def shiftCM3Instr (off : ℕ) : CM3Instr → CM3Instr
  | .halt => .halt
  | .inc c next => .inc c (off + next)
  | .branch c onDec onZero => .branch c (off + onDec) (off + onZero)

private def shiftCM3 (off : ℕ) (P : CM3Prog) : CM3Prog := P.map (shiftCM3Instr off)

private noncomputable def loaderPrefix (l : List ΓU) : CM3Prog :=
  let Rrev := l.tail.reverse
  let k := Rrev.length
  let off := k * mulAddLen + 2
  ((List.range k).flatMap fun i =>
    mulAddBlock (i * mulAddLen) true (encSym (Rrev.getD i default)) ((i + 1) * mulAddLen)) ++
  [.inc 2 (k * mulAddLen + 1),
   .branch 2 (off + tmSlot default l.headI) (off + tmSlot default l.headI)]

private lemma loaderPrefix_length (l : List ΓU) :
    (loaderPrefix l).length = l.tail.length * mulAddLen + 2 := by
  unfold loaderPrefix
  rw [List.length_append, flatMap_fixed_length _ mulAddLen (fun _ => mulAddBlock_length ..)]
  simp [mul_comm]

private noncomputable def tm0ListToCM3 (l : List ΓU) : CM3Prog :=
  let pref := loaderPrefix l
  pref ++ shiftCM3 pref.length baseCM3

private lemma tm0ListToCM3_valid (l : List ΓU) : cm3ProgValid (tm0ListToCM3 l) := by
  have hbv := baseCM3_valid
  rw [cm3ProgValid_iff] at hbv ⊢
  set pref := loaderPrefix l
  set off := pref.length
  have hoff : off = l.tail.length * mulAddLen + 2 := loaderPrefix_length l
  have hlen : (tm0ListToCM3 l).length = off + baseCM3.length := by
    simp [tm0ListToCM3, pref, off, shiftCM3]
  rw [hlen]
  refine ⟨by omega, fun q hq => ?_⟩
  set x := (tm0ListToCM3 l)[q]?.getD .halt
  have hmem : x ∈ tm0ListToCM3 l := by
    change (tm0ListToCM3 l)[q]?.getD .halt ∈ tm0ListToCM3 l
    rw [List.getElem?_eq_getElem (by rw [hlen]; exact hq), Option.getD_some]
    exact List.getElem_mem _
  unfold tm0ListToCM3 at hmem; rw [List.mem_append] at hmem
  rcases hmem with hx | hx
  · unfold loaderPrefix at hx
    simp only [List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons,
      List.not_mem_nil, or_false, List.length_reverse] at hx
    rcases hx with ⟨i, hi, hxi⟩ | (h | h)
    · have hblk : i * mulAddLen + mulAddLen ≤ off + baseCM3.length := by
        have : (i + 1) * mulAddLen ≤ l.tail.length * mulAddLen :=
          Nat.mul_le_mul_right mulAddLen hi
        nlinarith
      have htgt : (i + 1) * mulAddLen < off + baseCM3.length := by
        have : (i + 1) * mulAddLen ≤ l.tail.length * mulAddLen :=
          Nat.mul_le_mul_right mulAddLen hi
        omega
      exact mulAddBlock_targets (i * mulAddLen) true _ ((i + 1) * mulAddLen) _ hblk htgt x hxi
    · rw [h]; dsimp only; omega
    · rw [h]
      have hslot : tmSlot default l.headI < baseCM3.length := by
        rw [baseCM3_length]; have := tmSlot_add_lt default l.headI; have := slotSize_ge_two; omega
      exact ⟨by omega, by omega⟩
  · unfold shiftCM3 at hx; rw [List.mem_map] at hx
    obtain ⟨y, hy, hyx⟩ := hx
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hy
    have hby := hbv.2 idx hidx
    rw [List.getElem?_eq_getElem hidx, Option.getD_some] at hby
    rw [← hyx]
    have hpref_off : (loaderPrefix l).length = off := rfl
    cases hyi : baseCM3[idx] with
    | halt => simp [shiftCM3Instr]
    | inc c next => rw [hyi] at hby; dsimp only at hby; simp [shiftCM3Instr, hpref_off]; omega
    | branch c d z => rw [hyi] at hby; dsimp only at hby; simp [shiftCM3Instr, hpref_off]; omega

private lemma tm0ListToCM3_halts_iff (l : List ΓU) :
    (∃ k cfg, detSteps (cm3Step (tm0ListToCM3 l)) k (0, 0, 0, 0) cfg ∧
      cm3IsHalt (tm0ListToCM3 l) cfg) ↔
    TM0.Halts M₀' l := by
  rw [← baseCM3_halts_iff l]
  set P := tm0ListToCM3 l
  set pref := loaderPrefix l
  set off := pref.length
  set Rrev := l.tail.reverse
  set k := Rrev.length
  have hoff : off = k * mulAddLen + 2 := by
    have := loaderPrefix_length l; simp only [k, Rrev, List.length_reverse] at *; exact this
  have hload_loop : ∀ r ≤ k,
      ∃ m, detSteps (cm3Step P) m (0, 0, 0, 0)
          (r * mulAddLen, 0, encRev (Rrev.take r), 0) ∧
        ∀ j < m, ∀ cfg, detSteps (cm3Step P) j (0, 0, 0, 0) cfg → ¬ cm3IsHalt P cfg := by
    intro r
    induction r with
    | zero => intro _; exact ⟨0, by simp [encRev], fun j hj => by omega⟩
    | succ r ih =>
      intro hr
      obtain ⟨m1, hm1, hno1⟩ := ih (by omega)
      have hget : ∀ j < mulAddLen, P[r * mulAddLen + j]? =
          (mulAddBlock (r * mulAddLen) true (encSym (Rrev.getD r default))
            ((r + 1) * mulAddLen))[j]? := by
        intro j hj
        have hlt_pref : r * mulAddLen + j < off := by
          have : (r + 1) * mulAddLen ≤ k * mulAddLen := Nat.mul_le_mul_right mulAddLen hr
          nlinarith
        change (pref ++ shiftCM3 off baseCM3)[r * mulAddLen + j]? = _
        rw [List.getElem?_append_left hlt_pref]
        unfold pref loaderPrefix
        have hlen_flat : ((List.range k).flatMap fun i =>
            mulAddBlock (i * mulAddLen) true (encSym (Rrev.getD i default))
              ((i + 1) * mulAddLen)).length = k * mulAddLen := by
          rw [flatMap_fixed_length _ mulAddLen (fun _ => mulAddBlock_length ..), mul_comm]
        rw [List.getElem?_append_left (by
          rw [hlen_flat]
          have : (r + 1) * mulAddLen ≤ k * mulAddLen := Nat.mul_le_mul_right mulAddLen hr
          nlinarith)]
        have hmul : r * mulAddLen + j = mulAddLen * r + j := by ring
        rw [hmul]
        exact flatMap_fixed_getElem _ mulAddLen (fun _ => mulAddBlock_length ..) k r j hr hj
      obtain ⟨m2, _, hm2, hinv2⟩ :=
        cm3_mulAddBlock_exec P (r * mulAddLen) true (encSym (Rrev.getD r default))
          ((r + 1) * mulAddLen) (Nat.le_of_lt (encSym_lt _)) hget (encRev (Rrev.take r)) 0
      simp only [mkCfg, ↓reduceIte] at hm2 hinv2
      have htake : encRev (Rrev.take (r + 1)) =
          symBase * encRev (Rrev.take r) + encSym (Rrev.getD r default) := by
        have hr_lt : r < Rrev.length := hr
        rw [List.take_succ_eq_append_getElem hr_lt]
        unfold encRev; rw [List.foldl_append]
        simp only [List.foldl_cons, List.foldl_nil, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hr_lt, Option.getD_some]
      rw [← htake] at hm2
      have hno2 : ∀ j < m2, ∀ cfg,
          detSteps (cm3Step P) j (r * mulAddLen, 0, encRev (Rrev.take r), 0) cfg →
            ¬ cm3IsHalt P cfg := by
        intro j hj cfg hst hH
        rw [cm3IsHalt_iff] at hH
        have hrange := hinv2 j hj cfg hst
        set j0 := cfg.1 - r * mulAddLen
        have hcj : cfg.1 = r * mulAddLen + j0 := by omega
        rw [hcj, hget j0 (by omega)] at hH
        have hmem : CM3Instr.halt ∈ mulAddBlock (r * mulAddLen) true
            (encSym (Rrev.getD r default)) ((r + 1) * mulAddLen) := by
          have hj0 : j0 < (mulAddBlock (r * mulAddLen) true
              (encSym (Rrev.getD r default)) ((r + 1) * mulAddLen)).length := by
            rw [mulAddBlock_length]; omega
          rw [List.getElem?_eq_getElem hj0, Option.some.injEq] at hH
          rw [← hH]; exact List.getElem_mem _
        exact mulAddBlock_no_halt _ _ _ _ _ hmem rfl
      exact ⟨m1 + m2, detSteps_add hm1 hm2, detSteps_add_inv hm1 hm2 hno1 hno2⟩
  obtain ⟨ml, hml, hnol⟩ := hload_loop k le_rfl
  have htake_all : encRev (Rrev.take k) = encList l.tail := by
    rw [List.take_length]; exact encRev_reverse l.tail
  rw [htake_all] at hml
  have hjmp0 : P[k * mulAddLen]? = some (.inc 2 (k * mulAddLen + 1)) := by
    change (pref ++ shiftCM3 off baseCM3)[k * mulAddLen]? = _
    rw [List.getElem?_append_left (by omega)]
    unfold pref loaderPrefix
    dsimp only
    have hlen_flat : ((List.range l.tail.reverse.length).flatMap fun i =>
        mulAddBlock (i * mulAddLen) true (encSym (l.tail.reverse.getD i default))
          ((i + 1) * mulAddLen)).length = k * mulAddLen := by
      rw [flatMap_fixed_length _ mulAddLen (fun _ => mulAddBlock_length ..), mul_comm]
    rw [List.getElem?_append_right (by rw [hlen_flat]), hlen_flat, Nat.sub_self]
    rfl
  have hjmp1 : P[k * mulAddLen + 1]? =
      some (.branch 2 (off + tmSlot default l.headI) (off + tmSlot default l.headI)) := by
    change (pref ++ shiftCM3 off baseCM3)[k * mulAddLen + 1]? = _
    rw [List.getElem?_append_left (by omega)]
    unfold pref loaderPrefix
    dsimp only
    have hlen_flat : ((List.range l.tail.reverse.length).flatMap fun i =>
        mulAddBlock (i * mulAddLen) true (encSym (l.tail.reverse.getD i default))
          ((i + 1) * mulAddLen)).length = k * mulAddLen := by
      rw [flatMap_fixed_length _ mulAddLen (fun _ => mulAddBlock_length ..), mul_comm]
    rw [List.getElem?_append_right (by rw [hlen_flat]; omega), hlen_flat, Nat.add_sub_cancel_left]
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero]
    have hk_eq : l.tail.reverse.length = k := rfl
    rw [hk_eq, ← hoff]
  have hst0 : cm3Step P (k * mulAddLen, 0, encList l.tail, 0) =
      some (k * mulAddLen + 1, 0, encList l.tail, 1) := by
    rw [cm3Step_eq, hjmp0]; simp [cm3Get_two, cm3Set_two]
  have hst1 : cm3Step P (k * mulAddLen + 1, 0, encList l.tail, 1) =
      some (off + tmSlot default l.headI, 0, encList l.tail, 0) := by
    rw [cm3Step_eq, hjmp1]; simp [cm3Get_two, cm3Set_two]
  have hjmp : detSteps (cm3Step P) 2 (k * mulAddLen, 0, encList l.tail, 0)
      (off + tmSlot default l.headI, 0, encList l.tail, 0) := ⟨_, hst0, _, hst1, rfl⟩
  have hnojmp : ∀ j < 2, ∀ cfg, detSteps (cm3Step P) j (k * mulAddLen, 0, encList l.tail, 0) cfg →
      ¬ cm3IsHalt P cfg := by
    intro j hj cfg hst hH; rw [cm3IsHalt_iff] at hH
    rcases j with _ | _ | j
    · cases hst; rw [hjmp0] at hH; cases hH
    · obtain ⟨c1, hs1, hr1⟩ := hst
      rw [hst0, Option.some.injEq] at hs1; subst hs1; cases hr1; rw [hjmp1] at hH; cases hH
    · omega
  have hboot := detSteps_add hml hjmp
  have hnoboot := detSteps_add_inv hml hjmp hnol hnojmp
  have hboot_iff :
      (∃ m cfg, detSteps (cm3Step P) m (0, 0, 0, 0) cfg ∧ cm3IsHalt P cfg) ↔
      (∃ m cfg, detSteps (cm3Step P) m (off + tmSlot default l.headI, 0, encList l.tail, 0) cfg ∧
        cm3IsHalt P cfg) := by
    constructor
    · rintro ⟨m, cfg, hm, hH⟩
      by_cases hlt : m < ml + 2
      · exact False.elim (hnoboot m hlt cfg hm hH)
      · obtain ⟨d, rfl⟩ : ∃ d, m = (ml + 2) + d := ⟨m - (ml + 2), by omega⟩
        obtain ⟨mid, h1, h2⟩ := detSteps_split hm
        have hmid := detSteps_unique h1 hboot; subst hmid
        exact ⟨d, cfg, h2, hH⟩
    · rintro ⟨m, cfg, hm, hH⟩; exact ⟨(ml + 2) + m, cfg, detSteps_add hboot hm, hH⟩
  rw [hboot_iff]
  let sh : CM3Cfg → CM3Cfg := fun ⟨q, c0, c1, c2⟩ => (off + q, c0, c1, c2)
  have hget_sh : ∀ q, P[off + q]? = (baseCM3[q]?).map (shiftCM3Instr off) := by
    intro q; change (pref ++ shiftCM3 off baseCM3)[off + q]? = _
    rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
    unfold shiftCM3; rw [List.getElem?_map]
  have hstep_sh : ∀ cfg, cm3Step P (sh cfg) = (cm3Step baseCM3 cfg).map sh := by
    rintro ⟨q, c0, c1, c2⟩
    rw [cm3Step_eq, cm3Step_eq]; dsimp only [sh]; rw [hget_sh q]
    cases h : baseCM3[q]? with
    | none => rfl
    | some ins =>
      cases ins with
      | halt => rfl
      | inc c next =>
        simp only [Option.map_some, shiftCM3Instr]
        rcases c with ⟨_ | _ | _ | _, hc⟩
        · have hc0 : (⟨0, hc⟩ : Fin 3) = 0 := rfl; simp [hc0, cm3Get_zero, cm3Set_zero]
        · have hc1 : (⟨1, hc⟩ : Fin 3) = 1 := rfl; simp [hc1, cm3Get_one, cm3Set_one]
        · have hc2 : (⟨2, hc⟩ : Fin 3) = 2 := rfl; simp [hc2, cm3Get_two, cm3Set_two]
        · omega
      | branch c onDec onZero =>
        simp only [Option.map_some, shiftCM3Instr]
        rcases c with ⟨_ | _ | _ | _, hc⟩
        · have hc0 : (⟨0, hc⟩ : Fin 3) = 0 := rfl
          simp only [hc0, cm3Get_zero, cm3Set_zero]; cases c0 <;> rfl
        · have hc1 : (⟨1, hc⟩ : Fin 3) = 1 := rfl
          simp only [hc1, cm3Get_one, cm3Set_one]; cases c1 <;> rfl
        · have hc2 : (⟨2, hc⟩ : Fin 3) = 2 := rfl
          simp only [hc2, cm3Get_two, cm3Set_two]; cases c2 <;> rfl
        · omega
  have hhalt_sh : ∀ cfg, cm3IsHalt P (sh cfg) ↔ cm3IsHalt baseCM3 cfg := by
    rintro ⟨q, c0, c1, c2⟩; rw [cm3IsHalt_iff, cm3IsHalt_iff]; dsimp only [sh]; rw [hget_sh q]
    cases h : baseCM3[q]? with
    | none => simp
    | some ins => cases ins <;> simp [shiftCM3Instr]
  have hsteps_sh : ∀ m a b,
      detSteps (cm3Step P) m (sh a) b ↔ ∃ b0, b = sh b0 ∧ detSteps (cm3Step baseCM3) m a b0 := by
    intro m; induction m with
    | zero =>
      intro a b; constructor
      · intro h; cases h; exact ⟨a, rfl, rfl⟩
      · rintro ⟨b0, rfl, h⟩; cases h; rfl
    | succ m ih =>
      intro a b; constructor
      · rintro ⟨c1, hs1, hr⟩; rw [hstep_sh a] at hs1
        cases h0 : cm3Step baseCM3 a with
        | none => rw [h0] at hs1; cases hs1
        | some a1 =>
          rw [h0, Option.map_some, Option.some.injEq] at hs1; subst hs1
          obtain ⟨b0, rfl, hb0⟩ := (ih a1 b).mp hr; exact ⟨b0, rfl, a1, h0, hb0⟩
      · rintro ⟨b0, rfl, a1, h0, hb0⟩
        refine ⟨sh a1, ?_, (ih a1 (sh b0)).mpr ⟨b0, rfl, hb0⟩⟩; rw [hstep_sh a, h0]; rfl
  constructor
  · rintro ⟨m, b, hm, hH⟩
    obtain ⟨b0, rfl, hb0⟩ := (hsteps_sh m (tmSlot default l.headI, 0, encList l.tail, 0) b).mp hm
    exact ⟨m, b0, hb0, (hhalt_sh b0).mp hH⟩
  · rintro ⟨m, b0, hb0, hH⟩
    exact ⟨m, sh b0, (hsteps_sh m (tmSlot default l.headI, 0, encList l.tail, 0) (sh b0)).mpr
      ⟨b0, rfl, hb0⟩, (hhalt_sh b0).mpr hH⟩

/-! ### Primitive recursiveness of the universal reduction -/

private lemma primrec_mulAddBlock {α : Type*} [Primcodable α]
    {fb fd ft : α → ℕ} (c : Bool) (hb : Primrec fb) (hd : Primrec fd) (ht : Primrec ft) :
    Primrec fun a => mulAddBlock (fb a) c (fd a) (ft a) := by
  have h1 : Primrec fun a =>
      [CM3Instr.branch (finOfBool c) (fb a + 1) (fb a + symBase + 1 + (symBase - fd a))] :=
    Primrec.list_cons.comp
      (CM3Instr.primrec_branch (Primrec.const (finOfBool c))
        (Primrec.nat_add.comp hb (Primrec.const 1))
        (Primrec.nat_add.comp
          (Primrec.nat_add.comp (Primrec.nat_add.comp hb (Primrec.const symBase)) (Primrec.const 1))
          (Primrec.nat_sub.comp (Primrec.const symBase) hd)))
      (Primrec.const [])
  have h2 : Primrec fun a =>
      (List.range symBase).map fun i =>
        CM3Instr.inc 2 (if i + 1 < symBase then fb a + 2 + i else fb a) := by
    refine Primrec.list_map (Primrec.const (List.range symBase)) ?_
    have hi1 : Primrec fun p : α × ℕ => p.2 + 1 := Primrec.succ.comp Primrec.snd
    have hb' : Primrec fun p : α × ℕ => fb p.1 := hb.comp Primrec.fst
    exact (CM3Instr.primrec_inc (Primrec.const 2)
      (Primrec.ite (Primrec.nat_lt.comp hi1 (Primrec.const symBase))
        (Primrec.nat_add.comp (Primrec.nat_add.comp hb' (Primrec.const 2)) Primrec.snd) hb')).to₂
  have h3 : Primrec fun a =>
      (List.range symBase).map fun i => CM3Instr.inc 2 (fb a + symBase + 2 + i) := by
    refine Primrec.list_map (Primrec.const (List.range symBase)) ?_
    have hb' : Primrec fun p : α × ℕ => fb p.1 := hb.comp Primrec.fst
    exact (CM3Instr.primrec_inc (Primrec.const 2)
      (Primrec.nat_add.comp
        (Primrec.nat_add.comp (Primrec.nat_add.comp hb' (Primrec.const symBase)) (Primrec.const 2))
        Primrec.snd)).to₂
  have h4 : Primrec fun a =>
      [CM3Instr.branch 2 (fb a + 2 * symBase + 2) (ft a),
       CM3Instr.inc (finOfBool c) (fb a + 2 * symBase + 1)] :=
    Primrec.list_cons.comp
      (CM3Instr.primrec_branch (Primrec.const 2)
        (Primrec.nat_add.comp (Primrec.nat_add.comp hb (Primrec.const (2 * symBase)))
          (Primrec.const 2)) ht)
      (Primrec.list_cons.comp
        (CM3Instr.primrec_inc (Primrec.const (finOfBool c))
          (Primrec.nat_add.comp (Primrec.nat_add.comp hb (Primrec.const (2 * symBase)))
            (Primrec.const 1)))
        (Primrec.const []))
  exact Primrec.list_append.comp
    (Primrec.list_append.comp (Primrec.list_append.comp h1 h2) h3) h4

private lemma primrec_shiftCM3 : Primrec₂ shiftCM3 := by
  change Primrec fun p : ℕ × CM3Prog => p.2.map (shiftCM3Instr p.1)
  refine Primrec.list_map Primrec.snd ?_
  change Primrec fun q : (ℕ × CM3Prog) × CM3Instr => shiftCM3Instr q.1.1 q.2
  have hinc : Primrec fun r : ((ℕ × CM3Prog) × CM3Instr) × (Fin 3 × ℕ) =>
      CM3Instr.inc r.2.1 (r.1.1.1 + r.2.2) :=
    CM3Instr.primrec_inc (Primrec.fst.comp Primrec.snd)
      (Primrec.nat_add.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
        (Primrec.snd.comp Primrec.snd))
  have hbr : Primrec fun r : ((ℕ × CM3Prog) × CM3Instr) × (Fin 3 × ℕ × ℕ) =>
      CM3Instr.branch r.2.1 (r.1.1.1 + r.2.2.1) (r.1.1.1 + r.2.2.2) := by
    have hoff : Primrec fun r : ((ℕ × CM3Prog) × CM3Instr) × (Fin 3 × ℕ × ℕ) => r.1.1.1 :=
      Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
    exact CM3Instr.primrec_branch (Primrec.fst.comp Primrec.snd)
      (Primrec.nat_add.comp hoff (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
      (Primrec.nat_add.comp hoff (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  exact (CM3Instr.primrec_casesOn (f := fun q : (ℕ × CM3Prog) × CM3Instr => q.2) Primrec.snd
    (Primrec.const CM3Instr.halt) hinc.to₂ hbr.to₂).of_eq fun q => by cases q.2 <;> rfl

private lemma primrec_tm0ListToCM3 : Primrec tm0ListToCM3 := by
  have hencSym : Primrec encSym := Primrec.dom_finite encSym
  have hslot0 : Primrec fun a : ΓU => tmSlot default a := Primrec.dom_finite _
  have hpref : Primrec loaderPrefix := by
    have hRrev : Primrec fun l : List ΓU => l.tail.reverse :=
      Primrec.list_reverse.comp Primrec.list_tail
    have hk : Primrec fun l : List ΓU => l.tail.reverse.length :=
      Primrec.list_length.comp hRrev
    have hoff : Primrec fun l : List ΓU => l.tail.reverse.length * mulAddLen + 2 :=
      Primrec.nat_add.comp (Primrec.nat_mul.comp hk (Primrec.const mulAddLen)) (Primrec.const 2)
    have hflat : Primrec fun l : List ΓU =>
        (List.range l.tail.reverse.length).flatMap fun i =>
          mulAddBlock (i * mulAddLen) true
            (encSym (l.tail.reverse.getD i default)) ((i + 1) * mulAddLen) := by
      refine Primrec.list_flatMap (Primrec.list_range.comp hk) ?_
      change Primrec fun p : List ΓU × ℕ =>
        mulAddBlock (p.2 * mulAddLen) true
          (encSym (p.1.tail.reverse.getD p.2 default)) ((p.2 + 1) * mulAddLen)
      have hgetD : Primrec fun p : List ΓU × ℕ => p.1.tail.reverse.getD p.2 default :=
        (Primrec.option_getD.comp
          (Primrec.list_getElem?.comp (hRrev.comp Primrec.fst) Primrec.snd)
          (Primrec.const (default : ΓU))).of_eq fun p => by
            simp [List.getD_eq_getElem?_getD]
      exact primrec_mulAddBlock true
        (Primrec.nat_mul.comp Primrec.snd (Primrec.const mulAddLen))
        (hencSym.comp hgetD)
        (Primrec.nat_mul.comp (Primrec.succ.comp Primrec.snd) (Primrec.const mulAddLen))
    have htgt : Primrec fun l : List ΓU =>
        l.tail.reverse.length * mulAddLen + 2 + tmSlot default l.headI :=
      Primrec.nat_add.comp hoff (hslot0.comp Primrec.list_headI)
    have hjmp : Primrec fun l : List ΓU =>
        [CM3Instr.inc 2 (l.tail.reverse.length * mulAddLen + 1),
         CM3Instr.branch 2 (l.tail.reverse.length * mulAddLen + 2 + tmSlot default l.headI)
           (l.tail.reverse.length * mulAddLen + 2 + tmSlot default l.headI)] :=
      Primrec.list_cons.comp
        (CM3Instr.primrec_inc (Primrec.const 2)
          (Primrec.nat_add.comp (Primrec.nat_mul.comp hk (Primrec.const mulAddLen))
            (Primrec.const 1)))
        (Primrec.list_cons.comp (CM3Instr.primrec_branch (Primrec.const 2) htgt htgt)
          (Primrec.const []))
    exact Primrec.list_append.comp hflat hjmp
  exact Primrec.list_append.comp hpref
    (primrec_shiftCM3.comp (Primrec.list_length.comp hpref) (Primrec.const baseCM3))

private noncomputable def ofTM0Input (n : ℕ) : MinskyMachine :=
  cm3ToMinsky (tm0ListToCM3 (Turing.TM0.Universal.input n))

private lemma primrec_ofTM0Input : Primrec ofTM0Input :=
  primrec_cm3ToMinsky.comp (primrec_tm0ListToCM3.comp Turing.TM0.Universal.primrec_input)

private lemma valid_ofTM0Input (n : ℕ) : (ofTM0Input n).Valid :=
  cm3ToMinsky_valid _ (tm0ListToCM3_valid _)

private lemma ofTM0Input_halts_iff (n : ℕ) :
    (ofTM0Input n).Halts ↔ ((Denumerable.ofNat Nat.Partrec.Code n).eval 0).Dom := by
  unfold ofTM0Input
  rw [cm3ToMinsky_halts_iff _ (tm0ListToCM3_valid _), tm0ListToCM3_halts_iff,
    ← TM0.eval_dom_iff, Turing.TM0.Universal.eval_dom_iff]

/-! ### Main undecidability theorems -/

/-- Any predicate `P` that reduces from the halting problem for valid 2-counter Minsky machines via
a primitive-recursive function `red` is undecidable. -/
theorem not_computablePred_of_valid_minsky_reduction {α : Type*} [Primcodable α]
    {P : α → Prop} {red : MinskyMachine → α}
    (hred : Primrec red) (hiff : ∀ M, M.Valid → (M.Halts ↔ P (red M))) :
    ¬ ComputablePred P := by
  intro hP
  apply ComputablePred.halting_problem 0
  obtain ⟨f, hf, hfeq⟩ := ComputablePred.computable_iff.mp hP
  have hcomp : ComputablePred fun c : Nat.Partrec.Code =>
      (f (red (ofTM0Input (Encodable.encode c))) : Prop) :=
    ComputablePred.computable_iff.mpr
      ⟨_, hf.comp (hred.comp (primrec_ofTM0Input.comp Primrec.encode)).to_comp, rfl⟩
  refine hcomp.of_eq fun c => ?_
  have hPeq : P (red (ofTM0Input (Encodable.encode c))) ↔
      (f (red (ofTM0Input (Encodable.encode c))) : Prop) := by rw [hfeq]
  rw [← hPeq, ← hiff _ (valid_ofTM0Input _), ofTM0Input_halts_iff, Denumerable.ofNat_encode]

/-- The halting problem for 2-counter Minsky machines is undecidable. -/
theorem not_computablePred_minsky_halts : ¬ ComputablePred MinskyMachine.Halts :=
  not_computablePred_of_valid_minsky_reduction Primrec.id fun _ _ => Iff.rfl

end Papers.arxiv_2307_04499
