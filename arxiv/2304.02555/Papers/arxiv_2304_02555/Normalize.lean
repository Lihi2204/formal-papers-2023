module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mika Göös, Artur Riazanov, Anastasia
   Sofronova, Dmitry Sokolov, "Top-Down Lower Bounds for Depth-Four Circuits", arXiv:2304.02555,
   https://arxiv.org/abs/2304.02555. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.Circuit.Basic
public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Computability.Circuit.Boolean.AltFormula
public import CslibFrontier.Computability.Circuit.Boolean.Unbounded
public import CslibFrontier.Computability.Circuit.Depth
public import CslibFrontier.Foundations.Data.BitString.Parity
public import Papers.arxiv_2304_02555.Defs
import CslibFrontier.Computability.Circuit.Program

/-!
# Depth-4 Circuit Normalization to Alternating `Π₄` Formulas

Converts any unbounded fan-in DAG circuit `C : Circuit Unbounded.signature n 1` of AND/OR depth at
most `4` computing `parity n` (`n ≥ 1`) into a `Π₄` alternating formula (`AltFormula n 4`, root
`.and`) computing `parity n` with layer fan-in at most `(C.size + n + 1) ^ 4`.

## Main definitions

* `Papers.arxiv_2304_02555.padBottom`: depth-increasing bottom padding of an `AltFormula`.

## Main results

* `Papers.arxiv_2304_02555.eval_padBottom`: `padBottom` preserves formula evaluation.
* `Papers.arxiv_2304_02555.exists_pi4_of_sigma4_parity`: converts a `Σ₄` parity formula into a
  `Π₄` parity formula of identical fan-in bound by negating and flipping one input bit.
* `Papers.arxiv_2304_02555.exists_pi4_of_depth_four_circuit`: normalizes any unbounded fan-in
  depth-4 DAG circuit computing `parity n` into a `Π₄` formula with `Pi4FanInAtMost
  ((C.size + n + 1) ^ 4)`.
-/

public section

namespace Papers.arxiv_2304_02555

open Finset Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean Cslib.Logic.PL

section CircuitNormalization

variable {n : ℕ}

/-- Uniform fan-in bound `B` at every gate layer of an `AltFormula n d`. -/
private def MaxFanIn (B : ℕ) : {d : ℕ} → AltFormula n d → Prop
  | 0, _ => True
  | _ + 1, fs => fs.length ≤ B ∧ ∀ f ∈ fs, MaxFanIn B f

private theorem MaxFanIn.mono {B₁ B₂ : ℕ} (hB : B₁ ≤ B₂) {d : ℕ} {f : AltFormula n d}
    (hf : MaxFanIn B₁ f) : MaxFanIn B₂ f := by
  induction d with
  | zero => trivial
  | succ d ih => exact ⟨hf.1.trans hB, fun g hg => ih (hf.2 g hg)⟩

private theorem pi4FanInAtMost_of_maxFanIn {B : ℕ} {piF : AltFormula n 4}
    (h : MaxFanIn B piF) : Pi4FanInAtMost B piF := by
  rw [pi4FanInAtMost_iff]
  refine ⟨h.1, fun sigmaF hS => ?_⟩
  have hS' := h.2 sigmaF hS
  refine ⟨hS'.1, fun cnfF hG => (hS'.2 cnfF hG).1⟩

/-- Pad an alternating formula at the bottom by wrapping every literal `l` as `[l]`. -/
def padBottom : {d : ℕ} → AltFormula n d → AltFormula n (d + 1)
  | 0, l => [l]
  | _ + 1, fs => fs.map padBottom

/-- Bottom padding preserves evaluation of an `AltFormula`. -/
theorem eval_padBottom {d : ℕ} (op : AltOp) (f : AltFormula n d) (x : BitString n) :
    AltFormula.eval op (padBottom f) x = AltFormula.eval op f x := by
  induction d generalizing op with
  | zero =>
    cases op <;> simp [padBottom, AltFormula.eval]
  | succ d ih =>
    cases op with
    | and =>
      change (f.map padBottom).all (fun g => AltFormula.eval .or g x) =
        f.all (fun g => AltFormula.eval .or g x)
      simp [List.all_map, Function.comp_def, ih .or]
    | or =>
      change (f.map padBottom).any (fun g => AltFormula.eval .and g x) =
        f.any (fun g => AltFormula.eval .and g x)
      simp [List.any_map, Function.comp_def, ih .and]

private theorem maxFanIn_padBottom {B d : ℕ} (hB : 1 ≤ B) {f : AltFormula n d}
    (hf : MaxFanIn B f) : MaxFanIn B (padBottom f) := by
  induction d with
  | zero => exact ⟨by simpa [padBottom] using hB, fun _ _ => trivial⟩
  | succ d ih =>
    refine ⟨by simpa [padBottom] using hf.1, fun g hg => ?_⟩
    obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hg
    exact ih (hf.2 g₀ hg₀)

private theorem length_flatten_le_mul {α : Type*} {B : ℕ} (ls : List (List α))
    (h : ∀ l ∈ ls, l.length ≤ B) : ls.flatten.length ≤ ls.length * B := by
  induction ls with
  | nil => simp
  | cons l ls ih =>
    simp only [List.flatten_cons, List.length_append, List.length_cons]
    have hl : l.length ≤ B := h l (List.mem_cons_self ..)
    have hrest : ls.flatten.length ≤ ls.length * B :=
      ih fun l' hl' => h l' (List.mem_cons_of_mem l hl')
    rw [Nat.add_mul, Nat.one_mul]
    omega

/-- Signed evaluation of a wire `w` with polarity `s` (`true` = positive, `false` = negated). -/
private def signedWireVal {g : ℕ} (p : Program Unbounded.signature n g) (w : Wire n g) (s : Bool)
    (x : BitString n) : Bool :=
  (p.trace Unbounded.interpretation x w) == s

private theorem signedWireVal_not_sign {g : ℕ} (p : Program Unbounded.signature n g)
    (w : Wire n g) (s : Bool) (x : BitString n) :
    signedWireVal p w (!s) x = !signedWireVal p w s x := by
  simp only [signedWireVal]
  cases p.trace Unbounded.interpretation x w <;> cases s <;> rfl

/-- Core inductive normalization: every wire `w` of AND/OR depth `≤ d` and either polarity `s` is
computed by some `AltFormula n d` (for some root `op : AltOp`) with `MaxFanIn ((g + n + 1) ^ d)`.
-/
private theorem exists_altFormula_of_wireDepthWith_le {g : ℕ}
    (p : Program Unbounded.signature n g) :
    ∀ d : ℕ, ∀ (w : Wire n g), p.wireDepthsWith Unbounded.andOrCost w ≤ d →
      ∀ s : Bool, ∃ (op : AltOp) (f : AltFormula n d),
        MaxFanIn ((g + n + 1) ^ d) f ∧
        ∀ x : BitString n, AltFormula.eval op f x = signedWireVal p w s x := by
  set K : ℕ := g + n + 1
  have hK1 : 1 ≤ K := by omega
  intro d
  induction d with
  | zero =>
    intro w
    refine p.wire_induction (P := fun w => p.wireDepthsWith Unbounded.andOrCost w ≤ 0 →
      ∀ s : Bool, ∃ (op : AltOp) (f : AltFormula n 0),
        MaxFanIn (K ^ 0) f ∧ ∀ x, AltFormula.eval op f x = signedWireVal p w s x) ?_ ?_ w
    · intro i _ s
      refine ⟨.and, (i, s), trivial, fun x => ?_⟩
      simp [AltFormula.eval, Literal.eval, signedWireVal, Program.trace]
    · intro k ih hk s
      cases hop : (p.lines k).op with
      | not =>
        have harg_depth : p.wireDepthsWith Unbounded.andOrCost
            ((p.lines k).wires ⟨0, by simp [hop]⟩) ≤ 0 := by
          have h1 := p.wireDepthsWith_lines_add_le Unbounded.andOrCost k ⟨0, by simp [hop]⟩
          simp only [hop, Unbounded.andOrCost_not, add_zero] at h1
          exact h1.trans hk
        obtain ⟨op, f, hf, heval⟩ := ih ⟨0, by simp [hop]⟩ harg_depth (!s)
        refine ⟨op, f, hf, fun x => ?_⟩
        rw [heval x, signedWireVal_not_sign]
        simp only [signedWireVal, Program.trace_gate, Unbounded.interpretation_of_op_eq_not hop]
        cases p.trace Unbounded.interpretation x ((p.lines k).wires ⟨0, by simp [hop]⟩) <;>
          cases s <;> rfl
      | and m =>
        have h1 := p.cost_le_depthsWith Unbounded.andOrCost k
        simp only [hop, Unbounded.andOrCost_and] at h1
        have : p.depthsWith Unbounded.andOrCost k ≤ 0 := hk
        omega
      | or m =>
        have h1 := p.cost_le_depthsWith Unbounded.andOrCost k
        simp only [hop, Unbounded.andOrCost_or] at h1
        have : p.depthsWith Unbounded.andOrCost k ≤ 0 := hk
        omega
  | succ d ih_d =>
    have hKd1 : 1 ≤ K ^ d := Nat.one_le_pow d K hK1
    have hKd_le : K ^ d ≤ K ^ (d + 1) := by
      rw [pow_succ]; exact Nat.le_mul_of_pos_right _ hK1
    intro w
    refine p.wire_induction (P := fun w => p.wireDepthsWith Unbounded.andOrCost w ≤ d + 1 →
      ∀ s : Bool, ∃ (op : AltOp) (f : AltFormula n (d + 1)),
        MaxFanIn (K ^ (d + 1)) f ∧ ∀ x, AltFormula.eval op f x = signedWireVal p w s x) ?_ ?_ w
    · intro i _ s
      obtain ⟨op, f, hf, heval⟩ := ih_d (.input i) (by simp) s
      refine ⟨op, padBottom f, (maxFanIn_padBottom hKd1 hf).mono hKd_le, fun x => ?_⟩
      rw [eval_padBottom, heval]
    · intro k ih_w hk s
      cases hop : (p.lines k).op with
      | not =>
        have harg_depth : p.wireDepthsWith Unbounded.andOrCost
            ((p.lines k).wires ⟨0, by simp [hop]⟩) ≤ d + 1 := by
          have h1 := p.wireDepthsWith_lines_add_le Unbounded.andOrCost k ⟨0, by simp [hop]⟩
          simp only [hop, Unbounded.andOrCost_not, add_zero] at h1
          exact h1.trans hk
        obtain ⟨op, f, hf, heval⟩ := ih_w ⟨0, by simp [hop]⟩ harg_depth (!s)
        refine ⟨op, f, hf, fun x => ?_⟩
        rw [heval x, signedWireVal_not_sign]
        simp only [signedWireVal, Program.trace_gate, Unbounded.interpretation_of_op_eq_not hop]
        cases p.trace Unbounded.interpretation x ((p.lines k).wires ⟨0, by simp [hop]⟩) <;>
          cases s <;> rfl
      | and m =>
        -- Deduplicate the input wires of gate k into a Finset of size ≤ n + g < K.
        let W : Finset (Wire n g) := univ.image (p.lines k).wires
        have hW_card : #W ≤ K := by
          have hcard_wire : Fintype.card (Wire n g) = n + g := by
            have e : Wire n g ≃ Fin n ⊕ Fin g :=
              { toFun := fun w => match w with | .input i => .inl i | .gate j => .inr j
                invFun := fun u => match u with | .inl i => .input i | .inr j => .gate j
                left_inv := fun w => by cases w <;> rfl
                right_inv := fun u => by cases u <;> rfl }
            rw [Fintype.card_congr e, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
          have hle := card_le_univ W
          omega
        have hW_depth : ∀ u ∈ W, p.wireDepthsWith Unbounded.andOrCost u ≤ d := by
          intro u hu
          obtain ⟨a, _, rfl⟩ := mem_image.mp hu
          have h1 := p.wireDepthsWith_lines_add_le Unbounded.andOrCost k a
          simp only [hop, Unbounded.andOrCost_and] at h1
          have : p.depthsWith Unbounded.andOrCost k ≤ d + 1 := hk
          omega
        -- Effective root op: `.and` if `s = true`, `.or` if `s = false` (by De Morgan).
        let opRoot : AltOp := if s then .and else .or
        choose op_u f_u hf_u heval_u using fun (u : Wire n g) (hu : u ∈ W) =>
          ih_d u (hW_depth u hu) s
        let childList (u : {u // u ∈ W}) : List (AltFormula n d) :=
          match d, f_u u.1 u.2, op_u u.1 u.2 with
          | 0, l, _ => [l]
          | _ + 1, fs, opu => if opu = opRoot then fs.map padBottom else [fs]
        have hchild_len : ∀ u : {u // u ∈ W}, (childList u).length ≤ K ^ d := fun u => by
          cases d with
          | zero => simp [childList]
          | succ d' =>
            dsimp only [childList]
            split_ifs
            · simpa using (hf_u u.1 u.2).1
            · simpa using hKd1
        have hchild_fanin : ∀ u : {u // u ∈ W}, ∀ c ∈ childList u, MaxFanIn (K ^ (d + 1)) c := by
          intro u c hc
          cases d with
          | zero => trivial
          | succ d' =>
            dsimp only [childList] at hc
            split_ifs at hc
            · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
              exact (maxFanIn_padBottom hKd1 ((hf_u u.1 u.2).2 c₀ hc₀)).mono hKd_le
            · obtain rfl := List.mem_singleton.mp hc
              exact (hf_u u.1 u.2).mono hKd_le
        have hchild_eval : ∀ (u : {u // u ∈ W}) (x : BitString n),
            AltFormula.eval (d := d + 1) opRoot (childList u) x =
              signedWireVal p u.1 s x := by
          intro u x
          cases d with
          | zero =>
            rw [← heval_u u.1 u.2 x]
            cases opRoot <;> cases op_u u.1 u.2 <;> simp [childList, AltFormula.eval]
          | succ d' =>
            rw [← heval_u u.1 u.2 x]
            dsimp only [childList]
            split_ifs with heq
            · rw [heq]
              exact eval_padBottom opRoot (f_u u.1 u.2) x
            · have hdual : op_u u.1 u.2 = opRoot.dual := by
                cases h1 : op_u u.1 u.2 <;> cases h2 : opRoot <;> simp_all [AltOp.dual]
              rw [hdual]
              cases opRoot <;> simp [AltFormula.eval, AltOp.dual]
        let flat : AltFormula n (d + 1) := (W.attach.toList.map childList).flatten
        refine ⟨opRoot, flat, ?_, ?_⟩
        · refine ⟨?_, ?_⟩
          · have hlen := length_flatten_le_mul (W.attach.toList.map childList) fun l hl => by
              obtain ⟨u, _, rfl⟩ := List.mem_map.mp hl
              exact hchild_len u
            have hWlen : (W.attach.toList.map childList).length = #W := by simp
            rw [hWlen] at hlen
            calc flat.length ≤ #W * K ^ d := hlen
              _ ≤ K * K ^ d := Nat.mul_le_mul_right _ hW_card
              _ = K ^ (d + 1) := by rw [pow_succ, mul_comm]
          · intro c hc
            obtain ⟨l, hl, hcl⟩ := List.mem_flatten.mp hc
            obtain ⟨u, _, rfl⟩ := List.mem_map.mp hl
            exact hchild_fanin u c hcl
        · intro x
          rw [Bool.eq_iff_iff]
          cases s with
          | true =>
            simp only [opRoot, ↓reduceIte, flat, AltFormula.eval, List.all_flatten, List.all_map,
              List.all_eq_true, Function.comp_def, Finset.mem_toList, mem_attach, forall_true_left,
              Subtype.forall]
            have hlhs : (∀ (u : Wire n g) (hu : u ∈ W),
                ∀ f ∈ childList ⟨u, hu⟩, AltFormula.eval .or f x = true) ↔
                ∀ u ∈ W, signedWireVal p u true x = true := by
              refine forall₂_congr fun u hu => ?_
              have := hchild_eval ⟨u, hu⟩ x
              simpa [opRoot, AltFormula.eval, List.all_eq_true] using congrArg (· = true) this
            rw [hlhs]
            simp only [signedWireVal, beq_true, Program.trace_gate,
              Unbounded.interpretation_of_op_eq_and hop]
            constructor
            · intro h a
              exact h _ (mem_image_of_mem _ (mem_univ a))
            · intro h u hu
              obtain ⟨a, _, rfl⟩ := mem_image.mp hu
              exact h a
          | false =>
            simp only [opRoot, Bool.false_eq_true, ↓reduceIte, flat, AltFormula.eval,
              List.any_flatten, List.any_map, List.any_eq_true, Function.comp_def,
              Finset.mem_toList, mem_attach, true_and, Subtype.exists]
            have hlhs : (∃ (u : Wire n g) (hu : u ∈ W),
                ∃ f ∈ childList ⟨u, hu⟩, AltFormula.eval .and f x = true) ↔
                ∃ u ∈ W, signedWireVal p u false x = true := by
              constructor
              · rintro ⟨u, hu, h⟩
                have hc : (∃ f ∈ childList ⟨u, hu⟩, AltFormula.eval .and f x = true) ↔
                    signedWireVal p u false x = true := by
                  simpa [opRoot, AltFormula.eval, List.any_eq_true] using
                    congrArg (· = true) (hchild_eval ⟨u, hu⟩ x)
                exact ⟨u, hu, hc.mp h⟩
              · rintro ⟨u, hu, h⟩
                have hc : (∃ f ∈ childList ⟨u, hu⟩, AltFormula.eval .and f x = true) ↔
                    signedWireVal p u false x = true := by
                  simpa [opRoot, AltFormula.eval, List.any_eq_true] using
                    congrArg (· = true) (hchild_eval ⟨u, hu⟩ x)
                exact ⟨u, hu, hc.mpr h⟩
            rw [hlhs]
            simp only [signedWireVal, beq_false, Bool.not_eq_true', Program.trace_gate]
            have hnot_and :
                (Unbounded.interpretation (p.lines k).op
                  (fun a => p.trace Unbounded.interpretation x ((p.lines k).wires a)) = false) ↔
                ∃ a, p.trace Unbounded.interpretation x ((p.lines k).wires a) = false := by
              rw [← Bool.not_eq_true, Unbounded.interpretation_of_op_eq_and hop]
              push Not
              simp [Bool.not_eq_true]
            rw [hnot_and]
            constructor
            · rintro ⟨u, hu, huf⟩
              obtain ⟨a, _, rfl⟩ := mem_image.mp hu
              exact ⟨a, huf⟩
            · rintro ⟨a, haf⟩
              exact ⟨_, mem_image_of_mem _ (mem_univ a), haf⟩
      | or m =>
        let W : Finset (Wire n g) := univ.image (p.lines k).wires
        have hW_card : #W ≤ K := by
          have hcard_wire : Fintype.card (Wire n g) = n + g := by
            have e : Wire n g ≃ Fin n ⊕ Fin g :=
              { toFun := fun w => match w with | .input i => .inl i | .gate j => .inr j
                invFun := fun u => match u with | .inl i => .input i | .inr j => .gate j
                left_inv := fun w => by cases w <;> rfl
                right_inv := fun u => by cases u <;> rfl }
            rw [Fintype.card_congr e, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
          have hle := card_le_univ W
          omega
        have hW_depth : ∀ u ∈ W, p.wireDepthsWith Unbounded.andOrCost u ≤ d := by
          intro u hu
          obtain ⟨a, _, rfl⟩ := mem_image.mp hu
          have h1 := p.wireDepthsWith_lines_add_le Unbounded.andOrCost k a
          simp only [hop, Unbounded.andOrCost_or] at h1
          have : p.depthsWith Unbounded.andOrCost k ≤ d + 1 := hk
          omega
        let opRoot : AltOp := if s then .or else .and
        choose op_u f_u hf_u heval_u using fun (u : Wire n g) (hu : u ∈ W) =>
          ih_d u (hW_depth u hu) s
        let childList (u : {u // u ∈ W}) : List (AltFormula n d) :=
          match d, f_u u.1 u.2, op_u u.1 u.2 with
          | 0, l, _ => [l]
          | _ + 1, fs, opu => if opu = opRoot then fs.map padBottom else [fs]
        have hchild_len : ∀ u : {u // u ∈ W}, (childList u).length ≤ K ^ d := fun u => by
          cases d with
          | zero => simp [childList]
          | succ d' =>
            dsimp only [childList]
            split_ifs
            · simpa using (hf_u u.1 u.2).1
            · simpa using hKd1
        have hchild_fanin : ∀ u : {u // u ∈ W}, ∀ c ∈ childList u, MaxFanIn (K ^ (d + 1)) c := by
          intro u c hc
          cases d with
          | zero => trivial
          | succ d' =>
            dsimp only [childList] at hc
            split_ifs at hc
            · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
              exact (maxFanIn_padBottom hKd1 ((hf_u u.1 u.2).2 c₀ hc₀)).mono hKd_le
            · obtain rfl := List.mem_singleton.mp hc
              exact (hf_u u.1 u.2).mono hKd_le
        have hchild_eval : ∀ (u : {u // u ∈ W}) (x : BitString n),
            AltFormula.eval (d := d + 1) opRoot (childList u) x =
              signedWireVal p u.1 s x := by
          intro u x
          cases d with
          | zero =>
            rw [← heval_u u.1 u.2 x]
            cases opRoot <;> cases op_u u.1 u.2 <;> simp [childList, AltFormula.eval]
          | succ d' =>
            rw [← heval_u u.1 u.2 x]
            dsimp only [childList]
            split_ifs with heq
            · rw [heq]
              exact eval_padBottom opRoot (f_u u.1 u.2) x
            · have hdual : op_u u.1 u.2 = opRoot.dual := by
                cases h1 : op_u u.1 u.2 <;> cases h2 : opRoot <;> simp_all [AltOp.dual]
              rw [hdual]
              cases opRoot <;> simp [AltFormula.eval, AltOp.dual]
        let flat : AltFormula n (d + 1) := (W.attach.toList.map childList).flatten
        refine ⟨opRoot, flat, ?_, ?_⟩
        · refine ⟨?_, ?_⟩
          · have hlen := length_flatten_le_mul (W.attach.toList.map childList) fun l hl => by
              obtain ⟨u, _, rfl⟩ := List.mem_map.mp hl
              exact hchild_len u
            have hWlen : (W.attach.toList.map childList).length = #W := by simp
            rw [hWlen] at hlen
            calc flat.length ≤ #W * K ^ d := hlen
              _ ≤ K * K ^ d := Nat.mul_le_mul_right _ hW_card
              _ = K ^ (d + 1) := by rw [pow_succ, mul_comm]
          · intro c hc
            obtain ⟨l, hl, hcl⟩ := List.mem_flatten.mp hc
            obtain ⟨u, _, rfl⟩ := List.mem_map.mp hl
            exact hchild_fanin u c hcl
        · intro x
          rw [Bool.eq_iff_iff]
          cases s with
          | true =>
            simp only [opRoot, ↓reduceIte, flat, AltFormula.eval, List.any_flatten, List.any_map,
              List.any_eq_true, Function.comp_def, Finset.mem_toList, mem_attach, true_and,
              Subtype.exists]
            have hlhs : (∃ (u : Wire n g) (hu : u ∈ W),
                ∃ f ∈ childList ⟨u, hu⟩, AltFormula.eval .and f x = true) ↔
                ∃ u ∈ W, signedWireVal p u true x = true := by
              constructor
              · rintro ⟨u, hu, h⟩
                have hc : (∃ f ∈ childList ⟨u, hu⟩, AltFormula.eval .and f x = true) ↔
                    signedWireVal p u true x = true := by
                  simpa [opRoot, AltFormula.eval, List.any_eq_true] using
                    congrArg (· = true) (hchild_eval ⟨u, hu⟩ x)
                exact ⟨u, hu, hc.mp h⟩
              · rintro ⟨u, hu, h⟩
                have hc : (∃ f ∈ childList ⟨u, hu⟩, AltFormula.eval .and f x = true) ↔
                    signedWireVal p u true x = true := by
                  simpa [opRoot, AltFormula.eval, List.any_eq_true] using
                    congrArg (· = true) (hchild_eval ⟨u, hu⟩ x)
                exact ⟨u, hu, hc.mpr h⟩
            rw [hlhs]
            simp only [signedWireVal, beq_true, Program.trace_gate,
              Unbounded.interpretation_of_op_eq_or hop]
            constructor
            · rintro ⟨u, hu, hut⟩
              obtain ⟨a, _, rfl⟩ := mem_image.mp hu
              exact ⟨a, hut⟩
            · rintro ⟨a, hat⟩
              exact ⟨_, mem_image_of_mem _ (mem_univ a), hat⟩
          | false =>
            simp only [opRoot, Bool.false_eq_true, ↓reduceIte, flat, AltFormula.eval,
              List.all_flatten, List.all_map, List.all_eq_true, Function.comp_def,
              Finset.mem_toList, mem_attach, forall_true_left, Subtype.forall]
            have hlhs : (∀ (u : Wire n g) (hu : u ∈ W),
                ∀ f ∈ childList ⟨u, hu⟩, AltFormula.eval .or f x = true) ↔
                ∀ u ∈ W, signedWireVal p u false x = true := by
              refine forall₂_congr fun u hu => ?_
              have := hchild_eval ⟨u, hu⟩ x
              simpa [opRoot, AltFormula.eval, List.all_eq_true] using congrArg (· = true) this
            rw [hlhs]
            simp only [signedWireVal, beq_false, Bool.not_eq_true', Program.trace_gate]
            have hnot_or :
                (Unbounded.interpretation (p.lines k).op
                  (fun a => p.trace Unbounded.interpretation x ((p.lines k).wires a)) = false) ↔
                ∀ a, p.trace Unbounded.interpretation x ((p.lines k).wires a) = false := by
              rw [← Bool.not_eq_true, Unbounded.interpretation_of_op_eq_or hop]
              push Not
              simp [Bool.not_eq_true]
            rw [hnot_or]
            constructor
            · intro h a
              exact h _ (mem_image_of_mem _ (mem_univ a))
            · intro h u hu
              obtain ⟨a, _, rfl⟩ := mem_image.mp hu
              exact h a

/-- Convert any `Σ₄` formula (`AltFormula n 4`, root `.or`) computing `parity n` (`n ≥ 1`) into a
`Π₄` formula (`AltFormula n 4`, root `.and`) computing `parity n` with the same layer fan-in bound
by negating and flipping input bit `0`. -/
theorem exists_pi4_of_sigma4_parity {n k : ℕ} (hn : 1 ≤ n) (f : AltFormula n 4)
    (hcomp : ∀ x, AltFormula.eval .or f x = parity n x) (hfan : Pi4FanInAtMost k f) :
    ∃ piF : AltFormula n 4,
      (∀ x, AltFormula.eval .and piF x = parity n x) ∧ Pi4FanInAtMost k piF := by
  let i₀ : Fin n := ⟨0, hn⟩
  let ρ : Fin n → Literal (Fin n) := fun i => if i = i₀ then (i₀, false) else (i, true)
  let piF : AltFormula n 4 := AltFormula.mapInputs ρ (AltFormula.neg f)
  refine ⟨piF, fun x => ?_, ?_⟩
  · have h1 := AltFormula.eval_mapInputs ρ (AltFormula.neg f) .and x
    have h2 := AltFormula.eval_neg f .or (fun i => Literal.eval x (ρ i))
    have hupd : (fun i : Fin n => Literal.eval x (ρ i)) = Function.update x i₀ (!x i₀) := by
      funext i
      by_cases hi : i = i₀
      · subst hi
        simp only [ρ, ↓reduceIte, Literal.eval, Function.update_self]
        cases x i₀ <;> rfl
      · simp only [ρ, hi, ↓reduceIte, Literal.eval, Function.update_of_ne hi, beq_true]
    simp only [AltOp.dual] at h2
    rw [show piF = AltFormula.mapInputs ρ (AltFormula.neg f) from rfl, h1, h2, hupd, hcomp,
      parity_update_not, Bool.not_not]
  · rw [pi4FanInAtMost_iff] at hfan ⊢
    have hmap_len : ∀ {d : ℕ} (g : AltFormula n (d + 1)) (σ : Fin n → Literal (Fin n)),
        (AltFormula.mapInputs σ g).length = g.length := fun g σ => by
      simp [AltFormula.mapInputs]
    refine ⟨by simpa [piF, AltFormula.neg, hmap_len] using hfan.1, fun sigmaF hS => ?_⟩
    obtain ⟨sigma₀, hS₀, rfl⟩ := List.mem_map.mp hS
    obtain ⟨sigma₁, hS₁, rfl⟩ := List.mem_map.mp hS₀
    have hS₁' := hfan.2 sigma₁ hS₁
    refine ⟨by simpa [AltFormula.neg, hmap_len] using hS₁'.1, fun cnfF hG => ?_⟩
    obtain ⟨cnf₀, hG₀, rfl⟩ := List.mem_map.mp hG
    obtain ⟨cnf₁, hG₁, rfl⟩ := List.mem_map.mp hG₀
    simpa [AltFormula.neg, hmap_len] using hS₁'.2 cnf₁ hG₁

/-- **Circuit normalization**: any unbounded fan-in DAG circuit `C` of AND/OR depth at most `4`
computing `parity n` (`n ≥ 1`) yields a `Π₄` alternating formula `piF : AltFormula n 4` computing
`parity n` with `Pi4FanInAtMost ((C.size + n + 1) ^ 4) piF`. -/
theorem exists_pi4_of_depth_four_circuit {n : ℕ} (hn : 1 ≤ n)
    (C : Circuit Unbounded.signature n 1)
    (hdepth : C.depthWith Unbounded.andOrCost ≤ 4)
    (hcomp : C.Computes Unbounded.interpretation (single (parity n))) :
    ∃ piF : AltFormula n 4,
      (∀ x, AltFormula.eval .and piF x = parity n x) ∧
      Pi4FanInAtMost ((C.size + n + 1) ^ 4) piF := by
  have hout_depth : C.program.wireDepthsWith Unbounded.andOrCost (C.outputs 0) ≤ 4 :=
    (C.wireDepthsWith_outputs_le_depthWith Unbounded.andOrCost 0).trans hdepth
  obtain ⟨op, f, hfan, heval⟩ :=
    exists_altFormula_of_wireDepthWith_le C.program 4 (C.outputs 0) hout_depth true
  have hf_parity : ∀ x, AltFormula.eval op f x = parity n x := fun x => by
    rw [heval x]
    have hcx : C.program.trace Unbounded.interpretation x (C.outputs 0) = parity n x :=
      congrFun (hcomp x) 0
    simp [signedWireVal, hcx]
  have hpi4 : Pi4FanInAtMost ((C.size + n + 1) ^ 4) f := pi4FanInAtMost_of_maxFanIn hfan
  cases op with
  | and => exact ⟨f, hf_parity, hpi4⟩
  | or => exact exists_pi4_of_sigma4_parity hn f hf_parity hpi4

end CircuitNormalization

end Papers.arxiv_2304_02555
