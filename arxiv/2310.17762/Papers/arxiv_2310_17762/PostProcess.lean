module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeyong Li, "Symmetric Exponential Time
   Requires Near-Maximum Circuit Size: Simplified, Truly Uniform", arXiv:2310.17762,
   https://arxiv.org/abs/2310.17762. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2310_17762/README.md.
-/

public import Papers.arxiv_2310_17762.RangeAvoidance2n
public import CslibFrontier.Computability.Complexity.Reduction
import CslibFrontier.Computability.Complexity.Classes.Oracle.CanonicalReplay
import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure
import CslibFrontier.Computability.Complexity.Classes.Oracle.Deterministic
import CslibFrontier.Computability.Complexity.Classes.Oracle.Function
import CslibFrontier.Computability.Complexity.Classes.Oracle.PolyTime
import CslibFrontier.Computability.Complexity.Classes.Oracle.QueryBit
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Configuration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Replay.Oracle
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Foundations.Data.Nat.Bits.Halving
import CslibFrontier.Languages.Probabilistic.Iteration
import CslibFrontier.Tactic.EncLen
import Mathlib.Tactic.Linarith

/-!
# `FS_2P` Post-Processing by `FP^{NP}` and Oracle-Extension Infrastructure

Formalizes `Theorem thm:post_process` (`[CHR23, Theorem 2.3]`, `ECCC_4_4_2024.tex:680-682`)
from Zeyong Li, *Symmetric Exponential Time Requires Near-Maximum Circuit Size: Simplified,
Truly Uniform* (`arXiv:2310.17762`), both unrelativized and relative to any oracle `A`,
together with reusable `NP^A` bitstring-extension and oracle-reduction bridges.

## Main results

* `poly_eval_mono`, `length_bits_le_self`, `exists_polynomial_eval_length_le_of_pt`:
  elementary polynomial and encoding-length helpers.
* `exists_NPWithOracle_bits_extension`: every language `L ∈ NPWithOracle A enc` extends to
  a bitstring oracle `O ∈ NPWithOracle A encBits` agreeing with `L` on `enc`.
* `computableInPolyTimeWithOracle_of_polyTimeReducible`: simulating an `O₁`-oracle `FP`
  computation using any oracle `O₂` to which `O₁` is polynomial-time many-one reducible.
* `singleValuedFS2POracle_postProcess`, `SingleValuedFS2POracle.postProcess`,
  `singleValuedFS2P_postProcess`: `Theorem thm:post_process` (`[CHR23, Theorem 2.3]`).
-/

public section

namespace Papers.arxiv_2310_17762

open _root_.Turing Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity
open Cslib.Probability Turing.MultiTapeMachine Turing.MultiTapeTM Turing.MultiTapePTM

/-! ### Auxiliary Polynomial and Bit-Length Lemmas -/

/-- Natural-number polynomial evaluation is monotone. -/
theorem poly_eval_mono (p : Polynomial ℕ) {a b : ℕ} (hab : a ≤ b) :
    p.eval a ≤ p.eval b := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add]
    exact Nat.add_le_add hp hq
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left hab n)

/-- The binary bit-list length of a natural number `w` is at most `w`. -/
theorem length_bits_le_self (w : ℕ) : w.bits.length ≤ w := by
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    by_cases h0 : w = 0
    · simp [h0]
    · rw [Nat.bits_of_pos (Nat.pos_of_ne_zero h0), List.length_cons]
      have hdiv : w / 2 < w := Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by decide)
      have hih := ih (w / 2) hdiv
      omega

/-- Composing a polynomial bound with a polynomial-time function yields a polynomial bound
in the input encoding length. -/
theorem exists_polynomial_eval_length_le_of_pt {α β : Type} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {g : α → β} (hg : ComputableInPolyTime g encA encB)
    (p : Polynomial ℕ) :
    ∃ q : Polynomial ℕ, ∀ a, p.eval (encB (g a)).length ≤ q.eval (encA a).length := by
  obtain ⟨r, hr⟩ := hg.polyBounded_length.exists_polynomial
  refine ⟨p.comp r, fun a => ?_⟩
  rw [Polynomial.eval_comp]
  exact poly_eval_mono p (hr a)

private theorem drop_take_flatMap_fixed {α : Type*} {W : ℕ} (f : ℕ → List α)
    (hf : ∀ i, (f i).length = W) (T i : ℕ) (hi : i < T) :
    (((List.range T).flatMap f).drop (i * W)).take W = f i := by
  have hsplit : List.range T =
      List.range i ++ [i] ++ (List.range (T - 1 - i)).map (i + 1 + ·) := by
    refine List.ext_getElem (by simp; omega) fun k hk₁ hk₂ => ?_
    simp only [List.getElem_range]
    by_cases hk : k < i
    · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
        List.getElem_range]
    · by_cases hkeq : k = i
      · subst hkeq
        rw [List.getElem_append_left (by simp), List.getElem_append_right (by simp)]
        simp
      · rw [List.getElem_append_right (by simp; omega)]
        simp only [List.length_append, List.length_range, List.length_singleton, List.getElem_map,
          List.getElem_range]
        omega
  rw [hsplit, List.flatMap_append, List.flatMap_append, List.flatMap_singleton]
  have hlenPref : ((List.range i).flatMap f).length = i * W := by
    rw [List.length_flatMap, List.map_congr_left (fun k _ => hf k), List.map_const',
      List.sum_replicate, List.length_range, smul_eq_mul]
  rw [List.append_assoc, List.drop_left' hlenPref, List.take_left' (hf i)]

private theorem length_flatMap_fixed {α : Type*} {W : ℕ} (f : ℕ → List α)
    (hf : ∀ i, (f i).length = W) (T : ℕ) :
    ((List.range T).flatMap f).length = T * W := by
  rw [List.length_flatMap, List.map_congr_left (fun k _ => hf k), List.map_const',
    List.sum_replicate, List.length_range, smul_eq_mul]

private theorem interpret_id_iterate {ι : Type*} {spec : OracleSpec ι} {State : Type*}
    (h : (q : ι) → spec q) (n : ℕ) (step : State → OracleComp spec State) (init : State) :
    OracleComp.interpret (m := Id) h (OracleComp.iterate n step init) =
      (fun s => OracleComp.interpret (m := Id) h (step s))^[n] init := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [OracleComp.iterate_succ, OracleComp.interpret_bind, Function.iterate_succ_apply', ih]
    rfl

/-! ### Bitstring Oracle Extension and Oracle Reduction -/

/-- Every language `L ∈ NPWithOracle A enc` admits an extension `O ∈ NPWithOracle A encBits`
on raw bitstrings agreeing with `L` on every encoded input `enc a`. -/
theorem exists_NPWithOracle_bits_extension {α : Type} {A : Set (List Bool)}
    {enc : α ↪ List Bool} {L : Set α} (hL : L ∈ NPWithOracle A enc) :
    ∃ O ∈ NPWithOracle A encBits, ∀ a : α, enc a ∈ O ↔ a ∈ L := by
  classical
  obtain ⟨p, V, hV, hVer⟩ := hL
  obtain ⟨program, hcert, hprog⟩ := hV
  obtain ⟨k, m, machine, c, d, hrun⟩ := hcert.exists_fin_run_pure_false
  let fuel : List Bool → ℕ := fun u => c * (u.length + 1) ^ d
  let stepProg : List Bool → FiniteConfig k Bool (Fin m) Unit →
      WordQueryComp Unit (FiniteConfig k Bool (Fin m) Unit) :=
    fun _ cfg => (fun b => machine.replyStep cfg b) <$> queryBit (machine.pendingRequest cfg)
  let encCfg : FiniteConfig k Bool (Fin m) Unit ↪ List Bool := encFiniteConfig
  have hcount : ComputableInPolyTime fuel encBits encUnary := by
    have hlen := ComputableInPolyTime.length_bits_comp (ComputableInPolyTime.id' (encIn := encBits))
    exact ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const c)
      ((ComputableInPolyTime.unary_pow d).comp
        (ComputableInPolyTime.unary_add' hlen (ComputableInPolyTime.const 1)))
  have hinit : ComputableInPolyTime
      (fun u : List Bool => FiniteConfig.init machine.initial u) encBits encCfg := by
    change ComputableInPolyTime
      (fun u : List Bool => FiniteConfig.init machine.initial u) encBits
      (encFiniteConfig (k := k) (State := Fin m) (Oracle := Unit))
    fun_prop
  have hstep : IsOraclePPTOn (encPair encBits encCfg) encCfg
      (fun p : List Bool × FiniteConfig k Bool (Fin m) Unit =>
        OracleComp.interpret ProbOracleComp.query (stepProg p.1 p.2)) := by
    have hq : IsOraclePPTOn (encPair encBits encCfg) encBool
        (fun p : List Bool × FiniteConfig k Bool (Fin m) Unit =>
          OracleComp.interpret ProbOracleComp.query
            (queryBit (machine.pendingRequest p.2))) :=
      isOraclePPTOn_queryBit (machine.pendingRequest_pt.comp (ComputableInPolyTime.snd _ _))
    have hrep : ComputableInPolyTime
        (fun pair : (List Bool × FiniteConfig k Bool (Fin m) Unit) × Bool =>
          machine.replyStep pair.1.2 pair.2)
        (encPair (encPair encBits encCfg) encBool) encCfg :=
      (machine.replyStep_pt.comp
        ((ComputableInPolyTime.fst (encPair encBits encCfg) encBool).snd'.prod
          (ComputableInPolyTime.snd _ _))).of_enc_eq fun _ => rfl
    have hmap := hq.map_with (f := fun (p : List Bool × FiniteConfig k Bool (Fin m) Unit)
        (b : Bool) => machine.replyStep p.2 b) hrep
    exact hmap
  obtain ⟨C, hC⟩ := length_encFiniteConfig_le (k := k) (State := Fin m) (Oracle := Unit)
  have hiter := IsOraclePPTOn.iterateWith_spec
    (step := fun u cfg => OracleComp.interpret ProbOracleComp.query (stepProg u cfg))
    hcount hinit hstep
    (fun u i cfg => FiniteConfig.SpaceBound u.length i 1 cfg)
    (fun u => FiniteConfig.spaceBound_init machine.initial u 1)
    (fun u i cfg _ hsb next hnext => by
      simp only [stepProg, OracleComp.interpret_map, OracleComp.support,
        OracleComp.mem_supportWith_map_iff] at hnext
      obtain ⟨b, _, rfl⟩ := hnext
      exact machine.spaceBound_replyStep hsb b)
    (size := fun u => C * (u.length + fuel u + 1 + 1))
    (by
      have hf : PolyBounded (fun u : List Bool => (encBits u).length) fuel :=
        hcount.polyBounded_length.mono fun u => by
          change fuel u ≤ (List.replicate (fuel u) true).length
          rw [List.length_replicate]
      have hid : PolyBounded (fun u : List Bool => (encBits u).length) (fun u => u.length) :=
        PolyBounded.self
      exact ((PolyBounded.const C).mul ((hid.add hf).add (.const 2))).mono fun u =>
        Nat.mul_le_mul_left C (by omega))
    (fun u i cfg hi hsb =>
      (hC _ _ _ _ hsb).trans (Nat.mul_le_mul_left C (by omega)))
  let rawEval : List Bool → Bool := fun u =>
    (((machine.answerStep (fun q => [decide (q.2 ∈ A)]))^[fuel u]
      (FiniteConfig.init machine.initial u)).tapes.output == [true])
  have hraw : ComputableInPolyTimeWithOracle A rawEval encBits encBool := by
    refine ⟨fun u =>
        (fun cfg : FiniteConfig k Bool (Fin m) Unit => (cfg.tapes.output == [true])) <$>
          OracleComp.iterate (fuel u) (stepProg u) (FiniteConfig.init machine.initial u),
      ?_, fun u => ?_⟩
    · have hout : ComputableInPolyTime
          (fun cfg : FiniteConfig k Bool (Fin m) Unit => cfg.tapes.output == [true])
          encCfg encBool :=
        computableInPolyTime_beq
          (show ComputableInPolyTime (fun cfg : FiniteConfig k Bool (Fin m) Unit =>
            cfg.tapes.output) (encFiniteConfig (k := k) (State := Fin m) (Oracle := Unit)) encBits
            by fun_prop)
          (ComputableInPolyTime.const [true])
      have hm := hiter.1.map hout
      refine Eq.mp ?_ hm
      congr 1
      funext u
      simp [OracleComp.interpret_map, OracleComp.interpret_iterate]
    · simp only [OracleComp.interpret_map]
      rw [interpret_id_iterate]
      have hstepInterp : ∀ cfg,
          (OracleComp.interpret (m := Id) (languageOracle A) (stepProg u cfg) :
            FiniteConfig k Bool (Fin m) Unit) =
            machine.answerStep (fun q => [decide (q.2 ∈ A)]) cfg := fun cfg => by
        simp only [stepProg, OracleComp.interpret_map, interpret_queryBit]
        exact machine.replyStep_pendingRequest (fun q => decide (q ∈ A)) cfg
      have hfun : (fun cfg => (OracleComp.interpret (m := Id) (languageOracle A)
            (stepProg u cfg) : FiniteConfig k Bool (Fin m) Unit)) =
          machine.answerStep (fun q => [decide (q.2 ∈ A)]) := funext hstepInterp
      change (((fun cfg => (OracleComp.interpret (m := Id) (languageOracle A)
            (stepProg u cfg) : FiniteConfig k Bool (Fin m) Unit))^[fuel u]
          (FiniteConfig.init machine.initial u)).tapes.output == [true]) = rawEval u
      rw [hfun]
  let Vraw : List Bool × List Bool → Bool := fun qw => rawEval (encPair encBits encBits qw)
  have hVraw : ComputableInPolyTimeWithOracle A Vraw (encPair encBits encBits) encBool :=
    hraw.preprocess ((ComputableInPolyTime.id' (encIn := encPair encBits encBits)).encoding_comp)
  let O : Set (List Bool) :=
    {q | ∃ w : List Bool, w.length = p.eval q.length ∧ Vraw (q, w) = true}
  refine ⟨O, ⟨p, Vraw, hVraw, fun _ => Iff.rfl⟩, fun a => ?_⟩
  rw [hVer a]
  change (∃ w : List Bool, w.length = p.eval (enc a).length ∧ Vraw (enc a, w) = true) ↔ _
  refine exists_congr fun w => and_congr_right fun _ => ?_
  have hrawEq : Vraw (enc a, w) = V (a, w) := by
    have hpair : encPair encBits encBits (enc a, w) = encPair enc encBits (a, w) := rfl
    have hr := hrun (a, w) (languageOracle A)
    rw [hprog (a, w), machine.interpret_run_pure_false] at hr
    have hr' : ((machine.answerStep (fun q => [decide (q.2 ∈ A)]))^[fuel (encPair enc encBits (a,
      w))]
        (FiniteConfig.init machine.initial (encPair enc encBits (a, w)))).tapes.output =
        encBool (V (a, w)) := by
      have hlo : (languageOracle A : Unit × List Bool → List Bool) =
          fun q => [decide (q.2 ∈ A)] := funext fun q => by
        simp [languageOracle]
      rw [← hlo]
      exact hr
    simp only [Vraw, rawEval, hpair, hr', encBool_apply]
    cases V (a, w) <;> decide
  rw [hrawEq]

/-- Any `FP^{O₁}` function is computable in `FP^{O₂}` whenever `O₁` is polynomial-time
many-one reducible to `O₂`. -/
theorem computableInPolyTimeWithOracle_of_polyTimeReducible {α : Type}
    {O₁ O₂ : Set (List Bool)} {enc : α ↪ List Bool} {f : α → List Bool}
    (hred : PolyTimeReducible encBits encBits O₁ O₂)
    (hf : ComputableInPolyTimeWithOracle O₁ f enc encBits) :
    ComputableInPolyTimeWithOracle O₂ f enc encBits := by
  classical
  have hdecO₁ : ComputableInPolyTimeWithOracle O₂ (fun w => decide (w ∈ O₁)) encBits encBool := by
    obtain ⟨g, hg, hspec⟩ := hred.mem_PWithOracle (mem_PWithOracle_self O₂)
    have hge : g = fun w => decide (w ∈ O₁) := funext fun w => by
      rw [Bool.eq_iff_iff, decide_eq_true_eq]
      exact (hspec w).symm
    rwa [← hge]
  obtain ⟨progRed, hcertRed, hprogRed⟩ := hdecO₁
  obtain ⟨k, m, mach, pM, hMrep⟩ := hf.exists_replayOutput
  let encCfg : FiniteConfig k Bool (Fin m) Unit ↪ List Bool := encFiniteConfig
  let fuelM : α → ℕ := fun a => pM.eval (enc a).length
  have hcountM : ComputableInPolyTime fuelM enc encUnary :=
    (ComputableInPolyTime.unary_eval pM).comp
      (ComputableInPolyTime.length_bits_comp ComputableInPolyTime.id'.encoding_comp)
  have hinitM : ComputableInPolyTime
      (fun a : α => FiniteConfig.init mach.initial (enc a)) enc encCfg := by
    have he := (ComputableInPolyTime.id' (encIn := enc)).encoding_comp
    exact (show ComputableInPolyTime (fun u : List Bool => FiniteConfig.init mach.initial u)
      encBits (encFiniteConfig (k := k) (State := Fin m) (Oracle := Unit)) by fun_prop).comp he
  let stepProgM : α → FiniteConfig k Bool (Fin m) Unit →
      WordQueryComp Unit (FiniteConfig k Bool (Fin m) Unit) :=
    fun _ cfg => (fun b => mach.replyStep cfg b) <$> progRed (mach.pendingRequest cfg)
  have hstepM : IsOraclePPTOn (encPair enc encCfg) encCfg
      (fun q => OracleComp.interpret ProbOracleComp.query (stepProgM q.1 q.2)) := by
    have hq : IsOraclePPTOn (encPair enc encCfg) encBool
        (fun q => OracleComp.interpret ProbOracleComp.query (progRed (mach.pendingRequest q.2))) :=
      hcertRed.preprocess (mach.pendingRequest_pt.comp (ComputableInPolyTime.snd _ _))
    have hrep : ComputableInPolyTime
        (fun pair : (α × FiniteConfig k Bool (Fin m) Unit) × Bool =>
          mach.replyStep pair.1.2 pair.2)
        (encPair (encPair enc encCfg) encBool) encCfg :=
      (mach.replyStep_pt.comp
        ((ComputableInPolyTime.fst (encPair enc encCfg) encBool).snd'.prod
          (ComputableInPolyTime.snd _ _))).of_enc_eq fun _ => rfl
    have hm := hq.map_with (f := fun (q : α × FiniteConfig k Bool (Fin m) Unit) (b : Bool) =>
        mach.replyStep q.2 b) hrep
    refine Eq.mp ?_ hm
    congr 1; funext ⟨a, cfg⟩; simp [stepProgM, OracleComp.interpret_map]
  obtain ⟨C, hC⟩ := length_encFiniteConfig_le (k := k) (State := Fin m) (Oracle := Unit)
  have hiterM := IsOraclePPTOn.iterateWith_spec
    (step := fun a cfg => OracleComp.interpret ProbOracleComp.query (stepProgM a cfg))
    hcountM hinitM hstepM
    (fun a i cfg => FiniteConfig.SpaceBound (enc a).length i 1 cfg)
    (fun a => FiniteConfig.spaceBound_init mach.initial (enc a) 1)
    (fun a i cfg _ hsb next hnext => by
      simp only [stepProgM, OracleComp.interpret_map, OracleComp.support,
        OracleComp.mem_supportWith_map_iff] at hnext
      obtain ⟨b, _, rfl⟩ := hnext
      exact mach.spaceBound_replyStep hsb b)
    (size := fun a => C * ((enc a).length + fuelM a + 1 + 1))
    (by
      have hf' : PolyBounded (fun a : α => (enc a).length) fuelM :=
        hcountM.polyBounded_length.mono fun a => by
          change fuelM a ≤ (List.replicate (fuelM a) true).length
          rw [List.length_replicate]
      have hid : PolyBounded (fun a : α => (enc a).length) (fun a => (enc a).length) :=
        PolyBounded.self
      exact ((PolyBounded.const C).mul ((hid.add hf').add (.const 2))).mono fun a =>
        Nat.mul_le_mul_left C (by omega))
    (fun a i cfg hi hsb => (hC _ _ _ _ hsb).trans (Nat.mul_le_mul_left C (by omega)))
  refine ⟨fun a => (fun cfg : FiniteConfig k Bool (Fin m) Unit => cfg.tapes.output) <$>
      OracleComp.iterate (fuelM a) (stepProgM a) (FiniteConfig.init mach.initial (enc a)),
    ?_, fun a => ?_⟩
  · have hout : ComputableInPolyTime
        (fun cfg : FiniteConfig k Bool (Fin m) Unit => cfg.tapes.output) encCfg encBits := by
      change ComputableInPolyTime
        (fun cfg : FiniteConfig k Bool (Fin m) Unit => cfg.tapes.output)
        (encFiniteConfig (k := k) (State := Fin m) (Oracle := Unit)) encBits
      fun_prop
    have hm := hiterM.1.map hout
    refine Eq.mp ?_ hm
    congr 1; funext a; simp [OracleComp.interpret_map, OracleComp.interpret_iterate]
  · simp only [OracleComp.interpret_map]
    rw [interpret_id_iterate]
    have hstepInterp : ∀ cfg,
        (OracleComp.interpret (m := Id) (languageOracle O₂) (stepProgM a cfg) :
          FiniteConfig k Bool (Fin m) Unit) =
          mach.answerStep (fun q => [decide (q.2 ∈ O₁)]) cfg := fun cfg => by
      simp only [stepProgM, OracleComp.interpret_map, hprogRed]
      exact mach.replyStep_pendingRequest (fun q => decide (q ∈ O₁)) cfg
    have hfun : (fun cfg => (OracleComp.interpret (m := Id) (languageOracle O₂)
          (stepProgM a cfg) : FiniteConfig k Bool (Fin m) Unit)) =
        mach.answerStep (fun q => [decide (q.2 ∈ O₁)]) := funext hstepInterp
    change ((fun cfg => (OracleComp.interpret (m := Id) (languageOracle O₂)
          (stepProgM a cfg) : FiniteConfig k Bool (Fin m) Unit))^[fuelM a]
        (FiniteConfig.init mach.initial (enc a))).tapes.output = f a
    rw [hfun, ← mach.replayConfig_oracleReplies (fun q => decide (q ∈ O₁)) (fuelM a) (enc a)]
    simpa [encBits_apply, replayOutput, fuelM] using hMrep a

/-! ### `FS_2P` Post-Processing by `FP^{NP}` (`Theorem thm:post_process`) -/

section PostProcess

variable {α : Type}

/-- Single step of transcript verification: checks index `st.1` of guessed transcript `trans`
against the `NP^A` verifier `V_O` and packed witness buffer `witsFlat`. -/
private def verifyTransStep {k m : ℕ} (machine : MultiTapePTM k Bool (Fin m) Unit)
    (pO : Polynomial ℕ) (VO : List Bool × List Bool → Bool)
    (inp trans witsFlat : List Bool) (W : ℕ) (st : ℕ × Bool) : ℕ × Bool :=
  let i := st.1
  let cfg := machine.replayPrefix inp trans i
  let isQ := (machine.pendingQuery cfg).isSome
  let q := machine.pendingRequest cfg
  let w := ((witsFlat.drop (i * W)).take W).take (pO.eval q.length)
  let bit := trans.getD i false
  (i + 1, st.2 && (!bit || (isQ && VO (q, w))))

/-- Check all `L` steps of guessed oracle transcript `trans` against packed witnesses
`witsFlat`. -/
private def verifyTrans {k m : ℕ} (machine : MultiTapePTM k Bool (Fin m) Unit)
    (pO : Polynomial ℕ) (VO : List Bool × List Bool → Bool)
    (inp trans witsFlat : List Bool) (L W : ℕ) : Bool :=
  ((verifyTransStep machine pO VO inp trans witsFlat W)^[L] (0, true)).2

private theorem verifyTransStep_iterate {k m : ℕ} (machine : MultiTapePTM k Bool (Fin m) Unit)
    (pO : Polynomial ℕ) (VO : List Bool × List Bool → Bool)
    (inp trans witsFlat : List Bool) (W L : ℕ) :
    ((verifyTransStep machine pO VO inp trans witsFlat W)^[L] (0, true)).1 = L ∧
    (((verifyTransStep machine pO VO inp trans witsFlat W)^[L] (0, true)).2 = true ↔
      ∀ i < L, trans.getD i false = true →
        (machine.pendingQuery (machine.replayPrefix inp trans i)).isSome = true ∧
        VO (machine.pendingRequest (machine.replayPrefix inp trans i),
          ((witsFlat.drop (i * W)).take W).take
            (pO.eval (machine.pendingRequest (machine.replayPrefix inp trans i)).length)) =
          true) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Function.iterate_succ_apply']
    have hstep := ih
    constructor
    · simp only [verifyTransStep, hstep.1]
    · simp only [verifyTransStep, hstep.1, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
        hstep.2]
      constructor
      · rintro ⟨hprev, hcur⟩ i hi hbit
        by_cases hlt : i < L
        · exact hprev i hlt hbit
        · have heq : i = L := by omega
          subst heq
          rcases hcur with hfalse | hok
          · rw [hbit] at hfalse
            exact Bool.noConfusion hfalse
          · exact hok
      · intro hall
        refine ⟨fun i hi hbit => hall i (Nat.lt_succ_of_lt hi) hbit, ?_⟩
        cases hb : trans.getD L false with
        | false => exact Or.inl rfl
        | true => exact Or.inr (hall L (Nat.lt_succ_self L) hb)

private theorem computableInPolyTimeWithOracle_verifyTrans {A : Set (List Bool)}
    {k m : ℕ} (machine : MultiTapePTM k Bool (Fin m) Unit)
    (pO : Polynomial ℕ) {VO : List Bool × List Bool → Bool}
    (hVO : ComputableInPolyTimeWithOracle A VO (encPair encBits encBits) encBool) :
    ComputableInPolyTimeWithOracle A
      (fun ctx : (List Bool × List Bool) × (List Bool × (ℕ × ℕ)) =>
        verifyTrans machine pO VO ctx.1.1 ctx.1.2 ctx.2.1 ctx.2.2.1 ctx.2.2.2)
      (encPair (encPair encBits encBits) (encPair encBits (encPair encUnary encUnary)))
      encBool := by
  let encCtx := encPair (encPair encBits encBits) (encPair encBits (encPair encUnary encUnary))
  let encSt := encPair encUnary encBool
  have hinp : ComputableInPolyTime
      (fun ctx : (List Bool × List Bool) × (List Bool × (ℕ × ℕ)) => ctx.1.1) encCtx encBits :=
    (ComputableInPolyTime.fst _ _).fst'
  have htrans : ComputableInPolyTime
      (fun ctx : (List Bool × List Bool) × (List Bool × (ℕ × ℕ)) => ctx.1.2) encCtx encBits :=
    (ComputableInPolyTime.fst _ _).snd'
  have hwits : ComputableInPolyTime
      (fun ctx : (List Bool × List Bool) × (List Bool × (ℕ × ℕ)) => ctx.2.1) encCtx encBits :=
    (ComputableInPolyTime.snd _ _).fst'
  have hL : ComputableInPolyTime
      (fun ctx : (List Bool × List Bool) × (List Bool × (ℕ × ℕ)) => ctx.2.2.1) encCtx encUnary :=
    (ComputableInPolyTime.snd _ _).snd'.fst'
  have hW : ComputableInPolyTime
      (fun ctx : (List Bool × List Bool) × (List Bool × (ℕ × ℕ)) => ctx.2.2.2) encCtx encUnary :=
    (ComputableInPolyTime.snd _ _).snd'.snd'
  have hinit : ComputableInPolyTime
      (fun _ : (List Bool × List Bool) × (List Bool × (ℕ × ℕ)) => (0, true)) encCtx encSt :=
    ComputableInPolyTime.const (0, true)
  have hobs : ComputableInPolyTimeWithOracle A
      (fun p : ((List Bool × List Bool) × (List Bool × (ℕ × ℕ))) × (ℕ × Bool) =>
        let q := machine.pendingRequest (machine.replayPrefix p.1.1.1 p.1.1.2 p.2.1)
        let w := ((p.1.2.1.drop (p.2.1 * p.1.2.2.2)).take p.1.2.2.2).take (pO.eval q.length)
        VO (q, w))
      (encPair encCtx encSt) encBool := by
    have hp1 := ComputableInPolyTime.fst encCtx encSt
    have hp2 := ComputableInPolyTime.snd encCtx encSt
    have hi := hp2.fst'
    have harg : ComputableInPolyTime
        (fun p : ((List Bool × List Bool) × (List Bool × (ℕ × ℕ))) × (ℕ × Bool) =>
          ((p.1.1.1, p.1.1.2), p.2.1))
        (encPair encCtx encSt) encReplayArgs :=
      (((hinp.comp hp1).prod (htrans.comp hp1)).prod hi).of_enc_eq fun _ => rfl
    have hq := machine.replayPrefix_pendingRequest_pt.comp' harg
    have hqLen := ComputableInPolyTime.length_bits_comp hq
    have hwLen := (ComputableInPolyTime.unary_eval pO).comp' hqLen
    have hW' := hW.comp' hp1
    have hslot := ComputableInPolyTime.bitsTakeWithInput
      (ComputableInPolyTime.bitsDropWithInput (hwits.comp' hp1)
        (ComputableInPolyTime.unary_mul' hi hW')) hW'
    have hw := ComputableInPolyTime.bitsTakeWithInput hslot hwLen
    exact hVO.preprocess ((hq.prod hw).of_enc_eq fun _ => rfl)
  let stepFn :
      (((List Bool × List Bool) × (List Bool × (ℕ × ℕ))) × (ℕ × Bool)) × Bool → ℕ × Bool :=
    fun qr =>
      let ctx := qr.1.1
      let st := qr.1.2
      let voAns := qr.2
      let isQ := (machine.pendingQuery (machine.replayPrefix ctx.1.1 ctx.1.2 st.1)).isSome
      let bit := ctx.1.2.getD st.1 false
      (st.1 + 1, st.2 && (!bit || (isQ && voAns)))
  have hstep : ComputableInPolyTime stepFn (encPair (encPair encCtx encSt) encBool) encSt := by
    have hq1 := ComputableInPolyTime.fst (encPair encCtx encSt) encBool
    have hvo := ComputableInPolyTime.snd (encPair encCtx encSt) encBool
    have hctx := hq1.fst'
    have hst := hq1.snd'
    have hi := hst.fst'
    have hok := hst.snd'
    have harg2 : ComputableInPolyTime
        (fun qr : (((List Bool × List Bool) × (List Bool × (ℕ × ℕ))) × (ℕ × Bool)) × Bool =>
          ((qr.1.1.1.1, qr.1.1.1.2), qr.1.2.1))
        (encPair (encPair encCtx encSt) encBool) encReplayArgs :=
      (((hinp.comp hctx).prod (htrans.comp hctx)).prod hi).of_enc_eq fun _ => rfl
    have hisQ := machine.replayPrefix_isQuery_pt.comp' harg2
    have hbit := ComputableInPolyTime.bitsGetDWithInput (htrans.comp hctx) hi false
    have hnextOk := ComputableInPolyTime.bool_and' hok
      (ComputableInPolyTime.bool_or' (ComputableInPolyTime.bool_not.comp hbit)
        (ComputableInPolyTime.bool_and' hisQ hvo))
    have hnextI := ComputableInPolyTime.unary_add' hi (ComputableInPolyTime.const 1)
    exact (hnextI.prod hnextOk).of_enc_eq fun _ => rfl
  have hiter := computableInPolyTimeWithOracle_iterate_map (A := A) hL hinit hobs hstep
    (growth := fun _ => 4) (.const 4) (fun _ st _ => by
      dsimp only [stepFn]
      enc_len [encSt])
  have hres := hiter.map (ComputableInPolyTime.snd encUnary encBool)
  exact hres

/-- Choose between two guessed transcripts `T₁, T₂` of length `L` given their `NP^A`
validity flags `v₁, v₂`: discard an invalid transcript, else at the first differing index
prefer the transcript answering `true`. -/
private def selectTranscript (T₁ T₂ : List Bool) (v₁ v₂ : Bool) (L : ℕ) : List Bool :=
  if !v₁ then T₂
  else if !v₂ then T₁
  else
    match (List.range L).find? (fun i => T₁.getD i false != T₂.getD i false) with
    | none => T₁
    | some i => if T₁.getD i false then T₁ else T₂

private theorem computableInPolyTime_selectTranscript :
    ComputableInPolyTime
      (fun p : (List Bool × List Bool) × ((Bool × Bool) × ℕ) =>
        selectTranscript p.1.1 p.1.2 p.2.1.1 p.2.1.2 p.2.2)
      (encPair (encPair encBits encBits) (encPair (encPair encBool encBool) encUnary)) encBits := by
  let encP := encPair (encPair encBits encBits) (encPair (encPair encBool encBool) encUnary)
  have hT1 : ComputableInPolyTime
      (fun p : (List Bool × List Bool) × ((Bool × Bool) × ℕ) => p.1.1) encP encBits :=
    (ComputableInPolyTime.fst _ _).fst'
  have hT2 : ComputableInPolyTime
      (fun p : (List Bool × List Bool) × ((Bool × Bool) × ℕ) => p.1.2) encP encBits :=
    (ComputableInPolyTime.fst _ _).snd'
  have hv1 : ComputableInPolyTime
      (fun p : (List Bool × List Bool) × ((Bool × Bool) × ℕ) => p.2.1.1) encP encBool :=
    (ComputableInPolyTime.snd _ _).fst'.fst'
  have hv2 : ComputableInPolyTime
      (fun p : (List Bool × List Bool) × ((Bool × Bool) × ℕ) => p.2.1.2) encP encBool :=
    (ComputableInPolyTime.snd _ _).fst'.snd'
  have hL : ComputableInPolyTime
      (fun p : (List Bool × List Bool) × ((Bool × Bool) × ℕ) => p.2.2) encP encUnary :=
    (ComputableInPolyTime.snd _ _).snd'
  have hfind : ComputableInPolyTime
      (fun p : (List Bool × List Bool) × ((Bool × Bool) × ℕ) =>
        (List.range p.2.2).find? (fun i => p.1.1.getD i false != p.1.2.getD i false))
      encP (encOption encUnary) := by
    have htest : ComputableInPolyTime
        (fun pi : ((List Bool × List Bool) × ((Bool × Bool) × ℕ)) × ℕ =>
          pi.1.1.1.getD pi.2 false != pi.1.1.2.getD pi.2 false)
        (encPair encP encUnary) encBool :=
      ComputableInPolyTime.bne
        (ComputableInPolyTime.bitsGetDWithInput (hT1.comp (ComputableInPolyTime.fst _ _))
          (ComputableInPolyTime.snd _ _) false)
        (ComputableInPolyTime.bitsGetDWithInput (hT2.comp (ComputableInPolyTime.fst _ _))
          (ComputableInPolyTime.snd _ _) false)
    exact ComputableInPolyTime.findWithInput (computableInPolyTime_listRange.comp hL) htest
  let bodyFn : ((List Bool × List Bool) × ((Bool × Bool) × ℕ)) → ℕ → List Bool :=
    fun p i => if p.1.1.getD i false then p.1.1 else p.1.2
  have hbody : ComputableInPolyTime (fun pi => bodyFn pi.1 pi.2)
      (encPair encP encUnary) encBits :=
    ComputableInPolyTime.ite'
      (ComputableInPolyTime.bitsGetDWithInput (hT1.comp (ComputableInPolyTime.fst _ _))
        (ComputableInPolyTime.snd _ _) false)
      (hT1.comp (ComputableInPolyTime.fst _ _))
      (hT2.comp (ComputableInPolyTime.fst _ _))
  have hmatch := ComputableInPolyTime.optionElimWithInput (body := bodyFn) hfind hT1 hbody
  have hall := ComputableInPolyTime.ite' (ComputableInPolyTime.bool_not.comp hv1) hT2
    (ComputableInPolyTime.ite' (ComputableInPolyTime.bool_not.comp hv2) hT1 hmatch)
  refine hall.of_enc_eq fun p => ?_
  congr 1
  rcases p with ⟨⟨T1, T2⟩, ⟨⟨v1, v2⟩, L⟩⟩
  dsimp only [selectTranscript, bodyFn, Function.comp_apply]
  cases v1 <;> cases v2 <;> try rfl
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  cases List.find? _ _ <;> rfl

private theorem find_range_first_diff {T₁ T₂ : List Bool} {L i : ℕ}
    (hfind : (List.range L).find? (fun k => T₁.getD k false != T₂.getD k false) = some i) :
    i < L ∧ T₁.getD i false ≠ T₂.getD i false ∧
      ∀ j < i, T₁.getD j false = T₂.getD j false := by
  have hiLt : i < L := List.mem_range.mp (List.mem_of_find?_eq_some hfind)
  have hdiff : T₁.getD i false ≠ T₂.getD i false := by simpa using List.find?_some hfind
  refine ⟨hiLt, hdiff, fun j hj => ?_⟩
  obtain ⟨_, pref, suf, hsplit, hnone⟩ := List.find?_eq_some_iff_append.mp hfind
  have hpref : pref = List.range i := by
    have hget : ∀ t (ht : t < pref.length), pref[t]'ht = t := by
      intro t ht
      have ht' : t < (List.range L).length := by
        rw [hsplit]; simp only [List.length_append, List.length_cons]; omega
      have h1 := congrArg (fun l => l[t]?) hsplit
      simp only [List.getElem?_eq_getElem ht', List.getElem_range] at h1
      rw [List.getElem?_append_left ht, List.getElem?_eq_getElem ht] at h1
      exact Option.some.inj h1.symm
    have hpi : pref.length = i := by
      have h1 := congrArg (fun l => l[pref.length]?) hsplit
      have hpl : pref.length < (List.range L).length := by
        rw [hsplit]; simp only [List.length_append, List.length_cons]; omega
      simp only [List.getElem?_eq_getElem hpl, List.getElem_range,
        List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero] at h1
      exact Option.some.inj h1
    exact List.ext_getElem (by simp [hpi]) fun t ht₁ _ => by simp [hget t ht₁]
  have hjMem : j ∈ pref := by rw [hpref]; exact List.mem_range.mpr hj
  simpa using hnone j hjMem

private theorem selectTranscript_left_canonical {k m : ℕ}
    (machine : MultiTapePTM k Bool (Fin m) Unit) (O : Set (List Bool))
    (inp T₁ T₂ : List Bool) (v₂ : Bool) (L : ℕ)
    (hT₁ : T₁ = machine.oracleReplies (fun q => by classical exact decide (q ∈ O)) L inp)
    (hT₂len : T₂.length = L)
    (hT₂sound : v₂ = true → ∀ i < L, T₂.getD i false = true →
      (machine.pendingQuery (machine.replayPrefix inp T₂ i)).isSome = true ∧
        machine.pendingRequest (machine.replayPrefix inp T₂ i) ∈ O) :
    selectTranscript T₁ T₂ true v₂ L = T₁ := by
  classical
  unfold selectTranscript
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  cases hv₂ : v₂ with
  | false => simp
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases hfind : (List.range L).find? (fun i => T₁.getD i false != T₂.getD i false) with
    | none => rfl
    | some i =>
      obtain ⟨hiLt, hdiff, hagree⟩ := find_range_first_diff hfind
      have hT₁len : T₁.length = L := by rw [hT₁, machine.length_oracleReplies]
      have htakeEq : T₁.take i = T₂.take i := by
        refine List.ext_getElem (by simp [hT₁len, hT₂len]) fun j hj₁ hj₂ => ?_
        have hjLt : j < i := by simp at hj₁; omega
        simp only [List.getElem_take]
        rw [← List.getD_eq_getElem T₁ false (by omega),
          ← List.getD_eq_getElem T₂ false (by omega)]
        exact hagree j hjLt
      have hcfgEq : machine.replayPrefix inp T₁ i = machine.replayPrefix inp T₂ i := by
        simp only [replayPrefix, htakeEq]
      dsimp only
      cases hb₁ : T₁.getD i false with
      | true => simp only [↓reduceIte]
      | false =>
        have hb₂ : T₂.getD i false = true := by
          cases h : T₂.getD i false
          · rw [hb₁, h] at hdiff; exact absurd rfl hdiff
          · rfl
        obtain ⟨hq, hmem⟩ := hT₂sound hv₂ i hiLt hb₂
        have hcan := machine.getD_oracleReplies (fun q => decide (q ∈ O)) L inp i hiLt
        dsimp only at hcan
        rw [← hT₁, hb₁, hcfgEq, hq] at hcan
        simp only [↓reduceIte, hmem, decide_true] at hcan
        exact Bool.noConfusion hcan

private theorem selectTranscript_right_canonical {k m : ℕ}
    (machine : MultiTapePTM k Bool (Fin m) Unit) (O : Set (List Bool))
    (inp T₁ T₂ : List Bool) (v₁ : Bool) (L : ℕ)
    (hT₂ : T₂ = machine.oracleReplies (fun q => by classical exact decide (q ∈ O)) L inp)
    (hT₁len : T₁.length = L)
    (hT₁sound : v₁ = true → ∀ i < L, T₁.getD i false = true →
      (machine.pendingQuery (machine.replayPrefix inp T₁ i)).isSome = true ∧
        machine.pendingRequest (machine.replayPrefix inp T₁ i) ∈ O) :
    selectTranscript T₁ T₂ v₁ true L = T₂ := by
  classical
  unfold selectTranscript
  cases hv₁ : v₁ with
  | false => simp
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases hfind : (List.range L).find? (fun i => T₁.getD i false != T₂.getD i false) with
    | none =>
      dsimp only
      have hT₂len : T₂.length = L := by rw [hT₂, machine.length_oracleReplies]
      refine List.ext_getElem (by omega) fun j hj₁ hj₂ => ?_
      have hjL : j < L := by omega
      have hfb := List.find?_eq_none.mp hfind j (List.mem_range.mpr hjL)
      rw [← List.getD_eq_getElem T₁ false hj₁, ← List.getD_eq_getElem T₂ false hj₂]
      simpa using hfb
    | some i =>
      dsimp only
      obtain ⟨hiLt, hdiff, hagree⟩ := find_range_first_diff hfind
      have hT₂len : T₂.length = L := by rw [hT₂, machine.length_oracleReplies]
      have htakeEq : T₁.take i = T₂.take i := by
        refine List.ext_getElem (by simp [hT₁len, hT₂len]) fun j hj₁ hj₂ => ?_
        have hjLt : j < i := by simp at hj₁; omega
        simp only [List.getElem_take]
        rw [← List.getD_eq_getElem T₁ false (by omega),
          ← List.getD_eq_getElem T₂ false (by omega)]
        exact hagree j hjLt
      have hcfgEq : machine.replayPrefix inp T₁ i = machine.replayPrefix inp T₂ i := by
        simp only [replayPrefix, htakeEq]
      cases hb₁ : T₁.getD i false with
      | false => simp
      | true =>
        have hb₂ : T₂.getD i false = false := by
          cases h : T₂.getD i false
          · rfl
          · rw [hb₁, h] at hdiff; exact absurd rfl hdiff
        obtain ⟨hq, hmem⟩ := hT₁sound hv₁ i hiLt hb₁
        have hcan := machine.getD_oracleReplies (fun q => decide (q ∈ O)) L inp i hiLt
        dsimp only at hcan
        rw [← hT₂, hb₂, ← hcfgEq, hq] at hcan
        simp only [↓reduceIte, hmem, decide_true] at hcan
        exact Bool.noConfusion hcan

/-- **Theorem `thm:post_process` (`[CHR23, Theorem 2.3]`, relativized)**
(`ECCC_4_4_2024.tex:680-682`): composing a single-valued `FS_2P^A` algorithm `f` with an
`FP^{NP^A}` post-processor `B(a, f(a))` yields a single-valued `FS_2P^A` algorithm. -/
theorem singleValuedFS2POracle_postProcess {A O : Set (List Bool)}
    {enc : α ↪ List Bool} (hO : O ∈ NPWithOracle A encBits)
    {f : α → List Bool} {ℓf : Polynomial ℕ}
    {Vf : α × (List Bool × List Bool) → List Bool}
    (hVf : ComputableInPolyTimeWithOracle A Vf (encPair enc (encPair encBits encBits)) encBits)
    (hf : ∀ a, FS2POutputs enc ℓf Vf a (f a))
    {B : α × List Bool → List Bool}
    (hB : ComputableInPolyTimeWithOracle O B (encPair enc encBits) encBits) :
    ∃ (ℓ : Polynomial ℕ) (V : α × (List Bool × List Bool) → List Bool),
      ComputableInPolyTimeWithOracle A V (encPair enc (encPair encBits encBits)) encBits ∧
        ∀ a, FS2POutputs enc ℓ V a (B (a, f a)) := by
  classical
  obtain ⟨pO, VO, hVO, hOver⟩ := hO
  obtain ⟨k, m, machine, pB, hBrep⟩ := hB.exists_replayOutput
  obtain ⟨qy, hqy⟩ := hVf.polyBounded_length.exists_polynomial
  let pIn : Polynomial ℕ :=
    Polynomial.C 2 * Polynomial.X + Polynomial.C 3 * ℓf + Polynomial.C 4
  let pInp : Polynomial ℕ :=
    Polynomial.C 2 * Polynomial.X + Polynomial.C 1 + qy.comp pIn
  let pT : Polynomial ℕ := pB.comp pInp
  let pW : Polynomial ℕ := pO.comp pT
  let ℓ : Polynomial ℕ := ℓf + pT + pT * pW
  let Vpost : α × (List Bool × List Bool) → List Bool := fun q =>
    let a := q.1
    let n := (enc a).length
    let Lf := ℓf.eval n
    let T := pT.eval n
    let W := pW.eval n
    let πf1 := q.2.1.take Lf
    let T1raw := (q.2.1.drop Lf).take T
    let W1 := q.2.1.drop (Lf + T)
    let πf2 := q.2.2.take Lf
    let T2raw := (q.2.2.drop Lf).take T
    let W2 := q.2.2.drop (Lf + T)
    let y := Vf (a, (πf1, πf2))
    let inp := encPair enc encBits (a, y)
    let L := min T (pB.eval inp.length)
    let T1 := T1raw.take L
    let T2 := T2raw.take L
    let v1 := verifyTrans machine pO VO inp T1 W1 L W
    let v2 := verifyTrans machine pO VO inp T2 W2 L W
    machine.replayOutput inp (selectTranscript T1 T2 v1 v2 L)
  have hVpost : ComputableInPolyTimeWithOracle A Vpost
      (encPair enc (encPair encBits encBits)) encBits := by
    let encIn := encPair enc (encPair encBits encBits)
    have ha := ComputableInPolyTime.fst enc (encPair encBits encBits)
    have hP1 := (ComputableInPolyTime.snd enc (encPair encBits encBits)).fst'
    have hP2 := (ComputableInPolyTime.snd enc (encPair encBits encBits)).snd'
    have hn : ComputableInPolyTime (fun q : α × (List Bool × List Bool) => (enc q.1).length)
        encIn encUnary :=
      ComputableInPolyTime.length_bits_comp ha.encoding_comp
    have hLf := (ComputableInPolyTime.unary_eval ℓf).comp hn
    have hT := (ComputableInPolyTime.unary_eval pT).comp hn
    have hW := (ComputableInPolyTime.unary_eval pW).comp hn
    have hLfT := ComputableInPolyTime.unary_add' hLf hT
    have hπf1 := ComputableInPolyTime.bitsTakeWithInput hP1 hLf
    have hπf2 := ComputableInPolyTime.bitsTakeWithInput hP2 hLf
    have hT1raw := ComputableInPolyTime.bitsTakeWithInput
      (ComputableInPolyTime.bitsDropWithInput hP1 hLf) hT
    have hT2raw := ComputableInPolyTime.bitsTakeWithInput
      (ComputableInPolyTime.bitsDropWithInput hP2 hLf) hT
    have hW1 := ComputableInPolyTime.bitsDropWithInput hP1 hLfT
    have hW2 := ComputableInPolyTime.bitsDropWithInput hP2 hLfT
    have hy : ComputableInPolyTimeWithOracle A
        (fun q : α × (List Bool × List Bool) =>
          Vf (q.1, (q.2.1.take (ℓf.eval (enc q.1).length),
            q.2.2.take (ℓf.eval (enc q.1).length)))) encIn encBits :=
      hVf.preprocess (ha.prod (hπf1.prod hπf2))
    let mkCtx : (α × (List Bool × List Bool)) × List Bool →
        ((List Bool × List Bool) × (List Bool × (ℕ × ℕ))) ×
        ((List Bool × List Bool) × (List Bool × (ℕ × ℕ))) := fun qy =>
      let q := qy.1
      let y := qy.2
      let n := (enc q.1).length
      let Lf := ℓf.eval n
      let T := pT.eval n
      let W := pW.eval n
      let inp := encPair enc encBits (q.1, y)
      let L := min T (pB.eval inp.length)
      let T1 := ((q.2.1.drop Lf).take T).take L
      let T2 := ((q.2.2.drop Lf).take T).take L
      let W1 := q.2.1.drop (Lf + T)
      let W2 := q.2.2.drop (Lf + T)
      (((inp, T1), (W1, (L, W))), ((inp, T2), (W2, (L, W))))
    let encCtx := encPair (encPair encBits encBits) (encPair encBits (encPair encUnary encUnary))
    have hmkCtx : ComputableInPolyTime mkCtx (encPair encIn encBits) (encPair encCtx encCtx) := by
      have hq := ComputableInPolyTime.fst encIn encBits
      have hy' := ComputableInPolyTime.snd encIn encBits
      have hinp : ComputableInPolyTime
          (fun qy : (α × (List Bool × List Bool)) × List Bool =>
            encPair enc encBits (qy.1.1, qy.2))
          (encPair encIn encBits) encBits :=
        ((ha.comp hq).prod hy').encoding_comp
      have hpBLen := (ComputableInPolyTime.unary_eval pB).comp
        (ComputableInPolyTime.length_bits_comp hinp)
      have hT' := hT.comp hq
      have hW' := hW.comp hq
      have hL : ComputableInPolyTime
          (fun qy : (α × (List Bool × List Bool)) × List Bool =>
            min (pT.eval (enc qy.1.1).length) (pB.eval (encPair enc encBits (qy.1.1, qy.2)).length))
          (encPair encIn encBits) encUnary := by
        have hite := ComputableInPolyTime.ite'
          (ComputableInPolyTime.unary_le.comp (hT'.prod hpBLen)) hT' hpBLen
        refine hite.of_enc_eq fun qy => congrArg encUnary ?_
        dsimp only [Function.comp_apply]
        simp only [decide_eq_true_eq, min_def]
      have hT1 := ComputableInPolyTime.bitsTakeWithInput (hT1raw.comp hq) hL
      have hT2 := ComputableInPolyTime.bitsTakeWithInput (hT2raw.comp hq) hL
      have hctx1 := (hinp.prod hT1).prod ((hW1.comp hq).prod (hL.prod hW'))
      have hctx2 := (hinp.prod hT2).prod ((hW2.comp hq).prod (hL.prod hW'))
      exact hctx1.prod hctx2
    have hctxs : ComputableInPolyTimeWithOracle A
        (fun q => mkCtx (q, Vf (q.1, (q.2.1.take (ℓf.eval (enc q.1).length),
          q.2.2.take (ℓf.eval (enc q.1).length)))))
        encIn (encPair encCtx encCtx) :=
      ((ComputableInPolyTime.id'.computableInPolyTimeWithOracle A).prod hy).map hmkCtx
    have hv1 : ComputableInPolyTimeWithOracle A
        (fun p : ((List Bool × List Bool) × (List Bool × (ℕ × ℕ))) ×
            ((List Bool × List Bool) × (List Bool × (ℕ × ℕ))) =>
          verifyTrans machine pO VO p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2.1 p.1.2.2.2)
        (encPair encCtx encCtx) encBool :=
      (computableInPolyTimeWithOracle_verifyTrans machine pO hVO).preprocess
        (ComputableInPolyTime.fst encCtx encCtx)
    have hv2 : ComputableInPolyTimeWithOracle A
        (fun p : ((List Bool × List Bool) × (List Bool × (ℕ × ℕ))) ×
            ((List Bool × List Bool) × (List Bool × (ℕ × ℕ))) =>
          verifyTrans machine pO VO p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
        (encPair encCtx encCtx) encBool :=
      (computableInPolyTimeWithOracle_verifyTrans machine pO hVO).preprocess
        (ComputableInPolyTime.snd encCtx encCtx)
    have hvBoth := (hv1.prod hv2).comp hctxs
    have hfinal : ComputableInPolyTime
        (fun p : (((List Bool × List Bool) × (List Bool × (ℕ × ℕ))) ×
            ((List Bool × List Bool) × (List Bool × (ℕ × ℕ)))) × (Bool × Bool) =>
          machine.replayOutput p.1.1.1.1
            (selectTranscript p.1.1.1.2 p.1.2.1.2 p.2.1 p.2.2 p.1.1.2.2.1))
        (encPair (encPair encCtx encCtx) (encPair encBool encBool)) encBits := by
      have hp1 := ComputableInPolyTime.fst (encPair encCtx encCtx) (encPair encBool encBool)
      have hp2 := ComputableInPolyTime.snd (encPair encCtx encCtx) (encPair encBool encBool)
      have hsel := computableInPolyTime_selectTranscript.comp
        ((hp1.fst'.fst'.snd'.prod hp1.snd'.fst'.snd').prod (hp2.prod hp1.fst'.snd'.snd'.fst'))
      exact machine.computableInPolyTime_replayOutput.comp (hp1.fst'.fst'.fst'.prod hsel)
    have hres := (hctxs.prod hvBoth).map hfinal
    refine Eq.mp ?_ hres
    congr 1
  refine ⟨ℓ, Vpost, hVpost, fun a => ?_⟩
  obtain ⟨⟨πf1Star, hπf1Len, hπf1All⟩, ⟨πf2Star, hπf2Len, hπf2All⟩⟩ := hf a
  let n := (enc a).length
  let Lf := ℓf.eval n
  let T := pT.eval n
  let W := pW.eval n
  let inpStar := encPair enc encBits (a, f a)
  let LStar := pB.eval inpStar.length
  have hLStarLe : LStar ≤ T := by
    have hinLen : (encPair enc (encPair encBits encBits) (a, (πf1Star, πf2Star))).length ≤
        pIn.eval n := by
      rw [length_encPair, length_encPair]
      dsimp only
      simp only [encBits_apply, hπf1Len, hπf2Len, pIn, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X]
      change 2 * n + 1 + (2 * ℓf.eval n + 1 + ℓf.eval n) ≤ 2 * n + 3 * ℓf.eval n + 4
      omega
    have hfaEq : Vf (a, (πf1Star, πf2Star)) = f a := hπf1All πf2Star hπf2Len
    have hfaLen : (f a).length ≤ (qy.comp pIn).eval n := by
      rw [← hfaEq, Polynomial.eval_comp]
      exact (hqy (a, (πf1Star, πf2Star))).trans (poly_eval_mono qy hinLen)
    have hinpLen : inpStar.length ≤ pInp.eval n := by
      rw [length_encPair]
      dsimp only
      simp only [pInp, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, encBits_apply]
      change 2 * n + 1 + (f a).length ≤ 2 * n + 1 + (qy.comp pIn).eval n
      omega
    simpa only [LStar, T, pT, Polynomial.eval_comp] using poly_eval_mono pB hinpLen
  let Tcan := machine.oracleReplies (fun q => decide (q ∈ O)) LStar inpStar
  have hTcanLen : Tcan.length = LStar := machine.length_oracleReplies _ LStar inpStar
  let Tpad := Tcan ++ List.replicate (T - LStar) false
  have hTpadLen : Tpad.length = T := by simp [Tpad, hTcanLen]; omega
  let witBlock : ℕ → List Bool := fun i =>
    if h : i < LStar ∧ Tcan.getD i false = true then
      let q := machine.pendingRequest (machine.replayPrefix inpStar Tcan i)
      if hq : q ∈ O then
        let w := Classical.choose ((hOver q).mp hq)
        w ++ List.replicate (W - w.length) false
      else List.replicate W false
    else List.replicate W false
  have hwitBlockLen : ∀ i, (witBlock i).length = W := by
    intro i
    dsimp only [witBlock]
    split_ifs with h hq
    · have hwLen : (Classical.choose ((hOver _).mp hq)).length =
          pO.eval (machine.pendingRequest (machine.replayPrefix inpStar Tcan i)).length :=
        (Classical.choose_spec ((hOver _).mp hq)).1
      have hqLen : (machine.pendingRequest (machine.replayPrefix inpStar Tcan i)).length ≤ T := by
        have h1 := machine.length_pendingRequest_replayPrefix_le inpStar Tcan i
        rw [hTcanLen] at h1
        exact h1.trans ((min_le_right _ _).trans hLStarLe)
      have hpOLe : pO.eval (machine.pendingRequest (machine.replayPrefix inpStar Tcan i)).length ≤
          W := by
        simpa only [W, pW, Polynomial.eval_comp] using poly_eval_mono pO hqLen
      simp only [List.length_append, List.length_replicate]
      omega
    · exact List.length_replicate
    · exact List.length_replicate
  let Wflat := (List.range T).flatMap witBlock
  have hWflatLen : Wflat.length = T * W := length_flatMap_fixed witBlock hwitBlockLen T
  have hcanValid : verifyTrans machine pO VO inpStar Tcan Wflat LStar W = true := by
    rw [verifyTrans, (verifyTransStep_iterate machine pO VO inpStar Tcan Wflat W LStar).2]
    intro i hi hbit
    have hcanBit := machine.getD_oracleReplies (fun q => decide (q ∈ O)) LStar inpStar i hi
    dsimp only at hcanBit
    change Tcan.getD i false = _ at hcanBit
    rw [hbit] at hcanBit
    have hqIsSome : (machine.pendingQuery (machine.replayPrefix inpStar Tcan i)).isSome = true := by
      cases hq : (machine.pendingQuery (machine.replayPrefix inpStar Tcan i)).isSome
      · change true = if (machine.pendingQuery (machine.replayPrefix inpStar Tcan i)).isSome = true
          then _ else false at hcanBit
        simp [hq] at hcanBit
      · rfl
    have hqMem : machine.pendingRequest (machine.replayPrefix inpStar Tcan i) ∈ O := by
      change true = if (machine.pendingQuery (machine.replayPrefix inpStar Tcan i)).isSome = true
        then decide (machine.pendingRequest (machine.replayPrefix inpStar Tcan i) ∈ O)
        else false at hcanBit
      simp only [hqIsSome, ↓reduceIte] at hcanBit
      exact of_decide_eq_true hcanBit.symm
    refine ⟨hqIsSome, ?_⟩
    have hiT : i < T := lt_of_lt_of_le hi hLStarLe
    rw [drop_take_flatMap_fixed witBlock hwitBlockLen T i hiT]
    dsimp only [witBlock]
    simp only [hi, hbit, and_self, ↓reduceDIte, hqMem]
    have hspec := Classical.choose_spec ((hOver _).mp hqMem)
    have hwLen' : (Classical.choose ((hOver _).mp hqMem)).length =
        pO.eval (machine.pendingRequest (machine.replayPrefix inpStar Tcan i)).length :=
      hspec.1
    rw [List.take_left' hwLen']
    exact hspec.2
  have hsound : ∀ (Tother Wother : List Bool), Wother.length = T * W →
      verifyTrans machine pO VO inpStar Tother Wother LStar W = true →
      ∀ i < LStar, Tother.getD i false = true →
        (machine.pendingQuery (machine.replayPrefix inpStar Tother i)).isSome = true ∧
          machine.pendingRequest (machine.replayPrefix inpStar Tother i) ∈ O := by
    intro Tother Wother hWother hv i hi hbit
    have hstep := ((verifyTransStep_iterate machine pO VO inpStar Tother Wother W LStar).2).mp
      hv i hi hbit
    refine ⟨hstep.1, (hOver _).mpr ⟨_, ?_, hstep.2⟩⟩
    have hqLen : (machine.pendingRequest (machine.replayPrefix inpStar Tother i)).length ≤ T := by
      have h1 := machine.length_pendingRequest_replayPrefix_le inpStar Tother i
      exact h1.trans ((min_le_left _ _).trans (le_of_lt (lt_of_lt_of_le hi hLStarLe)))
    have hpOLe : pO.eval (machine.pendingRequest (machine.replayPrefix inpStar Tother i)).length ≤
        W := by
      simpa only [W, pW, Polynomial.eval_comp] using poly_eval_mono pO hqLen
    have hiT : i < T := lt_of_lt_of_le hi hLStarLe
    have hdropLe : W ≤ (Wother.drop (i * W)).length := by
      rw [List.length_drop, hWother]
      have hmul : (i + 1) * W ≤ T * W := Nat.mul_le_mul_right W (Nat.succ_le_of_lt hiT)
      rw [Nat.add_mul, Nat.one_mul] at hmul
      omega
    have hslotLen : ((Wother.drop (i * W)).take W).length = W := by
      rw [List.length_take, Nat.min_eq_left hdropLe]
    rw [List.length_take, hslotLen, Nat.min_eq_left hpOLe, encBits_apply]
  have hℓeval : ℓ.eval n = Lf + T + T * W := by
    simp only [ℓ, Lf, T, W, Polynomial.eval_add, Polynomial.eval_mul]
  have hminEq : min T LStar = LStar := Nat.min_eq_right hLStarLe
  have hrepStar : machine.replayOutput inpStar Tcan = B (a, f a) := by
    simpa only [Tcan, LStar, inpStar, encBits_apply] using hBrep (a, f a)
  constructor
  · refine ⟨πf1Star ++ Tpad ++ Wflat, by simp [hπf1Len, hTpadLen, hWflatLen, hℓeval, Lf, n]; omega,
      fun P₂ hP₂ => ?_⟩
    have htake1 : (πf1Star ++ Tpad ++ Wflat).take Lf = πf1Star := by
      rw [List.append_assoc, List.take_left' hπf1Len]
    have hdrop1 : ((πf1Star ++ Tpad ++ Wflat).drop Lf).take T = Tpad := by
      rw [List.append_assoc, List.drop_left' hπf1Len, List.take_left' hTpadLen]
    have hdropW1 : (πf1Star ++ Tpad ++ Wflat).drop (Lf + T) = Wflat := by
      have hlen12 : (πf1Star ++ Tpad).length = Lf + T := by simp [hπf1Len, hTpadLen, Lf, n]
      exact List.drop_left' hlen12
    have hπf2Len' : (P₂.take Lf).length = Lf := by
      rw [List.length_take, hP₂, hℓeval]; omega
    have hT2Len' : (((P₂.drop Lf).take T).take LStar).length = LStar := by
      rw [List.length_take, List.length_take, List.length_drop, hP₂, hℓeval]; omega
    have hW2Len' : (P₂.drop (Lf + T)).length = T * W := by
      rw [List.length_drop, hP₂, hℓeval]; omega
    have hyEq : Vf (a, (πf1Star, P₂.take Lf)) = f a := hπf1All (P₂.take Lf) hπf2Len'
    have hTpadTake : Tpad.take LStar = Tcan := List.take_left' hTcanLen
    dsimp only [Vpost]
    change machine.replayOutput (encPair enc encBits (a, Vf (a, ((πf1Star ++ Tpad ++ Wflat).take Lf,
        P₂.take Lf))))
      (selectTranscript
        ((((πf1Star ++ Tpad ++ Wflat).drop Lf).take T).take
          (min T (pB.eval (encPair enc encBits (a, Vf (a, ((πf1Star ++ Tpad ++ Wflat).take Lf,
            P₂.take Lf)))).length)))
        (((P₂.drop Lf).take T).take
          (min T (pB.eval (encPair enc encBits (a, Vf (a, ((πf1Star ++ Tpad ++ Wflat).take Lf,
            P₂.take Lf)))).length)))
        (verifyTrans machine pO VO
          (encPair enc encBits (a, Vf (a, ((πf1Star ++ Tpad ++ Wflat).take Lf, P₂.take Lf))))
          ((((πf1Star ++ Tpad ++ Wflat).drop Lf).take T).take
            (min T (pB.eval (encPair enc encBits (a, Vf (a, ((πf1Star ++ Tpad ++ Wflat).take Lf,
              P₂.take Lf)))).length)))
          ((πf1Star ++ Tpad ++ Wflat).drop (Lf + T))
          (min T (pB.eval (encPair enc encBits (a, Vf (a, ((πf1Star ++ Tpad ++ Wflat).take Lf,
            P₂.take Lf)))).length)) W)
        (verifyTrans machine pO VO
          (encPair enc encBits (a, Vf (a, ((πf1Star ++ Tpad ++ Wflat).take Lf, P₂.take Lf))))
          (((P₂.drop Lf).take T).take
            (min T (pB.eval (encPair enc encBits (a, Vf (a, ((πf1Star ++ Tpad ++ Wflat).take Lf,
              P₂.take Lf)))).length)))
          (P₂.drop (Lf + T))
          (min T (pB.eval (encPair enc encBits (a, Vf (a, ((πf1Star ++ Tpad ++ Wflat).take Lf,
            P₂.take Lf)))).length)) W)
        (min T (pB.eval (encPair enc encBits (a, Vf (a, ((πf1Star ++ Tpad ++ Wflat).take Lf,
          P₂.take Lf)))).length))) = B (a, f a)
    rw [htake1, hdrop1, hdropW1, hyEq]
    change machine.replayOutput inpStar
      (selectTranscript (Tpad.take (min T LStar)) (((P₂.drop Lf).take T).take (min T LStar))
        (verifyTrans machine pO VO inpStar (Tpad.take (min T LStar)) Wflat (min T LStar) W)
        (verifyTrans machine pO VO inpStar (((P₂.drop Lf).take T).take (min T LStar))
          (P₂.drop (Lf + T)) (min T LStar) W)
        (min T LStar)) = B (a, f a)
    rw [hminEq, hTpadTake, hcanValid,
      selectTranscript_left_canonical machine O inpStar Tcan _ _ LStar rfl hT2Len'
        (hsound _ _ hW2Len')]
    exact hrepStar
  · refine ⟨πf2Star ++ Tpad ++ Wflat, by simp [hπf2Len, hTpadLen, hWflatLen, hℓeval, Lf, n]; omega,
      fun P₁ hP₁ => ?_⟩
    have htake2 : (πf2Star ++ Tpad ++ Wflat).take Lf = πf2Star := by
      rw [List.append_assoc, List.take_left' hπf2Len]
    have hdrop2 : ((πf2Star ++ Tpad ++ Wflat).drop Lf).take T = Tpad := by
      rw [List.append_assoc, List.drop_left' hπf2Len, List.take_left' hTpadLen]
    have hdropW2 : (πf2Star ++ Tpad ++ Wflat).drop (Lf + T) = Wflat := by
      have hlen12 : (πf2Star ++ Tpad).length = Lf + T := by simp [hπf2Len, hTpadLen, Lf, n]
      exact List.drop_left' hlen12
    have hπf1Len' : (P₁.take Lf).length = Lf := by
      rw [List.length_take, hP₁, hℓeval]; omega
    have hT1Len' : (((P₁.drop Lf).take T).take LStar).length = LStar := by
      rw [List.length_take, List.length_take, List.length_drop, hP₁, hℓeval]; omega
    have hW1Len' : (P₁.drop (Lf + T)).length = T * W := by
      rw [List.length_drop, hP₁, hℓeval]; omega
    have hyEq : Vf (a, (P₁.take Lf, πf2Star)) = f a := hπf2All (P₁.take Lf) hπf1Len'
    have hTpadTake : Tpad.take LStar = Tcan := List.take_left' hTcanLen
    dsimp only [Vpost]
    change machine.replayOutput (encPair enc encBits (a, Vf (a, (P₁.take Lf,
        (πf2Star ++ Tpad ++ Wflat).take Lf))))
      (selectTranscript
        (((P₁.drop Lf).take T).take
          (min T (pB.eval (encPair enc encBits (a, Vf (a, (P₁.take Lf,
            (πf2Star ++ Tpad ++ Wflat).take Lf)))).length)))
        ((((πf2Star ++ Tpad ++ Wflat).drop Lf).take T).take
          (min T (pB.eval (encPair enc encBits (a, Vf (a, (P₁.take Lf,
            (πf2Star ++ Tpad ++ Wflat).take Lf)))).length)))
        (verifyTrans machine pO VO
          (encPair enc encBits (a, Vf (a, (P₁.take Lf, (πf2Star ++ Tpad ++ Wflat).take Lf))))
          (((P₁.drop Lf).take T).take
            (min T (pB.eval (encPair enc encBits (a, Vf (a, (P₁.take Lf,
              (πf2Star ++ Tpad ++ Wflat).take Lf)))).length)))
          (P₁.drop (Lf + T))
          (min T (pB.eval (encPair enc encBits (a, Vf (a, (P₁.take Lf,
            (πf2Star ++ Tpad ++ Wflat).take Lf)))).length)) W)
        (verifyTrans machine pO VO
          (encPair enc encBits (a, Vf (a, (P₁.take Lf, (πf2Star ++ Tpad ++ Wflat).take Lf))))
          ((((πf2Star ++ Tpad ++ Wflat).drop Lf).take T).take
            (min T (pB.eval (encPair enc encBits (a, Vf (a, (P₁.take Lf,
              (πf2Star ++ Tpad ++ Wflat).take Lf)))).length)))
          ((πf2Star ++ Tpad ++ Wflat).drop (Lf + T))
          (min T (pB.eval (encPair enc encBits (a, Vf (a, (P₁.take Lf,
            (πf2Star ++ Tpad ++ Wflat).take Lf)))).length)) W)
        (min T (pB.eval (encPair enc encBits (a, Vf (a, (P₁.take Lf,
          (πf2Star ++ Tpad ++ Wflat).take Lf)))).length))) = B (a, f a)
    rw [htake2, hdrop2, hdropW2, hyEq]
    change machine.replayOutput inpStar
      (selectTranscript (((P₁.drop Lf).take T).take (min T LStar)) (Tpad.take (min T LStar))
        (verifyTrans machine pO VO inpStar (((P₁.drop Lf).take T).take (min T LStar))
          (P₁.drop (Lf + T)) (min T LStar) W)
        (verifyTrans machine pO VO inpStar (Tpad.take (min T LStar)) Wflat (min T LStar) W)
        (min T LStar)) = B (a, f a)
    rw [hminEq, hTpadTake, hcanValid,
      selectTranscript_right_canonical machine O inpStar _ Tcan _ LStar rfl hT1Len'
        (hsound _ _ hW1Len')]
    exact hrepStar

/-- Search-problem wrapper for `Theorem thm:post_process` (relativized). -/
theorem SingleValuedFS2POracle.postProcess {A O : Set (List Bool)} {enc : α ↪ List Bool}
    {R S : α → List Bool → Prop} (hO : O ∈ NPWithOracle A encBits)
    (hR : SingleValuedFS2POracle A enc R) {B : α × List Bool → List Bool}
    (hB : ComputableInPolyTimeWithOracle O B (encPair enc encBits) encBits)
    (hmap : ∀ a y, R a y → S a (B (a, y))) :
    SingleValuedFS2POracle A enc S := by
  classical
  obtain ⟨ℓf, Vf, hVf, hspec⟩ := hR
  let f : α → List Bool := fun a => Classical.choose (hspec a)
  have hf : ∀ a, FS2POutputs enc ℓf Vf a (f a) := fun a => (Classical.choose_spec (hspec a)).1
  have hRf : ∀ a, R a (f a) := fun a => (Classical.choose_spec (hspec a)).2
  obtain ⟨ℓ, V, hV, hVspec⟩ := singleValuedFS2POracle_postProcess hO hVf hf hB
  exact ⟨ℓ, V, hV, fun a => ⟨B (a, f a), hVspec a, hmap a (f a) (hRf a)⟩⟩

/-- **Theorem `thm:post_process` (`[CHR23, Theorem 2.3]`, unrelativized)**
(`ECCC_4_4_2024.tex:680-682`): composing a single-valued `FS_2P` algorithm with an
`FP^{NP}` post-processor yields a single-valued `FS_2P` algorithm. -/
theorem singleValuedFS2P_postProcess {O : Set (List Bool)} {enc : α ↪ List Bool}
    (hO : O ∈ NP encBits) {f : α → List Bool} {ℓf : Polynomial ℕ}
    {Vf : α × (List Bool × List Bool) → List Bool}
    (hVf : ComputableInPolyTime Vf (encPair enc (encPair encBits encBits)) encBits)
    (hf : ∀ a, FS2POutputs enc ℓf Vf a (f a))
    {B : α × List Bool → List Bool}
    (hB : ComputableInPolyTimeWithOracle O B (encPair enc encBits) encBits) :
    ∃ (ℓ : Polynomial ℕ) (V : α × (List Bool × List Bool) → List Bool),
      ComputableInPolyTime V (encPair enc (encPair encBits encBits)) encBits ∧
        ∀ a, FS2POutputs enc ℓ V a (B (a, f a)) := by
  have hO' : O ∈ NPWithOracle ∅ encBits := by
    rw [NPWithOracle_eq_NP empty_mem_P]; exact hO
  obtain ⟨ℓ, V, hV, hspec⟩ :=
    singleValuedFS2POracle_postProcess hO' (hVf.computableInPolyTimeWithOracle ∅) hf hB
  exact ⟨ℓ, V, hV.computableInPolyTime empty_mem_P, hspec⟩

end PostProcess

end Papers.arxiv_2310_17762
