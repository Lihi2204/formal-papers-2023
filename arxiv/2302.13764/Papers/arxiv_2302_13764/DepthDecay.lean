module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timon Barlag, Florian Chudigiewitsch,
   Sabrina Alexandra Gaube, "Logical Characterization of Algebraic Circuit Classes over Integral
   Domains", arXiv:2302.13764, https://arxiv.org/abs/2302.13764. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2302_13764.CircuitCombinators

import Cslib.Computability.Circuit.Depth
import CslibFrontier.Computability.Circuit.Program
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases

/-!
# Appendix A: Bounding Circuit Depth via Layer-Size Decay

This module formalizes Appendix A (`arxiv_ringcircs.tex:2366-2389`) of Timon Barlag, Florian
Chudigiewitsch, and Sabrina Alexandra Gaube, *"Logical Characterization of Algebraic Circuit
Classes over Integral Domains"* (`arXiv:2302.13764`):

* **Definition A.1** (`circuitLayer`, `circuitGateLayer`, `layerSize`): the `k`-th layer `L_k` of
  a circuit `C` (depth-`k` nodes, with the `n` input wires forming layer `0` so `layerSize C 0 = n`,
  and internal gates of depth `k` forming layer `k ≥ 1`).
* **Lemma A.2** (`depth_le_of_layer_decay`, `depth_family_le_of_layer_decay`): if each layer
  satisfies `g_C(k + 1) ≤ ⌊2^(-log_2 n / f(n)) · g_C(k)⌋`, then `C.depth ≤ ⌊f(n)⌋₊`
  (in particular, `(C.depth : ℝ) ≤ f(n)`, hence `O(f(n))`) for all `n ≥ 2` and `f(n) > 0`.
* **Corollary A.3** (`depth_le_polylog_of_layer_decay`): specializing to `f(n) = (log_2 n)^i`
  yields `(C.depth : ℝ) ≤ (log_2 n)^i` (hence `O((log_2 n)^i)`).
-/

namespace Papers.arxiv_2302_13764

open PaperLib PaperLib.OrderedRingCircuit Cslib Cslib.Circuits

universe u

public section

/-! ## Definition A.1: Circuit Layers and Layer Counts -/

/-- **Definition A.1** (`arxiv_ringcircs.tex:2368-2370`): the `k`-th layer `L_k` of a circuit `C`,
consisting of all nodes (input wires at depth `0` and internal gates at depth `k ≥ 1`) whose
circuit depth equals `k`. -/
def circuitLayer {σ : Signature.{u}} {n m : ℕ} (C : Circuit σ n m) (k : ℕ) :
    Finset (Wire n C.size) :=
  Finset.univ.filter fun w : Wire n C.size => C.program.wireDepths w = k

/-- The set of internal gates of `C` at depth `k`. -/
def circuitGateLayer {σ : Signature.{u}} {n m : ℕ} (C : Circuit σ n m) (k : ℕ) :
    Finset (Fin C.size) :=
  Finset.univ.filter fun g : Fin C.size => C.program.wireDepths (.gate g) = k

/-- The number `g_C(k) = |L_k|` of nodes at layer `k` of a circuit `C`
(`arxiv_ringcircs.tex:2373`). -/
def layerSize {σ : Signature.{u}} {n m : ℕ} (C : Circuit σ n m) (k : ℕ) : ℕ :=
  (circuitLayer C k).card

private theorem wireDepths_gate_pos {σ : Signature.{u}} {n : ℕ} :
    ∀ {g : ℕ} (p : Program σ n g) (k : Fin g), 0 < p.wireDepths (.gate k)
  | 0, .empty, k => Fin.elim0 k
  | g + 1, .gate p line, k => by
    refine Fin.lastCases ?_ (fun k' => ?_) k
    · rw [Program.wireDepths_gateWire, Program.depths_gate_last]
      exact Line.depth_pos line p.wireDepths
    · exact (Program.wireDepths_gate_castSucc p line (.gate k')).symm ▸ wireDepths_gate_pos p k'

/-- Layer `0` consists precisely of the `n` input nodes, so `g_C(0) = n`. -/
theorem layerSize_zero {σ : Signature.{u}} {n m : ℕ} (C : Circuit σ n m) :
    layerSize C 0 = n := by
  have hEq : circuitLayer C 0 = Finset.univ.image (Wire.input : Fin n → Wire n C.size) := by
    ext w
    simp only [circuitLayer, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    cases w with
    | input i =>
      constructor
      · intro _; exact ⟨i, rfl⟩
      · intro _; rfl
    | gate k =>
      have hpos := wireDepths_gate_pos C.program k
      constructor
      · intro h; omega
      · rintro ⟨_, h⟩; cases h
  rw [layerSize, hEq, Finset.card_image_of_injective _ (fun _ _ h => Wire.input.inj h)]
  simp

/-- For every `k ≥ 1`, layer `k` coincides with the internal gates at depth `k`. -/
theorem layerSize_succ_eq_gateLayer {σ : Signature.{u}} {n m : ℕ} (C : Circuit σ n m) (k : ℕ) :
    layerSize C (k + 1) = (circuitGateLayer C (k + 1)).card := by
  have hEq : circuitLayer C (k + 1) =
      (circuitGateLayer C (k + 1)).image (Wire.gate : Fin C.size → Wire n C.size) := by
    ext w
    simp only [circuitLayer, circuitGateLayer, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image]
    cases w with
    | input i =>
      constructor
      · intro h; exact absurd h (by simp)
      · rintro ⟨_, _, h⟩; cases h
    | gate g =>
      constructor
      · intro h; exact ⟨g, h, rfl⟩
      · rintro ⟨g', hg', h⟩; cases h; exact hg'
  rw [layerSize, hEq, Finset.card_image_of_injective _ (fun _ _ h => Wire.gate.inj h)]

private def liftWire {n g : ℕ} : Wire n g → Wire n (g + 1)
  | .input i => .input i
  | .gate k => .gate k.castSucc

private theorem wireDepths_gate_liftWire {σ : Signature.{u}} {n g : ℕ} (p : Program σ n g)
    (line : Line σ n g) (w : Wire n g) :
    (p.gate line).wireDepths (liftWire w) = p.wireDepths w := by
  cases w with
  | input _ => rfl
  | gate k => exact Program.wireDepths_gate_castSucc p line (.gate k)

private theorem exists_wire_of_depth_le {σ : Signature.{u}} {n : ℕ} :
    ∀ {g : ℕ} (p : Program σ n g) (w : Wire n g) {d : ℕ},
      1 ≤ d → d ≤ p.wireDepths w → ∃ w' : Wire n g, p.wireDepths w' = d
  | 0, .empty, w, d, hd1, hdw => by
    cases w with
    | input _ => simp at hdw; omega
    | gate k => exact Fin.elim0 k
  | g + 1, .gate p line, w, d, hd1, hdw => by
    cases w with
    | input _ => simp at hdw; omega
    | gate k =>
      revert hdw
      refine Fin.lastCases ?_ (fun k' => ?_) k
      · intro hdw'
        rw [Program.wireDepths_gateWire, Program.depths_gate_last] at hdw'
        by_cases heq : line.depth p.wireDepths = d
        · exact ⟨.gate (Fin.last g), by
            rw [Program.wireDepths_gateWire, Program.depths_gate_last, heq]⟩
        · have hex : ∃ a : Fin (σ.2 line.op), d ≤ p.wireDepths (line.wires a) := by
            by_contra h
            push Not at h
            have hle : line.depth p.wireDepths ≤ (d - 1) + 1 :=
              (Line.depth_le_add_one_iff line p.wireDepths).mpr fun a => by
                have := h a; omega
            omega
          obtain ⟨a, ha⟩ := hex
          obtain ⟨w', hw'⟩ := exists_wire_of_depth_le p (line.wires a) hd1 ha
          exact ⟨liftWire w', by rw [wireDepths_gate_liftWire, hw']⟩
      · intro hdw'
        have hdw'' : d ≤ p.wireDepths (.gate k') :=
          (Program.wireDepths_gate_castSucc p line (.gate k')) ▸ hdw'
        obtain ⟨w', hw'⟩ := exists_wire_of_depth_le p (.gate k') hd1 hdw''
        exact ⟨liftWire w', by rw [wireDepths_gate_liftWire, hw']⟩

/-- If layer `d + 1` of `C` is empty, then `C` has depth at most `d`. -/
theorem depth_le_of_layerSize_eq_zero {σ : Signature.{u}} {n m d : ℕ} (C : Circuit σ n m)
    (h0 : layerSize C (d + 1) = 0) : C.depth ≤ d := by
  rw [Circuit.depth_le_iff]
  intro j
  by_contra hgt
  push Not at hgt
  obtain ⟨w', hw'⟩ := exists_wire_of_depth_le C.program (C.outputs j) (Nat.succ_pos d) hgt
  have hmem : w' ∈ circuitLayer C (d + 1) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ w', hw'⟩
  have hpos : 0 < layerSize C (d + 1) := Finset.card_pos.mpr ⟨w', hmem⟩
  omega

/-! ## Lemma A.2 and Corollary A.3: Depth Bounds from Exponential Layer Decay -/

/-- Decay factor `α(n, r) = 2^(-log_2 n / r)` from Lemma A.2 (`arxiv_ringcircs.tex:2373`). -/
noncomputable def layerDecayFactor (n : ℕ) (r : ℝ) : ℝ :=
  (2 : ℝ) ^ (-Real.logb 2 (n : ℝ) / r)

private theorem layerSize_le_mul_pow {σ : Signature.{u}} {n m : ℕ} (C : Circuit σ n m)
    {α : ℝ} (hα : 0 ≤ α)
    (hdecay : ∀ k : ℕ, layerSize C (k + 1) ≤ ⌊α * (layerSize C k : ℝ)⌋₊) :
    ∀ k : ℕ, (layerSize C k : ℝ) ≤ (n : ℝ) * α ^ k
  | 0 => by simp [layerSize_zero]
  | k + 1 => by
    have ih := layerSize_le_mul_pow C hα hdecay k
    have hstep : (layerSize C (k + 1) : ℝ) ≤ α * (layerSize C k : ℝ) := by
      have h1 : (layerSize C (k + 1) : ℝ) ≤ (⌊α * (layerSize C k : ℝ)⌋₊ : ℝ) := by
        exact_mod_cast hdecay k
      exact h1.trans (Nat.floor_le (mul_nonneg hα (Nat.cast_nonneg _)))
    calc (layerSize C (k + 1) : ℝ)
        ≤ α * (layerSize C k : ℝ) := hstep
      _ ≤ α * ((n : ℝ) * α ^ k) := mul_le_mul_of_nonneg_left ih hα
      _ = (n : ℝ) * α ^ (k + 1) := by rw [pow_succ]; ring

/-- **Lemma A.2** (`\label{lemma:bound-circuit-depth-by-factor-for-layer}`,
`arxiv_ringcircs.tex:2372-2384`): if a circuit `C` on `n ≥ 2` inputs satisfies
`g_C(k + 1) ≤ ⌊2^(-log_2 n / r) · g_C(k)⌋` for every `k : ℕ` (with `r > 0`), then
`C.depth ≤ ⌊r⌋₊` (and in particular `(C.depth : ℝ) ≤ r`). -/
theorem depth_le_of_layer_decay {σ : Signature.{u}} {n m : ℕ} (hn : 2 ≤ n) (C : Circuit σ n m)
    {r : ℝ} (hr : 0 < r)
    (hdecay : ∀ k : ℕ, layerSize C (k + 1) ≤ ⌊layerDecayFactor n r * (layerSize C k : ℝ)⌋₊) :
    C.depth ≤ ⌊r⌋₊ := by
  let α := layerDecayFactor n r
  have hαPos : 0 < α := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hnPos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlogPos : 0 < Real.logb 2 (n : ℝ) := Real.logb_pos (by norm_num) hn1
  let d : ℕ := ⌊r⌋₊
  have hrlt : r < ((d + 1 : ℕ) : ℝ) := by
    simpa [d, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one r
  have hexpLt : (-Real.logb 2 (n : ℝ) / r) * ((d + 1 : ℕ) : ℝ) < -Real.logb 2 (n : ℝ) := by
    have h1 : Real.logb 2 (n : ℝ) < (Real.logb 2 (n : ℝ) / r) * ((d + 1 : ℕ) : ℝ) := by
      have hdiv : 1 < ((d + 1 : ℕ) : ℝ) / r := (one_lt_div hr).mpr hrlt
      calc Real.logb 2 (n : ℝ)
          = Real.logb 2 (n : ℝ) * 1 := (mul_one _).symm
        _ < Real.logb 2 (n : ℝ) * (((d + 1 : ℕ) : ℝ) / r) :=
            mul_lt_mul_of_pos_left hdiv hlogPos
        _ = (Real.logb 2 (n : ℝ) / r) * ((d + 1 : ℕ) : ℝ) := by ring
    rw [neg_div, neg_mul]
    linarith
  have hpowEq : α ^ (d + 1) = (2 : ℝ) ^ ((-Real.logb 2 (n : ℝ) / r) * ((d + 1 : ℕ) : ℝ)) := by
    dsimp only [α, layerDecayFactor]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have hrpowNeg : (2 : ℝ) ^ (-Real.logb 2 (n : ℝ)) = (n : ℝ)⁻¹ := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) hnPos]
  have hltOne : (n : ℝ) * α ^ (d + 1) < 1 := by
    rw [hpowEq]
    have hlt := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hexpLt
    rw [hrpowNeg] at hlt
    calc (n : ℝ) * (2 : ℝ) ^ ((-Real.logb 2 (n : ℝ) / r) * ((d + 1 : ℕ) : ℝ))
        < (n : ℝ) * (n : ℝ)⁻¹ := mul_lt_mul_of_pos_left hlt hnPos
      _ = 1 := mul_inv_cancel₀ (ne_of_gt hnPos)
  have hlayerLt : (layerSize C (d + 1) : ℝ) < 1 :=
    (layerSize_le_mul_pow C (le_of_lt hαPos) hdecay (d + 1)).trans_lt hltOne
  have hlayerZero : layerSize C (d + 1) = 0 := by
    have : layerSize C (d + 1) < 1 := by exact_mod_cast hlayerLt
    omega
  exact depth_le_of_layerSize_eq_zero C hlayerZero

/-- **Lemma A.2 (circuit-family form)** (`arxiv_ringcircs.tex:2372-2376`): any circuit family
`(C_n)` satisfying the per-layer decay bound with respect to a positive function `f` has depth
at most `f(n)` (hence `O(f(n))`) for all `n ≥ 2`. -/
theorem depth_family_le_of_layer_decay {σ : Signature.{u}} (C : ∀ n : ℕ, Circuit σ n 1)
    (f : ℕ → ℝ) (hf : ∀ n, 2 ≤ n → 0 < f n)
    (hdecay : ∀ n, 2 ≤ n → ∀ k : ℕ,
      layerSize (C n) (k + 1) ≤ ⌊layerDecayFactor n (f n) * (layerSize (C n) k : ℝ)⌋₊) :
    ∀ n, 2 ≤ n → ((C n).depth : ℝ) ≤ f n := by
  intro n hn
  have hd : (C n).depth ≤ ⌊f n⌋₊ :=
    depth_le_of_layer_decay hn (C n) (hf n hn) (hdecay n hn)
  exact (Nat.cast_le.mpr hd).trans (Nat.floor_le (le_of_lt (hf n hn)))

/-- **Corollary A.3** (`\label{corollary:factor-for-GPR_i}`, `arxiv_ringcircs.tex:2386-2388`):
for any `i : ℕ`, if every layer `k` of a circuit `C` on `n ≥ 2` inputs satisfies
`g_C(k + 1) ≤ ⌊2^(-log_2 n / (log_2 n)^i) · g_C(k)⌋`, then `(C.depth : ℝ) ≤ (log_2 n)^i`
(and `C.depth ≤ ⌊(log_2 n)^i⌋₊`). -/
theorem depth_le_polylog_of_layer_decay {σ : Signature.{u}} {n m : ℕ} (hn : 2 ≤ n) (i : ℕ)
    (C : Circuit σ n m)
    (hdecay : ∀ k : ℕ,
      layerSize C (k + 1) ≤
        ⌊layerDecayFactor n ((Real.logb 2 (n : ℝ)) ^ i) * (layerSize C k : ℝ)⌋₊) :
    C.depth ≤ ⌊(Real.logb 2 (n : ℝ)) ^ i⌋₊ ∧ ((C.depth : ℝ) ≤ (Real.logb 2 (n : ℝ)) ^ i) := by
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hpos : 0 < (Real.logb 2 (n : ℝ)) ^ i :=
    pow_pos (Real.logb_pos (by norm_num) hn1) i
  have hd := depth_le_of_layer_decay hn C hpos hdecay
  exact ⟨hd, (Nat.cast_le.mpr hd).trans (Nat.floor_le (le_of_lt hpos))⟩

/-- Non-degenerate witness for Lemma A.2 and Corollary A.3: a depth-2 binary-tree addition circuit
on `n = 4` inputs over `ℤ` has `layerSize = [4, 2, 1, 0, ...]` and satisfies the layer-decay
inequality with `r = (log_2 4)^1 = 2`, `α = 1/2`, and `depth = 2 ≤ ⌊2⌋₊`. -/
theorem depthDecay_witness :
    ∃ C : AlgebraicCircuit ℤ 4 1,
      (∀ k : ℕ,
        layerSize C (k + 1) ≤
          ⌊layerDecayFactor 4 ((Real.logb 2 (4 : ℝ)) ^ 1) * (layerSize C k : ℝ)⌋₊) ∧
      C.depth = 2 := by
  let p1 : Program (algSignature ℤ) 4 1 :=
    Program.empty.gate ⟨AlgOp.add 1, ![.input 0, .input 1]⟩
  let p2 : Program (algSignature ℤ) 4 2 :=
    p1.gate ⟨AlgOp.add 1, ![.input 2, .input 3]⟩
  let p3 : Program (algSignature ℤ) 4 3 :=
    p2.gate ⟨AlgOp.add 1, ![.gate 0, .gate 1]⟩
  let C : AlgebraicCircuit ℤ 4 1 :=
    { size := 3
      program := p3
      outputs := fun _ => .gate 2 }
  have hg0 : p3.wireDepths (.gate 0) = 1 := by decide
  have hg1 : p3.wireDepths (.gate 1) = 1 := by decide
  have hg2 : p3.wireDepths (.gate 2) = 2 := by decide
  have hlog : Real.logb 2 (4 : ℝ) = 2 := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [h4, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    norm_num
  have hα : layerDecayFactor 4 ((Real.logb 2 (4 : ℝ)) ^ 1) = (1 / 2 : ℝ) := by
    rw [layerDecayFactor, pow_one, Nat.cast_ofNat, hlog]
    have hdiv : -(2 : ℝ) / 2 = (-1 : ℝ) := by norm_num
    rw [hdiv, Real.rpow_neg_one]
    norm_num
  have h0 : layerSize C 0 = 4 := layerSize_zero C
  have h1 : layerSize C 1 = 2 := by
    rw [layerSize_succ_eq_gateLayer]
    have hset : circuitGateLayer C 1 = {0, 1} := by
      ext g
      simp only [circuitGateLayer, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton]
      fin_cases g <;> simp [C, hg0, hg1, hg2]
    rw [hset]
    decide
  have h2 : layerSize C 2 = 1 := by
    rw [layerSize_succ_eq_gateLayer]
    have hset : circuitGateLayer C 2 = {2} := by
      ext g
      simp only [circuitGateLayer, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      fin_cases g <;> simp [C, hg0, hg1, hg2]
    rw [hset]
    decide
  have h3 : ∀ k, 3 ≤ k → layerSize C k = 0 := by
    intro k hk
    cases k with
    | zero => omega
    | succ k' =>
      rw [layerSize_succ_eq_gateLayer, Finset.card_eq_zero]
      ext g
      simp only [circuitGateLayer, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.notMem_empty, iff_false]
      fin_cases g
      · change p3.wireDepths (.gate 0) ≠ k' + 1; omega
      · change p3.wireDepths (.gate 1) ≠ k' + 1; omega
      · change p3.wireDepths (.gate 2) ≠ k' + 1; omega
  have hdepthC : C.depth = 2 := by
    apply le_antisymm
    · rw [Circuit.depth_le_iff]
      intro j
      change p3.wireDepths (.gate 2) ≤ 2
      omega
    · have hle : p3.wireDepths (.gate 2) ≤ C.depth := C.outputDepths_le_depth 0
      omega
  refine ⟨C, fun k => ?_, hdepthC⟩
  rw [hα]
  match k with
  | 0 =>
    rw [h0, h1]
    have : ((1 / 2 : ℝ) * (4 : ℕ)) = (2 : ℕ) := by norm_num
    rw [this, Nat.floor_natCast]
  | 1 =>
    rw [h1, h2]
    have : ((1 / 2 : ℝ) * (2 : ℕ)) = (1 : ℕ) := by norm_num
    rw [this, Nat.floor_natCast]
  | k + 2 =>
    rw [h3 (k + 3) (by omega)]
    exact Nat.zero_le _

end

end Papers.arxiv_2302_13764
