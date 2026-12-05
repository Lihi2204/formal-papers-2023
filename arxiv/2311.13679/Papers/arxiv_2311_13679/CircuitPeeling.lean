module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Slote, "Parity vs. AC0 with simple
   quantum preprocessing", arXiv:2311.13679, https://arxiv.org/abs/2311.13679. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_13679.BlockwiseAmplification
public import Papers.arxiv_2311_13679.QuantumOrSearch
import Cslib.Computability.Circuit.Depth
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Depth-1 Gate Peeling and Sequential Quantum Gate Evaluation

Provides the circuit-peeling and numerical infrastructure supporting the Bun–Kothari–Thaler (2019)
Theorem 5 depth-induction proof for linear-wire-size `AC0` circuits in `LinearSizeAC0.lean`:

- Iterated integer square roots (`iterSqrt`) and real power bounds (`succ_iterSqrt_le_rpow`,
  `div_succ_iterSqrt_le_rpow`, `log_le_rpow_div`, `exists_amp_doublings`).
- Exact `1`-query literal (`exists_exact_lit_alg`) and `0`-query constant (`exists_const_alg`)
  quantum query algorithms.
- Depth-1 gate peeling (`peelProgram`, `peelInput`, `peelCircuit`, `peelCircuit_spec`) reducing
  circuit depth by `1` without increasing `wireSize`.
- Single depth-`≤ 1` gate query algorithms (`exists_depth_one_gate_alg`) and sequential multi-gate
  quantum evaluation (`evalListAlg`) via `pairCtrlAlg`.
-/

public section

namespace Papers.arxiv_2311_13679

open Finset Cslib Cslib.BitString Cslib.Quantum Cslib.QueryComplexity
open Cslib.Circuits Cslib.Circuits.Boolean.Unbounded
open scoped BigOperators

/-! ### Iterated integer square roots and logarithmic amplification bounds -/

/-- `k`-fold iterated integer square root `W ↦ ⌊W^{2^{-k}}⌋`. -/
def iterSqrt : ℕ → ℕ → ℕ
  | 0, W => W
  | k + 1, W => Nat.sqrt (iterSqrt k W)

private theorem iterSqrt_pow_le (k W : ℕ) : (iterSqrt k W) ^ (2 ^ k) ≤ W := by
  induction k with
  | zero => simp [iterSqrt]
  | succ k ih =>
    rw [iterSqrt, pow_succ', pow_mul]
    have hsq : (iterSqrt k W).sqrt ^ 2 ≤ iterSqrt k W := by
      rw [sq]; exact Nat.sqrt_le (iterSqrt k W)
    exact (Nat.pow_le_pow_left hsq (2 ^ k)).trans ih

private theorem lt_succ_iterSqrt_pow (k W : ℕ) : W < (iterSqrt k W + 1) ^ (2 ^ k) := by
  induction k with
  | zero => simp [iterSqrt]
  | succ k ih =>
    rw [iterSqrt, pow_succ', pow_mul]
    have hsq : iterSqrt k W + 1 ≤ (Nat.sqrt (iterSqrt k W) + 1) ^ 2 := Nat.lt_succ_sqrt' _
    exact ih.trans_le (Nat.pow_le_pow_left hsq (2 ^ k))

/-- Upper bound `iterSqrt k W + 1 ≤ 2 * (W + 1)^{2^{-k}}`. -/
theorem succ_iterSqrt_le_rpow (k W : ℕ) :
    ((iterSqrt k W + 1 : ℕ) : ℝ) ≤ 2 * (W + 1 : ℝ) ^ ((2 : ℝ) ^ (-(k : ℤ))) := by
  have hW1 : (1 : ℝ) ≤ (W + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) W]
  have hexp : (2 : ℝ) ^ (-(k : ℤ)) = ((2 ^ k : ℕ) : ℝ)⁻¹ := by
    rw [zpow_neg, zpow_natCast, Nat.cast_pow, Nat.cast_ofNat]
  rw [hexp]
  have h1 : (iterSqrt k W : ℝ) ≤ (W + 1 : ℝ) ^ (((2 ^ k : ℕ) : ℝ)⁻¹) := by
    have hpow : (iterSqrt k W : ℝ) ^ (2 ^ k) ≤ (W + 1 : ℝ) := by
      have hle : ((iterSqrt k W) ^ (2 ^ k) : ℝ) ≤ (W : ℝ) := by
        exact_mod_cast iterSqrt_pow_le k W
      linarith
    have hpos : (0 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ)⁻¹ := by positivity
    have hr := Real.rpow_le_rpow (by positivity) hpow hpos
    rw [← Real.rpow_natCast (iterSqrt k W : ℝ) (2 ^ k), ← Real.rpow_mul (Nat.cast_nonneg _),
      mul_inv_cancel₀ (by positivity), Real.rpow_one] at hr
    exact hr
  have h2 : (1 : ℝ) ≤ (W + 1 : ℝ) ^ (((2 ^ k : ℕ) : ℝ)⁻¹) :=
    Real.one_le_rpow hW1 (by positivity)
  push_cast at h1 h2 ⊢
  linarith

/-- Upper bound `W / (iterSqrt k W + 1) ≤ (W + 1)^{1 - 2^{-k}}`. -/
theorem div_succ_iterSqrt_le_rpow (k W : ℕ) :
    (W : ℝ) / ((iterSqrt k W + 1 : ℕ) : ℝ) ≤ (W + 1 : ℝ) ^ (1 - (2 : ℝ) ^ (-(k : ℤ))) := by
  have hW1 : (1 : ℝ) ≤ (W + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) W]
  rcases Nat.eq_zero_or_pos W with rfl | hWpos
  · simp only [Nat.cast_zero, zero_div]
    positivity
  · set r : ℝ := ((iterSqrt k W + 1 : ℕ) : ℝ)
    have hr_pos : 0 < r := by positivity
    have hW_pos : (0 : ℝ) < W := Nat.cast_pos.mpr hWpos
    have hlt : (W : ℝ) < r ^ (2 ^ k) := by
      have h : ((W : ℕ) : ℝ) < (((iterSqrt k W + 1) ^ (2 ^ k) : ℕ) : ℝ) := by
        exact_mod_cast lt_succ_iterSqrt_pow k W
      simpa [r] using h
    have hpow_le : ((W : ℝ) / r) ^ (2 ^ k) ≤
        ((W + 1 : ℝ) ^ (1 - (2 : ℝ) ^ (-(k : ℤ)))) ^ (2 ^ k) := by
      rw [div_pow, ← Real.rpow_natCast ((W + 1 : ℝ) ^ _), ← Real.rpow_mul (by positivity)]
      have hexp : (1 - (2 : ℝ) ^ (-(k : ℤ))) * (2 ^ k : ℕ) = ((2 ^ k - 1 : ℕ) : ℝ) := by
        have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, sub_mul, one_mul,
          zpow_neg, zpow_natCast, inv_mul_cancel₀ (by positivity)]
      rw [hexp, Real.rpow_natCast]
      have hstep : (W : ℝ) ^ (2 ^ k) / r ^ (2 ^ k) ≤ (W : ℝ) ^ (2 ^ k) / (W : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hW_pos hlt.le
      have hdiv : (W : ℝ) ^ (2 ^ k) / (W : ℝ) = (W : ℝ) ^ (2 ^ k - 1) := by
        have h1 : 2 ^ k = (2 ^ k - 1) + 1 := by have := Nat.one_le_two_pow (n := k); omega
        conv_lhs => rw [h1, pow_succ]
        rw [mul_div_cancel_right₀ _ hW_pos.ne']
      rw [hdiv] at hstep
      exact hstep.trans (pow_le_pow_left₀ hW_pos.le (by linarith) _)
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (Nat.two_pow_pos k).ne').mp hpow_le

/-- Elementary upper bound `log u ≤ u ^ α / α` for `u > 0` and `α > 0`. -/
theorem log_le_rpow_div {u α : ℝ} (hu : 0 < u) (hα : 0 < α) :
    Real.log u ≤ u ^ α / α := by
  have h1 : Real.log (u ^ α) ≤ u ^ α - 1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu α)
  rw [Real.log_rpow hu] at h1
  rw [le_div_iff₀ hα]
  linarith

/-- For any target error `δ > 0`, there exists a doubling count `k : ℕ` such that
`(9 / 16) ^ (2 ^ k) ≤ δ` and `2 ^ k ≤ 16 * Real.log (1 / δ + 2)`. -/
theorem exists_amp_doublings {δ : ℝ} (hδ : 0 < δ) :
    ∃ k : ℕ, (9 / 16 : ℝ) ^ (2 ^ k) ≤ δ ∧ (2 ^ k : ℝ) ≤ 16 * Real.log (1 / δ + 2) := by
  let t : ℕ := Nat.log 2 ⌈1 / δ⌉₊ + 1
  let k : ℕ := Nat.log 2 (2 * t) + 1
  refine ⟨k, ?_, ?_⟩
  · have h2t_lt : 2 * t < 2 ^ k := Nat.lt_pow_succ_log_self (by norm_num) (2 * t)
    have hpow1 : (9 / 16 : ℝ) ^ (2 ^ k) ≤ (9 / 16 : ℝ) ^ (2 * t) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) h2t_lt.le
    have hpow2 : (9 / 16 : ℝ) ^ (2 * t) ≤ (1 / 2 : ℝ) ^ t := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) t
    have hceil : 1 / δ < (2 ^ t : ℝ) := by
      have hlt : ⌈1 / δ⌉₊ < 2 ^ t := Nat.lt_pow_succ_log_self (by norm_num) ⌈1 / δ⌉₊
      exact (Nat.le_ceil (1 / δ)).trans_lt (by exact_mod_cast hlt)
    have hpow3 : (1 / 2 : ℝ) ^ t ≤ δ := by
      rw [one_div, inv_pow, inv_le_comm₀ (by positivity) hδ]
      exact (one_div δ ▸ hceil.le)
    exact (hpow1.trans hpow2).trans hpow3
  · have ht_pos : 1 ≤ t := Nat.succ_le_succ (Nat.zero_le _)
    have h2k_le : 2 ^ k ≤ 4 * t := by
      have hle : 2 ^ Nat.log 2 (2 * t) ≤ 2 * t := Nat.pow_log_le_self 2 (by omega)
      change 2 ^ (Nat.log 2 (2 * t) + 1) ≤ 4 * t
      rw [pow_succ]
      omega
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hlog_ge : (1 / 2 : ℝ) ≤ Real.log (1 / δ + 2) :=
      hlog2.trans (Real.log_le_log (by norm_num) (by linarith [show (0 : ℝ) < 1 / δ by positivity]))
    have ht_bound : (t : ℝ) ≤ 4 * Real.log (1 / δ + 2) := by
      have hceil_le : (⌈1 / δ⌉₊ : ℝ) ≤ 1 / δ + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      have h2m_le : (2 : ℝ) ^ (t - 1) ≤ 1 / δ + 2 := by
        have hpos : 0 < ⌈1 / δ⌉₊ := Nat.ceil_pos.mpr (by positivity)
        have hle : (2 ^ Nat.log 2 ⌈1 / δ⌉₊ : ℕ) ≤ ⌈1 / δ⌉₊ :=
          Nat.pow_log_le_self 2 hpos.ne'
        have hleR : (2 : ℝ) ^ (t - 1) ≤ (⌈1 / δ⌉₊ : ℝ) := by
          have : t - 1 = Nat.log 2 ⌈1 / δ⌉₊ := by simp [t]
          rw [this]
          exact_mod_cast hle
        linarith
      have hlog_step : ((t - 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log (1 / δ + 2) := by
        rw [← Real.log_pow]
        exact Real.log_le_log (by positivity) h2m_le
      have ht1 : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by rw [Nat.cast_sub ht_pos, Nat.cast_one]
      rw [ht1] at hlog_step
      nlinarith
    have h2kR : (2 ^ k : ℝ) ≤ 4 * (t : ℝ) := by exact_mod_cast h2k_le
    nlinarith

/-! ### Single-bit / constant base query algorithms -/

/-- Exact `1`-query algorithm for a literal `(i₀, neg)` (`x i₀ ^^ neg`) on `x : Fin N → Bool`. -/
theorem exists_exact_lit_alg {N : ℕ} (i₀ : Fin N) (neg : Bool) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (U : ℕ → State N W →ₗᵢ[ℂ] State N W) (ψ₀ : State N W)
      (S : Finset (Fin N × Bool × W)),
      ‖ψ₀‖ = 1 ∧
      ∀ x : Fin N → Bool,
        measureProb (run U ψ₀ x 1) S = bitVal ℝ (x i₀ ^^ neg) := by
  refine ⟨Unit, inferInstance, inferInstance, fun _ => hadCtrl, ket (i₀, false, ()),
    {(i₀, !neg, ())}, norm_ket _, fun x => ?_⟩
  rw [run, run, measureProb, sum_singleton]
  have hφ : ∀ (i : Fin N) (w : Unit), (ket (i₀, false, ())).ofLp (i, true, w) = 0 := fun i w => by
    simp
  rw [hadCtrl_phaseOracle_hadCtrl hφ]
  simp only [ket_apply, ↓reduceIte]
  cases hx : x i₀ <;> cases neg <;> simp [bitVal]

/-- Exact `0`-query algorithm for a constant bit `b : Bool` (`0 < N`). -/
theorem exists_const_alg {N : ℕ} (hN : 0 < N) (b : Bool) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (U : ℕ → State N W →ₗᵢ[ℂ] State N W) (ψ₀ : State N W)
      (S : Finset (Fin N × Bool × W)),
      ‖ψ₀‖ = 1 ∧
      ∀ x : Fin N → Bool,
        measureProb (run U ψ₀ x 0) S = bitVal ℝ b := by
  refine ⟨Unit, inferInstance, inferInstance, fun _ => LinearIsometry.id,
    ket (⟨0, hN⟩, false, ()), if b then {(⟨0, hN⟩, false, ())} else ∅, norm_ket _, fun x => ?_⟩
  cases b <;> simp [run, measureProb, bitVal]

/-! ### Peeling depth-1 gates of an unbounded-fan-in `AC0` circuit -/

/-- Map a wire of `p : Program signature N G` into the peeled program on `N + G` inputs:
original inputs go to `castAdd G`, depth-`≤ 1` gates go to `natAdd N`, and depth-`≥ 2` gates
remain gate wires. -/
private def peelWire {N G : ℕ} (p : Program signature N G) : Wire N G → Wire (N + G) G
  | .input i => .input (Fin.castAdd G i)
  | .gate j => if p.depths j ≤ 1 then .input (Fin.natAdd N j) else .gate j

private theorem peelWire_castSucc {N G : ℕ} (p : Program signature N G)
    (line : Line signature N G) (w : Wire N G) :
    peelWire (p.gate line) w.castSucc =
      ((peelWire p w).mapInputs (Fin.castLE (by omega : N + G ≤ N + (G + 1)))).castSucc := by
  cases w with
  | input i =>
    simp only [Wire.castSucc_input, peelWire, Wire.mapInputs_input]
    rfl
  | gate j =>
    simp only [Wire.castSucc_gate, peelWire, Program.depths_gate_castSucc]
    split_ifs with h
    · simp only [Wire.mapInputs_input, Wire.castSucc_input]
      rfl
    · rfl

/-- Peel depth-1 gates of `p : Program signature N G`, turning depth-1 gates into arity-0 dummy
gates and reading them via the `G` extra virtual inputs. -/
private def peelProgram {N : ℕ} :
    ∀ {G : ℕ}, Program signature N G → Program signature (N + G) G
  | 0, .empty => .empty
  | G + 1, .gate p line =>
    let p' : Program signature (N + (G + 1)) G :=
      (peelProgram p).mapInputs (Fin.castLE (by omega : N + G ≤ N + (G + 1)))
    if line.depth p.wireDepths ≤ 1 then
      p'.gate ⟨Op.or 0, Fin.elim0⟩
    else
      p'.gate (line.mapWires fun w =>
        (peelWire p w).mapInputs (Fin.castLE (by omega : N + G ≤ N + (G + 1))))

private theorem wireDepths_mapInputs {σ : Signature} {n n' G : ℕ} (p : Program σ n G)
    (f : Fin n → Fin n') (w : Wire n G) :
    (p.mapInputs f).wireDepths (w.mapInputs f) = p.wireDepths w := by
  have hprog : ∀ {g : ℕ} (q : Program σ n g), (q.mapInputs f).depths = q.depths := by
    intro g q
    induction q with
    | empty => rfl
    | gate q line ih =>
      funext k
      cases k using Fin.lastCases with
      | last =>
        simp only [Program.mapInputs_gate, Program.depths_gate_last, Line.depth, Line.mapInputs_op,
          Line.mapInputs_wires, Function.comp_apply]
        congr 1; congr 1
        funext acc j
        congr 1
        cases line.wires j <;> simp [Program.wireDepths, ih]
      | cast j => simp [Program.mapInputs_gate, ih]
  cases w with
  | input i => rfl
  | gate j => simp [Program.wireDepths, hprog]

private theorem peelProgram_wireSize_le {N G : ℕ} (p : Program signature N G) :
    (∑ k : Fin G, ((peelProgram p).lines k).op.arity) ≤ ∑ k : Fin G, (p.lines k).op.arity := by
  have hmap_arity : ∀ {n n' g : ℕ} (q : Program signature n g) (f : Fin n → Fin n') (k : Fin g),
      ((q.mapInputs f).lines k).op = (q.lines k).op := by
    intro n n' g q f k
    induction q with
    | empty => exact k.elim0
    | gate q line ih =>
      cases k using Fin.lastCases with
      | last => simp [Program.mapInputs_gate, Program.lines_gate_last]
      | cast j => simp [Program.mapInputs_gate, Program.lines_gate_castSucc, ih]
  induction p with
  | empty => simp [peelProgram]
  | @gate g p line ih =>
    simp only [Fin.sum_univ_castSucc, Program.lines_gate_castSucc, Program.lines_gate_last,
      Line.mapWires_op, peelProgram]
    split_ifs with h
    · simp only [Program.lines_gate_castSucc, Program.lines_gate_last, Line.mapWires_op]
      have hcast : ∑ k : Fin g,
          (((peelProgram p).mapInputs (Fin.castLE (by omega : N + g ≤ N + (g + 1)))).lines
            k).op.arity =
          ∑ k : Fin g, ((peelProgram p).lines k).op.arity :=
        sum_congr rfl fun k _ => by rw [hmap_arity]
      rw [hcast]
      change _ + 0 ≤ _
      omega
    · simp only [Program.lines_gate_castSucc, Program.lines_gate_last, Line.mapWires_op]
      have hcast : ∑ k : Fin g,
          (((peelProgram p).mapInputs (Fin.castLE (by omega : N + g ≤ N + (g + 1)))).lines
            k).op.arity =
          ∑ k : Fin g, ((peelProgram p).lines k).op.arity :=
        sum_congr rfl fun k _ => by rw [hmap_arity]
      rw [hcast]
      omega

private theorem peelProgram_wireDepths_le {N G : ℕ} (p : Program signature N G) (w : Wire N G) :
    (peelProgram p).wireDepths (peelWire p w) ≤ p.wireDepths w - 1 := by
  induction p with
  | empty =>
    cases w with
    | input i => simp [peelWire]
    | gate j => exact j.elim0
  | @gate g p line ih =>
    cases w with
    | input i => simp [peelWire]
    | gate j =>
      cases j using Fin.lastCases with
      | last =>
        simp only [peelWire, Program.wireDepths_gateWire, Program.depths_gate_last]
        split_ifs with h
        · simp
        · simp only [peelProgram, ite_eq_right h, Program.wireDepths_gateWire,
            Program.depths_gate_last]
          have hpos : 2 ≤ line.depth p.wireDepths := by omega
          have hbound : (line.mapWires fun w => (peelWire p w).mapInputs
              (Fin.castLE (by omega : N + g ≤ N + (g + 1)))).depth
              ((peelProgram p).mapInputs
                (Fin.castLE (by omega : N + g ≤ N + (g + 1)))).wireDepths ≤
              (line.depth p.wireDepths - 2) + 1 := by
            rw [Line.depth_le_add_one_iff]
            intro a
            change ((peelProgram p).mapInputs
              (Fin.castLE (by omega : N + g ≤ N + (g + 1)))).wireDepths
              ((peelWire p (line.wires a)).mapInputs
                (Fin.castLE (by omega : N + g ≤ N + (g + 1)))) ≤ _
            rw [wireDepths_mapInputs]
            have ha1 := ih (line.wires a)
            have ha2 : p.wireDepths (line.wires a) ≤ line.depth p.wireDepths - 1 := by
              have hlt := (Line.depth_le_add_one_iff line p.wireDepths
                (d := line.depth p.wireDepths - 1)).mp
                (by have := Line.depth_pos line p.wireDepths; omega) a
              exact hlt
            omega
          omega
      | cast j =>
        have hcast : peelWire (p.gate line) (.gate j.castSucc) =
            ((peelWire p (.gate j)).mapInputs
              (Fin.castLE (by omega : N + g ≤ N + (g + 1)))).castSucc :=
          peelWire_castSucc p line (.gate j)
        rw [hcast]
        simp only [peelProgram]
        split_ifs with h
        · rw [Program.wireDepths_gate_castSucc, wireDepths_mapInputs]
          simpa using ih (.gate j)
        · rw [Program.wireDepths_gate_castSucc, wireDepths_mapInputs]
          simpa using ih (.gate j)

/-- Virtual input assignment for `peelProgram p` on `x : Fin N → Bool`: original inputs keep `x`,
and depth-`≤ 1` gate indices hold their true Boolean value `p.eval interpretation x g`. -/
@[expose] def peelInput {N G : ℕ} (p : Program signature N G) (x : Fin N → Bool) :
    Fin (N + G) → Bool :=
  Fin.addCases x fun g => if p.depths g ≤ 1 then p.eval interpretation x g else false

/-- `peelInput` preserves original inputs on the left block `Fin.castAdd G i`. -/
theorem peelInput_castAdd {N G : ℕ} (p : Program signature N G) (x : Fin N → Bool) (i : Fin N) :
    peelInput p x (Fin.castAdd G i) = x i :=
  Fin.addCases_left i

/-- `peelInput` evaluates depth-`≤ 1` gates on the right block `Fin.natAdd N g`. -/
theorem peelInput_natAdd {N G : ℕ} (p : Program signature N G) (x : Fin N → Bool) (g : Fin G) :
    peelInput p x (Fin.natAdd N g) =
      if p.depths g ≤ 1 then p.eval interpretation x g else false :=
  Fin.addCases_right g

private theorem peelInput_castLE {N G : ℕ} (p : Program signature N G)
    (line : Line signature N G) (x : Fin N → Bool) :
    peelInput (p.gate line) x ∘ Fin.castLE (by omega : N + G ≤ N + (G + 1)) = peelInput p x := by
  funext k
  refine Fin.addCases (fun i => ?_) (fun g => ?_) k
  · simp only [Function.comp_apply, peelInput]
    have h1 : Fin.castLE (by omega : N + G ≤ N + (G + 1)) (Fin.castAdd G i) =
        Fin.castAdd (G + 1) i := Fin.ext rfl
    rw [h1, Fin.addCases_left, Fin.addCases_left]
  · simp only [Function.comp_apply, peelInput]
    have h1 : Fin.castLE (by omega : N + G ≤ N + (G + 1)) (Fin.natAdd N g) =
        Fin.natAdd N g.castSucc := Fin.ext rfl
    rw [h1, Fin.addCases_right, Fin.addCases_right, Program.depths_gate_castSucc,
      Program.eval_gate_castSucc]

private theorem trace_mapInputs {σ : Signature} {n n' G : ℕ} (p : Program σ n G)
    (f : Fin n → Fin n') (interp : Interpretation σ Bool) (x : Fin n' → Bool) (w : Wire n G) :
    (p.mapInputs f).trace interp x (w.mapInputs f) = p.trace interp (x ∘ f) w := by
  have hev : ∀ {g : ℕ} (q : Program σ n g),
      (q.mapInputs f).eval interp x = q.eval interp (x ∘ f) := by
    intro g q
    induction q with
    | empty => funext j; exact j.elim0
    | gate q line ih =>
      funext j
      cases j using Fin.lastCases with
      | last =>
        simp only [Program.mapInputs_gate, Program.eval_gate_last, Line.eval, Line.mapInputs]
        congr 1; funext a; cases line.wires a <;> simp [ih]
      | cast j => simp [Program.mapInputs_gate, ih]
  cases w with
  | input k => rfl
  | gate j => exact congrFun (hev p) j

private theorem peelProgram_trace {N G : ℕ} (p : Program signature N G) (x : Fin N → Bool)
    (w : Wire N G) :
    (peelProgram p).trace interpretation (peelInput p x) (peelWire p w) =
      p.trace interpretation x w := by
  induction p with
  | empty =>
    cases w with
    | input i => simp only [peelWire, Program.trace_input, peelInput, Fin.addCases_left]
    | gate j => exact j.elim0
  | @gate g p line ih =>
    cases w with
    | input i => simp only [peelWire, Program.trace_input, peelInput, Fin.addCases_left]
    | gate j =>
      cases j using Fin.lastCases with
      | last =>
        simp only [peelWire, Program.depths_gate_last]
        split_ifs with h
        · simp only [Program.trace_input, peelInput, Fin.addCases_right, Program.depths_gate_last,
            h, ↓reduceIte]
          rfl
        · rw [peelProgram, ite_eq_right h]
          change (((peelProgram p).mapInputs
              (Fin.castLE (by omega : N + g ≤ N + (g + 1)))).gate
              (line.mapWires fun w =>
                (peelWire p w).mapInputs (Fin.castLE (by omega : N + g ≤ N + (g + 1))))).eval
              interpretation (peelInput (p.gate line) x) (Fin.last g) =
            (p.gate line).eval interpretation x (Fin.last g)
          rw [Program.eval_gate_last, Program.eval_gate_last, Line.eval, Line.eval]
          dsimp only [Line.mapWires]
          congr 1; funext a
          change ((peelProgram p).mapInputs (Fin.castLE (by omega : N + g ≤ N + (g + 1)))).trace
              interpretation (peelInput (p.gate line) x)
              ((peelWire p (line.wires a)).mapInputs
                (Fin.castLE (by omega : N + g ≤ N + (g + 1)))) =
            p.trace interpretation x (line.wires a)
          rw [trace_mapInputs, peelInput_castLE, ih]
      | cast j =>
        have hcast : peelWire (p.gate line) (.gate j.castSucc) =
            ((peelWire p (.gate j)).mapInputs
              (Fin.castLE (by omega : N + g ≤ N + (g + 1)))).castSucc :=
          peelWire_castSucc p line (.gate j)
        rw [hcast]
        simp only [peelProgram]
        split_ifs with h
        · rw [Program.trace_gate_castSucc, trace_mapInputs, peelInput_castLE, ih]
          exact (Program.trace_gate_castSucc p line interpretation x (.gate j)).symm
        · rw [Program.trace_gate_castSucc, trace_mapInputs, peelInput_castLE, ih]
          exact (Program.trace_gate_castSucc p line interpretation x (.gate j)).symm

/-- Peel depth-1 gates of a single-output `Unbounded` circuit `C`: yields a circuit on
`N + C.size` inputs with `depth ≤ C.depth - 1`, `wireSize ≤ wireSize C`, and identical output on
`peelInput C.program x`. -/
def peelCircuit {N : ℕ} (C : Circuit signature N 1) :
    Circuit signature (N + C.size) 1 :=
  ⟨peelProgram C.program, fun o => peelWire C.program (C.outputs o)⟩

/-- Specification of `peelCircuit`: peeling reduces depth by `1`, does not increase `wireSize`, and
preserves circuit evaluation on `peelInput C.program x`. -/
theorem peelCircuit_spec {N : ℕ} (C : Circuit signature N 1) :
    (peelCircuit C).depth ≤ C.depth - 1 ∧
      wireSize (peelCircuit C) ≤ wireSize C ∧
      ∀ x : Fin N → Bool,
        (peelCircuit C).eval interpretation (peelInput C.program x) 0 =
          C.eval interpretation x 0 := by
  refine ⟨?_, peelProgram_wireSize_le C.program, fun x => peelProgram_trace C.program x _⟩
  rw [Circuit.depth_le_iff]
  intro o
  exact (peelProgram_wireDepths_le C.program (C.outputs o)).trans
    (Nat.sub_le_sub_right (C.outputDepths_le_depth o) 1)

/-! ### Depth-1 gate query algorithm and sequential heavy-gate evaluator -/

/-- Every input wire of a depth-`≤ 1` gate in a program is an original `Wire.input`. -/
private theorem depth_le_one_line_wires_is_input {N G : ℕ} (p : Program signature N G)
    (g : Fin G) (hg : p.depths g ≤ 1) (a : Fin ((p.lines g).op.arity)) :
    ∃ i : Fin N, (p.lines g).wires a = Wire.input i := by
  have haux : ∀ {m : ℕ} (q : Program signature N m) (k : Fin m), q.depths k ≤ 1 →
      ∀ a : Fin ((q.lines k).op.arity), ∃ i : Fin N, (q.lines k).wires a = Wire.input i := by
    intro m q
    induction q with
    | empty => intro k; exact k.elim0
    | gate q line ih =>
      intro k hk
      cases k using Fin.lastCases with
      | last =>
        simp only [Program.depths_gate_last] at hk
        rw [Program.lines_gate_last]
        intro a
        dsimp only [Line.mapWires, Function.comp_apply]
        have hw0 : q.wireDepths (line.wires a) ≤ 0 :=
          (Line.depth_le_add_one_iff line q.wireDepths (d := 0)).mp hk a
        cases hw : line.wires a with
        | input i =>
          exact ⟨i, by change Wire.Renaming.castSucc.apply (line.wires a) = _; rw [hw]; rfl⟩
        | gate j =>
          rw [hw, Program.wireDepths_gateWire] at hw0
          have hpos : ∀ {r : ℕ} (q' : Program signature N r) (u : Fin r), 0 < q'.depths u := by
            intro r q'
            induction q' with
            | empty => intro u; exact u.elim0
            | gate q' l' ih' =>
              intro u
              cases u using Fin.lastCases with
              | last => rw [Program.depths_gate_last]; exact Line.depth_pos l' _
              | cast u' => rw [Program.depths_gate_castSucc]; exact ih' u'
          have := hpos q j
          omega
      | cast j =>
        simp only [Program.depths_gate_castSucc] at hk
        rw [Program.lines_gate_castSucc]
        intro a
        dsimp only [Line.mapWires, Function.comp_apply]
        obtain ⟨i, hi⟩ := ih j hk a
        exact ⟨i, by change Wire.Renaming.castSucc.apply ((q.lines j).wires a) = _; rw [hi]; rfl⟩
  exact haux p g hg a

/-- Quantum query algorithm computing a single depth-`≤ 1` gate `g` of `p : Program signature N G`
(`0 < N`) with `k` amplification doublings: uses `if arity = 0 then 0 else 2 ^ k * orRange arity`
queries (or `1` query for `Op.not`) and achieves error at most `(9 / 16) ^ (2 ^ k)`. -/
theorem exists_depth_one_gate_alg {N G : ℕ} (hN : 0 < N) (p : Program signature N G)
    (g : Fin G) (hg : p.depths g ≤ 1) (k : ℕ) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (T : ℕ)
      (U : ℕ → State N W →ₗᵢ[ℂ] State N W) (ψ₀ : State N W)
      (S : Finset (Fin N × Bool × W)),
      T ≤ (if (p.lines g).op.arity = 0 then 0 else 2 ^ k * orRange (p.lines g).op.arity) ∧
      ‖ψ₀‖ = 1 ∧
      ∀ x : Fin N → Bool,
        |measureProb (run U ψ₀ x T) S - bitVal ℝ (p.eval interpretation x g)| ≤
          (9 / 16 : ℝ) ^ (2 ^ k) := by
  have hwire (a : Fin ((p.lines g).op.arity)) :=
    depth_le_one_line_wires_is_input p g hg a
  let idx (a : Fin ((p.lines g).op.arity)) : Fin N := Classical.choose (hwire a)
  have hidx (a : Fin ((p.lines g).op.arity)) : (p.lines g).wires a = Wire.input (idx a) :=
    Classical.choose_spec (hwire a)
  have heval (x : Fin N → Bool) :
      p.eval interpretation x g =
        interpretation (p.lines g).op (fun a => x (idx a)) := by
    rw [← Program.lines_eval p interpretation x g, Line.eval]
    congr 1; funext a; simp only [Function.comp_apply, hidx a]; rfl
  rcases hop : (p.lines g).op with _ | s | s
  · -- `Op.not` (arity 1)
    let a0 : Fin ((p.lines g).op.arity) := ⟨0, by simp [hop, Op.arity]⟩
    obtain ⟨W, hF, hD, U, ψ₀, S, hψ₀, hspec⟩ := exists_exact_lit_alg (idx a0) true
    refine ⟨W, hF, hD, 1, U, ψ₀, S, ?_, hψ₀, fun x => ?_⟩
    · simp only [Op.arity, one_ne_zero, ↓reduceIte]
      have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      have h2 : 1 ≤ orRange 1 := by simp [orRange]
      exact Nat.mul_pos h1 h2
    · rw [hspec x, heval x]
      have hnot : interpretation (p.lines g).op (fun a => x (idx a)) = !x (idx a0) := by
        have h' := interpretation_of_op_eq_not hop (p.trace interpretation x)
        simpa [hidx, a0] using h'
      rw [hnot]
      cases x (idx a0) <;>
        simp only [Bool.bne_true, Bool.not_false, Bool.not_true, bne_self_eq_false, bitVal_true,
          bitVal_false, sub_self, abs_zero] <;> positivity
  · -- `Op.and s`
    let lits : Fin s → Fin N × Bool := fun a => (idx (Fin.cast (by simp [hop, Op.arity]) a), false)
    obtain ⟨W, hF, hD, U, ψ₀, S, hψ₀, hspec⟩ := exists_litAnd_alg hN lits k
    refine ⟨W, hF, hD, if s = 0 then 0 else 2 ^ k * orRange s, U, ψ₀, S,
      by simp [Op.arity], hψ₀, fun x => ?_⟩
    have hand : p.eval interpretation x g =
        decide (∀ j : Fin s, (x (lits j).1 ^^ (lits j).2) = true) := by
      rw [Bool.eq_iff_iff, decide_eq_true_eq, ← Program.lines_eval p interpretation x g, Line.eval]
      change interpretation (p.lines g).op (fun a => p.trace interpretation x ((p.lines g).wires a))
        = true ↔ _
      rw [interpretation_of_op_eq_and hop]
      constructor
      · intro h j
        have := h (Fin.cast (by simp [hop, Op.arity]) j)
        rw [hidx] at this
        simpa [lits] using this
      · intro h a
        have := h (Fin.cast (by simp [hop, Op.arity]) a)
        rw [hidx]
        simpa [lits] using this
    rw [hand]
    exact hspec x
  · -- `Op.or s`
    let lits : Fin s → Fin N × Bool := fun a => (idx (Fin.cast (by simp [hop, Op.arity]) a), false)
    obtain ⟨W, hF, hD, U, ψ₀, S, hψ₀, hspec⟩ := exists_litOr_alg hN lits k
    refine ⟨W, hF, hD, if s = 0 then 0 else 2 ^ k * orRange s, U, ψ₀, S,
      by simp [Op.arity], hψ₀, fun x => ?_⟩
    have hor : p.eval interpretation x g =
        decide (∃ j : Fin s, (x (lits j).1 ^^ (lits j).2) = true) := by
      rw [Bool.eq_iff_iff, decide_eq_true_eq, ← Program.lines_eval p interpretation x g, Line.eval]
      change interpretation (p.lines g).op (fun a => p.trace interpretation x ((p.lines g).wires a))
        = true ↔ _
      rw [interpretation_of_op_eq_or hop]
      constructor
      · rintro ⟨a, ha⟩
        rw [hidx] at ha
        exact ⟨Fin.cast (by simp [hop, Op.arity]) a, by simpa [lits] using ha⟩
      · rintro ⟨j, hj⟩
        refine ⟨Fin.cast (by simp [hop, Op.arity]) j, ?_⟩
        rw [hidx]
        simpa [lits] using hj
    rw [hor]
    exact hspec x

/-- Sequentially evaluate a list of single-bit quantum query algorithms using `pairCtrlAlg`,
recording their Boolean outcomes in a deterministic `decode` map on the final `QueryBasis`.
Total queries equal the sum of query counts, and all bits are simultaneously correct with
probability at least `1 - L.length * δ`. -/
theorem evalListAlg {N : ℕ} {α : Type} (hN : 0 < N)
    (val : α → (Fin N → Bool) → Bool) (δ : ℝ) (hδ : 0 ≤ δ) (L : List α)
    (T_a : α → ℕ)
    (halg : ∀ a ∈ L, ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (U : ℕ → State N W →ₗᵢ[ℂ] State N W) (ψ₀ : State N W)
      (S : Finset (Fin N × Bool × W)),
      ‖ψ₀‖ = 1 ∧ ∀ x : Fin N → Bool,
        |measureProb (run U ψ₀ x (T_a a)) S - bitVal ℝ (val a x)| ≤ δ) :
    ∃ (W_L : Type) (_ : Fintype W_L) (_ : DecidableEq W_L)
      (U_L : ℕ → State N W_L →ₗᵢ[ℂ] State N W_L) (ψ_L : State N W_L)
      (decode : QueryBasis N W_L → α → Bool),
      ‖ψ_L‖ = 1 ∧
      ∀ x : Fin N → Bool,
        1 - (L.length : ℝ) * δ ≤
          measureProb (run U_L ψ_L x (L.map T_a).sum)
            (univ.filter fun p => ∀ a ∈ L, decode (QueryBasis.equiv.symm p) a = val a x) := by
  classical
  induction L with
  | nil =>
    refine ⟨Unit, inferInstance, inferInstance, fun _ => LinearIsometry.id,
      ket (⟨0, hN⟩, false, ()), fun _ _ => false, norm_ket _, fun x => ?_⟩
    simp [run, measureProb_univ, norm_ket]
  | cons a rest ih =>
    obtain ⟨W₁, hF₁, hD₁, U₁, ψ₁, S₁, hψ₁, hspec₁⟩ := halg a List.mem_cons_self
    obtain ⟨W₂, hF₂, hD₂, U₂, ψ₂, dec₂, hψ₂, hspec₂⟩ :=
      ih (fun b hb => halg b (List.mem_cons_of_mem a hb))
    let _ := hF₁; let _ := hD₁; let _ := hF₂; let _ := hD₂
    let W_tot := (W₁ ⊕ W₂) × QueryBasis N (W₁ ⊕ W₂)
    let U_tot := pairCtrlAlg (T_a a) U₁ (fun _ => U₂)
    let ψ_tot := pairCtrlInit ψ₁ ψ₂
    let decode (q : QueryBasis N W_tot) (b : α) : Bool :=
      if b = a then
        match q.work.2.work with
        | Sum.inl w₁ => decide ((q.work.2.index, q.work.2.ctrl, w₁) ∈ S₁)
        | Sum.inr _ => false
      else
        match q.work.1 with
        | Sum.inr w₂ => dec₂ ⟨q.index, q.ctrl, w₂⟩ b
        | Sum.inl _ => false
    refine ⟨W_tot, inferInstance, inferInstance, U_tot, ψ_tot, decode,
      norm_pairCtrlInit hψ₁ hψ₂, fun x => ?_⟩
    have hsum_len : ((a :: rest).map T_a).sum = T_a a + (rest.map T_a).sum := rfl
    rw [hsum_len]
    let good₁ (q₁ : QueryBasis N W₁) : Prop := decide (QueryBasis.equiv q₁ ∈ S₁) = val a x
    let S_good₂ : Finset (Fin N × Bool × W₂) :=
      univ.filter fun p => ∀ b ∈ rest, dec₂ (QueryBasis.equiv.symm p) b = val b x
    let S₂_ctrl (q₁ : QueryBasis N W₁) : Finset (Fin N × Bool × W₂) :=
      if good₁ q₁ then S_good₂ else ∅
    have hsub_meas :
        (univ.filter fun ((i, b, w, q) : Fin N × Bool × W_tot) =>
          (match w, q.work with
          | Sum.inr w₂, Sum.inl w₁ => decide ((i, b, w₂) ∈ S₂_ctrl ⟨q.index, q.ctrl, w₁⟩)
          | _, _ => false) = true) ⊆
        (univ.filter fun p => ∀ b ∈ a :: rest, decode (QueryBasis.equiv.symm p) b = val b x) := by
      intro ⟨i, b, w, q⟩ hp
      have hcond := (mem_filter.mp hp).2
      refine mem_filter.mpr ⟨mem_univ _, fun c hc => ?_⟩
      cases w with
      | inl _ => simp at hcond
      | inr w₂ =>
        cases hq : q.work with
        | inr _ => simp [hq] at hcond
        | inl w₁ =>
          simp only [hq, decide_eq_true_eq] at hcond
          have hgood1 : good₁ ⟨q.index, q.ctrl, w₁⟩ := by
            by_contra hng; simp [S₂_ctrl, hng] at hcond
          have hgood2 : (i, b, w₂) ∈ S_good₂ := by
            simpa [S₂_ctrl, hgood1] using hcond
          rcases List.mem_cons.mp hc with rfl | hrest
          · simp only [decode, ↓reduceIte, QueryBasis.equiv_symm_apply, hq]
            exact hgood1
          · by_cases hca : c = a
            · subst hca
              simp only [decode, ↓reduceIte, QueryBasis.equiv_symm_apply, hq]
              exact hgood1
            · simp only [decode, ite_eq_right hca, QueryBasis.equiv_symm_apply]
              exact (mem_filter.mp hgood2).2 c hrest
    have hmono := measureProb_mono (run U_tot ψ_tot x (T_a a + (rest.map T_a).sum)) hsub_meas
    have hpair := measureProb_run_pairCtrlAlg (T₁ := T_a a) (T₂ := (rest.map T_a).sum)
      U₁ (fun _ => U₂) ψ₁ ψ₂ x S₂_ctrl
    have hmono_eq : measureProb (run U_tot ψ_tot x (T_a a + (rest.map T_a).sum))
          (univ.filter fun ((i, b, w, q) : Fin N × Bool × W_tot) =>
            (match w, q.work with
            | Sum.inr w₂, Sum.inl w₁ => decide ((i, b, w₂) ∈ S₂_ctrl ⟨q.index, q.ctrl, w₁⟩)
            | _, _ => false) = true) =
        ∑ q₁ : QueryBasis N W₁,
          ‖(run U₁ ψ₁ x (T_a a)).ofLp (QueryBasis.equiv q₁)‖ ^ 2 *
            measureProb (run U₂ ψ₂ x (rest.map T_a).sum) (S₂_ctrl q₁) := by
      rw [← hpair]
      congr 1
    rw [hmono_eq] at hmono
    have hprob1 : 1 - δ ≤ ∑ q₁ : QueryBasis N W₁,
        if good₁ q₁ then ‖(run U₁ ψ₁ x (T_a a)).ofLp (QueryBasis.equiv q₁)‖ ^ 2 else 0 := by
      have htot : ∑ q₁ : QueryBasis N W₁,
          ‖(run U₁ ψ₁ x (T_a a)).ofLp (QueryBasis.equiv q₁)‖ ^ 2 = 1 := by
        rw [Fintype.sum_equiv QueryBasis.equiv _
          (fun p => ‖(run U₁ ψ₁ x (T_a a)).ofLp p‖ ^ 2) (fun _ => rfl),
          ← EuclideanSpace.norm_sq_eq, norm_run, hψ₁, one_pow]
      have hS1 : ∑ q₁ : QueryBasis N W₁,
          (if QueryBasis.equiv q₁ ∈ S₁ then
            ‖(run U₁ ψ₁ x (T_a a)).ofLp (QueryBasis.equiv q₁)‖ ^ 2 else 0) =
          measureProb (run U₁ ψ₁ x (T_a a)) S₁ := by
        rw [Fintype.sum_equiv QueryBasis.equiv _
          (fun p => if p ∈ S₁ then ‖(run U₁ ψ₁ x (T_a a)).ofLp p‖ ^ 2 else 0) (fun _ => rfl),
          sum_ite_mem, univ_inter, measureProb]
      have hsp := hspec₁ x
      dsimp only [good₁]
      cases hv : val a x
      · simp only [hv, bitVal_false, sub_zero, abs_of_nonneg (measureProb_nonneg _ _)] at hsp
        have hcomp : (∑ q₁ : QueryBasis N W₁,
            if decide (QueryBasis.equiv q₁ ∈ S₁) = false then
              ‖(run U₁ ψ₁ x (T_a a)).ofLp (QueryBasis.equiv q₁)‖ ^ 2 else 0) =
            1 - measureProb (run U₁ ψ₁ x (T_a a)) S₁ := by
          rw [← htot, ← hS1, ← sum_sub_distrib]
          refine sum_congr rfl fun q₁ _ => ?_
          by_cases hmem : (q₁.index, q₁.ctrl, q₁.work) ∈ S₁ <;>
            simp [QueryBasis.equiv_apply, hmem]
        rw [hcomp]; linarith
      · simp only [hv, bitVal_true, abs_le] at hsp
        have hsame : (∑ q₁ : QueryBasis N W₁,
            if decide (QueryBasis.equiv q₁ ∈ S₁) = true then
              ‖(run U₁ ψ₁ x (T_a a)).ofLp (QueryBasis.equiv q₁)‖ ^ 2 else 0) =
            measureProb (run U₁ ψ₁ x (T_a a)) S₁ := by
          rw [← hS1]
          refine sum_congr rfl fun q₁ _ => ?_
          by_cases hmem : (q₁.index, q₁.ctrl, q₁.work) ∈ S₁ <;>
            simp [QueryBasis.equiv_apply, hmem]
        rw [hsame]; linarith
    have hprod_eq : ∑ q₁ : QueryBasis N W₁,
        ‖(run U₁ ψ₁ x (T_a a)).ofLp (QueryBasis.equiv q₁)‖ ^ 2 *
          measureProb (run U₂ ψ₂ x (rest.map T_a).sum) (S₂_ctrl q₁) =
        (∑ q₁ : QueryBasis N W₁,
          if good₁ q₁ then ‖(run U₁ ψ₁ x (T_a a)).ofLp (QueryBasis.equiv q₁)‖ ^ 2 else 0) *
        measureProb (run U₂ ψ₂ x (rest.map T_a).sum) S_good₂ := by
      rw [sum_mul]
      refine sum_congr rfl fun q₁ _ => ?_
      by_cases hg : good₁ q₁
      · simp [S₂_ctrl, hg]
      · simp [S₂_ctrl, hg, measureProb]
    rw [hprod_eq] at hmono
    set p₁ := ∑ q₁ : QueryBasis N W₁,
      if good₁ q₁ then ‖(run U₁ ψ₁ x (T_a a)).ofLp (QueryBasis.equiv q₁)‖ ^ 2 else 0
    set p₂ := measureProb (run U₂ ψ₂ x (rest.map T_a).sum) S_good₂
    have hp₁0 : 0 ≤ p₁ := sum_nonneg fun _ _ => by split_ifs <;> positivity
    have hp₂0 : 0 ≤ p₂ := measureProb_nonneg _ _
    have hp₂_ge : 1 - (rest.length : ℝ) * δ ≤ p₂ := hspec₂ x
    have hprod_ge : 1 - ((a :: rest).length : ℝ) * δ ≤ p₁ * p₂ := by
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      rcases le_or_gt (1 - δ) 0 with h1neg | h1pos
      · have : 1 - ((rest.length : ℝ) + 1) * δ ≤ 0 := by
          have : 0 ≤ (rest.length : ℝ) * δ := by positivity
          linarith
        exact this.trans (mul_nonneg hp₁0 hp₂0)
      · rcases le_or_gt (1 - (rest.length : ℝ) * δ) 0 with h2neg | h2pos
        · have : 1 - ((rest.length : ℝ) + 1) * δ ≤ 0 := by linarith
          exact this.trans (mul_nonneg hp₁0 hp₂0)
        · calc
            1 - ((rest.length : ℝ) + 1) * δ
              ≤ (1 - δ) * (1 - (rest.length : ℝ) * δ) := by
                nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) rest.length) (sq_nonneg δ)]
            _ ≤ p₁ * p₂ := mul_le_mul hprob1 hp₂_ge h2pos.le hp₁0
    exact hprod_ge.trans hmono

end Papers.arxiv_2311_13679
