module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Per Austrin, Kilian Risse, "Sum-of-Squares
   Lower Bounds for the Minimum Circuit Size Problem", arXiv:2311.12994,
   https://arxiv.org/abs/2311.12994. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.ParvareshVardyExpander
public import PaperLib.Computability.Circuit.MonotoneSlice
public import PaperLib.Computability.ProofComplexity.SumOfSquares.SizeDegree
import Cslib.Computability.Circuit.Composition
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Preliminaries: Expanders, Slices, Sum-of-Squares, Substitutions, and Heuristic Classes

This module formalizes Sections 2, 2.1, and 2.2 together with the errorless heuristic circuit
classes `F_n(s, t)` and `M_n(ℓ, s, t)` from Section 1.1 of Per Austrin and Kilian Risse,
*"Sum-of-Squares Lower Bounds for the Minimum Circuit Size Problem"* (arXiv:2311.12994).

## Main definitions

* `Papers.«arxiv-2311.12994».ExplicitBipartiteFamily`, `Papers.«arxiv-2311.12994».IsExpander`:
  explicit bipartite graph families and `(r, d, c)`-expanders (§2).
* `Papers.«arxiv-2311.12994».IsSliceAt`, `Papers.«arxiv-2311.12994».IsSlice`,
  `Papers.«arxiv-2311.12994».toSlice`, `Papers.«arxiv-2311.12994».sliceNeg`: monotone Boolean
  `ℓ`-slice functions (§1.1, §2, §5).
* `Papers.«arxiv-2311.12994».SosProof`, `Papers.«arxiv-2311.12994».SosRefutation`,
  `Papers.«arxiv-2311.12994».sosRefuteDeg`, `Papers.«arxiv-2311.12994».sosRefuteSize`,
  `Papers.«arxiv-2311.12994».xorCspFormula`: Sum-of-Squares proofs, refutation degree and size, and
  XOR-CSP systems `Φ(G, b)` (§2.1).
* `Papers.«arxiv-2311.12994».VarSubst`, `Papers.«arxiv-2311.12994».IsVarSubstOf`,
  `Papers.«arxiv-2311.12994».IsPolySubstOfDegree`: variable and polynomial substitutions (§2.2).
* `Papers.«arxiv-2311.12994».HeuristicCircuit`, `Papers.«arxiv-2311.12994».heuristicClass`,
  `Papers.«arxiv-2311.12994».MonotoneSliceHeuristicCircuit`,
  `Papers.«arxiv-2311.12994».monotoneSliceHeuristicClass`: errorless heuristic classes
  `F_n(s, t)` and `M_n(ℓ, s, t)` (§1.1).

## Main results

* `Papers.«arxiv-2311.12994».expander_existence`,
  `Papers.«arxiv-2311.12994».expander_explicit_family`: Guruswami–Umans–Vadhan explicit unbalanced
  expanders (Theorem 2.3).
* `Papers.«arxiv-2311.12994».explicit_neighbor_circuit`,
  `Papers.«arxiv-2311.12994».explicit_selector_circuit`: circuit complexity of the neighbor
  relation `Neigh(u, v)` of an explicit bipartite graph (Claim 2.4).
* `Papers.«arxiv-2311.12994».berkowitz_slice_monotone`: Berkowitz's slice lemma (Lemma 2.5).
* `Papers.«arxiv-2311.12994».zero_mod_bool`: Boolean-vanishing polynomial decomposition (Claim 2.6).
* `Papers.«arxiv-2311.12994».sosXor_degree_lower_bound`,
  `Papers.«arxiv-2311.12994».sosXor_three_uniform_degree_lower_bound`,
  `Papers.«arxiv-2311.12994».sosXor_two_expander_counterexample`,
  `Papers.«arxiv-2311.12994».sosXor_two_expander_no_omega_r`: Grigoriev's XOR-CSP SoS degree lower
  bound (Theorem 2.8) and counterexample to unscaled expansion `c = 2` at arity `k = 4`.
* `Papers.«arxiv-2311.12994».size_degree_tradeoff`,
  `Papers.«arxiv-2311.12994».size_degree_tradeoff_active`: Atserias–Hakoniemi size-degree trade-off
  (Theorem 2.9).
* `Papers.«arxiv-2311.12994».subformula_refute_le`,
  `Papers.«arxiv-2311.12994».sos_degree_polySubst`,
  `Papers.«arxiv-2311.12994».sosRefuteDeg_polySubst`: monotonicity of SoS under variable and
  polynomial substitutions (Lemmas 2.11 and 2.13).

## References

* P. Austrin and K. Risse, *Sum-of-Squares Lower Bounds for the Minimum Circuit Size Problem*,
  arXiv:2311.12994, 2023.
-/

public section

namespace Papers.arxiv_2311_12994

open Cslib Cslib.BitString Cslib.Circuits MvPolynomial PaperLib
open PaperLib.BooleanSlice PaperLib.ParvareshVardy PaperLib.ProofComplexity
open Turing.MultiTapeTM

/-- Single-gate circuit over an arbitrary signature `σ`. -/
@[expose]
def gateCircuit (σ : Signature) (op : σ.Op) : Circuit σ (σ.Arity op) 1 :=
  ⟨Program.empty.gate ⟨op, Wire.input⟩, fun _ ↦ .gate 0⟩

/-- A single-gate circuit has size `1`. -/
@[simp]
theorem gateCircuit_size (σ : Signature) (op : σ.Op) : (gateCircuit σ op).size = 1 := by
  rfl

/-- Evaluating a single-gate circuit applies the interpretation `I` to `op`. -/
@[simp]
theorem gateCircuit_eval {σ : Signature} {U : Type*} (I : Interpretation σ U) (op : σ.Op)
    (x : Fin (σ.Arity op) → U) : (gateCircuit σ op).eval I x 0 = I op x :=
  Program.eval_gate_last Program.empty ⟨op, Wire.input⟩ I x

/-! ### Section 2: Expanders, Explicit Neighbor Circuits, Slices, and Boolean Ideals -/

/-- Sequence of left-regular explicit bipartite graphs whose neighbor function `(n, u, j) ↦ v` is
computable in time polynomial in `log n + log |U_n| + log d_n` (Definition 2.1, `def:explicit`). -/
abbrev ExplicitBipartiteFamily : Type := PaperLib.ParvareshVardy.ExplicitBipartiteFamily

/-- A bipartite graph `adj : U → V → Prop` is an `(r, d, c)`-expander if every left vertex has
degree `d` and every subset `W ⊆ U` with `|W| ≤ r` satisfies `|N(W)| ≥ c * |W|`
(Definition 2.2). -/
abbrev IsExpander {U V : Type*} [Fintype V] (adj : U → V → Prop) (r d : ℕ) (c : ℝ) : Prop :=
  PaperLib.ProofComplexity.IsBipartiteExpander adj r d c

/-- **Guruswami–Umans–Vadhan Explicit Unbalanced Expanders** (Theorem 2.3, `thm:expander`): for
every `γ > 0`, `M, r ∈ ℕ` with `r ≤ M`, and `0 < ε < 1`, there exists an `(r, d, (1 - ε) d)`
bipartite expander with `|U| = M`, `|V| = N ≤ d ^ 2 * r ^ (1 + γ)`,
`d = O_γ((log M * log r / ε) ^ (1 + 1 / γ))`, and a polynomial-size De Morgan neighbor circuit. -/
theorem expander_existence :
    ∃ C₀ K₀ : ℕ, ∀ {γ : ℝ}, 0 < γ →
      ∃ Cγ : ℝ, 0 < Cγ ∧
        ∀ (M r : ℕ), r ≤ M → ∀ {ε : ℝ}, 0 < ε → ε < 1 →
          ∃ (N d : ℕ) (neighbor : Fin M → Fin d → Fin N)
            (c : Circuit Boolean.signature (Nat.clog 2 M) (d * Nat.clog 2 N)),
            IsExpander (fun u v ↦ ∃ j : Fin d, neighbor u j = v) r d ((1 - ε) * (d : ℝ)) ∧
            (N : ℝ) ≤ (d : ℝ) ^ 2 * (r : ℝ) ^ (1 + γ) ∧
            (1 ≤ r → 1 ≤ d ∧ N = 2 ^ Nat.clog 2 N) ∧
            (d : ℝ) ≤ Cγ *
              (max 1 (Real.logb 2 M) * max 1 (Real.logb 2 r) / ε) ^ (1 + 1 / γ) ∧
            c.size ≤ C₀ * (d + Nat.clog 2 M + 2) ^ K₀ ∧
            ∀ (x : BitString (Nat.clog 2 M)) (hx : lsbValue (List.ofFn x) < M)
              (j : Fin d) (b : Fin (Nat.clog 2 N)) (idx : Fin (d * Nat.clog 2 N)),
              idx.val = j.val * Nat.clog 2 N + b.val →
              c.eval Boolean.interpretation x idx =
                (neighbor ⟨lsbValue (List.ofFn x), hx⟩ j).val.testBit b.val :=
  PaperLib.ParvareshVardy.guruswami_umans_vadhan_expander

/-- Uniform polynomial-time `ExplicitBipartiteFamily` formulation of Theorem 2.3 (`thm:expander`)
for rational `γ = p / q > 0`, rational `ε = 1 / B` (`2 ≤ B`), and polynomial-time `rFn`. -/
theorem expander_explicit_family {p q B : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hB : 2 ≤ B)
    {rFn : ℕ → ℕ} (hrFn : ComputableInPolyTime rFn encNat encNat) :
    ∃ (G : ExplicitBipartiteFamily) (Cγ : ℝ),
      0 < Cγ ∧ (∀ M, G.leftSize M = M) ∧
      ∀ M, rFn M ≤ M →
        IsExpander (G.adj M) (rFn M) (G.leftDeg M) ((1 - 1 / (B : ℝ)) * (G.leftDeg M : ℝ)) ∧
        (G.rightSize M : ℝ) ≤
          (G.leftDeg M : ℝ) ^ 2 * (rFn M : ℝ) ^ (1 + (p : ℝ) / (q : ℝ)) ∧
        (G.leftDeg M : ℝ) ≤
          Cγ * (max 1 (Real.logb 2 M) * max 1 (Real.logb 2 (rFn M)) / (1 / (B : ℝ))) ^
            (1 + 1 / ((p : ℝ) / (q : ℝ))) :=
  PaperLib.ParvareshVardy.guruswami_umans_vadhan_explicit_family hp hq hB hrFn

private def matchConstCircuit : ∀ (w : ℕ), ℕ → Circuit Boolean.signature w 1
  | 0, _ => gateCircuit Boolean.signature (.const true)
  | w + 1, v =>
    let bit0 : Circuit Boolean.signature (w + 1) 1 :=
      if v.testBit 0 then Circuit.wiring Boolean.signature (fun _ ↦ 0)
      else (gateCircuit Boolean.signature .not).comp (Circuit.wiring Boolean.signature (fun _ ↦ 0))
    let rest : Circuit Boolean.signature (w + 1) 1 :=
      (matchConstCircuit w (v / 2)).mapInputs Fin.succ
    (gateCircuit Boolean.signature .and).comp (Circuit.pi ![bit0, rest])

private theorem matchConstCircuit_size_le (w v : ℕ) : (matchConstCircuit w v).size ≤ 2 * w + 1 := by
  induction w generalizing v with
  | zero => simp [matchConstCircuit]
  | succ w ih =>
    simp only [matchConstCircuit, Circuit.size_comp, gateCircuit_size, Circuit.size_pi,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Circuit.mapInputs_size]
    have h1 := ih (v / 2)
    by_cases hv : v.testBit 0 <;> simp [hv] <;> omega

private theorem matchConstCircuit_eval (w v : ℕ) (x : BitString w) :
    (matchConstCircuit w v).eval Boolean.interpretation x 0 =
      decide (∀ b : Fin w, x b = v.testBit b.val) := by
  induction w generalizing v with
  | zero => simp [matchConstCircuit, Boolean.interpretation]
  | succ w ih =>
    simp only [matchConstCircuit, Circuit.eval_comp, gateCircuit_eval, Boolean.interpretation,
      Circuit.eval_pi, Matrix.cons_val_zero, Matrix.cons_val_one, Circuit.eval_mapInputs,
      ih (v / 2)]
    have h0 : (if v.testBit 0 then Circuit.wiring Boolean.signature (fun _ : Fin 1 ↦ (0 : Fin _))
        else (gateCircuit Boolean.signature Boolean.Op.not).comp
          (Circuit.wiring Boolean.signature (fun _ ↦ 0))).eval Boolean.interpretation x 0 =
        decide (x 0 = v.testBit 0) := by
      cases hv : v.testBit 0 <;> cases hx : x 0 <;> simp [Boolean.interpretation, hx]
    rw [h0, ← Bool.decide_and]
    refine decide_eq_decide.mpr ⟨?_, ?_⟩
    · rintro ⟨hz, hs⟩ b
      refine Fin.cases hz (fun i ↦ ?_) b
      simpa [Nat.testBit_div_two, Nat.add_comm] using hs i
    · intro hall
      exact ⟨hall 0, fun i ↦ by simpa [Nat.testBit_div_two, Nat.add_comm] using hall i.succ⟩

private def orAllCircuit : ∀ (d : ℕ), Circuit Boolean.signature d 1
  | 0 => gateCircuit Boolean.signature (.const false)
  | d + 1 =>
    let head : Circuit Boolean.signature (d + 1) 1 :=
      Circuit.wiring Boolean.signature (fun _ ↦ 0)
    let tail : Circuit Boolean.signature (d + 1) 1 := (orAllCircuit d).mapInputs Fin.succ
    (gateCircuit Boolean.signature .or).comp (Circuit.pi ![head, tail])

private theorem orAllCircuit_size_le (d : ℕ) : (orAllCircuit d).size ≤ d + 1 := by
  induction d with
  | zero => simp [orAllCircuit]
  | succ d ih =>
    simp only [orAllCircuit, Circuit.size_comp, gateCircuit_size, Circuit.size_pi,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Circuit.size_wiring,
      Circuit.mapInputs_size]
    omega

private theorem orAllCircuit_eval (d : ℕ) (x : BitString d) :
    (orAllCircuit d).eval Boolean.interpretation x 0 = decide (∃ j : Fin d, x j = true) := by
  induction d with
  | zero => simp [orAllCircuit, Boolean.interpretation]
  | succ d ih =>
    simp only [orAllCircuit, Circuit.eval_comp, gateCircuit_eval, Boolean.interpretation,
      Circuit.eval_pi, Matrix.cons_val_zero, Matrix.cons_val_one, Circuit.eval_wiring,
      Function.comp_apply, Circuit.eval_mapInputs, ih]
    cases hx : x 0
    · simp only [Bool.false_or]
      refine decide_eq_decide.mpr ⟨fun ⟨i, hi⟩ ↦ ⟨i.succ, hi⟩, fun ⟨j, hj⟩ ↦ ?_⟩
      exact Fin.cases (fun h0 ↦ by simp [hx] at h0) (fun i hi ↦ ⟨i, hi⟩) j hj
    · simp only [Bool.true_or, eq_comm (a := true), decide_eq_true_eq]
      exact ⟨0, hx⟩

private def eqBitsCircuit : ∀ (w : ℕ), Circuit Boolean.signature (w + w) 1
  | 0 => gateCircuit Boolean.signature (.const true)
  | w + 1 =>
    let a : Circuit Boolean.signature ((w + 1) + (w + 1)) 1 :=
      Circuit.wiring Boolean.signature (fun _ ↦ ⟨0, by omega⟩)
    let b : Circuit Boolean.signature ((w + 1) + (w + 1)) 1 :=
      Circuit.wiring Boolean.signature (fun _ ↦ ⟨w + 1, by omega⟩)
    let na := (gateCircuit Boolean.signature .not).comp a
    let nb := (gateCircuit Boolean.signature .not).comp b
    let ab := (gateCircuit Boolean.signature .and).comp (Circuit.pi ![a, b])
    let nanb := (gateCircuit Boolean.signature .and).comp (Circuit.pi ![na, nb])
    let eq0 := (gateCircuit Boolean.signature .or).comp (Circuit.pi ![ab, nanb])
    let sel : Fin (w + w) → Fin ((w + 1) + (w + 1)) := fun i ↦
      if i.val < w then ⟨i.val + 1, by omega⟩ else ⟨i.val + 2, by omega⟩
    let rest := (eqBitsCircuit w).mapInputs sel
    (gateCircuit Boolean.signature .and).comp (Circuit.pi ![eq0, rest])

private theorem eqBitsCircuit_size_le (w : ℕ) : (eqBitsCircuit w).size ≤ 6 * w + 1 := by
  induction w with
  | zero => simp [eqBitsCircuit]
  | succ w ih =>
    simp only [eqBitsCircuit, Circuit.size_comp, gateCircuit_size, Circuit.size_pi,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Circuit.size_wiring,
      Circuit.mapInputs_size]
    omega

private theorem eqBitsCircuit_eval (w : ℕ) (z : BitString (w + w)) :
    (eqBitsCircuit w).eval Boolean.interpretation z 0 =
      decide (∀ b : Fin w, z ⟨b.val, by omega⟩ = z ⟨w + b.val, by omega⟩) := by
  induction w with
  | zero => simp [eqBitsCircuit, Boolean.interpretation]
  | succ w ih =>
    simp only [eqBitsCircuit, Circuit.eval_comp, gateCircuit_eval, Boolean.interpretation,
      Circuit.eval_pi, Matrix.cons_val_zero, Matrix.cons_val_one, Circuit.eval_wiring,
      Function.comp_apply, Circuit.eval_mapInputs, ih]
    have h0 : ((z ⟨0, by omega⟩ && z ⟨w + 1, by omega⟩) ||
        (!z ⟨0, by omega⟩ && !z ⟨w + 1, by omega⟩)) =
        decide (z ⟨0, by omega⟩ = z ⟨w + 1, by omega⟩) := by
      cases z ⟨0, by omega⟩ <;> cases z ⟨w + 1, by omega⟩ <;> rfl
    rw [h0, ← Bool.decide_and]
    refine decide_eq_decide.mpr ⟨?_, ?_⟩
    · rintro ⟨hz, hs⟩ b
      refine Fin.cases (by simpa using hz) (fun i ↦ ?_) b
      have hi := hs i
      have h1 : i.val < w := i.isLt
      have h2 : ¬ (w + i.val < w) := by omega
      simp only [h1, h2, ↓reduceIte] at hi
      exact hi.trans (congrArg z (Fin.ext (by dsimp; omega)))
    · intro hall
      refine ⟨by simpa using hall 0, fun i ↦ ?_⟩
      have h1 : i.val < w := i.isLt
      have h2 : ¬ (w + i.val < w) := by omega
      simp only [h1, h2, ↓reduceIte]
      exact (hall i.succ).trans (congrArg z (Fin.ext (by dsimp; omega)))

private theorem nat_eq_iff_forall_testBit {a b w : ℕ} (ha : a < 2 ^ w) (hb : b < 2 ^ w) :
    a = b ↔ ∀ i : Fin w, a.testBit i.val = b.testBit i.val := by
  refine ⟨fun h _ ↦ h ▸ rfl, fun h ↦ Nat.eq_of_testBit_eq fun k ↦ ?_⟩
  by_cases hk : k < w
  · exact h ⟨k, hk⟩
  · have hpow : 2 ^ w ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (ha.trans_le hpow), Nat.testBit_lt_two_pow (hb.trans_le hpow)]

/-- Build a single-output selector circuit `Sel_v(x) = decide (∃ j, neighVal x j = v)` of size at
most `c.size + d * (2 * clog_2 N + 2) + 1` from a multi-output neighbor-bit circuit `c`. -/
theorem selector_circuit_of_neighbor_circuit {wU d N : ℕ}
    (c : Circuit Boolean.signature wU (d * Nat.clog 2 N))
    (neighVal : BitString wU → Fin d → Fin N)
    (hc : ∀ (x : BitString wU) (j : Fin d) (b : Fin (Nat.clog 2 N))
      (idx : Fin (d * Nat.clog 2 N)),
      idx.val = j.val * Nat.clog 2 N + b.val →
      c.eval Boolean.interpretation x idx = (neighVal x j).val.testBit b.val)
    (v : Fin N) :
    ∃ sel : Circuit Boolean.signature wU 1,
      sel.size ≤ c.size + d * (2 * Nat.clog 2 N + 2) + 1 ∧
      ∀ x : BitString wU,
        sel.eval Boolean.interpretation x 0 = decide (∃ j : Fin d, neighVal x j = v) := by
  let wV := Nat.clog 2 N
  let checkJ (j : Fin d) : Circuit Boolean.signature (d * wV) 1 :=
    (matchConstCircuit wV v.val).mapInputs fun b ↦
      ⟨j.val * wV + b.val, by
        calc
          j.val * wV + b.val < j.val * wV + wV := Nat.add_lt_add_left b.isLt _
          _ = (j.val + 1) * wV := by ring
          _ ≤ d * wV := Nat.mul_le_mul_right wV j.isLt⟩
  let top : Circuit Boolean.signature (d * wV) 1 := (orAllCircuit d).comp (Circuit.pi checkJ)
  refine ⟨top.comp c, ?_, fun x ↦ ?_⟩
  · have hpi : (Circuit.pi checkJ).size ≤ d * (2 * wV + 1) := by
      simp only [Circuit.size_pi, checkJ, Circuit.mapInputs_size]
      calc
        ∑ _j : Fin d, (matchConstCircuit wV v.val).size
            ≤ ∑ _j : Fin d, (2 * wV + 1) :=
              Finset.sum_le_sum fun _ _ ↦ matchConstCircuit_size_le wV v.val
        _ = d * (2 * wV + 1) := by simp
    have htop : top.size ≤ d * (2 * wV + 1) + (d + 1) := by
      rw [Circuit.size_comp]; exact Nat.add_le_add hpi (orAllCircuit_size_le d)
    rw [Circuit.size_comp]
    linarith
  · simp only [top, Circuit.eval_comp, orAllCircuit_eval, Circuit.eval_pi, checkJ,
      Circuit.eval_mapInputs, matchConstCircuit_eval]
    refine decide_eq_decide.mpr (exists_congr fun j ↦ ?_)
    rw [decide_eq_true_eq]
    have hlt1 : (neighVal x j).val < 2 ^ wV :=
      (neighVal x j).isLt.trans_le (Nat.le_pow_clog (by decide) N)
    have hlt2 : v.val < 2 ^ wV := v.isLt.trans_le (Nat.le_pow_clog (by decide) N)
    rw [Fin.ext_iff, nat_eq_iff_forall_testBit hlt1 hlt2]
    dsimp only [Function.comp_apply]
    exact ⟨fun h b ↦ (hc x j b _ rfl).symm.trans (h b), fun h b ↦ (hc x j b _ rfl).trans (h b)⟩

/-- **Neighbor relation circuit for explicit bipartite graphs** (Claim 2.4,
`claim:explicit neigh`): for every explicit bipartite graph family `G`, the two-argument neighbor
relation `Neigh_n : U_n × V_n → {0, 1}` is computable by a Boolean circuit of size
`d_n * (poly(log n + log |U_n| + log d_n + log |V_n|) + O(log |V_n|) + 1)`. -/
theorem explicit_neighbor_circuit (G : ExplicitBipartiteFamily) :
    ∃ C K : ℕ, ∀ n : ℕ,
      let wU := Nat.clog 2 (G.leftSize n)
      let wV := Nat.clog 2 (G.rightSize n)
      let d := G.leftDeg n
      ∃ cRel : Circuit Boolean.signature (wU + wV) 1,
        cRel.size ≤ d * (C * wV * (wU + Nat.clog 2 (n + 1) + Nat.clog 2 (d + 1) + wV + 2) ^ K +
          6 * wV + 2) + 1 ∧
        ∀ (x : BitString (wU + wV))
          (hu : lsbValue (List.ofFn fun i : Fin wU ↦ x (Fin.castAdd wV i)) < G.leftSize n)
          (hv : lsbValue (List.ofFn fun b : Fin wV ↦ x (Fin.natAdd wU b)) < G.rightSize n),
          cRel.eval Boolean.interpretation x 0 =
            @decide (G.adj n ⟨_, hu⟩ ⟨_, hv⟩) (Classical.propDecidable _) := by
  obtain ⟨C, K, hG⟩ := PaperLib.ParvareshVardy.exists_neighbor_circuit_of_explicit G
  refine ⟨C, K, fun n ↦ ?_⟩
  set wU := Nat.clog 2 (G.leftSize n)
  set wV := Nat.clog 2 (G.rightSize n)
  set d := G.leftDeg n
  obtain ⟨cN, hcN_sz, hcN_ev⟩ := hG n
  let cLift : Circuit Boolean.signature (wU + wV) (d * wV) := cN.mapInputs (Fin.castAdd wV)
  let base : Circuit Boolean.signature (wU + wV) (d * wV + wV) :=
    Circuit.mk cLift.program fun idx ↦
      if h : idx.val < d * wV then cLift.outputs ⟨idx.val, h⟩
      else Wire.input (Fin.natAdd wU ⟨idx.val - d * wV, by omega⟩)
  let checkJ (j : Fin d) : Circuit Boolean.signature (d * wV + wV) 1 :=
    (eqBitsCircuit wV).mapInputs fun idx : Fin (wV + wV) ↦
      if idx.val < wV then
        ⟨j.val * wV + idx.val, by
          have : j.val * wV + wV ≤ d * wV := by
            calc
              j.val * wV + wV = (j.val + 1) * wV := by ring
              _ ≤ d * wV := Nat.mul_le_mul_right wV j.isLt
          omega⟩
      else ⟨d * wV + (idx.val - wV), by omega⟩
  let top : Circuit Boolean.signature (d * wV + wV) 1 := (orAllCircuit d).comp (Circuit.pi checkJ)
  refine ⟨top.comp base, ?_, fun x hu hv ↦ ?_⟩
  · have hbase : base.size = cN.size := rfl
    have hpi : (Circuit.pi checkJ).size ≤ d * (6 * wV + 1) := by
      simp only [Circuit.size_pi, checkJ, Circuit.mapInputs_size]
      calc
        ∑ _j : Fin d, (eqBitsCircuit wV).size
            ≤ ∑ _j : Fin d, (6 * wV + 1) :=
              Finset.sum_le_sum fun _ _ ↦ eqBitsCircuit_size_le wV
        _ = d * (6 * wV + 1) := by simp
    have htop : top.size ≤ d * (6 * wV + 1) + (d + 1) := by
      rw [Circuit.size_comp]; exact Nat.add_le_add hpi (orAllCircuit_size_le d)
    rw [Circuit.size_comp, hbase]
    calc
      cN.size + top.size
          ≤ C * d * wV * (wU + Nat.clog 2 (n + 1) + Nat.clog 2 (d + 1) + wV + 2) ^ K +
            (d * (6 * wV + 1) + (d + 1)) := Nat.add_le_add hcN_sz htop
      _ = d * (C * wV * (wU + Nat.clog 2 (n + 1) + Nat.clog 2 (d + 1) + wV + 2) ^ K +
            6 * wV + 2) + 1 := by ring
  · have hbase_l : ∀ idx : Fin (d * wV),
        base.eval Boolean.interpretation x ⟨idx.val, by omega⟩ =
          cN.eval Boolean.interpretation (fun i ↦ x (Fin.castAdd wV i)) idx := fun idx ↦ by
      have heq : base.eval Boolean.interpretation x ⟨idx.val, by omega⟩ =
          cLift.eval Boolean.interpretation x idx := by
        simp [base, Circuit.eval, idx.isLt]
      rw [heq]
      exact congrFun (Circuit.eval_mapInputs cN (Fin.castAdd wV) Boolean.interpretation x) idx
    have hbase_r : ∀ b : Fin wV,
        base.eval Boolean.interpretation x ⟨d * wV + b.val, by omega⟩ =
          x (Fin.natAdd wU b) := fun b ↦ by
      have hnlt : ¬ (d * wV + b.val < d * wV) := by omega
      change cLift.program.trace Boolean.interpretation x (base.outputs ⟨d * wV + b.val, _⟩) = _
      dsimp only [base]
      simp only [hnlt, ↓reduceDIte, Program.trace]
      exact congrArg x (Fin.ext (by simp [Fin.natAdd]))
    simp only [top, Circuit.eval_comp, orAllCircuit_eval, Circuit.eval_pi, checkJ,
      Circuit.eval_mapInputs, eqBitsCircuit_eval]
    refine @decide_eq_decide _ _ _ (Classical.propDecidable _) |>.mpr (exists_congr fun j ↦ ?_)
    rw [decide_eq_true_eq]
    have hlt1 : G.neighbor n (lsbValue (List.ofFn fun i : Fin wU ↦ x (Fin.castAdd wV i))) j.val <
        2 ^ wV :=
      (G.neighbor_lt n _ _ hu j.isLt).trans_le (Nat.le_pow_clog (by decide) _)
    have hlt2 : lsbValue (List.ofFn fun b : Fin wV ↦ x (Fin.natAdd wU b)) < 2 ^ wV :=
      hv.trans_le (Nat.le_pow_clog (by decide) _)
    simp only [Fin.ext_iff, ExplicitBipartiteFamily.val_neighborFin]
    rw [nat_eq_iff_forall_testBit hlt1 hlt2]
    refine forall_congr' fun b ↦ ?_
    have hb1 : b.val < wV := b.isLt
    have hb2 : ¬ (wV + b.val < wV) := by omega
    have hjlt : j.val * wV + b.val < d * wV := by
      calc
        j.val * wV + b.val < j.val * wV + wV := Nat.add_lt_add_left b.isLt _
        _ = (j.val + 1) * wV := by ring
        _ ≤ d * wV := Nat.mul_le_mul_right wV j.isLt
    have hL : base.eval Boolean.interpretation x ⟨j.val * wV + b.val, by omega⟩ =
        (G.neighbor n (lsbValue (List.ofFn fun i : Fin wU ↦ x (Fin.castAdd wV i))) j.val).testBit
          b.val :=
      (hbase_l ⟨j.val * wV + b.val, hjlt⟩).trans (hcN_ev _ j b ⟨j.val * wV + b.val, hjlt⟩ rfl)
    have hR : base.eval Boolean.interpretation x ⟨d * wV + (wV + b.val - wV), by omega⟩ =
        (lsbValue (List.ofFn fun i : Fin wV ↦ x (Fin.natAdd wU i))).testBit b.val := by
      have hfin : (⟨d * wV + (wV + b.val - wV), by omega⟩ : Fin (d * wV + wV)) =
          ⟨d * wV + b.val, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hfin, hbase_r b, testBit_lsbValue]
      simp [List.getD_eq_getElem?_getD, b.isLt]
    dsimp only [Function.comp_apply]
    simp only [hb1, hb2, ↓reduceIte, hL, hR]

/-- Per-vertex selector circuit specialization of Claim 2.4 (`claim:explicit neigh`): for every
`G : ExplicitBipartiteFamily` and right vertex `v : Fin (G.rightSize idx)`, the selector
`Sel_v(α) = Neigh_idx(α, v)` has a polynomial-size De Morgan circuit. -/
theorem explicit_selector_circuit (G : ExplicitBipartiteFamily) :
    ∃ C K : ℕ, ∀ (idx : ℕ),
      let wU := Nat.clog 2 (G.leftSize idx)
      let wV := Nat.clog 2 (G.rightSize idx)
      let d := G.leftDeg idx
      ∀ (hU : 2 ^ wU = G.leftSize idx) (v : Fin (G.rightSize idx)),
        ∃ sel : Circuit Boolean.signature wU 1,
          sel.size ≤ C * d * wV * (wU + Nat.clog 2 (idx + 1) + Nat.clog 2 (d + 1) + wV + 2) ^ K +
            d * (2 * wV + 2) + 1 ∧
          ∀ x : BitString wU,
            sel.eval Boolean.interpretation x 0 =
              @decide (G.adj idx ⟨lsbValue (List.ofFn x),
                by simpa [hU] using lsbValue_lt_two_pow (List.ofFn x)⟩ v)
                (Classical.propDecidable _) := by
  obtain ⟨C, K, hG⟩ := PaperLib.ParvareshVardy.exists_neighbor_circuit_of_explicit G
  refine ⟨C, K, fun idx hU v ↦ ?_⟩
  obtain ⟨cN, hcN_sz, hcN_ev⟩ := hG idx
  let neighVal (x : BitString (Nat.clog 2 (G.leftSize idx))) (j : Fin (G.leftDeg idx)) :
      Fin (G.rightSize idx) :=
    G.neighborFin idx ⟨lsbValue (List.ofFn x),
      by simpa [hU] using lsbValue_lt_two_pow (List.ofFn x)⟩ j
  obtain ⟨sel, hsel_sz, hsel_ev⟩ := selector_circuit_of_neighbor_circuit cN neighVal
    (fun x j b k hk ↦ hcN_ev x j b k hk) v
  refine ⟨sel, hsel_sz.trans (Nat.add_le_add_right (Nat.add_le_add_right hcN_sz _) 1), fun x ↦ ?_⟩
  rw [hsel_ev x]
  exact @decide_eq_decide _ _ _ (Classical.propDecidable _) |>.mpr Iff.rfl

/-- Boolean `ℓ`-slice predicate `f ∈ M_n(ℓ)`: `f(α) = false` for `|α| < ℓ` and `f(α) = true` for
`|α| > ℓ` (§1.1, §2). -/
abbrev IsSliceAt {n : ℕ} (ℓ : ℕ) (f : BitString n → Bool) : Prop :=
  PaperLib.BooleanSlice.IsSliceAt ℓ f

/-- A Boolean function on `n` bits is a slice function if it belongs to `M_n(ℓ)` for some `ℓ`
(§2). -/
abbrev IsSlice {n : ℕ} (f : BitString n → Bool) : Prop :=
  PaperLib.BooleanSlice.IsSlice f

/-- Canonical `ℓ`-slice projection agreeing with `f` on Hamming weight `ℓ` (§5). -/
abbrev toSlice {n : ℕ} (ℓ : ℕ) (f : BitString n → Bool) : BitString n → Bool :=
  PaperLib.BooleanSlice.toSlice ℓ f

/-- Slice-negation of `f` on Hamming weight `ℓ`, taking `false` below `ℓ` and `true` above `ℓ`
(§5). -/
abbrev sliceNeg {n : ℕ} (ℓ : ℕ) (f : BitString n → Bool) : BitString n → Bool :=
  PaperLib.BooleanSlice.sliceNeg ℓ f

/-- **Berkowitz's Slice Lemma** (Lemma 2.5, `lem:slice`): every slice function `g` on `n` bits has
monotone circuit complexity `C_mon(g) ≤ 2 * C(g) + O(n ^ 2 * log n)`. -/
theorem berkowitz_slice_monotone {n : ℕ} {g : BitString n → Bool} (hg : IsSlice g) :
    ecomplexity Monotone.interpretation (single g) ≤
      ((2 * complexity Boolean.interpretation (single g) + 12 * n ^ 2 * Nat.log 2 n : ℕ) : ℕ∞) :=
  PaperLib.BooleanSlice.berkowitz_monotone_complexity_le hg

/-- **Boolean-Vanishing Polynomial Decomposition** (Claim 2.6, `claim:0 mod bool`): every degree-`d`
polynomial `p : ℝ[σ]` vanishing on `{0, 1}^σ` equals `∑ i, q_i * (x_i ^ 2 - x_i)` with every
summand of total degree at most `d`. -/
theorem zero_mod_bool {σ : Type*} [Fintype σ] {p : MvPolynomial σ ℝ} {d : ℕ}
    (hdeg : p.totalDegree ≤ d) (heval : ∀ a : σ → Bool, eval (boolPoint ℝ a) p = 0) :
    ∃ q : σ → MvPolynomial σ ℝ,
      p = ∑ i, q i * boolAxiom ℝ i ∧
      (∀ i, (q i * boolAxiom ℝ i).totalDegree ≤ d) ∧
      (∀ i, i ∉ p.vars → q i = 0) :=
  PaperLib.ProofComplexity.eq_sum_mul_boolAxiom_of_eval_eq_zero hdeg heval

/-! ### Section 2.1: Sum-of-Squares Proofs, Grigoriev's XOR Lower Bound, and Size-Degree -/

/-- Sum-of-Squares proof of `f ≥ 0` from polynomial equations `F` (Definition 2.7). -/
abbrev SosProof {σ : Type*} (F : List (MvPolynomial σ ℝ)) (f : MvPolynomial σ ℝ) : Type _ :=
  PaperLib.ProofComplexity.SosProof F f

/-- Sum-of-Squares refutation (`-1 ≥ 0`) of polynomial equations `F` (Definition 2.7). -/
abbrev SosRefutation {σ : Type*} (F : List (MvPolynomial σ ℝ)) : Type _ :=
  PaperLib.ProofComplexity.SosRefutation F

/-- Degree-`≤ d` Sum-of-Squares derivability of `f` from `F` (Definition 2.7, §6). -/
abbrev SosDerivableInDegree {σ : Type*} (F : List (MvPolynomial σ ℝ))
    (f : MvPolynomial σ ℝ) (d : ℕ) : Prop :=
  PaperLib.ProofComplexity.SosDerivableInDegree F f d

/-- Degree-`≤ d` Nullstellensatz (square-free SoS) derivability of `f` from `F` (§6). -/
abbrev NsDerivableInDegree {σ : Type*} (F : List (MvPolynomial σ ℝ))
    (f : MvPolynomial σ ℝ) (d : ℕ) : Prop :=
  PaperLib.ProofComplexity.NsDerivableInDegree F f d

/-- Degree-`≤ d` Sum-of-Squares refutability of `F` (Definition 2.7). -/
abbrev SosRefutableInDegree {σ : Type*} (F : List (MvPolynomial σ ℝ)) (d : ℕ) : Prop :=
  PaperLib.ProofComplexity.SosRefutableInDegree F d

/-- Monomial-size-`≤ s` Sum-of-Squares refutability of `F` (Definition 2.7). -/
abbrev SosRefutableInSize {σ : Type*} (F : List (MvPolynomial σ ℝ)) (s : ℕ) : Prop :=
  PaperLib.ProofComplexity.SosRefutableInSize F s

/-- Minimum Sum-of-Squares refutation degree `Deg(F ⊢_SoS ⊥) ∈ ℕ∞` (Definition 2.7). -/
noncomputable abbrev sosRefuteDeg {σ : Type*} (F : List (MvPolynomial σ ℝ)) : ℕ∞ :=
  PaperLib.ProofComplexity.sosRefuteDeg F

/-- Minimum Sum-of-Squares refutation size `Size(F ⊢_SoS ⊥) ∈ ℕ∞` (Definition 2.7). -/
noncomputable abbrev sosRefuteSize {σ : Type*} (F : List (MvPolynomial σ ℝ)) : ℕ∞ :=
  PaperLib.ProofComplexity.sosRefuteSize F

/-- Polynomial XOR-CSP formula `Φ(G, b)` encoding `∏_{v ∈ N(u)} (1 - 2 x_v) = 1 - 2 b_u` together
with twin Boolean and complementation axioms (§2.1). -/
noncomputable abbrev xorCspFormula {U V : Type*} [Fintype U] [Fintype V]
    (adj : U → V → Prop) (b : U → Bool) : List (MvPolynomial (Lit V) ℝ) :=
  PaperLib.ProofComplexity.xorCspPolys adj b

/-- **Grigoriev's XOR-CSP Sum-of-Squares Degree Lower Bound** (sharp repaired form of Theorem 2.8,
`thm:sos-xor`): on any `(r, k, (1 / 2 + δ) * k)`-expander (`δ > 0`), refuting `Φ(G, b)` in SoS
requires degree at least `δ * k * r` (hence `≥ δ * r` whenever `k ≥ 1`). -/
theorem sosXor_degree_lower_bound {U V : Type*} [Fintype U] [Fintype V]
    {adj : U → V → Prop} {r k : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (hexp : IsExpander adj r k ((1 / 2 + δ) * (k : ℝ)))
    (b : U → Bool) {d : ℕ} (href : SosRefutableInDegree (xorCspFormula adj b) d) :
    δ * (k : ℝ) * (r : ℝ) ≤ (d : ℝ) :=
  PaperLib.ProofComplexity.grigoriev_xor_sos_degree hδ hexp b href

/-- Three-uniform specialization of Theorem 2.8 (`thm:sos-xor`): on any `(r, 3, 2)`-expander,
refuting `Φ(G, b)` requires SoS degree at least `r / 2`. -/
theorem sosXor_three_uniform_degree_lower_bound {U V : Type*} [Fintype U] [Fintype V]
    {adj : U → V → Prop} {r : ℕ} (hexp : IsExpander adj r 3 2)
    (b : U → Bool) {d : ℕ} (href : SosRefutableInDegree (xorCspFormula adj b) d) :
    (r : ℝ) / 2 ≤ (d : ℝ) :=
  PaperLib.ProofComplexity.grigoriev_three_xor_sos_degree hexp b href

/-- **Counterexample to unscaled expansion parameter `c = 2` at arity `k = 4`** (Formalization Note
on Theorem 2.8, `preliminaries.tex:203-209`, arXiv:2311.12994): for every `m ≥ 1`, the disjoint
union of `m` copies of `K_{2, 4}` is a `(2 * m, 4, 2)`-expander on `4 * m` variables whose XOR-CSP
`Φ(G, b)` has a constant-degree-`4` SoS refutation for arbitrarily large `r = 2 * m`. -/
theorem sosXor_two_expander_counterexample (m : ℕ) (hm : 1 ≤ m) :
    let adj : Fin m × Fin 2 → Fin m × Fin 4 → Prop := fun u v ↦ u.1 = v.1
    IsExpander adj (2 * m) 4 2 ∧
    Fintype.card (Fin m × Fin 4) = 4 * m ∧
    ∃ b : Fin m × Fin 2 → Bool, SosRefutableInDegree (xorCspFormula adj b) 4 :=
  PaperLib.ProofComplexity.exists_two_expander_sosRefutableInDegree_four m hm

/-- Asymptotic disproof of a literal `Ω(r)` SoS degree lower bound on arbitrary `(r, k, 2)`
bipartite expanders at `k = 4` (Formalization Note on Theorem 2.8, `preliminaries.tex:203-209`). -/
theorem sosXor_two_expander_no_omega_r :
    ¬ ∃ (c₀ : ℝ) (r₀ : ℕ), 0 < c₀ ∧
      ∀ (m : ℕ), 1 ≤ m → r₀ ≤ 2 * m →
        ∀ (adj : Fin m × Fin 2 → Fin m × Fin 4 → Prop), IsExpander adj (2 * m) 4 2 →
          ∀ (b : Fin m × Fin 2 → Bool) (d : ℕ),
            SosRefutableInDegree (xorCspFormula adj b) d → c₀ * ((2 * m : ℕ) : ℝ) ≤ (d : ℝ) := by
  rintro ⟨c₀, r₀, hc₀, hall⟩
  let m : ℕ := max 1 (max r₀ (⌈4 / c₀⌉₊ + 1))
  have hm1 : 1 ≤ m := le_max_left _ _
  have hr₀ : r₀ ≤ 2 * m := by
    have : r₀ ≤ m := (le_max_left _ _).trans (le_max_right _ _)
    omega
  obtain ⟨hexp, -, b, href⟩ := sosXor_two_expander_counterexample m hm1
  have hle := hall m hm1 hr₀ _ hexp b 4 href
  have hm_gt : 4 / c₀ < (m : ℝ) := by
    have hnat : ⌈4 / c₀⌉₊ + 1 ≤ m := (le_max_right _ _).trans (le_max_right _ _)
    have h1 : 4 / c₀ ≤ (⌈4 / c₀⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈4 / c₀⌉₊ : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hnat
    linarith
  have hmul : 4 < (m : ℝ) * c₀ := (div_lt_iff₀ hc₀).mp hm_gt
  push_cast at hle
  nlinarith

/-- **Atserias–Hakoniemi Size-Degree Trade-Off** (Theorem 2.9, `thm:tradeoff`): for any system `F`
of degree at most `k` over `n` Boolean variables (containing all Boolean axioms), if `d ≥ k` is a
lower bound on `Deg(F ⊢_SoS ⊥)`, every SoS refutation of `F` has size at least
`exp((d - k) ^ 2 / (600 * n))`. -/
theorem size_degree_tradeoff {σ : Type*} [Fintype σ] [Nonempty σ]
    {F : List (MvPolynomial σ ℝ)} {k d : ℕ}
    (hbool : ∀ i : σ, boolAxiom ℝ i ∈ F)
    (hFk : ∀ f ∈ F, f.totalDegree ≤ k)
    (hkd : k ≤ d) (hnd : ∀ d' < d, ¬ SosRefutableInDegree F d')
    (π : SosRefutation F) :
    Real.exp (((d : ℝ) - (k : ℝ)) ^ 2 / (600 * (Fintype.card σ : ℝ))) ≤ (π.size : ℝ) :=
  PaperLib.ProofComplexity.atserias_hakoniemi_size_degree hbool hFk hkd hnd π

/-- Active twin-variable Atserias–Hakoniemi Size-Degree Trade-Off (Theorem 2.9, `thm:tradeoff`). -/
theorem size_degree_tradeoff_active {V : Type*}
    {F : List (MvPolynomial (Lit V) ℝ)} {U : Finset V} {N k d : ℕ}
    (hUN : U.card ≤ N)
    (hvars : ∀ f ∈ F, ∀ l ∈ f.vars, l.1 ∈ U)
    (hbool : ∀ v ∈ U, ∀ b : Bool, boolAxiom ℝ (v, b) ∈ F)
    (hFk : ∀ f ∈ F, f.totalDegree ≤ k)
    (hkd : k ≤ d) (hnd : ∀ d' < d, ¬ SosRefutableInDegree F d')
    (π : SosRefutation F) :
    Real.exp (((d : ℝ) - (k : ℝ)) ^ 2 / (1200 * (N : ℝ))) ≤ (π.size : ℝ) :=
  PaperLib.ProofComplexity.atserias_hakoniemi_size_degree_twin hUN hvars hbool hFk hkd hnd π

/-- Every SoS refutation has monomial size at least `1`. -/
theorem one_le_refutation_size {σ : Type*} {F : List (MvPolynomial σ ℝ)}
    (π : SosRefutation F) : 1 ≤ π.size := by
  by_contra hlt
  have h0 : π.size = 0 := by omega
  dsimp only [SosProof.size_eq_sum] at h0
  have hm : ∀ i : Fin F.length, π.mult i = 0 := fun i ↦ by
    have hle := Finset.single_le_sum (f := fun j ↦ (π.mult j).support.card)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    have hc : (π.mult i).support.card = 0 := by omega
    simpa using Finset.card_eq_zero.mp hc
  have hev := congrArg (eval (0 : σ → ℝ)) π.eq
  simp only [hm, zero_mul, Finset.sum_const_zero, zero_add, map_list_sum, List.map_map,
    map_neg, map_one] at hev
  have hnn : (0 : ℝ) ≤ (π.squares.map ((eval (0 : σ → ℝ)) ∘ fun s ↦ s ^ 2)).sum :=
    List.sum_nonneg fun r hr ↦ by
      obtain ⟨s, _, rfl⟩ := List.mem_map.mp hr
      dsimp; rw [map_pow]; exact sq_nonneg _
  linarith

/-! ### Section 2.2: Variable Substitutions and Polynomial Substitutions -/

/-- Complement-preserving variable substitution `ρ : V → {0, 1} ∪ Lit V` on twin Boolean variables
(§2.2). -/
abbrev VarSubst (V : Type*) : Type _ := PaperLib.ProofComplexity.TwinVarSubst V

/-- `F'` is a variable substitution of `F` if `F' = F|_ρ` (ignoring `0 = 0` equations) for some
twin variable substitution `ρ` (Definition 2.10). -/
def IsVarSubstOf {V : Type*} (F' F : List (MvPolynomial (Lit V) ℝ)) : Prop :=
  ∃ ρ : VarSubst V, F' = ρ.restrict F

/-- Every restriction `ρ.restrict F` is a variable substitution of `F` (Definition 2.10). -/
theorem isVarSubstOf_restrict {V : Type*} (ρ : VarSubst V)
    (F : List (MvPolynomial (Lit V) ℝ)) : IsVarSubstOf (ρ.restrict F) F :=
  ⟨ρ, rfl⟩

/-- **Variable Substitution Monotonicity** (Lemma 2.11, `lem:subformula`): if `F'` is a variable
substitution of `F`, then `Deg(F ⊢_SoS ⊥) ≥ Deg(F' ⊢_SoS ⊥)` and
`Size(F ⊢_SoS ⊥) ≥ Size(F' ⊢_SoS ⊥)`. -/
theorem subformula_refute_le {V : Type*} {F' F : List (MvPolynomial (Lit V) ℝ)}
    (h : IsVarSubstOf F' F) :
    sosRefuteDeg F' ≤ sosRefuteDeg F ∧ sosRefuteSize F' ≤ sosRefuteSize F := by
  obtain ⟨ρ, rfl⟩ := h
  exact PaperLib.ProofComplexity.twinVarSubst_refuteDeg_and_size_le ρ F

/-- A map `ρ : σ → ℝ[τ]` is a degree-`k` polynomial substitution if every `ρ(i)` has total degree
at most `k` (Definition 2.12). -/
@[expose]
def IsPolySubstOfDegree {σ τ : Type*} (ρ : σ → MvPolynomial τ ℝ) (k : ℕ) : Prop :=
  ∀ i : σ, (ρ i).totalDegree ≤ k

/-- **Polynomial Substitution Lemma** (Lemma 2.13, `lem:sos degree polynomial substitution`): a
degree-`d` SoS refutation of `F` yields a degree-`d * k` SoS refutation of `F|_ρ` under any
degree-`k` polynomial substitution `ρ`. -/
theorem sos_degree_polySubst {σ τ : Type*} {F : List (MvPolynomial σ ℝ)} {d k : ℕ}
    (href : SosRefutableInDegree F d) {ρ : σ → MvPolynomial τ ℝ}
    (hρ : IsPolySubstOfDegree ρ k) :
    SosRefutableInDegree (restrictPolySubst ρ F) (d * k) :=
  href.polySubst hρ

/-- Minimum-degree `ℕ∞` form of Lemma 2.13 (`lem:sos degree polynomial substitution`):
for `k ≥ 1`, `Deg(F|_ρ ⊢_SoS ⊥) ≤ k * Deg(F ⊢_SoS ⊥)`. -/
theorem sosRefuteDeg_polySubst {σ τ : Type*} (F : List (MvPolynomial σ ℝ))
    {ρ : σ → MvPolynomial τ ℝ} {k : ℕ} (hk : 1 ≤ k) (hρ : IsPolySubstOfDegree ρ k) :
    sosRefuteDeg (restrictPolySubst ρ F) ≤ (k : ℕ∞) * sosRefuteDeg F := by
  classical
  by_cases hex : ∃ d : ℕ, SosRefutableInDegree F d
  · let d₀ := Nat.find hex
    have hmem : SosRefutableInDegree F d₀ := Nat.find_spec hex
    have hmin : ((d₀ : ℕ) : ℕ∞) ≤ sosRefuteDeg F :=
      le_sosRefuteDeg_iff.mpr fun d hd ↦ WithTop.coe_le_coe.mpr (Nat.find_min' hex hd)
    have href := sos_degree_polySubst hmem hρ
    rw [Nat.mul_comm] at href
    calc
      sosRefuteDeg (restrictPolySubst ρ F) ≤ ((k * d₀ : ℕ) : ℕ∞) :=
        sosRefuteDeg_le_of_refutable href
      _ = (k : ℕ∞) * (d₀ : ℕ∞) := by push_cast; rfl
      _ ≤ (k : ℕ∞) * sosRefuteDeg F := mul_le_mul_right hmin (k : ℕ∞)
  · have htop : sosRefuteDeg F = ⊤ :=
      top_unique <| le_sosRefuteDeg_iff.mpr fun d hd ↦ (hex ⟨d, hd⟩).elim
    have hkne : (k : ℕ∞) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
    rw [htop, ENat.mul_top hkne]
    exact le_top

/-! ### Section 1.1: Errorless Heuristic Circuit Classes `F_n(s, t)` and `M_n(ℓ, s, t)` -/

/-- Errorless heuristic Boolean circuit witness for `f ∈ F_n(s, t)` (`results.tex:42-56`): a
two-output Boolean circuit `C_f : {0, 1}^n → {0, 1}^2` of size at most `s` where output `0` is
`true` when `C_f(α) ≠ ⊥` (forcing output `1` to equal `f(α)`) and `false` (`⊥`) on at most `t`
inputs. -/
structure HeuristicCircuit {n : ℕ} (s t : ℕ) (f : BitString n → Bool) : Type where
  /-- Underlying two-output De Morgan circuit `C_f = (C_f^1, C_f^2)`. -/
  circuit : Circuit Boolean.signature n 2
  /-- Size bound `|C_f| ≤ s`. -/
  size_le : circuit.size ≤ s
  /-- Errorlessness: whenever `C_f^1(α) = true` (`C_f(α) ≠ ⊥`), `C_f^2(α) = f(α)`. -/
  sound : ∀ α : BitString n, circuit.eval Boolean.interpretation α 0 = true →
    circuit.eval Boolean.interpretation α 1 = f α
  /-- Error bound: `C_f^1(α) = false` (`C_f(α) = ⊥`) on at most `t` inputs. -/
  bot_card_le : (Finset.univ.filter fun α : BitString n ↦
    circuit.eval Boolean.interpretation α 0 = false).card ≤ t

/-- The class `F_n(s, t)` of `n`-bit Boolean functions admitting an errorless heuristic circuit of
size at most `s` outputting `⊥` on at most `t` inputs (`results.tex:42-56`). -/
def heuristicClass (n s t : ℕ) : Set (BitString n → Bool) :=
  {f | Nonempty (HeuristicCircuit s t f)}

/-- Membership in `heuristicClass n s t` unfolds to `Nonempty (HeuristicCircuit s t f)`. -/
theorem mem_heuristicClass_iff {n s t : ℕ} {f : BitString n → Bool} :
    f ∈ heuristicClass n s t ↔ Nonempty (HeuristicCircuit s t f) :=
  Iff.rfl

/-- Trivial always-`⊥` errorless heuristic circuit of size `1` witnessing `f ∈ F_n(s, 2 ^ n)` for
every `s ≥ 1` (`de-morgan-lb.tex:50-52`). -/
def allBotHeuristicCircuit {n s : ℕ} (hs : 1 ≤ s) (f : BitString n → Bool) :
    HeuristicCircuit s (2 ^ n) f where
  circuit :=
    ((gateCircuit Boolean.signature (.const false)).mapInputs Fin.elim0).comapOutputs (fun _ ↦ 0)
  size_le := by simpa using hs
  sound α h := by simp [Circuit.eval_comapOutputs, Circuit.eval_mapInputs,
    Boolean.interpretation] at h
  bot_card_le := (Finset.card_le_univ _).trans_eq (by simp)

/-- Output `0` of `allBotHeuristicCircuit` is identically `false` (`⊥`). -/
@[simp]
theorem allBotHeuristicCircuit_eval_zero {n s : ℕ} (hs : 1 ≤ s) (f : BitString n → Bool)
    (α : BitString n) :
    (allBotHeuristicCircuit hs f).circuit.eval Boolean.interpretation α 0 = false := by
  simp [allBotHeuristicCircuit, Circuit.eval_comapOutputs, Circuit.eval_mapInputs,
    Boolean.interpretation]

/-- Errorless heuristic circuit witness on the `ℓ`-slice for `f ∈ M_n(ℓ, s, t)`
(`results.tex:102-114`, `monotone-lb.tex:12-24`): `f ∈ M_n(ℓ)` is a monotone `ℓ`-slice function and
`C_f : {0, 1}^n → {0, 1}^2` is a (not necessarily monotone) Boolean circuit of size at most `s`
computing `f` errorlessly on all but at most `t` inputs of Hamming weight `ℓ`. -/
structure MonotoneSliceHeuristicCircuit {n : ℕ} (ℓ s t : ℕ) (f : BitString n → Bool) : Type where
  /-- `f ∈ M_n(ℓ)` is an `ℓ`-slice function. -/
  isSlice : IsSliceAt ℓ f
  /-- Underlying (not necessarily monotone) two-output Boolean circuit `C_f`. -/
  circuit : Circuit Boolean.signature n 2
  /-- Size bound `|C_f| ≤ s`. -/
  size_le : circuit.size ≤ s
  /-- Errorlessness on slice `ℓ`: if `|α| = ℓ` and `C_f^1(α) = true`, `C_f^2(α) = f(α)`. -/
  sound : ∀ α : BitString n, weight α = ℓ → circuit.eval Boolean.interpretation α 0 = true →
    circuit.eval Boolean.interpretation α 1 = f α
  /-- Error bound on slice `ℓ`: at most `t` slice-`ℓ` inputs satisfy `C_f^1(α) = false`. -/
  bot_card_le : (Finset.univ.filter fun α : BitString n ↦
    weight α = ℓ ∧ circuit.eval Boolean.interpretation α 0 = false).card ≤ t

/-- The class `M_n(ℓ, s, t) ⊆ M_n(ℓ)` of monotone Boolean `ℓ`-slice functions admitting a size-`s`
errorless heuristic circuit on slice `ℓ` with at most `t` `⊥`-outputs (`results.tex:102-114`). -/
def monotoneSliceHeuristicClass (n ℓ s t : ℕ) : Set (BitString n → Bool) :=
  {f | Nonempty (MonotoneSliceHeuristicCircuit ℓ s t f)}

/-- Membership in `monotoneSliceHeuristicClass n ℓ s t` unfolds to
`Nonempty (MonotoneSliceHeuristicCircuit ℓ s t f)`. -/
theorem mem_monotoneSliceHeuristicClass_iff {n ℓ s t : ℕ} {f : BitString n → Bool} :
    f ∈ monotoneSliceHeuristicClass n ℓ s t ↔
      Nonempty (MonotoneSliceHeuristicCircuit ℓ s t f) :=
  Iff.rfl

/-- Trivial always-`⊥` slice heuristic circuit of size `1` witnessing `f ∈ M_n(ℓ, s, 2 ^ n)` for
every `s ≥ 1` and `f ∈ M_n(ℓ)` (`monotone-lb.tex:258-260`). -/
def allBotMonotoneSliceHeuristic {n ℓ s : ℕ} (hs : 1 ≤ s) {f : BitString n → Bool}
    (hf : IsSliceAt ℓ f) : MonotoneSliceHeuristicCircuit ℓ s (2 ^ n) f where
  isSlice := hf
  circuit :=
    ((gateCircuit Boolean.signature (.const false)).mapInputs Fin.elim0).comapOutputs (fun _ ↦ 0)
  size_le := by simpa using hs
  sound α _ h := by simp [Circuit.eval_comapOutputs, Circuit.eval_mapInputs,
    Boolean.interpretation] at h
  bot_card_le := (Finset.card_le_univ _).trans_eq (by simp)

/-- Output `0` of `allBotMonotoneSliceHeuristic` is identically `false` (`⊥`). -/
@[simp]
theorem allBotMonotoneSliceHeuristic_eval_zero {n ℓ s : ℕ} (hs : 1 ≤ s) {f : BitString n → Bool}
    (hf : IsSliceAt ℓ f) (α : BitString n) :
    (allBotMonotoneSliceHeuristic hs hf).circuit.eval Boolean.interpretation α 0 = false := by
  simp [allBotMonotoneSliceHeuristic, Circuit.eval_comapOutputs, Circuit.eval_mapInputs,
    Boolean.interpretation]

end Papers.arxiv_2311_12994
