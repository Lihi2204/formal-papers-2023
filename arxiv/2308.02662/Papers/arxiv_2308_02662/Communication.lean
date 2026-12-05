module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Swarnalipa Datta, Arijit Ghosh, Chandrima
   Kayal, Manaswi Paraashar, Manmatha Roy, "Spectral Norm, Economical Sieve, and Linear
   Invariance Testing of Boolean Functions", arXiv:2308.02662, https://arxiv.org/abs/2308.02662.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Communication.Operations
public import CslibFrontier.Computability.Communication.Protocol
public import Papers.arxiv_2308_02662.BruckSmolensky
import CslibFrontier.Foundations.Data.BitString.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deterministic Two-Party Communication Protocols for Linear Isomorphism Testing

This module formalizes Section 3 (`algo: communication protocol`, `theorem: communication protocol`,
`theorem:communication-distance-estimation`, and the affine-distance Remark) of `arXiv:2308.02662`
using `Cslib.Communication.Protocol`.

## Main definitions

- `Papers.arxiv_2308_02662.protocolCostOn`: exact number of bits exchanged on input `(x, y)`.
- `Papers.arxiv_2308_02662.LinearIsoTestingRel`: promise relation for tolerant linear
  isomorphism testing (`δ_L(f, g) ≤ ε` vs `δ_L(f, g) ≥ ε + ω`) with approximate spectral norm
  bound `min(‖f‖_{1,1/3}, ‖g‖_{1,1/3}) ≤ t`.
- `Papers.arxiv_2308_02662.LinearDistEstimationRel`: additive `ε`-estimation relation for
  `δ_L(f, g)`.
- `Papers.arxiv_2308_02662.AffineIsoTestingRel`: promise relation for tolerant affine
  isomorphism testing (`δ_affine(f, g) ≤ ε` vs `δ_affine(f, g) ≥ ε + ω`).

## Main results

- `Papers.arxiv_2308_02662.communication_linear_isomorphism_testing`: Theorem
  `theorem: communication protocol` (`O(t⁴ log²(1/ω))` deterministic communication complexity).
- `Papers.arxiv_2308_02662.communication_linear_isomorphism_universal`: Algorithm 1
  (`algo: communication protocol`) as a single parameter-free protocol with per-input bit cost
  `O((min(‖f‖_{1,1/3}, ‖g‖_{1,1/3}))⁴ log²(1/ω))` via Step-1 alternating comparison.
- `Papers.arxiv_2308_02662.communication_distance_estimation`: Theorem
  `theorem:communication-distance-estimation` (`O(t⁴ log²(1/ε))` additive distance estimation).
- `Papers.arxiv_2308_02662.communication_affine_isomorphism_testing`: Section 3 Remark
  (`O(t⁴ log²(1/ω))` deterministic communication complexity for affine isomorphism testing).
-/

public section

namespace Papers.arxiv_2308_02662

open Cslib Cslib.BitString Cslib.Communication Finset
open scoped BigOperators

/-! ### Exact per-input transcript length of a deterministic protocol -/

/-- Exact number of bits exchanged by a deterministic protocol `p` on inputs `(x, y)`. -/
def protocolCostOn {X Y Z : Type*} : Protocol X Y Z → X → Y → ℕ
  | .output _, _, _ => 0
  | .alice send p₀ p₁, x, y => 1 + cond (send x) (protocolCostOn p₁ x y) (protocolCostOn p₀ x y)
  | .bob send p₀ p₁, x, y => 1 + cond (send y) (protocolCostOn p₁ x y) (protocolCostOn p₀ x y)

/-- Per-input cost is bounded by protocol tree depth. -/
theorem protocolCostOn_le_depth {X Y Z : Type*} (p : Protocol X Y Z) (x : X) (y : Y) :
    protocolCostOn p x y ≤ p.depth := by
  induction p with
  | output _ => simp [protocolCostOn]
  | alice send p₀ p₁ ih₀ ih₁ =>
    simp only [protocolCostOn, Protocol.depth_alice]
    cases send x <;> simp only [Bool.cond_false, Bool.cond_true] <;> omega
  | bob send p₀ p₁ ih₀ ih₁ =>
    simp only [protocolCostOn, Protocol.depth_bob]
    cases send y <;> simp only [Bool.cond_false, Bool.cond_true] <;> omega

/-- Per-input cost of `Protocol.swapPlayers`. -/
@[simp] theorem protocolCostOn_swapPlayers {X Y Z : Type*} (p : Protocol X Y Z) (y : Y) (x : X) :
    protocolCostOn p.swapPlayers y x = protocolCostOn p x y := by
  induction p with
  | output _ => rfl
  | alice send p₀ p₁ ih₀ ih₁ | bob send p₀ p₁ ih₀ ih₁ =>
    simp [Protocol.swapPlayers, protocolCostOn, ih₀, ih₁]

/-! ### Bit-string encoding of a compressed signed character sum (Step 4) -/

/-- Pack `m` compressed `k`-bit character vectors and `m` sign bits into `m * (k + 1)` bits. -/
def encodeCompressed (m k : ℕ) :
    ((Fin m → BitString k) × (Fin m → Bool)) ≃ BitString (m * (k + 1)) where
  toFun p idx :=
    let qr := finProdFinEquiv.symm idx
    if h : qr.2.val < k then p.1 qr.1 ⟨qr.2.val, h⟩ else p.2 qr.1
  invFun bits :=
    (fun j r ↦ bits (finProdFinEquiv (j, ⟨r.val, by omega⟩)),
      fun j ↦ bits (finProdFinEquiv (j, ⟨k, by omega⟩)))
  left_inv p := by
    ext j r
    · simp [r.isLt]
    · simp
  right_inv bits := by
    funext idx
    dsimp only
    generalize hqr : finProdFinEquiv.symm idx = qr
    split_ifs with h
    · have hfin : (⟨qr.2.val, by omega⟩ : Fin (k + 1)) = qr.2 := Fin.ext rfl
      rw [hfin, Prod.mk.eta, ← hqr, Equiv.apply_symm_apply]
    · have hfin : (⟨k, by omega⟩ : Fin (k + 1)) = qr.2 :=
        Fin.ext (show k = qr.2.val by have := qr.2.isLt; omega)
      rw [hfin, Prod.mk.eta, ← hqr, Equiv.apply_symm_apply]

/-- Lift a `min m n`-bit vector to a subset of `Fin n` supported on the first `min m n`
coordinates. -/
def liftPrefixSet (n m : ℕ) (v : BitString (min m n)) : Finset (Fin n) :=
  univ.filter fun i : Fin n ↦ if h : i.val < min m n then v ⟨i.val, h⟩ = true else False

/-- Reconstruct the Boolean function `signRound (∑_j (-1)^{a_j} χ_{S_j})` from an encoded
message of `m * (min m n + 1)` bits. -/
noncomputable def reconstructSignFunc (n m : ℕ)
    (msg : BitString (m * (min m n + 1))) : BooleanFunction n :=
  let pa := (encodeCompressed m (min m n)).symm msg
  signRound fun x ↦ ∑ j : Fin m, signVal (pa.2 j) * chi ℝ (liftPrefixSet n m (pa.1 j)) x

/-- Project a subset of `Fin n` onto its first `min m n` bits. -/
def restrictPrefixBits (n m : ℕ) (S : Finset (Fin n)) : BitString (min m n) :=
  fun r ↦ decide (⟨r.val, lt_of_lt_of_le r.isLt (min_le_right m n)⟩ ∈ S)

/-- If `S` is supported on the first `min m n` coordinates, `liftPrefixSet` inverts
`restrictPrefixBits`. -/
theorem liftPrefixSet_restrictPrefixBits {n m : ℕ} {S : Finset (Fin n)}
    (hS : ∀ i : Fin n, min m n ≤ i.val → i ∉ S) :
    liftPrefixSet n m (restrictPrefixBits n m S) = S := by
  ext i
  rw [liftPrefixSet, mem_filter]
  simp only [mem_univ, true_and, restrictPrefixBits]
  by_cases h : i.val < min m n
  · simp only [h, ↓reduceDIte, decide_eq_true_eq]
  · simp only [h, ↓reduceDIte, false_iff]
    exact hS i (not_lt.mp h)

/-- Existence of a `m * (min m n + 1)`-bit message whose reconstruction is linearly isomorphic to a
`δ`-close approximant of `f`, whenever `‖f‖_{1, 1/3} ≤ T` and `m = havivRegevSampleCount T (2/3) δ`.
-/
theorem exists_compressed_approx_msg {n : ℕ} (f : BooleanFunction n) {δ T : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hT : approxSpectralNorm (1 / 3) (fun x ↦ signVal (f x)) ≤ T) :
    let m := havivRegevSampleCount T (2 / 3) δ
    ∃ msg : BitString (m * (min m n + 1)), linearDist (reconstructSignFunc n m msg) f ≤ δ := by
  dsimp only
  set m := havivRegevSampleCount T (2 / 3) δ with hm_def
  have h23 : (1 : ℝ) - 1 / 3 = 2 / 3 := by norm_num
  have hbs := bs_approx_spectral_of_le f (α := 1 / 3) (δ := δ) (T := T)
    (by norm_num) (by norm_num) hδ0 hδ1 hT
  rw [h23] at hbs
  obtain ⟨S, a, hdist⟩ := hbs
  obtain ⟨M, hM⟩ := exists_gl_compress_characters S
  let msg : BitString (m * (min m n + 1)) :=
    encodeCompressed m (min m n) (fun j ↦ restrictPrefixBits n m (dualAct M (S j)), a)
  refine ⟨msg, ?_⟩
  have hrec : reconstructSignFunc n m msg =
      linearTransform (signRound fun x ↦ ∑ j : Fin m, signVal (a j) * chi ℝ (S j) x) M := by
    rw [linearTransform_signRound_sum_chi]
    unfold reconstructSignFunc
    simp only [msg, Equiv.symm_apply_apply]
    congr 1
    funext x
    refine sum_congr rfl fun j _ ↦ ?_
    rw [liftPrefixSet_restrictPrefixBits (hM j)]
  rw [hrec, linearDist_linearTransform_left, linearDist_comm]
  exact (linearDist_le_fracHammingDist _ _).trans hdist

/-- Choice function selecting a valid compressed message for Alice when `‖f‖_{1, 1/3} ≤ T`. -/
private noncomputable def aliceCompressedMsg (n : ℕ) (δ T : ℝ) (f : BooleanFunction n) :
    BitString (havivRegevSampleCount T (2 / 3) δ *
      (min (havivRegevSampleCount T (2 / 3) δ) n + 1)) :=
  by
    classical
    exact if h : 0 < δ ∧ δ ≤ 1 / 2 ∧ approxSpectralNorm (1 / 3) (fun x ↦ signVal (f x)) ≤ T
      then (exists_compressed_approx_msg f h.1 h.2.1 h.2.2).choose
      else fun _ ↦ false

/-- Spec of `aliceCompressedMsg` when hypotheses hold. -/
private theorem linearDist_reconstruct_aliceCompressedMsg {n : ℕ} (f : BooleanFunction n)
    {δ T : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hT : approxSpectralNorm (1 / 3) (fun x ↦ signVal (f x)) ≤ T) :
    let m := havivRegevSampleCount T (2 / 3) δ
    linearDist (reconstructSignFunc n m (aliceCompressedMsg n δ T f)) f ≤ δ := by
  dsimp only
  unfold aliceCompressedMsg
  have hcond : 0 < δ ∧ δ ≤ 1 / 2 ∧ approxSpectralNorm (1 / 3) (fun x ↦ signVal (f x)) ≤ T :=
    ⟨hδ0, hδ1, hT⟩
  simp only [hcond]
  exact (exists_compressed_approx_msg f hδ0 hδ1 hT).choose_spec

/-! ### Helper algebraic bound: `m * (m + 1) + O(1) ≤ C * T⁴ * log²(1/ω)` -/

/-- For `T ≥ 2/3` and `ω ∈ (0, 1/2]`, the sample count `m = havivRegevSampleCount T (2/3) (ω/4)`
satisfies `m ≤ 54 · T² · log(1/ω)`. -/
private theorem sampleCount_one_third_le {T ω : ℝ} (hT : 2 / 3 ≤ T)
    (hω0 : 0 < ω) (hω1 : ω ≤ 1 / 2) :
    (havivRegevSampleCount T (2 / 3) (ω / 4) : ℝ) ≤ 54 * T ^ 2 * Real.log (1 / ω) := by
  have h1 : (havivRegevSampleCount T (1 - 1 / 3) (ω / 4) : ℝ) ≤
      8 * (T ^ 2 / (1 - 1 / 3) ^ 2 * Real.log (1 / (ω / 4))) :=
    havivRegevSampleCount_le_eight_mul (by norm_num) (by linarith) (by linarith) (by linarith)
  rw [show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num] at h1
  have hlog2_le : Real.log 2 ≤ Real.log (1 / ω) :=
    Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hω0]; linarith)
  have hlog4 : Real.log (1 / (ω / 4)) ≤ 3 * Real.log (1 / ω) := by
    have h4 : (1 / (ω / 4) : ℝ) = 2 * (2 * (1 / ω)) := by ring
    rw [h4, Real.log_mul (by norm_num) (by positivity), Real.log_mul (by norm_num) (by positivity)]
    linarith
  have hT2 : 0 ≤ T ^ 2 := sq_nonneg T
  calc (havivRegevSampleCount T (2 / 3) (ω / 4) : ℝ)
      ≤ 8 * (T ^ 2 / (2 / 3) ^ 2 * Real.log (1 / (ω / 4))) := h1
    _ = 18 * T ^ 2 * Real.log (1 / (ω / 4)) := by ring
    _ ≤ 18 * T ^ 2 * (3 * Real.log (1 / ω)) := by gcongr
    _ = 54 * T ^ 2 * Real.log (1 / ω) := by ring

/-- Quadratic communication cost bound: `m * (m + 1) + 2 ≤ 3500 · T⁴ · log²(1/ω)`. -/
private theorem quad_cost_le {T ω : ℝ} (hT : 2 / 3 ≤ T) (hω0 : 0 < ω) (hω1 : ω ≤ 1 / 2) :
    let m := havivRegevSampleCount T (2 / 3) (ω / 4)
    ((m * (m + 1) + 2 : ℕ) : ℝ) ≤ 3500 * T ^ 4 * (Real.log (1 / ω)) ^ 2 := by
  dsimp only
  set m := havivRegevSampleCount T (2 / 3) (ω / 4)
  have hm : (m : ℝ) ≤ 54 * T ^ 2 * Real.log (1 / ω) := sampleCount_one_third_le hT hω0 hω1
  have hlog_ge : (1 / 2 : ℝ) ≤ Real.log (1 / ω) :=
    half_le_log_two.trans (Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hω0]; linarith))
  have hA_ge : (2 / 9 : ℝ) ≤ T ^ 2 * Real.log (1 / ω) := by nlinarith
  set A := T ^ 2 * Real.log (1 / ω)
  have hA_nn : 0 ≤ A := by linarith
  have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hcast : ((m * (m + 1) + 2 : ℕ) : ℝ) = (m : ℝ) ^ 2 + (m : ℝ) + 2 := by push_cast; ring
  rw [hcast]
  have hsq : (m : ℝ) ^ 2 ≤ (54 * A) ^ 2 := by nlinarith
  have hA2 : (2 / 9 : ℝ) * A ≤ A ^ 2 := by nlinarith
  have h1 : (1 : ℝ) ≤ (81 / 4 : ℝ) * A ^ 2 := by nlinarith
  have hA_le : A ≤ (9 / 2 : ℝ) * A ^ 2 := by nlinarith
  have hA_eq : 3500 * T ^ 4 * (Real.log (1 / ω)) ^ 2 = 3500 * A ^ 2 := by ring
  rw [hA_eq]
  nlinarith

/-! ### Theorem `theorem: communication protocol` -/

/-- Promise relation for tolerant linear isomorphism testing with approximate spectral norm bound
`min(‖f‖_{1,1/3}, ‖g‖_{1,1/3}) ≤ t`. -/
def LinearIsoTestingRel (n : ℕ) (t ε ω : ℝ) (f g : BooleanFunction n) (b : Bool) : Prop :=
  min (approxSpectralNorm (1 / 3) (fun x ↦ signVal (f x)))
      (approxSpectralNorm (1 / 3) (fun x ↦ signVal (g x))) ≤ t →
    (linearDist f g ≤ ε → b = true) ∧ (ε + ω ≤ linearDist f g → b = false)

/-- One-sided protocol when Alice holds a function of `1/3`-approximate spectral norm `≤ T`:
Alice sends her compressed `m`-character approximant, and Bob compares `δ_L(F, g) ≤ ε + ω/4`
(Steps 2–5 of Algorithm 1). -/
private noncomputable def aliceLinearTestProtocol (n : ℕ) (T ε ω : ℝ) :
    Protocol (BooleanFunction n) (BooleanFunction n) Bool :=
  let m := havivRegevSampleCount T (2 / 3) (ω / 4)
  Protocol.aliceSend (m * (min m n + 1)) (aliceCompressedMsg n (ω / 4) T) fun msg ↦
    Protocol.bob (fun g ↦
      by classical exact decide (linearDist (reconstructSignFunc n m msg) g ≤ ε + ω / 4))
      (Protocol.output false) (Protocol.output true)

/-- Depth bound of `aliceLinearTestProtocol`. -/
private theorem depth_aliceLinearTestProtocol_le (n : ℕ) (T ε ω : ℝ) :
    let m := havivRegevSampleCount T (2 / 3) (ω / 4)
    (aliceLinearTestProtocol n T ε ω).depth ≤ m * (m + 1) + 1 := by
  dsimp only
  set m := havivRegevSampleCount T (2 / 3) (ω / 4)
  have h1 : (aliceLinearTestProtocol n T ε ω).depth ≤ m * (min m n + 1) + 1 :=
    Protocol.depth_aliceSend_le fun _ ↦ by simp
  have hmin : min m n ≤ m := min_le_left m n
  have hmul : m * (min m n + 1) ≤ m * (m + 1) := Nat.mul_le_mul_left m (Nat.add_le_add_right hmin 1)
  omega

/-- Correctness of `aliceLinearTestProtocol` when `‖f‖_{1, 1/3} ≤ T`. -/
private theorem run_aliceLinearTestProtocol_correct {n : ℕ} {T ε ω : ℝ}
    (hω0 : 0 < ω) (hω1 : ω ≤ 1 / 2) {f g : BooleanFunction n}
    (hf : approxSpectralNorm (1 / 3) (fun x ↦ signVal (f x)) ≤ T) :
    (linearDist f g ≤ ε → (aliceLinearTestProtocol n T ε ω).run f g = true) ∧
    (ε + ω ≤ linearDist f g → (aliceLinearTestProtocol n T ε ω).run f g = false) := by
  classical
  set m := havivRegevSampleCount T (2 / 3) (ω / 4)
  set F := reconstructSignFunc n m (aliceCompressedMsg n (ω / 4) T f)
  have hFf : linearDist F f ≤ ω / 4 :=
    linearDist_reconstruct_aliceCompressedMsg f (by linarith) (by linarith) hf
  have hrun : (aliceLinearTestProtocol n T ε ω).run f g = decide (linearDist F g ≤ ε + ω / 4) := by
    simp only [aliceLinearTestProtocol, Protocol.run_aliceSend, Protocol.run_bob,
      Protocol.run_output]
    cases h : decide (linearDist F g ≤ ε + ω / 4) <;> rfl
  rw [hrun]
  constructor
  · intro hclose
    have hle : linearDist F g ≤ ε + ω / 4 := by
      have htri := linearDist_triangle F f g
      linarith
    simp [hle]
  · intro hfar
    have hgt : ε + ω / 4 < linearDist F g := by
      have htri := linearDist_triangle f F g
      rw [linearDist_comm f F] at htri
      linarith
    simp [not_le.mpr hgt]

/-- Symmetrize a one-sided protocol (valid when Alice's `1/3`-approximate spectral norm is at most
`max t (2/3)`) into a two-sided protocol valid whenever `min(‖f‖_{1,1/3}, ‖g‖_{1,1/3}) ≤ t`, adding
exactly `1` bit to the communication depth. -/
private theorem symmetrize_one_sided_protocol {n : ℕ} {O : Type*} {t : ℝ}
    {R : BooleanFunction n → BooleanFunction n → O → Prop}
    (pAlice : Protocol (BooleanFunction n) (BooleanFunction n) O)
    (hAlice : ∀ f g, approxSpectralNorm (1 / 3) (fun x ↦ signVal (f x)) ≤ max t (2 / 3) →
      R f g (pAlice.run f g))
    (hSymm : ∀ f g o, R g f o → R f g o) :
    ∃ p : Protocol (BooleanFunction n) (BooleanFunction n) O,
      (∀ f g, min (approxSpectralNorm (1 / 3) (fun x ↦ signVal (f x)))
          (approxSpectralNorm (1 / 3) (fun x ↦ signVal (g x))) ≤ t → R f g (p.run f g)) ∧
      p.depth = pAlice.depth + 1 := by
  classical
  set T := max t (2 / 3)
  let p : Protocol (BooleanFunction n) (BooleanFunction n) O :=
    Protocol.alice (fun f ↦ decide (approxSpectralNorm (1 / 3) (fun x ↦ signVal (f x)) ≤ T))
      pAlice.swapPlayers pAlice
  refine ⟨p, fun f g hmin ↦ ?_, by simp [p, Protocol.depth_alice, Protocol.depth_swapPlayers]⟩
  have hminT : min (approxSpectralNorm (1 / 3) (fun x ↦ signVal (f x)))
      (approxSpectralNorm (1 / 3) (fun x ↦ signVal (g x))) ≤ T :=
    hmin.trans (le_max_left t (2 / 3))
  simp only [p, Protocol.run_alice]
  by_cases hf : approxSpectralNorm (1 / 3) (fun x ↦ signVal (f x)) ≤ T
  · simp only [hf, decide_true, Bool.cond_true]
    exact hAlice f g hf
  · simp only [hf, decide_false, Bool.cond_false, Protocol.run_swapPlayers]
    exact hSymm f g _ (hAlice g f ((min_le_iff.mp hminT).resolve_left hf))

/-- Theorem `theorem: communication protocol` (`main.tex:208-211`): for any `n : ℕ`, `t : ℝ`,
`ε > 0`, and `ω ∈ (0, 1/2]`, the deterministic two-party communication complexity of deciding
whether `δ_L(f, g) ≤ ε` or `δ_L(f, g) ≥ ε + ω` for functions with
`min(‖f‖_{1,1/3}, ‖g‖_{1,1/3}) ≤ t` is at most `3500 · (max t (2/3))⁴ · log²(1/ω)` (hence
`O(t⁴ log²(1/ω))` for all `t ≥ 2/3`, noting `‖f‖_{1,1/3} ≥ 2/3` holds for every Boolean `f`). -/
theorem communication_linear_isomorphism_testing {n : ℕ} {t ε ω : ℝ}
    (hω0 : 0 < ω) (hω1 : ω ≤ 1 / 2) :
    ∃ p : Protocol (BooleanFunction n) (BooleanFunction n) Bool,
      p.Solves (LinearIsoTestingRel n t ε ω) Set.univ Set.univ ∧
      (p.depth : ℝ) ≤ 3500 * (max t (2 / 3)) ^ 4 * (Real.log (1 / ω)) ^ 2 := by
  set T := max t (2 / 3)
  obtain ⟨p, hcorr, hdp⟩ := symmetrize_one_sided_protocol (t := t)
    (R := fun f g b ↦ (linearDist f g ≤ ε → b = true) ∧ (ε + ω ≤ linearDist f g → b = false))
    (aliceLinearTestProtocol n T ε ω)
    (fun _ _ hf ↦ run_aliceLinearTestProtocol_correct hω0 hω1 hf)
    (fun f g _ h ↦ by rwa [linearDist_comm g f] at h)
  refine ⟨p, fun f _ g _ hmin ↦ hcorr f g hmin, ?_⟩
  have hA := depth_aliceLinearTestProtocol_le n T ε ω
  have hdepth : p.depth ≤ havivRegevSampleCount T (2 / 3) (ω / 4) *
      (havivRegevSampleCount T (2 / 3) (ω / 4) + 1) + 2 := by omega
  exact (Nat.cast_le.mpr hdepth).trans (quad_cost_le (le_max_right t (2 / 3)) hω0 hω1)

/-- `Protocol.ecomplexity` corollary of Theorem `theorem: communication protocol`. -/
theorem ecomplexity_linear_isomorphism_testing_le {n : ℕ} {t ε ω : ℝ}
    (ht : 2 / 3 ≤ t) (hω0 : 0 < ω) (hω1 : ω ≤ 1 / 2) :
    ∃ d : ℕ, (d : ℝ) ≤ 3500 * t ^ 4 * (Real.log (1 / ω)) ^ 2 ∧
      Protocol.ecomplexity (LinearIsoTestingRel n t ε ω) Set.univ Set.univ ≤ d := by
  obtain ⟨p, hsol, hdepth⟩ := communication_linear_isomorphism_testing (n := n) (t := t) (ε := ε)
    hω0 hω1
  rw [max_eq_left ht] at hdepth
  exact ⟨p.depth, hdepth, Protocol.ecomplexity_le_depth hsol⟩

/-! ### Universal parameter-free Algorithm 1 with Step-1 alternating comparison -/

/-- Recursive doubling comparison (Step 1 of Algorithm 1): starting at scale `2^k` and stopping
by `2^(k + fuel)`, Alice and Bob alternatively send 1 bit indicating whether their `1/3`-approximate
spectral norm is at most `2^k`; the first player to answer `true` runs Steps 2–5 at scale `2^k`. -/
private noncomputable def doublingLinearTestProtocol (n : ℕ) (ε ω : ℝ) :
    ℕ → ℕ → Protocol (BooleanFunction n) (BooleanFunction n) Bool
  | 0, k => aliceLinearTestProtocol n ((2 : ℝ) ^ k) ε ω
  | fuel + 1, k =>
    let T : ℝ := (2 : ℝ) ^ k
    Protocol.alice (fun f ↦ by classical exact decide (approxSpectralNorm (1 / 3)
        (fun x ↦ signVal (f x)) ≤ T))
      (Protocol.bob (fun g ↦ by classical exact decide (approxSpectralNorm (1 / 3)
          (fun x ↦ signVal (g x)) ≤ T))
        (doublingLinearTestProtocol n ε ω fuel (k + 1))
        (aliceLinearTestProtocol n T ε ω).swapPlayers)
      (aliceLinearTestProtocol n T ε ω)

/-- Every Boolean function on `n` bits has `1/3`-approximate spectral norm at most `2^n`. -/
private theorem approxSpectralNorm_bool_le_two_pow {n : ℕ} (f : BooleanFunction n) :
    approxSpectralNorm (1 / 3) (fun x ↦ signVal (f x)) ≤ (2 : ℝ) ^ n := by
  refine (approxSpectralNorm_le_spectralNorm (by norm_num) _).trans ?_
  rw [spectralNorm_eq_sum]
  calc ∑ S : Finset (Fin n), |fourierCoeff (fun x ↦ signVal (f x)) S|
      ≤ ∑ _S : Finset (Fin n), (1 : ℝ) :=
        sum_le_sum fun S _ ↦ abs_fourierCoeff_signVal_le_one f S
    _ = (2 : ℝ) ^ n := by simp [Fintype.card_finset]

/-- Stronger induction helper for `doublingLinearTestProtocol`: requires `‖f‖_{1,1/3} ≤ 2^(k+fuel)`
so the base case `fuel = 0` has `‖f‖_{1,1/3} ≤ 2^k`. -/
private theorem doublingLinearTestProtocol_spec_aux {n : ℕ} {ε ω : ℝ}
    (hω0 : 0 < ω) (hω1 : ω ≤ 1 / 2) :
    ∀ (fuel k : ℕ) (f g : BooleanFunction n),
      approxSpectralNorm (1 / 3) (fun x ↦ signVal (f x)) ≤ (2 : ℝ) ^ (k + fuel) →
      ((linearDist f g ≤ ε →
          (doublingLinearTestProtocol n ε ω fuel k).run f g = true) ∧
        (ε + ω ≤ linearDist f g →
          (doublingLinearTestProtocol n ε ω fuel k).run f g = false)) ∧
      ∃ r : ℕ, k ≤ r ∧ r ≤ k + fuel ∧
        (r = k ∨ (2 : ℝ) ^ (r - 1) <
          min (approxSpectralNorm (1 / 3) (fun x ↦ signVal (f x)))
              (approxSpectralNorm (1 / 3) (fun x ↦ signVal (g x)))) ∧
        protocolCostOn (doublingLinearTestProtocol n ε ω fuel k) f g ≤
          2 * (r - k + 1) +
            (havivRegevSampleCount ((2 : ℝ) ^ r) (2 / 3) (ω / 4) *
              (havivRegevSampleCount ((2 : ℝ) ^ r) (2 / 3) (ω / 4) + 1) + 1) := by
  classical
  intro fuel
  induction fuel with
  | zero =>
    intro k f g hf
    simp only [Nat.add_zero] at hf
    refine ⟨run_aliceLinearTestProtocol_correct hω0 hω1 hf, k, le_rfl, le_rfl, Or.inl rfl, ?_⟩
    have hcost := (protocolCostOn_le_depth (aliceLinearTestProtocol n ((2 : ℝ) ^ k) ε ω) f g).trans
      (depth_aliceLinearTestProtocol_le n ((2 : ℝ) ^ k) ε ω)
    dsimp only [doublingLinearTestProtocol]
    omega
  | succ fuel ih =>
    intro k f g hf
    by_cases hfT : approxSpectralNorm (1 / 3) (fun x ↦ signVal (f x)) ≤ (2 : ℝ) ^ k
    · refine ⟨?_, k, le_rfl, by omega, Or.inl rfl, ?_⟩
      · simp only [doublingLinearTestProtocol, Protocol.run_alice, decide_eq_true hfT,
          Bool.cond_true]
        exact run_aliceLinearTestProtocol_correct hω0 hω1 hfT
      · simp only [doublingLinearTestProtocol, protocolCostOn, decide_eq_true hfT, Bool.cond_true]
        have hcost :=
          (protocolCostOn_le_depth (aliceLinearTestProtocol n ((2 : ℝ) ^ k) ε ω) f g).trans
            (depth_aliceLinearTestProtocol_le n ((2 : ℝ) ^ k) ε ω)
        omega
    · by_cases hgT : approxSpectralNorm (1 / 3) (fun x ↦ signVal (g x)) ≤ (2 : ℝ) ^ k
      · refine ⟨?_, k, le_rfl, by omega, Or.inl rfl, ?_⟩
        · simp only [doublingLinearTestProtocol, Protocol.run_alice, decide_eq_false hfT,
            Bool.cond_false, Protocol.run_bob, decide_eq_true hgT, Bool.cond_true,
            Protocol.run_swapPlayers]
          have hcorr := run_aliceLinearTestProtocol_correct (ε := ε) hω0 hω1 hgT (g := f)
          rwa [linearDist_comm g f] at hcorr
        · simp only [doublingLinearTestProtocol, protocolCostOn, decide_eq_false hfT,
            Bool.cond_false, decide_eq_true hgT, Bool.cond_true, protocolCostOn_swapPlayers]
          have hcost :=
            (protocolCostOn_le_depth (aliceLinearTestProtocol n ((2 : ℝ) ^ k) ε ω) g f).trans
              (depth_aliceLinearTestProtocol_le n ((2 : ℝ) ^ k) ε ω)
          omega
      · have hkf : k + 1 + fuel = k + (fuel + 1) := by omega
        obtain ⟨hcorr, r, hkr, hrle, hrprop, hcost⟩ := ih (k + 1) f g (by rwa [hkf])
        refine ⟨?_, r, by omega, by omega, ?_, ?_⟩
        · simp only [doublingLinearTestProtocol, Protocol.run_alice, decide_eq_false hfT,
            Bool.cond_false, Protocol.run_bob, decide_eq_false hgT]
          exact hcorr
        · rcases hrprop with rfl | hgt
          · right
            have h1 : (2 : ℝ) ^ k < approxSpectralNorm (1 / 3) (fun x ↦ signVal (f x)) :=
              not_le.mp hfT
            have h2 : (2 : ℝ) ^ k < approxSpectralNorm (1 / 3) (fun x ↦ signVal (g x)) :=
              not_le.mp hgT
            simpa using lt_min h1 h2
          · exact Or.inr hgt
        · simp only [doublingLinearTestProtocol, protocolCostOn, decide_eq_false hfT,
            Bool.cond_false, decide_eq_false hgT]
          omega

/-- Universal parameter-free Algorithm 1 (`algo: communication protocol`): a single deterministic
protocol (independent of `t`) decides `δ_L(f, g) ≤ ε` vs `δ_L(f, g) ≥ ε + ω` for all Boolean
functions `f, g : 𝔽₂ⁿ → {-1, 1}`, exchanging at most `O(t⁴ log²(1/ω))` bits on input `(f, g)`
where `t = min(‖f‖_{1,1/3}, ‖g‖_{1,1/3})`. -/
theorem communication_linear_isomorphism_universal (n : ℕ) {ε ω : ℝ}
    (hω0 : 0 < ω) (hω1 : ω ≤ 1 / 2) :
    ∃ p : Protocol (BooleanFunction n) (BooleanFunction n) Bool,
      (∀ f g : BooleanFunction n,
        (linearDist f g ≤ ε → p.run f g = true) ∧
        (ε + ω ≤ linearDist f g → p.run f g = false)) ∧
      (∀ f g : BooleanFunction n,
        let t := min (approxSpectralNorm (1 / 3) (fun x ↦ signVal (f x)))
                     (approxSpectralNorm (1 / 3) (fun x ↦ signVal (g x)))
        (protocolCostOn p f g : ℝ) ≤ 300000 * t ^ 4 * (Real.log (1 / ω)) ^ 2) := by
  refine ⟨doublingLinearTestProtocol n ε ω n 0, ?_, ?_⟩
  · intro f g
    have hf : approxSpectralNorm (1 / 3) (fun x ↦ signVal (f x)) ≤ (2 : ℝ) ^ (0 + n) := by
      simpa using approxSpectralNorm_bool_le_two_pow f
    exact (doublingLinearTestProtocol_spec_aux hω0 hω1 n 0 f g hf).1
  · intro f g
    dsimp only
    set t := min (approxSpectralNorm (1 / 3) (fun x ↦ signVal (f x)))
                 (approxSpectralNorm (1 / 3) (fun x ↦ signVal (g x)))
    have ht_ge : (2 / 3 : ℝ) ≤ t :=
      le_min (by linarith [one_sub_le_approxSpectralNorm_bool (α := 1 / 3) (by norm_num) f])
        (by linarith [one_sub_le_approxSpectralNorm_bool (α := 1 / 3) (by norm_num) g])
    have hf : approxSpectralNorm (1 / 3) (fun x ↦ signVal (f x)) ≤ (2 : ℝ) ^ (0 + n) := by
      simpa using approxSpectralNorm_bool_le_two_pow f
    obtain ⟨-, r, -, -, hrprop, hcost⟩ :=
      doublingLinearTestProtocol_spec_aux (ε := ε) hω0 hω1 n 0 f g hf
    have hpow_le : (2 : ℝ) ^ r ≤ 2 * max t 1 := by
      rcases hrprop with rfl | hgt
      · simp only [pow_zero]
        have : (1 : ℝ) ≤ max t 1 := le_max_right t 1
        linarith
      · by_cases hr0 : r = 0
        · subst hr0
          simp only [pow_zero]
          linarith [le_max_right t 1]
        · have hr_pos : 1 ≤ r := by omega
          have hpow : (2 : ℝ) ^ r = 2 * (2 : ℝ) ^ (r - 1) := by
            rw [← pow_succ', Nat.sub_add_cancel hr_pos]
          have ht_le : t ≤ max t 1 := le_max_left t 1
          linarith
    have hT_le : (2 : ℝ) ^ r ≤ 3 * t := by
      have hmax : max t 1 ≤ 3 / 2 * t := max_le (by linarith) (by linarith)
      linarith
    have h2r_ge : (2 / 3 : ℝ) ≤ (2 : ℝ) ^ r := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ r := one_le_pow₀ (by norm_num)
      linarith
    have hr_le_pow : (r : ℝ) ≤ (2 : ℝ) ^ r := by
      exact_mod_cast Nat.le_of_lt (Nat.lt_two_pow_self (n := r))
    have hquad := quad_cost_le h2r_ge hω0 hω1
    have hlog_ge : (1 / 2 : ℝ) ≤ Real.log (1 / ω) :=
      half_le_log_two.trans (Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hω0]; linarith))
    have hstep1 : ((2 * (r + 1) : ℕ) : ℝ) ≤ 100 * ((2 : ℝ) ^ r) ^ 4 * (Real.log (1 / ω)) ^ 2 := by
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ r := one_le_pow₀ (by norm_num)
      have h14 : (1 : ℝ) ≤ ((2 : ℝ) ^ r) ^ 4 := one_le_pow₀ h1
      have hr4 : (r : ℝ) ≤ ((2 : ℝ) ^ r) ^ 4 := by
        calc (r : ℝ) ≤ (2 : ℝ) ^ r := hr_le_pow
          _ = (2 : ℝ) ^ r * 1 ^ 3 := by ring
          _ ≤ (2 : ℝ) ^ r * ((2 : ℝ) ^ r) ^ 3 := by gcongr
          _ = ((2 : ℝ) ^ r) ^ 4 := by ring
      have hlog2 : (1 / 4 : ℝ) ≤ (Real.log (1 / ω)) ^ 2 := by nlinarith
      push_cast
      nlinarith
    have htotal : (protocolCostOn (doublingLinearTestProtocol n ε ω n 0) f g : ℝ) ≤
        3600 * ((2 : ℝ) ^ r) ^ 4 * (Real.log (1 / ω)) ^ 2 := by
      have hc_nat : protocolCostOn (doublingLinearTestProtocol n ε ω n 0) f g ≤
          2 * (r + 1) +
            (havivRegevSampleCount ((2 : ℝ) ^ r) (2 / 3) (ω / 4) *
              (havivRegevSampleCount ((2 : ℝ) ^ r) (2 / 3) (ω / 4) + 1) + 2) := by
        omega
      have hc : (protocolCostOn (doublingLinearTestProtocol n ε ω n 0) f g : ℝ) ≤
          ((2 * (r + 1) : ℕ) : ℝ) +
          (((havivRegevSampleCount ((2 : ℝ) ^ r) (2 / 3) (ω / 4) *
            (havivRegevSampleCount ((2 : ℝ) ^ r) (2 / 3) (ω / 4) + 1) + 2 : ℕ)) : ℝ) := by
        exact_mod_cast hc_nat
      linarith
    have hpow4 : ((2 : ℝ) ^ r) ^ 4 ≤ (3 * t) ^ 4 :=
      pow_le_pow_left₀ (by positivity) hT_le 4
    have h4 : (3 * t) ^ 4 = 81 * t ^ 4 := by ring
    have hlog2_nn : 0 ≤ (Real.log (1 / ω)) ^ 2 := sq_nonneg _
    have hfinal : 3600 * ((2 : ℝ) ^ r) ^ 4 * (Real.log (1 / ω)) ^ 2 ≤
        300000 * t ^ 4 * (Real.log (1 / ω)) ^ 2 := by
      have h1 : 3600 * ((2 : ℝ) ^ r) ^ 4 ≤ 300000 * t ^ 4 := by
        have ht4 : 0 ≤ t ^ 4 := by positivity
        linarith
      exact mul_le_mul_of_nonneg_right h1 hlog2_nn
    exact htotal.trans hfinal

/-! ### Theorem `theorem:communication-distance-estimation` -/

/-- Additive `ε`-distance-estimation relation for linear isomorphism distance. -/
def LinearDistEstimationRel (n : ℕ) (t ε : ℝ) (f g : BooleanFunction n) (Δ : ℝ) : Prop :=
  min (approxSpectralNorm (1 / 3) (fun x ↦ signVal (f x)))
      (approxSpectralNorm (1 / 3) (fun x ↦ signVal (g x))) ≤ t →
    linearDist f g - ε ≤ Δ ∧ Δ ≤ linearDist f g + ε

/-- One-sided distance estimation protocol when Alice has `‖f‖_{1, 1/3} ≤ T`: Alice sends her
compressed approximant `F` with `δ_L(F, f) ≤ ε / 2`, and Bob sends back `⌊δ_L(F, g) · (2/ε)⌋`
in `⌈log₂(⌈2/ε⌉ + 1)⌉` bits, outputting the quantized estimate `Δ`. -/
private noncomputable def aliceDistEstProtocol (n : ℕ) (T ε : ℝ) :
    Protocol (BooleanFunction n) (BooleanFunction n) ℝ :=
  let m := havivRegevSampleCount T (2 / 3) (ε / 2)
  let K := Nat.ceil (2 / ε) + 1
  let bLen := Nat.clog 2 K
  Protocol.aliceSend (m * (min m n + 1)) (aliceCompressedMsg n (ε / 2) T) fun msg ↦
    Protocol.bobSend bLen (fun g ↦
      let d := linearDist (reconstructSignFunc n m msg) g
      let idx := min (Nat.floor (d * (2 / ε))) (K - 1)
      BitString.indexBits (⟨idx, by omega⟩ : Fin K))
      fun bits ↦ Protocol.output (((BitString.equivFin bLen bits : ℕ) : ℝ) * (ε / 2))

/-- Depth bound of `aliceDistEstProtocol`. -/
private theorem depth_aliceDistEstProtocol_le (n : ℕ) (T ε : ℝ) :
    let m := havivRegevSampleCount T (2 / 3) (ε / 2)
    (aliceDistEstProtocol n T ε).depth ≤ m * (m + 1) + Nat.clog 2 (Nat.ceil (2 / ε) + 1) := by
  dsimp only
  set m := havivRegevSampleCount T (2 / 3) (ε / 2)
  set bLen := Nat.clog 2 (Nat.ceil (2 / ε) + 1)
  have h1 : (aliceDistEstProtocol n T ε).depth ≤ m * (min m n + 1) + (bLen + 0) :=
    Protocol.depth_aliceSend_le fun _ ↦ Protocol.depth_bobSend_le fun _ ↦ by simp
  have hmul : m * (min m n + 1) ≤ m * (m + 1) :=
    Nat.mul_le_mul_left m (Nat.add_le_add_right (min_le_left m n) 1)
  omega

/-- Correctness of `aliceDistEstProtocol` when `‖f‖_{1, 1/3} ≤ T` and `ε ∈ (0, 1/2]`. -/
private theorem run_aliceDistEstProtocol_correct {n : ℕ} {T ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) {f g : BooleanFunction n}
    (hf : approxSpectralNorm (1 / 3) (fun x ↦ signVal (f x)) ≤ T) :
    let Δ := (aliceDistEstProtocol n T ε).run f g
    linearDist f g - ε ≤ Δ ∧ Δ ≤ linearDist f g + ε := by
  dsimp only
  set m := havivRegevSampleCount T (2 / 3) (ε / 2)
  set K := Nat.ceil (2 / ε) + 1
  set bLen := Nat.clog 2 K
  set F := reconstructSignFunc n m (aliceCompressedMsg n (ε / 2) T f)
  set d := linearDist F g
  have hFf : linearDist F f ≤ ε / 2 :=
    linearDist_reconstruct_aliceCompressedMsg f (by linarith) (by linarith) hf
  have hd_nn : 0 ≤ d := linearDist_nonneg F g
  have hd_le1 : d ≤ 1 := linearDist_le_one F g
  have hfloor_le : Nat.floor (d * (2 / ε)) ≤ K - 1 := by
    have hmul : d * (2 / ε) ≤ 2 / ε := by nlinarith [div_pos (two_pos (α := ℝ)) hε0]
    have hle_ceil : d * (2 / ε) ≤ (Nat.ceil (2 / ε) : ℝ) := hmul.trans (Nat.le_ceil _)
    have hfl : Nat.floor (d * (2 / ε)) ≤ Nat.ceil (2 / ε) := Nat.floor_le_of_le hle_ceil
    omega
  have hmin_eq : min (Nat.floor (d * (2 / ε))) (K - 1) = Nat.floor (d * (2 / ε)) :=
    min_eq_left hfloor_le
  have hrun : (aliceDistEstProtocol n T ε).run f g = (Nat.floor (d * (2 / ε)) : ℝ) * (ε / 2) := by
    simp only [aliceDistEstProtocol, Protocol.run_aliceSend, Protocol.run_bobSend,
      Protocol.run_output]
    congr 1
    have hbits : (BitString.equivFin bLen
        (BitString.indexBits (⟨min (Nat.floor (d * (2 / ε))) (K - 1), by omega⟩ : Fin K)) : ℕ) =
        Nat.floor (d * (2 / ε)) := by
      simp [bLen, BitString.indexBits, hmin_eq]
    exact_mod_cast hbits
  rw [hrun]
  have hfl_le : (Nat.floor (d * (2 / ε)) : ℝ) ≤ d * (2 / ε) := Nat.floor_le (by positivity)
  have hfl_gt : d * (2 / ε) - 1 < (Nat.floor (d * (2 / ε)) : ℝ) := by
    linarith [Nat.lt_floor_add_one (d * (2 / ε))]
  have hΔ_le : (Nat.floor (d * (2 / ε)) : ℝ) * (ε / 2) ≤ d := by
    calc (Nat.floor (d * (2 / ε)) : ℝ) * (ε / 2)
        ≤ (d * (2 / ε)) * (ε / 2) := mul_le_mul_of_nonneg_right hfl_le (by linarith)
      _ = d := by field_simp [hε0.ne']
  have hΔ_ge : d - ε / 2 ≤ (Nat.floor (d * (2 / ε)) : ℝ) * (ε / 2) := by
    have h := mul_le_mul_of_nonneg_right hfl_gt.le (show (0 : ℝ) ≤ ε / 2 by linarith)
    have hrhs : (d * (2 / ε) - 1) * (ε / 2) = d - ε / 2 := by field_simp [hε0.ne']
    linarith
  have htri1 : linearDist f g ≤ linearDist f F + d := linearDist_triangle f F g
  have htri2 : d ≤ linearDist F f + linearDist f g := linearDist_triangle F f g
  rw [linearDist_comm f F] at htri1
  exact ⟨by linarith, by linarith⟩

/-- Theorem `theorem:communication-distance-estimation` (`main.tex:215-221`): for `ε ∈ (0, 1/2]`,
Alice and Bob can deterministically estimate `δ_L(f, g)` within additive error `±ε` using
`O(t⁴ log²(1/ε))` bits of communication, where `t = min(‖f‖_{1,1/3}, ‖g‖_{1,1/3})`. -/
theorem communication_distance_estimation {n : ℕ} {t ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    ∃ p : Protocol (BooleanFunction n) (BooleanFunction n) ℝ,
      p.Solves (LinearDistEstimationRel n t ε) Set.univ Set.univ ∧
      (p.depth : ℝ) ≤ 2500 * (max t (2 / 3)) ^ 4 * (Real.log (1 / ε)) ^ 2 := by
  set T := max t (2 / 3)
  have hT_ge : 2 / 3 ≤ T := le_max_right t (2 / 3)
  obtain ⟨p, hcorr, hdp⟩ := symmetrize_one_sided_protocol (t := t)
    (R := fun f g Δ ↦ linearDist f g - ε ≤ Δ ∧ Δ ≤ linearDist f g + ε)
    (aliceDistEstProtocol n T ε)
    (fun _ _ hf ↦ run_aliceDistEstProtocol_correct hε0 hε1 hf)
    (fun f g _ h ↦ by rwa [linearDist_comm g f] at h)
  refine ⟨p, fun f _ g _ hmin ↦ hcorr f g hmin, ?_⟩
  · set m := havivRegevSampleCount T (2 / 3) (ε / 2)
    set K := Nat.ceil (2 / ε) + 1
    have hdepth : p.depth ≤ m * (m + 1) + Nat.clog 2 K + 1 := by
      have hA : (aliceDistEstProtocol n T ε).depth ≤ m * (m + 1) + Nat.clog 2 K :=
        depth_aliceDistEstProtocol_le n T ε
      omega
    have hm_le : (m : ℝ) ≤ 36 * T ^ 2 * Real.log (1 / ε) := by
      have h1 := havivRegevSampleCount_le_eight_mul (t := T) (α := 1 / 3) (δ := ε / 2)
        (by norm_num) (by linarith) (by linarith) (by linarith)
      rw [show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num] at h1
      have hlog2_le : Real.log 2 ≤ Real.log (1 / ε) :=
        Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hε0]; linarith)
      have hlog2 : Real.log (1 / (ε / 2)) ≤ 2 * Real.log (1 / ε) := by
        rw [show (1 / (ε / 2) : ℝ) = 2 * (1 / ε) by ring,
          Real.log_mul (by norm_num) (by positivity)]
        linarith
      calc (m : ℝ) ≤ 8 * (T ^ 2 / (2 / 3) ^ 2 * Real.log (1 / (ε / 2))) := h1
        _ = 18 * T ^ 2 * Real.log (1 / (ε / 2)) := by ring
        _ ≤ 18 * T ^ 2 * (2 * Real.log (1 / ε)) := by gcongr
        _ = 36 * T ^ 2 * Real.log (1 / ε) := by ring
    have hlog_ge : (1 / 2 : ℝ) ≤ Real.log (1 / ε) :=
      half_le_log_two.trans (Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hε0]; linarith))
    have hclog_le : (Nat.clog 2 K : ℝ) ≤ 8 * Real.log (1 / ε) := by
      have hK_le : (K : ℝ) ≤ 4 / ε := by
        have hceil : (Nat.ceil (2 / ε) : ℝ) < 2 / ε + 1 := Nat.ceil_lt_add_one (by positivity)
        have h2 : (2 : ℝ) ≤ 2 / ε := by rw [le_div_iff₀ hε0]; linarith
        have h4 : 2 / ε + 2 / ε = 4 / ε := by ring
        push_cast [K]
        linarith
      have hpow : (2 : ℝ) ^ (Nat.clog 2 K - 1) < (K : ℝ) := by
        rcases Nat.eq_zero_or_pos (Nat.clog 2 K) with h0 | hpos
        · have hK1 : 1 < K := by
            have : 0 < Nat.ceil (2 / ε) := Nat.ceil_pos.mpr (by positivity)
            omega
          rw [h0]
          simp only [Nat.zero_sub, pow_zero]
          exact_mod_cast hK1
        · have h1 : Nat.clog 2 K - 1 < Nat.clog 2 K := by omega
          exact_mod_cast (Nat.lt_clog_iff_pow_lt (by norm_num)).mp h1
      have hlog_pow : ((Nat.clog 2 K - 1 : ℕ) : ℝ) * Real.log 2 < Real.log (4 / ε) := by
        have h1 := Real.log_lt_log (by positivity) (hpow.trans_le hK_le)
        rwa [Real.log_pow] at h1
      have hlog4 : Real.log (4 / ε) ≤ 3 * Real.log (1 / ε) := by
        rw [show (4 / ε : ℝ) = 2 * (2 * (1 / ε)) by ring,
          Real.log_mul (by norm_num) (by positivity), Real.log_mul (by norm_num) (by positivity)]
        have hlog2_le : Real.log 2 ≤ Real.log (1 / ε) :=
          Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hε0]; linarith)
        linarith
      have hc1 : ((Nat.clog 2 K - 1 : ℕ) : ℝ) ≤ 6 * Real.log (1 / ε) := by
        nlinarith [half_le_log_two]
      rcases Nat.eq_zero_or_pos (Nat.clog 2 K) with h0 | hpos
      · rw [h0, Nat.cast_zero]; linarith
      · have hsub : ((Nat.clog 2 K - 1 : ℕ) : ℝ) = (Nat.clog 2 K : ℝ) - 1 := by
          rw [Nat.cast_sub hpos, Nat.cast_one]
        linarith
    set A := T ^ 2 * Real.log (1 / ε)
    have hA_ge : (2 / 9 : ℝ) ≤ A := by nlinarith
    have hA_eq : 2500 * T ^ 4 * (Real.log (1 / ε)) ^ 2 = 2500 * A ^ 2 := by ring
    have hcast : ((m * (m + 1) + Nat.clog 2 K + 1 : ℕ) : ℝ) =
        (m : ℝ) ^ 2 + (m : ℝ) + (Nat.clog 2 K : ℝ) + 1 := by push_cast; ring
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hsq : (m : ℝ) ^ 2 ≤ (36 * A) ^ 2 := by nlinarith
    have h1 : (1 : ℝ) ≤ (81 / 4 : ℝ) * A ^ 2 := by nlinarith
    have hA_le : A ≤ (9 / 2 : ℝ) * A ^ 2 := by nlinarith
    have hlog_le_A : Real.log (1 / ε) ≤ (9 / 4 : ℝ) * A := by
      have : (4 / 9 : ℝ) ≤ T ^ 2 := by nlinarith
      nlinarith
    refine (Nat.cast_le.mpr hdepth).trans ?_
    rw [hcast, hA_eq]
    nlinarith

/-! ### Section 3 Remark: Affine Isomorphism Testing -/

/-- Promise relation for tolerant affine isomorphism testing (`δ_affine(f, g) ≤ ε` vs
`δ_affine(f, g) ≥ ε + ω`) with approximate spectral norm bound `≤ t` (Section 3 Remark). -/
def AffineIsoTestingRel (n : ℕ) (t ε ω : ℝ) (f g : BooleanFunction n) (b : Bool) : Prop :=
  min (approxSpectralNorm (1 / 3) (fun x ↦ signVal (f x)))
      (approxSpectralNorm (1 / 3) (fun x ↦ signVal (g x))) ≤ t →
    (affineDist f g ≤ ε → b = true) ∧ (ε + ω ≤ affineDist f g → b = false)

/-- One-sided affine isomorphism testing protocol (Section 3 Remark, modified Step 5). -/
private noncomputable def aliceAffineTestProtocol (n : ℕ) (T ε ω : ℝ) :
    Protocol (BooleanFunction n) (BooleanFunction n) Bool :=
  let m := havivRegevSampleCount T (2 / 3) (ω / 4)
  Protocol.aliceSend (m * (min m n + 1)) (aliceCompressedMsg n (ω / 4) T) fun msg ↦
    Protocol.bob (fun g ↦
      by classical exact decide (affineDist (reconstructSignFunc n m msg) g ≤ ε + ω / 4))
      (Protocol.output false) (Protocol.output true)

/-- Section 3 Remark (`main.tex:564-572`): deterministic communication protocol for tolerant affine
isomorphism testing with the same `O(t⁴ log²(1/ω))` communication complexity. -/
theorem communication_affine_isomorphism_testing {n : ℕ} {t ε ω : ℝ}
    (hω0 : 0 < ω) (hω1 : ω ≤ 1 / 2) :
    ∃ p : Protocol (BooleanFunction n) (BooleanFunction n) Bool,
      p.Solves (AffineIsoTestingRel n t ε ω) Set.univ Set.univ ∧
      (p.depth : ℝ) ≤ 3500 * (max t (2 / 3)) ^ 4 * (Real.log (1 / ω)) ^ 2 := by
  classical
  set T := max t (2 / 3)
  have hT_ge : 2 / 3 ≤ T := le_max_right t (2 / 3)
  have hOneSide : ∀ {f g : BooleanFunction n},
      approxSpectralNorm (1 / 3) (fun x ↦ signVal (f x)) ≤ T →
      (affineDist f g ≤ ε → (aliceAffineTestProtocol n T ε ω).run f g = true) ∧
      (ε + ω ≤ affineDist f g → (aliceAffineTestProtocol n T ε ω).run f g = false) := by
    intro f g hf
    set m := havivRegevSampleCount T (2 / 3) (ω / 4)
    set F := reconstructSignFunc n m (aliceCompressedMsg n (ω / 4) T f)
    have hFf_lin : linearDist F f ≤ ω / 4 :=
      linearDist_reconstruct_aliceCompressedMsg f (by linarith) (by linarith) hf
    have hFf : affineDist F f ≤ ω / 4 := by
      obtain ⟨M, hM⟩ := exists_linearDist_eq F f
      have hle : affineDist F f ≤ fracHammingDist (linearTransform F M) f := by
        have := affineDist_le F f M 0
        have heq : affineTransform F M 0 = linearTransform F M := by funext x; simp
        rwa [heq] at this
      exact hle.trans (hM ▸ hFf_lin)
    have hrun : (aliceAffineTestProtocol n T ε ω).run f g =
        decide (affineDist F g ≤ ε + ω / 4) := by
      simp only [aliceAffineTestProtocol, Protocol.run_aliceSend, Protocol.run_bob,
        Protocol.run_output]
      cases decide (affineDist F g ≤ ε + ω / 4) <;> rfl
    rw [hrun]
    constructor
    · intro hclose
      have hle : affineDist F g ≤ ε + ω / 4 := by linarith [affineDist_triangle F f g]
      simp [hle]
    · intro hfar
      have hgt : ε + ω / 4 < affineDist F g := by
        have htri := affineDist_triangle f F g
        rw [affineDist_comm f F] at htri
        linarith
      simp [not_le.mpr hgt]
  obtain ⟨p, hcorr, hdp⟩ := symmetrize_one_sided_protocol (t := t)
    (R := fun f g b ↦ (affineDist f g ≤ ε → b = true) ∧ (ε + ω ≤ affineDist f g → b = false))
    (aliceAffineTestProtocol n T ε ω) (fun _ _ hf ↦ hOneSide hf)
    (fun f g _ h ↦ by rwa [affineDist_comm g f] at h)
  refine ⟨p, fun f _ g _ hmin ↦ hcorr f g hmin, ?_⟩
  have hA : (aliceAffineTestProtocol n T ε ω).depth ≤
      havivRegevSampleCount T (2 / 3) (ω / 4) *
        (havivRegevSampleCount T (2 / 3) (ω / 4) + 1) + 1 := by
    have h1 : (aliceAffineTestProtocol n T ε ω).depth ≤
        havivRegevSampleCount T (2 / 3) (ω / 4) *
          (min (havivRegevSampleCount T (2 / 3) (ω / 4)) n + 1) + 1 :=
      Protocol.depth_aliceSend_le fun _ ↦ by simp
    have hmul : havivRegevSampleCount T (2 / 3) (ω / 4) *
          (min (havivRegevSampleCount T (2 / 3) (ω / 4)) n + 1) ≤
        havivRegevSampleCount T (2 / 3) (ω / 4) *
          (havivRegevSampleCount T (2 / 3) (ω / 4) + 1) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_right (min_le_left _ _) 1)
    omega
  have hdepth : p.depth ≤ havivRegevSampleCount T (2 / 3) (ω / 4) *
      (havivRegevSampleCount T (2 / 3) (ω / 4) + 1) + 2 := by omega
  exact (Nat.cast_le.mpr hdepth).trans (quad_cost_le hT_ge hω0 hω1)

end Papers.arxiv_2308_02662
