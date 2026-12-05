module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton S. Albino, Lucas Q. Galvão, Ethan
   Hansen, Mauro Q. Nooblath Neto, Clebson Cruz, "Quantum algorithm for finding minimum values
   in a Quantum Random Access Memory", arXiv:2301.05122, https://arxiv.org/abs/2301.05122.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.Quantum.MinimumSearch
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Definitions and Circuit Primitives for Quantum Minimum Search in QRAM (`arXiv:2301.05122`)

Core registers, Quantum Random Access Memory (QRAM) synthesis primitives, iterative MSB-prefix
phase-kickback gates, classical query-tree carriers, and distance-quantizer interfaces for
Albino, Galvão, Hansen, Nooblath Neto, and Cruz (`arXiv:2301.05122`).
-/

public section

namespace Papers.arxiv_2301_05122

open Finset Real PaperLib PaperLib.Quantum Cslib Cslib.BitString Cslib.Quantum

/-! ### 1. QRAM registers, states, and MCX synthesis (Section II.A, Eqs. (1)–(2), Fig. 2) -/

/-- `n`-qubit QRAM address type `Fin (2 ^ n)`, indexing `2 ^ n` classical memory cells. -/
abbrev QramAddr (n : ℕ) : Type := Fin (2 ^ n)

/-- `m`-qubit QRAM data word `BitString m`, representing unsigned `m`-bit binary integers. -/
abbrev QramData (m : ℕ) : Type := BitString m

/-- Two-register quantum state space `ℂ^{Fin (2 ^ n) × BitString m}` of an `n`-address, `m`-data
qubit QRAM (`main.tex:108-115`). -/
abbrev QramRegState (n m : ℕ) : Type := EuclideanSpace ℂ (QramAddr n × QramData m)

/-- Three-register `(n + m + 1)`-qubit quantum state space `ValueState (Fin (2 ^ n)) (BitString m)
Bool` for the full minimum-search circuit of Figure 1 (`main.tex:123-130, 148`). -/
abbrev QmsState (n m : ℕ) : Type := ValueState (QramAddr n) (QramData m) Bool

/-- All-ones `m`-bit word `|1⟩^{⊗ m}` representing the maximum unsigned value `2 ^ m - 1`. -/
@[expose] def maxData (m : ℕ) : QramData m := fun _ ↦ true

@[simp]
theorem maxData_apply {m : ℕ} (j : Fin m) : maxData m j = true :=
  rfl

/-- Padding a `K`-element dataset `raw : Fin K → QramData m` into a `2 ^ n`-cell QRAM by filling
unused addresses `x ≥ K` with the maximum sentinel `maxData m`. -/
@[expose] def padDatabase {K : ℕ} (n m : ℕ) (raw : Fin K → QramData m) : QramAddr n → QramData m :=
  fun x ↦ if hx : x.val < K then raw ⟨x.val, hx⟩ else maxData m

/-- Evaluation of `padDatabase` on valid dataset indices `x < K`. -/
theorem padDatabase_of_lt {K n m : ℕ} (raw : Fin K → QramData m) {x : QramAddr n}
    (hx : x.val < K) :
    padDatabase n m raw x = raw ⟨x.val, hx⟩ := by
  simp [padDatabase, hx]

/-- Evaluation of `padDatabase` on unused padding slots `K ≤ x`. -/
theorem padDatabase_of_ge {K n m : ℕ} (raw : Fin K → QramData m) {x : QramAddr n}
    (hx : ¬x.val < K) :
    padDatabase n m raw x = maxData m := by
  simp [padDatabase, hx]

/-- **Equation (1) (`main.tex:109-110`)**: QRAM initialization state
`|\psi_0\rangle = 2^{-n/2} \sum_{x=0}^{2^n - 1} |x\rangle \otimes |0\rangle^{\otimes m}`. -/
noncomputable def qramInitReg (n m : ℕ) : QramRegState n m :=
  WithLp.toLp 2 fun xz ↦
    if xz.2 = 0 then (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) else 0

/-- Amplitude of `qramInitReg n m` at `(x, 0)`. -/
@[simp]
theorem qramInitReg_zero {n m : ℕ} (x : QramAddr n) :
    (qramInitReg n m).ofLp (x, 0) = (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) := by
  simp [qramInitReg]

/-- Amplitude of `qramInitReg n m` vanishes at `(x, z)` whenever `z ≠ 0`. -/
theorem qramInitReg_ne_zero {n m : ℕ} (x : QramAddr n) {z : QramData m} (hz : z ≠ 0) :
    (qramInitReg n m).ofLp (x, z) = 0 := by
  simp [qramInitReg, hz]

/-- **Equation (2) (`main.tex:113-115`)**: QRAM loaded superposition state
`|\psi_1\rangle = 2^{-n/2} \sum_{x=0}^{2^n - 1} |x\rangle \otimes |y_x\rangle`. -/
noncomputable def qramLoadedReg {n m : ℕ} (y : QramAddr n → QramData m) : QramRegState n m :=
  WithLp.toLp 2 fun xz ↦
    if xz.2 = y xz.1 then (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) else 0

/-- Coordinate evaluation of `qramLoadedReg y` at `(x, z)`. -/
theorem qramLoadedReg_ofLp {n m : ℕ} (y : QramAddr n → QramData m)
    (x : QramAddr n) (z : QramData m) :
    (qramLoadedReg y).ofLp (x, z) =
      if z = y x then (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) else 0 := by
  rfl

/-- Elementary multi-controlled NOT (MCX) basis permutation flipping data bit `j : Fin m` precisely
when the `n`-qubit address register equals `x₀` (Figure 2 `uxcircuit`, `main.tex:111, 182-188`). -/
def mcxCellPerm {n m : ℕ} (x₀ : QramAddr n) (j : Fin m) :
    Equiv.Perm (QramAddr n × QramData m) where
  toFun xz := (xz.1, if xz.1 = x₀ then xz.2 + Pi.single j true else xz.2)
  invFun xz := (xz.1, if xz.1 = x₀ then xz.2 + Pi.single j true else xz.2)
  left_inv := fun ⟨x, z⟩ ↦ by
    by_cases hx : x = x₀ <;> simp [hx, BitString.add_cancel_right]
  right_inv := fun ⟨x, z⟩ ↦ by
    by_cases hx : x = x₀ <;> simp [hx, BitString.add_cancel_right]

/-- Action of `mcxCellPerm x₀ j` on `(x, z)`. -/
@[simp]
theorem mcxCellPerm_apply {n m : ℕ} (x₀ : QramAddr n) (j : Fin m)
    (x : QramAddr n) (z : QramData m) :
    mcxCellPerm x₀ j (x, z) = (x, if x = x₀ then z + Pi.single j true else z) := by
  rfl

/-- Full QRAM reversible basis permutation `(x, z) ↦ (x, z + y x)` (`+` = bitwise XOR). -/
def qramPerm {n m : ℕ} (y : QramAddr n → QramData m) :
    Equiv.Perm (QramAddr n × QramData m) where
  toFun xz := (xz.1, xz.2 + y xz.1)
  invFun xz := (xz.1, xz.2 + y xz.1)
  left_inv := fun ⟨_, _⟩ ↦ by simp [BitString.add_cancel_right]
  right_inv := fun ⟨_, _⟩ ↦ by simp [BitString.add_cancel_right]

@[simp]
theorem qramPerm_apply {n m : ℕ} (y : QramAddr n → QramData m)
    (x : QramAddr n) (z : QramData m) :
    qramPerm y (x, z) = (x, z + y x) := by
  rfl

@[simp]
theorem qramPerm_symm {n m : ℕ} (y : QramAddr n → QramData m) :
    (qramPerm y).symm = qramPerm y := by
  rfl

/-- Two-register QRAM unitary operator `U_X` (`main.tex:111-115`, Figure 2). -/
noncomputable def qramRegUnitary {n m : ℕ} (y : QramAddr n → QramData m) :
    QramRegState n m ≃ₗᵢ[ℂ] QramRegState n m :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (qramPerm y)

@[simp]
theorem qramRegUnitary_ofLp {n m : ℕ} (y : QramAddr n → QramData m)
    (ψ : QramRegState n m) (x : QramAddr n) (z : QramData m) :
    (qramRegUnitary y ψ).ofLp (x, z) = ψ.ofLp (x, z + y x) := by
  rfl

/-! ### 2. Full minimum-search circuit operators (Section II.B, Fig. 1, Algorithm 1) -/

/-- **Algorithm 1, Step 2 (`main.tex:148`)**: `(n + m + 1)`-qubit initial state
`|\psi_0\rangle = 2^{-n/2} \sum_{x=0}^{2^n - 1} |x\rangle |0\rangle^{\otimes m} |-\rangle`. -/
noncomputable def qmsInitState (n m : ℕ) : QmsState n m :=
  WithLp.toLp 2 fun p ↦
    if p.2.1 = 0 then
      (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) * ketMinus.ofLp p.2.2
    else 0

/-- Coordinate evaluation of `qmsInitState n m`. -/
theorem qmsInitState_ofLp {n m : ℕ} (x : QramAddr n) (z : QramData m) (b : Bool) :
    (qmsInitState n m).ofLp (x, z, b) =
      if z = 0 then (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) * ketMinus.ofLp b else 0 := by
  rfl

/-- **Algorithm 1, Step 3 (`main.tex:150`)**: QRAM-loaded `(n + m + 1)`-qubit state
`|\psi_1\rangle = 2^{-n/2} \sum_{x=0}^{2^n - 1} |x\rangle |y_x\rangle |-\rangle`. -/
noncomputable def qmsLoadedState {n m : ℕ} (y : QramAddr n → QramData m) : QmsState n m :=
  WithLp.toLp 2 fun p ↦
    if p.2.1 = y p.1 then
      (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) * ketMinus.ofLp p.2.2
    else 0

/-- Coordinate evaluation of `qmsLoadedState y`. -/
theorem qmsLoadedState_ofLp {n m : ℕ} (y : QramAddr n → QramData m)
    (x : QramAddr n) (z : QramData m) (b : Bool) :
    (qmsLoadedState y).ofLp (x, z, b) =
      if z = y x then (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) * ketMinus.ofLp b else 0 := by
  rfl

/-- Three-register QRAM operator `U_X ⊗ I` acting as `valueOracle addStep y` on `(address, data)`
and leaving the ancilla qubit untouched (green boxes `U_X` and `U_X^\dagger` in Figure 1). -/
noncomputable def qramUnitary {n m : ℕ} (y : QramAddr n → QramData m) :
    QmsState n m ≃ₗᵢ[ℂ] QmsState n m :=
  valueOracle addStep y

@[simp]
theorem qramUnitary_ofLp {n m : ℕ} (y : QramAddr n → QramData m)
    (ψ : QmsState n m) (x : QramAddr n) (z : QramData m) (b : Bool) :
    (qramUnitary y ψ).ofLp (x, z, b) = ψ.ofLp (x, z - y x, b) := by
  simp [qramUnitary]

/-- Boolean search predicate on `QramAddr n` marking addresses whose stored value `y x` has `k`-bit
MSB prefix equal to `p`. -/
@[expose] def prefixPred {n m k : ℕ} (hk : k ≤ m) (y : QramAddr n → QramData m)
    (p : BitString k) : QramAddr n → Bool :=
  fun x ↦ decide (msbPrefix k hk (y x) = p)

/-- Evaluation of `prefixPred hk y p` at `x`. -/
theorem prefixPred_apply {n m k : ℕ} (hk : k ≤ m) (y : QramAddr n → QramData m)
    (p : BitString k) (x : QramAddr n) :
    prefixPred hk y p x = decide (msbPrefix k hk (y x) = p) :=
  rfl

/-- Data-register Pauli-`X` mask flipping those among the `k` most significant bits where `p` has
`false` (`0`), realizing open-circle controls via `X`-conjugation (Figures 3, 5, 6). -/
def openControlMask {m k : ℕ} (hk : k ≤ m) (p : BitString k) : QramData m :=
  fun j ↦ if hj : m - k ≤ j.val then !p ⟨j.val - (m - k), by omega⟩ else false

/-- Evaluation of `openControlMask hk p` on MSB indices `m - k ≤ j`. -/
theorem openControlMask_of_le {m k : ℕ} (hk : k ≤ m) (p : BitString k) {j : Fin m}
    (hj : m - k ≤ j.val) :
    openControlMask hk p j = !p ⟨j.val - (m - k), by omega⟩ := by
  simp [openControlMask, hj]

/-- Standard all-`1`-controlled prefix NOT permutation flipping the ancilla qubit iff all `k` most
significant bits of the data register are `true` (`1`). -/
def closedPrefixFlipPerm {n m k : ℕ} (hk : k ≤ m) :
    Equiv.Perm (QramAddr n × QramData m × Bool) where
  toFun p := (p.1, p.2.1,
    if msbPrefix k hk p.2.1 = (fun _ ↦ true) then !p.2.2 else p.2.2)
  invFun p := (p.1, p.2.1,
    if msbPrefix k hk p.2.1 = (fun _ ↦ true) then !p.2.2 else p.2.2)
  left_inv := fun ⟨_, z, b⟩ ↦ by
    by_cases hz : msbPrefix k hk z = (fun _ ↦ true) <;> simp [hz]
  right_inv := fun ⟨_, z, b⟩ ↦ by
    by_cases hz : msbPrefix k hk z = (fun _ ↦ true) <;> simp [hz]

@[simp]
theorem closedPrefixFlipPerm_apply {n m k : ℕ} (hk : k ≤ m)
    (x : QramAddr n) (z : QramData m) (b : Bool) :
    closedPrefixFlipPerm hk (x, z, b) =
      (x, z, if msbPrefix k hk z = (fun _ ↦ true) then !b else b) := by
  rfl

/-- Data-register Pauli-`X` layer XORing `mask : QramData m` into the data register. -/
def dataXorPerm {n m : ℕ} (mask : QramData m) :
    Equiv.Perm (QramAddr n × QramData m × Bool) where
  toFun p := (p.1, p.2.1 + mask, p.2.2)
  invFun p := (p.1, p.2.1 + mask, p.2.2)
  left_inv := fun ⟨_, _, _⟩ ↦ by simp [BitString.add_cancel_right]
  right_inv := fun ⟨_, _, _⟩ ↦ by simp [BitString.add_cancel_right]

@[simp]
theorem dataXorPerm_apply {n m : ℕ} (mask : QramData m)
    (x : QramAddr n) (z : QramData m) (b : Bool) :
    dataXorPerm mask (x, z, b) = (x, z + mask, b) := by
  rfl

/-- Multi-controlled prefix NOT permutation flipping the ancilla qubit iff `msbPrefix k hk z = p`
(yellow box `P` in Figure 1 and Figures 3, 5, 6, `main.tex:132-133`). -/
def prefixFlipPerm {n m k : ℕ} (hk : k ≤ m) (p : BitString k) :
    Equiv.Perm (QramAddr n × QramData m × Bool) where
  toFun q := (q.1, q.2.1, if msbPrefix k hk q.2.1 = p then !q.2.2 else q.2.2)
  invFun q := (q.1, q.2.1, if msbPrefix k hk q.2.1 = p then !q.2.2 else q.2.2)
  left_inv := fun ⟨_, z, b⟩ ↦ by
    by_cases hz : msbPrefix k hk z = p <;> simp [hz]
  right_inv := fun ⟨_, z, b⟩ ↦ by
    by_cases hz : msbPrefix k hk z = p <;> simp [hz]

@[simp]
theorem prefixFlipPerm_apply {n m k : ℕ} (hk : k ≤ m) (p : BitString k)
    (x : QramAddr n) (z : QramData m) (b : Bool) :
    prefixFlipPerm hk p (x, z, b) = (x, z, if msbPrefix k hk z = p then !b else b) := by
  rfl

/-- Unitary prefix phase-kickback gate `P` (`main.tex:126, 132, 152`) acting on `QmsState n m`. -/
noncomputable def prefixPhaseGate {n m k : ℕ} (hk : k ≤ m) (p : BitString k) :
    QmsState n m ≃ₗᵢ[ℂ] QmsState n m :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (prefixFlipPerm hk p)

@[simp]
theorem prefixPhaseGate_ofLp {n m k : ℕ} (hk : k ≤ m) (p : BitString k)
    (ψ : QmsState n m) (x : QramAddr n) (z : QramData m) (b : Bool) :
    (prefixPhaseGate hk p ψ).ofLp (x, z, b) =
      ψ.ofLp (x, z, if msbPrefix k hk z = p then !b else b) := by
  rfl

/-- Equal superposition `2^{-n/2} ∑_x |x⟩` on the `n` address qubits alone. -/
noncomputable def addrUniform (n : ℕ) : EuclideanSpace ℂ (QramAddr n) :=
  WithLp.toLp 2 fun _ ↦ (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ)

private theorem norm_addrUniform (n : ℕ) : ‖addrUniform n‖ = 1 := by
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  have hsq : ‖addrUniform n‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [addrUniform, PiLp.toLp_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, inv_pow,
      Real.sq_sqrt h2n.le, Nat.cast_pow, Nat.cast_ofNat]
    exact mul_inv_cancel₀ h2n.ne'
  nlinarith [norm_nonneg (addrUniform n)]

/-- Grover reflection `2 |s_n⟩⟨s_n| - I` on the `n`-qubit address space. -/
noncomputable def addrDiffuser (n : ℕ) :
    EuclideanSpace ℂ (QramAddr n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (QramAddr n) :=
  (ℂ ∙ addrUniform n).reflection

private theorem addrDiffuser_ofLp (n : ℕ) (ψ : EuclideanSpace ℂ (QramAddr n))
    (x : QramAddr n) :
    (addrDiffuser n ψ).ofLp x =
      2 * ((2 ^ n : ℂ)⁻¹ * ∑ x' : QramAddr n, ψ.ofLp x') - ψ.ofLp x := by
  rw [addrDiffuser, Submodule.reflection_apply, Submodule.starProjection_singleton,
    norm_addrUniform n]
  simp only [one_pow, PiLp.sub_apply, PiLp.smul_apply,
    EuclideanSpace.inner_eq_star_dotProduct, addrUniform, smul_eq_mul, nsmul_eq_mul,
    dotProduct, Pi.star_apply, RCLike.star_def, Complex.conj_ofReal]
  norm_num
  rw [← Finset.sum_mul, mul_assoc, ← mul_inv, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (by positivity)]
  push_cast
  ring

private def addrSwapEquiv (n m : ℕ) :
    (QramAddr n × QramData m × Bool) ≃ ((QramData m × Bool) × QramAddr n) where
  toFun | (x, z, b) => ((z, b), x)
  invFun | ((z, b), x) => (x, z, b)
  left_inv | (_, _, _) => rfl
  right_inv | ((_, _), _) => rfl

/-- Three-register Grover diffuser `W ⊗ I_{2^m} ⊗ I_2` acting strictly on the `n` address qubits
(purple box `W` in Figure 1, `main.tex:126, 154`). -/
noncomputable def qmsDiffuser (n m : ℕ) : QmsState n m ≃ₗᵢ[ℂ] QmsState n m :=
  let toFiber := (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
    ((addrSwapEquiv n m).trans (Equiv.sigmaEquivProd _ _).symm)).trans
    (LinearIsometryEquiv.piLpCurry ℂ 2
      fun _ : QramData m × Bool ↦ fun _ : QramAddr n ↦ ℂ)
  toFiber.trans
    ((LinearIsometryEquiv.piLpCongrRight 2
      fun _ : QramData m × Bool ↦ addrDiffuser n).trans toFiber.symm)

/-- Explicit amplitude formula for `qmsDiffuser n m` on `(x, z, b)`: reflects amplitudes across the
`2 ^ n` addresses in each `(z, b)` slice. -/
theorem qmsDiffuser_ofLp (n m : ℕ) (ψ : QmsState n m)
    (x : QramAddr n) (z : QramData m) (b : Bool) :
    (qmsDiffuser n m ψ).ofLp (x, z, b) =
      2 * ((2 ^ n : ℂ)⁻¹ * ∑ x' : QramAddr n, ψ.ofLp (x', z, b)) - ψ.ofLp (x, z, b) :=
  addrDiffuser_ofLp n (WithLp.toLp 2 fun x' ↦ ψ.ofLp (x', z, b)) x

/-- **One complete QRAM-Grover iteration** of Figure 1 (`fullcirc`, `main.tex:123-130, 150-155`):
applies `U_X`, then the MSB-prefix oracle `P_p`, uncomputes the data register via `U_X^\dagger`,
and finally applies the address-register diffuser `W`. -/
noncomputable def qmsGroverStep {n m k : ℕ} (y : QramAddr n → QramData m)
    (hk : k ≤ m) (p : BitString k) : QmsState n m ≃ₗᵢ[ℂ] QmsState n m :=
  (qramUnitary y).trans
    ((prefixPhaseGate hk p).trans
      ((qramUnitary y).symm.trans (qmsDiffuser n m)))

/-- Unfolded evaluation of one `qmsGroverStep` on a state `ψ`. -/
theorem qmsGroverStep_apply {n m k : ℕ} (y : QramAddr n → QramData m)
    (hk : k ≤ m) (p : BitString k) (ψ : QmsState n m) :
    qmsGroverStep y hk p ψ =
      qmsDiffuser n m ((qramUnitary y).symm (prefixPhaseGate hk p (qramUnitary y ψ))) := by
  rfl

/-- Single-qubit state `|+⟩ = (|false⟩ + |true⟩) / √2`, orthogonal complement to `ketMinus`. -/
noncomputable def ketPlus : EuclideanSpace ℂ Bool :=
  WithLp.toLp 2 fun _ ↦ (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)

/-- Linear isometric embedding of `Cslib.Quantum.State (2 ^ n) Unit` into `QmsState n m`, mapping
control-`true` amplitudes onto `|0^m⟩ ⊗ |-⟩` and control-`false` amplitudes onto `|0^m⟩ ⊗ |+⟩`. -/
noncomputable def qmsEmbedGrover (n m : ℕ) : State (2 ^ n) Unit →ₗᵢ[ℂ] QmsState n m where
  toFun φ := WithLp.toLp 2 fun q ↦
    if q.2.1 = 0 then
      φ.ofLp (q.1, true, ()) * ketMinus.ofLp q.2.2 +
        φ.ofLp (q.1, false, ()) * ketPlus.ofLp q.2.2
    else 0
  map_add' φ₁ φ₂ := by
    ext ⟨x, z, b⟩
    simp only [WithLp.ofLp_add, Pi.add_apply]
    split_ifs <;> ring
  map_smul' c φ := by
    ext ⟨x, z, b⟩
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring
  norm_map' φ := by
    have hsq : ‖(WithLp.toLp 2 fun q : QramAddr n × QramData m × Bool ↦
        if q.2.1 = 0 then
          φ.ofLp (q.1, true, ()) * ketMinus.ofLp q.2.2 +
            φ.ofLp (q.1, false, ()) * ketPlus.ofLp q.2.2
        else 0 : QmsState n m)‖ ^ 2 = ‖φ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fintype.sum_prod_type, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Fintype.sum_prod_type, Finset.sum_eq_single (0 : QramData m)
        (fun z _ hz ↦ by simp [hz]) (by simp),
        Fintype.sum_bool, Fintype.sum_prod_type, Fintype.sum_bool]
      simp only [Fintype.univ_unit, Finset.sum_singleton,
        ↓reduceIte, ketMinus_true, ketMinus_false, ketPlus, PiLp.toLp_apply,
        Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, neg_zero]
      have hs2 : (Real.sqrt 2)⁻¹ ^ 2 = 1 / 2 := by
        rw [inv_pow, Real.sq_sqrt zero_le_two]
        norm_num
      set ur := (φ.ofLp (x, true, ())).re
      set ui := (φ.ofLp (x, true, ())).im
      set vr := (φ.ofLp (x, false, ())).re
      set vi := (φ.ofLp (x, false, ())).im
      linear_combination (2 * (ur ^ 2 + ui ^ 2 + vr ^ 2 + vi ^ 2)) * hs2
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Coordinate evaluation of `qmsEmbedGrover n m φ` at `(x, z, b)`. -/
theorem qmsEmbedGrover_ofLp (n m : ℕ) (φ : State (2 ^ n) Unit)
    (x : QramAddr n) (z : QramData m) (b : Bool) :
    (qmsEmbedGrover n m φ).ofLp (x, z, b) =
      if z = 0 then
        φ.ofLp (x, true, ()) * ketMinus.ofLp b +
          φ.ofLp (x, false, ()) * ketPlus.ofLp b
      else 0 := by
  rfl

/-- Probability of measuring address `x : QramAddr n` on the top `n` qubits of `ψ : QmsState n m`
(computational-basis measurement meters in Figure 1, `main.tex:123-130, 156`). -/
noncomputable def qmsAddrProb {n m : ℕ} (ψ : QmsState n m) (x : QramAddr n) : ℝ :=
  measureProb ψ (univ.filter fun q ↦ q.1 = x)

/-- Expansion of `qmsAddrProb ψ x` as `∑ z : QramData m, ∑ b : Bool, ‖ψ.ofLp (x, z, b)‖ ^ 2`. -/
theorem qmsAddrProb_eq_sum {n m : ℕ} (ψ : QmsState n m) (x : QramAddr n) :
    qmsAddrProb ψ x = ∑ z : QramData m, ∑ b : Bool, ‖ψ.ofLp (x, z, b)‖ ^ 2 := by
  have hset : (univ.filter fun q : QramAddr n × QramData m × Bool ↦ q.1 = x) =
      (univ : Finset (QramData m × Bool)).map
        ⟨fun zb ↦ (x, zb), fun _ _ h ↦ (Prod.mk.inj h).2⟩ := by
    ext ⟨x', zb⟩
    simp only [mem_filter, mem_univ, true_and, mem_map]
    exact ⟨fun h ↦ ⟨zb, h ▸ rfl⟩, fun ⟨_, h⟩ ↦ (Prod.mk.inj h).1.symm⟩
  rw [qmsAddrProb, measureProb, hset, Finset.sum_map, Fintype.sum_prod_type]
  rfl

/-! ### 3. Classical query-tree and distance-quantizer carriers (Sections II.C & III) -/

/-- Deterministic classical query tree reading memory cells `ι` with values in `α` and returning an
output in `β` (`main.tex:93-95, 239-248`). -/
inductive ClassicalQueryTree (ι α β : Type*) where
  /-- Return a final answer without further memory reads. -/
  | leaf : β → ClassicalQueryTree ι α β
  /-- Read cell `i : ι` and branch on its stored value. -/
  | query : ι → (α → ClassicalQueryTree ι α β) → ClassicalQueryTree ι α β

/-- Evaluation of a deterministic classical query tree on memory table `y : ι → α`. -/
def ClassicalQueryTree.eval {ι α β : Type*} :
    ClassicalQueryTree ι α β → (ι → α) → β
  | .leaf out, _ => out
  | .query i next, y => (next (y i)).eval y

@[simp]
theorem ClassicalQueryTree.eval_leaf {ι α β : Type*} (out : β) (y : ι → α) :
    (ClassicalQueryTree.leaf out).eval y = out := by
  rfl

@[simp]
theorem ClassicalQueryTree.eval_query {ι α β : Type*} (i : ι)
    (next : α → ClassicalQueryTree ι α β) (y : ι → α) :
    (ClassicalQueryTree.query i next).eval y = (next (y i)).eval y := by
  rfl

/-- Worst-case query count (height) of a deterministic classical query tree on a finite alphabet. -/
def ClassicalQueryTree.depth {ι α β : Type*} [Fintype α] :
    ClassicalQueryTree ι α β → ℕ
  | .leaf _ => 0
  | .query _ next => 1 + Finset.univ.sup fun a ↦ (next a).depth

@[simp]
theorem ClassicalQueryTree.depth_leaf {ι α β : Type*} [Fintype α] (out : β) :
    (ClassicalQueryTree.leaf (ι := ι) (α := α) out).depth = 0 := by
  rfl

@[simp]
theorem ClassicalQueryTree.depth_query {ι α β : Type*} [Fintype α] (i : ι)
    (next : α → ClassicalQueryTree ι α β) :
    (ClassicalQueryTree.query i next).depth = 1 + Finset.univ.sup fun a ↦ (next a).depth := by
  rfl

/-- Set of memory cells queried along the execution path on input `y`. -/
def ClassicalQueryTree.queriedSet {ι α β : Type*} [DecidableEq ι] :
    ClassicalQueryTree ι α β → (ι → α) → Finset ι
  | .leaf _, _ => ∅
  | .query i next, y => insert i ((next (y i)).queriedSet y)

@[simp]
theorem ClassicalQueryTree.queriedSet_leaf {ι α β : Type*} [DecidableEq ι]
    (out : β) (y : ι → α) :
    (ClassicalQueryTree.leaf out).queriedSet y = ∅ := by
  rfl

@[simp]
theorem ClassicalQueryTree.queriedSet_query {ι α β : Type*} [DecidableEq ι] (i : ι)
    (next : α → ClassicalQueryTree ι α β) (y : ι → α) :
    (ClassicalQueryTree.query i next).queriedSet y = insert i ((next (y i)).queriedSet y) := by
  rfl

/-- Order-reflecting `m`-bit distance quantizer for observed points `p` and centroids `c`
(`main.tex:266-274`). -/
structure IsValidDistanceQuantizer {S K d m : ℕ}
    (p : Fin S → EuclideanSpace ℝ (Fin d))
    (c : Fin K → EuclideanSpace ℝ (Fin d))
    (quant : ℝ → QramData m) : Prop where
  /-- Valid centroid distances strictly precede the padding sentinel `maxData m`. -/
  lt_sentinel : ∀ (i : Fin S) (j : Fin K),
    BitString.equivFin m (quant (‖p i - c j‖ ^ 2)) < BitString.equivFin m (maxData m)
  /-- Smaller or equal quantized code implies smaller or equal Euclidean distance. -/
  reflect_le : ∀ (i : Fin S) (j₁ j₂ : Fin K),
    BitString.equivFin m (quant (‖p i - c j₁‖ ^ 2)) ≤
      BitString.equivFin m (quant (‖p i - c j₂‖ ^ 2)) →
    ‖p i - c j₁‖ ≤ ‖p i - c j₂‖

end Papers.arxiv_2301_05122
