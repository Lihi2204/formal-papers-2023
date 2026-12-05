module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Bagherimehrab, Alan Aspuru-Guzik,
   "Efficient Quantum Algorithm for All Quantum Wavelet Transforms", arXiv:2309.09350,
   https://arxiv.org/abs/2309.09350, DOI: https://doi.org/10.1088/2058-9565/ad3d7f. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.Circuit.Quantum.PhaseGates
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Nat.Log
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Quantum Wavelet Transforms (`arXiv:2309.09350`)

This module defines the mathematical carriers, wavelet filter structures, kernel matrices,
shift and permutation operators, multilevel/packet recursive transforms, quantum gate sets,
and exact circuit-implementation specifications used throughout our formalization of
Bagherimehrab and Aspuru-Guzik, *Efficient Quantum Algorithm for All Quantum Wavelet Transforms*
(`arXiv:2309.09350`).

All quantum states, gates, and circuits reuse the canonical `CslibFrontier` quantum circuit
framework (`Cslib.Quantum.Qubits`, `Cslib.Quantum.Gate`, `Cslib.Quantum.PlacedGate`,
`Cslib.Quantum.Circuit`).

## Main definitions

* `bitsToNat`, `natToBits`, `bitsEquivFin`: little-endian binary encoding `(Fin n → Bool) ≃ Fin 2^n`
  with qubit `0` as LSB and qubit `n - 1` as MSB (matching the notation section of `main.tex`).
* `WaveletFilter`: real orthogonal wavelet filter `(h_0, …, h_{2K-1})` of even order `M = 2K`
  satisfying Eq. (1) and quadrature mirror shift-orthogonality, with concrete witnesses
  `haarFilter` and `daubechies4Filter`.
* `kernelMatrix`, `modifiedKernelMatrix`, `downshiftMatrix`, `upshiftMatrix`, `ushiftMatrix`,
  `permMatrixEll`, `lcuUnitary`: Section 2.1 matrices (`W`, `U`, `S_n^↓`, `S_n^↑`, `P_ℓ`, `U_ℓ`).
* `multilevelQWT`, `packetQWT`, `ctrlZeroBlock`, `ctrlOneBlock`, `idTensorBlock`: Section 3
  multi-level and packet QWT matrices (`W_n^(d)`, `P_n^(d)`).
* `ElementaryGates`, `ClassicalGates`, `CliffordToffoliGates`, `ToffoliOnly`,
  `ImplementsWithAncillaBorrowed`, `PreparesWithAncillaBorrowed`: exact circuit realization
  predicates over `Cslib.Quantum.Circuit`.
-/

public section

namespace Papers.arxiv_2309_09350

open Cslib.Quantum Matrix Finset

/-! ### Little-endian binary register encoding -/

/-- Interpret a bit string `x : Fin n → Bool` as a natural number in little-endian order,
where qubit `0` is the least-significant bit (LSB) and qubit `n - 1` is the MSB. -/
def bitsToNat {n : ℕ} (x : Fin n → Bool) : ℕ :=
  ∑ i : Fin n, if x i then 2 ^ (i : ℕ) else 0

/-- Extract the `n`-bit little-endian binary representation of a natural number `k`. -/
def natToBits (n k : ℕ) : Fin n → Bool :=
  fun i => k.testBit (i : ℕ)

theorem natToBits_apply (n k : ℕ) (i : Fin n) : natToBits n k i = k.testBit (i : ℕ) := by
  rfl

theorem bitsToNat_zero (x : Fin 0 → Bool) : bitsToNat x = 0 := by
  simp [bitsToNat]

theorem bitsToNat_succ {n : ℕ} (x : Fin (n + 1) → Bool) :
    bitsToNat x = (if x 0 then 1 else 0) + 2 * bitsToNat (fun i : Fin n => x i.succ) := by
  unfold bitsToNat
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, Fin.val_succ, pow_succ', mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> ring

theorem bitsToNat_succ_last {n : ℕ} (x : Fin (n + 1) → Bool) :
    bitsToNat x = bitsToNat (fun i : Fin n => x i.castSucc) +
      if x (Fin.last n) then 2 ^ n else 0 := by
  unfold bitsToNat
  rw [Fin.sum_univ_castSucc]
  simp [Fin.val_last]

theorem bitsToNat_lt {n : ℕ} (x : Fin n → Bool) : bitsToNat x < 2 ^ n := by
  induction n with
  | zero => simp [bitsToNat]
  | succ n ih =>
    rw [bitsToNat_succ]
    have h := ih (fun i : Fin n => x i.succ)
    rw [pow_succ']
    split_ifs <;> omega

theorem bitsToNat_mod_two {n : ℕ} (hn : 0 < n) (x : Fin n → Bool) :
    bitsToNat x % 2 = if x ⟨0, hn⟩ then 1 else 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  change bitsToNat x % 2 = if x 0 then 1 else 0
  rw [bitsToNat_succ]
  split_ifs <;> omega

theorem bitsToNat_div_two {n : ℕ} (x : Fin (n + 1) → Bool) :
    bitsToNat x / 2 = bitsToNat (fun i : Fin n => x i.succ) := by
  rw [bitsToNat_succ]
  split_ifs <;> omega

theorem bitsToNat_lt_half_iff {n : ℕ} (x : Fin (n + 1) → Bool) :
    bitsToNat x < 2 ^ n ↔ x (Fin.last n) = false := by
  rw [bitsToNat_succ_last]
  have hlo := bitsToNat_lt (fun i : Fin n => x i.castSucc)
  cases hx : x (Fin.last n)
  · simp [hlo]
  · simp

theorem testBit_bitsToNat {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    (bitsToNat x).testBit (i : ℕ) = x i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ ?_ i
    · rw [Fin.val_zero, Nat.testBit_zero, bitsToNat_succ]
      cases x 0 <;> simp
    · intro j
      rw [Fin.val_succ, Nat.testBit_succ, bitsToNat_div_two]
      exact ih (fun k : Fin n => x k.succ) j

theorem natToBits_bitsToNat {n : ℕ} (x : Fin n → Bool) : natToBits n (bitsToNat x) = x := by
  funext i
  exact testBit_bitsToNat x i

theorem bitsToNat_natToBits (n k : ℕ) : bitsToNat (natToBits n k) = k % 2 ^ n := by
  induction n generalizing k with
  | zero => simp [bitsToNat, Nat.mod_one]
  | succ n ih =>
    rw [bitsToNat_succ]
    have htail : (fun i : Fin n => natToBits (n + 1) k i.succ) = natToBits n (k / 2) := by
      funext i
      simp [natToBits, Nat.testBit_succ]
    rw [htail, ih (k / 2)]
    simp only [natToBits, Fin.val_zero, Nat.testBit_zero, decide_eq_true_eq]
    have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := pow_succ' 2 n
    have h1 : k = 2 * (k / 2) + k % 2 := (Nat.div_add_mod k 2).symm
    have h2 : k / 2 = 2 ^ n * ((k / 2) / 2 ^ n) + (k / 2) % 2 ^ n :=
      (Nat.div_add_mod (k / 2) (2 ^ n)).symm
    have hlt1 : k % 2 < 2 := Nat.mod_lt k (by norm_num)
    have hlt2 : (k / 2) % 2 ^ n < 2 ^ n := Nat.mod_lt (k / 2) (Nat.two_pow_pos n)
    have hdecomp : k = k % 2 + 2 * ((k / 2) % 2 ^ n) + 2 ^ (n + 1) * ((k / 2) / 2 ^ n) := by
      rw [hpow]; linarith
    have hmod : k % 2 ^ (n + 1) = k % 2 + 2 * ((k / 2) % 2 ^ n) := by
      conv_lhs => rw [hdecomp]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]
    by_cases hodd : k % 2 = 1
    · simp [hodd]
    · have heven : k % 2 = 0 := by omega
      simp [heven]

theorem bitsToNat_natToBits_of_lt {n k : ℕ} (hk : k < 2 ^ n) :
    bitsToNat (natToBits n k) = k := by
  rw [bitsToNat_natToBits, Nat.mod_eq_of_lt hk]

theorem bitsToNat_eq_zero_iff {n : ℕ} (x : Fin n → Bool) :
    bitsToNat x = 0 ↔ x = fun _ => false := by
  constructor
  · intro h
    funext i
    rw [← testBit_bitsToNat x i, h]
    simp
  · rintro rfl
    simp [bitsToNat]

/-- Canonical little-endian equivalence between `n`-qubit basis strings and `Fin (2 ^ n)`. -/
def bitsEquivFin (n : ℕ) : (Fin n → Bool) ≃ Fin (2 ^ n) where
  toFun x := ⟨bitsToNat x, bitsToNat_lt x⟩
  invFun k := natToBits n k.val
  left_inv x := natToBits_bitsToNat x
  right_inv k := Fin.ext (bitsToNat_natToBits_of_lt k.isLt)

@[simp] theorem bitsEquivFin_apply_val (n : ℕ) (x : Fin n → Bool) :
    (bitsEquivFin n x : ℕ) = bitsToNat x := by
  rfl

@[simp] theorem bitsEquivFin_symm_apply (n : ℕ) (k : Fin (2 ^ n)) :
    (bitsEquivFin n).symm k = natToBits n k.val := by
  rfl

/-- The ceiling base-2 logarithm `m = ⌈log₂ M⌉` used throughout the paper (`Nat.clog 2 M`). -/
def clogTwo (M : ℕ) : ℕ := Nat.clog 2 M

theorem clogTwo_eq (M : ℕ) : clogTwo M = Nat.clog 2 M := by
  rfl

theorem le_pow_clogTwo (M : ℕ) : M ≤ 2 ^ clogTwo M :=
  Nat.le_pow_clog (by norm_num) M

theorem clogTwo_pos {M : ℕ} (hM : 2 ≤ M) : 0 < clogTwo M := by
  by_contra h
  have h0 : clogTwo M = 0 := by omega
  have hle := le_pow_clogTwo M
  rw [h0] at hle
  omega

theorem pow_clogTwo_lt_two_mul {M : ℕ} (hM : 1 ≤ M) : 2 ^ clogTwo M < 2 * M := by
  by_cases h1 : M = 1
  · subst h1; simp [clogTwo]
  · have hpos : 0 < clogTwo M := clogTwo_pos (by omega)
    have hlt : 2 ^ (clogTwo M - 1) < M := by
      have h := Nat.pow_pred_clog_lt_self 2 (by omega : 1 < M)
      simpa [clogTwo] using h
    have hpow : 2 ^ clogTwo M = 2 * 2 ^ (clogTwo M - 1) := by
      conv_lhs => rw [show clogTwo M = (clogTwo M - 1) + 1 by omega, pow_succ']
    omega

theorem clogTwo_eq_ceil_logb {M : ℕ} (hM : 1 ≤ M) :
    clogTwo M = Nat.ceil (Real.logb 2 (M : ℝ)) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2gt1 : (1 : ℝ) < 2 := by norm_num
  apply le_antisymm
  · by_cases h1 : M = 1
    · subst h1; simp [clogTwo]
    · have hpos : 0 < clogTwo M := clogTwo_pos (by omega)
      have hlt : (2 : ℝ) ^ (clogTwo M - 1) < (M : ℝ) := by
        exact_mod_cast (show 2 ^ (clogTwo M - 1) < M from by
          simpa [clogTwo] using Nat.pow_pred_clog_lt_self 2 (by omega : 1 < M))
      have hlog : ((clogTwo M - 1 : ℕ) : ℝ) < Real.logb 2 (M : ℝ) := by
        rw [Real.lt_logb_iff_rpow_lt h2gt1 hMpos, Real.rpow_natCast]
        exact hlt
      have hceil : clogTwo M - 1 < Nat.ceil (Real.logb 2 (M : ℝ)) :=
        Nat.lt_ceil.mpr hlog
      omega
  · refine Nat.ceil_le.mpr ?_
    rw [Real.logb_le_iff_le_rpow h2gt1 hMpos, Real.rpow_natCast]
    exact_mod_cast le_pow_clogTwo M

/-! ### Orthogonal wavelet filters -/

/-- A real orthogonal wavelet filter of even order `M = 2 * K` (`K` is the wavelet index `𝒦`),
satisfying the normalization conditions of Eq. (1) (`∑ h_ℓ = √2`, `∑ h_ℓ² = 1`) and the
standard quadrature-mirror shift-orthogonality `∑ h_ℓ h_{ℓ + 2s} = 0` for `s > 0`
(yielding unitarity of the kernel matrix `W`). -/
@[ext]
structure WaveletFilter (K : ℕ) where
  /-- Low-pass filter coefficients `(h_0, …, h_{2K-1})`. -/
  coeffs : Fin (2 * K) → ℝ
  /-- Sum condition `∑_{ℓ=0}^{M-1} h_ℓ = √2` (Eq. (1)). -/
  sum_eq_sqrt_two : ∑ l : Fin (2 * K), coeffs l = Real.sqrt 2
  /-- Unit-norm condition `∑_{ℓ=0}^{M-1} h_ℓ² = 1` (Eq. (1)). -/
  sum_sq_eq_one : ∑ l : Fin (2 * K), coeffs l ^ 2 = 1
  /-- Quadrature-mirror shift-orthogonality `∑_ℓ h_ℓ h_{ℓ + 2s} = 0` for `s > 0`. -/
  shift_ortho : ∀ s : ℕ, 0 < s →
    ∑ l : Fin (2 * K),
      (if h : l.val + 2 * s < 2 * K then coeffs l * coeffs ⟨l.val + 2 * s, h⟩ else 0) = 0

namespace WaveletFilter

variable {K : ℕ}

/-- The wavelet index `K` of any `WaveletFilter K` is strictly positive. -/
theorem pos_index (w : WaveletFilter K) : 0 < K := by
  by_contra h
  have hK : K = 0 := by omega
  subst hK
  have h1 := w.sum_sq_eq_one
  simp at h1

/-- The wavelet order `M = 2K`. -/
def order (_ : WaveletFilter K) : ℕ := 2 * K

theorem order_eq (w : WaveletFilter K) : w.order = 2 * K := by
  rfl

/-- Number of ancilla qubits `m = ⌈log₂ M⌉` for state preparation. -/
def ancillaWidth (_ : WaveletFilter K) : ℕ := clogTwo (2 * K)

theorem ancillaWidth_eq (w : WaveletFilter K) : w.ancillaWidth = clogTwo (2 * K) := by
  rfl

/-- Zero-extended low-pass filter coefficient `h_ℓ` (equal to `0` for `ℓ ≥ 2K`). -/
def coeffExt (w : WaveletFilter K) (l : ℕ) : ℝ :=
  if h : l < 2 * K then w.coeffs ⟨l, h⟩ else 0

theorem coeffExt_of_lt (w : WaveletFilter K) {l : ℕ} (hl : l < 2 * K) :
    w.coeffExt l = w.coeffs ⟨l, hl⟩ := by
  simp [coeffExt, hl]

theorem coeffExt_of_le (w : WaveletFilter K) {l : ℕ} (hl : 2 * K ≤ l) :
    w.coeffExt l = 0 := by
  have hnot : ¬ (l < 2 * K) := by omega
  simp [coeffExt, hnot]

/-- High-pass filter coefficients `g_ℓ = (-1)^ℓ h_{M - 1 - ℓ}` (Eq. (2)). -/
def highPass (w : WaveletFilter K) (l : Fin (2 * K)) : ℝ :=
  (-1 : ℝ) ^ (l : ℕ) * w.coeffs ⟨2 * K - 1 - l.val, by omega⟩

theorem highPass_apply (w : WaveletFilter K) (l : Fin (2 * K)) :
    w.highPass l = (-1 : ℝ) ^ (l : ℕ) * w.coeffs ⟨2 * K - 1 - l.val, by omega⟩ := by
  rfl

/-- Zero-extended high-pass filter coefficient `g_ℓ` (equal to `0` for `ℓ ≥ 2K`). -/
def highPassExt (w : WaveletFilter K) (l : ℕ) : ℝ :=
  if h : l < 2 * K then w.highPass ⟨l, h⟩ else 0

theorem highPassExt_of_lt (w : WaveletFilter K) {l : ℕ} (hl : l < 2 * K) :
    w.highPassExt l = (-1 : ℝ) ^ l * w.coeffs ⟨2 * K - 1 - l, by omega⟩ := by
  simp [highPassExt, highPass, hl]

theorem highPassExt_of_le (w : WaveletFilter K) {l : ℕ} (hl : 2 * K ≤ l) :
    w.highPassExt l = 0 := by
  have hnot : ¬ (l < 2 * K) := by omega
  simp [highPassExt, hnot]

/-- The `ℓ₁`-norm `h := ∑_{ℓ=0}^{M-1} |h_ℓ|` governing the LCU success amplitude `1 / h`
(Eq. (10)). -/
def l1Norm (w : WaveletFilter K) : ℝ :=
  ∑ l : Fin (2 * K), |w.coeffs l|

theorem l1Norm_eq (w : WaveletFilter K) : w.l1Norm = ∑ l : Fin (2 * K), |w.coeffs l| := by
  rfl

theorem sqrt_two_le_l1Norm (w : WaveletFilter K) : Real.sqrt 2 ≤ w.l1Norm := by
  rw [← w.sum_eq_sqrt_two]
  exact Finset.sum_le_sum fun l _ => le_abs_self (w.coeffs l)

theorem one_lt_l1Norm (w : WaveletFilter K) : 1 < w.l1Norm := by
  have h1 : (1 : ℝ) < Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith [w.sqrt_two_le_l1Norm]

theorem l1Norm_pos (w : WaveletFilter K) : 0 < w.l1Norm := by
  linarith [w.one_lt_l1Norm]

theorem l1Norm_le_sqrt_order (w : WaveletFilter K) : w.l1Norm ≤ Real.sqrt (2 * K : ℝ) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := (Finset.univ : Finset (Fin (2 * K))))
    (f := fun _ => (1 : ℝ)) (g := fun l => |w.coeffs l|)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, sq_abs, w.sum_sq_eq_one] at hcs
  have hsq : w.l1Norm ^ 2 ≤ (2 * K : ℝ) := by
    simpa [l1Norm, Nat.cast_mul, Nat.cast_ofNat] using hcs
  have hnn : 0 ≤ w.l1Norm := le_of_lt w.l1Norm_pos
  have h2K : (0 : ℝ) ≤ (2 * K : ℝ) := by positivity
  nlinarith [Real.sq_sqrt h2K, Real.sqrt_nonneg (2 * K : ℝ)]

/-- Zero-extended shift orthogonality on all `ℕ`: `∑_{ℓ < 2K} h_ℓ h_{ℓ + 2s} = δ_{s,0}`. -/
theorem shift_ortho_ext (w : WaveletFilter K) (s : ℕ) :
    ∑ l : Fin (2 * K), w.coeffExt l.val * w.coeffExt (l.val + 2 * s) =
      if s = 0 then 1 else 0 := by
  by_cases hs : s = 0
  · subst hs
    simp only [Nat.mul_zero, add_zero, ↓reduceIte]
    have : ∑ l : Fin (2 * K), w.coeffExt l.val * w.coeffExt l.val =
        ∑ l : Fin (2 * K), w.coeffs l ^ 2 := by
      refine Finset.sum_congr rfl fun l _ => ?_
      simp [coeffExt, l.isLt, sq]
    rw [this, w.sum_sq_eq_one]
  · simp only [hs, ↓reduceIte]
    have hpos : 0 < s := Nat.pos_of_ne_zero hs
    rw [← w.shift_ortho s hpos]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [coeffExt, l.isLt, ↓reduceDIte]
    split_ifs with h <;> simp

end WaveletFilter

/-! ### Concrete non-degenerate wavelet filter witnesses -/

/-- The order-2 Haar wavelet filter `h = (1/√2, 1/√2)`. -/
noncomputable def haarFilter : WaveletFilter 1 where
  coeffs := fun _ => (Real.sqrt 2)⁻¹
  sum_eq_sqrt_two := by
    rw [Fin.sum_univ_two]
    have hne : Real.sqrt 2 ≠ 0 := by positivity
    field_simp [hne]
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  sum_sq_eq_one := by
    rw [Fin.sum_univ_two]
    have hsq : ((Real.sqrt 2)⁻¹ : ℝ) ^ 2 = 1 / 2 := by
      rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
    linarith [hsq]
  shift_ortho s hs := by
    rw [Fin.sum_univ_two]
    have h0 : ¬ (0 + 2 * s < 2 * 1) := by omega
    have h1 : ¬ (1 + 2 * s < 2 * 1) := by omega
    simp only [Fin.val_zero, Fin.val_one, h0, h1, ↓reduceDIte, add_zero]

theorem haarFilter_l1Norm : haarFilter.l1Norm = Real.sqrt 2 := by
  unfold WaveletFilter.l1Norm haarFilter
  rw [Fin.sum_univ_two]
  have hpos : 0 ≤ (Real.sqrt 2)⁻¹ := by positivity
  rw [abs_of_nonneg hpos]
  have hne : Real.sqrt 2 ≠ 0 := by positivity
  field_simp [hne]
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- The order-4 Daubechies D4 wavelet filter:
`h = ((1+√3)/(4√2), (3+√3)/(4√2), (3-√3)/(4√2), (1-√3)/(4√2))`. -/
noncomputable def daubechies4Filter : WaveletFilter 2 where
  coeffs := ![
    (1 + Real.sqrt 3) / (4 * Real.sqrt 2),
    (3 + Real.sqrt 3) / (4 * Real.sqrt 2),
    (3 - Real.sqrt 3) / (4 * Real.sqrt 2),
    (1 - Real.sqrt 3) / (4 * Real.sqrt 2)
  ]
  sum_eq_sqrt_two := by
    rw [Fin.sum_univ_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hne : Real.sqrt 2 ≠ 0 := by positivity
    field_simp [hne]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  sum_sq_eq_one := by
    rw [Fin.sum_univ_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hne : Real.sqrt 2 ≠ 0 := by positivity
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    field_simp [hne]
    nlinarith [hs2, hs3]
  shift_ortho s hs := by
    rw [Fin.sum_univ_four]
    rcases eq_or_ne s 1 with rfl | hne1
    · have h0 : (0 : Fin 4).val + 2 * 1 < 2 * 2 := by decide
      have h1 : (1 : Fin 4).val + 2 * 1 < 2 * 2 := by decide
      have h2 : ¬ ((2 : Fin 4).val + 2 * 1 < 2 * 2) := by decide
      have h3 : ¬ ((3 : Fin 4).val + 2 * 1 < 2 * 2) := by decide
      simp only [h0, h1, h2, h3, ↓reduceDIte, add_zero]
      have hidx0 : (⟨(0 : Fin 4).val + 2 * 1, h0⟩ : Fin 4) = 2 := Fin.ext (by simp)
      have hidx1 : (⟨(1 : Fin 4).val + 2 * 1, h1⟩ : Fin 4) = 3 := Fin.ext (by simp)
      rw [hidx0, hidx1]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have hne : Real.sqrt 2 ≠ 0 := by positivity
      have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      field_simp [hne]
      nlinarith [hs3]
    · have hs2 : 2 ≤ s := by omega
      have h0 : ¬ ((0 : Fin 4).val + 2 * s < 2 * 2) := by simp; omega
      have h1 : ¬ ((1 : Fin 4).val + 2 * s < 2 * 2) := by simp; omega
      have h2 : ¬ ((2 : Fin 4).val + 2 * s < 2 * 2) := by simp; omega
      have h3 : ¬ ((3 : Fin 4).val + 2 * s < 2 * 2) := by simp; omega
      simp only [h0, h1, h2, h3, ↓reduceDIte, add_zero]

theorem daubechies4Filter_coeffs_0 :
    daubechies4Filter.coeffs 0 = (1 + Real.sqrt 3) / (4 * Real.sqrt 2) := by
  rfl

theorem daubechies4Filter_coeffs_1 :
    daubechies4Filter.coeffs 1 = (3 + Real.sqrt 3) / (4 * Real.sqrt 2) := by
  rfl

theorem daubechies4Filter_coeffs_2 :
    daubechies4Filter.coeffs 2 = (3 - Real.sqrt 3) / (4 * Real.sqrt 2) := by
  rfl

theorem daubechies4Filter_coeffs_3 :
    daubechies4Filter.coeffs 3 = (1 - Real.sqrt 3) / (4 * Real.sqrt 2) := by
  rfl

theorem daubechies4Filter_l1Norm_lt_four : daubechies4Filter.l1Norm < 4 := by
  have hle := daubechies4Filter.l1Norm_le_sqrt_order
  have h4 : Real.sqrt (2 * (2 : ℕ) : ℝ) = 2 := by
    rw [show (2 * (2 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  linarith

/-! ### Wavelet kernel, shift, LCU, and multi-level/packet matrices -/

private theorem two_pow_succ_eq (r : ℕ) : 2 ^ (r + 1) = 2 * 2 ^ r :=
  pow_succ' 2 r

/-- The `2^{n-1} × 2^n` low-pass matrix `H_{ij} = h_{(j - 2i) mod 2^n}` (Eq. (2)). -/
def lowPassMatrix {K : ℕ} (w : WaveletFilter K) (n : ℕ) :
    Matrix (Fin (2 ^ (n - 1))) (Fin (2 ^ n)) ℂ :=
  Matrix.of fun i j =>
    (w.coeffExt ((j.val + 2 ^ n - (2 * i.val) % 2 ^ n) % 2 ^ n) : ℂ)

theorem lowPassMatrix_apply {K : ℕ} (w : WaveletFilter K) (n : ℕ)
    (i : Fin (2 ^ (n - 1))) (j : Fin (2 ^ n)) :
    lowPassMatrix w n i j =
      (w.coeffExt ((j.val + 2 ^ n - (2 * i.val) % 2 ^ n) % 2 ^ n) : ℂ) := by
  rfl

/-- The `2^{n-1} × 2^n` high-pass matrix `G_{ij} = g_{(j - 2i) mod 2^n}` (Eq. (2)). -/
def highPassMatrix {K : ℕ} (w : WaveletFilter K) (n : ℕ) :
    Matrix (Fin (2 ^ (n - 1))) (Fin (2 ^ n)) ℂ :=
  Matrix.of fun i j =>
    (w.highPassExt ((j.val + 2 ^ n - (2 * i.val) % 2 ^ n) % 2 ^ n) : ℂ)

theorem highPassMatrix_apply {K : ℕ} (w : WaveletFilter K) (n : ℕ)
    (i : Fin (2 ^ (n - 1))) (j : Fin (2 ^ n)) :
    highPassMatrix w n i j =
      (w.highPassExt ((j.val + 2 ^ n - (2 * i.val) % 2 ^ n) % 2 ^ n) : ℂ) := by
  rfl

/-- The `2^n × 2^n` single-level wavelet kernel matrix `W = [H; G]` (Eq. (2)). -/
def kernelMatrix {K : ℕ} (w : WaveletFilter K) (n : ℕ) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  Matrix.of fun i j =>
    if h : i.val < 2 ^ (n - 1) then
      lowPassMatrix w n ⟨i.val, h⟩ j
    else
      highPassMatrix w n ⟨i.val - 2 ^ (n - 1), by
        cases n with
        | zero => simp at h
        | succ m =>
          have hi := i.isLt
          have hp := two_pow_succ_eq m
          simp only [Nat.add_sub_cancel] at h ⊢
          omega⟩ j

theorem kernelMatrix_apply_lt {K : ℕ} (w : WaveletFilter K) (n : ℕ)
    (i j : Fin (2 ^ n)) (hi : i.val < 2 ^ (n - 1)) :
    kernelMatrix w n i j = lowPassMatrix w n ⟨i.val, hi⟩ j := by
  simp [kernelMatrix, hi]

theorem kernelMatrix_apply_ge {K : ℕ} (w : WaveletFilter K) {n : ℕ} (hn : 1 ≤ n)
    (i j : Fin (2 ^ n)) (hi : 2 ^ (n - 1) ≤ i.val) :
    kernelMatrix w n i j =
      highPassMatrix w n ⟨i.val - 2 ^ (n - 1), by
        have := i.isLt
        have : 2 ^ n = 2 * 2 ^ (n - 1) := by
          conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
        omega⟩ j := by
  have hnot : ¬ (i.val < 2 ^ (n - 1)) := by omega
  simp [kernelMatrix, hnot]

/-- Circular downshift permutation `S_n^↓ = ∑_j |j + 1 mod 2^n⟩⟨j|` (Eq. (4)). -/
def downshiftMatrix (n : ℕ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  Matrix.of fun i j => if i.val = (j.val + 1) % 2 ^ n then 1 else 0

theorem downshiftMatrix_apply (n : ℕ) (i j : Fin (2 ^ n)) :
    downshiftMatrix n i j = if i.val = (j.val + 1) % 2 ^ n then 1 else 0 := by
  rfl

/-- Circular upshift permutation `S_n^↑ = ∑_j |j - 1 mod 2^n⟩⟨j|` (Eq. (4)). -/
def upshiftMatrix (n : ℕ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  Matrix.of fun i j => if j.val = (i.val + 1) % 2 ^ n then 1 else 0

theorem upshiftMatrix_apply (n : ℕ) (i j : Fin (2 ^ n)) :
    upshiftMatrix n i j = if j.val = (i.val + 1) % 2 ^ n then 1 else 0 := by
  rfl

/-- The `r`-fold circular downshift `(S_n^↓)^r`: `|j⟩ ↦ |j + r mod 2^n⟩`. -/
def downshiftPowMatrix (n r : ℕ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  Matrix.of fun i j => if i.val = (j.val + r) % 2 ^ n then 1 else 0

theorem downshiftPowMatrix_apply (n r : ℕ) (i j : Fin (2 ^ n)) :
    downshiftPowMatrix n r i j = if i.val = (j.val + r) % 2 ^ n then 1 else 0 := by
  rfl

/-- The `r`-fold circular upshift `(S_n^↑)^r`: `|j⟩ ↦ |j - r mod 2^n⟩`. -/
def upshiftPowMatrix (n r : ℕ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  Matrix.of fun i j => if j.val = (i.val + r) % 2 ^ n then 1 else 0

theorem upshiftPowMatrix_apply (n r : ℕ) (i j : Fin (2 ^ n)) :
    upshiftPowMatrix n r i j = if j.val = (i.val + r) % 2 ^ n then 1 else 0 := by
  rfl

/-- Repaired upshift operator `USHIFT_n = (S_n^↑)^{K-1}` mapping `|j⟩ ↦ |j - (K-1) mod 2^n⟩`
(inverting `(S_{n-1}^↓)^{K-1}` in Eq. (6)–(8)). -/
def ushiftMatrix (K n : ℕ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  upshiftPowMatrix n (K - 1)

theorem ushiftMatrix_eq (K n : ℕ) : ushiftMatrix K n = upshiftPowMatrix n (K - 1) := by
  rfl

/-- Literal Eq. (7) operator `|j⟩ ↦ |j + (K - 1) mod 2^n⟩` (actually a downshift `(S_n^↓)^{K-1}`),
retained solely to state the counterexample in `KernelLCU.lean` and `## Formalization Notes`. -/
def literalUshiftMatrix (K n : ℕ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  downshiftPowMatrix n (K - 1)

theorem literalUshiftMatrix_eq (K n : ℕ) :
    literalUshiftMatrix K n = downshiftPowMatrix n (K - 1) := by
  rfl

/-- Modified high-pass block `G' := (S_{n-1}^↓)^{K-1} G` (Eq. (6)). -/
def modifiedHighPass {K : ℕ} (w : WaveletFilter K) (n : ℕ) :
    Matrix (Fin (2 ^ (n - 1))) (Fin (2 ^ n)) ℂ :=
  downshiftPowMatrix (n - 1) (K - 1) * highPassMatrix w n

theorem modifiedHighPass_eq {K : ℕ} (w : WaveletFilter K) (n : ℕ) :
    modifiedHighPass w n = downshiftPowMatrix (n - 1) (K - 1) * highPassMatrix w n := by
  rfl

/-- Modified kernel matrix `U = [H; G']` (Eq. (6)). -/
def modifiedKernelMatrix {K : ℕ} (w : WaveletFilter K) (n : ℕ) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  Matrix.of fun i j =>
    if h : i.val < 2 ^ (n - 1) then
      lowPassMatrix w n ⟨i.val, h⟩ j
    else
      modifiedHighPass w n ⟨i.val - 2 ^ (n - 1), by
        cases n with
        | zero => simp at h
        | succ m =>
          have hi := i.isLt
          have hp := two_pow_succ_eq m
          simp only [Nat.add_sub_cancel] at h ⊢
          omega⟩ j

theorem modifiedKernelMatrix_apply_lt {K : ℕ} (w : WaveletFilter K) (n : ℕ)
    (i j : Fin (2 ^ n)) (hi : i.val < 2 ^ (n - 1)) :
    modifiedKernelMatrix w n i j = lowPassMatrix w n ⟨i.val, hi⟩ j := by
  simp [modifiedKernelMatrix, hi]

theorem modifiedKernelMatrix_apply_ge {K : ℕ} (w : WaveletFilter K) {n : ℕ} (hn : 1 ≤ n)
    (i j : Fin (2 ^ n)) (hi : 2 ^ (n - 1) ≤ i.val) :
    modifiedKernelMatrix w n i j =
      modifiedHighPass w n ⟨i.val - 2 ^ (n - 1), by
        have := i.isLt
        have : 2 ^ n = 2 * 2 ^ (n - 1) := by
          conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
        omega⟩ j := by
  have hnot : ¬ (i.val < 2 ^ (n - 1)) := by omega
  simp [modifiedKernelMatrix, hnot]

/-- Permutation matrix `P_ℓ` of Eq. (10):
`P_ℓ = ∑_{r=0}^{N/2-1} (|r⟩⟨2r + ℓ mod N| + |N/2 + r⟩⟨2r + 1 - ℓ mod N|)`. -/
def permMatrixEll (n l : ℕ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  Matrix.of fun i j =>
    if i.val < 2 ^ (n - 1) then
      if j.val = (2 * i.val + l) % 2 ^ n then 1 else 0
    else
      if (j.val + l) % 2 ^ n = (2 * (i.val - 2 ^ (n - 1)) + 1) % 2 ^ n then 1 else 0

theorem permMatrixEll_apply_lt (n l : ℕ) (i j : Fin (2 ^ n)) (hi : i.val < 2 ^ (n - 1)) :
    permMatrixEll n l i j = if j.val = (2 * i.val + l) % 2 ^ n then 1 else 0 := by
  simp [permMatrixEll, hi]

theorem permMatrixEll_apply_ge (n l : ℕ) (i j : Fin (2 ^ n)) (hi : 2 ^ (n - 1) ≤ i.val) :
    permMatrixEll n l i j =
      if (j.val + l) % 2 ^ n = (2 * (i.val - 2 ^ (n - 1)) + 1) % 2 ^ n then 1 else 0 := by
  have hnot : ¬ (i.val < 2 ^ (n - 1)) := by omega
  simp [permMatrixEll, hnot]

/-- Diagonal operator `Z ⊗ I_{n-1}` acting as `+1` on the upper half (`i < 2^{n-1}`) and `-1`
on the lower half (`i ≥ 2^{n-1}`). -/
def pauliZTop (n : ℕ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  Matrix.diagonal fun i => if i.val < 2 ^ (n - 1) then 1 else -1

theorem pauliZTop_apply (n : ℕ) (i j : Fin (2 ^ n)) :
    pauliZTop n i j = if i = j then (if i.val < 2 ^ (n - 1) then 1 else -1) else 0 := by
  simp [pauliZTop, Matrix.diagonal_apply]

/-- The `ℓ`-th LCU unitary `U_ℓ` of Eq. (9): `P_ℓ` if `ℓ` is odd, `(Z ⊗ I_{n-1}) P_ℓ` if `ℓ`
is even. -/
def lcuUnitary (n l : ℕ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  if l % 2 = 1 then permMatrixEll n l else pauliZTop n * permMatrixEll n l

theorem lcuUnitary_odd (n l : ℕ) (hl : l % 2 = 1) :
    lcuUnitary n l = permMatrixEll n l := by
  simp [lcuUnitary, hl]

theorem lcuUnitary_even (n l : ℕ) (hl : l % 2 = 0) :
    lcuUnitary n l = pauliZTop n * permMatrixEll n l := by
  have hne : l % 2 ≠ 1 := by omega
  simp [lcuUnitary, hne]

/-- `|1⟩`-controlled block operator `Λ_1(V) = |0⟩⟨0| ⊗ I_k + |1⟩⟨1| ⊗ V` on `k + 1` qubits
(Eq. (8)), where the MSB is the control qubit. -/
def ctrlOneBlock (k : ℕ) (V : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ) :
    Matrix (Fin (2 ^ (k + 1))) (Fin (2 ^ (k + 1))) ℂ :=
  Matrix.of fun i j =>
    if hi : i.val < 2 ^ k then
      if i = j then 1 else 0
    else if hj : j.val < 2 ^ k then 0
    else V ⟨i.val - 2 ^ k, by have := i.isLt; have hp := two_pow_succ_eq k; omega⟩
           ⟨j.val - 2 ^ k, by have := j.isLt; have hp := two_pow_succ_eq k; omega⟩

theorem ctrlOneBlock_apply (k : ℕ) (V : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ)
    (i j : Fin (2 ^ (k + 1))) :
    ctrlOneBlock k V i j =
      if hi : i.val < 2 ^ k then
        if i = j then 1 else 0
      else if hj : j.val < 2 ^ k then 0
      else V ⟨i.val - 2 ^ k, by have := i.isLt; have := two_pow_succ_eq k; omega⟩
             ⟨j.val - 2 ^ k, by have := j.isLt; have := two_pow_succ_eq k; omega⟩ := by
  rfl

/-- `|0^s⟩`-controlled block operator `Λ_0^s(V) = |0^s⟩⟨0^s| ⊗ V + (I_s - |0^s⟩⟨0^s|) ⊗ I_k`
on `s + k` qubits (Section 3, Eq. L798), controlled on the top `s` qubits being all zero. -/
def ctrlZeroBlock (s k : ℕ) (V : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ) :
    Matrix (Fin (2 ^ (s + k))) (Fin (2 ^ (s + k))) ℂ :=
  Matrix.of fun i j =>
    if hi : i.val < 2 ^ k then
      if hj : j.val < 2 ^ k then V ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
    else
      if i = j then 1 else 0

theorem ctrlZeroBlock_apply (s k : ℕ) (V : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ)
    (i j : Fin (2 ^ (s + k))) :
    ctrlZeroBlock s k V i j =
      if hi : i.val < 2 ^ k then
        if hj : j.val < 2 ^ k then V ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
      else
        if i = j then 1 else 0 := by
  rfl

/-- Tensor block `I_s ⊗ V` on `s + k` qubits (Section 3, Eq. L806), applying `V` to the lower
`k` qubits for every assignment of the top `s` qubits. -/
def idTensorBlock (s k : ℕ) (V : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ) :
    Matrix (Fin (2 ^ (s + k))) (Fin (2 ^ (s + k))) ℂ :=
  Matrix.of fun i j =>
    if i.val / 2 ^ k = j.val / 2 ^ k then
      V ⟨i.val % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩
        ⟨j.val % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩
    else 0

theorem idTensorBlock_apply (s k : ℕ) (V : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ)
    (i j : Fin (2 ^ (s + k))) :
    idTensorBlock s k V i j =
      if i.val / 2 ^ k = j.val / 2 ^ k then
        V ⟨i.val % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩
          ⟨j.val % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩
      else 0 := by
  rfl

/-- Direct sum `A ⊕ B` of two `2^k × 2^k` matrices as a `2^{k+1} × 2^{k+1}` block-diagonal
matrix (Eqs. (22)–(23)). -/
def blockDirectSum {k : ℕ} (A B : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ) :
    Matrix (Fin (2 ^ (k + 1))) (Fin (2 ^ (k + 1))) ℂ :=
  Matrix.of fun i j =>
    if hi : i.val < 2 ^ k then
      if hj : j.val < 2 ^ k then A ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
    else if hj : j.val < 2 ^ k then 0
    else B ⟨i.val - 2 ^ k, by have := i.isLt; have hp := two_pow_succ_eq k; omega⟩
           ⟨j.val - 2 ^ k, by have := j.isLt; have hp := two_pow_succ_eq k; omega⟩

theorem blockDirectSum_apply {k : ℕ} (A B : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ)
    (i j : Fin (2 ^ (k + 1))) :
    blockDirectSum A B i j =
      if hi : i.val < 2 ^ k then
        if hj : j.val < 2 ^ k then A ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
      else if hj : j.val < 2 ^ k then 0
      else B ⟨i.val - 2 ^ k, by have := i.isLt; have := two_pow_succ_eq k; omega⟩
             ⟨j.val - 2 ^ k, by have := j.isLt; have := two_pow_succ_eq k; omega⟩ := by
  rfl

/-- The `d`-level multi-level QWT matrix `W_n^(d)` defined recursively by Eq. (22):
`W_n^(0) = I`, `W_n^(1) = W_n`, and `W_n^(d+1) = (W_{n-1}^(d) ⊕ I_{n-1}) W_n`. -/
def multilevelQWT {K : ℕ} (w : WaveletFilter K) :
    (n d : ℕ) → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ
  | _, 0 => 1
  | n, 1 => kernelMatrix w n
  | 0, _ + 2 => 1
  | n + 1, d + 2 => blockDirectSum (multilevelQWT w n (d + 1)) 1 * kernelMatrix w (n + 1)

theorem multilevelQWT_zero {K : ℕ} (w : WaveletFilter K) (n : ℕ) :
    multilevelQWT w n 0 = 1 := by
  cases n <;> rfl

theorem multilevelQWT_one {K : ℕ} (w : WaveletFilter K) (n : ℕ) :
    multilevelQWT w n 1 = kernelMatrix w n := by
  cases n <;> rfl

theorem multilevelQWT_succ_succ {K : ℕ} (w : WaveletFilter K) (n d : ℕ) :
    multilevelQWT w (n + 1) (d + 2) =
      blockDirectSum (multilevelQWT w n (d + 1)) 1 * kernelMatrix w (n + 1) := by
  rfl

/-- The `d`-level packet QWT matrix `P_n^(d)` defined recursively by Eq. (23):
`P_n^(0) = I`, `P_n^(1) = W_n`, and `P_n^(d+1) = (P_{n-1}^(d) ⊕ P_{n-1}^(d)) W_n`. -/
def packetQWT {K : ℕ} (w : WaveletFilter K) :
    (n d : ℕ) → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ
  | _, 0 => 1
  | n, 1 => kernelMatrix w n
  | 0, _ + 2 => 1
  | n + 1, d + 2 =>
    blockDirectSum (packetQWT w n (d + 1)) (packetQWT w n (d + 1)) * kernelMatrix w (n + 1)

theorem packetQWT_zero {K : ℕ} (w : WaveletFilter K) (n : ℕ) :
    packetQWT w n 0 = 1 := by
  cases n <;> rfl

theorem packetQWT_one {K : ℕ} (w : WaveletFilter K) (n : ℕ) :
    packetQWT w n 1 = kernelMatrix w n := by
  cases n <;> rfl

theorem packetQWT_succ_succ {K : ℕ} (w : WaveletFilter K) (n d : ℕ) :
    packetQWT w (n + 1) (d + 2) =
      blockDirectSum (packetQWT w n (d + 1)) (packetQWT w n (d + 1)) * kernelMatrix w (n + 1) := by
  rfl

/-- The `m`-qubit reflection about the all-zero state `R_m = 2 |0^m⟩⟨0^m| - I_m` (Section 2.3,
line 524). -/
def zeroReflectionMatrix (m : ℕ) : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ :=
  Matrix.diagonal fun i => if i.val = 0 then 1 else -1

theorem zeroReflectionMatrix_apply (m : ℕ) (i j : Fin (2 ^ m)) :
    zeroReflectionMatrix m i j = if i = j then (if i.val = 0 then 1 else -1) else 0 := by
  simp [zeroReflectionMatrix, Matrix.diagonal_apply]

/-- Literal operator `|0^m⟩⟨0^m| - I_m` from Lemma 3 (line 889), missing the factor of `2`;
retained solely to prove non-unitarity in `Arithmetic.lean` (`## Formalization Notes`). -/
def literalReflectTypoMatrix (m : ℕ) : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ :=
  Matrix.diagonal fun i => if i.val = 0 then 0 else -1

theorem literalReflectTypoMatrix_apply (m : ℕ) (i j : Fin (2 ^ m)) :
    literalReflectTypoMatrix m i j = if i = j then (if i.val = 0 then 0 else -1) else 0 := by
  simp [literalReflectTypoMatrix, Matrix.diagonal_apply]

/-- The `(m + 1)`-bit Toffoli matrix `Λ_1^m(X)` (Lemma 1, line 858), where qubits `0, …, m-1`
are controls and qubit `m` (MSB) is the target. -/
def multiToffoliMatrix (m : ℕ) : Matrix (Fin (2 ^ (m + 1))) (Fin (2 ^ (m + 1))) ℂ :=
  Matrix.of fun i j =>
    let ctrlMask := 2 ^ m - 1
    if j.val % 2 ^ m = ctrlMask then
      if i.val = (j.val + 2 ^ m) % 2 ^ (m + 1) then 1 else 0
    else
      if i = j then 1 else 0

theorem multiToffoliMatrix_apply (m : ℕ) (i j : Fin (2 ^ (m + 1))) :
    multiToffoliMatrix m i j =
      if j.val % 2 ^ m = 2 ^ m - 1 then
        if i.val = (j.val + 2 ^ m) % 2 ^ (m + 1) then 1 else 0
      else
        if i = j then 1 else 0 := by
  rfl

/-- Reindex a `2^n × 2^n` matrix on `Fin (2^n)` to a qubit-register matrix on `Fin n → Bool`
via `bitsEquivFin n`. -/
def ofFinMatrix {n : ℕ} (A : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  A.submatrix (bitsEquivFin n) (bitsEquivFin n)

@[simp] theorem ofFinMatrix_apply {n : ℕ} (A : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (y x : Fin n → Bool) :
    ofFinMatrix A y x = A (bitsEquivFin n y) (bitsEquivFin n x) := by
  rfl

theorem ofFinMatrix_one (n : ℕ) :
    ofFinMatrix (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) = 1 :=
  Matrix.submatrix_one_equiv (bitsEquivFin n)

theorem ofFinMatrix_mul {n : ℕ} (A B : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    ofFinMatrix (A * B) = ofFinMatrix A * ofFinMatrix B :=
  (Matrix.submatrix_mul_equiv A B (bitsEquivFin n) (bitsEquivFin n) (bitsEquivFin n)).symm

theorem ofFinMatrix_mem_unitaryGroup {n : ℕ} {A : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    (hA : A ∈ unitaryGroup (Fin (2 ^ n)) ℂ) :
    ofFinMatrix A ∈ unitaryGroup (Fin n → Bool) ℂ :=
  Matrix.submatrix_equiv_mem_unitary.mpr hA

/-- Promote a unitary `2^n × 2^n` matrix to a `Cslib.Quantum.Gate n`. -/
noncomputable def gateOfUnitary {n : ℕ} (A : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (hA : A ∈ unitaryGroup (Fin (2 ^ n)) ℂ) : Gate n :=
  ⟨ofFinMatrix A, ofFinMatrix_mem_unitaryGroup hA⟩

@[simp] theorem gateOfUnitary_coe {n : ℕ} (A : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (hA : A ∈ unitaryGroup (Fin (2 ^ n)) ℂ) :
    (gateOfUnitary A hA : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = ofFinMatrix A := by
  rfl

/-! ### Quantum gate sets, single-qubit rotations, and exact circuit semantics -/

/-- Gate set consisting solely of 3-qubit Toffoli gates (Lemma 1(I)). -/
noncomputable def ToffoliOnly : Set (Σ k, Gate k) :=
  {⟨3, Gate.toffoli⟩}

/-- Gate set of classical reversible gates `{NOT, CNOT, Toffoli}` (Lemma 4, Corollary 1). -/
noncomputable def ClassicalGates : Set (Σ k, Gate k) :=
  {⟨1, Gate.not⟩, ⟨2, Gate.cnot⟩, ⟨3, Gate.toffoli⟩}

/-- Gate set `{H, NOT, CNOT, Toffoli}` (Lemmas 2 and 3). -/
noncomputable def CliffordToffoliGates : Set (Σ k, Gate k) :=
  {⟨1, Gate.hadamard⟩, ⟨1, Gate.not⟩, ⟨2, Gate.cnot⟩, ⟨3, Gate.toffoli⟩}

/-- The full elementary gate set of Theorems 1–3 and Lemmas 1(II), 5, 6: all 1-qubit and
2-qubit unitary gates together with the 3-qubit Toffoli gate. -/
noncomputable def ElementaryGates : Set (Σ k, Gate k) :=
  {g | g.1 ≤ 2 ∨ g = ⟨3, Gate.toffoli⟩}

theorem mem_toffoliOnly_iff (g : Σ k, Gate k) : g ∈ ToffoliOnly ↔ g = ⟨3, Gate.toffoli⟩ := by
  rfl

theorem mem_classicalGates_iff (g : Σ k, Gate k) :
    g ∈ ClassicalGates ↔
      g = ⟨1, Gate.not⟩ ∨ g = ⟨2, Gate.cnot⟩ ∨ g = ⟨3, Gate.toffoli⟩ := by
  rfl

theorem mem_cliffordToffoliGates_iff (g : Σ k, Gate k) :
    g ∈ CliffordToffoliGates ↔
      g = ⟨1, Gate.hadamard⟩ ∨ g = ⟨1, Gate.not⟩ ∨ g = ⟨2, Gate.cnot⟩ ∨
        g = ⟨3, Gate.toffoli⟩ := by
  rfl

theorem mem_elementaryGates_iff (g : Σ k, Gate k) :
    g ∈ ElementaryGates ↔ g.1 ≤ 2 ∨ g = ⟨3, Gate.toffoli⟩ := by
  rfl

theorem toffoliOnly_subset_classical : ToffoliOnly ⊆ ClassicalGates := by
  intro g hg
  simp only [ToffoliOnly, Set.mem_singleton_iff] at hg
  simp [ClassicalGates, hg]

theorem classical_subset_cliffordToffoli : ClassicalGates ⊆ CliffordToffoliGates := by
  intro g hg
  simp only [ClassicalGates, CliffordToffoliGates, Set.mem_insert_iff, Set.mem_singleton_iff] at *
  tauto

theorem cliffordToffoli_subset_elementary : CliffordToffoliGates ⊆ ElementaryGates := by
  intro g hg
  simp only [CliffordToffoliGates, Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp [ElementaryGates]

/-- The real single-qubit rotation gate `R(θ) = [[cos θ, sin θ], [-sin θ, cos θ]]` (Eq. L664),
mapping `|0⟩ ↦ cos θ |0⟩ - sin θ |1⟩` and `|1⟩ ↦ sin θ |0⟩ + cos θ |1⟩`. -/
noncomputable def rotationGate (θ : ℝ) : Gate 1 :=
  ⟨Matrix.of fun y x =>
      match y 0, x 0 with
      | false, false => (Real.cos θ : ℂ)
      | false, true => (Real.sin θ : ℂ)
      | true, false => -(Real.sin θ : ℂ)
      | true, true => (Real.cos θ : ℂ), by
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.star_apply, Matrix.of_apply]
    let eqv1 : (Fin 1 → Bool) ≃ Bool := Equiv.funUnique (Fin 1) Bool
    have hsum : (∑ z : Fin 1 → Bool,
        (match y 0, z 0 with
         | false, false => (Real.cos θ : ℂ)
         | false, true => (Real.sin θ : ℂ)
         | true, false => -(Real.sin θ : ℂ)
         | true, true => (Real.cos θ : ℂ)) *
        star (match x 0, z 0 with
         | false, false => (Real.cos θ : ℂ)
         | false, true => (Real.sin θ : ℂ)
         | true, false => -(Real.sin θ : ℂ)
         | true, true => (Real.cos θ : ℂ))) =
        ∑ b : Bool,
        (match y 0, b with
         | false, false => (Real.cos θ : ℂ)
         | false, true => (Real.sin θ : ℂ)
         | true, false => -(Real.sin θ : ℂ)
         | true, true => (Real.cos θ : ℂ)) *
        star (match x 0, b with
         | false, false => (Real.cos θ : ℂ)
         | false, true => (Real.sin θ : ℂ)
         | true, false => -(Real.sin θ : ℂ)
         | true, true => (Real.cos θ : ℂ)) :=
      Fintype.sum_equiv eqv1 _ _ fun _ => rfl
    have heq : (y = x) ↔ y 0 = x 0 :=
      ⟨fun h => congrFun h 0, fun h => funext fun i => by rw [Fin.eq_zero i, h]⟩
    rw [hsum, Fintype.sum_bool, if_congr heq rfl rfl]
    have hcs : (Real.cos θ : ℂ) * (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * (Real.sin θ : ℂ) = 1 := by
      exact_mod_cast (by simpa [sq] using Real.cos_sq_add_sin_sq θ :
        Real.cos θ * Real.cos θ + Real.sin θ * Real.sin θ = 1)
    cases y 0 <;> cases x 0
    · simp only [↓reduceIte, Complex.star_def, Complex.conj_ofReal]
      linear_combination hcs
    · simp only [Bool.false_eq_true, ↓reduceIte, star_neg, Complex.star_def, Complex.conj_ofReal,
        mul_neg]
      ring
    · simp only [Bool.true_eq_false, ↓reduceIte, Complex.star_def, Complex.conj_ofReal, neg_mul]
      ring
    · simp only [↓reduceIte, star_neg, Complex.star_def, Complex.conj_ofReal, neg_mul, mul_neg,
        neg_neg]
      linear_combination hcs⟩

theorem rotationGate_apply (θ : ℝ) (y x : Fin 1 → Bool) :
    (rotationGate θ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      match y 0, x 0 with
      | false, false => (Real.cos θ : ℂ)
      | false, true => (Real.sin θ : ℂ)
      | true, false => -(Real.sin θ : ℂ)
      | true, true => (Real.cos θ : ℂ) := by
  rfl

/-- Single-qubit `R_z(φ) = diag(e^{-i φ / 2}, e^{i φ / 2})` rotation gate. -/
noncomputable def rotationZGate (φ : ℝ) : Gate 1 :=
  ⟨Matrix.of fun y x =>
      if y 0 = x 0 then
        if x 0 then Complex.exp (Complex.I * ((φ : ℂ) / 2))
        else Complex.exp (-(Complex.I * ((φ : ℂ) / 2)))
      else 0, by
    have hnorm : Complex.exp (Complex.I * ((φ : ℂ) / 2)) *
        (starRingEnd ℂ) (Complex.exp (Complex.I * ((φ : ℂ) / 2))) = 1 := by
      rw [← Complex.exp_conj, ← Complex.exp_add]
      have h0 : Complex.I * ((φ : ℂ) / 2) +
          (starRingEnd ℂ) (Complex.I * ((φ : ℂ) / 2)) = 0 := by
        simp only [map_mul, map_div₀, map_ofNat, Complex.conj_I, Complex.conj_ofReal]
        ring
      rw [h0, Complex.exp_zero]
    have hnorm' : Complex.exp (-(Complex.I * ((φ : ℂ) / 2))) *
        (starRingEnd ℂ) (Complex.exp (-(Complex.I * ((φ : ℂ) / 2)))) = 1 := by
      rw [← Complex.exp_conj, ← Complex.exp_add]
      have h0 : -(Complex.I * ((φ : ℂ) / 2)) +
          (starRingEnd ℂ) (-(Complex.I * ((φ : ℂ) / 2))) = 0 := by
        simp only [map_neg, map_mul, map_div₀, map_ofNat, Complex.conj_I, Complex.conj_ofReal]
        ring
      rw [h0, Complex.exp_zero]
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.star_apply, Matrix.of_apply]
    let eqv1 : (Fin 1 → Bool) ≃ Bool := Equiv.funUnique (Fin 1) Bool
    have hsum := Fintype.sum_equiv eqv1
      (fun z : Fin 1 → Bool =>
        (if y 0 = z 0 then
          if z 0 then Complex.exp (Complex.I * ((φ : ℂ) / 2))
          else Complex.exp (-(Complex.I * ((φ : ℂ) / 2)))
        else 0) *
        star (if x 0 = z 0 then
          if z 0 then Complex.exp (Complex.I * ((φ : ℂ) / 2))
          else Complex.exp (-(Complex.I * ((φ : ℂ) / 2)))
        else 0))
      (fun b : Bool =>
        (if y 0 = b then
          if b then Complex.exp (Complex.I * ((φ : ℂ) / 2))
          else Complex.exp (-(Complex.I * ((φ : ℂ) / 2)))
        else 0) *
        star (if x 0 = b then
          if b then Complex.exp (Complex.I * ((φ : ℂ) / 2))
          else Complex.exp (-(Complex.I * ((φ : ℂ) / 2)))
        else 0)) (fun _ => rfl)
    have heq : (y = x) ↔ y 0 = x 0 :=
      ⟨fun h => congrFun h 0, fun h => funext fun i => by rw [Fin.eq_zero i, h]⟩
    rw [hsum, Fintype.sum_bool, if_congr heq rfl rfl]
    cases y 0 <;> cases x 0
    · simp [hnorm']
    · simp
    · simp
    · simp [hnorm]⟩

theorem rotationZGate_apply (φ : ℝ) (y x : Fin 1 → Bool) :
    (rotationZGate φ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      if y 0 = x 0 then
        if x 0 then Complex.exp (Complex.I * ((φ : ℂ) / 2))
        else Complex.exp (-(Complex.I * ((φ : ℂ) / 2)))
      else 0 := by
  rfl

/-- Single-qubit phase gate `diag(1, e^{i φ})`. -/
noncomputable def phaseGate (φ : ℝ) : Gate 1 :=
  ⟨Matrix.of fun y x =>
      if y 0 = x 0 then (if x 0 then Complex.exp (Complex.I * (φ : ℂ)) else 1) else 0, by
    have hnorm : Complex.exp (Complex.I * (φ : ℂ)) *
        (starRingEnd ℂ) (Complex.exp (Complex.I * (φ : ℂ))) = 1 := by
      rw [← Complex.exp_conj, ← Complex.exp_add]
      have h0 : Complex.I * (φ : ℂ) + (starRingEnd ℂ) (Complex.I * (φ : ℂ)) = 0 := by
        simp [Complex.conj_I, Complex.conj_ofReal]
      rw [h0, Complex.exp_zero]
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.star_apply, Matrix.of_apply]
    let eqv1 : (Fin 1 → Bool) ≃ Bool := Equiv.funUnique (Fin 1) Bool
    have hsum := Fintype.sum_equiv eqv1
      (fun z : Fin 1 → Bool =>
        (if y 0 = z 0 then (if z 0 then Complex.exp (Complex.I * (φ : ℂ)) else 1) else 0) *
        star (if x 0 = z 0 then (if z 0 then Complex.exp (Complex.I * (φ : ℂ)) else 1) else 0))
      (fun b : Bool =>
        (if y 0 = b then (if b then Complex.exp (Complex.I * (φ : ℂ)) else 1) else 0) *
        star (if x 0 = b then (if b then Complex.exp (Complex.I * (φ : ℂ)) else 1) else 0))
      (fun _ => rfl)
    have heq : (y = x) ↔ y 0 = x 0 :=
      ⟨fun h => congrFun h 0, fun h => funext fun i => by rw [Fin.eq_zero i, h]⟩
    rw [hsum, Fintype.sum_bool, if_congr heq rfl rfl]
    cases y 0 <;> cases x 0
    · simp
    · simp
    · simp
    · simp [hnorm]⟩

theorem phaseGate_apply (φ : ℝ) (y x : Fin 1 → Bool) :
    (phaseGate φ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      if y 0 = x 0 then (if x 0 then Complex.exp (Complex.I * (φ : ℂ)) else 1) else 0 := by
  rfl

/-- Single-qubit global `-1` phase gate `-I_1`. -/
noncomputable def negIdGate : Gate 1 :=
  ⟨-(1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ), by
    rw [Matrix.mem_unitaryGroup_iff]
    simp⟩

theorem negIdGate_apply (y x : Fin 1 → Bool) :
    (negIdGate : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x = if y = x then -1 else 0 := by
  change (-(1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)) y x = _
  rw [Matrix.neg_apply, Matrix.one_apply]
  split_ifs <;> simp

/-- Adjoint (inverse) of a placed gate: replaces its unitary by its inverse on the same wires. -/
noncomputable def placedGateInv {n : ℕ} (g : PlacedGate n) : PlacedGate n :=
  ⟨g.arity, g.gate⁻¹, g.wires⟩

theorem placedGateInv_matrix {n : ℕ} (g : PlacedGate n) :
    (placedGateInv g).matrix = g.matrix⁻¹ :=
  map_inv (place g.wires) g.gate

/-- Adjoint (inverse) of a quantum circuit: reverses the gate order and inverts each gate. -/
noncomputable def circuitInv {n : ℕ} (C : Circuit n) : Circuit n :=
  C.reverse.map placedGateInv

theorem circuitInv_length {n : ℕ} (C : Circuit n) : (circuitInv C).length = C.length := by
  simp [circuitInv]

theorem circuitInv_matrix {n : ℕ} (C : Circuit n) :
    Circuit.matrix (circuitInv C) = (Circuit.matrix C)⁻¹ := by
  induction C with
  | nil => simp [circuitInv]
  | cons g C ih =>
    simp only [circuitInv, List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      Circuit.matrix_append, Circuit.matrix_cons, Circuit.matrix_nil, one_mul, _root_.mul_inv_rev]
    rw [← circuitInv, ih, placedGateInv_matrix]

theorem circuitInv_isOver_elementary {n : ℕ} {C : Circuit n}
    (hC : Circuit.IsOver ElementaryGates C) :
    Circuit.IsOver ElementaryGates (circuitInv C) := by
  intro g hg
  simp only [circuitInv, List.mem_map, List.mem_reverse] at hg
  obtain ⟨g₀, hg₀, rfl⟩ := hg
  have h0 := hC g₀ hg₀
  rcases h0 with har | htof
  · left; exact har
  · right
    rcases g₀ with ⟨ar, u, w⟩
    simp only [Sigma.mk.inj_iff] at htof
    obtain ⟨rfl, hu⟩ := htof
    have hu' : u = Gate.toffoli := eq_of_heq hu
    subst hu'
    simp only [placedGateInv, Sigma.mk.inj_iff, true_and, heq_eq_eq]
    have hmul : (Gate.toffoli.1 : Matrix _ _ ℂ) * (Gate.toffoli.1 : Matrix _ _ ℂ) = 1 := by
      ext y x
      rw [Matrix.mul_apply, Matrix.one_apply]
      have htof_apply (a b : Fin 3 → Bool) :
          (Gate.toffoli.1 : Matrix _ _ ℂ) a b =
            if a = Function.update b 2 (b 2 ^^ (b 0 && b 1)) then 1 else 0 :=
        Gate.ofPerm_apply _ a b
      simp_rw [htof_apply]
      rw [Finset.sum_eq_single (Function.update x 2 (x 2 ^^ (x 0 && x 1)))]
      · simp
      · intro z _ hz; simp [hz]
      · simp
    have hinv_eq : Gate.toffoli * Gate.toffoli = 1 := Subtype.ext hmul
    exact inv_eq_of_mul_eq_one_left hinv_eq

/-- Combine three disjoint bit-string registers `(x : Fin n → Bool, y : Fin a → Bool,
z : Fin b → Bool)` into a single `(n + a + b)`-qubit basis string:
system qubits at `0 .. n - 1`, ancilla qubits at `n .. n + a - 1`, borrowed qubits at
`n + a .. n + a + b - 1`. -/
def combineRegs {n a b : ℕ} (x : Fin n → Bool) (y : Fin a → Bool) (z : Fin b → Bool) :
    Fin (n + a + b) → Bool :=
  fun i =>
    if h1 : i.val < n then x ⟨i.val, h1⟩
    else if h2 : i.val < n + a then y ⟨i.val - n, by omega⟩
    else z ⟨i.val - (n + a), by omega⟩

theorem combineRegs_sys {n a b : ℕ} (x : Fin n → Bool) (y : Fin a → Bool) (z : Fin b → Bool)
    (i : Fin n) : combineRegs x y z ⟨i.val, by omega⟩ = x i := by
  simp [combineRegs, i.isLt]

theorem combineRegs_anc {n a b : ℕ} (x : Fin n → Bool) (y : Fin a → Bool) (z : Fin b → Bool)
    (i : Fin a) : combineRegs x y z ⟨n + i.val, by omega⟩ = y i := by
  have h1 : ¬ (n + i.val < n) := by omega
  have h2 : n + i.val < n + a := by omega
  simp [combineRegs, h1, h2]

theorem combineRegs_borr {n a b : ℕ} (x : Fin n → Bool) (y : Fin a → Bool) (z : Fin b → Bool)
    (i : Fin b) : combineRegs x y z ⟨n + a + i.val, by omega⟩ = z i := by
  have h1 : ¬ (n + a + i.val < n) := by omega
  have h2 : ¬ (n + a + i.val < n + a) := by omega
  simp [combineRegs, h1, h2]

theorem combineRegs_eq_iff {n a b : ℕ} {x₁ x₂ : Fin n → Bool} {y₁ y₂ : Fin a → Bool}
    {z₁ z₂ : Fin b → Bool} :
    combineRegs x₁ y₁ z₁ = combineRegs x₂ y₂ z₂ ↔ x₁ = x₂ ∧ y₁ = y₂ ∧ z₁ = z₂ := by
  constructor
  · intro h
    refine ⟨funext fun i => ?_, funext fun i => ?_, funext fun i => ?_⟩
    · have := congrFun h ⟨i.val, by omega⟩
      rwa [combineRegs_sys, combineRegs_sys] at this
    · have := congrFun h ⟨n + i.val, by omega⟩
      rwa [combineRegs_anc, combineRegs_anc] at this
    · have := congrFun h ⟨n + a + i.val, by omega⟩
      rwa [combineRegs_borr, combineRegs_borr] at this
  · rintro ⟨rfl, rfl, rfl⟩; rfl

theorem combineRegs_update_sys {n a b : ℕ} (x : Fin n → Bool) (y : Fin a → Bool)
    (z : Fin b → Bool) (i : Fin n) (v : Bool) :
    Function.update (combineRegs x y z) ⟨i.val, by omega⟩ v =
      combineRegs (Function.update x i v) y z := by
  funext j
  by_cases hj : j = ⟨i.val, by omega⟩
  · subst hj
    rw [Function.update_self, combineRegs_sys, Function.update_self]
  · rw [Function.update_of_ne hj]
    dsimp only [combineRegs]
    by_cases h1 : j.val < n
    · simp only [h1, ↓reduceDIte]
      have hne : (⟨j.val, h1⟩ : Fin n) ≠ i := fun h =>
        hj (Fin.ext (by simpa using congrArg Fin.val h))
      rw [Function.update_of_ne hne]
    · simp [h1]

/-- Exact implementation of an `n`-qubit unitary `U` by a circuit `C` on `n + a + b` qubits
using `a` ancilla qubits (starting and ending in `|0^a⟩`) and `b` borrowed qubits (starting
and ending in an arbitrary basis state `|g⟩`, hence by linearity any state). -/
def ImplementsWithAncillaBorrowed (n a b : ℕ) (U : Gate n) (C : Circuit (n + a + b)) : Prop :=
  ∀ (x : Fin n → Bool) (g : Fin b → Bool),
    Circuit.eval C (ket (combineRegs x (fun _ => false) g)) =
      ∑ y : Fin n → Bool,
        (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y x •
          ket (combineRegs y (fun _ => false) g)

theorem implementsWithAncillaBorrowed_iff {n a b : ℕ} {U : Gate n} {C : Circuit (n + a + b)} :
    ImplementsWithAncillaBorrowed n a b U C ↔
      ∀ (x : Fin n → Bool) (g : Fin b → Bool),
        Circuit.eval C (ket (combineRegs x (fun _ => false) g)) =
          ∑ y : Fin n → Bool,
            (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y x •
              ket (combineRegs y (fun _ => false) g) := by
  rfl

/-- Exact implementation of an `n`-qubit unitary `U` up to a global scalar phase `phase` using
`a` ancilla qubits and `b` borrowed qubits (used in Lemma 3 / Eq. (27) with `phase = -1`). -/
def ImplementsUpToPhase (n a b : ℕ) (phase : ℂ) (U : Gate n) (C : Circuit (n + a + b)) : Prop :=
  ∀ (x : Fin n → Bool) (g : Fin b → Bool),
    Circuit.eval C (ket (combineRegs x (fun _ => false) g)) =
      phase • ∑ y : Fin n → Bool,
        (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y x •
          ket (combineRegs y (fun _ => false) g)

theorem implementsUpToPhase_iff {n a b : ℕ} {phase : ℂ} {U : Gate n} {C : Circuit (n + a + b)} :
    ImplementsUpToPhase n a b phase U C ↔
      ∀ (x : Fin n → Bool) (g : Fin b → Bool),
        Circuit.eval C (ket (combineRegs x (fun _ => false) g)) =
          phase • ∑ y : Fin n → Bool,
            (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y x •
              ket (combineRegs y (fun _ => false) g) := by
  rfl

/-- Exact implementation of an `n`-qubit unitary `U` using `a` ancilla qubits and zero external
borrowed qubits (`b = 0`). -/
def ImplementsWithAncilla (n a : ℕ) (U : Gate n) (C : Circuit (n + a)) : Prop :=
  ImplementsWithAncillaBorrowed n a 0 U C

theorem implementsWithAncilla_iff {n a : ℕ} {U : Gate n} {C : Circuit (n + a)} :
    ImplementsWithAncilla n a U C ↔ ImplementsWithAncillaBorrowed n a 0 U C := by
  rfl

/-- Exact preparation of an `m`-qubit state `ψ` from `|0^m⟩` using `a` ancilla qubits and `b`
borrowed qubits (used for `linprep`, `prep`, and `unprep` in Lemma 5). -/
def PreparesWithAncillaBorrowed (m a b : ℕ) (ψ : Qubits m) (C : Circuit (m + a + b)) : Prop :=
  ∀ g : Fin b → Bool,
    Circuit.eval C (ket (combineRegs (fun _ => false) (fun _ => false) g)) =
      ∑ y : Fin m → Bool, ψ.ofLp y • ket (combineRegs y (fun _ => false) g)

theorem preparesWithAncillaBorrowed_iff {m a b : ℕ} {ψ : Qubits m} {C : Circuit (m + a + b)} :
    PreparesWithAncillaBorrowed m a b ψ C ↔
      ∀ g : Fin b → Bool,
        Circuit.eval C (ket (combineRegs (fun _ => false) (fun _ => false) g)) =
          ∑ y : Fin m → Bool, ψ.ofLp y • ket (combineRegs y (fun _ => false) g) := by
  rfl

/-- Count the number of placed gates in a circuit whose unplaced gate equals `G`. -/
noncomputable def countGate {n k : ℕ} (G : Gate k) (C : Circuit n) : ℕ :=
  C.countP fun pg => by
    classical
    exact decide (⟨pg.arity, pg.gate⟩ = (⟨k, G⟩ : Σ j, Gate j))

theorem countGate_nil {n k : ℕ} (G : Gate k) : countGate G ([] : Circuit n) = 0 := by
  simp [countGate]

theorem countGate_cons {n k : ℕ} (G : Gate k) (pg : PlacedGate n) (C : Circuit n) :
    countGate G (pg :: C) =
      countGate G C +
        if (⟨pg.arity, pg.gate⟩ : Σ j, Gate j) = ⟨k, G⟩ then 1 else 0 := by
  by_cases h : (⟨pg.arity, pg.gate⟩ : Σ j, Gate j) = ⟨k, G⟩
  · simp [countGate, h]
  · simp [countGate, h]

theorem countGate_append {n k : ℕ} (G : Gate k) (C D : Circuit n) :
    countGate G (C ++ D) = countGate G C + countGate G D := by
  simp [countGate, List.countP_append]

theorem countGate_le_length {n k : ℕ} (G : Gate k) (C : Circuit n) :
    countGate G C ≤ C.length := by
  exact List.countP_le_length

end Papers.arxiv_2309_09350
