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

public import Papers.arxiv_2309_09350.KernelLCU
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Probabilistic LCU Implementation and Exact Oblivious Amplitude Amplification (`arXiv:2309.09350`)

This module formalizes Sections 2.2 and 2.3 of Bagherimehrab and Aspuru-Guzik,
*Efficient Quantum Algorithm for All Quantum Wavelet Transforms* (`arXiv:2309.09350`):

* The ancilla state-preparation vectors `|prep⟩`, `|unprep⟩`, and `|linprep⟩` (Eqs. (11), (16))
  and the `SELECT` unitary (Eq. (12)).
* The probabilistic LCU projections (Eqs. (12)–(15)) and the linear-preparation projection
  (Eq. (17)), together with a counterexample showing that Eq. (17)'s exact success amplitude is
  `2^{-m/2}` rather than `1 / √M` whenever `M` is not a power of two (Case-1 note).
* Exact Oblivious Amplitude Amplification (Kothari's Lemma 2.2, Section 2.3) and amplitude
  reduction via a single rotation angle `θ_red` so that `t = oaaRounds s` iterations succeed with
  exact probability `1`.
* Explicit round bounds `oaaRounds s ≤ 3` when `1/4 < s` and `oaaRounds s ≤ 2` when `31/100 < s`,
  together with the Golay–Rudin–Shapiro orthogonal wavelet family proving that arbitrary orthogonal
  wavelet filters of order `M = 2^{2r+1}` attain `h = √M = 2^r √2` (so `1/h < 1/4` already at
  `M = 32`, establishing that `1/h > 1/4` is a genuine filter-family hypothesis rather than a
  universal identity across all orthogonal wavelets).

## Main definitions

* `prepState`, `unprepState`, `linprepState`, `uniformState`: `m`-qubit ancilla states for LCU.
* `sysBits`, `ancBits`, `combine2`, `selectMatrix`, `selectGate`: `SELECT = ∑_ℓ U_ℓ ⊗ |ℓ⟩⟨ℓ|`.
* `ancZeroProj`, `ancZeroReflect`: orthogonal projection `I_n ⊗ |0^m⟩⟨0^m|` and reflection
  `2 (I_n ⊗ |0^m⟩⟨0^m|) - I`.
* `oaaRounds`, `oaaReductionAngle`: exact round count `t(s)` and amplitude-reduction angle.
* `golaySeqP`, `golaySeqQ`, `rudinShapiroFilter`: orthogonal wavelet filters of order `2^{2r+1}`
  with `ℓ₁`-norm `2^r √2`.

## Main results

* `prep_select_unprep_proj`, `linprep_select_hadamard_proj`: Eqs. (13) and (17) (exact).
* `linprep_success_amp_ne_inv_sqrt_order`: counterexample to `1 / √M` at `M = 6, m = 3`.
* `oblivious_amplitude_amplification`: exact 2D rotation formula for `(-V R V⁻¹ R)^t (V x)`.
* `oaa_exact_unitary`: exact implementation of `U` when `(2t + 1) γ = π / 2`.
* `oaaRounds_le_three_of_gt_quarter`, `oaaRounds_le_two_of_gt_31_100`: concrete round bounds.
* `rudinShapiroFilter_l1Norm`, `rudinShapiro_l1Norm_gt_four`: counterexample to universal
  `1 / h > 1 / 4`.
-/

public section

namespace Papers.arxiv_2309_09350

open Cslib.Quantum Matrix Finset

/-! ### Register splitting helpers on `n + m` qubits -/

/-- Extract the first `n` system bits from an `(n + m)`-bit string. -/
def sysBits {n m : ℕ} (z : Fin (n + m) → Bool) : Fin n → Bool :=
  fun i => z ⟨i.val, by omega⟩

theorem sysBits_apply {n m : ℕ} (z : Fin (n + m) → Bool) (i : Fin n) :
    sysBits z i = z ⟨i.val, by omega⟩ := by
  rfl

/-- Extract the last `m` ancilla bits from an `(n + m)`-bit string. -/
def ancBits {n m : ℕ} (z : Fin (n + m) → Bool) : Fin m → Bool :=
  fun i => z ⟨n + i.val, by omega⟩

theorem ancBits_apply {n m : ℕ} (z : Fin (n + m) → Bool) (i : Fin m) :
    ancBits z i = z ⟨n + i.val, by omega⟩ := by
  rfl

/-- Concatenate an `n`-bit system string and an `m`-bit ancilla string. -/
def combine2 {n m : ℕ} (x : Fin n → Bool) (y : Fin m → Bool) : Fin (n + m) → Bool :=
  combineRegs (b := 0) x y Fin.elim0

@[simp] theorem sysBits_combine2 {n m : ℕ} (x : Fin n → Bool) (y : Fin m → Bool) :
    sysBits (combine2 x y) = x := by
  funext i; exact combineRegs_sys x y Fin.elim0 i

@[simp] theorem ancBits_combine2 {n m : ℕ} (x : Fin n → Bool) (y : Fin m → Bool) :
    ancBits (combine2 x y) = y := by
  funext i; exact combineRegs_anc x y Fin.elim0 i

@[simp] theorem combine2_sysBits_ancBits {n m : ℕ} (z : Fin (n + m) → Bool) :
    combine2 (sysBits z) (ancBits z) = z := by
  funext i
  by_cases h1 : i.val < n
  · have hi : i = ⟨(⟨i.val, h1⟩ : Fin n).val, by omega⟩ := Fin.ext rfl
    rw [hi, combine2, combineRegs_sys]
    rfl
  · have hi : i = ⟨n + (⟨i.val - n, by have := i.isLt; omega⟩ : Fin m).val, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hi, combine2, combineRegs_anc]
    dsimp [ancBits]

/-- Equivalence splitting `(Fin (n + m) → Bool)` into `(Fin n → Bool) × (Fin m → Bool)`. -/
def split2Equiv (n m : ℕ) : (Fin (n + m) → Bool) ≃ (Fin n → Bool) × (Fin m → Bool) where
  toFun z := (sysBits z, ancBits z)
  invFun p := combine2 p.1 p.2
  left_inv z := combine2_sysBits_ancBits z
  right_inv p := Prod.ext (sysBits_combine2 p.1 p.2) (ancBits_combine2 p.1 p.2)

/-- Tensor product `ψ ⊗ φ` in `Qubits (n + m)` via `sysBits` / `ancBits`. -/
noncomputable def tensorQubits {n m : ℕ} (ψ : Qubits n) (φ : Qubits m) : Qubits (n + m) :=
  WithLp.toLp 2 fun z => ψ.ofLp (sysBits z) * φ.ofLp (ancBits z)

@[simp] theorem tensorQubits_apply {n m : ℕ} (ψ : Qubits n) (φ : Qubits m)
    (z : Fin (n + m) → Bool) :
    (tensorQubits ψ φ).ofLp z = ψ.ofLp (sysBits z) * φ.ofLp (ancBits z) := by
  rfl

theorem tensorQubits_ket {n m : ℕ} (x : Fin n → Bool) (y : Fin m → Bool) :
    tensorQubits (ket x) (ket y) = ket (combine2 x y) := by
  ext z
  simp only [tensorQubits_apply, ket_apply]
  have hiff : z = combine2 x y ↔ sysBits z = x ∧ ancBits z = y := by
    constructor
    · rintro rfl; exact ⟨sysBits_combine2 x y, ancBits_combine2 x y⟩
    · rintro ⟨hx, hy⟩; rw [← combine2_sysBits_ancBits z, hx, hy]
  rw [if_congr hiff rfl rfl]
  by_cases hx : sysBits z = x <;> by_cases hy : ancBits z = y <;> simp [hx, hy]

theorem tensorQubits_linear_left {n m : ℕ} (c : ℂ) (ψ₁ ψ₂ : Qubits n) (φ : Qubits m) :
    tensorQubits (c • ψ₁ + ψ₂) φ = c • tensorQubits ψ₁ φ + tensorQubits ψ₂ φ := by
  ext z; simp [add_mul, mul_assoc]

/-! ### Ancilla state-preparation vectors (Section 2.2, Eqs. (11) & (16)) -/

/-- State `|prep⟩ = ∑_{ℓ=0}^{M-1} √(|h_ℓ| / h) |ℓ⟩` (Eq. (11) of `main.tex`). -/
noncomputable def prepState {K : ℕ} (w : WaveletFilter K) (m : ℕ) : Qubits m :=
  WithLp.toLp 2 fun x =>
    let l := bitsToNat x
    if h : l < 2 * K then
      (Real.sqrt (|w.coeffs ⟨l, h⟩| / w.l1Norm) : ℂ)
    else 0

theorem prepState_apply {K : ℕ} (w : WaveletFilter K) (m : ℕ) (x : Fin m → Bool) :
    (prepState w m).ofLp x =
      if h : bitsToNat x < 2 * K then
        (Real.sqrt (|w.coeffs ⟨bitsToNat x, h⟩| / w.l1Norm) : ℂ)
      else 0 := by
  rfl

/-- State `|unprep⟩ = ∑_{ℓ=0}^{M-1} sgn(h_ℓ) √(|h_ℓ| / h) |ℓ⟩` (Eq. (11) of `main.tex`). -/
noncomputable def unprepState {K : ℕ} (w : WaveletFilter K) (m : ℕ) : Qubits m :=
  WithLp.toLp 2 fun x =>
    let l := bitsToNat x
    if h : l < 2 * K then
      (((if 0 ≤ w.coeffs ⟨l, h⟩ then (1 : ℝ) else -1) *
        Real.sqrt (|w.coeffs ⟨l, h⟩| / w.l1Norm) : ℝ) : ℂ)
    else 0

theorem unprepState_apply {K : ℕ} (w : WaveletFilter K) (m : ℕ) (x : Fin m → Bool) :
    (unprepState w m).ofLp x =
      if h : bitsToNat x < 2 * K then
        (((if 0 ≤ w.coeffs ⟨bitsToNat x, h⟩ then (1 : ℝ) else -1) *
          Real.sqrt (|w.coeffs ⟨bitsToNat x, h⟩| / w.l1Norm) : ℝ) : ℂ)
      else 0 := by
  rfl

/-- Linear-preparation state `|linprep⟩ = ∑_{ℓ=0}^{M-1} h_ℓ |ℓ⟩` (Eq. (16) of `main.tex`). -/
noncomputable def linprepState {K : ℕ} (w : WaveletFilter K) (m : ℕ) : Qubits m :=
  WithLp.toLp 2 fun x =>
    if h : bitsToNat x < 2 * K then (w.coeffs ⟨bitsToNat x, h⟩ : ℂ) else 0

theorem linprepState_apply {K : ℕ} (w : WaveletFilter K) (m : ℕ) (x : Fin m → Bool) :
    (linprepState w m).ofLp x =
      if h : bitsToNat x < 2 * K then (w.coeffs ⟨bitsToNat x, h⟩ : ℂ) else 0 := by
  rfl

/-- Uniform superposition state `H^{⊗ m} |0^m⟩ = 2^{-m/2} ∑_x |x⟩`. -/
noncomputable def uniformState (m : ℕ) : Qubits m :=
  WithLp.toLp 2 fun _ => ((Real.sqrt (2 ^ m : ℝ))⁻¹ : ℂ)

theorem uniformState_apply (m : ℕ) (x : Fin m → Bool) :
    (uniformState m).ofLp x = ((Real.sqrt (2 ^ m : ℝ))⁻¹ : ℂ) := by
  rfl

private theorem sum_bits_eq_sum_fin {α : Type*} [AddCommMonoid α] {m M : ℕ} (hM : M ≤ 2 ^ m)
    (f : Fin M → α) :
    (∑ x : Fin m → Bool, if h : bitsToNat x < M then f ⟨bitsToNat x, h⟩ else 0) =
      ∑ l : Fin M, f l := by
  rw [← Fintype.sum_equiv (bitsEquivFin m).symm
    (fun k : Fin (2 ^ m) => if h : k.val < M then f ⟨k.val, h⟩ else 0)
    (fun x : Fin m → Bool => if h : bitsToNat x < M then f ⟨bitsToNat x, h⟩ else 0)
    (fun k => by simp [bitsToNat_natToBits_of_lt k.isLt])]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin (2 ^ m) => k.val < M)]
  have h0 : (∑ k ∈ Finset.univ.filter (fun k : Fin (2 ^ m) => ¬ k.val < M),
      if h : k.val < M then f ⟨k.val, h⟩ else 0) = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    simp [hk]
  rw [h0, add_zero]
  symm
  refine Finset.sum_nbij (fun l : Fin M => (⟨l.val, by omega⟩ : Fin (2 ^ m)))
    (fun l _ => by simp [l.isLt])
    (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
    (fun k hk => by
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hk
      exact ⟨⟨k.val, hk⟩, Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext rfl⟩)
    (fun l _ => by simp [l.isLt])

theorem norm_prepState {K : ℕ} (w : WaveletFilter K) {m : ℕ} (hM : 2 * K ≤ 2 ^ m) :
    ‖prepState w m‖ = 1 := by
  have hsq : ‖prepState w m‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : (∑ x : Fin m → Bool, ‖(prepState w m).ofLp x‖ ^ 2) =
        ∑ x : Fin m → Bool,
          if h : bitsToNat x < 2 * K then |w.coeffs ⟨bitsToNat x, h⟩| / w.l1Norm else 0 := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [prepState_apply]
      split_ifs with h
      · rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          Real.sq_sqrt (div_nonneg (abs_nonneg _) (le_of_lt w.l1Norm_pos))]
      · simp
    rw [hterm, sum_bits_eq_sum_fin hM (fun l => |w.coeffs l| / w.l1Norm), ← Finset.sum_div,
      ← w.l1Norm_eq, div_self (ne_of_gt w.l1Norm_pos)]
  have hnn : 0 ≤ ‖prepState w m‖ := norm_nonneg _
  nlinarith

theorem norm_unprepState {K : ℕ} (w : WaveletFilter K) {m : ℕ} (hM : 2 * K ≤ 2 ^ m) :
    ‖unprepState w m‖ = 1 := by
  have hsq : ‖unprepState w m‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : (∑ x : Fin m → Bool, ‖(unprepState w m).ofLp x‖ ^ 2) =
        ∑ x : Fin m → Bool,
          if h : bitsToNat x < 2 * K then |w.coeffs ⟨bitsToNat x, h⟩| / w.l1Norm else 0 := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [unprepState_apply]
      by_cases h : bitsToNat x < 2 * K
      · simp only [h, ↓reduceDIte]
        rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow,
          Real.sq_sqrt (div_nonneg (abs_nonneg _) (le_of_lt w.l1Norm_pos))]
        split_ifs <;> norm_num
      · simp [h]
    rw [hterm, sum_bits_eq_sum_fin hM (fun l => |w.coeffs l| / w.l1Norm), ← Finset.sum_div,
      ← w.l1Norm_eq, div_self (ne_of_gt w.l1Norm_pos)]
  have hnn : 0 ≤ ‖unprepState w m‖ := norm_nonneg _
  nlinarith

theorem norm_linprepState {K : ℕ} (w : WaveletFilter K) {m : ℕ} (hM : 2 * K ≤ 2 ^ m) :
    ‖linprepState w m‖ = 1 := by
  have hsq : ‖linprepState w m‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : (∑ x : Fin m → Bool, ‖(linprepState w m).ofLp x‖ ^ 2) =
        ∑ x : Fin m → Bool,
          if h : bitsToNat x < 2 * K then w.coeffs ⟨bitsToNat x, h⟩ ^ 2 else 0 := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [linprepState_apply]
      split_ifs with h
      · rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
      · simp
    rw [hterm, sum_bits_eq_sum_fin hM (fun l => w.coeffs l ^ 2), w.sum_sq_eq_one]
  have hnn : 0 ≤ ‖linprepState w m‖ := norm_nonneg _
  nlinarith

theorem norm_uniformState (m : ℕ) : ‖uniformState m‖ = 1 := by
  have hsq : ‖uniformState m‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hpos : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
    have hterm (x : Fin m → Bool) : ‖(uniformState m).ofLp x‖ ^ 2 = ((2 ^ m : ℝ))⁻¹ := by
      rw [uniformState_apply, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
        Real.sq_sqrt (le_of_lt hpos)]
    simp_rw [hterm]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool,
      Finset.prod_const, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact mul_inv_cancel₀ (ne_of_gt hpos)
  have hnn : 0 ≤ ‖uniformState m‖ := norm_nonneg _
  nlinarith

/-! ### The `SELECT` unitary (Eq. (12)) and probabilistic LCU projections (Eqs. (13)–(17)) -/

/-- Matrix of `SELECT = ∑_ℓ U_ℓ ⊗ |ℓ⟩⟨ℓ|` on `(n + m)` qubits (system first, ancilla second). -/
def selectMatrix (n m : ℕ) : Matrix (Fin (n + m) → Bool) (Fin (n + m) → Bool) ℂ :=
  Matrix.of fun y x =>
    if ancBits y = ancBits x then
      ofFinMatrix (lcuUnitary n (bitsToNat (ancBits x))) (sysBits y) (sysBits x)
    else 0

theorem selectMatrix_apply (n m : ℕ) (y x : Fin (n + m) → Bool) :
    selectMatrix n m y x =
      if ancBits y = ancBits x then
        ofFinMatrix (lcuUnitary n (bitsToNat (ancBits x))) (sysBits y) (sysBits x)
      else 0 := by
  rfl

theorem selectMatrix_mem_unitaryGroup {n : ℕ} (m : ℕ) (hn : 1 ≤ n) :
    selectMatrix n m ∈ unitaryGroup (Fin (n + m) → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose]
  ext y x
  rw [Matrix.mul_apply, Matrix.one_apply]
  rw [← Fintype.sum_equiv (split2Equiv n m).symm
    (fun p : (Fin n → Bool) × (Fin m → Bool) =>
      selectMatrix n m y (combine2 p.1 p.2) * (selectMatrix n m)ᴴ (combine2 p.1 p.2) x)
    (fun z => selectMatrix n m y z * (selectMatrix n m)ᴴ z x)
    (fun _ => rfl), Fintype.sum_prod_type_right]
  by_cases ha : ancBits y = ancBits x
  · rw [Finset.sum_eq_single (ancBits x)]
    · have hU := ofFinMatrix_mem_unitaryGroup (lcuUnitary_mem_unitaryGroup n
        (bitsToNat (ancBits x)) hn)
      have hUU : ofFinMatrix (lcuUnitary n (bitsToNat (ancBits x))) *
          (ofFinMatrix (lcuUnitary n (bitsToNat (ancBits x))))ᴴ = 1 := by
        rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose] at hU; exact hU
      have hrow := congrFun (congrFun hUU (sysBits y)) (sysBits x)
      rw [Matrix.mul_apply, Matrix.one_apply] at hrow
      have hsum : (∑ s : Fin n → Bool,
          selectMatrix n m y (combine2 s (ancBits x)) *
            (selectMatrix n m)ᴴ (combine2 s (ancBits x)) x) =
          ∑ s : Fin n → Bool,
            ofFinMatrix (lcuUnitary n (bitsToNat (ancBits x))) (sysBits y) s *
              (ofFinMatrix (lcuUnitary n (bitsToNat (ancBits x))))ᴴ s (sysBits x) := by
        refine Finset.sum_congr rfl fun s _ => ?_
        simp only [conjTranspose_apply, selectMatrix_apply, ancBits_combine2, sysBits_combine2, ha,
          ↓reduceIte]
      rw [hsum, hrow]
      have hiff : sysBits y = sysBits x ↔ y = x := by
        constructor
        · intro hs; rw [← combine2_sysBits_ancBits y, ← combine2_sysBits_ancBits x, hs, ha]
        · rintro rfl; rfl
      rw [if_congr hiff rfl rfl]
    · intro b _ hb
      refine Finset.sum_eq_zero fun s _ => ?_
      simp only [conjTranspose_apply, selectMatrix_apply, ancBits_combine2]
      have hne : ancBits x ≠ b := Ne.symm hb
      simp [hne]
    · simp
  · have hne : y ≠ x := fun h => ha (congrArg ancBits h)
    simp only [hne, ↓reduceIte]
    refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun s _ => ?_
    simp only [conjTranspose_apply, selectMatrix_apply, ancBits_combine2]
    by_cases h1 : ancBits y = b
    · have h2 : ancBits x ≠ b := fun h => ha (h1.trans h.symm)
      simp [h2]
    · simp [h1]

/-- `SELECT` as an `(n + m)`-qubit quantum gate (`Cslib.Quantum.Gate (n + m)`). -/
noncomputable def selectGate {n : ℕ} (m : ℕ) (hn : 1 ≤ n) : Gate (n + m) :=
  ⟨selectMatrix n m, selectMatrix_mem_unitaryGroup m hn⟩

theorem selectGate_coe {n : ℕ} (m : ℕ) (hn : 1 ≤ n) :
    (selectGate m hn : Matrix (Fin (n + m) → Bool) (Fin (n + m) → Bool) ℂ) = selectMatrix n m := by
  rfl

/-- Orthogonal projection `P_0 = I_n ⊗ |0^m⟩⟨0^m|` onto the `|0^m⟩` ancilla subspace. -/
noncomputable def ancZeroProj (n m : ℕ) : Qubits (n + m) →ₗ[ℂ] Qubits (n + m) where
  toFun ψ := WithLp.toLp 2 fun z => if ancBits z = fun _ => false then ψ.ofLp z else 0
  map_add' ψ₁ ψ₂ := by ext z; dsimp; split_ifs <;> simp
  map_smul' c ψ := by ext z; dsimp; split_ifs <;> simp

@[simp] theorem ancZeroProj_apply (n m : ℕ) (ψ : Qubits (n + m)) (z : Fin (n + m) → Bool) :
    (ancZeroProj n m ψ).ofLp z = if ancBits z = fun _ => false then ψ.ofLp z else 0 := by
  rfl

theorem ancZeroProj_idem (n m : ℕ) (ψ : Qubits (n + m)) :
    ancZeroProj n m (ancZeroProj n m ψ) = ancZeroProj n m ψ := by
  ext z; simp only [ancZeroProj_apply]; split_ifs <;> simp

theorem ancZeroProj_selfAdjoint (n m : ℕ) (ψ φ : Qubits (n + m)) :
    inner ℂ (ancZeroProj n m ψ) φ = inner ℂ ψ (ancZeroProj n m φ) := by
  simp only [PiLp.inner_apply, ancZeroProj_apply, RCLike.inner_apply]
  refine Finset.sum_congr rfl fun z _ => ?_
  split_ifs <;> simp

theorem ancZeroProj_tensor_zero (n m : ℕ) (ψ : Qubits n) :
    ancZeroProj n m (tensorQubits ψ (ket (fun _ => false))) =
      tensorQubits ψ (ket (fun _ => false)) := by
  ext z
  simp only [ancZeroProj_apply, tensorQubits_apply, ket_apply]
  split_ifs <;> simp

/-- Reflection `R_0 = 2 P_0 - I = I_n ⊗ (2 |0^m⟩⟨0^m| - I_m)` (Section 2.3). -/
noncomputable def ancZeroReflect (n m : ℕ) : Qubits (n + m) →ₗ[ℂ] Qubits (n + m) :=
  (2 : ℂ) • ancZeroProj n m - LinearMap.id

theorem ancZeroReflect_apply (n m : ℕ) (ψ : Qubits (n + m)) :
    ancZeroReflect n m ψ = (2 : ℂ) • ancZeroProj n m ψ - ψ := by
  rfl

/-- Lift an `n`-qubit matrix `A` to `A ⊗ I_m` on `Qubits (n + m)` (acting on system qubits). -/
def liftSysMatrix {n : ℕ} (m : ℕ) (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    Matrix (Fin (n + m) → Bool) (Fin (n + m) → Bool) ℂ :=
  Matrix.of fun y x => if ancBits y = ancBits x then A (sysBits y) (sysBits x) else 0

theorem liftSysMatrix_apply {n m : ℕ} (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (y x : Fin (n + m) → Bool) :
    liftSysMatrix m A y x = if ancBits y = ancBits x then A (sysBits y) (sysBits x) else 0 := by
  rfl

/-- Lift an `m`-qubit matrix `B` to `I_n ⊗ B` on `Qubits (n + m)` (acting on ancilla qubits). -/
def liftAncMatrix (n : ℕ) {m : ℕ} (B : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) :
    Matrix (Fin (n + m) → Bool) (Fin (n + m) → Bool) ℂ :=
  Matrix.of fun y x => if sysBits y = sysBits x then B (ancBits y) (ancBits x) else 0

theorem liftAncMatrix_apply (n : ℕ) {m : ℕ} (B : Matrix (Fin m → Bool) (Fin m → Bool) ℂ)
    (y x : Fin (n + m) → Bool) :
    liftAncMatrix n B y x = if sysBits y = sysBits x then B (ancBits y) (ancBits x) else 0 := by
  rfl

theorem liftSysMatrix_mem_unitaryGroup {n : ℕ} (m : ℕ)
    {A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hA : A ∈ unitaryGroup (Fin n → Bool) ℂ) :
    liftSysMatrix m A ∈ unitaryGroup (Fin (n + m) → Bool) ℂ := by
  have hAA : A * Aᴴ = 1 := by
    rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose] at hA; exact hA
  rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose]
  ext y x
  rw [Matrix.mul_apply, Matrix.one_apply]
  rw [← Fintype.sum_equiv (split2Equiv n m).symm
    (fun p : (Fin n → Bool) × (Fin m → Bool) =>
      liftSysMatrix m A y (combine2 p.1 p.2) * (liftSysMatrix m A)ᴴ (combine2 p.1 p.2) x)
    (fun z => liftSysMatrix m A y z * (liftSysMatrix m A)ᴴ z x)
    (fun _ => rfl), Fintype.sum_prod_type_right]
  by_cases ha : ancBits y = ancBits x
  · rw [Finset.sum_eq_single (ancBits x)]
    · have hrow := congrFun (congrFun hAA (sysBits y)) (sysBits x)
      rw [Matrix.mul_apply, Matrix.one_apply] at hrow
      have hsum : (∑ s : Fin n → Bool,
          liftSysMatrix m A y (combine2 s (ancBits x)) *
            (liftSysMatrix m A)ᴴ (combine2 s (ancBits x)) x) =
          ∑ s : Fin n → Bool, A (sysBits y) s * Aᴴ s (sysBits x) := by
        refine Finset.sum_congr rfl fun s _ => ?_
        simp [liftSysMatrix, conjTranspose_apply, ha]
      rw [hsum, hrow]
      have hiff : sysBits y = sysBits x ↔ y = x := by
        constructor
        · intro hs; rw [← combine2_sysBits_ancBits y, ← combine2_sysBits_ancBits x, hs, ha]
        · rintro rfl; rfl
      rw [if_congr hiff rfl rfl]
    · intro b _ hb
      refine Finset.sum_eq_zero fun s _ => ?_
      have hne : ancBits x ≠ b := Ne.symm hb
      simp [liftSysMatrix, conjTranspose_apply, hne]
    · simp
  · have hne : y ≠ x := fun h => ha (congrArg ancBits h)
    simp only [hne, ↓reduceIte]
    refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun s _ => ?_
    simp only [liftSysMatrix, conjTranspose_apply, Matrix.of_apply, ancBits_combine2]
    by_cases h1 : ancBits y = b
    · have h2 : ancBits x ≠ b := fun h => ha (h1.trans h.symm)
      simp [h2]
    · simp [h1]

theorem liftAncMatrix_mem_unitaryGroup (n : ℕ) {m : ℕ}
    {B : Matrix (Fin m → Bool) (Fin m → Bool) ℂ} (hB : B ∈ unitaryGroup (Fin m → Bool) ℂ) :
    liftAncMatrix n B ∈ unitaryGroup (Fin (n + m) → Bool) ℂ := by
  have hBB : B * Bᴴ = 1 := by
    rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose] at hB; exact hB
  rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose]
  ext y x
  rw [Matrix.mul_apply, Matrix.one_apply]
  rw [← Fintype.sum_equiv (split2Equiv n m).symm
    (fun p : (Fin n → Bool) × (Fin m → Bool) =>
      liftAncMatrix n B y (combine2 p.1 p.2) * (liftAncMatrix n B)ᴴ (combine2 p.1 p.2) x)
    (fun z => liftAncMatrix n B y z * (liftAncMatrix n B)ᴴ z x)
    (fun _ => rfl), Fintype.sum_prod_type]
  by_cases hs : sysBits y = sysBits x
  · rw [Finset.sum_eq_single (sysBits x)]
    · have hrow := congrFun (congrFun hBB (ancBits y)) (ancBits x)
      rw [Matrix.mul_apply, Matrix.one_apply] at hrow
      have hsum : (∑ a : Fin m → Bool,
          liftAncMatrix n B y (combine2 (sysBits x) a) *
            (liftAncMatrix n B)ᴴ (combine2 (sysBits x) a) x) =
          ∑ a : Fin m → Bool, B (ancBits y) a * Bᴴ a (ancBits x) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        simp [liftAncMatrix, conjTranspose_apply, hs]
      rw [hsum, hrow]
      have hiff : ancBits y = ancBits x ↔ y = x := by
        constructor
        · intro ha; rw [← combine2_sysBits_ancBits y, ← combine2_sysBits_ancBits x, hs, ha]
        · rintro rfl; rfl
      rw [if_congr hiff rfl rfl]
    · intro s _ hs'
      refine Finset.sum_eq_zero fun a _ => ?_
      have hne : sysBits x ≠ s := Ne.symm hs'
      simp [liftAncMatrix, conjTranspose_apply, hne]
    · simp
  · have hne : y ≠ x := fun h => hs (congrArg sysBits h)
    simp only [hne, ↓reduceIte]
    refine Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun a _ => ?_
    simp only [liftAncMatrix, conjTranspose_apply, Matrix.of_apply, sysBits_combine2]
    by_cases h1 : sysBits y = s
    · have h2 : sysBits x ≠ s := fun h => hs (h1.trans h.symm)
      simp [h2]
    · simp [h1]

/-- General LCU projection identity: for any ancilla unitaries `V_prep`, `V_unprep` mapping `|0^m⟩`
to `φ_p`, `φ_u`, the projected action of `(I_n ⊗ V_unprep^†) SELECT (I_n ⊗ V_prep)` on
`ψ ⊗ |0^m⟩` equals `(∑_ℓ conj(φ_u(ℓ)) φ_p(ℓ) U_ℓ) ψ ⊗ |0^m⟩`. -/
theorem lcu_general_proj {n m : ℕ} (hn : 1 ≤ n)
    (Vprep Vunprep : Gate m)
    (φp φu : Qubits m)
    (hprep : unitaryEquiv Vprep (ket (fun _ => false)) = φp)
    (hunprep : unitaryEquiv Vunprep (ket (fun _ => false)) = φu)
    (ψ : Qubits n) :
    let Vp : Gate (n + m) := ⟨liftAncMatrix n Vprep.1, liftAncMatrix_mem_unitaryGroup n Vprep.2⟩
    let Vu : Gate (n + m) := ⟨liftAncMatrix n Vunprep.1, liftAncMatrix_mem_unitaryGroup n Vunprep.2⟩
    ancZeroProj n m (unitaryEquiv (Vu⁻¹ * selectGate m hn * Vp)
      (tensorQubits ψ (ket (fun _ => false)))) =
      tensorQubits
        (WithLp.toLp 2 ((∑ a : Fin m → Bool,
          (starRingEnd ℂ (φu.ofLp a) * φp.ofLp a) •
            ofFinMatrix (lcuUnitary n (bitsToNat a))) *ᵥ ψ.ofLp))
        (ket (fun _ => false)) := by
  intro Vp Vu
  have hVp_app (v : Qubits n) (u : Qubits m) :
      unitaryEquiv Vp (tensorQubits v u) = tensorQubits v (unitaryEquiv Vprep u) := by
    ext z
    simp only [unitaryEquiv_apply, tensorQubits_apply, mulVec, dotProduct]
    rw [← Fintype.sum_equiv (split2Equiv n m).symm
      (fun p : (Fin n → Bool) × (Fin m → Bool) =>
        (Vp.1 : Matrix _ _ ℂ) z (combine2 p.1 p.2) * (v.ofLp p.1 * u.ofLp p.2))
      (fun w => (Vp.1 : Matrix _ _ ℂ) z w * (v.ofLp (sysBits w) * u.ofLp (ancBits w)))
      (fun p => by simp [split2Equiv]), Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (sysBits z)]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [Vp, liftAncMatrix, Matrix.of_apply, sysBits_combine2, ancBits_combine2, ↓reduceIte]
      ring
    · intro s _ hs
      refine Finset.sum_eq_zero fun a _ => ?_
      simp [Vp, liftAncMatrix, Ne.symm hs]
    · simp
  have hVu_inv_0 (χ : Qubits (n + m)) (z : Fin (n + m) → Bool)
      (hz : ancBits z = fun _ => false) :
      (unitaryEquiv Vu⁻¹ χ).ofLp z =
        ∑ a : Fin m → Bool, starRingEnd ℂ (φu.ofLp a) * χ.ofLp (combine2 (sysBits z) a) := by
    have hinv_mat : (Vu⁻¹.1 : Matrix _ _ ℂ) = (Vu.1 : Matrix _ _ ℂ)ᴴ := rfl
    simp only [unitaryEquiv_apply, hinv_mat, mulVec, dotProduct]
    rw [← Fintype.sum_equiv (split2Equiv n m).symm
      (fun p : (Fin n → Bool) × (Fin m → Bool) =>
        (Vu.1 : Matrix _ _ ℂ)ᴴ z (combine2 p.1 p.2) * χ.ofLp (combine2 p.1 p.2))
      (fun w => (Vu.1 : Matrix _ _ ℂ)ᴴ z w * χ.ofLp w)
      (fun _ => rfl), Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (sysBits z)]
    · refine Finset.sum_congr rfl fun a _ => ?_
      have hcol : (Vunprep.1 : Matrix _ _ ℂ) a (fun _ => false) = φu.ofLp a := by
        have := congrFun (congrArg WithLp.ofLp hunprep) a
        simpa [unitaryEquiv_apply, mulVec, dotProduct] using this
      simp only [conjTranspose_apply, Vu, liftAncMatrix, Matrix.of_apply, sysBits_combine2,
        ancBits_combine2, ↓reduceIte, hz, hcol, Complex.star_def]
    · intro s _ hs
      refine Finset.sum_eq_zero fun a _ => ?_
      simp [conjTranspose_apply, Vu, liftAncMatrix, hs]
    · simp
  have hSel_app (v : Qubits n) (u : Qubits m) (z : Fin (n + m) → Bool) :
      (unitaryEquiv (selectGate m hn) (tensorQubits v u)).ofLp z =
        u.ofLp (ancBits z) *
          (ofFinMatrix (lcuUnitary n (bitsToNat (ancBits z))) *ᵥ v.ofLp) (sysBits z) := by
    have hsel : (selectGate m hn : Matrix _ _ ℂ) = selectMatrix n m := rfl
    simp only [unitaryEquiv_apply, hsel, tensorQubits_apply, mulVec, dotProduct]
    rw [← Fintype.sum_equiv (split2Equiv n m).symm
      (fun p : (Fin n → Bool) × (Fin m → Bool) =>
        selectMatrix n m z (combine2 p.1 p.2) * (v.ofLp p.1 * u.ofLp p.2))
      (fun w => selectMatrix n m z w * (v.ofLp (sysBits w) * u.ofLp (ancBits w)))
      (fun p => by simp [split2Equiv]), Fintype.sum_prod_type_right]
    rw [Finset.sum_eq_single (ancBits z)]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      simp only [selectMatrix_apply, ancBits_combine2, sysBits_combine2, ↓reduceIte]
      ring
    · intro a _ ha
      refine Finset.sum_eq_zero fun s _ => ?_
      simp [selectMatrix_apply, Ne.symm ha]
    · simp
  ext z
  simp only [ancZeroProj_apply, tensorQubits_apply, ket_apply]
  by_cases hz : ancBits z = fun _ => false
  · simp only [hz, ↓reduceIte, mul_one]
    rw [unitaryEquiv_mul, unitaryEquiv_mul, hVp_app, hprep, hVu_inv_0 _ z hz]
    simp_rw [hSel_app, ancBits_combine2, sysBits_combine2]
    simp only [mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    ring
  · simp [hz]

/-- **Section 2.2, Eqs. (12)–(13)**: exact LCU projection for `(prep, SELECT, unprep)` yielding
success amplitude `1 / h` (where `h = w.l1Norm`) on the `|0^m⟩` ancilla subspace. -/
theorem prep_select_unprep_proj {K n m : ℕ} (w : WaveletFilter K)
    (hn : 1 ≤ n) (hMn : 2 * K ≤ 2 ^ n) (hMm : 2 * K ≤ 2 ^ m)
    (Vprep Vunprep : Gate m)
    (hprep : unitaryEquiv Vprep (ket (fun _ => false)) = prepState w m)
    (hunprep : unitaryEquiv Vunprep (ket (fun _ => false)) = unprepState w m)
    (ψ : Qubits n) :
    let Vp : Gate (n + m) := ⟨liftAncMatrix n Vprep.1, liftAncMatrix_mem_unitaryGroup n Vprep.2⟩
    let Vu : Gate (n + m) := ⟨liftAncMatrix n Vunprep.1, liftAncMatrix_mem_unitaryGroup n Vunprep.2⟩
    ancZeroProj n m (unitaryEquiv (Vu⁻¹ * selectGate m hn * Vp)
      (tensorQubits ψ (ket (fun _ => false)))) =
      ((w.l1Norm⁻¹ : ℝ) : ℂ) •
        tensorQubits
          (WithLp.toLp 2 (ofFinMatrix (modifiedKernelMatrix w n) *ᵥ ψ.ofLp))
          (ket (fun _ => false)) := by
  intro Vp Vu
  rw [lcu_general_proj hn Vprep Vunprep (prepState w m) (unprepState w m) hprep hunprep ψ]
  have hmat : (∑ a : Fin m → Bool,
      (starRingEnd ℂ ((unprepState w m).ofLp a) * (prepState w m).ofLp a) •
        ofFinMatrix (lcuUnitary n (bitsToNat a))) =
      ((w.l1Norm⁻¹ : ℝ) : ℂ) • ofFinMatrix (modifiedKernelMatrix w n) := by
    have hcoeff (a : Fin m → Bool) :
        starRingEnd ℂ ((unprepState w m).ofLp a) * (prepState w m).ofLp a =
          if h : bitsToNat a < 2 * K then
            (((w.l1Norm⁻¹ : ℝ) * w.coeffs ⟨bitsToNat a, h⟩ : ℝ) : ℂ)
          else 0 := by
      rw [unprepState_apply, prepState_apply]
      by_cases h : bitsToNat a < 2 * K
      · simp only [h, ↓reduceDIte]
        rw [Complex.conj_ofReal, ← Complex.ofReal_mul]
        congr 1
        set c := w.coeffs ⟨bitsToNat a, h⟩
        have hsq : Real.sqrt (|c| / w.l1Norm) * Real.sqrt (|c| / w.l1Norm) = |c| / w.l1Norm :=
          Real.mul_self_sqrt (div_nonneg (abs_nonneg c) (le_of_lt w.l1Norm_pos))
        have hmul : (if 0 ≤ c then (1 : ℝ) else -1) * Real.sqrt (|c| / w.l1Norm) *
            Real.sqrt (|c| / w.l1Norm) =
            (if 0 ≤ c then (1 : ℝ) else -1) * (|c| / w.l1Norm) := by
          rw [mul_assoc, hsq]
        rw [hmul]
        by_cases hc : 0 ≤ c
        · simp only [hc, ↓reduceIte, one_mul, abs_of_nonneg hc]; ring
        · simp only [hc, ↓reduceIte, abs_of_neg (lt_of_not_ge hc)]; ring
      · simp [h]
    simp_rw [hcoeff]
    ext y x
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, ofFinMatrix_apply]
    rw [modifiedKernelMatrix_eq_lcu w hn hMn]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    have hpull : (∑ a : Fin m → Bool,
          (if h : bitsToNat a < 2 * K then
            (((w.l1Norm⁻¹ : ℝ) * w.coeffs ⟨bitsToNat a, h⟩ : ℝ) : ℂ) else 0) *
            lcuUnitary n (bitsToNat a) (bitsEquivFin n y) (bitsEquivFin n x)) =
        ∑ a : Fin m → Bool,
          if h : bitsToNat a < 2 * K then
            (((w.l1Norm⁻¹ : ℝ) * w.coeffs ⟨bitsToNat a, h⟩ : ℝ) : ℂ) *
              lcuUnitary n (⟨bitsToNat a, h⟩ : Fin (2 * K)).val
                (bitsEquivFin n y) (bitsEquivFin n x)
          else 0 :=
      Finset.sum_congr rfl fun a _ => by split_ifs <;> simp
    rw [hpull, sum_bits_eq_sum_fin hMm (fun l : Fin (2 * K) =>
      (((w.l1Norm⁻¹ : ℝ) * w.coeffs l : ℝ) : ℂ) *
        lcuUnitary n l.val (bitsEquivFin n y) (bitsEquivFin n x))]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Complex.ofReal_mul]; ring
  rw [hmat]
  ext z
  simp [tensorQubits_apply, Matrix.smul_mulVec]

/-- **Section 2.2, Eq. (17) (exact)**: using `linprep` and `H^{⊗ m}` gives exact projected
amplitude `2^{-m/2} = 1 / √(2^m)` (which equals `1 / √M` iff `M = 2^m`, and always satisfies
`1 / √(2^m) ≥ 1 / √(2M)`). -/
theorem linprep_select_hadamard_proj {K n m : ℕ} (w : WaveletFilter K)
    (hn : 1 ≤ n) (hMn : 2 * K ≤ 2 ^ n) (hMm : 2 * K ≤ 2 ^ m)
    (Vlin Vhad : Gate m)
    (hlin : unitaryEquiv Vlin (ket (fun _ => false)) = linprepState w m)
    (hhad : unitaryEquiv Vhad (ket (fun _ => false)) = uniformState m)
    (ψ : Qubits n) :
    let Vl : Gate (n + m) := ⟨liftAncMatrix n Vlin.1, liftAncMatrix_mem_unitaryGroup n Vlin.2⟩
    let Vh : Gate (n + m) := ⟨liftAncMatrix n Vhad.1, liftAncMatrix_mem_unitaryGroup n Vhad.2⟩
    ancZeroProj n m (unitaryEquiv (Vh⁻¹ * selectGate m hn * Vl)
      (tensorQubits ψ (ket (fun _ => false)))) =
      (((Real.sqrt (2 ^ m : ℝ))⁻¹ : ℝ) : ℂ) •
        tensorQubits
          (WithLp.toLp 2 (ofFinMatrix (modifiedKernelMatrix w n) *ᵥ ψ.ofLp))
          (ket (fun _ => false)) := by
  intro Vl Vh
  rw [lcu_general_proj hn Vlin Vhad (linprepState w m) (uniformState m) hlin hhad ψ]
  have hmat : (∑ a : Fin m → Bool,
      (starRingEnd ℂ ((uniformState m).ofLp a) * (linprepState w m).ofLp a) •
        ofFinMatrix (lcuUnitary n (bitsToNat a))) =
      (((Real.sqrt (2 ^ m : ℝ))⁻¹ : ℝ) : ℂ) • ofFinMatrix (modifiedKernelMatrix w n) := by
    ext y x
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, ofFinMatrix_apply,
      uniformState_apply, linprepState_apply]
    rw [modifiedKernelMatrix_eq_lcu w hn hMn]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    have hpull : (∑ a : Fin m → Bool,
          starRingEnd ℂ ((Real.sqrt (2 ^ m : ℝ))⁻¹ : ℂ) *
            (if h : bitsToNat a < 2 * K then (w.coeffs ⟨bitsToNat a, h⟩ : ℂ) else 0) *
            lcuUnitary n (bitsToNat a) (bitsEquivFin n y) (bitsEquivFin n x)) =
        ∑ a : Fin m → Bool,
          if h : bitsToNat a < 2 * K then
            starRingEnd ℂ ((Real.sqrt (2 ^ m : ℝ))⁻¹ : ℂ) * (w.coeffs ⟨bitsToNat a, h⟩ : ℂ) *
              lcuUnitary n (⟨bitsToNat a, h⟩ : Fin (2 * K)).val
                (bitsEquivFin n y) (bitsEquivFin n x)
          else 0 :=
      Finset.sum_congr rfl fun a _ => by split_ifs <;> simp
    rw [hpull, sum_bits_eq_sum_fin hMm (fun l : Fin (2 * K) =>
      starRingEnd ℂ ((Real.sqrt (2 ^ m : ℝ))⁻¹ : ℂ) * (w.coeffs l : ℂ) *
        lcuUnitary n l.val (bitsEquivFin n y) (bitsEquivFin n x))]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [map_inv₀, Complex.conj_ofReal, Complex.ofReal_inv]
    ring
  rw [hmat]
  ext z
  simp [tensorQubits_apply, Matrix.smul_mulVec]

/-- **Counterexample to Eq. (17)'s literal `1 / √M` amplitude when `M` is not a power of two**:
at `M = 6` (`m = ⌈log₂ 6⌉ = 3`), the actual projected amplitude from `H^{⊗ m}` is
`2^{-3/2} = 1 / √8 ≠ 1 / √6`, though `1 / √(2^m) ≥ 1 / √(2M)` always preserves the `O(√M)`
asymptotic round count. -/
theorem linprep_success_amp_ne_inv_sqrt_order :
    (Real.sqrt (2 ^ clogTwo 6 : ℝ))⁻¹ ≠ (Real.sqrt 6)⁻¹ := by
  have hm : clogTwo 6 = 3 := by rw [clogTwo_eq]; decide
  rw [hm]
  intro heq
  have hsq : Real.sqrt ((2 : ℝ) ^ (3 : ℕ)) = Real.sqrt 6 := inv_injective heq
  have h8 : (2 : ℝ) ^ (3 : ℕ) = 8 := by norm_num
  rw [h8] at hsq
  have h86 : (8 : ℝ) = 6 := by
    have := congrArg (· ^ 2) hsq
    rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)] at this
    exact this
  norm_num at h86

theorem inv_sqrt_two_pow_clogTwo_ge {M : ℕ} (hM : 1 ≤ M) :
    (Real.sqrt (2 * M : ℝ))⁻¹ ≤ (Real.sqrt (2 ^ clogTwo M : ℝ))⁻¹ := by
  have hlt : (2 ^ clogTwo M : ℝ) ≤ (2 * M : ℝ) := by
    exact_mod_cast le_of_lt (pow_clogTwo_lt_two_mul hM)
  have hpos : (0 : ℝ) < Real.sqrt (2 ^ clogTwo M : ℝ) := by positivity
  exact inv_anti₀ hpos (Real.sqrt_le_sqrt hlt)

/-! ### Section 2.3: Exact Oblivious Amplitude Amplification (Kothari's Lemma 2.2) -/

/-- **Oblivious Amplitude Amplification (Section 2.3 / Kothari Lemma 2.2)**:
given a unitary `V`, a unitary `U` commuting with an orthogonal projection `P` (`P² = P`,
`P^† = P`), and `γ ∈ (0, π / 2)` such that `P (V x) = (sin γ) • U x` for every `x` with `P x = x`,
iterating `A = -(V R V⁻¹ R)` (where `R = 2P - I`) `t` times on `V x` rotates inside the 2D
subspace `span{U x, w}` by angle `2t γ`, yielding:
`A^t (V x) = sin ((2t + 1) γ) • U x + cos ((2t + 1) γ) • w` with `P w = 0`. -/
theorem oblivious_amplitude_amplification {ι : Type*} [Fintype ι]
    (V U : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι)
    (P : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι)
    (hP_idem : ∀ z, P (P z) = P z)
    (hP_sa : ∀ a b, inner ℂ (P a) b = inner ℂ a (P b))
    (hPU : ∀ z, P (U z) = U (P z))
    (γ : ℝ) (hγ_pos : 0 < γ) (hγ_lt : γ < Real.pi / 2)
    (hPV : ∀ x, P x = x → P (V x) = (Real.sin γ : ℂ) • U x)
    (x : EuclideanSpace ℂ ι) (hx : P x = x) :
    let R : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι := (2 : ℂ) • P - LinearMap.id
    let A : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι :=
      -(V.toLinearMap ∘ₗ R ∘ₗ V.symm.toLinearMap ∘ₗ R)
    let w : EuclideanSpace ℂ ι := ((Real.cos γ)⁻¹ : ℂ) • (V x - (Real.sin γ : ℂ) • U x)
    P w = 0 ∧ ∀ t : ℕ,
      (A ^ t) (V x) =
        (Real.sin ((2 * (t : ℝ) + 1) * γ) : ℂ) • U x +
          (Real.cos ((2 * (t : ℝ) + 1) * γ) : ℂ) • w := by
  intro R A w
  have hcos_pos : 0 < Real.cos γ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hγ_lt⟩
  have hcos_ne : (Real.cos γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hcos_pos)
  have hsin_sq : (Real.sin γ : ℂ) ^ 2 + (Real.cos γ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq γ
  have hPUx : P (U x) = U x := by rw [hPU, hx]
  have hPw : P w = 0 := by
    dsimp only [w]
    rw [map_smul, map_sub, map_smul, hPV x hx, hPUx, sub_self, smul_zero]
  refine ⟨hPw, ?_⟩
  have hVx : V x = (Real.sin γ : ℂ) • U x + (Real.cos γ : ℂ) • w := by
    dsimp only [w]
    rw [smul_smul, mul_inv_cancel₀ hcos_ne, one_smul, add_sub_cancel]
  -- Show `P (V⁻¹ (U x)) = (sin γ) • x` via inner products
  have hPVinv : P (V.symm (U x)) = (Real.sin γ : ℂ) • x := by
    apply ext_inner_left ℂ
    intro y
    calc inner ℂ y (P (V.symm (U x)))
        = inner ℂ (P y) (V.symm (U x)) := (hP_sa y _).symm
      _ = inner ℂ (V (P y)) (U x) := by
          simpa using (V.inner_map_map (P y) (V.symm (U x))).symm
      _ = inner ℂ (V (P y)) (P (U x)) := by rw [hPUx]
      _ = inner ℂ (P (V (P y))) (U x) := (hP_sa _ _).symm
      _ = inner ℂ ((Real.sin γ : ℂ) • U (P y)) (U x) := by rw [hPV (P y) (hP_idem y)]
      _ = (Real.sin γ : ℂ) * inner ℂ (U (P y)) (U x) := by
          rw [inner_smul_left, Complex.conj_ofReal]
      _ = (Real.sin γ : ℂ) * inner ℂ (P y) x := by rw [U.inner_map_map]
      _ = (Real.sin γ : ℂ) * inner ℂ y (P x) := by rw [hP_sa]
      _ = (Real.sin γ : ℂ) * inner ℂ y x := by rw [hx]
      _ = inner ℂ y ((Real.sin γ : ℂ) • x) := (inner_smul_right _ _ _).symm
  let v : EuclideanSpace ℂ ι := ((Real.cos γ)⁻¹ : ℂ) • (V.symm (U x) - (Real.sin γ : ℂ) • x)
  have hPv : P v = 0 := by
    dsimp only [v]
    rw [map_smul, map_sub, map_smul, hPVinv, hx, sub_self, smul_zero]
  have hVinvUx : V.symm (U x) = (Real.sin γ : ℂ) • x + (Real.cos γ : ℂ) • v := by
    dsimp only [v]
    rw [smul_smul, mul_inv_cancel₀ hcos_ne, one_smul, add_sub_cancel]
  have hVv : V v = (Real.cos γ : ℂ) • U x - (Real.sin γ : ℂ) • w := by
    have h1 : (Real.sin γ : ℂ) • V x + (Real.cos γ : ℂ) • V v = U x := by
      have := congrArg V hVinvUx
      simp only [LinearIsometryEquiv.apply_symm_apply, map_add, map_smul] at this
      exact this.symm
    rw [hVx] at h1
    have h2 : (Real.cos γ : ℂ) • V v =
        (Real.cos γ : ℂ) • ((Real.cos γ : ℂ) • U x - (Real.sin γ : ℂ) • w) := by
      have hsub : (1 - (Real.sin γ : ℂ) ^ 2) = (Real.cos γ : ℂ) ^ 2 := by
        linear_combination -hsin_sq
      calc (Real.cos γ : ℂ) • V v
          = ((Real.sin γ : ℂ) • ((Real.sin γ : ℂ) • U x + (Real.cos γ : ℂ) • w) +
              (Real.cos γ : ℂ) • V v) -
            (Real.sin γ : ℂ) • ((Real.sin γ : ℂ) • U x + (Real.cos γ : ℂ) • w) := by abel
        _ = U x - (Real.sin γ : ℂ) • ((Real.sin γ : ℂ) • U x + (Real.cos γ : ℂ) • w) := by
            rw [h1]
        _ = (1 - (Real.sin γ : ℂ) ^ 2) • U x - ((Real.sin γ : ℂ) * (Real.cos γ : ℂ)) • w := by
            simp only [smul_add, smul_smul, sub_smul, one_smul, sq]; abel
        _ = ((Real.cos γ : ℂ) ^ 2) • U x - ((Real.cos γ : ℂ) * (Real.sin γ : ℂ)) • w := by
            rw [hsub, mul_comm (Real.sin γ : ℂ)]
        _ = (Real.cos γ : ℂ) • ((Real.cos γ : ℂ) • U x - (Real.sin γ : ℂ) • w) := by
            simp only [smul_sub, smul_smul, sq]
    exact smul_right_injective _ hcos_ne h2
  have hVinvw : V.symm w = (Real.cos γ : ℂ) • x - (Real.sin γ : ℂ) • v := by
    apply V.injective
    rw [LinearIsometryEquiv.apply_symm_apply, map_sub, map_smul, map_smul, hVx, hVv]
    simp only [smul_add, smul_sub, smul_smul]
    calc w = (1 : ℂ) • w := (one_smul _ _).symm
      _ = ((Real.sin γ : ℂ) ^ 2 + (Real.cos γ : ℂ) ^ 2) • w := by rw [hsin_sq]
      _ = ((Real.cos γ : ℂ) * (Real.sin γ : ℂ)) • U x +
          ((Real.cos γ : ℂ) * (Real.cos γ : ℂ)) • w -
          (((Real.sin γ : ℂ) * (Real.cos γ : ℂ)) • U x -
          ((Real.sin γ : ℂ) * (Real.sin γ : ℂ)) • w) := by
        simp only [add_smul, sq, mul_comm (Real.cos γ : ℂ) (Real.sin γ : ℂ)]
        abel
  have hR_pos {z : EuclideanSpace ℂ ι} (hz : P z = z) : R z = z := by
    dsimp only [R]
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, hz]
    module
  have hR_neg {z : EuclideanSpace ℂ ι} (hz : P z = 0) : R z = -z := by
    dsimp only [R]
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, hz, smul_zero,
      zero_sub]
  have hcos2 : (Real.cos (2 * γ) : ℂ) = (Real.cos γ : ℂ) ^ 2 - (Real.sin γ : ℂ) ^ 2 := by
    exact_mod_cast Real.cos_two_mul' γ
  have hsin2 : (Real.sin (2 * γ) : ℂ) = 2 * (Real.sin γ : ℂ) * (Real.cos γ : ℂ) := by
    exact_mod_cast Real.sin_two_mul γ
  have hAUx : A (U x) = (Real.cos (2 * γ) : ℂ) • U x - (Real.sin (2 * γ) : ℂ) • w := by
    change -(V (R (V.symm (R (U x))))) = _
    rw [hR_pos hPUx, hVinvUx, map_add, map_smul, map_smul, hR_pos hx, hR_neg hPv, smul_neg,
      map_add, map_neg, map_smul, map_smul, hVx, hVv]
    rw [hcos2, hsin2]
    simp only [smul_add, smul_sub, smul_smul, sub_smul, sq]
    module
  have hAw : A w = (Real.sin (2 * γ) : ℂ) • U x + (Real.cos (2 * γ) : ℂ) • w := by
    change -(V (R (V.symm (R w)))) = _
    rw [hR_neg hPw, map_neg, hVinvw, map_neg, map_sub, map_smul, map_smul, hR_pos hx, hR_neg hPv,
      smul_neg, sub_neg_eq_add, map_neg, map_add, map_smul, map_smul, hVx, hVv]
    rw [hcos2, hsin2]
    simp only [smul_add, smul_sub, smul_smul, sub_smul, sq]
    module
  intro t
  induction t with
  | zero =>
    simp [hVx]
  | succ t ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_add, map_smul, map_smul, hAUx, hAw]
    set α : ℝ := (2 * (t : ℝ) + 1) * γ
    have hα : (2 * ((t + 1 : ℕ) : ℝ) + 1) * γ = α + 2 * γ := by
      dsimp only [α]; push_cast; ring
    rw [hα]
    have hs : (Real.sin (α + 2 * γ) : ℂ) =
        (Real.sin α : ℂ) * (Real.cos (2 * γ) : ℂ) + (Real.cos α : ℂ) * (Real.sin (2 * γ) : ℂ) := by
      exact_mod_cast Real.sin_add α (2 * γ)
    have hc : (Real.cos (α + 2 * γ) : ℂ) =
        (Real.cos α : ℂ) * (Real.cos (2 * γ) : ℂ) - (Real.sin α : ℂ) * (Real.sin (2 * γ) : ℂ) := by
      exact_mod_cast Real.cos_add α (2 * γ)
    rw [hs, hc]
    simp only [smul_add, smul_sub, smul_smul, add_smul, sub_smul]
    module

/-- Exact corollary of OAA: when `(2t + 1) * γ = π / 2`, applying `(-1)^t (V R V⁻¹ R)^t V`
reproduces `U` identically on the projected subspace `range P`. -/
theorem oaa_exact_unitary {ι : Type*} [Fintype ι]
    (V U : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι)
    (P : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι)
    (hP_idem : ∀ z, P (P z) = P z)
    (hP_sa : ∀ a b, inner ℂ (P a) b = inner ℂ a (P b))
    (hPU : ∀ z, P (U z) = U (P z))
    (t : ℕ)
    (hPV : ∀ x, P x = x →
      P (V x) = (Real.sin (Real.pi / (2 * (2 * (t : ℝ) + 1))) : ℂ) • U x)
    (x : EuclideanSpace ℂ ι) (hx : P x = x) :
    let R : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι := (2 : ℂ) • P - LinearMap.id
    let B : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι :=
      V.toLinearMap ∘ₗ R ∘ₗ V.symm.toLinearMap ∘ₗ R
    ((-1 : ℂ) ^ t) • ((B ^ t) (V x)) = U x := by
  intro R B
  by_cases ht : t = 0
  · subst ht
    simp only [pow_zero, one_smul, one_apply_eq_self]
    have hPV0 : P (V x) = U x := by
      have h := hPV x hx
      simp only [Nat.cast_zero, mul_zero, zero_add, mul_one, Real.sin_pi_div_two,
        Complex.ofReal_one, one_smul] at h
      exact h
    have horth : inner ℂ (V x - U x) (V x - U x) = 0 := by
      have h1 : inner ℂ (V x) (U x) = inner ℂ (U x) (U x) := by
        calc inner ℂ (V x) (U x) = inner ℂ (V x) (P (V x)) := by rw [hPV0]
          _ = inner ℂ (P (V x)) (V x) := (hP_sa _ _).symm
          _ = inner ℂ (P (P (V x))) (V x) := by rw [hP_idem]
          _ = inner ℂ (P (V x)) (P (V x)) := hP_sa _ _
          _ = inner ℂ (U x) (U x) := by rw [hPV0]
      have h2 : inner ℂ (U x) (V x) = inner ℂ (U x) (U x) := by
        calc inner ℂ (U x) (V x) = inner ℂ (P (V x)) (V x) := by rw [hPV0]
          _ = inner ℂ (P (P (V x))) (V x) := by rw [hP_idem]
          _ = inner ℂ (P (V x)) (P (V x)) := hP_sa _ _
          _ = inner ℂ (U x) (U x) := by rw [hPV0]
      have h3 : inner ℂ (V x) (V x) = inner ℂ (U x) (U x) := by
        rw [V.inner_map_map, U.inner_map_map]
      rw [inner_sub_left, inner_sub_right, inner_sub_right, h1, h2, h3]
      ring
    have hzero : V x - U x = 0 := inner_self_eq_zero.mp horth
    exact sub_eq_zero.mp hzero
  · set γ : ℝ := Real.pi / (2 * (2 * (t : ℝ) + 1))
    have hden : (0 : ℝ) < 2 * (t : ℝ) + 1 := by positivity
    have hγ_pos : 0 < γ := by dsimp [γ]; positivity
    have hγ_lt : γ < Real.pi / 2 := by
      have hgt : (1 : ℝ) < 2 * (t : ℝ) + 1 := by
        have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr ht
        linarith
      dsimp only [γ]
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [Real.pi_pos]
    have hOAA := (oblivious_amplitude_amplification V U P hP_idem hP_sa hPU γ hγ_pos hγ_lt
      hPV x hx).2 t
    have hneg_pow : ∀ k : ℕ, ((-B) ^ k) = ((-1 : ℂ) ^ k) • (B ^ k) := by
      intro k
      rw [show -B = (-1 : ℂ) • B by ext z; simp, smul_pow]
    have hangle : (2 * (t : ℝ) + 1) * γ = Real.pi / 2 := by
      dsimp only [γ]
      have hne : (2 * (t : ℝ) + 1) ≠ 0 := ne_of_gt hden
      field_simp [hne]
    have heq : ((-1 : ℂ) ^ t) • ((B ^ t) (V x)) = ((-B) ^ t) (V x) := by
      rw [hneg_pow t]; rfl
    rw [heq, hOAA, hangle, Real.sin_pi_div_two, Real.cos_pi_div_two]
    simp

/-! ### Exact OAA round count `oaaRounds` and amplitude reduction -/

/-- Minimal number of OAA iterations `t(s) = ⌈(π / (2 arcsin s) - 1) / 2⌉` needed to boost a
success amplitude `s ∈ (0, 1]` to exact probability `1` via amplitude reduction (Section 2.3). -/
noncomputable def oaaRounds (s : ℝ) : ℕ :=
  Nat.ceil ((Real.pi / (2 * Real.arcsin s) - 1) / 2)

/-- Reduced target amplitude `sin (π / (2 (2 t(s) + 1))) ≤ s`. -/
noncomputable def oaaTargetAmp (s : ℝ) : ℝ :=
  Real.sin (Real.pi / (2 * (2 * (oaaRounds s : ℝ) + 1)))

/-- Amplitude-reduction angle `θ_red = arccos (oaaTargetAmp s / s)` so `s * cos θ_red` equals the
exact OAA target amplitude `sin (π / (2 (2 t(s) + 1)))`. -/
noncomputable def oaaReductionAngle (s : ℝ) : ℝ :=
  Real.arccos (oaaTargetAmp s / s)

theorem oaaTargetAmp_pos (s : ℝ) : 0 < oaaTargetAmp s := by
  dsimp only [oaaTargetAmp]
  apply Real.sin_pos_of_pos_of_lt_pi
  · positivity
  · have hden : (1 : ℝ) ≤ 2 * (oaaRounds s : ℝ) + 1 := by
      linarith [Nat.cast_nonneg (α := ℝ) (oaaRounds s)]
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [Real.pi_pos]

theorem oaaTargetAmp_le {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) : oaaTargetAmp s ≤ s := by
  have harc_pos : 0 < Real.arcsin s := Real.arcsin_pos.mpr hs0
  have harc_le : Real.arcsin s ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two s
  have hceil : (Real.pi / (2 * Real.arcsin s) - 1) / 2 ≤ (oaaRounds s : ℝ) :=
    Nat.le_ceil _
  have h2t1 : Real.pi / (2 * Real.arcsin s) ≤ 2 * (oaaRounds s : ℝ) + 1 := by linarith
  have harg_le : Real.pi / (2 * (2 * (oaaRounds s : ℝ) + 1)) ≤ Real.arcsin s := by
    rw [div_le_iff₀ (by positivity)]
    have hmul : Real.pi ≤ (2 * (oaaRounds s : ℝ) + 1) * (2 * Real.arcsin s) := by
      rwa [div_le_iff₀ (by positivity)] at h2t1
    linarith
  have harg_nn : 0 ≤ Real.pi / (2 * (2 * (oaaRounds s : ℝ) + 1)) := by positivity
  calc oaaTargetAmp s
      = Real.sin (Real.pi / (2 * (2 * (oaaRounds s : ℝ) + 1))) := rfl
    _ ≤ Real.sin (Real.arcsin s) :=
        Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) harc_le harg_le
    _ = s := Real.sin_arcsin (by linarith) hs1

theorem mul_cos_oaaReductionAngle {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    s * Real.cos (oaaReductionAngle s) = oaaTargetAmp s := by
  have hle : oaaTargetAmp s / s ≤ 1 := (div_le_one hs0).mpr (oaaTargetAmp_le hs0 hs1)
  have hnn : 0 ≤ oaaTargetAmp s / s := div_nonneg (le_of_lt (oaaTargetAmp_pos s)) (le_of_lt hs0)
  rw [oaaReductionAngle, Real.cos_arccos (by linarith) hle, mul_div_cancel₀ _ (ne_of_gt hs0)]

/-- Exact trigonometric identity for amplitude reduction: `s * cos (oaaReductionAngle s)` equals
`sin (π / (2 * (2 * oaaRounds s + 1)))`. -/
theorem mul_cos_oaaReductionAngle_eq_sin {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    s * Real.cos (oaaReductionAngle s) =
      Real.sin (Real.pi / (2 * (2 * (oaaRounds s : ℝ) + 1))) :=
  mul_cos_oaaReductionAngle hs0 hs1

/-- Linear upper bound on the OAA round count: `oaaRounds s ≤ ⌈1 / s⌉` for `s ∈ (0, 1]`. -/
theorem oaaRounds_le_ceil_inv {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    oaaRounds s ≤ Nat.ceil (s⁻¹) := by
  have hs_le_arc : s ≤ Real.arcsin s := by
    have harc_nn : 0 ≤ Real.arcsin s := Real.arcsin_nonneg.mpr (le_of_lt hs0)
    calc s = Real.sin (Real.arcsin s) := (Real.sin_arcsin (by linarith) hs1).symm
      _ ≤ Real.arcsin s := Real.sin_le harc_nn
  have hpi4 : Real.pi < 4 := by linarith [Real.pi_lt_d2]
  have hle : (Real.pi / (2 * Real.arcsin s) - 1) / 2 ≤ s⁻¹ := by
    have h1 : Real.pi / (2 * Real.arcsin s) ≤ Real.pi / (2 * s) :=
      div_le_div_of_nonneg_left (le_of_lt Real.pi_pos) (by positivity) (by linarith)
    have h2 : Real.pi / (2 * s) / 2 ≤ s⁻¹ := by
      rw [div_div, show 2 * s * 2 = 4 * s by ring, div_le_iff₀ (by positivity),
        mul_comm s⁻¹ (4 * s), mul_assoc, mul_inv_cancel₀ (ne_of_gt hs0), mul_one]
      linarith
    linarith
  exact Nat.ceil_le.mpr (le_trans hle (Nat.le_ceil _))

/-- Section 2.3 (L503, L532): whenever `1 / 4 < s ≤ 1`, at most `t = 3` OAA rounds suffice. -/
theorem oaaRounds_le_three_of_gt_quarter {s : ℝ} (hs : (1 : ℝ) / 4 < s) (hs1 : s ≤ 1) :
    oaaRounds s ≤ 3 := by
  refine Nat.ceil_le.mpr ?_
  have hs0 : 0 < s := by linarith
  have harc_pos : 0 < Real.arcsin s := Real.arcsin_pos.mpr hs0
  have hsin_lt : Real.sin (Real.pi / 14) < s := by
    have hle := Real.sin_le (by positivity : (0 : ℝ) ≤ Real.pi / 14)
    linarith [Real.pi_lt_d2]
  have hsin_nn : 0 ≤ Real.sin (Real.pi / 14) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
  have hpi14_lt : Real.pi / 14 < Real.arcsin s := by
    rw [← Real.arcsin_sin (x := Real.pi / 14) (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos])]
    exact Real.arcsin_lt_arcsin (by linarith) hsin_lt hs1
  have hdiv : Real.pi / (2 * Real.arcsin s) ≤ 7 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  push_cast
  linarith

/-- Section 2.3 (L544): whenever `0.31 < s ≤ 1`, at most `t = 2` OAA rounds suffice. -/
theorem oaaRounds_le_two_of_gt_31_100 {s : ℝ} (hs : (31 : ℝ) / 100 < s) (hs1 : s ≤ 1) :
    oaaRounds s ≤ 2 := by
  refine Nat.ceil_le.mpr ?_
  have hs0 : 0 < s := by linarith
  have harc_pos : 0 < Real.arcsin s := Real.arcsin_pos.mpr hs0
  have hsin_lt : Real.sin (Real.pi / 10) < (31 : ℝ) / 100 := by
    set x := Real.sin (Real.pi / 10)
    set y := Real.cos (Real.pi / 10)
    have hxy : x ^ 2 + y ^ 2 = 1 := Real.sin_sq_add_cos_sq _
    have hx_pos : 0 < x := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    have hx_lt_half : x < 1 / 2 := by
      calc x = Real.sin (Real.pi / 10) := rfl
        _ < Real.sin (Real.pi / 6) :=
            Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos])
              (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
        _ = 1 / 2 := Real.sin_pi_div_six
    have h5 : Real.sin (5 * (Real.pi / 10)) = 1 := by
      rw [show 5 * (Real.pi / 10) = Real.pi / 2 by ring, Real.sin_pi_div_two]
    have hexpand : Real.sin (5 * (Real.pi / 10)) = 16 * x ^ 5 - 20 * x ^ 3 + 5 * x := by
      have h2s : Real.sin (2 * (Real.pi / 10)) = 2 * x * y := Real.sin_two_mul _
      have h2c : Real.cos (2 * (Real.pi / 10)) = 1 - 2 * x ^ 2 := by
        rw [Real.cos_two_mul']; linarith [hxy]
      have h3s : Real.sin (3 * (Real.pi / 10)) = 3 * x - 4 * x ^ 3 := by
        rw [show 3 * (Real.pi / 10) = 2 * (Real.pi / 10) + Real.pi / 10 by ring,
          Real.sin_add, h2s, h2c]
        linear_combination 2 * x * hxy
      have h3c : Real.cos (3 * (Real.pi / 10)) = y * (1 - 4 * x ^ 2) := by
        rw [show 3 * (Real.pi / 10) = 2 * (Real.pi / 10) + Real.pi / 10 by ring,
          Real.cos_add, h2s, h2c]
        ring
      rw [show 5 * (Real.pi / 10) = 3 * (Real.pi / 10) + 2 * (Real.pi / 10) by ring,
        Real.sin_add, h3s, h3c, h2s, h2c]
      linear_combination (2 * x - 8 * x ^ 3) * hxy
    have hpoly : (x - 1) * (4 * x ^ 2 + 2 * x - 1) ^ 2 = 0 := by
      have h0 : 16 * x ^ 5 - 20 * x ^ 3 + 5 * x - 1 = 0 := by linarith
      linear_combination h0
    have hquad : 4 * x ^ 2 + 2 * x - 1 = 0 := by
      rcases mul_eq_zero.mp hpoly with h1 | h2
      · linarith
      · exact eq_zero_of_pow_eq_zero h2
    nlinarith
  have hsin_nn : 0 ≤ Real.sin (Real.pi / 10) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
  have hpi10_lt : Real.pi / 10 < Real.arcsin s := by
    rw [← Real.arcsin_sin (x := Real.pi / 10) (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos])]
    exact Real.arcsin_lt_arcsin (by linarith) (lt_trans hsin_lt hs) hs1
  have hdiv : Real.pi / (2 * Real.arcsin s) ≤ 5 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  push_cast
  linarith

/-! ### Golay–Rudin–Shapiro orthogonal wavelet family (counterexample to universal `1/h > 1/4`) -/

/-- Recursive Golay–Rudin–Shapiro complementary pair `(p_k, q_k)` of `±1` sequences supported on
`[0, 2^k)`: `(p_0, q_0) = ([1], [1])`, `p_{k+1} = p_k ++ q_k`, `q_{k+1} = p_k ++ (-q_k)`. -/
def golayPair : ℕ → (ℕ → ℝ) × (ℕ → ℝ)
  | 0 => (fun j => if j = 0 then 1 else 0, fun j => if j = 0 then 1 else 0)
  | k + 1 =>
    let pq := golayPair k
    (fun j => if j < 2 ^ k then pq.1 j else pq.2 (j - 2 ^ k),
     fun j => if j < 2 ^ k then pq.1 j else -pq.2 (j - 2 ^ k))

/-- First sequence `p_k` of the Golay–Rudin–Shapiro pair. -/
def golaySeqP (k : ℕ) : ℕ → ℝ := (golayPair k).1

/-- Second sequence `q_k` of the Golay–Rudin–Shapiro pair. -/
def golaySeqQ (k : ℕ) : ℕ → ℝ := (golayPair k).2

private theorem golayPair_support (k : ℕ) :
    (∀ j, 2 ^ k ≤ j → golaySeqP k j = 0) ∧ (∀ j, 2 ^ k ≤ j → golaySeqQ k j = 0) := by
  induction k with
  | zero =>
    constructor <;> intro j hj <;> simp [golaySeqP, golaySeqQ, golayPair, show j ≠ 0 by omega]
  | succ k ih =>
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; omega
    constructor
    · intro j hj
      have hnot : ¬ (j < 2 ^ k) := by omega
      simp only [golaySeqP, golayPair, hnot, ↓reduceIte]
      exact ih.2 (j - 2 ^ k) (by omega)
    · intro j hj
      have hnot : ¬ (j < 2 ^ k) := by omega
      simp only [golaySeqQ, golayPair, hnot, ↓reduceIte]
      change -(golaySeqQ k (j - 2 ^ k)) = 0
      rw [ih.2 (j - 2 ^ k) (by omega), neg_zero]

private theorem golayPair_abs (k : ℕ) :
    (∀ j, j < 2 ^ k → |golaySeqP k j| = 1) ∧ (∀ j, j < 2 ^ k → |golaySeqQ k j| = 1) := by
  induction k with
  | zero =>
    constructor <;> intro j hj
    · have hj0 : j = 0 := by omega
      simp [golaySeqP, golayPair, hj0]
    · have hj0 : j = 0 := by omega
      simp [golaySeqQ, golayPair, hj0]
  | succ k ih =>
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; omega
    constructor
    · intro j hj
      simp only [golaySeqP, golayPair]
      by_cases h : j < 2 ^ k
      · simp only [h, ↓reduceIte]; exact ih.1 j h
      · simp only [h, ↓reduceIte]; exact ih.2 (j - 2 ^ k) (by omega)
    · intro j hj
      simp only [golaySeqQ, golayPair]
      by_cases h : j < 2 ^ k
      · simp only [h, ↓reduceIte]; exact ih.1 j h
      · simp only [h, ↓reduceIte, abs_neg]; exact ih.2 (j - 2 ^ k) (by omega)

private theorem golayPair_sum_even (r : ℕ) :
    (∑ j : Fin (2 ^ (2 * r)), golaySeqP (2 * r) j.val = (2 ^ r : ℝ)) ∧
    (∑ j : Fin (2 ^ (2 * r)), golaySeqQ (2 * r) j.val = (2 ^ r : ℝ)) := by
  have hstep (k : ℕ) :
      (∑ j : Fin (2 ^ (k + 1)), golaySeqP (k + 1) j.val =
        (∑ j : Fin (2 ^ k), golaySeqP k j.val) + (∑ j : Fin (2 ^ k), golaySeqQ k j.val)) ∧
      (∑ j : Fin (2 ^ (k + 1)), golaySeqQ (k + 1) j.val =
        (∑ j : Fin (2 ^ k), golaySeqP k j.val) - (∑ j : Fin (2 ^ k), golaySeqQ k j.val)) := by
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; omega
    have hsplit (f : ℕ → ℝ) : (∑ j : Fin (2 ^ (k + 1)), f j.val) =
        (∑ j : Fin (2 ^ k), f j.val) + (∑ j : Fin (2 ^ k), f (j.val + 2 ^ k)) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun j : Fin (2 ^ (k + 1)) => j.val < 2 ^ k)]
      congr 1
      · symm
        refine Finset.sum_nbij (fun j : Fin (2 ^ k) => (⟨j.val, by omega⟩ : Fin (2 ^ (k + 1))))
          (fun j _ => by simp [j.isLt])
          (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun j hj => by
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj
            exact ⟨⟨j.val, hj⟩, Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext rfl⟩)
          (fun _ _ => rfl)
      · refine Finset.sum_nbij'
          (fun j => ⟨j.val - 2 ^ k, by have := j.isLt; omega⟩)
          (fun j => ⟨j.val + 2 ^ k, by have := j.isLt; omega⟩)
          (fun _ _ => Finset.mem_univ _) (fun j _ => by simp)
          (fun j hj => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            exact Fin.ext (by dsimp; omega))
          (fun j _ => Fin.ext (by dsimp; omega))
          (fun j hj => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            dsimp; rw [show j.val - 2 ^ k + 2 ^ k = j.val by omega])
    constructor
    · rw [hsplit]
      congr 1
      · refine Finset.sum_congr rfl fun j _ => ?_
        simp only [golaySeqP, golayPair, j.isLt, ↓reduceIte]
      · refine Finset.sum_congr rfl fun j _ => ?_
        have hnot : ¬ (j.val + 2 ^ k < 2 ^ k) := by omega
        simp only [golaySeqP, golayPair, hnot, ↓reduceIte, Nat.add_sub_cancel]
        rfl
    · rw [hsplit]
      have hright : (∑ j : Fin (2 ^ k), golaySeqQ (k + 1) (j.val + 2 ^ k)) =
          -(∑ j : Fin (2 ^ k), golaySeqQ k j.val) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hnot : ¬ (j.val + 2 ^ k < 2 ^ k) := by omega
        simp only [golaySeqQ, golayPair, hnot, ↓reduceIte, Nat.add_sub_cancel]
      have hleft : (∑ j : Fin (2 ^ k), golaySeqQ (k + 1) j.val) =
          ∑ j : Fin (2 ^ k), golaySeqP k j.val := by
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [golaySeqQ, golayPair, j.isLt, ↓reduceIte]
        rfl
      rw [hleft, hright, sub_eq_add_neg]
  induction r with
  | zero =>
    simp [golaySeqP, golaySeqQ, golayPair]
  | succ r ih =>
    have h1 := hstep (2 * r)
    have h2 := hstep (2 * r + 1)
    have h2r : 2 * (r + 1) = (2 * r + 1) + 1 := by omega
    rw [h2r, h2.1, h2.2, h1.1, h1.2, ih.1, ih.2]
    constructor <;> ring

private theorem golayPair_autocorr (k : ℕ) (s : ℕ) (hs : 0 < s) :
    ∑ j : Fin (2 ^ k),
      (golaySeqP k j.val * golaySeqP k (j.val + s) +
        golaySeqQ k j.val * golaySeqQ k (j.val + s)) = 0 := by
  induction k with
  | zero =>
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [(golayPair_support 0).1 (j.val + s) (by omega),
      (golayPair_support 0).2 (j.val + s) (by omega)]
    ring
  | succ k ih =>
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; omega
    have hpt (j : ℕ) :
        golaySeqP (k + 1) j * golaySeqP (k + 1) (j + s) +
          golaySeqQ (k + 1) j * golaySeqQ (k + 1) (j + s) =
        2 * ((if j < 2 ^ k then golaySeqP k j else 0) *
              (if j + s < 2 ^ k then golaySeqP k (j + s) else 0) +
             (if j < 2 ^ k then 0 else golaySeqQ k (j - 2 ^ k)) *
              (if j + s < 2 ^ k then 0 else golaySeqQ k (j + s - 2 ^ k))) := by
      simp only [golaySeqP, golaySeqQ, golayPair]
      by_cases h1 : j < 2 ^ k <;> by_cases h2 : j + s < 2 ^ k <;> simp only [h1, h2, ↓reduceIte] <;>
        ring
    simp_rw [hpt, ← Finset.mul_sum, Finset.sum_add_distrib]
    have hsum1 : (∑ j : Fin (2 ^ (k + 1)),
        (if j.val < 2 ^ k then golaySeqP k j.val else 0) *
          (if j.val + s < 2 ^ k then golaySeqP k (j.val + s) else 0)) =
        ∑ j : Fin (2 ^ k), golaySeqP k j.val * golaySeqP k (j.val + s) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun j : Fin (2 ^ (k + 1)) => j.val < 2 ^ k)]
      have h0 : (∑ j ∈ Finset.univ.filter (fun j : Fin (2 ^ (k + 1)) => ¬ j.val < 2 ^ k),
          (if j.val < 2 ^ k then golaySeqP k j.val else 0) *
            (if j.val + s < 2 ^ k then golaySeqP k (j.val + s) else 0)) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        simp [hj]
      rw [h0, add_zero]
      symm
      refine Finset.sum_nbij (fun j : Fin (2 ^ k) => (⟨j.val, by omega⟩ : Fin (2 ^ (k + 1))))
        (fun j _ => by simp [j.isLt])
        (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun j hj => by
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact ⟨⟨j.val, hj⟩, Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext rfl⟩)
        (fun j _ => by
          simp only [j.isLt, ↓reduceIte]
          by_cases h2 : j.val + s < 2 ^ k
          · simp [h2]
          · simp [h2, (golayPair_support k).1 (j.val + s) (by omega)])
    have hsum2 : (∑ j : Fin (2 ^ (k + 1)),
        (if j.val < 2 ^ k then 0 else golaySeqQ k (j.val - 2 ^ k)) *
          (if j.val + s < 2 ^ k then 0 else golaySeqQ k (j.val + s - 2 ^ k))) =
        ∑ j : Fin (2 ^ k), golaySeqQ k j.val * golaySeqQ k (j.val + s) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun j : Fin (2 ^ (k + 1)) => j.val < 2 ^ k)]
      have h0 : (∑ j ∈ Finset.univ.filter (fun j : Fin (2 ^ (k + 1)) => j.val < 2 ^ k),
          (if j.val < 2 ^ k then 0 else golaySeqQ k (j.val - 2 ^ k)) *
            (if j.val + s < 2 ^ k then 0 else golaySeqQ k (j.val + s - 2 ^ k))) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        simp [hj]
      rw [h0, zero_add]
      refine Finset.sum_nbij'
        (fun j => ⟨j.val - 2 ^ k, by have := j.isLt; omega⟩)
        (fun j => ⟨j.val + 2 ^ k, by have := j.isLt; omega⟩)
        (fun _ _ => Finset.mem_univ _) (fun j _ => by simp)
        (fun j hj => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact Fin.ext (by dsimp; omega))
        (fun j _ => Fin.ext (by dsimp; omega))
        (fun j hj => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          have h2 : ¬ (j.val + s < 2 ^ k) := by omega
          simp only [hj, h2, ↓reduceIte]
          congr 2; omega)
    rw [hsum1, hsum2, ← Finset.sum_add_distrib, ih, mul_zero]

/-- Interleaved Golay–Rudin–Shapiro orthogonal wavelet filter of order `M = 2 * 2^(2r) = 2^(2r+1)`.
Every coefficient has magnitude `2^{-r} / √2`, giving `ℓ₁`-norm `h = 2^r √2 = √M`. -/
noncomputable def rudinShapiroFilter (r : ℕ) : WaveletFilter (2 ^ (2 * r)) where
  coeffs l :=
    ((if l.val % 2 = 0 then golaySeqP (2 * r) (l.val / 2) else golaySeqQ (2 * r) (l.val / 2)) /
      ((2 ^ r : ℝ) * Real.sqrt 2))
  sum_eq_sqrt_two := by
    have hsplit : (∑ l : Fin (2 * 2 ^ (2 * r)),
        (if l.val % 2 = 0 then golaySeqP (2 * r) (l.val / 2)
          else golaySeqQ (2 * r) (l.val / 2))) =
        (∑ i : Fin (2 ^ (2 * r)), golaySeqP (2 * r) i.val) +
          (∑ i : Fin (2 ^ (2 * r)), golaySeqQ (2 * r) i.val) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun l : Fin (2 * 2 ^ (2 * r)) => l.val % 2 = 0)]
      congr 1
      · refine Finset.sum_nbij'
          (fun l => ⟨l.val / 2, by omega⟩) (fun i => ⟨2 * i.val, by omega⟩)
          (fun _ _ => Finset.mem_univ _) (fun i _ => by simp)
          (fun l hl => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
            exact Fin.ext (by dsimp; omega))
          (fun i _ => Fin.ext (by dsimp; omega))
          (fun l hl => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
            simp [hl])
      · refine Finset.sum_nbij'
          (fun l => ⟨l.val / 2, by omega⟩) (fun i => ⟨2 * i.val + 1, by omega⟩)
          (fun _ _ => Finset.mem_univ _) (fun i _ => by simp)
          (fun l hl => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
            exact Fin.ext (by dsimp; omega))
          (fun i _ => Fin.ext (by dsimp; omega))
          (fun l hl => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
            simp [hl])
    rw [← Finset.sum_div, hsplit, (golayPair_sum_even r).1, (golayPair_sum_even r).2]
    have hne : (2 ^ r : ℝ) * Real.sqrt 2 ≠ 0 := by positivity
    field_simp [hne]
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  sum_sq_eq_one := by
    have hterm (l : Fin (2 * 2 ^ (2 * r))) :
        ((if l.val % 2 = 0 then golaySeqP (2 * r) (l.val / 2)
          else golaySeqQ (2 * r) (l.val / 2)) / ((2 ^ r : ℝ) * Real.sqrt 2)) ^ 2 =
        (2 * (2 ^ (2 * r) : ℝ))⁻¹ := by
      have hdiv_lt : l.val / 2 < 2 ^ (2 * r) := by omega
      have hnum : (if l.val % 2 = 0 then golaySeqP (2 * r) (l.val / 2)
          else golaySeqQ (2 * r) (l.val / 2)) ^ 2 = 1 := by
        split_ifs
        · rw [← sq_abs, (golayPair_abs (2 * r)).1 _ hdiv_lt]; norm_num
        · rw [← sq_abs, (golayPair_abs (2 * r)).2 _ hdiv_lt]; norm_num
      rw [div_pow, hnum, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), ← pow_mul,
        show r * 2 = 2 * r by omega, mul_comm, one_div]
    simp_rw [hterm]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul,
      Nat.cast_pow, Nat.cast_ofNat]
    have hpos : (2 : ℝ) * (2 ^ (2 * r) : ℝ) ≠ 0 := by positivity
    exact mul_inv_cancel₀ hpos
  shift_ortho s hs := by
    have hden_pos : ((2 ^ r : ℝ) * Real.sqrt 2) ^ 2 ≠ 0 := by positivity
    have hrew : (∑ l : Fin (2 * 2 ^ (2 * r)),
        if h : l.val + 2 * s < 2 * 2 ^ (2 * r) then
          ((if l.val % 2 = 0 then golaySeqP (2 * r) (l.val / 2)
            else golaySeqQ (2 * r) (l.val / 2)) / ((2 ^ r : ℝ) * Real.sqrt 2)) *
          ((if (l.val + 2 * s) % 2 = 0 then golaySeqP (2 * r) ((l.val + 2 * s) / 2)
            else golaySeqQ (2 * r) ((l.val + 2 * s) / 2)) / ((2 ^ r : ℝ) * Real.sqrt 2))
        else 0) =
        (∑ i : Fin (2 ^ (2 * r)),
          (golaySeqP (2 * r) i.val * golaySeqP (2 * r) (i.val + s) +
            golaySeqQ (2 * r) i.val * golaySeqQ (2 * r) (i.val + s))) /
          ((2 ^ r : ℝ) * Real.sqrt 2) ^ 2 := by
      rw [Finset.sum_div]
      simp_rw [add_div]
      rw [Finset.sum_add_distrib, ← Finset.sum_filter_add_sum_filter_not
        Finset.univ (fun l : Fin (2 * 2 ^ (2 * r)) => l.val % 2 = 0)]
      congr 1
      · refine Finset.sum_nbij'
          (fun l => ⟨l.val / 2, by omega⟩) (fun i => ⟨2 * i.val, by omega⟩)
          (fun _ _ => Finset.mem_univ _) (fun i _ => by simp)
          (fun l hl => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
            exact Fin.ext (by dsimp; omega))
          (fun i _ => Fin.ext (by dsimp; omega))
          (fun l hl => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
            have hmod : (l.val + 2 * s) % 2 = 0 := by omega
            have hdiv : (l.val + 2 * s) / 2 = l.val / 2 + s := by omega
            by_cases hlt : l.val + 2 * s < 2 * 2 ^ (2 * r)
            · simp only [hlt, hl, hmod, hdiv, ↓reduceDIte, ↓reduceIte]; ring
            · simp only [hlt, ↓reduceDIte]
              rw [(golayPair_support (2 * r)).1 (l.val / 2 + s) (by omega), mul_zero, zero_div])
      · refine Finset.sum_nbij'
          (fun l => ⟨l.val / 2, by omega⟩) (fun i => ⟨2 * i.val + 1, by omega⟩)
          (fun _ _ => Finset.mem_univ _) (fun i _ => by simp)
          (fun l hl => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
            exact Fin.ext (by dsimp; omega))
          (fun i _ => Fin.ext (by dsimp; omega))
          (fun l hl => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
            have hmod : ¬ ((l.val + 2 * s) % 2 = 0) := by omega
            have hdiv : (l.val + 2 * s) / 2 = l.val / 2 + s := by omega
            by_cases hlt : l.val + 2 * s < 2 * 2 ^ (2 * r)
            · simp only [hlt, hl, hmod, hdiv, ↓reduceDIte, ↓reduceIte]; ring
            · simp only [hlt, ↓reduceDIte]
              rw [(golayPair_support (2 * r)).2 (l.val / 2 + s) (by omega), mul_zero, zero_div])
    rw [hrew, golayPair_autocorr (2 * r) s hs, zero_div]

/-- Exact `ℓ₁`-norm of `rudinShapiroFilter r`: `h = 2^r √2 = √(2^{2r+1})`. -/
theorem rudinShapiroFilter_l1Norm (r : ℕ) :
    (rudinShapiroFilter r).l1Norm = (2 ^ r : ℝ) * Real.sqrt 2 := by
  rw [WaveletFilter.l1Norm_eq]
  have hterm (l : Fin (2 * 2 ^ (2 * r))) :
      |(rudinShapiroFilter r).coeffs l| = ((2 ^ r : ℝ) * Real.sqrt 2)⁻¹ := by
    dsimp only [rudinShapiroFilter]
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 ^ r : ℝ) * Real.sqrt 2)]
    have hdiv_lt : l.val / 2 < 2 ^ (2 * r) := by omega
    have hnum : |if l.val % 2 = 0 then golaySeqP (2 * r) (l.val / 2)
        else golaySeqQ (2 * r) (l.val / 2)| = 1 := by
      split_ifs
      · exact (golayPair_abs (2 * r)).1 _ hdiv_lt
      · exact (golayPair_abs (2 * r)).2 _ hdiv_lt
    rw [hnum, one_div]
  simp_rw [hterm]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul,
    Nat.cast_pow, Nat.cast_ofNat]
  have hne : (2 ^ r : ℝ) * Real.sqrt 2 ≠ 0 := by positivity
  field_simp [hne]
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), show (2 : ℝ) ^ (2 * r) = ((2 : ℝ) ^ r) ^ 2 by
    rw [← pow_mul, mul_comm]]
  ring

/-- **Counterexample to universal `1 / h > 1 / 4` (Section 2.2, L430 / Section 2.3, L503)**:
the order-32 Golay–Rudin–Shapiro orthogonal wavelet filter (`r = 2`, `K = 16`, `M = 32`) satisfies
Eq. (1) and shift-orthogonality, yet attains `h = 4 √2 > 4` (so `1 / h < 1 / 4`). -/
theorem rudinShapiro_l1Norm_gt_four :
    4 < (rudinShapiroFilter 2).l1Norm ∧ ((rudinShapiroFilter 2).l1Norm)⁻¹ < 1 / 4 := by
  rw [rudinShapiroFilter_l1Norm 2]
  have hgt : (4 : ℝ) < (2 ^ 2 : ℝ) * Real.sqrt 2 := by
    have h1 : (1 : ℝ) < Real.sqrt 2 := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    norm_num
    linarith
  refine ⟨hgt, ?_⟩
  rw [one_div]
  exact inv_strictAnti₀ (by norm_num) hgt

end Papers.arxiv_2309_09350
