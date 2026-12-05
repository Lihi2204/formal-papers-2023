module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debora Ramacciotti, Andreea-Iulia
   Lefterovici, Antonio F. Rotundo, "A simple quantum algorithm to efficiently prepare sparse
   states", arXiv:2310.19309, https://arxiv.org/abs/2310.19309. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.Circuit.Quantum.Parallel
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.InformationTheory.Hamming
import CslibFrontier.Computability.Circuit.Quantum.GateMatrix
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Binary Indexing, Elementary Quantum Gates, and Multi-Controlled Decompositions

Foundational gate-level building blocks for the Lean 4 formalization of
Debora Ramacciotti, Andreea-Iulia Lefterovici, and Antonio F. Rotundo,
*"A simple quantum algorithm to efficiently prepare sparse states"* (`arXiv:2310.19309`).

## Main definitions

* `bitsToNat`, `natToBits`, `bitsEquivFin`: MSB-first binary encoding between `Fin n → Bool`
  and `Fin (2 ^ n)`.
* `hammingWeight`: Hamming weight `|x|` of a bit string `x : Fin n → Bool`.
* `gateRy`, `gateRz`, `gatePhase`, `gatePhaseRy`: standard single-qubit `R_y(θ)`, `R_z(φ)`,
  phase `P(φ)`, and composite `P(φ) · R_y(θ)` unitary gates in `Cslib.Quantum.Gate 1`.
* `footnote3RyMatrix`: literal matrix from Footnote 3 (`main.tex:109`), shown non-unitary.
* `ElementaryGateSet`, `oneQubitCount`, `cnotCount`, `toffoliCount`, `weightedCost`: the
  elementary `{1-qubit, CNOT, Toffoli}` gate set and exact gate-count metrics matching
  `main.tex:298-301` and `eq:cost_perm` (`main.tex:620-626`).
* `ctrlPhaseRyCircuit`: exact Nielsen–Chuang ABC decomposition of `ctrl-(P(φ) · R_y(θ))`
  using 4 single-qubit gates and 2 CNOTs (`main.tex:299-301`).

## Main results

* `footnote3RyMatrix_not_mem_unitaryGroup`: concrete witness that Footnote 3's matrix is not
  unitary (formalization note for `main.tex:109`).
* `ctrlPhaseRyCircuit_eval_ket`, `ctrlPhaseRyCircuit_oneQubitCount`,
  `ctrlPhaseRyCircuit_cnotCount`, `ctrlPhaseRyCircuit_toffoliCount`: exact action and gate counts
  of the singly-controlled `P(φ) · R_y(θ)` circuit.
-/

public section

namespace Papers.arxiv_2310_19309

open Cslib.Quantum Matrix Finset

/-! ### MSB-first binary encoding and Hamming weight -/

/-- MSB-first integer value of an `n`-bit string `x : Fin n → Bool`.
Index `0` is the most significant bit and `Fin.last` is the least significant bit, matching
`ψ_{i_1 … i_k j}` in `eq:coarse_grained_state` (`main.tex:86-88`). -/
def bitsToNat : ∀ {n : ℕ}, (Fin n → Bool) → ℕ
  | 0, _ => 0
  | _ + 1, x => 2 * bitsToNat (Fin.init x) + (x (Fin.last _)).toNat

/-- MSB-first `n`-bit representation of a natural number `m` (reduced modulo `2 ^ n`). -/
def natToBits : (n : ℕ) → ℕ → (Fin n → Bool)
  | 0, _ => Fin.elim0
  | k + 1, m => Fin.snoc (natToBits k (m / 2)) (m % 2 == 1)

@[simp]
theorem bitsToNat_zero (x : Fin 0 → Bool) : bitsToNat x = 0 := by rfl

@[simp]
theorem bitsToNat_snoc {k : ℕ} (x : Fin k → Bool) (b : Bool) :
    bitsToNat (Fin.snoc x b) = 2 * bitsToNat x + b.toNat := by
  simp [bitsToNat]

theorem bitsToNat_succ {k : ℕ} (x : Fin (k + 1) → Bool) :
    bitsToNat x = 2 * bitsToNat (Fin.init x) + (x (Fin.last k)).toNat := by rfl

theorem bitsToNat_lt : ∀ {n : ℕ} (x : Fin n → Bool), bitsToNat x < 2 ^ n
  | 0, _ => by simp
  | k + 1, x => by
    have ih := bitsToNat_lt (Fin.init x)
    have hb : (x (Fin.last k)).toNat < 2 := by cases x (Fin.last k) <;> decide
    rw [bitsToNat_succ, pow_succ']
    omega

@[simp]
theorem natToBits_zero (m : ℕ) : natToBits 0 m = Fin.elim0 := by rfl

@[simp]
theorem natToBits_succ (k m : ℕ) :
    natToBits (k + 1) m = Fin.snoc (natToBits k (m / 2)) (m % 2 == 1) := by rfl

@[simp]
theorem natToBits_bitsToNat : ∀ {n : ℕ} (x : Fin n → Bool), natToBits n (bitsToNat x) = x
  | 0, x => by ext i; exact Fin.elim0 i
  | k + 1, x => by
    have hb : (x (Fin.last k)).toNat < 2 := by cases x (Fin.last k) <;> decide
    have hdiv : (2 * bitsToNat (Fin.init x) + (x (Fin.last k)).toNat) / 2 =
        bitsToNat (Fin.init x) := by omega
    have hmod : ((2 * bitsToNat (Fin.init x) + (x (Fin.last k)).toNat) % 2 == 1) =
        x (Fin.last k) := by cases x (Fin.last k) <;> simp
    rw [bitsToNat_succ, natToBits_succ, hdiv, hmod, natToBits_bitsToNat (Fin.init x)]
    exact Fin.snoc_init_self x

@[simp]
theorem bitsToNat_natToBits : ∀ {n m : ℕ}, m < 2 ^ n → bitsToNat (natToBits n m) = m
  | 0, m, hm => by
    rw [natToBits_zero, bitsToNat_zero]
    simp at hm; omega
  | k + 1, m, hm => by
    rw [natToBits_succ, bitsToNat_snoc, bitsToNat_natToBits (by rw [pow_succ'] at hm; omega)]
    have hmod : (m % 2 == 1).toNat = m % 2 := by
      rcases Nat.mod_two_eq_zero_or_one m with h | h <;> simp [h]
    rw [hmod]
    omega

theorem bitsToNat_injective {n : ℕ} : Function.Injective (bitsToNat (n := n)) :=
  Function.LeftInverse.injective natToBits_bitsToNat

theorem bitsToNat_false (n : ℕ) : bitsToNat (fun _ : Fin n => false) = 0 := by
  induction n with
  | zero => exact bitsToNat_zero _
  | succ k ih =>
    rw [bitsToNat_succ]
    change 2 * bitsToNat (fun _ : Fin k => false) + 0 = 0
    rw [ih]

theorem natToBits_zero_eq_false (n : ℕ) : natToBits n 0 = fun _ => false := by
  rw [← bitsToNat_false n, natToBits_bitsToNat]

/-- Canonical MSB-first bijection `(Fin n → Bool) ≃ Fin (2 ^ n)`. -/
def bitsEquivFin (n : ℕ) : (Fin n → Bool) ≃ Fin (2 ^ n) where
  toFun x := ⟨bitsToNat x, bitsToNat_lt x⟩
  invFun m := natToBits n m.1
  left_inv x := natToBits_bitsToNat x
  right_inv m := Fin.ext (bitsToNat_natToBits m.2)

@[simp]
theorem bitsEquivFin_apply_val (n : ℕ) (x : Fin n → Bool) :
    (bitsEquivFin n x).val = bitsToNat x := by rfl

@[simp]
theorem bitsEquivFin_symm_apply (n : ℕ) (m : Fin (2 ^ n)) :
    (bitsEquivFin n).symm m = natToBits n m.1 := by rfl

/-- Closed-form weighted sum expression for `bitsToNat`. -/
theorem bitsToNat_eq_sum : ∀ {n : ℕ} (x : Fin n → Bool),
    bitsToNat x = ∑ i : Fin n, (x i).toNat * 2 ^ (n - 1 - i.val)
  | 0, _ => by simp
  | k + 1, x => by
    rw [bitsToNat_succ, bitsToNat_eq_sum (Fin.init x), Fin.sum_univ_castSucc, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      have hi : i.val < k := i.isLt
      have hexp : k + 1 - 1 - i.val = (k - 1 - i.val) + 1 := by omega
      simp only [Fin.init_def, Fin.val_castSucc, hexp, pow_succ']
      ring
    · simp

/-- Padding an `m`-bit string on the left with `n - m` leading zeros preserves `bitsToNat`. -/
theorem bitsToNat_glue_blockEmb_false {m n : ℕ} (hmn : m ≤ n) (z : Fin m → Bool) :
    bitsToNat (glue (blockEmb (N := n) (n - m) (by omega)) z (fun _ => false)) = bitsToNat z := by
  rw [bitsToNat_eq_sum, bitsToNat_eq_sum]
  let e : Fin m ↪ Fin n := blockEmb (N := n) (n - m) (by omega)
  have hzero : ∀ i : Fin n, i ∉ Finset.univ.map e →
      (glue e z (fun _ => false) i).toNat * 2 ^ (n - 1 - i.val) = 0 := by
    intro i hi
    have hnot : ∀ j, e j ≠ i := fun j hj => hi (Finset.mem_map.mpr ⟨j, Finset.mem_univ _, hj⟩)
    rw [glue_of_not e z (fun _ => false) hnot]
    simp
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e)) (fun i _ hi => hzero i hi),
    Finset.sum_map]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [glue_apply_emb]
  have hexp : n - 1 - (e j).val = m - 1 - j.val := by
    simp only [e, blockEmb_apply_val]
    omega
  rw [hexp]

/-- Hamming weight `|x|` of an `n`-bit string `x : Fin n → Bool`. -/
def hammingWeight {n : ℕ} (x : Fin n → Bool) : ℕ :=
  hammingDist x (fun _ => false)

theorem hammingWeight_eq_card_true {n : ℕ} (x : Fin n → Bool) :
    hammingWeight x = (Finset.univ.filter fun i : Fin n => x i = true).card := by
  unfold hammingWeight hammingDist
  congr 1
  ext i
  cases x i <;> simp

theorem hammingWeight_le {n : ℕ} (x : Fin n → Bool) : hammingWeight x ≤ n := by
  rw [hammingWeight]
  simpa using hammingDist_le_card_fintype (x := x) (y := fun _ : Fin n => false)

theorem card_false_eq_sub_hammingWeight {n : ℕ} (x : Fin n → Bool) :
    (Finset.univ.filter fun i : Fin n => x i = false).card = n - hammingWeight x := by
  rw [hammingWeight_eq_card_true]
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n))) (p := fun i : Fin n => x i = true)
  have hneg : (Finset.univ.filter fun i : Fin n => ¬x i = true) =
      Finset.univ.filter fun i : Fin n => x i = false := by
    ext i; cases x i <;> simp
  rw [hneg, Finset.card_univ, Fintype.card_fin] at hpart
  omega

theorem hammingDist_eq_hammingWeight_xor {n : ℕ} (x y : Fin n → Bool) :
    hammingDist x y = hammingWeight (fun i => x i ^^ y i) := by
  unfold hammingWeight hammingDist
  congr 1
  ext i
  cases x i <;> cases y i <;> simp

/-! ### Standard single-qubit rotation and phase gates -/

/-- Single-qubit `y`-rotation matrix `R_y(θ) = [[cos(θ/2), -sin(θ/2)], [sin(θ/2), cos(θ/2)]]`. -/
noncomputable def ryMatrix (θ : ℝ) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ :=
  Matrix.of fun y x =>
    match y 0, x 0 with
    | false, false => (Real.cos (θ / 2) : ℂ)
    | false, true => -(Real.sin (θ / 2) : ℂ)
    | true, false => (Real.sin (θ / 2) : ℂ)
    | true, true => (Real.cos (θ / 2) : ℂ)

private lemma sum_fin1_bool {α : Type*} [AddCommMonoid α] (f : (Fin 1 → Bool) → α) :
    ∑ z : Fin 1 → Bool, f z = f (fun _ => true) + f (fun _ => false) := by
  let e : Bool ≃ (Fin 1 → Bool) := (Equiv.funUnique (Fin 1) Bool).symm
  rw [← Fintype.sum_equiv e (fun b => f (fun _ => b)) f (fun _ => rfl), Fintype.sum_bool]

private lemma fin1_bool_eq_iff (y x : Fin 1 → Bool) : y = x ↔ y 0 = x 0 :=
  ⟨fun h => congrFun h 0, fun h => funext fun i => by rw [Fin.eq_zero i, h]⟩

theorem ryMatrix_mem_unitaryGroup (θ : ℝ) : ryMatrix θ ∈ unitaryGroup (Fin 1 → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext y x
  rw [Matrix.mul_apply, Matrix.one_apply, sum_fin1_bool, if_congr (fin1_bool_eq_iff y x) rfl rfl]
  simp only [Matrix.star_apply, ryMatrix, Matrix.of_apply, Complex.star_def]
  have hcs : ((Real.cos (θ / 2) : ℂ) ^ 2 + (Real.sin (θ / 2) : ℂ) ^ 2) = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (θ / 2)
  cases y 0 <;> cases x 0
  · simp only [map_neg, Complex.conj_ofReal, ↓reduceIte]; linear_combination hcs
  · simp only [Complex.conj_ofReal, Bool.false_eq_true, ↓reduceIte]; ring
  · simp only [map_neg, Complex.conj_ofReal, Bool.true_eq_false, ↓reduceIte]; ring
  · simp only [Complex.conj_ofReal, ↓reduceIte]; linear_combination hcs

/-- Single-qubit `y`-rotation gate `R_y(θ) : Gate 1`. -/
noncomputable def gateRy (θ : ℝ) : Gate 1 :=
  ⟨ryMatrix θ, ryMatrix_mem_unitaryGroup θ⟩

@[simp]
theorem gateRy_apply (θ : ℝ) (y x : Fin 1 → Bool) :
    (gateRy θ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      match y 0, x 0 with
      | false, false => (Real.cos (θ / 2) : ℂ)
      | false, true => -(Real.sin (θ / 2) : ℂ)
      | true, false => (Real.sin (θ / 2) : ℂ)
      | true, true => (Real.cos (θ / 2) : ℂ) := by rfl

theorem gateRy_zero : gateRy 0 = 1 := by
  apply Subtype.ext
  ext y x
  rw [OneMemClass.coe_one, Matrix.one_apply, if_congr (fin1_bool_eq_iff y x) rfl rfl, gateRy_apply]
  cases y 0 <;> cases x 0 <;> simp

theorem gateRy_add (θ₁ θ₂ : ℝ) : gateRy (θ₁ + θ₂) = gateRy θ₁ * gateRy θ₂ := by
  apply Subtype.ext
  ext y x
  rw [Submonoid.coe_mul, Matrix.mul_apply, sum_fin1_bool, gateRy_apply]
  simp only [gateRy_apply]
  have hdiv : (θ₁ + θ₂) / 2 = θ₁ / 2 + θ₂ / 2 := by ring
  rw [hdiv, Real.cos_add, Real.sin_add]
  cases y 0 <;> cases x 0 <;> push_cast <;> ring

theorem not_mul_gateRy_mul_not (θ : ℝ) :
    Gate.not * gateRy θ * Gate.not = gateRy (-θ) := by
  apply Subtype.ext
  ext y x
  simp only [Submonoid.coe_mul, Matrix.mul_apply, sum_fin1_bool, Gate.not_apply, gateRy_apply]
  have hneq1 : ∀ b : Bool, ((fun _ : Fin 1 => true) = fun _ => !b) ↔ b = false := by
    intro b; rw [fin1_bool_eq_iff]; cases b <;> simp
  have hneq0 : ∀ b : Bool, ((fun _ : Fin 1 => false) = fun _ => !b) ↔ b = true := by
    intro b; rw [fin1_bool_eq_iff]; cases b <;> simp
  simp only [fin1_bool_eq_iff, hneq1, hneq0, neg_div, Real.cos_neg, Real.sin_neg]
  cases y 0 <;> cases x 0 <;> simp

/-- Single-qubit `z`-rotation matrix `R_z(φ) = diag(e^{-iφ/2}, e^{iφ/2})`. -/
noncomputable def rzMatrix (φ : ℝ) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ :=
  Matrix.of fun y x =>
    if y 0 = x 0 then
      if x 0 then Complex.exp (Complex.I * (φ / 2 : ℝ))
      else Complex.exp (-(Complex.I * (φ / 2 : ℝ)))
    else 0

private lemma exp_I_mul_star_exp_I (t : ℝ) :
    Complex.exp (Complex.I * (t : ℂ)) *
      (starRingEnd ℂ) (Complex.exp (Complex.I * (t : ℂ))) = 1 := by
  rw [← Complex.exp_conj, ← Complex.exp_add]
  have h0 : Complex.I * (t : ℂ) + (starRingEnd ℂ) (Complex.I * (t : ℂ)) = 0 := by
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
    ring
  rw [h0, Complex.exp_zero]

private lemma exp_neg_I_mul_star_exp_neg_I (t : ℝ) :
    Complex.exp (-(Complex.I * (t : ℂ))) *
      (starRingEnd ℂ) (Complex.exp (-(Complex.I * (t : ℂ)))) = 1 := by
  have h := exp_I_mul_star_exp_I (-t)
  simpa [Complex.ofReal_neg, mul_neg] using h

theorem rzMatrix_mem_unitaryGroup (φ : ℝ) : rzMatrix φ ∈ unitaryGroup (Fin 1 → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext y x
  rw [Matrix.mul_apply, Matrix.one_apply, sum_fin1_bool, if_congr (fin1_bool_eq_iff y x) rfl rfl]
  simp only [Matrix.star_apply, rzMatrix, Matrix.of_apply, Complex.star_def]
  cases y 0 <;> cases x 0
  · simp only [↓reduceIte, Bool.false_eq_true, mul_zero, zero_add, map_zero]
    exact exp_neg_I_mul_star_exp_neg_I (φ / 2)
  · simp
  · simp
  · simp only [↓reduceIte, Bool.true_eq_false, mul_zero, add_zero, map_zero]
    exact exp_I_mul_star_exp_I (φ / 2)

/-- Single-qubit `z`-rotation gate `R_z(φ) : Gate 1`. -/
noncomputable def gateRz (φ : ℝ) : Gate 1 :=
  ⟨rzMatrix φ, rzMatrix_mem_unitaryGroup φ⟩

@[simp]
theorem gateRz_apply (φ : ℝ) (y x : Fin 1 → Bool) :
    (gateRz φ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      if y 0 = x 0 then
        if x 0 then Complex.exp (Complex.I * (φ / 2 : ℝ))
        else Complex.exp (-(Complex.I * (φ / 2 : ℝ)))
      else 0 := by rfl

theorem gateRz_zero : gateRz 0 = 1 := by
  apply Subtype.ext
  ext y x
  rw [OneMemClass.coe_one, Matrix.one_apply, if_congr (fin1_bool_eq_iff y x) rfl rfl, gateRz_apply]
  cases y 0 <;> cases x 0 <;> simp

theorem gateRz_add (φ₁ φ₂ : ℝ) : gateRz (φ₁ + φ₂) = gateRz φ₁ * gateRz φ₂ := by
  apply Subtype.ext
  ext y x
  rw [Submonoid.coe_mul, Matrix.mul_apply, sum_fin1_bool, gateRz_apply]
  simp only [gateRz_apply]
  cases y 0 <;> cases x 0
  · simp only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, mul_zero, zero_add]
    rw [← Complex.exp_add]
    congr 1; push_cast; ring
  · simp
  · simp
  · simp only [↓reduceIte, Bool.true_eq_false, Bool.false_eq_true, mul_zero, add_zero]
    rw [← Complex.exp_add]
    congr 1; push_cast; ring

theorem not_mul_gateRz_mul_not (φ : ℝ) :
    Gate.not * gateRz φ * Gate.not = gateRz (-φ) := by
  apply Subtype.ext
  ext y x
  simp only [Submonoid.coe_mul, Matrix.mul_apply, sum_fin1_bool, Gate.not_apply, gateRz_apply]
  have hneq1 : ∀ b : Bool, ((fun _ : Fin 1 => true) = fun _ => !b) ↔ b = false := by
    intro b; rw [fin1_bool_eq_iff]; cases b <;> simp
  have hneq0 : ∀ b : Bool, ((fun _ : Fin 1 => false) = fun _ => !b) ↔ b = true := by
    intro b; rw [fin1_bool_eq_iff]; cases b <;> simp
  simp only [fin1_bool_eq_iff, hneq1, hneq0]
  cases y 0 <;> cases x 0
  · simp; congr 1; ring
  · simp
  · simp
  · simp; congr 1; ring

/-- Single-qubit phase-shift matrix `P(φ) = diag(1, e^{iφ})` (`main.tex:109`, Footnote 3). -/
noncomputable def phaseMatrix (φ : ℝ) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ :=
  Matrix.of fun y x =>
    if y 0 = x 0 then (if x 0 then Complex.exp (Complex.I * φ) else 1) else 0

theorem phaseMatrix_mem_unitaryGroup (φ : ℝ) : phaseMatrix φ ∈ unitaryGroup (Fin 1 → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext y x
  rw [Matrix.mul_apply, Matrix.one_apply, sum_fin1_bool, if_congr (fin1_bool_eq_iff y x) rfl rfl]
  simp only [Matrix.star_apply, phaseMatrix, Matrix.of_apply, Complex.star_def]
  cases y 0 <;> cases x 0
  · simp
  · simp
  · simp
  · simp only [↓reduceIte, Bool.true_eq_false, mul_zero, add_zero, map_zero]
    exact exp_I_mul_star_exp_I φ

/-- Single-qubit phase-shift gate `P(φ) : Gate 1`. -/
noncomputable def gatePhase (φ : ℝ) : Gate 1 :=
  ⟨phaseMatrix φ, phaseMatrix_mem_unitaryGroup φ⟩

@[simp]
theorem gatePhase_apply (φ : ℝ) (y x : Fin 1 → Bool) :
    (gatePhase φ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      if y 0 = x 0 then (if x 0 then Complex.exp (Complex.I * φ) else 1) else 0 := by rfl

theorem gatePhase_zero : gatePhase 0 = 1 := by
  apply Subtype.ext
  ext y x
  rw [OneMemClass.coe_one, Matrix.one_apply, if_congr (fin1_bool_eq_iff y x) rfl rfl,
    gatePhase_apply]
  cases y 0 <;> cases x 0 <;> simp

/-- Composite Grover–Rudolph single-qubit gate `P(φ) · R_y(θ)` (`eq:layer_k`, `main.tex:112`). -/
noncomputable def gatePhaseRy (θ φ : ℝ) : Gate 1 :=
  gatePhase φ * gateRy θ

theorem gatePhaseRy_apply (θ φ : ℝ) (y x : Fin 1 → Bool) :
    (gatePhaseRy θ φ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      match y 0, x 0 with
      | false, false => (Real.cos (θ / 2) : ℂ)
      | false, true => -(Real.sin (θ / 2) : ℂ)
      | true, false => Complex.exp (Complex.I * φ) * (Real.sin (θ / 2) : ℂ)
      | true, true => Complex.exp (Complex.I * φ) * (Real.cos (θ / 2) : ℂ) := by
  simp only [gatePhaseRy, Submonoid.coe_mul, Matrix.mul_apply, sum_fin1_bool,
    gatePhase_apply, gateRy_apply]
  cases y 0 <;> cases x 0 <;> simp

theorem gatePhaseRy_zero_zero : gatePhaseRy 0 0 = 1 := by
  rw [gatePhaseRy, gatePhase_zero, gateRy_zero, mul_one]

/-- Exact relation `P(φ) · R_y(θ) = e^{iφ/2} · R_z(φ) · R_y(θ)` underlying the 2-CNOT,
4-single-qubit-gate controlled decomposition (`main.tex:299-301`). -/
theorem gatePhaseRy_eq_smul_rz_mul_ry (θ φ : ℝ) :
    (gatePhaseRy θ φ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) =
      Complex.exp (Complex.I * (φ / 2 : ℝ)) •
        ((gateRz φ * gateRy θ : Gate 1) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) := by
  ext y x
  rw [gatePhaseRy_apply, Matrix.smul_apply, smul_eq_mul, Submonoid.coe_mul, Matrix.mul_apply,
    sum_fin1_bool]
  simp only [gateRz_apply, gateRy_apply]
  have h0 : Complex.exp (Complex.I * (φ / 2 : ℝ)) *
      Complex.exp (-(Complex.I * (φ / 2 : ℝ))) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have h1 : Complex.exp (Complex.I * (φ / 2 : ℝ)) *
      Complex.exp (Complex.I * (φ / 2 : ℝ)) = Complex.exp (Complex.I * (φ : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1; push_cast; ring
  cases y 0 <;> cases x 0
  · simp only [↓reduceIte, Bool.false_eq_true, zero_mul, zero_add, ← mul_assoc, h0, one_mul]
  · simp only [↓reduceIte, Bool.false_eq_true, zero_mul, zero_add, mul_neg, ← mul_assoc, h0,
      one_mul]
  · simp only [↓reduceIte, Bool.true_eq_false, zero_mul, add_zero, ← mul_assoc, h1]
  · simp only [↓reduceIte, Bool.true_eq_false, zero_mul, add_zero, ← mul_assoc, h1]

/-- Literal matrix from Footnote 3 (`main.tex:109`):
`R_y(θ)|0⟩ = cos(θ/2)|0⟩ + i sin(θ/2)|1⟩` and `R_y(θ)|1⟩ = cos(θ/2)|0⟩ - i sin(θ/2)|1⟩`. -/
noncomputable def footnote3RyMatrix (θ : ℝ) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ :=
  Matrix.of fun y x =>
    match y 0, x 0 with
    | false, false => (Real.cos (θ / 2) : ℂ)
    | false, true => (Real.cos (θ / 2) : ℂ)
    | true, false => Complex.I * (Real.sin (θ / 2) : ℂ)
    | true, true => -(Complex.I * (Real.sin (θ / 2) : ℂ))

/-- Formalization note witness (`main.tex:109`, Footnote 3): the literal formula in Footnote 3
fails to be unitary (for instance at `θ = 0`, where the top-left entry of `M M†` equals `2 ≠ 1`). -/
theorem footnote3RyMatrix_not_mem_unitaryGroup :
    footnote3RyMatrix 0 ∉ unitaryGroup (Fin 1 → Bool) ℂ := by
  intro h
  have hmul := Matrix.mem_unitaryGroup_iff.mp h
  have h00 := congrFun (congrFun hmul (fun _ => false)) (fun _ => false)
  rw [Matrix.mul_apply, Matrix.one_apply, sum_fin1_bool] at h00
  simp only [Matrix.star_apply, footnote3RyMatrix, Matrix.of_apply, zero_div, Real.cos_zero,
    Real.sin_zero, Complex.ofReal_one, Complex.ofReal_zero, mul_zero, neg_zero, star_one,
    mul_one, ↓reduceIte] at h00
  norm_num at h00

/-! ### Elementary gate set and exact gate-count metrics -/

/-- The elementary gate set of `arXiv:2310.19309` (`main.tex:298-301`, `main.tex:620-626`):
all single-qubit gates, CNOT (`Gate.cnot`), and Toffoli (`Gate.toffoli`). -/
def ElementaryGateSet : Set (Σ k, Gate k) :=
  { g | g.1 = 1 ∨ g = ⟨2, Gate.cnot⟩ ∨ g = ⟨3, Gate.toffoli⟩ }

/-- Number of single-qubit gates (`arity = 1`) in a circuit `C`. -/
def oneQubitCount {N : ℕ} (C : Circuit N) : ℕ :=
  C.countP (fun g => g.arity == 1)

/-- Number of 2-qubit (CNOT) gates (`arity = 2`) in a circuit `C`. -/
def cnotCount {N : ℕ} (C : Circuit N) : ℕ :=
  C.countP (fun g => g.arity == 2)

/-- Number of 3-qubit (Toffoli) gates (`arity = 3`) in a circuit `C`. -/
def toffoliCount {N : ℕ} (C : Circuit N) : ℕ :=
  C.countP (fun g => g.arity == 3)

/-- Weighted gate cost `toffoliCount C * cT + cnotCount C * cCNOT + oneQubitCount C * c1`,
matching `C_T`, `C_{CNOT}`, `C_1` in `eq:cost_perm` (`main.tex:620-626`). -/
def weightedCost {N : ℕ} (cT cCNOT c1 : ℕ) (C : Circuit N) : ℕ :=
  toffoliCount C * cT + cnotCount C * cCNOT + oneQubitCount C * c1

theorem weightedCost_eq {N : ℕ} (cT cCNOT c1 : ℕ) (C : Circuit N) :
    weightedCost cT cCNOT c1 C =
      toffoliCount C * cT + cnotCount C * cCNOT + oneQubitCount C * c1 := by rfl

@[simp] theorem oneQubitCount_nil {N : ℕ} : oneQubitCount ([] : Circuit N) = 0 := by rfl
@[simp] theorem cnotCount_nil {N : ℕ} : cnotCount ([] : Circuit N) = 0 := by rfl
@[simp] theorem toffoliCount_nil {N : ℕ} : toffoliCount ([] : Circuit N) = 0 := by rfl

@[simp] theorem oneQubitCount_cons {N : ℕ} (g : PlacedGate N) (C : Circuit N) :
    oneQubitCount (g :: C) = (if g.arity == 1 then 1 else 0) + oneQubitCount C := by
  simp only [oneQubitCount, List.countP_cons]; split_ifs <;> omega

@[simp] theorem cnotCount_cons {N : ℕ} (g : PlacedGate N) (C : Circuit N) :
    cnotCount (g :: C) = (if g.arity == 2 then 1 else 0) + cnotCount C := by
  simp only [cnotCount, List.countP_cons]; split_ifs <;> omega

@[simp] theorem toffoliCount_cons {N : ℕ} (g : PlacedGate N) (C : Circuit N) :
    toffoliCount (g :: C) = (if g.arity == 3 then 1 else 0) + toffoliCount C := by
  simp only [toffoliCount, List.countP_cons]; split_ifs <;> omega

@[simp] theorem oneQubitCount_append {N : ℕ} (C D : Circuit N) :
    oneQubitCount (C ++ D) = oneQubitCount C + oneQubitCount D :=
  List.countP_append ..

@[simp] theorem cnotCount_append {N : ℕ} (C D : Circuit N) :
    cnotCount (C ++ D) = cnotCount C + cnotCount D :=
  List.countP_append ..

@[simp] theorem toffoliCount_append {N : ℕ} (C D : Circuit N) :
    toffoliCount (C ++ D) = toffoliCount C + toffoliCount D :=
  List.countP_append ..

@[simp] theorem oneQubitCount_reverse {N : ℕ} (C : Circuit N) :
    oneQubitCount C.reverse = oneQubitCount C :=
  List.countP_reverse ..

@[simp] theorem cnotCount_reverse {N : ℕ} (C : Circuit N) :
    cnotCount C.reverse = cnotCount C :=
  List.countP_reverse ..

@[simp] theorem toffoliCount_reverse {N : ℕ} (C : Circuit N) :
    toffoliCount C.reverse = toffoliCount C :=
  List.countP_reverse ..

@[simp] theorem oneQubitCount_mapWires {m N : ℕ} (e : Fin m ↪ Fin N) (C : Circuit m) :
    oneQubitCount (Circuit.mapWires e C) = oneQubitCount C := by
  simp [oneQubitCount, Circuit.mapWires, PlacedGate.mapWires, List.countP_map, Function.comp_def]

@[simp] theorem cnotCount_mapWires {m N : ℕ} (e : Fin m ↪ Fin N) (C : Circuit m) :
    cnotCount (Circuit.mapWires e C) = cnotCount C := by
  simp [cnotCount, Circuit.mapWires, PlacedGate.mapWires, List.countP_map, Function.comp_def]

@[simp] theorem toffoliCount_mapWires {m N : ℕ} (e : Fin m ↪ Fin N) (C : Circuit m) :
    toffoliCount (Circuit.mapWires e C) = toffoliCount C := by
  simp [toffoliCount, Circuit.mapWires, PlacedGate.mapWires, List.countP_map, Function.comp_def]

theorem isOver_elementary_append {N : ℕ} {C D : Circuit N}
    (hC : Circuit.IsOver ElementaryGateSet C) (hD : Circuit.IsOver ElementaryGateSet D) :
    Circuit.IsOver ElementaryGateSet (C ++ D) := by
  intro g hg
  rcases List.mem_append.mp hg with hg | hg
  · exact hC g hg
  · exact hD g hg

theorem isOver_elementary_reverse {N : ℕ} {C : Circuit N}
    (hC : Circuit.IsOver ElementaryGateSet C) : Circuit.IsOver ElementaryGateSet C.reverse := by
  intro g hg
  exact hC g (List.mem_reverse.mp hg)

theorem isOver_elementary_mapWires {m N : ℕ} (e : Fin m ↪ Fin N) {C : Circuit m}
    (hC : Circuit.IsOver ElementaryGateSet C) :
    Circuit.IsOver ElementaryGateSet (Circuit.mapWires e C) := by
  intro g hg
  rcases List.mem_map.mp hg with ⟨g', hg', rfl⟩
  exact hC g' hg'

/-- For any circuit over `ElementaryGateSet`, every gate is counted in exactly one of
`oneQubitCount`, `cnotCount`, or `toffoliCount`. -/
theorem length_eq_counts_of_isOver_elementary {N : ℕ} {C : Circuit N}
    (hC : Circuit.IsOver ElementaryGateSet C) :
    C.length = oneQubitCount C + cnotCount C + toffoliCount C := by
  induction C with
  | nil => simp
  | cons g C ih =>
    have hg : ⟨g.arity, g.gate⟩ ∈ ElementaryGateSet := hC g List.mem_cons_self
    have hC' : Circuit.IsOver ElementaryGateSet C :=
      fun g' hg' => hC g' (List.mem_cons_of_mem _ hg')
    have ih' := ih hC'
    simp only [oneQubitCount, cnotCount, toffoliCount, List.countP_cons, List.length_cons] at ih' ⊢
    rcases hg with h1 | h2 | h3
    · have har : g.arity = 1 := h1
      simp only [har, beq_self_eq_true, ↓reduceIte, show (1 == 2) = false by decide,
        show (1 == 3) = false by decide, Bool.false_eq_true]
      omega
    · have har : g.arity = 2 := congrArg Sigma.fst h2
      simp only [har, beq_self_eq_true, ↓reduceIte, show (2 == 1) = false by decide,
        show (2 == 3) = false by decide, Bool.false_eq_true]
      omega
    · have har : g.arity = 3 := congrArg Sigma.fst h3
      simp only [har, beq_self_eq_true, ↓reduceIte, show (3 == 1) = false by decide,
        show (3 == 2) = false by decide, Bool.false_eq_true]
      omega

theorem weightedCost_append {N : ℕ} (cT cCNOT c1 : ℕ) (C D : Circuit N) :
    weightedCost cT cCNOT c1 (C ++ D) =
      weightedCost cT cCNOT c1 C + weightedCost cT cCNOT c1 D := by
  simp only [weightedCost, toffoliCount_append, cnotCount_append, oneQubitCount_append]
  ring

theorem oneQubitCount_map_eq_length {N : ℕ} {α : Type*} (l : List α) (f : α → PlacedGate N)
    (hf : ∀ a ∈ l, (f a).arity = 1) : oneQubitCount (l.map f) = l.length := by
  rw [oneQubitCount, List.countP_map]
  exact List.countP_eq_length.mpr fun a ha => by simp [hf a ha]

theorem cnotCount_map_eq_length {N : ℕ} {α : Type*} (l : List α) (f : α → PlacedGate N)
    (hf : ∀ a ∈ l, (f a).arity = 2) : cnotCount (l.map f) = l.length := by
  rw [cnotCount, List.countP_map]
  exact List.countP_eq_length.mpr fun a ha => by simp [hf a ha]

theorem oneQubitCount_map_eq_zero {N : ℕ} {α : Type*} (l : List α) (f : α → PlacedGate N)
    (hf : ∀ a ∈ l, (f a).arity ≠ 1) : oneQubitCount (l.map f) = 0 := by
  rw [oneQubitCount, List.countP_map, List.countP_eq_zero]
  intro a ha; simp [hf a ha]

theorem cnotCount_map_eq_zero {N : ℕ} {α : Type*} (l : List α) (f : α → PlacedGate N)
    (hf : ∀ a ∈ l, (f a).arity ≠ 2) : cnotCount (l.map f) = 0 := by
  rw [cnotCount, List.countP_map, List.countP_eq_zero]
  intro a ha; simp [hf a ha]

theorem toffoliCount_map_eq_zero {N : ℕ} {α : Type*} (l : List α) (f : α → PlacedGate N)
    (hf : ∀ a ∈ l, (f a).arity ≠ 3) : toffoliCount (l.map f) = 0 := by
  rw [toffoliCount, List.countP_map, List.countP_eq_zero]
  intro a ha; simp [hf a ha]

/-! ### Placed elementary gates and their action on computational basis states -/

/-- Place a single-qubit gate `U` on wire `q`. -/
def place1 {N : ℕ} (U : Gate 1) (q : Fin N) : PlacedGate N :=
  ⟨1, U, ⟨fun _ => q, fun i j _ => Fin.eq_zero i ▸ (Fin.eq_zero j).symm⟩⟩

/-- Place a Pauli-`X` (`NOT`) gate on wire `q`. -/
noncomputable def placeNot {N : ℕ} (q : Fin N) : PlacedGate N :=
  place1 Gate.not q

/-- Place a `CNOT` gate with control `c` and target `t`. -/
noncomputable def placeCnot {N : ℕ} (c t : Fin N) (hct : c ≠ t) : PlacedGate N :=
  ⟨2, Gate.cnot, ⟨fun i => if i = 0 then c else t, by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all⟩⟩

/-- Place a `Toffoli` gate with controls `c₁, c₂` and target `t`. -/
noncomputable def placeToffoli {N : ℕ} (c₁ c₂ t : Fin N)
    (h₁₂ : c₁ ≠ c₂) (h₁t : c₁ ≠ t) (h₂t : c₂ ≠ t) : PlacedGate N :=
  ⟨3, Gate.toffoli, ⟨fun i => if i = 0 then c₁ else if i = 1 then c₂ else t, by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all⟩⟩

theorem place1_mem_elementary {N : ℕ} (U : Gate 1) (q : Fin N) :
    (⟨(place1 U q).arity, (place1 U q).gate⟩ : Σ k, Gate k) ∈ ElementaryGateSet :=
  Or.inl rfl

theorem placeNot_mem_elementary {N : ℕ} (q : Fin N) :
    (⟨(placeNot q).arity, (placeNot q).gate⟩ : Σ k, Gate k) ∈ ElementaryGateSet :=
  Or.inl rfl

theorem placeCnot_mem_elementary {N : ℕ} (c t : Fin N) (hct : c ≠ t) :
    (⟨(placeCnot c t hct).arity, (placeCnot c t hct).gate⟩ : Σ k, Gate k) ∈ ElementaryGateSet :=
  Or.inr (Or.inl rfl)

theorem placeToffoli_mem_elementary {N : ℕ} (c₁ c₂ t : Fin N)
    (h₁₂ : c₁ ≠ c₂) (h₁t : c₁ ≠ t) (h₂t : c₂ ≠ t) :
    (⟨(placeToffoli c₁ c₂ t h₁₂ h₁t h₂t).arity, (placeToffoli c₁ c₂ t h₁₂ h₁t h₂t).gate⟩ :
      Σ k, Gate k) ∈ ElementaryGateSet :=
  Or.inr (Or.inr rfl)

@[simp] theorem place1_arity {N : ℕ} (U : Gate 1) (q : Fin N) : (place1 U q).arity = 1 := by rfl
@[simp] theorem placeNot_arity {N : ℕ} (q : Fin N) : (placeNot q).arity = 1 := by rfl
@[simp] theorem placeCnot_arity {N : ℕ} (c t : Fin N) (h : c ≠ t) :
    (placeCnot c t h).arity = 2 := by rfl
@[simp] theorem placeToffoli_arity {N : ℕ} (c₁ c₂ t : Fin N)
    (h₁₂ : c₁ ≠ c₂) (h₁t : c₁ ≠ t) (h₂t : c₂ ≠ t) :
    (placeToffoli c₁ c₂ t h₁₂ h₁t h₂t).arity = 3 := by rfl

theorem oneQubitCount_singleton_place1 {N : ℕ} (U : Gate 1) (q : Fin N) :
    oneQubitCount [place1 U q] = 1 := by rfl
theorem cnotCount_singleton_place1 {N : ℕ} (U : Gate 1) (q : Fin N) :
    cnotCount [place1 U q] = 0 := by rfl
theorem toffoliCount_singleton_place1 {N : ℕ} (U : Gate 1) (q : Fin N) :
    toffoliCount [place1 U q] = 0 := by rfl

theorem oneQubitCount_singleton_placeNot {N : ℕ} (q : Fin N) :
    oneQubitCount [placeNot q] = 1 := by rfl
theorem cnotCount_singleton_placeNot {N : ℕ} (q : Fin N) :
    cnotCount [placeNot q] = 0 := by rfl
theorem toffoliCount_singleton_placeNot {N : ℕ} (q : Fin N) :
    toffoliCount [placeNot q] = 0 := by rfl

theorem oneQubitCount_singleton_placeCnot {N : ℕ} (c t : Fin N) (h : c ≠ t) :
    oneQubitCount [placeCnot c t h] = 0 := by rfl
theorem cnotCount_singleton_placeCnot {N : ℕ} (c t : Fin N) (h : c ≠ t) :
    cnotCount [placeCnot c t h] = 1 := by rfl
theorem toffoliCount_singleton_placeCnot {N : ℕ} (c t : Fin N) (h : c ≠ t) :
    toffoliCount [placeCnot c t h] = 0 := by rfl

theorem oneQubitCount_singleton_placeToffoli {N : ℕ} (c₁ c₂ t : Fin N)
    (h₁₂ : c₁ ≠ c₂) (h₁t : c₁ ≠ t) (h₂t : c₂ ≠ t) :
    oneQubitCount [placeToffoli c₁ c₂ t h₁₂ h₁t h₂t] = 0 := by rfl
theorem cnotCount_singleton_placeToffoli {N : ℕ} (c₁ c₂ t : Fin N)
    (h₁₂ : c₁ ≠ c₂) (h₁t : c₁ ≠ t) (h₂t : c₂ ≠ t) :
    cnotCount [placeToffoli c₁ c₂ t h₁₂ h₁t h₂t] = 0 := by rfl
theorem toffoliCount_singleton_placeToffoli {N : ℕ} (c₁ c₂ t : Fin N)
    (h₁₂ : c₁ ≠ c₂) (h₁t : c₁ ≠ t) (h₂t : c₂ ≠ t) :
    toffoliCount [placeToffoli c₁ c₂ t h₁₂ h₁t h₂t] = 1 := by rfl

/-- Action of a placed single-qubit gate `U` on a basis state `|x⟩`. -/
theorem eval_place1_ket {N : ℕ} (U : Gate 1) (q : Fin N) (x : Fin N → Bool) :
    (place1 U q).eval (ket x) =
      (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => false) (fun _ => x q) •
          ket (Function.update x q false) +
        (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => true) (fun _ => x q) •
          ket (Function.update x q true) := by
  classical
  ext y
  rw [PlacedGate.eval_ket_apply, PlacedGate.matrix_apply, WithLp.ofLp_add, Pi.add_apply,
    WithLp.ofLp_smul, WithLp.ofLp_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    ket_apply, ket_apply]
  change (if ∀ j : Fin N, (¬∃ _ : Fin 1, q = j) → y j = x j then
      (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => y q) (fun _ => x q)
    else 0) = _
  have hoff : (∀ j : Fin N, (¬∃ _ : Fin 1, q = j) → y j = x j) ↔
      ∀ j : Fin N, j ≠ q → y j = x j := by
    constructor
    · intro h j hj; exact h j fun ⟨_, hi⟩ => hj hi.symm
    · intro h j hj; exact h j fun hq => hj ⟨0, hq.symm⟩
  rw [if_congr hoff rfl rfl]
  by_cases hagree : ∀ j : Fin N, j ≠ q → y j = x j
  · rw [ite_eq_left hagree]
    have heq (b : Bool) : y = Function.update x q b ↔ y q = b := by
      constructor
      · intro h; rw [h]; simp
      · intro h; funext j; by_cases hj : j = q
        · subst hj; simp [h]
        · simp [hj, hagree j hj]
    cases hyq : y q <;> simp [heq, hyq]
  · rw [ite_eq_right hagree]
    have hne (b : Bool) : y ≠ Function.update x q b := by
      intro h
      apply hagree
      intro j hj
      rw [h, Function.update_of_ne hj]
    simp [hne]

/-- Action of a placed `NOT` gate on a basis state `|x⟩`. -/
theorem eval_placeNot_ket {N : ℕ} (q : Fin N) (x : Fin N → Bool) :
    (placeNot q).eval (ket x) = ket (Function.update x q (!x q)) := by
  rw [placeNot, eval_place1_ket]
  simp only [Gate.not_apply]
  cases hxq : x q
  · have h1 : (fun _ : Fin 1 => false) ≠ fun _ => true := fun h => by
      have := congrFun h 0; simp at this
    simp [h1]
  · have h1 : (fun _ : Fin 1 => true) ≠ fun _ => false := fun h => by
      have := congrFun h 0; simp at this
    simp [h1]

/-- Action of a placed `CNOT` gate on a basis state `|x⟩`. -/
theorem eval_placeCnot_ket {N : ℕ} (c t : Fin N) (hct : c ≠ t) (x : Fin N → Bool) :
    (placeCnot c t hct).eval (ket x) = ket (Function.update x t (x t ^^ x c)) := by
  let A : Fin 2 ↪ Fin N :=
    ⟨fun i => if i = 0 then c else t, by
      intro i j hij; fin_cases i <;> fin_cases j <;> simp_all⟩
  have hperm := PlacedGate.eval_ofPerm_ket
    (Function.Involutive.toPerm (fun z : Fin 2 → Bool => Function.update z 1 (z 1 ^^ z 0))
      (fun z => by funext i; fin_cases i <;> simp [Function.update])) A x
  change (PlacedGate.mk 2 (Gate.ofPerm _) A).eval (ket x) = _
  rw [hperm]
  congr 1
  funext j
  by_cases hjc : j = c
  · subst hjc
    have h0 : A 0 = j := rfl
    rw [Function.update_of_ne hct, ← h0, splitEquiv_symm_apply_wire]
    simp [Function.Involutive.toPerm, A]
  · by_cases hjt : j = t
    · subst hjt
      have h1 : A 1 = j := rfl
      rw [Function.update_self, ← h1, splitEquiv_symm_apply_wire]
      simp [Function.Involutive.toPerm, A]
      rfl
    · have hnot : ¬∃ i : Fin 2, A i = j := by
        rintro ⟨i, hi⟩
        fin_cases i
        · exact hjc hi.symm
        · exact hjt hi.symm
      rw [splitEquiv_symm_apply_of_not _ _ _ j hnot, Function.update_of_ne hjt]
      rfl

/-- Action of a placed `Toffoli` gate on a basis state `|x⟩`. -/
theorem eval_placeToffoli_ket {N : ℕ} (c₁ c₂ t : Fin N)
    (h₁₂ : c₁ ≠ c₂) (h₁t : c₁ ≠ t) (h₂t : c₂ ≠ t) (x : Fin N → Bool) :
    (placeToffoli c₁ c₂ t h₁₂ h₁t h₂t).eval (ket x) =
      ket (Function.update x t (x t ^^ (x c₁ && x c₂))) := by
  let A : Fin 3 ↪ Fin N :=
    ⟨fun i => if i = 0 then c₁ else if i = 1 then c₂ else t, by
      intro i j hij; fin_cases i <;> fin_cases j <;> simp_all⟩
  have hperm := PlacedGate.eval_ofPerm_ket
    (Function.Involutive.toPerm (fun z : Fin 3 → Bool =>
        Function.update z 2 (z 2 ^^ (z 0 && z 1)))
      (fun z => by funext i; fin_cases i <;> simp [Function.update])) A x
  change (PlacedGate.mk 3 (Gate.ofPerm _) A).eval (ket x) = _
  rw [hperm]
  congr 1
  funext j
  by_cases hj1 : j = c₁
  · subst hj1
    have h0 : A 0 = j := rfl
    rw [Function.update_of_ne h₁t, ← h0, splitEquiv_symm_apply_wire]
    simp [Function.Involutive.toPerm, A]
  · by_cases hj2 : j = c₂
    · subst hj2
      have h1 : A 1 = j := rfl
      rw [Function.update_of_ne h₂t, ← h1, splitEquiv_symm_apply_wire]
      simp [Function.Involutive.toPerm, A]
    · by_cases hjt : j = t
      · subst hjt
        have h2 : A 2 = j := rfl
        rw [Function.update_self, ← h2, splitEquiv_symm_apply_wire]
        simp [Function.Involutive.toPerm, A]
        rfl
      · have hnot : ¬∃ i : Fin 3, A i = j := by
          rintro ⟨i, hi⟩
          fin_cases i
          · exact hj1 hi.symm
          · exact hj2 hi.symm
          · exact hjt hi.symm
        rw [splitEquiv_symm_apply_of_not _ _ _ j hnot, Function.update_of_ne hjt]
        rfl

/-- Composing two placed single-qubit gates on the same wire multiplies their unitaries. -/
theorem eval_place1_place1 {N : ℕ} (U V : Gate 1) (q : Fin N) (ψ : Qubits N) :
    (place1 V q).eval ((place1 U q).eval ψ) = (place1 (V * U) q).eval ψ := by
  have hm : (place1 V q).matrix * (place1 U q).matrix = (place1 (V * U) q).matrix := by
    simp only [PlacedGate.matrix, place1]
    exact (MonoidHom.map_mul (place _) V U).symm
  simpa [PlacedGate.eval, hm] using
    (unitaryEquiv_mul (place1 V q).matrix (place1 U q).matrix ψ).symm

/-- A placed gate whose matrix is self-inverse (`g.gate * g.gate = 1`) is involutive on states. -/
theorem eval_involutive_of_gate_sq_one {N : ℕ} (g : PlacedGate N) (hg : g.gate * g.gate = 1)
    (ψ : Qubits N) : g.eval (g.eval ψ) = ψ := by
  have hm : g.matrix * g.matrix = 1 := by
    simp only [PlacedGate.matrix, ← map_mul, hg, map_one]
  rw [PlacedGate.eval, ← unitaryEquiv_mul, hm, unitaryEquiv_one]

/-- Reversing a circuit of self-inverse gates (`∀ g ∈ C, g.gate * g.gate = 1`) is its inverse. -/
theorem eval_reverse_eval_of_involutive {N : ℕ} (C : Circuit N)
    (hC : ∀ g ∈ C, g.gate * g.gate = 1) (ψ : Qubits N) :
    Circuit.eval C.reverse (C.eval ψ) = ψ := by
  induction C generalizing ψ with
  | nil => simp
  | cons g C ih =>
    rw [List.reverse_cons, Circuit.eval_cons, Circuit.eval_append,
      ih (fun g' hg' => hC g' (List.mem_cons_of_mem _ hg')), Circuit.eval_cons, Circuit.eval_nil]
    exact eval_involutive_of_gate_sq_one g (hC g List.mem_cons_self) ψ

theorem gate_not_mul_self : Gate.not * Gate.not = 1 := by
  apply Subtype.ext
  ext y x
  rw [Submonoid.coe_mul, Matrix.mul_apply, OneMemClass.coe_one, Matrix.one_apply, sum_fin1_bool]
  simp only [Gate.not_apply, fin1_bool_eq_iff]
  cases y 0 <;> cases x 0 <;> simp

theorem gate_toffoli_mul_self : Gate.toffoli * Gate.toffoli = 1 := by
  apply Subtype.ext
  have hInvol : Function.Involutive
      (fun x : Fin 3 → Bool => Function.update x 2 (x 2 ^^ (x 0 && x 1))) := by
    intro x; funext i; fin_cases i <;> simp [Function.update]
  let σ : Equiv.Perm (Fin 3 → Bool) := Function.Involutive.toPerm _ hInvol
  have hinv : σ⁻¹ = σ := by
    ext x
    simp [σ, Function.Involutive.toPerm]
  have hsq : σ * σ = 1 := Equiv.Perm.ext hInvol
  change σ⁻¹.permMatrix ℂ * σ⁻¹.permMatrix ℂ = 1
  rw [hinv, ← Matrix.permMatrix_mul, hsq, Matrix.permMatrix_one]

theorem placeNot_gate_mul_self {N : ℕ} (q : Fin N) :
    (placeNot q).gate * (placeNot q).gate = 1 :=
  gate_not_mul_self

theorem placeToffoli_gate_mul_self {N : ℕ} (c₁ c₂ t : Fin N)
    (h₁₂ : c₁ ≠ c₂) (h₁t : c₁ ≠ t) (h₂t : c₂ ≠ t) :
    (placeToffoli c₁ c₂ t h₁₂ h₁t h₂t).gate * (placeToffoli c₁ c₂ t h₁₂ h₁t h₂t).gate = 1 :=
  gate_toffoli_mul_self

/-! ### Exact 2-CNOT, 4-single-qubit decomposition of `ctrl-(P(φ) · R_y(θ))` -/

/-- Exact Nielsen–Chuang ABC decomposition of a singly-controlled `P(φ) · R_y(θ)` gate
with control `c` and target `t` (`main.tex:299-301`): 4 single-qubit gates, 2 CNOTs, 0 Toffolis. -/
noncomputable def ctrlPhaseRyCircuit {N : ℕ} (c t : Fin N) (hct : c ≠ t) (θ φ : ℝ) : Circuit N :=
  [ place1 (gateRz (-φ / 2)) t
  , placeCnot c t hct
  , place1 (gateRy (-θ / 2) * gateRz (-φ / 2)) t
  , placeCnot c t hct
  , place1 (gateRz φ * gateRy (θ / 2)) t
  , place1 (gatePhase (φ / 2)) c ]

theorem ctrlPhaseRyCircuit_isOver {N : ℕ} (c t : Fin N) (hct : c ≠ t) (θ φ : ℝ) :
    Circuit.IsOver ElementaryGateSet (ctrlPhaseRyCircuit c t hct θ φ) := by
  intro g hg
  simp only [ctrlPhaseRyCircuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
  · exact place1_mem_elementary _ _
  · exact placeCnot_mem_elementary _ _ _
  · exact place1_mem_elementary _ _
  · exact placeCnot_mem_elementary _ _ _
  · exact place1_mem_elementary _ _
  · exact place1_mem_elementary _ _

@[simp] theorem ctrlPhaseRyCircuit_oneQubitCount {N : ℕ} (c t : Fin N) (hct : c ≠ t) (θ φ : ℝ) :
    oneQubitCount (ctrlPhaseRyCircuit c t hct θ φ) = 4 := by rfl

@[simp] theorem ctrlPhaseRyCircuit_cnotCount {N : ℕ} (c t : Fin N) (hct : c ≠ t) (θ φ : ℝ) :
    cnotCount (ctrlPhaseRyCircuit c t hct θ φ) = 2 := by rfl

@[simp] theorem ctrlPhaseRyCircuit_toffoliCount {N : ℕ} (c t : Fin N) (hct : c ≠ t) (θ φ : ℝ) :
    toffoliCount (ctrlPhaseRyCircuit c t hct θ φ) = 0 := by rfl

private lemma eval_placeCnot_on_control {N : ℕ} (c t : Fin N) (hct : c ≠ t)
    (b : Bool) (ψ : Qubits N)
    (hψ : ∀ y : Fin N → Bool, y c ≠ b → ψ.ofLp y = 0) :
    (placeCnot c t hct).eval ψ = if b then (placeNot t).eval ψ else ψ := by
  rw [← sum_smul_ket ψ, map_sum]
  split_ifs with hb
  · rw [map_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : y c = true
    · simp only [map_smul, eval_placeCnot_ket, eval_placeNot_ket, hy, Bool.xor_true]
    · have h0 : ψ.ofLp y = 0 := hψ y (by rw [hb]; exact hy)
      simp [h0]
  · refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : y c = false
    · simp only [map_smul, eval_placeCnot_ket, hy, Bool.xor_false, Function.update_eq_self]
    · have h0 : ψ.ofLp y = 0 := hψ y (by
        have hbf : b = false := Bool.eq_false_iff.mpr hb
        rw [hbf]; exact hy)
      simp [h0]

private lemma place1_preserves_control_support {N : ℕ} (U : Gate 1) (c t : Fin N) (hct : c ≠ t)
    (b : Bool) (ψ : Qubits N) (hψ : ∀ y : Fin N → Bool, y c ≠ b → ψ.ofLp y = 0) :
    ∀ y : Fin N → Bool, y c ≠ b → ((place1 U t).eval ψ).ofLp y = 0 := by
  intro y hy
  rw [← sum_smul_ket ψ, map_sum, WithLp.ofLp_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun z _ => ?_
  rw [map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  by_cases hzc : z c = b
  · rw [eval_place1_ket, WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_smul, WithLp.ofLp_smul,
      Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, ket_apply, ket_apply]
    have hne (b' : Bool) : y ≠ Function.update z t b' := by
      intro h
      have := congrFun h c
      rw [Function.update_of_ne hct, hzc] at this
      exact hy this
    simp [hne]
  · rw [hψ z hzc, zero_mul]

private lemma place1_gatePhase_on_control {N : ℕ} (φ : ℝ) (c : Fin N) (b : Bool) (ψ : Qubits N)
    (hψ : ∀ y : Fin N → Bool, y c ≠ b → ψ.ofLp y = 0) :
    (place1 (gatePhase φ) c).eval ψ =
      (if b then Complex.exp (Complex.I * φ) else 1) • ψ := by
  rw [← sum_smul_ket ψ, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hy : y c = b
  · rw [map_smul, eval_place1_ket, hy]
    cases b
    · simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, gatePhase_apply,
        zero_smul, add_zero, one_smul]
      rw [← hy, Function.update_eq_self]
    · simp only [↓reduceIte, gatePhase_apply, Bool.false_eq_true, zero_smul, zero_add, smul_smul,
        mul_comm]
      rw [← hy, Function.update_eq_self]
  · simp [hψ y hy]

/-- Exact unitary action of `ctrlPhaseRyCircuit`: applies `P(φ) · R_y(θ)` to `t` iff `x c = true`,
and leaves `|x⟩` unchanged when `x c = false`. -/
theorem ctrlPhaseRyCircuit_eval_ket {N : ℕ} (c t : Fin N) (hct : c ≠ t) (θ φ : ℝ)
    (x : Fin N → Bool) :
    (ctrlPhaseRyCircuit c t hct θ φ).eval (ket x) =
      if x c then (place1 (gatePhaseRy θ φ) t).eval (ket x) else ket x := by
  have hsupp0 : ∀ y : Fin N → Bool, y c ≠ x c → (ket x).ofLp y = 0 := by
    intro y hy
    rw [ket_apply]
    exact ite_eq_right fun h => (hy (congrFun h c)).elim
  have hsupp1 (U : Gate 1) (ψ : Qubits N) (h : ∀ y, y c ≠ x c → ψ.ofLp y = 0) :
      ∀ y, y c ≠ x c → ((place1 U t).eval ψ).ofLp y = 0 :=
    place1_preserves_control_support U c t hct (x c) ψ h
  simp only [ctrlPhaseRyCircuit, Circuit.eval_cons, Circuit.eval_nil]
  have hs1 := hsupp1 (gateRz (-φ / 2)) (ket x) hsupp0
  rw [eval_placeCnot_on_control c t hct (x c) _ hs1]
  by_cases hxc : x c = true
  · simp only [hxc, ↓reduceIte, placeNot]
    have hs2 := hsupp1 Gate.not _ hs1
    have hs3 := hsupp1 (gateRy (-θ / 2) * gateRz (-φ / 2)) _ hs2
    rw [eval_placeCnot_on_control c t hct (x c) _ (by simpa [hxc] using hs3)]
    simp only [hxc, ↓reduceIte, placeNot]
    have hs4 := hsupp1 Gate.not _ hs3
    have hs5 := hsupp1 (gateRz φ * gateRy (θ / 2)) _ hs4
    rw [place1_gatePhase_on_control (φ / 2) c (x c) _ (by simpa [hxc] using hs5)]
    simp only [hxc, ↓reduceIte]
    rw [eval_place1_place1, eval_place1_place1, eval_place1_place1, eval_place1_place1]
    have hprod : gateRz φ * gateRy (θ / 2) * Gate.not *
        (gateRy (-θ / 2) * gateRz (-φ / 2)) * Gate.not * gateRz (-φ / 2) =
        gateRz φ * gateRy θ := by
      have hmid : Gate.not * (gateRy (-θ / 2) * gateRz (-φ / 2)) * Gate.not =
          gateRy (θ / 2) * gateRz (φ / 2) := by
        calc Gate.not * (gateRy (-θ / 2) * gateRz (-φ / 2)) * Gate.not
            = (Gate.not * gateRy (-θ / 2) * Gate.not) *
                (Gate.not * gateRz (-φ / 2) * Gate.not) := by
              simp only [mul_assoc]
              rw [← mul_assoc Gate.not Gate.not, gate_not_mul_self, one_mul]
          _ = gateRy (-(-θ / 2)) * gateRz (-(-φ / 2)) := by
              rw [not_mul_gateRy_mul_not, not_mul_gateRz_mul_not]
          _ = gateRy (θ / 2) * gateRz (φ / 2) := by
              rw [show -(-θ / 2) = θ / 2 by ring, show -(-φ / 2) = φ / 2 by ring]
      calc gateRz φ * gateRy (θ / 2) * Gate.not *
              (gateRy (-θ / 2) * gateRz (-φ / 2)) * Gate.not * gateRz (-φ / 2)
          = gateRz φ * gateRy (θ / 2) *
              (Gate.not * (gateRy (-θ / 2) * gateRz (-φ / 2)) * Gate.not) * gateRz (-φ / 2) := by
            simp only [mul_assoc]
        _ = gateRz φ * gateRy (θ / 2) * (gateRy (θ / 2) * gateRz (φ / 2)) * gateRz (-φ / 2) := by
            rw [hmid]
        _ = gateRz φ * (gateRy (θ / 2) * gateRy (θ / 2)) *
              (gateRz (φ / 2) * gateRz (-φ / 2)) := by
            simp only [mul_assoc]
        _ = gateRz φ * gateRy (θ / 2 + θ / 2) * gateRz (φ / 2 + -φ / 2) := by
            rw [← gateRy_add, ← gateRz_add]
        _ = gateRz φ * gateRy θ := by
            rw [show θ / 2 + θ / 2 = θ by ring, show φ / 2 + -φ / 2 = 0 by ring,
              gateRz_zero, mul_one]
    rw [hprod, eval_place1_ket, eval_place1_ket, gatePhaseRy_eq_smul_rz_mul_ry]
    simp only [Matrix.smul_apply, smul_add, smul_smul, smul_eq_mul]
  · have hxf : x c = false := Bool.eq_false_iff.mpr hxc
    simp only [hxf, Bool.false_eq_true, ↓reduceIte]
    have hs2 := hsupp1 (gateRy (-θ / 2) * gateRz (-φ / 2)) _ hs1
    rw [eval_placeCnot_on_control c t hct (x c) _ (by simpa [hxf] using hs2)]
    simp only [hxf, Bool.false_eq_true, ↓reduceIte]
    have hs3 := hsupp1 (gateRz φ * gateRy (θ / 2)) _ hs2
    rw [place1_gatePhase_on_control (φ / 2) c (x c) _ (by simpa [hxf] using hs3)]
    simp only [hxf, Bool.false_eq_true, ↓reduceIte, one_smul]
    rw [eval_place1_place1, eval_place1_place1]
    have hid : gateRz φ * gateRy (θ / 2) *
        (gateRy (-θ / 2) * gateRz (-φ / 2)) * gateRz (-φ / 2) = 1 := by
      calc gateRz φ * gateRy (θ / 2) *
              (gateRy (-θ / 2) * gateRz (-φ / 2)) * gateRz (-φ / 2)
          = gateRz φ * (gateRy (θ / 2) * gateRy (-θ / 2)) *
              (gateRz (-φ / 2) * gateRz (-φ / 2)) := by simp only [mul_assoc]
        _ = gateRz φ * gateRy (θ / 2 + -θ / 2) * gateRz (-φ / 2 + -φ / 2) := by
            rw [← gateRy_add, ← gateRz_add]
        _ = gateRz φ * gateRz (-φ) := by
            rw [show θ / 2 + -θ / 2 = 0 by ring, show -φ / 2 + -φ / 2 = -φ by ring,
              gateRy_zero, mul_one]
        _ = gateRz (φ + -φ) := (gateRz_add φ (-φ)).symm
        _ = 1 := by rw [add_neg_cancel, gateRz_zero]
    rw [hid]
    change (unitaryEquiv (place (place1 1 t).wires 1)) (ket x) = ket x
    rw [map_one, unitaryEquiv_one]

end Papers.arxiv_2310_19309
