module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominic Gold, Koray Karabina, Francis C.
   Motta, "An Algorithm for Persistent Homology Computation Using Homomorphic Encryption",
   arXiv:2307.01923 (v1), https://arxiv.org/abs/2307.01923v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_01923.LowAndLowComp
public import Papers.arxiv_2307_01923.ArithmeticCircuits

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# Explicit HE Circuits and Exact Multiplicative Depths

This module constructs explicit composable `ArithCircuit ℝ ι` realizations of all approximate
persistent homology primitives, proves exact plaintext and ciphertext correctness under any
`HEScheme ℝ C`, and verifies exact circuit multiplicative depths:
1. Balanced binary-splitting exponentiation (`powCircuit` with exact multiplicative depth
   `f.multDepth + Nat.clog 2 m`),
2. Goldschmidt inversion (`goldschmidtCircuit`, depth `goldDepth`),
3. `Comp` (`compStepCircuit`, `compApproxCircuit`, depth `compDepth`),
4. `MaxIdx` (`maxIdxInitCircuit`, `maxIdxStepCircuit`, `maxIdxApproxCircuit`, depth `maxIdxDepth`),
5. `Low` (`transSCircuit`, `transTLCircuit`, `lowApproxCircuit`),
6. `LowComp` (`transTCCircuit`, `lowCompApproxCircuit`, depth `lowCompDepth`),
7. Gated modulo-2 vector addition (`gatedModTwoAddCircuit`).

All results are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2307_01923

attribute [local simp] HEScheme.dec_enc HEScheme.dec_constEnc HEScheme.dec_add HEScheme.dec_sub
public section

/-! ### Explicit Arithmetic Circuits for Primitives -/

namespace ArithCircuit

/-- Balanced binary-splitting arithmetic circuit computing `f ^ m` for `m : ℕ` with exact
multiplicative depth `f.multDepth + Nat.clog 2 m` for all `m ≥ 1`. -/
def powCircuit {R ι : Type*} [One R] (f : ArithCircuit R ι) (m : ℕ) : ArithCircuit R ι :=
  if m = 0 then .const 1 else
    if m = 2 ^ Nat.log 2 m then squarePow f (Nat.log 2 m)
    else .mul (squarePow f (Nat.log 2 m)) (powCircuit f (m - 2 ^ Nat.log 2 m))
termination_by m
decreasing_by
  have hle : 2 ^ Nat.log 2 m ≤ m := Nat.pow_log_le_self 2 (by assumption)
  have hpos : 0 < 2 ^ Nat.log 2 m := Nat.two_pow_pos _
  omega
/-- Definitional unfolding of `ArithCircuit.powCircuit`. -/
theorem powCircuit_def {R ι : Type*} [One R] (f : ArithCircuit R ι) (m : ℕ) :
    powCircuit f m = if m = 0 then .const 1 else
      if m = 2 ^ Nat.log 2 m then squarePow f (Nat.log 2 m)
      else .mul (squarePow f (Nat.log 2 m)) (powCircuit f (m - 2 ^ Nat.log 2 m)) := by
  conv_lhs => rw [powCircuit]
/-- Zero-th power circuit returns the constant `1`. -/
@[simp] theorem powCircuit_zero {R ι : Type*} [One R] (f : ArithCircuit R ι) :
    powCircuit f 0 = .const 1 := by rw [powCircuit_def]; rfl
/-- First power circuit returns `f`. -/
@[simp] theorem powCircuit_one {R ι : Type*} [One R] (f : ArithCircuit R ι) :
    powCircuit f 1 = f := by
  rw [powCircuit_def]
  have hlog : Nat.log 2 1 = 0 := Nat.log_one_right 2
  simp [hlog, squarePow_zero]

/-- Evaluating `powCircuit f m` yields `(f.eval x) ^ m`. -/
@[simp] theorem eval_powCircuit {R ι : Type*} [Ring R] (f : ArithCircuit R ι) (m : ℕ)
    (x : ι → R) : (powCircuit f m).eval x = (f.eval x) ^ m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rw [powCircuit_def]; split_ifs with h0 hpow
    · subst h0; simp
    · rw [eval_squarePow, ← hpow]
    · have hle : 2 ^ Nat.log 2 m ≤ m := Nat.pow_log_le_self 2 h0
      have hpos : 0 < 2 ^ Nat.log 2 m := Nat.two_pow_pos _
      have hh := ih (m - 2 ^ Nat.log 2 m) (by omega)
      rw [eval_mul, eval_squarePow, hh, ← pow_add, Nat.add_sub_of_le hle]

/-- For every `m ≥ 1`, `powCircuit f m` has exact multiplicative depth
`f.multDepth + Nat.clog 2 m`. -/
@[simp] theorem multDepth_powCircuit {R ι : Type*} [One R] (f : ArithCircuit R ι) {m : ℕ}
    (hm : 1 ≤ m) : (powCircuit f m).multDepth = f.multDepth + Nat.clog 2 m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    have h0 : m ≠ 0 := by omega
    rw [powCircuit_def, ite_eq_right_iff.mpr fun h ↦ absurd h h0]
    split_ifs with hpow
    · conv_lhs => rw [multDepth_squarePow]
      conv_rhs => rw [hpow, Nat.clog_pow _ _ (by norm_num)]
    · have hle : 2 ^ Nat.log 2 m ≤ m := Nat.pow_log_le_self 2 h0
      have hlt : m < 2 ^ (Nat.log 2 m + 1) := Nat.lt_pow_succ_log_self (by norm_num) m
      have hpos : 0 < 2 ^ Nat.log 2 m := Nat.two_pow_pos _
      have hm_lt : 2 ^ Nat.log 2 m < m := lt_of_le_of_ne hle (Ne.symm hpow)
      have hih := ih (m - 2 ^ Nat.log 2 m) (by omega) (by omega)
      have hclog_sub : Nat.clog 2 (m - 2 ^ Nat.log 2 m) ≤ Nat.log 2 m := by
        rw [Nat.clog_le_iff_le_pow (by norm_num)]
        have h2 : 2 ^ (Nat.log 2 m + 1) = 2 * 2 ^ Nat.log 2 m := by rw [pow_succ']
        omega
      have hclog_m : Nat.clog 2 m = Nat.log 2 m + 1 := le_antisymm
        ((Nat.clog_le_iff_le_pow (by norm_num)).mpr (Nat.le_of_lt hlt))
        ((Nat.lt_clog_iff_pow_lt (by norm_num)).mpr hm_lt)
      rw [multDepth_mul, multDepth_squarePow, hih, max_eq_left (by omega), hclog_m, Nat.add_assoc]

/-- For `1 ≤ m`, `powCircuit f m` has multiplicative depth at least `f.multDepth`. -/
theorem multDepth_le_powCircuit {R ι : Type*} [One R] (f : ArithCircuit R ι) {m : ℕ}
    (hm : 1 ≤ m) : f.multDepth ≤ (powCircuit f m).multDepth := by
  rw [multDepth_powCircuit f hm]; exact Nat.le_add_right _ _

private lemma sup_univ_castSucc {n : ℕ} (f : Fin (n + 1) → ℕ) :
    Finset.sup Finset.univ f =
      max (Finset.sup Finset.univ fun i : Fin n ↦ f i.castSucc) (f (Fin.last n)) := by
  apply le_antisymm
  · rw [Finset.sup_le_iff]; intro i _
    by_cases h : i = Fin.last n
    · subst h; exact le_max_right _ _
    · let j : Fin n := ⟨i.val, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ i.isLt)
        fun he ↦ h (Fin.ext he)⟩
      have hj : j.castSucc = i := Fin.ext rfl
      rw [← hj]
      exact le_trans (Finset.le_sup (f := fun j : Fin n ↦ f j.castSucc) (Finset.mem_univ j))
        (le_max_left _ _)
  · refine max_le (Finset.sup_le_iff.mpr fun j _ ↦ Finset.le_sup (Finset.mem_univ j.castSucc))
      (Finset.le_sup (Finset.mem_univ (Fin.last n)))

/-- Exact multiplicative depth of `sumFin m f`. -/
@[simp] theorem multDepth_sumFin {R ι : Type*} [Zero R] (m : ℕ) (f : Fin m → ArithCircuit R ι) :
    (sumFin m f).multDepth = Finset.sup (Finset.univ : Finset (Fin m)) fun i ↦ (f i).multDepth := by
  induction m with
  | zero => simp [sumFin_def]
  | succ k ih =>
    cases k with
    | zero => simp [sumFin_def]
    | succ r =>
      rw [sumFin_def, multDepth_add, ih fun i ↦ f i.castSucc,
        (sup_univ_castSucc fun i ↦ (f i).multDepth).symm]

end ArithCircuit

section PrimitiveCircuits

/-- One step of Goldschmidt's inversion iteration as a pair of arithmetic circuits. -/
def goldschmidtStepCircuit {ι : Type*} (p : ArithCircuit ℝ ι × ArithCircuit ℝ ι) :
    ArithCircuit ℝ ι × ArithCircuit ℝ ι :=
  let bSq := .mul p.2 p.2; (.mul p.1 (.add (.const 1) bSq), bSq)
/-- Definitional unfolding of `goldschmidtStepCircuit`. -/
theorem goldschmidtStepCircuit_def {ι : Type*} :
    (goldschmidtStepCircuit : ArithCircuit ℝ ι × ArithCircuit ℝ ι →
      ArithCircuit ℝ ι × ArithCircuit ℝ ι) =
      fun p ↦ (.mul p.1 (.add (.const 1) (.mul p.2 p.2)), .mul p.2 p.2) := by rfl
/-- Applied unfolding of `goldschmidtStepCircuit`. -/
theorem goldschmidtStepCircuit_apply {ι : Type*} (p : ArithCircuit ℝ ι × ArithCircuit ℝ ι) :
    goldschmidtStepCircuit p = (.mul p.1 (.add (.const 1) (.mul p.2 p.2)), .mul p.2 p.2) := by
  rfl
/-- Plaintext evaluation of `goldschmidtStepCircuit` matches `goldschmidtStep`. -/
@[simp] theorem eval_goldschmidtStepCircuit {ι : Type*}
    (p : ArithCircuit ℝ ι × ArithCircuit ℝ ι) (x : ι → ℝ) :
    ((goldschmidtStepCircuit p).1.eval x, (goldschmidtStepCircuit p).2.eval x) =
      goldschmidtStep (p.1.eval x, p.2.eval x) := by
  rw [goldschmidtStepCircuit_apply, goldschmidtStep_apply]; simp [sq]

/-- Explicit arithmetic circuit computing `goldschmidtInv (c.eval x) d`. -/
def goldschmidtCircuit {ι : Type*} (c : ArithCircuit ℝ ι) (d : ℕ) : ArithCircuit ℝ ι :=
  (Nat.iterate goldschmidtStepCircuit d (.sub (.const 2) c, .sub (.const 1) c)).1
/-- Definitional unfolding of `goldschmidtCircuit`. -/
theorem goldschmidtCircuit_def {ι : Type*} :
    (goldschmidtCircuit : ArithCircuit ℝ ι → ℕ → ArithCircuit ℝ ι) = fun c d ↦
      (Nat.iterate goldschmidtStepCircuit d (.sub (.const 2) c, .sub (.const 1) c)).1 := by rfl
/-- Applied unfolding of `goldschmidtCircuit`. -/
theorem goldschmidtCircuit_apply {ι : Type*} (c : ArithCircuit ℝ ι) (d : ℕ) :
    goldschmidtCircuit c d =
      (Nat.iterate goldschmidtStepCircuit d (.sub (.const 2) c, .sub (.const 1) c)).1 := by rfl

private theorem eval_iterate_goldschmidtStepCircuit {ι : Type*}
    (p : ArithCircuit ℝ ι × ArithCircuit ℝ ι) (d : ℕ) (x : ι → ℝ) :
    ((Nat.iterate goldschmidtStepCircuit d p).1.eval x,
        (Nat.iterate goldschmidtStepCircuit d p).2.eval x) =
      Nat.iterate goldschmidtStep d (p.1.eval x, p.2.eval x) := by
  induction d with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      eval_goldschmidtStepCircuit, ih]

/-- Evaluating `goldschmidtCircuit c d` yields `goldschmidtInv (c.eval x) d`. -/
@[simp] theorem eval_goldschmidtCircuit {ι : Type*} (c : ArithCircuit ℝ ι) (d : ℕ)
    (x : ι → ℝ) : (goldschmidtCircuit c d).eval x = goldschmidtInv (c.eval x) d := by
  rw [goldschmidtCircuit_apply, goldschmidtInv_def]
  simpa using congrArg Prod.fst
    (eval_iterate_goldschmidtStepCircuit (.sub (.const 2) c, .sub (.const 1) c) d x)

/-- Explicit arithmetic circuit for one iteration step `compStep d m`. -/
def compStepCircuit {ι : Type*} (d m : ℕ) (a : ArithCircuit ℝ ι) : ArithCircuit ℝ ι :=
  let am := ArithCircuit.powCircuit a m; let bm := ArithCircuit.powCircuit (.sub (.const 1) a) m
  .mul am (goldschmidtCircuit (.add am bm) d)
/-- Definitional unfolding of `compStepCircuit`. -/
theorem compStepCircuit_def {ι : Type*} (d m : ℕ) :
    (compStepCircuit d m : ArithCircuit ℝ ι → ArithCircuit ℝ ι) = fun a ↦
      .mul (ArithCircuit.powCircuit a m) (goldschmidtCircuit (.add
        (ArithCircuit.powCircuit a m) (ArithCircuit.powCircuit (.sub (.const 1) a) m)) d) := by
  rfl
/-- Applied unfolding of `compStepCircuit`. -/
theorem compStepCircuit_apply {ι : Type*} (d m : ℕ) (a : ArithCircuit ℝ ι) :
    compStepCircuit d m a = .mul (ArithCircuit.powCircuit a m) (goldschmidtCircuit
      (.add (ArithCircuit.powCircuit a m) (ArithCircuit.powCircuit (.sub (.const 1) a) m))
      d) := by rfl
/-- Evaluating `compStepCircuit d m a` yields `compStep d m (a.eval x)`. -/
@[simp] theorem eval_compStepCircuit {ι : Type*} (d m : ℕ) (a : ArithCircuit ℝ ι)
    (x : ι → ℝ) : (compStepCircuit d m a).eval x = compStep d m (a.eval x) := by
  rw [compStepCircuit_apply, compStep_apply]; simp

/-- Explicit arithmetic circuit for Cheon's comparison approximation `compApprox`. -/
noncomputable def compApproxCircuit {ι : Type*} (a b : ArithCircuit ℝ ι)
    (d d' m t : ℕ) : ArithCircuit ℝ ι :=
  Nat.iterate (compStepCircuit d m) t
    (.mul (.smul (1 / 2) a) (goldschmidtCircuit (.smul (1 / 2) (.add a b)) d'))
/-- Definitional unfolding of `compApproxCircuit`. -/
theorem compApproxCircuit_def {ι : Type*} :
    (compApproxCircuit : ArithCircuit ℝ ι → ArithCircuit ℝ ι →
      ℕ → ℕ → ℕ → ℕ → ArithCircuit ℝ ι) = fun a b d d' m t ↦ Nat.iterate (compStepCircuit d m) t
        (.mul (.smul (1 / 2) a) (goldschmidtCircuit (.smul (1 / 2) (.add a b)) d')) := by rfl
/-- Applied unfolding of `compApproxCircuit`. -/
theorem compApproxCircuit_apply {ι : Type*} (a b : ArithCircuit ℝ ι) (d d' m t : ℕ) :
    compApproxCircuit a b d d' m t = Nat.iterate (compStepCircuit d m) t
      (.mul (.smul (1 / 2) a) (goldschmidtCircuit (.smul (1 / 2) (.add a b)) d')) := by rfl
/-- Evaluating `compApproxCircuit` yields `compApprox (a.eval x) (b.eval x) d d' m t`. -/
@[simp] theorem eval_compApproxCircuit {ι : Type*} (a b : ArithCircuit ℝ ι)
    (d d' m t : ℕ) (x : ι → ℝ) :
    (compApproxCircuit a b d d' m t).eval x = compApprox (a.eval x) (b.eval x) d d' m t := by
  rw [compApproxCircuit_apply, compApprox_apply]; induction t with
  | zero => simp [div_eq_inv_mul]
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', eval_compStepCircuit, ih]

private theorem sum_fin_castLE_eq_filter {n : ℕ} (f : Fin n → ℝ) :
    ∑ k : Fin (n - 1), f (Fin.castLE (Nat.sub_le n 1) k) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < n - 1), f j :=
  Finset.sum_bij (fun k _ ↦ Fin.castLE (Nat.sub_le n 1) k)
    (fun k _ ↦ by simp [k.isLt])
    (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
    (fun j hj ↦ ⟨⟨j.val, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    (fun _ _ ↦ rfl)

/-- Explicit vector of arithmetic circuits computing `maxIdxInit`. -/
noncomputable def maxIdxInitCircuit {n : ℕ} {ι : Type*}
    (v : Fin n → ArithCircuit ℝ ι) (d' : ℕ) : Fin n → ArithCircuit ℝ ι :=
  let invSum := goldschmidtCircuit (ArithCircuit.sumFin n fun j ↦ .smul ((n : ℝ)⁻¹) (v j)) d'
  fun i ↦ if (i : ℕ) < n - 1 then .mul (.smul ((n : ℝ)⁻¹) (v i)) invSum
    else .sub (.const 1) (ArithCircuit.sumFin (n - 1) fun j ↦
      .mul (.smul ((n : ℝ)⁻¹) (v (Fin.castLE (Nat.sub_le n 1) j))) invSum)
/-- Definitional unfolding of `maxIdxInitCircuit`. -/
theorem maxIdxInitCircuit_def {n : ℕ} {ι : Type*} :
    (maxIdxInitCircuit : (Fin n → ArithCircuit ℝ ι) → ℕ → Fin n → ArithCircuit ℝ ι) =
      fun (v : Fin n → ArithCircuit ℝ ι) (d' : ℕ) (i : Fin n) ↦
        let invSum :=
          goldschmidtCircuit (ArithCircuit.sumFin n fun j ↦ .smul ((n : ℝ)⁻¹) (v j)) d'
        if (i : ℕ) < n - 1 then .mul (.smul ((n : ℝ)⁻¹) (v i)) invSum
        else .sub (.const 1) (ArithCircuit.sumFin (n - 1) fun j ↦
          .mul (.smul ((n : ℝ)⁻¹) (v (Fin.castLE (Nat.sub_le n 1) j))) invSum) := by rfl
/-- Coordinate evaluation of `maxIdxInitCircuit`. -/
theorem maxIdxInitCircuit_apply {n : ℕ} {ι : Type*} (v : Fin n → ArithCircuit ℝ ι) (d' : ℕ)
    (i : Fin n) :
    maxIdxInitCircuit v d' i =
      let invSum :=
        goldschmidtCircuit (ArithCircuit.sumFin n fun j ↦ .smul ((n : ℝ)⁻¹) (v j)) d'
      if (i : ℕ) < n - 1 then .mul (.smul ((n : ℝ)⁻¹) (v i)) invSum
      else .sub (.const 1) (ArithCircuit.sumFin (n - 1) fun j ↦
        .mul (.smul ((n : ℝ)⁻¹) (v (Fin.castLE (Nat.sub_le n 1) j))) invSum) := by rfl
/-- Evaluating `maxIdxInitCircuit` yields `maxIdxInit`. -/
@[simp] theorem eval_maxIdxInitCircuit {n : ℕ} {ι : Type*}
    (v : Fin n → ArithCircuit ℝ ι) (d' : ℕ) (x : ι → ℝ) (i : Fin n) :
    (maxIdxInitCircuit v d' i).eval x = maxIdxInit (fun j ↦ (v j).eval x) d' i := by
  rw [maxIdxInitCircuit_apply, maxIdxInit_apply]
  have hsum : (ArithCircuit.sumFin n fun j ↦ .smul ((n : ℝ)⁻¹) (v j)).eval x =
      ∑ j : Fin n, (v j).eval x / (n : ℝ) := by
    rw [ArithCircuit.eval_sumFin]; simp [div_eq_inv_mul]
  split_ifs with hi
  · simp [hsum, div_eq_inv_mul]
  · rw [ArithCircuit.eval_sub, ArithCircuit.eval_const, ArithCircuit.eval_sumFin,
      ← sum_fin_castLE_eq_filter]
    congr 1; exact Finset.sum_congr rfl fun k _ ↦ by simp [hsum, div_eq_inv_mul]

/-- Explicit vector of arithmetic circuits computing one step `maxIdxStep d m`. -/
def maxIdxStepCircuit {n : ℕ} {ι : Type*} (d m : ℕ)
    (b : Fin n → ArithCircuit ℝ ι) : Fin n → ArithCircuit ℝ ι :=
  let invSum :=
    goldschmidtCircuit (ArithCircuit.sumFin n fun j ↦ ArithCircuit.powCircuit (b j) m) d
  fun i ↦ if (i : ℕ) < n - 1 then .mul (ArithCircuit.powCircuit (b i) m) invSum
    else .sub (.const 1) (ArithCircuit.sumFin (n - 1) fun j ↦
      .mul (ArithCircuit.powCircuit (b (Fin.castLE (Nat.sub_le n 1) j)) m) invSum)
/-- Definitional unfolding of `maxIdxStepCircuit`. -/
theorem maxIdxStepCircuit_def {n : ℕ} {ι : Type*} (d m : ℕ) :
    (maxIdxStepCircuit d m : (Fin n → ArithCircuit ℝ ι) → Fin n → ArithCircuit ℝ ι) =
      fun (b : Fin n → ArithCircuit ℝ ι) (i : Fin n) ↦
        let invSum :=
          goldschmidtCircuit (ArithCircuit.sumFin n fun j ↦ ArithCircuit.powCircuit (b j) m) d
        if (i : ℕ) < n - 1 then .mul (ArithCircuit.powCircuit (b i) m) invSum
        else .sub (.const 1) (ArithCircuit.sumFin (n - 1) fun j ↦
          .mul (ArithCircuit.powCircuit (b (Fin.castLE (Nat.sub_le n 1) j)) m) invSum) := by rfl
/-- Coordinate evaluation of `maxIdxStepCircuit`. -/
theorem maxIdxStepCircuit_apply {n : ℕ} {ι : Type*} (d m : ℕ)
    (b : Fin n → ArithCircuit ℝ ι) (i : Fin n) :
    maxIdxStepCircuit d m b i =
      let invSum :=
        goldschmidtCircuit (ArithCircuit.sumFin n fun j ↦ ArithCircuit.powCircuit (b j) m) d
      if (i : ℕ) < n - 1 then .mul (ArithCircuit.powCircuit (b i) m) invSum
      else .sub (.const 1) (ArithCircuit.sumFin (n - 1) fun j ↦
        .mul (ArithCircuit.powCircuit (b (Fin.castLE (Nat.sub_le n 1) j)) m) invSum) := by rfl
/-- Evaluating `maxIdxStepCircuit` yields `maxIdxStep`. -/
@[simp] theorem eval_maxIdxStepCircuit {n : ℕ} {ι : Type*} (d m : ℕ)
    (b : Fin n → ArithCircuit ℝ ι) (x : ι → ℝ) (i : Fin n) :
    (maxIdxStepCircuit d m b i).eval x = maxIdxStep d m (fun j ↦ (b j).eval x) i := by
  rw [maxIdxStepCircuit_apply, maxIdxStep_apply]
  have hsum : (ArithCircuit.sumFin n fun j ↦ ArithCircuit.powCircuit (b j) m).eval x =
      ∑ j : Fin n, (b j).eval x ^ m := by rw [ArithCircuit.eval_sumFin]; simp
  split_ifs with hi
  · simp [hsum]
  · rw [ArithCircuit.eval_sub, ArithCircuit.eval_const, ArithCircuit.eval_sumFin,
      ← sum_fin_castLE_eq_filter]
    congr 1; exact Finset.sum_congr rfl fun k _ ↦ by simp [hsum]

/-- Explicit vector of arithmetic circuits computing `maxIdxApprox`. -/
noncomputable def maxIdxApproxCircuit {n : ℕ} {ι : Type*}
    (v : Fin n → ArithCircuit ℝ ι) (d d' m t : ℕ) : Fin n → ArithCircuit ℝ ι :=
  Nat.iterate (maxIdxStepCircuit d m) t (maxIdxInitCircuit v d')
/-- Definitional unfolding of `maxIdxApproxCircuit`. -/
theorem maxIdxApproxCircuit_def {n : ℕ} {ι : Type*} :
    (maxIdxApproxCircuit :
        (Fin n → ArithCircuit ℝ ι) → ℕ → ℕ → ℕ → ℕ → Fin n → ArithCircuit ℝ ι) =
      fun v d d' m t ↦ Nat.iterate (maxIdxStepCircuit d m) t (maxIdxInitCircuit v d') := by rfl
/-- Applied unfolding of `maxIdxApproxCircuit`. -/
theorem maxIdxApproxCircuit_apply {n : ℕ} {ι : Type*}
    (v : Fin n → ArithCircuit ℝ ι) (d d' m t : ℕ) :
    maxIdxApproxCircuit v d d' m t =
      Nat.iterate (maxIdxStepCircuit d m) t (maxIdxInitCircuit v d') := by rfl
/-- Evaluating `maxIdxApproxCircuit` yields `maxIdxApprox`. -/
@[simp] theorem eval_maxIdxApproxCircuit {n : ℕ} {ι : Type*}
    (v : Fin n → ArithCircuit ℝ ι) (d d' m t : ℕ) (x : ι → ℝ) (i : Fin n) :
    (maxIdxApproxCircuit v d d' m t i).eval x =
      maxIdxApprox (fun j ↦ (v j).eval x) d d' m t i := by
  rw [maxIdxApproxCircuit_apply, maxIdxApprox_apply]
  suffices h :
      (fun j ↦ (Nat.iterate (maxIdxStepCircuit d m) t (maxIdxInitCircuit v d') j).eval x) =
        Nat.iterate (maxIdxStep d m) t (maxIdxInit (fun j ↦ (v j).eval x) d') from
    congrFun h i
  induction t with
  | zero => ext j; simp
  | succ k ih => ext j; rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      eval_maxIdxStepCircuit, ih]

/-- Explicit circuit transformation `transSCircuit` implementing `transS`. -/
noncomputable def transSCircuit {n : ℕ} {ι : Type*}
    (v : Fin n → ArithCircuit ℝ ι) : Fin n → ArithCircuit ℝ ι :=
  fun i ↦ .add (v i) (.const ((i : ℝ) / n))
/-- Definitional unfolding of `transSCircuit`. -/
theorem transSCircuit_def {n : ℕ} {ι : Type*} :
    (transSCircuit : (Fin n → ArithCircuit ℝ ι) → Fin n → ArithCircuit ℝ ι) =
      fun v i ↦ .add (v i) (.const ((i : ℝ) / n)) := by rfl
/-- Coordinate evaluation of `transSCircuit`. -/
theorem transSCircuit_apply {n : ℕ} {ι : Type*} (v : Fin n → ArithCircuit ℝ ι) (i : Fin n) :
    transSCircuit v i = .add (v i) (.const ((i : ℝ) / n)) := by rfl
/-- Evaluating `transSCircuit` yields `transS`. -/
@[simp] theorem eval_transSCircuit {n : ℕ} {ι : Type*}
    (v : Fin n → ArithCircuit ℝ ι) (x : ι → ℝ) (i : Fin n) :
    (transSCircuit v i).eval x = transS (fun j ↦ (v j).eval x) i := by
  rw [transSCircuit_apply, transS_apply, ArithCircuit.eval_add, ArithCircuit.eval_const]

/-- Explicit circuit transformation `transTLCircuit` implementing `transTL`. -/
noncomputable def transTLCircuit {n : ℕ} {ι : Type*}
    (v : Fin n → ArithCircuit ℝ ι) : Fin n → ArithCircuit ℝ ι :=
  fun i ↦ .smul (1 / 2) (.add (v i) (.const 1))
/-- Definitional unfolding of `transTLCircuit`. -/
theorem transTLCircuit_def {n : ℕ} {ι : Type*} :
    (transTLCircuit : (Fin n → ArithCircuit ℝ ι) → Fin n → ArithCircuit ℝ ι) =
      fun v i ↦ .smul (1 / 2) (.add (v i) (.const 1)) := by rfl
/-- Coordinate evaluation of `transTLCircuit`. -/
theorem transTLCircuit_apply {n : ℕ} {ι : Type*} (v : Fin n → ArithCircuit ℝ ι) (i : Fin n) :
    transTLCircuit v i = .smul (1 / 2) (.add (v i) (.const 1)) := by rfl
/-- Evaluating `transTLCircuit` yields `transTL`. -/
@[simp] theorem eval_transTLCircuit {n : ℕ} {ι : Type*}
    (v : Fin n → ArithCircuit ℝ ι) (x : ι → ℝ) (i : Fin n) :
    (transTLCircuit v i).eval x = transTL (fun j ↦ (v j).eval x) i := by
  rw [transTLCircuit_apply, transTL_apply]; simp; ring

/-- Explicit arithmetic circuit computing `lowApprox`. -/
noncomputable def lowApproxCircuit {n : ℕ} {ι : Type*}
    (v' : Fin n → ArithCircuit ℝ ι) (d d' m t : ℕ) : ArithCircuit ℝ ι :=
  ArithCircuit.sumFin n fun i ↦
    .smul (i : ℝ) (maxIdxApproxCircuit (transTLCircuit (transSCircuit v')) d d' m t i)
/-- Definitional unfolding of `lowApproxCircuit`. -/
theorem lowApproxCircuit_def {n : ℕ} {ι : Type*} :
    (lowApproxCircuit : (Fin n → ArithCircuit ℝ ι) → ℕ → ℕ → ℕ → ℕ → ArithCircuit ℝ ι) =
      fun v' d d' m t ↦ ArithCircuit.sumFin n fun i ↦ .smul (i : ℝ)
        (maxIdxApproxCircuit (transTLCircuit (transSCircuit v')) d d' m t i) := by rfl
/-- Applied unfolding of `lowApproxCircuit`. -/
theorem lowApproxCircuit_apply {n : ℕ} {ι : Type*}
    (v' : Fin n → ArithCircuit ℝ ι) (d d' m t : ℕ) :
    lowApproxCircuit v' d d' m t = ArithCircuit.sumFin n fun i ↦
      .smul (i : ℝ) (maxIdxApproxCircuit (transTLCircuit (transSCircuit v')) d d' m t i) := by rfl
/-- Evaluating `lowApproxCircuit` yields `lowApprox`. -/
@[simp] theorem eval_lowApproxCircuit {n : ℕ} {ι : Type*}
    (v' : Fin n → ArithCircuit ℝ ι) (d d' m t : ℕ) (x : ι → ℝ) :
    (lowApproxCircuit v' d d' m t).eval x = lowApprox (fun i ↦ (v' i).eval x) d d' m t := by
  rw [lowApproxCircuit_apply, lowApprox_eq, ArithCircuit.eval_sumFin]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hvec : (fun j ↦ (transTLCircuit (transSCircuit v') j).eval x) =
      transTL (transS fun j ↦ (v' j).eval x) := by
    ext j; rw [eval_transTLCircuit]; congr 1; ext k; exact eval_transSCircuit v' x k
  rw [ArithCircuit.eval_smul, eval_maxIdxApproxCircuit, hvec]

/-- Explicit circuit transformation `transTCCircuit` implementing `transTC`. -/
noncomputable def transTCCircuit {ι : Type*} (n : ℕ) (f : ArithCircuit ℝ ι) : ArithCircuit ℝ ι :=
  .add (.const (1 / 2)) (.smul (((n : ℝ) ^ 2)⁻¹) f)
/-- Definitional unfolding of `transTCCircuit`. -/
theorem transTCCircuit_def {ι : Type*} (n : ℕ) :
    (transTCCircuit n : ArithCircuit ℝ ι → ArithCircuit ℝ ι) =
      fun f ↦ .add (.const (1 / 2)) (.smul (((n : ℝ) ^ 2)⁻¹) f) := by rfl
/-- Applied unfolding of `transTCCircuit`. -/
theorem transTCCircuit_apply {ι : Type*} (n : ℕ) (f : ArithCircuit ℝ ι) :
    transTCCircuit n f = .add (.const (1 / 2)) (.smul (((n : ℝ) ^ 2)⁻¹) f) := by rfl
/-- Evaluating `transTCCircuit` yields `transTC`. -/
@[simp] theorem eval_transTCCircuit {ι : Type*} (n : ℕ) (f : ArithCircuit ℝ ι) (x : ι → ℝ) :
    (transTCCircuit n f).eval x = transTC n (f.eval x) := by
  rw [transTCCircuit_apply, transTC_eq]; simp; ring

/-- Explicit arithmetic circuit computing `lowCompApprox`. -/
noncomputable def lowCompApproxCircuit {ι : Type*} (n : ℕ) (Lx Ly : ArithCircuit ℝ ι)
    (ϕ : ℝ) (d d' m t : ℕ) : ArithCircuit ℝ ι :=
  let diff := .sub Lx Ly
  compApproxCircuit (transTCCircuit n (.const (ϕ ^ 2)))
    (transTCCircuit n (.mul diff diff)) d d' m t
/-- Definitional unfolding of `lowCompApproxCircuit`. -/
theorem lowCompApproxCircuit_def {ι : Type*} :
    (lowCompApproxCircuit :
        ℕ → ArithCircuit ℝ ι → ArithCircuit ℝ ι → ℝ → ℕ → ℕ → ℕ → ℕ → ArithCircuit ℝ ι) =
      fun n Lx Ly ϕ d d' m t ↦ compApproxCircuit (transTCCircuit n (.const (ϕ ^ 2)))
        (transTCCircuit n (.mul (.sub Lx Ly) (.sub Lx Ly))) d d' m t := by rfl
/-- Applied unfolding of `lowCompApproxCircuit`. -/
theorem lowCompApproxCircuit_apply {ι : Type*} (n : ℕ) (Lx Ly : ArithCircuit ℝ ι)
    (ϕ : ℝ) (d d' m t : ℕ) :
    lowCompApproxCircuit n Lx Ly ϕ d d' m t =
      compApproxCircuit (transTCCircuit n (.const (ϕ ^ 2)))
        (transTCCircuit n (.mul (.sub Lx Ly) (.sub Lx Ly))) d d' m t := by rfl
/-- Evaluating `lowCompApproxCircuit` yields `lowCompApprox`. -/
@[simp] theorem eval_lowCompApproxCircuit {ι : Type*} (n : ℕ) (Lx Ly : ArithCircuit ℝ ι)
    (ϕ : ℝ) (d d' m t : ℕ) (x : ι → ℝ) :
    (lowCompApproxCircuit n Lx Ly ϕ d d' m t).eval x =
      lowCompApprox n (Lx.eval x) (Ly.eval x) ϕ d d' m t := by
  rw [lowCompApproxCircuit_apply, lowCompApprox_eq, eval_compApproxCircuit, eval_transTCCircuit,
    eval_transTCCircuit, ArithCircuit.eval_const, ArithCircuit.eval_mul, ArithCircuit.eval_sub,
    ← sq (Lx.eval x - Ly.eval x)]

/-- Explicit vector of arithmetic circuits computing `gatedModTwoAdd`. -/
def gatedModTwoAddCircuit {n : ℕ} {ι : Type*}
    (x y : Fin n → ArithCircuit ℝ ι) (ω : ArithCircuit ℝ ι) : Fin n → ArithCircuit ℝ ι :=
  fun i ↦ let d := .sub (x i) (y i); .add (.mul ω (.mul d d)) (.mul (.sub (.const 1) ω) (x i))
/-- Definitional unfolding of `gatedModTwoAddCircuit`. -/
theorem gatedModTwoAddCircuit_def {n : ℕ} {ι : Type*} :
    (gatedModTwoAddCircuit : (Fin n → ArithCircuit ℝ ι) → (Fin n → ArithCircuit ℝ ι) →
      ArithCircuit ℝ ι → Fin n → ArithCircuit ℝ ι) = fun x y ω i ↦ .add
      (.mul ω (.mul (.sub (x i) (y i)) (.sub (x i) (y i))))
      (.mul (.sub (.const 1) ω) (x i)) := by rfl
/-- Coordinate evaluation of `gatedModTwoAddCircuit`. -/
theorem gatedModTwoAddCircuit_apply {n : ℕ} {ι : Type*}
    (x y : Fin n → ArithCircuit ℝ ι) (ω : ArithCircuit ℝ ι) (i : Fin n) :
    gatedModTwoAddCircuit x y ω i = .add (.mul ω (.mul (.sub (x i) (y i))
      (.sub (x i) (y i)))) (.mul (.sub (.const 1) ω) (x i)) := by rfl
/-- Evaluating `gatedModTwoAddCircuit` yields `gatedModTwoAdd`. -/
@[simp] theorem eval_gatedModTwoAddCircuit {n : ℕ} {ι : Type*}
    (x y : Fin n → ArithCircuit ℝ ι) (ω : ArithCircuit ℝ ι) (σ : ι → ℝ) (i : Fin n) :
    (gatedModTwoAddCircuit x y ω i).eval σ =
      gatedModTwoAdd (fun j ↦ (x j).eval σ) (fun j ↦ (y j).eval σ) (ω.eval σ) i := by
  rw [gatedModTwoAddCircuit_apply, gatedModTwoAdd_apply]; simp [sq]

/-- Homomorphic ciphertext evaluation of `compApproxCircuit` under any `HEScheme ℝ C`. -/
theorem HEScheme.dec_evalCircuit_compApprox {C ι : Type*} [CommRing C] (H : HEScheme ℝ C)
    (a b : ArithCircuit ℝ ι) (d d' m t : ℕ) (x : ι → ℝ) :
    H.dec (H.evalCircuit (compApproxCircuit a b d d' m t) (fun i ↦ H.enc (x i))) =
      compApprox (a.eval x) (b.eval x) d d' m t := by
  rw [H.dec_evalCircuit_enc, eval_compApproxCircuit]
/-- Homomorphic ciphertext evaluation of `lowApproxCircuit` under any `HEScheme ℝ C`. -/
theorem HEScheme.dec_evalCircuit_lowApprox {C ι : Type*} [CommRing C] (H : HEScheme ℝ C)
    {n : ℕ} (v' : Fin n → ArithCircuit ℝ ι) (d d' m t : ℕ) (x : ι → ℝ) :
    H.dec (H.evalCircuit (lowApproxCircuit v' d d' m t) (fun i ↦ H.enc (x i))) =
      lowApprox (fun i ↦ (v' i).eval x) d d' m t := by
  rw [H.dec_evalCircuit_enc, eval_lowApproxCircuit]
/-- Homomorphic ciphertext evaluation of `lowCompApproxCircuit` under any `HEScheme ℝ C`. -/
theorem HEScheme.dec_evalCircuit_lowCompApprox {C ι : Type*} [CommRing C] (H : HEScheme ℝ C)
    (n : ℕ) (Lx Ly : ArithCircuit ℝ ι) (ϕ : ℝ) (d d' m t : ℕ) (x : ι → ℝ) :
    H.dec (H.evalCircuit (lowCompApproxCircuit n Lx Ly ϕ d d' m t) (fun i ↦ H.enc (x i))) =
      lowCompApprox n (Lx.eval x) (Ly.eval x) ϕ d d' m t := by
  rw [H.dec_evalCircuit_enc, eval_lowCompApproxCircuit]
/-- Homomorphic ciphertext evaluation of `gatedModTwoAddCircuit` under any `HEScheme ℝ C`. -/
theorem HEScheme.dec_evalCircuit_gatedModTwoAdd {C ι : Type*} [CommRing C] (H : HEScheme ℝ C)
    {n : ℕ} (x y : Fin n → ArithCircuit ℝ ι) (ω : ArithCircuit ℝ ι) (σ : ι → ℝ) (i : Fin n) :
    H.dec (H.evalCircuit (gatedModTwoAddCircuit x y ω i) (fun r ↦ H.enc (σ r))) =
      gatedModTwoAdd (fun j ↦ (x j).eval σ) (fun j ↦ (y j).eval σ) (ω.eval σ) i := by
  rw [H.dec_evalCircuit_enc, eval_gatedModTwoAddCircuit]

/-- Multiplicative depth `goldDepth d` of `goldschmidtCircuit c d` (`0` at `d = 0`, `d + 1` for
`d ≥ 1`). -/
def goldDepth (d : ℕ) : ℕ := if d = 0 then 0 else d + 1
/-- Definitional unfolding of `goldDepth`. -/
theorem goldDepth_def (d : ℕ) : goldDepth d = if d = 0 then 0 else d + 1 := by rfl
/-- `goldDepth 0 = 0`. -/
@[simp] theorem goldDepth_zero : goldDepth 0 = 0 := by rfl
/-- For `1 ≤ d`, `goldDepth d = d + 1`. -/
theorem goldDepth_of_pos {d : ℕ} (hd : 1 ≤ d) : goldDepth d = d + 1 := by
  rw [goldDepth_def, ite_eq_right_iff.mpr (by omega)]

/-- Exact multiplicative depth of `goldschmidtCircuit c d`. -/
@[simp] theorem multDepth_goldschmidtCircuit {ι : Type*} (c : ArithCircuit ℝ ι) (d : ℕ) :
    (goldschmidtCircuit c d).multDepth = c.multDepth + goldDepth d := by
  rw [goldschmidtCircuit_apply]
  cases d with
  | zero => simp [goldDepth_zero]
  | succ r =>
    have hiter : ∀ k : ℕ, ∀ p : ArithCircuit ℝ ι × ArithCircuit ℝ ι,
        p.1.multDepth = p.2.multDepth →
        (Nat.iterate goldschmidtStepCircuit (k + 1) p).1.multDepth = p.1.multDepth + (k + 2) ∧
          (Nat.iterate goldschmidtStepCircuit (k + 1) p).2.multDepth = p.1.multDepth + (k + 1) := by
      intro k
      induction k with
      | zero =>
        intro p hp
        rw [Function.iterate_one, goldschmidtStepCircuit_apply]
        simp only [ArithCircuit.multDepth_mul, ArithCircuit.multDepth_add,
          ArithCircuit.multDepth_const, Nat.zero_le, max_eq_right, hp]
        exact ⟨by omega, by omega⟩
      | succ q ih =>
        intro p hp
        rw [Function.iterate_succ_apply']
        obtain ⟨h1, h2⟩ := ih p hp
        rw [goldschmidtStepCircuit_apply]
        simp only [ArithCircuit.multDepth_mul, ArithCircuit.multDepth_add,
          ArithCircuit.multDepth_const, Nat.zero_le, max_eq_right]
        rw [h1, h2]
        exact ⟨by omega, by omega⟩
    have h0 : (.sub (.const 2) c : ArithCircuit ℝ ι).multDepth =
        (.sub (.const 1) c : ArithCircuit ℝ ι).multDepth := by simp
    have hres := (hiter r (.sub (.const 2) c, .sub (.const 1) c) h0).1
    have hsub : (.sub (.const 2) c : ArithCircuit ℝ ι).multDepth = c.multDepth := by simp
    rw [hsub] at hres
    rw [hres, goldDepth_of_pos (Nat.succ_pos r)]

/-- Exact multiplicative depth of `compStepCircuit d m a` for `1 ≤ m`. -/
@[simp] theorem multDepth_compStepCircuit {ι : Type*} (d : ℕ) {m : ℕ} (hm : 1 ≤ m)
    (a : ArithCircuit ℝ ι) :
    (compStepCircuit d m a).multDepth = a.multDepth + Nat.clog 2 m + goldDepth d + 1 := by
  rw [compStepCircuit_apply]
  have hp1 : (ArithCircuit.powCircuit a m).multDepth = a.multDepth + Nat.clog 2 m :=
    ArithCircuit.multDepth_powCircuit a hm
  have hp2 : (ArithCircuit.powCircuit (.sub (.const 1) a) m).multDepth =
      a.multDepth + Nat.clog 2 m := by
    rw [ArithCircuit.multDepth_powCircuit _ hm, ArithCircuit.multDepth_sub,
      ArithCircuit.multDepth_const, Nat.zero_max]
  rw [ArithCircuit.multDepth_mul, multDepth_goldschmidtCircuit, ArithCircuit.multDepth_add,
    hp1, hp2, max_self, max_eq_right (Nat.le_add_right _ _)]

/-- Multiplicative depth `compDepth d d' m t` of `compApproxCircuit`. -/
def compDepth (d d' m t : ℕ) : ℕ :=
  (goldDepth d' + 1) + t * (Nat.clog 2 m + goldDepth d + 1)
/-- Definitional unfolding of `compDepth`. -/
theorem compDepth_def (d d' m t : ℕ) :
    compDepth d d' m t = (goldDepth d' + 1) + t * (Nat.clog 2 m + goldDepth d + 1) := by rfl
/-- `compDepth` is always at least `1`. -/
theorem one_le_compDepth (d d' m t : ℕ) : 1 ≤ compDepth d d' m t := by
  rw [compDepth_def]; omega

/-- Exact multiplicative depth of `compApproxCircuit a b d d' m t` for `1 ≤ m`. -/
@[simp] theorem multDepth_compApproxCircuit {ι : Type*} (a b : ArithCircuit ℝ ι)
    (d d' : ℕ) {m : ℕ} (hm : 1 ≤ m) (t : ℕ) :
    (compApproxCircuit a b d d' m t).multDepth =
      max a.multDepth b.multDepth + compDepth d d' m t := by
  rw [compApproxCircuit_apply, compDepth_def]
  have hbase : (ArithCircuit.mul (.smul (1 / 2) a)
      (goldschmidtCircuit (.smul (1 / 2) (.add a b)) d')).multDepth =
      max a.multDepth b.multDepth + (goldDepth d' + 1) := by
    simp only [ArithCircuit.multDepth_mul, ArithCircuit.multDepth_smul,
      multDepth_goldschmidtCircuit, ArithCircuit.multDepth_add]
    omega
  induction t with
  | zero => simpa using hbase
  | succ k ih =>
    rw [Function.iterate_succ_apply', multDepth_compStepCircuit d hm, ih, Nat.succ_mul]
    omega

/-- Exact multiplicative depth of `maxIdxInitCircuit v d' i` when `2 ≤ n`. -/
theorem multDepth_maxIdxInitCircuit {n : ℕ} {ι : Type*} (hn : 2 ≤ n)
    (v : Fin n → ArithCircuit ℝ ι) (d' : ℕ) (i : Fin n) :
    (maxIdxInitCircuit v d' i).multDepth =
      (Finset.sup (Finset.univ : Finset (Fin n)) fun j ↦ (v j).multDepth) +
        (goldDepth d' + 1) := by
  rw [maxIdxInitCircuit_apply]
  have hinv : (goldschmidtCircuit (ArithCircuit.sumFin n
      fun j ↦ .smul ((n : ℝ)⁻¹) (v j)) d').multDepth =
      (Finset.sup (Finset.univ : Finset (Fin n)) fun j ↦ (v j).multDepth) + goldDepth d' := by
    rw [multDepth_goldschmidtCircuit, ArithCircuit.multDepth_sumFin]
    simp only [ArithCircuit.multDepth_smul]
  dsimp only
  split_ifs with hi
  · rw [ArithCircuit.multDepth_mul, ArithCircuit.multDepth_smul, hinv]
    have hle : (v i).multDepth ≤
        Finset.sup (Finset.univ : Finset (Fin n)) fun j ↦ (v j).multDepth :=
      Finset.le_sup (f := fun j ↦ (v j).multDepth) (Finset.mem_univ i)
    omega
  · rw [ArithCircuit.multDepth_sub, ArithCircuit.multDepth_const, Nat.zero_max,
      ArithCircuit.multDepth_sumFin]
    have hpos : 0 < n - 1 := by omega
    let k0 : Fin (n - 1) := ⟨0, hpos⟩
    have hterm : ∀ k : Fin (n - 1),
        (ArithCircuit.mul (.smul ((n : ℝ)⁻¹) (v (Fin.castLE (Nat.sub_le n 1) k)))
          (goldschmidtCircuit (ArithCircuit.sumFin n
            fun j ↦ .smul ((n : ℝ)⁻¹) (v j)) d')).multDepth =
          (Finset.sup (Finset.univ : Finset (Fin n)) fun j ↦ (v j).multDepth) +
            (goldDepth d' + 1) := fun k ↦ by
      rw [ArithCircuit.multDepth_mul, ArithCircuit.multDepth_smul, hinv]
      have hle : (v (Fin.castLE (Nat.sub_le n 1) k)).multDepth ≤
          Finset.sup (Finset.univ : Finset (Fin n)) fun j ↦ (v j).multDepth :=
        Finset.le_sup (f := fun j ↦ (v j).multDepth) (Finset.mem_univ _)
      omega
    apply le_antisymm
    · rw [Finset.sup_le_iff]; intro k _; rw [hterm k]
    · exact le_trans (hterm k0).ge (Finset.le_sup
        (f := fun j ↦ (ArithCircuit.mul (.smul ((n : ℝ)⁻¹) (v (Fin.castLE (Nat.sub_le n 1) j)))
          (goldschmidtCircuit (ArithCircuit.sumFin n
            fun j' ↦ .smul ((n : ℝ)⁻¹) (v j')) d')).multDepth)
        (Finset.mem_univ k0))

/-- At `n = 1`, `maxIdxInitCircuit` produces a constant depth-`0` circuit. -/
theorem multDepth_maxIdxInitCircuit_one {ι : Type*} (v : Fin 1 → ArithCircuit ℝ ι) (d' : ℕ)
    (i : Fin 1) : (maxIdxInitCircuit v d' i).multDepth = 0 := by
  rw [maxIdxInitCircuit_apply]
  have hi : ¬ (i : ℕ) < 1 - 1 := by omega
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi]
  simp [ArithCircuit.sumFin_def]

private lemma finset_sup_add_const {α : Type*} (s : Finset α) (hs : s.Nonempty)
    (f : α → ℕ) (c : ℕ) :
    Finset.sup s (fun x ↦ f x + c) = Finset.sup s f + c := by
  obtain ⟨x₀, hx₀⟩ := hs
  have hge : c ≤ Finset.sup s (fun x ↦ f x + c) :=
    le_trans (Nat.le_add_left c (f x₀)) (Finset.le_sup (f := fun x ↦ f x + c) hx₀)
  apply le_antisymm
  · rw [Finset.sup_le_iff]; intro x hx
    exact Nat.add_le_add_right (Finset.le_sup hx) c
  · suffices h : Finset.sup s f ≤ Finset.sup s (fun x ↦ f x + c) - c by omega
    rw [Finset.sup_le_iff]; intro x hx
    have hx' : f x + c ≤ Finset.sup s (fun y ↦ f y + c) :=
      Finset.le_sup (f := fun y ↦ f y + c) hx
    omega

/-- Exact multiplicative depth of `maxIdxStepCircuit d m b i` when `2 ≤ n` and `1 ≤ m`. -/
theorem multDepth_maxIdxStepCircuit {n : ℕ} {ι : Type*} (hn : 2 ≤ n) (d : ℕ)
    {m : ℕ} (hm : 1 ≤ m) (b : Fin n → ArithCircuit ℝ ι) (i : Fin n) :
    (maxIdxStepCircuit d m b i).multDepth =
      (Finset.sup (Finset.univ : Finset (Fin n)) fun j ↦ (b j).multDepth) +
        (Nat.clog 2 m + goldDepth d + 1) := by
  rw [maxIdxStepCircuit_apply]
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hsum : (ArithCircuit.sumFin n fun j ↦ ArithCircuit.powCircuit (b j) m).multDepth =
      (Finset.sup (Finset.univ : Finset (Fin n)) fun j ↦ (b j).multDepth) + Nat.clog 2 m := by
    rw [ArithCircuit.multDepth_sumFin]
    simp only [ArithCircuit.multDepth_powCircuit _ hm]
    exact finset_sup_add_const Finset.univ hne _ _
  have hinv : (goldschmidtCircuit (ArithCircuit.sumFin n
      fun j ↦ ArithCircuit.powCircuit (b j) m) d).multDepth =
      (Finset.sup (Finset.univ : Finset (Fin n)) fun j ↦ (b j).multDepth) +
        Nat.clog 2 m + goldDepth d := by
    rw [multDepth_goldschmidtCircuit, hsum]
  dsimp only
  split_ifs with hi
  · rw [ArithCircuit.multDepth_mul, ArithCircuit.multDepth_powCircuit _ hm, hinv]
    have hle : (b i).multDepth ≤
        Finset.sup (Finset.univ : Finset (Fin n)) fun j ↦ (b j).multDepth :=
      Finset.le_sup (f := fun j ↦ (b j).multDepth) (Finset.mem_univ i)
    omega
  · rw [ArithCircuit.multDepth_sub, ArithCircuit.multDepth_const, Nat.zero_max,
      ArithCircuit.multDepth_sumFin]
    have hpos : 0 < n - 1 := by omega
    let k0 : Fin (n - 1) := ⟨0, hpos⟩
    have hterm : ∀ k : Fin (n - 1),
        (ArithCircuit.mul (ArithCircuit.powCircuit (b (Fin.castLE (Nat.sub_le n 1) k)) m)
          (goldschmidtCircuit (ArithCircuit.sumFin n
            fun j ↦ ArithCircuit.powCircuit (b j) m) d)).multDepth =
          (Finset.sup (Finset.univ : Finset (Fin n)) fun j ↦ (b j).multDepth) +
            (Nat.clog 2 m + goldDepth d + 1) := fun k ↦ by
      rw [ArithCircuit.multDepth_mul, ArithCircuit.multDepth_powCircuit _ hm, hinv]
      have hle : (b (Fin.castLE (Nat.sub_le n 1) k)).multDepth ≤
          Finset.sup (Finset.univ : Finset (Fin n)) fun j ↦ (b j).multDepth :=
        Finset.le_sup (f := fun j ↦ (b j).multDepth) (Finset.mem_univ _)
      omega
    apply le_antisymm
    · rw [Finset.sup_le_iff]; intro k _; rw [hterm k]
    · exact le_trans (hterm k0).ge (Finset.le_sup
        (f := fun j ↦ (ArithCircuit.mul
          (ArithCircuit.powCircuit (b (Fin.castLE (Nat.sub_le n 1) j)) m)
          (goldschmidtCircuit (ArithCircuit.sumFin n
            fun j' ↦ ArithCircuit.powCircuit (b j') m) d)).multDepth)
        (Finset.mem_univ k0))

/-- Multiplicative depth `maxIdxDepth n d d' m t` added by `maxIdxApproxCircuit` (`0` for
`n ≤ 1`, and `compDepth d d' m t` for `2 ≤ n`). -/
def maxIdxDepth (n d d' m t : ℕ) : ℕ := if n ≤ 1 then 0 else compDepth d d' m t
/-- Definitional unfolding of `maxIdxDepth`. -/
theorem maxIdxDepth_def (n d d' m t : ℕ) :
    maxIdxDepth n d d' m t = if n ≤ 1 then 0 else compDepth d d' m t := by rfl
/-- For `2 ≤ n`, `maxIdxDepth` coincides with `compDepth`. -/
theorem maxIdxDepth_of_two_le {n : ℕ} (hn : 2 ≤ n) (d d' m t : ℕ) :
    maxIdxDepth n d d' m t = compDepth d d' m t := by
  rw [maxIdxDepth_def, ite_eq_right_iff.mpr (by omega)]
/-- For `2 ≤ n`, `maxIdxDepth` is at least `1`. -/
theorem one_le_maxIdxDepth {n : ℕ} (hn : 2 ≤ n) (d d' m t : ℕ) :
    1 ≤ maxIdxDepth n d d' m t := by
  rw [maxIdxDepth_of_two_le hn]; exact one_le_compDepth d d' m t

/-- Exact multiplicative depth of `maxIdxApproxCircuit v d d' m t i` for `2 ≤ n` and `1 ≤ m`. -/
theorem multDepth_maxIdxApproxCircuit {n : ℕ} {ι : Type*} (hn : 2 ≤ n)
    (v : Fin n → ArithCircuit ℝ ι) (d d' : ℕ) {m : ℕ} (hm : 1 ≤ m) (t : ℕ) (i : Fin n) :
    (maxIdxApproxCircuit v d d' m t i).multDepth =
      (Finset.sup (Finset.univ : Finset (Fin n)) fun j ↦ (v j).multDepth) +
        maxIdxDepth n d d' m t := by
  rw [maxIdxApproxCircuit_apply, maxIdxDepth_of_two_le hn, compDepth_def]
  suffices h : ∀ k : ℕ, ∀ i' : Fin n,
      (Nat.iterate (maxIdxStepCircuit d m) k (maxIdxInitCircuit v d') i').multDepth =
        (Finset.sup (Finset.univ : Finset (Fin n)) fun j ↦ (v j).multDepth) +
          ((goldDepth d' + 1) + k * (Nat.clog 2 m + goldDepth d + 1)) from h t i
  intro k
  induction k with
  | zero => intro i'; simpa using multDepth_maxIdxInitCircuit hn v d' i'
  | succ q ih =>
    intro i'
    rw [Function.iterate_succ_apply', multDepth_maxIdxStepCircuit hn d hm _ i']
    have hsup : Finset.sup (Finset.univ : Finset (Fin n)) (fun j ↦
        (Nat.iterate (maxIdxStepCircuit d m) q (maxIdxInitCircuit v d') j).multDepth) =
        (Finset.sup (Finset.univ : Finset (Fin n)) fun j ↦ (v j).multDepth) +
          ((goldDepth d' + 1) + q * (Nat.clog 2 m + goldDepth d + 1)) := by
      have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      apply le_antisymm
      · rw [Finset.sup_le_iff]; intro j _; rw [ih j]
      · obtain ⟨j₀, hj₀⟩ := hne
        exact le_trans (ih j₀).ge (Finset.le_sup
          (f := fun j ↦
            (Nat.iterate (maxIdxStepCircuit d m) q (maxIdxInitCircuit v d') j).multDepth) hj₀)
    rw [hsup, Nat.succ_mul]
    omega

/-- `transSCircuit` preserves multiplicative depth coordinatewise. -/
@[simp] theorem multDepth_transSCircuit {n : ℕ} {ι : Type*}
    (v : Fin n → ArithCircuit ℝ ι) (i : Fin n) :
    (transSCircuit v i).multDepth = (v i).multDepth := by
  simp [transSCircuit_apply]

/-- `transTLCircuit` preserves multiplicative depth coordinatewise. -/
@[simp] theorem multDepth_transTLCircuit {n : ℕ} {ι : Type*}
    (v : Fin n → ArithCircuit ℝ ι) (i : Fin n) :
    (transTLCircuit v i).multDepth = (v i).multDepth := by
  simp [transTLCircuit_apply]

/-- Exact multiplicative depth of `lowApproxCircuit v' d d' m t` for `2 ≤ n` and `1 ≤ m`. -/
theorem multDepth_lowApproxCircuit {n : ℕ} {ι : Type*} (hn : 2 ≤ n)
    (v' : Fin n → ArithCircuit ℝ ι) (d d' : ℕ) {m : ℕ} (hm : 1 ≤ m) (t : ℕ) :
    (lowApproxCircuit v' d d' m t).multDepth =
      (Finset.sup (Finset.univ : Finset (Fin n)) fun i ↦ (v' i).multDepth) +
        maxIdxDepth n d d' m t := by
  rw [lowApproxCircuit_apply, ArithCircuit.multDepth_sumFin]
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  apply le_antisymm
  · rw [Finset.sup_le_iff]; intro i _
    rw [ArithCircuit.multDepth_smul, multDepth_maxIdxApproxCircuit hn _ d d' hm t i]
    simp only [multDepth_transTLCircuit, multDepth_transSCircuit, le_rfl]
  · obtain ⟨i₀, hi₀⟩ := hne
    refine le_trans ?_ (Finset.le_sup (f := fun i : Fin n ↦ (ArithCircuit.smul (i : ℝ)
      (maxIdxApproxCircuit (transTLCircuit (transSCircuit v')) d d' m t i)).multDepth) hi₀)
    rw [ArithCircuit.multDepth_smul, multDepth_maxIdxApproxCircuit hn _ d d' hm t i₀]
    simp only [multDepth_transTLCircuit, multDepth_transSCircuit, le_rfl]

/-- `transTCCircuit` preserves multiplicative depth. -/
@[simp] theorem multDepth_transTCCircuit {ι : Type*} (n : ℕ) (f : ArithCircuit ℝ ι) :
    (transTCCircuit n f).multDepth = f.multDepth := by
  simp [transTCCircuit_apply]

/-- Multiplicative depth `lowCompDepth d d' m t = 1 + compDepth d d' m t` of
`lowCompApproxCircuit`. -/
def lowCompDepth (d d' m t : ℕ) : ℕ := 1 + compDepth d d' m t
/-- Definitional unfolding of `lowCompDepth`. -/
theorem lowCompDepth_def (d d' m t : ℕ) :
    lowCompDepth d d' m t = 1 + compDepth d d' m t := by rfl
/-- `lowCompDepth` is always at least `2`. -/
theorem two_le_lowCompDepth (d d' m t : ℕ) : 2 ≤ lowCompDepth d d' m t := by
  rw [lowCompDepth_def]; have := one_le_compDepth d d' m t; omega

/-- Exact multiplicative depth of `lowCompApproxCircuit n Lx Ly ϕ d d' m t` for `1 ≤ m`. -/
@[simp] theorem multDepth_lowCompApproxCircuit {ι : Type*} (n : ℕ)
    (Lx Ly : ArithCircuit ℝ ι) (ϕ : ℝ) (d d' : ℕ) {m : ℕ} (hm : 1 ≤ m) (t : ℕ) :
    (lowCompApproxCircuit n Lx Ly ϕ d d' m t).multDepth =
      max Lx.multDepth Ly.multDepth + lowCompDepth d d' m t := by
  rw [lowCompApproxCircuit_apply, multDepth_compApproxCircuit _ _ d d' hm t,
    multDepth_transTCCircuit, multDepth_transTCCircuit, ArithCircuit.multDepth_const,
    ArithCircuit.multDepth_mul, ArithCircuit.multDepth_sub, max_self, Nat.zero_max,
    lowCompDepth_def]
  omega

end PrimitiveCircuits

end

end Papers.arxiv_2307_01923
