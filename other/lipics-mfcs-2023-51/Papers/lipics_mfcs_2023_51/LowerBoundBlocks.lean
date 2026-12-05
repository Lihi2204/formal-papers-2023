module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mika Göös, Ziyi Guan, and Tiberiu Mosnoi,
   "Depth-3 Circuits for Inner Product", lipics-mfcs-2023-51, DOI:
   https://doi.org/10.4230/LIPIcs.MFCS.2023.51. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_mfcs_2023_51.Defs
public import Papers.lipics_mfcs_2023_51.CoveringLP
public import Papers.lipics_mfcs_2023_51.Structure

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Binomial calculus, small-block bounds, and coordinate splitting (Section 3)

This helper module proves the probability-theoretic building blocks for Section 3:

* `pStar`: the optimal Bernoulli parameter `p* = 2 / 3`.
* `binomProb` calculus (`binomProb_equiv`, `binomProb_sum_and`, `binomProb_fin_pairs`, etc.).
* Explicit `p* = 2 / 3` bounds on 2-, 3-, and 4-variable blocks (`block_eq2_pStar`,
  `block_eq3_pStar`, `block_eq4_pStar`, `block_pos3_pStar`, `block_pp4_pStar`,
  `block_bp4_end_pStar`, `block_bp4_rung_pStar`).
* `cnfProb_maxFormulaNand`, `cnfProb_maxFormulaColl`, `maxProbFormula_pStar` (**Eq. 4**):
  `Pr_{D_p}[φ_Nand^(n)] = (1 - p²)^n`, `Pr_{D_p}[φ_Coll^(n)] = (p² + (1 - p)²)^n`, and at
  `p* = 2 / 3`, `M_{p*}^(n) = (5 / 9)^n`.
* `splitCoordsEquiv`, `joinCoords`, `restrictLeft`, `consistentSigned2CNF_restrictLeft`,
  and `cnfProb_template_eq_left`.
-/

@[expose] public section

namespace Papers.lipics_mfcs_2023_51

open Cslib Cslib.Logic.PL Cslib.BitString
open Finset

/-! ### 1. Binomial distribution probability calculus -/

/-- Optimal Bernoulli parameter `p* = 2 / 3` matching `1 - p² = p² + (1 - p)² = 5 / 9`. -/
noncomputable def pStar : unitInterval :=
  ⟨2 / 3, by norm_num, by norm_num⟩

/-- Value of `pStar` as a real number. -/
theorem pStar_val : (pStar : ℝ) = 2 / 3 := rfl

/-- Single-bit `Bernoulli(p)` probability weight. -/
noncomputable def bitWeight (p : unitInterval) (b : Bool) : ℝ :=
  if b then (p : ℝ) else 1 - (p : ℝ)

/-- Branch characterization of `bitWeight`. -/
theorem bitWeight_eq_ite (p : unitInterval) (b : Bool) :
    bitWeight p b = if b then (p : ℝ) else 1 - (p : ℝ) := rfl

theorem bitWeight_nonneg (p : unitInterval) (b : Bool) : 0 ≤ bitWeight p b := by
  cases b
  · exact sub_nonneg.2 p.2.2
  · exact p.2.1

theorem sum_bitWeight (p : unitInterval) : ∑ b : Bool, bitWeight p b = 1 := by
  rw [Fintype.sum_bool]
  simp [bitWeight]

/-- Product `Bernoulli(p)` weight on assignments `V → Bool`. -/
noncomputable def binomWeight {V : Type*} [Fintype V] (p : unitInterval) (z : V → Bool) : ℝ :=
  ∏ v : V, bitWeight p (z v)

/-- Product formula for `binomWeight`. -/
theorem binomWeight_eq_prod {V : Type*} [Fintype V] (p : unitInterval) (z : V → Bool) :
    binomWeight p z = ∏ v : V, bitWeight p (z v) := rfl

theorem binomWeight_nonneg {V : Type*} [Fintype V] (p : unitInterval) (z : V → Bool) :
    0 ≤ binomWeight p z :=
  Finset.prod_nonneg fun v _ => bitWeight_nonneg p (z v)

theorem sum_binomWeight {V : Type*} [Fintype V] [DecidableEq V] (p : unitInterval) :
    ∑ z : V → Bool, binomWeight p z = 1 := by
  have h : ∏ _ : V, (∑ b : Bool, bitWeight p b) = ∑ z : V → Bool, ∏ v : V, bitWeight p (z v) := by
    rw [Fintype.prod_sum]
  simp only [binomWeight]
  rw [← h]
  simp only [sum_bitWeight, Finset.prod_const_one]

/-- Probability of a predicate `P` under i.i.d. `Bernoulli(p)` bits indexed by `V`. -/
noncomputable def binomProb {V : Type*} [Fintype V] [DecidableEq V] (p : unitInterval)
    (P : (V → Bool) → Prop) [DecidablePred P] : ℝ :=
  ∑ z : V → Bool, if P z then binomWeight p z else 0

/-- Sum formula for `binomProb`. -/
theorem binomProb_eq_sum {V : Type*} [Fintype V] [DecidableEq V] (p : unitInterval)
    (P : (V → Bool) → Prop) [DecidablePred P] :
    binomProb p P = ∑ z : V → Bool, if P z then binomWeight p z else 0 := rfl

theorem binomProb_nonneg {V : Type*} [Fintype V] [DecidableEq V] (p : unitInterval)
    (P : (V → Bool) → Prop) [DecidablePred P] : 0 ≤ binomProb p P :=
  Finset.sum_nonneg fun z _ => by split_ifs <;> [exact binomWeight_nonneg p z; exact le_rfl]

theorem binomProb_mono {V : Type*} [Fintype V] [DecidableEq V] (p : unitInterval)
    {P Q : (V → Bool) → Prop} [DecidablePred P] [DecidablePred Q]
    (h : ∀ z, P z → Q z) : binomProb p P ≤ binomProb p Q := by
  refine Finset.sum_le_sum fun z _ => ?_
  by_cases hP : P z
  · simp [hP, h z hP]
  · simp only [hP, ↓reduceIte]
    split_ifs
    · exact binomWeight_nonneg p z
    · exact le_rfl

theorem binomProb_congr {V : Type*} [Fintype V] [DecidableEq V] (p : unitInterval)
    {P Q : (V → Bool) → Prop} [DecidablePred P] [DecidablePred Q]
    (h : ∀ z, P z ↔ Q z) : binomProb p P = binomProb p Q := by
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases hP : P z
  · simp [hP, (h z).1 hP]
  · have hQ : ¬ Q z := fun hq => hP ((h z).2 hq)
    simp [hP, hQ]

theorem binomProb_true {V : Type*} [Fintype V] [DecidableEq V] (p : unitInterval) :
    binomProb (V := V) p (fun _ => True) = 1 := by
  simp [binomProb, sum_binomWeight]

theorem binomProb_false {V : Type*} [Fintype V] [DecidableEq V] (p : unitInterval) :
    binomProb (V := V) p (fun _ => False) = 0 := by
  simp [binomProb]

theorem binomProb_compl {V : Type*} [Fintype V] [DecidableEq V] (p : unitInterval)
    (P : (V → Bool) → Prop) [DecidablePred P] :
    binomProb p (fun z => ¬ P z) = 1 - binomProb p P := by
  have hadd : binomProb p P + binomProb p (fun z => ¬ P z) = 1 := by
    rw [binomProb, binomProb, ← Finset.sum_add_distrib, ← sum_binomWeight (V := V) p]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hP : P z <;> simp [hP]
  linarith

theorem binomProb_equiv {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [DecidableEq V₁]
    [DecidableEq V₂] (p : unitInterval) (e : V₁ ≃ V₂) (P : (V₁ → Bool) → Prop) [DecidablePred P] :
    binomProb p (fun z : V₂ → Bool => P (z ∘ e)) = binomProb p P := by
  let eFun : (V₂ → Bool) ≃ (V₁ → Bool) := Equiv.arrowCongr e.symm (Equiv.refl Bool)
  rw [binomProb, binomProb]
  refine Fintype.sum_equiv eFun _ _ fun z => ?_
  have hfun : eFun z = z ∘ e := by funext v; simp [eFun]
  have hw : binomWeight p z = binomWeight p (z ∘ e) := by
    rw [binomWeight, binomWeight]
    exact (Fintype.prod_equiv e (fun v => bitWeight p (z (e v))) (fun w => bitWeight p (z w))
      fun _ => rfl).symm
  rw [hfun, hw]

theorem binomProb_sum_and {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [DecidableEq V₁]
    [DecidableEq V₂] (p : unitInterval) (P₁ : (V₁ → Bool) → Prop) (P₂ : (V₂ → Bool) → Prop)
    [DecidablePred P₁] [DecidablePred P₂] :
    binomProb p (fun z : V₁ ⊕ V₂ → Bool => P₁ (z ∘ Sum.inl) ∧ P₂ (z ∘ Sum.inr)) =
      binomProb p P₁ * binomProb p P₂ := by
  let e : (V₁ ⊕ V₂ → Bool) ≃ (V₁ → Bool) × (V₂ → Bool) := Equiv.sumArrowEquivProdArrow V₁ V₂ Bool
  rw [binomProb, binomProb, binomProb, Finset.sum_mul_sum]
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv e _ _ fun z => ?_
  have hw : binomWeight p z = binomWeight p (z ∘ Sum.inl) * binomWeight p (z ∘ Sum.inr) := by
    rw [binomWeight, binomWeight, binomWeight, Fintype.prod_sum_type]
    rfl
  change (if P₁ (z ∘ Sum.inl) ∧ P₂ (z ∘ Sum.inr) then binomWeight p z else 0) =
    (if P₁ (z ∘ Sum.inl) then binomWeight p (z ∘ Sum.inl) else 0) *
      (if P₂ (z ∘ Sum.inr) then binomWeight p (z ∘ Sum.inr) else 0)
  by_cases h1 : P₁ (z ∘ Sum.inl) <;> by_cases h2 : P₂ (z ∘ Sum.inr) <;> simp [h1, h2, hw]

theorem binomProb_sum_left {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [DecidableEq V₁]
    [DecidableEq V₂] (p : unitInterval) (P₁ : (V₁ → Bool) → Prop) [DecidablePred P₁] :
    binomProb p (fun z : V₁ ⊕ V₂ → Bool => P₁ (z ∘ Sum.inl)) = binomProb p P₁ := by
  have h := binomProb_sum_and (V₁ := V₁) (V₂ := V₂) p P₁ (fun _ => True)
  rw [binomProb_true, mul_one] at h
  simpa using h

theorem binomProb_fin_pairs {m : ℕ} (p : unitInterval)
    (P : Fin m → (Fin 2 → Bool) → Prop) [∀ i, DecidablePred (P i)] :
    binomProb p (fun z : Fin m × Fin 2 → Bool => ∀ i : Fin m, P i (fun b => z (i, b))) =
      ∏ i : Fin m, binomProb p (P i) := by
  induction m with
  | zero =>
    rw [Fin.prod_univ_zero]
    rw [binomProb_congr p (Q := fun _ => True)
      (fun _ => ⟨fun _ => trivial, fun _ i => Fin.elim0 i⟩)]
    exact binomProb_true p
  | succ m ih =>
    let e : Fin 2 ⊕ (Fin m × Fin 2) ≃ Fin (m + 1) × Fin 2 :=
      { toFun := fun s => match s with
          | Sum.inl b => (0, b)
          | Sum.inr (i, b) => (i.succ, b)
        invFun := fun (j, b) => Fin.cases (Sum.inl b) (fun i => Sum.inr (i, b)) j
        left_inv := fun s => by rcases s with b | ⟨i, b⟩ <;> simp
        right_inv := fun ⟨j, b⟩ => by refine Fin.cases ?_ ?_ j <;> simp }
    let P₁ : (Fin 2 → Bool) → Prop := P 0
    let P₂ : (Fin m × Fin 2 → Bool) → Prop := fun z => ∀ i : Fin m, P i.succ (fun b => z (i, b))
    have hcongr :
        binomProb p (fun z : Fin (m + 1) × Fin 2 → Bool =>
            ∀ i : Fin (m + 1), P i (fun b => z (i, b))) =
          binomProb p (fun z : Fin 2 ⊕ (Fin m × Fin 2) → Bool =>
            P₁ (z ∘ Sum.inl) ∧ P₂ (z ∘ Sum.inr)) := by
      rw [← binomProb_equiv p e.symm]
      refine binomProb_congr p fun z => ?_
      rw [Fin.forall_fin_succ]
      constructor
      · intro ⟨h0, hs⟩
        exact ⟨h0, hs⟩
      · intro ⟨h0, hs⟩
        exact ⟨h0, hs⟩
    rw [hcongr, binomProb_sum_and p P₁ P₂, ih (fun i => P i.succ), Fin.prod_univ_succ]

/-- Link `cnfProb` (via `PMF.toOuterMeasure`) to the elementary finite sum `binomProb`. -/
theorem cnfProb_eq_binomProb {n : ℕ} (p : unitInterval) (φ : CNF (Fin (n + n))) :
    cnfProb p φ = binomProb p (fun z => φ.eval z = true) := by
  rw [cnfProb_eq_toReal, PMF.toOuterMeasure_apply_fintype, binomProb]
  simp only [Set.indicator_apply]
  have hne : ∀ z : BitString (n + n),
      (if z ∈ {z | φ.eval z = true} then binomDist n p z else 0) ≠ ⊤ := by
    intro z
    split_ifs
    · exact (PMF.apply_ne_top (binomDist n p) z)
    · simp
  rw [ENNReal.toReal_sum (fun z _ => hne z)]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases hz : φ.eval z = true
  · simp only [Set.mem_ofPred_eq, hz, ↓reduceIte, binomDist_eq_iid, Cslib.Probability.PMF.iid_apply,
      binomWeight, ENNReal.toReal_prod, Cslib.Probability.PMF.coin_apply_toReal, bitWeight]
  · simp [hz]

theorem cnfProb_relabel {n : ℕ} (p : unitInterval) (e : Equiv.Perm (Fin (n + n)))
    (φ : CNF (Fin (n + n))) : cnfProb p (φ.relabel e) = cnfProb p φ := by
  rw [cnfProb_eq_binomProb, cnfProb_eq_binomProb]
  have h := binomProb_equiv p e (fun z => φ.eval z = true)
  simpa [CNF.eval_relabel] using h

/-! ### 2. Small-block probability bounds (2, 3, and 4 variables) -/

private theorem sum_fin_succ_bool {k : ℕ} (f : (Fin (k + 1) → Bool) → ℝ) :
    ∑ z : Fin (k + 1) → Bool, f z = ∑ a : Bool, ∑ z' : Fin k → Bool, f (Fin.cons a z') := by
  rw [← Fintype.sum_prod_type']
  refine (Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (k + 1) => Bool)) _ _
    fun ⟨a, z'⟩ => rfl).symm

private theorem binomWeight_cons {k : ℕ} (p : unitInterval) (a : Bool) (z : Fin k → Bool) :
    binomWeight p (Fin.cons a z) = bitWeight p a * binomWeight p z := by
  simp [binomWeight, Fin.prod_univ_succ]

private theorem binomWeight_fin0 (p : unitInterval) (z : Fin 0 → Bool) :
    binomWeight p z = 1 := by
  simp [binomWeight]

theorem binomProb_fin2 (p : unitInterval) (P : (Fin 2 → Bool) → Prop) [DecidablePred P] :
    binomProb p P =
      ∑ a : Bool, ∑ b : Bool, if P ![a, b] then bitWeight p a * bitWeight p b else 0 := by
  rw [binomProb, sum_fin_succ_bool]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [sum_fin_succ_bool]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Fintype.sum_unique, binomWeight_cons, binomWeight_cons, binomWeight_fin0, mul_one]
  refine if_congr (Eq.to_iff (congrArg P ?_)) rfl rfl
  ext i; fin_cases i <;> rfl

private theorem binomProb_fin3 (p : unitInterval) (P : (Fin 3 → Bool) → Prop) [DecidablePred P] :
    binomProb p P =
      ∑ a : Bool, ∑ b : Bool, ∑ c : Bool,
        if P ![a, b, c] then bitWeight p a * (bitWeight p b * bitWeight p c) else 0 := by
  rw [binomProb, sum_fin_succ_bool]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [sum_fin_succ_bool]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [sum_fin_succ_bool]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Fintype.sum_unique, binomWeight_cons, binomWeight_cons, binomWeight_cons,
    binomWeight_fin0, mul_one]
  refine if_congr (Eq.to_iff (congrArg P ?_)) rfl rfl
  ext i; fin_cases i <;> rfl

private theorem binomProb_fin4 (p : unitInterval) (P : (Fin 4 → Bool) → Prop) [DecidablePred P] :
    binomProb p P =
      ∑ a : Bool, ∑ b : Bool, ∑ c : Bool, ∑ d : Bool,
        if P ![a, b, c, d] then
          bitWeight p a * (bitWeight p b * (bitWeight p c * bitWeight p d))
        else 0 := by
  rw [binomProb, sum_fin_succ_bool]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [sum_fin_succ_bool]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [sum_fin_succ_bool]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [sum_fin_succ_bool]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Fintype.sum_unique, binomWeight_cons, binomWeight_cons, binomWeight_cons, binomWeight_cons,
    binomWeight_fin0, mul_one]
  refine if_congr (Eq.to_iff (congrArg P ?_)) rfl rfl
  ext i; fin_cases i <;> rfl

theorem block_nand2 (p : unitInterval) :
    binomProb p (fun z : Fin 2 → Bool => z 0 = false ∨ z 1 = false) = 1 - (p : ℝ) ^ 2 := by
  rw [binomProb_fin2]
  simp only [Fintype.sum_bool, Matrix.cons_val_zero, Matrix.cons_val_one, bitWeight]
  norm_num; ring

theorem block_eq2_same (p : unitInterval) :
    binomProb p (fun z : Fin 2 → Bool => z 0 = z 1) = (p : ℝ) ^ 2 + (1 - (p : ℝ)) ^ 2 := by
  rw [binomProb_fin2]
  simp only [Fintype.sum_bool, Matrix.cons_val_zero, Matrix.cons_val_one, bitWeight]
  norm_num; ring

theorem block_eq2_pStar (b₁ b₂ : Bool) :
    binomProb pStar (fun z : Fin 2 → Bool => (z 0 == b₁) = (z 1 == b₂)) ≤ 5 / 9 := by
  rw [binomProb_fin2]
  cases b₁ <;> cases b₂ <;> simp [bitWeight, pStar] <;> norm_num

theorem block_eq3_pStar (b₁ b₂ b₃ : Bool) :
    binomProb pStar (fun z : Fin 3 → Bool =>
      (z 0 == b₁) = (z 1 == b₂) ∧ (z 1 == b₂) = (z 2 == b₃)) ≤ 1 / 3 := by
  rw [binomProb_fin3]
  cases b₁ <;> cases b₂ <;> cases b₃ <;> simp [bitWeight, pStar] <;> norm_num

theorem block_eq4_pStar (b₁ b₂ b₃ b₄ : Bool) :
    binomProb pStar (fun z : Fin 4 → Bool =>
      (z 0 == b₁) = (z 1 == b₂) ∧ (z 1 == b₂) = (z 2 == b₃) ∧
        (z 2 == b₃) = (z 3 == b₄)) ≤ 25 / 81 := by
  rw [binomProb_fin4]
  cases b₁ <;> cases b₂ <;> cases b₃ <;> cases b₄ <;> simp [bitWeight, pStar] <;> norm_num

theorem block_pos3_pStar (b₁ b₂ : Bool) :
    binomProb pStar (fun z : Fin 3 → Bool =>
      (z 0 = true → z 1 = true) ∧ (z 0 == b₁) = (z 2 == b₂)) ≤ 11 / 27 := by
  rw [binomProb_fin3]
  cases b₁ <;> cases b₂ <;> simp [bitWeight, pStar] <;> norm_num

theorem block_pp4_pStar (b₁ b₂ : Bool) :
    binomProb pStar (fun z : Fin 4 → Bool =>
      (z 1 = true → z 0 = true) ∧ (z 2 = true → z 3 = true) ∧
        (z 1 == b₁) = (z 2 == b₂)) ≤ 25 / 81 := by
  rw [binomProb_fin4]
  cases b₁ <;> cases b₂ <;> simp [bitWeight, pStar] <;> norm_num

theorem block_bp4_end_pStar (b₀ b₁ b₂ b₃ : Bool) :
    binomProb pStar (fun z : Fin 4 → Bool =>
      (z 0 == b₀) = (z 1 == b₃) ∧ (z 2 == b₂) = (z 3 == b₁) ∧
        (z 2 = true → z 1 = true)) ≤ 25 / 81 := by
  rw [binomProb_fin4]
  cases b₀ <;> cases b₁ <;> cases b₂ <;> cases b₃ <;> simp [bitWeight, pStar] <;> norm_num

theorem block_bp4_rung_pStar (b₀ b₁ b₂ b₃ : Bool) :
    binomProb pStar (fun z : Fin 4 → Bool =>
      (z 0 == b₀) = (z 2 == b₃) ∧ (z 1 == b₁) = (z 2 == b₂) ∧
        (z 2 = true → z 3 = true)) ≤ 25 / 81 := by
  rw [binomProb_fin4]
  cases b₀ <;> cases b₁ <;> cases b₂ <;> cases b₃ <;> simp [bitWeight, pStar] <;> norm_num

/-! ### 3. Max-probability formulas (Equation 4) -/

/-- Exact acceptance probability `Pr_{D_p}[φ_Nand^(n)] = (1 - p²)^n`. -/
theorem cnfProb_maxFormulaNand (p : unitInterval) (n : ℕ) :
    cnfProb p (maxFormulaNand n) = (1 - (p : ℝ) ^ 2) ^ n := by
  rw [cnfProb_eq_binomProb]
  let e : Fin n × Fin 2 ≃ Fin (n + n) :=
    { toFun := fun (i, b) => if b = 0 then Fin.castAdd n i else Fin.natAdd n i
      invFun := fun v =>
        if h : v.1 < n then (⟨v.1, h⟩, 0) else (⟨v.1 - n, by omega⟩, 1)
      left_inv := fun ⟨i, b⟩ => by
        fin_cases b
        · simp [i.isLt]
        · simp [Fin.natAdd]
      right_inv := fun v => by
        by_cases h : v.1 < n
        · simp [h]
        · simp [h, Fin.ext_iff, Fin.natAdd]; omega }
  have heq :
      binomProb p (fun z : BitString (n + n) => (maxFormulaNand n).eval z = true) =
        binomProb p (fun z : Fin n × Fin 2 → Bool =>
          ∀ i : Fin n, z (i, 0) = false ∨ z (i, 1) = false) := by
    rw [← binomProb_equiv p e]
    refine binomProb_congr p fun z => ?_
    rw [CNF.eval_eq_true_iff]
    constructor
    · intro h i
      have hc : [(Fin.castAdd n i, false), (Fin.natAdd n i, false)] ∈ maxFormulaNand n :=
        List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩
      have hcz := h _ hc
      simp only [Clause.eval_cons, Clause.eval_nil, Literal.eval, Bool.or_false,
        Bool.or_eq_true, beq_iff_eq] at hcz
      simpa [e] using hcz
    · intro h c hc
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hc
      simp only [Clause.eval_cons, Clause.eval_nil, Literal.eval, Bool.or_false,
        Bool.or_eq_true, beq_iff_eq]
      simpa [e] using h i
  rw [heq, binomProb_fin_pairs p (fun _ w => w 0 = false ∨ w 1 = false)]
  simp [block_nand2]

/-- Exact acceptance probability `Pr_{D_p}[φ_Coll^(n)] = (p² + (1 - p)²)^n`. -/
theorem cnfProb_maxFormulaColl (p : unitInterval) (n : ℕ) :
    cnfProb p (maxFormulaColl n) = ((p : ℝ) ^ 2 + (1 - (p : ℝ)) ^ 2) ^ n := by
  rw [cnfProb_eq_binomProb]
  let toVar : Fin n × Fin 2 → Fin (n + n) := fun (i, b) =>
    if h : i.1 < 2 * (n / 2) then
      if i.1 % 2 = 0 then
        Fin.castAdd n ⟨2 * (i.1 / 2) + b.1, by omega⟩
      else
        Fin.natAdd n ⟨2 * (i.1 / 2) + b.1, by omega⟩
    else
      if b = 0 then Fin.castAdd n ⟨n - 1, by omega⟩ else Fin.natAdd n ⟨n - 1, by omega⟩
  let fromVar : Fin (n + n) → Fin n × Fin 2 := fun v =>
    if hv : v.1 < n then
      if hv2 : v.1 < 2 * (n / 2) then
        (⟨2 * (v.1 / 2), by omega⟩, ⟨v.1 % 2, Nat.mod_lt _ (by decide)⟩)
      else
        (⟨n - 1, by omega⟩, 0)
    else
      if hv2 : v.1 - n < 2 * (n / 2) then
        (⟨2 * ((v.1 - n) / 2) + 1, by omega⟩, ⟨(v.1 - n) % 2, Nat.mod_lt _ (by decide)⟩)
      else
        (⟨n - 1, by omega⟩, 1)
  let e : Fin n × Fin 2 ≃ Fin (n + n) :=
    { toFun := toVar
      invFun := fromVar
      left_inv := fun ⟨i, b⟩ => by
        dsimp only [toVar, fromVar]
        by_cases h : i.1 < 2 * (n / 2)
        · simp only [h, ↓reduceDIte]
          by_cases hev : i.1 % 2 = 0
          · simp only [hev, ↓reduceIte, Fin.val_castAdd]
            have hlt1 : 2 * (i.1 / 2) + b.1 < n := by omega
            have hlt2 : 2 * (i.1 / 2) + b.1 < 2 * (n / 2) := by omega
            simp only [hlt1, ↓reduceDIte, hlt2]
            ext <;> dsimp <;> omega
          · simp only [hev, ↓reduceIte, Fin.val_natAdd]
            have hnot1 : ¬ n + (2 * (i.1 / 2) + b.1) < n := by omega
            have hlt2 : n + (2 * (i.1 / 2) + b.1) - n < 2 * (n / 2) := by omega
            simp only [hnot1, ↓reduceDIte, hlt2]
            ext <;> dsimp <;> omega
        · simp only [h, ↓reduceDIte]
          have hlt1 : n - 1 < n := by omega
          have hnot2 : ¬ n - 1 < 2 * (n / 2) := by omega
          have hnot1 : ¬ n + (n - 1) < n := by omega
          have hnot2' : ¬ n + (n - 1) - n < 2 * (n / 2) := by omega
          fin_cases b
          · change fromVar (Fin.castAdd n ⟨n - 1, by omega⟩) = (i, 0)
            dsimp only [fromVar]
            simp only [Fin.val_castAdd, hlt1, ↓reduceDIte, hnot2]
            exact Prod.ext (Fin.ext (by dsimp; omega)) rfl
          · change fromVar (Fin.natAdd n ⟨n - 1, by omega⟩) = (i, 1)
            dsimp only [fromVar]
            simp only [Fin.val_natAdd, hnot1, ↓reduceDIte, hnot2']
            exact Prod.ext (Fin.ext (by dsimp; omega)) rfl
      right_inv := fun v => by
        dsimp only [toVar, fromVar]
        by_cases hv : v.1 < n
        · simp only [hv, ↓reduceDIte]
          by_cases hv2 : v.1 < 2 * (n / 2)
          · simp only [hv2, ↓reduceDIte]
            have h1 : 2 * (v.1 / 2) < 2 * (n / 2) := by omega
            have h2 : 2 * (v.1 / 2) % 2 = 0 := by omega
            simp only [h1, ↓reduceDIte, h2, ↓reduceIte]
            ext; dsimp; omega
          · simp only [hv2, ↓reduceDIte]
            have h1 : ¬ n - 1 < 2 * (n / 2) := by omega
            simp only [h1, ↓reduceDIte, ↓reduceIte]
            ext; dsimp; omega
        · simp only [hv, ↓reduceDIte]
          by_cases hv2 : v.1 - n < 2 * (n / 2)
          · simp only [hv2, ↓reduceDIte]
            have h1 : 2 * ((v.1 - n) / 2) + 1 < 2 * (n / 2) := by omega
            have h2 : ¬ (2 * ((v.1 - n) / 2) + 1) % 2 = 0 := by omega
            simp only [h1, ↓reduceDIte, h2, ↓reduceIte]
            ext; dsimp; omega
          · simp only [hv2, ↓reduceDIte]
            have h1 : ¬ n - 1 < 2 * (n / 2) := by omega
            simp only [h1, ↓reduceDIte, Fin.one_eq_zero_iff]
            ext; simp [Fin.natAdd]; omega }
  have heq :
      binomProb p (fun z : BitString (n + n) => (maxFormulaColl n).eval z = true) =
        binomProb p (fun z : Fin n × Fin 2 → Bool => ∀ i : Fin n, z (i, 0) = z (i, 1)) := by
    rw [← binomProb_equiv p e]
    refine binomProb_congr p fun z => ?_
    have heval_equiv (u v : Fin (n + n)) :
        (equivCNF (u, true) (v, true)).eval z = true ↔ z u = z v := by
      simp only [equivCNF_eq_clauses, CNF.eval_cons, CNF.eval_nil, Clause.eval_cons,
        Clause.eval_nil,
        Literal.eval, Std.Sat.Literal.negate, Bool.and_true, Bool.or_false, Bool.and_eq_true,
        Bool.or_eq_true, beq_iff_eq]
      cases z u <;> cases z v <;> decide
    rw [maxFormulaColl_eq_append, CNF.eval_append, Bool.and_eq_true, CNF.eval_flatMap_eq_true_iff]
    constructor
    · intro ⟨hmain, hodd⟩ i
      dsimp only [Function.comp_apply, e, Equiv.coe_fn_mk, toVar]
      by_cases h : i.1 < 2 * (n / 2)
      · simp only [h, ↓reduceDIte]
        have hj := hmain ⟨i.1 / 2, by omega⟩ (List.mem_finRange _)
        rw [CNF.eval_append, Bool.and_eq_true, heval_equiv, heval_equiv] at hj
        by_cases hev : i.1 % 2 = 0
        · simp only [hev, ↓reduceIte]; exact hj.1
        · simp only [hev, ↓reduceIte]; exact hj.2
      · simp only [h, ↓reduceDIte, ↓reduceIte, Fin.one_eq_zero_iff]
        have hmod : n % 2 = 1 := by omega
        simp only [hmod, ↓reduceDIte] at hodd
        exact (heval_equiv _ _).1 hodd
    · intro hall
      refine ⟨fun j _ => ?_, ?_⟩
      · rw [CNF.eval_append, Bool.and_eq_true, heval_equiv, heval_equiv]
        have hx := hall ⟨2 * j.1, by omega⟩
        have hy := hall ⟨2 * j.1 + 1, by omega⟩
        have h1 : 2 * j.1 < 2 * (n / 2) := by omega
        have h2 : 2 * j.1 + 1 < 2 * (n / 2) := by omega
        have h3 : (2 * j.1) % 2 = 0 := by omega
        have h4 : ¬ (2 * j.1 + 1) % 2 = 0 := by omega
        dsimp only [Function.comp_apply, e, Equiv.coe_fn_mk, toVar] at hx hy
        simp only [h1, h2, ↓reduceDIte, h3, h4, ↓reduceIte] at hx hy
        exact ⟨by simpa [show 2 * (2 * j.1 / 2) = 2 * j.1 by omega] using hx,
          by simpa [show 2 * ((2 * j.1 + 1) / 2) = 2 * j.1 by omega] using hy⟩
      · by_cases hmod : n % 2 = 1
        · simp only [hmod, ↓reduceDIte]
          rw [heval_equiv]
          have hlast := hall ⟨n - 1, by omega⟩
          have hnot : ¬ n - 1 < 2 * (n / 2) := by omega
          dsimp only [Function.comp_apply, e, Equiv.coe_fn_mk, toVar] at hlast
          simpa [hnot] using hlast
        · simp [hmod]
  rw [heq, binomProb_fin_pairs p (fun _ w => w 0 = w 1)]
  simp [block_eq2_same]

/-- **Equation 4**: at `p* = 2 / 3`, `M_{p*}^(n) = (5 / 9)^n` for every `n : ℕ`. -/
theorem maxProbFormula_pStar (n : ℕ) : maxProbFormula pStar n = (5 / 9 : ℝ) ^ n := by
  rw [maxProbFormula_eq_max, cnfProb_maxFormulaColl, cnfProb_maxFormulaNand]
  have h1 : (pStar : ℝ) ^ 2 + (1 - (pStar : ℝ)) ^ 2 = 5 / 9 := by simp [pStar]; norm_num
  have h2 : 1 - (pStar : ℝ) ^ 2 = 5 / 9 := by simp [pStar]; norm_num
  rw [h1, h2, max_self]

/-! ### 4. Coordinate splitting and left restriction -/

/-- Split `Fin (n + n)` into the first `k` coordinate pairs (`Fin k ⊕ Fin k`) and the remaining
`n - k` coordinate pairs (`Fin ((n - k) + (n - k))`). -/
def splitCoordsEquiv {n k : ℕ} (hkn : k ≤ n) :
    Fin (n + n) ≃ (Fin k ⊕ Fin k) ⊕ Fin ((n - k) + (n - k)) where
  toFun v :=
    if hv : v.1 < n then
      if hvk : v.1 < k then Sum.inl (Sum.inl ⟨v.1, hvk⟩)
      else Sum.inr (Fin.castAdd (n - k) ⟨v.1 - k, by omega⟩)
    else
      if hvk : v.1 - n < k then Sum.inl (Sum.inr ⟨v.1 - n, hvk⟩)
      else Sum.inr (Fin.natAdd (n - k) ⟨v.1 - n - k, by omega⟩)
  invFun s :=
    match s with
    | Sum.inl (Sum.inl i) => Fin.castAdd n ⟨i.1, lt_of_lt_of_le i.2 hkn⟩
    | Sum.inl (Sum.inr i) => Fin.natAdd n ⟨i.1, lt_of_lt_of_le i.2 hkn⟩
    | Sum.inr w =>
      if hw : w.1 < n - k then Fin.castAdd n ⟨k + w.1, by omega⟩
      else Fin.natAdd n ⟨k + (w.1 - (n - k)), by omega⟩
  left_inv v := by
    by_cases hv : v.1 < n
    · simp only [hv, ↓reduceDIte]
      by_cases hvk : v.1 < k
      · simp only [hvk, ↓reduceDIte]; ext; rfl
      · simp only [hvk, ↓reduceDIte, Fin.val_castAdd]
        have hlt : v.1 - k < n - k := by omega
        simp only [hlt, ↓reduceDIte]; ext; dsimp; omega
    · simp only [hv, ↓reduceDIte]
      by_cases hvk : v.1 - n < k
      · simp only [hvk, ↓reduceDIte]; ext; simp [Fin.natAdd]; omega
      · simp only [hvk, ↓reduceDIte, Fin.val_natAdd]
        have hnot : ¬ (n - k) + (v.1 - n - k) < n - k := by omega
        simp only [hnot, ↓reduceDIte]; ext; simp [Fin.natAdd]; omega
  right_inv s := by
    rcases s with (i | i) | w
    · have h1 : i.1 < n := lt_of_lt_of_le i.2 hkn
      have h2 : i.1 < k := i.2
      simp only [Fin.val_castAdd, h1, ↓reduceDIte, h2]
    · have h1 : ¬ n + i.1 < n := by omega
      have h2 : n + i.1 - n < k := by have := i.2; omega
      simp only [Fin.val_natAdd, h1, ↓reduceDIte, h2]
      congr 2; ext; dsimp; omega
    · by_cases hw : w.1 < n - k
      · simp only [hw, ↓reduceDIte, Fin.val_castAdd]
        have h1 : k + w.1 < n := by omega
        have h2 : ¬ k + w.1 < k := by omega
        simp only [h1, ↓reduceDIte, h2]
        congr 1; ext; dsimp; omega
      · simp only [hw, ↓reduceDIte, Fin.val_natAdd]
        have h1 : ¬ n + (k + (w.1 - (n - k))) < n := by omega
        have h2 : ¬ n + (k + (w.1 - (n - k))) - n < k := by omega
        simp only [h1, ↓reduceDIte, h2]
        congr 1; ext; simp [Fin.natAdd]; omega

/-- Combine a left assignment on `Fin k ⊕ Fin k` and a right assignment on `Fin ((n-k)+(n-k))`
into a full `BitString (n + n)`. -/
def joinCoords {n k : ℕ} (hkn : k ≤ n) (zL : Fin k ⊕ Fin k → Bool)
    (zR : BitString ((n - k) + (n - k))) : BitString (n + n) :=
  Sum.elim zL zR ∘ splitCoordsEquiv hkn

/-- Composition characterization of `joinCoords`. -/
theorem joinCoords_eq_comp {n k : ℕ} (hkn : k ≤ n) (zL : Fin k ⊕ Fin k → Bool)
    (zR : BitString ((n - k) + (n - k))) :
    joinCoords hkn zL zR = Sum.elim zL zR ∘ splitCoordsEquiv hkn := rfl

theorem joinCoords_castAdd_lt {n k : ℕ} (hkn : k ≤ n) (zL : Fin k ⊕ Fin k → Bool)
    (zR : BitString ((n - k) + (n - k))) (i : Fin k) :
    joinCoords hkn zL zR (Fin.castAdd n ⟨i.1, lt_of_lt_of_le i.2 hkn⟩) = zL (Sum.inl i) := by
  have h1 : i.1 < n := lt_of_lt_of_le i.2 hkn
  simp [joinCoords, splitCoordsEquiv, h1, i.2]

theorem joinCoords_natAdd_lt {n k : ℕ} (hkn : k ≤ n) (zL : Fin k ⊕ Fin k → Bool)
    (zR : BitString ((n - k) + (n - k))) (i : Fin k) :
    joinCoords hkn zL zR (Fin.natAdd n ⟨i.1, lt_of_lt_of_le i.2 hkn⟩) = zL (Sum.inr i) := by
  have h1 : ¬ n + i.1 < n := by omega
  have h2 : n + i.1 - n < k := by have := i.2; omega
  dsimp only [joinCoords, Function.comp_apply, splitCoordsEquiv, Equiv.coe_fn_mk]
  simp only [Fin.val_natAdd, h1, ↓reduceDIte, h2, Sum.elim_inl]
  congr 2; ext; dsimp; omega

theorem joinCoords_templateLit {n k : ℕ} (hkn : k ≤ n) (pol : Fin k ⊕ Fin k → Bool)
    (zL : Fin k ⊕ Fin k → Bool) (zR : BitString ((n - k) + (n - k))) (s : Fin k ⊕ Fin k) :
    Literal.eval (joinCoords hkn zL zR) (templateLit hkn pol s) = (zL s == pol s) := by
  rcases s with i | i
  · rw [templateLit_inl, Literal.eval, joinCoords_castAdd_lt]
  · rw [templateLit_inr, Literal.eval, joinCoords_natAdd_lt]

theorem joinCoords_eval_equivCNF {n k : ℕ} (hkn : k ≤ n) (pol : Fin k ⊕ Fin k → Bool)
    (zL : Fin k ⊕ Fin k → Bool) (zR : BitString ((n - k) + (n - k))) (s₁ s₂ : Fin k ⊕ Fin k) :
    (equivCNF (templateLit hkn pol s₁) (templateLit hkn pol s₂)).eval (joinCoords hkn zL zR) =
        true ↔
      (zL s₁ == pol s₁) = (zL s₂ == pol s₂) := by
  simp only [equivCNF_eq_clauses, CNF.eval_cons, CNF.eval_nil, Clause.eval_cons, Clause.eval_nil,
    Bool.and_true, Bool.or_false, Bool.and_eq_true, Bool.or_eq_true, Literal.eval_negate,
    joinCoords_templateLit]
  cases zL s₁ == pol s₁ <;> cases zL s₂ == pol s₂ <;> decide

/-- Restrict a CNF over `Fin (n + n)` by fixing the first `k` coordinates to `zL`. -/
def restrictLeft {n k : ℕ} (hkn : k ≤ n) (φ : CNF (Fin (n + n)))
    (zL : Fin k ⊕ Fin k → Bool) : CNF (Fin ((n - k) + (n - k))) :=
  φ.filterMap fun c =>
    if c.any fun l => match splitCoordsEquiv hkn l.1 with
      | Sum.inl s => zL s == l.2
      | Sum.inr _ => false
    then none
    else some (c.filterMap fun l => match splitCoordsEquiv hkn l.1 with
      | Sum.inl _ => none
      | Sum.inr w => some (w, l.2))

theorem isTwoCNF_restrictLeft {n k : ℕ} (hkn : k ≤ n) {φ : CNF (Fin (n + n))} (hφ : IsTwoCNF φ)
    (zL : Fin k ⊕ Fin k → Bool) : IsTwoCNF (restrictLeft hkn φ zL) := by
  intro c' hc'
  obtain ⟨c, hc, hmap⟩ := List.mem_filterMap.1 hc'
  by_cases hsat : c.any (fun l => match splitCoordsEquiv hkn l.1 with
      | Sum.inl s => zL s == l.2
      | Sum.inr _ => false) = true
  · simp [hsat] at hmap
  · simp only [hsat, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hmap
    rw [← hmap]
    exact (List.length_filterMap_le _ c).trans (hφ c hc)

theorem eval_restrictLeft {n k : ℕ} (hkn : k ≤ n) (φ : CNF (Fin (n + n)))
    (zL : Fin k ⊕ Fin k → Bool) (zR : BitString ((n - k) + (n - k))) :
    (restrictLeft hkn φ zL).eval zR = φ.eval (joinCoords hkn zL zR) := by
  rw [Bool.eq_iff_iff, CNF.eval_eq_true_iff, CNF.eval_eq_true_iff]
  constructor
  · intro h c hc
    by_cases hsat : c.any (fun l => match splitCoordsEquiv hkn l.1 with
        | Sum.inl s => zL s == l.2
        | Sum.inr _ => false) = true
    · rw [List.any_eq_true] at hsat
      obtain ⟨l, hlc, hl⟩ := hsat
      rw [Clause.eval_eq_true_iff]
      refine ⟨l, hlc, ?_⟩
      cases hsp : splitCoordsEquiv hkn l.1 with
      | inl s =>
        rw [hsp] at hl
        simpa [joinCoords, hsp, beq_iff_eq] using hl
      | inr w => rw [hsp] at hl; cases hl
    · have hc' :
          (c.filterMap fun l => match splitCoordsEquiv hkn l.1 with
            | Sum.inl _ => none
            | Sum.inr w => some (w, l.2)) ∈ restrictLeft hkn φ zL := by
        refine List.mem_filterMap.2 ⟨c, hc, ?_⟩
        simp [hsat]
      obtain ⟨l', hl', hzl'⟩ := (Clause.eval_eq_true_iff _ _).1 (h _ hc')
      obtain ⟨l, hlc, hlm⟩ := List.mem_filterMap.1 hl'
      cases hsp : splitCoordsEquiv hkn l.1 with
      | inl s => rw [hsp] at hlm; cases hlm
      | inr w =>
        rw [hsp] at hlm
        injection hlm with hlEq
        subst hlEq
        exact (Clause.eval_eq_true_iff _ _).2 ⟨l, hlc, by simpa [joinCoords, hsp] using hzl'⟩
  · intro h c' hc'
    obtain ⟨c, hc, hmap⟩ := List.mem_filterMap.1 hc'
    by_cases hsat : c.any (fun l => match splitCoordsEquiv hkn l.1 with
        | Sum.inl s => zL s == l.2
        | Sum.inr _ => false) = true
    · simp [hsat] at hmap
    · have hEq : c.filterMap (fun l => match splitCoordsEquiv hkn l.1 with
          | Sum.inl _ => none
          | Sum.inr w => some (w, l.2)) = c' := by
        simp only [hsat, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hmap
        exact hmap
      subst hEq
      obtain ⟨l, hlc, hzl⟩ := (Clause.eval_eq_true_iff _ _).1 (h c hc)
      cases hsp : splitCoordsEquiv hkn l.1 with
      | inl s =>
        exfalso
        apply hsat
        rw [List.any_eq_true]
        refine ⟨l, hlc, ?_⟩
        rw [hsp, beq_iff_eq]
        simpa [joinCoords, hsp] using hzl
      | inr w =>
        rw [Clause.eval_eq_true_iff]
        refine ⟨(w, l.2), List.mem_filterMap.2 ⟨l, hlc, by simp [hsp]⟩, ?_⟩
        simpa [joinCoords, hsp] using hzl

/-- Inner product splits additively (XOR) across `joinCoords`. -/
theorem ipFun_joinCoords {n k : ℕ} (hkn : k ≤ n) (zL : Fin k ⊕ Fin k → Bool)
    (zR : BitString ((n - k) + (n - k))) :
    ipFun n (joinCoords hkn zL zR) =
      xor (decide (Odd #{i : Fin k | zL (Sum.inl i) = true ∧ zL (Sum.inr i) = true}))
        (ipFun (n - k) zR) := by
  rw [ipFun_eq_decide_odd, ipFun_eq_decide_odd]
  let S : Finset (Fin n) := univ.filter fun i : Fin n =>
    fstBits (joinCoords hkn zL zR) i = true ∧ sndBits (joinCoords hkn zL zR) i = true
  let SL : Finset (Fin k) := univ.filter fun i : Fin k =>
    zL (Sum.inl i) = true ∧ zL (Sum.inr i) = true
  let SR : Finset (Fin (n - k)) := univ.filter fun j : Fin (n - k) =>
    fstBits zR j = true ∧ sndBits zR j = true
  let S1 : Finset (Fin n) := S.filter fun i => i.1 < k
  let S2 : Finset (Fin n) := S.filter fun i => ¬ i.1 < k
  have hS : S.card = S1.card + S2.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext i; simp only [S1, S2, mem_union, mem_filter]; tauto
    · rw [Finset.disjoint_left]; intro i h1 h2
      exact (mem_filter.1 h2).2 (mem_filter.1 h1).2
  have hS1 : S1.card = SL.card := by
    refine Finset.card_bij (fun i hi => ⟨i.1, (mem_filter.1 hi).2⟩) (fun i hi => ?_)
      (fun i₁ _ i₂ _ h => Fin.ext (by simpa using congrArg Fin.val h)) (fun j hj => ?_)
    · obtain ⟨hiS, hik⟩ := mem_filter.1 hi
      obtain ⟨-, hx, hy⟩ := mem_filter.1 hiS
      refine mem_filter.2 ⟨mem_univ _, ?_, ?_⟩
      · rw [fstBits_apply] at hx
        have hcast := joinCoords_castAdd_lt hkn zL zR ⟨i.1, hik⟩
        exact hcast.symm.trans hx
      · rw [sndBits_apply] at hy
        have hnat := joinCoords_natAdd_lt hkn zL zR ⟨i.1, hik⟩
        exact hnat.symm.trans hy
    · obtain ⟨-, hx, hy⟩ := mem_filter.1 hj
      refine ⟨⟨j.1, lt_of_lt_of_le j.2 hkn⟩, mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, ?_, ?_⟩, j.2⟩,
        rfl⟩
      · rw [fstBits_apply, joinCoords_castAdd_lt]; exact hx
      · rw [sndBits_apply, joinCoords_natAdd_lt]; exact hy
  have hS2 : S2.card = SR.card := by
    refine Finset.card_bij (fun i hi => ⟨i.1 - k, by have := (mem_filter.1 hi).2; omega⟩)
      (fun i hi => ?_)
      (fun i₁ h1 i₂ h2 h => by
        have h1' : ¬ i₁.1 < k := (mem_filter.1 h1).2
        have h2' : ¬ i₂.1 < k := (mem_filter.1 h2).2
        have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega))
      (fun j hj => ?_)
    · obtain ⟨hiS, hik⟩ := mem_filter.1 hi
      obtain ⟨-, hx, hy⟩ := mem_filter.1 hiS
      have h1 : ¬ (Fin.natAdd n i : Fin (n + n)).1 < n := by simp [Fin.natAdd]
      have h2 : ¬ (Fin.natAdd n i : Fin (n + n)).1 - n < k := by simp [Fin.natAdd]; omega
      refine mem_filter.2 ⟨mem_univ _, ?_, ?_⟩
      · rw [fstBits_apply] at hx ⊢
        dsimp only [joinCoords, Function.comp_apply, splitCoordsEquiv, Equiv.coe_fn_mk] at hx
        simp only [Fin.val_castAdd, i.isLt, ↓reduceDIte, hik, Sum.elim_inr] at hx
        exact hx
      · rw [sndBits_apply] at hy ⊢
        dsimp only [joinCoords, Function.comp_apply, splitCoordsEquiv, Equiv.coe_fn_mk] at hy
        simp only [h1, ↓reduceDIte, h2, Sum.elim_inr] at hy
        have heq : (⟨(Fin.natAdd n i : Fin (n + n)).1 - n - k, by omega⟩ : Fin (n - k)) =
            ⟨i.1 - k, by omega⟩ := Fin.ext (by simp [Fin.natAdd])
        rwa [heq] at hy
    · obtain ⟨-, hx, hy⟩ := mem_filter.1 hj
      let i : Fin n := ⟨k + j.1, by omega⟩
      have hik : ¬ i.1 < k := by dsimp [i]; omega
      have h1 : ¬ (Fin.natAdd n i : Fin (n + n)).1 < n := by simp [Fin.natAdd]
      have h2 : ¬ (Fin.natAdd n i : Fin (n + n)).1 - n < k := by simp [Fin.natAdd, i]
      refine ⟨i, mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, ?_, ?_⟩, hik⟩, by ext; simp [i]⟩
      · rw [fstBits_apply] at hx ⊢
        dsimp only [joinCoords, Function.comp_apply, splitCoordsEquiv, Equiv.coe_fn_mk]
        simp only [Fin.val_castAdd, i.isLt, ↓reduceDIte, hik, Sum.elim_inr]
        have heq : (⟨i.1 - k, by omega⟩ : Fin (n - k)) = j := Fin.ext (by simp [i])
        rwa [heq]
      · rw [sndBits_apply] at hy ⊢
        dsimp only [joinCoords, Function.comp_apply, splitCoordsEquiv, Equiv.coe_fn_mk]
        simp only [h1, ↓reduceDIte, h2, Sum.elim_inr]
        have heq : (⟨(Fin.natAdd n i : Fin (n + n)).1 - n - k, by omega⟩ : Fin (n - k)) = j :=
          Fin.ext (by simp [Fin.natAdd, i])
        rwa [heq]
  change decide (Odd S.card) = xor (decide (Odd SL.card)) (decide (Odd SR.card))
  rw [hS, hS1, hS2]
  by_cases h1 : Odd SL.card <;> by_cases h2 : Odd SR.card <;>
    simp [Nat.odd_add, ← Nat.not_odd_iff_even, h1, h2]

theorem consistentSigned2CNF_restrictLeft {n k : ℕ} (hkn : k ≤ n) {φ : CNF (Fin (n + n))}
    (hφ : ConsistentSigned2CNF n φ) (zL : Fin k ⊕ Fin k → Bool) :
    ConsistentSigned2CNF (n - k) (restrictLeft hkn φ zL) := by
  refine ⟨isTwoCNF_restrictLeft hkn hφ.1 zL, ?_⟩
  let bL : Bool := decide (Odd #{i : Fin k | zL (Sum.inl i) = true ∧ zL (Sum.inr i) = true})
  rcases hφ.2 with hcons | hcons
  · cases hbL : bL
    · left
      intro zR hzR
      rw [eval_restrictLeft] at hzR
      have h1 := hcons (joinCoords hkn zL zR) hzR
      rw [ipFun_joinCoords] at h1
      simpa [bL, hbL] using h1
    · right
      intro zR hzR
      rw [eval_restrictLeft] at hzR
      have h1 := hcons (joinCoords hkn zL zR) hzR
      rw [ipFun_joinCoords] at h1
      simpa [bL, hbL] using h1
  · cases hbL : bL
    · right
      intro zR hzR
      rw [eval_restrictLeft] at hzR
      have h1 := hcons (joinCoords hkn zL zR) hzR
      dsimp only at h1
      rw [ipFun_joinCoords] at h1
      simpa [bL, hbL] using h1
    · left
      intro zR hzR
      rw [eval_restrictLeft] at hzR
      have h1 := hcons (joinCoords hkn zL zR) hzR
      dsimp only at h1
      rw [ipFun_joinCoords] at h1
      simpa [bL, hbL] using h1

/-- Evaluation of `t.toCNF` at `joinCoords hkn zL zR` depends only on `zL`. -/
theorem eval_template_joinCoords_indep {n : ℕ} (t : StructuredTemplate n)
    (hkn : t.width ≤ n) (zL : Fin t.width ⊕ Fin t.width → Bool)
    (zR₁ zR₂ : BitString ((n - t.width) + (n - t.width))) :
    t.toCNF.eval (joinCoords hkn zL zR₁) = t.toCNF.eval (joinCoords hkn zL zR₂) := by
  revert hkn zL zR₁ zR₂
  cases t with
  | nand hn =>
    intro hkn zL zR₁ zR₂
    dsimp only [StructuredTemplate.width_nand, StructuredTemplate.toCNF_nand] at hkn zL zR₁ zR₂ ⊢
    rw [CNF.eval_cons, CNF.eval_nil, Clause.eval_cons, Clause.eval_cons, Clause.eval_nil,
      Literal.eval, Literal.eval,
      CNF.eval_cons, CNF.eval_nil, Clause.eval_cons, Clause.eval_cons, Clause.eval_nil,
      Literal.eval, Literal.eval]
    have h1 := joinCoords_castAdd_lt hkn zL zR₁ (0 : Fin 1)
    have h2 := joinCoords_castAdd_lt hkn zL zR₂ (0 : Fin 1)
    have h3 := joinCoords_natAdd_lt hkn zL zR₁ (0 : Fin 1)
    have h4 := joinCoords_natAdd_lt hkn zL zR₂ (0 : Fin 1)
    dsimp only [Fin.val_zero] at h1 h2 h3 h4
    rw [h1, h2, h3, h4]
  | matching k hk1 hkn' pol M =>
    intro hkn zL zR₁ zR₂
    dsimp only [StructuredTemplate.width_matching,
      StructuredTemplate.toCNF_matching] at hkn zL zR₁ zR₂ ⊢
    rw [Bool.eq_iff_iff, CNF.eval_flatMap_eq_true_iff, CNF.eval_flatMap_eq_true_iff]
    refine forall₂_congr fun i _ => ?_
    rw [CNF.eval_append, CNF.eval_append, Bool.and_eq_true, Bool.and_eq_true,
      joinCoords_eval_equivCNF, joinCoords_eval_equivCNF,
      joinCoords_eval_equivCNF, joinCoords_eval_equivCNF]
  | ladder k hk2 hkn' L R xPol yPol lTerm _ rTerm _ =>
    intro hkn zL zR₁ zR₂
    dsimp only [StructuredTemplate.width_ladder] at hkn zL zR₁ zR₂ ⊢
    rw [StructuredTemplate.toCNF_ladder]
    rw [Bool.eq_iff_iff, CNF.eval_append, CNF.eval_append, CNF.eval_append, CNF.eval_append,
      Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true]
    refine and_congr (and_congr ?_ ?_) ?_
    · rw [CNF.eval_flatMap_eq_true_iff, CNF.eval_flatMap_eq_true_iff]
      refine forall₂_congr fun i _ => ?_
      rw [joinCoords_eval_equivCNF, joinCoords_eval_equivCNF]
    · cases L
      · dsimp only
        rw [joinCoords_eval_equivCNF, joinCoords_eval_equivCNF]
      · dsimp only
        simp only [CNF.eval_cons, CNF.eval_nil, Clause.eval_cons, Clause.eval_nil, Literal.eval]
        have h1 := joinCoords_castAdd_lt hkn zL zR₁ ⟨0, by omega⟩
        have h2 := joinCoords_castAdd_lt hkn zL zR₂ ⟨0, by omega⟩
        have h3 := joinCoords_natAdd_lt hkn zL zR₁ ⟨0, by omega⟩
        have h4 := joinCoords_natAdd_lt hkn zL zR₂ ⟨0, by omega⟩
        rw [h1, h2, h3, h4]
    · cases R
      · dsimp only
        rw [joinCoords_eval_equivCNF, joinCoords_eval_equivCNF]
      · dsimp only
        simp only [CNF.eval_cons, CNF.eval_nil, Clause.eval_cons, Clause.eval_nil, Literal.eval]
        have h1 := joinCoords_castAdd_lt hkn zL zR₁ ⟨k - 1, by omega⟩
        have h2 := joinCoords_castAdd_lt hkn zL zR₂ ⟨k - 1, by omega⟩
        have h3 := joinCoords_natAdd_lt hkn zL zR₁ ⟨k - 1, by omega⟩
        have h4 := joinCoords_natAdd_lt hkn zL zR₂ ⟨k - 1, by omega⟩
        rw [h1, h2, h3, h4]

/-- Project `cnfProb p t.toCNF` onto the first `t.width` coordinates `Fin t.width ⊕ Fin t.width`. -/
theorem cnfProb_template_eq_left {n : ℕ} (p : unitInterval) (t : StructuredTemplate n)
    (hkn : t.width ≤ n) :
    cnfProb p t.toCNF =
      binomProb p (fun zL : Fin t.width ⊕ Fin t.width → Bool =>
        t.toCNF.eval (joinCoords hkn zL (fun _ => false)) = true) := by
  rw [cnfProb_eq_binomProb]
  have heq := binomProb_equiv p (splitCoordsEquiv hkn)
    (fun z : BitString (n + n) => t.toCNF.eval z = true)
  rw [← heq]
  have hcongr :
      binomProb p (fun z : (Fin t.width ⊕ Fin t.width) ⊕ Fin ((n - t.width) + (n - t.width)) →
            Bool =>
          t.toCNF.eval (z ∘ splitCoordsEquiv hkn) = true) =
        binomProb p (fun z : (Fin t.width ⊕ Fin t.width) ⊕ Fin ((n - t.width) + (n - t.width)) →
            Bool =>
          t.toCNF.eval (joinCoords hkn (z ∘ Sum.inl) (fun _ => false)) = true) := by
    refine binomProb_congr p fun z => ?_
    have hcomp : z ∘ splitCoordsEquiv hkn =
        joinCoords hkn (z ∘ Sum.inl) (z ∘ Sum.inr) := by
      funext v
      dsimp only [joinCoords, Function.comp_apply]
      cases splitCoordsEquiv hkn v <;> rfl
    rw [hcomp, eval_template_joinCoords_indep t hkn (z ∘ Sum.inl) (z ∘ Sum.inr) (fun _ => false)]
  rw [hcongr]
  exact binomProb_sum_left p
    (fun zL : Fin t.width ⊕ Fin t.width → Bool =>
      t.toCNF.eval (joinCoords hkn zL (fun _ => false)) = true)

end Papers.lipics_mfcs_2023_51
