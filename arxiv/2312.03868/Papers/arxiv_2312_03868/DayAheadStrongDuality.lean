module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dongwei Zhao, Vladimir Dvorkin, Stefanos
   Delikaraoglou, Alberto J. Lamadrid L., Audun Botterud, "Uncertainty-Informed Renewable Energy
   Scheduling: A Scalable Bilevel Framework", arXiv:2312.03868 (v1),
   https://arxiv.org/abs/2312.03868v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_03868.DayAheadDuality
public import PaperLib.Optimization.LinearProgramming.MixedForm

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unconditional LP Strong Duality and KKT Necessity for Day-Ahead Market Clearing

This module establishes unconditional linear-programming strong duality and Karush--Kuhn--Tucker
(KKT) necessity for the day-ahead market-clearing problem by casting
`IsDAFeasible` and `IsDAOptimal` into the mixed equality--inequality matrix form of
`PaperLib.Optimization.LinearProgramming.MixedForm` and invoking
`LinearProgramming.exists_isMixedLPDualFeasible_of_isMixedLPPrimalOptimal`:

1. `exists_da_kkt_strongDual_of_isDAOptimal`: any day-ahead optimal schedule `x` admits a
   nonnegative KKT-stationary dual multiplier `lam` with zero duality gap
   `daCost P x = dualObj P W lam`, without requiring extra regularity assumptions on `P` or `W`.
2. `isDAOptimal_iff_exists_kkt_strongDual`: characterization of `IsDAOptimal P W x` via primal
   feasibility and existence of a nonnegative KKT-stationary dual with
   `daCost P x = dualObj P W lam`.
3. `isDAOptimal_iff_exists_kkt_complementary` and `exists_da_kkt_complementary_of_isDAOptimal`:
   characterization and necessity of KKT complementary slackness (`IsDAComplementarySlack`) for
   day-ahead optimality.

## Main declarations

- `exists_da_kkt_strongDual_of_isDAOptimal`
- `isDAOptimal_iff_exists_kkt_strongDual`
- `isDAOptimal_iff_exists_kkt_complementary`
- `exists_da_kkt_complementary_of_isDAOptimal`

## Source correspondence

Corresponds to `main_revision_nocolor.tex` (`arXiv:2312.03868v1`),
Section II-A and Section IV-A (`\eqref{eq:duala}`, `\eqref{eq:stat}`,
`\eqref{eq:strongdual}`).
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2312_03868

/-! ### 3. Unconditional Day-Ahead LP Strong Duality and KKT Necessity -/

section StrongDuality

private abbrev DAVarIdx (Bus ConvUnit VresUnit : Type*) (horizon : ℕ) :=
  (Bus × Fin horizon) ⊕ (ConvUnit × Fin horizon) ⊕ (ConvUnit × Fin horizon) ⊕
    (ConvUnit × Fin horizon) ⊕ (VresUnit × Fin horizon)

private abbrev DAEqIdx (Bus : Type*) (horizon : ℕ) := Bus × Fin horizon

private abbrev DALineIneqIdx (Line : Type*) (horizon : ℕ) :=
  (Line × Fin horizon) ⊕ (Line × Fin horizon)

private abbrev DAVresIneqIdx (VresUnit : Type*) (horizon : ℕ) :=
  (VresUnit × Fin horizon) ⊕ (VresUnit × Fin horizon)

private abbrev DAConvBoundIneqIdx (ConvUnit : Type*) (horizon : ℕ) :=
  (ConvUnit × Fin horizon) ⊕ (ConvUnit × Fin horizon) ⊕
    (ConvUnit × Fin horizon) ⊕ (ConvUnit × Fin horizon)

private abbrev DAConvDynIneqIdx (ConvUnit : Type*) (horizon : ℕ) :=
  (ConvUnit × Fin horizon) ⊕ (ConvUnit × Fin horizon) ⊕
    (ConvUnit × Fin horizon) ⊕ (ConvUnit × Fin horizon)

private abbrev DAIneqIdx (Line ConvUnit VresUnit : Type*) (horizon : ℕ) :=
  DALineIneqIdx Line horizon ⊕ DAVresIneqIdx VresUnit horizon ⊕
    DAConvBoundIneqIdx ConvUnit horizon ⊕ DAConvDynIneqIdx ConvUnit horizon

private lemma fromRows_transpose_mulVec_apply {m₁ m₂ n : Type*} [Fintype m₁] [Fintype m₂]
    (A₁ : Matrix m₁ n ℝ) (A₂ : Matrix m₂ n ℝ) (y : m₁ ⊕ m₂ → ℝ) :
    (Matrix.fromRows A₁ A₂)ᵀ *ᵥ y =
      A₁ᵀ *ᵥ (fun i ↦ y (.inl i)) + A₂ᵀ *ᵥ (fun i ↦ y (.inr i)) := by
  have hy : y = Sum.elim (fun i ↦ y (.inl i)) (fun i ↦ y (.inr i)) := by
    ext (i | i) <;> rfl
  nth_rw 1 [hy]
  exact LinearProgramming.fromRows_transpose_mulVec A₁ A₂ _ _

private lemma sumElim_dotProduct_apply {m₁ m₂ : Type*} [Fintype m₁] [Fintype m₂]
    (b₁ : m₁ → ℝ) (b₂ : m₂ → ℝ) (y : m₁ ⊕ m₂ → ℝ) :
    Sum.elim b₁ b₂ ⬝ᵥ y =
      b₁ ⬝ᵥ (fun i ↦ y (.inl i)) + b₂ ⬝ᵥ (fun i ↦ y (.inr i)) := by
  simp [dotProduct, Fintype.sum_sum_type]

private lemma sum_fin_prev_eq {horizon : ℕ} (v : Fin horizon → ℝ) (t : Fin horizon) :
    (∑ s : Fin horizon, if t.val = s.val + 1 then v s else 0) =
      if h : 0 < t.val then v ⟨t.val - 1, by omega⟩ else 0 := by
  split_ifs with h
  · let s₀ : Fin horizon := ⟨t.val - 1, by omega⟩
    have hEq : ∀ s : Fin horizon, (t.val = s.val + 1) ↔ s = s₀ := fun s ↦ by
      rw [Fin.ext_iff]
      dsimp only [s₀]
      omega
    simp_rw [hEq]
    simp [s₀]
  · refine Finset.sum_eq_zero fun s _ ↦ ?_
    split_ifs
    · omega
    · rfl

private lemma sum_fin_next_eq {horizon : ℕ} (y : Fin horizon → ℝ) (s : Fin horizon) :
    (∑ t : Fin horizon, if t.val = s.val + 1 then y t else 0) =
      nextValue (fun (_ : Unit) t ↦ y t) () s := by
  rw [nextValue_apply]
  split_ifs with h
  · let t₀ : Fin horizon := ⟨s.val + 1, h⟩
    have hEq : ∀ t : Fin horizon, (t.val = s.val + 1) ↔ t = t₀ := fun t ↦ by
      rw [Fin.ext_iff]
    simp_rw [hEq]
    simp [t₀]
  · refine Finset.sum_eq_zero fun t _ ↦ ?_
    split_ifs
    · omega
    · rfl

private lemma sum_prod_ite_mul {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (a₀ : α) (b₀ : β) (c : ℝ) (f : α → β → ℝ) :
    (∑ a : α, ∑ b : β, (if a = a₀ ∧ b = b₀ then c else 0) * f a b) = c * f a₀ b₀ := by
  have hIn : ∀ a : α, (∑ b : β, (if a = a₀ ∧ b = b₀ then c else 0) * f a b) =
      if a = a₀ then c * f a₀ b₀ else 0 := fun a ↦ by
    by_cases ha : a = a₀
    · subst ha; simp
    · simp [ha]
  simp_rw [hIn]
  simp

private lemma sum_prod_ite_mul_symm {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (a₀ : α) (b₀ : β) (c : ℝ) (f : α → β → ℝ) :
    (∑ a : α, ∑ b : β, (if a₀ = a ∧ b₀ = b then c else 0) * f a b) = c * f a₀ b₀ := by
  have hEq : ∀ a b, (a₀ = a ∧ b₀ = b) ↔ (a = a₀ ∧ b = b₀) := fun _ _ ↦ by
    rw [eq_comm, @eq_comm _ b₀]
  simp_rw [hEq]
  exact sum_prod_ite_mul a₀ b₀ c f

private lemma sum_prod_ite_next {α : Type*} [Fintype α] [DecidableEq α] {horizon : ℕ}
    (a₀ : α) (t : Fin horizon) (c : ℝ) (f : α → Fin horizon → ℝ) :
    (∑ a : α, ∑ s : Fin horizon, (if a = a₀ ∧ t.val = s.val + 1 then c else 0) * f a s) =
      if h : 0 < t.val then c * f a₀ ⟨t.val - 1, by omega⟩ else 0 := by
  have hIn : ∀ a : α,
      (∑ s : Fin horizon, (if a = a₀ ∧ t.val = s.val + 1 then c else 0) * f a s) =
        if a = a₀ then (if h : 0 < t.val then c * f a₀ ⟨t.val - 1, by omega⟩ else 0) else 0 :=
    fun a ↦ by
      by_cases ha : a = a₀
      · subst ha
        simp only [true_and, ↓reduceIte]
        have hMul : ∀ s : Fin horizon,
            (if t.val = s.val + 1 then c else 0) * f a s =
              if t.val = s.val + 1 then c * f a s else 0 := fun s ↦ by split_ifs <;> ring
        simp_rw [hMul]
        exact sum_fin_prev_eq (fun s ↦ c * f a s) t
      · simp [ha]
  simp_rw [hIn]
  simp

private lemma sum_prod_ite_next_symm {α : Type*} [Fintype α] [DecidableEq α] {horizon : ℕ}
    (a₀ : α) (s : Fin horizon) (c : ℝ) (f : α → Fin horizon → ℝ) :
    (∑ a : α, ∑ t : Fin horizon, (if a₀ = a ∧ t.val = s.val + 1 then c else 0) * f a t) =
      c * nextValue f a₀ s := by
  have hIn : ∀ a : α,
      (∑ t : Fin horizon, (if a₀ = a ∧ t.val = s.val + 1 then c else 0) * f a t) =
        if a₀ = a then c * nextValue f a₀ s else 0 := fun a ↦ by
      by_cases ha : a₀ = a
      · subst ha
        simp only [true_and, ↓reduceIte]
        have hMul : ∀ t : Fin horizon,
            (if t.val = s.val + 1 then c else 0) * f a₀ t =
              c * (if t.val = s.val + 1 then f a₀ t else 0) := fun t ↦ by split_ifs <;> ring
        simp_rw [hMul, ← Finset.mul_sum]
        rw [sum_fin_next_eq (fun t ↦ f a₀ t) s]
        rfl
      · simp [ha]
  simp_rw [hIn]
  simp

private lemma sum_prod_ite_bus {Bus α : Type*} [Fintype Bus] [DecidableEq Bus] {horizon : ℕ}
    (proj : α → Bus) (a : α) (s : Fin horizon) (f : Bus → Fin horizon → ℝ) :
    (∑ n : Bus, ∑ t : Fin horizon, (if s = t ∧ proj a = n then (1 : ℝ) else 0) * f n t) =
      f (proj a) s := by
  have hIn : ∀ n : Bus,
      (∑ t : Fin horizon, (if s = t ∧ proj a = n then (1 : ℝ) else 0) * f n t) =
        if proj a = n then f n s else 0 := fun n ↦ by
    by_cases hn : proj a = n
    · subst hn; simp [ite_mul]
    · simp [hn]
  simp_rw [hIn]
  simp

private lemma daVar_dotProduct {Bus ConvUnit VresUnit : Type*} {horizon : ℕ}
    [Fintype Bus] [Fintype ConvUnit] [Fintype VresUnit]
    (f g : DAVarIdx Bus ConvUnit VresUnit horizon → ℝ) :
    f ⬝ᵥ g =
      (∑ n : Bus, ∑ t : Fin horizon, f (.inl (n, t)) * g (.inl (n, t))) +
        (∑ i : ConvUnit, ∑ t : Fin horizon, f (.inr (.inl (i, t))) * g (.inr (.inl (i, t)))) +
        (∑ i : ConvUnit, ∑ t : Fin horizon,
          f (.inr (.inr (.inl (i, t)))) * g (.inr (.inr (.inl (i, t))))) +
        (∑ i : ConvUnit, ∑ t : Fin horizon,
          f (.inr (.inr (.inr (.inl (i, t))))) * g (.inr (.inr (.inr (.inl (i, t)))))) +
        (∑ k : VresUnit, ∑ t : Fin horizon,
          f (.inr (.inr (.inr (.inr (k, t))))) * g (.inr (.inr (.inr (.inr (k, t)))))) := by
  simp only [dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type]
  ring

private lemma daVar_ext {Bus ConvUnit VresUnit : Type*} {horizon : ℕ}
    {f g : DAVarIdx Bus ConvUnit VresUnit horizon → ℝ}
    (h1 : ∀ n t, f (.inl (n, t)) = g (.inl (n, t)))
    (h2 : ∀ i t, f (.inr (.inl (i, t))) = g (.inr (.inl (i, t))))
    (h3 : ∀ i t, f (.inr (.inr (.inl (i, t)))) = g (.inr (.inr (.inl (i, t)))))
    (h4 : ∀ i t, f (.inr (.inr (.inr (.inl (i, t))))) = g (.inr (.inr (.inr (.inl (i, t))))))
    (h5 : ∀ k t, f (.inr (.inr (.inr (.inr (k, t))))) = g (.inr (.inr (.inr (.inr (k, t)))))) :
    f = g := by
  ext x
  rcases x with ⟨n, t⟩ | ⟨i, t⟩ | ⟨i, t⟩ | ⟨i, t⟩ | ⟨k, t⟩
  · exact h1 n t
  · exact h2 i t
  · exact h3 i t
  · exact h4 i t
  · exact h5 k t

section MatrixDef

variable {Bus Line ConvUnit VresUnit Scenario : Type*} {horizon : ℕ}

private def packDAVars (x : DASchedule Bus ConvUnit VresUnit horizon) :
    DAVarIdx Bus ConvUnit VresUnit horizon → ℝ
  | .inl (n, t) => x.daAngle n t
  | .inr (.inl (i, t)) => x.genPower i t
  | .inr (.inr (.inl (i, t))) => x.daCommit i t
  | .inr (.inr (.inr (.inl (i, t)))) => x.daStartup i t
  | .inr (.inr (.inr (.inr (k, t)))) => x.vresPower k t

private def unpackDAVars (v : DAVarIdx Bus ConvUnit VresUnit horizon → ℝ) :
    DASchedule Bus ConvUnit VresUnit horizon where
  daAngle n t := v (.inl (n, t))
  daStartup i t := v (.inr (.inr (.inr (.inl (i, t)))))
  genPower i t := v (.inr (.inl (i, t)))
  vresPower k t := v (.inr (.inr (.inr (.inr (k, t)))))
  daCommit i t := v (.inr (.inr (.inl (i, t))))

@[simp] private lemma packDAVars_unpackDAVars (v : DAVarIdx Bus ConvUnit VresUnit horizon → ℝ) :
    packDAVars (unpackDAVars v) = v := by
  apply daVar_ext <;> intros <;> rfl

@[simp] private lemma unpackDAVars_packDAVars (x : DASchedule Bus ConvUnit VresUnit horizon) :
    unpackDAVars (packDAVars x) = x := by
  ext <;> rfl

private def unpackDADual (y_eq : DAEqIdx Bus horizon → ℝ)
    (y_ineq : DAIneqIdx Line ConvUnit VresUnit horizon → ℝ) :
    DADual Bus Line ConvUnit VresUnit horizon where
  balance n t := y_eq (n, t)
  lineLower e t := y_ineq (.inl (.inl (e, t)))
  lineUpper e t := y_ineq (.inl (.inr (e, t)))
  vresLower k t := y_ineq (.inr (.inl (.inl (k, t))))
  vresUpper k t := y_ineq (.inr (.inl (.inr (k, t))))
  genLower i t := y_ineq (.inr (.inr (.inl (.inl (i, t)))))
  genUpper i t := y_ineq (.inr (.inr (.inl (.inr (.inl (i, t))))))
  commitLower i t := y_ineq (.inr (.inr (.inl (.inr (.inr (.inl (i, t)))))))
  commitUpper i t := y_ineq (.inr (.inr (.inl (.inr (.inr (.inr (i, t)))))))
  startup1 i t := y_ineq (.inr (.inr (.inr (.inl (i, t)))))
  startup2 i t := y_ineq (.inr (.inr (.inr (.inr (.inl (i, t))))))
  rampDown i t := y_ineq (.inr (.inr (.inr (.inr (.inr (.inl (i, t)))))))
  rampUp i t := y_ineq (.inr (.inr (.inr (.inr (.inr (.inr (i, t)))))))

private noncomputable def daCostVec
    (P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon) :
    DAVarIdx Bus ConvUnit VresUnit horizon → ℝ
  | .inl _ => 0
  | .inr (.inl (i, _)) => P.genCost i
  | .inr (.inr (.inl (i, _))) => P.noLoadCost i
  | .inr (.inr (.inr (.inl _))) => 1
  | .inr (.inr (.inr (.inr _))) => 0

private lemma daCostVec_dotProduct [Fintype Bus] [Fintype ConvUnit] [Fintype VresUnit]
    (P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon)
    (x : DASchedule Bus ConvUnit VresUnit horizon) :
    daCostVec P ⬝ᵥ packDAVars x = daCost P x := by
  rw [daVar_dotProduct, daCost_apply]
  simp only [daCostVec, packDAVars, zero_mul, one_mul, Finset.sum_const_zero, zero_add, add_zero]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  ring

private noncomputable def daEqRhs
    (P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon) :
    DAEqIdx Bus horizon → ℝ
  | (n, t) => P.daLoad n t

private noncomputable def daEqMatrix [Fintype Line] [DecidableEq Bus]
    (P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon) :
    Matrix (DAEqIdx Bus horizon) (DAVarIdx Bus ConvUnit VresUnit horizon) ℝ
  | (n, t), .inl (m, s) =>
      if s = t then
        -(∑ e : Line,
          ((if P.fromBus e = n then (1 : ℝ) else 0) - (if P.toBus e = n then 1 else 0)) *
            ((if P.fromBus e = m then 1 else 0) - (if P.toBus e = m then 1 else 0)) /
            P.reactance e)
      else 0
  | (n, t), .inr (.inl (i, s)) => if s = t ∧ P.convBus i = n then 1 else 0
  | _, .inr (.inr (.inl _)) => 0
  | _, .inr (.inr (.inr (.inl _))) => 0
  | (n, t), .inr (.inr (.inr (.inr (k, s)))) => if s = t ∧ P.vresBus k = n then 1 else 0

private lemma daEqMatrix_mulVec [Fintype Bus] [Fintype Line] [Fintype ConvUnit] [Fintype VresUnit]
    [DecidableEq Bus]
    (P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon)
    (x : DASchedule Bus ConvUnit VresUnit horizon) (n : Bus) (t : Fin horizon) :
    (daEqMatrix P *ᵥ packDAVars x) (n, t) =
      (∑ i : ConvUnit, if P.convBus i = n then x.genPower i t else 0) +
        (∑ k : VresUnit, if P.vresBus k = n then x.vresPower k t else 0) -
        netOutflow P.toPowerGrid x.daAngle n t := by
  rw [Matrix.mulVec, daVar_dotProduct]
  have hAng :
      (∑ m : Bus, ∑ s : Fin horizon,
        daEqMatrix P (n, t) (.inl (m, s)) * packDAVars x (.inl (m, s))) =
      -netOutflow P.toPowerGrid x.daAngle n t := by
    have hInner : ∀ m : Bus,
        (∑ s : Fin horizon,
          daEqMatrix P (n, t) (.inl (m, s)) * packDAVars x (.inl (m, s))) =
        -((∑ e : Line,
          ((if P.fromBus e = n then (1 : ℝ) else 0) - (if P.toBus e = n then 1 else 0)) *
            ((if P.fromBus e = m then 1 else 0) - (if P.toBus e = m then 1 else 0)) /
            P.reactance e) * x.daAngle m t) := fun m ↦ by
      simp only [daEqMatrix, packDAVars, ite_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, neg_mul]
    simp_rw [hInner]
    rw [Finset.sum_neg_distrib]
    congr 1
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm, netOutflow_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    have hBus :
        (∑ m : Bus,
          ((if P.fromBus e = n then (1 : ℝ) else 0) - (if P.toBus e = n then 1 else 0)) *
            ((if P.fromBus e = m then 1 else 0) - (if P.toBus e = m then 1 else 0)) /
            P.reactance e * x.daAngle m t) =
        (((if P.fromBus e = n then (1 : ℝ) else 0) - (if P.toBus e = n then 1 else 0)) /
          P.reactance e) * (x.daAngle (P.fromBus e) t - x.daAngle (P.toBus e) t) := by
      have hTerm : ∀ m : Bus,
          ((if P.fromBus e = n then (1 : ℝ) else 0) - (if P.toBus e = n then 1 else 0)) *
            ((if P.fromBus e = m then 1 else 0) - (if P.toBus e = m then 1 else 0)) /
            P.reactance e * x.daAngle m t =
          (((if P.fromBus e = n then (1 : ℝ) else 0) - (if P.toBus e = n then 1 else 0)) /
            P.reactance e) *
            ((if P.fromBus e = m then x.daAngle m t else 0) -
              (if P.toBus e = m then x.daAngle m t else 0)) := fun m ↦ by
        split_ifs <;> ring
      simp only [hTerm, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte]
    rw [hBus, lineFlow_apply]
    split_ifs <;> ring
  have hConv :
      (∑ i : ConvUnit, ∑ s : Fin horizon,
        daEqMatrix P (n, t) (.inr (.inl (i, s))) * packDAVars x (.inr (.inl (i, s)))) =
      ∑ i : ConvUnit, if P.convBus i = n then x.genPower i t else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [daEqMatrix, packDAVars, ite_mul, one_mul, zero_mul]
    by_cases hcn : P.convBus i = n <;> simp [hcn]
  have hVres :
      (∑ k : VresUnit, ∑ s : Fin horizon,
        daEqMatrix P (n, t) (.inr (.inr (.inr (.inr (k, s))))) *
          packDAVars x (.inr (.inr (.inr (.inr (k, s)))))) =
      ∑ k : VresUnit, if P.vresBus k = n then x.vresPower k t else 0 := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [daEqMatrix, packDAVars, ite_mul, one_mul, zero_mul]
    by_cases hkn : P.vresBus k = n <;> simp [hkn]
  rw [hAng, hConv, hVres]
  simp only [daEqMatrix, zero_mul, Finset.sum_const_zero]
  ring

private noncomputable def daLineIneqRhs
    (P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon) :
    DALineIneqIdx Line horizon → ℝ
  | .inl (e, _) => -P.lineCap e
  | .inr (e, _) => -P.lineCap e

private noncomputable def daLineIneqMatrix [DecidableEq Bus]
    (P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon) :
    Matrix (DALineIneqIdx Line horizon) (DAVarIdx Bus ConvUnit VresUnit horizon) ℝ
  | .inl (e, t), .inl (m, s) =>
      if s = t then
        ((if P.fromBus e = m then (1 : ℝ) else 0) - (if P.toBus e = m then 1 else 0)) /
          P.reactance e
      else 0
  | .inr (e, t), .inl (m, s) =>
      if s = t then
        -(((if P.fromBus e = m then (1 : ℝ) else 0) - (if P.toBus e = m then 1 else 0)) /
          P.reactance e)
      else 0
  | _, .inr _ => 0

private lemma daLineIneqMatrix_mulVec_inl [Fintype Bus] [Fintype ConvUnit] [Fintype VresUnit]
    [DecidableEq Bus]
    (P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon)
    (x : DASchedule Bus ConvUnit VresUnit horizon) (e : Line) (t : Fin horizon) :
    (daLineIneqMatrix P *ᵥ packDAVars x) (.inl (e, t)) = lineFlow P.toPowerGrid x.daAngle e t := by
  rw [Matrix.mulVec, daVar_dotProduct]
  simp only [daLineIneqMatrix, packDAVars, zero_mul, Finset.sum_const_zero, add_zero]
  have hInner : ∀ m : Bus,
      (∑ s : Fin horizon,
        (if s = t then
          ((if P.fromBus e = m then (1 : ℝ) else 0) - (if P.toBus e = m then 1 else 0)) /
            P.reactance e
        else 0) * x.daAngle m s) =
      (((if P.fromBus e = m then x.daAngle m t else 0) -
        (if P.toBus e = m then x.daAngle m t else 0)) / P.reactance e) := fun m ↦ by
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    split_ifs <;> ring
  simp only [hInner, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, lineFlow_apply]

private lemma daLineIneqMatrix_mulVec_inr [Fintype Bus] [Fintype ConvUnit] [Fintype VresUnit]
    [DecidableEq Bus]
    (P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon)
    (x : DASchedule Bus ConvUnit VresUnit horizon) (e : Line) (t : Fin horizon) :
    (daLineIneqMatrix P *ᵥ packDAVars x) (.inr (e, t)) =
      -lineFlow P.toPowerGrid x.daAngle e t := by
  rw [Matrix.mulVec, daVar_dotProduct]
  simp only [daLineIneqMatrix, packDAVars, zero_mul, Finset.sum_const_zero, add_zero]
  have hInner : ∀ m : Bus,
      (∑ s : Fin horizon,
        (if s = t then
          -(((if P.fromBus e = m then (1 : ℝ) else 0) - (if P.toBus e = m then 1 else 0)) /
            P.reactance e)
        else 0) * x.daAngle m s) =
      -(((if P.fromBus e = m then x.daAngle m t else 0) -
        (if P.toBus e = m then x.daAngle m t else 0)) / P.reactance e) := fun m ↦ by
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    split_ifs <;> ring
  simp only [hInner, Finset.sum_neg_distrib, ← Finset.sum_div, Finset.sum_sub_distrib,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, lineFlow_apply]

private def daVresIneqRhs (W : VresUnit → Fin horizon → ℝ) :
    DAVresIneqIdx VresUnit horizon → ℝ
  | .inl _ => 0
  | .inr (k, t) => -W k t

private def daVresIneqMatrix [DecidableEq VresUnit] :
    Matrix (DAVresIneqIdx VresUnit horizon) (DAVarIdx Bus ConvUnit VresUnit horizon) ℝ
  | .inl (k, t), .inr (.inr (.inr (.inr (k', s)))) => if k' = k ∧ s = t then 1 else 0
  | .inr (k, t), .inr (.inr (.inr (.inr (k', s)))) => if k' = k ∧ s = t then -1 else 0
  | _, _ => 0

private lemma daVresIneqMatrix_mulVec_inl [Fintype Bus] [Fintype ConvUnit] [Fintype VresUnit]
    [DecidableEq VresUnit]
    (x : DASchedule Bus ConvUnit VresUnit horizon) (k : VresUnit) (t : Fin horizon) :
    (daVresIneqMatrix *ᵥ packDAVars x) (.inl (k, t)) = x.vresPower k t := by
  rw [Matrix.mulVec, daVar_dotProduct]
  simp only [daVresIneqMatrix, packDAVars, zero_mul, Finset.sum_const_zero, zero_add]
  rw [sum_prod_ite_mul k t 1 x.vresPower, one_mul]

private lemma daVresIneqMatrix_mulVec_inr [Fintype Bus] [Fintype ConvUnit] [Fintype VresUnit]
    [DecidableEq VresUnit]
    (x : DASchedule Bus ConvUnit VresUnit horizon) (k : VresUnit) (t : Fin horizon) :
    (daVresIneqMatrix *ᵥ packDAVars x) (.inr (k, t)) = -x.vresPower k t := by
  rw [Matrix.mulVec, daVar_dotProduct]
  simp only [daVresIneqMatrix, packDAVars, zero_mul, Finset.sum_const_zero, zero_add]
  rw [sum_prod_ite_mul k t (-1) x.vresPower]
  ring

private def daConvBoundIneqRhs : DAConvBoundIneqIdx ConvUnit horizon → ℝ
  | .inl _ => 0
  | .inr (.inl _) => 0
  | .inr (.inr (.inl _)) => 0
  | .inr (.inr (.inr _)) => -1

private noncomputable def daConvBoundIneqMatrix [DecidableEq ConvUnit]
    (P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon) :
    Matrix (DAConvBoundIneqIdx ConvUnit horizon) (DAVarIdx Bus ConvUnit VresUnit horizon) ℝ
  | .inl (i, t), .inr (.inl (i', s)) => if i' = i ∧ s = t then 1 else 0
  | .inl (i, t), .inr (.inr (.inl (i', s))) => if i' = i ∧ s = t then -P.minGen i else 0
  | .inr (.inl (i, t)), .inr (.inl (i', s)) => if i' = i ∧ s = t then -1 else 0
  | .inr (.inl (i, t)), .inr (.inr (.inl (i', s))) => if i' = i ∧ s = t then P.maxGen i else 0
  | .inr (.inr (.inl (i, t))), .inr (.inr (.inl (i', s))) => if i' = i ∧ s = t then 1 else 0
  | .inr (.inr (.inr (i, t))), .inr (.inr (.inl (i', s))) => if i' = i ∧ s = t then -1 else 0
  | _, _ => 0

private lemma daConvBoundIneqMatrix_mulVec [Fintype Bus] [Fintype ConvUnit] [Fintype VresUnit]
    [DecidableEq ConvUnit]
    (P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon)
    (x : DASchedule Bus ConvUnit VresUnit horizon) (i : ConvUnit) (t : Fin horizon) :
    (daConvBoundIneqMatrix P *ᵥ packDAVars x) (.inl (i, t)) =
        x.genPower i t - P.minGen i * x.daCommit i t ∧
      (daConvBoundIneqMatrix P *ᵥ packDAVars x) (.inr (.inl (i, t))) =
        -x.genPower i t + P.maxGen i * x.daCommit i t ∧
      (daConvBoundIneqMatrix P *ᵥ packDAVars x) (.inr (.inr (.inl (i, t)))) =
        x.daCommit i t ∧
      (daConvBoundIneqMatrix P *ᵥ packDAVars x) (.inr (.inr (.inr (i, t)))) =
        -x.daCommit i t := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Matrix.mulVec, daVar_dotProduct]
    simp only [daConvBoundIneqMatrix, packDAVars, zero_mul, Finset.sum_const_zero, zero_add,
      add_zero]
    rw [sum_prod_ite_mul i t 1 x.genPower, sum_prod_ite_mul i t (-P.minGen i) x.daCommit]
    ring
  · rw [Matrix.mulVec, daVar_dotProduct]
    simp only [daConvBoundIneqMatrix, packDAVars, zero_mul, Finset.sum_const_zero, zero_add,
      add_zero]
    rw [sum_prod_ite_mul i t (-1) x.genPower, sum_prod_ite_mul i t (P.maxGen i) x.daCommit]
    ring
  · rw [Matrix.mulVec, daVar_dotProduct]
    simp only [daConvBoundIneqMatrix, packDAVars, zero_mul, Finset.sum_const_zero, zero_add,
      add_zero]
    rw [sum_prod_ite_mul i t 1 x.daCommit, one_mul]
  · rw [Matrix.mulVec, daVar_dotProduct]
    simp only [daConvBoundIneqMatrix, packDAVars, zero_mul, Finset.sum_const_zero, zero_add,
      add_zero]
    rw [sum_prod_ite_mul i t (-1) x.daCommit]
    ring

private noncomputable def daConvDynIneqRhs
    (P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon) :
    DAConvDynIneqIdx ConvUnit horizon → ℝ
  | .inl (i, t) => if t.val = 0 then -P.startupCost i * P.initCommit i else 0
  | .inr (.inl _) => 0
  | .inr (.inr (.inl (i, t))) =>
      if t.val = 0 then P.initGen i - P.rampDown i * P.initCommit i else 0
  | .inr (.inr (.inr (i, t))) => if t.val = 0 then -P.initGen i else 0

private noncomputable def daConvDynIneqMatrix [DecidableEq ConvUnit]
    (P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon) :
    Matrix (DAConvDynIneqIdx ConvUnit horizon) (DAVarIdx Bus ConvUnit VresUnit horizon) ℝ
  | .inl (i, t), .inr (.inr (.inr (.inl (i', s)))) => if i' = i ∧ s = t then 1 else 0
  | .inl (i, t), .inr (.inr (.inl (i', s))) =>
      (if i' = i ∧ s = t then -P.startupCost i else 0) +
        (if i' = i ∧ t.val = s.val + 1 then P.startupCost i else 0)
  | .inr (.inl (i, t)), .inr (.inr (.inr (.inl (i', s)))) => if i' = i ∧ s = t then 1 else 0
  | .inr (.inr (.inl (i, t))), .inr (.inl (i', s)) =>
      (if i' = i ∧ s = t then 1 else 0) + (if i' = i ∧ t.val = s.val + 1 then -1 else 0)
  | .inr (.inr (.inl (i, t))), .inr (.inr (.inl (i', s))) =>
      if i' = i ∧ t.val = s.val + 1 then P.rampDown i else 0
  | .inr (.inr (.inr (i, t))), .inr (.inl (i', s)) =>
      (if i' = i ∧ s = t then -1 else 0) + (if i' = i ∧ t.val = s.val + 1 then 1 else 0)
  | .inr (.inr (.inr (i, t))), .inr (.inr (.inl (i', s))) =>
      if i' = i ∧ s = t then P.rampUp i else 0
  | _, _ => 0

private lemma daConvDynIneqMatrix_mulVec [Fintype Bus] [Fintype ConvUnit] [Fintype VresUnit]
    [DecidableEq ConvUnit]
    (P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon)
    (x : DASchedule Bus ConvUnit VresUnit horizon) (i : ConvUnit) (t : Fin horizon) :
    (daConvDynIneqMatrix P *ᵥ packDAVars x) (.inl (i, t)) -
        daConvDynIneqRhs P (.inl (i, t)) =
      x.daStartup i t -
        P.startupCost i * (x.daCommit i t - prevValue P.initCommit x.daCommit i t) ∧
    (daConvDynIneqMatrix P *ᵥ packDAVars x) (.inr (.inl (i, t))) -
        daConvDynIneqRhs P (.inr (.inl (i, t))) =
      x.daStartup i t ∧
    (daConvDynIneqMatrix P *ᵥ packDAVars x) (.inr (.inr (.inl (i, t)))) -
        daConvDynIneqRhs P (.inr (.inr (.inl (i, t)))) =
      (x.genPower i t - prevValue P.initGen x.genPower i t) +
        prevValue P.initCommit x.daCommit i t * P.rampDown i ∧
    (daConvDynIneqMatrix P *ᵥ packDAVars x) (.inr (.inr (.inr (i, t)))) -
        daConvDynIneqRhs P (.inr (.inr (.inr (i, t)))) =
      x.daCommit i t * P.rampUp i - (x.genPower i t - prevValue P.initGen x.genPower i t) := by
  have hPrevId : ∀ (init : ConvUnit → ℝ) (f : ConvUnit → Fin horizon → ℝ) (c : ℝ),
      (if h : 0 < t.val then c * f i ⟨t.val - 1, by omega⟩ else 0) +
        (if t.val = 0 then c * init i else 0) =
      c * prevValue init f i t := fun init f c ↦ by
    rw [prevValue_apply]
    split_ifs with h1 h2 h2
    · omega
    · ring
    · ring
    · omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Matrix.mulVec, daVar_dotProduct]
    simp only [daConvDynIneqMatrix, daConvDynIneqRhs, packDAVars, zero_mul, Finset.sum_const_zero,
      zero_add, add_zero, add_mul, Finset.sum_add_distrib]
    rw [sum_prod_ite_mul i t (-P.startupCost i) x.daCommit,
      sum_prod_ite_next i t (P.startupCost i) x.daCommit,
      sum_prod_ite_mul i t 1 x.daStartup]
    have hp := hPrevId P.initCommit x.daCommit (P.startupCost i)
    split_ifs at hp ⊢ <;> linarith
  · rw [Matrix.mulVec, daVar_dotProduct]
    simp only [daConvDynIneqMatrix, daConvDynIneqRhs, packDAVars, zero_mul, Finset.sum_const_zero,
      zero_add, add_zero]
    rw [sum_prod_ite_mul i t 1 x.daStartup]
    ring
  · rw [Matrix.mulVec, daVar_dotProduct]
    simp only [daConvDynIneqMatrix, daConvDynIneqRhs, packDAVars, zero_mul, Finset.sum_const_zero,
      zero_add, add_zero, add_mul, Finset.sum_add_distrib]
    rw [sum_prod_ite_mul i t 1 x.genPower, sum_prod_ite_next i t (-1) x.genPower,
      sum_prod_ite_next i t (P.rampDown i) x.daCommit]
    have hp1 := hPrevId P.initGen x.genPower 1
    have hp2 := hPrevId P.initCommit x.daCommit (P.rampDown i)
    split_ifs at hp1 hp2 ⊢ <;> linarith
  · rw [Matrix.mulVec, daVar_dotProduct]
    simp only [daConvDynIneqMatrix, daConvDynIneqRhs, packDAVars, zero_mul, Finset.sum_const_zero,
      zero_add, add_zero, add_mul, Finset.sum_add_distrib]
    rw [sum_prod_ite_mul i t (-1) x.genPower, sum_prod_ite_next i t 1 x.genPower,
      sum_prod_ite_mul i t (P.rampUp i) x.daCommit]
    have hp := hPrevId P.initGen x.genPower 1
    split_ifs at hp ⊢ <;> linarith

private noncomputable def daIneqRhs
    (P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon)
    (W : VresUnit → Fin horizon → ℝ) :
    DAIneqIdx Line ConvUnit VresUnit horizon → ℝ :=
  Sum.elim (daLineIneqRhs P)
    (Sum.elim (daVresIneqRhs W)
      (Sum.elim daConvBoundIneqRhs (daConvDynIneqRhs P)))

private noncomputable def daIneqMatrix
    [DecidableEq Bus] [DecidableEq ConvUnit] [DecidableEq VresUnit]
    (P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon) :
    Matrix (DAIneqIdx Line ConvUnit VresUnit horizon)
      (DAVarIdx Bus ConvUnit VresUnit horizon) ℝ :=
  Matrix.fromRows (daLineIneqMatrix P)
    (Matrix.fromRows (daVresIneqMatrix)
      (Matrix.fromRows (daConvBoundIneqMatrix P) (daConvDynIneqMatrix P)))

private lemma isDAFeasible_iff_mixedLP
    [Fintype Bus] [Fintype Line] [Fintype ConvUnit] [Fintype VresUnit]
    [DecidableEq Bus] [DecidableEq ConvUnit] [DecidableEq VresUnit]
    (P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon)
    (W : VresUnit → Fin horizon → ℝ)
    (x : DASchedule Bus ConvUnit VresUnit horizon) :
    IsDAFeasible P W x ↔
      LinearProgramming.IsMixedLPPrimalFeasible (daEqMatrix P) (daEqRhs P)
        (daIneqMatrix P) (daIneqRhs P W) (packDAVars x) := by
  rw [LinearProgramming.isMixedLPPrimalFeasible_iff, daIneqMatrix, daIneqRhs]
  simp only [Matrix.fromRows_mulVec, Sum.forall, Prod.forall, Sum.elim_inl, Sum.elim_inr]
  have hEq : (daEqMatrix P *ᵥ packDAVars x = daEqRhs P) ↔
      ∀ n t, (∑ i, if P.convBus i = n then x.genPower i t else 0) +
        (∑ k, if P.vresBus k = n then x.vresPower k t else 0) -
        P.daLoad n t - netOutflow P.toPowerGrid x.daAngle n t = 0 := by
    rw [funext_iff]
    refine ⟨fun h n t ↦ ?_, fun h ⟨n, t⟩ ↦ ?_⟩
    · have hnt := h (n, t)
      rw [daEqMatrix_mulVec] at hnt
      dsimp only [daEqRhs] at hnt
      linarith
    · rw [daEqMatrix_mulVec]
      dsimp only [daEqRhs]
      linarith [h n t]
  have hLine :
      ((∀ e t, daLineIneqRhs P (.inl (e, t)) ≤ (daLineIneqMatrix P *ᵥ packDAVars x) (.inl (e, t))) ∧
        (∀ e t, daLineIneqRhs P (.inr (e, t)) ≤
          (daLineIneqMatrix P *ᵥ packDAVars x) (.inr (e, t)))) ↔
      ∀ e t, -P.lineCap e ≤ lineFlow P.toPowerGrid x.daAngle e t ∧
        lineFlow P.toPowerGrid x.daAngle e t ≤ P.lineCap e := by
    simp only [daLineIneqRhs, daLineIneqMatrix_mulVec_inl, daLineIneqMatrix_mulVec_inr,
      neg_le_neg_iff, forall_and]
  have hVres :
      ((∀ k t, daVresIneqRhs W (.inl (k, t)) ≤ (daVresIneqMatrix *ᵥ packDAVars x) (.inl (k, t))) ∧
        (∀ k t, daVresIneqRhs W (.inr (k, t)) ≤
          (daVresIneqMatrix *ᵥ packDAVars x) (.inr (k, t)))) ↔
      ∀ k t, 0 ≤ x.vresPower k t ∧ x.vresPower k t ≤ W k t := by
    simp only [daVresIneqRhs, daVresIneqMatrix_mulVec_inl, daVresIneqMatrix_mulVec_inr,
      neg_le_neg_iff, forall_and]
  have hBound :
      ((∀ i t, daConvBoundIneqRhs (.inl (i, t)) ≤
          (daConvBoundIneqMatrix P *ᵥ packDAVars x) (.inl (i, t))) ∧
        (∀ i t, daConvBoundIneqRhs (.inr (.inl (i, t))) ≤
          (daConvBoundIneqMatrix P *ᵥ packDAVars x) (.inr (.inl (i, t)))) ∧
        (∀ i t, daConvBoundIneqRhs (.inr (.inr (.inl (i, t)))) ≤
          (daConvBoundIneqMatrix P *ᵥ packDAVars x) (.inr (.inr (.inl (i, t))))) ∧
        (∀ i t, daConvBoundIneqRhs (.inr (.inr (.inr (i, t)))) ≤
          (daConvBoundIneqMatrix P *ᵥ packDAVars x) (.inr (.inr (.inr (i, t)))))) ↔
      ((∀ i t, x.daCommit i t * P.minGen i ≤ x.genPower i t ∧
          x.genPower i t ≤ x.daCommit i t * P.maxGen i) ∧
        (∀ i t, 0 ≤ x.daCommit i t ∧ x.daCommit i t ≤ 1)) := by
    have hb1 : ∀ i t, daConvBoundIneqRhs (.inl (i, t)) ≤
        (daConvBoundIneqMatrix P *ᵥ packDAVars x) (.inl (i, t)) ↔
        x.daCommit i t * P.minGen i ≤ x.genPower i t := fun i t ↦ by
      have hm := (daConvBoundIneqMatrix_mulVec P x i t).1
      dsimp only [daConvBoundIneqRhs]
      constructor <;> intro h <;> linarith
    have hb2 : ∀ i t, daConvBoundIneqRhs (.inr (.inl (i, t))) ≤
        (daConvBoundIneqMatrix P *ᵥ packDAVars x) (.inr (.inl (i, t))) ↔
        x.genPower i t ≤ x.daCommit i t * P.maxGen i := fun i t ↦ by
      have hm := (daConvBoundIneqMatrix_mulVec P x i t).2.1
      dsimp only [daConvBoundIneqRhs]
      constructor <;> intro h <;> linarith
    have hb3 : ∀ i t, daConvBoundIneqRhs (.inr (.inr (.inl (i, t)))) ≤
        (daConvBoundIneqMatrix P *ᵥ packDAVars x) (.inr (.inr (.inl (i, t)))) ↔
        0 ≤ x.daCommit i t := fun i t ↦ by
      have hm := (daConvBoundIneqMatrix_mulVec P x i t).2.2.1
      dsimp only [daConvBoundIneqRhs]
      constructor <;> intro h <;> linarith
    have hb4 : ∀ i t, daConvBoundIneqRhs (.inr (.inr (.inr (i, t)))) ≤
        (daConvBoundIneqMatrix P *ᵥ packDAVars x) (.inr (.inr (.inr (i, t)))) ↔
        x.daCommit i t ≤ 1 := fun i t ↦ by
      have hm := (daConvBoundIneqMatrix_mulVec P x i t).2.2.2
      dsimp only [daConvBoundIneqRhs]
      constructor <;> intro h <;> linarith
    simp only [hb1, hb2, hb3, hb4, forall_and, and_assoc]
  have hDyn :
      ((∀ i t, daConvDynIneqRhs P (.inl (i, t)) ≤
          (daConvDynIneqMatrix P *ᵥ packDAVars x) (.inl (i, t))) ∧
        (∀ i t, daConvDynIneqRhs P (.inr (.inl (i, t))) ≤
          (daConvDynIneqMatrix P *ᵥ packDAVars x) (.inr (.inl (i, t)))) ∧
        (∀ i t, daConvDynIneqRhs P (.inr (.inr (.inl (i, t)))) ≤
          (daConvDynIneqMatrix P *ᵥ packDAVars x) (.inr (.inr (.inl (i, t))))) ∧
        (∀ i t, daConvDynIneqRhs P (.inr (.inr (.inr (i, t)))) ≤
          (daConvDynIneqMatrix P *ᵥ packDAVars x) (.inr (.inr (.inr (i, t)))))) ↔
      ((∀ i t, 0 ≤ x.daStartup i t) ∧
        (∀ i t, P.startupCost i * (x.daCommit i t - prevValue P.initCommit x.daCommit i t) ≤
          x.daStartup i t) ∧
        (∀ i t, -prevValue P.initCommit x.daCommit i t * P.rampDown i ≤
          x.genPower i t - prevValue P.initGen x.genPower i t) ∧
        (∀ i t, x.genPower i t - prevValue P.initGen x.genPower i t ≤
          x.daCommit i t * P.rampUp i)) := by
    have h1 : ∀ i t, (daConvDynIneqRhs P (.inl (i, t)) ≤
        (daConvDynIneqMatrix P *ᵥ packDAVars x) (.inl (i, t))) ↔
        P.startupCost i * (x.daCommit i t - prevValue P.initCommit x.daCommit i t) ≤
          x.daStartup i t := fun i t ↦ by
      have hd := (daConvDynIneqMatrix_mulVec P x i t).1
      constructor <;> intro h <;> linarith
    have h2 : ∀ i t, (daConvDynIneqRhs P (.inr (.inl (i, t))) ≤
        (daConvDynIneqMatrix P *ᵥ packDAVars x) (.inr (.inl (i, t)))) ↔
        0 ≤ x.daStartup i t := fun i t ↦ by
      have hd := (daConvDynIneqMatrix_mulVec P x i t).2.1
      constructor <;> intro h <;> linarith
    have h3 : ∀ i t, (daConvDynIneqRhs P (.inr (.inr (.inl (i, t)))) ≤
        (daConvDynIneqMatrix P *ᵥ packDAVars x) (.inr (.inr (.inl (i, t))))) ↔
        -prevValue P.initCommit x.daCommit i t * P.rampDown i ≤
          x.genPower i t - prevValue P.initGen x.genPower i t := fun i t ↦ by
      have hd := (daConvDynIneqMatrix_mulVec P x i t).2.2.1
      constructor <;> intro h <;> linarith
    have h4 : ∀ i t, (daConvDynIneqRhs P (.inr (.inr (.inr (i, t)))) ≤
        (daConvDynIneqMatrix P *ᵥ packDAVars x) (.inr (.inr (.inr (i, t))))) ↔
        x.genPower i t - prevValue P.initGen x.genPower i t ≤
          x.daCommit i t * P.rampUp i := fun i t ↦ by
      have hd := (daConvDynIneqMatrix_mulVec P x i t).2.2.2
      constructor <;> intro h <;> linarith
    simp only [h1, h2, h3, h4]
    exact ⟨fun ⟨a, b, c, d⟩ ↦ ⟨b, a, c, d⟩, fun ⟨b, a, c, d⟩ ↦ ⟨a, b, c, d⟩⟩
  rw [isDAFeasible_iff, hEq, hLine, hVres, hBound, hDyn]
  simp only [and_assoc]

private lemma isDAOptimal_iff_mixedLP
    [Fintype Bus] [Fintype Line] [Fintype ConvUnit] [Fintype VresUnit]
    [DecidableEq Bus] [DecidableEq ConvUnit] [DecidableEq VresUnit]
    (P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon)
    (W : VresUnit → Fin horizon → ℝ)
    (x : DASchedule Bus ConvUnit VresUnit horizon) :
    IsDAOptimal P W x ↔
      LinearProgramming.IsMixedLPPrimalOptimal (daEqMatrix P) (daEqRhs P)
        (daIneqMatrix P) (daIneqRhs P W) (daCostVec P) (packDAVars x) := by
  rw [isDAOptimal_iff, isMinOn_iff, LinearProgramming.isMixedLPPrimalOptimal_iff,
    isDAFeasible_iff_mixedLP]
  refine and_congr_right fun _ ↦ ⟨fun h v hv ↦ ?_, fun h x' hx' ↦ ?_⟩
  · have hx' : IsDAFeasible P W (unpackDAVars v) := by
      rw [isDAFeasible_iff_mixedLP, packDAVars_unpackDAVars]
      exact hv
    have hle := h (unpackDAVars v) hx'
    rwa [← daCostVec_dotProduct P x, ← daCostVec_dotProduct P (unpackDAVars v),
      packDAVars_unpackDAVars] at hle
  · have hle := h (packDAVars x') ((isDAFeasible_iff_mixedLP P W x').mp hx')
    rwa [daCostVec_dotProduct, daCostVec_dotProduct] at hle

private lemma daDual_dotProduct_eq_dualObj
    [Fintype Bus] [Fintype Line] [Fintype ConvUnit] [Fintype VresUnit]
    (P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon)
    (W : VresUnit → Fin horizon → ℝ)
    (y_eq : DAEqIdx Bus horizon → ℝ)
    (y_ineq : DAIneqIdx Line ConvUnit VresUnit horizon → ℝ) :
    daEqRhs P ⬝ᵥ y_eq + daIneqRhs P W ⬝ᵥ y_ineq =
      dualObj P W (unpackDADual y_eq y_ineq) := by
  rw [daIneqRhs, sumElim_dotProduct_apply, sumElim_dotProduct_apply, sumElim_dotProduct_apply]
  have hEq : daEqRhs P ⬝ᵥ y_eq =
      ∑ n : Bus, ∑ t : Fin horizon, (unpackDADual y_eq y_ineq).balance n t * P.daLoad n t := by
    simp only [dotProduct, Fintype.sum_prod_type, daEqRhs, unpackDADual]
    refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun t _ ↦ mul_comm _ _
  have hLine : daLineIneqRhs P ⬝ᵥ (fun i ↦ y_ineq (.inl i)) =
      -(∑ e : Line, ∑ t : Fin horizon,
        ((unpackDADual y_eq y_ineq).lineLower e t +
          (unpackDADual y_eq y_ineq).lineUpper e t) * P.lineCap e) := by
    simp only [dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, daLineIneqRhs,
      unpackDADual, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
    ring
  have hVres : daVresIneqRhs W ⬝ᵥ (fun i ↦ y_ineq (.inr (.inl i))) =
      -(∑ k : VresUnit, ∑ t : Fin horizon,
        (unpackDADual y_eq y_ineq).vresUpper k t * W k t) := by
    simp only [dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, daVresIneqRhs,
      unpackDADual, zero_mul, Finset.sum_const_zero, zero_add, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
    ring
  have hBound : daConvBoundIneqRhs ⬝ᵥ (fun i ↦ y_ineq (.inr (.inr (.inl i)))) =
      -(∑ i : ConvUnit, ∑ t : Fin horizon, (unpackDADual y_eq y_ineq).commitUpper i t) := by
    simp only [dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, daConvBoundIneqRhs,
      unpackDADual, zero_mul, Finset.sum_const_zero, zero_add, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
    ring
  have hDyn : daConvDynIneqRhs P ⬝ᵥ (fun i ↦ y_ineq (.inr (.inr (.inr i)))) =
      ∑ i : ConvUnit, ∑ t : Fin horizon,
        if t.val = 0 then
          ((unpackDADual y_eq y_ineq).rampDown i t - (unpackDADual y_eq y_ineq).rampUp i t) *
              P.initGen i -
            (P.startupCost i * (unpackDADual y_eq y_ineq).startup1 i t +
              P.rampDown i * (unpackDADual y_eq y_ineq).rampDown i t) * P.initCommit i
        else 0 := by
    simp only [dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, daConvDynIneqRhs,
      unpackDADual, zero_mul, Finset.sum_const_zero, zero_add, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
    split_ifs <;> ring
  rw [hEq, hLine, hVres, hBound, hDyn, dualObj_apply]
  ring

private lemma daDual_stationarity_of_mixedLP
    [Fintype Bus] [Fintype Line] [Fintype ConvUnit] [Fintype VresUnit]
    [DecidableEq Bus] [DecidableEq ConvUnit] [DecidableEq VresUnit]
    (P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon)
    (y_eq : DAEqIdx Bus horizon → ℝ)
    (y_ineq : DAIneqIdx Line ConvUnit VresUnit horizon → ℝ)
    (hStat : (daEqMatrix P)ᵀ *ᵥ y_eq + (daIneqMatrix P)ᵀ *ᵥ y_ineq = daCostVec P) :
    IsKKTStationary P (unpackDADual y_eq y_ineq) := by
  let lam := unpackDADual y_eq y_ineq
  have hy0 : ∀ n t, y_eq (n, t) = lam.balance n t := fun _ _ ↦ rfl
  have hy1 : ∀ e t, y_ineq (.inl (.inl (e, t))) = lam.lineLower e t := fun _ _ ↦ rfl
  have hy2 : ∀ e t, y_ineq (.inl (.inr (e, t))) = lam.lineUpper e t := fun _ _ ↦ rfl
  have hy3 : ∀ k t, y_ineq (.inr (.inl (.inl (k, t)))) = lam.vresLower k t := fun _ _ ↦ rfl
  have hy4 : ∀ k t, y_ineq (.inr (.inl (.inr (k, t)))) = lam.vresUpper k t := fun _ _ ↦ rfl
  have hy5 : ∀ i t, y_ineq (.inr (.inr (.inl (.inl (i, t))))) = lam.genLower i t := fun _ _ ↦ rfl
  have hy6 : ∀ i t, y_ineq (.inr (.inr (.inl (.inr (.inl (i, t)))))) = lam.genUpper i t :=
    fun _ _ ↦ rfl
  have hy7 : ∀ i t, y_ineq (.inr (.inr (.inl (.inr (.inr (.inl (i, t))))))) =
    lam.commitLower i t := fun _ _ ↦ rfl
  have hy8 : ∀ i t, y_ineq (.inr (.inr (.inl (.inr (.inr (.inr (i, t))))))) =
    lam.commitUpper i t := fun _ _ ↦ rfl
  have hy9 : ∀ i t, y_ineq (.inr (.inr (.inr (.inl (i, t))))) = lam.startup1 i t := fun _ _ ↦ rfl
  have hy10 : ∀ i t, y_ineq (.inr (.inr (.inr (.inr (.inl (i, t)))))) = lam.startup2 i t :=
    fun _ _ ↦ rfl
  have hy11 : ∀ i t, y_ineq (.inr (.inr (.inr (.inr (.inr (.inl (i, t))))))) =
    lam.rampDown i t := fun _ _ ↦ rfl
  have hy12 : ∀ i t, y_ineq (.inr (.inr (.inr (.inr (.inr (.inr (i, t))))))) =
    lam.rampUp i t := fun _ _ ↦ rfl
  have hDecomp : (daIneqMatrix P)ᵀ *ᵥ y_ineq =
      (daLineIneqMatrix P)ᵀ *ᵥ (fun r ↦ y_ineq (.inl r)) +
        (daVresIneqMatrix)ᵀ *ᵥ (fun r ↦ y_ineq (.inr (.inl r))) +
        (daConvBoundIneqMatrix P)ᵀ *ᵥ (fun r ↦ y_ineq (.inr (.inr (.inl r)))) +
        (daConvDynIneqMatrix P)ᵀ *ᵥ (fun r ↦ y_ineq (.inr (.inr (.inr r)))) := by
    rw [daIneqMatrix, fromRows_transpose_mulVec_apply, fromRows_transpose_mulVec_apply,
      fromRows_transpose_mulVec_apply]
    abel
  rw [hDecomp] at hStat
  refine ⟨fun i s ↦ ?_, fun i s ↦ ?_, fun i s ↦ ?_, fun k s ↦ ?_, fun m s ↦ ?_⟩
  · have hcol := congrFun hStat (.inr (.inl (i, s)))
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, daCostVec,
      Fintype.sum_sum_type, Fintype.sum_prod_type, daEqMatrix, daLineIneqMatrix,
      daVresIneqMatrix, daConvBoundIneqMatrix, daConvDynIneqMatrix, zero_mul,
      Finset.sum_const_zero, zero_add, add_zero, add_mul, Finset.sum_add_distrib] at hcol
    simp_rw [hy0, hy5, hy6, hy11, hy12] at hcol
    rw [sum_prod_ite_bus P.convBus i s lam.balance,
      sum_prod_ite_mul_symm i s 1 lam.genLower,
      sum_prod_ite_mul_symm i s (-1) lam.genUpper,
      sum_prod_ite_mul_symm i s 1 lam.rampDown,
      sum_prod_ite_next_symm i s (-1) lam.rampDown,
      sum_prod_ite_mul_symm i s (-1) lam.rampUp,
      sum_prod_ite_next_symm i s 1 lam.rampUp] at hcol
    dsimp only [lam, unpackDADual] at hcol ⊢
    linarith
  · have hcol := congrFun hStat (.inr (.inr (.inr (.inl (i, s)))))
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, daCostVec,
      Fintype.sum_sum_type, Fintype.sum_prod_type, daEqMatrix, daLineIneqMatrix,
      daVresIneqMatrix, daConvBoundIneqMatrix, daConvDynIneqMatrix, zero_mul,
      Finset.sum_const_zero, zero_add, add_zero] at hcol
    simp_rw [hy9, hy10] at hcol
    rw [sum_prod_ite_mul_symm i s 1 lam.startup1,
      sum_prod_ite_mul_symm i s 1 lam.startup2] at hcol
    dsimp only [lam, unpackDADual] at hcol ⊢
    linarith
  · have hcol := congrFun hStat (.inr (.inr (.inl (i, s))))
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, daCostVec,
      Fintype.sum_sum_type, Fintype.sum_prod_type, daEqMatrix, daLineIneqMatrix,
      daVresIneqMatrix, daConvBoundIneqMatrix, daConvDynIneqMatrix, zero_mul,
      Finset.sum_const_zero, zero_add, add_zero, add_mul, Finset.sum_add_distrib] at hcol
    simp_rw [hy5, hy6, hy7, hy8, hy9, hy11, hy12] at hcol
    have hS1a :
        (∑ i' : ConvUnit, ∑ t : Fin horizon,
          (if i = i' ∧ s = t then -P.startupCost i' else 0) * lam.startup1 i' t) =
        -P.startupCost i * lam.startup1 i s := by
      have hEq : ∀ i' t, (if i = i' ∧ s = t then -P.startupCost i' else 0) * lam.startup1 i' t =
          (if i = i' ∧ s = t then -P.startupCost i else 0) * lam.startup1 i' t := fun i' t ↦ by
        split_ifs with h
        · rw [h.1]
        · rfl
      simp_rw [hEq]
      exact sum_prod_ite_mul_symm i s (-P.startupCost i) lam.startup1
    have hS1b :
        (∑ i' : ConvUnit, ∑ t : Fin horizon,
          (if i = i' ∧ t.val = s.val + 1 then P.startupCost i' else 0) * lam.startup1 i' t) =
        P.startupCost i * nextValue lam.startup1 i s := by
      have hEq : ∀ i' t,
          (if i = i' ∧ t.val = s.val + 1 then P.startupCost i' else 0) * lam.startup1 i' t =
            (if i = i' ∧ t.val = s.val + 1 then P.startupCost i else 0) * lam.startup1 i' t :=
        fun i' t ↦ by
          split_ifs with h
          · rw [h.1]
          · rfl
      simp_rw [hEq]
      exact sum_prod_ite_next_symm i s (P.startupCost i) lam.startup1
    have hRd :
        (∑ i' : ConvUnit, ∑ t : Fin horizon,
          (if i = i' ∧ t.val = s.val + 1 then P.rampDown i' else 0) * lam.rampDown i' t) =
        P.rampDown i * nextValue lam.rampDown i s := by
      have hEq : ∀ i' t,
          (if i = i' ∧ t.val = s.val + 1 then P.rampDown i' else 0) * lam.rampDown i' t =
            (if i = i' ∧ t.val = s.val + 1 then P.rampDown i else 0) * lam.rampDown i' t :=
        fun i' t ↦ by
          split_ifs with h
          · rw [h.1]
          · rfl
      simp_rw [hEq]
      exact sum_prod_ite_next_symm i s (P.rampDown i) lam.rampDown
    have hGL :
        (∑ i' : ConvUnit, ∑ t : Fin horizon,
          (if i = i' ∧ s = t then -P.minGen i' else 0) * lam.genLower i' t) =
        -P.minGen i * lam.genLower i s := by
      have hEq : ∀ i' t, (if i = i' ∧ s = t then -P.minGen i' else 0) * lam.genLower i' t =
          (if i = i' ∧ s = t then -P.minGen i else 0) * lam.genLower i' t := fun i' t ↦ by
        split_ifs with h
        · rw [h.1]
        · rfl
      simp_rw [hEq]
      exact sum_prod_ite_mul_symm i s (-P.minGen i) lam.genLower
    have hGU :
        (∑ i' : ConvUnit, ∑ t : Fin horizon,
          (if i = i' ∧ s = t then P.maxGen i' else 0) * lam.genUpper i' t) =
        P.maxGen i * lam.genUpper i s := by
      have hEq : ∀ i' t, (if i = i' ∧ s = t then P.maxGen i' else 0) * lam.genUpper i' t =
          (if i = i' ∧ s = t then P.maxGen i else 0) * lam.genUpper i' t := fun i' t ↦ by
        split_ifs with h
        · rw [h.1]
        · rfl
      simp_rw [hEq]
      exact sum_prod_ite_mul_symm i s (P.maxGen i) lam.genUpper
    have hRu :
        (∑ i' : ConvUnit, ∑ t : Fin horizon,
          (if i = i' ∧ s = t then P.rampUp i' else 0) * lam.rampUp i' t) =
        P.rampUp i * lam.rampUp i s := by
      have hEq : ∀ i' t, (if i = i' ∧ s = t then P.rampUp i' else 0) * lam.rampUp i' t =
          (if i = i' ∧ s = t then P.rampUp i else 0) * lam.rampUp i' t := fun i' t ↦ by
        split_ifs with h
        · rw [h.1]
        · rfl
      simp_rw [hEq]
      exact sum_prod_ite_mul_symm i s (P.rampUp i) lam.rampUp
    rw [hGL, hGU, sum_prod_ite_mul_symm i s 1 lam.commitLower,
      sum_prod_ite_mul_symm i s (-1) lam.commitUpper, hS1a, hS1b, hRd, hRu] at hcol
    dsimp only [lam, unpackDADual] at hcol ⊢
    linarith
  · have hcol := congrFun hStat (.inr (.inr (.inr (.inr (k, s)))))
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, daCostVec,
      Fintype.sum_sum_type, Fintype.sum_prod_type, daEqMatrix, daLineIneqMatrix,
      daVresIneqMatrix, daConvBoundIneqMatrix, daConvDynIneqMatrix, zero_mul,
      Finset.sum_const_zero, zero_add, add_zero] at hcol
    simp_rw [hy0, hy3, hy4] at hcol
    rw [sum_prod_ite_bus P.vresBus k s lam.balance,
      sum_prod_ite_mul_symm k s 1 lam.vresLower,
      sum_prod_ite_mul_symm k s (-1) lam.vresUpper] at hcol
    dsimp only [lam, unpackDADual] at hcol ⊢
    linarith
  · have hcol := congrFun hStat (.inl (m, s))
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, daCostVec,
      Fintype.sum_sum_type, Fintype.sum_prod_type, daVresIneqMatrix, daConvBoundIneqMatrix,
      daConvDynIneqMatrix, zero_mul, Finset.sum_const_zero, add_zero] at hcol
    simp_rw [hy0, hy1, hy2] at hcol
    have hEqAng :
        (∑ n : Bus, ∑ t : Fin horizon,
          daEqMatrix P (n, t) (.inl (m, s)) * lam.balance n t) =
        -(∑ e : Line,
          (lam.balance (P.fromBus e) s - lam.balance (P.toBus e) s) *
            ((if P.fromBus e = m then (1 : ℝ) else 0) - (if P.toBus e = m then 1 else 0)) /
            P.reactance e) := by
      have hIn : ∀ n : Bus,
          (∑ t : Fin horizon, daEqMatrix P (n, t) (.inl (m, s)) * lam.balance n t) =
          -((∑ e : Line,
            ((if P.fromBus e = n then (1 : ℝ) else 0) - (if P.toBus e = n then 1 else 0)) *
              ((if P.fromBus e = m then 1 else 0) - (if P.toBus e = m then 1 else 0)) /
              P.reactance e) * lam.balance n s) := fun n ↦ by
        rw [Finset.sum_eq_single s]
        · simp [daEqMatrix, neg_mul]
        · intro t _ hts
          simp [daEqMatrix, Ne.symm hts]
        · intro hs
          exact absurd (Finset.mem_univ s) hs
      simp_rw [hIn]
      rw [Finset.sum_neg_distrib]
      congr 1
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      have hTerm : ∀ n : Bus,
          ((if P.fromBus e = n then (1 : ℝ) else 0) - (if P.toBus e = n then 1 else 0)) *
            ((if P.fromBus e = m then 1 else 0) - (if P.toBus e = m then 1 else 0)) /
            P.reactance e * lam.balance n s =
          (((if P.fromBus e = m then (1 : ℝ) else 0) - (if P.toBus e = m then 1 else 0)) /
            P.reactance e) *
            ((if P.fromBus e = n then lam.balance n s else 0) -
              (if P.toBus e = n then lam.balance n s else 0)) := fun n ↦ by
        split_ifs <;> ring
      simp only [hTerm, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte]
      ring
    have hL1 :
        (∑ e : Line, ∑ t : Fin horizon,
          daLineIneqMatrix P (.inl (e, t)) (.inl (m, s)) * lam.lineLower e t) =
        ∑ e : Line,
          lam.lineLower e s *
            ((if P.fromBus e = m then (1 : ℝ) else 0) - (if P.toBus e = m then 1 else 0)) /
            P.reactance e := by
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [Finset.sum_eq_single s]
      · simp only [daLineIneqMatrix, ↓reduceIte]
        ring
      · intro t _ hts
        simp [daLineIneqMatrix, Ne.symm hts]
      · intro hs
        exact absurd (Finset.mem_univ s) hs
    have hL2 :
        (∑ e : Line, ∑ t : Fin horizon,
          daLineIneqMatrix P (.inr (e, t)) (.inl (m, s)) * lam.lineUpper e t) =
        -(∑ e : Line,
          lam.lineUpper e s *
            ((if P.fromBus e = m then (1 : ℝ) else 0) - (if P.toBus e = m then 1 else 0)) /
            P.reactance e) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [Finset.sum_eq_single s]
      · simp only [daLineIneqMatrix, ↓reduceIte]
        ring
      · intro t _ hts
        simp [daLineIneqMatrix, Ne.symm hts]
      · intro hs
        exact absurd (Finset.mem_univ s) hs
    rw [hEqAng, hL1, hL2] at hcol
    have hSplit :
        (∑ e : Line, if P.fromBus e = m then
          (lam.balance (P.fromBus e) s - lam.balance (P.toBus e) s -
            lam.lineLower e s + lam.lineUpper e s) / P.reactance e else 0) -
        (∑ e : Line, if P.toBus e = m then
          (lam.balance (P.fromBus e) s - lam.balance (P.toBus e) s -
            lam.lineLower e s + lam.lineUpper e s) / P.reactance e else 0) =
        ∑ e : Line,
          (lam.balance (P.fromBus e) s - lam.balance (P.toBus e) s -
            lam.lineLower e s + lam.lineUpper e s) *
            ((if P.fromBus e = m then (1 : ℝ) else 0) - (if P.toBus e = m then 1 else 0)) /
            P.reactance e := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      split_ifs <;> ring
    rw [hSplit]
    have hCombine :
        (∑ e : Line,
          (lam.balance (P.fromBus e) s - lam.balance (P.toBus e) s -
            lam.lineLower e s + lam.lineUpper e s) *
            ((if P.fromBus e = m then (1 : ℝ) else 0) - (if P.toBus e = m then 1 else 0)) /
            P.reactance e) =
        -((-(∑ e : Line,
            (lam.balance (P.fromBus e) s - lam.balance (P.toBus e) s) *
              ((if P.fromBus e = m then (1 : ℝ) else 0) - (if P.toBus e = m then 1 else 0)) /
              P.reactance e)) +
          (∑ e : Line,
            lam.lineLower e s *
              ((if P.fromBus e = m then (1 : ℝ) else 0) - (if P.toBus e = m then 1 else 0)) /
              P.reactance e) -
          (∑ e : Line,
            lam.lineUpper e s *
              ((if P.fromBus e = m then (1 : ℝ) else 0) - (if P.toBus e = m then 1 else 0)) /
              P.reactance e)) := by
      simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      ring
    rw [hCombine]
    linarith

private lemma isDADualNonneg_unpackDADual
    (y_eq : DAEqIdx Bus horizon → ℝ)
    (y_ineq : DAIneqIdx Line ConvUnit VresUnit horizon → ℝ)
    (hNonneg : ∀ r, 0 ≤ y_ineq r) :
    IsDADualNonneg (unpackDADual y_eq y_ineq) :=
  ⟨fun e t ↦ hNonneg (.inl (.inl (e, t))),
    fun e t ↦ hNonneg (.inl (.inr (e, t))),
    fun k t ↦ hNonneg (.inr (.inl (.inl (k, t)))),
    fun k t ↦ hNonneg (.inr (.inl (.inr (k, t)))),
    fun i t ↦ hNonneg (.inr (.inr (.inl (.inl (i, t))))),
    fun i t ↦ hNonneg (.inr (.inr (.inl (.inr (.inl (i, t)))))),
    fun i t ↦ hNonneg (.inr (.inr (.inl (.inr (.inr (.inl (i, t))))))),
    fun i t ↦ hNonneg (.inr (.inr (.inl (.inr (.inr (.inr (i, t))))))),
    fun i t ↦ hNonneg (.inr (.inr (.inr (.inl (i, t))))),
    fun i t ↦ hNonneg (.inr (.inr (.inr (.inr (.inl (i, t)))))),
    fun i t ↦ hNonneg (.inr (.inr (.inr (.inr (.inr (.inl (i, t))))))),
    fun i t ↦ hNonneg (.inr (.inr (.inr (.inr (.inr (.inr (i, t)))))))⟩

end MatrixDef

/-- **Unconditional day-ahead LP strong duality (KKT dual attainment)**: for any market
parameters `P`, VRES offer `W`, and day-ahead optimal schedule `x`, there exists a nonnegative
dual vector `lam` satisfying KKT stationarity `IsKKTStationary P lam` and zero duality gap
`daCost P x = dualObj P W lam`. -/
theorem exists_da_kkt_strongDual_of_isDAOptimal
    {Bus Line ConvUnit VresUnit Scenario : Type*} {horizon : ℕ}
    [Fintype Bus] [Fintype Line] [Fintype ConvUnit] [Fintype VresUnit] [DecidableEq Bus]
    {P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon}
    {W : VresUnit → Fin horizon → ℝ}
    {x : DASchedule Bus ConvUnit VresUnit horizon}
    (hx : IsDAOptimal P W x) :
    ∃ lam : DADual Bus Line ConvUnit VresUnit horizon,
      IsDADualNonneg lam ∧ IsKKTStationary P lam ∧ daCost P x = dualObj P W lam := by
  classical
  have hxLP := (isDAOptimal_iff_mixedLP P W x).mp hx
  obtain ⟨y_eq, y_ineq, hy, hEq⟩ :=
    LinearProgramming.exists_isMixedLPDualFeasible_of_isMixedLPPrimalOptimal hxLP
  refine ⟨unpackDADual y_eq y_ineq, isDADualNonneg_unpackDADual y_eq y_ineq hy.nonneg,
    daDual_stationarity_of_mixedLP P y_eq y_ineq hy.transpose_mulVec_add_eq, ?_⟩
  rw [← daCostVec_dotProduct P x, ← hEq, daDual_dotProduct_eq_dualObj]

/-- **Zero-duality-gap optimality characterization for day-ahead clearing**: `x` is day-ahead
optimal if and only if `x` is primal feasible and there exists a nonnegative KKT-stationary dual
multiplier `lam` with `daCost P x = dualObj P W lam`. -/
theorem isDAOptimal_iff_exists_kkt_strongDual
    {Bus Line ConvUnit VresUnit Scenario : Type*} {horizon : ℕ}
    [Fintype Bus] [Fintype Line] [Fintype ConvUnit] [Fintype VresUnit] [DecidableEq Bus]
    {P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon}
    {W : VresUnit → Fin horizon → ℝ}
    {x : DASchedule Bus ConvUnit VresUnit horizon} :
    IsDAOptimal P W x ↔
      IsDAFeasible P W x ∧
        ∃ lam : DADual Bus Line ConvUnit VresUnit horizon,
          IsDADualNonneg lam ∧ IsKKTStationary P lam ∧ daCost P x = dualObj P W lam :=
  ⟨fun hx ↦ ⟨hx.feasible, exists_da_kkt_strongDual_of_isDAOptimal hx⟩,
    fun ⟨hx, _, hNonneg, hStat, hEq⟩ ↦ daStrongDuality_implies_optimal hx hNonneg hStat hEq⟩


/-- **KKT complementary-slackness characterization of day-ahead optimality**: `x` is day-ahead
optimal if and only if `x` is primal feasible and there exists a nonnegative KKT-stationary dual
multiplier `lam` satisfying complementary slackness `IsDAComplementarySlack P W x lam`. -/
theorem isDAOptimal_iff_exists_kkt_complementary
    {Bus Line ConvUnit VresUnit Scenario : Type*} {horizon : ℕ}
    [Finite Bus] [Fintype Line] [Fintype ConvUnit] [Fintype VresUnit] [DecidableEq Bus]
    {P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon}
    {W : VresUnit → Fin horizon → ℝ}
    {x : DASchedule Bus ConvUnit VresUnit horizon} :
    IsDAOptimal P W x ↔
      IsDAFeasible P W x ∧
        ∃ lam : DADual Bus Line ConvUnit VresUnit horizon,
          IsDADualNonneg lam ∧ IsKKTStationary P lam ∧ IsDAComplementarySlack P W x lam := by
  let : Fintype Bus := Fintype.ofFinite Bus
  rw [isDAOptimal_iff_exists_kkt_strongDual]
  refine and_congr_right fun hx ↦ exists_congr fun lam ↦ and_congr_right fun hNonneg ↦ ?_
  exact and_congr_right fun hStat ↦ daStrongDuality_iff_complementarySlack hx hNonneg hStat

/-- Every day-ahead optimal schedule admits a nonnegative KKT-stationary dual multiplier
satisfying complementary slackness. -/
theorem exists_da_kkt_complementary_of_isDAOptimal
    {Bus Line ConvUnit VresUnit Scenario : Type*} {horizon : ℕ}
    [Finite Bus] [Fintype Line] [Fintype ConvUnit] [Fintype VresUnit] [DecidableEq Bus]
    {P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon}
    {W : VresUnit → Fin horizon → ℝ}
    {x : DASchedule Bus ConvUnit VresUnit horizon}
    (hx : IsDAOptimal P W x) :
    ∃ lam : DADual Bus Line ConvUnit VresUnit horizon,
      IsDADualNonneg lam ∧ IsKKTStationary P lam ∧ IsDAComplementarySlack P W x lam :=
  (isDAOptimal_iff_exists_kkt_complementary.mp hx).2

end StrongDuality

end Papers.arxiv_2312_03868
