module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Belyak, Steven A. Gabriel, Nikolay
   Khabarov, Fabricio Oliveira, "Renewable Energy Expansion under Taxes and Subsidies: A
   Transmission Operator's Perspective", arXiv:2302.10562v5, https://arxiv.org/abs/2302.10562v5,
   DOI: https://doi.org/10.1016/j.jclepro.2024.141955. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_10562.LowerLevelKKT

import PaperLib.Optimization.NonlinearProgramming.QuadraticProgram
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quadratic Programming KKT Necessity for Lower-Level Market Equilibrium

Derives first-order KKT necessity (`exists_isLowerKKT_of_isLowerOptimal`) and exact KKT
equivalence (`isLowerOptimal_iff_exists_isLowerKKT`) for the lower-level stochastic multi-period
electricity market dispatch and capacity-expansion subproblem (`Sections 2.2` and `3`) of Belyak,
Gabriel, Khabarov, and Oliveira (`arXiv:2302.10562v5`), by embedding lower-level optimization into
convex quadratic programming over polyhedral inequality/equality constraints.

## Main declarations

- `exists_isLowerKKT_of_isLowerOptimal`: every lower-level optimum admits dual multipliers
  satisfying `IsLowerKKT`.
- `isLowerOptimal_iff_exists_isLowerKKT`: exact equivalence between lower-level optimality and the
  existence of lower-level KKT multipliers.

## Source correspondence

- `main.tex`: Section 2.2 (`\eqref{llm: objective}`) and Section 3
  (`\label{sec: mppdc}`, KKT reformulation of the lower-level convex quadratic program).

## Formalization notes

See `LowerLevelKKT.lean` for the Section 3 KKT condition repairs encoded in `IsLowerKKT`.
-/

@[expose] public section

namespace Papers.arxiv_2302_10562

open Matrix

section LowerLevelQP

variable {N S E R I : Type*} {nT : ℕ}

private lemma isQPEqIneqPrimalOpt_implies_kkt {ι κ₁ κ₂ : Type*} [Fintype ι] [Fintype κ₁]
    [Fintype κ₂] {H : Matrix ι ι ℝ} (hH : H.PosSemidef) (g : ι → ℝ) (A : Matrix κ₁ ι ℝ)
    (b : κ₁ → ℝ) (E : Matrix κ₂ ι ℝ) (d : κ₂ → ℝ) {p : ι → ℝ}
    (hopt : (Optimization.IsQPFeasible A b p ∧ E *ᵥ p = d) ∧ ∀ q,
      Optimization.IsQPFeasible A b q ∧ E *ᵥ q = d →
        Optimization.qpObj H g p ≤ Optimization.qpObj H g q) :
    ∃ (β : κ₁ → ℝ) (μ : κ₂ → ℝ), Optimization.IsQPFeasible A b p ∧ E *ᵥ p = d ∧ (∀ i, 0 ≤ β i) ∧
      (∀ i, β i * ((A *ᵥ p) i - b i) = 0) ∧ g + H *ᵥ p + Aᵀ *ᵥ β + Eᵀ *ᵥ μ = 0 := by
  let A' : Matrix (κ₁ ⊕ κ₂ ⊕ κ₂) ι ℝ := Matrix.of fun k j ↦ match k with
    | .inl i => A i j | .inr (.inl i) => E i j | .inr (.inr i) => -E i j
  let b' : κ₁ ⊕ κ₂ ⊕ κ₂ → ℝ := Sum.elim b (Sum.elim d (-d))
  have hfeas (q : ι → ℝ) :
      Optimization.IsQPFeasible A' b' q ↔ Optimization.IsQPFeasible A b q ∧ E *ᵥ q = d := by
    rw [Optimization.isQPFeasible_iff, Optimization.isQPFeasible_iff, Sum.forall, Sum.forall]
    have hneg (i : κ₂) : (A' *ᵥ q) (.inr (.inr i)) = -(E *ᵥ q) i := by
      simp [A', Matrix.mulVec, dotProduct, Finset.sum_neg_distrib]
    simp only [show ∀ i, (A' *ᵥ q) (.inl i) = (A *ᵥ q) i from fun _ ↦ rfl,
      show ∀ i, (A' *ᵥ q) (.inr (.inl i)) = (E *ᵥ q) i from fun _ ↦ rfl,
      hneg, b', Sum.elim_inl, Sum.elim_inr]
    exact ⟨fun ⟨hA, h1, h2⟩ ↦ ⟨hA, funext fun i ↦ le_antisymm (h1 i) (neg_le_neg_iff.mp (h2 i))⟩,
      fun ⟨hA, hE⟩ ↦ ⟨hA, fun i ↦ hE ▸ le_rfl, fun i ↦ hE ▸ le_rfl⟩⟩
  have htr (lam : κ₁ ⊕ κ₂ ⊕ κ₂ → ℝ) : A'ᵀ *ᵥ lam =
      Aᵀ *ᵥ (fun i ↦ lam (.inl i)) + Eᵀ *ᵥ (fun i ↦ lam (.inr (.inl i)) - lam (.inr (.inr i))) := by
    ext j; simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.add_apply,
      Fintype.sum_sum_type, A', Matrix.of_apply]
    refine congrArg (_ + ·) ?_; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hqpOpt : Optimization.IsQPPrimalOpt H g A' b' p := by
    rw [Optimization.isQPPrimalOpt_iff, hfeas]
    exact ⟨hopt.1, fun q hq ↦ hopt.2 q ((hfeas q).mp hq)⟩
  obtain ⟨lam, hkkt⟩ := Optimization.exists_isQPKKT_of_isQPPrimalOpt
    (by ext i j; simpa [Matrix.conjTranspose] using congr_fun (congr_fun hH.isHermitian.eq i) j)
    hqpOpt
  rw [Optimization.isQPKKT_iff] at hkkt
  rcases hkkt with ⟨hf, hnn, hcomp, hstat⟩
  refine ⟨fun i ↦ lam (.inl i), fun i ↦ lam (.inr (.inl i)) - lam (.inr (.inr i)),
    ((hfeas p).mp hf).1, ((hfeas p).mp hf).2, fun i ↦ hnn (.inl i),
    fun i ↦ hcomp (.inl i), by rw [htr, ← add_assoc] at hstat; exact hstat⟩

private abbrev LowerIneqA (N S E R I : Type*) (nT : ℕ) :=
  I ⊕ (S × Fin nT × N × I × R) ⊕ (S × Fin nT × N × I × E) ⊕
    (S × {t : Fin nT // 0 < t.val} × N × I × E) ⊕ (S × {t : Fin nT // 0 < t.val} × N × I × E)
private abbrev LowerIneqB (N S E R I : Type*) (nT : ℕ) :=
  (S × Fin nT × N × N) ⊕ (S × Fin nT × N × N) ⊕ (N × I × E) ⊕ (N × I × R) ⊕
    (S × Fin nT × N) ⊕ (S × Fin nT × N × I × E) ⊕ (S × Fin nT × N × I × R)
private abbrev LowerIneq (N S E R I : Type*) (nT : ℕ) :=
  LowerIneqA N S E R I nT ⊕ LowerIneqB N S E R I nT
private abbrev LowerEq (N S : Type*) [LE N] (nT : ℕ) :=
  (S × Fin nT × N) ⊕ (S × Fin nT × {q : N × N // q.2 ≤ q.1})

private def localVarEquiv : VarIdx N S E R I nT ≃
    ((S × Fin nT × N × I × E) ⊕ (S × Fin nT × N × I × R) ⊕ (S × Fin nT × N)) ⊕
      ((S × Fin nT × N × N) ⊕ (N × I × E) ⊕ (N × I × R)) where
  toFun
    | .convGen s t n i e => .inl (.inl (s, t, n, i, e))
    | .vreGen s t n i r => .inl (.inr (.inl (s, t, n, i, r)))
    | .demand s t n => .inl (.inr (.inr (s, t, n)))
    | .flow s t n m => .inr (.inl (s, t, n, m))
    | .convExp n i e => .inr (.inr (.inl (n, i, e)))
    | .vreExp n i r => .inr (.inr (.inr (n, i, r)))
  invFun
    | .inl (.inl (s, t, n, i, e)) => .convGen s t n i e
    | .inl (.inr (.inl (s, t, n, i, r))) => .vreGen s t n i r
    | .inl (.inr (.inr (s, t, n))) => .demand s t n
    | .inr (.inl (s, t, n, m)) => .flow s t n m
    | .inr (.inr (.inl (n, i, e))) => .convExp n i e
    | .inr (.inr (.inr (n, i, r))) => .vreExp n i r
  left_inv x := by cases x <;> rfl
  right_inv y := by rcases y with (p | p | p) | (p | p | p) <;> rfl

private lemma sum_varIdx [Fintype N] [Fintype S] [Fintype E] [Fintype R] [Fintype I]
    (f : VarIdx N S E R I nT → ℝ) :
    ∑ idx : VarIdx N S E R I nT, f idx =
      (∑ p : S × Fin nT × N × I × E, f (.convGen p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)) +
      (∑ p : S × Fin nT × N × I × R, f (.vreGen p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)) +
      (∑ p : S × Fin nT × N, f (.demand p.1 p.2.1 p.2.2)) +
      (∑ p : S × Fin nT × N × N, f (.flow p.1 p.2.1 p.2.2.1 p.2.2.2)) +
      (∑ p : N × I × E, f (.convExp p.1 p.2.1 p.2.2)) +
      (∑ p : N × I × R, f (.vreExp p.1 p.2.1 p.2.2)) := by
  rw [Fintype.sum_equiv localVarEquiv _ (fun y ↦ f (localVarEquiv.symm y))
    (fun x ↦ congrArg f (localVarEquiv.left_inv x).symm)]
  simp only [Fintype.sum_sum_type, localVarEquiv]; abel

private lemma ite_and_zero {P Q : Prop} [Decidable P] [Decidable Q] (x : ℝ) :
    (if P ∧ Q then x else 0) = if P then (if Q then x else 0) else 0 := by
  by_cases hP : P <;> simp [hP]
private lemma sum_ite_const_zero {α : Type*} [Fintype α] (P : Prop) [Decidable P]
    (f : α → ℝ) : (∑ a : α, if P then f a else 0) = if P then ∑ a : α, f a else 0 := by
  by_cases h : P <;> simp [h]
private lemma sum_swap3 {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (f : α → β → γ → ℝ) :
    (∑ a : α, ∑ b : β, ∑ c : γ, f a b c) = ∑ c : γ, ∑ b : β, ∑ a : α, f a b c := by
  calc (∑ a : α, ∑ b : β, ∑ c : γ, f a b c)
      = ∑ a : α, ∑ c : γ, ∑ b : β, f a b c := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ c : γ, ∑ a : α, ∑ b : β, f a b c := Finset.sum_comm
    _ = ∑ c : γ, ∑ b : β, ∑ a : α, f a b c := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

private lemma sum_posFin_eq_sum_ite (g : {k : Fin nT // 0 < k.val} → ℝ) :
    (∑ t : {k : Fin nT // 0 < k.val}, g t) =
      ∑ t : Fin nT, if ht : 0 < t.val then g ⟨t, ht⟩ else 0 := by
  have hsub : (∑ t ∈ Finset.univ.filter (fun t : Fin nT ↦ 0 < t.val),
      if ht : 0 < t.val then g ⟨t, ht⟩ else 0) =
      ∑ t : Fin nT, if ht : 0 < t.val then g ⟨t, ht⟩ else 0 :=
    Finset.sum_subset (Finset.filter_subset _ _) fun x _ hx ↦ by
      by_cases hpos : 0 < x.val
      · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ (x : Fin nT), hpos⟩) hx
      · simp [hpos]
  rw [← hsub]; exact Finset.sum_bij (fun t _ ↦ t.1)
    (fun t _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.2⟩) (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun b hb ↦ ⟨⟨b, (Finset.mem_filter.mp hb).2⟩, Finset.mem_univ _, rfl⟩)
    (fun t _ ↦ by simp [t.2])

private lemma sum_prod_22 {S' T' N' I' E' : Type*} [Fintype S'] [Fintype T'] [Fintype N']
    [Fintype I'] [Fintype E'] [DecidableEq N'] [DecidableEq I'] [DecidableEq E']
    (n : N') (i : I') (e : E') (g : S' × T' × N' × I' × E' → ℝ) :
    (∑ p : S' × T' × N' × I' × E',
      if (p.2.2.1, p.2.2.2.1, p.2.2.2.2) = (n, i, e) then g p else 0) =
      ∑ s : S', ∑ t : T', g (s, t, n, i, e) := by
  simp only [Fintype.sum_prod_type, Prod.mk.injEq, ite_and_zero, sum_ite_const_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private noncomputable def lowerDiag (params : MarketParams N S E R I nT) :
    VarIdx N S E R I nT → ℝ
  | .demand s t n => params.prob s * params.demandSlope s t n / params.hours t
  | _ => 0

private def lowerG (params : MarketParams N S E R I nT) : VarIdx N S E R I nT → ℝ
  | .convGen s _ n i e => params.prob s * (params.convOpCost n i e + params.carbonTax e)
  | .demand s t n => -(params.prob s * params.demandIntercept s t n)
  | .convExp n i e => params.convMaintCost n i e + params.convInvCost n i e
  | .vreExp n i r => params.vreMaintCost n i r + params.vreInvCost n i r
  | _ => 0

private def lowerConst [Fintype N] [Fintype E] [Fintype R] [Fintype I]
    (params : MarketParams N S E R I nT) : ℝ :=
  ∑ n : N, ∑ i : I, ((∑ r : R, params.vreMaintCost n i r * params.vreInitCap n i r) +
    ∑ e : E, params.convMaintCost n i e * params.convInitCap n i e)

private def lowerA [DecidableEq N] [DecidableEq S] [DecidableEq E] [DecidableEq R] [DecidableEq I]
    (params : MarketParams N S E R I nT) :
    Matrix (LowerIneq N S E R I nT) (VarIdx N S E R I nT) ℝ :=
  Matrix.of fun k j ↦ match k, j with
    | .inl (.inl i), .vreExp n i' r => if i = i' then params.vreInvCost n i r else 0
    | .inl (.inl i), .convExp n i' e => if i = i' then params.convInvCost n i e else 0
    | .inl (.inr (.inl p)), .vreGen s' t' n' i' r' => if p = (s', t', n', i', r') then 1 else 0
    | .inl (.inr (.inl (s, t, n, i, r))), .vreExp n' i' r' =>
        if (n, i, r) = (n', i', r') then -(params.hours t * params.vreAvail s t n r) else 0
    | .inl (.inr (.inr (.inl p))), .convGen s' t' n' i' e' =>
        if p = (s', t', n', i', e') then 1 else 0
    | .inl (.inr (.inr (.inl (_, t, n, i, e)))), .convExp n' i' e' =>
        if (n, i, e) = (n', i', e') then -params.hours t else 0
    | .inl (.inr (.inr (.inr (.inl (s, t, n, i, e))))), .convGen s' t' n' i' e' =>
        if (s, n, i, e) = (s', n', i', e') then
          (if t.1 = t' then 1 else 0) - (if t.1.val - 1 = t'.val then 1 else 0) else 0
    | .inl (.inr (.inr (.inr (.inl (_, t, n, i, e))))), .convExp n' i' e' =>
        if (n, i, e) = (n', i', e') then -(params.hours t.1 * params.rampUpRate n i e) else 0
    | .inl (.inr (.inr (.inr (.inr (s, t, n, i, e))))), .convGen s' t' n' i' e' =>
        if (s, n, i, e) = (s', n', i', e') then
          (if t.1.val - 1 = t'.val then 1 else 0) - (if t.1 = t' then 1 else 0) else 0
    | .inl (.inr (.inr (.inr (.inr (_, t, n, i, e))))), .convExp n' i' e' =>
        if (n, i, e) = (n', i', e') then -(params.hours t.1 * params.rampDownRate n i e) else 0
    | .inr (.inl p), .flow s' t' n' m' => if p = (s', t', n', m') then 1 else 0
    | .inr (.inr (.inl p)), .flow s' t' n' m' => if p = (s', t', n', m') then -1 else 0
    | .inr (.inr (.inr (.inl p))), .convExp n' i' e' => if p = (n', i', e') then -1 else 0
    | .inr (.inr (.inr (.inr (.inl p)))), .vreExp n' i' r' => if p = (n', i', r') then -1 else 0
    | .inr (.inr (.inr (.inr (.inr (.inl p))))), .demand s' t' n' =>
        if p = (s', t', n') then -1 else 0
    | .inr (.inr (.inr (.inr (.inr (.inr (.inl p)))))), .convGen s' t' n' i' e' =>
        if p = (s', t', n', i', e') then -1 else 0
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr p)))))), .vreGen s' t' n' i' r' =>
        if p = (s', t', n', i', r') then -1 else 0
    | _, _ => 0

private def lowerB (params : MarketParams N S E R I nT) (u : TransmPlan N) :
    LowerIneq N S E R I nT → ℝ
  | .inl (.inl i) => params.genBudget i
  | .inl (.inr (.inl (s, t, n, i, r))) =>
      params.hours t * params.vreAvail s t n r * params.vreInitCap n i r
  | .inl (.inr (.inr (.inl (_, t, n, i, e)))) => params.hours t * params.convInitCap n i e
  | .inl (.inr (.inr (.inr (.inl (_, t, n, i, e))))) =>
      params.hours t.1 * params.rampUpRate n i e * params.convInitCap n i e
  | .inl (.inr (.inr (.inr (.inr (_, t, n, i, e))))) =>
      params.hours t.1 * params.rampDownRate n i e * params.convInitCap n i e
  | .inr (.inl (_, t, n, m)) => params.hours t * lineTotalCap params u n m
  | .inr (.inr (.inl (_, t, n, m))) => params.hours t * lineTotalCap params u n m
  | _ => 0

private def lowerE [LinearOrder N] [DecidableEq S] :
    Matrix (LowerEq N S nT) (VarIdx N S E R I nT) ℝ :=
  Matrix.of fun k j ↦ match k, j with
    | .inl p, .demand s' t' n' => if p = (s', t', n') then 1 else 0
    | .inl p, .convGen s' t' n' _ _ => if p = (s', t', n') then -1 else 0
    | .inl p, .vreGen s' t' n' _ _ => if p = (s', t', n') then -1 else 0
    | .inl (s, t, n), .flow s' t' a b => if (s, t) = (s', t') then
        (if n = a ∧ a < b then 1 else 0) - (if n = b ∧ a < b then 1 else 0) else 0
    | .inr (s, t, q), .flow s' t' a b => if (s, t, q.1) = (s', t', (a, b)) then 1 else 0
    | _, _ => 0

private lemma qpObj_lowerH_eq [Fintype N] [Fintype S] [Fintype E] [Fintype R] [Fintype I]
    [DecidableEq (VarIdx N S E R I nT)] (params : MarketParams N S E R I nT)
    (vars : MarketVars N S E R I nT) :
    Optimization.qpObj (Matrix.diagonal (lowerDiag params)) (lowerG params)
        (marketVarsEquiv vars) + lowerConst params = -lowerWelfare params vars := by
  rw [Optimization.qpObj_def, dotProduct, dotProduct]
  simp only [Matrix.mulVec_diagonal, sum_varIdx, Fintype.sum_prod_type, marketVarsEquiv_convGen,
    marketVarsEquiv_vreGen, marketVarsEquiv_demand, marketVarsEquiv_flow, marketVarsEquiv_convExp,
    marketVarsEquiv_vreExp, lowerG, lowerDiag, lowerConst, zero_mul, mul_zero,
    Finset.sum_const_zero, add_zero, zero_add, lowerWelfare_def, demandSurplus_def,
    convGenOpCost_def, genCapCost_def]
  have h1 : ∑ s : S, ∑ t : Fin nT, ∑ n : N,
      -(params.prob s * params.demandIntercept s t n) * vars.demand s t n = -(∑ n : N, ∑ t : Fin nT,
        ∑ s : S, params.prob s * (params.demandIntercept s t n * vars.demand s t n)) := by
    rw [sum_swap3]; simp only [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by ring
  have h2 : (1 / 2 : ℝ) * ∑ s : S, ∑ t : Fin nT, ∑ n : N, vars.demand s t n *
      (params.prob s * params.demandSlope s t n / params.hours t * vars.demand s t n) =
      ∑ n : N, ∑ t : Fin nT, ∑ s : S, params.prob s *
        ((1 / 2 : ℝ) * params.demandSlope s t n * (vars.demand s t n ^ 2 / params.hours t)) := by
    simp only [Finset.mul_sum]; rw [sum_swap3]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by simp only [div_eq_mul_inv]; ring
  have h3 : ∑ s : S, ∑ t : Fin nT, ∑ n : N, ∑ i : I, ∑ e : E,
      params.prob s * (params.convOpCost n i e + params.carbonTax e) * vars.convGen s t n i e =
      ∑ n : N, ∑ t : Fin nT, ∑ s : S, params.prob s * ∑ i : I, ∑ e : E,
        (params.convOpCost n i e + params.carbonTax e) * vars.convGen s t n i e := by
    rw [sum_swap3 (fun s t n ↦ ∑ i : I, ∑ e : E,
      params.prob s * (params.convOpCost n i e + params.carbonTax e) * vars.convGen s t n i e)]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by simp only [Finset.mul_sum, mul_assoc]
  have h4 : ∑ n : N, ∑ i : I, ∑ e : E, (params.convMaintCost n i e + params.convInvCost n i e) *
      vars.convExp n i e + ∑ n : N, ∑ i : I, ∑ r : R,
      (params.vreMaintCost n i r + params.vreInvCost n i r) * vars.vreExp n i r +
      ∑ n : N, ∑ i : I, ((∑ r : R, params.vreMaintCost n i r * params.vreInitCap n i r) +
        ∑ e : E, params.convMaintCost n i e * params.convInitCap n i e) =
      ∑ n : N, ∑ i : I, ((∑ r : R, (params.vreMaintCost n i r * (params.vreInitCap n i r +
        vars.vreExp n i r) + params.vreInvCost n i r * vars.vreExp n i r)) +
        ∑ e : E, (params.convMaintCost n i e * (params.convInitCap n i e + vars.convExp n i e) +
          params.convInvCost n i e * vars.convExp n i e)) := by
    have ha (n : N) (i : I) :
        (∑ e : E, (params.convMaintCost n i e + params.convInvCost n i e) * vars.convExp n i e) +
        (∑ e : E, params.convMaintCost n i e * params.convInitCap n i e) =
        ∑ e : E, (params.convMaintCost n i e * (params.convInitCap n i e + vars.convExp n i e) +
          params.convInvCost n i e * vars.convExp n i e) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hb (n : N) (i : I) :
        (∑ r : R, (params.vreMaintCost n i r + params.vreInvCost n i r) * vars.vreExp n i r) +
        (∑ r : R, params.vreMaintCost n i r * params.vreInitCap n i r) =
        ∑ r : R, (params.vreMaintCost n i r * (params.vreInitCap n i r + vars.vreExp n i r) +
          params.vreInvCost n i r * vars.vreExp n i r) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    linarith [ha n i, hb n i]
  simp only [mul_sub]; simp only [Finset.sum_sub_distrib]; linarith [h1, h2, h3, h4]

private lemma sum_ramp_primal [Fintype S] [Fintype N] [Fintype I] [Fintype E] [DecidableEq S]
    [DecidableEq N] [DecidableEq I] [DecidableEq E] (g : S → Fin nT → N → I → E → ℝ) (s : S)
    (t : {k : Fin nT // 0 < k.val}) (n : N) (i : I) (e : E) :
    ∑ p : S × Fin nT × N × I × E, (if (s, n, i, e) = (p.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2) then
      (if t.1 = p.2.1 then (1 : ℝ) else 0) - if t.1.val - 1 = p.2.1.val then 1 else 0 else 0) *
        g p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 =
      g s t.1 n i e - g s ⟨t.1.val - 1, (Nat.sub_lt t.2 zero_lt_one).trans t.1.isLt⟩ n i e := by
  simp only [Fintype.sum_prod_type]; rw [Finset.sum_comm]
  have hc : ∑ t' : Fin nT, ∑ a : S, ∑ b : N, ∑ c : I, ∑ d : E,
      (if (s, n, i, e) = (a, b, c, d) then
        (if t.1 = t' then (1 : ℝ) else 0) - if t.1.val - 1 = t'.val then 1 else 0 else 0) *
        g a t' b c d = ∑ t' : Fin nT, ((if t.1 = t' then (1 : ℝ) else 0) -
        if t.1.val - 1 = t'.val then 1 else 0) * g s t' n i e :=
    Finset.sum_congr rfl fun _ _ ↦ by
      simp only [Prod.mk.injEq, ite_mul, zero_mul, ite_and_zero, sum_ite_const_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [show (∑ t' : Fin nT, ∑ a : S, ∑ b : N, ∑ c : I, ∑ d : E, _) = _ from hc]
  simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]
  refine congrArg (g s t.1 n i e - ·) ?_
  rw [Finset.sum_eq_single ⟨t.1.val - 1, (Nat.sub_lt t.2 zero_lt_one).trans t.1.isLt⟩]
  · simp
  · intro b _ hb; simp [show t.1.val - 1 ≠ b.val from fun h ↦ hb (Fin.ext h.symm)]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma lowerA_mulVec_apply [Fintype N] [DecidableEq N] [Fintype S] [Fintype E]
    [Fintype R] [Fintype I] [DecidableEq S] [DecidableEq E] [DecidableEq R] [DecidableEq I]
    (params : MarketParams N S E R I nT) (vars : MarketVars N S E R I nT)
    (k : LowerIneq N S E R I nT) :
    (lowerA params *ᵥ marketVarsEquiv vars) k = match k with
      | .inl (.inl i) => (∑ n : N, ∑ r : R, params.vreInvCost n i r * vars.vreExp n i r) +
          ∑ n : N, ∑ e : E, params.convInvCost n i e * vars.convExp n i e
      | .inl (.inr (.inl (s, t, n, i, r))) =>
          vars.vreGen s t n i r - params.hours t * params.vreAvail s t n r * vars.vreExp n i r
      | .inl (.inr (.inr (.inl (s, t, n, i, e)))) =>
          vars.convGen s t n i e - params.hours t * vars.convExp n i e
      | .inl (.inr (.inr (.inr (.inl (s, t, n, i, e))))) => vars.convGen s t.1 n i e -
          vars.convGen s ⟨t.1.val - 1, (Nat.sub_lt t.2 zero_lt_one).trans t.1.isLt⟩ n i e -
          params.hours t.1 * params.rampUpRate n i e * vars.convExp n i e
      | .inl (.inr (.inr (.inr (.inr (s, t, n, i, e))))) =>
          vars.convGen s ⟨t.1.val - 1, (Nat.sub_lt t.2 zero_lt_one).trans t.1.isLt⟩ n i e -
          vars.convGen s t.1 n i e -
          params.hours t.1 * params.rampDownRate n i e * vars.convExp n i e
      | .inr (.inl (s, t, n, m)) => vars.flow s t n m
      | .inr (.inr (.inl (s, t, n, m))) => -vars.flow s t n m
      | .inr (.inr (.inr (.inl (n, i, e)))) => -vars.convExp n i e
      | .inr (.inr (.inr (.inr (.inl (n, i, r))))) => -vars.vreExp n i r
      | .inr (.inr (.inr (.inr (.inr (.inl (s, t, n)))))) => -vars.demand s t n
      | .inr (.inr (.inr (.inr (.inr (.inr (.inl (s, t, n, i, e))))))) =>
          -vars.convGen s t n i e
      | .inr (.inr (.inr (.inr (.inr (.inr (.inr (s, t, n, i, r))))))) =>
          -vars.vreGen s t n i r := by
  rw [Matrix.mulVec, dotProduct, sum_varIdx]
  rcases k with (i | ⟨s, t, n, i, r⟩ | ⟨s, t, n, i, e⟩ | ⟨s, t, n, i, e⟩ | ⟨s, t, n, i, e⟩) |
      (⟨s, t, n, m⟩ | ⟨s, t, n, m⟩ | ⟨n, i, e⟩ | ⟨n, i, r⟩ | ⟨s, t, n⟩ |
        ⟨s, t, n, i, e⟩ | ⟨s, t, n, i, r⟩)
  · simp only [lowerA, Matrix.of_apply, zero_mul, Finset.sum_const_zero, add_zero, zero_add,
      marketVarsEquiv_convExp, marketVarsEquiv_vreExp, Fintype.sum_prod_type, ite_mul]
    have ha : ∑ x : N, ∑ x_1 : I, ∑ x_2 : E, (if i = x_1 then
        params.convInvCost x i x_2 * vars.convExp x x_1 x_2 else 0) =
        ∑ n : N, ∑ e : E, params.convInvCost n i e * vars.convExp n i e :=
      Finset.sum_congr rfl fun n _ ↦ by rw [Finset.sum_comm]; simp
    have hb : ∑ x : N, ∑ x_1 : I, ∑ x_2 : R, (if i = x_1 then
        params.vreInvCost x i x_2 * vars.vreExp x x_1 x_2 else 0) =
        ∑ n : N, ∑ r : R, params.vreInvCost n i r * vars.vreExp n i r :=
      Finset.sum_congr rfl fun n _ ↦ by rw [Finset.sum_comm]; simp
    rw [ha, hb, add_comm]
  · simp only [lowerA, Matrix.of_apply, zero_mul, Finset.sum_const_zero, add_zero, zero_add,
      marketVarsEquiv_vreGen, marketVarsEquiv_vreExp, Fintype.sum_prod_type, Prod.mk.injEq,
      ite_mul, one_mul, ite_and_zero, sum_ite_const_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte]; ring
  · simp only [lowerA, Matrix.of_apply, zero_mul, Finset.sum_const_zero, add_zero,
      marketVarsEquiv_convGen, marketVarsEquiv_convExp, Fintype.sum_prod_type, Prod.mk.injEq,
      ite_mul, one_mul, ite_and_zero, sum_ite_const_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte]; ring
  · simp only [lowerA, Matrix.of_apply, zero_mul, Finset.sum_const_zero, add_zero,
      marketVarsEquiv_convGen, marketVarsEquiv_convExp]; rw [sum_ramp_primal vars.convGen s t n i e]
    simp only [Fintype.sum_prod_type, Prod.mk.injEq, ite_mul, zero_mul, ite_and_zero,
      sum_ite_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]; ring
  · simp only [lowerA, Matrix.of_apply, zero_mul, Finset.sum_const_zero, add_zero,
      marketVarsEquiv_convGen, marketVarsEquiv_convExp]
    have hneg : ∑ p : S × Fin nT × N × I × E,
        (if (s, n, i, e) = (p.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2) then
          (if t.1.val - 1 = p.2.1.val then (1 : ℝ) else 0) - if t.1 = p.2.1 then 1 else 0
        else 0) * vars.convGen p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 =
        -(∑ p : S × Fin nT × N × I × E,
          (if (s, n, i, e) = (p.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2) then
            (if t.1 = p.2.1 then (1 : ℝ) else 0) - if t.1.val - 1 = p.2.1.val then 1 else 0
          else 0) * vars.convGen p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
    rw [hneg, sum_ramp_primal vars.convGen s t n i e]
    simp only [Fintype.sum_prod_type, Prod.mk.injEq, ite_mul, zero_mul, ite_and_zero,
      sum_ite_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]; ring
  all_goals simp [lowerA, Matrix.of_apply, Prod.mk.eta, ite_mul, Finset.sum_ite_eq]

private lemma lowerE_mulVec_apply [Fintype N] [LinearOrder N] [Fintype S] [Fintype E]
    [Fintype R] [Fintype I] [DecidableEq S] (vars : MarketVars N S E R I nT)
    (k : LowerEq N S nT) :
    (lowerE *ᵥ marketVarsEquiv vars) k = match k with
      | .inl (s, t, n) => vars.demand s t n -
          ∑ i : I, ((∑ e : E, vars.convGen s t n i e) + ∑ r : R, vars.vreGen s t n i r) +
          netOutflow (vars.flow s t) n
      | .inr (s, t, q) => vars.flow s t q.1.1 q.1.2 := by
  rw [Matrix.mulVec, dotProduct, sum_varIdx]
  rcases k with ⟨s, t, n⟩ | ⟨s, t, ⟨⟨q1, q2⟩, hq⟩⟩
  · simp only [lowerE, Matrix.of_apply, zero_mul, Finset.sum_const_zero, add_zero,
      marketVarsEquiv_convGen, marketVarsEquiv_vreGen, marketVarsEquiv_demand,
      marketVarsEquiv_flow, Fintype.sum_prod_type, Prod.mk.injEq, ite_mul, one_mul, ite_and_zero,
      sum_ite_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hfl : ∑ x : N, ∑ y : N, ((if n = x then if x < y then (1 : ℝ) else 0 else 0) -
        if n = y then if x < y then 1 else 0 else 0) * vars.flow s t x y =
        netOutflow (vars.flow s t) n := by
      simp only [netOutflow_eq_ite, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul]
      refine congrArg₂ (· - ·) ?_ ?_
      · rw [Finset.sum_comm]; simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      · simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [hfl]; simp only [neg_mul, one_mul, Finset.sum_neg_distrib, Finset.sum_add_distrib]; ring
  · simp only [lowerE, Matrix.of_apply, zero_mul, Finset.sum_const_zero, add_zero, zero_add,
      marketVarsEquiv_flow, Fintype.sum_prod_type, Prod.mk.injEq, ite_mul, one_mul, ite_and_zero,
      sum_ite_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private lemma sum_ramp_dual [Fintype S] [Fintype N] [Fintype I] [Fintype E] [DecidableEq S]
    [DecidableEq N] [DecidableEq I] [DecidableEq E]
    (f : S × {k : Fin nT // 0 < k.val} × N × I × E → ℝ) (s : S) (t : Fin nT) (n : N) (i : I)
    (e : E) :
    (∑ p : S × {k : Fin nT // 0 < k.val} × N × I × E,
        if (p.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2) = (s, n, i, e) then
          ((if p.2.1.1 = t then (1 : ℝ) else 0) -
            if p.2.1.1.val - 1 = t.val then 1 else 0) * f p else 0) =
      (if ht : 0 < t.val then f (s, ⟨t, ht⟩, n, i, e) else 0) - if ht1 : t.val + 1 < nT then
        f (s, ⟨⟨t.val + 1, ht1⟩, Nat.succ_pos _⟩, n, i, e) else 0 := by
  simp only [Fintype.sum_prod_type]; rw [Finset.sum_comm]
  have hc : (∑ k : {k : Fin nT // 0 < k.val}, ∑ a : S, ∑ b : N, ∑ c : I, ∑ d : E,
      if (a, b, c, d) = (s, n, i, e) then
        ((if k.1 = t then (1 : ℝ) else 0) - if k.1.val - 1 = t.val then 1 else 0) *
          f (a, k, b, c, d) else 0) =
      ∑ k : {k : Fin nT // 0 < k.val}, ((if k.1 = t then (1 : ℝ) else 0) -
        if k.1.val - 1 = t.val then 1 else 0) * f (s, k, n, i, e) :=
    Finset.sum_congr rfl fun _ _ ↦ by
      simp only [Prod.mk.injEq, ite_and_zero, sum_ite_const_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
  rw [hc]
  simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul]
  refine congrArg₂ (· - ·) ?_ ?_
  · by_cases ht : 0 < t.val
    · simp only [ht, ↓reduceDIte]; rw [Finset.sum_eq_single ⟨t, ht⟩]
      · simp
      · intro b _ hb; simp [show b.1 ≠ t from fun h ↦ hb (Subtype.ext h)]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [ht, ↓reduceDIte]; exact Finset.sum_eq_zero fun k _ ↦ by
        by_cases hk : k.1 = t
        · exact absurd (hk ▸ k.2) ht
        · simp [hk]
  · by_cases ht1 : t.val + 1 < nT
    · simp only [ht1, ↓reduceDIte]
      rw [Finset.sum_eq_single ⟨⟨t.val + 1, ht1⟩, Nat.succ_pos _⟩]
      · simp
      · intro b _ hb
        have hne : b.1.val - 1 ≠ t.val :=
          fun h ↦ hb (Subtype.ext (Fin.ext (by dsimp; have := b.2; omega)))
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [ht1, ↓reduceDIte]; exact Finset.sum_eq_zero fun k _ ↦ by
        by_cases hk : k.1.val - 1 = t.val
        · have hpos : 0 < k.1.val := k.2; have hlt : k.1.val < nT := k.1.isLt; omega
        · simp [hk]

private lemma lowerA_transpose_mulVec [Fintype N] [DecidableEq N] [Fintype S] [Fintype E]
    [Fintype R] [Fintype I] [DecidableEq S] [DecidableEq E] [DecidableEq R] [DecidableEq I]
    (params : MarketParams N S E R I nT) (β : LowerIneq N S E R I nT → ℝ)
    (j : VarIdx N S E R I nT) :
    ((lowerA params)ᵀ *ᵥ β) j = match j with
      | .convGen s t n i e => β (.inl (.inr (.inr (.inl (s, t, n, i, e))))) +
          (if ht : 0 < t.val then
            β (.inl (.inr (.inr (.inr (.inl (s, ⟨t, ht⟩, n, i, e)))))) -
              β (.inl (.inr (.inr (.inr (.inr (s, ⟨t, ht⟩, n, i, e)))))) else 0) +
          (if ht1 : t.val + 1 < nT then
            -β (.inl (.inr (.inr (.inr (.inl (s, ⟨⟨t.val + 1, ht1⟩, Nat.succ_pos _⟩, n, i, e)))))) +
              β (.inl (.inr (.inr (.inr (.inr (s, ⟨⟨t.val + 1, ht1⟩, Nat.succ_pos _⟩, n, i, e))))))
          else 0) - β (.inr (.inr (.inr (.inr (.inr (.inr (.inl (s, t, n, i, e))))))))
      | .vreGen s t n i r => β (.inl (.inr (.inl (s, t, n, i, r)))) -
          β (.inr (.inr (.inr (.inr (.inr (.inr (.inr (s, t, n, i, r))))))))
      | .demand s t n => -β (.inr (.inr (.inr (.inr (.inr (.inl (s, t, n)))))))
      | .flow s t n m => β (.inr (.inl (s, t, n, m))) - β (.inr (.inr (.inl (s, t, n, m))))
      | .convExp n i e => β (.inl (.inl i)) * params.convInvCost n i e -
          (∑ s : S, ∑ t : Fin nT, params.hours t * β (.inl (.inr (.inr (.inl (s, t, n, i, e)))))) -
          (∑ s : S, ∑ t : Fin nT, if ht : 0 < t.val then params.hours t * params.rampUpRate n i e *
            β (.inl (.inr (.inr (.inr (.inl (s, ⟨t, ht⟩, n, i, e)))))) else 0) -
          (∑ s : S, ∑ t : Fin nT, if ht : 0 < t.val then params.hours t *
            params.rampDownRate n i e * β (.inl (.inr (.inr (.inr (.inr (s, ⟨t, ht⟩, n, i, e))))))
            else 0) - β (.inr (.inr (.inr (.inl (n, i, e)))))
      | .vreExp n i r => β (.inl (.inl i)) * params.vreInvCost n i r - (∑ s : S, ∑ t : Fin nT,
          params.hours t * params.vreAvail s t n r * β (.inl (.inr (.inl (s, t, n, i, r))))) -
          β (.inr (.inr (.inr (.inr (.inl (n, i, r)))))) := by
  rw [Matrix.mulVec, dotProduct]; simp only [Matrix.transpose_apply, Fintype.sum_sum_type]
  cases j with
  | convGen s t n i e =>
    simp only [lowerA, Matrix.of_apply, zero_mul, Finset.sum_const_zero, add_zero, zero_add,
      ite_mul, one_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hru := sum_ramp_dual (fun p ↦ β (.inl (.inr (.inr (.inr (.inl p)))))) s t n i e
    have hrd_neg : (∑ p : S × {t : Fin nT // 0 < t.val} × N × I × E,
        if (p.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2) = (s, n, i, e) then
          ((if p.2.1.1.val - 1 = t.val then (1 : ℝ) else 0) - if p.2.1.1 = t then 1 else 0) *
            β (.inl (.inr (.inr (.inr (.inr p))))) else 0) =
        -(∑ p : S × {t : Fin nT // 0 < t.val} × N × I × E,
          if (p.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2) = (s, n, i, e) then
            ((if p.2.1.1 = t then (1 : ℝ) else 0) -
              if p.2.1.1.val - 1 = t.val then 1 else 0) *
              β (.inl (.inr (.inr (.inr (.inr p))))) else 0) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
    have hrd := sum_ramp_dual (fun p ↦ β (.inl (.inr (.inr (.inr (.inr p)))))) s t n i e
    rw [hru, hrd_neg, hrd]
    by_cases ht : 0 < t.val <;> by_cases ht1 : t.val + 1 < nT <;> simp [ht, ht1] <;> ring
  | vreGen s t n i r =>
    simp only [lowerA, Matrix.of_apply, zero_mul, Finset.sum_const_zero, add_zero, zero_add,
      ite_mul, one_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
  | demand s t n =>
    simp only [lowerA, Matrix.of_apply, zero_mul, Finset.sum_const_zero, add_zero, zero_add,
      ite_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
  | flow s t n m =>
    simp only [lowerA, Matrix.of_apply, zero_mul, Finset.sum_const_zero, add_zero, zero_add,
      ite_mul, one_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
  | convExp n i e =>
    simp only [lowerA, Matrix.of_apply, zero_mul, Finset.sum_const_zero, add_zero, ite_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hcc := sum_prod_22 n i e (fun p ↦ -params.hours p.2.1 * β (.inl (.inr (.inr (.inl p)))))
    have hru := sum_prod_22 n i e (fun p : S × {t : Fin nT // 0 < t.val} × N × I × E ↦
      -(params.hours p.2.1.1 * params.rampUpRate p.2.2.1 p.2.2.2.1 p.2.2.2.2) *
        β (.inl (.inr (.inr (.inr (.inl p))))))
    have hrd := sum_prod_22 n i e (fun p : S × {t : Fin nT // 0 < t.val} × N × I × E ↦
      -(params.hours p.2.1.1 * params.rampDownRate p.2.2.1 p.2.2.2.1 p.2.2.2.2) *
        β (.inl (.inr (.inr (.inr (.inr p))))))
    dsimp only at hcc hru hrd
    have hru' : ∑ s : S, ∑ t : {t : Fin nT // 0 < t.val},
        -(params.hours t.1 * params.rampUpRate n i e) *
        β (.inl (.inr (.inr (.inr (.inl (s, t, n, i, e)))))) = -(∑ s : S, ∑ t : Fin nT,
          if ht : 0 < t.val then params.hours t * params.rampUpRate n i e *
            β (.inl (.inr (.inr (.inr (.inl (s, ⟨t, ht⟩, n, i, e)))))) else 0) := by
      simp only [neg_mul, Finset.sum_neg_distrib]
      exact congrArg Neg.neg (Finset.sum_congr rfl fun s _ ↦ sum_posFin_eq_sum_ite fun t ↦
        params.hours t.1 * params.rampUpRate n i e *
          β (.inl (.inr (.inr (.inr (.inl (s, t, n, i, e)))))))
    have hrd' : ∑ s : S, ∑ t : {t : Fin nT // 0 < t.val},
        -(params.hours t.1 * params.rampDownRate n i e) *
        β (.inl (.inr (.inr (.inr (.inr (s, t, n, i, e)))))) = -(∑ s : S, ∑ t : Fin nT,
          if ht : 0 < t.val then params.hours t * params.rampDownRate n i e *
            β (.inl (.inr (.inr (.inr (.inr (s, ⟨t, ht⟩, n, i, e)))))) else 0) := by
      simp only [neg_mul, Finset.sum_neg_distrib]
      exact congrArg Neg.neg (Finset.sum_congr rfl fun s _ ↦ sum_posFin_eq_sum_ite fun t ↦
        params.hours t.1 * params.rampDownRate n i e *
          β (.inl (.inr (.inr (.inr (.inr (s, t, n, i, e)))))))
    rw [hcc, hru, hrd, hru', hrd']; simp only [neg_mul, Finset.sum_neg_distrib]; ring
  | vreExp n i r =>
    simp only [lowerA, Matrix.of_apply, zero_mul, Finset.sum_const_zero, add_zero, ite_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hvc := sum_prod_22 n i r (fun p ↦
      -(params.hours p.2.1 * params.vreAvail p.1 p.2.1 p.2.2.1 p.2.2.2.2) *
        β (.inl (.inr (.inl p))))
    dsimp only at hvc; rw [hvc]; simp only [neg_mul, Finset.sum_neg_distrib]; ring

private lemma lowerE_transpose_mulVec [Fintype N] [LinearOrder N] [Fintype S] [DecidableEq S]
    (μ : LowerEq N S nT → ℝ) (j : VarIdx N S E R I nT) :
    ((lowerE (E := E) (R := R) (I := I))ᵀ *ᵥ μ) j = match j with
      | .convGen s t n _ _ => -μ (.inl (s, t, n)) | .vreGen s t n _ _ => -μ (.inl (s, t, n))
      | .demand s t n => μ (.inl (s, t, n))
      | .flow s t n m => (if n < m then μ (.inl (s, t, n)) - μ (.inl (s, t, m)) else 0) +
          if hmn : m ≤ n then μ (.inr (s, t, ⟨(n, m), hmn⟩)) else 0
      | .convExp _ _ _ => 0 | .vreExp _ _ _ => 0 := by
  rw [Matrix.mulVec, dotProduct]; simp only [Matrix.transpose_apply, Fintype.sum_sum_type]
  cases j with
  | convGen s t n i e =>
    simp only [lowerE, Matrix.of_apply, zero_mul, Finset.sum_const_zero, add_zero, ite_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
  | vreGen s t n i r =>
    simp only [lowerE, Matrix.of_apply, zero_mul, Finset.sum_const_zero, add_zero, ite_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
  | demand s t n =>
    simp only [lowerE, Matrix.of_apply, zero_mul, Finset.sum_const_zero, add_zero, ite_mul,
      one_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  | flow s t n m =>
    simp only [lowerE, Matrix.of_apply, Fintype.sum_prod_type, Prod.mk.injEq, ite_mul, one_mul,
      zero_mul, ite_and_zero, sum_ite_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    refine congrArg₂ (· + ·) ?_ ?_
    · by_cases hnm : n < m
      · simp [hnm, sub_mul, Finset.sum_sub_distrib, ite_mul, Finset.sum_ite_eq']
      · simp [hnm]
    · by_cases hmn : m ≤ n
      · simp only [hmn, ↓reduceDIte]
        rw [Finset.sum_eq_single ⟨(n, m), hmn⟩]
        · simp
        · intro q _ hq; simp [show q.1 ≠ (n, m) from fun h ↦ hq (Subtype.ext h)]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [hmn, ↓reduceDIte]; exact Finset.sum_eq_zero fun q _ ↦ by
          by_cases hq : q.1 = (n, m)
          · have h2 := q.2; rw [hq] at h2; exact absurd h2 hmn
          · simp [hq]
  | convExp n i e => simp [lowerE]
  | vreExp n i r => simp [lowerE]

private def dualsOfVec [LinearOrder N] (β : LowerIneq N S E R I nT → ℝ)
    (μ : LowerEq N S nT → ℝ) : MarketDuals N S E R I nT where
  theta s t n := μ (.inl (s, t, n))
  betaGenBudget i := β (.inl (.inl i))
  betaVRECap s t n i r := β (.inl (.inr (.inl (s, t, n, i, r))))
  betaConvCap s t n i e := β (.inl (.inr (.inr (.inl (s, t, n, i, e)))))
  betaRampUp s t n i e :=
    if ht : 0 < t.val then β (.inl (.inr (.inr (.inr (.inl (s, ⟨t, ht⟩, n, i, e)))))) else 0
  betaRampDown s t n i e :=
    if ht : 0 < t.val then β (.inl (.inr (.inr (.inr (.inr (s, ⟨t, ht⟩, n, i, e)))))) else 0
  betaFlowUpper s t n m := β (.inr (.inl (s, t, n, m)))
  betaFlowLower s t n m := β (.inr (.inr (.inl (s, t, n, m))))
  lamFlowZero s t n m := if hmn : m ≤ n then μ (.inr (s, t, ⟨(n, m), hmn⟩)) else 0
  lamConvExp n i e := β (.inr (.inr (.inr (.inl (n, i, e)))))
  lamVREExp n i r := β (.inr (.inr (.inr (.inr (.inl (n, i, r))))))
  lamDemand s t n := β (.inr (.inr (.inr (.inr (.inr (.inl (s, t, n)))))))
  lamConvGen s t n i e := β (.inr (.inr (.inr (.inr (.inr (.inr (.inl (s, t, n, i, e))))))))
  lamVREGen s t n i r := β (.inr (.inr (.inr (.inr (.inr (.inr (.inr (s, t, n, i, r))))))))

private lemma lowerFeasible_iff_qp [Fintype N] [LinearOrder N] [Fintype S] [Fintype E]
    [Fintype R] [Fintype I] [DecidableEq N] [DecidableEq S] [DecidableEq E] [DecidableEq R]
    [DecidableEq I] (params : MarketParams N S E R I nT) (u : TransmPlan N)
    (vars : MarketVars N S E R I nT) :
    IsLowerFeasible params u vars ↔
      Optimization.IsQPFeasible (lowerA params) (lowerB params u) (marketVarsEquiv vars) ∧
        lowerE *ᵥ marketVarsEquiv vars = 0 := by
  rw [isLowerFeasible_iff, Optimization.isQPFeasible_iff]
  have hA : (∀ k, (lowerA params *ᵥ marketVarsEquiv vars) k ≤ lowerB params u k) ↔
      (IsGenBudgetFeas params vars ∧ IsVRECapBound params vars ∧ IsConvCapBound params vars ∧
        IsRampUpBound params vars ∧ IsRampDownBound params vars ∧
        IsFlowBound params u vars ∧ IsPrimalNonneg vars) := by
    constructor
    · intro h
      refine ⟨fun i ↦ ?_, fun s t n i r ↦ ?_, fun s t n i e ↦ ?_, fun s t ht n i e ↦ ?_,
        fun s t ht n i e ↦ ?_, fun s t n m ↦ ⟨?_, ?_⟩,
        ⟨fun n i e ↦ ?_, fun n i r ↦ ?_, fun s t n ↦ ?_, fun s t n i e ↦ ?_, fun s t n i r ↦ ?_⟩⟩
      · have hk := h (.inl (.inl i)); rw [lowerA_mulVec_apply] at hk; exact hk
      · have hk := h (.inl (.inr (.inl (s, t, n, i, r))))
        rw [lowerA_mulVec_apply] at hk; simp only [lowerB] at hk; linarith
      · have hk := h (.inl (.inr (.inr (.inl (s, t, n, i, e)))))
        rw [lowerA_mulVec_apply] at hk; simp only [lowerB] at hk; linarith
      · have hk := h (.inl (.inr (.inr (.inr (.inl (s, ⟨t, ht⟩, n, i, e))))))
        rw [lowerA_mulVec_apply] at hk; simp only [lowerB] at hk; linarith
      · have hk := h (.inl (.inr (.inr (.inr (.inr (s, ⟨t, ht⟩, n, i, e))))))
        rw [lowerA_mulVec_apply] at hk; simp only [lowerB] at hk; linarith
      · have hk := h (.inr (.inr (.inl (s, t, n, m))))
        rw [lowerA_mulVec_apply] at hk; simp only [lowerB] at hk; linarith
      · have hk := h (.inr (.inl (s, t, n, m))); rw [lowerA_mulVec_apply] at hk; exact hk
      · have hk := h (.inr (.inr (.inr (.inl (n, i, e)))))
        rw [lowerA_mulVec_apply] at hk; simp only [lowerB, neg_nonpos] at hk; exact hk
      · have hk := h (.inr (.inr (.inr (.inr (.inl (n, i, r))))))
        rw [lowerA_mulVec_apply] at hk; simp only [lowerB, neg_nonpos] at hk; exact hk
      · have hk := h (.inr (.inr (.inr (.inr (.inr (.inl (s, t, n)))))))
        rw [lowerA_mulVec_apply] at hk; simp only [lowerB, neg_nonpos] at hk; exact hk
      · have hk := h (.inr (.inr (.inr (.inr (.inr (.inr (.inl (s, t, n, i, e))))))))
        rw [lowerA_mulVec_apply] at hk; simp only [lowerB, neg_nonpos] at hk; exact hk
      · have hk := h (.inr (.inr (.inr (.inr (.inr (.inr (.inr (s, t, n, i, r))))))))
        rw [lowerA_mulVec_apply] at hk; simp only [lowerB, neg_nonpos] at hk; exact hk
    · rintro ⟨h1, h3, h4, h5, h6, h7, h9⟩ k; rw [lowerA_mulVec_apply]
      rcases k with (i | p | p | p | p) | (p | p | p | p | p | p | p)
      · exact h1 i
      · simp only [lowerB]; linarith [h3 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2]
      · simp only [lowerB]; linarith [h4 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2]
      · simp only [lowerB]; linarith [h5 p.1 p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2.1 p.2.2.2.2]
      · simp only [lowerB]; linarith [h6 p.1 p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2.1 p.2.2.2.2]
      · exact (h7 p.1 p.2.1 p.2.2.1 p.2.2.2).2
      · simp only [lowerB]; linarith [(h7 p.1 p.2.1 p.2.2.1 p.2.2.2).1]
      · simp only [lowerB]; linarith [h9.convExp_nonneg p.1 p.2.1 p.2.2]
      · simp only [lowerB]; linarith [h9.vreExp_nonneg p.1 p.2.1 p.2.2]
      · simp only [lowerB]; linarith [h9.demand_nonneg p.1 p.2.1 p.2.2]
      · simp only [lowerB]; linarith [h9.convGen_nonneg p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2]
      · simp only [lowerB]; linarith [h9.vreGen_nonneg p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2]
  have hE : lowerE *ᵥ marketVarsEquiv vars = 0 ↔
      (IsPowerBalance vars ∧ IsFlowZeroTriangle vars) := by
    rw [funext_iff]; simp only [Pi.zero_apply]
    constructor
    · intro h; refine ⟨fun s t n ↦ ?_, fun s t n m hmn ↦ ?_⟩
      · have hk := h (.inl (s, t, n)); rw [lowerE_mulVec_apply] at hk; exact hk
      · have hk := h (.inr (s, t, ⟨(n, m), hmn⟩)); rw [lowerE_mulVec_apply] at hk; exact hk
    · rintro ⟨h2, h8⟩ (p | p) <;> rw [lowerE_mulVec_apply]
      · exact h2 p.1 p.2.1 p.2.2
      · exact h8 p.1 p.2.1 p.2.2.1.1 p.2.2.1.2 p.2.2.2
  rw [hA, hE]; tauto

/-- First-order KKT necessity for lower-level optimality under nonnegative scenario weights,
positive hours, and nonnegative inverse-demand slopes. -/
theorem exists_isLowerKKT_of_isLowerOptimal
    [Fintype N] [LinearOrder N] [Fintype S] [Fintype E] [Fintype R] [Fintype I]
    {params : MarketParams N S E R I nT} {u : TransmPlan N} {vars : MarketVars N S E R I nT}
    (hopt : IsLowerOptimal params u vars) (hprob : ∀ s : S, 0 ≤ params.prob s)
    (hhours : HasPositiveHours params) (hslope : HasNonnegDemandSlope params) :
    ∃ d, IsLowerKKT params u vars d := by
  classical
  have hH : (Matrix.diagonal (lowerDiag params)).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
    · ext i j; by_cases h : i = j <;> simp [Matrix.conjTranspose, h]
    · simp only [dotProduct, Matrix.mulVec_diagonal, star_trivial]
      refine Finset.sum_nonneg fun idx _ ↦ ?_
      have hdiag : 0 ≤ lowerDiag params idx := by
        cases idx with
        | demand s t n =>
          exact div_nonneg (mul_nonneg (hprob s) (hslope.nonneg s t n)) (hhours.pos t).le
        | _ => simp [lowerDiag]
      nlinarith [sq_nonneg (x idx)]
  have hqpOpt :
      (Optimization.IsQPFeasible (lowerA params) (lowerB params u) (marketVarsEquiv vars) ∧
        lowerE *ᵥ marketVarsEquiv vars = 0) ∧
      ∀ q : VarIdx N S E R I nT → ℝ,
        Optimization.IsQPFeasible (lowerA params) (lowerB params u) q ∧ lowerE *ᵥ q = 0 →
        Optimization.qpObj (Matrix.diagonal (lowerDiag params)) (lowerG params)
            (marketVarsEquiv vars) ≤
          Optimization.qpObj (Matrix.diagonal (lowerDiag params)) (lowerG params) q := by
    rw [isLowerOptimal_iff] at hopt
    refine ⟨(lowerFeasible_iff_qp params u vars).mp hopt.1, fun q hq ↦ ?_⟩
    have hv' := (lowerFeasible_iff_qp params u (marketVarsEquiv.symm q)).mpr (by simpa using hq)
    have h2 := qpObj_lowerH_eq params (marketVarsEquiv.symm q)
    simp only [LinearEquiv.apply_symm_apply] at h2
    linarith [hopt.2 _ hv', qpObj_lowerH_eq params vars]
  obtain ⟨β, μ, hf1, hf2, hnn, hcomp, hstat⟩ := isQPEqIneqPrimalOpt_implies_kkt
    hH (lowerG params) (lowerA params) (lowerB params u) lowerE 0 hqpOpt
  have hdiv (s : S) (t : Fin nT) (n : N) :
      params.prob s * params.demandSlope s t n / params.hours t * vars.demand s t n =
        params.prob s * (params.demandSlope s t n * (vars.demand s t n / params.hours t)) := by
    simp only [div_eq_mul_inv]; ring
  rw [funext_iff] at hstat
  simp only [Pi.add_apply, Pi.zero_apply, Matrix.mulVec_diagonal, lowerA_transpose_mulVec,
    lowerE_transpose_mulVec] at hstat
  refine ⟨dualsOfVec β μ, (lowerFeasible_iff_qp params u vars).mpr ⟨hf1, hf2⟩, ?_, ?_, ?_⟩
  · refine ⟨fun i ↦ hnn (.inl (.inl i)),
      fun s t n i r ↦ hnn (.inl (.inr (.inl (s, t, n, i, r)))),
      fun s t n i e ↦ hnn (.inl (.inr (.inr (.inl (s, t, n, i, e))))),
      fun s t n i e ↦ by
        dsimp [dualsOfVec]; split_ifs
        · exact hnn _
        · exact le_rfl,
      fun s t n i e ↦ by
        dsimp [dualsOfVec]; split_ifs
        · exact hnn _
        · exact le_rfl,
      fun s t n m ↦ hnn (.inr (.inl (s, t, n, m))),
      fun s t n m ↦ hnn (.inr (.inr (.inl (s, t, n, m)))),
      fun n i e ↦ hnn (.inr (.inr (.inr (.inl (n, i, e))))),
      fun n i r ↦ hnn (.inr (.inr (.inr (.inr (.inl (n, i, r)))))),
      fun s t n ↦ hnn (.inr (.inr (.inr (.inr (.inr (.inl (s, t, n))))))),
      fun s t n i e ↦ hnn (.inr (.inr (.inr (.inr (.inr (.inr (.inl (s, t, n, i, e)))))))),
      fun s t n i r ↦ hnn (.inr (.inr (.inr (.inr (.inr (.inr (.inr (s, t, n, i, r))))))))⟩
  · have hc (k : LowerIneq N S E R I nT) := hcomp k
    refine ⟨fun i ↦ by simpa [dualsOfVec, lowerA_mulVec_apply, lowerB] using hc (.inl (.inl i)),
      fun s t n i r ↦ by
        have h := hc (.inl (.inr (.inl (s, t, n, i, r))))
        rw [lowerA_mulVec_apply] at h; simp only [lowerB] at h
        exact show β (.inl (.inr (.inl (s, t, n, i, r)))) * _ = 0 by linarith,
      fun s t n i e ↦ by
        have h := hc (.inl (.inr (.inr (.inl (s, t, n, i, e)))))
        rw [lowerA_mulVec_apply] at h; simp only [lowerB] at h
        exact show β (.inl (.inr (.inr (.inl (s, t, n, i, e))))) * _ = 0 by linarith,
      fun s t ht n i e ↦ by
        have h := hc (.inl (.inr (.inr (.inr (.inl (s, ⟨t, ht⟩, n, i, e))))))
        rw [lowerA_mulVec_apply] at h; simp only [lowerB] at h
        simpa [dualsOfVec, ht] using show
          β (.inl (.inr (.inr (.inr (.inl (s, ⟨t, ht⟩, n, i, e)))))) * _ = 0 by linarith,
      fun s t ht n i e ↦ by
        have h := hc (.inl (.inr (.inr (.inr (.inr (s, ⟨t, ht⟩, n, i, e))))))
        rw [lowerA_mulVec_apply] at h; simp only [lowerB] at h
        simpa [dualsOfVec, ht] using show
          β (.inl (.inr (.inr (.inr (.inr (s, ⟨t, ht⟩, n, i, e)))))) * _ = 0 by linarith,
      fun s t n m ↦ by
        have h := hc (.inr (.inl (s, t, n, m))); rw [lowerA_mulVec_apply] at h; exact h,
      fun s t n m ↦ by
        have h := hc (.inr (.inr (.inl (s, t, n, m)))); rw [lowerA_mulVec_apply] at h; exact h,
      fun n i e ↦ by
        have h := hc (.inr (.inr (.inr (.inl (n, i, e)))))
        rw [lowerA_mulVec_apply] at h; simpa [dualsOfVec, lowerB] using h,
      fun n i r ↦ by
        have h := hc (.inr (.inr (.inr (.inr (.inl (n, i, r))))))
        rw [lowerA_mulVec_apply] at h; simpa [dualsOfVec, lowerB] using h,
      fun s t n ↦ by
        have h := hc (.inr (.inr (.inr (.inr (.inr (.inl (s, t, n)))))))
        rw [lowerA_mulVec_apply] at h; simpa [dualsOfVec, lowerB] using h,
      fun s t n i e ↦ by
        have h := hc (.inr (.inr (.inr (.inr (.inr (.inr (.inl (s, t, n, i, e))))))))
        rw [lowerA_mulVec_apply] at h; simpa [dualsOfVec, lowerB] using h,
      fun s t n i r ↦ by
        have h := hc (.inr (.inr (.inr (.inr (.inr (.inr (.inr (s, t, n, i, r))))))))
        rw [lowerA_mulVec_apply] at h; simpa [dualsOfVec, lowerB] using h⟩
  · refine ⟨fun s t n i e ↦ by
        have hj := hstat (.convGen s t n i e)
        simp only [lowerG, lowerDiag, zero_mul, add_zero] at hj
        by_cases ht : 0 < t.val <;> by_cases ht1 : t.val + 1 < nT <;>
          simp [dualsOfVec, ht, ht1] at hj ⊢ <;> linarith,
      fun s t n i r ↦ by
        have hj := hstat (.vreGen s t n i r)
        simp only [lowerG, lowerDiag, zero_mul, add_zero] at hj
        simp only [dualsOfVec]; linarith,
      fun s t n ↦ by
        have hj := hstat (.demand s t n)
        simp only [lowerG, lowerDiag, marketVarsEquiv_demand, hdiv] at hj
        rw [invDemandPrice_def, mul_sub]; simp only [dualsOfVec]; linarith,
      fun n i e ↦ by
        have hj := hstat (.convExp n i e)
        simp only [lowerG, lowerDiag, zero_mul, add_zero] at hj
        simp only [dualsOfVec]
        have hr1 : (∑ s : S, ∑ t : Fin nT, if 0 < t.val then params.hours t *
            params.rampUpRate n i e * (if ht : 0 < t.val then
              β (.inl (.inr (.inr (.inr (.inl (s, ⟨t, ht⟩, n, i, e)))))) else 0) else 0) =
            ∑ s : S, ∑ t : Fin nT, if ht : 0 < t.val then params.hours t *
              params.rampUpRate n i e *
                β (.inl (.inr (.inr (.inr (.inl (s, ⟨t, ht⟩, n, i, e)))))) else 0 :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
        have hr2 : (∑ s : S, ∑ t : Fin nT, if 0 < t.val then params.hours t *
            params.rampDownRate n i e * (if ht : 0 < t.val then
              β (.inl (.inr (.inr (.inr (.inr (s, ⟨t, ht⟩, n, i, e)))))) else 0) else 0) =
            ∑ s : S, ∑ t : Fin nT, if ht : 0 < t.val then params.hours t *
              params.rampDownRate n i e *
                β (.inl (.inr (.inr (.inr (.inr (s, ⟨t, ht⟩, n, i, e)))))) else 0 :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
        rw [hr1, hr2]; linarith,
      fun n i r ↦ by
        have hj := hstat (.vreExp n i r)
        simp only [lowerG, lowerDiag, zero_mul, add_zero] at hj; simp only [dualsOfVec]; linarith,
      fun s t n m hnm ↦ by
        have hj := hstat (.flow s t n m)
        simp only [lowerG, lowerDiag, zero_mul, add_zero, hnm, ↓reduceIte, not_le.mpr hnm,
          ↓reduceDIte] at hj
        simp only [dualsOfVec]; linarith,
      fun s t n m hmn ↦ by
        have hj := hstat (.flow s t n m)
        simp only [lowerG, lowerDiag, zero_mul, add_zero, not_lt.mpr hmn, ↓reduceIte, hmn,
          ↓reduceDIte] at hj
        simp only [dualsOfVec, hmn, ↓reduceDIte]; linarith⟩

/-- Exact KKT characterization of lower-level optimality under nonnegative scenario weights,
positive hours, and nonnegative inverse-demand slopes. -/
theorem isLowerOptimal_iff_exists_isLowerKKT
    [Fintype N] [LinearOrder N] [Fintype S] [Fintype E] [Fintype R] [Fintype I]
    {params : MarketParams N S E R I nT} {u : TransmPlan N} {vars : MarketVars N S E R I nT}
    (hprob : ∀ s : S, 0 ≤ params.prob s) (hhours : HasPositiveHours params)
    (hslope : HasNonnegDemandSlope params) :
    IsLowerOptimal params u vars ↔ ∃ d, IsLowerKKT params u vars d :=
  ⟨fun hopt ↦ exists_isLowerKKT_of_isLowerOptimal hopt hprob hhours hslope,
    fun ⟨_, hkkt⟩ ↦ hkkt.isLowerOptimal hprob hhours hslope⟩

end LowerLevelQP

end Papers.arxiv_2302_10562
