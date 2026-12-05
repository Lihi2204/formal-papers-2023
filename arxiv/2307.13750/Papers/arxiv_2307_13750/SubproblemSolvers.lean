module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Salar Fattahi, Andres Gomez, "Solution Path
   of Time-varying Markov Random Fields with Discrete Regularization", arXiv:2307.13750,
   https://arxiv.org/abs/2307.13750. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.EReal.Basic
public import Papers.arxiv_2307_13750.DynamicProgramming

/-!
# Greedy $\ell_0$ Subproblem Solver

Formalizes Section 5.3.1 (Case $q = 0$: dummy-endpoint formulation `eq:defCont01`, Lemma 5
`lem:lb0`, Algorithm 1 `alg_greedy`, and Proposition 2 `prop_beta1`) of Salar Fattahi and Andrés
Gómez, *"Solution Path of Time-varying Markov Random Fields with Discrete Regularization"*
(`arXiv:2307.13750v1`).

## Main declarations

- `extLowerBound`, `extUpperBound`, `IsDummyExtFeasible`, `dummyExtObj`, `dummyExtValue`,
  `dummyExtValue_eq_subproblemValueF`, `one_le_sum_temporalPenalty_zero_of_sup_gt_inf`:
  extended dummy-endpoint formulation and lower-bound certificate (Lemma 5).
- `L0GreedyState`, `l0GreedySolve`, `l0GreedySteps_le`, `l0GreedySolve_optimal`,
  `l0GreedyPrefixScan`, `l0GreedyPrefixScan_optimal`, `computeL0SubproblemTable`,
  `computeL0SubproblemTable_eq_subproblemValueF`, `l0TableSteps_le`: Algorithm 1 and Proposition 2.

## Source correspondence

- Eqs. `eq:defCont0`, `eq:defCont01`, Lemma `lem:lb0` (`main_arXiv.tex:590-611`) ->
  `dummyExtValue_eq_subproblemValueF`, `one_le_sum_temporalPenalty_zero_of_sup_gt_inf`.
- Algorithm `alg_greedy`, Proposition `prop_beta1` (`main_arXiv.tex:615-660`) ->
  `l0GreedySolve`, `l0GreedySolve_optimal`, `l0GreedyPrefixScan_optimal`,
  `computeL0SubproblemTable_eq_subproblemValueF`, `l0TableSteps_le`.

## Formalization notes

- `alg_greedy` (`main_arXiv.tex:626`): Line 7 writes `<` instead of non-strict overlap `≤`;
  `prop_beta1` (`L645`): single-pass extraction at $b_0 < T + 1$ applies the $b_0$ closeout.
-/

@[expose] public section

namespace Papers.arxiv_2307_13750

open Set
open scoped BigOperators

private lemma subproblemObjF_eq_ite {T : ℕ} (q : ℝ) (a b : ℕ) (θ : Fin (T + 1) → ℝ) :
    subproblemObjF q a b θ = if h : a < b ∧ b ≤ T + 1 then
      (∑ s ∈ Finset.univ.filter (fun s : Fin T ↦ a ≤ (s : ℕ) ∧ (s : ℕ) + 1 < b),
          temporalPenalty q (θ s.succ - θ s.castSucc)) +
        (if 0 < a then temporalPenalty q (θ ⟨a, by omega⟩) else 0) +
        (if b < T + 1 then temporalPenalty q (θ ⟨b - 1, by omega⟩) else 0) else 0 := rfl
private lemma subproblemValueF_eq_ite {T : ℕ} (q : ℝ) (ℓ u : Fin (T + 1) → ℝ) (a b : ℕ) :
    subproblemValueF q ℓ u a b = if b ≤ T + 1 then
      sInf (subproblemObjF q a b '' {θ | IsSubintervalFeasible ℓ u a b θ}) else 0 := rfl
private lemma temporalPenalty_zero_le_one_local (x : ℝ) : temporalPenalty 0 x ≤ 1 := by
  by_cases hx : x = 0 <;> [simp [hx]; rw [temporalPenalty_zero_left_of_ne_zero hx]]
private lemma subproblemObjF_nonneg_local {T : ℕ} {q : ℝ} (hq : 0 ≤ q) (a b : ℕ)
    (θ : Fin (T + 1) → ℝ) : 0 ≤ subproblemObjF q a b θ := by
  rw [subproblemObjF_eq_ite]; by_cases h : a < b ∧ b ≤ T + 1
  · rw [dite_eq_left_of_eq_true (eq_true h)]
    refine add_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ ↦ temporalPenalty_nonneg hq _) ?_) ?_
    · split_ifs <;> [exact temporalPenalty_nonneg hq _; exact le_rfl]
    · split_ifs <;> [exact temporalPenalty_nonneg hq _; exact le_rfl]
  · simp [h]
private lemma subproblemValueF_le_obj {T : ℕ} {q : ℝ} (hq : 0 ≤ q) {ℓ u : Fin (T + 1) → ℝ}
    {a b : ℕ} (hb : b ≤ T + 1) {θ : Fin (T + 1) → ℝ} (hθ : IsSubintervalFeasible ℓ u a b θ) :
    subproblemValueF q ℓ u a b ≤ subproblemObjF q a b θ := by
  rw [subproblemValueF_eq_ite]; simp only [hb, ↓reduceIte]
  exact csInf_le ⟨0, by rintro _ ⟨φ, _, rfl⟩; exact subproblemObjF_nonneg_local hq a b φ⟩
    ⟨θ, hθ, rfl⟩
private lemma le_subproblemValueF_of_forall {T : ℕ} {q : ℝ} {ℓ u : Fin (T + 1) → ℝ}
    (hℓu : ∀ t, ℓ t ≤ u t) {a b : ℕ} (hb : b ≤ T + 1) {c : ℝ}
    (h : ∀ θ, IsSubintervalFeasible ℓ u a b θ → c ≤ subproblemObjF q a b θ) :
    c ≤ subproblemValueF q ℓ u a b := by
  rw [subproblemValueF_eq_ite]; simp only [hb, ↓reduceIte]
  exact le_csInf ⟨subproblemObjF q a b ℓ, ℓ, fun t _ _ ↦ ⟨le_rfl, hℓu t⟩, rfl⟩
    (by rintro _ ⟨θ, hθ, rfl⟩; exact h θ hθ)
private lemma foldl_range_eq_rec {α : Type*} (f : α → ℕ → α) (init : α) :
    ∀ n : ℕ, (List.range n).foldl f init = Nat.rec init (fun i acc ↦ f acc i) n
  | 0 => rfl
  | n + 1 => by rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      foldl_range_eq_rec f init n]

/-! ### Section 5.3.1: Case $q = 0$, dummy-endpoint formulation, Lemma 5, and Algorithm 1 -/

/-- Extended lower bound $\ell^{\mathrm{ext}}_k$ on $\{a - 1, \dots, b\}$ (`eq:defCont01`). -/
noncomputable def extLowerBound {T : ℕ} (ℓ : Fin (T + 1) → ℝ) (a b : ℕ)
    (k : Fin (b - a + 2)) : EReal :=
  if (k : ℕ) = 0 then (if 0 < a then 0 else ⊥)
  else if (k : ℕ) = b - a + 1 then (if b < T + 1 then 0 else ⊥)
  else if h : a + ((k : ℕ) - 1) < T + 1 then (ℓ ⟨a + ((k : ℕ) - 1), h⟩ : EReal) else 0
/-- Extended upper bound $u^{\mathrm{ext}}_k$ on $\{a - 1, \dots, b\}$ (`eq:defCont01`). -/
noncomputable def extUpperBound {T : ℕ} (u : Fin (T + 1) → ℝ) (a b : ℕ)
    (k : Fin (b - a + 2)) : EReal :=
  if (k : ℕ) = 0 then (if 0 < a then 0 else ⊤)
  else if (k : ℕ) = b - a + 1 then (if b < T + 1 then 0 else ⊤)
  else if h : a + ((k : ℕ) - 1) < T + 1 then (u ⟨a + ((k : ℕ) - 1), h⟩ : EReal) else 0
/-- Pointwise extended-interval feasibility for `eq:defCont01`. -/
def IsDummyExtFeasible {T : ℕ} (ℓ u : Fin (T + 1) → ℝ) (a b : ℕ) (θExt : Fin (b - a + 2) → ℝ) :
    Prop := ∀ k, extLowerBound ℓ a b k ≤ (θExt k : EReal) ∧ (θExt k : EReal) ≤ extUpperBound u a b k
/-- Extended $\ell_0$ jump objective (`eq:defCont01`). -/
noncomputable def dummyExtObj {m : ℕ} (θExt : Fin (m + 1) → ℝ) : ℝ :=
  ∑ s : Fin m, temporalPenalty 0 (θExt s.succ - θExt s.castSucc)
/-- Optimal value of the extended dummy-endpoint problem `eq:defCont01`. -/
noncomputable def dummyExtValue {T : ℕ} (ℓ u : Fin (T + 1) → ℝ) (a b : ℕ) : ℝ :=
  if a < b ∧ b ≤ T + 1 then
    sInf (dummyExtObj '' {θExt : Fin (b - a + 2) → ℝ | IsDummyExtFeasible ℓ u a b θExt}) else 0
/-- Projects an extended trajectory on `Fin (b - a + 2)` onto `Fin (T + 1)`. -/
def extToSubinterval (T a b : ℕ) (θExt : Fin (b - a + 2) → ℝ) (t : Fin (T + 1)) : ℝ :=
  if h : a ≤ (t : ℕ) ∧ (t : ℕ) < b then θExt ⟨(t : ℕ) - a + 1, by omega⟩ else 0

private lemma dummyExtObj_eq_add {T a b : ℕ} (hab : a < b) (hb : b ≤ T + 1)
    (θExt : Fin (b - a + 2) → ℝ) : dummyExtObj θExt =
      (∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ a ≤ (t : ℕ) ∧ (t : ℕ) + 1 < b),
        temporalPenalty 0 (extToSubinterval T a b θExt t.succ -
          extToSubinterval T a b θExt t.castSucc)) +
      temporalPenalty 0 (θExt ⟨1, by omega⟩ - θExt ⟨0, by omega⟩) +
      temporalPenalty 0 (θExt ⟨b - a + 1, by omega⟩ - θExt ⟨b - a, by omega⟩) := by
  rw [dummyExtObj, show (Finset.univ : Finset (Fin (b - a + 1))) = insert ⟨0, by omega⟩
      (insert ⟨b - a, by omega⟩
        (Finset.univ.filter fun s : Fin (b - a + 1) ↦ 1 ≤ (s : ℕ) ∧ (s : ℕ) < b - a)) by
    ext s; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, Fin.ext_iff,
      true_and, true_iff]; omega,
    Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp)]
  have he0 : (⟨0, by omega⟩ : Fin (b - a + 1)).succ = ⟨1, by omega⟩ ∧
      (⟨0, by omega⟩ : Fin (b - a + 1)).castSucc = ⟨0, by omega⟩ := ⟨rfl, rfl⟩
  have heb : (⟨b - a, by omega⟩ : Fin (b - a + 1)).succ = ⟨b - a + 1, by omega⟩ ∧
      (⟨b - a, by omega⟩ : Fin (b - a + 1)).castSucc = ⟨b - a, by omega⟩ := ⟨rfl, rfl⟩
  have hmid : (∑ s ∈ Finset.univ.filter (fun s : Fin (b - a + 1) ↦ 1 ≤ (s : ℕ) ∧ (s : ℕ) < b - a),
        temporalPenalty 0 (θExt s.succ - θExt s.castSucc)) =
      ∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ a ≤ (t : ℕ) ∧ (t : ℕ) + 1 < b),
        temporalPenalty 0 (extToSubinterval T a b θExt t.succ -
          extToSubinterval T a b θExt t.castSucc) := by
    refine Finset.sum_bij (fun s hs ↦ ⟨a + ((s : ℕ) - 1), by
        simp only [Finset.mem_filter] at hs; omega⟩) ?_ ?_ ?_ ?_
    · intro s hs; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢; omega
    · intro s₁ hs₁ s₂ hs₂ h; simp only [Finset.mem_filter] at hs₁ hs₂
      simp only [Fin.ext_iff] at h; ext; omega
    · intro t ht; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
      exact ⟨⟨(t : ℕ) - a + 1, by omega⟩, by simp; omega, Fin.ext (by simp; omega)⟩
    · intro s hs; simp only [Finset.mem_filter] at hs
      have h1 : a ≤ a + ((s : ℕ) - 1) + 1 ∧ a + ((s : ℕ) - 1) + 1 < b := by omega
      have h2 : a ≤ a + ((s : ℕ) - 1) ∧ a + ((s : ℕ) - 1) < b := by omega
      simp only [extToSubinterval, Fin.val_succ, Fin.val_castSucc, h1, h2]
      exact congrArg (temporalPenalty 0) (congrArg₂ Sub.sub
        (congrArg θExt (Fin.ext (by simp; omega))) (congrArg θExt (Fin.ext (by simp; omega))))
  rw [he0.1, he0.2, heb.1, heb.2, hmid]; ring
private lemma toExt_feasible_and_obj {T : ℕ} {ℓ u : Fin (T + 1) → ℝ} {a b : ℕ} (hab : a < b)
    (hb : b ≤ T + 1) {θ : Fin (T + 1) → ℝ} (hθ : IsSubintervalFeasible ℓ u a b θ) :
    ∃ θExt : Fin (b - a + 2) → ℝ,
      IsDummyExtFeasible ℓ u a b θExt ∧ dummyExtObj θExt = subproblemObjF 0 a b θ := by
  let θExt : Fin (b - a + 2) → ℝ := fun k ↦
    if (k : ℕ) = 0 then (if 0 < a then 0 else θ ⟨a, by omega⟩)
    else if (k : ℕ) = b - a + 1 then (if b < T + 1 then 0 else θ ⟨b - 1, by omega⟩)
    else if hk : a + ((k : ℕ) - 1) < T + 1 then θ ⟨a + ((k : ℕ) - 1), hk⟩ else 0
  have hpt (t : Fin (T + 1)) (hat : a ≤ (t : ℕ)) (htb : (t : ℕ) < b) :
      extToSubinterval T a b θExt t = θ t := by
    simp only [extToSubinterval, hat, htb, and_self, ↓reduceDIte, θExt,
      show (t : ℕ) - a + 1 ≠ 0 by omega, show (t : ℕ) - a + 1 ≠ b - a + 1 by omega, ↓reduceIte,
      show a + ((t : ℕ) - a + 1 - 1) < T + 1 by omega]
    exact congrArg θ (Fin.ext (by simp; omega))
  refine ⟨θExt, fun k ↦ ?_, ?_⟩
  · have := k.isLt; simp only [extLowerBound, extUpperBound, θExt]
    split_ifs with h1 _ h2
    · exact ⟨le_rfl, le_rfl⟩
    · exact ⟨bot_le, le_top⟩
    · exact ⟨le_rfl, le_rfl⟩
    · exact ⟨bot_le, le_top⟩
    · have hbd := hθ ⟨a + ((k : ℕ) - 1), by omega⟩ (by simp) (by simp; omega)
      exact ⟨EReal.coe_le_coe_iff.mpr hbd.1, EReal.coe_le_coe_iff.mpr hbd.2⟩
    · omega
  · rw [dummyExtObj_eq_add hab hb, subproblemObjF_eq_ite,
      dite_eq_left_of_eq_true (eq_true ⟨hab, hb⟩)]
    have h1 : θExt ⟨1, by omega⟩ = θ ⟨a, by omega⟩ := by
      simpa [extToSubinterval, hab] using hpt ⟨a, by omega⟩ le_rfl hab
    have h2 : θExt ⟨b - a, by omega⟩ = θ ⟨b - 1, by omega⟩ := by
      simp only [θExt, show b - a ≠ 0 by omega, show b - a ≠ b - a + 1 by omega, ↓reduceIte,
        show a + (b - a - 1) < T + 1 by omega, ↓reduceDIte]
      exact congrArg θ (Fin.ext (by simp; omega))
    rw [h1, h2]; congr 2
    · exact Finset.sum_congr rfl fun t ht ↦ by
        simp only [Finset.mem_filter] at ht
        rw [hpt t.succ (by simp; omega) (by simp; omega),
          hpt t.castSucc (by simp; omega) (by simp; omega)]
    · simp only [θExt, ↓reduceIte]; split_ifs <;> simp
    · simp only [θExt, show b - a + 1 ≠ 0 by omega, ↓reduceIte]
      split_ifs <;> simp [temporalPenalty_neg]
private lemma extToSubinterval_feasible_and_le {T : ℕ} {ℓ u : Fin (T + 1) → ℝ} {a b : ℕ}
    (hab : a < b) (hb : b ≤ T + 1) {θExt : Fin (b - a + 2) → ℝ}
    (hfeas : IsDummyExtFeasible ℓ u a b θExt) :
    IsSubintervalFeasible ℓ u a b (extToSubinterval T a b θExt) ∧
      subproblemObjF 0 a b (extToSubinterval T a b θExt) ≤ dummyExtObj θExt := by
  refine ⟨fun t hat htb ↦ ?_, ?_⟩
  · simp only [extToSubinterval, hat, htb, and_self, ↓reduceDIte]
    have hk := hfeas ⟨(t : ℕ) - a + 1, by omega⟩
    have hlt : a + ((t : ℕ) - a + 1 - 1) < T + 1 := by omega
    simp only [extLowerBound, extUpperBound, show (t : ℕ) - a + 1 ≠ 0 by omega,
      show (t : ℕ) - a + 1 ≠ b - a + 1 by omega, ↓reduceIte, hlt, ↓reduceDIte] at hk
    rw [show (⟨a + ((t : ℕ) - a + 1 - 1), hlt⟩ : Fin (T + 1)) = t from Fin.ext (by simp; omega)]
      at hk
    exact ⟨EReal.coe_le_coe_iff.mp hk.1, EReal.coe_le_coe_iff.mp hk.2⟩
  · rw [dummyExtObj_eq_add hab hb, subproblemObjF_eq_ite,
      dite_eq_left_of_eq_true (eq_true ⟨hab, hb⟩)]
    have h0 : (if 0 < a then temporalPenalty 0 (extToSubinterval T a b θExt ⟨a, by omega⟩) else 0) ≤
        temporalPenalty 0 (θExt ⟨1, by omega⟩ - θExt ⟨0, by omega⟩) := by
      split_ifs with ha
      · have hk0 := hfeas ⟨0, by omega⟩
        simp only [extLowerBound, extUpperBound, ha, ↓reduceIte] at hk0
        rw [le_antisymm (EReal.coe_le_coe_iff.mp hk0.2) (EReal.coe_le_coe_iff.mp hk0.1), sub_zero]
        simp [extToSubinterval, hab]
      · exact temporalPenalty_nonneg le_rfl _
    have hlast : (if b < T + 1 then
          temporalPenalty 0 (extToSubinterval T a b θExt ⟨b - 1, by omega⟩) else 0) ≤
        temporalPenalty 0 (θExt ⟨b - a + 1, by omega⟩ - θExt ⟨b - a, by omega⟩) := by
      split_ifs with hbt
      · have hkb := hfeas ⟨b - a + 1, by omega⟩
        simp only [extLowerBound, extUpperBound, show b - a + 1 ≠ 0 by omega, hbt,
          ↓reduceIte] at hkb
        rw [le_antisymm (EReal.coe_le_coe_iff.mp hkb.2) (EReal.coe_le_coe_iff.mp hkb.1), zero_sub,
          temporalPenalty_neg]
        change temporalPenalty 0 (if h : a ≤ b - 1 ∧ b - 1 < b then
          θExt ⟨b - 1 - a + 1, by omega⟩ else 0) ≤ _
        rw [dite_eq_left_of_eq_true (eq_true (by omega))]
        exact (congrArg (temporalPenalty 0) (congrArg θExt (Fin.ext (by simp; omega)))).le
      · exact temporalPenalty_nonneg le_rfl _
    linarith

/-- Equivalence between `eq:defCont01` and `subproblemValueF 0` (`eq:defCont0`). -/
theorem dummyExtValue_eq_subproblemValueF {T : ℕ} {ℓ u : Fin (T + 1) → ℝ}
    (hℓu : ∀ t, ℓ t ≤ u t) (a b : ℕ) : dummyExtValue ℓ u a b = subproblemValueF 0 ℓ u a b := by
  by_cases h : a < b ∧ b ≤ T + 1
  · rcases h with ⟨hab, hb⟩; rw [dummyExtValue]; simp only [hab, hb, and_self, ↓reduceIte]
    obtain ⟨θExt₀, hfeas₀, _⟩ :=
      toExt_feasible_and_obj hab hb (θ := ℓ) fun t _ _ ↦ ⟨le_rfl, hℓu t⟩
    have hbdd : BddBelow (dummyExtObj '' {θExt | IsDummyExtFeasible ℓ u a b θExt}) :=
      ⟨0, by
        rintro _ ⟨_, _, rfl⟩
        exact Finset.sum_nonneg fun _ _ ↦ temporalPenalty_nonneg le_rfl _⟩
    refine le_antisymm (le_subproblemValueF_of_forall hℓu hb fun θ hθ ↦ ?_)
      (le_csInf ⟨dummyExtObj θExt₀, θExt₀, hfeas₀, rfl⟩ ?_)
    · obtain ⟨θExt, hf, heq⟩ := toExt_feasible_and_obj hab hb hθ
      exact heq ▸ csInf_le hbdd ⟨θExt, hf, rfl⟩
    · rintro _ ⟨θExt, hf, rfl⟩
      exact (subproblemValueF_le_obj le_rfl hb
        (extToSubinterval_feasible_and_le hab hb hf).1).trans
        (extToSubinterval_feasible_and_le hab hb hf).2
  · rw [dummyExtValue]; simp only [h, ↓reduceIte]
    by_cases hb : b ≤ T + 1 <;> [exact (subproblemValueF_of_le 0 ℓ u (by omega)).symm;
      (rw [subproblemValueF_eq_ite]; simp [hb])]

/-- Lower-bound certificate on $(\tau_1, \tau_2]$ when bounds do not overlap (`lem:lb0`). -/
theorem one_le_sum_temporalPenalty_zero_of_sup_gt_inf {T : ℕ} {ℓ u : Fin (T + 1) → ℝ}
    {a b : ℕ} {τ₁ τ₂ : Fin (b - a + 2)} (hτ : τ₁ < τ₂)
    (hgap : (Finset.Icc τ₁ τ₂).inf' (Finset.nonempty_Icc.mpr hτ.le) (extUpperBound u a b) <
      (Finset.Icc τ₁ τ₂).sup' (Finset.nonempty_Icc.mpr hτ.le) (extLowerBound ℓ a b))
    {θExt : Fin (b - a + 2) → ℝ} (hfeas : IsDummyExtFeasible ℓ u a b θExt) :
    1 ≤ ∑ s ∈ Finset.univ.filter (fun s : Fin (b - a + 1) ↦
          (τ₁ : ℕ) ≤ (s : ℕ) ∧ (s : ℕ) < (τ₂ : ℕ)),
        temporalPenalty 0 (θExt s.succ - θExt s.castSucc) := by
  let S := Finset.univ.filter fun s : Fin (b - a + 1) ↦ (τ₁ : ℕ) ≤ (s : ℕ) ∧ (s : ℕ) < (τ₂ : ℕ)
  by_cases hex : ∃ s ∈ S, θExt s.succ ≠ θExt s.castSucc
  · rcases hex with ⟨s, hs, hne⟩
    exact (temporalPenalty_zero_left_of_ne_zero (sub_ne_zero.mpr hne)).symm.trans_le
      (Finset.single_le_sum (f := fun s : Fin (b - a + 1) ↦
        temporalPenalty 0 (θExt s.succ - θExt s.castSucc))
        (fun _ _ ↦ temporalPenalty_nonneg le_rfl _) hs)
  · push Not at hex
    have hconst : ∀ d : ℕ, ∀ k : Fin (b - a + 2),
        (τ₁ : ℕ) ≤ (k : ℕ) → (k : ℕ) ≤ (τ₂ : ℕ) → (k : ℕ) - (τ₁ : ℕ) ≤ d → θExt k = θExt τ₁ := by
      intro d; induction d with
      | zero => intro k _ _ _; exact congrArg θExt (Fin.ext (by omega))
      | succ d ih =>
        intro k hk1 hk2 hkd; by_cases hkeq : (k : ℕ) = (τ₁ : ℕ)
        · exact congrArg θExt (Fin.ext hkeq)
        · let s : Fin (b - a + 1) := ⟨(k : ℕ) - 1, by omega⟩
          rw [← show s.succ = k from Fin.ext (by simp [s]; omega),
            hex s (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [s]; omega⟩)]
          exact ih s.castSucc (by simp [s]; omega) (by simp [s]; omega) (by simp [s]; omega)
    have hsup : (Finset.Icc τ₁ τ₂).sup' (Finset.nonempty_Icc.mpr hτ.le) (extLowerBound ℓ a b) ≤
        (θExt τ₁ : EReal) := Finset.sup'_le _ _ fun k hk ↦ by
      rw [Finset.mem_Icc, Fin.le_def, Fin.le_def] at hk
      exact hconst _ k hk.1 hk.2 le_rfl ▸ (hfeas k).1
    have hinf : (θExt τ₁ : EReal) ≤
        (Finset.Icc τ₁ τ₂).inf' (Finset.nonempty_Icc.mpr hτ.le) (extUpperBound u a b) :=
      Finset.le_inf' _ _ fun k hk ↦ by
        rw [Finset.mem_Icc, Fin.le_def, Fin.le_def] at hk
        exact hconst _ k hk.1 hk.2 le_rfl ▸ (hfeas k).2
    exact absurd (hsup.trans hinf) (not_le_of_gt hgap)

/-- Internal state of Algorithm 1 (`alg_greedy`) while scanning indices from $a - 1$ onward. -/
structure L0GreedyState where
  /-- Accumulated jump count $\bar f$. -/
  fBar : ℕ
  /-- Active segment lower bound $\bar\ell \in [-\infty, \infty]$. -/
  lBar : EReal
  /-- Active segment upper bound $\bar u \in [-\infty, \infty]$. -/
  uBar : EReal
  /-- Last breakpoint offset $\mathrm{last}(\Gamma)$ from $a - 1$. -/
  lastIdx : ℕ
  /-- Partially populated solution array indexed by offset from $a - 1$. -/
  arr : ℕ → ℝ
/-- Initial greedy state at dummy offset $0$ ($t = a - 1$). -/
noncomputable def l0GreedyInit (a : ℕ) : L0GreedyState :=
  ⟨0, if 0 < a then 0 else ⊥, if 0 < a then 0 else ⊤, 0, fun _ ↦ 0⟩
/-- Single loop iteration of Algorithm 1 (`alg_greedy`, repaired with non-strict overlap $\le$). -/
noncomputable def l0GreedyStep (st : L0GreedyState) (k : ℕ) (lk uk : EReal) : L0GreedyState :=
  if max lk st.lBar ≤ min uk st.uBar then { st with lBar := max lk st.lBar, uBar := min uk st.uBar }
  else ⟨st.fBar + 1, lk, uk, k,
    fun j ↦ if st.lastIdx ≤ j ∧ j < k then (st.lBar.toReal + st.uBar.toReal) / 2 else st.arr j⟩
/-- Final tail assignment (Lines 16–20 of Algorithm 1) at right dummy offset $m$. -/
noncomputable def l0GreedyFinish (st : L0GreedyState) (m : ℕ) : ℕ × (Fin (m + 1) → ℝ) :=
  let mid := (st.lBar.toReal + st.uBar.toReal) / 2
  (st.fBar, fun j ↦ if st.lastIdx ≤ (j : ℕ) ∧ (j : ℕ) ≤ m then mid else st.arr (j : ℕ))
/-- Executable $\ell_0$ greedy solver (`alg_greedy`, repaired with $\le$ in Line 7). -/
noncomputable def l0GreedySolve {T : ℕ} (ℓ u : Fin (T + 1) → ℝ) (a b : ℕ) :
    ℕ × (Fin (b - a + 2) → ℝ) :=
  l0GreedyFinish ((List.range (b - a + 1)).foldl (fun acc i ↦
    if hi : i + 1 < b - a + 2 then l0GreedyStep acc (i + 1)
      (extLowerBound ℓ a b ⟨i + 1, hi⟩) (extUpperBound u a b ⟨i + 1, hi⟩)
    else acc) (l0GreedyInit a)) (b - a + 1)
/-- Loop iteration count of `l0GreedySolve` on $[a, b)$. -/
def l0GreedySteps (a b : ℕ) : ℕ := (List.range (b - a + 1)).length
/-- `l0GreedySolve` executes at most $b - a + 1$ ($\mathcal{O}(b - a)$) loop steps. -/
theorem l0GreedySteps_le (a b : ℕ) : l0GreedySteps a b ≤ b - a + 1 := by simp [l0GreedySteps]

private noncomputable def l0Run {T : ℕ} (ℓ u : Fin (T + 1) → ℝ) (a b n : ℕ) : L0GreedyState :=
  Nat.rec (l0GreedyInit a) (fun i acc ↦ if hi : i + 1 < b - a + 2 then
    l0GreedyStep acc (i + 1) (extLowerBound ℓ a b ⟨i + 1, hi⟩) (extUpperBound u a b ⟨i + 1, hi⟩)
    else acc) n
private lemma ereal_mid_mem_of_ne {l u : EReal} (hlb : l ≠ ⊥) (hut : u ≠ ⊤) (hlu : l ≤ u) :
    l ≤ (((l.toReal + u.toReal) / 2 : ℝ) : EReal) ∧
      (((l.toReal + u.toReal) / 2 : ℝ) : EReal) ≤ u := by
  set lx := l.toReal; set ux := u.toReal
  have h1 : (lx : EReal) = l := EReal.coe_toReal (fun h ↦ hut (top_unique (h ▸ hlu))) hlb
  have h2 : (ux : EReal) = u := EReal.coe_toReal hut (fun h ↦ hlb (bot_unique (h ▸ hlu)))
  have hle : lx ≤ ux := EReal.coe_le_coe_iff.mp (by rwa [h1, h2])
  rw [← h1, ← h2, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]; exact ⟨by linarith, by linarith⟩
private lemma sum_tail_const_le {m lastIdx N : ℕ} (hLN : lastIdx ≤ N) (arr : ℕ → ℝ) (mid : ℝ) :
    let g := fun j ↦ if lastIdx ≤ j ∧ j < N then mid else arr j
    (∑ s ∈ Finset.univ.filter (fun s : Fin m ↦ (s : ℕ) + 1 < N),
        temporalPenalty 0 (g ((s : ℕ) + 1) - g (s : ℕ))) ≤
      (∑ s ∈ Finset.univ.filter (fun s : Fin m ↦ (s : ℕ) + 1 < lastIdx),
        temporalPenalty 0 (arr ((s : ℕ) + 1) - arr (s : ℕ))) + if 0 < lastIdx then 1 else 0 := by
  intro g
  have hpt (s : Fin m) (hs : (s : ℕ) + 1 < N) :
      temporalPenalty 0 (g ((s : ℕ) + 1) - g (s : ℕ)) ≤
        (if (s : ℕ) + 1 < lastIdx then temporalPenalty 0 (arr ((s : ℕ) + 1) - arr (s : ℕ))
          else 0) + (if (s : ℕ) + 1 = lastIdx then 1 else 0) := by
    by_cases h1 : (s : ℕ) + 1 < lastIdx
    · simp [h1, show (s : ℕ) + 1 ≠ lastIdx by omega, g, show ¬lastIdx ≤ (s : ℕ) + 1 by omega,
        show ¬lastIdx ≤ (s : ℕ) by omega]
    · by_cases h2 : (s : ℕ) + 1 = lastIdx
      · simp [h2, temporalPenalty_zero_le_one_local]
      · simp [h1, h2, g, show lastIdx ≤ (s : ℕ) + 1 ∧ (s : ℕ) + 1 < N by omega,
          show lastIdx ≤ (s : ℕ) ∧ (s : ℕ) < N by omega]
  refine (Finset.sum_le_sum fun s hs ↦ hpt s (Finset.mem_filter.mp hs).2).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter,
    show (Finset.univ.filter (fun s : Fin m ↦ (s : ℕ) + 1 < N)).filter
        (fun s : Fin m ↦ (s : ℕ) + 1 < lastIdx) =
        Finset.univ.filter (fun s : Fin m ↦ (s : ℕ) + 1 < lastIdx) by
      ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega]
  have h2 : (∑ s ∈ (Finset.univ.filter (fun s : Fin m ↦ (s : ℕ) + 1 < N)).filter
      (fun s : Fin m ↦ (s : ℕ) + 1 = lastIdx), (1 : ℝ)) ≤ if 0 < lastIdx then 1 else 0 := by
    split_ifs with hp
    · rw [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_le_one]
      exact Finset.card_le_one.mpr fun a ha b hb ↦ Fin.ext (by
        simp only [Finset.mem_filter] at ha hb; omega)
    · rw [Finset.sum_eq_zero fun s hs ↦ by simp only [Finset.mem_filter] at hs; omega]
  linarith
private def GreedyInv {T : ℕ} (ℓ u : Fin (T + 1) → ℝ) (a b n : ℕ) (hn : n ≤ b - a + 1)
    (st : L0GreedyState) : Prop :=
  ∃ hlast : st.lastIdx ≤ n,
    st.lBar = (Finset.Icc (⟨st.lastIdx, by omega⟩ : Fin (b - a + 2)) ⟨n, by omega⟩).sup
      (extLowerBound ℓ a b) ∧
    st.uBar = (Finset.Icc (⟨st.lastIdx, by omega⟩ : Fin (b - a + 2)) ⟨n, by omega⟩).inf
      (extUpperBound u a b) ∧ st.lBar ≤ st.uBar ∧
    (0 < n ∨ 0 < a → st.lBar ≠ ⊥ ∧ st.uBar ≠ ⊤) ∧
    (∀ (j : ℕ) (hj : j < st.lastIdx),
      extLowerBound ℓ a b ⟨j, by omega⟩ ≤ (st.arr j : EReal) ∧
        (st.arr j : EReal) ≤ extUpperBound u a b ⟨j, by omega⟩) ∧
    ((∑ s ∈ Finset.univ.filter (fun s : Fin (b - a + 1) ↦ (s : ℕ) + 1 < st.lastIdx),
        temporalPenalty 0 (st.arr ((s : ℕ) + 1) - st.arr (s : ℕ))) ≤
      (st.fBar : ℝ) - if 0 < st.lastIdx then 1 else 0) ∧
    (∀ φ : Fin (b - a + 2) → ℝ, IsDummyExtFeasible ℓ u a b φ →
      (st.fBar : ℝ) ≤ ∑ s ∈ Finset.univ.filter (fun s : Fin (b - a + 1) ↦ (s : ℕ) < st.lastIdx),
        temporalPenalty 0 (φ s.succ - φ s.castSucc))
private lemma l0Greedy_loop_inv {T : ℕ} {ℓ u : Fin (T + 1) → ℝ} (hℓu : ∀ t, ℓ t ≤ u t)
    {a b : ℕ} (hab : a < b) (hb : b ≤ T + 1) (n : ℕ) (hn : n ≤ b - a + 1) :
    GreedyInv ℓ u a b n hn (l0Run ℓ u a b n) := by
  induction n with
  | zero =>
    refine ⟨le_rfl, by simp [l0Run, l0GreedyInit, extLowerBound],
      by simp [l0Run, l0GreedyInit, extUpperBound], ?_,
      fun h ↦ by rcases h with h | ha <;> [omega; simp [l0Run, l0GreedyInit, ha]],
      fun _ h ↦ by simp [l0Run, l0GreedyInit] at h,
      by simp [l0Run, l0GreedyInit], fun _ _ ↦ by simp [l0Run, l0GreedyInit]⟩
    simp only [l0Run, l0GreedyInit]; split_ifs <;> simp
  | succ n ih =>
    have hinv := ih (by omega); set prev := l0Run ℓ u a b n
    obtain ⟨hlast, hlBar, huBar, hlu, hne_ih, harr_f, hub, hlb⟩ := hinv
    have hi_lt : n + 1 < b - a + 2 := by omega
    let kFin : Fin (b - a + 2) := ⟨n + 1, hi_lt⟩
    let lk := extLowerBound ℓ a b kFin; let uk := extUpperBound u a b kFin
    rw [show l0Run ℓ u a b (n + 1) = l0GreedyStep prev (n + 1) lk uk by
      dsimp only [l0Run]; simp only [hi_lt, ↓reduceDIte]; rfl]
    have hlk_uk : lk ≤ uk ∧ (n + 1 < b - a + 1 ∨ b < T + 1 → lk ≠ ⊥ ∧ uk ≠ ⊤) ∧
        (n + 1 = b - a + 1 ∧ ¬b < T + 1 → lk = ⊥ ∧ uk = ⊤) := by
      by_cases hlastk : n + 1 = b - a + 1
      · simp only [lk, uk, extLowerBound, extUpperBound, kFin, hlastk, show b - a + 1 ≠ 0 by omega,
          lt_irrefl, false_or, true_and, ↓reduceIte]; by_cases hbt : b < T + 1 <;> simp [hbt]
      · have han : a + (n + 1 - 1) < T + 1 := by omega
        simp only [lk, uk, extLowerBound, extUpperBound, kFin, show n + 1 ≠ 0 by omega, hlastk,
          ↓reduceIte, han, ↓reduceDIte, EReal.coe_le_coe_iff, hℓu _, false_and]
        exact ⟨trivial, fun _ ↦ ⟨(EReal.bot_lt_coe _).ne', (EReal.coe_lt_top _).ne⟩, False.elim⟩
    have hIcc_ins : Finset.Icc (⟨prev.lastIdx, by omega⟩ : Fin (b - a + 2)) kFin =
        insert kFin (Finset.Icc (⟨prev.lastIdx, by omega⟩ : Fin (b - a + 2)) ⟨n, by omega⟩) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Fin.le_def, Fin.ext_iff, kFin]; omega
    dsimp only [l0GreedyStep]; by_cases hov : max lk prev.lBar ≤ min uk prev.uBar
    · simp only [hov, ↓reduceIte]
      refine ⟨by dsimp only; omega, by dsimp only; rw [hIcc_ins, Finset.sup_insert, ← hlBar],
        by dsimp only; rw [hIcc_ins, Finset.inf_insert, ← huBar], hov, fun _ ↦ ?_, harr_f, hub, hlb⟩
      dsimp only; by_cases hna : 0 < n ∨ 0 < a
      · exact ⟨fun h ↦ (hne_ih hna).1 (le_bot_iff.mp ((le_max_right _ _).trans_eq h)),
          fun h ↦ (hne_ih hna).2 (top_le_iff.mp ((h.symm.trans_le (min_le_right _ _))))⟩
      · obtain ⟨h1, h2⟩ := hlk_uk.2.1 (Or.inl (by omega))
        exact ⟨fun h ↦ h1 (le_bot_iff.mp ((le_max_left _ _).trans_eq h)),
          fun h ↦ h2 (top_le_iff.mp (h.symm.trans_le (min_le_left _ _)))⟩
    · simp only [hov, ↓reduceIte]
      have hprev_ne : prev.lBar ≠ ⊥ ∧ prev.uBar ≠ ⊤ := hne_ih (by
        by_contra hna
        have hn0 : n = 0 ∧ a = 0 := by omega
        have h0 : prev.lBar = ⊥ ∧ prev.uBar = ⊤ := by
          simp [prev, hn0.1, hn0.2, l0Run, l0GreedyInit]
        rw [h0.1, h0.2, max_bot_right, min_top_right] at hov; exact hov hlk_uk.1)
      have hlk_ne : lk ≠ ⊥ ∧ uk ≠ ⊤ := hlk_uk.2.1 (by
        by_contra hc; push Not at hc; obtain ⟨h1, h2⟩ := hlk_uk.2.2 ⟨by omega, not_lt.mpr hc.2⟩
        rw [h1, h2, max_bot_left, min_top_left] at hov; exact hov hlu)
      have hmid_bd := ereal_mid_mem_of_ne hprev_ne.1 hprev_ne.2 hlu
      refine ⟨le_rfl, by simp [lk, kFin], by simp [uk, kFin], hlk_uk.1, fun _ ↦ hlk_ne, ?_, ?_, ?_⟩
      · intro j hj; dsimp only at hj ⊢; by_cases hjl : prev.lastIdx ≤ j
        · simp only [hjl, hj, and_self, ↓reduceIte]
          have hmem : (⟨j, by omega⟩ : Fin (b - a + 2)) ∈
              Finset.Icc ⟨prev.lastIdx, by omega⟩ ⟨n, by omega⟩ := by
            simp only [Finset.mem_Icc, Fin.le_def]; omega
          exact ⟨(hlBar ▸ Finset.le_sup (f := extLowerBound ℓ a b) hmem).trans hmid_bd.1,
            hmid_bd.2.trans (huBar ▸ Finset.inf_le (f := extUpperBound u a b) hmem)⟩
        · simp only [hjl, false_and, ↓reduceIte]; exact harr_f j (by omega)
      · dsimp only
        have htl := sum_tail_const_le (m := b - a + 1) (lastIdx := prev.lastIdx) (N := n + 1)
          (by omega) prev.arr ((prev.lBar.toReal + prev.uBar.toReal) / 2)
        simp only [show 0 < n + 1 by omega, ↓reduceIte, Nat.cast_add, Nat.cast_one]
        linarith [hub, htl]
      · intro φ hφ; dsimp only
        let F_old := Finset.univ.filter fun s : Fin (b - a + 1) ↦ (s : ℕ) < prev.lastIdx
        let F_new := Finset.univ.filter fun s : Fin (b - a + 1) ↦
          prev.lastIdx ≤ (s : ℕ) ∧ (s : ℕ) < n + 1
        rw [show (Finset.univ.filter fun s : Fin (b - a + 1) ↦ (s : ℕ) < n + 1) =
            F_old ∪ F_new by ext s; simp [F_old, F_new]; omega,
          Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ _ _ ↦ by omega),
          Nat.cast_add, Nat.cast_one]
        have hgap : (Finset.Icc (⟨prev.lastIdx, by omega⟩ : Fin (b - a + 2)) kFin).inf'
            (Finset.nonempty_Icc.mpr (Fin.le_def.mpr (by simp [kFin]; omega)))
            (extUpperBound u a b) <
          (Finset.Icc (⟨prev.lastIdx, by omega⟩ : Fin (b - a + 2)) kFin).sup'
            (Finset.nonempty_Icc.mpr (Fin.le_def.mpr (by simp [kFin]; omega)))
            (extLowerBound ℓ a b) := by
          rw [Finset.inf'_eq_inf, Finset.sup'_eq_sup, hIcc_ins, Finset.inf_insert,
            Finset.sup_insert, ← huBar, ← hlBar]; exact lt_of_not_ge hov
        linarith [hlb φ hφ, one_le_sum_temporalPenalty_zero_of_sup_gt_inf
          (τ₁ := ⟨prev.lastIdx, by omega⟩) (τ₂ := kFin)
          (Fin.lt_def.mpr (by simp [kFin]; omega)) hgap hφ]

/-- `l0GreedySolve` returns a feasible extended trajectory achieving `subproblemValueF 0`
(`prop_beta1`). -/
theorem l0GreedySolve_optimal {T : ℕ} {ℓ u : Fin (T + 1) → ℝ} (hℓu : ∀ t, ℓ t ≤ u t)
    {a b : ℕ} (hab : a < b) (hb : b ≤ T + 1) :
    IsDummyExtFeasible ℓ u a b (l0GreedySolve ℓ u a b).2 ∧
      dummyExtObj (l0GreedySolve ℓ u a b).2 = ((l0GreedySolve ℓ u a b).1 : ℝ) ∧
      ((l0GreedySolve ℓ u a b).1 : ℝ) = subproblemValueF 0 ℓ u a b := by
  have hrun : (List.range (b - a + 1)).foldl (fun acc i ↦
      if hi : i + 1 < b - a + 2 then l0GreedyStep acc (i + 1)
        (extLowerBound ℓ a b ⟨i + 1, hi⟩) (extUpperBound u a b ⟨i + 1, hi⟩)
      else acc) (l0GreedyInit a) = l0Run ℓ u a b (b - a + 1) :=
    foldl_range_eq_rec _ _ (b - a + 1)
  have hinv := l0Greedy_loop_inv hℓu hab hb (b - a + 1) le_rfl; set st := l0Run ℓ u a b (b - a + 1)
  obtain ⟨hlast, hlBar, huBar, hlu, hne_st, harr_f, hub, hlb⟩ := hinv
  have hmid_bd := ereal_mid_mem_of_ne (hne_st (Or.inl (by omega))).1
    (hne_st (Or.inl (by omega))).2 hlu
  let mid := (st.lBar.toReal + st.uBar.toReal) / 2
  have hsol_eq : (l0GreedySolve ℓ u a b).2 = fun k : Fin (b - a + 2) ↦
      if st.lastIdx ≤ (k : ℕ) ∧ (k : ℕ) < b - a + 2 then mid else st.arr (k : ℕ) := by
    ext k; dsimp only [l0GreedySolve]; rw [hrun]; dsimp only [l0GreedyFinish]
    have hk := k.isLt; simp only [mid, show (k : ℕ) ≤ b - a + 1 by omega, hk, and_true]
  have hfBar_eq : (l0GreedySolve ℓ u a b).1 = st.fBar := by
    dsimp only [l0GreedySolve]; rw [hrun]; rfl
  have hfeas : IsDummyExtFeasible ℓ u a b (l0GreedySolve ℓ u a b).2 := by
    rw [hsol_eq]; intro k; simp only [k.isLt, and_true]; by_cases hk : st.lastIdx ≤ (k : ℕ)
    · simp only [hk, ↓reduceIte]
      have hmem : k ∈ Finset.Icc ⟨st.lastIdx, by omega⟩ ⟨b - a + 1, by omega⟩ := by
        simp only [Finset.mem_Icc, Fin.le_def]; omega
      exact ⟨(hlBar ▸ Finset.le_sup (f := extLowerBound ℓ a b) hmem).trans hmid_bd.1,
        hmid_bd.2.trans (huBar ▸ Finset.inf_le (f := extUpperBound u a b) hmem)⟩
    · simp only [hk, ↓reduceIte]; exact harr_f (k : ℕ) (by omega)
  have hobj_le : dummyExtObj (l0GreedySolve ℓ u a b).2 ≤ (st.fBar : ℝ) := by
    rw [hsol_eq, dummyExtObj]
    have htl := sum_tail_const_le (m := b - a + 1) (lastIdx := st.lastIdx) (N := b - a + 2)
      (by omega) st.arr mid
    rw [Finset.filter_true_of_mem fun s : Fin (b - a + 1) ↦ fun _ ↦ by omega] at htl
    exact htl.trans (by linarith [hub])
  have hlb_all : ∀ φ : Fin (b - a + 2) → ℝ, IsDummyExtFeasible ℓ u a b φ →
      (st.fBar : ℝ) ≤ dummyExtObj φ := fun φ hφ ↦
    (hlb φ hφ).trans (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ temporalPenalty_nonneg le_rfl _)
  have hobj_eq : dummyExtObj (l0GreedySolve ℓ u a b).2 = (st.fBar : ℝ) :=
    le_antisymm hobj_le (hlb_all _ hfeas)
  have hval_eq : (st.fBar : ℝ) = subproblemValueF 0 ℓ u a b := by
    rw [← dummyExtValue_eq_subproblemValueF hℓu a b, dummyExtValue]
    simp only [hab, hb, and_self, ↓reduceIte]
    exact le_antisymm
      (le_csInf ⟨_, _, hfeas, rfl⟩ (by rintro _ ⟨φ, hφ, rfl⟩; exact hlb_all φ hφ))
      (hobj_eq ▸ csInf_le ⟨0, by
        rintro _ ⟨_, _, rfl⟩
        exact Finset.sum_nonneg fun _ _ ↦ temporalPenalty_nonneg le_rfl _⟩ ⟨_, hfeas, rfl⟩)
  rw [hfBar_eq]; exact ⟨hfeas, hobj_eq, hval_eq⟩

/-- Projected subinterval trajectory from `l0GreedySolve` achieves `subproblemValueF 0 ℓ u a b`. -/
theorem l0GreedySolve_subinterval_optimal {T : ℕ} {ℓ u : Fin (T + 1) → ℝ}
    (hℓu : ∀ t, ℓ t ≤ u t) {a b : ℕ} (hab : a < b) (hb : b ≤ T + 1) :
    let θ := extToSubinterval T a b (l0GreedySolve ℓ u a b).2
    IsSubintervalFeasible ℓ u a b θ ∧ subproblemObjF 0 a b θ = subproblemValueF 0 ℓ u a b := by
  obtain ⟨hfeas, hobj, hval⟩ := l0GreedySolve_optimal hℓu hab hb
  obtain ⟨hsub, hle⟩ := extToSubinterval_feasible_and_le hab hb hfeas
  exact ⟨hsub,
    le_antisymm (hle.trans_eq (hobj.trans hval)) (subproblemValueF_le_obj le_rfl hb hsub)⟩

/-- Single-pass prefix scan from $a$ across $t = a, \dots, T$ (`prop_beta1`). -/
noncomputable def l0GreedyPrefixScan {T : ℕ} (ℓ u : Fin (T + 1) → ℝ) (a : ℕ) :
    ℕ → ℕ × (Fin (T + 1) → ℝ) :=
  let states : ℕ → L0GreedyState := fun d ↦ (List.range d).foldl (fun acc i ↦
    if hi : a + i < T + 1 then l0GreedyStep acc (i + 1) (ℓ ⟨a + i, hi⟩ : EReal)
      (u ⟨a + i, hi⟩ : EReal) else acc) (l0GreedyInit a)
  fun b₀ ↦ if b₀ ≤ a ∨ T + 1 < b₀ then (0, fun _ ↦ 0) else
    let d := b₀ - a
    let res := l0GreedyFinish (l0GreedyStep (states d) (d + 1)
      (if b₀ < T + 1 then 0 else ⊥) (if b₀ < T + 1 then 0 else ⊤)) (d + 1)
    (res.1, extToSubinterval T a b₀ res.2)
/-- Evaluates `subproblemValueF 0 ℓ u a b` for all $0 \le a < b \le T + 1$ via prefix scans. -/
noncomputable def computeL0SubproblemTable (T : ℕ) (ℓ u : Fin (T + 1) → ℝ) (a b : ℕ) : ℝ :=
  if a < b ∧ b ≤ T + 1 then ((l0GreedyPrefixScan ℓ u a b).1 : ℝ) else 0
/-- Total inner-loop step count of `computeL0SubproblemTable` across all $a \in \{0, \dots, T\}$. -/
def l0TableSteps (T : ℕ) : ℕ := ∑ a : Fin (T + 1), (T + 1 - (a : ℕ))

/-- Single-pass prefix extraction yields optimal value and trajectory at every
$b_0 \in (a, T + 1]$. -/
theorem l0GreedyPrefixScan_optimal {T : ℕ} {ℓ u : Fin (T + 1) → ℝ} (hℓu : ∀ t, ℓ t ≤ u t)
    {a b₀ : ℕ} (hab : a < b₀) (hb₀ : b₀ ≤ T + 1) :
    ((l0GreedyPrefixScan ℓ u a b₀).1 : ℝ) = subproblemValueF 0 ℓ u a b₀ ∧
      IsSubintervalFeasible ℓ u a b₀ (l0GreedyPrefixScan ℓ u a b₀).2 ∧
      subproblemObjF 0 a b₀ (l0GreedyPrefixScan ℓ u a b₀).2 = subproblemValueF 0 ℓ u a b₀ := by
  have hpref : ∀ n : ℕ, n ≤ b₀ - a →
      (List.range n).foldl (fun acc i ↦ if hi : i + 1 < b₀ - a + 2 then
        l0GreedyStep acc (i + 1) (extLowerBound ℓ a b₀ ⟨i + 1, hi⟩)
          (extUpperBound u a b₀ ⟨i + 1, hi⟩) else acc)
        (l0GreedyInit a) =
      (List.range n).foldl (fun acc i ↦ if hi : a + i < T + 1 then l0GreedyStep acc (i + 1)
        (ℓ ⟨a + i, hi⟩ : EReal) (u ⟨a + i, hi⟩ : EReal) else acc) (l0GreedyInit a) := by
    intro n; induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro hn; rw [List.range_succ, List.foldl_append, List.foldl_append, List.foldl_cons,
        List.foldl_cons, List.foldl_nil, List.foldl_nil, ih (by omega)]
      have hi1 : n + 1 < b₀ - a + 2 := by omega
      have hi2 : a + n < T + 1 := by omega
      have hi3 : a + (n + 1 - 1) < T + 1 := by omega
      simp only [hi1, hi2, ↓reduceDIte, extLowerBound, extUpperBound,
        show n + 1 ≠ 0 by omega, show n + 1 ≠ b₀ - a + 1 by omega, ↓reduceIte, hi3]
      rw [show (⟨a + (n + 1 - 1), hi3⟩ : Fin (T + 1)) = ⟨a + n, hi2⟩ from Fin.ext (by simp)]
  have hmatch : l0GreedyPrefixScan ℓ u a b₀ =
      ((l0GreedySolve ℓ u a b₀).1, extToSubinterval T a b₀ (l0GreedySolve ℓ u a b₀).2) := by
    simp only [l0GreedyPrefixScan, show ¬(b₀ ≤ a ∨ T + 1 < b₀) by omega, ↓reduceIte, l0GreedySolve]
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, hpref _ le_rfl]
    have hi1 : b₀ - a + 1 < b₀ - a + 2 := by omega
    simp only [hi1, ↓reduceDIte, extLowerBound, extUpperBound,
      show b₀ - a + 1 ≠ 0 by omega, ↓reduceIte]
  rw [hmatch]
  exact ⟨(l0GreedySolve_optimal hℓu hab hb₀).2.2, l0GreedySolve_subinterval_optimal hℓu hab hb₀⟩

/-- `computeL0SubproblemTable` computes `subproblemValueF 0 ℓ u a b` for $0 \le a < b \le T + 1$. -/
theorem computeL0SubproblemTable_eq_subproblemValueF {T : ℕ} {ℓ u : Fin (T + 1) → ℝ}
    (hℓu : ∀ t, ℓ t ≤ u t) {a b : ℕ} (hab : a < b) (hb : b ≤ T + 1) :
    computeL0SubproblemTable T ℓ u a b = subproblemValueF 0 ℓ u a b := by
  simp only [computeL0SubproblemTable, hab, hb, and_self, ↓reduceIte]
  exact (l0GreedyPrefixScan_optimal hℓu hab hb).1

/-- Computing `subproblemValueF 0 ℓ u a b` for all $0 \le a < b \le T + 1$ takes $\le (T + 1)^2$
steps. -/
theorem l0TableSteps_le (T : ℕ) : l0TableSteps T ≤ (T + 1) ^ 2 :=
  (Finset.sum_le_sum fun a : Fin (T + 1) ↦ fun _ ↦ Nat.sub_le (T + 1) (a : ℕ)).trans_eq <| by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, sq]


end Papers.arxiv_2307_13750
