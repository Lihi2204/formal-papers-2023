module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darij Grinberg, "Commutator nilpotency for
   somewhere-to-below shuffles", arXiv:2309.05340v2, https://arxiv.org/abs/2309.05340v2. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2309_05340/README.md.
-/

public import Papers.arxiv_2309_05340.Basic

import Papers.arxiv_2309_05340.QuadraticIdentities
import Papers.arxiv_2309_05340.RightBound

/-!
# Counterexamples and lifted commutator bounds for `t_{n-1}` and `t_{n-2}`

This module formalizes Section 8.4 of Darij Grinberg's *Commutator nilpotency for
somewhere-to-below shuffles* (`arXiv:2309.05340v2`) under standard Lean axioms.

We prove concrete counterexamples in `ℤ[S_4]` and `ℤ[S_6]` demonstrating that the index
restriction `i_1, …, i_m ∈ [j]` in the right nilpotency bound cannot be omitted in general,
deduce non-triviality of commutators in `ℤ[S_4]` and `ℤ[S_6]`, and establish the lifted
annihilation identities for `j = n - 1` and `j = n - 2` where the restriction can be dropped.

## Main declarations

* `counterexample_four`: `[t_3, t_2] * [t_1, t_2] ≠ 0` in `ℤ[S_4]`.
* `counterexample_six`: `[t_1, t_3] * [t_5, t_3] * [t_4, t_3] * [t_1, t_3] ≠ 0` in `ℤ[S_6]`.
* `lie_somewhereToBelow_ne_zero_four`, `lie_somewhereToBelow_ne_zero_six`: concrete non-vanishing
  of commutators in `ℤ[S_4]` and `ℤ[S_6]`.
* `lie_sub_one_mul_lie_sub_one`: `[t_u, t_{n-1}] * [t_v, t_{n-1}] = 0` for `n ≥ 2` and
  `u, v ∈ [n]`.
* `lie_sub_two_mul_lie_simpleTransposition`: `[t_i, t_{n-2}] * [s_{n-1}, s_{n-2}] = 0` for
  `n ≥ 3` and `i ∈ [n - 2]`.
* `lie_sub_two_mul_lie_sub_one_sub_two`: `[t_i, t_{n-2}] * [t_{n-1}, t_{n-2}] = 0` for `n ≥ 3`
  and `i ∈ [n]`.
* `lie_sub_two_triple_eq_zero`: `[t_u, t_{n-2}] * [t_v, t_{n-2}] * [t_w, t_{n-2}] = 0` for
  `n ≥ 3` and `u, v, w ∈ [n]`.

## Source correspondence

* Section 8.4 (Remark on lifting `i_r ≤ j`): `counterexample_four`, `counterexample_six`.
* Section 8.4 (`cor.titn-1`): `lie_sub_one_mul_lie_sub_one`.
* Section 8.4 (`prop.tn-2-three`): `lie_sub_two_mul_lie_simpleTransposition`,
  `lie_sub_two_mul_lie_sub_one_sub_two`, `lie_sub_two_triple_eq_zero`.

## Formalization Notes

All statements in Section 8.4 hold as written. In the proof sketch of `prop.tn-2-three` (c),
after reducing to `v, w ∈ [n - 2]` with `u ∈ [n - 1]`, the text cites `thm.right-bound` to claim
`[t_u, t_{n-2}] * [t_v, t_{n-2}] = 0`, which fails for `n = 4`, `u = 3`, `v = 1` by
`counterexample_four`. Applying `thm.right-bound` instead to `[t_v, t_{n-2}] * [t_w, t_{n-2}] = 0`
proves the triple product identity directly. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2309_05340

section Counterexamples

private noncomputable def evalAct {n : ℕ} {α : Type*} (act : Equiv.Perm (Fin n) → α → α)
    (x : MonoidAlgebra ℤ (Equiv.Perm (Fin n))) (f : α → ℤ) (a : α) : ℤ :=
  x.coeff.sum fun σ c ↦ c * f (act σ a)

private theorem evalAct_zero {n : ℕ} {α : Type*} (act : Equiv.Perm (Fin n) → α → α)
    (f : α → ℤ) (a : α) : evalAct act 0 f a = 0 := by simp [evalAct]

private theorem evalAct_add {n : ℕ} {α : Type*} (act : Equiv.Perm (Fin n) → α → α)
    (x y : MonoidAlgebra ℤ (Equiv.Perm (Fin n))) (f : α → ℤ) (a : α) :
    evalAct act (x + y) f a = evalAct act x f a + evalAct act y f a := by
  simp only [evalAct, MonoidAlgebra.coeff_add]
  exact Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)

private theorem evalAct_sub {n : ℕ} {α : Type*} (act : Equiv.Perm (Fin n) → α → α)
    (x y : MonoidAlgebra ℤ (Equiv.Perm (Fin n))) (f : α → ℤ) (a : α) :
    evalAct act (x - y) f a = evalAct act x f a - evalAct act y f a := by
  have hneg : evalAct act (-y) f a = -evalAct act y f a :=
    eq_neg_of_add_eq_zero_left (by rw [← evalAct_add, neg_add_cancel, evalAct_zero])
  rw [sub_eq_add_neg, evalAct_add, hneg, sub_eq_add_neg]

private theorem evalAct_single {n : ℕ} {α : Type*} (act : Equiv.Perm (Fin n) → α → α)
    (σ : Equiv.Perm (Fin n)) (c : ℤ) (f : α → ℤ) (a : α) :
    evalAct act (MonoidAlgebra.single σ c) f a = c * f (act σ a) := by simp [evalAct]

private theorem evalAct_sum {n : ℕ} {α ι : Type*} (act : Equiv.Perm (Fin n) → α → α)
    (s : Finset ι) (g : ι → MonoidAlgebra ℤ (Equiv.Perm (Fin n))) (f : α → ℤ) (a : α) :
    evalAct act (∑ i ∈ s, g i) f a = ∑ i ∈ s, evalAct act (g i) f a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [evalAct_zero]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, evalAct_add, ih]

private theorem evalAct_mul {n : ℕ} {α : Type*} (act : Equiv.Perm (Fin n) → α → α)
    (h_mul : ∀ σ τ a, act (σ * τ) a = act σ (act τ a))
    (x y : MonoidAlgebra ℤ (Equiv.Perm (Fin n))) (f : α → ℤ) (a : α) :
    evalAct act (x * y) f a = evalAct act y (evalAct act x f) a := by
  induction x using MonoidAlgebra.induction_linear generalizing f a with
  | zero =>
    rw [zero_mul, evalAct_zero, show evalAct act 0 f = fun _ ↦ 0 from funext (evalAct_zero act f)]
    simp [evalAct]
  | add x₁ x₂ hx₁ hx₂ =>
    rw [add_mul, evalAct_add, hx₁, hx₂,
      show evalAct act (x₁ + x₂) f = fun b ↦ evalAct act x₁ f b + evalAct act x₂ f b from
        funext fun b ↦ evalAct_add act x₁ x₂ f b]
    simp only [evalAct, mul_add, Finsupp.sum_add]
  | single σ c =>
    induction y using MonoidAlgebra.induction_linear with
    | zero => rw [mul_zero, evalAct_zero, evalAct_zero]
    | add y₁ y₂ hy₁ hy₂ => rw [mul_add, evalAct_add, hy₁, hy₂, evalAct_add]
    | single τ d =>
      rw [MonoidAlgebra.single_mul_single, evalAct_single, evalAct_single, evalAct_single, h_mul]
      ring

private theorem evalAct_mul_fun {n : ℕ} {α : Type*} (act : Equiv.Perm (Fin n) → α → α)
    (h_mul : ∀ σ τ a, act (σ * τ) a = act σ (act τ a))
    (x y : MonoidAlgebra ℤ (Equiv.Perm (Fin n))) (f : α → ℤ) :
    evalAct act (x * y) f = evalAct act y (evalAct act x f) :=
  funext (evalAct_mul act h_mul x y f)

private theorem evalAct_lie {n : ℕ} {α : Type*} (act : Equiv.Perm (Fin n) → α → α)
    (h_mul : ∀ σ τ a, act (σ * τ) a = act σ (act τ a))
    (x y : MonoidAlgebra ℤ (Equiv.Perm (Fin n))) (f : α → ℤ) (a : α) :
    evalAct act ⁅x, y⁆ f a =
      evalAct act y (evalAct act x f) a - evalAct act x (evalAct act y f) a := by
  rw [Ring.lie_def, evalAct_sub, evalAct_mul act h_mul, evalAct_mul act h_mul]

private theorem sum_range_eq_list_map (m : ℕ) (f : ℕ → ℤ) :
    ∑ k ∈ Finset.range m, f k = ((List.range m).map f).sum := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.sum_append, ih]; simp

private def cycFun (n v w : ℕ) (x : Fin n) : Fin n :=
  if h : 1 ≤ v ∧ v ≤ w ∧ w ≤ n then
    if x.val < v - 1 then x
    else if hlt : x.val < w - 1 then ⟨x.val + 1, by have := h; omega⟩
    else if x.val = w - 1 then ⟨v - 1, by have := h; omega⟩
    else x
  else x

private theorem cycIcc_eq_cycFun {n v w : ℕ} (x : Fin n) : cycIcc n v w x = cycFun n v w x := by
  rw [cycFun]
  split_ifs with h h1 h2 heq
  · exact cycIcc_apply_lt h.1 h.2.1 h.2.2 h1
  · exact cycIcc_apply_of_le_of_lt h.1 h.2.1 h.2.2 (by omega) h2
  · rw [(Fin.ext heq : x = ⟨w - 1, by omega⟩)]; exact cycIcc_apply_right h.1 h.2.1 h.2.2
  · exact cycIcc_apply_gt h.1 h.2.1 h.2.2 (by omega)
  · exact cycIcc_apply_of_not h x

private def stepT4 (ℓ : ℕ) (f : Fin 4 → ℤ) (a : Fin 4) : ℤ :=
  ((List.range (5 - ℓ)).map fun d ↦ f (cycFun 4 ℓ (ℓ + d) a)).sum

private def stepComm4 (a b : ℕ) (f : Fin 4 → ℤ) (x : Fin 4) : ℤ :=
  stepT4 b (stepT4 a f) x - stepT4 a (stepT4 b f) x

private theorem evalAct_somewhereToBelow4 (ℓ : ℕ) (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ 4)
    (f : Fin 4 → ℤ) (a : Fin 4) :
    evalAct (fun σ (x : Fin 4) ↦ σ x) (somewhereToBelow ℤ 4 ℓ) f a = stepT4 ℓ f a := by
  rw [somewhereToBelow_eq_sum ℤ h1 h2, evalAct_sum]
  simp only [evalAct_single, one_mul, cycIcc_eq_cycFun]
  have hIco : Finset.Icc ℓ 4 = Finset.Ico ℓ (ℓ + (5 - ℓ)) := by
    ext w; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [hIco, Finset.sum_Ico_eq_sum_range, show ℓ + (5 - ℓ) - ℓ = 5 - ℓ by omega,
    sum_range_eq_list_map, stepT4]

private theorem evalAct_lie4 (a b : ℕ) (ha1 : 1 ≤ a) (ha2 : a ≤ 4)
    (hb1 : 1 ≤ b) (hb2 : b ≤ 4) (f : Fin 4 → ℤ) (x : Fin 4) :
    evalAct (fun σ (x : Fin 4) ↦ σ x)
        ⁅somewhereToBelow ℤ 4 a, somewhereToBelow ℤ 4 b⁆ f x = stepComm4 a b f x := by
  rw [evalAct_lie _ (fun _ _ _ ↦ rfl),
    show evalAct (fun σ (x : Fin 4) ↦ σ x) (somewhereToBelow ℤ 4 a) f = stepT4 a f from
      funext (evalAct_somewhereToBelow4 a ha1 ha2 f),
    show evalAct (fun σ (x : Fin 4) ↦ σ x) (somewhereToBelow ℤ 4 b) f = stepT4 b f from
      funext (evalAct_somewhereToBelow4 b hb1 hb2 f),
    evalAct_somewhereToBelow4 b hb1 hb2, evalAct_somewhereToBelow4 a ha1 ha2, stepComm4]

/-- Counterexample in `ℤ[S_4]` showing that `right_bound` fails without `i_r ≤ j`:
`[t_3, t_2] * [t_1, t_2] ≠ 0`. -/
theorem counterexample_four :
    ⁅somewhereToBelow ℤ 4 3, somewhereToBelow ℤ 4 2⁆ *
      ⁅somewhereToBelow ℤ 4 1, somewhereToBelow ℤ 4 2⁆ ≠ 0 := by
  intro hzero
  let f0 : Fin 4 → ℤ := fun x ↦ if x = 2 then 1 else 0
  have heval := congrArg (fun z ↦ evalAct (fun σ (x : Fin 4) ↦ σ x) z f0 0) hzero
  rw [evalAct_zero, evalAct_mul _ (fun _ _ _ ↦ rfl),
    show evalAct (fun σ (x : Fin 4) ↦ σ x) ⁅somewhereToBelow ℤ 4 3, somewhereToBelow ℤ 4 2⁆ f0 =
      stepComm4 3 2 f0 from
        funext (evalAct_lie4 3 2 (by omega) (by omega) (by omega) (by omega) f0),
    evalAct_lie4 1 2 (by omega) (by omega) (by omega) (by omega)] at heval
  have hval : stepComm4 1 2 (stepComm4 3 2 f0) 0 = -18 := by decide
  omega

/-- Concrete non-vanishing of `[t_1, t_2]` in `ℤ[S_4]`, witnessing that the commutator nilpotency
results act on genuinely non-zero commutators. -/
theorem lie_somewhereToBelow_ne_zero_four :
    ⁅somewhereToBelow ℤ 4 1, somewhereToBelow ℤ 4 2⁆ ≠ 0 := by
  intro h
  exact counterexample_four (by rw [h, mul_zero])

private def getGrid (v : List ℤ) (p : Fin 6 × Fin 6) : ℤ := v.getD (6 * p.1.val + p.2.val) 0

private def stepT6 (ℓ : ℕ) (v : List ℤ) : List ℤ :=
  (List.finRange 36).map fun k ↦
    let p : Fin 6 × Fin 6 := (⟨k.val / 6, by omega⟩, ⟨k.val % 6, by omega⟩)
    ((List.range (7 - ℓ)).map fun d ↦
      getGrid v (cycFun 6 ℓ (ℓ + d) p.1, cycFun 6 ℓ (ℓ + d) p.2)).sum

private def stepComm6 (a b : ℕ) (v : List ℤ) : List ℤ :=
  List.zipWith (· - ·) (stepT6 b (stepT6 a v)) (stepT6 a (stepT6 b v))

private theorem getGrid_stepT6 (ℓ : ℕ) (v : List ℤ) (p : Fin 6 × Fin 6) :
    getGrid (stepT6 ℓ v) p = ((List.range (7 - ℓ)).map fun d ↦
      getGrid v (cycFun 6 ℓ (ℓ + d) p.1, cycFun 6 ℓ (ℓ + d) p.2)).sum := by
  have hidx : 6 * p.1.val + p.2.val < 36 := by omega
  have hp1 : (6 * p.1.val + p.2.val) / 6 = p.1.val := by omega
  have hp2 : (6 * p.1.val + p.2.val) % 6 = p.2.val := by omega
  simp only [getGrid, List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_getElem (by simp [stepT6]; omega)]
  simp [stepT6, hp1, hp2, getGrid]

private theorem getGrid_stepComm6 (a b : ℕ) (v : List ℤ) (p : Fin 6 × Fin 6) :
    getGrid (stepComm6 a b v) p =
      getGrid (stepT6 b (stepT6 a v)) p - getGrid (stepT6 a (stepT6 b v)) p := by
  have hlen1 : (stepT6 b (stepT6 a v)).length = 36 := by simp [stepT6]
  have hlen2 : (stepT6 a (stepT6 b v)).length = 36 := by simp [stepT6]
  have hidx : 6 * p.1.val + p.2.val < 36 := by omega
  simp only [getGrid, stepComm6, List.getD_eq_getElem?_getD, List.getElem?_zipWith]
  rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)]; rfl

private theorem evalAct_somewhereToBelow6 (ℓ : ℕ) (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ 6)
    (v : List ℤ) (p : Fin 6 × Fin 6) :
    evalAct (fun (σ : Equiv.Perm (Fin 6)) (q : Fin 6 × Fin 6) ↦ (σ q.1, σ q.2))
        (somewhereToBelow ℤ 6 ℓ) (getGrid v) p = getGrid (stepT6 ℓ v) p := by
  rw [somewhereToBelow_eq_sum ℤ h1 h2, evalAct_sum]
  simp only [evalAct_single, one_mul, cycIcc_eq_cycFun]
  have hIco : Finset.Icc ℓ 6 = Finset.Ico ℓ (ℓ + (7 - ℓ)) := by
    ext w; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [hIco, Finset.sum_Ico_eq_sum_range, show ℓ + (7 - ℓ) - ℓ = 7 - ℓ by omega,
    sum_range_eq_list_map, getGrid_stepT6]

private theorem evalAct_lie6 (a b : ℕ) (ha1 : 1 ≤ a) (ha2 : a ≤ 6)
    (hb1 : 1 ≤ b) (hb2 : b ≤ 6) (v : List ℤ) (p : Fin 6 × Fin 6) :
    evalAct (fun (σ : Equiv.Perm (Fin 6)) (q : Fin 6 × Fin 6) ↦ (σ q.1, σ q.2))
        ⁅somewhereToBelow ℤ 6 a, somewhereToBelow ℤ 6 b⁆ (getGrid v) p =
      getGrid (stepComm6 a b v) p := by
  rw [evalAct_lie _ (fun _ _ _ ↦ rfl)]
  let act : Equiv.Perm (Fin 6) → Fin 6 × Fin 6 → Fin 6 × Fin 6 := fun σ q ↦ (σ q.1, σ q.2)
  rw [show evalAct act (somewhereToBelow ℤ 6 a) (getGrid v) = getGrid (stepT6 a v) from
      funext (evalAct_somewhereToBelow6 a ha1 ha2 v),
    show evalAct act (somewhereToBelow ℤ 6 b) (getGrid v) = getGrid (stepT6 b v) from
      funext (evalAct_somewhereToBelow6 b hb1 hb2 v),
    evalAct_somewhereToBelow6 b hb1 hb2, evalAct_somewhereToBelow6 a ha1 ha2, getGrid_stepComm6]

private theorem evalAct_lie6_eq {a b : ℕ} (ha1 : 1 ≤ a) (ha2 : a ≤ 6) (hb1 : 1 ≤ b)
    (hb2 : b ≤ 6) {v w : List ℤ} (h : stepComm6 a b v = w) :
    evalAct (fun (σ : Equiv.Perm (Fin 6)) (q : Fin 6 × Fin 6) ↦ (σ q.1, σ q.2))
      ⁅somewhereToBelow ℤ 6 a, somewhereToBelow ℤ 6 b⁆ (getGrid v) = getGrid w :=
  h ▸ funext (evalAct_lie6 a b ha1 ha2 hb1 hb2 v)

/-- Counterexample in `ℤ[S_6]` showing that `right_bound` fails without `i_r ≤ j`:
`[t_1, t_3] * [t_5, t_3] * [t_4, t_3] * [t_1, t_3] ≠ 0`. -/
theorem counterexample_six :
    ⁅somewhereToBelow ℤ 6 1, somewhereToBelow ℤ 6 3⁆ *
      ⁅somewhereToBelow ℤ 6 5, somewhereToBelow ℤ 6 3⁆ *
      ⁅somewhereToBelow ℤ 6 4, somewhereToBelow ℤ 6 3⁆ *
      ⁅somewhereToBelow ℤ 6 1, somewhereToBelow ℤ 6 3⁆ ≠ 0 := by
  intro hzero
  let v0 : List ℤ := List.replicate 16 0 ++ 1 :: List.replicate 19 0
  let v1 : List ℤ :=
    [0, 0, 0, 0, 0, 0, 0, 0, 6, 4, 2, 0, 0, 0, 0, -2, -1, 0,
     0, 0, -2, 0, -1, 0, 0, 0, -2, -1, 0, 0, 0, 0, -2, -1, 0, 0]
  let v2 : List ℤ :=
    [0, 0, 0, 0, 0, 0, 0, 0, 0, -4, 2, 2, 0, 0, 0, 2, -1, -1,
     0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0, 1, -1, 0]
  let v3 : List ℤ :=
    [0, 0, 0, 0, 0, 0, 0, 0, 36, -12, -12, -12, 0, 0, 0, 0, 0, 0,
     0, 0, -12, 0, 6, 6, 0, 0, -12, 6, 0, 6, 0, 0, -12, 6, 6, 0]
  have hv1 : stepComm6 1 3 v0 = v1 := by decide
  have hv2 : stepComm6 5 3 v1 = v2 := by decide
  have hv3 : stepComm6 4 3 v2 = v3 := by decide
  have hv4 : getGrid (stepComm6 1 3 v3) (0, 1) = 576 := by decide
  let act : Equiv.Perm (Fin 6) → Fin 6 × Fin 6 → Fin 6 × Fin 6 := fun σ q ↦ (σ q.1, σ q.2)
  have heval := congrArg (fun z ↦ evalAct act z (getGrid v0) (0, 1)) hzero
  simp only [evalAct_zero, evalAct_mul_fun act (fun _ _ _ ↦ rfl)] at heval
  rw [evalAct_lie6_eq (by omega) (by omega) (by omega) (by omega) hv1,
    evalAct_lie6_eq (by omega) (by omega) (by omega) (by omega) hv2,
    evalAct_lie6_eq (by omega) (by omega) (by omega) (by omega) hv3,
    evalAct_lie6 1 3 (by omega) (by omega) (by omega) (by omega) v3, hv4] at heval
  omega

/-- Concrete non-vanishing of `[t_1, t_3]` in `ℤ[S_6]`. -/
theorem lie_somewhereToBelow_ne_zero_six :
    ⁅somewhereToBelow ℤ 6 1, somewhereToBelow ℤ 6 3⁆ ≠ 0 := by
  intro h
  exact counterexample_six (by rw [h, mul_zero])

end Counterexamples

section LiftedIdentities

/-- Lifted product annihilation `[t_u, t_{n-1}] * [t_v, t_{n-1}] = 0` for `n ≥ 2` and
`u, v ∈ [n]`. -/
theorem lie_sub_one_mul_lie_sub_one (k : Type*) [CommRing k] {n u v : ℕ}
    (hn : 2 ≤ n) (hu1 : 1 ≤ u) (hun : u ≤ n) (hv1 : 1 ≤ v) (hvn : v ≤ n) :
    ⁅somewhereToBelow k n u, somewhereToBelow k n (n - 1)⁆ *
      ⁅somewhereToBelow k n v, somewhereToBelow k n (n - 1)⁆ = 0 := by
  rcases eq_or_lt_of_le hun with hu_eq | hu_lt
  · rw [hu_eq, somewhereToBelow_last k (by omega)]; simp [Ring.lie_def]
  · rcases eq_or_lt_of_le hvn with hv_eq | hv_lt
    · rw [hv_eq, somewhereToBelow_last k (by omega)]; simp [Ring.lie_def]
    · have h := list_prod_lie_eq_zero_of_two_mul_ge k (n := n) (j := n - 1) (by omega) (by omega)
        [u, v] (fun i hi ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
          rcases hi with rfl | rfl <;> omega) (by simp; omega)
      simpa using h

private theorem st_eq_left (n i : ℕ) (hi1 : 1 ≤ i) (hi2 : i < n) {y : Fin n}
    (hy : y.val = i - 1) : simpleTransposition n i y = ⟨i, hi2⟩ :=
  (Fin.ext hy : y = ⟨i - 1, by omega⟩) ▸ simpleTransposition_apply_left hi1 hi2

private theorem st_eq_right (n i : ℕ) (hi1 : 1 ≤ i) (hi2 : i < n) {y : Fin n}
    (hy : y.val = i) : simpleTransposition n i y = ⟨i - 1, by omega⟩ :=
  (Fin.ext hy : y = ⟨i, hi2⟩) ▸ simpleTransposition_apply_right hi1 hi2

private theorem st_eq_ne (n i : ℕ) (hi1 : 1 ≤ i) (hi2 : i < n) {y : Fin n}
    (hy1 : y.val ≠ i - 1) (hy2 : y.val ≠ i) : simpleTransposition n i y = y :=
  simpleTransposition_apply_of_ne hi1 hi2 hy1 hy2

private theorem simpleTransposition_braid {n m : ℕ} (hm1 : 1 ≤ m) (hm2 : m + 2 ≤ n) :
    simpleTransposition n m * simpleTransposition n (m + 1) * simpleTransposition n m =
      simpleTransposition n (m + 1) * simpleTransposition n m * simpleTransposition n (m + 1) := by
  refine Equiv.ext fun x ↦ ?_
  simp only [Equiv.Perm.mul_apply]
  by_cases hx0 : x.val = m - 1
  · have l1 := st_eq_left n m hm1 (by omega) hx0
    have l2 := st_eq_left n (m + 1) (by omega) (by omega) (y := ⟨m, by omega⟩) rfl
    have l3 := st_eq_ne n m hm1 (by omega) (y := ⟨m + 1, by omega⟩) (by simp; omega) (by simp)
    have r1 := st_eq_ne n (m + 1) (by omega) (by omega) (y := x) (by simp; omega) (by omega)
    calc simpleTransposition n m (simpleTransposition n (m + 1) (simpleTransposition n m x))
        = ⟨m + 1, by omega⟩ := by rw [l1, l2, l3]
      _ = simpleTransposition n (m + 1) (simpleTransposition n m
          (simpleTransposition n (m + 1) x)) := by rw [r1, l1, l2]
  · by_cases hx1 : x.val = m
    · have l1 := st_eq_right n m hm1 (by omega) hx1
      have l2 := st_eq_ne n (m + 1) (by omega) (by omega)
        (y := ⟨m - 1, by omega⟩) (by simp; omega) (by simp)
      have l3 := st_eq_left n m hm1 (by omega) (y := ⟨m - 1, by omega⟩) rfl
      have r1 := st_eq_left n (m + 1) (by omega) (by omega) (y := x) (by simp [hx1])
      have r2 := st_eq_ne n m hm1 (by omega) (y := ⟨m + 1, by omega⟩) (by simp; omega) (by simp)
      have r3 := st_eq_right n (m + 1) (by omega) (by omega) (y := ⟨m + 1, by omega⟩) rfl
      calc simpleTransposition n m (simpleTransposition n (m + 1) (simpleTransposition n m x))
          = ⟨m, by omega⟩ := by rw [l1, l2, l3]
        _ = simpleTransposition n (m + 1) (simpleTransposition n m
            (simpleTransposition n (m + 1) x)) := by rw [r1, r2, r3]; exact Fin.ext (by simp)
    · by_cases hx2 : x.val = m + 1
      · have l1 := st_eq_ne n m hm1 (by omega) hx0 hx1
        have l2 := st_eq_right n (m + 1) (by omega) (by omega) (y := x) (by simp [hx2])
        have l3 := st_eq_right n m hm1 (by omega) (y := ⟨m + 1 - 1, by omega⟩) (by simp)
        have r3 := st_eq_ne n (m + 1) (by omega) (by omega)
          (y := ⟨m - 1, by omega⟩) (by simp; omega) (by simp)
        calc simpleTransposition n m (simpleTransposition n (m + 1) (simpleTransposition n m x))
            = ⟨m - 1, by omega⟩ := by rw [l1, l2, l3]
          _ = simpleTransposition n (m + 1) (simpleTransposition n m
              (simpleTransposition n (m + 1) x)) := by rw [l2, l3, r3]
      · have h1 := st_eq_ne n m hm1 (by omega) hx0 hx1
        have h2 := st_eq_ne n (m + 1) (by omega) (by omega) (y := x) (by omega) hx2
        rw [h1, h2, h1, h2]

private theorem single_st_mul_self (k : Type*) [CommRing k] (n i : ℕ) :
    MonoidAlgebra.single (simpleTransposition n i) (1 : k) *
      MonoidAlgebra.single (simpleTransposition n i) (1 : k) = 1 := by
  rw [MonoidAlgebra.single_mul_single, one_mul, simpleTransposition_mul_self,
    ← MonoidAlgebra.one_def]

private theorem lie_sub_two_pred_mul_lie_simpleTransposition (k : Type*) [CommRing k] {n : ℕ}
    (hn : 4 ≤ n) :
    ⁅somewhereToBelow k n (n - 3), somewhereToBelow k n (n - 2)⁆ *
      ⁅MonoidAlgebra.single (simpleTransposition n (n - 1)) (1 : k),
        MonoidAlgebra.single (simpleTransposition n (n - 2)) (1 : k)⁆ = 0 := by
  let sx := simpleTransposition n (n - 3)
  let sy := simpleTransposition n (n - 2)
  let sz := simpleTransposition n (n - 1)
  let x : MonoidAlgebra k (Equiv.Perm (Fin n)) := MonoidAlgebra.single sx (1 : k)
  let y : MonoidAlgebra k (Equiv.Perm (Fin n)) := MonoidAlgebra.single sy (1 : k)
  let z : MonoidAlgebra k (Equiv.Perm (Fin n)) := MonoidAlgebra.single sz (1 : k)
  have hyy : y * y = 1 := single_st_mul_self k n (n - 2)
  have hzz : z * z = 1 := single_st_mul_self k n (n - 1)
  have hxz : x * z = z * x := by
    have hc : Commute sx sz := commute_simpleTransposition (Or.inl (by omega))
    simp only [x, z, MonoidAlgebra.single_mul_single, one_mul, hc.eq]
  have hbraid : y * z * y = z * y * z := by
    have hb := simpleTransposition_braid (n := n) (m := n - 2) (by omega) (by omega)
    rw [show n - 2 + 1 = n - 1 by omega] at hb
    simp only [y, z, sy, sz, MonoidAlgebra.single_mul_single, one_mul, hb]
  have ht1 : somewhereToBelow k n (n - 1) = 1 + z := somewhereToBelow_sub_one_last k (by omega)
  have ht2 : somewhereToBelow k n (n - 2) = 1 + y * (1 + z) := by
    have h := somewhereToBelow_eq_one_add_mul k (n := n) (ℓ := n - 2) (by omega) (by omega)
    rwa [show n - 2 + 1 = n - 1 by omega, ht1] at h
  have hlie : ⁅somewhereToBelow k n (n - 3), somewhereToBelow k n (n - 2)⁆ =
      (x * y - y * x) * ((1 + z) * somewhereToBelow k n (n - 2)) := by
    have hred := lie_somewhereToBelow_eq_lie_cycIcc_mul k (n := n) (i := n - 3) (j := n - 2)
      (by omega) (by omega) (by omega)
    have hsx : cycIcc n (n - 3) (n - 2) = sx := by
      symm; convert simpleTransposition_eq_cycIcc (n := n) (i := n - 3) (by omega) (by omega)
      omega
    have h1z : (1 + z) * x = x * (1 + z) := by
      rw [add_mul, mul_add, one_mul, mul_one, hxz]
    have hcomm : ⁅x, somewhereToBelow k n (n - 2)⁆ = (x * y - y * x) * (1 + z) := by
      rw [ht2, Ring.lie_def, mul_add, add_mul, one_mul, mul_one, mul_assoc y (1 + z) x, h1z,
        ← mul_assoc x y (1 + z), ← mul_assoc y x (1 + z), sub_mul]
      abel
    rw [hred, hsx, hcomm, mul_assoc]
  let b : MonoidAlgebra k (Equiv.Perm (Fin n)) := (1 + z) * somewhereToBelow k n (n - 2)
  have hb_def : b = 1 + y + y * z + z + z * y + z * y * z := by
    dsimp only [b]; rw [ht2]; simp only [add_mul, mul_add, one_mul, mul_one, mul_assoc]; abel
  have hby : b * y = b := by
    have hzyzy : z * y * z * y = y * z := by rw [← hbraid, mul_assoc (y * z) y y, hyy, mul_one]
    rw [hb_def]; simp only [add_mul, one_mul]; rw [mul_assoc z y y, hyy, mul_one, hbraid, hzyzy]
    abel
  have hbz : b * z = b := by
    rw [hb_def]; simp only [add_mul, one_mul, mul_assoc, hzz, mul_one]; abel
  have hb_lie : b * ⁅z, y⁆ = 0 := by
    rw [Ring.lie_def, mul_sub, ← mul_assoc, hbz, ← mul_assoc, hby, hbz, sub_self]
  rw [hlie, mul_assoc, hb_lie, mul_zero]

/-- Annihilation `[t_i, t_{n-2}] * [s_{n-1}, s_{n-2}] = 0` for `n ≥ 3` and `i ∈ [n - 2]`. -/
theorem lie_sub_two_mul_lie_simpleTransposition (k : Type*) [CommRing k] {n i : ℕ}
    (hn : 3 ≤ n) (hi : 1 ≤ i) (hin : i ≤ n - 2) :
    ⁅somewhereToBelow k n i, somewhereToBelow k n (n - 2)⁆ *
      ⁅MonoidAlgebra.single (simpleTransposition n (n - 1)) (1 : k),
        MonoidAlgebra.single (simpleTransposition n (n - 2)) (1 : k)⁆ = 0 := by
  rcases eq_or_lt_of_le hin with rfl | hlt
  · rw [Ring.lie_def, sub_self, zero_mul]
  · have hred := lie_somewhereToBelow_eq_cycIcc_mul_lie k (n := n) hi hlt (by omega)
    rw [show n - 2 - 1 = n - 3 by omega] at hred
    rw [hred, mul_assoc, lie_sub_two_pred_mul_lie_simpleTransposition k (by omega), mul_zero]

/-- Annihilation `[t_i, t_{n-2}] * [t_{n-1}, t_{n-2}] = 0` for `n ≥ 3` and `i ∈ [n]`. -/
theorem lie_sub_two_mul_lie_sub_one_sub_two (k : Type*) [CommRing k] {n i : ℕ}
    (hn : 3 ≤ n) (hi : 1 ≤ i) (hin : i ≤ n) :
    ⁅somewhereToBelow k n i, somewhereToBelow k n (n - 2)⁆ *
      ⁅somewhereToBelow k n (n - 1), somewhereToBelow k n (n - 2)⁆ = 0 := by
  rcases eq_or_lt_of_le hin with hi_eq | hlt1
  · rw [hi_eq, somewhereToBelow_last k (by omega)]; simp [Ring.lie_def]
  · rcases eq_or_lt_of_le (by omega : i ≤ n - 1) with hi_eq2 | hlt2
    · rw [hi_eq2, ← sq]
      have hsq : ⁅somewhereToBelow k n (n - 2), somewhereToBelow k n (n - 1)⁆ ^ 2 = 0 := by
        have h := lie_somewhereToBelow_succ_sq k (n := n) (i := n - 2) (by omega) (by omega)
        rwa [show n - 2 + 1 = n - 1 by omega] at h
      rw [show ⁅somewhereToBelow k n (n - 1), somewhereToBelow k n (n - 2)⁆ =
        -⁅somewhereToBelow k n (n - 2), somewhereToBelow k n (n - 1)⁆ by
        simp only [Ring.lie_def, neg_sub], neg_pow, hsq, mul_zero]
    · let y := MonoidAlgebra.single (simpleTransposition n (n - 2)) (1 : k)
      let z := MonoidAlgebra.single (simpleTransposition n (n - 1)) (1 : k)
      have hzz : z * z = 1 := single_st_mul_self k n (n - 1)
      have ht1 : somewhereToBelow k n (n - 1) = 1 + z := somewhereToBelow_sub_one_last k (by omega)
      have ht2 : somewhereToBelow k n (n - 2) = 1 + y + y * z := by
        have h := somewhereToBelow_eq_one_add_mul k (n := n) (ℓ := n - 2) (by omega) (by omega)
        rwa [show n - 2 + 1 = n - 1 by omega, ht1, mul_add, mul_one, ← add_assoc] at h
      have hcomm : ⁅somewhereToBelow k n (n - 1), somewhereToBelow k n (n - 2)⁆ =
          ⁅z, y⁆ * (1 + z) := by
        rw [ht1, ht2, Ring.lie_def, Ring.lie_def]
        simp only [add_mul, mul_add, sub_mul, one_mul, mul_one, mul_assoc, hzz]; abel
      rw [hcomm, ← mul_assoc, lie_sub_two_mul_lie_simpleTransposition k hn hi (by omega), zero_mul]

/-- Triple commutator vanishing `[t_u, t_{n-2}] * [t_v, t_{n-2}] * [t_w, t_{n-2}] = 0` for
`n ≥ 3` and `u, v, w ∈ [n]`. -/
theorem lie_sub_two_triple_eq_zero (k : Type*) [CommRing k] {n u v w : ℕ}
    (hn : 3 ≤ n) (hu1 : 1 ≤ u) (hun : u ≤ n) (hv1 : 1 ≤ v) (hvn : v ≤ n)
    (hw1 : 1 ≤ w) (hwn : w ≤ n) :
    ⁅somewhereToBelow k n u, somewhereToBelow k n (n - 2)⁆ *
      ⁅somewhereToBelow k n v, somewhereToBelow k n (n - 2)⁆ *
      ⁅somewhereToBelow k n w, somewhereToBelow k n (n - 2)⁆ = 0 := by
  rcases eq_or_lt_of_le hun with hu_eq | hu_lt
  · rw [hu_eq, somewhereToBelow_last k (by omega)]; simp [Ring.lie_def]
  · rcases eq_or_lt_of_le hvn with hv_eq | hv_lt
    · rw [hv_eq, somewhereToBelow_last k (by omega)]; simp [Ring.lie_def]
    · rcases eq_or_lt_of_le hwn with hw_eq | hw_lt
      · rw [hw_eq, somewhereToBelow_last k (by omega)]; simp [Ring.lie_def]
      · rcases eq_or_lt_of_le (by omega : v ≤ n - 1) with hv_eq2 | hv_lt2
        · rw [hv_eq2, lie_sub_two_mul_lie_sub_one_sub_two k hn hu1 hun, zero_mul]
        · rcases eq_or_lt_of_le (by omega : w ≤ n - 1) with hw_eq2 | hw_lt2
          · rw [hw_eq2, mul_assoc, lie_sub_two_mul_lie_sub_one_sub_two k hn hv1 hvn, mul_zero]
          · have hvw := list_prod_lie_eq_zero_of_two_mul_ge k (n := n) (j := n - 2)
              (by omega) (by omega) [v, w] (fun i hi ↦ by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
                rcases hi with rfl | rfl <;> omega) (by simp; omega)
            rw [mul_assoc, show ⁅somewhereToBelow k n v, somewhereToBelow k n (n - 2)⁆ *
              ⁅somewhereToBelow k n w, somewhereToBelow k n (n - 2)⁆ = 0 by simpa using hvw,
              mul_zero]

end LiftedIdentities

end Papers.arxiv_2309_05340
