/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emanuele Viola, "New Sampling Lower Bounds
   via the Separator", lipics-ccc-2023-26, DOI: https://doi.org/10.4230/LIPIcs.CCC.2023.26.
   Original paper copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Logics.Propositional.DNF
public import Papers.lipics_ccc_2023_26.CMPredCore
public import Papers.lipics_ccc_2023_26.Defs
public import Papers.lipics_ccc_2023_26.EntropyAndComets

import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.StatisticalDistance
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shared Machinery for Sampling and Data-Structure Hierarchies

This module provides:
1. The general reduction from a static `DataStructure` solving an injective function `f` to a
   `DepthQForest` sampling `f(U)` within statistical distance `1 - 2^{-r}` (Section 1.1).
2. A truth-table DNF compiler (`dtreeToDNF`) for Boolean functions depending on a bounded list
   of input bits.
3. Exact bit-packing and block-local evaluation formulas for `CMPred(Π)` when the block base `2 ^ k`
   is a power of two (used in Corollaries 9 and 10).
-/

public section

namespace Papers.lipics_ccc_2023_26

open scoped BigOperators Cslib.Probability.PMF
open PaperLib.CellProbe Cslib.Probability.PMF Cslib.Logic.PL

/-! ### 1. Data-Structure to Depth-`q` Sampler Reduction -/

theorem le_mul_ceil_div (k w : ℕ) (hw : 1 ≤ w) : k ≤ ((k + w - 1) / w) * w := by
  have h1 := Nat.div_add_mod (k + w - 1) w
  have h2 := Nat.mod_lt (k + w - 1) hw
  have hmul : w * ((k + w - 1) / w) = ((k + w - 1) / w) * w := mul_comm _ _
  omega

/-- Extract the first `k` bits from a word array of length `s` (`k ≤ s * w`). -/
@[expose]
def unpackBits {k w s : ℕ} (hw : 1 ≤ w) (hs : k ≤ s * w)
    (x : Fin s → Word w) : Fin k → Bool :=
  fun idx =>
    let wi : ℕ := idx.1 / w
    let bi : ℕ := idx.1 % w
    have hwi : wi < s :=
      Nat.div_lt_of_lt_mul (lt_of_lt_of_le idx.2 (by rw [Nat.mul_comm]; exact hs))
    have hbi : bi < w := Nat.mod_lt idx.1 hw
    x ⟨wi, hwi⟩ ⟨bi, hbi⟩

/-- Semantic characterization of `unpackBits`. -/
theorem unpackBits_apply {k w s : ℕ} (hw : 1 ≤ w) (hs : k ≤ s * w)
    (x : Fin s → Word w) (idx : Fin k) :
    unpackBits hw hs x idx =
      x ⟨idx.1 / w,
          Nat.div_lt_of_lt_mul (lt_of_lt_of_le idx.2 (by rw [Nat.mul_comm]; exact hs))⟩
        ⟨idx.1 % w, Nat.mod_lt idx.1 hw⟩ := rfl

theorem packBits_unpackBits {k w : ℕ} (hw : 1 ≤ w)
    (x : Fin ((k + w - 1) / w) → Word w) (i : Fin ((k + w - 1) / w)) (j : Fin w) :
    packBits (unpackBits hw (le_mul_ceil_div k w hw) x) i j =
      if i.1 * w + j.1 < k then x i j else false := by
  rw [packBits_apply]
  by_cases hlt : i.1 * w + j.1 < k
  · simp only [hlt, ↓reduceDIte, ↓reduceIte]
    rw [unpackBits_apply]
    have hdiv : (i.1 * w + j.1) / w = i.1 := by
      rw [Nat.mul_comm i.1 w, Nat.mul_add_div hw, Nat.div_eq_of_lt j.2, add_zero]
    have hmod : (i.1 * w + j.1) % w = j.1 := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt j.2]
    congr 1 <;> exact Fin.ext (by first | exact hdiv | exact hmod)
  · simp [hlt]

theorem uniform_map_unpackBits {k w s : ℕ} (hw : 1 ≤ w) (hs : k ≤ s * w) :
    (uniformOfFintype (Fin s → Word w)).map (unpackBits hw hs) =
      uniformOfFintype (Fin k → Bool) := by
  let splitEquiv : (Fin s → Word w) ≃ (Fin k → Bool) × (Fin (s * w - k) → Bool) :=
    { toFun := fun x =>
        (unpackBits hw hs x,
         fun r =>
           let idx := k + r.1
           have hidx : idx < s * w := by omega
           x ⟨idx / w, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hidx)⟩
             ⟨idx % w, Nat.mod_lt _ hw⟩)
      invFun := fun p i j =>
        let idx := i.1 * w + j.1
        if h : idx < k then p.1 ⟨idx, h⟩
        else p.2 ⟨idx - k, by
          have hlt : idx < s * w := by
            calc idx = i.1 * w + j.1 := rfl
              _ < i.1 * w + w := Nat.add_lt_add_left j.2 _
              _ = (i.1 + 1) * w := by ring
              _ ≤ s * w := Nat.mul_le_mul_right w i.2
          omega⟩
      left_inv := fun x => by
        funext i j
        dsimp only [unpackBits]
        have hdiv : (i.1 * w + j.1) / w = i.1 := by
          rw [Nat.mul_comm i.1 w, Nat.mul_add_div hw, Nat.div_eq_of_lt j.2, add_zero]
        have hmod : (i.1 * w + j.1) % w = j.1 := by
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt j.2]
        split_ifs
        · congr 1 <;> exact Fin.ext (by first | exact hdiv | exact hmod)
        · have hsub : k + (i.1 * w + j.1 - k) = i.1 * w + j.1 := by omega
          have hhi : (k + (i.1 * w + j.1 - k)) / w = i.1 := by rw [hsub]; exact hdiv
          have hlo : (k + (i.1 * w + j.1 - k)) % w = j.1 := by rw [hsub]; exact hmod
          congr 1 <;> exact Fin.ext (by first | exact hhi | exact hlo)
      right_inv := fun p => by
        ext1
        · funext idx
          dsimp only [unpackBits]
          have hdiv_mod : (idx.1 / w) * w + idx.1 % w = idx.1 := by
            have := Nat.div_add_mod idx.1 w
            linarith [mul_comm w (idx.1 / w)]
          simp only [hdiv_mod, idx.2, ↓reduceDIte]
        · funext r
          dsimp only
          have hdiv_mod : ((k + r.1) / w) * w + (k + r.1) % w = k + r.1 := by
            have := Nat.div_add_mod (k + r.1) w
            linarith [mul_comm w ((k + r.1) / w)]
          have hnot : ¬ (k + r.1) < k := by omega
          simp only [hdiv_mod, hnot, ↓reduceDIte]
          exact congrArg p.2 (Fin.ext (by dsimp; omega)) }
  have hfst : (uniformOfFintype ((Fin k → Bool) × (Fin (s * w - k) → Bool))).map Prod.fst =
      uniformOfFintype (Fin k → Bool) := by
    ext a
    rw [PMF.map_apply, uniformOfFintype_apply, tsum_fintype, Fintype.sum_prod_type]
    dsimp only
    trans ∑ x : Fin k → Bool,
      (if a = x then (Fintype.card (Fin (s * w - k) → Bool) : ENNReal) *
        ((Fintype.card ((Fin k → Bool) × (Fin (s * w - k) → Bool)) : ENNReal)⁻¹) else 0)
    · refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hax : a = x
      · simp [hax, uniformOfFintype_apply]
      · simp [hax]
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_univ, ↓reduceIte, Fintype.card_prod, Nat.cast_mul]
    rw [ENNReal.mul_inv (Or.inl (by exact_mod_cast Fintype.card_ne_zero))
      (Or.inl (ENNReal.natCast_ne_top _)), mul_left_comm,
      ENNReal.mul_inv_cancel (by exact_mod_cast Fintype.card_ne_zero)
        (ENNReal.natCast_ne_top _), mul_one]
  have heq : unpackBits hw hs = Prod.fst ∘ splitEquiv := rfl
  rw [heq, ← PMF.map_comp, uniformOfFintype_map_equiv splitEquiv, hfst]

/-- Lift a finite-domain `DTree (Fin s) (Word w) Out` to `DTree ℕ (Word w) Out` while masking
all bits at index `≥ k` in every probed word. -/
def dtreeMask {s w : ℕ} {Out : Type*} (k : ℕ) :
    DTree (Fin s) (Word w) Out → DTree ℕ (Word w) Out
  | .leaf o => .leaf o
  | .node i br =>
    .node i.1 fun v => dtreeMask k (br fun j => if i.1 * w + j.1 < k then v j else false)

theorem dtreeMask_depth_le {s w : ℕ} {Out : Type*} (k : ℕ) (t : DTree (Fin s) (Word w) Out) :
    (dtreeMask k t).depth ≤ t.depth := by
  induction t with
  | leaf o => simp [dtreeMask]
  | node i br ih =>
    simp only [dtreeMask, DTree.depth_node]
    refine Nat.add_le_add_left (Finset.sup_le fun v _ => ?_) 1
    exact (ih _).trans (Finset.le_sup (f := fun u => (br u).depth) (Finset.mem_univ _))

theorem dtreeMask_eval {s w : ℕ} {Out : Type*} (k : ℕ) (t : DTree (Fin s) (Word w) Out)
    (x : Fin s → Word w) (d : Word w) :
    (dtreeMask k t).eval (extendFin d x) =
      t.eval (fun i j => if i.1 * w + j.1 < k then x i j else false) := by
  induction t with
  | leaf o => simp [dtreeMask]
  | node i br ih =>
    simp only [dtreeMask, DTree.eval_node, extendFin_lt d x i.2]
    exact ih _

theorem dtreeMask_maxCoord_le {s w : ℕ} {Out : Type*} (k : ℕ)
    (t : DTree (Fin s) (Word w) Out) :
    dtreeMaxCoord (dtreeMask k t) ≤ s := by
  induction t with
  | leaf o => simp [dtreeMask]
  | node i br ih =>
    simp only [dtreeMask, dtreeMaxCoord_node, max_le_iff]
    exact ⟨i.2, Finset.sup_le fun v _ => ih _⟩

/-- Convert a `DataStructure` into a depth-`q` sampler forest over `W^ℕ` by masking bits beyond
`n + r`. -/
def DataStructure.toSamplerForest {n r m : ℕ} {Out : Type*} {w q : ℕ}
    (D : DataStructure n r m Out w q) : DepthQForest m w Out q where
  trees i := dtreeMask (n + r) (D.queryForest.trees i)
  depth_le i := (dtreeMask_depth_le (n + r) (D.queryForest.trees i)).trans
    (D.queryForest.depth_le i)

theorem DataStructure.toSamplerForest_outputPMF {n r m : ℕ} {Out : Type*} {w q : ℕ}
    (hw : 1 ≤ w) (D : DataStructure n r m Out w q) :
    (D.toSamplerForest).outputPMF =
      (uniformOfFintype (Fin (n + r) → Bool)).map fun y => D.queryForest.eval (packBits y) := by
  let s := (n + r + w - 1) / w
  have hs_bound : (D.toSamplerForest).supportBound ≤ s := by
    refine Finset.sup_le fun i _ => dtreeMask_maxCoord_le (n + r) (D.queryForest.trees i)
  rw [(D.toSamplerForest).outputPMF_eq_map_uniform hs_bound]
  have heval : (fun x : Fin s → Word w =>
      (D.toSamplerForest).eval (extendFin (fun _ => false) x)) =
      fun x : Fin s → Word w =>
        D.queryForest.eval (packBits (unpackBits hw (le_mul_ceil_div (n + r) w hw) x)) := by
    funext x i
    simp only [DataStructure.toSamplerForest, DepthQForest.eval_apply,
      FiniteForest.eval_apply, dtreeMask_eval]
    congr 1
    funext i' j'
    exact (packBits_unpackBits hw x i' j').symm
  rw [heval, ← uniform_map_unpackBits hw (le_mul_ceil_div (n + r) w hw), PMF.map_comp]
  rfl

/-- Any static `DataStructure` with redundancy `r` solving an injective function `f` yields a
depth-`q` sampler whose output distribution is within statistical distance `1 - 2^{-r}` of
`f(U_{{0,1}^n})` (Section 1.1). -/
theorem dist_dataStructure_queryForest_le {n r m : ℕ} {Out : Type*} [Fintype Out] {w q : ℕ}
    (hw : 1 ≤ w) (D : DataStructure n r m Out w q)
    {f : (Fin n → Bool) → (Fin m → Out)} (hf_inj : Function.Injective f)
    (hsol : D.Solves f) :
    dist (D.toSamplerForest).outputPMF ((uniformOfFintype (Fin n → Bool)).map f) ≤
      1 - (2 : ℝ) ^ (-(r : ℝ)) := by
  classical
  let P_D := (D.toSamplerForest).outputPMF
  let P_f := (uniformOfFintype (Fin n → Bool)).map f
  have hP_f_val : ∀ x : Fin n → Bool, (P_f (f x)).toReal = (2 : ℝ) ^ (-(n : ℝ)) := by
    intro x
    rw [map_apply_toReal]
    have hsum : (∑ x' : Fin n → Bool, if f x = f x' then
        (uniformOfFintype (Fin n → Bool) x').toReal else 0) =
        ((2 : ℝ) ^ (n : ℕ))⁻¹ := by
      have heq : ∀ x' : Fin n → Bool,
          (if f x = f x' then (uniformOfFintype (Fin n → Bool) x').toReal else 0) =
          if x = x' then ((2 : ℝ) ^ (n : ℕ))⁻¹ else 0 := fun x' => by
        by_cases hx : x = x'
        · subst hx
          simp only [↓reduceIte, uniformOfFintype_apply, Fintype.card_fun, Fintype.card_bool,
            Fintype.card_fin, ENNReal.toReal_inv]
          push_cast
          rfl
        · have hne : f x ≠ f x' := fun h => hx (hf_inj h)
          simp [hx, hne]
      simp only [heq, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [hsum, ← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_neg (by norm_num)]
  have hP_D_val : ∀ x : Fin n → Bool, (2 : ℝ) ^ (-((n + r : ℕ) : ℝ)) ≤ (P_D (f x)).toReal := by
    intro x
    change (2 : ℝ) ^ (-((n + r : ℕ) : ℝ)) ≤ ((D.toSamplerForest).outputPMF (f x)).toReal
    rw [D.toSamplerForest_outputPMF hw, map_apply_toReal]
    have hsingle : (if f x = D.queryForest.eval (packBits (D.encode x)) then
          (uniformOfFintype (Fin (n + r) → Bool) (D.encode x)).toReal else 0) ≤
        ∑ y : Fin (n + r) → Bool, if f x = D.queryForest.eval (packBits y) then
          (uniformOfFintype (Fin (n + r) → Bool) y).toReal else 0 :=
      Finset.single_le_sum (f := fun y : Fin (n + r) → Bool =>
        if f x = D.queryForest.eval (packBits y) then
          (uniformOfFintype (Fin (n + r) → Bool) y).toReal else 0)
        (fun y _ => by split_ifs <;> positivity) (Finset.mem_univ (D.encode x))
    have hsol_x : D.queryForest.eval (packBits (D.encode x)) = f x := hsol x
    rw [hsol_x, ite_eq_left rfl] at hsingle
    have hu : (uniformOfFintype (Fin (n + r) → Bool) (D.encode x)).toReal =
        (2 : ℝ) ^ (-((n + r : ℕ) : ℝ)) := by
      simp only [uniformOfFintype_apply, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, ENNReal.toReal_inv, ENNReal.toReal_natCast]
      push_cast
      rw [← Real.rpow_natCast (2 : ℝ) (n + r), ← Real.rpow_neg (by norm_num), Nat.cast_add]
    exact hu ▸ hsingle
  have hmin := sum_min_toReal P_D P_f
  let S_im : Finset (Fin m → Out) := Finset.univ.image f
  have hsub_sum : ∑ x : Fin n → Bool, min (P_D (f x)).toReal (P_f (f x)).toReal ≤
      ∑ y : Fin m → Out, min (P_D y).toReal (P_f y).toReal := by
    have him : ∑ x : Fin n → Bool, min (P_D (f x)).toReal (P_f (f x)).toReal =
        ∑ y ∈ S_im, min (P_D y).toReal (P_f y).toReal := by
      dsimp only [S_im]
      exact (Finset.sum_image (f := fun y : Fin m → Out => min (P_D y).toReal (P_f y).toReal)
        (fun x₁ _ x₂ _ h => hf_inj h)).symm
    rw [him]
    exact Finset.sum_le_univ_sum_of_nonneg fun y =>
      le_min ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hterm_ge : ∀ x : Fin n → Bool,
      (2 : ℝ) ^ (-((n + r : ℕ) : ℝ)) ≤ min (P_D (f x)).toReal (P_f (f x)).toReal := fun x => by
    refine le_min (hP_D_val x) ?_
    rw [hP_f_val x]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
  have hsum_ge : (2 : ℝ) ^ (-(r : ℝ)) ≤
      ∑ x : Fin n → Bool, min (P_D (f x)).toReal (P_f (f x)).toReal := by
    have h1 : (2 : ℝ) ^ (n : ℕ) * (2 : ℝ) ^ (-((n + r : ℕ) : ℝ)) ≤
        ∑ x : Fin n → Bool, min (P_D (f x)).toReal (P_f (f x)).toReal := by
      calc (2 : ℝ) ^ (n : ℕ) * (2 : ℝ) ^ (-((n + r : ℕ) : ℝ))
          = ∑ _x : Fin n → Bool, (2 : ℝ) ^ (-((n + r : ℕ) : ℝ)) := by simp
        _ ≤ ∑ x : Fin n → Bool, min (P_D (f x)).toReal (P_f (f x)).toReal :=
            Finset.sum_le_sum fun x _ => hterm_ge x
    have hpow : (2 : ℝ) ^ (n : ℕ) * (2 : ℝ) ^ (-((n + r : ℕ) : ℝ)) = (2 : ℝ) ^ (-(r : ℝ)) := by
      rw [← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_add two_pos]
      congr 1; push_cast; ring
    linarith
  change dist P_D P_f ≤ 1 - (2 : ℝ) ^ (-(r : ℝ))
  linarith

/-! ### 2. Truth-Table DNF Compiler -/

/-- Compile a Boolean function depending only on `addrs` into a DNF over `Fin N` of size at most
`2 ^ addrs.length`. -/
def dtreeToDNF {N : ℕ} (addrs : List (Fin N)) (f : (Fin N → Bool) → Bool)
    (oracle : Fin N → Bool) : DNF (Fin N) :=
  match addrs with
  | [] => if f oracle then [[]] else []
  | a :: rest =>
    let tTrue := (dtreeToDNF rest f (Function.update oracle a true)).map ((a, true) :: ·)
    let tFalse := (dtreeToDNF rest f (Function.update oracle a false)).map ((a, false) :: ·)
    tTrue ++ tFalse

theorem dtreeToDNF_length_le {N : ℕ} (addrs : List (Fin N)) (f : (Fin N → Bool) → Bool)
    (oracle : Fin N → Bool) :
    (dtreeToDNF addrs f oracle).length ≤ 2 ^ addrs.length := by
  induction addrs generalizing oracle with
  | nil =>
    simp only [dtreeToDNF, List.length_nil, pow_zero]
    split_ifs <;> simp
  | cons a rest ih =>
    simp only [dtreeToDNF, List.length_append, List.length_map, List.length_cons, pow_succ']
    have h1 := ih (Function.update oracle a true)
    have h2 := ih (Function.update oracle a false)
    omega

theorem dtreeToDNF_term_length_le {N : ℕ} (addrs : List (Fin N)) (f : (Fin N → Bool) → Bool)
    (oracle : Fin N → Bool) :
    ∀ t ∈ dtreeToDNF addrs f oracle, t.length ≤ addrs.length := by
  induction addrs generalizing oracle with
  | nil =>
    intro t ht
    simp only [dtreeToDNF] at ht
    split_ifs at ht
    · simp only [List.mem_singleton] at ht; subst ht; simp
    · simp at ht
  | cons a rest ih =>
    intro t ht
    simp only [dtreeToDNF, List.mem_append, List.mem_map] at ht
    rcases ht with ⟨t', ht', rfl⟩ | ⟨t', ht', rfl⟩ <;>
      simpa using Nat.succ_le_succ (ih _ t' ht')

private theorem dnf_eval_map_cons {N : ℕ} (a : Fin N) (b : Bool) (φ : DNF (Fin N))
    (x : Fin N → Bool) :
    DNF.eval x (φ.map ((a, b) :: ·)) = (decide (x a = b) && DNF.eval x φ) := by
  induction φ with
  | nil => simp
  | cons t φ ih =>
    simp only [List.map_cons, DNF.eval_cons, Term.eval_cons, Literal.eval, ih]
    cases x a <;> cases b <;> simp

private theorem dtreeToDNF_eval_aux {N : ℕ} (addrs seen : List (Fin N))
    (f : (Fin N → Bool) → Bool) (oracle x : Fin N → Bool)
    (hseen : ∀ s ∈ seen, oracle s = x s)
    (hf : ∀ oracle', (∀ a ∈ addrs ++ seen, oracle' a = x a) → f oracle' = f x) :
    DNF.eval x (dtreeToDNF addrs f oracle) = f x := by
  induction addrs generalizing seen oracle with
  | nil =>
    simp only [List.nil_append] at hf
    simp only [dtreeToDNF]
    have hfx : f oracle = f x := hf oracle hseen
    rw [hfx]
    cases f x <;> simp
  | cons a rest ih =>
    simp only [dtreeToDNF, DNF.eval_append, dnf_eval_map_cons]
    have h_next : ∀ b : Bool, x a = b →
        DNF.eval x (dtreeToDNF rest f (Function.update oracle a b)) = f x := fun b hxb => by
      refine ih (a :: seen) (Function.update oracle a b) ?_ ?_
      · intro s hs
        rcases List.mem_cons.mp hs with rfl | hs_seen
        · simp [hxb]
        · by_cases hsa : s = a
          · subst hsa; simp [hxb]
          · simp [Function.update_of_ne hsa, hseen s hs_seen]
      · intro oracle' hor
        refine hf oracle' fun c hc => hor c ?_
        simp only [List.mem_append, List.mem_cons] at hc ⊢
        rcases hc with (rfl | hrest) | hseen'
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl hrest
        · exact Or.inr (Or.inr hseen')
    cases hxa : x a
    · simp [h_next false hxa]
    · simp [h_next true hxa]

theorem dtreeToDNF_eval {N : ℕ} (addrs : List (Fin N)) (f : (Fin N → Bool) → Bool)
    (oracle x : Fin N → Bool)
    (hf : ∀ oracle', (∀ a ∈ addrs, oracle' a = x a) → f oracle' = f x) :
    DNF.eval x (dtreeToDNF addrs f oracle) = f x :=
  dtreeToDNF_eval_aux addrs [] f oracle x (fun _ h => by simp at h)
    (fun o ho => hf o (by simpa using ho))

/-! ### 3. Bit-Packing of `PiBlockChoice` for Power-of-Two Block Base `2 ^ k` -/

/-- Bits per block in row `i` when base `w' = 2 ^ k`. -/
@[expose]
def blockBitWidth (k i : ℕ) : ℕ := (i + 1) * k + 1

/-- Semantic characterization of `blockBitWidth`. -/
theorem blockBitWidth_eq (k i : ℕ) : blockBitWidth k i = (i + 1) * k + 1 := rfl

/-- Number of blocks in row `i` when matrix width is `m'` and base is `2 ^ k`. -/
@[expose]
def rowNumBlocks (m' k i : ℕ) : ℕ := m' / (2 ^ k) ^ (i + 1)

/-- Semantic characterization of `rowNumBlocks`. -/
theorem rowNumBlocks_eq (m' k i : ℕ) : rowNumBlocks m' k i = m' / (2 ^ k) ^ (i + 1) := rfl

/-- Starting bit offset for row `i` in the flattened representation of `PiBlockChoice r m' (2 ^ k)`.
-/
@[expose]
def rowBitStart (m' k : ℕ) (i : ℕ) : ℕ :=
  ∑ j ∈ Finset.range i, rowNumBlocks m' k j * blockBitWidth k j

/-- Total bits needed to represent `PiBlockChoice r m' (2 ^ k)`. -/
@[expose]
def piTotalBits (r m' k : ℕ) : ℕ := rowBitStart m' k r

/-- Starting bit offset for block `b` in row `i`. -/
@[expose]
def blockBitStart (m' k i b : ℕ) : ℕ :=
  rowBitStart m' k i + b * blockBitWidth k i

theorem rowBitStart_succ (m' k i : ℕ) :
    rowBitStart m' k (i + 1) = rowBitStart m' k i + rowNumBlocks m' k i * blockBitWidth k i := by
  simp [rowBitStart, Finset.sum_range_succ]

theorem rowBitStart_mono (m' k : ℕ) {i j : ℕ} (hij : i ≤ j) :
    rowBitStart m' k i ≤ rowBitStart m' k j := by
  simp only [rowBitStart]
  exact Finset.sum_le_sum_of_subset (Finset.range_mono hij)

theorem blockBitStart_add_lt {r m' k : ℕ} (i : Fin r) (b : Fin (rowNumBlocks m' k i.1))
    (t : Fin (blockBitWidth k i.1)) :
    blockBitStart m' k i.1 b.1 + t.1 < piTotalBits r m' k := by
  have hb : b.1 + 1 ≤ rowNumBlocks m' k i.1 := b.2
  have h1 : blockBitStart m' k i.1 b.1 + t.1 <
      rowBitStart m' k i.1 + (b.1 + 1) * blockBitWidth k i.1 := by
    dsimp [blockBitStart]
    rw [add_mul, one_mul]
    omega
  have h2 : rowBitStart m' k i.1 + (b.1 + 1) * blockBitWidth k i.1 ≤
      rowBitStart m' k (i.1 + 1) := by
    rw [rowBitStart_succ]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hb) _
  have h3 : rowBitStart m' k (i.1 + 1) ≤ piTotalBits r m' k :=
    rowBitStart_mono m' k i.2
  omega

/-- Decode a Boolean bitstring of length `piTotalBits r m' k` into `PiBlockChoice r m' (2 ^ k)`. -/
def bitsToPiChoice (r m' k : ℕ) (bits : Fin (piTotalBits r m' k) → Bool) :
    PiBlockChoice r m' (2 ^ k) :=
  fun i b =>
    let start := blockBitStart m' k i.1 b.1
    let posBits : Fin ((i.1 + 1) * k) → Bool := fun t =>
      bits ⟨start + t.1, blockBitStart_add_lt i b ⟨t.1, by simp [blockBitWidth]⟩⟩
    let colBit : Bool :=
      bits ⟨start + (i.1 + 1) * k, blockBitStart_add_lt i b ⟨(i.1 + 1) * k, by
        simp [blockBitWidth]⟩⟩
    let pos : Fin ((2 ^ k) ^ (i.1 + 1)) :=
      ⟨(bitsToNat ((i.1 + 1) * k) posBits).1, by
        rw [← pow_mul, mul_comm k (i.1 + 1)]
        exact (bitsToNat ((i.1 + 1) * k) posBits).2⟩
    (pos, colBit)

/-- Encode `PiBlockChoice r m' (2 ^ k)` into a Boolean bitstring of length `piTotalBits r m' k`. -/
def piChoiceToBits (r m' k : ℕ) (ch : PiBlockChoice r m' (2 ^ k)) :
    Fin (piTotalBits r m' k) → Bool :=
  fun idx =>
    let S := Finset.univ.filter fun i : Fin r => rowBitStart m' k i.1 ≤ idx.1
    if hS : S.Nonempty then
      let i := S.max' hS
      let rem := idx.1 - rowBitStart m' k i.1
      let w := blockBitWidth k i.1
      let b := rem / w
      let t := rem % w
      if hb : b < rowNumBlocks m' k i.1 then
        let pos : Fin (2 ^ ((i.1 + 1) * k)) :=
          ⟨(ch i ⟨b, hb⟩).1.1, by
            rw [mul_comm (i.1 + 1) k, pow_mul]
            exact (ch i ⟨b, hb⟩).1.2⟩
        if ht : t < (i.1 + 1) * k then natToBits ((i.1 + 1) * k) pos ⟨t, ht⟩
        else (ch i ⟨b, hb⟩).2
      else false
    else false

private theorem piChoiceToBits_at {r m' k : ℕ} (ch : PiBlockChoice r m' (2 ^ k))
    (i : Fin r) (b : Fin (rowNumBlocks m' k i.1)) (t : Fin (blockBitWidth k i.1)) :
    piChoiceToBits r m' k ch ⟨blockBitStart m' k i.1 b.1 + t.1, blockBitStart_add_lt i b t⟩ =
      if ht : t.1 < (i.1 + 1) * k then
        natToBits ((i.1 + 1) * k)
          ⟨(ch i b).1.1, by rw [mul_comm (i.1 + 1) k, pow_mul]; exact (ch i b).1.2⟩ ⟨t.1, ht⟩
      else (ch i b).2 := by
  let idx : Fin (piTotalBits r m' k) :=
    ⟨blockBitStart m' k i.1 b.1 + t.1, blockBitStart_add_lt i b t⟩
  let S := Finset.univ.filter fun i' : Fin r => rowBitStart m' k i'.1 ≤ idx.1
  have hi_mem : i ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    dsimp [idx, blockBitStart]
    omega
  have hS_ne : S.Nonempty := ⟨i, hi_mem⟩
  have hmax : S.max' hS_ne = i := by
    refine le_antisymm ?_ (Finset.le_max' S i hi_mem)
    refine Finset.max'_le S hS_ne i fun j hj => ?_
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, idx] at hj
    by_contra hgt
    push Not at hgt
    have hi1_le_j : i.1 + 1 ≤ j.1 := Fin.lt_def.mp hgt
    have hsucc : blockBitStart m' k i.1 b.1 + t.1 < rowBitStart m' k (i.1 + 1) := by
      have hb : b.1 + 1 ≤ rowNumBlocks m' k i.1 := b.2
      have h1 : blockBitStart m' k i.1 b.1 + t.1 <
          rowBitStart m' k i.1 + (b.1 + 1) * blockBitWidth k i.1 := by
        dsimp [blockBitStart]; rw [add_mul, one_mul]; omega
      have h2 : rowBitStart m' k i.1 + (b.1 + 1) * blockBitWidth k i.1 ≤
          rowBitStart m' k (i.1 + 1) := by
        rw [rowBitStart_succ]; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hb) _
      omega
    have hmono := rowBitStart_mono m' k hi1_le_j
    omega
  have hrem : idx.1 - rowBitStart m' k i.1 = b.1 * blockBitWidth k i.1 + t.1 := by
    dsimp [idx, blockBitStart]; omega
  have hw_pos : 0 < blockBitWidth k i.1 := by simp [blockBitWidth]
  have hdiv : (b.1 * blockBitWidth k i.1 + t.1) / blockBitWidth k i.1 = b.1 := by
    rw [Nat.mul_comm b.1 _, Nat.mul_add_div hw_pos, Nat.div_eq_of_lt t.2, add_zero]
  have hmod : (b.1 * blockBitWidth k i.1 + t.1) % blockBitWidth k i.1 = t.1 := by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt t.2]
  change (if hS : S.Nonempty then _ else false) = _
  rw [dite_eq_left hS_ne]
  dsimp only
  have hmax_subst : ∀ i' : Fin r, i' = i →
      (let rem := idx.1 - rowBitStart m' k i'.1
       let w := blockBitWidth k i'.1
       let b := rem / w
       let t := rem % w
       if hb : b < rowNumBlocks m' k i'.1 then
         let pos : Fin (2 ^ ((i'.1 + 1) * k)) :=
           ⟨(ch i' ⟨b, hb⟩).1.1, by rw [mul_comm (i'.1 + 1) k, pow_mul]; exact (ch i' ⟨b, hb⟩).1.2⟩
         if ht : t < (i'.1 + 1) * k then natToBits ((i'.1 + 1) * k) pos ⟨t, ht⟩
         else (ch i' ⟨b, hb⟩).2
       else false) =
      if ht : t.1 < (i.1 + 1) * k then
        natToBits ((i.1 + 1) * k)
          ⟨(ch i b).1.1, by rw [mul_comm (i.1 + 1) k, pow_mul]; exact (ch i b).1.2⟩ ⟨t.1, ht⟩
      else (ch i b).2 := by
    rintro i' rfl
    simp only [hrem, hdiv, hmod, dite_eq_left b.2]
    rfl
  exact hmax_subst (S.max' hS_ne) hmax

theorem piChoiceEquivBits_left_inv (r m' k : ℕ) (ch : PiBlockChoice r m' (2 ^ k)) :
    bitsToPiChoice r m' k (piChoiceToBits r m' k ch) = ch := by
  funext i b
  ext1
  · ext1
    dsimp only [bitsToPiChoice]
    have hpos_eq : (fun t : Fin ((i.1 + 1) * k) =>
        piChoiceToBits r m' k ch ⟨blockBitStart m' k i.1 b.1 + t.1,
          blockBitStart_add_lt i b ⟨t.1, by simp [blockBitWidth]⟩⟩) =
        natToBits ((i.1 + 1) * k)
          ⟨(ch i b).1.1, by rw [mul_comm (i.1 + 1) k, pow_mul]; exact (ch i b).1.2⟩ := by
      funext t
      rw [piChoiceToBits_at ch i b ⟨t.1, by simp [blockBitWidth]⟩]
      simp [t.2]
    rw [hpos_eq]
    have hinv := bitsToNat_natToBits ((i.1 + 1) * k)
      ⟨(ch i b).1.1, by rw [mul_comm (i.1 + 1) k, pow_mul]; exact (ch i b).1.2⟩
    exact congrArg Fin.val hinv
  · dsimp only [bitsToPiChoice]
    rw [piChoiceToBits_at ch i b ⟨(i.1 + 1) * k, by simp [blockBitWidth]⟩]
    simp

/-- Equivalence between `PiBlockChoice r m' (2 ^ k)` and `Fin (piTotalBits r m' k) → Bool`. -/
def piChoiceEquivBits (r m' k : ℕ) :
    PiBlockChoice r m' (2 ^ k) ≃ (Fin (piTotalBits r m' k) → Bool) where
  toFun := piChoiceToBits r m' k
  invFun := bitsToPiChoice r m' k
  left_inv := piChoiceEquivBits_left_inv r m' k
  right_inv bits := by
    have hcard : Fintype.card (PiBlockChoice r m' (2 ^ k)) =
        Fintype.card (Fin (piTotalBits r m' k) → Bool) := by
      have hL : Fintype.card (PiBlockChoice r m' (2 ^ k)) =
          ∏ i : Fin r, 2 ^ (rowNumBlocks m' k i.1 * blockBitWidth k i.1) := by
        rw [card_piBlockChoice]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [rowNumBlocks_eq, blockBitWidth_eq]
        have hpow : (2 ^ k) ^ (i.1 + 1) * 2 = 2 ^ ((i.1 + 1) * k + 1) := by
          rw [← pow_mul, mul_comm k (i.1 + 1), ← pow_succ]
        rw [hpow, ← pow_mul, mul_comm ((i.1 + 1) * k + 1) _]
      rw [hL, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, piTotalBits, rowBitStart,
        Finset.prod_pow_eq_pow_sum, Finset.sum_fin_eq_sum_range]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      simp [Finset.mem_range.mp hj]
    have hbij : Function.Bijective (piChoiceToBits r m' k) :=
      (Fintype.bijective_iff_injective_and_card _).mpr
        ⟨Function.LeftInverse.injective (piChoiceEquivBits_left_inv r m' k), hcard⟩
    rcases hbij.2 bits with ⟨ch, rfl⟩
    rw [piChoiceEquivBits_left_inv]

theorem bitsToPiChoice_uniform (r m' k : ℕ) :
    (uniformOfFintype (Fin (piTotalBits r m' k) → Bool)).map (bitsToPiChoice r m' k) =
      uniformOfFintype (PiBlockChoice r m' (2 ^ k)) :=
  uniformOfFintype_map_equiv (piChoiceEquivBits r m' k).symm

theorem bitsToPiChoice_injective (r m' k : ℕ) :
    Function.Injective (bitsToPiChoice r m' k) :=
  (piChoiceEquivBits r m' k).symm.injective

theorem bitsToPiChoice_congr (r m' k : ℕ) {bits₁ bits₂ : Fin (piTotalBits r m' k) → Bool}
    (i : Fin r) (b : Fin (rowNumBlocks m' k i.1))
    (hpos : ∀ t : Fin ((i.1 + 1) * k),
      bits₁ ⟨blockBitStart m' k i.1 b.1 + t.1,
        blockBitStart_add_lt i b ⟨t.1, by simp [blockBitWidth]⟩⟩ =
      bits₂ ⟨blockBitStart m' k i.1 b.1 + t.1,
        blockBitStart_add_lt i b ⟨t.1, by simp [blockBitWidth]⟩⟩)
    (hcol : bits₁ ⟨blockBitStart m' k i.1 b.1 + (i.1 + 1) * k,
        blockBitStart_add_lt i b ⟨(i.1 + 1) * k, by simp [blockBitWidth]⟩⟩ =
      bits₂ ⟨blockBitStart m' k i.1 b.1 + (i.1 + 1) * k,
        blockBitStart_add_lt i b ⟨(i.1 + 1) * k, by simp [blockBitWidth]⟩⟩) :
    bitsToPiChoice r m' k bits₁ i b = bitsToPiChoice r m' k bits₂ i b := by
  dsimp only [bitsToPiChoice]
  have hpos_fun : (fun t : Fin ((i.1 + 1) * k) =>
      bits₁ ⟨blockBitStart m' k i.1 b.1 + t.1,
        blockBitStart_add_lt i b ⟨t.1, by simp [blockBitWidth]⟩⟩) =
      fun t : Fin ((i.1 + 1) * k) =>
      bits₂ ⟨blockBitStart m' k i.1 b.1 + t.1,
        blockBitStart_add_lt i b ⟨t.1, by simp [blockBitWidth]⟩⟩ := funext hpos
  ext1
  · ext1; dsimp only; rw [hpos_fun]
  · exact hcol

theorem bitsToPiChoice_snd_congr (r m' k : ℕ) {bits₁ bits₂ : Fin (piTotalBits r m' k) → Bool}
    (i : Fin r) (b : Fin (rowNumBlocks m' k i.1))
    (hcol : bits₁ ⟨blockBitStart m' k i.1 b.1 + (i.1 + 1) * k,
        blockBitStart_add_lt i b ⟨(i.1 + 1) * k, by simp [blockBitWidth]⟩⟩ =
      bits₂ ⟨blockBitStart m' k i.1 b.1 + (i.1 + 1) * k,
        blockBitStart_add_lt i b ⟨(i.1 + 1) * k, by simp [blockBitWidth]⟩⟩) :
    (bitsToPiChoice r m' k bits₁ i b).2 = (bitsToPiChoice r m' k bits₂ i b).2 :=
  hcol

/-- Total-bit bound for `k ≥ 4`: `piTotalBits r m' k ≤ m'`. -/
theorem piTotalBits_le (r m' k : ℕ) (hk : 4 ≤ k) :
    piTotalBits r m' k ≤ m' := by
  have h2k : 16 ≤ 2 ^ k := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hk)
  have hgeom : ∀ j : ℕ, ((j + 1) * k + 1) * 2 ^ (j + 1) ≤ (2 ^ k) ^ (j + 1) := by
    intro j
    induction j with
    | zero =>
      have hk_pow : (k + 1) * 2 ≤ 2 ^ k := by
        have haux : ∀ n : ℕ, 4 ≤ n → (n + 1) * 2 ≤ 2 ^ n := by
          intro n hn
          induction n, hn using Nat.le_induction with
          | base => norm_num
          | succ n hn ih => rw [pow_succ']; omega
        exact haux k hk
      simpa using hk_pow
    | succ j ih =>
      have hk_le : k ≤ (j + 1) * k + 1 :=
        Nat.le_trans (Nat.le_mul_of_pos_left k (Nat.succ_pos j)) (Nat.le_succ _)
      have hstep : ((j + 2) * k + 1) * 2 ^ (j + 2) ≤ 4 * (((j + 1) * k + 1) * 2 ^ (j + 1)) := by
        rw [show j + 2 = (j + 1) + 1 by omega, pow_succ]
        have h1 : (j + 2) * k + 1 ≤ 2 * ((j + 1) * k + 1) := by
          have : (j + 2) * k + 1 = (j + 1) * k + 1 + k := by ring
          omega
        nlinarith [pow_pos (by norm_num : 0 < 2) (j + 1)]
      calc ((j + 2) * k + 1) * 2 ^ (j + 2) ≤ 4 * (((j + 1) * k + 1) * 2 ^ (j + 1)) := hstep
        _ ≤ 4 * (2 ^ k) ^ (j + 1) := Nat.mul_le_mul_left 4 ih
        _ ≤ 2 ^ k * (2 ^ k) ^ (j + 1) := Nat.mul_le_mul_right _ (by omega)
        _ = (2 ^ k) ^ (j + 2) := (pow_succ' (2 ^ k) (j + 1)).symm
  have hterm : ∀ j : ℕ, rowNumBlocks m' k j * blockBitWidth k j ≤ m' / 2 ^ (j + 1) := by
    intro j
    dsimp [rowNumBlocks, blockBitWidth]
    have hmul : (m' / (2 ^ k) ^ (j + 1)) * (((j + 1) * k + 1) * 2 ^ (j + 1)) ≤
        (m' / (2 ^ k) ^ (j + 1)) * (2 ^ k) ^ (j + 1) :=
      Nat.mul_le_mul_left _ (hgeom j)
    have hle_m : (m' / (2 ^ k) ^ (j + 1)) * (2 ^ k) ^ (j + 1) ≤ m' :=
      Nat.div_mul_le_self _ _
    have hdiv_pow : ((m' / (2 ^ k) ^ (j + 1)) * ((j + 1) * k + 1)) * 2 ^ (j + 1) ≤ m' := by
      linarith
    exact (Nat.le_div_iff_mul_le (pow_pos (by norm_num) (j + 1))).mpr hdiv_pow
  have hsum_le : ∀ n : ℕ, (∑ j ∈ Finset.range n, m' / 2 ^ (j + 1)) + m' / 2 ^ n ≤ m' := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have hdiv2 : 2 * (m' / 2 ^ (n + 1)) ≤ m' / 2 ^ n := by
        rw [pow_succ, ← Nat.div_div_eq_div_mul]
        exact Nat.mul_div_le (m' / 2 ^ n) 2
      omega
  calc piTotalBits r m' k
      = ∑ j ∈ Finset.range r, rowNumBlocks m' k j * blockBitWidth k j := rfl
    _ ≤ ∑ j ∈ Finset.range r, m' / 2 ^ (j + 1) := Finset.sum_le_sum fun j _ => hterm j
    _ ≤ m' := le_trans (Nat.le_add_right _ (m' / 2 ^ r)) (hsum_le r)

end Papers.lipics_ccc_2023_26
