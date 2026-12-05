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
public import CslibFrontier.Probability.Divergence
public import CslibFrontier.Probability.Entropy
public import CslibFrontier.Probability.MinEntropy
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Finset.Sort
public import PaperLib.Computability.QueryComplexity.CellProbe

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Core Definitions for "New Sampling Lower Bounds via the Separator"

This module defines the cell-probe decision-forest sampler model (`DepthQForest`, `FiniteForest`),
entropy loss and almost pairwise independence (`IsEpsIndep`), target problems (`rankMap`, `predMap`,
`cmPred`, `piPMF`), combinatorial comets (`IsComet`, `CometsDisjoint`), static data structures
(`DataStructure`), and multi-party sampler protocols (`SamplerProtocol`) from Emanuele Viola's
CCC 2023 paper.
-/

public section

namespace Papers.lipics_ccc_2023_26

open scoped BigOperators Cslib.Probability.PMF
open PaperLib.CellProbe Cslib.Probability.PMF

/-! ### 1. Depth-q Cell-Probe Decision Forests -/

/-- Upper bound on the coordinate indices probed anywhere in a decision tree over `ℕ`. -/
@[expose]
def dtreeMaxCoord {A O : Type*} [Fintype A] : DTree ℕ A O → ℕ
  | .leaf _ => 0
  | .node i k => max (i + 1) (Finset.univ.sup fun a => dtreeMaxCoord (k a))

@[simp]
theorem dtreeMaxCoord_leaf {A O : Type*} [Fintype A] (o : O) :
    dtreeMaxCoord (.leaf o : DTree ℕ A O) = 0 := rfl

@[simp]
theorem dtreeMaxCoord_node {A O : Type*} [Fintype A] (i : ℕ) (k : A → DTree ℕ A O) :
    dtreeMaxCoord (.node i k) = max (i + 1) (Finset.univ.sup fun a => dtreeMaxCoord (k a)) := rfl

theorem dtree_eval_eq_of_lt {A O : Type*} [Fintype A] (t : DTree ℕ A O) {s : ℕ}
    (hs : dtreeMaxCoord t ≤ s) {x y : ℕ → A} (hxy : ∀ i < s, x i = y i) :
    t.eval x = t.eval y := by
  induction t with
  | leaf o => simp
  | node i k ih =>
    simp only [dtreeMaxCoord_node, max_le_iff] at hs
    have hxi : x i = y i := hxy i hs.1
    simp only [DTree.eval_node, hxi]
    exact ih (y i) ((Finset.le_sup (Finset.mem_univ (y i))).trans hs.2)

/-- Extend a finite prefix `x : Fin s → A` to `ℕ → A` using default value `d`. -/
@[expose]
def extendFin {s : ℕ} {A : Type*} (d : A) (x : Fin s → A) (i : ℕ) : A :=
  if hi : i < s then x ⟨i, hi⟩ else d

@[simp]
theorem extendFin_lt {s : ℕ} {A : Type*} (d : A) (x : Fin s → A) {i : ℕ} (hi : i < s) :
    extendFin d x i = x ⟨i, hi⟩ := by
  simp [extendFin, hi]

@[simp]
theorem extendFin_ge {s : ℕ} {A : Type*} (d : A) (x : Fin s → A) {i : ℕ} (hi : s ≤ i) :
    extendFin d x i = d := by
  simp [extendFin, Nat.not_lt.mpr hi]

/-- Map a function over the leaves of a decision tree. -/
@[expose]
def dtreeMap {I A O₁ O₂ : Type*} (g : O₁ → O₂) : DTree I A O₁ → DTree I A O₂
  | .leaf o => .leaf (g o)
  | .node addr br => .node addr fun a => dtreeMap g (br a)

@[simp]
theorem dtreeMap_depth_le {I A O₁ O₂ : Type*} [Fintype A] (g : O₁ → O₂) (t : DTree I A O₁) :
    (dtreeMap g t).depth ≤ t.depth := by
  induction t with
  | leaf o => simp [dtreeMap]
  | node addr br ih =>
    simp only [dtreeMap, DTree.depth_node]
    refine Nat.add_le_add_left (Finset.sup_le fun a _ => ?_) 1
    exact (ih a).trans (Finset.le_sup (f := fun u => (br u).depth) (Finset.mem_univ a))

@[simp]
theorem dtreeMap_eval {I A O₁ O₂ : Type*} (g : O₁ → O₂) (t : DTree I A O₁) (x : I → A) :
    (dtreeMap g t).eval x = g (t.eval x) := by
  induction t with
  | leaf o => simp [dtreeMap]
  | node addr br ih => simp [dtreeMap, ih]

/-- A depth-`q` forest `f : W^ℕ → Out^m` with word size `w` and output alphabet `Out`
(Definition 1). -/
@[ext]
structure DepthQForest (m w : ℕ) (Out : Type*) (q : ℕ) where
  /-- Decision tree for each of the `m` output queries. -/
  trees : Fin m → DTree ℕ (Word w) Out
  /-- Depth bound ensuring every tree makes at most `q` probes. -/
  depth_le : ∀ i, (trees i).depth ≤ q

/-- Evaluate a `DepthQForest` on an infinite word stream `x : ℕ → Word w`. -/
@[expose]
def DepthQForest.eval {m w : ℕ} {Out : Type*} {q : ℕ} (f : DepthQForest m w Out q)
    (x : ℕ → Word w) : Fin m → Out :=
  fun i => (f.trees i).eval x

@[simp]
theorem DepthQForest.eval_apply {m w : ℕ} {Out : Type*} {q : ℕ} (f : DepthQForest m w Out q)
    (x : ℕ → Word w) (i : Fin m) : f.eval x i = (f.trees i).eval x := rfl

/-- Finite coordinate bound beyond which `f` makes no probes. -/
@[expose]
def DepthQForest.supportBound {m w : ℕ} {Out : Type*} {q : ℕ} (f : DepthQForest m w Out q) : ℕ :=
  Finset.univ.sup fun i => dtreeMaxCoord (f.trees i)

theorem DepthQForest.eval_eq_of_lt {m w : ℕ} {Out : Type*} {q : ℕ} (f : DepthQForest m w Out q)
    {s : ℕ} (hs : f.supportBound ≤ s) {x y : ℕ → Word w} (hxy : ∀ i < s, x i = y i) :
    f.eval x = f.eval y := by
  funext i
  exact dtree_eval_eq_of_lt (f.trees i)
    ((Finset.le_sup (Finset.mem_univ i)).trans hs) hxy

/-- Output distribution `f(U_{W^ℕ})` as a `PMF` (finite-support projection of `U_{W^ℕ}`). -/
@[expose]
noncomputable def DepthQForest.outputPMF {m w : ℕ} {Out : Type*} {q : ℕ}
    (f : DepthQForest m w Out q) : PMF (Fin m → Out) :=
  (uniformOfFintype (Fin f.supportBound → Word w)).map
    fun x => f.eval (extendFin (fun _ => false) x)

theorem DepthQForest.outputPMF_eq_map_uniform {m w : ℕ} {Out : Type*} {q : ℕ}
    (f : DepthQForest m w Out q) {s : ℕ} (hs : f.supportBound ≤ s) :
    f.outputPMF = (uniformOfFintype (Fin s → Word w)).map
      fun x => f.eval (extendFin (fun _ => false) x) := by
  let proj : (Fin s → Word w) → (Fin f.supportBound → Word w) :=
    fun x i => x (Fin.castLE hs i)
  have hproj_map : (uniformOfFintype (Fin s → Word w)).map proj =
      uniformOfFintype (Fin f.supportBound → Word w) := by
    ext y
    rw [PMF.map_apply, uniformOfFintype_apply]
    let split : (Fin s → Word w) ≃
        (Fin f.supportBound → Word w) × ({i : Fin s // f.supportBound ≤ i.1} → Word w) :=
      { toFun := fun x => (proj x, fun i => x i.1)
        invFun := fun p j => if hj : j.1 < f.supportBound then p.1 ⟨j.1, hj⟩ else p.2 ⟨j, by omega⟩
        left_inv := fun x => by
          funext j
          by_cases hj : j.1 < f.supportBound <;> simp [proj, hj]
        right_inv := fun p => by
          ext j
          · simp [proj, j.2]
          · have hnot : ¬ j.1.1 < f.supportBound := Nat.not_lt.mpr j.2
            simp [hnot] }
    rw [← Equiv.tsum_eq split.symm, tsum_fintype, Fintype.sum_prod_type]
    have hsplit_eq : ∀ (a : Fin f.supportBound → Word w)
        (b : {i : Fin s // f.supportBound ≤ i.1} → Word w),
        (y = proj (split.symm (a, b))) ↔ y = a := by
      intro a b
      constructor <;> intro hp <;> funext i
      · simpa [split, proj, i.2] using congrFun hp i
      · subst hp; simp [split, proj, i.2]
    simp_rw [hsplit_eq, uniformOfFintype_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_ite, mul_zero]
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_univ, ↓reduceIte]
    have hcard_split : Fintype.card (Fin s → Word w) =
        Fintype.card (Fin f.supportBound → Word w) *
          Fintype.card ({i : Fin s // f.supportBound ≤ i.1} → Word w) := by
      rw [← Fintype.card_prod]
      exact Fintype.card_congr split
    rw [hcard_split, Nat.cast_mul, ENNReal.mul_inv (Or.inl (by exact_mod_cast Fintype.card_ne_zero))
      (Or.inl (ENNReal.natCast_ne_top _)), mul_comm, mul_assoc,
      ENNReal.inv_mul_cancel (by exact_mod_cast Fintype.card_ne_zero)
        (ENNReal.natCast_ne_top _), mul_one]
  rw [DepthQForest.outputPMF, ← hproj_map, PMF.map_comp]
  congr 1
  funext x
  exact f.eval_eq_of_lt le_rfl fun i hi => by
    simp [proj, extendFin, hi, Nat.lt_of_lt_of_le hi hs]

/-- A finite-input depth-`q` forest `f : W^s → Out^m`. -/
@[ext]
structure FiniteForest (m s w : ℕ) (Out : Type*) (q : ℕ) where
  /-- Decision tree for each of the `m` output queries. -/
  trees : Fin m → DTree (Fin s) (Word w) Out
  /-- Depth bound ensuring every tree makes at most `q` probes. -/
  depth_le : ∀ i, (trees i).depth ≤ q

/-- Evaluate a `FiniteForest` on `x : Fin s → Word w`. -/
@[expose]
def FiniteForest.eval {m s w : ℕ} {Out : Type*} {q : ℕ} (f : FiniteForest m s w Out q)
    (x : Fin s → Word w) : Fin m → Out :=
  fun i => (f.trees i).eval x

@[simp]
theorem FiniteForest.eval_apply {m s w : ℕ} {Out : Type*} {q : ℕ} (f : FiniteForest m s w Out q)
    (x : Fin s → Word w) (i : Fin m) : f.eval x i = (f.trees i).eval x := rfl

/-- Restrict a `DTree ℕ A O` whose coordinates are `< s` to `DTree (Fin s) A O`. -/
def dtreeRestrict {A O : Type*} (s : ℕ) (hs : 0 < s) : DTree ℕ A O → DTree (Fin s) A O
  | .leaf o => .leaf o
  | .node i k => .node ⟨min i (s - 1), by omega⟩ fun a => dtreeRestrict s hs (k a)

theorem dtreeRestrict_eval {A O : Type*} [Fintype A] (s : ℕ) (hs : 0 < s)
    (t : DTree ℕ A O) (ht : dtreeMaxCoord t ≤ s) (x : Fin s → A) (d : A) :
    (dtreeRestrict s hs t).eval x = t.eval (extendFin d x) := by
  induction t with
  | leaf o => simp [dtreeRestrict]
  | node i k ih =>
    simp only [dtreeMaxCoord_node, max_le_iff] at ht
    have him : min i (s - 1) = i := Nat.min_eq_left (by omega)
    simp only [dtreeRestrict, DTree.eval_node, extendFin_lt d x ht.1]
    have hidx : (⟨min i (s - 1), by omega⟩ : Fin s) = ⟨i, ht.1⟩ := Fin.ext him
    rw [hidx]
    exact ih (x ⟨i, ht.1⟩) ((Finset.le_sup (Finset.mem_univ (x ⟨i, ht.1⟩))).trans ht.2)

theorem dtreeRestrict_depth_le {A O : Type*} [Fintype A] (s : ℕ) (hs : 0 < s)
    (t : DTree ℕ A O) : (dtreeRestrict s hs t).depth ≤ t.depth := by
  induction t with
  | leaf o => simp [dtreeRestrict]
  | node i k ih =>
    simp only [dtreeRestrict, DTree.depth_node]
    refine Nat.add_le_add_left (Finset.sup_le fun a _ => ?_) 1
    exact (ih a).trans (Finset.le_sup (f := fun b => (k b).depth) (Finset.mem_univ a))

/-- Convert a `DepthQForest` to a `FiniteForest` on `Fin s` for `0 < s`. -/
def DepthQForest.toFiniteForest {m w : ℕ} {Out : Type*} {q : ℕ} (f : DepthQForest m w Out q)
    (s : ℕ) (hs : 0 < s) : FiniteForest m s w Out q where
  trees i := dtreeRestrict s hs (f.trees i)
  depth_le i := (dtreeRestrict_depth_le s hs (f.trees i)).trans (f.depth_le i)

theorem DepthQForest.toFiniteForest_eval {m w : ℕ} {Out : Type*} {q : ℕ}
    (f : DepthQForest m w Out q) {s : ℕ} (hs_pos : 0 < s) (hs : f.supportBound ≤ s)
    (x : Fin s → Word w) :
    (f.toFiniteForest s hs_pos).eval x = f.eval (extendFin (fun _ => false) x) := by
  funext i
  exact dtreeRestrict_eval s hs_pos (f.trees i)
    ((Finset.le_sup (Finset.mem_univ i)).trans hs) x (fun _ => false)

theorem DepthQForest.outputPMF_eq_toFiniteForest {m w : ℕ} {Out : Type*} {q : ℕ}
    (f : DepthQForest m w Out q) {s : ℕ} (hs_pos : 0 < s) (hs : f.supportBound ≤ s) :
    f.outputPMF =
      (uniformOfFintype (Fin s → Word w)).map (f.toFiniteForest s hs_pos).eval := by
  rw [f.outputPMF_eq_map_uniform hs]
  congr 1
  funext x
  exact (f.toFiniteForest_eval hs_pos hs x).symm

/-! ### 2. Entropy Loss and Almost Pairwise Independence -/

/-- Entropy loss `log₂(|D| / |D'|)` of a subset `D' ⊆ D` (Section 3). -/
@[expose]
noncomputable def entropyLoss {α : Type*} (D' D : Finset α) : ℝ :=
  Real.logb 2 ((D.card : ℝ) / (D'.card : ℝ))

theorem entropyLoss_nonneg_of_subset {α : Type*} {D' D : Finset α}
    (hsub : D' ⊆ D) (hD' : D'.Nonempty) : 0 ≤ entropyLoss D' D := by
  rw [entropyLoss]
  refine Real.logb_nonneg (by norm_num) ?_
  rw [one_le_div (Nat.cast_pos.mpr hD'.card_pos)]
  exact_mod_cast Finset.card_le_card hsub

theorem entropyLoss_self {α : Type*} {D : Finset α} (hD : D.Nonempty) :
    entropyLoss D D = 0 := by
  have hpos : (0 : ℝ) < (D.card : ℝ) := Nat.cast_pos.mpr hD.card_pos
  simp [entropyLoss, div_self hpos.ne']

theorem entropyLoss_trans {α : Type*} {D₂ D₁ D₀ : Finset α}
    (h₂ : D₂.Nonempty) (h₁ : D₁.Nonempty) (h₀ : D₀.Nonempty) :
    entropyLoss D₂ D₀ = entropyLoss D₂ D₁ + entropyLoss D₁ D₀ := by
  have c2 : (D₂.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr h₂.card_pos).ne'
  have c1 : (D₁.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr h₁.card_pos).ne'
  have hpos1 : (0 : ℝ) < (D₁.card : ℝ) / (D₂.card : ℝ) :=
    div_pos (Nat.cast_pos.mpr h₁.card_pos) (Nat.cast_pos.mpr h₂.card_pos)
  have hpos2 : (0 : ℝ) < (D₀.card : ℝ) / (D₁.card : ℝ) :=
    div_pos (Nat.cast_pos.mpr h₀.card_pos) (Nat.cast_pos.mpr h₁.card_pos)
  simp only [entropyLoss, ← Real.logb_mul hpos1.ne' hpos2.ne']
  congr 1
  field_simp

theorem two_rpow_entropyLoss {α : Type*} {D' D : Finset α} (hD' : D'.Nonempty) (hD : D.Nonempty) :
    (2 : ℝ) ^ entropyLoss D' D = (D.card : ℝ) / (D'.card : ℝ) := by
  have hpos : 0 < (D.card : ℝ) / (D'.card : ℝ) :=
    div_pos (Nat.cast_pos.mpr hD.card_pos) (Nat.cast_pos.mpr hD'.card_pos)
  exact Real.rpow_logb two_pos (by norm_num) hpos

theorem entropyLoss_le_logb_of_div_le {α : Type*} {D' D : Finset α}
    (hD' : D'.Nonempty) (hD : D.Nonempty) {c : ℝ}
    (hc : (D.card : ℝ) / (D'.card : ℝ) ≤ c) :
    entropyLoss D' D ≤ Real.logb 2 c := by
  have hpos : 0 < (D.card : ℝ) / (D'.card : ℝ) :=
    div_pos (Nat.cast_pos.mpr hD.card_pos) (Nat.cast_pos.mpr hD'.card_pos)
  exact Real.logb_le_logb_of_le (by norm_num) hpos hc

/-- Two jointly distributed random variables `(X, Y)` are `ε`-independent if their joint
distribution is `ε`-close in statistical distance to the product of their marginals
(Definition 13). -/
@[expose]
def IsEpsIndep {α β : Type*} [Fintype α] [Fintype β] (joint : PMF (α × β)) (ε : ℝ) : Prop :=
  dist joint ((joint.map Prod.fst).bind fun a => (joint.map Prod.snd).map (a, ·)) ≤ ε

theorem isEpsIndep_iff {α β : Type*} [Fintype α] [Fintype β] (joint : PMF (α × β)) (ε : ℝ) :
    IsEpsIndep joint ε ↔
      dist joint ((joint.map Prod.fst).bind fun a => (joint.map Prod.snd).map (a, ·)) ≤ ε :=
  Iff.rfl

theorem IsEpsIndep.mono {α β : Type*} [Fintype α] [Fintype β] {joint : PMF (α × β)}
    {ε₁ ε₂ : ℝ} (h : IsEpsIndep joint ε₁) (hε : ε₁ ≤ ε₂) : IsEpsIndep joint ε₂ :=
  h.trans hε

/-! ### 3. Target Distributions: Rank, Pred, and CMPred -/

/-- `Rank(x)` for `x ∈ {0,1}^m`: `y_i = ∑_{j ≤ i} x_j` (Definition 2). -/
@[expose]
def rankMap {m : ℕ} (x : Fin m → Bool) : Fin m → Fin (m + 1) :=
  fun i => ⟨(Finset.univ.filter fun j : Fin m => j ≤ i ∧ x j = true).card,
    Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans (by simp))⟩

/-- `Example 3`: `Rank(0, 1, 0, 1) = (0, 1, 1, 2)`. -/
theorem example_3 :
    rankMap ![false, true, false, true] = ![0, 1, 1, 2] := by
  decide

theorem rankMap_injective {m : ℕ} : Function.Injective (rankMap (m := m)) := by
  intro x y hxy
  funext i
  have hi : (rankMap x i).1 = (rankMap y i).1 := congrArg Fin.val (congrFun hxy i)
  rcases Nat.eq_zero_or_pos i.1 with h0 | hpos
  · let z0 : Fin m := ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) i.2⟩
    have hiz : i = z0 := Fin.ext h0
    have hfilt : ∀ z : Fin m → Bool,
        (Finset.univ.filter fun j : Fin m => j ≤ z0 ∧ z j = true) =
        if z z0 = true then {z0} else ∅ := by
      intro z
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs with hz
      · simp only [Finset.mem_singleton]
        constructor
        · rintro ⟨hj0, _⟩
          exact Fin.ext (Nat.le_zero.mp hj0)
        · rintro rfl
          exact ⟨le_rfl, hz⟩
      · simp only [Finset.notMem_empty, iff_false, not_and]
        intro hj0
        have hj' : j = z0 := Fin.ext (Nat.le_zero.mp hj0)
        subst hj'
        exact hz
    rw [hiz] at hi ⊢
    rw [rankMap, rankMap] at hi
    dsimp only at hi
    rw [hfilt x, hfilt y] at hi
    cases hx : x z0 <;> cases hy : y z0 <;> simp_all
  · let ip : Fin m := ⟨i.1 - 1, by omega⟩
    have hip : (rankMap x ip).1 = (rankMap y ip).1 := congrArg Fin.val (congrFun hxy ip)
    have hstep : ∀ z : Fin m → Bool,
        (rankMap z i).1 = (rankMap z ip).1 + if z i = true then 1 else 0 := by
      intro z
      simp only [rankMap]
      have hdisj : Disjoint
          (Finset.univ.filter fun j : Fin m => j ≤ ip ∧ z j = true)
          (if z i = true then {i} else ∅) := by
        split_ifs with hz
        · rw [Finset.disjoint_singleton_right, Finset.mem_filter]
          rintro ⟨_, hle, _⟩
          change i.1 ≤ i.1 - 1 at hle
          omega
        · exact Finset.disjoint_empty_right _
      have hunion : (Finset.univ.filter fun j : Fin m => j ≤ i ∧ z j = true) =
          (Finset.univ.filter fun j : Fin m => j ≤ ip ∧ z j = true) ∪
            (if z i = true then {i} else ∅) := by
        ext j
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hji : j = i
        · rw [hji]
          split_ifs with hz
          · simp [hz, show ¬ (i ≤ ip) from by change ¬ (i.1 ≤ i.1 - 1); omega]
          · simp [hz, show ¬ (i ≤ ip) from by change ¬ (i.1 ≤ i.1 - 1); omega]
        · have hjle : j ≤ i ↔ j ≤ ip := by
            change j.1 ≤ i.1 ↔ j.1 ≤ i.1 - 1
            have hne : j.1 ≠ i.1 := fun h => hji (Fin.ext h)
            omega
          split_ifs with hz <;> simp [hjle, hji]
      rw [hunion, Finset.card_union_of_disjoint hdisj]
      split_ifs <;> simp
    rw [hstep x, hstep y, hip] at hi
    cases hx : x i <;> cases hy : y i <;> simp_all

/-- Target distribution `Rank(U_{{0,1}^m})`. -/
@[expose]
noncomputable def rankUniformPMF (m : ℕ) : PMF (Fin m → Fin (m + 1)) :=
  (uniformOfFintype (Fin m → Bool)).map rankMap

theorem rankUniformPMF_eq_uniformOfFinset (m : ℕ) :
    rankUniformPMF m =
      uniformOfFinset (Finset.univ.image (rankMap (m := m))) (Finset.univ_nonempty.image _) := by
  classical
  ext y
  rw [rankUniformPMF, PMF.map_apply, uniformOfFinset_apply]
  by_cases hy : y ∈ Finset.univ.image (rankMap (m := m))
  · rcases Finset.mem_image.mp hy with ⟨x, _, rfl⟩
    rw [tsum_fintype, Finset.sum_eq_single x]
    · simp only [hy, ↓reduceIte, uniformOfFintype_apply,
        Finset.card_image_of_injective _ rankMap_injective, Finset.card_univ]
    · intro a _ ha
      simp [rankMap_injective.ne ha.symm]
    · intro hx; exact absurd (Finset.mem_univ x) hx
  · simp only [hy, ↓reduceIte]
    rw [tsum_fintype, Finset.sum_eq_zero]
    intro a _
    have hne : y ≠ rankMap a :=
      fun h => hy (h ▸ Finset.mem_image_of_mem rankMap (Finset.mem_univ a))
    simp [hne]

/-- `Pred(x)` for `x ∈ {0,1}^m`: `y_i = max {j + 1 | j ≤ i ∧ x_j = 1}` or `0` (Definition 5). -/
@[expose]
def predMap {m : ℕ} (x : Fin m → Bool) : Fin m → Fin (m + 1) :=
  fun i =>
    let S := Finset.univ.filter fun j : Fin m => j ≤ i ∧ x j = true
    if hS : S.Nonempty then ⟨(S.max' hS).1 + 1, Nat.succ_lt_succ (S.max' hS).2⟩ else 0

/-- Semantic characterization of `predMap x i`. -/
theorem predMap_apply {m : ℕ} (x : Fin m → Bool) (i : Fin m) :
    predMap x i =
      let S := Finset.univ.filter fun j : Fin m => j ≤ i ∧ x j = true
      if hS : S.Nonempty then ⟨(S.max' hS).1 + 1, Nat.succ_lt_succ (S.max' hS).2⟩ else 0 := rfl

/-- Input alphabet `{-, \hat{O}, \hat{*}}` for `CMPred` (Definition 6). -/
inductive CMIn : Type
  | dash | hatO | hatStar
  deriving DecidableEq, Repr

instance : Fintype CMIn :=
  Fintype.ofEquiv (Fin 3)
    { toFun := fun
        | 0 => .dash
        | 1 => .hatO
        | 2 => .hatStar
      invFun := fun
        | .dash => 0
        | .hatO => 1
        | .hatStar => 2
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun x => by cases x <;> rfl }

/-- Output alphabet `{\hat{O}, \hat{*}, O, *}` for `CMPred` (Definition 6). -/
inductive CMOut : Type
  | hatO | hatStar | O | star
  deriving DecidableEq, Repr

instance : Fintype CMOut :=
  Fintype.ofEquiv (Fin 4)
    { toFun := fun
        | 0 => .hatO
        | 1 => .hatStar
        | 2 => .O
        | 3 => .star
      invFun := fun
        | .hatO => 0
        | .hatStar => 1
        | .O => 2
        | .star => 3
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun x => by cases x <;> rfl }

/-- Colored-Multi-Predecessor map `CMPred(M)` (Definition 6). -/
@[expose]
def cmPred {r m : ℕ} (M : Fin r → Fin m → CMIn) : Fin r → Fin m → CMOut :=
  fun i j =>
    match M i j with
    | .hatO => .hatO
    | .hatStar => .hatStar
    | .dash =>
      let S := Finset.univ.filter fun j' : Fin m => j' < j ∧ M i j' ≠ .dash
      if hS : S.Nonempty then
        if M i (S.max' hS) = .hatStar then .star else .O
      else .O

@[simp]
theorem cmPred_of_hatO {r m : ℕ} (M : Fin r → Fin m → CMIn) (i : Fin r) (j : Fin m)
    (h : M i j = .hatO) : cmPred M i j = .hatO := by
  simp [cmPred, h]

@[simp]
theorem cmPred_of_hatStar {r m : ℕ} (M : Fin r → Fin m → CMIn) (i : Fin r) (j : Fin m)
    (h : M i j = .hatStar) : cmPred M i j = .hatStar := by
  simp [cmPred, h]

theorem cmPred_of_dash {r m : ℕ} (M : Fin r → Fin m → CMIn) (i : Fin r) (j : Fin m)
    (h : M i j = .dash) :
    cmPred M i j =
      let S := Finset.univ.filter fun j' : Fin m => j' < j ∧ M i j' ≠ .dash
      if hS : S.Nonempty then
        if M i (S.max' hS) = .hatStar then .star else .O
      else .O := by
  simp [cmPred, h]

/-- `Example 7` from Section 1.1. -/
theorem example_7 :
    cmPred ![![CMIn.dash, CMIn.hatStar, CMIn.dash, CMIn.hatO],
             ![CMIn.dash, CMIn.dash, CMIn.hatStar, CMIn.dash]] =
      ![![CMOut.O, CMOut.hatStar, CMOut.star, CMOut.hatO],
        ![CMOut.O, CMOut.O, CMOut.hatStar, CMOut.star]] := by
  decide

/-- Extract the underlying color (`false` for `O`, `true` for `*`) from a `CMOut` entry. -/
@[expose]
def cmOutColor : CMOut → Bool
  | .hatO | .O => false
  | .hatStar | .star => true

@[simp] theorem cmOutColor_hatO : cmOutColor .hatO = false := rfl
@[simp] theorem cmOutColor_hatStar : cmOutColor .hatStar = true := rfl
@[simp] theorem cmOutColor_O : cmOutColor .O = false := rfl
@[simp] theorem cmOutColor_star : cmOutColor .star = true := rfl

/-- Reconstruct `M` from `CMPred(M)` (Section 1.1 / Section 6). -/
@[expose]
def cmPredInv {r m : ℕ} (Y : Fin r → Fin m → CMOut) : Fin r → Fin m → CMIn :=
  fun i j =>
    match Y i j with
    | .hatO => .hatO
    | .hatStar => .hatStar
    | .O | .star => .dash

@[simp]
theorem cmPredInv_cmPred {r m : ℕ} (M : Fin r → Fin m → CMIn) :
    cmPredInv (cmPred M) = M := by
  funext i j
  simp only [cmPredInv, cmPred]
  cases M i j <;> simp
  split_ifs <;> rfl

/-- Blockwise choices defining the distribution `Π` on `r × m` matrices (Definition 6). -/
abbrev PiBlockChoice (r m w : ℕ) : Type :=
  (i : Fin r) → Fin (m / w ^ (i.1 + 1)) → Fin (w ^ (i.1 + 1)) × Bool

/-- Cardinality of `PiBlockChoice r m w`. -/
theorem card_piBlockChoice (r m w : ℕ) :
    Fintype.card (PiBlockChoice r m w) =
      ∏ i : Fin r, (w ^ (i.1 + 1) * 2) ^ (m / w ^ (i.1 + 1)) := by
  simp only [PiBlockChoice, Fintype.card_pi, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool, Finset.prod_const, Finset.card_univ]

/-- Build the `r × m` matrix from blockwise choices `c : PiBlockChoice r m w`. -/
@[expose]
def piMatrixOfChoice {r m w : ℕ} (_hw : 1 ≤ w) (c : PiBlockChoice r m w) :
    Fin r → Fin m → CMIn :=
  fun i j =>
    let L := w ^ (i.1 + 1)
    let b := j.1 / L
    let off := j.1 % L
    if hb : b < m / L then
      let choice := c i ⟨b, hb⟩
      if choice.1.1 = off then (if choice.2 then .hatStar else .hatO) else .dash
    else .dash

theorem piMatrixOfChoice_apply_lt {r m w : ℕ} (hw : 1 ≤ w) (c : PiBlockChoice r m w)
    (i : Fin r) (j : Fin m) (hb : j.1 / w ^ (i.1 + 1) < m / w ^ (i.1 + 1)) :
    piMatrixOfChoice hw c i j =
      if (c i ⟨j.1 / w ^ (i.1 + 1), hb⟩).1.1 = j.1 % w ^ (i.1 + 1) then
        (if (c i ⟨j.1 / w ^ (i.1 + 1), hb⟩).2 then .hatStar else .hatO)
      else .dash := by
  simp [piMatrixOfChoice, hb]

theorem piMatrixOfChoice_injective {r m w : ℕ} (hw : 1 ≤ w) (hm : w ^ r ∣ m) :
    Function.Injective (piMatrixOfChoice (r := r) (m := m) hw) := by
  intro c₁ c₂ heq
  funext i b
  have hdiv : w ^ (i.1 + 1) ∣ m :=
    dvd_trans (pow_dvd_pow w (Nat.succ_le_of_lt i.2)) hm
  let L := w ^ (i.1 + 1)
  have hL : 0 < L := pow_pos hw _
  let pos₁ := (c₁ i b).1
  let jval := b.1 * L + pos₁.1
  have hj_lt : jval < m := by
    have hmul : (m / L) * L = m := Nat.div_mul_cancel hdiv
    have hb1 : b.1 + 1 ≤ m / L := b.2
    calc jval = b.1 * L + pos₁.1 := rfl
      _ < b.1 * L + L := Nat.add_lt_add_left pos₁.2 _
      _ = (b.1 + 1) * L := by ring
      _ ≤ (m / L) * L := Nat.mul_le_mul_right L hb1
      _ = m := hmul
  let j : Fin m := ⟨jval, hj_lt⟩
  have hdiv_j : j.1 / L = b.1 := by
    change (b.1 * L + pos₁.1) / L = b.1
    rw [Nat.mul_comm b.1 L, Nat.mul_add_div hL, Nat.div_eq_of_lt pos₁.2, add_zero]
  have hmod_j : j.1 % L = pos₁.1 := by
    change (b.1 * L + pos₁.1) % L = pos₁.1
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt pos₁.2]
  have hcell := congrFun (congrFun heq i) j
  change (if hb : j.1 / L < m / L then
      let choice := c₁ i ⟨j.1 / L, hb⟩
      if choice.1.1 = j.1 % L then (if choice.2 then CMIn.hatStar else CMIn.hatO) else CMIn.dash
    else CMIn.dash) =
    (if hb : j.1 / L < m / L then
      let choice := c₂ i ⟨j.1 / L, hb⟩
      if choice.1.1 = j.1 % L then (if choice.2 then CMIn.hatStar else CMIn.hatO) else CMIn.dash
    else CMIn.dash) at hcell
  have hdiv_lt : j.1 / L < m / L := by rw [hdiv_j]; exact b.2
  simp only [hdiv_lt, ↓reduceDIte] at hcell
  have hfin : (⟨j.1 / L, hdiv_lt⟩ : Fin (m / L)) = b := Fin.ext hdiv_j
  rw [hfin, hmod_j] at hcell
  simp only [show (c₁ i b).1.1 = pos₁.1 from rfl, ↓reduceIte] at hcell
  have hpos_eq : (c₂ i b).1.1 = pos₁.1 := by
    by_contra hne
    simp [hne] at hcell
    cases h1 : (c₁ i b).2 <;> simp [h1] at hcell
  have hpos : (c₁ i b).1 = (c₂ i b).1 := Fin.ext hpos_eq.symm
  rw [hpos_eq] at hcell
  simp only [↓reduceIte] at hcell
  have hcol : (c₁ i b).2 = (c₂ i b).2 := by
    cases h1 : (c₁ i b).2 <;> cases h2 : (c₂ i b).2 <;> simp_all
  exact Prod.ext hpos hcol

/-- Distribution `Π` on `r × m` matrices (Definition 6). -/
@[expose]
noncomputable def piPMF (r m w : ℕ) (hw : 1 ≤ w) : PMF (Fin r → Fin m → CMIn) :=
  have : Nonempty (PiBlockChoice r m w) := ⟨fun _ _ => (⟨0, pow_pos hw _⟩, false)⟩
  (uniformOfFintype (PiBlockChoice r m w)).map (piMatrixOfChoice hw)

/-- Target distribution `CMPred(Π)` (Theorem 8). -/
@[expose]
noncomputable def cmPredPMF (r m w : ℕ) (hw : 1 ≤ w) : PMF (Fin r → Fin m → CMOut) :=
  (piPMF r m w hw).map cmPred

theorem cmPredPMF_eq_map_piBlockChoice (r m w : ℕ) (hw : 1 ≤ w) :
    cmPredPMF r m w hw =
      let _ : Nonempty (PiBlockChoice r m w) := ⟨fun _ _ => (⟨0, pow_pos hw _⟩, false)⟩
      (uniformOfFintype (PiBlockChoice r m w)).map fun ch => cmPred (piMatrixOfChoice hw ch) := by
  simp [cmPredPMF, piPMF, PMF.map_comp, Function.comp_def]

private theorem map_uniformOfFintype_injective {α β : Type*} [Fintype α] [Nonempty α]
    [DecidableEq β] (f : α → β) (hf : Function.Injective f) :
    (uniformOfFintype α).map f =
      uniformOfFinset (Finset.univ.image f) (Finset.univ_nonempty.image f) := by
  classical
  ext y
  rw [PMF.map_apply, uniformOfFinset_apply]
  by_cases hy : y ∈ Finset.univ.image f
  · rcases Finset.mem_image.mp hy with ⟨x, _, rfl⟩
    rw [tsum_fintype, Finset.sum_eq_single x]
    · simp only [hy, ↓reduceIte, uniformOfFintype_apply,
        Finset.card_image_of_injective _ hf, Finset.card_univ]
    · intro a _ ha
      simp [hf.ne ha.symm]
    · intro hx; exact absurd (Finset.mem_univ x) hx
  · simp only [hy, ↓reduceIte]
    rw [tsum_fintype, Finset.sum_eq_zero]
    intro a _
    have hne : y ≠ f a := fun h => hy (h ▸ Finset.mem_image_of_mem f (Finset.mem_univ a))
    simp [hne]

theorem piPMF_eq_uniformOfFinset {r m w : ℕ} (hw : 1 ≤ w) (hm : w ^ r ∣ m) :
    piPMF r m w hw =
      uniformOfFinset (Finset.univ.image (piMatrixOfChoice (r := r) (m := m) hw))
        ⟨_, Finset.mem_image_of_mem _
          (Finset.mem_univ (fun _ _ => (⟨0, pow_pos hw _⟩, false)))⟩ := by
  have hne : Nonempty (PiBlockChoice r m w) := ⟨fun _ _ => (⟨0, pow_pos hw _⟩, false)⟩
  exact @map_uniformOfFintype_injective (PiBlockChoice r m w) _ _ hne _
    (piMatrixOfChoice (r := r) (m := m) hw) (piMatrixOfChoice_injective hw hm)

theorem cmPredPMF_eq_uniformOfFinset {r m w : ℕ} (hw : 1 ≤ w) (hm : w ^ r ∣ m) :
    cmPredPMF r m w hw =
      uniformOfFinset
        (Finset.univ.image fun c : PiBlockChoice r m w => cmPred (piMatrixOfChoice hw c))
        ⟨_, Finset.mem_image_of_mem _
          (Finset.mem_univ (fun _ _ => (⟨0, pow_pos hw _⟩, false)))⟩ := by
  have hne : Nonempty (PiBlockChoice r m w) := ⟨fun _ _ => (⟨0, pow_pos hw _⟩, false)⟩
  have hinj : Function.Injective fun c : PiBlockChoice r m w => cmPred (piMatrixOfChoice hw c) :=
    fun c₁ c₂ heq =>
      piMatrixOfChoice_injective hw hm (by simpa [cmPredInv_cmPred] using congrArg cmPredInv heq)
  rw [cmPredPMF, piPMF, PMF.map_comp]
  exact @map_uniformOfFintype_injective (PiBlockChoice r m w) _ _ hne _
    (fun c : PiBlockChoice r m w => cmPred (piMatrixOfChoice hw c)) hinj

/-! ### 4. Comets (Section 4) -/

/-- A `d`-comet is a triple `(i, j, k)` with `i < j < k` and `j - i ≥ d * (k - j)`
(Definition 20). -/
@[expose]
def IsComet (d i j k : ℕ) : Prop :=
  i < j ∧ j < k ∧ d * (k - j) ≤ j - i

/-- A family of comets is disjoint if their `[i, k]` intervals are pairwise disjoint
(Definition 20). -/
@[expose]
def CometsDisjoint {n : ℕ} (cs : Fin n → ℕ × ℕ × ℕ) : Prop :=
  ∀ a b : Fin n, a ≠ b → Disjoint (Finset.Icc (cs a).1 (cs a).2.2)
    (Finset.Icc (cs b).1 (cs b).2.2)

/-! ### 5. Static Data Structures and Sampler Protocols -/

/-- Pack `n` Boolean bits into `⌈n / w⌉` words of `w` bits. -/
@[expose]
def packBits {n w : ℕ} (x : Fin n → Bool) : Fin ((n + w - 1) / w) → Word w :=
  fun i j => if h : i.1 * w + j.1 < n then x ⟨i.1 * w + j.1, h⟩ else false

/-- Semantic characterization of `packBits`. -/
theorem packBits_apply {n w : ℕ} (x : Fin n → Bool) (i : Fin ((n + w - 1) / w)) (j : Fin w) :
    packBits x i j = if h : i.1 * w + j.1 < n then x ⟨i.1 * w + j.1, h⟩ else false := rfl

/-- Static data structure for `f : {0,1}^n → Out^m` with redundancy `r`, word size `w`,
and query depth `q` (Section 1). -/
@[ext]
structure DataStructure (n r m : ℕ) (Out : Type*) (w q : ℕ) where
  /-- Encoding map from `n` input bits to `n + r` stored bits. -/
  encode : (Fin n → Bool) → (Fin (n + r) → Bool)
  /-- Depth-`q` query forest probing the packed `(n + r)`-bit representation. -/
  queryForest : FiniteForest m ((n + r + w - 1) / w) w Out q

/-- Evaluate a static data structure `D` on input `x : Fin n → Bool`. -/
@[expose]
def DataStructure.eval {n r m : ℕ} {Out : Type*} {w q : ℕ}
    (D : DataStructure n r m Out w q) (x : Fin n → Bool) : Fin m → Out :=
  D.queryForest.eval (packBits (D.encode x))

/-- Semantic characterization of `DataStructure.eval`. -/
theorem DataStructure.eval_eq {n r m : ℕ} {Out : Type*} {w q : ℕ}
    (D : DataStructure n r m Out w q) (x : Fin n → Bool) :
    D.eval x = D.queryForest.eval (packBits (D.encode x)) := rfl

/-- Predicate expressing that `D` computes the static data-structure problem `f`. -/
@[expose]
def DataStructure.Solves {n r m : ℕ} {Out : Type*} {w q : ℕ}
    (D : DataStructure n r m Out w q) (f : (Fin n → Bool) → (Fin m → Out)) : Prop :=
  ∀ x, D.eval x = f x

/-- Run a `DTree ℕ A O` on oracle `x`, returning `(output, probedTrace)`. -/
def dtreeRunTrace {A O : Type*} : DTree ℕ A O → (ℕ → A) → O × List (ℕ × A)
  | .leaf o, _ => (o, [])
  | .node addr k, x =>
    let (o, tr) := dtreeRunTrace (k (x addr)) x
    (o, (addr, x addr) :: tr)

theorem dtreeRunTrace_node {A O : Type*} (addr : ℕ) (k : A → DTree ℕ A O) (x : ℕ → A) :
    dtreeRunTrace (.node addr k) x =
      let res := dtreeRunTrace (k (x addr)) x
      (res.1, (addr, x addr) :: res.2) := by
  rfl

theorem dtreeRunTrace_leaf {A O : Type*} (o : O) (x : ℕ → A) :
    dtreeRunTrace (.leaf o) x = (o, []) := by
  rfl

theorem dtreeRunTrace_fst {A O : Type*} (t : DTree ℕ A O) (x : ℕ → A) :
    (dtreeRunTrace t x).1 = t.eval x := by
  induction t with
  | leaf o => simp [dtreeRunTrace]
  | node addr k ih => simpa [dtreeRunTrace] using ih (x addr)

theorem dtreeRunTrace_length {A O : Type*} (t : DTree ℕ A O) (x : ℕ → A) :
    (dtreeRunTrace t x).2.length = t.cost x := by
  induction t with
  | leaf o => simp [dtreeRunTrace]
  | node addr k ih =>
    simp only [dtreeRunTrace, List.length_cons, DTree.cost_node]
    rw [ih (x addr), Nat.add_comm]

/-- Multi-party sampler protocol over `Out^m` with word size `w`, at most `q` probes per party,
and at most `c` total communication bits (Definition 11).

Each turn is scheduled as a function `nextParty` of the public transcript `τ : List Bool`.
When `nextParty τ = some i`, Party `i` runs a local query tree `turnTree i τ (view i)` up to
remaining probe budget; it returns `some b` to broadcast `b` or `none` to end communication.
At termination, each Party `i` runs `finalTree i τ (view i)` up to its remaining probe budget. -/
structure SamplerProtocol (m w : ℕ) (Out : Type*) (q c : ℕ) where
  /-- Fallback output symbol when a party exhausts its probe budget. -/
  defaultOut : Out
  /-- Turn-scheduling function mapping the current transcript to the active party (or `none`). -/
  nextParty : List Bool → Option (Fin m)
  /-- Adaptive probe tree used by party `i` on transcript `τ` and local view to pick a message. -/
  turnTree : Fin m → List Bool → List (ℕ × Word w) → DTree ℕ (Word w) (Option Bool)
  /-- Final adaptive probe tree used by party `i` to produce its output coordinate. -/
  finalTree : Fin m → List Bool → List (ℕ × Word w) → DTree ℕ (Word w) Out

/-- Execute a `SamplerProtocol` from transcript `τ` and private views/budgets. -/
def SamplerProtocol.execAux {m w : ℕ} {Out : Type*} {q c : ℕ}
    (P : SamplerProtocol m w Out q c) (x : ℕ → Word w) :
    ℕ → List Bool → (Fin m → List (ℕ × Word w)) → (Fin m → ℕ) →
      List Bool × (Fin m → Out)
  | 0, τ, views, rem =>
    (τ, fun i => ((P.finalTree i τ (views i)).truncate (rem i) P.defaultOut).eval x)
  | k + 1, τ, views, rem =>
    if τ.length < c then
      match P.nextParty τ with
      | none =>
        (τ, fun i => ((P.finalTree i τ (views i)).truncate (rem i) P.defaultOut).eval x)
      | some i =>
        let t := (P.turnTree i τ (views i)).truncate (rem i) none
        let res := dtreeRunTrace t x
        let views' := Function.update views i (views i ++ res.2)
        let rem' := Function.update rem i (rem i - res.2.length)
        match res.1 with
        | none =>
          (τ, fun j => ((P.finalTree j τ (views' j)).truncate (rem' j) P.defaultOut).eval x)
        | some b =>
          P.execAux x k (τ ++ [b]) views' rem'
    else
      (τ, fun i => ((P.finalTree i τ (views i)).truncate (rem i) P.defaultOut).eval x)

theorem SamplerProtocol.execAux_zero {m w : ℕ} {Out : Type*} {q c : ℕ}
    (P : SamplerProtocol m w Out q c) (x : ℕ → Word w)
    (τ : List Bool) (views : Fin m → List (ℕ × Word w)) (rem : Fin m → ℕ) :
    P.execAux x 0 τ views rem =
      (τ, fun i => ((P.finalTree i τ (views i)).truncate (rem i) P.defaultOut).eval x) := by
  rfl

theorem SamplerProtocol.execAux_succ {m w : ℕ} {Out : Type*} {q c : ℕ}
    (P : SamplerProtocol m w Out q c) (x : ℕ → Word w) (k : ℕ)
    (τ : List Bool) (views : Fin m → List (ℕ × Word w)) (rem : Fin m → ℕ) :
    P.execAux x (k + 1) τ views rem =
      if τ.length < c then
        match P.nextParty τ with
        | none =>
          (τ, fun i => ((P.finalTree i τ (views i)).truncate (rem i) P.defaultOut).eval x)
        | some i =>
          let t := (P.turnTree i τ (views i)).truncate (rem i) none
          let res := dtreeRunTrace t x
          let views' := Function.update views i (views i ++ res.2)
          let rem' := Function.update rem i (rem i - res.2.length)
          match res.1 with
          | none =>
            (τ, fun j => ((P.finalTree j τ (views' j)).truncate (rem' j) P.defaultOut).eval x)
          | some b =>
            P.execAux x k (τ ++ [b]) views' rem'
      else
        (τ, fun i => ((P.finalTree i τ (views i)).truncate (rem i) P.defaultOut).eval x) := by
  rfl

/-- Evaluate a `SamplerProtocol` on input `x : ℕ → Word w`. -/
def SamplerProtocol.eval {m w : ℕ} {Out : Type*} {q c : ℕ}
    (P : SamplerProtocol m w Out q c) (x : ℕ → Word w) : Fin m → Out :=
  (P.execAux x c [] (fun _ => []) (fun _ => q)).2

theorem SamplerProtocol.eval_eq {m w : ℕ} {Out : Type*} {q c : ℕ}
    (P : SamplerProtocol m w Out q c) (x : ℕ → Word w) :
    P.eval x = (P.execAux x c [] (fun _ => []) (fun _ => q)).2 := by
  rfl

/-- Final communication transcript produced by `P` on input `x`. -/
def SamplerProtocol.transcript {m w : ℕ} {Out : Type*} {q c : ℕ}
    (P : SamplerProtocol m w Out q c) (x : ℕ → Word w) : List Bool :=
  (P.execAux x c [] (fun _ => []) (fun _ => q)).1

/-- Helper accumulating the probed trace while binding a continuation onto a `DTree`. -/
def dtreeBindTraceGo {A O₁ O₂ : Type*} (k : O₁ → List (ℕ × A) → DTree ℕ A O₂) :
    DTree ℕ A O₁ → List (ℕ × A) → DTree ℕ A O₂
  | .leaf o, acc => k o acc.reverse
  | .node addr br, acc => .node addr fun a => dtreeBindTraceGo k (br a) ((addr, a) :: acc)

/-- Monadic bind on `DTree` that passes the probed `(addr, value)` trace to `k`. -/
def dtreeBindTrace {A O₁ O₂ : Type*} (t : DTree ℕ A O₁)
    (k : O₁ → List (ℕ × A) → DTree ℕ A O₂) : DTree ℕ A O₂ :=
  dtreeBindTraceGo k t []

private theorem dtreeBindTrace_eval_aux {A O₁ O₂ : Type*} (t : DTree ℕ A O₁)
    (k : O₁ → List (ℕ × A) → DTree ℕ A O₂) (x : ℕ → A) (acc : List (ℕ × A)) :
    (dtreeBindTraceGo k t acc).eval x =
      (k (dtreeRunTrace t x).1 (acc.reverse ++ (dtreeRunTrace t x).2)).eval x := by
  induction t generalizing acc with
  | leaf o =>
    simp [dtreeBindTraceGo, dtreeRunTrace]
  | node addr br ih =>
    simp only [dtreeBindTraceGo, DTree.eval_node, dtreeRunTrace]
    rw [ih (x addr) ((addr, x addr) :: acc)]
    simp [List.reverse_cons, List.append_assoc]

theorem dtreeBindTrace_eval {A O₁ O₂ : Type*} (t : DTree ℕ A O₁)
    (k : O₁ → List (ℕ × A) → DTree ℕ A O₂) (x : ℕ → A) :
    (dtreeBindTrace t k).eval x =
      (k (dtreeRunTrace t x).1 (dtreeRunTrace t x).2).eval x := by
  simpa [dtreeBindTrace] using dtreeBindTrace_eval_aux t k x []

private theorem dtreeBindTrace_depth_aux {A O₁ O₂ : Type*} [Fintype A]
    (t : DTree ℕ A O₁) (k : O₁ → List (ℕ × A) → DTree ℕ A O₂)
    (acc : List (ℕ × A)) {d : ℕ}
    (ht : t.depth ≤ d)
    (hk : ∀ o tr, tr.length ≤ d → (k o (acc.reverse ++ tr)).depth ≤ d - tr.length) :
    (dtreeBindTraceGo k t acc).depth ≤ d := by
  induction t generalizing d acc with
  | leaf o =>
    simpa [dtreeBindTraceGo] using hk o [] (Nat.zero_le d)
  | node addr br ih =>
    simp only [DTree.depth_node] at ht
    rcases d with _ | d'
    · omega
    · simp only [dtreeBindTraceGo, DTree.depth_node]
      refine (Nat.add_le_add_left (Finset.sup_le fun a _ => ?_) 1).trans
        (le_of_eq (Nat.add_comm 1 d'))
      have hbr : (br a).depth ≤ d' := by
        have h1 : (br a).depth ≤ Finset.univ.sup (fun b => (br b).depth) :=
          Finset.le_sup (f := fun b => (br b).depth) (Finset.mem_univ a)
        omega
      refine ih a ((addr, a) :: acc) hbr ?_
      intro o tr htr
      have htr1 : ((addr, a) :: tr).length ≤ d' + 1 := by simp; omega
      have hk1 := hk o ((addr, a) :: tr) htr1
      simpa [List.reverse_cons, List.append_assoc] using hk1

theorem dtreeBindTrace_depth {A O₁ O₂ : Type*} [Fintype A]
    (t : DTree ℕ A O₁) (k : O₁ → List (ℕ × A) → DTree ℕ A O₂) {d : ℕ}
    (ht : t.depth ≤ d) (hk : ∀ o tr, tr.length ≤ d → (k o tr).depth ≤ d - tr.length) :
    (dtreeBindTrace t k).depth ≤ d := by
  simpa [dtreeBindTrace] using dtreeBindTrace_depth_aux t k [] ht (by simpa using hk)

private theorem dtreeMaxCoord_le_dtreeBindTrace {A O₁ O₂ : Type*} [Fintype A]
    (t : DTree ℕ A O₁) (f : O₁ → List (ℕ × A) → DTree ℕ A O₂) :
    dtreeMaxCoord t ≤ dtreeMaxCoord (dtreeBindTrace t f) := by
  have haux : ∀ acc : List (ℕ × A),
      dtreeMaxCoord t ≤ dtreeMaxCoord (dtreeBindTraceGo f t acc) := by
    induction t with
    | leaf o => intro acc; simp
    | node addr br ih =>
      intro acc
      simp only [dtreeBindTraceGo, dtreeMaxCoord_node, max_le_iff]
      refine ⟨le_max_left _ _, ?_⟩
      refine (Finset.sup_le fun a _ => ?_).trans (le_max_right _ _)
      have hsub : dtreeMaxCoord (dtreeBindTraceGo f (br a) ((addr, a) :: acc)) ≤
          Finset.univ.sup fun b => dtreeMaxCoord (dtreeBindTraceGo f (br b) ((addr, b) :: acc)) :=
        Finset.le_sup (f := fun b => dtreeMaxCoord (dtreeBindTraceGo f (br b) ((addr, b) :: acc)))
          (Finset.mem_univ a)
      exact (ih a ((addr, a) :: acc)).trans hsub
  exact haux []

private theorem dtreeMaxCoord_dtreeBindTrace_branch {A O₁ O₂ : Type*} [Fintype A]
    (t : DTree ℕ A O₁) (f : O₁ → List (ℕ × A) → DTree ℕ A O₂) (x : ℕ → A) :
    dtreeMaxCoord (f (dtreeRunTrace t x).1 (dtreeRunTrace t x).2) ≤
      dtreeMaxCoord (dtreeBindTrace t f) := by
  have haux : ∀ acc : List (ℕ × A),
      dtreeMaxCoord (f (dtreeRunTrace t x).1 (acc.reverse ++ (dtreeRunTrace t x).2)) ≤
        dtreeMaxCoord (dtreeBindTraceGo f t acc) := by
    induction t with
    | leaf o => intro acc; simp [dtreeBindTraceGo, dtreeRunTrace]
    | node addr br ih =>
      intro acc
      simp only [dtreeBindTraceGo, dtreeRunTrace, dtreeMaxCoord_node]
      have h1 := ih (x addr) ((addr, x addr) :: acc)
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at h1
      have hsub : dtreeMaxCoord (dtreeBindTraceGo f (br (x addr)) ((addr, x addr) :: acc)) ≤
          Finset.univ.sup fun b =>
            dtreeMaxCoord (dtreeBindTraceGo f (br b) ((addr, b) :: acc)) :=
        Finset.le_sup (f := fun b => dtreeMaxCoord (dtreeBindTraceGo f (br b) ((addr, b) :: acc)))
          (Finset.mem_univ (x addr))
      exact h1.trans (hsub.trans (le_max_right _ _))
  simpa [dtreeBindTrace] using haux []

private theorem dtreeRunTrace_eq_of_lt {A O : Type*} [Fintype A] (t : DTree ℕ A O) {s : ℕ}
    (hs : dtreeMaxCoord t ≤ s) {x y : ℕ → A} (hxy : ∀ i < s, x i = y i) :
    dtreeRunTrace t x = dtreeRunTrace t y := by
  induction t with
  | leaf o => rfl
  | node addr br ih =>
    simp only [dtreeMaxCoord_node, max_le_iff] at hs
    have haddr : x addr = y addr := hxy addr hs.1
    simp only [dtreeRunTrace, haddr]
    rw [ih (y addr) ((Finset.le_sup (Finset.mem_univ (y addr))).trans hs.2)]

/-- Depth-`q` decision tree for Party `i` simulating `P` against a fixed target transcript
`τTarget` (Section 8). -/
def SamplerProtocol.partyTreeAux {m w : ℕ} {Out : Type*} {q c : ℕ}
    (P : SamplerProtocol m w Out q c) (i : Fin m) (τTarget : List Bool) :
    ℕ → List Bool → List (ℕ × Word w) → ℕ → DTree ℕ (Word w) Out
  | 0, τ, view, rem => (P.finalTree i τ view).truncate rem P.defaultOut
  | k + 1, τ, view, rem =>
    if τ.length < c then
      match P.nextParty τ with
      | none =>
        if τ = τTarget then (P.finalTree i τ view).truncate rem P.defaultOut
        else .leaf P.defaultOut
      | some j =>
        if j = i then
          let t := (P.turnTree i τ view).truncate rem none
          dtreeBindTrace t fun res tr =>
            match res with
            | none =>
              if τ = τTarget then
                (P.finalTree i τ (view ++ tr)).truncate (rem - tr.length) P.defaultOut
              else .leaf P.defaultOut
            | some b =>
              if τ ++ [b] = τTarget.take (τ.length + 1) then
                P.partyTreeAux i τTarget k (τ ++ [b]) (view ++ tr) (rem - tr.length)
              else .leaf P.defaultOut
        else
          if τ = τTarget then
            (P.finalTree i τ view).truncate rem P.defaultOut
          else if hpref : τ.length < τTarget.length then
            let b := τTarget[τ.length]'hpref
            P.partyTreeAux i τTarget k (τ ++ [b]) view rem
          else .leaf P.defaultOut
    else
      (P.finalTree i τ view).truncate rem P.defaultOut

/-- Depth-`q` forest corresponding to fixing the communication transcript of `P` to `τTarget`. -/
def SamplerProtocol.partyForest {m w : ℕ} {Out : Type*} {q c : ℕ}
    (P : SamplerProtocol m w Out q c) (τTarget : List Bool) : DepthQForest m w Out q where
  trees i := P.partyTreeAux i τTarget c [] [] q
  depth_le i := by
    have haux : ∀ k τ view rem, (P.partyTreeAux i τTarget k τ view rem).depth ≤ rem := by
      intro k
      induction k with
      | zero =>
        intro τ view rem
        exact DTree.depth_truncate_le rem P.defaultOut _
      | succ k ih =>
        intro τ view rem
        rw [SamplerProtocol.partyTreeAux]
        by_cases hlen : τ.length < c
        · simp only [hlen, ↓reduceIte]
          cases P.nextParty τ with
          | none =>
            dsimp only
            by_cases hdone : τ = τTarget
            · simp only [hdone, ↓reduceIte]
              exact DTree.depth_truncate_le rem P.defaultOut _
            · simp [hdone]
          | some j =>
            dsimp only
            by_cases hj : j = i
            · simp only [hj, ↓reduceIte]
              refine dtreeBindTrace_depth _ _ (DTree.depth_truncate_le rem none _) ?_
              intro res tr _
              cases res with
              | none =>
                dsimp only
                by_cases hdone : τ = τTarget
                · simp only [hdone, ↓reduceIte]
                  exact DTree.depth_truncate_le (rem - tr.length) P.defaultOut _
                · simp [hdone]
              | some b =>
                dsimp only
                by_cases htake : τ ++ [b] = τTarget.take (τ.length + 1)
                · simp only [htake, ↓reduceIte]
                  exact ih _ _ _
                · simp [htake]
            · simp only [hj, ↓reduceIte]
              by_cases hdone : τ = τTarget
              · simp only [hdone, ↓reduceIte]
                exact DTree.depth_truncate_le rem P.defaultOut _
              · simp only [hdone, ↓reduceIte]
                by_cases hpref : τ.length < τTarget.length
                · simp only [hpref, ↓reduceDIte]
                  exact ih _ _ _
                · simp [hpref]
        · simp only [hlen, ↓reduceIte]
          exact DTree.depth_truncate_le rem P.defaultOut _
    exact haux c [] [] q

/-- All transcripts of length `≤ c`. -/
@[expose]
def allTranscripts : ℕ → List (List Bool)
  | 0 => [[]]
  | c + 1 =>
    let prev := allTranscripts c
    [] :: (prev.map (false :: ·) ++ prev.map (true :: ·))

theorem allTranscripts_nodup (c : ℕ) : (allTranscripts c).Nodup := by
  induction c with
  | zero => simp [allTranscripts]
  | succ c ih =>
    rw [allTranscripts, List.nodup_cons]
    refine ⟨?_, ?_⟩
    · simp [List.mem_append, List.mem_map]
    · rw [List.nodup_append]
      refine ⟨ih.map fun _ _ h => List.tail_eq_of_cons_eq h,
        ih.map fun _ _ h => List.tail_eq_of_cons_eq h, ?_⟩
      intro a ha b hb hab
      rcases List.mem_map.mp ha with ⟨_, _, rfl⟩
      rcases List.mem_map.mp hb with ⟨_, _, rfl⟩
      cases hab

theorem allTranscripts_length_le (c : ℕ) : (allTranscripts c).length ≤ 2 ^ (c + 1) := by
  have hadd : ∀ k, (allTranscripts k).length + 1 = 2 ^ (k + 1) := by
    intro k
    induction k with
    | zero => simp [allTranscripts]
    | succ k ih =>
      simp only [allTranscripts, List.length_cons, List.length_append, List.length_map]
      rw [pow_succ]
      omega
  have := hadd c
  omega

theorem mem_allTranscripts {c : ℕ} : ∀ {τ : List Bool}, τ.length ≤ c → τ ∈ allTranscripts c := by
  induction c with
  | zero =>
    intro τ hτ
    cases τ with
    | nil => simp [allTranscripts]
    | cons _ _ => simp at hτ
  | succ c ih =>
    intro τ hτ
    cases τ with
    | nil => simp [allTranscripts]
    | cons b bs =>
      simp only [List.length_cons, Nat.add_le_add_iff_right] at hτ
      have hbs := ih hτ
      cases b
      · simp only [allTranscripts, List.mem_cons, List.mem_append, List.mem_map, reduceCtorEq,
          false_or]
        left; exact ⟨bs, hbs, rfl⟩
      · simp only [allTranscripts, List.mem_cons, List.mem_append, List.mem_map, reduceCtorEq,
          false_or]
        right; exact ⟨bs, hbs, rfl⟩

/-- Coordinate bound for `SamplerProtocol.eval`. -/
def SamplerProtocol.supportBound {m w : ℕ} {Out : Type*} {q c : ℕ}
    (P : SamplerProtocol m w Out q c) : ℕ :=
  (allTranscripts c).foldl (fun acc τ => max acc (P.partyForest τ).supportBound) 0

private theorem execAux_transcript_length_le {m w : ℕ} {Out : Type*} {q c : ℕ}
    (P : SamplerProtocol m w Out q c) (x : ℕ → Word w) (k : ℕ) (τ : List Bool)
    (views : Fin m → List (ℕ × Word w)) (rem : Fin m → ℕ) (hτ : τ.length ≤ c) :
    (P.execAux x k τ views rem).1.length ≤ c := by
  induction k generalizing τ views rem with
  | zero => simpa [SamplerProtocol.execAux] using hτ
  | succ k ih =>
    rw [SamplerProtocol.execAux]
    split_ifs
    · cases P.nextParty τ with
      | none => exact hτ
      | some i =>
        dsimp only
        cases (dtreeRunTrace ((P.turnTree i τ (views i)).truncate (rem i) none) x).1 with
        | none => exact hτ
        | some b => exact ih _ _ _ (by simp; omega)
    · exact hτ

private theorem execAux_transcript_prefix {m w : ℕ} {Out : Type*} {q c : ℕ}
    (P : SamplerProtocol m w Out q c) (x : ℕ → Word w) :
    ∀ k τ views rem, τ = (P.execAux x k τ views rem).1.take τ.length := by
  intro k
  induction k with
  | zero => intro τ views rem; simp [SamplerProtocol.execAux]
  | succ k ih =>
    intro τ views rem
    rw [SamplerProtocol.execAux]
    split_ifs
    · cases P.nextParty τ with
      | none => simp
      | some p =>
        dsimp only
        cases hres : (dtreeRunTrace ((P.turnTree p τ (views p)).truncate (rem p) none) x).1 with
        | none => simp
        | some b =>
          have hsub := ih (τ ++ [b])
            (Function.update views p (views p ++
              (dtreeRunTrace ((P.turnTree p τ (views p)).truncate (rem p) none) x).2))
            (Function.update rem p (rem p -
              (dtreeRunTrace ((P.turnTree p τ (views p)).truncate (rem p) none) x).2.length))
          have htake := congrArg (List.take τ.length) hsub
          rw [List.take_append_of_le_length (by simp), List.take_length,
            List.take_take, min_eq_left (by simp)] at htake
          exact htake
    · simp

private theorem execAux_transcript_length_ge {m w : ℕ} {Out : Type*} {q c : ℕ}
    (P : SamplerProtocol m w Out q c) (x : ℕ → Word w) :
    ∀ k τ views rem, τ.length ≤ (P.execAux x k τ views rem).1.length := by
  intro k
  induction k with
  | zero => intro τ views rem; simp [SamplerProtocol.execAux]
  | succ k ih =>
    intro τ views rem
    rw [SamplerProtocol.execAux]
    split_ifs
    · cases P.nextParty τ with
      | none => exact le_rfl
      | some p =>
        dsimp only
        cases (dtreeRunTrace ((P.turnTree p τ (views p)).truncate (rem p) none) x).1
        · exact le_rfl
        · exact (show τ.length ≤ (τ ++ [_]).length by simp).trans (ih _ _ _)
    · exact le_rfl

private theorem execAux_eq_partyTreeAux {m w : ℕ} {Out : Type*} {q c : ℕ}
    (P : SamplerProtocol m w Out q c) (x : ℕ → Word w) (τTarget : List Bool)
    (k : ℕ) (τ : List Bool) (views : Fin m → List (ℕ × Word w)) (rem : Fin m → ℕ)
    (hpref : τ = τTarget.take τ.length)
    (htr : (P.execAux x k τ views rem).1 = τTarget) (i : Fin m) :
    (P.partyTreeAux i τTarget k τ (views i) (rem i)).eval x =
      (P.execAux x k τ views rem).2 i := by
  induction k generalizing τ views rem with
  | zero =>
    simp [SamplerProtocol.partyTreeAux, SamplerProtocol.execAux]
  | succ k ih =>
    rw [SamplerProtocol.partyTreeAux, SamplerProtocol.execAux]
    by_cases hlen : τ.length < c
    · simp only [hlen, ↓reduceIte]
      cases hnp : P.nextParty τ with
      | none =>
        rw [SamplerProtocol.execAux] at htr
        simp only [hlen, ↓reduceIte, hnp] at htr
        simp only [eq_true htr, ↓reduceIte]
      | some j =>
        dsimp only
        cases hval : (dtreeRunTrace ((P.turnTree j τ (views j)).truncate (rem j) none) x).1 with
        | none =>
          rw [SamplerProtocol.execAux] at htr
          simp only [hlen, ↓reduceIte, hnp, hval] at htr
          by_cases hj : j = i
          · subst hj
            simp only [↓reduceIte]
            rw [dtreeBindTrace_eval]
            rw [hval]
            simp only [eq_true htr, ↓reduceIte, Function.update_self]
          · simp only [hj, ↓reduceIte, eq_true htr, Function.update_of_ne (Ne.symm hj)]
        | some b =>
          have hdone : τ ≠ τTarget := by
            intro heq
            have htr' := congrArg List.length htr
            rw [SamplerProtocol.execAux] at htr'
            simp only [hlen, ↓reduceIte, hnp, hval] at htr'
            have hg := execAux_transcript_length_ge P x k (τ ++ [b])
              (Function.update views j (views j ++
                (dtreeRunTrace ((P.turnTree j τ (views j)).truncate (rem j) none) x).2))
              (Function.update rem j (rem j -
                (dtreeRunTrace ((P.turnTree j τ (views j)).truncate (rem j) none) x).2.length))
            rw [htr', heq] at hg
            simp at hg
          have hexec_eq : P.execAux x (k + 1) τ views rem =
              P.execAux x k (τ ++ [b])
                (Function.update views j (views j ++
                  (dtreeRunTrace ((P.turnTree j τ (views j)).truncate (rem j) none) x).2))
                (Function.update rem j (rem j -
                  (dtreeRunTrace
                    ((P.turnTree j τ (views j)).truncate (rem j) none) x).2.length)) := by
            rw [SamplerProtocol.execAux]
            simp only [hlen, ↓reduceIte, hnp, hval]
          have hpref' : τ ++ [b] = τTarget.take (τ.length + 1) := by
            have h1 := execAux_transcript_prefix P x k (τ ++ [b])
              (Function.update views j (views j ++
                (dtreeRunTrace ((P.turnTree j τ (views j)).truncate (rem j) none) x).2))
              (Function.update rem j (rem j -
                (dtreeRunTrace ((P.turnTree j τ (views j)).truncate (rem j) none) x).2.length))
            rw [← hexec_eq, htr] at h1
            simpa using h1
          have hlt_target : τ.length < τTarget.length := by
            have hle : τ.length ≤ τTarget.length := by
              have hlen_take := congrArg List.length hpref
              simp [List.length_take] at hlen_take
              omega
            rcases Nat.eq_or_lt_of_le hle with heq_len | hlt
            · exact absurd (by rw [hpref, heq_len, List.take_length]) hdone
            · exact hlt
          have hb_eq : b = τTarget[τ.length]'hlt_target := by
            have hidx := congrArg (fun l : List Bool => l[τ.length]?) hpref'
            have hget1 : (τ ++ [b])[τ.length]? = some b := by simp
            have hget2 : (τTarget.take (τ.length + 1))[τ.length]? =
                some (τTarget[τ.length]'hlt_target) := by
              rw [List.getElem?_take_of_lt (by omega), List.getElem?_eq_getElem hlt_target]
            rw [hget1, hget2] at hidx
            exact Option.some.inj hidx
          rw [hexec_eq] at htr
          by_cases hj : j = i
          · subst hj
            simp only [↓reduceIte]
            rw [dtreeBindTrace_eval]
            rw [hval]
            simp only [eq_true hpref', ↓reduceIte]
            simpa [Function.update_self] using ih (τ ++ [b])
              (Function.update views j (views j ++
                (dtreeRunTrace ((P.turnTree j τ (views j)).truncate (rem j) none) x).2))
              (Function.update rem j (rem j -
                (dtreeRunTrace ((P.turnTree j τ (views j)).truncate (rem j) none) x).2.length))
              (by simpa using hpref') htr
          · simp only [hj, ↓reduceIte, hdone, hlt_target, ↓reduceDIte]
            rw [← hb_eq]
            simpa [Function.update_of_ne (Ne.symm hj)] using ih (τ ++ [b])
              (Function.update views j (views j ++
                (dtreeRunTrace ((P.turnTree j τ (views j)).truncate (rem j) none) x).2))
              (Function.update rem j (rem j -
                (dtreeRunTrace ((P.turnTree j τ (views j)).truncate (rem j) none) x).2.length))
              (by simpa using hpref') htr
    · simp only [hlen, ↓reduceIte]

theorem SamplerProtocol.eval_eq_partyForest {m w : ℕ} {Out : Type*} {q c : ℕ}
    (P : SamplerProtocol m w Out q c) (x : ℕ → Word w) :
    P.eval x = (P.partyForest (P.transcript x)).eval x := by
  funext i
  exact (execAux_eq_partyTreeAux P x (P.transcript x) c [] (fun _ => []) (fun _ => q)
    rfl rfl i).symm

theorem SamplerProtocol.partyForest_supportBound_le {m w : ℕ} {Out : Type*} {q c : ℕ}
    (P : SamplerProtocol m w Out q c) {τ : List Bool} (hτ : τ.length ≤ c) :
    (P.partyForest τ).supportBound ≤ P.supportBound := by
  have hmem : τ ∈ allTranscripts c := mem_allTranscripts hτ
  have hfold : ∀ (l : List (List Bool)) (init : ℕ),
      (∀ t ∈ l, (P.partyForest t).supportBound ≤
        l.foldl (fun acc t => max acc (P.partyForest t).supportBound) init) ∧
      init ≤ l.foldl (fun acc t => max acc (P.partyForest t).supportBound) init := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons a as ih =>
      intro init
      obtain ⟨h1, h2⟩ := ih (max init (P.partyForest a).supportBound)
      constructor
      · intro t ht
        rcases List.mem_cons.mp ht with rfl | ht'
        · exact (le_max_right _ _).trans h2
        · exact h1 t ht'
      · exact (le_max_left _ _).trans h2
  exact (hfold (allTranscripts c) 0).1 τ hmem

private theorem execAux_eq_of_partyTreeBound {m w : ℕ} {Out : Type*} {q c s : ℕ}
    (P : SamplerProtocol m w Out q c) (x y : ℕ → Word w) (τTarget : List Bool)
    (hxy : ∀ i < s, x i = y i) :
    ∀ k τ views rem,
      τ = τTarget.take τ.length →
      (P.execAux x k τ views rem).1 = τTarget →
      (∀ i, dtreeMaxCoord (P.partyTreeAux i τTarget k τ (views i) (rem i)) ≤ s) →
      P.execAux x k τ views rem = P.execAux y k τ views rem := by
  intro k
  induction k with
  | zero =>
    intro τ views rem _ _ hbound
    simp only [SamplerProtocol.execAux]
    exact Prod.ext rfl (funext fun i => dtree_eval_eq_of_lt _ (hbound i) hxy)
  | succ k ih =>
    intro τ views rem hpref htr hbound
    rw [SamplerProtocol.execAux, SamplerProtocol.execAux]
    by_cases hlen : τ.length < c
    · simp only [hlen, ↓reduceIte]
      cases hnp : P.nextParty τ with
      | none =>
        rw [SamplerProtocol.execAux] at htr
        simp only [hlen, ↓reduceIte, hnp] at htr
        refine Prod.ext rfl (funext fun i => ?_)
        have hbi := hbound i
        rw [SamplerProtocol.partyTreeAux] at hbi
        simp only [hlen, ↓reduceIte, hnp, eq_true htr] at hbi
        exact dtree_eval_eq_of_lt _ hbi hxy
      | some j =>
        dsimp only
        have hbj := hbound j
        rw [SamplerProtocol.partyTreeAux] at hbj
        simp only [hlen, ↓reduceIte, hnp] at hbj
        have hturn_le : dtreeMaxCoord ((P.turnTree j τ (views j)).truncate (rem j) none) ≤ s :=
          (dtreeMaxCoord_le_dtreeBindTrace _ _).trans hbj
        have htr_eq : dtreeRunTrace ((P.turnTree j τ (views j)).truncate (rem j) none) x =
            dtreeRunTrace ((P.turnTree j τ (views j)).truncate (rem j) none) y :=
          dtreeRunTrace_eq_of_lt _ hturn_le hxy
        rw [← htr_eq]
        cases hval : (dtreeRunTrace ((P.turnTree j τ (views j)).truncate (rem j) none) x).1 with
        | none =>
          rw [SamplerProtocol.execAux] at htr
          simp only [hlen, ↓reduceIte, hnp, hval] at htr
          refine Prod.ext rfl (funext fun i => ?_)
          by_cases hij : i = j
          · subst hij
            have hbr := (dtreeMaxCoord_dtreeBindTrace_branch
              ((P.turnTree i τ (views i)).truncate (rem i) none) _ x).trans hbj
            rw [hval] at hbr
            simp only [eq_true htr, ↓reduceIte] at hbr
            simpa [Function.update_self] using dtree_eval_eq_of_lt _ hbr hxy
          · have hbi := hbound i
            rw [SamplerProtocol.partyTreeAux] at hbi
            simp only [hlen, ↓reduceIte, hnp, Ne.symm hij, ↓reduceIte, eq_true htr] at hbi
            simpa [Function.update_of_ne hij] using dtree_eval_eq_of_lt _ hbi hxy
        | some b =>
          have hdone : τ ≠ τTarget := by
            intro heq
            have htr' := congrArg List.length htr
            rw [SamplerProtocol.execAux] at htr'
            simp only [hlen, ↓reduceIte, hnp, hval] at htr'
            have hg := execAux_transcript_length_ge P x k (τ ++ [b])
              (Function.update views j (views j ++
                (dtreeRunTrace ((P.turnTree j τ (views j)).truncate (rem j) none) x).2))
              (Function.update rem j (rem j -
                (dtreeRunTrace ((P.turnTree j τ (views j)).truncate (rem j) none) x).2.length))
            rw [htr', heq] at hg
            simp at hg
          have hexec_eq : P.execAux x (k + 1) τ views rem =
              P.execAux x k (τ ++ [b])
                (Function.update views j (views j ++
                  (dtreeRunTrace ((P.turnTree j τ (views j)).truncate (rem j) none) x).2))
                (Function.update rem j (rem j -
                  (dtreeRunTrace
                    ((P.turnTree j τ (views j)).truncate (rem j) none) x).2.length)) := by
            rw [SamplerProtocol.execAux]
            simp only [hlen, ↓reduceIte, hnp, hval]
          have hpref' : τ ++ [b] = τTarget.take (τ.length + 1) := by
            have h1 := execAux_transcript_prefix P x k (τ ++ [b])
              (Function.update views j (views j ++
                (dtreeRunTrace ((P.turnTree j τ (views j)).truncate (rem j) none) x).2))
              (Function.update rem j (rem j -
                (dtreeRunTrace ((P.turnTree j τ (views j)).truncate (rem j) none) x).2.length))
            rw [← hexec_eq, htr] at h1
            simpa using h1
          have hlt_target : τ.length < τTarget.length := by
            have hle : τ.length ≤ τTarget.length := by
              have hlen_take := congrArg List.length hpref
              simp [List.length_take] at hlen_take
              omega
            rcases Nat.eq_or_lt_of_le hle with heq_len | hlt
            · exact absurd (by rw [hpref, heq_len, List.take_length]) hdone
            · exact hlt
          have hb_eq : b = τTarget[τ.length]'hlt_target := by
            have hidx := congrArg (fun l : List Bool => l[τ.length]?) hpref'
            have hget1 : (τ ++ [b])[τ.length]? = some b := by simp
            have hget2 : (τTarget.take (τ.length + 1))[τ.length]? =
                some (τTarget[τ.length]'hlt_target) := by
              rw [List.getElem?_take_of_lt (by omega), List.getElem?_eq_getElem hlt_target]
            rw [hget1, hget2] at hidx
            exact Option.some.inj hidx
          rw [hexec_eq] at htr
          refine ih (τ ++ [b]) _ _ (by simpa using hpref') htr fun i => ?_
          by_cases hij : i = j
          · subst hij
            have hbr := (dtreeMaxCoord_dtreeBindTrace_branch
              ((P.turnTree i τ (views i)).truncate (rem i) none) _ x).trans hbj
            rw [hval] at hbr
            simp only [eq_true hpref', ↓reduceIte] at hbr
            simpa [Function.update_self] using hbr
          · have hbi := hbound i
            rw [SamplerProtocol.partyTreeAux] at hbi
            simp only [hlen, ↓reduceIte, hnp, Ne.symm hij, ↓reduceIte, hdone,
              hlt_target, ↓reduceDIte] at hbi
            rw [← hb_eq] at hbi
            simpa [Function.update_of_ne hij] using hbi
    · simp only [hlen, ↓reduceIte]
      refine Prod.ext rfl (funext fun i => ?_)
      have hbi := hbound i
      rw [SamplerProtocol.partyTreeAux] at hbi
      simp only [hlen, ↓reduceIte] at hbi
      exact dtree_eval_eq_of_lt _ hbi hxy

theorem SamplerProtocol.transcript_length_le {m w : ℕ} {Out : Type*} {q c : ℕ}
    (P : SamplerProtocol m w Out q c) (x : ℕ → Word w) :
    (P.transcript x).length ≤ c :=
  execAux_transcript_length_le P x c [] (fun _ => []) (fun _ => q) (Nat.zero_le c)

theorem SamplerProtocol.eval_eq_of_lt {m w : ℕ} {Out : Type*} {q c : ℕ}
    (P : SamplerProtocol m w Out q c) {s : ℕ} (hs : P.supportBound ≤ s)
    {x y : ℕ → Word w} (hxy : ∀ i < s, x i = y i) :
    P.eval x = P.eval y := by
  have htx : (P.transcript x).length ≤ c := P.transcript_length_le x
  have hsb := (P.partyForest_supportBound_le htx).trans hs
  have hex := execAux_eq_of_partyTreeBound P x y (P.transcript x) hxy c [] (fun _ => [])
    (fun _ => q) rfl rfl fun i => (Finset.le_sup (Finset.mem_univ i)).trans hsb
  exact congrArg Prod.snd hex

/-- Output distribution of a `SamplerProtocol` under `U_{W^ℕ}`. -/
@[expose]
noncomputable def SamplerProtocol.outputPMF {m w : ℕ} {Out : Type*} {q c : ℕ}
    (P : SamplerProtocol m w Out q c) : PMF (Fin m → Out) :=
  (uniformOfFintype (Fin P.supportBound → Word w)).map
    fun x => P.eval (extendFin (fun _ => false) x)

theorem SamplerProtocol.outputPMF_eq {m w : ℕ} {Out : Type*} {q c : ℕ}
    (P : SamplerProtocol m w Out q c) :
    P.outputPMF = (uniformOfFintype (Fin P.supportBound → Word w)).map
      fun x => P.eval (extendFin (fun _ => false) x) := rfl

end Papers.lipics_ccc_2023_26
