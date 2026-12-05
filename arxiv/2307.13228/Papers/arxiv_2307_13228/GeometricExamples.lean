module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey V. Sudoplatov, "Variations of
   rigidity", arXiv:2307.13228, https://arxiv.org/abs/2307.13228v1. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2307_13228/README.md.
-/

public import Papers.arxiv_2307_13228.DegreesAndBounds
public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import Mathlib.Algebra.Group.Subgroup.Actions
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.ModelTheory.Graph
public import TauCeti.GroupTheory.SpecificGroups.Affine.Basic

import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.List.Chain
import Mathlib.Data.Nat.Pairing
import Mathlib.Logic.Equiv.List
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Variations of Rigidity: Example 2.10 (Polygonometries, Hypercubes, and `(n, n, n, n)` Models)

Formalization of Example 2.10 (`main.tex:461-548`, `arXiv:2307.13228v1`):
1. Ternary/polygonometry structures (`deg4 = (0,0,0,0)`, `(1,1,1,1)`, `(2,2,2,2)` on `(ZMod 3)²`).
2. Hypercube graphs `Q_n` (`Fin n → Bool`) and erratum (`degExistsSem, degExistsSynt ≤ n ≠ n+1`).
3. Extended Euclidean `3`-space (`euclideanSpaceLang`: `{I_4} ∪ {Q_{g₁}} ∪ {R_{g₂}}` on `Fin 3 → ℝ`)
   showing `degExists = 3` while `degForall = ⊤ ≠ 3`, and `(n, n, n, n)` realizations (`ℤ`,
   `TauCeti.AffineGroup ℚ`, and free-product involution colimit for all `n ≥ 1`).
-/

public section

namespace Papers.arxiv_2307_13228

open Set FirstOrder FirstOrder.Language SimpleGraph

universe u v w

private lemma deg4_eq_diag_of_bounds {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {n : ℕ} (hle : degForallSynt L M ≤ (n : ℕ∞)) (hge : (n : ℕ∞) ≤ degExistsSem L M) :
    deg4 L M = ((n : ℕ∞), (n : ℕ∞), (n : ℕ∞), (n : ℕ∞)) := by
  have h1 := degExistsSem_le_degForallSem.trans (degForallSem_le_degForallSynt.trans hle)
  have h2 := hge.trans degExistsSem_le_degExistsSynt
  have h3 := hge.trans degExistsSem_le_degForallSem
  rw [deg4_def, le_antisymm h1 hge, le_antisymm (degExistsSynt_le_degForallSynt.trans hle) h2,
    le_antisymm (degForallSem_le_degForallSynt.trans hle) h3,
    le_antisymm hle (h3.trans degForallSem_le_degForallSynt)]

private lemma deg4_eq_zero_of_subsingleton {L : Language.{u, v}} {M : Type w}
    [L.Structure M] [Subsingleton M] : deg4 L M = (0, 0, 0, 0) :=
  deg4_eq_diag_of_bounds (n := 0) (by
    simpa using (degForallSynt_eq_zero_iff.mpr (isSyntacticallyRigid_iff_dcl_empty.mpr
      (Set.eq_univ_of_forall fun x ↦ by
        rw [mem_dcl_iff, Set.Definable₁, (Set.eq_univ_of_forall fun y ↦ Subsingleton.elim y x :
          ({x} : Set M) = Set.univ)]; exact Set.definable_univ))).le) zero_le

/-! ### 1. Transitive Ternary / Polygonometry Structures (`main.tex:461-482`) -/

section TernaryPolygonometry
/-- Single-sorted relational language with a single ternary relation symbol `()`. -/
@[expose] def ternaryLang : Language.{0, 0} :=
  ⟨fun _ ↦ Empty, fun | 3 => Unit | _ => Empty⟩
private lemma degForallSynt_ternary_le {M : Type w} [ternaryLang.Structure M] {n : ℕ}
    (h : ∀ A : Set M, A.encard = (n : ℕ∞) → ternaryLang.dcl M A = Set.univ) :
    degForallSynt ternaryLang M ≤ (n : ℕ) := by
  rw [degForallSynt_eq]; exact rigidityDeg_le_of_isNRigid ((isNRigid_forallQ .synt n).mpr
    fun A hA ↦ (isRigidOver_synt A).mpr (isSyntacticallyRigidOver_iff.mpr (h A hA)))
/-- Two-point definable closure in a `ternaryLang`-structure implies `deg4 ≤ (2, 2, 2, 2)`. -/
theorem deg4_le_two_of_forall_pair_dcl {M : Type w} [ternaryLang.Structure M]
    (hdcl : ∀ a b : M, a ≠ b → ternaryLang.dcl M {a, b} = Set.univ) :
    degExistsSem ternaryLang M ≤ 2 ∧ degExistsSynt ternaryLang M ≤ 2 ∧
      degForallSem ternaryLang M ≤ 2 ∧ degForallSynt ternaryLang M ≤ 2 := by
  have hfs := degForallSynt_ternary_le (n := 2) fun A hA ↦ by
    obtain ⟨a, b, hab, rfl⟩ := Set.encard_eq_two.mp hA; exact hdcl a b hab
  have hfa := degForallSem_le_degForallSynt.trans hfs
  exact ⟨degExistsSem_le_degForallSem.trans hfa,
    degExistsSynt_le_degForallSynt.trans hfs, hfa, hfs⟩
/-- When `Aut(M)` acts transitively, `deg4 ternaryLang M = (0, 0, 0, 0) ↔ Subsingleton M`. -/
theorem deg4_eq_zero_iff_subsingleton_of_aut_transitive {M : Type w} [ternaryLang.Structure M]
    (htrans : ∀ x y : M, ∃ f : M ≃[ternaryLang] M, f x = y) :
    deg4 ternaryLang M = (0, 0, 0, 0) ↔ Subsingleton M := by
  refine ⟨fun h0 ↦ ⟨fun x y ↦ ?_⟩, fun _ ↦ deg4_eq_zero_of_subsingleton⟩
  have hrig := isSemanticallyRigid_iff_forall.mp (degExistsSem_eq_zero_iff.mp
    (by rw [deg4_def] at h0; exact congrArg Prod.fst h0))
  obtain ⟨f, hfx⟩ := htrans x y; exact (hrig f x).symm.trans hfx
/-- On a nontrivial structure with transitive automorphism group, `dcl ∅ = ∅`. -/
theorem dcl_empty_eq_empty_of_aut_transitive {M : Type w} [ternaryLang.Structure M] [Nontrivial M]
    (htrans : ∀ x y : M, ∃ f : M ≃[ternaryLang] M, f x = y) : ternaryLang.dcl M ∅ = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
  obtain ⟨y, hyx⟩ := exists_ne x; obtain ⟨f, hfx⟩ := htrans x y
  exact hyx ((f.dcl_pointwise_fixpoint (by simp) hx).symm.trans hfx).symm
/-- For nontrivial `M` with transitive `Aut(M)`, `deg4 = (1,1,1,1)` iff singletons define `M`. -/
theorem deg4_eq_one_iff_of_aut_transitive_nontrivial {M : Type w} [ternaryLang.Structure M]
    [Nontrivial M] (htrans : ∀ x y : M, ∃ f : M ≃[ternaryLang] M, f x = y) :
    deg4 ternaryLang M = (1, 1, 1, 1) ↔ ∀ a : M, ternaryLang.dcl M {a} = Set.univ := by
  refine ⟨fun h1 a ↦ ?_, fun hall ↦ ?_⟩
  · have hfs : rigidityDeg ternaryLang M .forallQ .synt = (1 : ℕ) := by
      simpa [deg4_def] using congrArg (·.2.2.2) h1
    exact isSyntacticallyRigidOver_iff.mp ((isRigidOver_synt {a}).mp
      ((isNRigid_forallQ .synt 1).mp (isNRigid_of_rigidityDeg_eq_nat hfs) {a} (by simp)))
  · have hle := degForallSynt_ternary_le (n := 1) fun A hA ↦ by
      obtain ⟨a, rfl⟩ := Set.encard_eq_one.mp hA; exact hall a
    exact deg4_eq_diag_of_bounds (n := 1) (by simpa using hle)
      (Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr fun h0 ↦ by
        have hrig := isSemanticallyRigid_iff_forall.mp (degExistsSem_eq_zero_iff.mp h0)
        obtain ⟨x, y, hxy⟩ := exists_pair_ne M; obtain ⟨f, hfx⟩ := htrans x y
        exact hxy ((hrig f x).symm.trans hfx)))
/-- Sufficient criterion for `deg4 ternaryLang M = (2, 2, 2, 2)`. -/
theorem deg4_eq_two_of_forall_pair_dcl {M : Type w} [ternaryLang.Structure M] [Nontrivial M]
    (hdcl : ∀ a b : M, a ≠ b → ternaryLang.dcl M {a, b} = Set.univ)
    (hnsing : ∀ a : M, ¬ IsSemanticallyRigidOver ternaryLang M {a}) :
    deg4 ternaryLang M = (2, 2, 2, 2) := by
  refine deg4_eq_diag_of_bounds (deg4_le_two_of_forall_pair_dcl hdcl).2.2.2 ?_
  rw [degExistsSem_eq, rigidityDeg_def, le_sInf_iff]; rintro _ ⟨m, hm, rfl⟩; by_contra! hlt
  obtain ⟨B, hB, hrig⟩ := (isNRigid_existsQ .sem m).mp hm
  have hsem := (isRigidOver_sem B).mp hrig
  rcases (by have := Nat.cast_lt.mp hlt; omega : m = 0 ∨ m = 1) with rfl | rfl
  · exact hnsing (Classical.arbitrary M)
      (hsem.mono ((Set.encard_eq_zero.mp (by simpa using hB)) ▸ Set.empty_subset _))
  · obtain ⟨a, rfl⟩ := Set.encard_eq_one.mp (by simpa using hB); exact hnsing a hsem
/-- Order-`8` linear step `(x, y) ↦ (x - y, x + y)` on `ZMod 3 × ZMod 3` (`𝔽₉ˣ` generator). -/
def planeRot (v : ZMod 3 × ZMod 3) : ZMod 3 × ZMod 3 := (v.1 - v.2, v.1 + v.2)
theorem planeRot_def (v : ZMod 3 × ZMod 3) : planeRot v = (v.1 - v.2, v.1 + v.2) := by rfl
/-- Concrete polygonometric `ternaryLang`-structure on `ZMod 3 × ZMod 3`: `R(p, q, r)` holds iff
`p ≠ q` and `r - p = planeRot (q - p)`. -/
@[instance_reducible]
def affinePlaneTernaryStructure : ternaryLang.Structure (ZMod 3 × ZMod 3) where
  funMap f := Empty.elim f
  RelMap {n} r x := match n, r with | 3, () => x 0 ≠ x 1 ∧ x 2 - x 0 = planeRot (x 1 - x 0)
@[simp] theorem relMap_affinePlaneTernaryStructure (r : ternaryLang.Relations 3)
    (x : Fin 3 → ZMod 3 × ZMod 3) :
    @Structure.RelMap ternaryLang (ZMod 3 × ZMod 3) affinePlaneTernaryStructure 3 r x ↔
      x 0 ≠ x 1 ∧ x 2 - x 0 = planeRot (x 1 - x 0) := by cases r; rfl
/-- `Aut(ZMod 3 × ZMod 3)` acts transitively on `affinePlaneTernaryStructure`. -/
theorem aut_transitive_affinePlaneTernary (x y : ZMod 3 × ZMod 3) :
    ∃ f : @Language.Equiv ternaryLang (ZMod 3 × ZMod 3) (ZMod 3 × ZMod 3)
      affinePlaneTernaryStructure affinePlaneTernaryStructure, f x = y := by
  let _ := affinePlaneTernaryStructure; let v := y - x
  refine ⟨⟨⟨(· + v), (· - v), (add_sub_cancel_right · v), (sub_add_cancel · v)⟩,
    fun f _ ↦ Empty.elim f, fun {n} r z ↦ ?_⟩, add_sub_cancel x y⟩
  rcases n with _ | _ | _ | _ | _ <;> first | exact Empty.elim r |
    simp only [relMap_affinePlaneTernaryStructure, Function.comp_apply,
      add_sub_add_right_eq_sub, ne_eq, add_left_inj]
/-- No singleton `{a}` is semantically rigid in `affinePlaneTernaryStructure`. -/
theorem not_isSemanticallyRigidOver_singleton_affinePlaneTernary (a : ZMod 3 × ZMod 3) :
    ¬ @IsSemanticallyRigidOver ternaryLang (ZMod 3 × ZMod 3) affinePlaneTernaryStructure {a} := by
  let _ := affinePlaneTernaryStructure; rw [isSemanticallyRigidOver_iff]; intro h
  let g : (ZMod 3 × ZMod 3) ≃[ternaryLang] (ZMod 3 × ZMod 3) :=
    ⟨⟨fun x ↦ a - (x - a), fun x ↦ a - (x - a), fun _ ↦ by ext <;> dsimp <;> ring,
       fun _ ↦ by ext <;> dsimp <;> ring⟩, fun f _ ↦ Empty.elim f, fun {n} r x ↦ by
      rcases n with _ | _ | _ | _ | _ <;> first | exact Empty.elim r | (
        simp only [relMap_affinePlaneTernaryStructure, Function.comp_apply]
        have hs : ∀ p q : ZMod 3 × ZMod 3, (a - (p - a)) - (a - (q - a)) = -(p - q) :=
          fun _ _ ↦ by ext <;> dsimp <;> ring
        rw [hs (x 2) (x 0), hs (x 1) (x 0), (fun _ ↦ by ext <;> simp [planeRot_def] <;> ring :
            ∀ v : ZMod 3 × ZMod 3, planeRot (-v) = -planeRot v), neg_inj]
        exact and_congr_left' (not_congr
          ⟨fun h0 ↦ by have := congrArg (a - ·) h0; ext <;> simp_all, (· ▸ rfl)⟩))⟩
  have hfix := h g (fun _ hb ↦ by rw [Set.mem_singleton_iff.mp hb]; change a - (a - a) = a; abel)
    (a + (1, 0))
  exact absurd ((show (a - ((a + (1, 0)) - a)) - a = -(1, 0) by ext <;> dsimp <;> ring).symm.trans
    ((congrArg (· - a) hfix).trans (add_sub_cancel_left a (1, 0)))) (by decide)
/-- Every two distinct points `a ≠ b` define all `9` points of `affinePlaneTernaryStructure`. -/
theorem dcl_pair_affinePlaneTernary {a b : ZMod 3 × ZMod 3} (hab : a ≠ b) :
    @dcl ternaryLang (ZMod 3 × ZMod 3) affinePlaneTernaryStructure {a, b} = Set.univ := by
  let _ := affinePlaneTernaryStructure
  have ha := (ternaryLang.dcl _).le_closure {a, b} (Set.mem_insert a {b})
  have hb := (ternaryLang.dcl _).le_closure {a, b} (Set.mem_insert_of_mem a rfl)
  have hiter : ∀ k : ℕ, planeRot^[k] (b - a) ≠ 0 ∧
      a + planeRot^[k] (b - a) ∈ ternaryLang.dcl (ZMod 3 × ZMod 3) {a, b} := fun k ↦ by
    induction k with
    | zero => exact ⟨sub_ne_zero.mpr hab.symm, by simpa using hb⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      refine ⟨fun h0 ↦ ih.1 ((by decide : ∀ v, planeRot v = 0 ↔ v = 0) _ |>.mp h0), ?_⟩
      set q := a + planeRot^[k] (b - a)
      have haq : a ≠ q := fun h ↦ ih.1 (by simpa [q] using congrArg (· - a) h.symm)
      refine (ternaryLang.dcl _).idempotent {a, b} ▸ (ternaryLang.dcl _).monotone
        (fun _ hz ↦ hz.elim (· ▸ ha) (· ▸ ih.2) : ({a, q} : Set _) ⊆ ternaryLang.dcl _ {a, b}) ?_
      rw [mem_dcl_iff, Set.Definable₁, Set.definable_iff_exists_formula_sum]
      let r : ternaryLang.Relations 3 := ()
      refine ⟨r.formula ![Term.var (Sum.inl ⟨a, Set.mem_insert a {q}⟩),
          Term.var (Sum.inl ⟨q, Set.mem_insert_of_mem a rfl⟩), Term.var (Sum.inr (0 : Fin 1))],
        Set.ext fun v ↦ ?_⟩
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Formula.realize_rel,
        relMap_affinePlaneTernaryStructure, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Term.realize_var, Sum.elim_inl,
        Sum.elim_inr]; dsimp only [q]; rw [add_sub_cancel_left]
      exact ⟨fun heq ↦ ⟨haq, by rw [heq, add_sub_cancel_left]⟩, fun ⟨_, h⟩ ↦ eq_add_of_sub_eq' h⟩
  refine Set.eq_univ_of_forall fun x ↦ ?_; by_cases hxa : x = a; · exact hxa ▸ ha
  obtain ⟨k, -, hk⟩ := (by decide : ∀ v w : ZMod 3 × ZMod 3, v ≠ 0 → w ≠ 0 → ∃ k < 8,
    planeRot^[k] v = w) (b - a) (x - a) (sub_ne_zero.mpr hab.symm) (sub_ne_zero.mpr hxa)
  exact (show a + planeRot^[k] (b - a) = x by rw [hk, add_sub_cancel]) ▸ (hiter k).2
/-- Concrete realization of `deg4 = (2, 2, 2, 2)` on `ZMod 3 × ZMod 3`. -/
theorem deg4_affinePlaneTernary :
    @deg4 ternaryLang (ZMod 3 × ZMod 3) affinePlaneTernaryStructure = (2, 2, 2, 2) :=
  let _ := affinePlaneTernaryStructure
  deg4_eq_two_of_forall_pair_dcl (M := ZMod 3 × ZMod 3) (fun _ _ ↦ dcl_pair_affinePlaneTernary)
    not_isSemanticallyRigidOver_singleton_affinePlaneTernary
end TernaryPolygonometry

/-! ### 2. Hypercube Graphs `Q_n` and Degree Erratum (`main.tex:483-493`) -/

section HypercubeErratum
/-- The all-`false` vertex `a` of the `n`-cube `Fin n → Bool`. -/
def hypercubeZero (n : ℕ) : Fin n → Bool := fun _ ↦ false
/-- The opposite all-`true` vertex `b` of the `n`-cube `Fin n → Bool`. -/
def hypercubeOne (n : ℕ) : Fin n → Bool := fun _ ↦ true
/-- The `i`-th unit-weight neighbor `c_i` of `hypercubeZero n`. -/
def hypercubeBasis (n : ℕ) (i : Fin n) : Fin n → Bool := Function.update (hypercubeZero n) i true
theorem hypercubeZero_def (n : ℕ) : hypercubeZero n = fun _ ↦ false := by rfl
@[simp, grind =] theorem hypercubeZero_apply (n : ℕ) (i : Fin n) :
    hypercubeZero n i = false := by rfl
theorem hypercubeOne_def (n : ℕ) : hypercubeOne n = fun _ ↦ true := by rfl
@[simp, grind =] theorem hypercubeOne_apply (n : ℕ) (i : Fin n) :
    hypercubeOne n i = true := by rfl
theorem hypercubeBasis_def (n : ℕ) (i : Fin n) :
    hypercubeBasis n i = Function.update (hypercubeZero n) i true := by rfl
@[simp] theorem hypercubeBasis_same (n : ℕ) (i : Fin n) : hypercubeBasis n i i = true := by
  rw [hypercubeBasis_def, Function.update_self]
theorem hypercubeBasis_of_ne (n : ℕ) {i j : Fin n} (hij : j ≠ i) : hypercubeBasis n i j = false :=
  by rw [hypercubeBasis_def, Function.update_of_ne hij, hypercubeZero_apply]
theorem hypercubeBasis_injective (n : ℕ) : Function.Injective (hypercubeBasis n) := fun i j h ↦ by
  by_contra hne; have := congr_fun h i
  rw [hypercubeBasis_same, hypercubeBasis_of_ne n hne] at this; cases this
/-- Neighbors of `hypercubeZero n` in `hypercubeGraph n` are precisely `hypercubeBasis n i`. -/
theorem adj_hypercubeZero_iff (n : ℕ) (x : Fin n → Bool) :
    (hypercubeGraph n).Adj (hypercubeZero n) x ↔ ∃ i : Fin n, x = hypercubeBasis n i := by
  simpa [hypercubeBasis_def] using
    (hypercubeGraph_adj_iff_exists_update_not (x := hypercubeZero n) (y := x))
/-- Coordinate permutation automorphism of `(hypercubeGraph n).structure`. -/
def hypercubeCoordAut {n : ℕ} (σ : _root_.Equiv.Perm (Fin n)) :
    @Language.Equiv Language.graph (Fin n → Bool) (Fin n → Bool)
      (hypercubeGraph n).structure (hypercubeGraph n).structure := by
  let _ := (hypercubeGraph n).structure
  refine ⟨⟨(· ∘ σ.symm), (· ∘ σ), fun _ ↦ funext fun _ ↦ by simp,
    fun _ ↦ funext fun _ ↦ by simp⟩, fun f _ ↦ Empty.elim f, fun {m} r u ↦ ?_⟩
  rcases m with _ | _ | _ | _ <;> cases r
  change (hypercubeGraph n).Adj (u 0 ∘ σ.symm) (u 1 ∘ σ.symm) ↔ (hypercubeGraph n).Adj (u 0) (u 1)
  simp only [hypercubeGraph_adj, Function.comp_apply]
  exact ⟨fun ⟨i, hne, hall⟩ ↦ ⟨σ.symm i, hne, fun j hj ↦ by
      simpa using hall (σ j) (fun h ↦ hj (by simpa using congrArg σ.symm h))⟩,
    fun ⟨i, hne, hall⟩ ↦ ⟨σ i, by simpa using hne, fun j hj ↦
      hall (σ.symm j) (fun h ↦ hj (by simpa using congrArg σ h))⟩⟩
/-- Bitwise-XOR translation automorphism of `(hypercubeGraph n).structure`. -/
def hypercubeXorAut {n : ℕ} (v : Fin n → Bool) :
    @Language.Equiv Language.graph (Fin n → Bool) (Fin n → Bool)
      (hypercubeGraph n).structure (hypercubeGraph n).structure := by
  let _ := (hypercubeGraph n).structure
  refine ⟨⟨fun x k ↦ xor (v k) (x k), fun x k ↦ xor (v k) (x k),
      fun x ↦ funext fun k ↦ by dsimp only; cases v k <;> cases x k <;> rfl,
      fun x ↦ funext fun k ↦ by dsimp only; cases v k <;> cases x k <;> rfl⟩,
    fun f _ ↦ Empty.elim f, fun {m} r u ↦ ?_⟩
  rcases m with _ | _ | _ | _ <;> cases r
  change (hypercubeGraph n).Adj (fun k ↦ xor (v k) (u 0 k)) (fun k ↦ xor (v k) (u 1 k)) ↔
    (hypercubeGraph n).Adj (u 0) (u 1)
  have hxor : ∀ b x y : Bool, xor b x = xor b y ↔ x = y := by decide
  simp only [hypercubeGraph_adj, ne_eq, hxor]
@[simp] theorem hypercubeCoordAut_apply {n : ℕ} (σ : _root_.Equiv.Perm (Fin n))
    (x : Fin n → Bool) (k : Fin n) : hypercubeCoordAut σ x k = x (σ.symm k) := by rfl
@[simp] theorem hypercubeXorAut_apply {n : ℕ} (v x : Fin n → Bool) (k : Fin n) :
    hypercubeXorAut v x k = xor (v k) (x k) := by rfl
/-- Automorphism fixing `hypercubeZero n` and `hypercubeOne n` while mapping `c_i` to `c_j`. -/
theorem exists_hypercubeAut_fix_zero_one_map_basis {n : ℕ} (i j : Fin n) :
    ∃ f : @Language.Equiv Language.graph (Fin n → Bool) (Fin n → Bool)
      (hypercubeGraph n).structure (hypercubeGraph n).structure,
      f (hypercubeZero n) = hypercubeZero n ∧ f (hypercubeOne n) = hypercubeOne n ∧
        f (hypercubeBasis n i) = hypercubeBasis n j := by
  refine ⟨hypercubeCoordAut (_root_.Equiv.swap i j), by ext k; simp, by ext k; simp,
    funext fun k ↦ ?_⟩
  rw [hypercubeCoordAut_apply, _root_.Equiv.symm_swap]; by_cases hkj : k = j
  · subst hkj; simp [_root_.Equiv.swap_apply_right]
  · rw [hypercubeBasis_of_ne n hkj]
    exact hypercubeBasis_of_ne n fun h ↦ hkj (by simpa using congrArg (_root_.Equiv.swap i j) h)
/-- The `n`-element rigid subset `{a} ∪ {c_i | i.1 < n - 1}` of `Q_n` (`n ≥ 1`). -/
def hypercubeRigidSet (n : ℕ) : Set (Fin n → Bool) :=
  insert (hypercubeZero n) {x | ∃ i : Fin n, i.1 < n - 1 ∧ x = hypercubeBasis n i}
private lemma encard_hypercubeRigidSet {n : ℕ} (hn : 1 ≤ n) :
    (hypercubeRigidSet n).encard = (n : ℕ∞) := by
  let g : Fin n → (Fin n → Bool) :=
    fun i ↦ if i.1 < n - 1 then hypercubeBasis n i else hypercubeZero n
  have hrange : Set.range g = hypercubeRigidSet n := by
    ext x; simp only [Set.mem_range, g, hypercubeRigidSet, Set.mem_insert_iff, Set.mem_ofPred_eq]
    exact ⟨fun ⟨i, hi⟩ ↦ by subst hi; split_ifs with h; exacts [Or.inr ⟨i, h, rfl⟩, Or.inl rfl],
      fun hx ↦ hx.elim (fun h ↦ ⟨⟨n - 1, by omega⟩, by simp [h]⟩)
        fun ⟨i, hi, h⟩ ↦ ⟨i, by simp [hi, h]⟩⟩
  have hinj : Function.Injective g := fun i j hij ↦ by
    dsimp only [g] at hij; split_ifs at hij with hi hj
    exacts [hypercubeBasis_injective n hij, by have := congr_fun hij i; simp at this,
      by have := congr_fun hij j; simp at this, Fin.ext (by omega)]
  rw [← hrange, hinj.encard_range]; simp
private lemma hypercubeAut_coord_eq {n : ℕ}
    {f : @Language.Equiv Language.graph (Fin n → Bool) (Fin n → Bool)
      (hypercubeGraph n).structure (hypercubeGraph n).structure}
    (hf : ∀ x ∈ hypercubeRigidSet n, f x = x) {x : Fin n → Bool} {i : Fin n} (hi : i.1 < n - 1) :
    (f x) i = x i := by
  let _ := (hypercubeGraph n).structure; let φ : hypercubeGraph n ≃g hypercubeGraph n :=
    { toEquiv := f.toEquiv, map_rel_iff' := @fun u v ↦ f.map_rel Language.adj ![u, v] }
  have hdist : ∀ u v, hammingDist (f u) (f v) = hammingDist u v := fun u v ↦ by
    have h := φ.dist_eq u v; rwa [dist_hypercubeGraph, dist_hypercubeGraph] at h
  have hsum_er : ∀ (u y : Fin n → Bool), hammingDist u y =
      (if u i ≠ y i then 1 else 0) + ∑ k ∈ Finset.univ.erase i, (if u k ≠ y k then 1 else 0) :=
    fun u y ↦ by rw [hammingDist, Finset.card_filter,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  have h0 := hdist (hypercubeZero n) x; have h1 := hdist (hypercubeBasis n i) x
  rw [hf _ (Set.mem_insert _ _), hsum_er, hsum_er] at h0
  rw [hf _ (Set.mem_insert_of_mem _ ⟨i, hi, rfl⟩), hsum_er, hsum_er] at h1
  have hrest : ∀ y : Fin n → Bool,
      ∑ k ∈ Finset.univ.erase i, (if ¬hypercubeBasis n i k = y k then 1 else 0) =
        ∑ k ∈ Finset.univ.erase i, (if ¬false = y k then 1 else 0) := fun y ↦
    Finset.sum_congr rfl fun k hk ↦ by rw [hypercubeBasis_of_ne n (Finset.ne_of_mem_erase hk)]
  simp only [hypercubeZero_apply, hypercubeBasis_same, ne_eq] at h0 h1; rw [hrest, hrest] at h1
  cases hfx : (f x) i <;> cases hx : x i <;> simp only [hfx, hx, Bool.false_eq_true,
    Bool.true_eq_false, not_true, not_false_eq_true, ite_true, ite_false] at h0 h1
  exacts [rfl, by omega, by omega, rfl]
/-- Every `n`-cube `Q_n` (`n ≥ 1`) is rigid over `hypercubeRigidSet n`. -/
theorem isSyntacticallyRigidOver_hypercubeRigidSet {n : ℕ} (hn : 1 ≤ n) :
    @IsSyntacticallyRigidOver Language.graph (Fin n → Bool) (hypercubeGraph n).structure
      (hypercubeRigidSet n) := by
  let _ := (hypercubeGraph n).structure
  refine (isSemanticallyRigidOver_iff_isSyntacticallyRigidOver_of_finite _).mp ?_
  rw [isSemanticallyRigidOver_iff]; intro f hf; let φ : hypercubeGraph n ≃g hypercubeGraph n :=
    { toEquiv := f.toEquiv, map_rel_iff' := @fun u v ↦ f.map_rel Language.adj ![u, v] }
  intro x; ext k; by_cases hk : k.1 < n - 1; · exact hypercubeAut_coord_eq hf hk
  let iLast : Fin n := ⟨n - 1, by omega⟩
  rw [show k = iLast from Fin.ext (by have := k.2; dsimp [iLast]; omega)]
  have h0 : hammingDist (f (hypercubeZero n)) (f x) = hammingDist (hypercubeZero n) x := by
    have h := φ.dist_eq (hypercubeZero n) x; rwa [dist_hypercubeGraph, dist_hypercubeGraph] at h
  rw [hf _ (Set.mem_insert _ _), hammingDist, Finset.card_filter,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ iLast), hammingDist,
    Finset.card_filter, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ iLast)] at h0
  simp only [hypercubeZero_apply, ne_eq] at h0
  have heq : (∑ j ∈ Finset.univ.erase iLast, (if ¬false = (f x) j then 1 else 0)) =
      ∑ j ∈ Finset.univ.erase iLast, (if ¬false = x j then 1 else 0) :=
    Finset.sum_congr rfl fun j hj ↦ by
      have hne : j.1 ≠ n - 1 := fun h ↦ Finset.ne_of_mem_erase hj (Fin.ext h)
      have := j.2; rw [hypercubeAut_coord_eq hf (by omega)]
  cases hfx : (f x) iLast <;> cases hx : x iLast <;> simp only [hfx, hx, Bool.false_eq_true,
    not_true, not_false_eq_true, ite_true, ite_false] at h0
  exacts [rfl, by rw [heq] at h0; omega, by rw [heq] at h0; omega, rfl]
/-- Sharp upper bound on the `n`-cube `Q_n`: for `n ≥ 1`, `degExists ≤ n ≠ n + 1`. -/
theorem degExists_hypercube_le_and_ne_succ {n : ℕ} (hn : 1 ≤ n) :
    @degExistsSem Language.graph (Fin n → Bool) (hypercubeGraph n).structure ≤ n ∧
      @degExistsSynt Language.graph (Fin n → Bool) (hypercubeGraph n).structure ≤ n ∧
      @degExistsSem Language.graph (Fin n → Bool) (hypercubeGraph n).structure ≠
        ((n + 1 : ℕ) : ℕ∞) ∧
      @degExistsSynt Language.graph (Fin n → Bool) (hypercubeGraph n).structure ≠
        ((n + 1 : ℕ) : ℕ∞) := by
  let _ := (hypercubeGraph n).structure
  have hsynt : degExistsSynt Language.graph (Fin n → Bool) ≤ (n : ℕ) := by
    rw [degExistsSynt_eq]; exact rigidityDeg_le_of_isNRigid ((isNRigid_existsQ .synt n).mpr
      ⟨hypercubeRigidSet n, encard_hypercubeRigidSet hn, (isRigidOver_synt _).mpr
        (isSyntacticallyRigidOver_hypercubeRigidSet hn)⟩)
  have hsem := degExistsSem_le_degExistsSynt.trans hsynt
  have hlt : ((n : ℕ) : ℕ∞) < ((n + 1 : ℕ) : ℕ∞) := Nat.cast_lt.mpr (Nat.lt_succ_self n)
  exact ⟨hsem, hsynt, (hsem.trans_lt hlt).ne, (hsynt.trans_lt hlt).ne⟩
private lemma degExists_hypercube_eq_of_forall_lt {n : ℕ} (hn : 1 ≤ n) (hn3 : n ≤ 3) :
    @degExistsSem Language.graph (Fin n → Bool) (hypercubeGraph n).structure = n ∧
      @degExistsSynt Language.graph (Fin n → Bool) (hypercubeGraph n).structure = n ∧
      @degExistsSem Language.graph (Fin n → Bool) (hypercubeGraph n).structure ≠
        ((n + 1 : ℕ) : ℕ∞) := by
  let _ := (hypercubeGraph n).structure
  have hge : ((n : ℕ) : ℕ∞) ≤ degExistsSem Language.graph (Fin n → Bool) := by
    rw [degExistsSem_eq, rigidityDeg_def, le_sInf_iff]; rintro _ ⟨m, hm, rfl⟩; by_contra! hlt
    obtain ⟨B, hB, hrig⟩ := (isNRigid_existsQ .sem m).mp hm
    have hsem := (isRigidOver_sem B).mp hrig; have hm' := Nat.cast_lt.mp hlt
    have hswap : ∀ {m : ℕ} (i j : Fin m), i ≠ j → ∀ (S : Set (Fin m → Bool)),
        (∀ x ∈ S, hypercubeCoordAut (_root_.Equiv.swap i j) x = x) →
        ¬ @IsSemanticallyRigidOver Language.graph (Fin m → Bool) (hypercubeGraph m).structure S :=
      fun {m} i j hij S hfix h ↦ by
        let _ := (hypercubeGraph m).structure
        have hv := congr_fun (isSemanticallyRigidOver_iff.mp h
          (hypercubeCoordAut (_root_.Equiv.swap i j)) hfix (hypercubeBasis m i)) j
        rw [hypercubeCoordAut_apply, _root_.Equiv.symm_swap, _root_.Equiv.swap_apply_right,
          hypercubeBasis_same, hypercubeBasis_of_ne m hij.symm] at hv; cases hv
    rcases (by omega : m = 0 ∨ (m = 1 ∧ 2 ≤ n) ∨ (m = 2 ∧ n = 3)) with
        rfl | ⟨rfl, _⟩ | ⟨rfl, rfl⟩
    · have h0 : @IsSemanticallyRigidOver Language.graph (Fin n → Bool)
          (hypercubeGraph n).structure ∅ := (Set.encard_eq_zero.mp (by simpa using hB)) ▸ hsem
      have h00 := congr_fun (isSemanticallyRigidOver_iff.mp h0 (hypercubeXorAut (hypercubeOne n))
        (fun _ hx ↦ hx.elim) (hypercubeZero n)) ⟨0, by omega⟩
      rw [hypercubeXorAut_apply, hypercubeOne_apply, hypercubeZero_apply] at h00; cases h00
    · obtain ⟨a, rfl⟩ := Set.encard_eq_one.mp (by simpa using hB)
      have himg : hypercubeXorAut a '' ({hypercubeZero n} : Set _) = {a} := by
        rw [Set.image_singleton]; congr 1; ext k
        rw [hypercubeXorAut_apply, hypercubeZero_apply]; cases a k <;> rfl
      refine hswap ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp [Fin.ext_iff]) {hypercubeZero n}
        (fun x hx ↦ by rw [Set.mem_singleton_iff.mp hx]; ext k; simp)
        ((equiv_isSemanticallyRigidOver_iff (hypercubeXorAut a) _).mpr (himg ▸ hsem))
    · obtain ⟨a, b, -, rfl⟩ := Set.encard_eq_two.mp (by simpa using hB)
      let z := hypercubeXorAut a b
      obtain ⟨i₁, i₂, hi_ne, hreq⟩ : ∃ i₁ i₂ : Fin 3, i₁ ≠ i₂ ∧ z i₁ = z i₂ := by
        by_contra! hall; exact absurd (Fintype.card_le_of_injective z fun r₁ r₂ h12 ↦ by
          by_contra hne; exact hall r₁ r₂ hne h12) (by decide)
      have hfix_z : hypercubeCoordAut (_root_.Equiv.swap i₁ i₂) z = z := by
        ext k; rw [hypercubeCoordAut_apply, _root_.Equiv.symm_swap]
        rcases eq_or_ne k i₁ with rfl | hk1; · simp [hreq.symm]
        · rcases eq_or_ne k i₂ with rfl | hk2
          · simp [hreq]
          · simp [_root_.Equiv.swap_apply_of_ne_of_ne hk1 hk2]
      have himg : hypercubeXorAut a '' ({hypercubeZero 3, z} : Set _) = {a, b} := by
        rw [Set.image_pair, show hypercubeXorAut a (hypercubeZero 3) = a from funext fun k ↦ by
            rw [hypercubeXorAut_apply, hypercubeZero_apply]; cases a k <;> rfl,
          show hypercubeXorAut a z = b from funext fun k ↦ by
            rw [hypercubeXorAut_apply]; dsimp [z]
            rw [hypercubeXorAut_apply]; cases a k <;> cases b k <;> rfl]
      refine hswap i₁ i₂ hi_ne {hypercubeZero 3, z}
        (fun x hx ↦ by rcases hx with rfl | rfl; exacts [by ext k; simp, hfix_z])
        ((equiv_isSemanticallyRigidOver_iff (hypercubeXorAut a) _).mpr (himg ▸ hsem))
  obtain ⟨hsem_le, hsynt_le, hne, -⟩ := degExists_hypercube_le_and_ne_succ hn
  exact ⟨le_antisymm hsem_le hge,
    le_antisymm hsynt_le (hge.trans degExistsSem_le_degExistsSynt), hne⟩
/-- Exact `∃`-degrees for `Q_1`: `degExistsSem = degExistsSynt = 1 ≠ 2`. -/
theorem degExists_hypercube_one :
    @degExistsSem Language.graph (Fin 1 → Bool) (hypercubeGraph 1).structure = 1 ∧
      @degExistsSynt Language.graph (Fin 1 → Bool) (hypercubeGraph 1).structure = 1 :=
  let h := degExists_hypercube_eq_of_forall_lt (n := 1) le_rfl (by decide); ⟨h.1, h.2.1⟩
/-- Exact `∃`-degrees for `Q_2` (`Fin 2 → Bool`), refuting `n + 1 = 3`:
`degExistsSem = degExistsSynt = 2 ≠ 3`. -/
theorem degExists_hypercube_two :
    @degExistsSem Language.graph (Fin 2 → Bool) (hypercubeGraph 2).structure = 2 ∧
      @degExistsSynt Language.graph (Fin 2 → Bool) (hypercubeGraph 2).structure = 2 ∧
      @degExistsSem Language.graph (Fin 2 → Bool) (hypercubeGraph 2).structure ≠ 3 :=
  degExists_hypercube_eq_of_forall_lt (n := 2) (by decide) (by decide)
/-- Exact `∃`-degrees for `Q_3` (`Fin 3 → Bool`): `degExistsSem = degExistsSynt = 3 ≠ 4`. -/
theorem degExists_hypercube_three :
    @degExistsSem Language.graph (Fin 3 → Bool) (hypercubeGraph 3).structure = 3 ∧
      @degExistsSynt Language.graph (Fin 3 → Bool) (hypercubeGraph 3).structure = 3 ∧
      @degExistsSem Language.graph (Fin 3 → Bool) (hypercubeGraph 3).structure ≠ 4 :=
  degExists_hypercube_eq_of_forall_lt (n := 3) (by decide) le_rfl
end HypercubeErratum

/-! ### 3. Extended Euclidean `3`-Space & `(n, n, n, n)` Models (`main.tex:494-548`) -/

section ThreeSpaceErratumAndRealization

section EuclideanThreeSpace
open Matrix

/-- Relational signature `{I_4} ∪ {Q_{g₁} : g₁ ∈ ℝ_{>0} × SO₂(ℝ)} ∪ {R_{g₂} : g₂ ∈ SO₂(ℝ)}` for
Euclidean `3`-space. -/
inductive EuclideanSpaceRel : ℕ → Type
  /-- `4`-ary coplanarity incidence `I_4` on distinct points. -/
  | coplanar : EuclideanSpaceRel 4
  /-- `4`-ary oriented plane action `Q_{g₁}(a₁, a₂, b, c)` for `(r, (c, s)) ∈ ℝ_{>0} × SO₂(ℝ)`. -/
  | planeAction (r : ℝ) (hr : 0 < r) (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) :
      EuclideanSpaceRel 4
  /-- `4`-ary line rotation `R_{g₂}(a₁, a₂, b, c)` around `l(a₁, a₂)` for `(c, s) ∈ SO₂(ℝ)`. -/
  | lineRotation (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) : EuclideanSpaceRel 4

/-- Extended relational language for Euclidean `3`-space incidence, plane actions, and
rotations. -/
@[expose] def euclideanSpaceLang : Language.{0, 0} :=
  ⟨fun _ ↦ Empty, EuclideanSpaceRel⟩

instance instIsRelationalEuclideanSpaceLang : euclideanSpaceLang.IsRelational :=
  fun _ ↦ inferInstanceAs (IsEmpty Empty)

/-- The `4`-ary coplanarity determinant `det(p₁ - p₀, p₂ - p₀, p₃ - p₀)` in `Fin 3 → K`. -/
@[expose] def coplanarDet {K : Type*} [CommRing K] (u : Fin 4 → Fin 3 → K) : K :=
  (u 1 - u 0) ⬝ᵥ ((u 2 - u 0) ⨯₃ (u 3 - u 0))

theorem coplanarDet_def {K : Type*} [CommRing K] (u : Fin 4 → Fin 3 → K) :
    coplanarDet u = (u 1 - u 0) ⬝ᵥ ((u 2 - u 0) ⨯₃ (u 3 - u 0)) := rfl

/-- Extended Euclidean `3`-space structure on `Fin 3 → ℝ` interpreting `I_4`, `Q_{g₁}`, and
`R_{g₂}`. -/
@[expose, instance_reducible]
def euclideanSpaceStructure : euclideanSpaceLang.Structure (Fin 3 → ℝ) where
  funMap f := Empty.elim f
  RelMap {n} r u := match n, r with
    | 4, .coplanar => Pairwise (fun i j ↦ u i ≠ u j) ∧ coplanarDet u = 0
    | 4, .planeAction r _ c s _ =>
        let v₁ := u 1 - u 0
        let v₂ := u 2 - u 0
        let nvec := v₁ ⨯₃ v₂
        nvec ≠ 0 ∧
          u 3 - u 0 = r • (c • v₂ + (s / Real.sqrt (nvec ⬝ᵥ nvec)) • (nvec ⨯₃ v₂))
    | 4, .lineRotation c s _ =>
        let d := u 1 - u 0
        let v := u 2 - u 0
        d ≠ 0 ∧
          u 3 - u 0 =
            c • v + (((1 - c) * (v ⬝ᵥ d)) / (d ⬝ᵥ d)) • d +
              (s / Real.sqrt (d ⬝ᵥ d)) • (d ⨯₃ v)

@[simp] theorem relMap_euclideanSpace_coplanar (u : Fin 4 → Fin 3 → ℝ) :
    @Structure.RelMap euclideanSpaceLang (Fin 3 → ℝ) euclideanSpaceStructure 4 .coplanar u ↔
      Pairwise (fun i j ↦ u i ≠ u j) ∧ coplanarDet u = 0 := Iff.rfl

@[simp] theorem relMap_euclideanSpace_planeAction (r : ℝ) (hr : 0 < r) (c s : ℝ)
    (hcs : c ^ 2 + s ^ 2 = 1) (u : Fin 4 → Fin 3 → ℝ) :
    @Structure.RelMap euclideanSpaceLang (Fin 3 → ℝ) euclideanSpaceStructure 4
        (.planeAction r hr c s hcs) u ↔
      let v₁ := u 1 - u 0; let v₂ := u 2 - u 0; let nvec := v₁ ⨯₃ v₂
      nvec ≠ 0 ∧
        u 3 - u 0 = r • (c • v₂ + (s / Real.sqrt (nvec ⬝ᵥ nvec)) • (nvec ⨯₃ v₂)) := Iff.rfl

@[simp] theorem relMap_euclideanSpace_lineRotation (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1)
    (u : Fin 4 → Fin 3 → ℝ) :
    @Structure.RelMap euclideanSpaceLang (Fin 3 → ℝ) euclideanSpaceStructure 4
        (.lineRotation c s hcs) u ↔
      let d := u 1 - u 0; let v := u 2 - u 0
      d ≠ 0 ∧
        u 3 - u 0 =
          c • v + (((1 - c) * (v ⬝ᵥ d)) / (d ⬝ᵥ d)) • d +
            (s / Real.sqrt (d ⬝ᵥ d)) • (d ⨯₃ v) := Iff.rfl

private lemma vec3_ext {α : Type*} {x y : Fin 3 → α}
    (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) : x = y :=
  funext fun i ↦ match i with
    | 0 => h0
    | 1 => h1
    | 2 => h2

private lemma dotProduct_self_pos_of_ne_zero {v : Fin 3 → ℝ} (hv : v ≠ 0) : 0 < v ⬝ᵥ v := by
  have hnn : 0 ≤ v ⬝ᵥ v := by
    rw [vec3_dotProduct]
    nlinarith
  refine lt_of_le_of_ne hnn fun h0 ↦ hv ?_
  rw [vec3_dotProduct] at h0
  have hz0 : v 0 = 0 := by nlinarith
  have hz1 : v 1 = 0 := by nlinarith
  have hz2 : v 2 = 0 := by nlinarith
  exact vec3_ext hz0 hz1 hz2

private def rotLin (u v : Fin 3 → ℝ) : Fin 3 → ℝ := (2 * (v ⬝ᵥ u)) • u - v

private lemma rotLin_sub (u v w : Fin 3 → ℝ) : rotLin u (v - w) = rotLin u v - rotLin u w := by
  ext i; simp only [rotLin, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_dotProduct]; ring

private lemma rotLin_add (u v w : Fin 3 → ℝ) : rotLin u (v + w) = rotLin u v + rotLin u w := by
  ext i
  simp only [rotLin, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, add_dotProduct]
  ring

private lemma rotLin_smul (u : Fin 3 → ℝ) (a : ℝ) (v : Fin 3 → ℝ) :
    rotLin u (a • v) = a • rotLin u v := by
  ext i; simp only [rotLin, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, smul_dotProduct]; ring

private lemma rotLin_dot_u {u : Fin 3 → ℝ} (hu : u ⬝ᵥ u = 1) (v : Fin 3 → ℝ) :
    rotLin u v ⬝ᵥ u = v ⬝ᵥ u := by
  simp only [rotLin, sub_dotProduct, smul_dotProduct, smul_eq_mul, hu]; ring

private lemma rotLin_invol {u : Fin 3 → ℝ} (hu : u ⬝ᵥ u = 1) (v : Fin 3 → ℝ) :
    rotLin u (rotLin u v) = v := by
  change (2 * (rotLin u v ⬝ᵥ u)) • u - rotLin u v = v
  rw [rotLin_dot_u hu]
  exact sub_sub_cancel _ v

private lemma rotLin_injective {u : Fin 3 → ℝ} (hu : u ⬝ᵥ u = 1) :
    Function.Injective (rotLin u) :=
  fun _ _ h ↦ by simpa [rotLin_invol hu] using congrArg (rotLin u) h

private lemma rotLin_dot {u : Fin 3 → ℝ} (hu : u ⬝ᵥ u = 1) (v w : Fin 3 → ℝ) :
    rotLin u v ⬝ᵥ rotLin u w = v ⬝ᵥ w := by
  simp only [rotLin, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, hu, dotProduct_comm u]
  ring

private lemma rotLin_cross {u : Fin 3 → ℝ} (hu : u ⬝ᵥ u = 1) (v w : Fin 3 → ℝ) :
    rotLin u v ⨯₃ rotLin u w = rotLin u (v ⨯₃ w) := by
  have hid : rotLin u v ⨯₃ rotLin u w =
      (2 : ℝ) • ((u ⬝ᵥ (v ⨯₃ w)) • u - (u ⬝ᵥ u) • (v ⨯₃ w)) + (v ⨯₃ w) := by
    apply vec3_ext <;>
      simp [rotLin, cross_apply, dotProduct, Fin.sum_univ_three, Matrix.vecHead, Matrix.vecTail] <;>
      ring
  rw [hid, hu, one_smul]
  ext i
  simp only [rotLin, dotProduct_comm u (v ⨯₃ w), Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul]
  ring

/-- Translation automorphism `x ↦ x + v` of `(Fin 3 → ℝ, euclideanSpaceStructure)`. -/
def transAut (v : Fin 3 → ℝ) :
    @Language.Equiv euclideanSpaceLang (Fin 3 → ℝ) (Fin 3 → ℝ)
      euclideanSpaceStructure euclideanSpaceStructure := by
  let _ := euclideanSpaceStructure
  refine ⟨⟨(· + v), (· - v), fun x ↦ add_sub_cancel_right x v, fun x ↦ sub_add_cancel x v⟩,
    fun fn _ ↦ Empty.elim fn, fun {m} r u ↦ ?_⟩
  cases r with
  | coplanar =>
    have hsub (i j : Fin 4) : (u i + v) - (u j + v) = u i - u j := add_sub_add_right_eq_sub _ _ _
    simp only [relMap_euclideanSpace_coplanar, Function.comp_apply, coplanarDet_def, hsub]
    exact and_congr_left' (forall₂_congr fun _ _ ↦ forall_congr' fun _ ↦
      (add_left_injective v).ne_iff)
  | planeAction r hr c s hcs =>
    have hsub (i j : Fin 4) : (u i + v) - (u j + v) = u i - u j := add_sub_add_right_eq_sub _ _ _
    simp only [relMap_euclideanSpace_planeAction, Function.comp_apply, hsub]
  | lineRotation c s hcs =>
    have hsub (i j : Fin 4) : (u i + v) - (u j + v) = u i - u j := add_sub_add_right_eq_sub _ _ _
    simp only [relMap_euclideanSpace_lineRotation, Function.comp_apply, hsub]

@[simp] theorem transAut_apply (v x : Fin 3 → ℝ) : transAut v x = x + v := by rfl

private lemma rotLin_zero (u : Fin 3 → ℝ) : rotLin u 0 = 0 := by
  ext i; simp [rotLin]

private lemma rotLin_ne_zero_iff {u : Fin 3 → ℝ} (hu : u ⬝ᵥ u = 1) (v : Fin 3 → ℝ) :
    rotLin u v ≠ 0 ↔ v ≠ 0 := by
  conv_lhs => rw [← rotLin_zero u]
  exact (rotLin_injective hu).ne_iff

/-- `180°` rotation around the line `p + ℝ ∙ u` (`u ⬝ᵥ u = 1`) as an automorphism of
`(Fin 3 → ℝ, euclideanSpaceStructure)`. -/
def rotPiAut (p u : Fin 3 → ℝ) (hu : u ⬝ᵥ u = 1) :
    @Language.Equiv euclideanSpaceLang (Fin 3 → ℝ) (Fin 3 → ℝ)
      euclideanSpaceStructure euclideanSpaceStructure := by
  let _ := euclideanSpaceStructure
  let g (x : Fin 3 → ℝ) : Fin 3 → ℝ := p + rotLin u (x - p)
  have hginv : Function.Involutive g := fun x ↦ by
    dsimp only [g]; rw [add_sub_cancel_left, rotLin_invol hu, add_sub_cancel]
  have hgsub (x y : Fin 3 → ℝ) : g x - g y = rotLin u (x - y) := by
    dsimp only [g]; rw [add_sub_add_left_eq_sub, ← rotLin_sub, sub_sub_sub_cancel_right]
  refine ⟨⟨g, g, hginv, hginv⟩, fun fn _ ↦ Empty.elim fn, fun {m} r z ↦ ?_⟩
  cases r with
  | coplanar =>
    simp only [relMap_euclideanSpace_coplanar, Function.comp_apply, coplanarDet_def, hgsub,
      rotLin_cross hu, rotLin_dot hu]
    exact and_congr_left' (forall₂_congr fun _ _ ↦ forall_congr' fun _ ↦
      hginv.injective.ne_iff)
  | planeAction r hr c s hcs =>
    simp only [relMap_euclideanSpace_planeAction, Function.comp_apply, hgsub, rotLin_cross hu,
      rotLin_dot hu]
    refine and_congr (rotLin_ne_zero_iff hu _) ?_
    rw [← rotLin_smul, ← rotLin_smul, ← rotLin_add, ← rotLin_smul]
    exact (rotLin_injective hu).eq_iff
  | lineRotation c s hcs =>
    simp only [relMap_euclideanSpace_lineRotation, Function.comp_apply, hgsub, rotLin_cross hu,
      rotLin_dot hu]
    refine and_congr (rotLin_ne_zero_iff hu _) ?_
    rw [← rotLin_smul, ← rotLin_smul, ← rotLin_smul, ← rotLin_add, ← rotLin_add]
    exact (rotLin_injective hu).eq_iff

@[simp] theorem rotPiAut_apply (p u : Fin 3 → ℝ) (hu : u ⬝ᵥ u = 1) (x : Fin 3 → ℝ) :
    rotPiAut p u hu x = p + ((2 * ((x - p) ⬝ᵥ u)) • u - (x - p)) := by rfl

private lemma mem_dcl_planeBasis_of_xy {y : Fin 3 → ℝ} (hy0 : y ≠ 0) (hy2 : y 2 = 0) :
    let _ := euclideanSpaceStructure
    y ∈ euclideanSpaceLang.dcl (Fin 3 → ℝ) {![0, 0, 0], ![1, 0, 0], ![0, 1, 0]} := by
  let _ := euclideanSpaceStructure
  let e₀ : Fin 3 → ℝ := ![0, 0, 0]
  let e₁ : Fin 3 → ℝ := ![1, 0, 0]
  let e₂ : Fin 3 → ℝ := ![0, 1, 0]
  let A₀ : Set (Fin 3 → ℝ) := {e₀, e₁, e₂}
  have hy01 : y 0 ≠ 0 ∨ y 1 ≠ 0 := by
    by_contra! h
    exact hy0 (vec3_ext h.1 h.2 hy2)
  have hsum : 0 < y 0 ^ 2 + y 1 ^ 2 := by
    rcases hy01 with h | h <;> positivity
  let r := Real.sqrt (y 0 ^ 2 + y 1 ^ 2)
  have hr : 0 < r := Real.sqrt_pos.mpr hsum
  have hrsq : r ^ 2 = y 0 ^ 2 + y 1 ^ 2 := Real.sq_sqrt hsum.le
  let c := y 1 / r
  let s := -(y 0 / r)
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    dsimp [c, s]
    rw [div_pow, neg_sq, div_pow, ← add_div, div_eq_one_iff_eq (pow_ne_zero 2 hr.ne')]
    linarith [hrsq]
  rw [mem_dcl_iff, Set.Definable₁, Set.definable_iff_exists_formula_sum]
  let rel : euclideanSpaceLang.Relations 4 := .planeAction r hr c s hcs
  let ts : Fin 4 → euclideanSpaceLang.Term (↥A₀ ⊕ Fin 1) :=
    ![Term.var (Sum.inl ⟨e₀, Set.mem_insert _ _⟩),
      Term.var (Sum.inl ⟨e₁, Set.mem_insert_of_mem _ (Set.mem_insert _ _)⟩),
      Term.var (Sum.inl ⟨e₂,
        Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩),
      Term.var (Sum.inr 0)]
  refine ⟨rel.formula ts, Set.ext fun v ↦ ?_⟩
  have hargs : (fun i ↦ Term.realize (Sum.elim Subtype.val v) (ts i)) = ![e₀, e₁, e₂, v 0] := by
    ext i; fin_cases i <;> rfl
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Formula.realize_rel]
  rw [hargs]
  dsimp only [rel]
  rw [relMap_euclideanSpace_planeAction]
  dsimp only
  have h0 : (![e₀, e₁, e₂, v 0] : Fin 4 → Fin 3 → ℝ) 0 = e₀ := rfl
  have h1 : (![e₀, e₁, e₂, v 0] : Fin 4 → Fin 3 → ℝ) 1 = e₁ := rfl
  have h2 : (![e₀, e₁, e₂, v 0] : Fin 4 → Fin 3 → ℝ) 2 = e₂ := rfl
  have h3 : (![e₀, e₁, e₂, v 0] : Fin 4 → Fin 3 → ℝ) 3 = v 0 := rfl
  rw [h0, h1, h2, h3]
  have h10 : e₁ - e₀ = ![1, 0, 0] :=
    vec3_ext (by simp [e₀, e₁]) (by simp [e₀, e₁]) (by simp [e₀, e₁])
  have h20 : e₂ - e₀ = ![0, 1, 0] :=
    vec3_ext (by simp [e₀, e₂]) (by simp [e₀, e₂]) (by simp [e₀, e₂])
  have hnvec : (e₁ - e₀) ⨯₃ (e₂ - e₀) = ![0, 0, 1] := by
    rw [h10, h20]; apply vec3_ext <;> simp [cross_apply]
  have hndot : ((e₁ - e₀) ⨯₃ (e₂ - e₀)) ⬝ᵥ ((e₁ - e₀) ⨯₃ (e₂ - e₀)) = 1 := by
    rw [hnvec]; simp [dotProduct, Fin.sum_univ_three]
  have hn_ne : (e₁ - e₀) ⨯₃ (e₂ - e₀) ≠ 0 := fun h ↦ by
    have := congr_fun (hnvec.symm.trans h) 2; simp at this
  have hncross : ((e₁ - e₀) ⨯₃ (e₂ - e₀)) ⨯₃ (e₂ - e₀) = ![-1, 0, 0] := by
    rw [hnvec, h20]; apply vec3_ext <;> simp [cross_apply]
  have hrhs : r • (c • (e₂ - e₀) +
      (s / Real.sqrt (((e₁ - e₀) ⨯₃ (e₂ - e₀)) ⬝ᵥ ((e₁ - e₀) ⨯₃ (e₂ - e₀)))) •
        (((e₁ - e₀) ⨯₃ (e₂ - e₀)) ⨯₃ (e₂ - e₀))) = y - e₀ := by
    rw [hndot, Real.sqrt_one, hncross, h20]
    apply vec3_ext
    · simp [e₀, s, mul_div_cancel₀ _ hr.ne']
    · simp [e₀, c, mul_div_cancel₀ _ hr.ne']
    · simp [e₀, hy2]
  rw [hrhs, sub_left_inj]
  exact ⟨fun h ↦ ⟨hn_ne, h⟩, fun h ↦ h.2⟩

private lemma dcl_planeBasis_eq_univ :
    let _ := euclideanSpaceStructure
    euclideanSpaceLang.dcl (Fin 3 → ℝ) {![0, 0, 0], ![1, 0, 0], ![0, 1, 0]} = Set.univ := by
  let _ := euclideanSpaceStructure
  let e₀ : Fin 3 → ℝ := ![0, 0, 0]
  let e₁ : Fin 3 → ℝ := ![1, 0, 0]
  let e₂ : Fin 3 → ℝ := ![0, 1, 0]
  let A₀ : Set (Fin 3 → ℝ) := {e₀, e₁, e₂}
  have he₀ : e₀ ∈ euclideanSpaceLang.dcl (Fin 3 → ℝ) A₀ :=
    (euclideanSpaceLang.dcl _).le_closure A₀ (Set.mem_insert _ _)
  have he₁ : e₁ ∈ euclideanSpaceLang.dcl (Fin 3 → ℝ) A₀ :=
    (euclideanSpaceLang.dcl _).le_closure A₀ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  refine Set.eq_univ_of_forall fun x ↦ ?_
  by_cases hx12 : x 1 = 0 ∧ x 2 = 0
  · by_cases hx0 : x = e₀
    · exact hx0 ▸ he₀
    · have hx0' : x ≠ 0 := fun h ↦ hx0 (h.trans (vec3_ext rfl rfl rfl))
      exact mem_dcl_planeBasis_of_xy hx0' hx12.2
  · have h12 : x 1 ≠ 0 ∨ x 2 ≠ 0 := not_and_or.mp hx12
    have hsum : 0 < x 1 ^ 2 + x 2 ^ 2 := by
      rcases h12 with h | h <;> positivity
    let ρ := Real.sqrt (x 1 ^ 2 + x 2 ^ 2)
    have hρ : 0 < ρ := Real.sqrt_pos.mpr hsum
    have hρsq : ρ ^ 2 = x 1 ^ 2 + x 2 ^ 2 := Real.sq_sqrt hsum.le
    let y : Fin 3 → ℝ := ![x 0, ρ, 0]
    have hy0 : y ≠ 0 := fun h ↦ hρ.ne' (by simpa [y] using congr_fun h 1)
    have hy_dcl : y ∈ euclideanSpaceLang.dcl (Fin 3 → ℝ) A₀ :=
      mem_dcl_planeBasis_of_xy hy0 (by simp [y])
    refine (euclideanSpaceLang.dcl _).idempotent A₀ ▸ (euclideanSpaceLang.dcl _).monotone
      (fun z hz ↦ ?_ : ({e₀, e₁, y} : Set (Fin 3 → ℝ)) ⊆ euclideanSpaceLang.dcl _ A₀) ?_
    · rcases hz with rfl | rfl | rfl
      exacts [he₀, he₁, hy_dcl]
    · let c := x 1 / ρ
      let s := x 2 / ρ
      have hcs : c ^ 2 + s ^ 2 = 1 := by
        dsimp [c, s]
        rw [div_pow, div_pow, ← add_div, div_eq_one_iff_eq (pow_ne_zero 2 hρ.ne')]
        linarith [hρsq]
      rw [mem_dcl_iff, Set.Definable₁, Set.definable_iff_exists_formula_sum]
      let rel : euclideanSpaceLang.Relations 4 := .lineRotation c s hcs
      let ts : Fin 4 → euclideanSpaceLang.Term (↥({e₀, e₁, y} : Set _) ⊕ Fin 1) :=
        ![Term.var (Sum.inl ⟨e₀, Set.mem_insert _ _⟩),
          Term.var (Sum.inl ⟨e₁, Set.mem_insert_of_mem _ (Set.mem_insert _ _)⟩),
          Term.var (Sum.inl ⟨y, Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
            (Set.mem_singleton _))⟩),
          Term.var (Sum.inr 0)]
      refine ⟨rel.formula ts, Set.ext fun v ↦ ?_⟩
      have hargs : (fun i ↦ Term.realize (Sum.elim Subtype.val v) (ts i)) = ![e₀, e₁, y, v 0] := by
        ext i; fin_cases i <;> rfl
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Formula.realize_rel]
      rw [hargs]
      dsimp only [rel]
      rw [relMap_euclideanSpace_lineRotation]
      dsimp only
      have h0 : (![e₀, e₁, y, v 0] : Fin 4 → Fin 3 → ℝ) 0 = e₀ := rfl
      have h1 : (![e₀, e₁, y, v 0] : Fin 4 → Fin 3 → ℝ) 1 = e₁ := rfl
      have h2 : (![e₀, e₁, y, v 0] : Fin 4 → Fin 3 → ℝ) 2 = y := rfl
      have h3 : (![e₀, e₁, y, v 0] : Fin 4 → Fin 3 → ℝ) 3 = v 0 := rfl
      rw [h0, h1, h2, h3]
      have hd : e₁ - e₀ = ![1, 0, 0] :=
        vec3_ext (by simp [e₀, e₁]) (by simp [e₀, e₁]) (by simp [e₀, e₁])
      have hd_ne : e₁ - e₀ ≠ 0 := fun h ↦ by
        have := congr_fun (hd.symm.trans h) 0; simp at this
      have hdd : (e₁ - e₀) ⬝ᵥ (e₁ - e₀) = 1 := by
        rw [hd]; simp [dotProduct, Fin.sum_univ_three]
      have hvy : y - e₀ = ![x 0, ρ, 0] :=
        vec3_ext (by simp [e₀, y]) (by simp [e₀, y]) (by simp [e₀, y])
      have hvd : (y - e₀) ⬝ᵥ (e₁ - e₀) = x 0 := by
        rw [hvy, hd]; simp [dotProduct, Fin.sum_univ_three]
      have hdv : (e₁ - e₀) ⨯₃ (y - e₀) = ![0, 0, ρ] := by
        rw [hd, hvy]; apply vec3_ext <;> simp [cross_apply]
      have hrhs : c • (y - e₀) +
          (((1 - c) * ((y - e₀) ⬝ᵥ (e₁ - e₀))) / ((e₁ - e₀) ⬝ᵥ (e₁ - e₀))) • (e₁ - e₀) +
          (s / Real.sqrt ((e₁ - e₀) ⬝ᵥ (e₁ - e₀))) • ((e₁ - e₀) ⨯₃ (y - e₀)) = x - e₀ := by
        rw [hdd, Real.sqrt_one, hvd, hdv, hvy, hd]
        apply vec3_ext
        · simp [e₀]; ring
        · simp [e₀, c]; field_simp [hρ.ne']
        · simp [e₀, s]; field_simp [hρ.ne']
      rw [hrhs, sub_left_inj]
      exact ⟨fun h ↦ ⟨hd_ne, h⟩, fun h ↦ h.2⟩

private lemma exists_orth_ne_zero (u : Fin 3 → ℝ) :
    ∃ w : Fin 3 → ℝ, w ≠ 0 ∧ w ⬝ᵥ u = 0 := by
  by_cases hu0 : u 0 = 0
  · refine ⟨![1, 0, 0], fun h ↦ by have := congr_fun h 0; simp at this, ?_⟩
    simp [dotProduct, Fin.sum_univ_three, hu0]
  · by_cases hu1 : u 1 = 0
    · refine ⟨![0, 1, 0], fun h ↦ by have := congr_fun h 1; simp at this, ?_⟩
      simp [dotProduct, Fin.sum_univ_three, hu1]
    · refine ⟨![-u 1, u 0, 0], fun h ↦ hu0 (by simpa using congr_fun h 1), ?_⟩
      simp [dotProduct, Fin.sum_univ_three]; ring

private lemma planeBasis_encard :
    ({![0, 0, 0], ![1, 0, 0], ![0, 1, 0]} : Set (Fin 3 → ℝ)).encard = 3 := by
  have h01 : (![0, 0, 0] : Fin 3 → ℝ) ≠ ![1, 0, 0] := fun h ↦ by
    have := congr_fun h 0; norm_num at this
  have h02 : (![0, 0, 0] : Fin 3 → ℝ) ≠ ![0, 1, 0] := fun h ↦ by
    have := congr_fun h 1; norm_num at this
  have h12 : (![1, 0, 0] : Fin 3 → ℝ) ≠ ![0, 1, 0] := fun h ↦ by
    have := congr_fun h 0; norm_num at this
  rw [Set.encard_insert_of_notMem (by simp [h01, h02]),
    Set.encard_insert_of_notMem (Set.mem_singleton_iff.not.mpr h12), Set.encard_singleton]
  norm_num

/-- Existential semantic and syntactic rigidity degrees of the extended Euclidean `3`-space
structure `(Fin 3 → ℝ, euclideanSpaceStructure)` both equal `3`. -/
theorem degExists_euclideanSpace_eq_three :
    @degExistsSem euclideanSpaceLang (Fin 3 → ℝ) euclideanSpaceStructure = 3 ∧
      @degExistsSynt euclideanSpaceLang (Fin 3 → ℝ) euclideanSpaceStructure = 3 := by
  let _ := euclideanSpaceStructure
  have hsynt : degExistsSynt euclideanSpaceLang (Fin 3 → ℝ) ≤ 3 := by
    rw [degExistsSynt_eq]
    exact rigidityDeg_le_of_isNRigid ((isNRigid_existsQ .synt 3).mpr
      ⟨{![0, 0, 0], ![1, 0, 0], ![0, 1, 0]}, planeBasis_encard,
        (isRigidOver_synt _).mpr (isSyntacticallyRigidOver_iff.mpr dcl_planeBasis_eq_univ)⟩)
  have hge : (3 : ℕ∞) ≤ degExistsSem euclideanSpaceLang (Fin 3 → ℝ) := by
    rw [degExistsSem_eq, rigidityDeg_def, le_sInf_iff]
    rintro _ ⟨m, hm, rfl⟩
    by_contra! hlt
    obtain ⟨B, hB, hrig⟩ := (isNRigid_existsQ .sem m).mp hm
    have hsem := isSemanticallyRigidOver_iff.mp ((isRigidOver_sem B).mp hrig)
    have hm' : m < 3 := by exact_mod_cast hlt
    rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2) with rfl | rfl | rfl
    · obtain rfl := Set.encard_eq_zero.mp (by simpa using hB)
      have h0 := hsem (transAut ![1, 0, 0]) (fun _ hx ↦ hx.elim) 0
      have := congr_fun h0 0; simp at this
    · obtain ⟨p, rfl⟩ := Set.encard_eq_one.mp (by simpa using hB)
      have hu1 : (![1, 0, 0] : Fin 3 → ℝ) ⬝ᵥ ![1, 0, 0] = 1 := by
        simp [dotProduct, Fin.sum_univ_three]
      let g := rotPiAut p ![1, 0, 0] hu1
      have hfix : ∀ b ∈ ({p} : Set (Fin 3 → ℝ)), g b = b := fun b hb ↦ by
        rw [Set.mem_singleton_iff.mp hb, rotPiAut_apply]; simp
      have hmv := congr_fun (hsem g hfix (p + ![0, 1, 0])) 1
      have hmv' : (g (p + ![0, 1, 0])) 1 = p 1 - 1 := by
        rw [rotPiAut_apply, add_sub_cancel_left]
        simp [dotProduct, Fin.sum_univ_three, sub_eq_add_neg]
      have hp1 : (p + (![0, 1, 0] : Fin 3 → ℝ)) 1 = p 1 + 1 := by simp
      linarith
    · obtain ⟨p, q, hpq, rfl⟩ := Set.encard_eq_two.mp (by simpa using hB)
      let v := q - p
      have hv0 : v ≠ 0 := sub_ne_zero.mpr hpq.symm
      have hvpos : 0 < v ⬝ᵥ v := dotProduct_self_pos_of_ne_zero hv0
      let r := Real.sqrt (v ⬝ᵥ v)
      have hr : 0 < r := Real.sqrt_pos.mpr hvpos
      have hrsq : r ^ 2 = v ⬝ᵥ v := Real.sq_sqrt hvpos.le
      let u := (1 / r) • v
      have hu : u ⬝ᵥ u = 1 := by
        have hdot : u ⬝ᵥ u = (v ⬝ᵥ v) / r ^ 2 := by
          simp only [u, smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
        rw [hdot, hrsq, div_self hvpos.ne']
      let g := rotPiAut p u hu
      have hfix : ∀ b ∈ ({p, q} : Set (Fin 3 → ℝ)), g b = b := fun b hb ↦ by
        rcases hb with hbp | hbq
        · rw [hbp, rotPiAut_apply]; simp
        · rw [hbq, rotPiAut_apply]
          have hv_eq : q - p = r • u := by
            ext i; simp only [u, Pi.smul_apply, smul_eq_mul, v]; field_simp [hr.ne']
          have hdot_v : (q - p) ⬝ᵥ u = r := by
            rw [hv_eq, smul_dotProduct, hu, smul_eq_mul, mul_one]
          rw [hdot_v]
          apply funext fun i ↦ ?_
          have hvi := congr_fun hv_eq i
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hvi
          simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          linarith
      obtain ⟨w, hw0, hwu⟩ := exists_orth_ne_zero u
      have hgw := hsem g hfix (p + w)
      have hw_neg : g (p + w) = p - w := by
        rw [rotPiAut_apply, add_sub_cancel_left, hwu]
        ext i; simp [sub_eq_add_neg]
      have hneg : -w = w := by
        have h1 := congrArg (· - p) (hw_neg.symm.trans hgw)
        simpa [sub_eq_add_neg] using h1
      exact hw0 (funext fun i ↦ by
        have hi := congr_fun hneg i
        simp only [Pi.neg_apply, Pi.zero_apply] at hi ⊢
        linarith)
  exact ⟨le_antisymm (degExistsSem_le_degExistsSynt.trans hsynt) hge,
    le_antisymm hsynt (hge.trans degExistsSem_le_degExistsSynt)⟩

/-- Refutation of `degForall = 3` in the extended Euclidean `3`-space structure:
`180°` rotation `rotPiAut 0 ![1, 0, 0]` fixes arbitrarily many collinear points on the
`x`-axis while moving `(0, 1, 0)`, giving `degForallSem = degForallSynt = ⊤ ≠ 3`. -/
theorem degForall_euclideanSpace_eq_top :
    @degForallSem euclideanSpaceLang (Fin 3 → ℝ) euclideanSpaceStructure = ⊤ ∧
      @degForallSynt euclideanSpaceLang (Fin 3 → ℝ) euclideanSpaceStructure = ⊤ ∧
      @degForallSem euclideanSpaceLang (Fin 3 → ℝ) euclideanSpaceStructure ≠ 3 ∧
      @degForallSynt euclideanSpaceLang (Fin 3 → ℝ) euclideanSpaceStructure ≠ 3 := by
  let _ := euclideanSpaceStructure
  have hu1 : (![1, 0, 0] : Fin 3 → ℝ) ⬝ᵥ ![1, 0, 0] = 1 := by
    simp [dotProduct, Fin.sum_univ_three]
  let g := rotPiAut 0 ![1, 0, 0] hu1
  have hsem_top : degForallSem euclideanSpaceLang (Fin 3 → ℝ) = ⊤ := by
    rw [degForallSem_eq, rigidityDeg_eq_top_iff]
    intro n
    let line : Fin n → Fin 3 → ℝ := fun k ↦ ![(k : ℝ), 0, 0]
    have hinj : Function.Injective line := fun k₁ k₂ h ↦ by
      have := congr_fun h 0
      simpa [line, Fin.ext_iff] using this
    refine fun hnr ↦ ?_
    have hsem := isSemanticallyRigidOver_iff.mp ((isRigidOver_sem (Set.range line)).mp
      ((isNRigid_forallQ .sem n).mp hnr (Set.range line)
        (by rw [hinj.encard_range, ENat.card_eq_coe_fintype_card, Fintype.card_fin])))
    have hfix : ∀ b ∈ Set.range line, g b = b := fun b ⟨k, hk⟩ ↦ by
      subst hk; rw [rotPiAut_apply]
      apply vec3_ext <;> simp [line, dotProduct, Fin.sum_univ_three]; ring
    have hmv := congr_fun (hsem g hfix ![0, 1, 0]) 1
    rw [rotPiAut_apply] at hmv
    simp [dotProduct, Fin.sum_univ_three] at hmv; linarith
  have hsynt_top : degForallSynt euclideanSpaceLang (Fin 3 → ℝ) = ⊤ :=
    top_unique (hsem_top ▸ degForallSem_le_degForallSynt)
  exact ⟨hsem_top, hsynt_top, hsem_top ▸ ENat.top_ne_natCast 3, hsynt_top ▸ ENat.top_ne_natCast 3⟩

end EuclideanThreeSpace

/-- Relational language with one `(n + 1)`-ary relation symbol per `(n + 1)`-tuple of `M`. -/
@[expose] def orbitRelLang (n : ℕ) (M : Type w) : Language.{0, w} :=
  ⟨fun _ ↦ Empty, fun k ↦ if k = n + 1 then (Fin (n + 1) → M) else PEmpty⟩

/-- Canonical `orbitRelLang n M`-structure induced by `MulAction G M`. -/
@[instance_reducible]
def orbitRelStructure (n : ℕ) (G : Type*) (M : Type w) [Monoid G] [MulAction G M] :
    (orbitRelLang n M).Structure M where
  funMap f := Empty.elim f
  RelMap {k} r u := if hk : k = n + 1 then
      let t : Fin (n + 1) → M := cast (by simp [orbitRelLang, hk]) r
      ∃ g : G, ∀ i : Fin (n + 1), u (Fin.cast hk.symm i) = g • t i
    else False

private lemma relMap_orbitRelStructure {n : ℕ} {G : Type*} {M : Type w} [Monoid G] [MulAction G M]
    (t u : Fin (n + 1) → M) :
    @Structure.RelMap (orbitRelLang n M) M (orbitRelStructure n G M) (n + 1)
      (cast (by simp [orbitRelLang]) t) u ↔ ∃ g : G, ∀ i : Fin (n + 1), u i = g • t i := by
  change (if hk : n + 1 = n + 1 then _ else False) ↔ _
  simp only [↓reduceDIte, Fin.cast_refl, cast_cast, cast_eq]; rfl

/-- Every `g : G` acts as an automorphism of `(M, orbitRelStructure n G M)`. -/
def orbitRelAut {n : ℕ} {G : Type*} {M : Type w} [Group G] [MulAction G M] (g : G) :
    @Language.Equiv (orbitRelLang n M) M M
      (orbitRelStructure n G M) (orbitRelStructure n G M) := by
  let _ := orbitRelStructure n G M
  exact ⟨⟨(g • ·), (g⁻¹ • ·), inv_smul_smul g, smul_inv_smul g⟩, fun f _ ↦ Empty.elim f,
    fun {k} r u ↦ by
      change (if hk : k = n + 1 then _ else False) ↔ (if hk : k = n + 1 then _ else False)
      split_ifs with hk
      · exact ⟨fun ⟨h, hh⟩ ↦ ⟨g⁻¹ * h, fun i ↦ by
            simpa [mul_smul] using congrArg (g⁻¹ • ·) (hh i)⟩,
          fun ⟨h, hh⟩ ↦ ⟨g * h, fun i ↦ by simp [Function.comp_apply, mul_smul, hh i]⟩⟩
      · rfl⟩

/-- Abstract realization criterion for `deg4 = (n, n, n, n)` on sharply `n`-transitive orbit
structures. -/
theorem deg4_orbitRelStructure_eq_diag {n : ℕ} {G : Type*} {M : Type w} [Group G] [MulAction G M]
    (hstab : ∀ (A : Set M), A.encard = (n : ℕ∞) → ∀ g : G, (∀ a ∈ A, g • a = a) → g = 1)
    (hfix : ∀ (B : Set M), B.encard < (n : ℕ∞) →
      ∃ g : G, (∀ b ∈ B, g • b = b) ∧ ∃ x : M, g • x ≠ x) :
    @deg4 (orbitRelLang n M) M (orbitRelStructure n G M) =
      ((n : ℕ∞), (n : ℕ∞), (n : ℕ∞), (n : ℕ∞)) := by
  let _ := orbitRelStructure n G M
  have hle : degForallSynt (orbitRelLang n M) M ≤ (n : ℕ) := by
    rw [degForallSynt_eq]
    refine rigidityDeg_le_of_isNRigid ((isNRigid_forallQ .synt n).mpr fun A hA ↦ ?_)
    rw [isRigidOver_synt, isSyntacticallyRigidOver_iff]
    have hAfin := Set.finite_of_encard_eq_coe hA; let _ : Fintype ↥A := hAfin.fintype
    let e : Fin n ≃ ↥A := (Fintype.equivFinOfCardEq (by
      simpa [Set.Finite.card_toFinset] using
        Nat.cast_injective (hAfin.encard_eq_coe_toFinset_card.symm.trans hA))).symm
    refine Set.eq_univ_of_forall fun x ↦ ?_
    rw [mem_dcl_iff, Set.Definable₁, Set.definable_iff_exists_formula_sum]
    let t : Fin (n + 1) → M := Fin.snoc (fun i : Fin n ↦ (e i : M)) x
    let r : (orbitRelLang n M).Relations (n + 1) := cast (by simp [orbitRelLang]) t
    let ts : Fin (n + 1) → (orbitRelLang n M).Term (↥A ⊕ Fin 1) :=
      Fin.snoc (fun i : Fin n ↦ Term.var (Sum.inl (e i))) (Term.var (Sum.inr (0 : Fin 1)))
    refine ⟨r.formula ts, Set.ext fun v ↦ ?_⟩
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Formula.realize_rel, r]
    rw [relMap_orbitRelStructure]
    refine ⟨fun hv ↦ ⟨1, Fin.lastCases (by simp [ts, t, hv]) fun _ ↦ by simp [ts, t]⟩,
      fun ⟨g, hg⟩ ↦ ?_⟩
    have hg1 := hstab A hA g fun a ha ↦ by
      simpa [ts, t] using (hg (Fin.castSucc (e.symm ⟨a, ha⟩))).symm
    simpa [ts, t, hg1] using hg (Fin.last n)
  have hge : (n : ℕ∞) ≤ degExistsSem (orbitRelLang n M) M := by
    rw [degExistsSem_eq, rigidityDeg_def, le_sInf_iff]; rintro _ ⟨m, hm, rfl⟩; by_contra! hlt
    obtain ⟨B, hB, hrig⟩ := (isNRigid_existsQ .sem m).mp hm
    obtain ⟨g, hBg, x, hgx⟩ := hfix B (hB ▸ hlt)
    exact hgx (isSemanticallyRigidOver_iff.mp ((isRigidOver_sem B).mp hrig) (orbitRelAut g) hBg x)
  exact deg4_eq_diag_of_bounds hle hge

/-- Classical `n = 1` realization of `deg4 = (1, 1, 1, 1)`: `Multiplicative ℤ` on `ℤ`. -/
theorem deg4_orbitRel_int_one :
    @deg4 (orbitRelLang 1 ℤ) ℤ (orbitRelStructure 1 (Multiplicative ℤ) ℤ) = (1, 1, 1, 1) := by
  refine deg4_orbitRelStructure_eq_diag (n := 1) (G := Multiplicative ℤ) (M := ℤ) ?_ ?_
  · intro A hA g hg; obtain ⟨a, rfl⟩ := Set.encard_eq_one.mp (by simpa using hA)
    have h1 : (Multiplicative.toAdd g : ℤ) + a = a := hg a rfl
    exact Equiv.injective Multiplicative.toAdd
      (by simpa using (by omega : Multiplicative.toAdd g = 0))
  · intro B hB; obtain rfl := Set.encard_eq_zero.mp (Order.lt_one_iff.mp (by simpa using hB))
    exact ⟨Multiplicative.ofAdd (1 : ℤ), by simp, 0, by decide⟩

/-- Classical `n = 2` realization: `deg4 = (2, 2, 2, 2)` for `TauCeti.AffineGroup ℚ` on `ℚ`. -/
theorem deg4_orbitRel_ratAffine_two :
    @deg4 (orbitRelLang 2 ℚ) ℚ (orbitRelStructure 2 (TauCeti.AffineGroup ℚ) ℚ) =
      (2, 2, 2, 2) := by
  refine deg4_orbitRelStructure_eq_diag (n := 2) (G := TauCeti.AffineGroup ℚ) (M := ℚ) ?_ ?_
  · intro A hA g hg
    obtain ⟨x, y, hxy, rfl⟩ := Set.encard_eq_two.mp (by simpa using hA)
    have hx : g.left.toAdd + (g.right : ℚ) * x = x := by
      simpa [TauCeti.AffineGroup.smul_def] using hg x (Set.mem_insert x {y})
    have hy : g.left.toAdd + (g.right : ℚ) * y = y := by
      simpa [TauCeti.AffineGroup.smul_def] using hg y (Set.mem_insert_of_mem x rfl)
    have hg1 : (g.right : ℚ) = 1 := sub_eq_zero.mp ((mul_eq_zero.mp
      (by linarith : ((g.right : ℚ) - 1) * (x - y) = 0)).resolve_right (sub_ne_zero.mpr hxy))
    exact SemidirectProduct.ext (Multiplicative.toAdd.injective (by
        change g.left.toAdd = 0; rw [hg1, one_mul] at hx; linarith)) (Units.ext hg1)
  · intro B hB
    obtain ⟨m, hm⟩ := (Set.encard_lt_top_iff.mp (hB.trans_le le_top)).exists_encard_eq_coe
    rcases (by have := Nat.cast_lt.mp (hm ▸ hB); omega : m = 0 ∨ m = 1) with rfl | rfl
    · obtain rfl := Set.encard_eq_zero.mp (by simpa using hm)
      refine ⟨SemidirectProduct.inl (Multiplicative.ofAdd (1 : ℚ)), by simp, 0, ?_⟩
      simp [TauCeti.AffineGroup.smul_def]
    · obtain ⟨a, rfl⟩ := Set.encard_eq_one.mp (by simpa using hm)
      refine ⟨⟨Multiplicative.ofAdd (2 * a), (-1 : ℚˣ)⟩, fun b hb ↦ ?_, a + 1, ?_⟩
      · rw [Set.mem_singleton_iff.mp hb]
        simp [TauCeti.AffineGroup.smul_def]; ring
      · simp [TauCeti.AffineGroup.smul_def]; linarith

/-! #### General `n ≥ 1` Infinite Realization via Free-Product Involution Colimit -/
private abbrev FreePointRaw : Type := ℕ × List ℕ
private def rawBirth (p : FreePointRaw) : ℕ := p.2.foldr (fun k m ↦ max (k + 1) m) 0
private noncomputable def fixedFinsetAt (n k : ℕ) : Finset FreePointRaw :=
  match (Encodable.ofCountable (Finset FreePointRaw)).decode k.unpair.1 with
  | some F => let _ := Classical.propDecidable; F.filter fun p ↦ rawBirth p ≤ k ∧ F.card < n
  | none => ∅
private lemma birth_le_of_mem_fixedFinsetAt {n k : ℕ} {p : FreePointRaw}
    (hp : p ∈ fixedFinsetAt n k) : rawBirth p ≤ k := by
  dsimp [fixedFinsetAt] at hp; split at hp
  · let _ := Classical.propDecidable; exact (Finset.mem_filter.mp hp).2.1
  · simp at hp
/-- Validity predicate on `ℕ × List ℕ` defining `FreeColimSet n`: reduced involution words
whose prefixes avoid `fixedFinsetAt n k`. -/
noncomputable def rawIsValid (n : ℕ) : ℕ × List ℕ → Bool
  | (_, []) => true
  | (b, k :: rest) => let _ := Classical.propDecidable
      rawIsValid n (b, rest) && decide ((b, rest) ∉ fixedFinsetAt n k) &&
        match rest with | [] => true | k' :: _ => decide (k ≠ k')
private lemma rawIsValid_nil (n b : ℕ) : rawIsValid n (b, []) = true := by rw [rawIsValid.eq_def]
private lemma rawIsValid_cons (n b k : ℕ) (rest : List ℕ) :
    rawIsValid n (b, k :: rest) = let _ := Classical.propDecidable
      (rawIsValid n (b, rest) && decide ((b, rest) ∉ fixedFinsetAt n k) &&
        match rest with | [] => true | k' :: _ => decide (k ≠ k')) := by rw [rawIsValid.eq_def]
/-- Infinite countable set of reduced involution-extension words for `n : ℕ`. -/
abbrev FreeColimSet (n : ℕ) : Type := { p : ℕ × List ℕ // rawIsValid n p = true }
instance instInfiniteFreeColimSet (n : ℕ) : Infinite (FreeColimSet n) :=
  Infinite.of_injective (fun m : ℕ ↦ (⟨(m, []), rawIsValid_nil n m⟩ : FreeColimSet n))
    fun _ _ h ↦ by injection h with h1; exact (Prod.mk.inj h1).1
private lemma head_lt_of_mem_fixedFinsetAt {n b k k' : ℕ} {rest : List ℕ}
    (hmem : ((b, k' :: rest) : FreePointRaw) ∈ fixedFinsetAt n k) : k' < k := by
  have hb := birth_le_of_mem_fixedFinsetAt hmem; change max (k' + 1) _ ≤ k at hb; omega
private noncomputable def involStep (n k : ℕ) : FreeColimSet n → FreeColimSet n
  | ⟨(b, []), hv⟩ => let _ := Classical.propDecidable
      if hmem : ((b, []) : FreePointRaw) ∈ fixedFinsetAt n k then ⟨(b, []), hv⟩
      else ⟨(b, [k]), by rw [rawIsValid_cons]; simp [rawIsValid_nil, hmem]⟩
  | ⟨(b, k' :: rest), hv⟩ => let _ := Classical.propDecidable
      if hk : k = k' then ⟨(b, rest), by
        rw [rawIsValid_cons] at hv; simp only [Bool.and_eq_true] at hv; exact hv.1.1⟩
      else if hmem : ((b, k' :: rest) : FreePointRaw) ∈ fixedFinsetAt n k then
        ⟨(b, k' :: rest), hv⟩
      else ⟨(b, k :: k' :: rest), by rw [rawIsValid_cons]; simp [hv, hmem, hk]⟩
private lemma involStep_involutive (n k : ℕ) (p : FreeColimSet n) :
    involStep n k (involStep n k p) = p := by
  let _ := Classical.propDecidable; rcases p with ⟨⟨b, _ | ⟨k', rest⟩⟩, hv⟩
  · by_cases hmem : ((b, []) : FreePointRaw) ∈ fixedFinsetAt n k
    · simp [involStep, hmem]
    · dsimp [involStep]; rw [dite_eq_right hmem]; dsimp [involStep]; rw [dite_eq_left rfl]
  · dsimp [involStep]; by_cases hk : k = k'
    · subst hk; rw [dite_eq_left rfl]; have hv' := hv; rw [rawIsValid_cons] at hv'
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hv'; rcases rest with _ | ⟨k2, _⟩
      · dsimp [involStep]; rw [dite_eq_right hv'.1.2]
      · have hne : k ≠ k2 := by simpa using hv'.2
        dsimp [involStep]; rw [dite_eq_right hne, dite_eq_right hv'.1.2]
    · rw [dite_eq_right hk]; by_cases hmem : ((b, k' :: rest) : FreePointRaw) ∈ fixedFinsetAt n k
      · rw [dite_eq_left hmem]; dsimp [involStep]
        rw [dite_eq_right (head_lt_of_mem_fixedFinsetAt hmem).ne', dite_eq_left hmem]
      · rw [dite_eq_right hmem]; dsimp [involStep]; rw [dite_eq_left rfl]
/-- Stage-`k` involution permutation on `FreeColimSet n`. -/
noncomputable def involPerm (n k : ℕ) : _root_.Equiv.Perm (FreeColimSet n) :=
  ⟨involStep n k, involStep n k, involStep_involutive n k, involStep_involutive n k⟩
@[simp] private lemma involPerm_inv (n k : ℕ) : (involPerm n k)⁻¹ = involPerm n k := rfl
@[simp] private lemma involPerm_mul_self (n k : ℕ) : involPerm n k * involPerm n k = 1 :=
  mul_eq_one_iff_inv_eq.mpr rfl
/-- Countable colimit subgroup of `Equiv.Perm (FreeColimSet n)` generated by `involPerm n k`. -/
noncomputable abbrev FreeColimGrp (n : ℕ) : Subgroup (_root_.Equiv.Perm (FreeColimSet n)) :=
  Subgroup.closure (Set.range (involPerm n))
private noncomputable def wordProd (n : ℕ) (L : List ℕ) : _root_.Equiv.Perm (FreeColimSet n) :=
  (L.map (involPerm n)).prod
private lemma wordProd_mem (n : ℕ) (L : List ℕ) : wordProd n L ∈ FreeColimGrp n := by
  induction L with
  | nil => exact Subgroup.one_mem _
  | cons k _ ih => exact Subgroup.mul_mem _ (Subgroup.subset_closure ⟨k, rfl⟩) ih
@[simp] private lemma wordProd_append (n : ℕ) (L₁ L₂ : List ℕ) :
    wordProd n (L₁ ++ L₂) = wordProd n L₁ * wordProd n L₂ := by
  simp [wordProd, List.map_append, List.prod_append]
private lemma wordProd_inv (n : ℕ) (L : List ℕ) : (wordProd n L)⁻¹ = wordProd n L.reverse := by
  induction L with
  | nil => simp [wordProd]
  | cons k L' ih => change (involPerm n k * wordProd n L')⁻¹ = _
                    rw [mul_inv_rev, involPerm_inv, ih, List.reverse_cons, wordProd_append]; rfl
private lemma mem_lt_rawBirth {b k : ℕ} {w : List ℕ} (hw : k ∈ w) : k < rawBirth (b, w) := by
  induction w with
  | nil => cases hw
  | cons _ _ ih => rcases List.mem_cons.mp hw with rfl | hw'
                   exacts [Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _),
                     Nat.lt_of_lt_of_le (ih hw') (le_max_right _ _)]
private lemma involPerm_grow {n k : ℕ} {p : FreeColimSet n} (hnc : p.1.2.head? ≠ some k)
    (hnb : p.1 ∉ fixedFinsetAt n k) : (involPerm n k p).1.2 = k :: p.1.2 := by
  let _ := Classical.propDecidable; rcases p with ⟨⟨b, _ | ⟨k', _⟩⟩, hv⟩
  · change (involStep n k _).1.2 = _; dsimp [involStep]; rw [dite_eq_right hnb]
  · change (involStep n k _).1.2 = _; dsimp [involStep]
    rw [dite_eq_right (fun h ↦ hnc (by simp [h]) : k ≠ k'), dite_eq_right hnb]
private lemma not_fixed_of_wordProd_grow {n : ℕ} (R : List ℕ) (hR : R ≠ [])
    (hch : R.IsChain (· ≠ ·)) (hmax : ∀ k ∈ R, k ≤ R.getLast hR) (p : FreeColimSet n)
    (hnc : p.1.2.head? ≠ some (R.getLast hR))
    (hnb : p.1 ∉ fixedFinsetAt n (R.getLast hR)) : wordProd n R p ≠ p := by
  have hgrow : ∀ (L : List ℕ) (hL : L ≠ []), L.IsChain (· ≠ ·) → (∀ k ∈ L, k ≤ L.getLast hL) →
      p.1.2.head? ≠ some (L.getLast hL) → p.1 ∉ fixedFinsetAt n (L.getLast hL) →
      (wordProd n L p).1.2 = L ++ p.1.2 := by
    intro L; induction L with
    | nil => exact fun h ↦ absurd rfl h
    | cons c L' ih =>
      intro _ hLch hLm hpnc hpnb; rcases L' with _ | ⟨e, rest⟩
      · simpa [wordProd] using involPerm_grow hpnc hpnb
      · have hne' : e :: rest ≠ [] := List.cons_ne_nil e rest
        have hlast := List.getLast_cons hne' (a := c)
        obtain ⟨hce, hch'⟩ := List.isChain_cons_cons.mp hLch
        have ihL := ih hne' hch' (fun k hk ↦ hlast ▸ hLm k (List.mem_cons_of_mem c hk))
          (hlast ▸ hpnc) (hlast ▸ hpnb)
        set q := wordProd n (e :: rest) p
        have hq_nb : q.1 ∉ fixedFinsetAt n c := fun hmem ↦ by
          have hlt := Nat.lt_of_le_of_lt (hlast ▸ hLm c List.mem_cons_self) (mem_lt_rawBirth
            (b := q.1.1) (ihL ▸ List.mem_append_left p.1.2 (List.getLast_mem hne')))
          have hle := birth_le_of_mem_fixedFinsetAt hmem
          change rawBirth (q.1.1, q.1.2) ≤ c at hle; omega
        exact (involPerm_grow (by rw [ihL]; simp [hce.symm]) hq_nb).trans (congrArg (c :: ·) ihL)
  intro hp; have hlen := congrArg List.length (hgrow R hR hch hmax hnc hnb)
  rw [hp, List.length_append] at hlen; have := List.length_pos_of_ne_nil hR; omega
private lemma hex_cyc {n : ℕ} (g : FreeColimGrp n) (hg : g ≠ 1) :
    ∃ (u : FreeColimGrp n) (R : List ℕ) (hR : R ≠ []), wordProd n R = (u * g * u⁻¹).1 ∧
      (R = [R.getLast hR] ∨ (R ++ R).IsChain (· ≠ ·)) ∧ ∀ k ∈ R, k ≤ R.getLast hR := by
  classical
  have hword : ∃ L : List ℕ, wordProd n L = g.1 := Subgroup.closure_induction
    (p := fun x _ ↦ ∃ L, wordProd n L = x) (by rintro _ ⟨k, rfl⟩; exact ⟨[k], by simp [wordProd]⟩)
    ⟨[], rfl⟩ (by rintro _ _ _ _ ⟨L₁, rfl⟩ ⟨L₂, rfl⟩; exact ⟨L₁ ++ L₂, wordProd_append n L₁ L₂⟩)
    (by rintro _ _ ⟨L, rfl⟩; exact ⟨L.reverse, (wordProd_inv n L).symm⟩) g.2
  have hex : ∃ l, ∃ (u : FreeColimGrp n) (C : List ℕ),
      C.length = l ∧ wordProd n C = (u * g * u⁻¹).1 :=
    let ⟨L, hL⟩ := hword; ⟨L.length, 1, L, rfl, by simpa using hL⟩
  obtain ⟨u, C, hClen, hCprod⟩ := Nat.find_spec hex
  have hCne : C ≠ [] := fun h0 ↦ hg (Subtype.ext (by
    have h1 : (u * g * u⁻¹).1 = 1 := by rw [← hCprod, h0]; rfl
    simpa [mul_assoc] using congrArg (u.1⁻¹ * · * u.1) h1))
  have hCch : C.IsChain (· ≠ ·) := by
    rw [List.isChain_iff_forall_rel_of_append_cons_cons]; rintro a b L₁ L₂ hCeq rfl
    have h1 : wordProd n C = wordProd n (L₁ ++ L₂) := by
      rw [hCeq, wordProd_append]
      change wordProd n L₁ * (involPerm n a * (involPerm n a * wordProd n L₂)) = _
      rw [← mul_assoc (involPerm n a), involPerm_mul_self, one_mul, wordProd_append]
    exact Nat.find_min hex (by rw [← hClen, hCeq]; simp) ⟨u, L₁ ++ L₂, rfl, h1.symm.trans hCprod⟩
  rcases C with _ | ⟨c₀, _ | ⟨c₁, rest'⟩⟩
  · exact absurd rfl hCne
  · exact ⟨u, [c₀], List.cons_ne_nil _ _, hCprod, Or.inl rfl, fun k hk ↦ by simp_all⟩
  · set C := c₀ :: c₁ :: rest'; have hCC : (C ++ C).IsChain (· ≠ ·) := by
      refine hCch.append hCch fun x hx y hy hxy ↦ ?_; subst hxy
      have hy' : x = c₀ := (Option.some.inj ((List.head?_eq_some_head hCne).symm.trans hy)).symm
      subst hy'; have hx' : (c₁ :: rest').getLast (List.cons_ne_nil _ _) = x := by
        simpa [C] using Option.some.inj ((List.getLast?_eq_some_getLast hCne).symm.trans hx)
      let M := (c₁ :: rest').dropLast; have hCeq : C = x :: (M ++ [x]) :=
        congrArg (x :: ·) (hx' ▸ List.dropLast_append_getLast (List.cons_ne_nil c₁ rest')).symm
      refine Nat.find_min hex (by rw [← hClen, hCeq]; simp)
        ⟨⟨involPerm n x, Subgroup.subset_closure ⟨x, rfl⟩⟩ * u, M, rfl, ?_⟩
      rw [hCeq] at hCprod
      have hp : involPerm n x * wordProd n M * involPerm n x = (u * g * u⁻¹).1 := by
        simpa [wordProd, mul_assoc] using hCprod
      have hmul : involPerm n x * (involPerm n x * wordProd n M * involPerm n x) *
          involPerm n x = wordProd n M := by
        simp only [← mul_assoc]; rw [involPerm_mul_self, one_mul, mul_assoc]
        rw [involPerm_mul_self, mul_one]
      rw [← hmul, hp]; simp [mul_assoc]
    obtain ⟨m, hm, hge⟩ :=
      Finset.exists_max_image C.toFinset id ((List.toFinset_nonempty_iff C).mpr hCne)
    obtain ⟨s, t, hC_eq⟩ := List.append_of_mem (List.mem_toFinset.mp hm)
    let L₁ := s ++ [m]; have hsplit : C = L₁ ++ t := by simp [L₁, hC_eq]
    let R := t ++ L₁; have hR : R ≠ [] := by simp [R, L₁]
    have hCCC := List.IsChain.append_overlap hCC (by simpa [List.append_assoc] using hCC) hCne
    refine ⟨⟨(wordProd n L₁)⁻¹, inv_mem (wordProd_mem n L₁)⟩ * u, R, hR, ?_,
      Or.inr (hCCC.infix ⟨L₁, t, by simp [R, hsplit, List.append_assoc]⟩), fun k hk ↦ ?_⟩
    · rw [show R = t ++ L₁ from rfl, wordProd_append, ← inv_mul_cancel_left (wordProd n L₁)
        (wordProd n t), mul_assoc (wordProd n L₁)⁻¹ (wordProd n L₁ * wordProd n t),
        ← wordProd_append, ← hsplit, hCprod]; simp [mul_assoc]
    · rw [(List.getLast_congr hR (List.append_ne_nil_of_right_ne_nil (t ++ s) (by simp))
        (by simp [R, L₁])).trans (List.getLast_append_singleton (l := t ++ s) (a := m))]
      exact hge k (List.mem_toFinset.mpr ((List.mem_append.mp hk).elim
        (fun h ↦ hsplit ▸ List.mem_append_right _ h) (fun h ↦ hsplit ▸ List.mem_append_left _ h)))
private lemma freeColim_fixedPoints_le {n : ℕ} (g : FreeColimGrp n) (hg : g ≠ 1) :
    {p : FreeColimSet n | g • p = p}.encard ≤ ((n - 1 : ℕ) : ℕ∞) := by
  classical
  obtain ⟨u, R, hR, hRprod, hRcase, hRmax⟩ := hex_cyc g hg
  have himg : u.1 '' {p | g • p = p} = {p | wordProd n R p = p} := by
    rw [hRprod]; ext p; simp only [Set.mem_image, Subgroup.smul_def, Set.mem_ofPred_eq,
      Subgroup.coe_mul, Subgroup.coe_inv, _root_.Equiv.Perm.mul_apply]
    exact ⟨fun ⟨q, hq, h⟩ ↦ by subst h; have hq' : g.1 q = q := hq; simp [hq'],
      fun hp ↦ ⟨u.1⁻¹ p, by simpa using congrArg (u.1⁻¹ ·) hp, by simp⟩⟩
  rw [← (u.1.injective.encard_image _), himg]; set m := R.getLast hR
  have hsub : {p : FreeColimSet n | wordProd n R p = p} ⊆
      {p : FreeColimSet n | p.1 ∈ fixedFinsetAt n m} := by
    intro p hp; change wordProd n R p = p at hp; by_contra hp_not
    have hp_not' : p.1 ∉ fixedFinsetAt n m := hp_not; rcases hRcase with hsingle | hRR
    · rw [hsingle] at hp; have hp1 := congrArg (fun q : FreeColimSet n ↦ q.1.2.length)
        (by simpa [wordProd, involPerm] using hp)
      let _ := Classical.propDecidable; rcases p with ⟨⟨pb, _ | ⟨k', _⟩⟩, hv⟩
      · dsimp [involStep] at hp1; rw [dite_eq_right hp_not'] at hp1; simp at hp1
      · dsimp [involStep] at hp1; by_cases hmk : m = k' <;> simp [hp_not', hmk] at hp1
    · by_cases hnc : p.1.2.head? ≠ some m
      · exact not_fixed_of_wordProd_grow R hR (hRR.prefix ⟨R, rfl⟩) hRmax p hnc hp_not' hp
      · push Not at hnc; rcases p with ⟨⟨pb, _ | ⟨k', rest_w⟩⟩, hv⟩; · simp at hnc
        simp only [List.head?_cons, Option.some.injEq] at hnc; subst hnc
        let q : FreeColimSet n := ⟨(pb, m :: rest_w), hv⟩; let p' := involPerm n m q
        have hv' := hv; rw [rawIsValid_cons] at hv'
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hv'
        have hp'_val : p'.1 = (pb, rest_w) := by
          change (involStep n m q).1 = _; simp [q, involStep]
        have hp'_head : p'.1.2.head? ≠ some m := by
          rw [hp'_val]; rcases rest_w with _ | ⟨k2, _⟩; · simp
          · have hne : m ≠ k2 := by simpa using hv'.2
            simp [hne.symm]
        let Rinv := R.dropLast.reverse ++ [m]; have hRinv_ne : Rinv ≠ [] := by simp [Rinv]
        have hRinv_last : Rinv.getLast hRinv_ne = m := by simp [Rinv]
        refine not_fixed_of_wordProd_grow Rinv hRinv_ne ?_ (fun k hk ↦ hRinv_last ▸
            (List.mem_append.mp hk).elim (fun hk1 ↦ hRmax k (List.mem_of_mem_dropLast
              (List.mem_reverse.mp hk1))) (fun hk2 ↦ (List.mem_singleton.mp hk2).le))
          p' (by simpa [hRinv_last] using hp'_head)
          (by simpa [hRinv_last, hp'_val] using hv'.1.2) ?_
        · have hrev := List.isChain_reverse.mpr (hRR.imp fun _ _ h ↦ h.symm)
          have hRrev : R.reverse = m :: R.dropLast.reverse := by
            conv_lhs => rw [← List.dropLast_append_getLast hR]; simp [m]
          exact hrev.infix ⟨[m], R.dropLast.reverse, by
            rw [List.reverse_append, hRrev]; simp [Rinv, List.append_assoc]⟩
        · have h1 : wordProd n R = wordProd n R.dropLast * involPerm n m := by
            conv_lhs => rw [← List.dropLast_append_getLast hR]
            rw [wordProd_append]; simp [wordProd, m]
          have hrot : wordProd n Rinv = involPerm n m * (wordProd n R)⁻¹ * involPerm n m := by
            rw [wordProd_append, h1, mul_inv_rev, involPerm_inv, wordProd_inv]
            simp [wordProd, ← mul_assoc, involPerm_mul_self]
          have hq : (wordProd n R)⁻¹ q = q := (wordProd n R).symm_apply_eq.mpr hp.symm
          rw [hrot, _root_.Equiv.Perm.mul_apply, _root_.Equiv.Perm.mul_apply]
          change involPerm n m ((wordProd n R)⁻¹ (involStep n m (involStep n m q))) = p'
          rw [involStep_involutive, hq]
  refine (Set.encard_le_encard hsub).trans ?_; rw [← Subtype.val_injective.encard_image]
  refine (Set.encard_le_encard (fun _ ⟨_, hp, h⟩ ↦ h ▸ hp : Subtype.val ''
    {p : FreeColimSet n | p.1 ∈ fixedFinsetAt n m} ⊆ ↑(fixedFinsetAt n m))).trans ?_
  rw [Set.encard_coe_eq_coe_finsetCard, Nat.cast_le]; dsimp [fixedFinsetAt]; split
  · next F _ =>
    let _ := Classical.propDecidable; by_cases hcard : F.card < n
    · exact (Finset.card_filter_le _ _).trans (Nat.le_sub_one_of_lt hcard)
    · have hemp : F.filter (fun p ↦ rawBirth p ≤ m ∧ F.card < n) = ∅ := by ext p; simp [hcard]
      simp [hemp]
  · simp
private lemma freeColim_exists_fixer {n : ℕ} (B : Set (FreeColimSet n))
    (hB : B.encard < (n : ℕ∞)) :
    ∃ g : FreeColimGrp n, (∀ b ∈ B, g • b = b) ∧ ∃ x : FreeColimSet n, g • x ≠ x := by
  let _ := Classical.propDecidable
  have hBfin : B.Finite := Set.encard_lt_top_iff.mp (hB.trans_le le_top)
  let F : Finset FreePointRaw := hBfin.toFinset.image Subtype.val
  have hF_card : F.card < n := lt_of_le_of_lt Finset.card_image_le
    (Nat.cast_lt.mp (by rwa [← hBfin.encard_eq_coe_toFinset_card]))
  let enc := Encodable.ofCountable (Finset FreePointRaw)
  let k := Nat.pair (enc.encode F) (F.sup rawBirth)
  have hfix_eq : fixedFinsetAt n k = F := by
    dsimp [fixedFinsetAt]; change (match enc.decode k.unpair.1 with
      | some G => G.filter fun p ↦ rawBirth p ≤ k ∧ G.card < n | none => ∅) = F
    rw [show k.unpair.1 = enc.encode F by simp [k], enc.encodek]
    ext p; simp only [Finset.mem_filter, and_iff_left_iff_imp]
    exact fun hp ↦ ⟨(Finset.le_sup hp).trans (by simpa [k] using Nat.unpair_right_le k), hF_card⟩
  obtain ⟨zRaw, hz_pad, hz_not_F⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := F) (t := (Finset.range (n + 1)).image fun i : ℕ ↦ (i, [])) (by
      rw [Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).1, Finset.card_range]
      exact hF_card.trans_le (Nat.le_succ n))
  rcases Finset.mem_image.mp hz_pad with ⟨i, _, rfl⟩
  let x : FreeColimSet n := ⟨(i, []), rawIsValid_nil n i⟩
  refine ⟨⟨involPerm n k, Subgroup.subset_closure ⟨k, rfl⟩⟩, fun b hb ↦ ?_, x, fun heq ↦ ?_⟩
  · have hbF : b.1 ∈ fixedFinsetAt n k :=
      hfix_eq ▸ Finset.mem_image.mpr ⟨b, hBfin.mem_toFinset.mpr hb, rfl⟩
    change involStep n k b = b; rcases b with ⟨⟨bb, _ | ⟨k', rest⟩⟩, bv⟩
    · dsimp [involStep]; rw [dite_eq_left hbF]
    · dsimp [involStep]
      rw [dite_eq_right (head_lt_of_mem_fixedFinsetAt hbF).ne', dite_eq_left hbF]
  · have h2 : (involStep n k x).1.2 = [] := congrArg (fun q : FreeColimSet n ↦ q.1.2) heq
    dsimp [x, involStep] at h2
    rw [dite_eq_right (hfix_eq ▸ hz_not_F : x.1 ∉ _)] at h2; simp at h2
/-- Infinite realization of `deg4 = (n, n, n, n)` for `n ≥ 1`. -/
theorem deg4_freeColim_eq_diag {n : ℕ} (hn : 1 ≤ n) :
    @deg4 (orbitRelLang n (FreeColimSet n)) (FreeColimSet n)
      (orbitRelStructure n (FreeColimGrp n) (FreeColimSet n)) =
      ((n : ℕ∞), (n : ℕ∞), (n : ℕ∞), (n : ℕ∞)) := by
  refine deg4_orbitRelStructure_eq_diag (n := n) (G := FreeColimGrp n) (M := FreeColimSet n) ?_
    freeColim_exists_fixer
  intro A hA g hg; by_contra hg1; have hle : (n : ℕ∞) ≤ ((n - 1 : ℕ) : ℕ∞) :=
    hA ▸ (Set.encard_le_encard fun p hp ↦ hg p hp).trans (freeColim_fixedPoints_le g hg1)
  exact not_lt_of_ge hle (Nat.cast_lt.mpr (by omega))
/-- For every `n ≥ 1`, an infinite model realizes `deg4 = (n, n, n, n)`. -/
theorem exists_infinite_deg4_eq_diag {n : ℕ} (hn : 1 ≤ n) :
    ∃ (L : Language.{0, 0}) (M : Type) (_ : L.Structure M),
      Infinite M ∧ deg4 L M = ((n : ℕ∞), (n : ℕ∞), (n : ℕ∞), (n : ℕ∞)) :=
  ⟨orbitRelLang n (FreeColimSet n), FreeColimSet n, orbitRelStructure n _ _, inferInstance,
    deg4_freeColim_eq_diag hn⟩
end ThreeSpaceErratumAndRealization

end Papers.arxiv_2307_13228
