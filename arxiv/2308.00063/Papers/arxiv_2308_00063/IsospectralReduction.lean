module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandre Baraviera, Pedro Duarte, Longmei
   Shu, Maria Joana Torres, "Isospectral Reductions of Non-negative Matrices", arXiv:2308.00063,
   https://arxiv.org/abs/2308.00063. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_00063.IsospectralReductionCore
public import PaperLib.LinearAlgebra.Matrix.PerronPrimitive
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.LinearAlgebra.Matrix.Stochastic

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# Isospectral Graph and Matrix Reductions and Algorithmic Cost

Formalizes Sections 2.1, 2.2, and 4.2 of Baraviera, Duarte, Shu, and Torres,
*Isospectral Reductions of Non-negative Matrices* (`arXiv:2308.00063`), in Lean with standard
axioms.

## Main declarations

* **Section 2.1**: `WeightedDigraph`, `WeightedDigraph.weightedAdjMatrix`, `IsEdgeChain`,
  `pathLength`, `interiorVertices`, `WeightedDigraph.IsPath`, `WeightedDigraph.IsCycle`,
  `WeightedDigraph.IsLoop`, `WeightedDigraph.IsStructuralSet` (Definition 2.1),
  `WeightedDigraph.IsBranch`, `WeightedDigraph.branchWeight`, `WeightedDigraph.branchesBetween`
  (Definition 2.2), `WeightedDigraph.reducedAdjMatrix` (Definition 2.3),
  `WeightedDigraph.reducedAdjMatrix_eq_properKernelReduction` (Bunimovich--Webb Theorem 2.1),
  `reducedAdjMatrix_finThreeWeightedDigraphWitness_eq`.
* **Section 2.2**: `neg_inv_sub_smul_one_eq_inv_smul_one_sub`,
  `isUnit_sub_smul_one_iff_isUnit_smul_one_sub`, `isospectralReductionEval_eq_sub_inv_sub`,
  `charpoly_factorization_isospectralReduction`,
  `mem_spectrum_iff_mem_spectrum_isospectralReductionEval`, `eigenvector_iff_reduced_eigenvector`,
  `existsUnique_eigenvector_of_reduced`, `isospectralReduction_sequential_trans`.
* **Section 4.2**: `isospectralReductionEval_one_eq_sub_inv_sub`, `reconstructStationaryVec`,
  `stationaryVec_iff_reduced_stationaryVec`, `existsUnique_stationaryVec_of_reduced`,
  `isospectralReductionEval_one_mem_colStochastic`, `isProbDist_reconstructStationaryVec`,
  `isospectralReductionEval_compl_singleton_one_apply`,
  `isospectralReductionEval_compl_singleton_comm`, `oneStepReductionOps`,
  `stepByStepReductionOps`, `three_mul_stepByStepReductionOps_nat`,
  `three_mul_stepByStepReductionOps_rat`, `three_mul_stepByStepReductionOps_rat_expanded`,
  `stepByStepReductionOps_le_oneStepReductionOps`.
-/

@[expose] public section

open Finset
open scoped BigOperators Matrix

namespace Papers.arxiv_2308_00063

/-! ### 1. Rational Weight Field and Weighted Directed Graphs (Section 2.1) -/

section WeightedDigraphs

/-- A directed graph on `ι` with edge weights in `RatFunc ℂ` and zero weight on non-edges. -/
structure WeightedDigraph (ι : Type*) where
  /-- Underlying directed graph on vertex set `ι`. -/
  toDigraph : Digraph ι
  /-- Edge-weight function assigning a rational function in `RatFunc ℂ` to each vertex pair. -/
  weight : ι → ι → RatFunc ℂ
  /-- Non-adjacent vertex pairs have zero edge weight. -/
  weight_eq_zero_of_not_adj : ∀ {i j : ι}, ¬ toDigraph.Adj i j → weight i j = 0

/-- The weighted adjacency matrix `M_G = (w(i, j))_{i, j ∈ V}` of `G`. -/
def WeightedDigraph.weightedAdjMatrix {ι : Type*} (G : WeightedDigraph ι) :
    Matrix ι ι (RatFunc ℂ) := Matrix.of G.weight

@[simp, grind =]
theorem WeightedDigraph.weightedAdjMatrix_apply {ι : Type*} (G : WeightedDigraph ι) (i j : ι) :
    G.weightedAdjMatrix i j = G.weight i j := rfl

/-- Edge-chain predicate on a list of vertices for a binary relation `r`. -/
def IsEdgeChain {ι : Type*} (r : ι → ι → Prop) : List ι → Prop
  | [] | [_] => True
  | u :: v :: rest => r u v ∧ IsEdgeChain r (v :: rest)

@[simp] theorem isEdgeChain_nil {ι : Type*} (r : ι → ι → Prop) : IsEdgeChain r [] ↔ True := Iff.rfl
@[simp] theorem isEdgeChain_singleton {ι : Type*} (r : ι → ι → Prop) (u : ι) :
    IsEdgeChain r [u] ↔ True := Iff.rfl
@[simp] theorem isEdgeChain_cons_cons {ι : Type*} (r : ι → ι → Prop) (u v : ι) (rest : List ι) :
    IsEdgeChain r (u :: v :: rest) ↔ r u v ∧ IsEdgeChain r (v :: rest) := Iff.rfl

/-- Indexwise characterization of `IsEdgeChain`. -/
theorem isEdgeChain_iff_getElem {ι : Type*} (r : ι → ι → Prop) (l : List ι) :
    IsEdgeChain r l ↔ ∀ (k : ℕ) (hk : k + 1 < l.length), r l[k] l[k + 1] := by
  induction l with
  | nil => simp
  | cons u tl ih =>
    rcases tl with _ | ⟨v, rest⟩
    · simp
    · rw [isEdgeChain_cons_cons, ih]
      refine ⟨fun ⟨huv, htl⟩ k hk ↦ ?_, fun h ↦ ⟨h 0 (by simp), fun k hk ↦ h (k + 1) ?_⟩⟩
      · rcases k with _ | k'
        · exact huv
        · exact htl k' (by simp only [List.length_cons] at hk ⊢; omega)
      · simp only [List.length_cons] at hk ⊢; omega

/-- The length `p` (number of edges) of a vertex sequence `(i_0, ..., i_p)`. -/
def pathLength {ι : Type*} (γ : List ι) : ℕ := γ.length - 1
@[simp] theorem pathLength_cons_cons {ι : Type*} (u v : ι) (rest : List ι) :
    pathLength (u :: v :: rest) = rest.length + 1 := rfl

/-- The interior vertices `(i_1, ..., i_{p-1})` of `(i_0, ..., i_p)`. -/
def interiorVertices {ι : Type*} (γ : List ι) : List ι := γ.tail.dropLast
@[simp] theorem interiorVertices_two {ι : Type*} (u v : ι) : interiorVertices [u, v] = [] := rfl

/-- A simple directed path `γ = (i_0, ..., i_p)` of length `p ≥ 1` in `G` (`i_0 = i_p` allowed). -/
def WeightedDigraph.IsPath {ι : Type*} (G : WeightedDigraph ι) (γ : List ι) : Prop :=
  2 ≤ γ.length ∧ IsEdgeChain G.toDigraph.Adj γ ∧ γ.dropLast.Nodup ∧ γ.tail.Nodup

theorem WeightedDigraph.IsPath.ne_nil {ι : Type*} {G : WeightedDigraph ι} {γ : List ι}
    (hγ : G.IsPath γ) : γ ≠ [] := List.ne_nil_of_length_pos (by have := hγ.1; omega)

/-- A simple cycle `γ = (i_0, ..., i_p)` in `G` is a path with `i_0 = i_p`. -/
def WeightedDigraph.IsCycle {ι : Type*} (G : WeightedDigraph ι) (γ : List ι) : Prop :=
  ∃ hγ : G.IsPath γ, γ.head hγ.ne_nil = γ.getLast hγ.ne_nil

/-- A loop is a cycle of length `1`, i.e., `γ = (i_0, i_0)`. -/
def WeightedDigraph.IsLoop {ι : Type*} (G : WeightedDigraph ι) (γ : List ι) : Prop :=
  G.IsCycle γ ∧ pathLength γ = 1

/-- **Definition 2.1 (Structural set)**: nonempty `S ⊆ V` meeting every non-loop cycle with
`w(i, i) ≠ RatFunc.X` for all `i ∈ Sᶜ`. -/
def WeightedDigraph.IsStructuralSet {ι : Type*} (G : WeightedDigraph ι) (S : Set ι) : Prop :=
  S.Nonempty ∧ (∀ γ : List ι, G.IsCycle γ → ¬ G.IsLoop γ → ∃ v ∈ γ, v ∈ S) ∧
    (∀ i ∈ Sᶜ, G.weight i i ≠ RatFunc.X)

/-- **Definition 2.2 (Branch)**: a path `β = (i_0, ..., i_p)` with interior vertices in `Sᶜ`. -/
def WeightedDigraph.IsBranch {ι : Type*} (G : WeightedDigraph ι) (S : Set ι) (β : List ι) : Prop :=
  G.IsPath β ∧ ∀ v ∈ interiorVertices β, v ∈ Sᶜ

/-- Auxiliary suffix product `∏_{l=1}^{p-1} w(i_l, i_{l+1}) / (X - w(i_l, i_l))`. -/
noncomputable def WeightedDigraph.branchWeightAux {ι : Type*} (G : WeightedDigraph ι) :
    List ι → RatFunc ℂ
  | [] | [_] => 1
  | u :: v :: rest => (G.weight u v / (RatFunc.X - G.weight u u)) * G.branchWeightAux (v :: rest)

/-- Rational weight `w(β, λ)` of a branch `β = (i_0, ..., i_p)` (Equation (1)). -/
noncomputable def WeightedDigraph.branchWeight {ι : Type*} (G : WeightedDigraph ι) :
    List ι → RatFunc ℂ
  | [] | [_] => 0
  | i₀ :: i₁ :: rest => G.weight i₀ i₁ * G.branchWeightAux (i₁ :: rest)

@[simp] theorem WeightedDigraph.branchWeight_two {ι : Type*} (G : WeightedDigraph ι) (i₀ i₁ : ι) :
    G.branchWeight [i₀, i₁] = G.weight i₀ i₁ := by
  simp [WeightedDigraph.branchWeight, WeightedDigraph.branchWeightAux]

/-- The finite set `ℬ_{i, j}` of all branches of `(G, S)` from `i` to `j`. -/
noncomputable def WeightedDigraph.branchesBetween {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : WeightedDigraph ι) (S : Set ι) (i j : ι) : Finset (List ι) := by
  classical
  exact ((Finset.Icc 2 (Fintype.card ι + 2)).biUnion fun m ↦
      (Finset.univ : Finset (Fin m → ι)).image List.ofFn).filter fun β ↦
    G.IsBranch S β ∧ ∃ hβ : β ≠ [], β.head hβ = i ∧ β.getLast hβ = j

theorem WeightedDigraph.mem_branchesBetween_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : WeightedDigraph ι) (S : Set ι) (i j : ι) (β : List ι) :
    β ∈ G.branchesBetween S i j ↔
      G.IsBranch S β ∧ ∃ hβ : β ≠ [], β.head hβ = i ∧ β.getLast hβ = j := by
  classical
  unfold WeightedDigraph.branchesBetween
  simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image,
    Finset.mem_univ, true_and]
  refine ⟨fun ⟨_, h⟩ ↦ h, fun h ↦
    ⟨⟨β.length, ⟨h.1.1.1, ?_⟩, fun r ↦ β[r.1], List.ofFn_getElem (xs := β)⟩, h⟩⟩
  have hcard : β.dropLast.length ≤ Fintype.card ι := by
    simpa [List.toFinset_card_of_nodup h.1.1.2.2.1] using Finset.card_le_univ β.dropLast.toFinset
  rw [List.length_dropLast] at hcard; omega

/-- **Definition 2.3 (Reduced adjacency matrix)**: `R_S(G, λ)` over `RatFunc ℂ`. -/
noncomputable def WeightedDigraph.reducedAdjMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : WeightedDigraph ι) (S : Set ι) : Matrix ↥S ↥S (RatFunc ℂ) :=
  Matrix.of fun i j ↦ ∑ β ∈ G.branchesBetween S i.1 j.1, G.branchWeight β

@[simp, grind =]
theorem WeightedDigraph.reducedAdjMatrix_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : WeightedDigraph ι) (S : Set ι) (i j : ↥S) :
    G.reducedAdjMatrix S i j = ∑ β ∈ G.branchesBetween S i.1 j.1, G.branchWeight β := rfl

end WeightedDigraphs

/-! ### 2. Graph-vs-Matrix Isospectral Reduction Equivalence (Theorem 2.1) -/

section GraphMatrixEquivalence

/-- Off-diagonal step matrix `T_{uv} = w(u, v) / (X - w(u, u))` (`u ≠ v`) on `Sᶜ`. -/
noncomputable def offDiagStepMatrix {ι : Type*} [DecidableEq ι] (G : WeightedDigraph ι)
    (S : Set ι) : Matrix ↥Sᶜ ↥Sᶜ (RatFunc ℂ) :=
  Matrix.of fun u v ↦ if u = v then 0 else G.weight u.1 v.1 / (RatFunc.X - G.weight u.1 u.1)

private lemma injective_of_walk_compl_of_isStructuralSet {ι : Type*} {G : WeightedDigraph ι}
    {S : Set ι} (hS : G.IsStructuralSet S) {k : ℕ} (w : Fin (k + 1) → ↥Sᶜ)
    (hw : ∀ r : Fin k, w r.castSucc ≠ w r.succ ∧ G.toDigraph.Adj (w r.castSucc).1 (w r.succ).1) :
    Function.Injective w := by
  classical
  by_contra hinj
  have hex : ∃ d : ℕ, ∃ (a b : Fin (k + 1)), a < b ∧ b.1 - a.1 = d ∧ w a = w b := by
    simp only [Function.Injective, not_forall] at hinj; obtain ⟨x, y, hxy, hne⟩ := hinj
    rcases lt_trichotomy x y with hlt | rfl | hgt
    · exact ⟨y.1 - x.1, x, y, hlt, rfl, hxy⟩
    · exact absurd rfl hne
    · exact ⟨x.1 - y.1, y, x, hgt, rfl, hxy.symm⟩
  let d₀ := Nat.find hex; obtain ⟨a, b, hab, hd₀, hwab⟩ := Nat.find_spec hex
  have hd_ge2 : 2 ≤ d₀ := by
    by_contra hlt2; have hstep := (hw ⟨a.1, by omega⟩).1
    rw [show (⟨a.1, by omega⟩ : Fin k).castSucc = a by ext; rfl,
      show (⟨a.1, by omega⟩ : Fin k).succ = b by ext; simp; omega] at hstep; exact hstep hwab
  let γ : List ι := List.ofFn fun t : Fin (d₀ + 1) ↦ (w ⟨a.1 + t.1, by omega⟩).1
  have hγ_len : γ.length = d₀ + 1 := List.length_ofFn
  have hγ_chain : IsEdgeChain G.toDigraph.Adj γ := by
    rw [isEdgeChain_iff_getElem]; intro r hr; rw [hγ_len] at hr; simp only [γ, List.getElem_ofFn]
    have hstep := (hw ⟨a.1 + r, by omega⟩).2
    rwa [show (⟨a.1 + r, by omega⟩ : Fin k).castSucc = ⟨a.1 + r, by omega⟩ by ext; rfl,
      show (⟨a.1 + r, by omega⟩ : Fin k).succ = ⟨a.1 + (r + 1), by omega⟩ by ext; simp; omega]
      at hstep
  have hmin_diff : ∀ {t₁ t₂ : Fin (d₀ + 1)}, t₁ < t₂ → t₂.1 - t₁.1 < d₀ →
      w ⟨a.1 + t₁.1, by omega⟩ ≠ w ⟨a.1 + t₂.1, by omega⟩ := fun hlt hdiff heq ↦
    Nat.find_min hex hdiff ⟨⟨a.1 + _, by omega⟩, ⟨a.1 + _, by omega⟩,
      by simp only [Fin.lt_def]; omega, by simp; omega, heq⟩
  have hnodup_seg : ∀ (c : ℕ) (hc : c ≤ 1),
      (List.ofFn fun t : Fin d₀ ↦ (w ⟨a.1 + (t.1 + c), by omega⟩).1).Nodup := fun c hc ↦ by
    rw [List.nodup_ofFn]; intro t₁ t₂ heq; have hw_eq := Subtype.ext heq
    rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
    · exact absurd hw_eq (hmin_diff (t₁ := ⟨t₁.1 + c, by omega⟩) (t₂ := ⟨t₂.1 + c, by omega⟩)
        (by simp only [Fin.lt_def]; omega) (by simp; omega))
    · rfl
    · exact absurd hw_eq.symm (hmin_diff (t₁ := ⟨t₂.1 + c, by omega⟩)
        (t₂ := ⟨t₁.1 + c, by omega⟩) (by simp only [Fin.lt_def]; omega) (by simp; omega))
  have hγ_cyc : G.IsCycle γ := ⟨⟨by omega, hγ_chain,
    by rw [show γ.dropLast = List.ofFn fun t : Fin d₀ ↦ (w ⟨a.1 + (t.1 + 0), by omega⟩).1 from
        List.ext_getElem (by simp [hγ_len]) fun r _ _ ↦ by
          simp only [γ, List.getElem_dropLast, List.getElem_ofFn, add_zero]]
       exact hnodup_seg 0 (by omega),
    by rw [show γ.tail = List.ofFn fun t : Fin d₀ ↦ (w ⟨a.1 + (t.1 + 1), by omega⟩).1 from
        List.ext_getElem (by simp [hγ_len]) fun r _ _ ↦ by
          simp only [γ, List.getElem_tail, List.getElem_ofFn]]; exact hnodup_seg 1 (by omega)⟩,
    by rw [List.head_eq_getElem_zero, List.getLast_eq_getElem]; simp only [γ, List.getElem_ofFn]
       rw [show (⟨a.1 + 0, by omega⟩ : Fin (k + 1)) = a by ext; simp,
         show (⟨a.1 + (γ.length - 1), by omega⟩ : Fin (k + 1)) = b by ext; simp [hγ_len]; omega,
         hwab]⟩
  obtain ⟨v, hv_mem, hv_S⟩ := hS.2.1 γ hγ_cyc fun hloop ↦ by
    have := hloop.2; rw [pathLength, hγ_len] at this; omega
  rw [List.mem_ofFn] at hv_mem; obtain ⟨t, rfl⟩ := hv_mem; exact (w ⟨a.1 + t.1, by omega⟩).2 hv_S

private lemma step_prod_ne_zero {ι : Type*} [DecidableEq ι] {G : WeightedDigraph ι} {S : Set ι}
    {k : ℕ} (w : Fin (k + 1) → ↥Sᶜ)
    (hprod : (∏ r : Fin k, offDiagStepMatrix G S (w r.castSucc) (w r.succ)) ≠ 0) :
    ∀ r : Fin k, w r.castSucc ≠ w r.succ ∧
      G.toDigraph.Adj (w r.castSucc).1 (w r.succ).1 := fun r ↦ by
  have hr := Finset.prod_ne_zero_iff.mp hprod r (Finset.mem_univ r)
  simp only [offDiagStepMatrix, Matrix.of_apply, ne_eq, ite_eq_left_iff, not_forall] at hr
  exact ⟨hr.1, by_contra fun hnadj ↦ hr.2 (by simp [G.weight_eq_zero_of_not_adj hnadj])⟩

private lemma offDiagStepMatrix_pow_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : WeightedDigraph ι) (S : Set ι) [DecidablePred (· ∈ S)] (k : ℕ) (u v : ↥Sᶜ) :
    ((offDiagStepMatrix G S) ^ k) u v =
      ∑ w : Fin (k + 1) → ↥Sᶜ, if w 0 = u ∧ w (Fin.last k) = v then
        ∏ r : Fin k, offDiagStepMatrix G S (w r.castSucc) (w r.succ) else 0 := by
  induction k generalizing u v with
  | zero =>
    rw [pow_zero]; by_cases huv : u = v
    · subst huv; rw [Matrix.one_apply_eq, Finset.sum_eq_single (fun _ ↦ u)]
      · simp
      · intro w _ hw; simp [show w 0 ≠ u from fun h ↦ hw (funext fun r ↦ by fin_cases r; exact h)]
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    · rw [Matrix.one_apply_ne huv]; symm; exact Finset.sum_eq_zero fun w _ ↦
        ite_eq_right_iff.mpr fun h ↦ absurd (h.1.symm.trans h.2) huv
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]; simp_rw [ih, Finset.sum_mul]; rw [Finset.sum_comm]
    rw [show (∑ w : Fin (k + 2) → ↥Sᶜ, if w 0 = u ∧ w (Fin.last (k + 1)) = v then
          ∏ r : Fin (k + 1), offDiagStepMatrix G S (w r.castSucc) (w r.succ) else 0) =
        ∑ w' : Fin (k + 1) → ↥Sᶜ, ∑ z : ↥Sᶜ, if w' 0 = u ∧ z = v then
          (∏ r : Fin k, offDiagStepMatrix G S (w' r.castSucc) (w' r.succ)) *
            offDiagStepMatrix G S (w' (Fin.last k)) z else 0 by
      rw [← Finset.sum_product']
      exact Finset.sum_nbij' (fun w ↦ (Fin.init w, w (Fin.last (k + 1))))
        (fun p ↦ Fin.snoc p.1 p.2) (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_univ _)
        (fun w _ ↦ Fin.snoc_init_self w) (fun p _ ↦ Prod.ext
          (Fin.init_snoc (α := fun _ ↦ ↥Sᶜ) p.2 p.1)
          (Fin.snoc_last (α := fun _ ↦ ↥Sᶜ) p.2 p.1)) fun w _ ↦ by
        simp only [Fin.init_def, Fin.castSucc_zero, Fin.prod_univ_castSucc]; rfl]
    refine Finset.sum_congr rfl fun w' _ ↦ ?_
    rw [Finset.sum_eq_single (w' (Fin.last k)) (fun x _ hxb ↦ by simp [Ne.symm hxb])
      (fun hv ↦ absurd (Finset.mem_univ _) hv), Finset.sum_eq_single v
      (fun z _ hzb ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.2 hzb)
      (fun hv ↦ absurd (Finset.mem_univ _) hv)]; simp

/-- For any structural set `S`, `offDiagStepMatrix G S` is nilpotent of index `≤ |Sᶜ|`. -/
theorem offDiagStepMatrix_pow_card_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : WeightedDigraph ι} {S : Set ι} [DecidablePred (· ∈ S)] (hS : G.IsStructuralSet S) :
    (offDiagStepMatrix G S) ^ (Fintype.card ↥Sᶜ) = 0 := by
  ext u v; rw [offDiagStepMatrix_pow_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun w _ ↦ ?_; split_ifs with huv
  · by_contra hprod; have hle := Fintype.card_le_of_injective w
      (injective_of_walk_compl_of_isStructuralSet hS w (step_prod_ne_zero w hprod)); simp at hle
  · rfl

private def mkBranch {ι : Type*} {S : Set ι} (i j : ι) {k : ℕ} (w : Fin (k + 1) → ↥Sᶜ) :
    List ι := i :: (List.ofFn (fun r : Fin (k + 1) ↦ (w r).1) ++ [j])

private lemma mkBranch_getElem {ι : Type*} {S : Set ι} (i j : ι) {k : ℕ} (w : Fin (k + 1) → ↥Sᶜ)
    (t : ℕ) (ht : t < (mkBranch i j w).length) :
    (mkBranch i j w)[t] = if h0 : t = 0 then i
      else if hk : t ≤ k + 1 then (w ⟨t - 1, by simp [mkBranch] at ht; omega⟩).1 else j := by
  rcases t with _ | t'
  · rfl
  · simp only [mkBranch, List.getElem_cons_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      ↓reduceDIte, Nat.add_sub_cancel]
    by_cases htk : t' + 1 ≤ k + 1
    · simp only [htk, ↓reduceDIte]
      rw [List.getElem_append_left (by simp; omega), List.getElem_ofFn]
    · simp only [htk, ↓reduceDIte]; have ht'_eq : t' = k + 1 := by simp [mkBranch] at ht; omega
      subst ht'_eq; rw [List.getElem_append_right (by simp)]; simp

private lemma branchWeight_mkBranch {ι : Type*} {G : WeightedDigraph ι} {S : Set ι}
    (i j : ↥S) {k : ℕ} (w : Fin (k + 1) → ↥Sᶜ) :
    G.branchWeight (mkBranch i.1 j.1 w) =
      G.weight i.1 (w 0).1 * (∏ r : Fin k, (G.weight (w r.castSucc).1 (w r.succ).1 /
          (RatFunc.X - G.weight (w r.castSucc).1 (w r.castSucc).1))) *
        ((RatFunc.X - G.weight (w (Fin.last k)).1 (w (Fin.last k)).1)⁻¹ *
          G.weight (w (Fin.last k)).1 j.1) := by
  have hcons : ∀ (m : ℕ) (u : Fin (m + 1) → ↥Sᶜ),
      List.ofFn (fun r : Fin (m + 1) ↦ (u r).1) ++ [j.1] =
        (u 0).1 :: (List.ofFn (fun r : Fin m ↦ (u r.succ).1) ++ [j.1]) :=
    fun _ _ ↦ by rw [List.ofFn_succ]; rfl
  have haux : ∀ (m : ℕ) (u : Fin (m + 1) → ↥Sᶜ),
      G.branchWeightAux (List.ofFn (fun r : Fin (m + 1) ↦ (u r).1) ++ [j.1]) =
        (∏ r : Fin m, (G.weight (u r.castSucc).1 (u r.succ).1 /
          (RatFunc.X - G.weight (u r.castSucc).1 (u r.castSucc).1))) *
        ((RatFunc.X - G.weight (u (Fin.last m)).1 (u (Fin.last m)).1)⁻¹ *
          G.weight (u (Fin.last m)).1 j.1) := fun m ↦ by
    induction m with
    | zero => intro u; simp [WeightedDigraph.branchWeightAux, div_eq_mul_inv, mul_comm]
    | succ m ih =>
      intro u; rw [hcons (m + 1) u, hcons m (fun r ↦ u r.succ)]
      change (G.weight (u 0).1 (u 1).1 / _) * G.branchWeightAux _ = _
      rw [← hcons m (fun r ↦ u r.succ), ih (fun r ↦ u r.succ), Fin.prod_univ_succ, Fin.succ_last]
      simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.castSucc_succ]; ring
  rw [mkBranch, hcons k w]; change G.weight i.1 (w 0).1 * G.branchWeightAux _ = _
  rw [← hcons k w, haux k w, mul_assoc]

private lemma sum_walk_eq_sum_branches_length {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : WeightedDigraph ι} {S : Set ι} [DecidablePred (· ∈ S)] (hS : G.IsStructuralSet S)
    (i j : ↥S) (k : ℕ) :
    (∑ w : Fin (k + 1) → ↥Sᶜ, G.weight i.1 (w 0).1 *
        (∏ r : Fin k, offDiagStepMatrix G S (w r.castSucc) (w r.succ)) *
        ((RatFunc.X - G.weight (w (Fin.last k)).1 (w (Fin.last k)).1)⁻¹ *
          G.weight (w (Fin.last k)).1 j.1)) =
      ∑ β ∈ (G.branchesBetween S i.1 j.1).filter (fun β ↦ β.length = k + 3),
        G.branchWeight β := by
  classical
  let validW : Finset (Fin (k + 1) → ↥Sᶜ) := Finset.univ.filter fun w ↦
    Function.Injective w ∧ G.toDigraph.Adj i.1 (w 0).1 ∧
      (∀ r : Fin k, G.toDigraph.Adj (w r.castSucc).1 (w r.succ).1) ∧
      G.toDigraph.Adj (w (Fin.last k)).1 j.1
  rw [show (∑ w : Fin (k + 1) → ↥Sᶜ, G.weight i.1 (w 0).1 *
        (∏ r : Fin k, offDiagStepMatrix G S (w r.castSucc) (w r.succ)) *
        ((RatFunc.X - G.weight (w (Fin.last k)).1 (w (Fin.last k)).1)⁻¹ *
          G.weight (w (Fin.last k)).1 j.1)) =
      ∑ w ∈ validW, G.branchWeight (mkBranch i.1 j.1 w) by
    rw [← Finset.sum_filter_of_ne (p := fun w ↦ w ∈ validW)]
    · rw [show Finset.univ.filter (fun w ↦ w ∈ validW) = validW by ext w; simp [validW]]
      refine Finset.sum_congr rfl fun w hw ↦ ?_; simp only [validW, Finset.mem_filter] at hw
      rw [branchWeight_mkBranch]; congr 1; congr 1; refine Finset.prod_congr rfl fun r _ ↦ ?_
      simp [offDiagStepMatrix, hw.2.1.ne (Fin.castSucc_lt_succ.ne)]
    · intro w _ hne
      have hsteps := step_prod_ne_zero w (right_ne_zero_of_mul (left_ne_zero_of_mul hne))
      simp only [validW, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨injective_of_walk_compl_of_isStructuralSet hS w hsteps,
        by_contra fun hn ↦
          left_ne_zero_of_mul (left_ne_zero_of_mul hne) (G.weight_eq_zero_of_not_adj hn),
        fun r ↦ (hsteps r).2,
        by_contra fun hn ↦
          right_ne_zero_of_mul (right_ne_zero_of_mul hne) (G.weight_eq_zero_of_not_adj hn)⟩]
  refine Finset.sum_nbij (mkBranch i.1 j.1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro w hw; simp only [validW, Finset.mem_filter] at hw
    obtain ⟨_, hinj, hadj0, hadj_mid, hadj_last⟩ := hw
    rw [Finset.mem_filter, G.mem_branchesBetween_iff]
    refine ⟨⟨⟨⟨by simp [mkBranch], ?_, ?_, ?_⟩, fun v hv ↦ ?_⟩, List.cons_ne_nil _ _,
      by simp [mkBranch], by simp [mkBranch]⟩, by simp [mkBranch]⟩
    · rw [isEdgeChain_iff_getElem]; intro t ht
      rcases t with _ | t'
      · simp only [mkBranch_getElem, zero_add]; exact hadj0
      · by_cases htk : t' + 1 ≤ k
        · simp only [mkBranch_getElem, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
            show t' + 1 ≤ k + 1 by omega, show t' + 1 + 1 ≤ k + 1 by omega, Nat.add_sub_cancel]
          have hstep := hadj_mid ⟨t', by omega⟩
          rwa [show (⟨t', by omega⟩ : Fin k).castSucc = ⟨t', by omega⟩ by ext; rfl,
            show (⟨t', by omega⟩ : Fin k).succ = ⟨t' + 1, by omega⟩ by ext; simp] at hstep
        · rcases eq_or_lt_of_le (by simp [mkBranch] at ht; omega : t' ≤ k) with rfl | hlt
          · simp only [mkBranch_getElem, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
              le_refl, show ¬(t' + 1 + 1 ≤ t' + 1) by omega, Nat.add_sub_cancel]
            rwa [show (⟨t', by omega⟩ : Fin (t' + 1)) = Fin.last t' by ext; rfl]
          · omega
    · simp only [mkBranch, List.dropLast_cons_of_ne_nil (List.append_ne_nil_of_right_ne_nil _
        (List.cons_ne_nil _ _)), List.dropLast_concat, List.nodup_cons, List.nodup_ofFn]
      refine ⟨fun hmem ↦ ?_, Subtype.val_injective.comp hinj⟩
      rw [List.mem_ofFn] at hmem; obtain ⟨r, hr⟩ := hmem; exact (w r).2 (hr ▸ i.2)
    · simp only [mkBranch, List.tail_cons, List.nodup_append, List.nodup_ofFn]
      refine ⟨Subtype.val_injective.comp hinj, List.nodup_singleton _, fun x hx y hy hxy ↦ ?_⟩
      rw [List.mem_ofFn] at hx; rw [List.mem_singleton] at hy; obtain ⟨r, rfl⟩ := hx; subst hy
      exact (w r).2 (hxy ▸ j.2)
    · simp only [interiorVertices, mkBranch, List.tail_cons, List.dropLast_concat,
        List.mem_ofFn] at hv; obtain ⟨r, rfl⟩ := hv; exact (w r).2
  · intro w₁ _ w₂ _ heq
    have hdl_eq := congrArg (fun l : List ι ↦ l.tail.dropLast) heq
    simp only [mkBranch, List.tail_cons, List.dropLast_concat] at hdl_eq; ext r
    have hget_r := congrArg (fun l : List ι ↦ l[r.1]?) hdl_eq
    rw [List.getElem?_ofFn, List.getElem?_ofFn] at hget_r
    simp only [r.isLt, ↓reduceDIte, Option.some.injEq] at hget_r; exact hget_r
  · intro β hβ; rw [Finset.mem_coe, Finset.mem_filter, G.mem_branchesBetween_iff] at hβ
    obtain ⟨⟨⟨hpath, hint⟩, hne, hhead, hlast⟩, hlen⟩ := hβ
    let w : Fin (k + 1) → ↥Sᶜ := fun r ↦ ⟨β[r.1 + 1], by
      apply hint; rw [interiorVertices]
      have hidx : r.1 < β.tail.dropLast.length := by
        rw [List.length_dropLast, List.length_tail]; omega
      rw [← show β.tail.dropLast[r.1] = β[r.1 + 1] by rw [List.getElem_dropLast, List.getElem_tail]]
      exact List.getElem_mem hidx⟩
    have hmk : mkBranch i.1 j.1 w = β := by
      apply List.ext_getElem (by simp [mkBranch, hlen]) fun t ht1 _ ↦ ?_
      rcases t with _ | t'
      · rw [mkBranch_getElem]; simp [← hhead, List.head_eq_getElem_zero]
      · by_cases htk : t' + 1 ≤ k + 1
        · simp only [mkBranch_getElem, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
            htk, Nat.add_sub_cancel, w]
        · have htk2 : t' = k + 1 := by omega
          subst htk2; simp [mkBranch_getElem, ← hlast, List.getLast_eq_getElem, hlen]
    refine ⟨w, ?_, hmk⟩; simp only [Finset.mem_coe, validW, Finset.mem_filter]
    have hinj : Function.Injective w := fun r₁ r₂ heq ↦ Fin.ext <| by
      have hidx1 : r₁.1 < β.tail.length := by rw [List.length_tail]; omega
      have hidx2 : r₂.1 < β.tail.length := by rw [List.length_tail]; omega
      simpa using congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hpath.2.2.2)
        (a₁ := ⟨r₁.1, hidx1⟩) (a₂ := ⟨r₂.1, hidx2⟩)
        (by simpa [List.getElem_tail] using congrArg Subtype.val heq))
    have hchain_elem := (isEdgeChain_iff_getElem G.toDigraph.Adj β).mp hpath.2.1
    refine ⟨Finset.mem_univ w, hinj,
      by rw [← hhead, List.head_eq_getElem_zero]; exact hchain_elem 0 (by omega),
      fun r ↦ by simpa [w, add_assoc] using hchain_elem (r.1 + 1) (by omega),
      by rw [← hlast, List.getLast_eq_getElem]
         simpa [w, hlen] using hchain_elem (k + 1) (by omega)⟩

private lemma mul_offDiagStepMatrix_pow_mul_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : WeightedDigraph ι) (S : Set ι) [DecidablePred (· ∈ S)] (i j : ↥S) (k : ℕ) :
    ((G.weightedAdjMatrix.submatrix (Subtype.val : ↥S → ι) (Subtype.val : ↥Sᶜ → ι) *
      (offDiagStepMatrix G S) ^ k *
      ((Matrix.diagonal (fun u : ↥Sᶜ ↦ (RatFunc.X - G.weight u.1 u.1)⁻¹) :
          Matrix ↥Sᶜ ↥Sᶜ (RatFunc ℂ)) *
        G.weightedAdjMatrix.submatrix (Subtype.val : ↥Sᶜ → ι) (Subtype.val : ↥S → ι)) :
      Matrix ↥S ↥S (RatFunc ℂ))) i j =
      ∑ w : Fin (k + 1) → ↥Sᶜ, G.weight i.1 (w 0).1 *
        (∏ r : Fin k, offDiagStepMatrix G S (w r.castSucc) (w r.succ)) *
        ((RatFunc.X - G.weight (w (Fin.last k)).1 (w (Fin.last k)).1)⁻¹ *
          G.weight (w (Fin.last k)).1 j.1) := by
  have hL_pow : ∀ u : ↥Sᶜ,
      ((G.weightedAdjMatrix.submatrix (Subtype.val : ↥S → ι) (Subtype.val : ↥Sᶜ → ι)) *
        (offDiagStepMatrix G S) ^ k) i u =
      ∑ w : Fin (k + 1) → ↥Sᶜ, if w (Fin.last k) = u then
        G.weight i.1 (w 0).1 *
          (∏ r : Fin k, offDiagStepMatrix G S (w r.castSucc) (w r.succ)) else 0 := fun u ↦ by
    rw [Matrix.mul_apply]; simp_rw [offDiagStepMatrix_pow_apply G S k, Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [Finset.sum_eq_single (w 0) (fun a _ ha ↦ by simp [Ne.symm ha])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    by_cases hlast : w (Fin.last k) = u <;> simp [hlast]
  rw [Matrix.mul_apply]; simp_rw [hL_pow, Matrix.mul_apply, Matrix.diagonal_apply,
    Matrix.submatrix_apply, WeightedDigraph.weightedAdjMatrix_apply]
  simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [Finset.sum_eq_single (w (Fin.last k)) (fun u _ hu ↦ by simp [Ne.symm hu])
    (fun h ↦ absurd (Finset.mem_univ _) h), Finset.sum_eq_single (w (Fin.last k))
    (fun a _ ha ↦ by simp [Ne.symm ha]) (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp only [↓reduceIte, mul_assoc]

private lemma one_sub_mul_sum_range_pow {α : Type*} [Ring α] (T : α) (m : ℕ) :
    (1 - T) * (∑ k ∈ Finset.range m, T ^ k) = 1 - T ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ']; noncomm_ring

/-- **Graph-vs-matrix isospectral reduction equivalence (Bunimovich--Webb Theorem 2.1)**:
for any structural set `S`, `G.reducedAdjMatrix S = G.weightedAdjMatrix.properKernelReduction S`.
-/
theorem WeightedDigraph.reducedAdjMatrix_eq_properKernelReduction {ι : Type*} [Fintype ι]
    [DecidableEq ι] {G : WeightedDigraph ι} {S : Set ι} [DecidablePred (· ∈ S)]
    (hS : G.IsStructuralSet S) :
    G.reducedAdjMatrix S = G.weightedAdjMatrix.properKernelReduction S := by
  classical
  have hnil := offDiagStepMatrix_pow_card_eq_zero hS
  generalize hm_eq : Fintype.card ↥Sᶜ = m at hnil ⊢
  set M := G.weightedAdjMatrix
  set M_WW : Matrix ↥Sᶜ ↥Sᶜ (RatFunc ℂ) := M.submatrix Subtype.val Subtype.val
  set M_SW : Matrix ↥S ↥Sᶜ (RatFunc ℂ) := M.submatrix Subtype.val (Subtype.val : ↥Sᶜ → ι)
  set M_WS : Matrix ↥Sᶜ ↥S (RatFunc ℂ) := M.submatrix (Subtype.val : ↥Sᶜ → ι) Subtype.val
  set P₀ : Matrix ↥Sᶜ ↥Sᶜ (RatFunc ℂ) :=
    (RatFunc.X : RatFunc ℂ) • 1 - Matrix.diagonal fun u : ↥Sᶜ ↦ G.weight u.1 u.1
  set P₀_inv : Matrix ↥Sᶜ ↥Sᶜ (RatFunc ℂ) :=
    Matrix.diagonal fun u : ↥Sᶜ ↦ (RatFunc.X - G.weight u.1 u.1)⁻¹
  set T : Matrix ↥Sᶜ ↥Sᶜ (RatFunc ℂ) := offDiagStepMatrix G S
  set Q : Matrix ↥Sᶜ ↥Sᶜ (RatFunc ℂ) := ∑ k ∈ Finset.range m, T ^ k
  have hdiag_ne : ∀ u : ↥Sᶜ, RatFunc.X - G.weight u.1 u.1 ≠ 0 :=
    fun u ↦ sub_ne_zero.mpr (Ne.symm (hS.2.2 u.1 u.2))
  have hP₀_mul : P₀ * P₀_inv = 1 := by
    ext u v; by_cases huv : u = v
    · rw [huv]
      simp only [P₀, P₀_inv, Matrix.mul_diagonal, Matrix.sub_apply, Matrix.smul_apply,
        smul_eq_mul, Matrix.diagonal_apply_eq]
      rw [Matrix.one_apply_eq, mul_one, mul_inv_cancel₀ (hdiag_ne v)]
    · simp [P₀, P₀_inv, huv]
  have hfactor : (RatFunc.X : RatFunc ℂ) • 1 - M_WW = P₀ * (1 - T) := by
    ext u v; rw [Matrix.mul_apply]
    simp only [P₀, T, offDiagStepMatrix, M_WW, M, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.diagonal_apply, Matrix.of_apply, Matrix.submatrix_apply,
      WeightedDigraph.weightedAdjMatrix_apply]
    rw [Finset.sum_eq_single u (fun w _ hwu ↦ by simp [Ne.symm hwu])
      (fun hu ↦ absurd (Finset.mem_univ u) hu)]
    by_cases huv : u = v
    · rw [huv]; simp only [↓reduceIte, smul_eq_mul, sub_zero]
      rw [Matrix.one_apply_eq, mul_one, mul_one]
    · simp [huv, mul_div_cancel₀ _ (hdiag_ne u)]
  have hinv_eq : ((RatFunc.X : RatFunc ℂ) • 1 - M_WW)⁻¹ = Q * P₀_inv :=
    Matrix.inv_eq_right_inv <| by
      rw [hfactor, Matrix.mul_assoc, ← Matrix.mul_assoc (1 - T) Q P₀_inv, one_sub_mul_sum_range_pow,
        hnil, sub_zero, Matrix.one_mul, hP₀_mul]
  ext i j; rw [WeightedDigraph.reducedAdjMatrix_apply, Matrix.properKernelReduction_apply]
  change ∑ β ∈ G.branchesBetween S i.1 j.1, G.branchWeight β =
    M i.1 j.1 + (M_SW * ((RatFunc.X : RatFunc ℂ) • 1 - M_WW)⁻¹ * M_WS) i j
  rw [hinv_eq,
    show M_SW * (Q * P₀_inv) * M_WS = ∑ k ∈ Finset.range m, M_SW * T ^ k * (P₀_inv * M_WS) by
      simp only [Q, Finset.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc],
    Matrix.sum_apply]
  have hmat_sum : (∑ k ∈ Finset.range m, (M_SW * T ^ k * (P₀_inv * M_WS)) i j) =
      ∑ k ∈ Finset.range m, ∑ β ∈ (G.branchesBetween S i.1 j.1).filter (fun β ↦ β.length = k + 3),
        G.branchWeight β := Finset.sum_congr rfl fun k _ ↦ by
    dsimp only [M_SW, M_WS, M, T, P₀_inv]
    rw [mul_offDiagStepMatrix_pow_mul_apply G S i j k, sum_walk_eq_sum_branches_length hS i j k]
  have hbounds : ∀ β ∈ G.branchesBetween S i.1 j.1, β.length ∈ Finset.Icc 2 (m + 2) := fun β hβ ↦ by
    rw [G.mem_branchesBetween_iff] at hβ; obtain ⟨⟨hpath, hint⟩, _, _, _⟩ := hβ
    let sFin : Finset ↥Sᶜ := (interiorVertices β).toFinset.attach.map
      ⟨fun x : {x : ι // x ∈ (interiorVertices β).toFinset} ↦
        (⟨x.1, hint x.1 (List.mem_toFinset.mp x.2)⟩ : ↥Sᶜ),
       fun a b h ↦ Subtype.ext (congrArg (Subtype.val : ↥Sᶜ → ι) h)⟩
    have hlen_sub : (interiorVertices β).length ≤ m := by
      calc (interiorVertices β).length = (interiorVertices β).toFinset.card :=
            (List.toFinset_card_of_nodup (hpath.2.2.2.sublist β.tail.dropLast_sublist)).symm
        _ = sFin.card := by simp [sFin]
        _ ≤ m := hm_eq ▸ Finset.card_le_univ sFin
    simp only [interiorVertices, List.length_dropLast, List.length_tail] at hlen_sub
    exact Finset.mem_Icc.mpr ⟨hpath.1, by omega⟩
  rw [hmat_sum, ← Finset.sum_fiberwise_of_maps_to hbounds,
    show Finset.Icc 2 (m + 2) = insert 2 ((Finset.range m).image (· + 3)) by
      ext d; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_image, Finset.mem_range]
      refine ⟨fun ⟨h2, hm⟩ ↦ ?_, ?_⟩
      · rcases eq_or_lt_of_le h2 with rfl | h3
        · exact Or.inl rfl
        · exact Or.inr ⟨d - 3, by omega, by omega⟩
      · rintro (rfl | ⟨x, hx, rfl⟩) <;> omega,
    Finset.sum_insert (by simp), Finset.sum_image (fun _ _ _ _ h ↦ by omega)]
  congr 1
  have hfilt2 : (G.branchesBetween S i.1 j.1).filter (fun β ↦ β.length = 2) =
      if G.toDigraph.Adj i.1 j.1 then {[i.1, j.1]} else ∅ := by
    ext β; simp only [Finset.mem_filter, G.mem_branchesBetween_iff]
    by_cases hadj : G.toDigraph.Adj i.1 j.1
    · simp only [hadj, ↓reduceIte, Finset.mem_singleton]
      refine ⟨fun ⟨⟨⟨_, _⟩, _, hhead, hlast⟩, hlen2⟩ ↦ ?_, fun hβ ↦ ?_⟩
      · rcases β with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp at hlen2
        simp [show a = i.1 by simpa using hhead, show b = j.1 by simpa using hlast]
      · subst hβ
        exact ⟨⟨⟨⟨le_rfl, by simp [hadj], by simp, by simp⟩, by simp⟩, by simp, rfl, rfl⟩, rfl⟩
    · simp only [hadj, ↓reduceIte, Finset.notMem_empty, iff_false, not_and]
      rintro ⟨⟨hpath, _⟩, _, hhead, hlast⟩ hlen2
      rcases β with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp at hlen2
      have hchain := hpath.2.1
      simp only [isEdgeChain_cons_cons, isEdgeChain_singleton, and_true,
        show a = i.1 by simpa using hhead, show b = j.1 by simpa using hlast] at hchain
      exact hadj hchain
  rw [hfilt2]; split_ifs with hadj
  · simp [WeightedDigraph.branchWeight_two, M]
  · simp [M, G.weight_eq_zero_of_not_adj hadj]

/-- Concrete 3-vertex weighted directed graph `0 → 1 → 2` with a self-loop of weight `1/2` at
vertex `1` and unit weights on `(0, 1)` and `(1, 2)`. -/
noncomputable def finThreeWeightedDigraphWitness : WeightedDigraph (Fin 3) where
  toDigraph := ⟨fun i j ↦ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 1) ∨ (i = 1 ∧ j = 2)⟩
  weight i j := if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 1 then RatFunc.C (1 / 2 : ℂ)
    else if i = 1 ∧ j = 2 then 1 else 0
  weight_eq_zero_of_not_adj {i j} hnadj := by
    simp only [not_or] at hnadj; simp [hnadj.1, hnadj.2.1, hnadj.2.2]

/-- `{0, 2}` is a structural set of `finThreeWeightedDigraphWitness`. -/
theorem isStructuralSet_finThreeWeightedDigraphWitness :
    finThreeWeightedDigraphWitness.IsStructuralSet ({0, 2} : Set (Fin 3)) := by
  refine ⟨⟨0, by simp⟩, fun γ hcyc hnloop ↦ ?_, fun i hi ↦ ?_⟩
  · have hpath := hcyc.1
    have hlen_ge3 : 3 ≤ γ.length := by
      have := hpath.1; have hnl : γ.length - 1 ≠ 1 := fun h1 ↦ hnloop ⟨hcyc, h1⟩; omega
    rcases γ with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest'⟩⟩⟩ <;> simp at hlen_ge3
    have hchain := hpath.2.1
    simp only [isEdgeChain_cons_cons, finThreeWeightedDigraphWitness] at hchain
    obtain ⟨hab, hbc, _⟩ := hchain
    fin_cases a <;> fin_cases b <;> fin_cases c <;> simp at hab hbc
    · exact ⟨0, by simp, by simp⟩
    · exact ⟨0, by simp, by simp⟩
    · have hnodup := hpath.2.2.1
      simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _), List.nodup_cons,
        List.mem_cons] at hnodup; exact absurd (Or.inl True.intro) hnodup.1
    · exact ⟨2, by simp, by simp⟩
  · fin_cases i <;> simp at hi
    simp only [finThreeWeightedDigraphWitness, ne_eq]; intro hC
    have hdeg := congrArg RatFunc.intDegree hC; simp at hdeg

/-- Witness verification of Theorem 2.1 on `finThreeWeightedDigraphWitness`. -/
theorem reducedAdjMatrix_finThreeWeightedDigraphWitness_eq :
    let S : Set (Fin 3) := {0, 2}
    finThreeWeightedDigraphWitness.reducedAdjMatrix S =
      finThreeWeightedDigraphWitness.weightedAdjMatrix.properKernelReduction S ∧
      finThreeWeightedDigraphWitness.reducedAdjMatrix S ⟨0, by simp [S]⟩ ⟨2, by simp [S]⟩ =
        1 / (RatFunc.X - RatFunc.C (1 / 2 : ℂ)) := by
  intro S
  have hthm := WeightedDigraph.reducedAdjMatrix_eq_properKernelReduction
    isStructuralSet_finThreeWeightedDigraphWitness
  refine ⟨hthm, ?_⟩
  let w₁ : ↥Sᶜ := ⟨1, by simp [S]⟩
  have huniv : (Finset.univ : Finset ↥Sᶜ) = {w₁} := by
    ext ⟨w, hw⟩; fin_cases w <;> simp [S, w₁] at hw ⊢
  have hne : (RatFunc.X : RatFunc ℂ) - RatFunc.C (1 / 2 : ℂ) ≠ 0 :=
    sub_ne_zero.mpr fun h ↦ by have hd := congrArg RatFunc.intDegree h; simp at hd
  have hPinv : (((RatFunc.X : RatFunc ℂ) • 1 -
      finThreeWeightedDigraphWitness.weightedAdjMatrix.submatrix Subtype.val Subtype.val)⁻¹ :
        Matrix ↥Sᶜ ↥Sᶜ (RatFunc ℂ)) =
      Matrix.of fun _ _ ↦ (RatFunc.X - RatFunc.C (1 / 2 : ℂ))⁻¹ :=
    Matrix.inv_eq_right_inv <| by
      ext u v
      have hu : u = w₁ := Subtype.ext (by have := u.2; fin_cases u; simp [S, w₁] at this ⊢)
      have hv : v = w₁ := Subtype.ext (by have := v.2; fin_cases v; simp [S, w₁] at this ⊢)
      rw [hu, hv, Matrix.mul_apply, huniv, Finset.sum_singleton]
      have hentry : ((RatFunc.X : RatFunc ℂ) • 1 -
          finThreeWeightedDigraphWitness.weightedAdjMatrix.submatrix Subtype.val Subtype.val)
            w₁ w₁ = RatFunc.X - RatFunc.C (1 / 2 : ℂ) := by
        simp [finThreeWeightedDigraphWitness, w₁]
      rw [hentry, Matrix.of_apply, mul_inv_cancel₀ hne, Matrix.one_apply_eq]
  rw [hthm, Matrix.properKernelReduction_apply, hPinv, Matrix.mul_apply, huniv,
    Finset.sum_singleton, Matrix.mul_apply, huniv, Finset.sum_singleton]
  have h02 : finThreeWeightedDigraphWitness.weightedAdjMatrix (0 : Fin 3) (2 : Fin 3) = 0 := by
    simp [finThreeWeightedDigraphWitness]
  have h01 : finThreeWeightedDigraphWitness.weightedAdjMatrix.submatrix
      (Subtype.val : ↥S → Fin 3) (Subtype.val : ↥Sᶜ → Fin 3) ⟨0, by simp [S]⟩ w₁ = 1 := by
    simp [finThreeWeightedDigraphWitness, w₁]
  have h12 : finThreeWeightedDigraphWitness.weightedAdjMatrix.submatrix
      (Subtype.val : ↥Sᶜ → Fin 3) (Subtype.val : ↥S → Fin 3) w₁ ⟨2, by simp [S]⟩ = 1 := by
    simp [finThreeWeightedDigraphWitness, w₁]
  rw [h02, h01, h12, Matrix.of_apply, zero_add, one_mul, mul_one]; exact (one_div _).symm

end GraphMatrixEquivalence

/-! ### 3. Isospectral Matrix Reductions: Sign Convention, Spectrum, Eigenvectors, Transitivity -/

section MatrixReductionProperties

/-- Sign-convention identity `-(B - ζ • 1)⁻¹ = (ζ • 1 - B)⁻¹` for square matrices. -/
theorem neg_inv_sub_smul_one_eq_inv_smul_one_sub {R κ : Type*} [CommRing R] [Fintype κ]
    [DecidableEq κ] (B : Matrix κ κ R) (ζ : R) :
    -(B - ζ • (1 : Matrix κ κ R))⁻¹ = (ζ • (1 : Matrix κ κ R) - B)⁻¹ := by
  by_cases h : IsUnit (B - ζ • (1 : Matrix κ κ R)).det
  · symm; exact Matrix.inv_eq_right_inv
      (by rw [Matrix.mul_neg, ← Matrix.neg_mul, neg_sub, Matrix.mul_nonsing_inv _ h])
  · have h' : ¬ IsUnit (ζ • (1 : Matrix κ κ R) - B).det := by
      rw [← neg_sub B (ζ • 1), Matrix.det_neg]; exact fun hneg ↦ h (IsUnit.mul_iff.mp hneg).2
    rw [Matrix.nonsing_inv_apply_not_isUnit _ h, Matrix.nonsing_inv_apply_not_isUnit _ h', neg_zero]

/-- Invertibility equivalence `IsUnit (B - ζ • 1) ↔ IsUnit (ζ • 1 - B)`. -/
theorem isUnit_sub_smul_one_iff_isUnit_smul_one_sub {R κ : Type*} [CommRing R] [Fintype κ]
    [DecidableEq κ] (B : Matrix κ κ R) (ζ : R) :
    IsUnit (B - ζ • (1 : Matrix κ κ R)) ↔ IsUnit (ζ • (1 : Matrix κ κ R) - B) := by
  rw [← neg_sub (ζ • (1 : Matrix κ κ R)) B]; exact IsUnit.neg_iff (a := ζ • (1 : Matrix κ κ R) - B)

/-- Equivalence between `Matrix.isospectralReductionEval` and
`M_{SS} - M_{S Sᶜ} (M_{Sᶜ Sᶜ} - λ I)⁻¹ M_{Sᶜ S}`. -/
theorem isospectralReductionEval_eq_sub_inv_sub {R ι : Type*} [CommRing R] [Fintype ι]
    [DecidableEq ι] (M : Matrix ι ι R) (S : Set ι) [DecidablePred (· ∈ S)] (ζ : R) :
    M.isospectralReductionEval S ζ = M.submatrix Subtype.val Subtype.val -
      M.submatrix Subtype.val (Subtype.val : ↥Sᶜ → ι) *
        (M.submatrix (Subtype.val : ↥Sᶜ → ι) (Subtype.val : ↥Sᶜ → ι) - ζ • 1)⁻¹ *
        M.submatrix (Subtype.val : ↥Sᶜ → ι) Subtype.val := by
  rw [Matrix.isospectralReductionEval_def, ← neg_inv_sub_smul_one_eq_inv_smul_one_sub,
    Matrix.mul_neg, Matrix.neg_mul, ← sub_eq_add_neg]

/-- Characteristic polynomial factorization `charpoly A = charpoly A_{Sᶜ Sᶜ} * det (X I - R_S(A))`.
-/
theorem charpoly_factorization_isospectralReduction {K ι : Type*} [Field K] [Fintype ι]
    [DecidableEq ι] (A : Matrix ι ι K) (S : Set ι) [DecidablePred (· ∈ S)] :
    algebraMap (Polynomial K) (RatFunc K) A.charpoly =
      algebraMap (Polynomial K) (RatFunc K)
        (A.submatrix (Subtype.val : ↥Sᶜ → ι) (Subtype.val : ↥Sᶜ → ι)).charpoly *
      ((RatFunc.X : RatFunc K) • 1 - A.isospectralReduction S).det :=
  Matrix.charpoly_eq_mul_det_isospectralReduction A S

/-- **Spectrum preservation outside poles of `A_{Sᶜ Sᶜ}` (Bunimovich--Webb Corollary 2.1)**. -/
theorem mem_spectrum_iff_mem_spectrum_isospectralReductionEval {K ι : Type*} [Field K]
    [Fintype ι] [DecidableEq ι] (A : Matrix ι ι K) (S : Set ι) [DecidablePred (· ∈ S)] {ζ : K}
    (hWW : IsUnit (ζ • (1 : Matrix ↥Sᶜ ↥Sᶜ K) - A.submatrix Subtype.val Subtype.val)) :
    ζ ∈ spectrum K A ↔ ζ ∈ spectrum K (A.isospectralReductionEval S ζ) := by
  simp only [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero, not_not]
  rw [Matrix.det_smul_one_sub_eq_mul_det_isospectralReductionEval A S ζ hWW, mul_eq_zero]
  exact ⟨fun h ↦ h.resolve_left (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hWW)),
    Or.inr⟩

/-- **Eigenvector projection and reconstruction equivalence** when `IsUnit (ζ • 1 - A_{Sᶜ Sᶜ})`. -/
theorem eigenvector_iff_reduced_eigenvector {R ι : Type*} [CommRing R] [Fintype ι]
    [DecidableEq ι] (A : Matrix ι ι R) (S : Set ι) [DecidablePred (· ∈ S)] (z : ι → R) {ζ : R}
    (hWW : IsUnit (ζ • (1 : Matrix ↥Sᶜ ↥Sᶜ R) - A.submatrix Subtype.val Subtype.val)) :
    A *ᵥ z = ζ • z ↔
      A.isospectralReductionEval S ζ *ᵥ (z ∘ (Subtype.val : ↥S → ι)) =
        ζ • (z ∘ (Subtype.val : ↥S → ι)) ∧
      z ∘ (Subtype.val : ↥Sᶜ → ι) =
        (ζ • (1 : Matrix ↥Sᶜ ↥Sᶜ R) - A.submatrix Subtype.val Subtype.val)⁻¹ *ᵥ
          (A.submatrix (Subtype.val : ↥Sᶜ → ι) (Subtype.val : ↥S → ι) *ᵥ
            (z ∘ (Subtype.val : ↥S → ι))) :=
  Matrix.mulVec_eq_smul_iff_isospectralReductionEval_mulVec_eq S hWW

/-- **Unique eigenvector lift**: every eigenvector of `A.isospectralReductionEval S ζ` lifts
uniquely to an eigenvector of `A`. -/
theorem existsUnique_eigenvector_of_reduced {R ι : Type*} [CommRing R] [Fintype ι]
    [DecidableEq ι] (A : Matrix ι ι R) (S : Set ι) [DecidablePred (· ∈ S)] {ζ : R}
    (hWW : IsUnit (ζ • (1 : Matrix ↥Sᶜ ↥Sᶜ R) - A.submatrix Subtype.val Subtype.val))
    {x : ↥S → R} (hx : A.isospectralReductionEval S ζ *ᵥ x = ζ • x) :
    ∃! z : ι → R, z ∘ (Subtype.val : ↥S → ι) = x ∧ A *ᵥ z = ζ • z :=
  Matrix.existsUnique_mulVec_eq_smul_of_isospectralReductionEval_mulVec_eq S hWW hx

/-- **Sequential transitivity of rational isospectral reductions (Bunimovich--Webb Corollary 2.3)**
along nested subsets `U ⊆ S`. -/
theorem isospectralReduction_sequential_trans {K ι : Type*} [Field K] [Fintype ι]
    [DecidableEq ι] (A : Matrix ι ι K) {U S : Set ι} [DecidablePred (· ∈ S)]
    [DecidablePred (· ∈ U)] [DecidablePred (· ∈ (Subtype.val ⁻¹' U : Set ↥S))] (hUS : U ⊆ S) :
    ((A.isospectralReduction S).properKernelReduction (Subtype.val ⁻¹' U)).reindex
        (Matrix.nestedSubtypeEquiv hUS) (Matrix.nestedSubtypeEquiv hUS) =
      A.isospectralReduction U :=
  Matrix.isospectralReduction_trans A hUS

end MatrixReductionProperties

/-! ### 4. Algorithmic Scheme at `ζ = 1`, Single-Vertex Reduction, and Operation Counts -/

section AlgorithmicSchemeAndCost

/-- Equation (3): `A.isospectralReductionEval S 1 = A_{SS} - A_{S Sᶜ}(A_{Sᶜ Sᶜ} - I)⁻¹ A_{Sᶜ S}`. -/
theorem isospectralReductionEval_one_eq_sub_inv_sub {R ι : Type*} [CommRing R] [Fintype ι]
    [DecidableEq ι] (A : Matrix ι ι R) (S : Set ι) [DecidablePred (· ∈ S)] :
    A.isospectralReductionEval S 1 = A.submatrix Subtype.val Subtype.val -
      A.submatrix Subtype.val (Subtype.val : ↥Sᶜ → ι) *
        (A.submatrix (Subtype.val : ↥Sᶜ → ι) (Subtype.val : ↥Sᶜ → ι) - 1)⁻¹ *
        A.submatrix (Subtype.val : ↥Sᶜ → ι) Subtype.val := by
  simpa using isospectralReductionEval_eq_sub_inv_sub A S (1 : R)

/-- Equation (4): Exact reconstruction of `v_A` from `v_R` via `v_A|_S = v_R` and
`v_A|_{Sᶜ} = -(A_{Sᶜ Sᶜ} - I)⁻¹ A_{Sᶜ S} v_R`. -/
noncomputable def reconstructStationaryVec {R ι : Type*} [CommRing R] [Fintype ι]
    [DecidableEq ι] (A : Matrix ι ι R) (S : Set ι) [DecidablePred (· ∈ S)] (vR : ↥S → R) : ι → R :=
  fun i ↦ if hi : i ∈ S then vR ⟨i, hi⟩
    else (-((A.submatrix (Subtype.val : ↥Sᶜ → ι) (Subtype.val : ↥Sᶜ → ι) - 1)⁻¹ *ᵥ
      (A.submatrix (Subtype.val : ↥Sᶜ → ι) (Subtype.val : ↥S → ι) *ᵥ vR))) ⟨i, hi⟩

@[simp, grind =] theorem reconstructStationaryVec_apply_of_mem {R ι : Type*} [CommRing R]
    [Fintype ι] [DecidableEq ι] (A : Matrix ι ι R) (S : Set ι) [DecidablePred (· ∈ S)]
    (vR : ↥S → R) {i : ι} (hi : i ∈ S) :
    reconstructStationaryVec A S vR i = vR ⟨i, hi⟩ := by
  unfold reconstructStationaryVec; split_ifs; rfl

@[simp, grind =] theorem reconstructStationaryVec_apply_of_not_mem {R ι : Type*} [CommRing R]
    [Fintype ι] [DecidableEq ι] (A : Matrix ι ι R) (S : Set ι) [DecidablePred (· ∈ S)]
    (vR : ↥S → R) {i : ι} (hi : i ∉ S) : reconstructStationaryVec A S vR i =
      (-((A.submatrix (Subtype.val : ↥Sᶜ → ι) (Subtype.val : ↥Sᶜ → ι) - 1)⁻¹ *ᵥ
        (A.submatrix (Subtype.val : ↥Sᶜ → ι) (Subtype.val : ↥S → ι) *ᵥ vR))) ⟨i, hi⟩ := by
  unfold reconstructStationaryVec; split_ifs; rfl

@[simp] theorem reconstructStationaryVec_comp_val {R ι : Type*} [CommRing R] [Fintype ι]
    [DecidableEq ι] (A : Matrix ι ι R) (S : Set ι) [DecidablePred (· ∈ S)] (vR : ↥S → R) :
    reconstructStationaryVec A S vR ∘ (Subtype.val : ↥S → ι) = vR := by ext s; simp [s.2]

theorem reconstructStationaryVec_comp_compl {R ι : Type*} [CommRing R] [Fintype ι]
    [DecidableEq ι] (A : Matrix ι ι R) (S : Set ι) [DecidablePred (· ∈ S)] (vR : ↥S → R) :
    reconstructStationaryVec A S vR ∘ (Subtype.val : ↥Sᶜ → ι) =
      (1 - A.submatrix (Subtype.val : ↥Sᶜ → ι) (Subtype.val : ↥Sᶜ → ι))⁻¹ *ᵥ
        (A.submatrix (Subtype.val : ↥Sᶜ → ι) (Subtype.val : ↥S → ι) *ᵥ vR) := by
  ext w; simp only [Function.comp_apply, reconstructStationaryVec_apply_of_not_mem _ _ _ w.2]
  rw [← Matrix.neg_mulVec]; congr 1
  simpa using neg_inv_sub_smul_one_eq_inv_smul_one_sub
    (A.submatrix (Subtype.val : ↥Sᶜ → ι) (Subtype.val : ↥Sᶜ → ι)) (1 : R)

/-- Stationary vector projection and reconstruction characterization at `ζ = 1`. -/
theorem stationaryVec_iff_reduced_stationaryVec {R ι : Type*} [CommRing R] [Fintype ι]
    [DecidableEq ι] (A : Matrix ι ι R) (S : Set ι) [DecidablePred (· ∈ S)] (vA : ι → R)
    (hWW : IsUnit ((1 : Matrix ↥Sᶜ ↥Sᶜ R) - A.submatrix Subtype.val Subtype.val)) :
    A *ᵥ vA = vA ↔
      A.isospectralReductionEval S 1 *ᵥ (vA ∘ (Subtype.val : ↥S → ι)) =
        vA ∘ (Subtype.val : ↥S → ι) ∧
      vA = reconstructStationaryVec A S (vA ∘ (Subtype.val : ↥S → ι)) := by
  have heig := eigenvector_iff_reduced_eigenvector A S vA (by rw [one_smul]; exact hWW)
  simp only [one_smul] at heig; rw [heig]
  refine ⟨fun ⟨hS, hW⟩ ↦ ⟨hS, ?_⟩, fun ⟨hS, hrec⟩ ↦ ⟨hS, ?_⟩⟩
  · ext i; by_cases hi : i ∈ S
    · simp [hi]
    · have hcomp := congrFun
        (reconstructStationaryVec_comp_compl A S (vA ∘ (Subtype.val : ↥S → ι))) ⟨i, hi⟩
      simp only [Function.comp_apply] at hcomp; rw [hcomp, ← hW]; rfl
  · conv_lhs => rw [hrec]
    exact reconstructStationaryVec_comp_compl A S (vA ∘ (Subtype.val : ↥S → ι))

/-- Unique stationary vector lift from `A.isospectralReductionEval S 1` to `A`. -/
theorem existsUnique_stationaryVec_of_reduced {R ι : Type*} [CommRing R] [Fintype ι]
    [DecidableEq ι] (A : Matrix ι ι R) (S : Set ι) [DecidablePred (· ∈ S)]
    (hWW : IsUnit ((1 : Matrix ↥Sᶜ ↥Sᶜ R) - A.submatrix Subtype.val Subtype.val))
    {vR : ↥S → R} (hvR : A.isospectralReductionEval S 1 *ᵥ vR = vR) :
    ∃! vA : ι → R, vA ∘ (Subtype.val : ↥S → ι) = vR ∧ A *ᵥ vA = vA := by
  have h := existsUnique_eigenvector_of_reduced A S (by rw [one_smul]; exact hWW)
    (by rw [one_smul]; exact hvR)
  simp only [one_smul] at h; exact h

private lemma perronRoot_compl_lt_one_of_colStochastic {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A ∈ Matrix.colStochastic ℝ ι) (S : Set ι) [DecidablePred (· ∈ S)]
    (hWW : IsUnit ((1 : Matrix ↥Sᶜ ↥Sᶜ ℝ) - A.submatrix Subtype.val Subtype.val)) :
    (A.submatrix (Subtype.val : ↥Sᶜ → ι) Subtype.val).perronRoot < 1 := by
  set B : Matrix ↥Sᶜ ↥Sᶜ ℝ := A.submatrix Subtype.val Subtype.val
  have hB_nn : ∀ u v : ↥Sᶜ, 0 ≤ B u v := fun _ _ ↦ Matrix.nonneg_of_mem_colStochastic hA
  have hB_col : ∀ v : ↥Sᶜ, ∑ u : ↥Sᶜ, B u v ≤ 1 := fun v ↦
    (Finset.sum_map Finset.univ ⟨Subtype.val, Subtype.coe_injective⟩ (A · v.1)).symm.trans_le
      ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦
        Matrix.nonneg_of_mem_colStochastic hA).trans
        (Matrix.sum_col_of_mem_colStochastic hA v.1).le)
  cases isEmpty_or_nonempty ↥Sᶜ with
  | inl _ => rw [Matrix.perronRoot_eq_zero_of_isEmpty]; exact zero_lt_one
  | inr _ =>
    have hB_le : B.perronRoot ≤ 1 := by
      rw [← Matrix.perronRoot_transpose]; refine le_of_forall_gt_imp_ge_of_dense fun θ hθ ↦ ?_
      simpa using (Matrix.perronRoot_lt_of_pow_rowSum_lt (A := Bᵀ) (fun u v ↦ hB_nn v u) Nat.one_pos
        (M := θ) fun v ↦ by rw [pow_one]; exact (hB_col v).trans_lt hθ).le
    refine lt_of_le_of_ne hB_le fun heq ↦ ?_
    obtain ⟨r, hr, hρ, v, _, hv0, hBv⟩ := Matrix.exists_mulVec_eq_smul_of_nonneg hB_nn
    rw [show r = B.perronRoot by rw [Matrix.perronRoot_def, hρ, ENNReal.toReal_ofReal hr], heq,
      one_smul] at hBv
    exact hv0 <| by
      rw [← Matrix.one_mulVec v,
        ← Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hWW),
        ← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, hBv, sub_self,
        Matrix.mulVec_zero]

/-- **Preservation of column-stochasticity under reduction at `ζ = 1`** (Section 4.2). -/
theorem isospectralReductionEval_one_mem_colStochastic {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A ∈ Matrix.colStochastic ℝ ι) (S : Set ι) [DecidablePred (· ∈ S)]
    (hWW : IsUnit ((1 : Matrix ↥Sᶜ ↥Sᶜ ℝ) - A.submatrix Subtype.val Subtype.val)) :
    A.isospectralReductionEval S 1 ∈ Matrix.colStochastic ℝ ↥S := by
  set B : Matrix ↥Sᶜ ↥Sᶜ ℝ := A.submatrix Subtype.val Subtype.val
  have hinv_nn := Matrix.inv_one_sub_nonneg_of_perronRoot_lt_one
    (fun (_ _ : ↥Sᶜ) ↦ Matrix.nonneg_of_mem_colStochastic hA)
    (perronRoot_compl_lt_one_of_colStochastic hA S hWW)
  rw [Matrix.mem_colStochastic_iff_sum]; refine ⟨fun i j ↦ ?_, fun j ↦ ?_⟩
  · rw [Matrix.isospectralReductionEval_apply, one_smul]
    exact add_nonneg (Matrix.nonneg_of_mem_colStochastic hA) (Finset.sum_nonneg fun w _ ↦
      mul_nonneg (Finset.sum_nonneg fun u _ ↦
        mul_nonneg (Matrix.nonneg_of_mem_colStochastic hA) (hinv_nn u w))
        (Matrix.nonneg_of_mem_colStochastic hA))
  · let y : ↥Sᶜ → ℝ := ((1 : Matrix ↥Sᶜ ↥Sᶜ ℝ) - B)⁻¹ *ᵥ fun u : ↥Sᶜ ↦ A u.1 j.1
    have hy_eq : ((1 : Matrix ↥Sᶜ ↥Sᶜ ℝ) - B) *ᵥ y = fun u : ↥Sᶜ ↦ A u.1 j.1 := by
      dsimp only [y]; rw [Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hWW), Matrix.one_mulVec]
    have hcol_u : ∀ u : ↥Sᶜ, ∑ w : ↥Sᶜ, A w.1 u.1 = 1 - ∑ i : ↥S, A i.1 u.1 := fun u ↦ by
      have htot := Matrix.sum_col_of_mem_colStochastic hA u.1
      rw [← (Equiv.Set.sumCompl S).sum_comp] at htot
      simp only [Fintype.sum_sum_type, Equiv.Set.sumCompl_apply_inl,
        Equiv.Set.sumCompl_apply_inr] at htot; linarith
    simp_rw [show ∀ i : ↥S, A.isospectralReductionEval S 1 i j =
        A i.1 j.1 + ∑ u : ↥Sᶜ, A i.1 u.1 * y u from fun i ↦ by
      rw [Matrix.isospectralReductionEval_apply, one_smul]; congr 1
      simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.mulVec, dotProduct, y]
      simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]; rw [Finset.sum_comm]]
    rw [Finset.sum_add_distrib, show (∑ i : ↥S, ∑ u : ↥Sᶜ, A i.1 u.1 * y u) =
      ∑ u : ↥Sᶜ, (∑ i : ↥S, A i.1 u.1) * y u by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun u _ ↦ (Finset.sum_mul ..).symm]
    have h1 : (∑ u : ↥Sᶜ, y u) - ∑ u : ↥Sᶜ, ∑ w : ↥Sᶜ, A u.1 w.1 * y w =
        ∑ u : ↥Sᶜ, A u.1 j.1 := by
      have h1' : ∑ u : ↥Sᶜ, ((1 - B) *ᵥ y) u = ∑ u : ↥Sᶜ, A u.1 j.1 :=
        congrArg (Finset.sum Finset.univ) hy_eq
      rw [Matrix.sub_mulVec, Matrix.one_mulVec] at h1'
      simp only [Pi.sub_apply, Finset.sum_sub_distrib, B, Matrix.mulVec, dotProduct,
        Matrix.submatrix_apply] at h1'; exact h1'
    have hy_sum : ∑ u : ↥Sᶜ, (∑ i : ↥S, A i.1 u.1) * y u = ∑ w : ↥Sᶜ, A w.1 j.1 := by
      rw [← h1, Finset.sum_comm]; simp_rw [← Finset.sum_mul, hcol_u]; rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun u _ ↦ by ring
    rw [hy_sum]; have htot := Matrix.sum_col_of_mem_colStochastic hA j.1
    rw [← (Equiv.Set.sumCompl S).sum_comp] at htot; simpa [Fintype.sum_sum_type] using htot

/-- **Probability distribution preservation under stationary vector reconstruction** (Section 4.2).
-/
theorem isProbDist_reconstructStationaryVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A ∈ Matrix.colStochastic ℝ ι) (S : Set ι) [DecidablePred (· ∈ S)]
    (hWW : IsUnit ((1 : Matrix ↥Sᶜ ↥Sᶜ ℝ) - A.submatrix Subtype.val Subtype.val))
    {vR : ↥S → ℝ} (hvR_nn : ∀ s : ↥S, 0 ≤ vR s)
    (hsum : ∑ i : ι, reconstructStationaryVec A S vR i = 1) :
    ProbabilityTheory.IsProbDist (reconstructStationaryVec A S vR) := by
  refine ProbabilityTheory.isProbDist_iff.mpr ⟨fun i ↦ ?_, hsum⟩
  by_cases hi : i ∈ S
  · rw [reconstructStationaryVec_apply_of_mem _ _ _ hi]; exact hvR_nn ⟨i, hi⟩
  · have hcomp := congrFun (reconstructStationaryVec_comp_compl A S vR) ⟨i, hi⟩
    simp only [Function.comp_apply] at hcomp; rw [hcomp]
    have hinv_nn := Matrix.inv_one_sub_nonneg_of_perronRoot_lt_one
      (fun (_ _ : ↥Sᶜ) ↦ Matrix.nonneg_of_mem_colStochastic hA)
      (perronRoot_compl_lt_one_of_colStochastic hA S hWW)
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
    exact Finset.sum_nonneg fun u _ ↦ mul_nonneg (hinv_nn ⟨i, hi⟩ u)
      (Finset.sum_nonneg fun s _ ↦ mul_nonneg (Matrix.nonneg_of_mem_colStochastic hA) (hvR_nn s))

/-- **Single-vertex reduction formula at `ζ = 1`** (Section 4.2). -/
theorem isospectralReductionEval_compl_singleton_one_apply {K ι : Type*} [Field K] [Fintype ι]
    [DecidableEq ι] (A : Matrix ι ι K) (k : ι) (hk : A k k ≠ 1) (i j : ↥({k}ᶜ : Set ι)) :
    A.isospectralReductionEval ({k}ᶜ : Set ι) 1 i j =
      A i.1 j.1 + A i.1 k * A k j.1 / (1 - A k k) := by
  let k₀ : ↥({k}ᶜ : Set ι)ᶜ := ⟨k, by simp⟩
  have hk_univ : (Finset.univ : Finset ↥({k}ᶜ : Set ι)ᶜ) = {k₀} := by
    ext w; simp [show w = k₀ from Subtype.ext (by simpa using w.2)]
  have hPinv : (((1 : K) • 1 - A.submatrix (Subtype.val : ↥({k}ᶜ : Set ι)ᶜ → ι) Subtype.val)⁻¹ :
      Matrix ↥({k}ᶜ : Set ι)ᶜ ↥({k}ᶜ : Set ι)ᶜ K) = Matrix.of fun _ _ ↦ (1 - A k k)⁻¹ :=
    Matrix.inv_eq_right_inv <| by
      ext u v; rw [show u = k₀ from Subtype.ext (by simpa using u.2),
        show v = k₀ from Subtype.ext (by simpa using v.2), Matrix.mul_apply, hk_univ,
        Finset.sum_singleton]; simp [k₀, mul_inv_cancel₀ (sub_ne_zero.mpr hk.symm)]
  rw [Matrix.isospectralReductionEval_apply, hPinv, Matrix.mul_apply, hk_univ,
    Finset.sum_singleton, Matrix.mul_apply, hk_univ, Finset.sum_singleton]
  simp only [Matrix.submatrix_apply, Matrix.of_apply, k₀, div_eq_mul_inv, mul_assoc,
    mul_comm (A k j.1) (1 - A k k)⁻¹]

/-- Canonical subtype equivalence between eliminating `k₁` then `k₂` and `{k₁, k₂}ᶜ`. -/
def twoStepSingleVertexElimEquiv {ι : Type*} {k₁ k₂ : ι} (hk : k₁ ≠ k₂) :
    ↥({(⟨k₂, by simp [Ne.symm hk]⟩ : ↥({k₁}ᶜ : Set ι))}ᶜ : Set ↥({k₁}ᶜ : Set ι)) ≃
      ↥({k₁, k₂}ᶜ : Set ι) where
  toFun x := ⟨x.1.1, by
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨x.1.2, fun h2 ↦ x.2 (Subtype.ext h2)⟩⟩
  invFun y := ⟨⟨y.1, fun h1 ↦ y.2 (Or.inl (by simpa using h1))⟩,
    fun h2 ↦ y.2 (Or.inr (congrArg Subtype.val h2))⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Canonical subtype equivalence between eliminating `k₂` then `k₁` and `{k₁, k₂}ᶜ`. -/
def twoStepSingleVertexElimEquivSwap {ι : Type*} {k₁ k₂ : ι} (hk : k₁ ≠ k₂) :
    ↥({(⟨k₁, by simp [hk]⟩ : ↥({k₂}ᶜ : Set ι))}ᶜ : Set ↥({k₂}ᶜ : Set ι)) ≃
      ↥({k₁, k₂}ᶜ : Set ι) where
  toFun x := ⟨x.1.1, by
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨fun h1 ↦ x.2 (Subtype.ext h1), x.1.2⟩⟩
  invFun y := ⟨⟨y.1, fun h2 ↦ y.2 (Or.inr (by simpa using h2))⟩,
    fun h1 ↦ y.2 (Or.inl (congrArg Subtype.val h1))⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem twoStepSingleVertexElimEquiv_symm_coe {ι : Type*} {k₁ k₂ : ι} (hk : k₁ ≠ k₂)
    (y : ↥({k₁, k₂}ᶜ : Set ι)) : (((twoStepSingleVertexElimEquiv hk).symm y : _) : ι) = y.1 := rfl

@[simp] theorem twoStepSingleVertexElimEquivSwap_symm_coe {ι : Type*} {k₁ k₂ : ι} (hk : k₁ ≠ k₂)
    (y : ↥({k₁, k₂}ᶜ : Set ι)) :
    (((twoStepSingleVertexElimEquivSwap hk).symm y : _) : ι) = y.1 := rfl

/-- **Order-independence of sequential single-vertex reductions at `ζ = 1`** (Section 4.2). -/
theorem isospectralReductionEval_compl_singleton_comm {K ι : Type*} [Field K] [Fintype ι]
    [DecidableEq ι] (A : Matrix ι ι K) {k₁ k₂ : ι} (hk : k₁ ≠ k₂)
    (hk₁ : A k₁ k₁ ≠ 1) (hk₂ : A k₂ k₂ ≠ 1)
    (hdet : (1 - A k₁ k₁) * (1 - A k₂ k₂) - A k₁ k₂ * A k₂ k₁ ≠ 0) :
    let k₂' : ↥({k₁}ᶜ : Set ι) := ⟨k₂, by simp [Ne.symm hk]⟩
    let k₁' : ↥({k₂}ᶜ : Set ι) := ⟨k₁, by simp [hk]⟩
    ((A.isospectralReductionEval ({k₁}ᶜ : Set ι) 1).isospectralReductionEval
        ({k₂'}ᶜ : Set ↥({k₁}ᶜ : Set ι)) 1).reindex
        (twoStepSingleVertexElimEquiv hk) (twoStepSingleVertexElimEquiv hk) =
      ((A.isospectralReductionEval ({k₂}ᶜ : Set ι) 1).isospectralReductionEval
        ({k₁'}ᶜ : Set ↥({k₂}ᶜ : Set ι)) 1).reindex
        (twoStepSingleVertexElimEquivSwap hk) (twoStepSingleVertexElimEquivSwap hk) := by
  intro k₂' k₁'
  let R₁ := A.isospectralReductionEval ({k₁}ᶜ : Set ι) 1
  let R₂ := A.isospectralReductionEval ({k₂}ᶜ : Set ι) 1
  set Δ := (1 - A k₁ k₁) * (1 - A k₂ k₂) - A k₁ k₂ * A k₂ k₁ with hΔ_def
  have hd₁ : 1 - A k₁ k₁ ≠ 0 := sub_ne_zero.mpr hk₁.symm
  have hd₂ : 1 - A k₂ k₂ ≠ 0 := sub_ne_zero.mpr hk₂.symm
  have h1R₁ : 1 - R₁ k₂' k₂' = Δ / (1 - A k₁ k₁) := by
    dsimp only [R₁, k₂']
    rw [isospectralReductionEval_compl_singleton_one_apply A k₁ hk₁, hΔ_def]; field_simp [hd₁]; ring
  have h1R₂ : 1 - R₂ k₁' k₁' = Δ / (1 - A k₂ k₂) := by
    dsimp only [R₂, k₁']
    rw [isospectralReductionEval_compl_singleton_one_apply A k₂ hk₂, hΔ_def]; field_simp [hd₂]; ring
  have hR₁_diag : R₁ k₂' k₂' ≠ 1 :=
    fun h ↦ hdet ((div_eq_zero_iff.mp (by rw [← h1R₁, h, sub_self])).resolve_right hd₁)
  have hR₂_diag : R₂ k₁' k₁' ≠ 1 :=
    fun h ↦ hdet ((div_eq_zero_iff.mp (by rw [← h1R₂, h, sub_self])).resolve_right hd₂)
  ext i j
  rw [Matrix.reindex_apply, Matrix.submatrix_apply,
    isospectralReductionEval_compl_singleton_one_apply R₁ k₂' hR₁_diag,
    Matrix.reindex_apply, Matrix.submatrix_apply,
    isospectralReductionEval_compl_singleton_one_apply R₂ k₁' hR₂_diag, h1R₁, h1R₂]
  dsimp only [R₁, R₂, k₁', k₂']
  rw [isospectralReductionEval_compl_singleton_one_apply A k₁ hk₁,
    isospectralReductionEval_compl_singleton_one_apply A k₁ hk₁,
    isospectralReductionEval_compl_singleton_one_apply A k₁ hk₁,
    isospectralReductionEval_compl_singleton_one_apply A k₂ hk₂,
    isospectralReductionEval_compl_singleton_one_apply A k₂ hk₂,
    isospectralReductionEval_compl_singleton_one_apply A k₂ hk₂]
  simp only [twoStepSingleVertexElimEquiv_symm_coe, twoStepSingleVertexElimEquivSwap_symm_coe]
  field_simp [hd₁, hd₂, hdet]; rw [hΔ_def]; ring

/-- **One-step reduction operation count** (Section 4.2). -/
def oneStepReductionOps (n s : ℕ) : ℕ :=
  (n - s) ^ 3 + (n - s) ^ 2 * s + s ^ 2 * (n - s) + s ^ 2

/-- **Step-by-step single-node reduction operation count** (Section 4.2). -/
def stepByStepReductionOps (n s : ℕ) : ℕ :=
  ∑ j ∈ Finset.Icc (s + 1) n, ((j - 1) ^ 2 + (j - 1))

private lemma cubic_mono_nat {s n : ℕ} (hsn : s ≤ n) :
    (s + 1) * s * (s - 1) ≤ (n + 1) * n * (n - 1) := by
  rcases eq_or_lt_of_le hsn with rfl | hlt
  · exact le_rfl
  · exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) hsn) (by omega)

/-- **Exact closed-form identity in `ℕ`** (Section 4.2). -/
theorem three_mul_stepByStepReductionOps_nat {n s : ℕ} (hsn : s ≤ n) :
    3 * stepByStepReductionOps n s = (n + 1) * n * (n - 1) - (s + 1) * s * (s - 1) := by
  induction n, hsn using Nat.le_induction with
  | base => simp [stepByStepReductionOps]
  | succ m hm ih =>
    rw [stepByStepReductionOps,
      show Finset.Icc (s + 1) (m + 1) = insert (m + 1) (Finset.Icc (s + 1) m) by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp), mul_add]
    change 3 * (m ^ 2 + m) + 3 * stepByStepReductionOps m s = _; rw [ih]
    have hmono := cubic_mono_nat hm
    rw [show (m + 1 + 1) * (m + 1) * (m + 1 - 1) = (m + 1) * m * (m - 1) + 3 * (m ^ 2 + m) by
      cases m <;> simp; ring]; omega

/-- **Exact closed-form identity in `ℚ`** (Section 4.2). -/
theorem three_mul_stepByStepReductionOps_rat {n s : ℕ} (hsn : s ≤ n) :
    3 * (stepByStepReductionOps n s : ℚ) =
      ((n : ℚ) + 1) * n * (n - 1) - ((s : ℚ) + 1) * s * (s - 1) := by
  have hcast := congrArg (fun k : ℕ ↦ (k : ℚ)) (three_mul_stepByStepReductionOps_nat hsn)
  have hprod : ∀ k : ℕ, (((k + 1) * k * (k - 1) : ℕ) : ℚ) = ((k : ℚ) + 1) * k * (k - 1) :=
    fun k ↦ by cases k <;> simp
  rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (cubic_mono_nat hsn), hprod n, hprod s] at hcast
  exact hcast

/-- **Polynomial expansion in `(n - s)` and `s` over `ℚ`** (Section 4.2). -/
theorem three_mul_stepByStepReductionOps_rat_expanded {n s : ℕ} (hsn : s ≤ n) :
    3 * (stepByStepReductionOps n s : ℚ) =
      ((n : ℚ) - s) ^ 3 + 3 * ((n : ℚ) - s) ^ 2 * s + 3 * ((n : ℚ) - s) * s ^ 2 -
        ((n : ℚ) - s) := by rw [three_mul_stepByStepReductionOps_rat hsn]; ring

/-- **Step-by-step vs. one-step operation count comparison** (Section 4.2). -/
theorem stepByStepReductionOps_le_oneStepReductionOps {n s : ℕ} (hsn : s ≤ n) :
    stepByStepReductionOps n s ≤ oneStepReductionOps n s := by
  refine Nat.le_of_mul_le_mul_left (by exact_mod_cast (show
      (3 * (stepByStepReductionOps n s : ℚ)) ≤ 3 * (oneStepReductionOps n s : ℚ) by
    rw [three_mul_stepByStepReductionOps_rat_expanded hsn, oneStepReductionOps]
    push_cast [Nat.cast_sub hsn]
    have hns : (0 : ℚ) ≤ (n : ℚ) - s := sub_nonneg.mpr (Nat.cast_le.mpr hsn)
    have hsq_s : (0 : ℚ) ≤ (s : ℚ) ^ 2 := sq_nonneg _
    have hcube_ns : (0 : ℚ) ≤ ((n : ℚ) - s) ^ 3 := pow_nonneg hns 3
    linarith)) (by decide)

end AlgorithmicSchemeAndCost

end Papers.arxiv_2308_00063
