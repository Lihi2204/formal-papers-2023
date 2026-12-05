module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuliy Baryshnikov, Joseph Root, "A
   Topological Proof of The Gibbard-Satterthwaite Theorem", arXiv:2309.03123 (v1),
   https://arxiv.org/abs/2309.03123v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.CycleSpace
public import Mathlib.Topology.Category.TopCat.Sphere
public import Papers.arxiv_2309_03123.SubspaceArrangement
public import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient

import PaperLib.AlgebraicGeometry.NoriConnectivityLefschetz.OpenSubspaceAvoidance
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import TauCeti.AlgebraicTopology.Disk
import TauCeti.AlgebraicTopology.Singular.Contractible
import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
import TauCeti.AlgebraicTopology.Singular.Kunneth.Basic
import TauCeti.AlgebraicTopology.Singular.Sphere
import TauCeti.Analysis.Normed.Module.Ball.Homeomorph
import TauCeti.Topology.Homotopy.PuncturedStarConvex

/-!
# Cohomology of the Subspace Arrangement and Profile Nerve

This module formalizes Theorem 3 (`main.tex:234-278`) of Yuliy
Baryshnikov and Joseph Root, *A Topological Proof of the Gibbard-Satterthwaite Theorem*
(`arXiv:2309.03123v1`), under standard Lean axioms: monochromatic color graphs `Γ_k` and the
Euler / cyclomatic-number formula for `dim R^λ`, the bound `dim R^λ ≤ (N - 1) * (n - 1) - 1`
for non-constant colorings (`3 ≤ n`), the sphere-product homotopy equivalence on `V \ R'`, and
codimension avoidance yielding `H^k(|N_M|; ℤ) = 0` (`0 < k < n - 2`),
`H^{n-2}(|N_M|; ℤ) ≃ₗ[ℤ] (Fin N → ℤ)`, and the homology / Kronecker bridges on `N_𝒫` and `N_P`.

## Main declarations
- `Papers.arxiv_2309_03123.colorGraph`, `Papers.arxiv_2309_03123.singleColorSubspace`,
  `Papers.arxiv_2309_03123.finrank_singleColorSubspace`,
  `Papers.arxiv_2309_03123.arrangementSubspaceEquivPi`,
  `Papers.arxiv_2309_03123.finrank_arrangementSubspace_eq_sum_connectedComponents`,
  `Papers.arxiv_2309_03123.finrank_arrangementSubspace_add_choose_two`
- `Papers.arxiv_2309_03123.IsConstantColoring`, `Papers.arxiv_2309_03123.constEdgeColoring`,
  `Papers.arxiv_2309_03123.finrank_arrangementSubspace_constEdgeColoring`,
  `Papers.arxiv_2309_03123.finrank_arrangementSubspace_le_of_not_isConstantColoring`
- `Papers.arxiv_2309_03123.constantSubspaceUnion`,
  `Papers.arxiv_2309_03123.complConstantSubspaceHomotopyEquivSpherePi`,
  `Papers.arxiv_2309_03123.isZero_singularCohomology_manifoldNerve_of_lt`,
  `Papers.arxiv_2309_03123.singularCohomologyManifoldNerveEquiv`,
  `Papers.arxiv_2309_03123.singularHomologyManifoldNerveEquiv`,
  `Papers.arxiv_2309_03123.singularHomologyProfileNerveEquiv`,
  `Papers.arxiv_2309_03123.singularKronecker_profileNerve_bijective`,
  `Papers.arxiv_2309_03123.singularKronecker_prefNerve_bijective`

## Source correspondence
- `main.tex:239-256`: `colorGraph`, `singleColorSubspace`, `finrank_singleColorSubspace`,
  `arrangementSubspaceEquivPi`, `finrank_arrangementSubspace_eq_sum_connectedComponents`,
  `finrank_arrangementSubspace_add_choose_two`.
- `main.tex:257-260`: `IsConstantColoring`, `constEdgeColoring`,
  `mem_arrangementSubspace_constEdgeColoring_iff`,
  `finrank_arrangementSubspace_constEdgeColoring`,
  `finrank_arrangementSubspace_le_of_not_isConstantColoring`.
- `main.tex:234-236, 261-278`: `constantSubspaceUnion`,
  `compl_constantSubspaceUnion_eq`, `complConstantSubspaceHomotopyEquivSpherePi`,
  `isZero_singularCohomology_manifoldNerve_of_lt`, `singularCohomologyManifoldNerveEquiv`,
  `singularHomologyManifoldNerveEquiv`, `singularHomologyProfileNerveEquiv`,
  `singularKronecker_profileNerve_bijective`, `singularKronecker_prefNerve_bijective`.

## Formalization Notes
None.
-/

public section
noncomputable section

namespace Papers.arxiv_2309_03123

open AbstractSimplicialComplex AlgebraicTopology CategoryTheory Limits MonoidalCategory

/-! ### 1. Color Graphs and Dimension Formula (`main.tex:239-256`) -/

/-- Simple graph `Γ_k` on `Fin n` whose edges are the pairs colored `k` by `lam`. -/
def colorGraph {n N : ℕ} (lam : EdgeColoring n N) (k : Fin N) : SimpleGraph (Fin n) where
  Adj i j := ∃ p : OrderedPair n, lam p = k ∧
    ((p.1.1 = i ∧ p.1.2 = j) ∨ (p.1.1 = j ∧ p.1.2 = i))
  symm := ⟨fun _ _ ⟨p, hp, h⟩ ↦ ⟨p, hp, h.symm⟩⟩
  loopless := ⟨fun _ ⟨p, _, h⟩ ↦ h.elim (fun ⟨h1, h2⟩ ↦ (ne_of_lt p.2) (h1.trans h2.symm))
    (fun ⟨h1, h2⟩ ↦ (ne_of_lt p.2) (h1.trans h2.symm))⟩

theorem colorGraph_def {n N : ℕ} (lam : EdgeColoring n N) (k : Fin N) :
    (colorGraph lam k).Adj = fun i j ↦ ∃ p : OrderedPair n, lam p = k ∧
      ((p.1.1 = i ∧ p.1.2 = j) ∨ (p.1.1 = j ∧ p.1.2 = i)) := by rfl

@[simp] theorem colorGraph_adj_iff {n N : ℕ} {lam : EdgeColoring n N} {k : Fin N} {i j : Fin n} :
    (colorGraph lam k).Adj i j ↔ ∃ p : OrderedPair n, lam p = k ∧
      ((p.1.1 = i ∧ p.1.2 = j) ∨ (p.1.1 = j ∧ p.1.2 = i)) := by rfl

/-- Decidability of adjacency in `colorGraph lam k`, enabling finite edge-set operations. -/
instance instDecidableRelColorGraphAdj {n N : ℕ} (lam : EdgeColoring n N) (k : Fin N) :
    DecidableRel (colorGraph lam k).Adj :=
  fun i j ↦ decidable_of_iff _ (colorGraph_adj_iff (lam := lam) (k := k) (i := i) (j := j)).symm

/-- Subspace of `zeroSumSubspace n` consisting of vectors constant along every edge of `G`. -/
def singleColorSubspace {n : ℕ} (G : SimpleGraph (Fin n)) : Submodule ℝ (zeroSumSubspace n) where
  carrier := { x : zeroSumSubspace n | ∀ ⦃i j : Fin n⦄, G.Adj i j →
    (x : EuclideanSpace ℝ (Fin n)) i = (x : EuclideanSpace ℝ (Fin n)) j }
  zero_mem' _ _ _ := rfl
  add_mem' {x y} hx hy i j hij := by
    change (x : EuclideanSpace ℝ (Fin n)) i + (y : EuclideanSpace ℝ (Fin n)) i =
      (x : EuclideanSpace ℝ (Fin n)) j + (y : EuclideanSpace ℝ (Fin n)) j; rw [hx hij, hy hij]
  smul_mem' r {x} hx i j hij := by
    change r * (x : EuclideanSpace ℝ (Fin n)) i = r * (x : EuclideanSpace ℝ (Fin n)) j
    rw [hx hij]

theorem singleColorSubspace_def {n : ℕ} (G : SimpleGraph (Fin n)) :
    (singleColorSubspace G : Set (zeroSumSubspace n)) = { x : zeroSumSubspace n |
      ∀ ⦃i j : Fin n⦄, G.Adj i j →
        (x : EuclideanSpace ℝ (Fin n)) i = (x : EuclideanSpace ℝ (Fin n)) j } := by rfl

@[simp] theorem mem_singleColorSubspace_iff {n : ℕ} {G : SimpleGraph (Fin n)}
    {x : zeroSumSubspace n} : x ∈ singleColorSubspace G ↔ ∀ ⦃i j : Fin n⦄, G.Adj i j →
      (x : EuclideanSpace ℝ (Fin n)) i = (x : EuclideanSpace ℝ (Fin n)) j := by rfl

private lemma eq_of_reachable_of_adj_const {n : ℕ} {G : SimpleGraph (Fin n)}
    {v : EuclideanSpace ℝ (Fin n)} (hv : ∀ ⦃i j : Fin n⦄, G.Adj i j → v i = v j)
    {i j : Fin n} (h : G.Reachable i j) : v i = v j := by
  obtain ⟨w⟩ := h; induction w with | nil => rfl | cons hadj _ ih => exact (hv hadj).trans ih

private lemma zeroSum_eq_zero_of_const {n : ℕ} {w : zeroSumSubspace n} (i0 : Fin n)
    (hconst : ∀ i : Fin n,
      (w : EuclideanSpace ℝ (Fin n)) i = (w : EuclideanSpace ℝ (Fin n)) i0) : w = 0 := by
  have hn0 : n ≠ 0 := Nat.pos_iff_ne_zero.mp (lt_of_le_of_lt (Nat.zero_le _) i0.isLt)
  have hsum : ∑ _ : Fin n, (w : EuclideanSpace ℝ (Fin n)) i0 = 0 :=
    (Finset.sum_congr rfl fun i _ ↦ (hconst i).symm).trans (mem_zeroSumSubspace_iff.mp w.2)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_eq_zero,
    Nat.cast_eq_zero, hn0, false_or] at hsum
  ext i; exact (hconst i).trans hsum

/-- For `1 ≤ n`, `singleColorSubspace G` has real dimension equal to the number of connected
components of `G` minus `1`. -/
theorem finrank_singleColorSubspace {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n)) :
    Module.finrank ℝ (singleColorSubspace G) = Nat.card G.ConnectedComponent - 1 := by
  classical
  have : Fintype G.ConnectedComponent := Fintype.ofFinite G.ConnectedComponent
  let compSub : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
    { carrier := { v | ∀ ⦃i j : Fin n⦄, G.Adj i j → v i = v j }, zero_mem' := fun _ _ _ ↦ rfl
      add_mem' := fun {x y} hx hy i j hij ↦ by change x i + y i = x j + y j; rw [hx hij, hy hij]
      smul_mem' := fun r {x} hx i j hij ↦ by change r * x i = r * x j; rw [hx hij] }
  let compEquiv : compSub ≃ₗ[ℝ] (G.ConnectedComponent → ℝ) :=
    { toFun := fun v c ↦ Quot.liftOn c (fun i ↦ (v : EuclideanSpace ℝ (Fin n)) i)
        fun _ _ h ↦ eq_of_reachable_of_adj_const v.2 h
      map_add' := fun _ _ ↦ by ext c; exact c.ind fun _ ↦ rfl
      map_smul' := fun _ _ ↦ by ext c; exact c.ind fun _ ↦ rfl
      invFun := fun f ↦ ⟨WithLp.toLp 2 (fun i : Fin n ↦ f (G.connectedComponentMk i)),
        fun _ _ hij ↦ congrArg f (SimpleGraph.ConnectedComponent.eq.mpr hij.reachable)⟩
      left_inv := fun _ ↦ by ext; rfl, right_inv := fun _ ↦ by ext c; exact c.ind fun _ ↦ rfl }
  let sumMap : compSub →ₗ[ℝ] ℝ :=
    { toFun := fun v ↦ ∑ i : Fin n, (v : EuclideanSpace ℝ (Fin n)) i
      map_add' := fun x y ↦ by
        change (∑ i, ((x : EuclideanSpace ℝ (Fin n)) i + (y : EuclideanSpace ℝ (Fin n)) i)) = _
        rw [Finset.sum_add_distrib]
      map_smul' := fun r x ↦ by
        change (∑ i : Fin n, r * (x : EuclideanSpace ℝ (Fin n)) i) = _
        rw [← Finset.mul_sum, smul_eq_mul]; rfl }
  have hrng : LinearMap.range sumMap = ⊤ := LinearMap.range_eq_top.mpr fun r ↦ by
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    refine ⟨⟨WithLp.toLp 2 (fun _ : Fin n ↦ r / (n : ℝ)), fun _ _ _ ↦ rfl⟩, ?_⟩
    change ∑ _ : Fin n, (r / (n : ℝ)) = r; simp [mul_div_cancel₀ _ hn0]
  let kerEquiv : LinearMap.ker sumMap ≃ₗ[ℝ] singleColorSubspace G :=
    { toFun := fun v ↦ ⟨⟨v.1.1, mem_zeroSumSubspace_iff.mpr v.2⟩, v.1.2⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      invFun := fun w ↦ ⟨⟨w.1.1, w.2⟩, mem_zeroSumSubspace_iff.mp w.1.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hker := LinearMap.finrank_range_add_finrank_ker sumMap
  rw [hrng, finrank_top, Module.finrank_self, kerEquiv.finrank_eq, compEquiv.finrank_eq,
    Module.finrank_pi, Fintype.card_eq_nat_card] at hker; omega

/-- Linear equivalence decomposing `arrangementSubspace lam` as the product of
`singleColorSubspace (colorGraph lam k)` across colors `k : Fin N`. -/
def arrangementSubspaceEquivPi {n N : ℕ} (lam : EdgeColoring n N) :
    arrangementSubspace lam ≃ₗ[ℝ] ∀ k : Fin N, singleColorSubspace (colorGraph lam k) where
  toFun x k := ⟨x.1 k, fun _ _ hij ↦ by
    obtain ⟨p, rfl, hpair⟩ := colorGraph_adj_iff.mp hij
    exact hpair.elim (fun ⟨rfl, rfl⟩ ↦ (mem_arrangementSubspace_iff.mp x.2) p)
      (fun ⟨rfl, rfl⟩ ↦ ((mem_arrangementSubspace_iff.mp x.2) p).symm)⟩
  map_add' _ _ := rfl; map_smul' _ _ := rfl
  invFun f := ⟨fun k ↦ (f k).1, mem_arrangementSubspace_iff.mpr fun p ↦
    (f (lam p)).2 (colorGraph_adj_iff.mpr ⟨p, rfl, Or.inl ⟨rfl, rfl⟩⟩)⟩
  left_inv _ := rfl; right_inv _ := rfl

@[simp] theorem arrangementSubspaceEquivPi_apply_coe {n N : ℕ} (lam : EdgeColoring n N)
    (x : arrangementSubspace lam) (k : Fin N) : ((arrangementSubspaceEquivPi lam x k :
      singleColorSubspace (colorGraph lam k)) : zeroSumSubspace n) = x.1 k := by rfl

/-- For `1 ≤ n`, the dimension of `arrangementSubspace lam` equals the sum over `k : Fin N` of
the number of connected components of `colorGraph lam k` minus `1`. -/
theorem finrank_arrangementSubspace_eq_sum_connectedComponents {n N : ℕ} (hn : 1 ≤ n)
    (lam : EdgeColoring n N) : Module.finrank ℝ (arrangementSubspace lam) =
      ∑ k : Fin N, (Nat.card (colorGraph lam k).ConnectedComponent - 1) := by
  rw [(arrangementSubspaceEquivPi lam).finrank_eq, Module.finrank_pi_fintype]
  exact Finset.sum_congr rfl fun k _ ↦ finrank_singleColorSubspace hn (colorGraph lam k)

private lemma sum_card_edgeFinset_colorGraph {n N : ℕ} (lam : EdgeColoring n N) :
    ∑ k : Fin N, (colorGraph lam k).edgeFinset.card = n.choose 2 := by
  classical
  have hunion : (Finset.univ.biUnion fun k : Fin N ↦ (colorGraph lam k).edgeFinset) =
      (⊤ : SimpleGraph (Fin n)).edgeFinset := by
    ext e; refine Sym2.ind (fun i j ↦ ?_) e
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, SimpleGraph.mem_edgeFinset,
      SimpleGraph.mem_edgeSet, SimpleGraph.top_adj, colorGraph_adj_iff]
    refine ⟨fun ⟨_, p, _, h⟩ ↦ h.elim (fun ⟨h1, h2⟩ ↦ by rw [← h1, ← h2]; exact ne_of_lt p.2)
      (fun ⟨h1, h2⟩ ↦ by rw [← h1, ← h2]; exact ne_of_gt p.2), fun hij ↦ ?_⟩
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact ⟨lam ⟨(i, j), hlt⟩, ⟨(i, j), hlt⟩, rfl, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨lam ⟨(j, i), hgt⟩, ⟨(j, i), hgt⟩, rfl, Or.inr ⟨rfl, rfl⟩⟩
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin N)))
      fun k ↦ (colorGraph lam k).edgeFinset := fun k₁ _ k₂ _ hne ↦
    Finset.disjoint_left.mpr fun e he1 he2 ↦ by
      revert he1 he2; refine Sym2.ind (fun i j he1 he2 ↦ ?_) e
      obtain ⟨p₁, hp₁, h1⟩ := colorGraph_adj_iff.mp (SimpleGraph.mem_edgeFinset.mp he1)
      obtain ⟨p₂, hp₂, h2⟩ := colorGraph_adj_iff.mp (SimpleGraph.mem_edgeFinset.mp he2)
      have hs1 : s(p₁.1.1, p₁.1.2) = s(i, j) := h1.elim (fun ⟨a, b⟩ ↦ by rw [a, b])
        (fun ⟨a, b⟩ ↦ by rw [a, b]; exact Sym2.eq_swap)
      have hs2 : s(p₂.1.1, p₂.1.2) = s(i, j) := h2.elim (fun ⟨a, b⟩ ↦ by rw [a, b])
        (fun ⟨a, b⟩ ↦ by rw [a, b]; exact Sym2.eq_swap)
      rcases Sym2.eq_iff.mp (hs1.trans hs2.symm) with ⟨a, b⟩ | ⟨a, b⟩
      · exact hne (hp₁.symm.trans ((congrArg lam (Subtype.ext (Prod.ext a b))).trans hp₂))
      · exact absurd (lt_trans (a ▸ p₁.2) (b ▸ p₂.2)) (lt_irrefl _)
  rw [← Finset.card_biUnion hdisj, hunion, SimpleGraph.card_edgeFinset_top_eq_card_choose_two,
    Fintype.card_fin]

/-- For `1 ≤ n`, the Euler-characteristic / cyclomatic-number identity
`finrank (arrangementSubspace lam) + n.choose 2 = N * (n - 1) + ∑ k, cyclomaticNumber (Γ_k)`. -/
theorem finrank_arrangementSubspace_add_choose_two {n N : ℕ} (hn : 1 ≤ n)
    (lam : EdgeColoring n N) : Module.finrank ℝ (arrangementSubspace lam) + n.choose 2 =
      N * (n - 1) + ∑ k : Fin N, (colorGraph lam k).cyclomaticNumber := by
  have hper : ∀ k : Fin N, (colorGraph lam k).cyclomaticNumber + (n - 1) =
      (colorGraph lam k).edgeFinset.card + (Nat.card (colorGraph lam k).ConnectedComponent - 1) :=
    fun k ↦ by
      have hcyc := (colorGraph lam k).cyclomaticNumber_add_card_verts
      rw [Fintype.card_fin] at hcyc
      have : Nonempty (colorGraph lam k).ConnectedComponent :=
        ⟨(colorGraph lam k).connectedComponentMk ⟨0, hn⟩⟩
      have : 1 ≤ Nat.card (colorGraph lam k).ConnectedComponent := Nat.card_pos; omega
  have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin N))) rfl fun k _ ↦ hper k
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    Finset.sum_add_distrib, sum_card_edgeFinset_colorGraph,
    ← finrank_arrangementSubspace_eq_sum_connectedComponents hn lam] at hsum; omega

/-! ### 2. Constant Colorings and Strict Dimension Bound (`main.tex:257-260`) -/

/-- An edge coloring `lam` is constant if it assigns a single voter to every ordered pair. -/
def IsConstantColoring {n N : ℕ} (lam : EdgeColoring n N) : Prop :=
  ∃ k : Fin N, ∀ p : OrderedPair n, lam p = k

theorem isConstantColoring_def {n N : ℕ} (lam : EdgeColoring n N) :
    IsConstantColoring lam = ∃ k : Fin N, ∀ p : OrderedPair n, lam p = k := by rfl

@[simp] theorem isConstantColoring_iff {n N : ℕ} {lam : EdgeColoring n N} :
    IsConstantColoring lam ↔ ∃ k : Fin N, ∀ p : OrderedPair n, lam p = k := by rfl

/-- Constant edge coloring assigning voter `k` to every ordered pair of alternatives. -/
def constEdgeColoring {n N : ℕ} (k : Fin N) : EdgeColoring n N := fun _ ↦ k

theorem constEdgeColoring_def {n N : ℕ} (k : Fin N) :
    constEdgeColoring (n := n) k = fun _ ↦ k := by rfl

@[simp] theorem constEdgeColoring_apply {n N : ℕ} (k : Fin N) (p : OrderedPair n) :
    constEdgeColoring k p = k := by rfl

/-- Every `constEdgeColoring k` satisfies `IsConstantColoring`. -/
theorem isConstantColoring_constEdgeColoring {n N : ℕ} (k : Fin N) :
    IsConstantColoring (constEdgeColoring (n := n) k) := ⟨k, fun _ ↦ rfl⟩

/-- A zero-sum utility profile `x` lies in `arrangementSubspace (constEdgeColoring k)` if and
only if its `k`-th coordinate vector vanishes. -/
theorem mem_arrangementSubspace_constEdgeColoring_iff {n N : ℕ} {k : Fin N}
    {x : ArrangementSpace n N} :
    x ∈ arrangementSubspace (constEdgeColoring (n := n) k) ↔ x k = 0 := by
  rw [mem_arrangementSubspace_iff]; refine ⟨fun hx ↦ ?_, fun hxk _ ↦ by simp [hxk]⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Subtype.ext (Subsingleton.elim _ _)
  · refine zeroSum_eq_zero_of_const ⟨0, hn⟩ fun i ↦ ?_
    rcases eq_or_lt_of_le (Nat.zero_le (i : ℕ)) with hi0 | hpos
    · exact congrArg (x k : EuclideanSpace ℝ (Fin n)) (Fin.ext hi0.symm)
    · exact (hx ⟨(⟨0, hn⟩, i), hpos⟩).symm

/-- For every voter `k : Fin N`, the constant-coloring subspace
`arrangementSubspace (constEdgeColoring k)` has real dimension `(N - 1) * (n - 1)`. -/
@[simp] theorem finrank_arrangementSubspace_constEdgeColoring {n N : ℕ} (k : Fin N) :
    Module.finrank ℝ (arrangementSubspace (constEdgeColoring (n := n) k)) =
      (N - 1) * (n - 1) := by
  classical
  let e : arrangementSubspace (constEdgeColoring (n := n) k) ≃ₗ[ℝ]
      ({ j : Fin N // j ≠ k } → zeroSumSubspace n) :=
    { toFun := fun x j ↦ x.1 j.1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      invFun := fun f ↦ ⟨fun j ↦ if hj : j = k then 0 else f ⟨j, hj⟩,
        mem_arrangementSubspace_constEdgeColoring_iff.mpr (by simp)⟩
      left_inv := fun x ↦ by
        ext j i; by_cases hj : j = k
        · subst hj; simp [mem_arrangementSubspace_constEdgeColoring_iff.mp x.2]
        · simp [hj]
      right_inv := fun f ↦ by ext ⟨j, hj⟩ i; simp [hj] }
  have hcard : Fintype.card { j : Fin N // j ≠ k } = N - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  rw [e.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, hcard,
    smul_eq_mul, finrank_zeroSumSubspace]

private lemma codim_iInf_le_sum_codim {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] {α : Type*} (s : Finset α) (U : α → Submodule ℝ E) :
    Module.finrank ℝ E - Module.finrank ℝ (⨅ a ∈ s, U a : Submodule ℝ E) ≤
      ∑ a ∈ s, (Module.finrank ℝ E - Module.finrank ℝ (U a)) := by
  classical
  induction s using Finset.induction with
  | empty => rw [(by ext x; simp : (⨅ a ∈ (∅ : Finset α), U a : Submodule ℝ E) = ⊤), finrank_top,
      Nat.sub_self, Finset.sum_empty]
  | insert a t hat ih =>
    rw [(by ext x; simp [Submodule.mem_iInf] :
      (⨅ b ∈ insert a t, U b : Submodule ℝ E) = U a ⊓ (⨅ b ∈ t, U b)), Finset.sum_insert hat]
    have := Submodule.finrank_sup_add_finrank_inf_eq (U a) (⨅ b ∈ t, U b)
    have := Submodule.finrank_le (U a ⊔ (⨅ b ∈ t, U b) : Submodule ℝ E); omega

private lemma finrank_singleColorSubspace_le_sub_two {n : ℕ} (hn : 2 ≤ n)
    {G : SimpleGraph (Fin n)} {i j : Fin n} (hadj : G.Adj i j) :
    Module.finrank ℝ (singleColorSubspace G) ≤ n - 2 := by
  have hne : i ≠ j := G.ne_of_adj hadj
  let f : Fin n → ℝ := Pi.single i 1 - Pi.single j 1
  let w : zeroSumSubspace n := ⟨WithLp.toLp 2 f, mem_zeroSumSubspace_iff.mpr (by
    change ∑ k : Fin n, (Pi.single (M := fun _ ↦ ℝ) i 1 k -
      Pi.single (M := fun _ ↦ ℝ) j 1 k) = 0; simp [Finset.sum_sub_distrib])⟩
  have hw_ne_top : singleColorSubspace G ≠ ⊤ := fun htop ↦ by
    have heq : f i = f j := (htop ▸ Submodule.mem_top : w ∈ singleColorSubspace G) hadj
    simp only [f, Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne hne,
      Pi.single_eq_of_ne hne.symm] at heq; linarith
  have hlt := Submodule.finrank_lt hw_ne_top; rw [finrank_zeroSumSubspace] at hlt; omega

private lemma finrank_singleColorSubspace_eq_zero_of_forall_reachable {n : ℕ} (hn : 1 ≤ n)
    {G : SimpleGraph (Fin n)} (hreach : ∀ i : Fin n, G.Reachable ⟨0, hn⟩ i) :
    Module.finrank ℝ (singleColorSubspace G) = 0 :=
  have : Subsingleton (singleColorSubspace G) := ⟨fun x y ↦
    let h0 (z : singleColorSubspace G) : z = 0 := Subtype.ext (zeroSum_eq_zero_of_const ⟨0, hn⟩
      fun i ↦ (eq_of_reachable_of_adj_const z.2 (hreach i)).symm)
    (h0 x).trans (h0 y).symm⟩
  Module.finrank_zero_of_subsingleton

/-- For `3 ≤ n` and any non-constant edge coloring `lam`, the subspace `arrangementSubspace lam`
has real dimension at most `(N - 1) * (n - 1) - 1`. -/
theorem finrank_arrangementSubspace_le_of_not_isConstantColoring {n N : ℕ} (hn : 3 ≤ n)
    {lam : EdgeColoring n N} (hnc : ¬ IsConstantColoring lam) :
    Module.finrank ℝ (arrangementSubspace lam) ≤ (N - 1) * (n - 1) - 1 := by
  classical
  let i0 : Fin n := ⟨0, by omega⟩
  let p₀ : OrderedPair n := ⟨(i0, ⟨1, by omega⟩), by change 0 < 1; omega⟩
  let k₀ : Fin N := lam p₀
  obtain ⟨p₁, hp₁⟩ : ∃ p₁ : OrderedPair n, lam p₁ ≠ k₀ := by
    by_contra hall; push Not at hall; exact hnc ⟨k₀, hall⟩
  have hN2 : 2 ≤ N := by
    have := k₀.isLt; have := (lam p₁).isLt
    have : (lam p₁ : ℕ) ≠ (k₀ : ℕ) := fun h ↦ hp₁ (Fin.ext h); omega
  let W (k : Fin N) := singleColorSubspace (colorGraph lam k)
  let G₁ : SimpleGraph (Fin n) := colorGraph lam k₀
  let G₂ : SimpleGraph (Fin n) :=
    { Adj := fun i j ↦ ∃ k : Fin N, k ≠ k₀ ∧ (colorGraph lam k).Adj i j
      symm := ⟨fun _ _ ⟨k, hk, hadj⟩ ↦ ⟨k, hk, hadj.symm⟩⟩
      loopless := ⟨fun i ⟨k, _, hadj⟩ ↦ (colorGraph lam k).loopless.irrefl i hadj⟩ }
  have hcov : ∀ {i j : Fin n}, i ≠ j → G₁.Adj i j ∨ G₂.Adj i j := fun {i j} hij ↦ by
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · let p : OrderedPair n := ⟨(i, j), hlt⟩
      exact if hpk : lam p = k₀ then Or.inl (colorGraph_adj_iff.mpr ⟨p, hpk, Or.inl ⟨rfl, rfl⟩⟩)
        else Or.inr ⟨lam p, hpk, colorGraph_adj_iff.mpr ⟨p, rfl, Or.inl ⟨rfl, rfl⟩⟩⟩
    · let p : OrderedPair n := ⟨(j, i), hgt⟩
      exact if hpk : lam p = k₀ then Or.inl (colorGraph_adj_iff.mpr ⟨p, hpk, Or.inr ⟨rfl, rfl⟩⟩)
        else Or.inr ⟨lam p, hpk, colorGraph_adj_iff.mpr ⟨p, rfl, Or.inr ⟨rfl, rfl⟩⟩⟩
  have hdim₁_le : Module.finrank ℝ (W k₀) ≤ n - 2 := finrank_singleColorSubspace_le_sub_two
    (by omega) (colorGraph_adj_iff.mpr ⟨p₀, rfl, Or.inl ⟨rfl, rfl⟩⟩ : G₁.Adj i0 ⟨1, by omega⟩)
  have hdim₂_le : Module.finrank ℝ (singleColorSubspace G₂) ≤ n - 2 :=
    finrank_singleColorSubspace_le_sub_two (by omega)
      (⟨lam p₁, hp₁, colorGraph_adj_iff.mpr ⟨p₁, rfl, Or.inl ⟨rfl, rfl⟩⟩⟩ : G₂.Adj p₁.1.1 p₁.1.2)
  have hdichot : Module.finrank ℝ (W k₀) = 0 ∨ Module.finrank ℝ (singleColorSubspace G₂) = 0 := by
    by_cases hconn₁ : ∀ i : Fin n, G₁.Reachable i0 i
    · exact Or.inl (finrank_singleColorSubspace_eq_zero_of_forall_reachable (by omega) hconn₁)
    · push Not at hconn₁; obtain ⟨j₀, hj₀⟩ := hconn₁; apply Or.inr
      refine finrank_singleColorSubspace_eq_zero_of_forall_reachable (by omega) fun i ↦ ?_
      by_cases hri : G₁.Reachable i0 i
      · have hij₀ : i ≠ j₀ := fun hEq ↦ hj₀ (hEq ▸ hri)
        have hi0j₀ : i0 ≠ j₀ := fun hEq ↦ hj₀ (hEq ▸ SimpleGraph.Reachable.refl _)
        exact ((hcov hi0j₀).resolve_left fun ha ↦ hj₀ ha.reachable).reachable.trans
          (((hcov hij₀).resolve_left fun ha ↦ hj₀ (hri.trans ha.reachable)).symm.reachable)
      · have hi0i : i0 ≠ i := fun hEq ↦ hri (hEq ▸ SimpleGraph.Reachable.refl _)
        exact ((hcov hi0i).resolve_left fun ha ↦ hri ha.reachable).reachable
  have hiInf_eq : (⨅ k ∈ Finset.univ.erase k₀, W k) = singleColorSubspace G₂ := by
    ext x; simp only [W, Submodule.mem_iInf, Finset.mem_erase, Finset.mem_univ, and_true,
      mem_singleColorSubspace_iff]
    exact ⟨fun h i j ⟨k, hk, hadj⟩ ↦ h k hk hadj, fun h k hk i j hadj ↦ h ⟨k, hk, hadj⟩⟩
  have hcodim_rest : (n - 1) - Module.finrank ℝ (singleColorSubspace G₂) ≤
      ∑ k ∈ Finset.univ.erase k₀, ((n - 1) - Module.finrank ℝ (W k)) := by
    have h := codim_iInf_le_sum_codim (E := zeroSumSubspace n) (Finset.univ.erase k₀) W
    rwa [finrank_zeroSumSubspace, hiInf_eq] at h
  have hcodim_total : n ≤ ∑ k : Fin N, ((n - 1) - Module.finrank ℝ (W k)) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀)]; rcases hdichot with h0 | h0 <;> omega
  have hsum_split : (∑ k : Fin N, Module.finrank ℝ (W k)) +
      ∑ k : Fin N, ((n - 1) - Module.finrank ℝ (W k)) = N * (n - 1) := by
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun k _ ↦ (by
      have hle := Submodule.finrank_le (W k); rw [finrank_zeroSumSubspace] at hle; omega :
        Module.finrank ℝ (W k) + ((n - 1) - Module.finrank ℝ (W k)) = n - 1),
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hfinrank : Module.finrank ℝ (arrangementSubspace lam) = ∑ k, Module.finrank ℝ (W k) := by
    rw [(arrangementSubspaceEquivPi lam).finrank_eq, Module.finrank_pi_fintype]
  have hmul_id : N * (n - 1) = (N - 1) * (n - 1) + (n - 1) := by
    obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩; simp [Nat.add_mul]
  omega

/-! ### 3. Constant Arrangement `R'`, Sphere Product, and Theorem 3 (`main.tex:261-278`) -/

/-- Union `R'` of the maximal-dimension subspaces `arrangementSubspace (constEdgeColoring k)` over
all voters `k : Fin N`. -/
def constantSubspaceUnion (n N : ℕ) : Set (ArrangementSpace n N) :=
  ⋃ k : Fin N, (arrangementSubspace (constEdgeColoring (n := n) k) : Set (ArrangementSpace n N))

theorem constantSubspaceUnion_def (n N : ℕ) : constantSubspaceUnion n N =
    ⋃ k : Fin N, (arrangementSubspace (constEdgeColoring (n := n) k) : Set _) := by rfl

@[simp] theorem mem_constantSubspaceUnion_iff {n N : ℕ} {x : ArrangementSpace n N} :
    x ∈ constantSubspaceUnion n N ↔ ∃ k : Fin N, x k = 0 := by
  rw [constantSubspaceUnion_def, Set.mem_iUnion]
  simp only [SetLike.mem_coe, mem_arrangementSubspace_constEdgeColoring_iff]

/-- The complement of `constantSubspaceUnion n N` consists of profiles whose coordinate vector is
nonzero for every voter `k : Fin N`. -/
theorem compl_constantSubspaceUnion_eq (n N : ℕ) :
    (constantSubspaceUnion n N)ᶜ = { x : ArrangementSpace n N | ∀ k : Fin N, x k ≠ 0 } := by
  ext x; simp

/-- `(constantSubspaceUnion n N)ᶜ` is open in `ArrangementSpace n N`. -/
theorem isOpen_compl_constantSubspaceUnion (n N : ℕ) : IsOpen ((constantSubspaceUnion n N)ᶜ) := by
  rw [isOpen_compl_iff, constantSubspaceUnion_def]
  exact isClosed_iUnion_of_finite fun k ↦
    Submodule.isClosed_of_finiteDimensional (arrangementSubspace (constEdgeColoring k))

private def complConstantSubspaceHomeomorphPi (n N : ℕ) :
    ↥((constantSubspaceUnion n N)ᶜ) ≃ₜ
      (Fin N → ↥((Set.univ \ {(0 : zeroSumSubspace n)}) : Set (zeroSumSubspace n))) where
  toFun x k := ⟨x.1 k, Set.mem_univ _, fun h0 ↦ x.2 (mem_constantSubspaceUnion_iff.mpr ⟨k, h0⟩)⟩
  invFun f := ⟨fun k ↦ (f k).1, fun h ↦ let ⟨k, hk⟩ := mem_constantSubspaceUnion_iff.mp h
    (f k).2.2 hk⟩
  left_inv _ := rfl; right_inv _ := rfl
  continuous_toFun := continuous_pi fun k ↦
    Continuous.subtype_mk ((continuous_apply k).comp continuous_subtype_val) _
  continuous_invFun := Continuous.subtype_mk
    (continuous_pi fun k ↦ continuous_subtype_val.comp (continuous_apply k)) _

private lemma pi_homotopic {ι X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f g : C(X, Y)} (h : f.Homotopic g) :
    (⟨fun p i ↦ f (p i), continuous_pi fun i ↦ f.continuous.comp (continuous_apply i)⟩ :
      C(ι → X, ι → Y)).Homotopic
      ⟨fun p i ↦ g (p i), continuous_pi fun i ↦ g.continuous.comp (continuous_apply i)⟩ :=
  let ⟨H⟩ := h; ⟨{
    toFun := fun p i ↦ H (p.1, p.2 i)
    continuous_toFun := continuous_pi fun i ↦
      H.continuous.comp (continuous_fst.prodMk ((continuous_apply i).comp continuous_snd))
    map_zero_left := fun p ↦ funext fun i ↦ H.map_zero_left (p i)
    map_one_left := fun p ↦ funext fun i ↦ H.map_one_left (p i) }⟩

private def piHomotopyEquiv {ι X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : ContinuousMap.HomotopyEquiv X Y) : ContinuousMap.HomotopyEquiv (ι → X) (ι → Y) where
  toFun := ⟨fun f i ↦ e.toFun (f i),
    continuous_pi fun i ↦ e.toFun.continuous.comp (continuous_apply i)⟩
  invFun := ⟨fun g i ↦ e.invFun (g i),
    continuous_pi fun i ↦ e.invFun.continuous.comp (continuous_apply i)⟩
  left_inv := pi_homotopic e.left_inv; right_inv := pi_homotopic e.right_inv

/-- For `3 ≤ n`, radial retraction on each punctured `(n - 1)`-dimensional factor gives a homotopy
equivalence `(constantSubspaceUnion n N)ᶜ ≃ₕ (Fin N → TopCat.sphere.{0} (n - 2))`. -/
def complConstantSubspaceHomotopyEquivSpherePi {n : ℕ} (hn : 3 ≤ n) (N : ℕ) :
    ContinuousMap.HomotopyEquiv ↥((constantSubspaceUnion n N)ᶜ)
      (Fin N → TopCat.sphere.{0} (n - 2)) := by
  have hfinrank : Module.finrank ℝ (zeroSumSubspace n) =
      Module.finrank ℝ (EuclideanSpace ℝ (ULift.{0} (Fin ((n - 2) + 1)))) := by
    rw [finrank_zeroSumSubspace, TauCeti.finrank_euclideanSpace_ulift_fin]; omega
  let eRadial := ((convex_univ.starConvex (Set.mem_univ (0 : zeroSumSubspace n))
    ).sphereHomotopyEquiv zero_lt_one (Set.subset_univ _)).symm
  let eSphere := (TauCeti.sphereHomeomorphOfFinrankEq hfinrank).trans
    (TauCeti.diskBoundaryHomeomorph.{0} ((n - 2) + 1)).symm
  exact (complConstantSubspaceHomeomorphPi n N).toHomotopyEquiv.trans
    (piHomotopyEquiv (eRadial.trans eSphere.toHomotopyEquiv))

private def piFinSuccHomeomorph (m : ℕ) (Y : Type*) [TopologicalSpace Y] :
    (Fin (m + 1) → Y) ≃ₜ Y × (Fin m → Y) where
  toFun f := (f 0, fun i ↦ f i.succ); invFun p := Fin.cons p.1 p.2; left_inv := Fin.cons_self_tail
  right_inv := fun ⟨a, f⟩ ↦ Prod.ext rfl (funext fun i ↦ Fin.cons_succ (α := fun _ ↦ Y) a f i)
  continuous_toFun := (continuous_apply 0).prodMk (continuous_pi fun i ↦ continuous_apply i.succ)
  continuous_invFun := continuous_pi (Fin.cases continuous_fst
    fun i ↦ (continuous_apply i).comp continuous_snd)

private abbrev homZ (q : ℕ) (X : Type) [TopologicalSpace X] : ModuleCat.{0} ℤ :=
  ((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (ModuleCat.of ℤ ℤ)).obj (TopCat.of X)

private abbrev spherePiHomology (d N q : ℕ) : ModuleCat.{0} ℤ :=
  homZ q (Fin N → TopCat.sphere.{0} d)

private def spherePiStepHomologyEquiv (d m q : ℕ) :
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj
        (ModuleCat.of ℤ ℤ ⊗ ModuleCat.of ℤ ℤ)).obj
      (TopCat.sphere.{0} (d + 1) ⊗ TopCat.of (Fin m → TopCat.sphere.{0} (d + 1))) : Type) ≃ₗ[ℤ]
    (spherePiHomology (d + 1) (m + 1) q : Type) :=
  ((((singularHomologyFunctor (ModuleCat.{0} ℤ) q).mapIso (λ_ (𝟙_ (ModuleCat.{0} ℤ)))).app _ ≪≫
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (ModuleCat.of ℤ ℤ)).mapIso
      (TopCat.isoOfHomeo (piFinSuccHomeomorph m (TopCat.sphere.{0} (d + 1))).symm)
    ).toLinearEquiv)

private theorem free_and_finite_spherePiHomology (d N : ℕ) :
    (∀ q, Module.Free ℤ (spherePiHomology (d + 1) N q)) ∧
      (∀ q, Module.Finite ℤ (spherePiHomology (d + 1) N q)) := by
  induction N with
  | zero =>
    have : Unique (Fin 0 → TopCat.sphere.{0} (d + 1)) := Pi.uniqueOfIsEmpty _
    have : ContractibleSpace (TopCat.of (Fin 0 → TopCat.sphere.{0} (d + 1))) := inferInstance
    exact ⟨fun _ ↦ inferInstance, fun _ ↦ inferInstance⟩
  | succ m ih => obtain ⟨_, _⟩ := ih; exact ⟨fun q ↦ Module.Free.of_equiv
      (spherePiStepHomologyEquiv d m q), fun q ↦ Module.Finite.equiv
      (spherePiStepHomologyEquiv d m q)⟩

private theorem finrank_spherePiHomology_le (d N : ℕ) :
    ∀ q ≤ d + 1, Module.finrank ℤ (spherePiHomology (d + 1) N q) =
      if q = 0 then 1 else if q = d + 1 then N else 0 := by
  induction N with
  | zero =>
    intro q _; have : Unique (Fin 0 → TopCat.sphere.{0} (d + 1)) := Pi.uniqueOfIsEmpty _
    have : ContractibleSpace (TopCat.of (Fin 0 → TopCat.sphere.{0} (d + 1))) := inferInstance
    rw [ModuleCat.finrank_singularHomology_of_contractibleSpace, Module.finrank_self]
    split_ifs <;> rfl
  | succ m ih =>
    intro q hq; obtain ⟨_, _⟩ := free_and_finite_spherePiHomology d m
    rw [← (spherePiStepHomologyEquiv d m q).finrank_eq, TopCat.finrank_singularHomology_tensor]
    have hterm : ∀ x ∈ Finset.antidiagonal q,
        Module.finrank ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) x.1).obj
            (ModuleCat.of ℤ ℤ)).obj (TopCat.sphere.{0} (d + 1))) *
          Module.finrank ℤ (spherePiHomology (d + 1) m x.2) =
        (if x.1 = d + 1 then 1 else 0) * (if x.2 = 0 then 1 else 0) + (if x.1 = 0 then 1 else 0) *
          (if x.2 = 0 then 1 else if x.2 = d + 1 then m else 0) := fun x hx ↦ by
      have := Finset.mem_antidiagonal.mp hx
      rw [ModuleCat.finrank_singularHomology_sphere, Module.finrank_self, ih x.2 (by omega)]
      split_ifs <;> omega
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    have h1 : ∑ x ∈ Finset.antidiagonal q,
        (if x.1 = d + 1 then 1 else 0) * (if x.2 = 0 then 1 else 0) =
        if q = d + 1 then 1 else 0 := by
      refine (Finset.sum_eq_single (q, 0) (fun x hx hne ↦ ?_) (by simp)).trans (by simp)
      have := Finset.mem_antidiagonal.mp hx
      if hx2 : x.2 = 0 then exact absurd (Prod.ext (by omega) hx2) hne else simp [hx2]
    have h2 : ∑ x ∈ Finset.antidiagonal q,
        (if x.1 = 0 then 1 else 0) * (if x.2 = 0 then 1 else if x.2 = d + 1 then m else 0) =
        if q = 0 then 1 else if q = d + 1 then m else 0 := by
      refine (Finset.sum_eq_single (0, q) (fun x hx hne ↦ ?_) (by simp)).trans (by simp)
      have := Finset.mem_antidiagonal.mp hx
      if hx1 : x.1 = 0 then exact absurd (Prod.ext hx1 (by omega)) hne else simp [hx1]
    rw [h1, h2]; split_ifs <;> omega

private lemma arrangementSet_eq_sdiff_nonConstant (n N : ℕ) :
    arrangementSet n N = (constantSubspaceUnion n N)ᶜ \
      ⋃ lam : { l : EdgeColoring n N // ¬ IsConstantColoring l },
        (arrangementSubspace lam.1 : Set (ArrangementSpace n N)) := by
  ext x; rw [arrangementSet_eq_compl_iUnion, Set.mem_sdiff, Set.mem_compl_iff, Set.mem_iUnion,
    compl_constantSubspaceUnion_eq, Set.mem_ofPred_eq, Set.mem_iUnion]
  refine ⟨fun hx ↦ ⟨fun k hxk ↦ hx ⟨constEdgeColoring k,
    mem_arrangementSubspace_constEdgeColoring_iff.mpr hxk⟩, fun ⟨lam, hlam⟩ ↦ hx ⟨lam.1, hlam⟩⟩,
    fun ⟨hc, hnc⟩ ⟨lam, hlam⟩ ↦ ?_⟩
  by_cases hconst : IsConstantColoring lam
  · obtain ⟨k, hk⟩ := hconst; rw [(funext hk).trans (constEdgeColoring_def k).symm] at hlam
    exact hc k (mem_arrangementSubspace_constEdgeColoring_iff.mp hlam)
  · exact hnc ⟨⟨lam, hconst⟩, hlam⟩

private def singularHomologyArrangementSetIso {n N q : ℕ} (hn : 3 ≤ n) (hq : q ≤ n - 2) :
    homZ q ↥(arrangementSet n N) ≅ homZ q ↥((constantSubspaceUnion n N)ᶜ) := by
  let O : Set (ArrangementSpace n N) := (constantSubspaceUnion n N)ᶜ
  let Z : Set (ArrangementSpace n N) :=
    ⋃ lam : { l : EdgeColoring n N // ¬ IsConstantColoring l },
      (arrangementSubspace lam.1 : Set (ArrangementSpace n N))
  let F := (singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (ModuleCat.of ℤ ℤ)
  have hEq : arrangementSet n N = O \ Z := arrangementSet_eq_sdiff_nonConstant n N
  let eEq : TopCat.of ↥(arrangementSet n N) ≅ TopCat.of ↥(O \ Z) :=
    TopCat.isoOfHomeo (Homeomorph.setCongr hEq)
  by_cases hN : N ≤ 1
  · have hZ_empty : Z = ∅ := by
      ext x; simp only [Z, Set.mem_iUnion, Set.mem_empty_iff_false, iff_false, not_exists]
      rintro ⟨lam, hnc⟩ _
      let p₀ : OrderedPair n := ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by change 0 < 1; omega⟩
      have hN1 : N = 1 := by have := (lam p₀).isLt; omega
      subst hN1; exact hnc ⟨0, fun _ ↦ Subsingleton.elim _ _⟩
    have hOZ : O \ Z = O := by rw [hZ_empty, Set.sdiff_empty]
    let eOZ : TopCat.of ↥(O \ Z) ≅ TopCat.of ↥O := TopCat.isoOfHomeo (Homeomorph.setCongr hOZ)
    exact F.mapIso (eEq ≪≫ eOZ)
  · let m : ℕ := (N - 1) * (n - 1) - 1
    have hcov : AlgebraicGeometry.CoveredByDiff Z m :=
      AlgebraicGeometry.CoveredByDiff.iUnion fun lam ↦ by
        have hle := finrank_arrangementSubspace_le_of_not_isConstantColoring hn lam.2
        have himg := (AlgebraicGeometry.CoveredByDiff.of_finrank_le
          (Set.univ : Set ↥(arrangementSubspace lam.1)) hle).image_continuousLinearMap
          (arrangementSubspace lam.1).subtypeL
        have hset : (arrangementSubspace lam.1).subtypeL '' Set.univ =
            (arrangementSubspace lam.1 : Set (ArrangementSpace n N)) := by
          ext x; exact ⟨fun ⟨y, _, hy⟩ ↦ hy ▸ y.2, fun hx ↦ ⟨⟨x, hx⟩, Set.mem_univ _, rfl⟩⟩
        rwa [hset] at himg
    have hdim : m + q + 1 < Module.finrank ℝ (ArrangementSpace n N) := by
      rw [finrank_arrangementSpace]
      have : 1 ≤ (N - 1) * (n - 1) := Nat.mul_pos (by omega) (by omega)
      have : N * (n - 1) = (N - 1) * (n - 1) + (n - 1) := by
        obtain ⟨r, rfl⟩ : ∃ r, N = r + 1 := ⟨N - 1, by omega⟩; simp [Nat.add_mul]
      dsimp only [m]; omega
    let incl : TopCat.of ↥(O \ Z) ⟶ TopCat.of ↥O :=
      TopCat.ofHom ⟨Set.inclusion Set.sdiff_subset, continuous_inclusion Set.sdiff_subset⟩
    have : IsIso (F.map incl) :=
      AlgebraicGeometry.isIso_singularHomologyMap_inclusion_of_isOpen_of_coveredByDiff
        (isOpen_compl_constantSubspaceUnion n N) (hEq ▸ arrangementSet_isOpen n N) hcov hdim
    exact F.mapIso eEq ≪≫ asIso (F.map incl)

private def singularHomologyManifoldNerveIsoSpherePi {n N q : ℕ} (hn : 3 ≤ n) (hq : q ≤ n - 2) :
    homZ q (Realization (manifoldNerve n N)) ≅ spherePiHomology (n - 2) N q :=
  (manifoldNerveHomotopyEquiv n N).singularHomologyIso (ModuleCat.of ℤ ℤ) q ≪≫
    singularHomologyArrangementSetIso hn hq ≪≫
    (complConstantSubspaceHomotopyEquivSpherePi hn N).singularHomologyIso (ModuleCat.of ℤ ℤ) q

private lemma projective_singularHomology_manifoldNerve_of_le {n N q : ℕ} (hn : 3 ≤ n)
    (hq : q ≤ n - 2) : Projective (homZ q (Realization (manifoldNerve n N))) := by
  have hd : n - 2 = (n - 3) + 1 := by omega
  have : Module.Free ℤ (spherePiHomology (n - 2) N q) :=
    hd ▸ (free_and_finite_spherePiHomology (n - 3) N).1 q
  have : Module.Free ℤ (homZ q (Realization (manifoldNerve n N))) :=
    Module.Free.of_equiv (singularHomologyManifoldNerveIsoSpherePi hn hq).symm.toLinearEquiv
  exact ModuleCat.projective_of_free (Module.Free.chooseBasis ℤ _)

private lemma singularKronecker_int_bijective {X : TopCat.{0}} {q : ℕ}
    (h : ∀ j < q, Projective (((singularHomologyFunctor (ModuleCat.{0} ℤ) j).obj
      (ModuleCat.of ℤ ℤ)).obj X)) : Function.Bijective
      (X.singularKronecker (R := ModuleCat.of ℤ ℤ) (M := ModuleCat.of ℤ ℤ) ℤ q) := by
  have hbij := X.singularKronecker_bijective_of_projective_homology_lt
    (R := ModuleCat.of ℤ ℤ) (ModuleCat.of ℤ ℤ) q h
  have hlin : ∀ L₁ L₂ : Linear ℤ (ModuleCat.{0} ℤ), L₁ = L₂ := fun L₁ L₂ ↦ by
    cases L₁; cases L₂; congr; funext A B; exact Subsingleton.elim _ _
  convert hbij; all_goals exact hlin _ _

private def spherePiHomologyFinEquiv (d N q : ℕ) : (spherePiHomology (d + 1) N q : Type) ≃ₗ[ℤ]
    (Fin (Module.finrank ℤ (spherePiHomology (d + 1) N q)) → ℤ) :=
  have := (free_and_finite_spherePiHomology d N).1 q
  have := (free_and_finite_spherePiHomology d N).2 q
  (Module.finBasis ℤ (spherePiHomology (d + 1) N q)).equivFun

/-- For `3 ≤ n` and `0 < k < n - 2`, the integral singular cohomology group
`H^k(|manifoldNerve n N|; ℤ)` is zero. -/
theorem isZero_singularCohomology_manifoldNerve_of_lt {n N k : ℕ} (hn : 3 ≤ n) (hk0 : 0 < k)
    (hk : k < n - 2) : IsZero ((TopCat.of (Realization (manifoldNerve n N))).singularCohomology
      (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) k) := by
  have hd : n - 2 = (n - 3) + 1 := by omega
  have hrank0 : Module.finrank ℤ (spherePiHomology ((n - 3) + 1) N k) = 0 := by
    rw [finrank_spherePiHomology_le (n - 3) N k (by omega)]
    simp [show k ≠ 0 by omega, show k ≠ (n - 3) + 1 by omega]
  have : IsEmpty (Fin (Module.finrank ℤ (spherePiHomology ((n - 3) + 1) N k))) :=
    hrank0 ▸ inferInstance
  have : Subsingleton (spherePiHomology (n - 2) N k) :=
    hd ▸ (spherePiHomologyFinEquiv (n - 3) N k).toEquiv.subsingleton
  have hz_nerve : IsZero (homZ k (Realization (manifoldNerve n N))) :=
    (ModuleCat.isZero_of_subsingleton _).of_iso (singularHomologyManifoldNerveIsoSpherePi hn
      (by omega))
  have : Subsingleton (homZ k (Realization (manifoldNerve n N)) ⟶ ModuleCat.of ℤ ℤ) :=
    ⟨hz_nerve.eq_of_src⟩
  have hbij := (TopCat.of (Realization (manifoldNerve n N))
    ).singularKronecker_bijective_of_projective_homology_lt (R := ModuleCat.of ℤ ℤ)
    (ModuleCat.of ℤ ℤ) k fun _ _ ↦ projective_singularHomology_manifoldNerve_of_le hn (by omega)
  have : Subsingleton ((TopCat.of (Realization (manifoldNerve n N))).singularCohomology
      (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) k) := hbij.1.subsingleton
  exact ModuleCat.isZero_of_subsingleton _

/-- For `3 ≤ n`, the integral singular homology group `H_{n-2}(|manifoldNerve n N|; ℤ)` is
linearly equivalent over `ℤ` to `Fin N → ℤ`. -/
def singularHomologyManifoldNerveEquiv {n N : ℕ} (hn : 3 ≤ n) :
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) (n - 2)).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of (Realization (manifoldNerve n N))) : Type) ≃ₗ[ℤ] (Fin N → ℤ) := by
  have hd : n - 2 = (n - 3) + 1 := by omega
  have hrankN : Module.finrank ℤ (spherePiHomology ((n - 3) + 1) N (n - 2)) = N := by
    rw [finrank_spherePiHomology_le (n - 3) N (n - 2) (by omega)]; simp [hd]
  let isoHd : spherePiHomology (n - 2) N (n - 2) ≅ spherePiHomology ((n - 3) + 1) N (n - 2) :=
    eqToIso (by rw [← hd])
  exact (singularHomologyManifoldNerveIsoSpherePi hn le_rfl ≪≫ isoHd).toLinearEquiv.trans
    ((spherePiHomologyFinEquiv (n - 3) N (n - 2)).trans
      (LinearEquiv.funCongrLeft ℤ ℤ (finCongr hrankN.symm)))

/-- For `3 ≤ n`, the integral singular cohomology group `H^{n-2}(|manifoldNerve n N|; ℤ)` is
linearly equivalent over `ℤ` to `Fin N → ℤ`. -/
def singularCohomologyManifoldNerveEquiv {n N : ℕ} (hn : 3 ≤ n) :
    (TopCat.of (Realization (manifoldNerve n N))).singularCohomology
      (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) (n - 2) ≃ₗ[ℤ] (Fin N → ℤ) := by
  have hbij := (TopCat.of (Realization (manifoldNerve n N))
    ).singularKronecker_bijective_of_projective_homology_lt (R := ModuleCat.of ℤ ℤ)
    (ModuleCat.of ℤ ℤ) (n - 2) fun _ _ ↦
      projective_singularHomology_manifoldNerve_of_le hn (by omega)
  exact (LinearEquiv.ofBijective _ hbij).trans (ModuleCat.homLinearEquiv.trans
    ((singularHomologyManifoldNerveEquiv hn).arrowCongr (.refl ℤ ℤ) |>.trans
      (LinearEquiv.piRing ℤ ℤ (Fin N) ℤ)))

/-- For `3 ≤ n`, the integral singular homology group `H_{n-2}(|profileNerve n N|; ℤ)` is
linearly equivalent over `ℤ` to `Fin N → ℤ`. -/
def singularHomologyProfileNerveEquiv {n N : ℕ} (hn : 3 ≤ n) :
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) (n - 2)).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of (Realization (profileNerve n N))) : Type) ≃ₗ[ℤ] (Fin N → ℤ) :=
  (eqToIso (by rw [manifoldNerve_eq_profileNerve n N])).symm.toLinearEquiv.trans
    (singularHomologyManifoldNerveEquiv hn)

/-- For `3 ≤ n`, the Universal Coefficient Kronecker evaluation map on
`Realization (profileNerve n N)` is bijective in degree `n - 2`. -/
theorem singularKronecker_profileNerve_bijective {n N : ℕ} (hn : 3 ≤ n) : Function.Bijective
    ((TopCat.of (Realization (profileNerve n N))).singularKronecker
      (R := ModuleCat.of ℤ ℤ) (M := ModuleCat.of ℤ ℤ) ℤ (n - 2)) := by
  rw [← manifoldNerve_eq_profileNerve n N]
  exact singularKronecker_int_bijective fun _ _ ↦
    projective_singularHomology_manifoldNerve_of_le hn (by omega)

/-- For `3 ≤ n`, the Universal Coefficient Kronecker evaluation map on
`Realization (prefNerve n)` is bijective in degree `n - 2`. -/
theorem singularKronecker_prefNerve_bijective {n : ℕ} (hn : 3 ≤ n) : Function.Bijective
    ((TopCat.of (Realization (prefNerve n))).singularKronecker
      (R := ModuleCat.of ℤ ℤ) (M := ModuleCat.of ℤ ℤ) ℤ (n - 2)) := by
  let S₁ := (prefNerve n).toPreAbstractSimplicialComplex
  let S₂ := (profileNerve n 1).toPreAbstractSimplicialComplex
  let bwd : S₁.SimplicialMap S₂ :=
    { toFun := fun v ↦ (v.1, fun _ ↦ v.2)
      map_face' := fun J hJ ↦ by
        obtain ⟨hJne, P, hP⟩ := mem_prefNerve_iff.mp (mem_toPreAbstractSimplicialComplex.mp hJ)
        refine mem_toPreAbstractSimplicialComplex.mpr (mem_profileNerve_iff.mpr
          ⟨hJne.image _, fun _ ↦ P, Set.mem_iInter₂.mpr fun w hw ↦ ?_⟩)
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
        exact mem_profileCoverSet_iff.mpr fun _ ↦ Set.mem_iInter₂.mp hP v hv }
  let hhomeo := PreAbstractSimplicialComplex.SimplicialMap.realizationHomeomorph
    (profileProjSimplicialMap (n := n) (N := 1) 0) bwd
    (DFunLike.ext _ _ fun v ↦ by
      simp only [PreAbstractSimplicialComplex.SimplicialMap.comp_apply,
        PreAbstractSimplicialComplex.SimplicialMap.id_apply, profileProjSimplicialMap_apply, bwd]
      exact Prod.ext rfl (funext fun l ↦ by rw [Subsingleton.elim l 0]; rfl))
    (DFunLike.ext _ _ fun _ ↦ by simp [PreAbstractSimplicialComplex.SimplicialMap.comp_apply,
      PreAbstractSimplicialComplex.SimplicialMap.id_apply, profileProjSimplicialMap_apply, bwd])
  refine singularKronecker_int_bijective fun j _ ↦ Projective.of_iso
    (hhomeo.toHomotopyEquiv.singularHomologyIso (ModuleCat.of ℤ ℤ) j) ?_
  rw [← manifoldNerve_eq_profileNerve n 1]
  exact projective_singularHomology_manifoldNerve_of_le hn (by omega)

end Papers.arxiv_2309_03123
