module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henry Fleischmann, Guillermo A. Gamboa Q.,
   Karthik C. S., Josef Matějka, Jakub Petr, "On Steiner Trees of the Regular Simplex",
   arXiv:2312.01252, https://arxiv.org/abs/2312.01252. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.Promise.Reduction
public import CslibFrontier.Computability.Complexity.Problems.VertexCover
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import PaperLib.Computability.Complexity.TriangleFreeCover
public import Papers.arxiv_2312_01252.Defs

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Analysis.Convex.Combination

/-!
# Appendix A: Conditional Inapproximability of the Euclidean Steiner Tree Problem

This module formalizes Appendix A (`arxiv.tex:832-889`) of Fleischmann, Gamboa, Karthik C. S.,
Matějka, and Petr, *On Steiner Trees of the Regular Simplex* (`arXiv:2312.01252`), proved under
standard Lean axioms:

1. **Turing-encoded high-dimensional Euclidean Steiner tree gap problem**:
   discrete radical-scaled terminal instances `EuclideanSteinerInstance`, injection
   `encEuclideanSteinerInstance : EuclideanSteinerInstance ↪ List Bool`, Euclidean point decoding
   `EuclideanSteinerInstance.toTerminals`, and the constant-factor promise minimization problem
   `GapEuclideanSteinerTree s β` (`infSteinerCost ≤ s * m` versus
   `infSteinerCost ≥ (1 + β) * s * m`).
2. **Claims A.1 and A.2 and regular unit simplicial complex structure of `f(G)`**:
   * **Claim A.1 (`arxiv.tex:869-874`)**: vertex-disjoint edges map to
     points at distance `√2 ≠ 1` and cannot lie in a common unit regular simplex
     (`claim_A_1_disjoint_edges_not_same_unitSimplex`);
   * **Claim A.2 (`arxiv.tex:875-882`)**: in a triangle-free graph,
     any nonempty set of edges with empty common intersection cannot map into a single unit regular
     simplex (`claim_A_2_empty_inter_not_same_unitSimplex`);
   * **Geometric simplicial complex & partition-cover duality**: for every finite triangle-free
     graph `G`, `unitGraphEdgeTerminals G` satisfies `IsRegularUnitSimplicialComplex` and its
     `simplexPartitionNumber` is bounded above by every vertex cover size and below by the minimum
     vertex cover size of `G`.
3. **Theorem A.2 (`arxiv.tex:846-848, 888`)**:
   `GraphEdgeSimplicialComplexSteinerTreesConjecture` (and the single-parameter gap property
   `GraphEdgeSteinerGapProperty`) implies that there exist constants `s > 0` and `β > 0`
   (achieving constant approximation gap ratio `1 + β > 1`) for which
   `GapEuclideanSteinerTree s β` is `PromiseProblem.NPHard` under `encEuclideanSteinerInstance`
   (`thm_A_2_apx_hardness_of_graphEdge_gap`, `thm_A_2_apx_hardness_of_graphEdge_conjecture`, with
   `thm_A_2_apx_hardness_of_simplicial_conjecture` as a corollary), wired end-to-end to
   `PaperLib.Complexity.exists_npHard_gapTriangleFreeEdgeVertexCover`.
-/

public section

open scoped EuclideanGeometry RealInnerProductSpace

noncomputable section

namespace Papers.arxiv_2312_01252

open PaperLib PaperLib.EuclideanGeometry PaperLib.Complexity
open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### 1. Turing-Encoded Euclidean Steiner Tree Instances and Promise Gap Problem -/

/-- Discrete Turing-encodable terminal configuration in `ℝ^dim`: each vector `v ∈ terminals`
represents `(1 / √(max 1 scaleSq)) • (v_0, …, v_{dim - 1}) ∈ EuclideanSpace ℝ (Fin dim)`. -/
structure EuclideanSteinerInstance where
  /-- Ambient Euclidean dimension `d`. -/
  dim : ℕ
  /-- Squared denominator scale factor `scaleSq` (e.g. `2` for `1 / √2`). -/
  scaleSq : ℕ
  /-- List of integer coordinate vectors in `ℕ^dim`. -/
  terminals : List (List ℕ)
  deriving DecidableEq

/-- Canonical tuple projection of `EuclideanSteinerInstance`. -/
def EuclideanSteinerInstance.toTuple (I : EuclideanSteinerInstance) :
    ℕ × (ℕ × List (List ℕ)) :=
  (I.dim, (I.scaleSq, I.terminals))

/-- `EuclideanSteinerInstance.toTuple` is injective. -/
theorem EuclideanSteinerInstance.toTuple_injective :
    Function.Injective EuclideanSteinerInstance.toTuple := by
  rintro ⟨d₁, s₁, t₁⟩ ⟨d₂, s₂, t₂⟩ h
  simp only [toTuple, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  rfl

/-- Bit-string encoding `EuclideanSteinerInstance ↪ List Bool` for MultiTape Turing machines. -/
def encEuclideanSteinerInstance : EuclideanSteinerInstance ↪ List Bool :=
  (⟨EuclideanSteinerInstance.toTuple, EuclideanSteinerInstance.toTuple_injective⟩ :
    EuclideanSteinerInstance ↪ ℕ × (ℕ × List (List ℕ))).trans
    (encPair encNat (encPair encNat (encList (encList encNat))))

/-- Polynomial-time constructor lemma for `EuclideanSteinerInstance`. -/
theorem encEuclideanSteinerInstance_mk_polyTime {α : Type} {encIn : α ↪ List Bool}
    {fd fs : α → ℕ} {ft : α → List (List ℕ)}
    (hfd : ComputableInPolyTime fd encIn encNat)
    (hfs : ComputableInPolyTime fs encIn encNat)
    (hft : ComputableInPolyTime ft encIn (encList (encList encNat))) :
    ComputableInPolyTime (fun x ↦ EuclideanSteinerInstance.mk (fd x) (fs x) (ft x))
      encIn encEuclideanSteinerInstance :=
  hfd.prod (hfs.prod hft)

/-- Decode a single integer coordinate list `v : List ℕ` into `EuclideanSpace ℝ (Fin dim)` scaled
by `1 / √(max 1 scaleSq)`. -/
@[expose]
def decodeSteinerPoint (dim scaleSq : ℕ) (v : List ℕ) : EuclideanSpace ℝ (Fin dim) :=
  ((1 : ℝ) / Real.sqrt (max 1 scaleSq : ℝ)) •
    (WithLp.equiv 2 (Fin dim → ℝ)).symm (fun j : Fin dim ↦ (v.getD j.val 0 : ℝ))

theorem decodeSteinerPoint_apply (dim scaleSq : ℕ) (v : List ℕ) (j : Fin dim) :
    decodeSteinerPoint dim scaleSq v j =
      ((1 : ℝ) / Real.sqrt (max 1 scaleSq : ℝ)) * (v.getD j.val 0 : ℝ) :=
  rfl

/-- Finite terminal set in `EuclideanSpace ℝ (Fin I.dim)` decoded from `I`. -/
@[expose]
def EuclideanSteinerInstance.toTerminals (I : EuclideanSteinerInstance) :
    Finset (EuclideanSpace ℝ (Fin I.dim)) :=
  (I.terminals.map (decodeSteinerPoint I.dim I.scaleSq)).toFinset

theorem EuclideanSteinerInstance.mem_toTerminals {I : EuclideanSteinerInstance}
    {x : EuclideanSpace ℝ (Fin I.dim)} :
    x ∈ I.toTerminals ↔
      ∃ v ∈ I.terminals, decodeSteinerPoint I.dim I.scaleSq v = x := by
  simp [EuclideanSteinerInstance.toTerminals]

/-- **Constant-Factor Gap Promise Problem for High-Dimensional Euclidean Steiner Tree**:
restricted to instances with at least one terminal (`1 ≤ I.toTerminals.card`), yes-instances admit
a Euclidean Steiner tree of cost at most `s * |P|`, while no-instances have minimum Euclidean
Steiner tree cost at least `(1 + β) * s * |P|` (approximation gap factor `1 + β`). -/
def GapEuclideanSteinerTree (s β : ℝ) : PromiseProblem EuclideanSteinerInstance :=
  (PromiseProblem.gapMin
    (fun I ↦ infSteinerCost I.toTerminals)
    (fun I ↦ s * (I.toTerminals.card : ℝ))
    (fun I ↦ (1 + β) * s * (I.toTerminals.card : ℝ))).restrict
    {I | 1 ≤ I.toTerminals.card}

/-- Characterization of yes-instances of `GapEuclideanSteinerTree s β`. -/
theorem mem_yes_gapEuclideanSteinerTree {s β : ℝ} {I : EuclideanSteinerInstance} :
    I ∈ (GapEuclideanSteinerTree s β).yes ↔
      infSteinerCost I.toTerminals ≤ s * (I.toTerminals.card : ℝ) ∧
        1 ≤ I.toTerminals.card := by
  rfl

/-- Characterization of no-instances of `GapEuclideanSteinerTree s β` when `0 < s` and `0 < β`. -/
theorem mem_no_gapEuclideanSteinerTree {s β : ℝ} (hs : 0 < s) (hβ : 0 < β)
    {I : EuclideanSteinerInstance} :
    I ∈ (GapEuclideanSteinerTree s β).no ↔
      (1 + β) * s * (I.toTerminals.card : ℝ) ≤ infSteinerCost I.toTerminals ∧
        1 ≤ I.toTerminals.card := by
  simp only [GapEuclideanSteinerTree, PromiseProblem.no_restrict, Set.mem_inter_iff,
    PromiseProblem.mem_no_gapMin, Set.mem_ofPred_eq]
  refine ⟨fun ⟨⟨hle, _⟩, hm⟩ ↦ ⟨hle, hm⟩, fun ⟨hle, hm⟩ ↦ ⟨⟨hle, ?_⟩, hm⟩⟩
  have hm_pos : (0 : ℝ) < (I.toTerminals.card : ℝ) := by exact_mod_cast hm
  have hpos : 0 < β * s * (I.toTerminals.card : ℝ) := mul_pos (mul_pos hβ hs) hm_pos
  linarith [show (1 + β) * s * (I.toTerminals.card : ℝ) =
      s * (I.toTerminals.card : ℝ) + β * s * (I.toTerminals.card : ℝ) by ring]

/-! ### 2. Claims A.1 and A.2 and Simplicial Complex Structure of `unitGraphEdgeTerminals` -/

/-- Coordinate evaluation of `unitEdgeCharVec u v` when `u ≠ v`. -/
theorem unitEdgeCharVec_apply_of_ne {V : Type*} [DecidableEq V]
    {u v : V} (huv : u ≠ v) (w : V) :
    unitEdgeCharVec u v w = if w = u ∨ w = v then 1 / Real.sqrt 2 else 0 := by
  simp only [unitEdgeCharVec_eq_smul, edgeCharVec_eq_add_single, PiLp.smul_apply, PiLp.add_apply,
    PiLp.single_apply, smul_eq_mul]
  by_cases hwu : w = u
  · subst hwu; simp [huv]
  · by_cases hwv : w = v
    · subst hwv; simp [huv.symm]
    · simp [hwu, hwv]

/-- Injectivity of `sym2UnitEdgeCharVec` on non-diagonal pairs (`u ≠ v`). -/
theorem sym2UnitEdgeCharVec_eq_iff {V : Type*} [DecidableEq V]
    {e₁ e₂ : Sym2 V} (h₁ : ¬ e₁.IsDiag) (h₂ : ¬ e₂.IsDiag) :
    sym2UnitEdgeCharVec e₁ = sym2UnitEdgeCharVec e₂ ↔ e₁ = e₂ := by
  refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hsqrt2_ne : (1 / Real.sqrt 2 : ℝ) ≠ 0 := by positivity
  induction e₁ using Sym2.ind with
  | _ u₁ v₁ =>
    induction e₂ using Sym2.ind with
    | _ u₂ v₂ =>
      simp only [sym2UnitEdgeCharVec_mk, unitEdgeCharVec_eq_smul] at heq
      have hsmul : sym2EdgeCharVec s(u₁, v₁) = sym2EdgeCharVec s(u₂, v₂) := by
        simpa only [sym2EdgeCharVec_mk] using
          smul_right_injective (EuclideanSpace ℝ V) hsqrt2_ne heq
      exact (sym2EdgeCharVec_eq_iff h₁ h₂).mp hsmul

/-- `unitGraphEdgeTerminals G` has cardinality `G.edgeFinset.card`. -/
theorem card_unitGraphEdgeTerminals {V : Type*} [Fintype V] [DecidableEq V]
    (G : _root_.SimpleGraph V) :
    (unitGraphEdgeTerminals G).card = (by classical exact G.edgeFinset.card) := by
  classical
  rw [unitGraphEdgeTerminals_eq_image, Finset.card_image_of_injOn]
  intro e₁ he₁ e₂ he₂ heq
  exact (sym2UnitEdgeCharVec_eq_iff
    (G.not_isDiag_of_mem_edgeSet (G.mem_edgeFinset.mp he₁))
    (G.not_isDiag_of_mem_edgeSet (G.mem_edgeFinset.mp he₂))).mp heq

/-- Two edges `{i, j}` and `{k, ℓ}` sharing `i = k` (`j ≠ ℓ`) embed at Euclidean distance `1`. -/
theorem dist_unitEdgeCharVec_shared {V : Type*} [Fintype V] [DecidableEq V]
    (i : V) {j ℓ : V} (hjℓ : j ≠ ℓ) :
    dist (unitEdgeCharVec i j) (unitEdgeCharVec i ℓ) = 1 := by
  have hdiff : unitEdgeCharVec i j - unitEdgeCharVec i ℓ =
      (1 / Real.sqrt 2 : ℝ) •
        (EuclideanSpace.single j (1 : ℝ) - EuclideanSpace.single ℓ (1 : ℝ)) := by
    simp only [unitEdgeCharVec_eq_smul, edgeCharVec_eq_add_single]
    module
  rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hnorm_sub : ‖(EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ V) -
      EuclideanSpace.single ℓ (1 : ℝ)‖ = Real.sqrt 2 := by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_sub_sq_real,
      PiLp.norm_single, PiLp.norm_single, norm_one,
      EuclideanSpace.inner_single_left]
    simp only [EuclideanSpace.single, PiLp.single_apply, hjℓ, ↓reduceIte]
    norm_num
  rw [hnorm_sub, one_div_mul_cancel (Real.sqrt_pos.mpr (by norm_num)).ne']

/-- Two vertex-disjoint edges `{i, j}` (`i ≠ j`) and `{k, ℓ}` (`k ≠ ℓ`) embed at Euclidean distance
`√2`. -/
theorem dist_unitEdgeCharVec_disjoint {V : Type*} [Fintype V] [DecidableEq V]
    {i j k ℓ : V} (hij : i ≠ j) (hkℓ : k ≠ ℓ) (hik : i ≠ k) (hiℓ : i ≠ ℓ)
    (hjk : j ≠ k) (hjℓ : j ≠ ℓ) :
    dist (unitEdgeCharVec i j) (unitEdgeCharVec k ℓ) = Real.sqrt 2 := by
  let u₁ : EuclideanSpace ℝ V := EuclideanSpace.single i 1 + EuclideanSpace.single j 1
  let u₂ : EuclideanSpace ℝ V := EuclideanSpace.single k 1 + EuclideanSpace.single ℓ 1
  have hu₁_sq : ‖u₁‖ ^ 2 = 2 := by
    rw [norm_add_sq_real, PiLp.norm_single, PiLp.norm_single, norm_one,
      EuclideanSpace.inner_single_left]
    simp only [EuclideanSpace.single, PiLp.single_apply, hij, ↓reduceIte]
    norm_num
  have hu₂_sq : ‖u₂‖ ^ 2 = 2 := by
    rw [norm_add_sq_real, PiLp.norm_single, PiLp.norm_single, norm_one,
      EuclideanSpace.inner_single_left]
    simp only [EuclideanSpace.single, PiLp.single_apply, hkℓ, ↓reduceIte]
    norm_num
  have hip : ⟪u₁, u₂⟫ = 0 := by
    simp [u₁, u₂, inner_add_left, inner_add_right, EuclideanSpace.inner_single_left,
      EuclideanSpace.single, hik.symm, hiℓ.symm, hjk.symm, hjℓ.symm]
  have hdiff : unitEdgeCharVec i j - unitEdgeCharVec k ℓ = (1 / Real.sqrt 2 : ℝ) • (u₁ - u₂) := by
    simp only [unitEdgeCharVec_eq_smul, edgeCharVec_eq_add_single, u₁, u₂, smul_sub]
  have hsub_norm : ‖u₁ - u₂‖ = 2 := by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_sub_sq_real, hu₁_sq, hu₂_sq, hip]
    have h4 : (2 - 2 * 0 + 2 : ℝ) = 2 ^ 2 := by norm_num
    rw [h4, Real.sqrt_sq (by norm_num)]
  rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg (by positivity), hsub_norm,
    one_div, inv_mul_eq_iff_eq_mul₀ (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne',
    Real.mul_self_sqrt (by norm_num)]

/-- Every pair of distinct points in `unitGraphEdgeTerminals G` has Euclidean distance `1` or `√2`
(hence `1 ≤ dist x y ≤ √2`, ruling out both sub-unit collapse and arbitrary separation). -/
theorem dist_mem_one_or_sqrt_two_unitGraphEdgeTerminals {V : Type*} [Fintype V] [DecidableEq V]
    (G : _root_.SimpleGraph V) {x y : EuclideanSpace ℝ V}
    (hx : x ∈ unitGraphEdgeTerminals G) (hy : y ∈ unitGraphEdgeTerminals G) (hxy : x ≠ y) :
    dist x y = 1 ∨ dist x y = Real.sqrt 2 := by
  classical
  rw [unitGraphEdgeTerminals_eq_image, Finset.mem_image] at hx hy
  obtain ⟨e₁, he₁, rfl⟩ := hx
  obtain ⟨e₂, he₂, rfl⟩ := hy
  rw [_root_.SimpleGraph.mem_edgeFinset] at he₁ he₂
  induction e₁ using Sym2.ind with
  | _ i j =>
    induction e₂ using Sym2.ind with
    | _ k ℓ =>
      have hij : i ≠ j := G.ne_of_adj he₁
      have hkℓ : k ≠ ℓ := G.ne_of_adj he₂
      rw [sym2UnitEdgeCharVec_mk, sym2UnitEdgeCharVec_mk] at hxy ⊢
      by_cases hik : i = k
      · subst hik
        exact Or.inl (dist_unitEdgeCharVec_shared i fun h ↦ hxy (by rw [h]))
      · by_cases hiℓ : i = ℓ
        · subst hiℓ
          rw [unitEdgeCharVec_comm k i]
          exact Or.inl (dist_unitEdgeCharVec_shared i fun h ↦ hxy (by rw [h, unitEdgeCharVec_comm]))
        · by_cases hjk : j = k
          · subst hjk
            rw [unitEdgeCharVec_comm i j]
            exact Or.inl (dist_unitEdgeCharVec_shared j fun h ↦
              hxy (by rw [h, unitEdgeCharVec_comm]))
          · by_cases hjℓ : j = ℓ
            · subst hjℓ
              rw [unitEdgeCharVec_comm i j, unitEdgeCharVec_comm k j]
              exact Or.inl (dist_unitEdgeCharVec_shared j fun h ↦
                hxy (by rw [h, unitEdgeCharVec_comm, unitEdgeCharVec_comm j k]))
            · exact Or.inr (dist_unitEdgeCharVec_disjoint hij hkℓ hik hiℓ hjk hjℓ)

/-- **Claim A.1 (`arxiv.tex:869-874`)**:
for two vertex-disjoint edges `{i, j}, {k, ℓ} ∈ E(G)`, `dist (f(i, j)) (f(k, ℓ)) = √2 ≠ 1`, so
`f(i, j)` and `f(k, ℓ)` cannot belong to the same unit regular simplex. -/
theorem claim_A_1_disjoint_edges_not_same_unitSimplex {V : Type*} [Fintype V] [DecidableEq V]
    {G : _root_.SimpleGraph V} {i j k ℓ : V} (hij : G.Adj i j) (hkℓ : G.Adj k ℓ)
    (hdisj : Disjoint ({i, j} : Finset V) ({k, ℓ} : Finset V)) :
    dist (unitEdgeCharVec i j) (unitEdgeCharVec k ℓ) = Real.sqrt 2 ∧
      ∀ S : Finset (EuclideanSpace ℝ V), IsUnitRegularSimplex S →
        ¬ (unitEdgeCharVec i j ∈ S ∧ unitEdgeCharVec k ℓ ∈ S) := by
  have hik : i ≠ k := fun h ↦
    Finset.disjoint_left.mp hdisj (Finset.mem_insert_self i {j}) (by simp [h])
  have hiℓ : i ≠ ℓ := fun h ↦
    Finset.disjoint_left.mp hdisj (Finset.mem_insert_self i {j}) (by simp [h])
  have hjk : j ≠ k := fun h ↦
    Finset.disjoint_left.mp hdisj (Finset.mem_insert_of_mem (Finset.mem_singleton_self j))
      (by simp [h])
  have hjℓ : j ≠ ℓ := fun h ↦
    Finset.disjoint_left.mp hdisj (Finset.mem_insert_of_mem (Finset.mem_singleton_self j))
      (by simp [h])
  have hd := dist_unitEdgeCharVec_disjoint (G.ne_of_adj hij) (G.ne_of_adj hkℓ) hik hiℓ hjk hjℓ
  have hsqrt2_ne1 : Real.sqrt 2 ≠ 1 := by
    intro h
    have hsq := congrArg (· ^ 2) h
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hsq
    norm_num at hsq
  refine ⟨hd, fun S hS ⟨hm1, hm2⟩ ↦ ?_⟩
  have hne_pts : unitEdgeCharVec i j ≠ unitEdgeCharVec k ℓ := fun h ↦ by
    rw [h, dist_self] at hd
    exact (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne' hd.symm
  exact hsqrt2_ne1 (hd.symm.trans (hS.2 _ hm1 _ hm2 hne_pts))

/-- **Claim A.2 (`arxiv.tex:875-882`)**:
in a triangle-free graph `G` (`G.CliqueFree 3`), for any nonempty subset of edges
`E_S ⊆ G.edgeFinset` with empty common intersection (`¬ ∃ v : V, ∀ e ∈ E_S, v ∈ e`), the embedded
points `E_S.image sym2UnitEdgeCharVec` cannot all belong to a single unit regular simplex `S`. -/
theorem claim_A_2_empty_inter_not_same_unitSimplex {V : Type*} [Fintype V] [DecidableEq V]
    {G : _root_.SimpleGraph V} (htf : G.CliqueFree 3)
    {E_S : Finset (Sym2 V)} (hsub : E_S ⊆ (by classical exact G.edgeFinset))
    (hne : E_S.Nonempty) (hempty : ¬ ∃ v : V, ∀ e ∈ E_S, v ∈ e)
    (S : Finset (EuclideanSpace ℝ V)) (hS : IsUnitRegularSimplex S) :
    ¬ (E_S.image sym2UnitEdgeCharVec ⊆ S) := by
  classical
  intro himg_sub
  obtain ⟨e₁, he₁⟩ := hne
  have he₁_G : e₁ ∈ G.edgeFinset := hsub he₁
  rw [_root_.SimpleGraph.mem_edgeFinset] at he₁_G
  induction e₁ using Sym2.ind with
  | _ i j =>
    have hij_ne : i ≠ j := G.ne_of_adj he₁_G
    push Not at hempty
    obtain ⟨e₃, he₃, hi_not_e₃⟩ := hempty i
    obtain ⟨e₂, he₂, hj_not_e₂⟩ := hempty j
    -- Helper: any two edges in E_S must share a vertex, else Claim A.1 contradicts himg_sub!
    have hshare : ∀ a b c d : V, s(a, b) ∈ E_S → s(c, d) ∈ E_S →
        ¬ Disjoint ({a, b} : Finset V) ({c, d} : Finset V) := by
      intro a b c d hab hcd hdisj
      have hab_adj : G.Adj a b := G.mem_edgeFinset.mp (hsub hab)
      have hcd_adj : G.Adj c d := G.mem_edgeFinset.mp (hsub hcd)
      exact (claim_A_1_disjoint_edges_not_same_unitSimplex hab_adj hcd_adj hdisj).2 S hS
        ⟨sym2UnitEdgeCharVec_mk a b ▸ himg_sub (Finset.mem_image_of_mem _ hab),
          sym2UnitEdgeCharVec_mk c d ▸ himg_sub (Finset.mem_image_of_mem _ hcd)⟩
    have he₂_G : e₂ ∈ G.edgeFinset := hsub he₂
    have he₃_G : e₃ ∈ G.edgeFinset := hsub he₃
    rw [_root_.SimpleGraph.mem_edgeFinset] at he₂_G he₃_G
    induction e₂ using Sym2.ind with
    | _ u₂ v₂ =>
      induction e₃ using Sym2.ind with
      | _ u₃ v₃ =>
        -- Since j ∉ s(u₂, v₂) and {i, j} ∩ {u₂, v₂} ≠ ∅, i ∈ s(u₂, v₂)!
        have hi_in_e₂ : i = u₂ ∨ i = v₂ := by
          have hnd := hshare i j u₂ v₂ he₁ he₂
          rw [Finset.not_disjoint_iff] at hnd
          obtain ⟨w, hw1, hw2⟩ := hnd
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw1 hw2
          rcases hw1 with rfl | rfl
          · exact hw2
          · exfalso; apply hj_not_e₂; simpa using hw2
        obtain ⟨k, hik_adj, he₂_eq⟩ : ∃ k : V, G.Adj i k ∧ s(u₂, v₂) = s(i, k) := by
          rcases hi_in_e₂ with rfl | rfl
          · exact ⟨v₂, he₂_G, rfl⟩
          · exact ⟨u₂, he₂_G.symm, Sym2.eq_swap⟩
        have hjk_ne : j ≠ k := fun h ↦ hj_not_e₂ (by rw [he₂_eq, ← h]; simp)
        -- Symmetrically, since i ∉ s(u₃, v₃) and {i, j} ∩ {u₃, v₃} ≠ ∅, j ∈ s(u₃, v₃)!
        have hj_in_e₃ : j = u₃ ∨ j = v₃ := by
          have hnd := hshare i j u₃ v₃ he₁ he₃
          rw [Finset.not_disjoint_iff] at hnd
          obtain ⟨w, hw1, hw2⟩ := hnd
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw1 hw2
          rcases hw1 with rfl | rfl
          · exfalso; apply hi_not_e₃; simpa using hw2
          · exact hw2
        obtain ⟨m, hjm_adj, he₃_eq⟩ : ∃ m : V, G.Adj j m ∧ s(u₃, v₃) = s(j, m) := by
          rcases hj_in_e₃ with rfl | rfl
          · exact ⟨v₃, he₃_G, rfl⟩
          · exact ⟨u₃, he₃_G.symm, Sym2.eq_swap⟩
        have him_ne : i ≠ m := fun h ↦ hi_not_e₃ (by rw [he₃_eq, ← h]; simp)
        -- Now e₂ = s(i, k) ∈ E_S and e₃ = s(j, m) ∈ E_S must share a vertex, forcing k = m!
        have hnd₂₃ := hshare i k j m (he₂_eq ▸ he₂) (he₃_eq ▸ he₃)
        rw [Finset.not_disjoint_iff] at hnd₂₃
        obtain ⟨w, hw2, hw3⟩ := hnd₂₃
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw2 hw3
        have hkm : k = m := by
          rcases hw2 with rfl | rfl <;> rcases hw3 with h | h
          · exact (hij_ne h).elim
          · exact (him_ne h).elim
          · exact (hjk_ne h.symm).elim
          · exact h
        subst hkm
        -- {i, j, k} is a 3-clique in G!
        refine htf {i, j, k} ?_
        rw [_root_.SimpleGraph.isNClique_iff]
        refine ⟨?_, ?_⟩
        · intro x hx y hy hxy
          simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
          rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
          all_goals try exact (hxy rfl).elim
          · exact he₁_G
          · exact hik_adj
          · exact he₁_G.symm
          · exact hjm_adj
          · exact hik_adj.symm
          · exact hjm_adj.symm
        · rw [Finset.card_insert_of_notMem (by simp [hij_ne, G.ne_of_adj hik_adj]),
            Finset.card_pair hjk_ne]

/-- Every vertex cover `C` of `G` induces a unit-simplex partition of `unitGraphEdgeTerminals G`
into at most `C.card` simplices (`arxiv.tex:864-866`). -/
theorem simplexPartitionNumber_unitGraphEdgeTerminals_le_of_vertexCover
    {V : Type*} [Fintype V] [DecidableEq V] (G : _root_.SimpleGraph V)
    {C : Finset V} (hcov : ∀ u v : V, G.Adj u v → u ∈ C ∨ v ∈ C) :
    simplexPartitionNumber (unitGraphEdgeTerminals G) ≤ C.card := by
  classical
  -- Assign each edge e ∈ G.edgeFinset to a chosen endpoint φ(e) ∈ C ∩ e
  have hex_end : ∀ e ∈ G.edgeFinset, ∃ v ∈ C, v ∈ e := by
    intro e he
    rw [_root_.SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ u w =>
      rcases hcov u w he with hu | hw
      · exact ⟨u, hu, by simp⟩
      · exact ⟨w, hw, by simp⟩
  choose φ hφ_C hφ_mem using fun e : ↥G.edgeFinset ↦ hex_end e.1 e.2
  let fiber (v : V) : Finset (EuclideanSpace ℝ V) :=
    ((Finset.univ : Finset ↥G.edgeFinset).filter fun e ↦ φ e = v).image
      (fun e ↦ sym2UnitEdgeCharVec e.1)
  let parts : Finset (Finset (EuclideanSpace ℝ V)) :=
    (C.image fiber).filter Finset.Nonempty
  have hpart : IsUnitSimplexPartition (unitGraphEdgeTerminals G) parts := by
    refine ⟨fun S hS ↦ ?_, ?_, ?_⟩
    · obtain ⟨himg, hS_ne⟩ := Finset.mem_filter.mp hS
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp himg
      refine ⟨hS_ne, fun x hx y hy hxy ↦ ?_⟩
      obtain ⟨e₁, he₁_f, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨e₂, he₂_f, rfl⟩ := Finset.mem_image.mp hy
      have hv₁ : v ∈ e₁.1 := (Finset.mem_filter.mp he₁_f).2 ▸ hφ_mem e₁
      have hv₂ : v ∈ e₂.1 := (Finset.mem_filter.mp he₂_f).2 ▸ hφ_mem e₂
      obtain ⟨w₁, hw₁_eq⟩ := Sym2.mem_iff_exists.mp hv₁
      obtain ⟨w₂, hw₂_eq⟩ := Sym2.mem_iff_exists.mp hv₂
      have he₁_adj : G.Adj v w₁ := by
        have h := G.mem_edgeFinset.mp e₁.2
        rwa [hw₁_eq] at h
      have he₂_adj : G.Adj v w₂ := by
        have h := G.mem_edgeFinset.mp e₂.2
        rwa [hw₂_eq] at h
      have hw_ne : w₁ ≠ w₂ := fun h ↦ hxy (by rw [hw₁_eq, hw₂_eq, h])
      rw [hw₁_eq, hw₂_eq, sym2UnitEdgeCharVec_mk, sym2UnitEdgeCharVec_mk]
      exact dist_unitEdgeCharVec_shared v hw_ne
    · intro S₁ h₁ S₂ h₂ hne
      obtain ⟨himg₁, _⟩ := Finset.mem_filter.mp h₁
      obtain ⟨himg₂, _⟩ := Finset.mem_filter.mp h₂
      obtain ⟨v₁, _, rfl⟩ := Finset.mem_image.mp himg₁
      obtain ⟨v₂, _, rfl⟩ := Finset.mem_image.mp himg₂
      have hv12 : v₁ ≠ v₂ := fun h ↦ hne (congrArg fiber h)
      refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
      obtain ⟨e₁, he₁_f, rfl⟩ := Finset.mem_image.mp hx₁
      obtain ⟨e₂, he₂_f, heq⟩ := Finset.mem_image.mp hx₂
      have he12_val : e₁.1 = e₂.1 :=
        (sym2UnitEdgeCharVec_eq_iff
          (G.not_isDiag_of_mem_edgeSet (G.mem_edgeFinset.mp e₁.2))
          (G.not_isDiag_of_mem_edgeSet (G.mem_edgeFinset.mp e₂.2))).mp heq.symm
      have he12 : e₁ = e₂ := Subtype.ext he12_val
      subst he12
      exact hv12 ((Finset.mem_filter.mp he₁_f).2.symm.trans (Finset.mem_filter.mp he₂_f).2)
    · ext x
      simp only [parts, Finset.mem_biUnion, id_eq, Finset.mem_filter, Finset.mem_image,
        unitGraphEdgeTerminals_eq_image]
      constructor
      · rintro ⟨S, ⟨⟨v, _, rfl⟩, _⟩, hxS⟩
        obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hxS
        exact ⟨e.1, e.2, rfl⟩
      · rintro ⟨e, he, rfl⟩
        let ef : ↥G.edgeFinset := ⟨e, he⟩
        have hmem_f : sym2UnitEdgeCharVec e ∈ fiber (φ ef) :=
          Finset.mem_image.mpr ⟨ef, Finset.mem_filter.mpr ⟨Finset.mem_univ ef, rfl⟩, rfl⟩
        exact ⟨fiber (φ ef), ⟨⟨φ ef, hφ_C ef, rfl⟩, ⟨_, hmem_f⟩⟩, hmem_f⟩
  calc simplexPartitionNumber (unitGraphEdgeTerminals G)
      ≤ parts.card := simplexPartitionNumber_le_of_partition hpart
    _ ≤ (C.image fiber).card := Finset.card_filter_le _ _
    _ ≤ C.card := Finset.card_image_le

/-- Conversely, for any triangle-free graph `G`, `unitGraphEdgeTerminals G` cannot be partitioned
into fewer unit regular simplices than some vertex cover of `G` (`arxiv.tex:884-885`). -/
theorem exists_vertexCover_card_le_simplexPartitionNumber
    {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} (htf : G.CliqueFree 3) :
    ∃ C : Finset V,
      (∀ u v : V, G.Adj u v → u ∈ C ∨ v ∈ C) ∧
      C.card ≤ simplexPartitionNumber (unitGraphEdgeTerminals G) := by
  classical
  obtain ⟨parts, ⟨hunit, hdisj, hunion⟩, hcard⟩ :=
    exists_isUnitSimplexPartition_eq_simplexPartitionNumber (unitGraphEdgeTerminals G)
  have hex_center : ∀ S ∈ parts, ∃ v : V, ∀ e ∈ G.edgeFinset,
      sym2UnitEdgeCharVec e ∈ S → v ∈ e := by
    intro S hS
    let E_S : Finset (Sym2 V) := G.edgeFinset.filter fun e ↦ sym2UnitEdgeCharVec e ∈ S
    have hE_sub : E_S ⊆ G.edgeFinset := Finset.filter_subset _ _
    have hE_ne : E_S.Nonempty := by
      obtain ⟨x, hxS⟩ := (hunit S hS).1
      have hxP : x ∈ unitGraphEdgeTerminals G :=
        hunion ▸ (@Finset.mem_biUnion _ _ _ _ (Classical.decEq _) _).mpr ⟨S, hS, hxS⟩
      rw [unitGraphEdgeTerminals_eq_image, Finset.mem_image] at hxP
      obtain ⟨e, he, rfl⟩ := hxP
      exact ⟨e, Finset.mem_filter.mpr ⟨he, hxS⟩⟩
    have himg_sub : E_S.image sym2UnitEdgeCharVec ⊆ S := by
      intro x hx
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
      exact (Finset.mem_filter.mp he).2
    by_contra hnot
    refine claim_A_2_empty_inter_not_same_unitSimplex htf hE_sub hE_ne ?_ S (hunit S hS) himg_sub
    rintro ⟨v, hv⟩
    exact hnot ⟨v, fun e he hxS ↦ hv e (Finset.mem_filter.mpr ⟨he, hxS⟩)⟩
  choose center hcenter using fun S : ↥parts ↦ hex_center S.1 S.2
  let C : Finset V := (Finset.univ : Finset ↥parts).image center
  refine ⟨C, fun u v huv ↦ ?_, ?_⟩
  · have he_P : sym2UnitEdgeCharVec s(u, v) ∈ unitGraphEdgeTerminals G := by
      rw [unitGraphEdgeTerminals_eq_image, Finset.mem_image]
      exact ⟨s(u, v), G.mem_edgeFinset.mpr huv, rfl⟩
    rw [← hunion, @Finset.mem_biUnion _ _ _ _ (Classical.decEq _)] at he_P
    obtain ⟨S, hS, hxS⟩ := he_P
    have hmem_uv : center ⟨S, hS⟩ ∈ s(u, v) :=
      hcenter ⟨S, hS⟩ s(u, v) (G.mem_edgeFinset.mpr huv) hxS
    have hcC : center ⟨S, hS⟩ ∈ C :=
      Finset.mem_image_of_mem center (Finset.mem_univ (⟨S, hS⟩ : ↥parts))
    rcases Sym2.mem_iff.mp hmem_uv with h1 | h2
    · exact Or.inl (h1 ▸ hcC)
    · exact Or.inr (h2 ▸ hcC)
  · calc C.card ≤ (Finset.univ : Finset ↥parts).card := Finset.card_image_le
      _ = parts.card := by simp
      _ = simplexPartitionNumber (unitGraphEdgeTerminals G) := hcard

private lemma euclideanSpace_sum_smul_apply {ι V : Type*}
    (s : Finset ι) (w : ι → ℝ) (f : ι → EuclideanSpace ℝ V) (u : V) :
    (∑ q ∈ s, w q • f q) u = ∑ q ∈ s, w q * f q u := by
  change (WithLp.ofLp (∑ q ∈ s, w q • f q)) u = _
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  rfl

/-- **Regular Unit Simplicial Complex Realization (`arxiv.tex:862`)**:
for every finite simple graph `G`, `unitGraphEdgeTerminals G` satisfies
`IsRegularUnitSimplicialComplex (unitGraphEdgeTerminals G)`. -/
theorem isRegularUnitSimplicialComplex_unitGraphEdgeTerminals
    {V : Type*} [Fintype V] [DecidableEq V] (G : _root_.SimpleGraph V) :
    IsRegularUnitSimplicialComplex (unitGraphEdgeTerminals G) := by
  classical
  let starSimplex (v : V) : Finset (EuclideanSpace ℝ V) :=
    (G.neighborFinset v).image fun w ↦ unitEdgeCharVec v w
  let K : Finset (Finset (EuclideanSpace ℝ V)) :=
    (unitGraphEdgeTerminals G).powerset.filter fun τ ↦
      τ.Nonempty ∧ ∃ v : V, τ ⊆ starSimplex v
  have hstar_unit : ∀ (v : V) (τ : Finset (EuclideanSpace ℝ V)),
      τ.Nonempty → τ ⊆ starSimplex v → IsUnitRegularSimplex τ := by
    intro v τ hne hsub
    refine ⟨hne, fun x hx y hy hxy ↦ ?_⟩
    obtain ⟨w₁, _, rfl⟩ := Finset.mem_image.mp (hsub hx)
    obtain ⟨w₂, _, rfl⟩ := Finset.mem_image.mp (hsub hy)
    exact dist_unitEdgeCharVec_shared v fun h ↦ hxy (h ▸ rfl)
  -- Key barycentric lemma on starSimplex v: for x ∈ convexHull ℝ τ (τ ⊆ starSimplex v),
  -- √2 * x v = 1, and for w ≠ v, x w > 0 → G.Adj v w ∧ unitEdgeCharVec v w ∈ τ!
  have hbary_star : ∀ (v : V) (τ : Finset (EuclideanSpace ℝ V)), τ ⊆ starSimplex v →
      ∀ x ∈ convexHull ℝ (τ : Set (EuclideanSpace ℝ V)),
        Real.sqrt 2 * x v = 1 ∧
        (∀ u : V, 0 ≤ x u) ∧
        ∑ u : V, Real.sqrt 2 * x u = 2 ∧
        ∀ u : V, u ≠ v → 0 < x u → unitEdgeCharVec v u ∈ τ := by
    intro v τ hτ x hx
    obtain ⟨α, hα_nn, hα_sum, hα_eq⟩ := Finset.mem_convexHull'.mp hx
    have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hcoord_mem : ∀ q ∈ τ,
        ∃ w : V, G.Adj v w ∧ v ≠ w ∧ q = unitEdgeCharVec v w := by
      intro q hq
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp (hτ hq)
      have hadj := (G.mem_neighborFinset _ _).mp hw
      exact ⟨w, hadj, G.ne_of_adj hadj, rfl⟩
    have hx_v : Real.sqrt 2 * x v = 1 := by
      rw [← hα_eq, euclideanSpace_sum_smul_apply, Finset.mul_sum]
      calc ∑ q ∈ τ, Real.sqrt 2 * (α q * q v)
          = ∑ q ∈ τ, α q := by
            refine Finset.sum_congr rfl fun q hq ↦ ?_
            obtain ⟨w, _, hvw, rfl⟩ := hcoord_mem q hq
            rw [unitEdgeCharVec_apply_of_ne hvw v]
            simp only [true_or, ↓reduceIte]
            field_simp [hsqrt2_pos.ne']
        _ = 1 := hα_sum
    have hx_nn : ∀ u : V, 0 ≤ x u := by
      intro u
      rw [← hα_eq, euclideanSpace_sum_smul_apply]
      refine Finset.sum_nonneg fun q hq ↦ mul_nonneg (hα_nn q hq) ?_
      obtain ⟨w, _, hvw, rfl⟩ := hcoord_mem q hq
      rw [unitEdgeCharVec_apply_of_ne hvw u]
      split_ifs <;> positivity
    have hx_sum : ∑ u : V, Real.sqrt 2 * x u = 2 := by
      simp_rw [← hα_eq, euclideanSpace_sum_smul_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      calc ∑ q ∈ τ, ∑ u : V, Real.sqrt 2 * (α q * q u)
          = ∑ q ∈ τ, 2 * α q := by
            refine Finset.sum_congr rfl fun q hq ↦ ?_
            obtain ⟨w, _, hvw, hq_eq⟩ := hcoord_mem q hq
            have hq_sum : ∑ u : V, unitEdgeCharVec v w u = 2 / Real.sqrt 2 := by
              have : ∑ u : V, unitEdgeCharVec v w u =
                  unitEdgeCharVec v w v + unitEdgeCharVec v w w := by
                rw [← Finset.sum_pair hvw]
                symm
                refine Finset.sum_subset (Finset.subset_univ _) fun u _ hu ↦ ?_
                simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
                rw [unitEdgeCharVec_apply_of_ne hvw u]
                simp only [hu.1, hu.2, or_self, ↓reduceIte]
              rw [this, unitEdgeCharVec_apply_of_ne hvw v,
                unitEdgeCharVec_apply_of_ne hvw w]
              simp only [true_or, or_true, ↓reduceIte]
              ring
            rw [hq_eq]
            calc ∑ u : V, Real.sqrt 2 * (α (unitEdgeCharVec v w) * unitEdgeCharVec v w u)
                = Real.sqrt 2 * α (unitEdgeCharVec v w) * ∑ u : V, unitEdgeCharVec v w u := by
                  rw [Finset.mul_sum]
                  exact Finset.sum_congr rfl fun _ _ ↦ by ring
              _ = 2 * α (unitEdgeCharVec v w) := by rw [hq_sum]; field_simp [hsqrt2_pos.ne']
        _ = 2 := by rw [← Finset.mul_sum, hα_sum, mul_one]
    refine ⟨hx_v, hx_nn, hx_sum, fun u huv hxu_pos ↦ ?_⟩
    by_contra hnot_in
    have h0 : x u = 0 := by
      rw [← hα_eq, euclideanSpace_sum_smul_apply]
      refine Finset.sum_eq_zero fun q hq ↦ ?_
      obtain ⟨w, _, hvw, rfl⟩ := hcoord_mem q hq
      have huw : u ≠ w := fun h ↦ hnot_in (h ▸ hq)
      rw [unitEdgeCharVec_apply_of_ne hvw u]
      simp only [huv, huw, or_self, ↓reduceIte, mul_zero]
    linarith
  refine ⟨K, ?_, ?_, ?_, ?_⟩
  · -- (1) Every σ ∈ K is a unit regular simplex
    intro σ hσ
    obtain ⟨_, hne, v, hsub⟩ := Finset.mem_filter.mp hσ
    exact hstar_unit v σ hne hsub
  · -- (2) K is downward-closed under nonempty subsets
    intro σ hσ τ hτ_ne hτσ
    obtain ⟨hσ_pow, _, v, hσ_star⟩ := Finset.mem_filter.mp hσ
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (hτσ.trans (Finset.mem_powerset.mp hσ_pow)),
        hτ_ne, v, hτσ.trans hσ_star⟩
  · -- (3) Geometric face-intersection: conv(σ₁) ∩ conv(σ₂) = conv(σ₁ ∩ σ₂)
    intro σ₁ hσ₁ σ₂ hσ₂
    ext x
    constructor
    · rintro ⟨hx₁, hx₂⟩
      obtain ⟨_, _, v₁, hsub₁⟩ := Finset.mem_filter.mp hσ₁
      obtain ⟨_, _, v₂, hsub₂⟩ := Finset.mem_filter.mp hσ₂
      obtain ⟨hxv₁, hx_nn, hx_sum, hsupp₁⟩ := hbary_star v₁ σ₁ hsub₁ x hx₁
      obtain ⟨hxv₂, _, _, hsupp₂⟩ := hbary_star v₂ σ₂ hsub₂ x hx₂
      have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      by_cases hv12 : v₁ = v₂
      · subst hv12
        -- Same vertex star v₁: x has unique weights α_w = √2 * x w on w ∈ N(v₁)!
        obtain ⟨α, hα_nn, hα_sum, hα_eq⟩ := Finset.mem_convexHull'.mp hx₁
        have hsupp_in_2 : ∀ q ∈ σ₁, 0 < α q → q ∈ σ₁ ∩ σ₂ := by
          intro q hq hα_pos
          obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp (hsub₁ hq)
          have hvw : v₁ ≠ w := G.ne_of_adj ((G.mem_neighborFinset _ _).mp hw)
          have hxw_pos : 0 < x w := by
            rw [← hα_eq, euclideanSpace_sum_smul_apply]
            refine Finset.sum_pos' (fun r hr ↦ mul_nonneg (hα_nn r hr) ?_)
              ⟨unitEdgeCharVec v₁ w, hq, ?_⟩
            · obtain ⟨w', hw', rfl⟩ := Finset.mem_image.mp (hsub₁ hr)
              rw [unitEdgeCharVec_apply_of_ne (G.ne_of_adj ((G.mem_neighborFinset _ _).mp hw')) w]
              split_ifs <;> positivity
            · rw [unitEdgeCharVec_apply_of_ne hvw w]
              simp only [or_true, ↓reduceIte]
              exact mul_pos hα_pos (by positivity)
          exact Finset.mem_inter.mpr ⟨hq, hsupp₂ w hvw.symm hxw_pos⟩
        let τ₁₂ : Finset (EuclideanSpace ℝ V) := σ₁ ∩ σ₂
        have hsum_12 : ∑ q ∈ τ₁₂, α q = 1 := by
          rw [← hα_sum]
          refine Finset.sum_subset Finset.inter_subset_left fun q hq hnot ↦ ?_
          by_contra hne0
          exact hnot (hsupp_in_2 q hq (lt_of_le_of_ne (hα_nn q hq) (Ne.symm hne0)))
        have heq_12 : ∑ q ∈ τ₁₂, α q • q = x := by
          rw [← hα_eq]
          refine Finset.sum_subset Finset.inter_subset_left fun q hq hnot ↦ ?_
          have h0 : α q = 0 := by
            by_contra hne0
            exact hnot (hsupp_in_2 q hq (lt_of_le_of_ne (hα_nn q hq) (Ne.symm hne0)))
          rw [h0, zero_smul]
        convert Finset.mem_convexHull'.mpr
          ⟨α, fun q hq ↦ hα_nn q (Finset.inter_subset_left hq), hsum_12, heq_12⟩
      · -- Distinct stars v₁ ≠ v₂: √2 * x v₁ = 1 and √2 * x v₂ = 1 with ∑ √2 * x u = 2 forces
        -- x u = 0 for all u ∉ {v₁, v₂}, hence x = unitEdgeCharVec v₁ v₂ ∈ σ₁ ∩ σ₂!
        have hxv₁_pos : 0 < x v₁ := by nlinarith
        have hxv₂_pos : 0 < x v₂ := by nlinarith
        have hmem₁ : unitEdgeCharVec v₁ v₂ ∈ σ₁ := hsupp₁ v₂ (Ne.symm hv12) hxv₂_pos
        have hmem₂ : unitEdgeCharVec v₁ v₂ ∈ σ₂ := by
          have : unitEdgeCharVec v₁ v₂ = unitEdgeCharVec v₂ v₁ := unitEdgeCharVec_comm v₁ v₂
          rw [this]
          exact hsupp₂ v₁ hv12 hxv₁_pos
        have hx_other : ∀ u : V, u ≠ v₁ → u ≠ v₂ → x u = 0 := by
          intro u hu1 hu2
          have hpair_sum : ∑ w ∈ ({v₁, v₂} : Finset V), Real.sqrt 2 * x w = 2 := by
            rw [Finset.sum_pair hv12, hxv₁, hxv₂]; norm_num
          have hrest0 : ∑ w ∈ (Finset.univ : Finset V) \ {v₁, v₂}, Real.sqrt 2 * x w = 0 := by
            have := Finset.sum_sdiff (s₁ := ({v₁, v₂} : Finset V)) (s₂ := Finset.univ)
              (Finset.subset_univ _) (f := fun w ↦ Real.sqrt 2 * x w)
            linarith
          have hu_sdiff : u ∈ (Finset.univ : Finset V) \ {v₁, v₂} := by
            simp [hu1, hu2]
          have hle0 : Real.sqrt 2 * x u ≤ 0 :=
            (Finset.single_le_sum (fun w _ ↦ mul_nonneg hsqrt2_pos.le (hx_nn w)) hu_sdiff).trans
              hrest0.le
          nlinarith [hx_nn u]
        have hx_eq : x = unitEdgeCharVec v₁ v₂ := by
          ext u
          rw [unitEdgeCharVec_apply_of_ne hv12 u]
          by_cases hu1 : u = v₁
          · subst hu1; simp only [true_or, ↓reduceIte]; field_simp [hsqrt2_pos.ne']; linarith
          · by_cases hu2 : u = v₂
            · subst hu2; simp only [or_true, ↓reduceIte]; field_simp [hsqrt2_pos.ne']; linarith
            · simp only [hu1, hu2, or_self, ↓reduceIte]; exact hx_other u hu1 hu2
        rw [hx_eq]
        exact subset_convexHull ℝ _
          (Finset.mem_coe.mpr ((@Finset.mem_inter _ (Classical.decEq _) _ _ _).mpr ⟨hmem₁, hmem₂⟩))
    · intro hx
      refine ⟨convexHull_mono (fun z hz ↦ ?_) hx, convexHull_mono (fun z hz ↦ ?_) hx⟩
      · exact Finset.mem_coe.mpr
          ((@Finset.mem_inter _ (Classical.decEq _) _ _ _).mp (Finset.mem_coe.mp hz)).1
      · exact Finset.mem_coe.mpr
          ((@Finset.mem_inter _ (Classical.decEq _) _ _ _).mp (Finset.mem_coe.mp hz)).2
  · -- (4) Vertex union K.biUnion id = unitGraphEdgeTerminals G
    ext x
    simp only [K, Finset.mem_biUnion, id_eq, Finset.mem_filter, Finset.mem_powerset]
    constructor
    · rintro ⟨σ, ⟨hsub, _⟩, hxσ⟩
      exact hsub hxσ
    · intro hx
      have hx' := hx
      rw [unitGraphEdgeTerminals_eq_image] at hx'
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx'
      rw [_root_.SimpleGraph.mem_edgeFinset] at he
      induction e using Sym2.ind with
      | _ u w =>
        rw [sym2UnitEdgeCharVec_mk] at hx ⊢
        refine ⟨{unitEdgeCharVec u w}, ⟨Finset.singleton_subset_iff.mpr hx,
          Finset.singleton_nonempty _, u, Finset.singleton_subset_iff.mpr ?_⟩,
          Finset.mem_singleton_self _⟩
        exact Finset.mem_image.mpr ⟨w, (G.mem_neighborFinset _ _).mpr he, rfl⟩

/-! ### 3. Polynomial-Time Reduction and Theorem A.2 -/

/-- Deduplicate a list of vertices in polynomial time via `selectDistinct`. -/
private def dedupVertices (L : List ℕ) : List ℕ :=
  selectDistinct L (List.replicate L.length true)

/-- Build the `{0, 1}` indicator vector of length `n` for edge `(i, j)`. -/
private def edgeIndicatorVec (n i j : ℕ) : List ℕ :=
  (List.range n).map fun k ↦ if (k == i) || (k == j) then 1 else 0

/-- Extract normalized `(i, j)` (`i < j < V.length`) edge index pairs from `G : Graph`. -/
private def normalizedEdgeIndices (G : Cslib.Complexity.Graph) : List (ℕ × ℕ) :=
  let V := dedupVertices G.vertices
  let raw : List (ℕ × ℕ) :=
    (G.edges.filter fun e ↦ decide (e.1 ∈ V) && decide (e.2 ∈ V) && !(e.1 == e.2)).map fun e ↦
      let i := V.idxOf e.1
      let j := V.idxOf e.2
      (min i j, max i j)
  selectDistinct raw (List.replicate raw.length true)

/-- Polynomial-time reduction from `Cslib.Complexity.Graph` to `EuclideanSteinerInstance`
mapping each undirected edge `{u, w}` of `G.induced` to `(1 / √2) • (e_i + e_j) ∈ ℝ^n`
(`n = |V(G)|`, `arxiv.tex:857-862`). -/
def graphToSteinerInstance (G : Cslib.Complexity.Graph) : EuclideanSteinerInstance :=
  let n := (dedupVertices G.vertices).length
  { dim := n
    scaleSq := 2
    terminals := (normalizedEdgeIndices G).map fun p ↦ edgeIndicatorVec n p.1 p.2 }

/-- Helper: `L.idxOf x` is computable in polynomial time (`encList encNat × encNat → encUnary`). -/
private lemma isPolyTime_idxOf :
    ComputableInPolyTime (fun p : List ℕ × ℕ ↦ p.1.idxOf p.2)
      (encPair (encList encNat) encNat) encUnary := by
  have heq_filt : ∀ p : List ℕ × ℕ,
      p.1.idxOf p.2 =
        (p.1.zipIdx.filter fun q : ℕ × ℕ ↦
          !(p.2 ∈ p.1.take (q.2 + 1))).length := by
    rintro ⟨L, x⟩
    induction L with
    | nil => rfl
    | cons a as ih =>
      dsimp only at ih ⊢
      by_cases hax : a = x
      · subst hax
        simp [List.idxOf_cons_self, List.take_succ_cons]
      · rw [List.idxOf_cons_ne _ hax, ih, List.zipIdx_cons, List.filter_cons]
        have hhead : (!(x ∈ (a :: as).take 1)) = true := by simp [Ne.symm hax]
        simp only [hhead, ↓reduceIte, List.length_cons]
        have hzip_shift : ∀ (L : List ℕ) (k : ℕ),
            L.zipIdx (k + 1) = (L.zipIdx k).map (Prod.map id (· + 1)) := by
          intro L
          induction L with
          | nil => intro _; rfl
          | cons b bs ih' => intro k; simp [List.zipIdx_cons, ih' (k + 1)]
        rw [hzip_shift as 0, List.filter_map]
        have hcongr : (as.zipIdx.filter ((fun q : ℕ × ℕ ↦
            !(x ∈ (a :: as).take (q.2 + 1))) ∘ Prod.map id (· + 1))) =
            (as.zipIdx.filter fun q : ℕ × ℕ ↦ !(x ∈ as.take (q.2 + 1))) := by
          refine List.filter_congr fun q _ ↦ ?_
          simp [Prod.map, List.take_succ_cons, Ne.symm hax]
        rw [List.length_map, hcongr]
  rw [show (fun p : List ℕ × ℕ ↦ p.1.idxOf p.2) =
      (fun p : List ℕ × ℕ ↦
        (p.1.zipIdx.filter fun q : ℕ × ℕ ↦ !(p.2 ∈ p.1.take (q.2 + 1))).length)
      from funext heq_filt]
  refine (length_list (encPair encNat encUnary)).comp ?_
  have hzip : ComputableInPolyTime (fun p : List ℕ × ℕ ↦ p.1.zipIdx)
      (encPair (encList encNat) encNat) (encList (encPair encNat encUnary)) :=
    (zipIdx encNat).comp (fst _ _)
  refine filterWithInput hzip ?_
  let encQ := encPair (encPair (encList encNat) encNat) (encPair encNat encUnary)
  have hL : ComputableInPolyTime (fun q : (List ℕ × ℕ) × (ℕ × ℕ) ↦ q.1.1) encQ (encList encNat) :=
    (fst _ _).fst'
  have hx : ComputableInPolyTime (fun q : (List ℕ × ℕ) × (ℕ × ℕ) ↦ q.1.2) encQ encNat :=
    (fst _ _).snd'
  have hk1 : ComputableInPolyTime (fun q : (List ℕ × ℕ) × (ℕ × ℕ) ↦ q.2.2 + 1) encQ encUnary := by
    have hk : ComputableInPolyTime (fun q : (List ℕ × ℕ) × (ℕ × ℕ) ↦ q.2.2) encQ encUnary :=
      (snd _ _).snd'
    fun_prop
  have htake_eq : ∀ q : (List ℕ × ℕ) × (ℕ × ℕ),
      (!(q.1.2 ∈ q.1.1.take (q.2.2 + 1))) =
        !(q.1.1.zipIdx.any fun r : ℕ × ℕ ↦ decide (r.2 < q.2.2 + 1) && (r.1 == q.1.2)) := by
    rintro ⟨⟨L, x⟩, ⟨_, k⟩⟩
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
    constructor
    · intro hmem
      obtain ⟨m, hm, hget⟩ := List.getElem_of_mem hmem
      rw [List.length_take] at hm
      rw [List.getElem_take] at hget
      refine ⟨(L[m]'(Nat.lt_of_lt_of_le hm (Nat.min_le_right _ _)), m), ?_,
        Nat.lt_of_lt_of_le hm (Nat.min_le_left _ _), hget⟩
      rw [List.mem_zipIdx_iff_getElem?, List.getElem?_eq_some_iff]
      exact ⟨Nat.lt_of_lt_of_le hm (Nat.min_le_right _ _), rfl⟩
    · rintro ⟨⟨y, m⟩, hzip_m, hlt_m, rfl⟩
      rw [List.mem_zipIdx_iff_getElem?, List.getElem?_eq_some_iff] at hzip_m
      obtain ⟨hm_len, hy_eq⟩ := hzip_m
      simp only at hm_len hy_eq
      subst hy_eq
      have hm_take : m < (L.take (k + 1)).length := by simp [hlt_m, hm_len]
      have : (L.take (k + 1))[m]'hm_take = L[m] := List.getElem_take
      rw [← this]
      exact List.getElem_mem hm_take
  rw [show (fun q : (List ℕ × ℕ) × (ℕ × ℕ) ↦ !(q.1.2 ∈ q.1.1.take (q.2.2 + 1))) = _
      from funext htake_eq]
  refine bool_not.comp ?_
  have hany_eq : ∀ q : (List ℕ × ℕ) × (ℕ × ℕ),
      (q.1.1.zipIdx.any fun r : ℕ × ℕ ↦ decide (r.2 < q.2.2 + 1) && (r.1 == q.1.2)) =
        decide (1 ≤ (q.1.1.zipIdx.filter fun r : ℕ × ℕ ↦
          decide (r.2 < q.2.2 + 1) && (r.1 == q.1.2)).length) := by
    intro q
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, decide_eq_true_eq, Nat.one_le_iff_ne_zero, ne_eq,
      List.length_eq_zero_iff, List.filter_eq_nil_iff, not_forall, Classical.not_not]
    exact ⟨fun ⟨r, h1, h2⟩ ↦ ⟨r, h1, h2⟩, fun ⟨r, h1, h2⟩ ↦ ⟨r, h1, h2⟩⟩
  rw [show (fun q : (List ℕ × ℕ) × (ℕ × ℕ) ↦
        (q.1.1.zipIdx.any fun r : ℕ × ℕ ↦ decide (r.2 < q.2.2 + 1) && (r.1 == q.1.2))) = _
      from funext hany_eq]
  have hfilt2 : ComputableInPolyTime
      (fun q : (List ℕ × ℕ) × (ℕ × ℕ) ↦
        q.1.1.zipIdx.filter fun r : ℕ × ℕ ↦
          decide (r.2 < q.2.2 + 1) && (r.1 == q.1.2))
      encQ (encList (encPair encNat encUnary)) := by
    refine filterWithInput ((zipIdx encNat).comp hL) ?_
    let encR := encPair encQ (encPair encNat encUnary)
    have hr2 : ComputableInPolyTime (fun z : ((List ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) ↦ z.2.2)
        encR encUnary := (snd _ _).snd'
    have hlim : ComputableInPolyTime (fun z : ((List ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) ↦ z.1.2.2 + 1)
        encR encUnary := hk1.comp (fst _ _)
    have hr1 : ComputableInPolyTime (fun z : ((List ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) ↦ z.2.1)
        encR encNat := (snd _ _).fst'
    have hx' : ComputableInPolyTime (fun z : ((List ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) ↦ z.1.1.2)
        encR encNat := hx.comp (fst _ _)
    have hc1 := unary_lt.comp (hr2.prod hlim)
    have hc2 : ComputableInPolyTime
        (fun z : ((List ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) ↦ z.2.1 == z.1.1.2) encR encBool := by
      have hp := hr1.prod hx'
      exact (by fun_prop : ComputableInPolyTime (fun ab : ℕ × ℕ ↦ ab.1 == ab.2)
        (encPair encNat encNat) encBool).comp hp
    exact bool_and' hc1 hc2
  have hlen2 := (length_list (encPair encNat encUnary)).comp hfilt2
  have h0 : ComputableInPolyTime (fun _ : (List ℕ × ℕ) × (ℕ × ℕ) ↦ (0 : ℕ)) encQ encUnary :=
    const 0
  convert unary_lt.comp (h0.prod hlen2) using 1
  ext q
  simp [Nat.pos_iff_ne_zero, Nat.one_le_iff_ne_zero]

/-- `graphToSteinerInstance` is computable in polynomial time on MultiTape Turing machines. -/
theorem isPolyTime_graphToSteinerInstance :
    ComputableInPolyTime graphToSteinerInstance encGraph encEuclideanSteinerInstance := by
  have hV_raw : ComputableInPolyTime (fun G : Cslib.Complexity.Graph ↦ G.vertices)
      encGraph (encList encNat) := by fun_prop
  have hE_raw : ComputableInPolyTime (fun G : Cslib.Complexity.Graph ↦ G.edges)
      encGraph (encList (encPair encNat encNat)) := by fun_prop
  have hrep : ComputableInPolyTime (fun n ↦ List.replicate n true) encUnary encBits :=
    ComputableInPolyTime.of_eq fun _ ↦ rfl
  have hV : ComputableInPolyTime (fun G : Cslib.Complexity.Graph ↦ dedupVertices G.vertices)
      encGraph (encList encNat) := by
    unfold dedupVertices
    exact (computableInPolyTime_selectDistinct encNat).comp
      (hV_raw.prod (hrep.comp ((length_list encNat).comp hV_raw)))
  have hn_unary : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph ↦ (dedupVertices G.vertices).length)
      encGraph encUnary :=
    (length_list encNat).comp hV
  have hn_nat : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph ↦ (dedupVertices G.vertices).length)
      encGraph encNat :=
    unary_to_binary.comp hn_unary
  have hnorm_edges : ComputableInPolyTime normalizedEdgeIndices
      encGraph (encList (encPair encNat encNat)) := by
    have hfilt : ComputableInPolyTime
        (fun G : Cslib.Complexity.Graph ↦
          G.edges.filter fun e ↦
            decide (e.1 ∈ dedupVertices G.vertices) &&
              decide (e.2 ∈ dedupVertices G.vertices) && !(e.1 == e.2))
        encGraph (encList (encPair encNat encNat)) := by
      refine filterWithInput hE_raw ?_
      let encQ := encPair encGraph (encPair encNat encNat)
      have hVq : ComputableInPolyTime (fun q : Cslib.Complexity.Graph × (ℕ × ℕ) ↦
          dedupVertices q.1.vertices) encQ (encList encNat) := hV.comp (fst _ _)
      have he1 : ComputableInPolyTime (fun q : Cslib.Complexity.Graph × (ℕ × ℕ) ↦ q.2.1)
          encQ encNat := (snd _ _).fst'
      have he2 : ComputableInPolyTime (fun q : Cslib.Complexity.Graph × (ℕ × ℕ) ↦ q.2.2)
          encQ encNat := (snd _ _).snd'
      have hm1 : ComputableInPolyTime
          (fun q : Cslib.Complexity.Graph × (ℕ × ℕ) ↦ decide (q.2.1 ∈ dedupVertices q.1.vertices))
          encQ encBool := by
        have hp := he1.prod hVq
        exact (by fun_prop : ComputableInPolyTime (fun p : ℕ × List ℕ ↦ decide (p.1 ∈ p.2))
          (encPair encNat (encList encNat)) encBool).comp hp
      have hm2 : ComputableInPolyTime
          (fun q : Cslib.Complexity.Graph × (ℕ × ℕ) ↦ decide (q.2.2 ∈ dedupVertices q.1.vertices))
          encQ encBool := by
        have hp := he2.prod hVq
        exact (by fun_prop : ComputableInPolyTime (fun p : ℕ × List ℕ ↦ decide (p.1 ∈ p.2))
          (encPair encNat (encList encNat)) encBool).comp hp
      have hne_b : ComputableInPolyTime
          (fun q : Cslib.Complexity.Graph × (ℕ × ℕ) ↦ !(q.2.1 == q.2.2)) encQ encBool :=
        bool_not.comp ((by fun_prop : ComputableInPolyTime (fun ab : ℕ × ℕ ↦ ab.1 == ab.2)
          (encPair encNat encNat) encBool).comp (snd _ _))
      exact bool_and' (bool_and' hm1 hm2) hne_b
    have hmapped_bin : ComputableInPolyTime
        (fun G : Cslib.Complexity.Graph ↦
          (G.edges.filter fun e ↦
            decide (e.1 ∈ dedupVertices G.vertices) &&
              decide (e.2 ∈ dedupVertices G.vertices) && !(e.1 == e.2)).map fun e ↦
            let i := (dedupVertices G.vertices).idxOf e.1
            let j := (dedupVertices G.vertices).idxOf e.2
            (min i j, max i j))
        encGraph (encList (encPair encNat encNat)) := by
      refine mapWithInput hfilt ?_
      let encQ := encPair encGraph (encPair encNat encNat)
      have hVq : ComputableInPolyTime (fun q : Cslib.Complexity.Graph × (ℕ × ℕ) ↦
          dedupVertices q.1.vertices) encQ (encList encNat) := hV.comp (fst _ _)
      have hi : ComputableInPolyTime
          (fun q : Cslib.Complexity.Graph × (ℕ × ℕ) ↦ (dedupVertices q.1.vertices).idxOf q.2.1)
          encQ encUnary := isPolyTime_idxOf.comp (hVq.prod (snd _ _).fst')
      have hj : ComputableInPolyTime
          (fun q : Cslib.Complexity.Graph × (ℕ × ℕ) ↦ (dedupVertices q.1.vertices).idxOf q.2.2)
          encQ encUnary := isPolyTime_idxOf.comp (hVq.prod (snd _ _).snd')
      exact (unary_to_binary.comp (unary_min.comp (hi.prod hj))).prod
        (unary_to_binary.comp (unary_max.comp (hi.prod hj)))
    unfold normalizedEdgeIndices
    exact (computableInPolyTime_selectDistinct (encPair encNat encNat)).comp
      (hmapped_bin.prod (hrep.comp ((length_list (encPair encNat encNat)).comp hmapped_bin)))
  have hterms : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph ↦
        (normalizedEdgeIndices G).map fun p ↦
          edgeIndicatorVec (dedupVertices G.vertices).length p.1 p.2)
      encGraph (encList (encList encNat)) := by
    refine mapWithInput hnorm_edges ?_
    let encP := encPair encGraph (encPair encNat encNat)
    unfold edgeIndicatorVec
    refine mapWithInput (range.comp (hn_unary.comp (fst _ _))) ?_
    let encZ := encPair encP encUnary
    have hk_bin : ComputableInPolyTime
        (fun z : (Cslib.Complexity.Graph × (ℕ × ℕ)) × ℕ ↦ z.2) encZ encNat :=
      unary_to_binary.comp (snd _ _)
    have hi_bin : ComputableInPolyTime
        (fun z : (Cslib.Complexity.Graph × (ℕ × ℕ)) × ℕ ↦ z.1.2.1) encZ encNat :=
      (fst _ _).snd'.fst'
    have hj_bin : ComputableInPolyTime
        (fun z : (Cslib.Complexity.Graph × (ℕ × ℕ)) × ℕ ↦ z.1.2.2) encZ encNat :=
      (fst _ _).snd'.snd'
    have heq1 : ComputableInPolyTime
        (fun z : (Cslib.Complexity.Graph × (ℕ × ℕ)) × ℕ ↦ z.2 == z.1.2.1) encZ encBool :=
      (by fun_prop : ComputableInPolyTime (fun ab : ℕ × ℕ ↦ ab.1 == ab.2)
        (encPair encNat encNat) encBool).comp (hk_bin.prod hi_bin)
    have heq2 : ComputableInPolyTime
        (fun z : (Cslib.Complexity.Graph × (ℕ × ℕ)) × ℕ ↦ z.2 == z.1.2.2) encZ encBool :=
      (by fun_prop : ComputableInPolyTime (fun ab : ℕ × ℕ ↦ ab.1 == ab.2)
        (encPair encNat encNat) encBool).comp (hk_bin.prod hj_bin)
    have hor_cond : ComputableInPolyTime
        (fun z : (Cslib.Complexity.Graph × (ℕ × ℕ)) × ℕ ↦
          (z.2 == z.1.2.1) || (z.2 == z.1.2.2)) encZ encBool := by
      convert bool_not.comp (bool_and' (bool_not.comp heq1) (bool_not.comp heq2)) using 1
      ext z
      dsimp only [Function.comp_def]
      cases (z.2 == z.1.2.1) <;> cases (z.2 == z.1.2.2) <;> rfl
    exact hor_cond.ite (const (1 : ℕ)) (const (0 : ℕ))
  exact encEuclideanSteinerInstance_mk_polyTime hn_nat (const 2) hterms

/-- Elementary `idxOf` evaluation at a duplicate-free list index. -/
private lemma idxOf_getElem_of_nodup {L : List ℕ} (hnd : L.Nodup) (k : ℕ) (hk : k < L.length) :
    L.idxOf L[k] = k := by
  induction L generalizing k with
  | nil => cases hk
  | cons a as ih =>
    rw [List.nodup_cons] at hnd
    cases k with
    | zero => simp
    | succ k' =>
      have hk' : k' < as.length := Nat.lt_of_succ_lt_succ hk
      have hne : a ≠ as[k'] := fun h ↦ hnd.1 (h ▸ List.getElem_mem hk')
      simp [List.idxOf_cons_ne _ hne, ih hnd.2 k' hk']

/-- Elementary lookup at `L.idxOf x` for `x ∈ L`. -/
private lemma getElem_idxOf_of_mem {L : List ℕ} {x : ℕ} (hx : x ∈ L) :
    ∃ hlt : L.idxOf x < L.length, L[L.idxOf x]'hlt = x := by
  induction L with
  | nil => cases hx
  | cons a as ih =>
    by_cases hax : a = x
    · subst hax
      exact ⟨by simp, by simp⟩
    · rcases List.mem_cons.mp hx with rfl | hmem
      · exact (hax rfl).elim
      · obtain ⟨hlt, heq⟩ := ih hmem
        refine ⟨?_, ?_⟩ <;> simp [List.idxOf_cons_ne _ hax, hlt, heq]

/-- Canonical bijection between `Fin (dedupVertices G.vertices).length` and declared vertices
`{v // v ∈ G.vertices}`. -/
private def dedupVertexEquiv (G : Cslib.Complexity.Graph) :
    Fin (dedupVertices G.vertices).length ≃ {v // v ∈ G.vertices} where
  toFun k :=
    ⟨(dedupVertices G.vertices)[k.val]'k.isLt,
      mem_selectDistinct_replicate.mp (List.getElem_mem k.isLt)⟩
  invFun u :=
    ⟨(dedupVertices G.vertices).idxOf u.1,
      (getElem_idxOf_of_mem (mem_selectDistinct_replicate.mpr u.2)).1⟩
  left_inv k := Fin.ext (idxOf_getElem_of_nodup (nodup_selectDistinct _ _) k.val k.isLt)
  right_inv u := Subtype.ext (getElem_idxOf_of_mem (mem_selectDistinct_replicate.mpr u.2)).2

/-- Induced simple graph on `Fin (graphToSteinerInstance G).dim` isomorphic to `G.induced`. -/
private def finInducedGraph (G : Cslib.Complexity.Graph) :
    _root_.SimpleGraph (Fin (graphToSteinerInstance G).dim) :=
  G.induced.comap (dedupVertexEquiv G)

/-- Graph isomorphism `finInducedGraph G ≃g G.induced`. -/
private def finInducedGraphIso (G : Cslib.Complexity.Graph) :
    finInducedGraph G ≃g G.induced where
  toEquiv := dedupVertexEquiv G
  map_rel_iff' := Iff.rfl

/-- Decoding `edgeIndicatorVec n i j` (`i < j < n`) with `scaleSq = 2` yields
`unitEdgeCharVec ⟨i, _⟩ ⟨j, _⟩` on the nose. -/
private lemma decodeSteinerPoint_edgeIndicatorVec {n i j : ℕ} (hij : i < j) (hjn : j < n) :
    decodeSteinerPoint n 2 (edgeIndicatorVec n i j) =
      unitEdgeCharVec (⟨i, lt_trans hij hjn⟩ : Fin n) ⟨j, hjn⟩ := by
  have hij_ne : (⟨i, lt_trans hij hjn⟩ : Fin n) ≠ ⟨j, hjn⟩ :=
    fun h ↦ (ne_of_lt hij) (congrArg Fin.val h)
  ext k
  rw [unitEdgeCharVec_apply_of_ne hij_ne k]
  have hmax : max (1 : ℝ) 2 = 2 := by norm_num
  have hget : (edgeIndicatorVec n i j).getD k.val 0 =
      if k.val = i ∨ k.val = j then 1 else 0 := by
    have hk_len : k.val < (edgeIndicatorVec n i j).length := by
      simp [edgeIndicatorVec, k.isLt]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk_len, Option.getD_some]
    simp only [edgeIndicatorVec, List.getElem_map, List.getElem_range, Bool.or_eq_true,
      beq_iff_eq]
  simp only [decodeSteinerPoint, Nat.cast_ofNat, hmax, PiLp.smul_apply, smul_eq_mul]
  change (1 / Real.sqrt 2) * (((edgeIndicatorVec n i j).getD k.val 0 : ℕ) : ℝ) = _
  have hiff : (k.val = i ∨ k.val = j) ↔
      (k = ⟨i, lt_trans hij hjn⟩ ∨ k = ⟨j, hjn⟩) := by
    simp [Fin.ext_iff]
  rw [hget]
  simp only [hiff]
  split_ifs <;> simp

/-- Exact equality
`(graphToSteinerInstance G).toTerminals = unitGraphEdgeTerminals (finInducedGraph G)` in
`Finset (EuclideanSpace ℝ (Fin (graphToSteinerInstance G).dim))`. -/
private theorem toTerminals_graphToSteinerInstance_eq (G : Cslib.Complexity.Graph) :
    (graphToSteinerInstance G).toTerminals = unitGraphEdgeTerminals (finInducedGraph G) := by
  classical
  set V := dedupVertices G.vertices
  set n := V.length
  have hmem_norm : ∀ p : ℕ × ℕ,
      p ∈ normalizedEdgeIndices G ↔
        ∃ h1 : p.1 < p.2, ∃ h2 : p.2 < n,
          (finInducedGraph G).Adj ⟨p.1, lt_trans h1 h2⟩ ⟨p.2, h2⟩ := by
    intro p
    simp only [normalizedEdgeIndices, mem_selectDistinct_replicate, List.mem_map, List.mem_filter,
      Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', beq_eq_false_iff_ne]
    constructor
    · rintro ⟨⟨a, b⟩, ⟨he_mem, ⟨haV, hbV⟩, hab_ne⟩, rfl⟩
      dsimp only at haV hbV hab_ne
      change a ∈ V at haV
      change b ∈ V at hbV
      obtain ⟨ha_lt, ha_get⟩ := getElem_idxOf_of_mem haV
      obtain ⟨hb_lt, hb_get⟩ := getElem_idxOf_of_mem hbV
      have hij_ne : V.idxOf a ≠ V.idxOf b := fun h ↦ by
        apply hab_ne
        have hfin : (⟨V.idxOf a, ha_lt⟩ : Fin V.length) = ⟨V.idxOf b, hb_lt⟩ := Fin.ext h
        rw [← ha_get, ← hb_get]
        exact congrArg (fun idx : Fin V.length ↦ V[idx.val]) hfin
      have h1 : min (V.idxOf a) (V.idxOf b) < max (V.idxOf a) (V.idxOf b) := by omega
      have h2 : max (V.idxOf a) (V.idxOf b) < n := by dsimp [n]; omega
      refine ⟨h1, h2, ?_⟩
      change G.induced.Adj (dedupVertexEquiv G ⟨min _ _, _⟩) (dedupVertexEquiv G ⟨max _ _, _⟩)
      rw [Graph.induced_adj, Graph.toSimpleGraph_adj]
      rcases le_total (V.idxOf a) (V.idxOf b) with hle | hle
      · have hL : (dedupVertexEquiv G ⟨min (V.idxOf a) (V.idxOf b), lt_trans h1 h2⟩).1 = a := by
          simp only [dedupVertexEquiv, Equiv.coe_fn_mk, min_eq_left hle]
          exact ha_get
        have hR : (dedupVertexEquiv G ⟨max (V.idxOf a) (V.idxOf b), h2⟩).1 = b := by
          simp only [dedupVertexEquiv, Equiv.coe_fn_mk, max_eq_right hle]
          exact hb_get
        rw [hL, hR]
        exact ⟨hab_ne, Or.inl he_mem⟩
      · have hL : (dedupVertexEquiv G ⟨min (V.idxOf a) (V.idxOf b), lt_trans h1 h2⟩).1 = b := by
          simp only [dedupVertexEquiv, Equiv.coe_fn_mk, min_eq_right hle]
          exact hb_get
        have hR : (dedupVertexEquiv G ⟨max (V.idxOf a) (V.idxOf b), h2⟩).1 = a := by
          simp only [dedupVertexEquiv, Equiv.coe_fn_mk, max_eq_left hle]
          exact ha_get
        rw [hL, hR]
        exact ⟨hab_ne.symm, Or.inr he_mem⟩
    · rintro ⟨h1, h2, hadj⟩
      change G.induced.Adj (dedupVertexEquiv G ⟨p.1, lt_trans h1 h2⟩)
        (dedupVertexEquiv G ⟨p.2, h2⟩) at hadj
      rw [Graph.induced_adj, Graph.toSimpleGraph_adj] at hadj
      set a := (dedupVertexEquiv G ⟨p.1, lt_trans h1 h2⟩).1
      set b := (dedupVertexEquiv G ⟨p.2, h2⟩).1
      have haV : a ∈ V := mem_selectDistinct_replicate.mpr
        (dedupVertexEquiv G ⟨p.1, lt_trans h1 h2⟩).2
      have hbV : b ∈ V := mem_selectDistinct_replicate.mpr (dedupVertexEquiv G ⟨p.2, h2⟩).2
      have ha_idx : V.idxOf a = p.1 :=
        idxOf_getElem_of_nodup (nodup_selectDistinct _ _) p.1 (lt_trans h1 h2)
      have hb_idx : V.idxOf b = p.2 :=
        idxOf_getElem_of_nodup (nodup_selectDistinct _ _) p.2 h2
      rcases hadj.2 with he | he
      · refine ⟨(a, b), ⟨he, ⟨haV, hbV⟩, hadj.1⟩, ?_⟩
        rw [ha_idx, hb_idx, min_eq_left h1.le, max_eq_right h1.le]
      · refine ⟨(b, a), ⟨he, ⟨hbV, haV⟩, hadj.1.symm⟩, ?_⟩
        rw [ha_idx, hb_idx, min_eq_right h1.le, max_eq_left h1.le]
  ext x
  rw [EuclideanSteinerInstance.toTerminals, List.mem_toFinset, List.mem_map,
    unitGraphEdgeTerminals_eq_image, Finset.mem_image]
  simp only [_root_.SimpleGraph.mem_edgeFinset]
  constructor
  · rintro ⟨vec, hvec, rfl⟩
    change vec ∈ (normalizedEdgeIndices G).map fun p ↦ edgeIndicatorVec n p.1 p.2 at hvec
    obtain ⟨⟨i, j⟩, hp, rfl⟩ := List.mem_map.mp hvec
    obtain ⟨h1, h2, hadj⟩ := (hmem_norm (i, j)).mp hp
    refine ⟨s(⟨i, lt_trans h1 h2⟩, ⟨j, h2⟩), hadj, ?_⟩
    rw [sym2UnitEdgeCharVec_mk]
    exact (decodeSteinerPoint_edgeIndicatorVec h1 h2).symm
  · rintro ⟨e, he_adj, rfl⟩
    induction e using Sym2.ind with
    | _ k₁ k₂ =>
      have hk_ne : k₁.val ≠ k₂.val :=
        fun h ↦ ((finInducedGraph G).ne_of_adj he_adj) (Fin.ext h)
      rcases lt_or_gt_of_ne hk_ne with hlt | hgt
      · refine ⟨edgeIndicatorVec n k₁.val k₂.val, ?_, ?_⟩
        · exact List.mem_map.mpr
            ⟨(k₁.val, k₂.val), (hmem_norm (k₁.val, k₂.val)).mpr ⟨hlt, k₂.isLt, he_adj⟩, rfl⟩
        · rw [sym2UnitEdgeCharVec_mk]
          exact decodeSteinerPoint_edgeIndicatorVec hlt k₂.isLt
      · refine ⟨edgeIndicatorVec n k₂.val k₁.val, ?_, ?_⟩
        · exact List.mem_map.mpr
            ⟨(k₂.val, k₁.val), (hmem_norm (k₂.val, k₁.val)).mpr ⟨hgt, k₁.isLt, he_adj.symm⟩, rfl⟩
        · rw [sym2UnitEdgeCharVec_mk, unitEdgeCharVec_comm k₁ k₂]
          exact decodeSteinerPoint_edgeIndicatorVec hgt k₁.isLt

/-- Terminal cardinality of `graphToSteinerInstance G` equals `G.induced.edgeFinset.card`. -/
theorem card_toTerminals_graphToSteinerInstance (G : Cslib.Complexity.Graph) :
    (graphToSteinerInstance G).toTerminals.card = G.induced.edgeFinset.card := by
  classical
  rw [toTerminals_graphToSteinerInstance_eq, card_unitGraphEdgeTerminals]
  let eV : Fin (graphToSteinerInstance G).dim ≃ {v // v ∈ G.vertices} := dedupVertexEquiv G
  refine Finset.card_bij (fun e _ ↦ e.map eV)
    (fun e he ↦ ?_) (fun e₁ _ e₂ _ h ↦ Sym2.map.injective eV.injective h)
    (fun e he ↦ ?_)
  · rw [_root_.SimpleGraph.mem_edgeFinset] at he ⊢
    induction e using Sym2.ind with
    | _ u w => exact he
  · refine ⟨e.map eV.symm, ?_, ?_⟩
    · rw [_root_.SimpleGraph.mem_edgeFinset] at he ⊢
      induction e using Sym2.ind with
      | _ u w =>
        change s(eV.symm u, eV.symm w) ∈ (finInducedGraph G).edgeSet
        rw [_root_.SimpleGraph.mem_edgeSet] at he ⊢
        change G.induced.Adj (eV (eV.symm u)) (eV (eV.symm w))
        simpa only [Equiv.apply_symm_apply] using he
    · induction e using Sym2.ind with
      | _ u w =>
        change s(eV (eV.symm u), eV (eV.symm w)) = s(u, w)
        simp only [Equiv.apply_symm_apply]

private lemma cliqueFree_finInducedGraph {G : Cslib.Complexity.Graph}
    (htf : G.induced.CliqueFree 3) : (finInducedGraph G).CliqueFree 3 := by
  intro t ht
  rw [_root_.SimpleGraph.isNClique_iff] at ht
  refine htf (t.map (dedupVertexEquiv G).toEmbedding) ?_
  rw [_root_.SimpleGraph.isNClique_iff]
  refine ⟨?_, (Finset.card_map _).trans ht.2⟩
  intro u hu w hw huw
  obtain ⟨k₁, hk₁, rfl⟩ := Finset.mem_map.mp hu
  obtain ⟨k₂, hk₂, rfl⟩ := Finset.mem_map.mp hw
  exact ht.1 hk₁ hk₂ fun h ↦ huw (congrArg (dedupVertexEquiv G) h)

/-- For every triangle-free graph `G`, `(graphToSteinerInstance G).toTerminals` forms a regular unit
simplicial complex whose `simplexPartitionNumber` equals `G.vertexCoverNum`. -/
theorem isRegularUnitSimplicialComplex_and_partitionNumber_graphToSteinerInstance
    {G : Cslib.Complexity.Graph} (htf : G.induced.CliqueFree 3) :
    IsRegularUnitSimplicialComplex (graphToSteinerInstance G).toTerminals ∧
      simplexPartitionNumber (graphToSteinerInstance G).toTerminals = G.vertexCoverNum := by
  classical
  have htf_fin : (finInducedGraph G).CliqueFree 3 := cliqueFree_finInducedGraph htf
  rw [toTerminals_graphToSteinerInstance_eq]
  refine ⟨isRegularUnitSimplicialComplex_unitGraphEdgeTerminals (finInducedGraph G),
    le_antisymm ?_ ?_⟩
  · obtain ⟨S, hSV, hScov, hScard⟩ :=
      Cslib.Complexity.mem_VertexCover_iff_mk.mp G.vertexCoverNum_mem_VertexCover
    let C_fin : Finset (Fin (graphToSteinerInstance G).dim) :=
      Finset.univ.filter fun k ↦ (dedupVertexEquiv G k).1 ∈ S
    have hcov_fin : ∀ k₁ k₂, (finInducedGraph G).Adj k₁ k₂ → k₁ ∈ C_fin ∨ k₂ ∈ C_fin := by
      intro k₁ k₂ hadj
      change G.induced.Adj (dedupVertexEquiv G k₁) (dedupVertexEquiv G k₂) at hadj
      rw [Graph.induced_adj] at hadj
      rcases hScov _ (dedupVertexEquiv G k₁).2 _ (dedupVertexEquiv G k₂).2 hadj with h1 | h2
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ k₁, h1⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ k₂, h2⟩)
    have hcard_le : C_fin.card ≤ S.card := by
      refine Finset.card_le_card_of_injOn (fun k ↦ (dedupVertexEquiv G k).1)
        (fun k hk ↦ (Finset.mem_filter.mp hk).2) fun k₁ _ k₂ _ heq ↦ ?_
      exact (dedupVertexEquiv G).injective (Subtype.ext heq)
    exact (simplexPartitionNumber_unitGraphEdgeTerminals_le_of_vertexCover
      (finInducedGraph G) hcov_fin).trans (hcard_le.trans hScard.le)
  · obtain ⟨C_fin, hcov_fin, hC_le⟩ :=
      exists_vertexCover_card_le_simplexPartitionNumber htf_fin
    let S : Finset ℕ := C_fin.image fun k ↦ (dedupVertexEquiv G k).1
    have hSV : ∀ v ∈ S, v ∈ G.vertices := by
      intro v hv
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hv
      exact (dedupVertexEquiv G k).2
    have hScov : ∀ u ∈ G.vertices, ∀ w ∈ G.vertices,
        G.toSimpleGraph.Adj u w → u ∈ S ∨ w ∈ S := by
      intro u hu w hw hadj
      let k₁ := (dedupVertexEquiv G).symm ⟨u, hu⟩
      let k₂ := (dedupVertexEquiv G).symm ⟨w, hw⟩
      have hadj_fin : (finInducedGraph G).Adj k₁ k₂ := by
        change G.induced.Adj (dedupVertexEquiv G k₁) (dedupVertexEquiv G k₂)
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, Graph.induced_adj]
        exact hadj
      rcases hcov_fin k₁ k₂ hadj_fin with h1 | h2
      · refine Or.inl ?_
        have : (dedupVertexEquiv G k₁).1 = u :=
          congrArg Subtype.val ((dedupVertexEquiv G).apply_symm_apply ⟨u, hu⟩)
        exact this ▸ Finset.mem_image_of_mem _ h1
      · refine Or.inr ?_
        have : (dedupVertexEquiv G k₂).1 = w :=
          congrArg Subtype.val ((dedupVertexEquiv G).apply_symm_apply ⟨w, hw⟩)
        exact this ▸ Finset.mem_image_of_mem _ h2
    have hS_le_V : S.card ≤ G.vertices.toFinset.card :=
      Finset.card_le_card fun v hv ↦ List.mem_toFinset.mpr (hSV v hv)
    have hmem_VC : (⟨G, S.card⟩ : VertexCoverInstance) ∈ VertexCover :=
      Cslib.Complexity.mem_VertexCover_iff_exists_card_le_mk.mpr ⟨hS_le_V, S, hSV, hScov, le_rfl⟩
    exact (Graph.vertexCoverNum_le_of_mem_VertexCover hmem_VC).trans
      (Finset.card_image_le.trans hC_le)

/-- Literal Conjecture A.1 (`SimplicialComplexSteinerTreesConjecture`) implies the weakened
graph-edge conjecture `GraphEdgeSimplicialComplexSteinerTreesConjecture`. -/
theorem simplicialComplexConjecture_implies_graphEdgeConjecture
    (hconj : SimplicialComplexSteinerTreesConjecture) :
    GraphEdgeSimplicialComplexSteinerTreesConjecture := by
  intro r α hr0 hr1 hα0 hα1
  obtain ⟨s, β, M, hs, hβ, hM1, hbounds⟩ := hconj r α hr0 hr1 hα0 hα1
  exact ⟨s, β, M, hs, hβ, hM1, fun n G _ hM_card ↦
    hbounds n (unitGraphEdgeTerminals G)
      (isRegularUnitSimplicialComplex_unitGraphEdgeTerminals G) hM_card⟩

/-- **Theorem A.2 (Fixed `(r, α)` Gap Version; `arxiv.tex:846-848, 888`)**:
given `r ∈ (0, 1)` and `α > 0` witnessing `NP`-hardness of `GapTriangleFreeEdgeVertexCover r α M₀`,
the single-parameter gap property `GraphEdgeSteinerGapProperty r α` implies that there exist
constants `s > 0` and `β > 0` for which `GapEuclideanSteinerTree s β` is `PromiseProblem.NPHard`
under `encEuclideanSteinerInstance`. -/
theorem thm_A_2_apx_hardness_of_graphEdge_gap {r α : ℝ}
    (hr0 : 0 < r) (hα0 : 0 < α)
    (hhard : ∀ M₀ : ℕ, PromiseProblem.NPHard encGraph (GapTriangleFreeEdgeVertexCover r α M₀))
    (hgap : GraphEdgeSteinerGapProperty r α) :
    ∃ s β : ℝ, 0 < s ∧ 0 < β ∧
      PromiseProblem.NPHard encEuclideanSteinerInstance (GapEuclideanSteinerTree s β) := by
  obtain ⟨s, β, M, hs, hβ, hM1, hbounds⟩ := hgap
  refine ⟨s, β, hs, hβ, ?_⟩
  have hred : PromiseProblem.PolyTimeReducible encGraph encEuclideanSteinerInstance
      (GapTriangleFreeEdgeVertexCover r α M) (GapEuclideanSteinerTree s β) := by
    refine ⟨graphToSteinerInstance, isPolyTime_graphToSteinerInstance,
      fun G hG ↦ ?_, fun G hG ↦ ?_⟩
    · obtain ⟨hvc_le, htf, _, hM_edges⟩ :=
        PaperLib.Complexity.mem_yes_gapTriangleFreeEdgeVertexCover.mp hG
      obtain ⟨_, hpart_eq⟩ :=
        isRegularUnitSimplicialComplex_and_partitionNumber_graphToSteinerInstance htf
      have hcard := card_toTerminals_graphToSteinerInstance G
      have hM_card : M ≤ (graphToSteinerInstance G).toTerminals.card := by
        rw [hcard]; exact (le_max_right 1 M).trans hM_edges
      have h1_card : 1 ≤ (graphToSteinerInstance G).toTerminals.card := hM1.trans hM_card
      have hpart_le :
          (simplexPartitionNumber (unitGraphEdgeTerminals (finInducedGraph G)) : ℝ) ≤
            r * ((unitGraphEdgeTerminals (finInducedGraph G)).card : ℝ) := by
        rw [← toTerminals_graphToSteinerInstance_eq, hpart_eq, hcard]; exact hvc_le
      have hM_ge : M ≤ (unitGraphEdgeTerminals (finInducedGraph G)).card := by
        rwa [← toTerminals_graphToSteinerInstance_eq]
      have hcost := (hbounds _ (finInducedGraph G) (cliqueFree_finInducedGraph htf) hM_ge).1
        hpart_le
      rw [← toTerminals_graphToSteinerInstance_eq] at hcost
      exact ⟨hcost, h1_card⟩
    · obtain ⟨hvc_ge, htf, _, hM_edges⟩ :=
        (PaperLib.Complexity.mem_no_gapTriangleFreeEdgeVertexCover hr0 hα0).mp hG
      obtain ⟨_, hpart_eq⟩ :=
        isRegularUnitSimplicialComplex_and_partitionNumber_graphToSteinerInstance htf
      have hcard := card_toTerminals_graphToSteinerInstance G
      have hM_card : M ≤ (graphToSteinerInstance G).toTerminals.card := by
        rw [hcard]; exact (le_max_right 1 M).trans hM_edges
      have h1_card : 1 ≤ (graphToSteinerInstance G).toTerminals.card := hM1.trans hM_card
      have hpart_ge :
          (1 + α) * r * ((unitGraphEdgeTerminals (finInducedGraph G)).card : ℝ) ≤
            (simplexPartitionNumber (unitGraphEdgeTerminals (finInducedGraph G)) : ℝ) := by
        rw [← toTerminals_graphToSteinerInstance_eq, hpart_eq, hcard]; exact hvc_ge
      have hM_ge : M ≤ (unitGraphEdgeTerminals (finInducedGraph G)).card := by
        rwa [← toTerminals_graphToSteinerInstance_eq]
      have hcost := (hbounds _ (finInducedGraph G) (cliqueFree_finInducedGraph htf) hM_ge).2
        hpart_ge
      rw [← toTerminals_graphToSteinerInstance_eq] at hcost
      rw [mem_no_gapEuclideanSteinerTree hs hβ]
      exact ⟨hcost, h1_card⟩
  exact (hhard M).trans hred

/-- **Theorem A.2 (`arxiv.tex:846-848, 888`)**:
assuming the weakened graph-edge conjecture `GraphEdgeSimplicialComplexSteinerTreesConjecture`,
there exist constants `s > 0` and `β > 0` (witnessing constant approximation ratio `1 + β > 1`)
for which `GapEuclideanSteinerTree s β` is `PromiseProblem.NPHard` under
`encEuclideanSteinerInstance`. -/
theorem thm_A_2_apx_hardness_of_graphEdge_conjecture
    (hconj : GraphEdgeSimplicialComplexSteinerTreesConjecture) :
    ∃ s β : ℝ, 0 < s ∧ 0 < β ∧
      PromiseProblem.NPHard encEuclideanSteinerInstance (GapEuclideanSteinerTree s β) := by
  obtain ⟨r, α, hr0, hr1, hα0, hα1, hhard⟩ := exists_npHard_gapTriangleFreeEdgeVertexCover
  exact thm_A_2_apx_hardness_of_graphEdge_gap hr0 hα0 hhard (hconj r α hr0 hr1 hα0 hα1)

/-- **Theorem A.2 (`P ≠ NP` Corollary, `arxiv.tex:846-848, 888`)**:
assuming `GraphEdgeSimplicialComplexSteinerTreesConjecture` and `P ≠ NP`, there exist constants
`s > 0` and `β > 0` such that `GapEuclideanSteinerTree s β ∉ PromiseP encEuclideanSteinerInstance`.
-/
theorem thm_A_2_notMem_PromiseP_of_graphEdge_conjecture
    (hconj : GraphEdgeSimplicialComplexSteinerTreesConjecture)
    {γ : Type} {enc : γ ↪ List Bool} (hPNP : P enc ≠ NP enc) :
    ∃ s β : ℝ, 0 < s ∧ 0 < β ∧
      GapEuclideanSteinerTree s β ∉ PromiseP encEuclideanSteinerInstance := by
  obtain ⟨s, β, hs, hβ, hhard⟩ := thm_A_2_apx_hardness_of_graphEdge_conjecture hconj
  exact ⟨s, β, hs, hβ, hhard.notMem_PromiseP hPNP⟩

/-- **Theorem A.2 (Literal Conjecture Corollary, `arxiv.tex:846-848`)**:
corollary of `thm_A_2_apx_hardness_of_graphEdge_conjecture` under
`SimplicialComplexSteinerTreesConjecture`. (Note that `SimplicialComplexSteinerTreesConjecture` is
itself disproved in `simplicialComplexSteinerTreesConjecture_disproof`, so
`thm_A_2_apx_hardness_of_graphEdge_conjecture` is the non-vacuous form.) -/
theorem thm_A_2_apx_hardness_of_simplicial_conjecture
    (hconj : SimplicialComplexSteinerTreesConjecture) :
    ∃ s β : ℝ, 0 < s ∧ 0 < β ∧
      PromiseProblem.NPHard encEuclideanSteinerInstance (GapEuclideanSteinerTree s β) :=
  thm_A_2_apx_hardness_of_graphEdge_conjecture
    (simplicialComplexConjecture_implies_graphEdgeConjecture hconj)

/-- **Theorem A.2 (`P ≠ NP` Corollary under Literal Conjecture, `arxiv.tex:846-848`)**:
corollary of `thm_A_2_notMem_PromiseP_of_graphEdge_conjecture`. -/
theorem thm_A_2_notMem_PromiseP_of_simplicial_conjecture
    (hconj : SimplicialComplexSteinerTreesConjecture)
    {γ : Type} {enc : γ ↪ List Bool} (hPNP : P enc ≠ NP enc) :
    ∃ s β : ℝ, 0 < s ∧ 0 < β ∧
      GapEuclideanSteinerTree s β ∉ PromiseP encEuclideanSteinerInstance :=
  thm_A_2_notMem_PromiseP_of_graphEdge_conjecture
    (simplicialComplexConjecture_implies_graphEdgeConjecture hconj) hPNP

/-- Non-vacuity witness for Appendix A: on the `3`-vertex triangle-free path `P₃`,
`graphToSteinerInstance` produces a `2`-terminal regular unit simplicial complex with
`simplexPartitionNumber = 1`. -/
theorem nonvacuity_appendix_A_path_graph :
    ∃ G : Cslib.Complexity.Graph,
      G.induced.CliqueFree 3 ∧
      (graphToSteinerInstance G).toTerminals.card = 2 ∧
      IsRegularUnitSimplicialComplex (graphToSteinerInstance G).toTerminals ∧
      simplexPartitionNumber (graphToSteinerInstance G).toTerminals = 1 := by
  let G : Cslib.Complexity.Graph := ⟨[0, 1, 2], [(0, 1), (1, 2)]⟩
  have htf : G.induced.CliqueFree 3 := by
    intro t ht
    rw [_root_.SimpleGraph.isNClique_iff] at ht
    obtain ⟨hclq, hcard⟩ := ht
    have h3 : Fintype.card {v // v ∈ G.vertices} = 3 := by
      rw [Graph.card_vertexSubtype]; decide
    have ht_univ : t = Finset.univ := Finset.eq_univ_of_card t (hcard.trans h3.symm)
    subst ht_univ
    have hadj : G.induced.Adj ⟨0, by decide⟩ ⟨2, by decide⟩ :=
      hclq (Finset.mem_univ _) (Finset.mem_univ _) (by decide)
    rw [Graph.induced_adj, Graph.toSimpleGraph_adj] at hadj
    simp [G] at hadj
  have hm : G.induced.edgeFinset.card = 2 := by
    let e01 : Sym2 {v // v ∈ G.vertices} := s(⟨0, by decide⟩, ⟨1, by decide⟩)
    let e12 : Sym2 {v // v ∈ G.vertices} := s(⟨1, by decide⟩, ⟨2, by decide⟩)
    have hset : ∀ (inst : Fintype G.induced.edgeSet),
        @_root_.SimpleGraph.edgeFinset _ G.induced inst = {e01, e12} := fun inst ↦ by
      ext e
      rw [@_root_.SimpleGraph.mem_edgeFinset _ G.induced e inst]
      induction e using Sym2.ind with
      | _ u w =>
        rw [_root_.SimpleGraph.mem_edgeSet]
        rcases u with ⟨u, hu⟩
        rcases w with ⟨w, hw⟩
        simp only [G, List.mem_cons, List.not_mem_nil, or_false] at hu hw
        rw [Graph.induced_adj, Graph.toSimpleGraph_adj]
        rcases hu with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl <;>
          simp [G, e01, e12]
    rw [hset _, Finset.card_pair (by simp [e01, e12])]
  obtain ⟨hcomplex, hpart⟩ :=
    isRegularUnitSimplicialComplex_and_partitionNumber_graphToSteinerInstance htf
  have hvc_le1 : G.vertexCoverNum ≤ 1 := by
    have hvc : (⟨G, 1⟩ : VertexCoverInstance) ∈ VertexCover := by
      rw [Cslib.Complexity.mem_VertexCover_iff]
      refine ⟨{1}, fun v hv ↦ by simp at hv; simp [G, hv], fun u _ v _ hadj ↦ ?_, by simp⟩
      rw [Graph.toSimpleGraph_adj] at hadj
      rcases hadj.2 with h | h <;>
        simp only [G, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h <;>
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    exact Graph.vertexCoverNum_le_of_mem_VertexCover hvc
  have hvc_ge1 : 1 ≤ G.vertexCoverNum := by
    obtain ⟨S, _, hScov, hScard⟩ :=
      Cslib.Complexity.mem_VertexCover_iff_mk.mp G.vertexCoverNum_mem_VertexCover
    have hadj01 : G.toSimpleGraph.Adj 0 1 := by
      rw [Graph.toSimpleGraph_adj]; simp [G]
    rcases hScov 0 (by decide) 1 (by decide) hadj01 with h0 | h1
    · rw [← hScard]; exact Finset.one_le_card.mpr ⟨0, h0⟩
    · rw [← hScard]; exact Finset.one_le_card.mpr ⟨1, h1⟩
  refine ⟨G, htf, ?_, hcomplex, by omega⟩
  rw [card_toTerminals_graphToSteinerInstance, hm]

end Papers.arxiv_2312_01252
