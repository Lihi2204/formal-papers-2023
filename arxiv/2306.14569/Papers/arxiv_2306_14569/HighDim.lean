module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kamalakar Karlapalem, "Scenic Routes in
   $R^d$", arXiv:2306.14569, https://arxiv.org/abs/2306.14569. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Papers.arxiv_2306_14569.Defs

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Data.Finset.Max
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Scenic Hyperplanes and Traversal Graphs in $\mathbb{R}^3$ and $\mathbb{R}^d$ (Sections 4 & 5)

Formalization of Sections 4 and 5 of *Scenic Routes in $R^d$* (`arXiv:2306.14569`), covering:

* Exact affine dimension of bisecting hyperplanes in `ℝ^d`: for distinct `r ≠ b`,
  `finrank ℝ (scenicBisector r b).direction = d - 1` (1D lines in `ℝ²`, 2D planes in `ℝ³`),
  together with a formalization-note counterexample (`scenicBisector_finrank_ne_dim`) showing
  that the dimension is `d - 1 ≠ d` (clarifying the off-by-one phrasing "$d$ dimensional
  hyperplane" in `paper.md:205`).
* Progressive intersection dimension theorem (`paper.md:191, 205`): `k` bisecting hyperplanes
  whose difference vectors `b i - r i` are linearly independent have nonempty intersection of
  affine dimension `d - k` (yielding 1D scenic lines and unique 0D scenic points in `ℝ³` and
  unique 0D scenic points for `k = d` in `ℝ^d`).
* Parallel bisector disjointness and disconnectedness of the hyperplane traversal graph
  (`paper.md:199, 205`).
* Verified descending-degree DFS traversal (`densestSpanningWalk`) proving that the densest
  hyperplane traversal covers every connected component (hence the entire graph when connected,
  `paper.md:207`), paired with a concrete 7-line `ℝ³` traversal-graph counterexample showing
  that a strictly/weakly degree-monotone walk without backtracking cannot cover every connected
  traversal graph.
-/

public section

namespace Papers.arxiv_2306_14569

open scoped RealInnerProductSpace

/-! ### Section 4 & 5.1: Dimension of Bisecting Hyperplanes and Progressive Intersections -/

/-- Exact dimension of a bisecting hyperplane in `ℝ^d`: for distinct `r ≠ b`,
`scenicBisector r b` has affine dimension `d - 1` (`paper.md:191, 205`). -/
theorem finrank_direction_scenicBisector {d : ℕ} {r b : EuclideanSpace ℝ (Fin d)}
    (hne : r ≠ b) : Module.finrank ℝ (scenicBisector r b).direction = d - 1 := by
  rw [direction_scenicBisector]
  have hv : b -ᵥ r ≠ 0 := vsub_ne_zero.mpr hne.symm
  have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ (b -ᵥ r))
  rw [finrank_span_singleton hv, finrank_euclideanSpace_fin] at hsum
  omega

/-- Specialization to `ℝ²` (`paper.md:25`): the perpendicular bisector of two distinct planar
points is 1-dimensional (a scenic line). -/
theorem finrank_direction_scenicBisector_2D {r b : EuclideanSpace ℝ (Fin 2)} (hne : r ≠ b) :
    Module.finrank ℝ (scenicBisector r b).direction = 1 :=
  finrank_direction_scenicBisector hne

/-- Specialization to `ℝ³` (`paper.md:191`): the bisecting plane of two distinct points in
3D space is 2-dimensional (a scenic plane). -/
theorem finrank_direction_scenicBisector_3D {r b : EuclideanSpace ℝ (Fin 3)} (hne : r ≠ b) :
    Module.finrank ℝ (scenicBisector r b).direction = 2 :=
  finrank_direction_scenicBisector hne

/-- Formalization-note disproof (`paper.md:205`): in `ℝ^d` with `d ≥ 1`, the bisecting
hyperplane of two distinct points `r ≠ b` has dimension `d - 1`, never `d` (clarifying the
off-by-one "$d$ dimensional hyperplane" phrasing in Section 5). -/
theorem scenicBisector_finrank_ne_dim {d : ℕ} (hd : 1 ≤ d) {r b : EuclideanSpace ℝ (Fin d)}
    (hne : r ≠ b) : Module.finrank ℝ (scenicBisector r b).direction ≠ d := by
  rw [finrank_direction_scenicBisector hne]
  omega

/-- Concrete non-degenerate `ℝ³` witness for `scenicBisector_finrank_ne_dim`. -/
theorem scenicBisector_finrank_3D_witness :
    ∃ r b : EuclideanSpace ℝ (Fin 3),
      r ≠ b ∧ Module.finrank ℝ (scenicBisector r b).direction = 2 ∧
      Module.finrank ℝ (scenicBisector r b).direction ≠ 3 := by
  let r : EuclideanSpace ℝ (Fin 3) := !₂[(0 : ℝ), 0, 0]
  let b : EuclideanSpace ℝ (Fin 3) := !₂[(2 : ℝ), 0, 0]
  have hne : r ≠ b := by
    intro h
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) h
    norm_num [r, b] at h0
  exact ⟨r, b, hne, finrank_direction_scenicBisector_3D hne,
    scenicBisector_finrank_ne_dim (by norm_num) hne⟩

/-- Helper linear map `x ↦ (i ↦ ⟪x, v i⟫)` into `EuclideanSpace ℝ (Fin k)`. -/
private noncomputable def innerEvalMap {d k : ℕ} (v : Fin k → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin k) where
  toFun x := WithLp.toLp 2 (fun i ↦ ⟪x, v i⟫)
  map_add' x y := by
    ext i
    simp [inner_add_left]
  map_smul' c x := by
    ext i
    simp [inner_smul_left]

private theorem innerEvalMap_surjective_of_linearIndependent {d k : ℕ}
    {v : Fin k → EuclideanSpace ℝ (Fin d)} (hli : LinearIndependent ℝ v) :
    Function.Surjective (innerEvalMap v) := by
  rw [← LinearMap.range_eq_top]
  have horth : (LinearMap.range (innerEvalMap v))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro c hc
    have hsum_zero : ∀ x : EuclideanSpace ℝ (Fin d), ⟪x, ∑ i : Fin k, c i • v i⟫ = 0 := by
      intro x
      have hcx : ⟪innerEvalMap v x, c⟫ = 0 := hc (innerEvalMap v x) ⟨x, rfl⟩
      have hcalc : ⟪innerEvalMap v x, c⟫ = ⟪x, ∑ i : Fin k, c i • v i⟫ := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, inner_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [inner_smul_right, star_trivial, innerEvalMap]
        simp
      linarith
    have hcomb : ∑ i : Fin k, c i • v i = 0 := by
      have hself := hsum_zero (∑ i : Fin k, c i • v i)
      exact inner_self_eq_zero.mp hself
    have hc0 : ∀ i, c i = 0 := (Fintype.linearIndependent_iff.mp hli) (fun i ↦ c i) hcomb
    ext i
    exact hc0 i
  have hfin := Submodule.finrank_add_finrank_orthogonal (LinearMap.range (innerEvalMap v))
  rw [horth, finrank_bot, add_zero] at hfin
  exact Submodule.eq_top_of_finrank_eq hfin

private theorem iInf_orthogonal_span_singleton {d k : ℕ}
    (v : Fin k → EuclideanSpace ℝ (Fin d)) :
    (⨅ i : Fin k, (ℝ ∙ v i)ᗮ) = (Submodule.span ℝ (Set.range v))ᗮ := by
  ext x
  simp only [Submodule.mem_iInf, Submodule.mem_orthogonal]
  constructor
  · intro hx u hu
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨i, rfl⟩
      exact hx i (v i) (Submodule.subset_span (Set.mem_singleton (v i)))
    · simp
    · intro a b _ _ ha hb
      rw [inner_add_left, ha, hb, add_zero]
    · intro c a _ ha
      rw [inner_smul_left, ha, mul_zero]
  · intro hx i u hu
    rw [Submodule.mem_span_singleton] at hu
    rcases hu with ⟨c, rfl⟩
    rw [inner_smul_left, hx (v i) (Submodule.subset_span ⟨i, rfl⟩), mul_zero]

/-- Progressive intersection dimension theorem (`paper.md:191, 205`): given `k` red-blue pairs
`(r i, b i)` in `ℝ^d` whose difference vectors `b i - r i` are linearly independent, the
intersection `⨅ i, scenicBisector (r i) (b i)` is nonempty, consists of points simultaneously
scenic for all `k` pairs, and has affine dimension `d - k`. -/
theorem iInf_scenicBisector_nonempty_and_finrank {d k : ℕ}
    {r b : Fin k → EuclideanSpace ℝ (Fin d)}
    (hli : LinearIndependent ℝ (fun i ↦ b i - r i)) :
    ((⨅ i, scenicBisector (r i) (b i) : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))) :
        Set (EuclideanSpace ℝ (Fin d))).Nonempty ∧
      Module.finrank ℝ (⨅ i, scenicBisector (r i) (b i)).direction = d - k := by
  let v : Fin k → EuclideanSpace ℝ (Fin d) := fun i ↦ b i - r i
  let rhs : EuclideanSpace ℝ (Fin k) :=
    WithLp.toLp 2 (fun i ↦ (dist (r i) (b i)) ^ 2 / 2 + ⟪r i, v i⟫)
  obtain ⟨p, hp⟩ := innerEvalMap_surjective_of_linearIndependent hli rhs
  have hp_mem : ∀ i, p ∈ scenicBisector (r i) (b i) := by
    intro i
    rw [mem_scenicBisector_iff_inner_eq, vsub_eq_sub, vsub_eq_sub]
    have hi := congrArg (fun z : EuclideanSpace ℝ (Fin k) ↦ z i) hp
    simp only [innerEvalMap, LinearMap.coe_mk, AddHom.coe_mk, rhs] at hi
    rw [inner_sub_left]
    linarith
  have hp_iInf : p ∈ ⨅ i, scenicBisector (r i) (b i) :=
    (AffineSubspace.mem_iInf_iff _ p).mpr hp_mem
  refine ⟨⟨p, hp_iInf⟩, ?_⟩
  rw [AffineSubspace.direction_iInf_of_mem _ p hp_mem]
  have hdir : (⨅ i, (scenicBisector (r i) (b i)).direction) =
      (Submodule.span ℝ (Set.range v))ᗮ := by
    have hstep : (⨅ i, (scenicBisector (r i) (b i)).direction) = ⨅ i, (ℝ ∙ v i)ᗮ := by
      congr 1
      ext i
      rw [direction_scenicBisector, vsub_eq_sub]
    rw [hstep, iInf_orthogonal_span_singleton]
  rw [hdir]
  have hsum := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ (Set.range v))
  rw [finrank_span_eq_card hli, Fintype.card_fin, finrank_euclideanSpace_fin] at hsum
  omega

/-- Every point in the intersection `⨅ i, scenicBisector (r i) (b i)` is simultaneously scenic
for all `k` pairs `(r i, b i)` (`paper.md:205`). -/
theorem isScenicPointFor_of_mem_iInf_scenicBisector {d k : ℕ}
    {r b : Fin k → EuclideanSpace ℝ (Fin d)} {p : EuclideanSpace ℝ (Fin d)}
    (hp : p ∈ ⨅ i, scenicBisector (r i) (b i)) (i : Fin k) :
    IsScenicPointFor (r i) (b i) p :=
  isScenicPointFor_iff_mem_scenicBisector.mpr ((AffineSubspace.mem_iInf_iff _ p).mp hp i)

/-- Two non-parallel bisecting planes in `ℝ³` intersect in a nonempty 1-dimensional scenic line
(`paper.md:191`). -/
theorem two_nonparallel_planes_3D_inter_line
    {r b : Fin 2 → EuclideanSpace ℝ (Fin 3)}
    (hli : LinearIndependent ℝ (fun i ↦ b i - r i)) :
    ((⨅ i, scenicBisector (r i) (b i) : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))) :
        Set (EuclideanSpace ℝ (Fin 3))).Nonempty ∧
      Module.finrank ℝ (⨅ i, scenicBisector (r i) (b i)).direction = 1 :=
  iInf_scenicBisector_nonempty_and_finrank hli

/-- `d` bisecting hyperplanes in `ℝ^d` with linearly independent normal vectors intersect in a
unique 0-dimensional scenic point (`paper.md:191, 205`). -/
theorem d_indep_hyperplanes_inter_unique_point {d : ℕ}
    {r b : Fin d → EuclideanSpace ℝ (Fin d)}
    (hli : LinearIndependent ℝ (fun i ↦ b i - r i)) :
    ∃! p : EuclideanSpace ℝ (Fin d), ∀ i, p ∈ scenicBisector (r i) (b i) := by
  obtain ⟨⟨p, hp⟩, hdim⟩ := iInf_scenicBisector_nonempty_and_finrank hli
  rw [Nat.sub_self] at hdim
  have hbot : (⨅ i, scenicBisector (r i) (b i)).direction = ⊥ :=
    Submodule.finrank_eq_zero.mp hdim
  refine ⟨p, (AffineSubspace.mem_iInf_iff _ p).mp hp, fun q hq ↦ ?_⟩
  have hq_iInf : q ∈ ⨅ i, scenicBisector (r i) (b i) := (AffineSubspace.mem_iInf_iff _ q).mpr hq
  have hvsub : q -ᵥ p ∈ (⨅ i, scenicBisector (r i) (b i)).direction :=
    AffineSubspace.vsub_mem_direction hq_iInf hp
  rw [hbot, Submodule.mem_bot] at hvsub
  exact vsub_eq_zero_iff_eq.mp hvsub

/-- Three bisecting planes in `ℝ³` with linearly independent normals intersect in a unique
scenic point (`paper.md:191`). -/
theorem three_indep_planes_3D_inter_unique_point
    {r b : Fin 3 → EuclideanSpace ℝ (Fin 3)}
    (hli : LinearIndependent ℝ (fun i ↦ b i - r i)) :
    ∃! p : EuclideanSpace ℝ (Fin 3), ∀ i, p ∈ scenicBisector (r i) (b i) :=
  d_indep_hyperplanes_inter_unique_point hli

/-! ### Section 5.2: Parallel Bisectors and Disconnected Traversal Graphs -/

/-- Two bisecting hyperplanes with linearly independent normal vectors always intersect. -/
theorem scenicBisector_inter_nonempty_of_linearIndependent {d : ℕ}
    {r₁ b₁ r₂ b₂ : EuclideanSpace ℝ (Fin d)}
    (hli : LinearIndependent ℝ ![b₁ - r₁, b₂ - r₂]) :
    ((scenicBisector r₁ b₁ : Set (EuclideanSpace ℝ (Fin d))) ∩
      (scenicBisector r₂ b₂ : Set (EuclideanSpace ℝ (Fin d)))).Nonempty := by
  have hli' : LinearIndependent ℝ (fun i : Fin 2 ↦ ![b₁, b₂] i - ![r₁, r₂] i) := by
    convert hli using 1
    ext i
    fin_cases i <;> rfl
  obtain ⟨⟨p, hp⟩, _⟩ := iInf_scenicBisector_nonempty_and_finrank hli'
  have hp' := (AffineSubspace.mem_iInf_iff _ p).mp hp
  exact ⟨p, hp' 0, hp' 1⟩

/-- Distinct parallel bisecting hyperplanes are disjoint (`paper.md:199, 205`). -/
theorem disjoint_scenicBisector_of_parallel {d : ℕ}
    {r₁ b₁ r₂ b₂ : EuclideanSpace ℝ (Fin d)} {c : ℝ} (hc : c ≠ 0)
    (hpar : b₂ - r₂ = c • (b₁ - r₁))
    (hne : scenicBisector r₁ b₁ ≠ scenicBisector r₂ b₂) :
    Disjoint (scenicBisector r₁ b₁ : Set (EuclideanSpace ℝ (Fin d)))
      (scenicBisector r₂ b₂ : Set (EuclideanSpace ℝ (Fin d))) := by
  rw [Set.disjoint_left]
  intro p hp₁ hp₂
  apply hne
  ext q
  have hmem₁ : q ∈ scenicBisector r₁ b₁ ↔ ⟪q - p, b₁ - r₁⟫ = 0 := by
    rw [mem_scenicBisector_iff_inner_eq, vsub_eq_sub, vsub_eq_sub]
    have hp₁' := (mem_scenicBisector_iff_inner_eq).mp hp₁
    rw [vsub_eq_sub, vsub_eq_sub] at hp₁'
    have hdiff : ⟪q - r₁, b₁ - r₁⟫ - ⟪p - r₁, b₁ - r₁⟫ = ⟪q - p, b₁ - r₁⟫ := by
      rw [← inner_sub_left]
      congr 1
      abel
    constructor <;> intro h <;> linarith
  have hmem₂ : q ∈ scenicBisector r₂ b₂ ↔ ⟪q - p, b₂ - r₂⟫ = 0 := by
    rw [mem_scenicBisector_iff_inner_eq, vsub_eq_sub, vsub_eq_sub]
    have hp₂' := (mem_scenicBisector_iff_inner_eq).mp hp₂
    rw [vsub_eq_sub, vsub_eq_sub] at hp₂'
    have hdiff : ⟪q - r₂, b₂ - r₂⟫ - ⟪p - r₂, b₂ - r₂⟫ = ⟪q - p, b₂ - r₂⟫ := by
      rw [← inner_sub_left]
      congr 1
      abel
    constructor <;> intro h <;> linarith
  rw [hmem₁, hmem₂, hpar, inner_smul_right, mul_eq_zero]
  simp only [hc, false_or]

/-- For every `d ≥ 1`, there exist two bisecting hyperplanes in `ℝ^d` whose traversal graph is
disconnected (`paper.md:199, 205`). -/
theorem exists_disconnected_hyperplaneTraversalGraph {d : ℕ} (hd : 1 ≤ d) :
    ∃ r b : Fin 2 → EuclideanSpace ℝ (Fin d),
      r 0 ≠ b 0 ∧ r 1 ≠ b 1 ∧
      ¬ (hyperplaneTraversalGraph (fun i ↦ scenicBisector (r i) (b i))).Connected := by
  let i₀ : Fin d := ⟨0, hd⟩
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i₀ (1 : ℝ)
  let r : Fin 2 → EuclideanSpace ℝ (Fin d) := ![0, (2 : ℝ) • e₀]
  let b : Fin 2 → EuclideanSpace ℝ (Fin d) := ![(2 : ℝ) • e₀, (4 : ℝ) • e₀]
  have he₀ : e₀ ≠ 0 := by
    intro h
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x i₀) h
    simp [e₀] at h0
  have hne0 : r 0 ≠ b 0 := by
    intro h
    simp only [r, b, Matrix.cons_val_zero] at h
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x i₀) h
    simp [e₀] at h0
  have hne1 : r 1 ≠ b 1 := by
    intro h
    simp only [r, b, Matrix.cons_val_one] at h
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x i₀) h
    simp [e₀] at h0
  refine ⟨r, b, hne0, hne1, ?_⟩
  have hdisj : Disjoint (scenicBisector (r 0) (b 0) : Set (EuclideanSpace ℝ (Fin d)))
      (scenicBisector (r 1) (b 1) : Set (EuclideanSpace ℝ (Fin d))) := by
    apply disjoint_scenicBisector_of_parallel (c := 1) one_ne_zero
    · change (4 : ℝ) • e₀ - (2 : ℝ) • e₀ = (1 : ℝ) • ((2 : ℝ) • e₀ - 0)
      module
    · intro heq
      have hmid : midpoint ℝ (r 0) (b 0) ∈ scenicBisector (r 1) (b 1) :=
        heq ▸ midpoint_mem_scenicBisector (r 0) (b 0)
      rw [mem_scenicBisector_iff_dist_eq] at hmid
      have hm : midpoint ℝ (r 0) (b 0) = e₀ := by
        change midpoint ℝ (0 : EuclideanSpace ℝ (Fin d)) ((2 : ℝ) • e₀) = e₀
        rw [midpoint_eq_smul_add, invOf_eq_inv, zero_add, smul_smul]
        norm_num
      rw [hm] at hmid
      have h1 : dist e₀ (r 1) = 1 := by
        change dist e₀ ((2 : ℝ) • e₀) = 1
        rw [dist_eq_norm]
        have hsub : e₀ - (2 : ℝ) • e₀ = (-1 : ℝ) • e₀ := by module
        rw [hsub, norm_smul, Real.norm_eq_abs, abs_neg, abs_one, one_mul]
        simp [e₀]
      have h2 : dist e₀ (b 1) = 3 := by
        change dist e₀ ((4 : ℝ) • e₀) = 3
        rw [dist_eq_norm]
        have hsub : e₀ - (4 : ℝ) • e₀ = (-3 : ℝ) • e₀ := by module
        rw [hsub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
        simp [e₀]
      linarith
  intro hconn
  have hreach : (hyperplaneTraversalGraph (fun i ↦ scenicBisector (r i) (b i))).Reachable 0 1 :=
    hconn 0 1
  obtain ⟨w⟩ := hreach
  cases w with
  | cons hadj _ =>
    rename_i v _
    rw [hyperplaneTraversalGraph_adj_iff] at hadj
    fin_cases v
    · exact hadj.1 rfl
    · exact Set.not_disjoint_iff_nonempty_inter.mpr hadj.2 hdisj

/-! ### Section 5.3: Densest Hyperplane Traversal Algorithm -/

section DensestTraversal

variable {V : Type*} [Fintype V]

/-- Pick a vertex of maximum degree in a finite nonempty graph (`paper.md:207`). -/
noncomputable def densestStartVertex (G : SimpleGraph V) [DecidableRel G.Adj] [Nonempty V] : V :=
  (Finset.univ.toList.mergeSort (fun a b ↦ G.degree b ≤ G.degree a)).head (by
    intro h
    have hlen := (List.mergeSort_perm Finset.univ.toList
      (fun a b ↦ decide (G.degree b ≤ G.degree a))).length_eq
    rw [h, List.length_nil, Finset.length_toList] at hlen
    exact Finset.univ_nonempty.ne_empty (Finset.card_eq_zero.mp hlen.symm))

private theorem densestStartVertex_is_max_degree (G : SimpleGraph V) [DecidableRel G.Adj]
    [Nonempty V] (v : V) : G.degree v ≤ G.degree (densestStartVertex G) := by
  let l := Finset.univ.toList.mergeSort (fun a b ↦ G.degree b ≤ G.degree a)
  have hsorted : l.Pairwise (fun a b ↦ decide (G.degree b ≤ G.degree a) = true) :=
    List.pairwise_mergeSort (le := fun a b ↦ decide (G.degree b ≤ G.degree a))
      (fun a b c hab hbc ↦ by
        simp only [decide_eq_true_eq] at hab hbc ⊢
        exact le_trans hbc hab)
      (fun a b ↦ by
        rw [Bool.or_eq_true]
        rcases le_total (G.degree b) (G.degree a) with h | h
        · exact Or.inl (decide_eq_true h)
        · exact Or.inr (decide_eq_true h))
      Finset.univ.toList
  have hv_mem : v ∈ l := by
    rw [List.Perm.mem_iff (List.mergeSort_perm _ _)]
    exact Finset.mem_toList.mpr (Finset.mem_univ v)
  have hne : l ≠ [] := by
    intro h
    rw [h] at hv_mem
    simp at hv_mem
  cases hl : l with
  | nil => exact absurd hl hne
  | cons h t =>
    have hhead : densestStartVertex G = h := by
      dsimp only [densestStartVertex]
      generalize_proofs hp
      change l.head hp = h
      simp [hl]
    rw [hhead]
    rw [hl] at hv_mem hsorted
    rcases List.mem_cons.mp hv_mem with rfl | hvt
    · exact le_rfl
    · have hrel := (List.pairwise_cons.mp hsorted).1 v hvt
      exact decide_eq_true_eq.mp hrel

/-- Maximum-degree property of `densestStartVertex G`: no vertex has strictly higher degree. -/
theorem degree_le_degree_densestStartVertex (G : SimpleGraph V) [DecidableRel G.Adj]
    [Nonempty V] (v : V) : G.degree v ≤ G.degree (densestStartVertex G) :=
  densestStartVertex_is_max_degree G v

/-- Neighbors of `u` in `G`, ordered in descending order of `G.degree`. -/
noncomputable def sortedNeighbors (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) : List V :=
  (G.neighborFinset u).toList.mergeSort (fun a b ↦ G.degree b ≤ G.degree a)

private theorem mem_sortedNeighbors_iff (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} :
    v ∈ sortedNeighbors G u ↔ G.Adj u v := by
  rw [sortedNeighbors, List.Perm.mem_iff (List.mergeSort_perm _ _), Finset.mem_toList,
    SimpleGraph.mem_neighborFinset]

/-- Recursive descending-degree depth-first traversal returning `(visited', closedWalkAtU)`. -/
private noncomputable def densestDfsAux [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (fuel : ℕ) → (u : V) → (visited : Finset V) → Finset V × G.Walk u u
  | 0, _, visited => (visited, .nil)
  | fuel + 1, u, visited =>
    let nbrs := sortedNeighbors G u
    nbrs.foldl
      (fun (acc : Finset V × G.Walk u u) (v : V) ↦
        if huv : G.Adj u v then
          if v ∈ acc.1 then acc
          else
            let res := densestDfsAux G fuel v (insert v acc.1)
            (res.1, acc.2.append (SimpleGraph.Walk.cons huv
              (res.2.append (SimpleGraph.Walk.cons huv.symm .nil))))
        else acc)
      (visited, .nil)

private theorem densestDfsAux_spec [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∀ (fuel : ℕ) (u : V) (visited : Finset V),
      (Finset.univ \ visited).card ≤ fuel →
      u ∈ visited →
      let res := densestDfsAux G fuel u visited
      visited ⊆ res.1 ∧
      (∀ x ∈ res.1, x ∈ visited ∨ x ∈ res.2.support) ∧
      (∀ x ∈ res.1, x ∉ visited → ∀ y, G.Adj x y → y ∈ res.1) ∧
      (∀ y, G.Adj u y → y ∈ res.1)
  | 0, u, visited, hfuel, _ => by
    have huniv : Finset.univ ⊆ visited := by
      have hcard : (Finset.univ \ visited).card = 0 := Nat.le_zero.mp hfuel
      exact Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hcard)
    refine ⟨Finset.Subset.refl _, fun x hx ↦ Or.inl hx,
      fun x _ hnot ↦ absurd (huniv (Finset.mem_univ x)) hnot,
      fun y _ ↦ huniv (Finset.mem_univ y)⟩
  | fuel + 1, u, visited, hfuel, hu => by
    dsimp only [densestDfsAux]
    -- Prove invariant along foldl over `l`
    suffices hfold : ∀ (l : List V) (acc : Finset V × G.Walk u u),
        visited ⊆ acc.1 →
        (∀ x ∈ acc.1, x ∈ visited ∨ x ∈ acc.2.support) →
        (∀ x ∈ acc.1, x ∉ visited → ∀ y, G.Adj x y → y ∈ acc.1) →
        let res := l.foldl
          (fun (acc : Finset V × G.Walk u u) (v : V) ↦
            if huv : G.Adj u v then
              if v ∈ acc.1 then acc
              else
                let r := densestDfsAux G fuel v (insert v acc.1)
                (r.1, acc.2.append (SimpleGraph.Walk.cons huv
                  (r.2.append (SimpleGraph.Walk.cons huv.symm .nil))))
            else acc)
          acc
        acc.1 ⊆ res.1 ∧
        (∀ x ∈ res.1, x ∈ visited ∨ x ∈ res.2.support) ∧
        (∀ x ∈ res.1, x ∉ visited → ∀ y, G.Adj x y → y ∈ res.1) ∧
        (∀ v ∈ l, G.Adj u v → v ∈ res.1) by
      have hres := hfold (sortedNeighbors G u) (visited, .nil)
        (Finset.Subset.refl _) (fun x hx ↦ Or.inl hx) (fun _ hx hnot ↦ absurd hx hnot)
      refine ⟨hres.1, hres.2.1, hres.2.2.1, fun y hy ↦
        hres.2.2.2 y ((mem_sortedNeighbors_iff G).mpr hy) hy⟩
    intro l
    induction l with
    | nil =>
      intro acc hsub hcov hclosed
      exact ⟨Finset.Subset.refl _, hcov, hclosed, fun _ hv _ ↦ by cases hv⟩
    | cons v tl ih =>
      intro acc hsub hcov hclosed
      dsimp only [List.foldl_cons]
      by_cases huv : G.Adj u v
      · simp only [huv, ↓reduceDIte]
        by_cases hv : v ∈ acc.1
        · simp only [hv, ↓reduceIte]
          have htl := ih acc hsub hcov hclosed
          refine ⟨htl.1, htl.2.1, htl.2.2.1, fun z hz hadj ↦ ?_⟩
          rcases List.mem_cons.mp hz with rfl | hztl
          · exact htl.1 hv
          · exact htl.2.2.2 z hztl hadj
        · simp only [hv, ↓reduceIte]
          have hcard_lt : (Finset.univ \ insert v acc.1).card < (Finset.univ \ acc.1).card := by
            apply Finset.card_lt_card
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨Finset.sdiff_subset_sdiff Finset.Subset.rfl (Finset.subset_insert v acc.1), ?_⟩
            intro heq
            have hv_in : v ∈ Finset.univ \ acc.1 :=
              Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩
            rw [← heq, Finset.mem_sdiff] at hv_in
            exact hv_in.2 (Finset.mem_insert_self v acc.1)
          have hcard_acc : (Finset.univ \ acc.1).card ≤ (Finset.univ \ visited).card :=
            Finset.card_le_card (Finset.sdiff_subset_sdiff Finset.Subset.rfl hsub)
          have hfuel' : (Finset.univ \ insert v acc.1).card ≤ fuel := by omega
          have hstep := densestDfsAux_spec G fuel v (insert v acc.1) hfuel'
            (Finset.mem_insert_self v acc.1)
          let r := densestDfsAux G fuel v (insert v acc.1)
          let acc' : Finset V × G.Walk u u :=
            (r.1, acc.2.append (SimpleGraph.Walk.cons huv
              (r.2.append (SimpleGraph.Walk.cons huv.symm .nil))))
          have hacc_sub : acc.1 ⊆ acc'.1 :=
            Finset.Subset.trans (Finset.subset_insert v acc.1) hstep.1
          have hvis_sub : visited ⊆ acc'.1 := Finset.Subset.trans hsub hacc_sub
          have hcov' : ∀ x ∈ acc'.1, x ∈ visited ∨ x ∈ acc'.2.support := by
            intro x hx
            rcases hstep.2.1 x hx with hxin | hxsup
            · rcases Finset.mem_insert.mp hxin with rfl | hxacc
              · right
                rw [SimpleGraph.Walk.support_append]
                apply List.mem_append_right
                simp only [SimpleGraph.Walk.support_cons, List.tail_cons]
                rw [SimpleGraph.Walk.support_append]
                exact List.mem_append_left _ (SimpleGraph.Walk.start_mem_support _)
              · rcases hcov x hxacc with hxv | hxacc_sup
                · exact Or.inl hxv
                · right
                  rw [SimpleGraph.Walk.support_append]
                  exact List.mem_append_left _ hxacc_sup
            · right
              rw [SimpleGraph.Walk.support_append]
              apply List.mem_append_right
              simp only [SimpleGraph.Walk.support_cons, List.tail_cons]
              rw [SimpleGraph.Walk.support_append]
              exact List.mem_append_left _ hxsup
          have hclosed' : ∀ x ∈ acc'.1, x ∉ visited → ∀ y, G.Adj x y → y ∈ acc'.1 := by
            intro x hx hxnot y hxy
            by_cases hxins : x ∈ insert v acc.1
            · rcases Finset.mem_insert.mp hxins with rfl | hxacc
              · exact hstep.2.2.2 y hxy
              · exact hacc_sub (hclosed x hxacc hxnot y hxy)
            · exact hstep.2.2.1 x hx hxins y hxy
          have htl := ih acc' hvis_sub hcov' hclosed'
          refine ⟨Finset.Subset.trans hacc_sub htl.1, htl.2.1, htl.2.2.1, fun z hz hadj ↦ ?_⟩
          rcases List.mem_cons.mp hz with rfl | hztl
          · exact htl.1 (hstep.1 (Finset.mem_insert_self z acc.1))
          · exact htl.2.2.2 z hztl hadj
      · simp only [huv, ↓reduceDIte]
        have htl := ih acc hsub hcov hclosed
        refine ⟨htl.1, htl.2.1, htl.2.2.1, fun z hz hadj ↦ ?_⟩
        rcases List.mem_cons.mp hz with rfl | hztl
        · exact absurd hadj huv
        · exact htl.2.2.2 z hztl hadj

/-- Densest-hyperplane closed traversal walk starting at a maximum-degree vertex
`densestStartVertex G` and exploring neighbors in descending degree order (`paper.md:207`). -/
noncomputable def densestSpanningWalk [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    [Nonempty V] : G.Walk (densestStartVertex G) (densestStartVertex G) :=
  (densestDfsAux G (Fintype.card V) (densestStartVertex G) {densestStartVertex G}).2

/-- Every vertex reachable from `densestStartVertex G` is visited by `densestSpanningWalk G`
(producing a partial scenic route covering the entire connected component, `paper.md:207`). -/
theorem mem_support_densestSpanningWalk_of_reachable [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [Nonempty V] {v : V} (hreach : G.Reachable (densestStartVertex G) v) :
    v ∈ (densestSpanningWalk G).support := by
  let u₀ := densestStartVertex G
  have hfuel : (Finset.univ \ ({u₀} : Finset V)).card ≤ Fintype.card V :=
    (Finset.card_le_card (Finset.sdiff_subset)).trans (by simp)
  have hspec := densestDfsAux_spec G (Fintype.card V) u₀ {u₀} hfuel (Finset.mem_singleton_self u₀)
  let res := densestDfsAux G (Fintype.card V) u₀ {u₀}
  have hclosed : ∀ x ∈ res.1, ∀ y, G.Adj x y → y ∈ res.1 := by
    intro x hx y hxy
    by_cases hxu : x = u₀
    · subst hxu
      exact hspec.2.2.2 y hxy
    · exact hspec.2.2.1 x hx (by simp [hxu]) y hxy
  have hv_in : v ∈ res.1 := by
    obtain ⟨w⟩ := hreach
    suffices hwalk : ∀ {a b : V}, G.Walk a b → a ∈ res.1 → b ∈ res.1 from
      hwalk w (hspec.1 (Finset.mem_singleton_self u₀))
    intro a b w' ha
    induction w' with
    | nil => exact ha
    | cons hadj _ ih => exact ih (hclosed _ ha _ hadj)
  rcases hspec.2.1 v hv_in with hv_eq | hv_sup
  · rw [Finset.mem_singleton.mp hv_eq]
    exact SimpleGraph.Walk.start_mem_support _
  · exact hv_sup

/-- Main connectivity theorem for the densest hyperplane traversal (`paper.md:207`): if a finite
nonempty traversal graph `G` is connected, then `densestSpanningWalk G` starts at a
maximum-degree node and generates a connected route visiting every node of `G`. -/
theorem densestSpanningWalk_covers_all_of_connected [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [Nonempty V] (hconn : G.Connected) :
    ∀ v : V, v ∈ (densestSpanningWalk G).support :=
  fun v ↦ mem_support_densestSpanningWalk_of_reachable G (hconn (densestStartVertex G) v)

end DensestTraversal

/-! ### Section 5.4: Formalization Note on Monotone-Degree Walks -/

/-- The 7 concrete lines in `ℝ³` whose intersection graph is the connected 7-vertex double-star
tree `0 - 2 - 3 - 4 - 5`, `1 - 2`, `4 - 6` (with max degree 3 at nodes `2` and `4` separated by
degree-2 bridge node `3`). -/
private noncomputable def doubleStarLines3D :
    Fin 7 → AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))
  | ⟨0, _⟩ => AffineSubspace.mk' !₂[(0 : ℝ), 0, 0] (ℝ ∙ !₂[(0 : ℝ), 0, 1])
  | ⟨1, _⟩ => AffineSubspace.mk' !₂[(1 : ℝ), 0, 0] (ℝ ∙ !₂[(0 : ℝ), 0, 1])
  | ⟨2, _⟩ => AffineSubspace.mk' !₂[(0 : ℝ), 0, 0] (ℝ ∙ !₂[(1 : ℝ), 0, 0])
  | ⟨3, _⟩ => AffineSubspace.mk' !₂[(2 : ℝ), 0, 0] (ℝ ∙ !₂[(0 : ℝ), 1, 0])
  | ⟨4, _⟩ => AffineSubspace.mk' !₂[(0 : ℝ), 1, 0] (ℝ ∙ !₂[(1 : ℝ), 0, 0])
  | ⟨5, _⟩ => AffineSubspace.mk' !₂[(0 : ℝ), 1, 0] (ℝ ∙ !₂[(0 : ℝ), 0, 1])
  | ⟨6, _⟩ => AffineSubspace.mk' !₂[(1 : ℝ), 1, 0] (ℝ ∙ !₂[(0 : ℝ), 0, 1])

private theorem mem_doubleStarLines3D_iff (i : Fin 7) (p : EuclideanSpace ℝ (Fin 3)) :
    p ∈ doubleStarLines3D i ↔
      match i with
      | ⟨0, _⟩ => p 0 = 0 ∧ p 1 = 0
      | ⟨1, _⟩ => p 0 = 1 ∧ p 1 = 0
      | ⟨2, _⟩ => p 1 = 0 ∧ p 2 = 0
      | ⟨3, _⟩ => p 0 = 2 ∧ p 2 = 0
      | ⟨4, _⟩ => p 1 = 1 ∧ p 2 = 0
      | ⟨5, _⟩ => p 0 = 0 ∧ p 1 = 1
      | ⟨6, _⟩ => p 0 = 1 ∧ p 1 = 1 := by
  fin_cases i <;>
    simp only [doubleStarLines3D, AffineSubspace.mem_mk', Submodule.mem_span_singleton,
      vsub_eq_sub] <;>
    constructor
  · rintro ⟨t, ht⟩
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) ht
    have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1) ht
    simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h0 h1
    constructor <;> linarith
  · rintro ⟨h0, h1⟩
    refine ⟨p 2, ?_⟩
    ext k
    fin_cases k <;> simp [h0, h1]
  · rintro ⟨t, ht⟩
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) ht
    have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1) ht
    simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h0 h1
    constructor <;> linarith
  · rintro ⟨h0, h1⟩
    refine ⟨p 2, ?_⟩
    ext k
    fin_cases k <;> simp [h0, h1]
  · rintro ⟨t, ht⟩
    have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1) ht
    have h2 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2) ht
    simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] at h1 h2
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    refine ⟨p 0, ?_⟩
    ext k
    fin_cases k <;> simp [h1, h2]
  · rintro ⟨t, ht⟩
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) ht
    have h2 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2) ht
    simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val] at h0 h2
    constructor <;> linarith
  · rintro ⟨h0, h2⟩
    refine ⟨p 1, ?_⟩
    ext k
    fin_cases k <;> simp [h0, h2]
  · rintro ⟨t, ht⟩
    have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1) ht
    have h2 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2) ht
    simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] at h1 h2
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    refine ⟨p 0, ?_⟩
    ext k
    fin_cases k <;> simp [h1, h2]
  · rintro ⟨t, ht⟩
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) ht
    have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1) ht
    simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h0 h1
    constructor <;> linarith
  · rintro ⟨h0, h1⟩
    refine ⟨p 2, ?_⟩
    ext k
    fin_cases k <;> simp [h0, h1]
  · rintro ⟨t, ht⟩
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) ht
    have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1) ht
    simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h0 h1
    constructor <;> linarith
  · rintro ⟨h0, h1⟩
    refine ⟨p 2, ?_⟩
    ext k
    fin_cases k <;> simp [h0, h1]

private def doubleStarAdj (i j : Fin 7) : Prop :=
  (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨
  (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨
  (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) ∨
  (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 3) ∨
  (i = 4 ∧ j = 5) ∨ (i = 5 ∧ j = 4) ∨
  (i = 4 ∧ j = 6) ∨ (i = 6 ∧ j = 4)

private theorem doubleStar_adj_iff (i j : Fin 7) :
    (hyperplaneTraversalGraph doubleStarLines3D).Adj i j ↔ doubleStarAdj i j := by
  rw [hyperplaneTraversalGraph_adj_iff]
  fin_cases i <;> fin_cases j <;> dsimp only <;> constructor
  all_goals
    first
    | (intro _; simp [doubleStarAdj]; done)
    | (intro h; exact absurd rfl h.1)
    | (intro h; simp [doubleStarAdj] at h; done)
    | (rintro ⟨_, p, hp1, hp2⟩
       rw [SetLike.mem_coe, mem_doubleStarLines3D_iff] at hp1 hp2
       rcases hp1 with ⟨_, _⟩
       rcases hp2 with ⟨_, _⟩
       linarith)
    | (intro _
       refine ⟨by decide, !₂[(0 : ℝ), 0, 0], ?_, ?_⟩ <;>
         rw [SetLike.mem_coe, mem_doubleStarLines3D_iff] <;> simp; done)
    | (intro _
       refine ⟨by decide, !₂[(1 : ℝ), 0, 0], ?_, ?_⟩ <;>
         rw [SetLike.mem_coe, mem_doubleStarLines3D_iff] <;> simp; done)
    | (intro _
       refine ⟨by decide, !₂[(2 : ℝ), 0, 0], ?_, ?_⟩ <;>
         rw [SetLike.mem_coe, mem_doubleStarLines3D_iff] <;> simp; done)
    | (intro _
       refine ⟨by decide, !₂[(2 : ℝ), 1, 0], ?_, ?_⟩ <;>
         rw [SetLike.mem_coe, mem_doubleStarLines3D_iff] <;> simp; done)
    | (intro _
       refine ⟨by decide, !₂[(0 : ℝ), 1, 0], ?_, ?_⟩ <;>
         rw [SetLike.mem_coe, mem_doubleStarLines3D_iff] <;> simp; done)
    | (intro _
       refine ⟨by decide, !₂[(1 : ℝ), 1, 0], ?_, ?_⟩ <;>
         rw [SetLike.mem_coe, mem_doubleStarLines3D_iff] <;> simp)

/-- Formalization-note counterexample (`paper.md:207`): there exists a concrete family of 7
affine lines in `ℝ³` whose hyperplane traversal graph `G` is connected, yet NO walk in `G`
whose vertex degrees are weakly non-increasing (`deg(v_{t+1}) ≤ deg(v_t)`) can visit all
vertices of `G`. Thus a densest-hyperplane algorithm must perform general graph traversal
(allowing degree increases when backtracking/crossing bridges, as in `densestSpanningWalk`)
rather than moving exclusively to nodes with fewer connections. -/
theorem exists_connected_traversal_graph_no_monotone_degree_covering_walk :
    ∃ H : Fin 7 → AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)),
      let G := hyperplaneTraversalGraph H
      G.Connected ∧
      ∀ [DecidableRel G.Adj] {u v : Fin 7} (w : G.Walk u v),
        w.support.Pairwise (fun a b ↦ G.degree b ≤ G.degree a) →
        ¬ (∀ x : Fin 7, x ∈ w.support) := by
  classical
  refine ⟨doubleStarLines3D, ?_, ?_⟩
  · let G := hyperplaneTraversalGraph doubleStarLines3D
    have hadj02 : G.Adj 0 2 := (doubleStar_adj_iff 0 2).mpr (by simp [doubleStarAdj])
    have hadj12 : G.Adj 1 2 := (doubleStar_adj_iff 1 2).mpr (by simp [doubleStarAdj])
    have hadj23 : G.Adj 2 3 := (doubleStar_adj_iff 2 3).mpr (by simp [doubleStarAdj])
    have hadj34 : G.Adj 3 4 := (doubleStar_adj_iff 3 4).mpr (by simp [doubleStarAdj])
    have hadj45 : G.Adj 4 5 := (doubleStar_adj_iff 4 5).mpr (by simp [doubleStarAdj])
    have hadj46 : G.Adj 4 6 := (doubleStar_adj_iff 4 6).mpr (by simp [doubleStarAdj])
    have hreach2 : ∀ x : Fin 7, G.Reachable 2 x := by
      intro x
      fin_cases x
      · exact hadj02.symm.reachable
      · exact hadj12.symm.reachable
      · exact SimpleGraph.Reachable.refl 2
      · exact hadj23.reachable
      · exact hadj23.reachable.trans hadj34.reachable
      · exact (hadj23.reachable.trans hadj34.reachable).trans hadj45.reachable
      · exact (hadj23.reachable.trans hadj34.reachable).trans hadj46.reachable
    exact ⟨fun x y ↦ (hreach2 x).symm.trans (hreach2 y)⟩
  · intro hdec u v w hmono hcov
    let G := hyperplaneTraversalGraph doubleStarLines3D
    have hdeg2 : G.degree 2 = 3 := by
      have hnbr : G.neighborFinset 2 = ({0, 1, 3} : Finset (Fin 7)) := by
        ext x
        rw [SimpleGraph.mem_neighborFinset]
        change (hyperplaneTraversalGraph doubleStarLines3D).Adj 2 x ↔ _
        rw [doubleStar_adj_iff]
        fin_cases x <;> simp [doubleStarAdj]
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hnbr]
      decide
    have hdeg3 : G.degree 3 = 2 := by
      have hnbr : G.neighborFinset 3 = ({2, 4} : Finset (Fin 7)) := by
        ext x
        rw [SimpleGraph.mem_neighborFinset]
        change (hyperplaneTraversalGraph doubleStarLines3D).Adj 3 x ↔ _
        rw [doubleStar_adj_iff]
        fin_cases x <;> simp [doubleStarAdj]
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hnbr]
      decide
    have hdeg4 : G.degree 4 = 3 := by
      have hnbr : G.neighborFinset 4 = ({3, 5, 6} : Finset (Fin 7)) := by
        ext x
        rw [SimpleGraph.mem_neighborFinset]
        change (hyperplaneTraversalGraph doubleStarLines3D).Adj 4 x ↔ _
        rw [doubleStar_adj_iff]
        fin_cases x <;> simp [doubleStarAdj]
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hnbr]
      decide
    -- Any walk containing both 2 and 4 must contain 3 strictly between an occurrence of 2 and 4
    have hsplit : ∀ {a b : Fin 7} (p : G.Walk a b),
        (2 ∈ p.support ∧ 4 ∈ p.support) →
        p.support.Pairwise (fun x y ↦ G.degree y ≤ G.degree x) → False := by
      intro a b p ⟨h2, h4⟩ hp
      -- Partition Fin 7 into left side {0,1,2} and right side {4,5,6} separated by 3
      let leftSide : Fin 7 → Bool := fun x ↦ x == 0 || x == 1 || x == 2
      let rightSide : Fin 7 → Bool := fun x ↦ x == 4 || x == 5 || x == 6
      have hno_cross : ∀ x y : Fin 7, G.Adj x y →
          ¬ (leftSide x = true ∧ rightSide y = true) ∧
          ¬ (rightSide x = true ∧ leftSide y = true) := by
        intro x y hxy
        rw [doubleStar_adj_iff] at hxy
        fin_cases x <;> fin_cases y <;> simp [doubleStarAdj, leftSide, rightSide] at hxy ⊢
      -- Any walk starting in leftSide and reaching 4 must pass through 3 before 4
      have hcross_L_to_R : ∀ {x y : Fin 7} (q : G.Walk x y),
          leftSide x = true → 4 ∈ q.support →
          q.support.Pairwise (fun s t ↦ G.degree t ≤ G.degree s) → False := by
        intro x y q hx h4q hq
        induction q with
        | nil =>
          simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at h4q
          subst h4q
          simp [leftSide] at hx
        | cons hadj tail ih =>
          rename_i x₁ y₁ z₁
          simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at h4q
          have hq_tail : tail.support.Pairwise (fun s t ↦ G.degree t ≤ G.degree s) :=
            (List.pairwise_cons.mp hq).2
          rcases h4q with h4x | h4t
          · subst h4x
            simp [leftSide] at hx
          · by_cases hyL : leftSide y₁ = true
            · exact ih hyL h4t hq_tail
            · have hy3 : y₁ = 3 := by
                have hnc := (hno_cross x₁ y₁ hadj).1
                have hyR : rightSide y₁ ≠ true := fun hr ↦ hnc ⟨hx, hr⟩
                fin_cases y₁ <;> simp [leftSide, rightSide] at hyL hyR ⊢
              subst hy3
              have hrel : G.degree 4 ≤ G.degree 3 := by
                have hhead : ∀ t ∈ tail.support, G.degree t ≤ G.degree 3 := by
                  cases tail with
                  | nil =>
                    intro t ht
                    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at ht
                    subst ht; exact le_rfl
                  | cons h' t' =>
                    intro t ht
                    rcases List.mem_cons.mp ht with rfl | ht'
                    · exact le_rfl
                    · exact (List.pairwise_cons.mp hq_tail).1 t ht'
                exact hhead 4 h4t
              omega
      have hcross_R_to_L : ∀ {x y : Fin 7} (q : G.Walk x y),
          rightSide x = true → 2 ∈ q.support →
          q.support.Pairwise (fun s t ↦ G.degree t ≤ G.degree s) → False := by
        intro x y q hx h2q hq
        induction q with
        | nil =>
          simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at h2q
          subst h2q
          simp [rightSide] at hx
        | cons hadj tail ih =>
          rename_i x₁ y₁ z₁
          simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at h2q
          have hq_tail : tail.support.Pairwise (fun s t ↦ G.degree t ≤ G.degree s) :=
            (List.pairwise_cons.mp hq).2
          rcases h2q with h2x | h2t
          · subst h2x
            simp [rightSide] at hx
          · by_cases hyR : rightSide y₁ = true
            · exact ih hyR h2t hq_tail
            · have hy3 : y₁ = 3 := by
                have hnc := (hno_cross x₁ y₁ hadj).2
                have hyL : leftSide y₁ ≠ true := fun hl ↦ hnc ⟨hx, hl⟩
                fin_cases y₁ <;> simp [leftSide, rightSide] at hyL hyR ⊢
              subst hy3
              have hrel : G.degree 2 ≤ G.degree 3 := by
                have hhead : ∀ t ∈ tail.support, G.degree t ≤ G.degree 3 := by
                  cases tail with
                  | nil =>
                    intro t ht
                    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at ht
                    subst ht; exact le_rfl
                  | cons h' t' =>
                    intro t ht
                    rcases List.mem_cons.mp ht with rfl | ht'
                    · exact le_rfl
                    · exact (List.pairwise_cons.mp hq_tail).1 t ht'
                exact hhead 2 h2t
              omega
      induction p with
      | nil =>
        simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at h2 h4
        omega
      | cons hadj tail ih =>
        rename_i a₁ b₁ c₁
        simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at h2 h4
        have hp_tail := (List.pairwise_cons.mp hp).2
        rcases h2 with h2a | h2t
        · subst h2a
          rcases h4 with h4a | h4t
          · omega
          · exact hcross_L_to_R (SimpleGraph.Walk.cons hadj tail) (by simp [leftSide])
              (by simp [h4t]) hp
        · rcases h4 with h4a | h4t
          · subst h4a
            exact hcross_R_to_L (SimpleGraph.Walk.cons hadj tail) (by simp [rightSide])
              (by simp [h2t]) hp
          · exact ih h2t h4t hp_tail
    exact hsplit w ⟨hcov 2, hcov 4⟩ hmono

end Papers.arxiv_2306_14569
