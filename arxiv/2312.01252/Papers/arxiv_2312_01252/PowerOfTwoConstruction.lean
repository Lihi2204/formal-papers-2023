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

public import Papers.arxiv_2312_01252.DoublingConstruction

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

/-!
# Section 5.3: Explicit Power-of-Two Coordinates, Conjecture 5.11, and Proposition 5.12

This module formalizes Section 5.3 (`arxiv.tex:653-747`) of Fleischmann, Gamboa, Karthik C. S.,
Matějka, and Petr, *On Steiner Trees of the Regular Simplex* (`arXiv:2312.01252`), proved under
standard Lean axioms:

* **Explicit `d = 4` base tree (`arxiv.tex:669-672`)**: `steinerPointFour0`,
  `steinerPointFour1`, and `baseFourSimplexTree` (with `isDoublable_and_cost_baseFourSimplexTree`
  proving `IsDoublableSimplexTree` and total length `1 + √6`);
* **Explicit `d = 2^k` Steiner point formulas (`arxiv.tex:680, 698, 704-709`)**:
  `powerOfTwoSimplexTree`, `steinerPointAllZeros`, exact coordinate identities
  `steinerPointAllZeros_one_apply`, `steinerPointAllZeros_succ_apply`, and
  `steinerPointAllZeros_closed_form`, plus `steinerPointAllZeros_unrolled_off_by_one_disproof`;
* **Conjecture 5.11 (`arxiv.tex:714-716`)**: `PowerOfTwoSimplexOptimalityConjecture` and
  `IteratedDoublingGeneralOptimalityConjecture`;
* **Proposition 5.12 (`arxiv.tex:721-747`)**: exact Steiner-ratio recurrence
  `prop_5_16_steinerRatio_recurrence`, conditional limit evaluation
  `prop_5_16_limiting_steinerRatio`, unconditional convergence `prop_5_16_tendsto_steinerRatio`,
  and strict monotonicity on `baseFourSimplexTree` (`prop_5_16_strictAnti_baseFourSimplexTree`).
-/

public section

open scoped EuclideanGeometry RealInnerProductSpace

noncomputable section

namespace Papers.arxiv_2312_01252

open PaperLib PaperLib.EuclideanGeometry

/-! ### 0. Iterated Doubling (`iterateDoubleSimplexTree`) and Corollary 5.10 -/

/-- Dimension sequence `doubleDim d k = 2^k * d` produced by `k` applications of doubling. -/
@[expose]
def doubleDim (d : ℕ) : ℕ → ℕ
  | 0 => d
  | k + 1 => 2 * doubleDim d k

theorem doubleDim_eq (d k : ℕ) : doubleDim d k = 2 ^ k * d := by
  induction k with
  | zero => simp [doubleDim]
  | succ k ih => simp [doubleDim, ih, pow_succ']; ring

/-- Dimension cast for `SteinerTree (regularSimplexTerminals m₁)` along `h : m₁ = m₂`. -/
@[expose]
def castSimplexTree {m₁ m₂ : ℕ} (h : m₁ = m₂)
    (T : SteinerTree (regularSimplexTerminals m₁)) :
    SteinerTree (regularSimplexTerminals m₂) :=
  h ▸ T

@[simp]
theorem castSimplexTree_cost {m₁ m₂ : ℕ} (h : m₁ = m₂)
    (T : SteinerTree (regularSimplexTerminals m₁)) :
    (castSimplexTree h T).cost = T.cost := by
  subst h; rfl

@[simp]
theorem castSimplexTree_isFull_iff {m₁ m₂ : ℕ} (h : m₁ = m₂)
    (T : SteinerTree (regularSimplexTerminals m₁)) :
    (castSimplexTree h T).IsFull ↔ T.IsFull := by
  subst h; rfl

@[simp]
theorem castSimplexTree_isCandidateOptimal_iff {m₁ m₂ : ℕ} (h : m₁ = m₂)
    (T : SteinerTree (regularSimplexTerminals m₁)) :
    (castSimplexTree h T).IsCandidateOptimal ↔ T.IsCandidateOptimal := by
  subst h; rfl

@[simp]
theorem castSimplexTree_isDoublable_iff {m₁ m₂ : ℕ} (h : m₁ = m₂)
    (T : SteinerTree (regularSimplexTerminals m₁)) :
    IsDoublableSimplexTree (castSimplexTree h T) ↔ IsDoublableSimplexTree T := by
  subst h; rfl

/-- Uncast recursive iteration of `doubleSimplexTree` on `doubleDim d k`. -/
@[expose]
def iterateDoubleAux {d : ℕ} (T : SteinerTree (regularSimplexTerminals d))
    (hT : IsDoublableSimplexTree T) :
    ∀ k : ℕ, { T_k : SteinerTree (regularSimplexTerminals (doubleDim d k)) //
      IsDoublableSimplexTree T_k }
  | 0 => ⟨T, hT⟩
  | k + 1 =>
    let prev := iterateDoubleAux T hT k
    ⟨doubleSimplexTree prev.1 prev.2, (isDoublable_and_cost_doubleSimplexTree prev.1 prev.2).1⟩

/-- `k`-fold iterated doubling `iterateDoubleSimplexTree k T hT` on
`regularSimplexTerminals (2 ^ k * d)`. -/
@[expose]
def iterateDoubleSimplexTree {d : ℕ} (k : ℕ)
    (T : SteinerTree (regularSimplexTerminals d)) (hT : IsDoublableSimplexTree T) :
    SteinerTree (regularSimplexTerminals (2 ^ k * d)) :=
  castSimplexTree (doubleDim_eq d k) (iterateDoubleAux T hT k).1

theorem isDoublable_iterateDoubleSimplexTree {d : ℕ} (k : ℕ)
    (T : SteinerTree (regularSimplexTerminals d)) (hT : IsDoublableSimplexTree T) :
    IsDoublableSimplexTree (iterateDoubleSimplexTree k T hT) :=
  (castSimplexTree_isDoublable_iff (doubleDim_eq d k) _).mpr (iterateDoubleAux T hT k).2

/-- **Corollary 5.10 (`arxiv.tex:631-633`)**:
for any `d ≥ 3`, `k ≥ 0`, and any optimal Steiner tree `T` of the regular `d`-simplex, repeating
the doubling procedure `k` times yields a full, candidate-optimal Steiner tree of the regular
`(2^k * d)`-simplex. -/
theorem cor_5_14_iterate_double_simplex_tree {d : ℕ} (hd : 3 ≤ d) (k : ℕ)
    (T : SteinerTree (regularSimplexTerminals d)) (hopt : T.IsOptimal) :
    let T_k := iterateDoubleSimplexTree k T (isDoublableSimplexTree_of_isOptimal hd T hopt)
    T_k.IsFull ∧ T_k.IsCandidateOptimal := by
  have hdoub := isDoublable_iterateDoubleSimplexTree k T
    (isDoublableSimplexTree_of_isOptimal hd T hopt)
  exact ⟨hdoub.isFull, hdoub.isCandidateOptimal⟩

/-! ### 1. Explicit `d = 4` Base Tree and Power-of-Two Sequence -/

/-- Explicit Steiner point `s^2_0` of the regular `4`-simplex (`arxiv.tex:670`):
`(1/2 - 1/(2√6), 1/2 - 1/(2√6), 1/(2√6), 1/(2√6))`. -/
def steinerPointFour0 : EuclideanSpace ℝ (Fin 4) :=
  (WithLp.equiv 2 (Fin 4 → ℝ)).symm fun i ↦
    if i.val < 2 then 1 / 2 - 1 / (2 * Real.sqrt 6) else 1 / (2 * Real.sqrt 6)

/-- Explicit Steiner point `s^2_1` of the regular `4`-simplex (`arxiv.tex:671`):
`(1/(2√6), 1/(2√6), 1/2 - 1/(2√6), 1/2 - 1/(2√6))`. -/
def steinerPointFour1 : EuclideanSpace ℝ (Fin 4) :=
  (WithLp.equiv 2 (Fin 4 → ℝ)).symm fun i ↦
    if i.val < 2 then 1 / (2 * Real.sqrt 6) else 1 / 2 - 1 / (2 * Real.sqrt 6)

@[simp]
theorem steinerPointFour0_apply (i : Fin 4) :
    steinerPointFour0 i =
      if i.val < 2 then 1 / 2 - 1 / (2 * Real.sqrt 6) else 1 / (2 * Real.sqrt 6) := by
  rfl

@[simp]
theorem steinerPointFour1_apply (i : Fin 4) :
    steinerPointFour1 i =
      if i.val < 2 then 1 / (2 * Real.sqrt 6) else 1 / 2 - 1 / (2 * Real.sqrt 6) := by
  rfl

private def fourVertexMap : Fin 6 → EuclideanSpace ℝ (Fin 4)
  | 0 => simplexVertex 4 0
  | 1 => simplexVertex 4 1
  | 2 => simplexVertex 4 2
  | 3 => simplexVertex 4 3
  | 4 => steinerPointFour0
  | 5 => steinerPointFour1

private lemma fourVertexMap_injective : Function.Injective fourVertexMap := by
  have hsqrt6_gt2 : (2 : ℝ) < Real.sqrt 6 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h1_pos : 0 < 1 / (2 * Real.sqrt 6) := by positivity
  have h1_lt : 1 / (2 * Real.sqrt 6) < 1 / 4 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  have h2_gt : 1 / 4 < 1 / 2 - 1 / (2 * Real.sqrt 6) := by linarith
  have h2_lt1 : 1 / 2 - 1 / (2 * Real.sqrt 6) < 1 := by linarith
  intro a b hab
  have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 4) ↦ x 0) hab
  have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 4) ↦ x 1) hab
  have h2 := congrArg (fun x : EuclideanSpace ℝ (Fin 4) ↦ x 2) hab
  have h3 := congrArg (fun x : EuclideanSpace ℝ (Fin 4) ↦ x 3) hab
  fin_cases a <;> fin_cases b <;> try rfl
  all_goals
    dsimp only [fourVertexMap] at h0 h1 h2 h3
    repeat rw [simplexVertex_apply] at h0
    repeat rw [simplexVertex_apply] at h1
    repeat rw [simplexVertex_apply] at h2
    repeat rw [simplexVertex_apply] at h3
    repeat rw [steinerPointFour0_apply] at h0
    repeat rw [steinerPointFour1_apply] at h0
    first
      | (norm_num [Fin.val_zero] at h0; done)
      | (norm_num [Fin.val_one] at h1; done)
      | (norm_num [Fin.val_two] at h2; done)
      | (norm_num [show (3 : Fin 4).val = 3 from rfl] at h3; done)
      | (norm_num [Fin.val_zero] at h0; ring_nf at h0 h1_pos h1_lt h2_gt h2_lt1; linarith)

private def fourIndexGraph : _root_.SimpleGraph (Fin 6) :=
  _root_.SimpleGraph.fromEdgeSet
    ({s((0 : Fin 6), 4), s(1, 4), s(4, 5), s(2, 5), s(3, 5)} : Set (Sym2 (Fin 6)))

private lemma fourIndexGraph_adj_iff (u v : Fin 6) :
    fourIndexGraph.Adj u v ↔
      s(u, v) ∈ ({s((0 : Fin 6), 4), s(1, 4), s(4, 5), s(2, 5), s(3,
        5)} : Finset (Sym2 (Fin 6))) := by
  rw [fourIndexGraph, _root_.SimpleGraph.fromEdgeSet_adj]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
  rintro rfl
  fin_cases u <;> simp at h

private lemma fourIndexGraph_wedge_cases : ∀ (kv ku kw : Fin 6),
    s(kv, ku) ∈ ({s((0 : Fin 6), 4), s(1, 4), s(4, 5), s(2, 5),
      s(3, 5)} : Finset (Sym2 (Fin 6))) →
    s(kv, kw) ∈ ({s((0 : Fin 6), 4), s(1, 4), s(4, 5), s(2, 5),
      s(3, 5)} : Finset (Sym2 (Fin 6))) →
    ku ≠ kw →
    (kv = 4 ∧ (ku = 0 ∨ ku = 1 ∨ ku = 5) ∧ (kw = 0 ∨ kw = 1 ∨ kw = 5)) ∨
      (kv = 5 ∧ (ku = 2 ∨ ku = 3 ∨ ku = 4) ∧ (kw = 2 ∨ kw = 3 ∨ kw = 4)) := by
  decide

private lemma fourIndexGraph_edgeFinset_any (inst : Fintype fourIndexGraph.edgeSet) :
    @_root_.SimpleGraph.edgeFinset _ fourIndexGraph inst =
      {s((0 : Fin 6), 4), s(1, 4), s(4, 5), s(2, 5), s(3, 5)} := by
  ext ed
  rw [@_root_.SimpleGraph.mem_edgeFinset _ fourIndexGraph ed inst]
  induction ed using Sym2.ind with
  | _ u v => exact fourIndexGraph_adj_iff u v

private lemma fourIndexGraph_isTree : fourIndexGraph.IsTree := by
  classical
  rw [_root_.SimpleGraph.isTree_iff_connected_and_card]
  have hr4 : ∀ v : Fin 6, fourIndexGraph.Reachable 4 v := by
    intro v
    fin_cases v
    · exact ((fourIndexGraph_adj_iff 4 0).mpr (by decide)).reachable
    · exact ((fourIndexGraph_adj_iff 4 1).mpr (by decide)).reachable
    · exact ((fourIndexGraph_adj_iff 4 5).mpr (by decide)).reachable.trans
        ((fourIndexGraph_adj_iff 5 2).mpr (by decide)).reachable
    · exact ((fourIndexGraph_adj_iff 4 5).mpr (by decide)).reachable.trans
        ((fourIndexGraph_adj_iff 5 3).mpr (by decide)).reachable
    · exact _root_.SimpleGraph.Reachable.refl 4
    · exact ((fourIndexGraph_adj_iff 4 5).mpr (by decide)).reachable
  refine ⟨{ preconnected := fun a b ↦ (hr4 a).symm.trans (hr4 b), nonempty := ⟨4⟩ }, ?_⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_of_finset'
      ({s((0 : Fin 6), 4), s(1, 4), s(4, 5), s(2, 5), s(3, 5)} : Finset (Sym2 (Fin 6)))
      (fun e ↦ by
        rw [← @_root_.SimpleGraph.mem_edgeFinset _ fourIndexGraph e (Fintype.ofFinite _),
          fourIndexGraph_edgeFinset_any _]),
    Fintype.card_fin]
  decide

/-- Explicit full, candidate-optimal Steiner tree `T_2` on `regularSimplexTerminals 4` with Steiner
points `steinerPointFour0` and `steinerPointFour1` (`arxiv.tex:667-672`). -/
def baseFourSimplexTree : SteinerTree (regularSimplexTerminals 4) := by
  classical
  let V : Finset (EuclideanSpace ℝ (Fin 4)) := Finset.univ.image fourVertexMap
  have hPV : regularSimplexTerminals 4 ⊆ V := by
    intro p hp
    obtain ⟨i, rfl⟩ := mem_regularSimplexTerminals_iff.mp hp
    fin_cases i
    · exact Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, rfl⟩
    · exact Finset.mem_image.mpr ⟨1, Finset.mem_univ 1, rfl⟩
    · exact Finset.mem_image.mpr ⟨2, Finset.mem_univ 2, rfl⟩
    · exact Finset.mem_image.mpr ⟨3, Finset.mem_univ 3, rfl⟩
  let e : Fin 6 ≃ ↥V := Equiv.ofBijective
    (fun k ↦ ⟨fourVertexMap k, Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩)
    ⟨fun a b h ↦ fourVertexMap_injective (congrArg Subtype.val h), fun v ↦ by
      obtain ⟨k, _, hk⟩ := Finset.mem_image.mp v.2
      exact ⟨k, Subtype.ext hk⟩⟩
  let G_V : _root_.SimpleGraph ↥V := fourIndexGraph.comap e.symm
  have hiso : fourIndexGraph ≃g G_V := { toEquiv := e, map_rel_iff' := by simp [G_V] }
  exact ⟨V, hPV, G_V, hiso.symm.isTree_iff.mpr fourIndexGraph_isTree⟩

/-- `baseFourSimplexTree` satisfies `IsDoublableSimplexTree`, has Steiner points
`{steinerPointFour0, steinerPointFour1}`, and has total length `1 + √6`. -/
theorem isDoublable_and_cost_baseFourSimplexTree :
    IsDoublableSimplexTree baseFourSimplexTree ∧
    baseFourSimplexTree.steinerPoints = {steinerPointFour0, steinerPointFour1} ∧
    baseFourSimplexTree.cost = 1 + Real.sqrt 6 := by
  classical
  let T := baseFourSimplexTree
  let e : Fin 6 ≃ ↥T.vertices := Equiv.ofBijective
    (fun k ↦ ⟨fourVertexMap k, Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩)
    ⟨fun a b h ↦ fourVertexMap_injective (congrArg Subtype.val h), fun v ↦ by
      obtain ⟨k, _, hk⟩ := Finset.mem_image.mp v.2
      exact ⟨k, Subtype.ext hk⟩⟩
  have he_val : ∀ k : Fin 6, (e k : EuclideanSpace ℝ (Fin 4)) = fourVertexMap k := fun _ ↦ rfl
  let hiso : fourIndexGraph ≃g T.graph :=
    { toEquiv := e
      map_rel_iff' := by
        intro a b
        change fourIndexGraph.Adj (e.symm (e a)) (e.symm (e b)) ↔ _
        simp }
  have hs6_pos : 0 < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
  have hs6_gt2 : (2 : ℝ) < Real.sqrt 6 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h26 : Real.sqrt (2 / 3) = 2 / Real.sqrt 6 := by
    rw [eq_div_iff hs6_pos.ne', ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2 / 3),
      show (2 / 3 * 6 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hd_term : ∀ (i : Fin 4),
      dist (simplexVertex 4 i) (if i.val < 2 then steinerPointFour0 else steinerPointFour1) =
        Real.sqrt (2 / 3) := by
    intro i
    rw [EuclideanSpace.dist_eq]
    congr 1
    rw [Fin.sum_univ_four]
    fin_cases i <;> simp [simplexVertex_apply, Real.dist_eq, sq_abs]
    all_goals
      field_simp [hs6_pos.ne']
      ring_nf
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
      norm_num
  have hd45 : dist steinerPointFour0 steinerPointFour1 = 1 - Real.sqrt (2 / 3) := by
    have h1_gt : Real.sqrt (2 / 3) < 1 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    rw [EuclideanSpace.dist_eq, ← Real.sqrt_sq (sub_pos.mpr h1_gt).le, h26]
    congr 1
    rw [Fin.sum_univ_four]
    simp [Real.dist_eq, sq_abs]
    field_simp [hs6_pos.ne']
    ring
  have hsp_eq : T.steinerPoints = {steinerPointFour0, steinerPointFour1} := by
    ext x
    rw [SteinerTree.mem_steinerPoints]
    constructor
    · rintro ⟨hxV, hxP⟩
      obtain ⟨k, hk⟩ := e.surjective ⟨x, hxV⟩
      rcases congrArg Subtype.val hk.symm with rfl
      fin_cases k
      · rw [he_val]; exact (hxP (simplexVertex_mem_regularSimplexTerminals 4 0)).elim
      · rw [he_val]; exact (hxP (simplexVertex_mem_regularSimplexTerminals 4 1)).elim
      · rw [he_val]; exact (hxP (simplexVertex_mem_regularSimplexTerminals 4 2)).elim
      · rw [he_val]; exact (hxP (simplexVertex_mem_regularSimplexTerminals 4 3)).elim
      · simp [he_val, fourVertexMap]
      · simp [he_val, fourVertexMap]
    · intro hx
      rcases Finset.mem_insert.mp hx with rfl | hx1
      · refine ⟨(e 4).2, fun hP ↦ ?_⟩
        obtain ⟨i, hi⟩ := mem_regularSimplexTerminals_iff.mp hP
        fin_cases i <;> dsimp at hi
        · exact absurd (@fourVertexMap_injective 0 4 hi) (by decide)
        · exact absurd (@fourVertexMap_injective 1 4 hi) (by decide)
        · exact absurd (@fourVertexMap_injective 2 4 hi) (by decide)
        · exact absurd (@fourVertexMap_injective 3 4 hi) (by decide)
      · rw [Finset.mem_singleton.mp hx1]
        refine ⟨(e 5).2, fun hP ↦ ?_⟩
        obtain ⟨i, hi⟩ := mem_regularSimplexTerminals_iff.mp hP
        fin_cases i <;> dsimp at hi
        · exact absurd (@fourVertexMap_injective 0 5 hi) (by decide)
        · exact absurd (@fourVertexMap_injective 1 5 hi) (by decide)
        · exact absurd (@fourVertexMap_injective 2 5 hi) (by decide)
        · exact absurd (@fourVertexMap_injective 3 5 hi) (by decide)
  have hsp_ne : steinerPointFour0 ≠ steinerPointFour1 := fun h ↦
    absurd (@fourVertexMap_injective 4 5 h) (by decide)
  have hfull : T.IsFull := by
    refine ⟨by rw [card_regularSimplexTerminals]; decide, ?_⟩
    rw [hsp_eq, Finset.card_pair hsp_ne, card_regularSimplexTerminals]
  have h1_ne : 1 - 2 / Real.sqrt 6 ≠ 0 := by
    intro h; have : Real.sqrt 6 = 2 := by field_simp [hs6_pos.ne'] at h; linarith
    linarith
  have hsum_s0 : unitVec steinerPointFour0 (simplexVertex 4 0) +
      unitVec steinerPointFour0 (simplexVertex 4 1) +
      unitVec steinerPointFour0 steinerPointFour1 = 0 := by
    rw [unitVec_eq_smul_sub, unitVec_eq_smul_sub, unitVec_eq_smul_sub,
      dist_comm steinerPointFour0 (simplexVertex 4 0),
      dist_comm steinerPointFour0 (simplexVertex 4 1),
      show dist (simplexVertex 4 0) steinerPointFour0 = Real.sqrt (2 / 3) from hd_term 0,
      show dist (simplexVertex 4 1) steinerPointFour0 = Real.sqrt (2 / 3) from hd_term 1,
      hd45, h26]
    ext j
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, PiLp.zero_apply]
    fin_cases j <;> simp [simplexVertex_apply] <;> field_simp [hs6_pos.ne', h1_ne] <;> ring
  have hsum_s1 : unitVec steinerPointFour1 (simplexVertex 4 2) +
      unitVec steinerPointFour1 (simplexVertex 4 3) +
      unitVec steinerPointFour1 steinerPointFour0 = 0 := by
    rw [unitVec_eq_smul_sub, unitVec_eq_smul_sub, unitVec_eq_smul_sub,
      dist_comm steinerPointFour1 (simplexVertex 4 2),
      dist_comm steinerPointFour1 (simplexVertex 4 3),
      dist_comm steinerPointFour1 steinerPointFour0,
      show dist (simplexVertex 4 2) steinerPointFour1 = Real.sqrt (2 / 3) from hd_term 2,
      show dist (simplexVertex 4 3) steinerPointFour1 = Real.sqrt (2 / 3) from hd_term 3,
      hd45, h26]
    ext j
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, PiLp.zero_apply]
    fin_cases j <;> simp [simplexVertex_apply] <;> field_simp [hs6_pos.ne', h1_ne] <;> ring
  have hangle3 : ∀ {x p₁ p₂ p₃ : EuclideanSpace ℝ (Fin 4)},
      x ≠ p₁ → x ≠ p₂ → x ≠ p₃ →
      unitVec x p₁ + unitVec x p₂ + unitVec x p₃ = 0 →
      ∠ p₁ x p₂ = 2 * Real.pi / 3 := by
    intro x p₁ p₂ p₃ h1 h2 h3 hsum
    have hn1 := norm_unitVec h1
    have hn2 := norm_unitVec h2
    have hn3 := norm_unitVec h3
    have h12 : unitVec x p₁ + unitVec x p₂ = -unitVec x p₃ := eq_neg_of_add_eq_zero_left hsum
    have hsq : ‖unitVec x p₁ + unitVec x p₂‖ ^ 2 = 1 := by rw [h12, norm_neg, hn3, one_pow]
    rw [norm_add_sq_real, hn1, hn2] at hsq
    have hip : ⟪unitVec x p₁, unitVec x p₂⟫ = -(1 / 2) := by linarith
    have hcos : Real.cos (∠ p₁ x p₂) = Real.cos (2 * Real.pi / 3) := by
      rw [← inner_unitVec_eq_cos_angle h1 h2, hip,
        show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring,
        Real.cos_pi_sub, Real.cos_pi_div_three]
    rw [← Real.arccos_cos (_root_.EuclideanGeometry.angle_nonneg _ _ _)
        (_root_.EuclideanGeometry.angle_le_pi _ _ _),
      hcos, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
  have hadj_four : ∀ a b : Fin 6, fourIndexGraph.Adj a b ↔
      (a = 0 ∧ b = 4) ∨ (a = 4 ∧ b = 0) ∨
      (a = 1 ∧ b = 4) ∨ (a = 4 ∧ b = 1) ∨
      (a = 4 ∧ b = 5) ∨ (a = 5 ∧ b = 4) ∨
      (a = 2 ∧ b = 5) ∨ (a = 5 ∧ b = 2) ∨
      (a = 3 ∧ b = 5) ∨ (a = 5 ∧ b = 3) := by
    intro a b
    rw [fourIndexGraph_adj_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq,
      Prod.swap_prod_mk, or_assoc]
  have hcand : T.IsCandidateOptimal := by
    refine ⟨fun v u w hvu hvw huw ↦ ?_, fun v hvP ↦ ?_⟩
    · obtain ⟨kv, rfl⟩ := e.surjective v
      obtain ⟨ku, rfl⟩ := e.surjective u
      obtain ⟨kw, rfl⟩ := e.surjective w
      have hu_adj : fourIndexGraph.Adj kv ku := hiso.map_rel_iff.mp hvu
      have hw_adj : fourIndexGraph.Adj kv kw := hiso.map_rel_iff.mp hvw
      have hkuw : ku ≠ kw := fun h ↦ huw (congrArg e h)
      have hne40 : steinerPointFour0 ≠ simplexVertex 4 0 := fun h ↦
        absurd (@fourVertexMap_injective 4 0 h) (by decide)
      have hne41 : steinerPointFour0 ≠ simplexVertex 4 1 := fun h ↦
        absurd (@fourVertexMap_injective 4 1 h) (by decide)
      have hne52 : steinerPointFour1 ≠ simplexVertex 4 2 := fun h ↦
        absurd (@fourVertexMap_injective 5 2 h) (by decide)
      have hne53 : steinerPointFour1 ≠ simplexVertex 4 3 := fun h ↦
        absurd (@fourVertexMap_injective 5 3 h) (by decide)
      have hkv_cases := fourIndexGraph_wedge_cases kv ku kw
        ((fourIndexGraph_adj_iff kv ku).mp hu_adj)
        ((fourIndexGraph_adj_iff kv kw).mp hw_adj) hkuw
      rcases hkv_cases with ⟨rfl, rfl | rfl | rfl, rfl | rfl | rfl⟩ |
          ⟨rfl, rfl | rfl | rfl, rfl | rfl | rfl⟩ <;>
        try (exact (hkuw rfl).elim)
      all_goals simp only [he_val, fourVertexMap]
      · exact (hangle3 hne40 hne41 hsp_ne hsum_s0).ge
      · exact (hangle3 hne40 hsp_ne hne41 (by abel_nf at hsum_s0 ⊢; exact hsum_s0)).ge
      · exact (hangle3 hne41 hne40 hsp_ne (by abel_nf at hsum_s0 ⊢; exact hsum_s0)).ge
      · exact (hangle3 hne41 hsp_ne hne40 (by abel_nf at hsum_s0 ⊢; exact hsum_s0)).ge
      · exact (hangle3 hsp_ne hne40 hne41 (by abel_nf at hsum_s0 ⊢; exact hsum_s0)).ge
      · exact (hangle3 hsp_ne hne41 hne40 (by abel_nf at hsum_s0 ⊢; exact hsum_s0)).ge
      · exact (hangle3 hne52 hne53 hsp_ne.symm hsum_s1).ge
      · exact (hangle3 hne52 hsp_ne.symm hne53 (by abel_nf at hsum_s1 ⊢; exact hsum_s1)).ge
      · exact (hangle3 hne53 hne52 hsp_ne.symm (by abel_nf at hsum_s1 ⊢; exact hsum_s1)).ge
      · exact (hangle3 hne53 hsp_ne.symm hne52 (by abel_nf at hsum_s1 ⊢; exact hsum_s1)).ge
      · exact (hangle3 hsp_ne.symm hne52 hne53 (by abel_nf at hsum_s1 ⊢; exact hsum_s1)).ge
      · exact (hangle3 hsp_ne.symm hne53 hne52 (by abel_nf at hsum_s1 ⊢; exact hsum_s1)).ge
    · obtain ⟨kv, rfl⟩ := e.surjective v
      rw [T.vertexDegree_eq_degree, show e kv = hiso kv from rfl, hiso.degree_eq kv,
        ← _root_.SimpleGraph.card_neighborFinset_eq_degree]
      fin_cases kv
      · rw [he_val] at hvP; exact (hvP (simplexVertex_mem_regularSimplexTerminals 4 0)).elim
      · rw [he_val] at hvP; exact (hvP (simplexVertex_mem_regularSimplexTerminals 4 1)).elim
      · rw [he_val] at hvP; exact (hvP (simplexVertex_mem_regularSimplexTerminals 4 2)).elim
      · rw [he_val] at hvP; exact (hvP (simplexVertex_mem_regularSimplexTerminals 4 3)).elim
      · have hN4 : fourIndexGraph.neighborFinset 4 = {0, 1, 5} := by
          ext k
          simp only [_root_.SimpleGraph.mem_neighborFinset, hadj_four, Finset.mem_insert,
            Finset.mem_singleton]
          fin_cases k <;> simp
        change (fourIndexGraph.neighborFinset 4).card = 3; rw [hN4]; simp
      · have hN5 : fourIndexGraph.neighborFinset 5 = {2, 3, 4} := by
          ext k
          simp only [_root_.SimpleGraph.mem_neighborFinset, hadj_four, Finset.mem_insert,
            Finset.mem_singleton]
          fin_cases k <;> simp
        change (fourIndexGraph.neighborFinset 5).card = 3; rw [hN5]; simp
  have hterm_gt : ∀ (i : Fin 4) (s : ↥T.vertices),
      T.graph.Adj ⟨simplexVertex 4 i,
        T.subset_vertices (simplexVertex_mem_regularSimplexTerminals 4 i)⟩ s →
      1 / Real.sqrt 3 < dist (simplexVertex 4 i) (s : _) := by
    intro i s hadj
    obtain ⟨ks, rfl⟩ := e.surjective s
    have hgt : 1 / Real.sqrt 3 < Real.sqrt (2 / 3) := by
      have hsq : (1 / Real.sqrt 3) ^ 2 < (Real.sqrt (2 / 3)) ^ 2 := by
        rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
          Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2 / 3)]; norm_num
      by_contra! hle
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
      linarith
    have hcase : ∀ (j : Fin 4) (kj : Fin 6), kj.val < 4 → simplexVertex 4 j = fourVertexMap kj →
        T.graph.Adj ⟨simplexVertex 4 j,
          T.subset_vertices (simplexVertex_mem_regularSimplexTerminals 4 j)⟩ (e ks) →
        1 / Real.sqrt 3 < dist (simplexVertex 4 j) (e ks : _) := by
      intro j kj hkj_lt hkj hadj_j
      have hej : (⟨simplexVertex 4 j,
          T.subset_vertices (simplexVertex_mem_regularSimplexTerminals 4 j)⟩ : ↥T.vertices) =
          hiso kj := Subtype.ext hkj
      rw [hej] at hadj_j
      have hadj' : fourIndexGraph.Adj kj ks := hiso.map_rel_iff.mp hadj_j
      rw [hadj_four] at hadj'
      rcases hadj' with ⟨rfl, rfl⟩ | ⟨rfl, _⟩ | ⟨rfl, rfl⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ |
          ⟨rfl, _⟩ | ⟨rfl, rfl⟩ | ⟨rfl, _⟩ | ⟨rfl, rfl⟩ | ⟨rfl, _⟩ <;>
        try (exact absurd hkj_lt (by decide))
      · rw [he_val, hkj]; dsimp only [fourVertexMap]
        rw [show dist (simplexVertex 4 0) steinerPointFour0 = Real.sqrt (2 / 3) from hd_term 0]
        exact hgt
      · rw [he_val, hkj]; dsimp only [fourVertexMap]
        rw [show dist (simplexVertex 4 1) steinerPointFour0 = Real.sqrt (2 / 3) from hd_term 1]
        exact hgt
      · rw [he_val, hkj]; dsimp only [fourVertexMap]
        rw [show dist (simplexVertex 4 2) steinerPointFour1 = Real.sqrt (2 / 3) from hd_term 2]
        exact hgt
      · rw [he_val, hkj]; dsimp only [fourVertexMap]
        rw [show dist (simplexVertex 4 3) steinerPointFour1 = Real.sqrt (2 / 3) from hd_term 3]
        exact hgt
    fin_cases i
    · exact hcase 0 0 (by decide) rfl hadj
    · exact hcase 1 1 (by decide) rfl hadj
    · exact hcase 2 2 (by decide) rfl hadj
    · exact hcase 3 3 (by decide) rfl hadj
  have hcost : T.cost = 1 + Real.sqrt 6 := by
    have hiso_c : T.cost =
        ∑ ed ∈ ({s((0 : Fin 6), 4), s(1, 4), s(4, 5), s(2, 5), s(3, 5)} : Finset (Sym2 (Fin 6))),
          edgeLength fourVertexMap ed := by
      rw [SteinerTree.cost_eq_sum,
        ← fourIndexGraph_edgeFinset_any (Fintype.ofFinite _)]
      refine Finset.sum_bij (fun ed _ ↦ Sym2.map hiso.symm ed)
        (fun ed hed ↦ by
          simp only [_root_.SimpleGraph.mem_edgeFinset] at hed ⊢
          induction ed using Sym2.ind with | _ a b => exact hiso.symm.map_rel_iff.mpr hed)
        (fun _ _ _ _ h ↦ Sym2.map.injective hiso.symm.injective h)
        (fun ed hed ↦ ⟨Sym2.map hiso ed, by
          simp only [_root_.SimpleGraph.mem_edgeFinset] at hed ⊢
          induction ed using Sym2.ind with | _ a b => exact hiso.map_rel_iff.mpr hed, by
          simp [Sym2.map_map]⟩)
        (fun ed _ ↦ by
          induction ed using Sym2.ind with | _ a b =>
            obtain ⟨ka, rfl⟩ := e.surjective a
            obtain ⟨kb, rfl⟩ := e.surjective b
            have hmap : Sym2.map (⇑hiso.symm) s(e ka, e kb) =
                s(e.symm (e ka), e.symm (e kb)) := rfl
            rw [hmap, Equiv.symm_apply_apply, Equiv.symm_apply_apply, edgeLength_mk, edgeLength_mk]
            simp [he_val])
    rw [hiso_c]
    rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp),
      Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
    simp only [edgeLength_mk, fourVertexMap, hd45]
    rw [show dist (simplexVertex 4 0) steinerPointFour0 = Real.sqrt (2 / 3) from hd_term 0,
      show dist (simplexVertex 4 1) steinerPointFour0 = Real.sqrt (2 / 3) from hd_term 1,
      show dist (simplexVertex 4 2) steinerPointFour1 = Real.sqrt (2 / 3) from hd_term 2,
      show dist (simplexVertex 4 3) steinerPointFour1 = Real.sqrt (2 / 3) from hd_term 3]
    have h3_23 : 3 * Real.sqrt (2 / 3) = Real.sqrt 6 := by
      rw [h26]
      have hs6_ne : Real.sqrt 6 ≠ 0 := hs6_pos.ne'
      field_simp
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
      norm_num
    linarith
  exact ⟨⟨by decide, hfull, hcand, hterm_gt⟩, hsp_eq, hcost⟩

/-- Explicit `d = 2^k` Steiner tree sequence `T_k` (`k ≥ 2`) built by iterating `doubleSimplexTree`
`(k - 2)` times from `baseFourSimplexTree` (`arxiv.tex:655-662`). -/
def powerOfTwoSimplexTree (k : ℕ) (hk : 2 ≤ k) :
    SteinerTree (regularSimplexTerminals (2 ^ k)) :=
  castSimplexTree
    (by calc 2 ^ (k - 2) * 4 = 2 ^ (k - 2) * 2 ^ 2 := by norm_num
          _ = 2 ^ (k - 2 + 2) := (pow_add 2 (k - 2) 2).symm
          _ = 2 ^ k := by congr 1; omega)
    (iterateDoubleSimplexTree (k - 2) baseFourSimplexTree
      isDoublable_and_cost_baseFourSimplexTree.1)

theorem powerOfTwoSimplexTree_isFull_and_isCandidateOptimal (k : ℕ) (hk : 2 ≤ k) :
    (powerOfTwoSimplexTree k hk).IsFull ∧ (powerOfTwoSimplexTree k hk).IsCandidateOptimal := by
  have hdoub := isDoublable_iterateDoubleSimplexTree (k - 2) baseFourSimplexTree
    isDoublable_and_cost_baseFourSimplexTree.1
  exact ⟨(castSimplexTree_isFull_iff _ _).mpr hdoub.isFull,
    (castSimplexTree_isCandidateOptimal_iff _ _).mpr hdoub.isCandidateOptimal⟩

/-! ### 2. Explicit `d = 2^k` Steiner Point Coordinates (`steinerPointAllZeros`) -/

/-- Explicit Steiner points `s^k_{b_j} ∈ ℝ^{2^k}` (`1 ≤ j ≤ k - 1`, `b_j = 0^j`) in Section 5.3
(`arxiv.tex:674-709`), defined inductively along the tree-doubling sequence `T_2, T_3, …, T_k`. -/
def steinerPointAllZeros : ∀ (k : ℕ), ℕ → EuclideanSpace ℝ (Fin (2 ^ k))
  | 0, _ => 0
  | 1, _ => 0
  | 2, _ => steinerPointFour0
  | k + 3, 0 => 0
  | k + 3, 1 =>
    (WithLp.equiv 2 (Fin (2 ^ (k + 3)) → ℝ)).symm fun m ↦
      steinerPointAllZeros (k + 2) 1 ⟨m.val / 2, by
        have : m.val < 2 * 2 ^ (k + 2) := by simpa [pow_succ'] using m.isLt
        omega⟩ / 2
  | k + 3, j + 2 =>
    if j + 2 = k + 2 then
      (WithLp.equiv 2 (Fin (2 ^ (k + 3)) → ℝ)).symm fun m ↦
        (1 / Real.sqrt 2) * steinerPointAllZeros (k + 3) (k + 1) m +
          if m.val < 2 then 1 / 2 - 1 / (2 * Real.sqrt 2) else 0
    else
      (WithLp.equiv 2 (Fin (2 ^ (k + 3)) → ℝ)).symm fun m ↦
        steinerPointAllZeros (k + 2) (j + 2) ⟨m.val / 2, by
          have : m.val < 2 * 2 ^ (k + 2) := by simpa [pow_succ'] using m.isLt
          omega⟩ / 2

/-- **Equation (680) (`arxiv.tex:680`)**:
explicit coordinates of `s^k_0` (`j = 1`) for every `k ≥ 2`. -/
theorem steinerPointAllZeros_one_apply {k : ℕ} (hk : 2 ≤ k) (m : Fin (2 ^ k)) :
    steinerPointAllZeros k 1 m =
      (1 / (2 : ℝ) ^ (k - 2)) *
        (if m.val < 2 ^ (k - 1) then 1 / 2 - 1 / (2 * Real.sqrt 6)
         else 1 / (2 * Real.sqrt 6)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction n with
  | zero =>
    rw [steinerPointAllZeros]
    simp [steinerPointFour0_apply]
  | succ n ih =>
    rw [steinerPointAllZeros]
    change steinerPointAllZeros (n + 2) 1 ⟨m.val / 2, _⟩ / 2 = _
    rw [ih (by omega) ⟨m.val / 2, _⟩]
    have hlt_iff : m.val / 2 < 2 ^ (n + 2 - 1) ↔ m.val < 2 ^ (n + 3 - 1) := by
      have : 2 ^ (n + 3 - 1) = 2 * 2 ^ (n + 2 - 1) := by
        change 2 ^ (n + 2) = 2 * 2 ^ (n + 1); rw [pow_succ']
      omega
    have hpow : (2 : ℝ) ^ (n + 3 - 2) = 2 * (2 : ℝ) ^ (n + 2 - 2) := by
      change (2 : ℝ) ^ (n + 1) = 2 * (2 : ℝ) ^ n; rw [pow_succ']
    simp only [hlt_iff, hpow]
    split_ifs <;> ring

private lemma steinerPointAllZeros_congr {k₁ k₂ : ℕ} (hk : k₁ = k₂) (j : ℕ)
    (m₁ : Fin (2 ^ k₁)) (m₂ : Fin (2 ^ k₂)) (hm : m₁.val = m₂.val) :
    steinerPointAllZeros k₁ j m₁ = steinerPointAllZeros k₂ j m₂ := by
  subst hk
  rw [Fin.ext hm]

/-- **Equation (698) (`arxiv.tex:698`)**:
recursive coordinate formula expressing `s^k_{b_j}` in terms of `s^k_{b_{j-1}}` for
`2 ≤ j ≤ k - 1`. -/
theorem steinerPointAllZeros_succ_apply {k j : ℕ} (hj2 : 2 ≤ j) (hjk : j ≤ k - 1)
    (m : Fin (2 ^ k)) :
    steinerPointAllZeros k j m =
      (1 / Real.sqrt 2) * steinerPointAllZeros k (j - 1) m +
        (1 / (2 : ℝ) ^ (k - j - 1)) *
          (if m.val < 2 ^ (k - j) then 1 / 2 - 1 / (2 * Real.sqrt 2) else 0) := by
  have hk3 : 3 ≤ k := by omega
  obtain ⟨r, hr⟩ : ∃ r, k = j + 1 + r := ⟨k - (j + 1), by omega⟩
  subst hr
  obtain ⟨j₀, rfl⟩ := Nat.exists_eq_add_of_le' hj2
  induction r with
  | zero =>
    change steinerPointAllZeros ((j₀ + 2) + 1 + 0) (j₀ + 2) m = _
    have h1 : (j₀ + 2) + 1 + 0 = j₀ + 3 := by omega
    revert m
    rw [h1]
    intro m
    rw [steinerPointAllZeros]
    simp only [↓reduceIte]
    change (1 / Real.sqrt 2) * steinerPointAllZeros (j₀ + 3) (j₀ + 1) m + _ = _
    have hsub1 : j₀ + 2 - 1 = j₀ + 1 := by omega
    have hsub2 : j₀ + 3 - (j₀ + 2) - 1 = 0 := by omega
    have hsub3 : j₀ + 3 - (j₀ + 2) = 1 := by omega
    rw [hsub1, hsub2, hsub3, pow_zero, pow_one, div_one, one_mul]
  | succ r ih =>
    have hk_eq : (j₀ + 2) + 1 + (r + 1) = (j₀ + r + 1) + 3 := by omega
    have hk_prev : (j₀ + 2) + 1 + r = (j₀ + r + 1) + 2 := by omega
    revert m
    rw [hk_eq]
    intro m
    have hne : j₀ + 2 ≠ (j₀ + r + 1) + 2 := by omega
    have hstep_j : steinerPointAllZeros ((j₀ + r + 1) + 3) (j₀ + 2) m =
        steinerPointAllZeros ((j₀ + r + 1) + 2) (j₀ + 2) ⟨m.val / 2, by
          have : m.val < 2 * 2 ^ ((j₀ + r + 1) + 2) := by simpa [pow_succ'] using m.isLt
          omega⟩ / 2 := by
      rw [steinerPointAllZeros]
      simp only [hne, ↓reduceIte]
      rfl
    have hstep_prev : steinerPointAllZeros ((j₀ + r + 1) + 3) (j₀ + 1) m =
        steinerPointAllZeros ((j₀ + r + 1) + 2) (j₀ + 1) ⟨m.val / 2, by
          have : m.val < 2 * 2 ^ ((j₀ + r + 1) + 2) := by simpa [pow_succ'] using m.isLt
          omega⟩ / 2 := by
      cases j₀ with
      | zero =>
        rw [steinerPointAllZeros]
        rfl
      | succ j₁ =>
        have hne' : j₁ + 2 ≠ (j₁ + 1 + r + 1) + 2 := by omega
        rw [steinerPointAllZeros]
        simp only [hne', ↓reduceIte]
        rfl
    have hsub_j : j₀ + 2 - 1 = j₀ + 1 := by omega
    rw [hsub_j, hstep_j, hstep_prev]
    let m' : Fin (2 ^ ((j₀ + 2) + 1 + r)) := ⟨m.val / 2, by
      have : m.val < 2 * 2 ^ ((j₀ + 2) + 1 + r) := by
        have heq : (j₀ + r + 1) + 3 = (j₀ + 2) + 1 + r + 1 := by omega
        simpa [heq, pow_succ'] using m.isLt
      omega⟩
    have hih := ih (by omega) m' (by omega)
    rw [hsub_j] at hih
    have hm'_eq : steinerPointAllZeros ((j₀ + r + 1) + 2) (j₀ + 2)
        (⟨m.val / 2, by
          have : m.val < 2 * 2 ^ ((j₀ + r + 1) + 2) := by simpa [pow_succ'] using m.isLt
          omega⟩ : Fin (2 ^ ((j₀ + r + 1) + 2))) =
        steinerPointAllZeros ((j₀ + 2) + 1 + r) (j₀ + 2) m' :=
      steinerPointAllZeros_congr hk_prev.symm (j₀ + 2) _ m' rfl
    have hm'_prev : steinerPointAllZeros ((j₀ + r + 1) + 2) (j₀ + 1)
        (⟨m.val / 2, by
          have : m.val < 2 * 2 ^ ((j₀ + r + 1) + 2) := by simpa [pow_succ'] using m.isLt
          omega⟩ : Fin (2 ^ ((j₀ + r + 1) + 2))) =
        steinerPointAllZeros ((j₀ + 2) + 1 + r) (j₀ + 1) m' :=
      steinerPointAllZeros_congr hk_prev.symm (j₀ + 1) _ m' rfl
    rw [hm'_eq, hm'_prev, hih]
    have hlt_iff : m'.val < 2 ^ (((j₀ + 2) + 1 + r) - (j₀ + 2)) ↔
        m.val < 2 ^ (((j₀ + r + 1) + 3) - (j₀ + 2)) := by
      have h1 : ((j₀ + 2) + 1 + r) - (j₀ + 2) = r + 1 := by omega
      have h2 : ((j₀ + r + 1) + 3) - (j₀ + 2) = r + 2 := by omega
      rw [h1, h2, show 2 ^ (r + 2) = 2 ^ (r + 1) * 2 from pow_succ 2 (r + 1)]
      exact Nat.div_lt_iff_lt_mul (by decide : 0 < 2)
    have hpow : (2 : ℝ) ^ (((j₀ + r + 1) + 3) - (j₀ + 2) - 1) =
        2 * (2 : ℝ) ^ (((j₀ + 2) + 1 + r) - (j₀ + 2) - 1) := by
      have h1 : ((j₀ + r + 1) + 3) - (j₀ + 2) - 1 = r + 1 := by omega
      have h2 : ((j₀ + 2) + 1 + r) - (j₀ + 2) - 1 = r := by omega
      rw [h1, h2, pow_succ']
    simp only [hlt_iff, hpow]
    split_ifs <;> ring

/-- **Sharp Closed-Form Unrolled Coordinate Formula (`arxiv.tex:704-709`, repaired stop index)**:
unrolling `steinerPointAllZeros_succ_apply` from `j` down to `2` (`j - 1` steps, `r = 0, …, j - 2`)
yields the exact closed-form coordinates of `s^k_{b_j}` for all `1 ≤ j ≤ k - 1`, whose coordinates
sum to `1`. -/
theorem steinerPointAllZeros_closed_form {k j : ℕ} (hj1 : 1 ≤ j) (hjk : j ≤ k - 1)
    (m : Fin (2 ^ k)) :
    steinerPointAllZeros k j m =
      (1 / Real.sqrt 2) ^ (j - 1) * steinerPointAllZeros k 1 m +
        ∑ r ∈ Finset.range (j - 1),
          (1 / (Real.sqrt 2 ^ r * (2 : ℝ) ^ (k - j - 1 + r))) *
            (if m.val < 2 ^ (k - j + r) then 1 / 2 - 1 / (2 * Real.sqrt 2) else 0) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hj1
  induction n with
  | zero => simp
  | succ n ih =>
    have hn2 : 2 ≤ n + 1 + 1 := by omega
    have hnk : n + 1 ≤ k - 1 := by omega
    rw [steinerPointAllZeros_succ_apply hn2 hjk m]
    have hsub1 : n + 1 + 1 - 1 = n + 1 := by omega
    rw [hsub1, ih (by omega) hnk, Finset.sum_range_succ']
    have hpow0 : Real.sqrt 2 ^ 0 = 1 := rfl
    have hadd0 : k - (n + 1 + 1) - 1 + 0 = k - (n + 1 + 1) - 1 := by omega
    have hadd0' : k - (n + 1 + 1) + 0 = k - (n + 1 + 1) := by omega
    rw [hpow0, one_mul, hadd0, hadd0', mul_add, Finset.mul_sum]
    have hfirst : (1 / Real.sqrt 2) *
        ((1 / Real.sqrt 2) ^ (n + 1 - 1) * steinerPointAllZeros k 1 m) =
        (1 / Real.sqrt 2) ^ (n + 1) * steinerPointAllZeros k 1 m := by
      have : n + 1 - 1 = n := by omega
      rw [this, ← mul_assoc, ← pow_succ']
    have hrest : ∑ x ∈ Finset.range (n + 1 - 1),
        (1 / Real.sqrt 2) *
          ((1 / (Real.sqrt 2 ^ x * (2 : ℝ) ^ (k - (n + 1) - 1 + x))) *
            (if m.val < 2 ^ (k - (n + 1) + x) then 1 / 2 - 1 / (2 * Real.sqrt 2) else 0)) =
        ∑ x ∈ Finset.range n,
          (1 / (Real.sqrt 2 ^ (x + 1) * (2 : ℝ) ^ (k - (n + 1 + 1) - 1 + (x + 1)))) *
            (if m.val < 2 ^ (k - (n + 1 + 1) + (x + 1)) then 1 / 2 - 1 / (2 * Real.sqrt 2)
             else 0) := by
      have hn_eq : n + 1 - 1 = n := by omega
      rw [hn_eq]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hx_lt : x < n := Finset.mem_range.mp hx
      have he1 : k - (n + 1) - 1 + x = k - (n + 1 + 1) - 1 + (x + 1) := by omega
      have he2 : k - (n + 1) + x = k - (n + 1 + 1) + (x + 1) := by omega
      rw [he1, he2, pow_succ']
      ring
    rw [hfirst, hrest]
    ring

/-- **Counterexample to the Literal Final Term of Equation (704–709) (`arxiv.tex:708`)**:
at `k = 3, j = 2` (`s^3_{00}`), unrolling `j - 1 = 1` step stops at `r = j - 2 = 0` (`2^{k-2} = 2`
nonzero entries and denominator `2^{k-3} = 1`); including the displayed `r = j - 1` term
`(1 / ((√2)^{j-1} 2^{k-2})) * (2^{k-1} entries of 1/2 - 1/(2√2))` makes the coordinate sum strictly
exceed `1` (hence exit `convexHull ℝ (regularSimplexTerminals 8)`). -/
theorem steinerPointAllZeros_unrolled_off_by_one_disproof :
    let v_lit : EuclideanSpace ℝ (Fin 8) :=
      (WithLp.equiv 2 (Fin 8 → ℝ)).symm fun m ↦
        (1 / Real.sqrt 2) * steinerPointAllZeros 3 1 m +
          (if m.val < 2 then 1 / 2 - 1 / (2 * Real.sqrt 2) else 0) +
          (1 / (Real.sqrt 2 * 2)) *
            (if m.val < 4 then 1 / 2 - 1 / (2 * Real.sqrt 2) else 0)
    1 < ∑ m : Fin 8, v_lit m ∧
      v_lit ≠ steinerPointAllZeros 3 2 := by
  intro v_lit
  have hs2_gt1 : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs2_pos : 0 < Real.sqrt 2 := zero_lt_one.trans hs2_gt1
  have hsum_s31 : ∑ m : Fin 8, steinerPointAllZeros 3 1 m = 1 := by
    simp [Fin.sum_univ_eight, steinerPointAllZeros_one_apply (by decide : 2 ≤ 3)]
    ring
  have hsum_v : ∑ m : Fin 8, v_lit m =
      1 + (2 / Real.sqrt 2) * (1 / 2 - 1 / (2 * Real.sqrt 2)) := by
    have hsplit : ∑ m : Fin 8, v_lit m =
        (1 / Real.sqrt 2) * (∑ m : Fin 8, steinerPointAllZeros 3 1 m) +
          ∑ m : Fin 8, ((if m.val < 2 then 1 / 2 - 1 / (2 * Real.sqrt 2) else 0) +
            (1 / (Real.sqrt 2 * 2)) *
              (if m.val < 4 then 1 / 2 - 1 / (2 * Real.sqrt 2) else 0)) := by
      change ∑ m : Fin 8,
        (((1 / Real.sqrt 2) * steinerPointAllZeros 3 1 m +
          (if m.val < 2 then 1 / 2 - 1 / (2 * Real.sqrt 2) else 0)) +
          (1 / (Real.sqrt 2 * 2)) *
            (if m.val < 4 then 1 / 2 - 1 / (2 * Real.sqrt 2) else 0)) = _
      simp_rw [add_assoc]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsplit, hsum_s31, mul_one, Fin.sum_univ_eight]
    simp
    field_simp [hs2_pos.ne']
    ring_nf
    rw [show Real.sqrt 2 ^ 3 = Real.sqrt 2 ^ 2 * Real.sqrt 2 by ring,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  have hextra_pos : 0 < (2 / Real.sqrt 2) * (1 / 2 - 1 / (2 * Real.sqrt 2)) := by
    have hdiff : 0 < 1 / 2 - 1 / (2 * Real.sqrt 2) := by
      have : 1 / (2 * Real.sqrt 2) < 1 / 2 :=
        div_lt_div_of_pos_left one_pos (by norm_num) (by linarith)
      linarith
    exact mul_pos (div_pos (by norm_num) hs2_pos) hdiff
  refine ⟨by linarith, fun h_eq ↦ ?_⟩
  have hsum_s32 : ∑ m : Fin 8, steinerPointAllZeros 3 2 m = 1 := by
    have h1 : ∑ m : Fin 8, steinerPointAllZeros 3 2 m =
        (1 / Real.sqrt 2) * (∑ m : Fin 8, steinerPointAllZeros 3 1 m) +
          ∑ m : Fin 8, (if m.val < 2 then 1 / 2 - 1 / (2 * Real.sqrt 2) else 0) := by
      simp_rw [steinerPointAllZeros_succ_apply (by decide : 2 ≤ 2) (by decide : 2 ≤ 3 - 1)]
      simp only [Nat.reduceSub, pow_zero, pow_one, div_one, one_mul]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [h1, hsum_s31, mul_one, Fin.sum_univ_eight]
    simp
    field_simp [hs2_pos.ne']
    ring
  rw [h_eq, hsum_s32] at hsum_v
  linarith

private lemma doubleDim_four_eq (n : ℕ) : doubleDim 4 n = 2 ^ (n + 2) := by
  rw [doubleDim_eq, show 2 ^ (n + 2) = 2 ^ n * 4 by rw [pow_add]; norm_num]

private def euclidCast {m₁ m₂ : ℕ} (h : m₁ = m₂)
    (x : EuclideanSpace ℝ (Fin m₁)) : EuclideanSpace ℝ (Fin m₂) :=
  h ▸ x

private lemma euclidCast_apply {m₁ m₂ : ℕ} (h : m₁ = m₂)
    (x : EuclideanSpace ℝ (Fin m₁)) (i : Fin m₂) :
    euclidCast h x i = x ⟨i.val, h ▸ i.isLt⟩ := by
  subst h; rfl

private lemma mem_steinerPoints_castSimplexTree {m₁ m₂ : ℕ} (h : m₁ = m₂)
    (T : SteinerTree (regularSimplexTerminals m₁)) (x : EuclideanSpace ℝ (Fin m₂)) :
    x ∈ (castSimplexTree h T).steinerPoints ↔ euclidCast h.symm x ∈ T.steinerPoints := by
  subst h; rfl

private lemma castSimplexTree_castSimplexTree {m₁ m₂ m₃ : ℕ}
    (h₁ : m₁ = m₂) (h₂ : m₂ = m₃) (T : SteinerTree (regularSimplexTerminals m₁)) :
    castSimplexTree h₂ (castSimplexTree h₁ T) = castSimplexTree (h₁.trans h₂) T := by
  subst h₁; subst h₂; rfl

private lemma steinerPointAllZeros_split_eq (n j : ℕ) (hj1 : 1 ≤ j) (hjn : j ≤ n + 1)
    (h1 : doubleDim 4 n = 2 ^ (n + 2)) (h2 : 2 * doubleDim 4 n = 2 ^ (n + 3)) :
    euclidCast h2.symm (steinerPointAllZeros (n + 3) j) =
      splitPoint (euclidCast h1.symm (steinerPointAllZeros (n + 2) j)) := by
  ext m
  rw [euclidCast_apply, splitPoint_apply, euclidCast_apply]
  rcases j with _ | _ | j₀
  · omega
  · change (steinerPointAllZeros (n + 3) 1).ofLp ⟨m.val, _⟩ =
      (steinerPointAllZeros (n + 2) 1).ofLp ⟨m.val / 2, _⟩ / 2
    rw [steinerPointAllZeros]
    rfl
  · have hne : j₀ + 2 ≠ n + 2 := by omega
    change steinerPointAllZeros (n + 3) (j₀ + 2) ⟨m.val, _⟩ = _
    rw [steinerPointAllZeros]
    simp only [hne, ↓reduceIte]
    rfl

private lemma iterateDoubleAux_steinerPointAllZeros (n : ℕ) :
    let hBase := isDoublable_and_cost_baseFourSimplexTree.1
    let T_n := (iterateDoubleAux baseFourSimplexTree hBase n).1
    let hT_n := (iterateDoubleAux baseFourSimplexTree hBase n).2
    (∀ j, 1 ≤ j → j ≤ n + 1 →
      euclidCast (doubleDim_four_eq n).symm (steinerPointAllZeros (n + 2) j) ∈ T_n.steinerPoints) ∧
    (hT_n.steinerNeighbor ⟨0, by rw [doubleDim_four_eq]; positivity⟩ :
        EuclideanSpace ℝ (Fin (doubleDim 4 n))) =
      euclidCast (doubleDim_four_eq n).symm (steinerPointAllZeros (n + 2) (n + 1)) ∧
    dist (simplexVertex (doubleDim 4 n) ⟨0, by rw [doubleDim_four_eq]; positivity⟩)
      (hT_n.steinerNeighbor ⟨0, by rw [doubleDim_four_eq]; positivity⟩ :
        EuclideanSpace ℝ (Fin (doubleDim 4 n))) = Real.sqrt (2 / 3) := by
  induction n with
  | zero =>
    dsimp only [iterateDoubleAux, doubleDim]
    have hsp4 := isDoublable_and_cost_baseFourSimplexTree.2.1
    have hBase := isDoublable_and_cost_baseFourSimplexTree.1
    have hs40_mem : steinerPointFour0 ∈ baseFourSimplexTree.steinerPoints := by
      rw [hsp4]; exact Finset.mem_insert_self _ _
    have hadj04 : baseFourSimplexTree.graph.Adj
        ⟨simplexVertex 4 0,
          baseFourSimplexTree.subset_vertices (simplexVertex_mem_regularSimplexTerminals 4 0)⟩
        ⟨steinerPointFour0, (baseFourSimplexTree.mem_steinerPoints.mp hs40_mem).1⟩ := by
      let e6 : Fin 6 ≃ ↥baseFourSimplexTree.vertices := Equiv.ofBijective
        (fun k ↦ ⟨fourVertexMap k, Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩)
        ⟨fun a b h ↦ fourVertexMap_injective (congrArg Subtype.val h), fun v ↦ by
          obtain ⟨k, _, hk⟩ := Finset.mem_image.mp v.2
          exact ⟨k, Subtype.ext hk⟩⟩
      change fourIndexGraph.Adj
        (e6.symm ⟨simplexVertex 4 0, _⟩) (e6.symm ⟨steinerPointFour0, _⟩)
      have he0 : e6.symm ⟨simplexVertex 4 0,
          baseFourSimplexTree.subset_vertices (simplexVertex_mem_regularSimplexTerminals 4 0)⟩ =
          (0 : Fin 6) := e6.symm_apply_eq.mpr rfl
      have he4 : e6.symm ⟨steinerPointFour0,
          (baseFourSimplexTree.mem_steinerPoints.mp hs40_mem).1⟩ =
          (4 : Fin 6) := e6.symm_apply_eq.mpr rfl
      rw [he0, he4, fourIndexGraph_adj_iff]
      exact Finset.mem_insert_self _ _
    have hsn0 : (hBase.steinerNeighbor 0 : EuclideanSpace ℝ (Fin 4)) = steinerPointFour0 :=
      congrArg Subtype.val (hBase.eq_steinerNeighbor_of_adj hadj04).symm
    have hd0 : dist (simplexVertex 4 0) steinerPointFour0 = Real.sqrt (2 / 3) := by
      have hs6_pos : 0 < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
      have h26 : Real.sqrt (2 / 3) = 2 / Real.sqrt 6 := by
        rw [eq_div_iff hs6_pos.ne', ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2 / 3),
          show (2 / 3 * 6 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [EuclideanSpace.dist_eq, h26, ← Real.sqrt_sq (div_pos (by norm_num) hs6_pos).le]
      congr 1
      rw [Fin.sum_univ_four]
      simp [simplexVertex_apply, Real.dist_eq, sq_abs]
      field_simp [hs6_pos.ne']
      ring_nf
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
      norm_num
    have hs40_eq : euclidCast (doubleDim_four_eq 0).symm (steinerPointAllZeros 2 1) =
        steinerPointFour0 := by
      ext i
      rw [euclidCast_apply, steinerPointAllZeros]
      rfl
    have hzero : (⟨0, by decide⟩ : Fin 4) = 0 := Fin.ext rfl
    refine ⟨fun j hj1 hj2 ↦ ?_, ?_, ?_⟩
    · have hj : j = 1 := by omega
      subst hj
      change euclidCast (doubleDim_four_eq 0).symm (steinerPointAllZeros 2 1) ∈
        baseFourSimplexTree.steinerPoints
      rw [hs40_eq]
      exact hs40_mem
    · change (hBase.steinerNeighbor ⟨0, by decide⟩ : EuclideanSpace ℝ (Fin 4)) =
        euclidCast (doubleDim_four_eq 0).symm (steinerPointAllZeros 2 1)
      rw [hzero, hs40_eq]
      exact hsn0
    · change dist (simplexVertex 4 ⟨0, by decide⟩)
          (hBase.steinerNeighbor ⟨0, by decide⟩ : EuclideanSpace ℝ (Fin 4)) = Real.sqrt (2 / 3)
      rw [hzero, hsn0]
      exact hd0
  | succ n ih =>
    obtain ⟨ih_mem, ih_sn, ih_dist⟩ := ih
    dsimp only [iterateDoubleAux, doubleDim]
    set hBase := isDoublable_and_cost_baseFourSimplexTree.1
    set T_n := (iterateDoubleAux baseFourSimplexTree hBase n).1
    set hT_n := (iterateDoubleAux baseFourSimplexTree hBase n).2
    set T_next := doubleSimplexTree T_n hT_n
    set hT_next := (isDoublable_and_cost_doubleSimplexTree T_n hT_n).1
    have hsp_next : T_next.steinerPoints =
        T_n.steinerPoints.image splitPoint ∪ Finset.univ.image hT_n.doubledFermatPoint :=
      (isDoublable_and_cost_doubleSimplexTree T_n hT_n).2.1
    have h0_lt_n : 0 < doubleDim 4 n := by rw [doubleDim_four_eq]; positivity
    have h0_lt_next : 0 < 2 * doubleDim 4 n := by omega
    have hsn_next : (hT_next.steinerNeighbor ⟨0, h0_lt_next⟩ :
        EuclideanSpace ℝ (Fin (2 * doubleDim 4 n))) =
        hT_n.doubledFermatPoint ⟨0, h0_lt_n⟩ := by
      have := doubleSimplexTree_steinerNeighbor T_n hT_n ⟨0, h0_lt_next⟩
      simpa [T_next, hT_next] using this
    have h2_eq : 2 * doubleDim 4 n = 2 ^ (n + 3) := doubleDim_four_eq (n + 1)
    have hfermat_eq : euclidCast h2_eq.symm
        (steinerPointAllZeros (n + 3) (n + 2)) =
        hT_n.doubledFermatPoint ⟨0, h0_lt_n⟩ := by
      have hgeom := hT_n.doubledFermatPoint_geometry ⟨0, h0_lt_n⟩
      set c := splitPoint (simplexVertex (doubleDim 4 n) ⟨0, h0_lt_n⟩)
      set s' := splitPoint
        (hT_n.steinerNeighbor ⟨0, h0_lt_n⟩ : EuclideanSpace ℝ (Fin (doubleDim 4 n)))
      have hdist_cs' : dist c s' = 1 / Real.sqrt 3 := by
        rw [dist_splitPoint, ih_dist]
        have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
        have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
        rw [div_eq_div_iff hs2_pos.ne' hs3_pos.ne', one_mul,
          ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2 / 3),
          show (2 / 3 * 3 : ℝ) = 2 by norm_num]
      have hunit : unitVec c s' = Real.sqrt 3 • (s' - c) := by
        rw [unitVec_eq_smul_sub, hdist_cs', one_div, inv_inv]
      have hfermat_comb : hT_n.doubledFermatPoint ⟨0, h0_lt_n⟩ =
          (1 / Real.sqrt 2) • s' + (1 - 1 / Real.sqrt 2) • c := by
        rw [hgeom.1, hunit, smul_smul]
        have hsqrt6 : (1 / Real.sqrt 6) * Real.sqrt 3 = 1 / Real.sqrt 2 := by
          have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
          have hs6_pos : 0 < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
          rw [mul_comm, ← div_eq_mul_one_div, div_eq_div_iff hs6_pos.ne' hs2_pos.ne',
            ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3),
            show (3 * 2 : ℝ) = 6 by norm_num, one_mul]
        rw [hsqrt6]
        ext i
        simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        ring
      have hs'_eq : s' = euclidCast h2_eq.symm (steinerPointAllZeros (n + 3) (n + 1)) := by
        rw [steinerPointAllZeros_split_eq n (n + 1) (by omega) le_rfl
          (doubleDim_four_eq n) h2_eq]
        dsimp only [s']
        rw [ih_sn]
      ext m
      rw [euclidCast_apply]
      change steinerPointAllZeros (n + 3) (n + 2) ⟨m.val, _⟩ = _
      rw [steinerPointAllZeros]
      simp only [↓reduceIte]
      change (1 / Real.sqrt 2) * steinerPointAllZeros (n + 3) (n + 1) ⟨m.val, _⟩ +
          (if m.val < 2 then 1 / 2 - 1 / (2 * Real.sqrt 2) else 0) = _
      rw [hfermat_comb, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul,
        hs'_eq, euclidCast_apply]
      have hc_apply : c m = if m.val < 2 then 1 / 2 else 0 := by
        dsimp only [c]
        rw [splitPoint_apply, simplexVertex_apply]
        have hiff : (⟨m.val / 2, by omega⟩ : Fin (doubleDim 4 n)) = ⟨0, h0_lt_n⟩ ↔ m.val < 2 := by
          rw [Fin.ext_iff]; dsimp; omega
        simp only [hiff]
        split_ifs <;> ring
      rw [hc_apply]
      split_ifs <;> ring
    have hd_next : dist (simplexVertex (2 * doubleDim 4 n) ⟨0, h0_lt_next⟩)
        (hT_next.steinerNeighbor ⟨0, h0_lt_next⟩ :
          EuclideanSpace ℝ (Fin (2 * doubleDim 4 n))) = Real.sqrt (2 / 3) := by
      rw [hsn_next]
      exact (hT_n.doubledFermatPoint_geometry ⟨0, h0_lt_n⟩).2.1
    refine ⟨fun j hj1 hj2 ↦ ?_, ?_, ?_⟩
    · by_cases htop : j = n + 2
      · subst htop
        change euclidCast h2_eq.symm (steinerPointAllZeros (n + 3) (n + 2)) ∈ T_next.steinerPoints
        rw [hfermat_eq, hsp_next]
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨0, h0_lt_n⟩, Finset.mem_univ _, rfl⟩)
      · have hjn : j ≤ n + 1 := by omega
        change euclidCast h2_eq.symm (steinerPointAllZeros (n + 3) j) ∈ T_next.steinerPoints
        rw [steinerPointAllZeros_split_eq n j hj1 hjn (doubleDim_four_eq n) h2_eq, hsp_next]
        exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (ih_mem j hj1 hjn))
    · change (hT_next.steinerNeighbor ⟨0, h0_lt_next⟩ :
          EuclideanSpace ℝ (Fin (2 * doubleDim 4 n))) =
        euclidCast h2_eq.symm (steinerPointAllZeros (n + 3) (n + 2))
      exact hsn_next.trans hfermat_eq.symm
    · change dist (simplexVertex (2 * doubleDim 4 n) ⟨0, h0_lt_next⟩)
          (hT_next.steinerNeighbor ⟨0, h0_lt_next⟩ :
            EuclideanSpace ℝ (Fin (2 * doubleDim 4 n))) = Real.sqrt (2 / 3)
      exact hd_next

private lemma powerOfTwoSimplexTree_eq_cast (n : ℕ) (hk : 2 ≤ n + 2) :
    powerOfTwoSimplexTree (n + 2) hk =
      castSimplexTree (doubleDim_four_eq n)
        (iterateDoubleAux baseFourSimplexTree
          isDoublable_and_cost_baseFourSimplexTree.1 n).1 := by
  have aux : ∀ m (hm : m = n) (h₁ : doubleDim 4 m = 2 ^ m * 4)
      (h₂ : 2 ^ m * 4 = 2 ^ (n + 2)),
      castSimplexTree h₂ (castSimplexTree h₁
        (iterateDoubleAux baseFourSimplexTree
          isDoublable_and_cost_baseFourSimplexTree.1 m).1) =
        castSimplexTree (doubleDim_four_eq n)
          (iterateDoubleAux baseFourSimplexTree
            isDoublable_and_cost_baseFourSimplexTree.1 n).1 := by
    rintro _ rfl h₁ h₂
    rw [castSimplexTree_castSimplexTree]
  exact aux (n + 2 - 2) (Nat.add_sub_cancel n 2) _ _

/-- For every `k ≥ 2` and `1 ≤ j ≤ k - 1`, the explicit coordinate vector
`steinerPointAllZeros k j` belongs to `(powerOfTwoSimplexTree k hk).steinerPoints` (linking
Section 5.3's coordinate formulas `arxiv.tex:674-709` directly to the tree-doubling construction
`powerOfTwoSimplexTree`). -/
theorem steinerPointAllZeros_mem_steinerPoints {k j : ℕ} (hk : 2 ≤ k)
    (hj1 : 1 ≤ j) (hjk : j ≤ k - 1) :
    steinerPointAllZeros k j ∈ (powerOfTwoSimplexTree k hk).steinerPoints := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [powerOfTwoSimplexTree_eq_cast n hk, mem_steinerPoints_castSimplexTree]
  exact (iterateDoubleAux_steinerPointAllZeros n).1 j hj1 (by omega)

/-! ### 3. Conjecture 5.11 and Proposition 5.12 (Asymptotic Steiner Ratio) -/

/-- **Conjecture 5.11 (Power-of-Two Case; `arxiv.tex:714-715`)**:
the power-of-two tree-doubling construction `powerOfTwoSimplexTree k hk` (`k ≥ 2`, together with the
single segment on `regularSimplexTerminals 2` for `k = 1`) yields an optimal Steiner tree for every
regular `2^k`-simplex. -/
@[expose]
def PowerOfTwoSimplexOptimalityConjecture : Prop :=
  ∀ (k : ℕ) (hk : 2 ≤ k), (powerOfTwoSimplexTree k hk).IsOptimal

theorem powerOfTwoSimplexOptimalityConjecture_iff :
    PowerOfTwoSimplexOptimalityConjecture ↔
      ∀ (k : ℕ) (hk : 2 ≤ k), (powerOfTwoSimplexTree k hk).IsOptimal := Iff.rfl

/-- **Conjecture 5.11 (General `d ≥ 3` Iterated Doubling Case; `arxiv.tex:715-716`)**:
for every `d ≥ 3` and `k ≥ 0`, iterating `doubleSimplexTree` `k` times from an optimal Steiner tree
of `regularSimplexTerminals d` yields an optimal Steiner tree of
`regularSimplexTerminals (2^k * d)`. -/
@[expose]
def IteratedDoublingGeneralOptimalityConjecture : Prop :=
  ∀ (d : ℕ) (hd : 3 ≤ d) (k : ℕ) (T : SteinerTree (regularSimplexTerminals d))
    (hopt : T.IsOptimal),
    (iterateDoubleSimplexTree k T (isDoublableSimplexTree_of_isOptimal hd T hopt)).IsOptimal

theorem iteratedDoublingGeneralOptimalityConjecture_iff :
    IteratedDoublingGeneralOptimalityConjecture ↔
      ∀ (d : ℕ) (hd : 3 ≤ d) (k : ℕ) (T : SteinerTree (regularSimplexTerminals d))
        (hopt : T.IsOptimal),
        (iterateDoubleSimplexTree k T (isDoublableSimplexTree_of_isOptimal hd T hopt)).IsOptimal :=
  Iff.rfl

/-- Steiner ratio `T.cost / infSpanningTreeCost P` of an individual Steiner tree `T`
(`arxiv.tex:723`). -/
@[expose]
def treeSteinerRatio {E : Type*} [PseudoMetricSpace E] {P : Finset E}
    (T : SteinerTree P) : ℝ :=
  T.cost / infSpanningTreeCost P

theorem treeSteinerRatio_eq {E : Type*} [PseudoMetricSpace E] {P : Finset E}
    (T : SteinerTree P) : treeSteinerRatio T = T.cost / infSpanningTreeCost P := rfl

@[simp]
theorem treeSteinerRatio_castSimplexTree {m₁ m₂ : ℕ} (h : m₁ = m₂)
    (T : SteinerTree (regularSimplexTerminals m₁)) :
    treeSteinerRatio (castSimplexTree h T) = treeSteinerRatio T := by
  subst h; rfl

/-- **Equation (`*`) of Proposition 5.12 (`arxiv.tex:730`)**:
for any doublable Steiner tree `T₀` of the regular `d`-simplex and `ℓ k := treeSteinerRatio T_k`,
`ℓ (k + 1) = (ℓ k * (d * 2^k - 1) - (d * 2^k) / √6 + d * 2^(k + 1) * √(2 / 3)) /
  ((d * 2^(k + 1) - 1) * √2)`. -/
theorem prop_5_16_steinerRatio_recurrence {d : ℕ}
    (T₀ : SteinerTree (regularSimplexTerminals d)) (hT₀ : IsDoublableSimplexTree T₀)
    (k : ℕ) :
    let ℓ := fun m : ℕ ↦ treeSteinerRatio (iterateDoubleSimplexTree m T₀ hT₀)
    ℓ (k + 1) =
      (ℓ k * ((d : ℝ) * (2 : ℝ) ^ k - 1) - ((d : ℝ) * (2 : ℝ) ^ k) / Real.sqrt 6 +
        (d : ℝ) * (2 : ℝ) ^ (k + 1) * Real.sqrt (2 / 3)) /
        (((d : ℝ) * (2 : ℝ) ^ (k + 1) - 1) * Real.sqrt 2) := by
  intro ℓ
  have hd3 := hT₀.three_le
  have h1_k : 1 ≤ 2 ^ k * d := Nat.mul_pos (Nat.one_le_pow k 2 (by decide)) (by omega)
  have h1_k1 : 1 ≤ 2 ^ (k + 1) * d := Nat.mul_pos (Nat.one_le_pow (k + 1) 2 (by decide)) (by omega)
  have hℓ_eq : ∀ m : ℕ, (hm1 : 1 ≤ 2 ^ m * d) →
      ℓ m = (iterateDoubleAux T₀ hT₀ m).1.cost /
        (((d : ℝ) * (2 : ℝ) ^ m - 1) * Real.sqrt 2) := by
    intro m hm1
    dsimp [ℓ, iterateDoubleSimplexTree]
    rw [treeSteinerRatio_castSimplexTree, treeSteinerRatio,
      infSpanningTreeCost_regularSimplexTerminals (by rw [doubleDim_eq]; exact hm1),
      show (doubleDim d m : ℝ) = ((2 ^ m * d : ℕ) : ℝ) from congrArg Nat.cast (doubleDim_eq d m)]
    push_cast
    ring_nf
  rw [hℓ_eq (k + 1) h1_k1, hℓ_eq k h1_k]
  have hstep := (isDoublable_and_cost_doubleSimplexTree
    (iterateDoubleAux T₀ hT₀ k).1 (iterateDoubleAux T₀ hT₀ k).2).2.2
  change (doubleSimplexTree (iterateDoubleAux T₀ hT₀ k).1 (iterateDoubleAux T₀ hT₀ k).2).cost /
    (((d : ℝ) * (2 : ℝ) ^ (k + 1) - 1) * Real.sqrt 2) = _
  rw [hstep,
    show (doubleDim d k : ℝ) = ((2 ^ k * d : ℕ) : ℝ) from congrArg Nat.cast (doubleDim_eq d k)]
  have hs2_ne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hden_pos : 0 < (d : ℝ) * (2 : ℝ) ^ k - 1 := by
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    have hd_r : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
    nlinarith
  have hcancel : (iterateDoubleAux T₀ hT₀ k).1.cost /
      (((d : ℝ) * (2 : ℝ) ^ k - 1) * Real.sqrt 2) * ((d : ℝ) * (2 : ℝ) ^ k - 1) =
      (iterateDoubleAux T₀ hT₀ k).1.cost / Real.sqrt 2 := by
    have hden_ne : (d : ℝ) * (2 : ℝ) ^ k - 1 ≠ 0 := hden_pos.ne'
    field_simp
  push_cast
  congr 1
  rw [hcancel, pow_succ' (2 : ℝ) k]
  ring

/-- **Proposition 5.12 (`arxiv.tex:721-724`)**:
for any doublable (and in particular any optimal, `d ≥ 3`) Steiner tree `T₀` of the regular
`d`-simplex, let `T_k := iterateDoubleSimplexTree k T₀ hT₀` and `ℓ_k := treeSteinerRatio T_k`. If
`lim_{k → ∞} ℓ_k = L` exists, then `L = √3 / (√2 * (2√2 - 1))`. -/
theorem prop_5_16_limiting_steinerRatio {d : ℕ}
    (T₀ : SteinerTree (regularSimplexTerminals d)) (hT₀ : IsDoublableSimplexTree T₀)
    {L : ℝ}
    (hL : Filter.Tendsto (fun k : ℕ ↦ treeSteinerRatio (iterateDoubleSimplexTree k T₀ hT₀))
      Filter.atTop (nhds L)) :
    L = Real.sqrt 3 / (Real.sqrt 2 * (2 * Real.sqrt 2 - 1)) := by
  let ℓ := fun k : ℕ ↦ treeSteinerRatio (iterateDoubleSimplexTree k T₀ hT₀)
  change Filter.Tendsto ℓ Filter.atTop (nhds L) at hL
  have hd3 := hT₀.three_le
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs6_eq : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  let u : ℕ → ℝ := fun k ↦ (1 / (d : ℝ)) * (1 / 2 : ℝ) ^ (k + 1)
  have hu_lim : Filter.Tendsto u Filter.atTop (nhds 0) := by
    have hpow : Filter.Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hshift : Filter.Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1)) Filter.atTop (nhds 0) :=
      (Filter.tendsto_add_atTop_iff_nat 1).mpr hpow
    simpa [u, mul_zero] using hshift.const_mul (1 / (d : ℝ))
  have hpoly : ∀ k : ℕ,
      ℓ (k + 1) * ((1 - u k) * Real.sqrt 2) =
        ℓ k * (1 / 2 - u k) - 1 / (2 * Real.sqrt 6) + Real.sqrt (2 / 3) := by
    intro k
    have hrec : ℓ (k + 1) =
        (ℓ k * ((d : ℝ) * (2 : ℝ) ^ k - 1) - ((d : ℝ) * (2 : ℝ) ^ k) / Real.sqrt 6 +
          (d : ℝ) * (2 : ℝ) ^ (k + 1) * Real.sqrt (2 / 3)) /
          (((d : ℝ) * (2 : ℝ) ^ (k + 1) - 1) * Real.sqrt 2) :=
      prop_5_16_steinerRatio_recurrence T₀ hT₀ k
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
    have hD_pos : (0 : ℝ) < (d : ℝ) * (2 : ℝ) ^ (k + 1) - 1 := by
      have hk1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      have : (2 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by rw [pow_succ']; linarith
      have hdr : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
      nlinarith
    have hmul := congrArg (· * (((d : ℝ) * (2 : ℝ) ^ (k + 1) - 1) * Real.sqrt 2) /
      ((d : ℝ) * (2 : ℝ) ^ (k + 1))) hrec
    have hu_def : u k = 1 / ((d : ℝ) * (2 : ℝ) ^ (k + 1)) := by
      dsimp [u]; rw [one_div_pow]; field_simp [hd_pos.ne', hpow_pos.ne']
    have h1 : (((d : ℝ) * (2 : ℝ) ^ (k + 1) - 1) * Real.sqrt 2) /
        ((d : ℝ) * (2 : ℝ) ^ (k + 1)) = (1 - u k) * Real.sqrt 2 := by
      rw [hu_def]; field_simp [hd_pos.ne', hpow_pos.ne']
    have h2 : (ℓ k * ((d : ℝ) * (2 : ℝ) ^ k - 1) - ((d : ℝ) * (2 : ℝ) ^ k) / Real.sqrt 6 +
        (d : ℝ) * (2 : ℝ) ^ (k + 1) * Real.sqrt (2 / 3)) / ((d : ℝ) * (2 : ℝ) ^ (k + 1)) =
        ℓ k * (1 / 2 - u k) - 1 / (2 * Real.sqrt 6) + Real.sqrt (2 / 3) := by
      rw [hu_def, pow_succ' (2 : ℝ) k]
      have hp_ne : (2 : ℝ) ^ k ≠ 0 := by positivity
      field_simp [hd_pos.ne', hp_ne]
    rw [div_mul_cancel₀ _ (mul_pos hD_pos hs2_pos).ne', mul_div_assoc, h1, h2] at hmul
    exact hmul
  have hL_shift : Filter.Tendsto (fun k : ℕ ↦ ℓ (k + 1)) Filter.atTop (nhds L) :=
    (Filter.tendsto_add_atTop_iff_nat 1).mpr hL
  have hlhs : Filter.Tendsto (fun k : ℕ ↦ ℓ (k + 1) * ((1 - u k) * Real.sqrt 2))
      Filter.atTop (nhds (L * ((1 - 0) * Real.sqrt 2))) :=
    hL_shift.mul ((tendsto_const_nhds.sub hu_lim).mul tendsto_const_nhds)
  have hrhs : Filter.Tendsto
      (fun k : ℕ ↦ ℓ k * (1 / 2 - u k) - 1 / (2 * Real.sqrt 6) + Real.sqrt (2 / 3))
      Filter.atTop (nhds (L * (1 / 2 - 0) - 1 / (2 * Real.sqrt 6) + Real.sqrt (2 / 3))) :=
    ((hL.mul (tendsto_const_nhds.sub hu_lim)).sub tendsto_const_nhds).add tendsto_const_nhds
  have heq_fn : (fun k : ℕ ↦ ℓ (k + 1) * ((1 - u k) * Real.sqrt 2)) =
      (fun k : ℕ ↦ ℓ k * (1 / 2 - u k) - 1 / (2 * Real.sqrt 6) + Real.sqrt (2 / 3)) :=
    funext hpoly
  rw [heq_fn] at hlhs
  have hfp := tendsto_nhds_unique hlhs hrhs
  have h2s2_gt1 : 1 < 2 * Real.sqrt 2 := by
    have : (1 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have h23 : Real.sqrt (2 / 3) = Real.sqrt 2 / Real.sqrt 3 :=
    Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2) 3
  have hrad : Real.sqrt (2 / 3) - 1 / (2 * Real.sqrt 6) = Real.sqrt 3 / (2 * Real.sqrt 2) := by
    rw [h23, hs6_eq]
    have hs2_ne : Real.sqrt 2 ≠ 0 := hs2_pos.ne'
    have hs3_ne : Real.sqrt 3 ≠ 0 := hs3_pos.ne'
    field_simp; ring_nf
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; ring
  have hL_lin : L * ((2 * Real.sqrt 2 - 1) / 2) = Real.sqrt 3 / (2 * Real.sqrt 2) := by
    linear_combination hfp + hrad
  have h2s2_ne : 2 * Real.sqrt 2 - 1 ≠ 0 := by linarith
  have hL_mul := congrArg (· * (2 * Real.sqrt 2)) hL_lin
  rw [div_mul_cancel₀ _ (mul_ne_zero two_ne_zero hs2_pos.ne')] at hL_mul
  rw [eq_div_iff (mul_ne_zero hs2_pos.ne' h2s2_ne)]
  linear_combination hL_mul

/-- **Unconditional Convergence & Closed Form for `ℓ_k` (`arxiv.tex:728-747`)**:
for every doublable Steiner tree `T₀` of the regular `d`-simplex, `ℓ_k` satisfies the exact closed
form
`ℓ k = L_lim + (L_lim + (ℓ 0 * (d - 1) - L_lim * d) * (1 / √2)^k) / (d * 2^k - 1)`
and converges unconditionally to `L_lim = √3 / (√2 * (2√2 - 1))`. -/
theorem prop_5_16_tendsto_steinerRatio {d : ℕ}
    (T₀ : SteinerTree (regularSimplexTerminals d)) (hT₀ : IsDoublableSimplexTree T₀) :
    let ℓ := fun k : ℕ ↦ treeSteinerRatio (iterateDoubleSimplexTree k T₀ hT₀)
    let L_lim := Real.sqrt 3 / (Real.sqrt 2 * (2 * Real.sqrt 2 - 1))
    (∀ k : ℕ,
      ℓ k = L_lim +
        (L_lim + (ℓ 0 * ((d : ℝ) - 1) - L_lim * (d : ℝ)) * (1 / Real.sqrt 2) ^ k) /
          ((d : ℝ) * (2 : ℝ) ^ k - 1)) ∧
    Filter.Tendsto ℓ Filter.atTop (nhds L_lim) := by
  intro ℓ L_lim
  have hd3 := hT₀.three_le
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs6_eq : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have h2s2_gt1 : 1 < 2 * Real.sqrt 2 := by
    have : (1 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have h2s2_ne : 2 * Real.sqrt 2 - 1 ≠ 0 := by linarith
  have h23 : Real.sqrt (2 / 3) = Real.sqrt 2 / Real.sqrt 3 :=
    Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2) 3
  have hA_closed : ∀ k : ℕ,
      ℓ k * ((d : ℝ) * (2 : ℝ) ^ k - 1) =
        L_lim * (d : ℝ) * (2 : ℝ) ^ k +
          (ℓ 0 * ((d : ℝ) - 1) - L_lim * (d : ℝ)) * (1 / Real.sqrt 2) ^ k := by
    intro k
    induction k with
    | zero => ring
    | succ k ih =>
      have hrec : ℓ (k + 1) =
          (ℓ k * ((d : ℝ) * (2 : ℝ) ^ k - 1) - ((d : ℝ) * (2 : ℝ) ^ k) / Real.sqrt 6 +
            (d : ℝ) * (2 : ℝ) ^ (k + 1) * Real.sqrt (2 / 3)) /
            (((d : ℝ) * (2 : ℝ) ^ (k + 1) - 1) * Real.sqrt 2) :=
        prop_5_16_steinerRatio_recurrence T₀ hT₀ k
      have hD_pos : (0 : ℝ) < (d : ℝ) * (2 : ℝ) ^ (k + 1) - 1 := by
        have : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := one_le_pow₀ (by norm_num)
        have hdr : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
        nlinarith
      have hcancel : ∀ x : ℝ, x / (((d : ℝ) * (2 : ℝ) ^ (k + 1) - 1) * Real.sqrt 2) *
          ((d : ℝ) * (2 : ℝ) ^ (k + 1) - 1) = x / Real.sqrt 2 := fun x ↦ by
        field_simp [hD_pos.ne', hs2_pos.ne']
      rw [hrec, hcancel, ih]
      have hrad : -(1 / Real.sqrt 6) + 2 * Real.sqrt (2 / 3) = L_lim * (2 * Real.sqrt 2 - 1) := by
        dsimp [L_lim]
        rw [div_mul_eq_mul_div, mul_div_mul_right _ _ h2s2_ne, hs6_eq, h23]
        have hs2_ne : Real.sqrt 2 ≠ 0 := hs2_pos.ne'
        have hs3_ne : Real.sqrt 3 ≠ 0 := hs3_pos.ne'
        field_simp; ring_nf
        rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
        ring
      rw [pow_succ' (2 : ℝ) k, pow_succ' (1 / Real.sqrt 2) k]
      have hkey : (-(d : ℝ) * (2 : ℝ) ^ k / Real.sqrt 6 +
          (d : ℝ) * (2 * (2 : ℝ) ^ k) * Real.sqrt (2 / 3)) =
          (d : ℝ) * (2 : ℝ) ^ k * (L_lim * (2 * Real.sqrt 2 - 1)) := by
        rw [← hrad]; ring
      have hsub_add : L_lim * (d : ℝ) * (2 : ℝ) ^ k +
          (ℓ 0 * ((d : ℝ) - 1) - L_lim * (d : ℝ)) * (1 / Real.sqrt 2) ^ k -
          (d : ℝ) * (2 : ℝ) ^ k / Real.sqrt 6 +
          (d : ℝ) * (2 * (2 : ℝ) ^ k) * Real.sqrt (2 / 3) =
          L_lim * (d : ℝ) * (2 : ℝ) ^ k * (2 * Real.sqrt 2) +
          (ℓ 0 * ((d : ℝ) - 1) - L_lim * (d : ℝ)) * (1 / Real.sqrt 2) ^ k := by
        linear_combination hkey
      rw [hsub_add]
      have hs2_ne : Real.sqrt 2 ≠ 0 := hs2_pos.ne'
      field_simp
  have hclosed : ∀ k : ℕ,
      ℓ k = L_lim +
        (L_lim + (ℓ 0 * ((d : ℝ) - 1) - L_lim * (d : ℝ)) * (1 / Real.sqrt 2) ^ k) /
          ((d : ℝ) * (2 : ℝ) ^ k - 1) := by
    intro k
    have hD_pos : (0 : ℝ) < (d : ℝ) * (2 : ℝ) ^ k - 1 := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      have hdr : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
      nlinarith
    have hA := hA_closed k
    field_simp [hD_pos.ne']
    linarith
  refine ⟨hclosed, ?_⟩
  have hrew : ℓ = fun k : ℕ ↦ L_lim +
      (L_lim + (ℓ 0 * ((d : ℝ) - 1) - L_lim * (d : ℝ)) * (1 / Real.sqrt 2) ^ k) *
        ((1 / 2 : ℝ) ^ k / ((d : ℝ) - (1 / 2 : ℝ) ^ k)) := by
    ext k
    rw [hclosed k]
    have hp_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hD_pos : (0 : ℝ) < (d : ℝ) * (2 : ℝ) ^ k - 1 := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      have hdr : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
      nlinarith
    have hD2_pos : (0 : ℝ) < (d : ℝ) - (1 / 2 : ℝ) ^ k := by
      have : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hdr : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
      linarith
    congr 1
    have hfrac : (1 / 2 : ℝ) ^ k / ((d : ℝ) - (1 / 2 : ℝ) ^ k) =
        1 / ((d : ℝ) * (2 : ℝ) ^ k - 1) := by
      rw [one_div_pow]; field_simp [hp_pos.ne', hD_pos.ne']
    rw [hfrac, mul_one_div]
  rw [hrew]
  have hr1 : Filter.Tendsto (fun k : ℕ ↦ (1 / Real.sqrt 2) ^ k) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      ((div_lt_one hs2_pos).mpr (by
        rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)))
  have hr2 : Filter.Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hdr_ne : (d : ℝ) - 0 ≠ 0 := by
    have hdr : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
    linarith
  have hlim_num : Filter.Tendsto
      (fun k : ℕ ↦ L_lim + (ℓ 0 * ((d : ℝ) - 1) - L_lim * (d : ℝ)) * (1 / Real.sqrt 2) ^ k)
      Filter.atTop (nhds (L_lim + (ℓ 0 * ((d : ℝ) - 1) - L_lim * (d : ℝ)) * 0)) :=
    (tendsto_const_nhds (x := L_lim)).add
      (hr1.const_mul (ℓ 0 * ((d : ℝ) - 1) - L_lim * (d : ℝ)))
  have hlim_den : Filter.Tendsto
      (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k / ((d : ℝ) - (1 / 2 : ℝ) ^ k))
      Filter.atTop (nhds (0 / ((d : ℝ) - 0))) :=
    hr2.div ((tendsto_const_nhds (x := (d : ℝ))).sub hr2) hdr_ne
  have hlim := (tendsto_const_nhds (x := L_lim)).add (hlim_num.mul hlim_den)
  simp only [mul_zero, add_zero, zero_div] at hlim
  exact hlim

/-- **Strict Monotonicity for the `d = 4` Power-of-Two Sequence (`arxiv.tex:746-747`)**:
starting from `baseFourSimplexTree`, the Steiner-ratio sequence `ℓ k` strictly exceeds
`√3 / (√2 * (2√2 - 1))` for all `k` and is strictly decreasing (`StrictAnti ℓ`). -/
theorem prop_5_16_strictAnti_baseFourSimplexTree :
    let hT₀ := isDoublable_and_cost_baseFourSimplexTree.1
    let ℓ := fun k : ℕ ↦ treeSteinerRatio (iterateDoubleSimplexTree k baseFourSimplexTree hT₀)
    let L_lim := Real.sqrt 3 / (Real.sqrt 2 * (2 * Real.sqrt 2 - 1))
    (∀ k : ℕ, L_lim < ℓ k) ∧ StrictAnti ℓ := by
  intro hT₀ ℓ L_lim
  obtain ⟨hclosed, _⟩ := prop_5_16_tendsto_steinerRatio baseFourSimplexTree hT₀
  dsimp only at hclosed
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs6_eq : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hℓ0 : ℓ 0 = (1 + Real.sqrt 6) / (3 * Real.sqrt 2) := by
    dsimp only [ℓ, iterateDoubleSimplexTree]
    rw [treeSteinerRatio_castSimplexTree]
    change baseFourSimplexTree.cost / infSpanningTreeCost (regularSimplexTerminals 4) = _
    rw [isDoublable_and_cost_baseFourSimplexTree.2.2,
      infSpanningTreeCost_regularSimplexTerminals (by decide : 1 ≤ 4)]
    norm_num
  have hs2_gt : (7 / 5 : ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hs2_lt : Real.sqrt 2 < 10 / 7 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  have hs3_gt : (17 / 10 : ℝ) < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hs3_lt : Real.sqrt 3 < 26 / 15 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  have hL_den : Real.sqrt 2 * (2 * Real.sqrt 2 - 1) = 4 - Real.sqrt 2 := by
    have : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num); nlinarith
  have hL_gt : 13 / 20 < L_lim := by
    dsimp only [L_lim]; rw [hL_den, lt_div_iff₀ (by linarith)]; linarith
  have hL_lt : L_lim < 17 / 25 := by
    dsimp only [L_lim]; rw [hL_den, div_lt_iff₀ (by linarith)]; linarith
  have h3ℓ0_eq : ℓ 0 * 3 = 1 / Real.sqrt 2 + Real.sqrt 3 := by
    rw [hℓ0, hs6_eq]; field_simp [hs2_pos.ne']
  have hinv_gt : 7 / 10 < 1 / Real.sqrt 2 := by rw [div_lt_div_iff₀ (by norm_num) hs2_pos]; linarith
  have hinv_lt : 1 / Real.sqrt 2 < 5 / 7 := by rw [div_lt_div_iff₀ hs2_pos (by norm_num)]; linarith
  let C₀ : ℝ := ℓ 0 * ((4 : ℝ) - 1) - L_lim * (4 : ℝ)
  have hC₀_gt : -8 / 25 < C₀ := by dsimp only [C₀]; linarith [h3ℓ0_eq, hinv_gt, hs3_gt, hL_lt]
  have hC₀_neg : C₀ < 0 := by dsimp only [C₀]; linarith [h3ℓ0_eq, hinv_lt, hs3_lt, hL_gt]
  have hclosed' : ∀ k : ℕ, ℓ k = L_lim +
      (L_lim + C₀ * (1 / Real.sqrt 2) ^ k) / ((4 : ℝ) * (2 : ℝ) ^ k - 1) := fun k ↦ by
    simpa only [ℓ, L_lim, C₀, Nat.cast_ofNat] using hclosed k
  have hr_pos : 0 < 1 / Real.sqrt 2 := div_pos one_pos hs2_pos
  have hr_lt1 : 1 / Real.sqrt 2 < 1 := by linarith
  have hgt_all : ∀ k : ℕ, L_lim < ℓ k := by
    intro k; rw [hclosed' k]
    have hD_pos : (0 : ℝ) < (4 : ℝ) * (2 : ℝ) ^ k - 1 := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num); linarith
    have hrk_le1 : (1 / Real.sqrt 2) ^ k ≤ 1 := pow_le_one₀ hr_pos.le hr_lt1.le
    have hC₀_rk : C₀ ≤ C₀ * (1 / Real.sqrt 2) ^ k := by nlinarith
    have hnum_pos : 0 < L_lim + C₀ * (1 / Real.sqrt 2) ^ k := by linarith
    linarith [div_pos hnum_pos hD_pos]
  have hstep_lt : ∀ k : ℕ, ℓ (k + 1) < ℓ k := by
    intro k
    rw [hclosed' (k + 1), hclosed' k]
    have hp_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    have hDk_pos : (0 : ℝ) < (4 : ℝ) * (2 : ℝ) ^ k - 1 := by linarith
    have hDk1_pos : (0 : ℝ) < (4 : ℝ) * (2 : ℝ) ^ (k + 1) - 1 := by
      rw [pow_succ']; linarith
    have hrk_pos : 0 < (1 / Real.sqrt 2) ^ k := pow_pos hr_pos k
    have hrk_le1 : (1 / Real.sqrt 2) ^ k ≤ 1 := pow_le_one₀ hr_pos.le hr_lt1.le
    suffices hdiff : 0 <
        ((L_lim + C₀ * (1 / Real.sqrt 2) ^ k) / ((4 : ℝ) * (2 : ℝ) ^ k - 1) -
          (L_lim + C₀ * (1 / Real.sqrt 2) ^ (k + 1)) / ((4 : ℝ) * (2 : ℝ) ^ (k + 1) - 1)) *
        (((4 : ℝ) * (2 : ℝ) ^ k - 1) * ((4 : ℝ) * (2 : ℝ) ^ (k + 1) - 1)) by
      have hpos_prod : 0 < ((4 : ℝ) * (2 : ℝ) ^ k - 1) * ((4 : ℝ) * (2 : ℝ) ^ (k + 1) - 1) :=
        mul_pos hDk_pos hDk1_pos
      have := pos_of_mul_pos_left hdiff hpos_prod.le
      linarith
    have hid :
        ((L_lim + C₀ * (1 / Real.sqrt 2) ^ k) / ((4 : ℝ) * (2 : ℝ) ^ k - 1) -
          (L_lim + C₀ * (1 / Real.sqrt 2) ^ (k + 1)) / ((4 : ℝ) * (2 : ℝ) ^ (k + 1) - 1)) *
        (((4 : ℝ) * (2 : ℝ) ^ k - 1) * ((4 : ℝ) * (2 : ℝ) ^ (k + 1) - 1)) =
        (4 * L_lim + C₀ * (1 / Real.sqrt 2) ^ k * (8 - 4 * (1 / Real.sqrt 2))) * (2 : ℝ) ^ k +
          (-C₀) * (1 / Real.sqrt 2) ^ k * (1 - 1 / Real.sqrt 2) := by
      rw [div_sub_div _ _ hDk_pos.ne' hDk1_pos.ne',
        div_mul_cancel₀ _ (mul_pos hDk_pos hDk1_pos).ne',
        pow_succ' (2 : ℝ) k, pow_succ' (1 / Real.sqrt 2) k]
      ring
    rw [hid]
    have hterm2_pos : 0 < (-C₀) * (1 / Real.sqrt 2) ^ k * (1 - 1 / Real.sqrt 2) :=
      mul_pos (mul_pos (neg_pos.mpr hC₀_neg) hrk_pos) (sub_pos.mpr hr_lt1)
    have h8_pos : 0 < 8 - 4 * (1 / Real.sqrt 2) := by linarith
    have h8_lt : 8 - 4 * (1 / Real.sqrt 2) < 8 := by linarith
    have hC₀_prod : -64 / 25 < C₀ * (1 / Real.sqrt 2) ^ k * (8 - 4 * (1 / Real.sqrt 2)) := by
      have h1 : C₀ ≤ C₀ * (1 / Real.sqrt 2) ^ k := by nlinarith
      have h2 : C₀ * (1 / Real.sqrt 2) ^ k < 0 := mul_neg_of_neg_of_pos hC₀_neg hrk_pos
      nlinarith
    have hterm1_pos : 0 < (4 * L_lim + C₀ * (1 / Real.sqrt 2) ^ k *
        (8 - 4 * (1 / Real.sqrt 2))) * (2 : ℝ) ^ k :=
      mul_pos (by linarith) (by linarith)
    linarith
  exact ⟨hgt_all, strictAnti_nat_of_succ_lt hstep_lt⟩

/-- Joint non-vacuity witness for Sections 5.2 and 5.3: `powerOfTwoSimplexTree 3` on the regular
`8`-simplex (`d = 8`) is full (`6` Steiner points) and candidate-optimal, and its iterated doubling
ratios converge strictly monotonically to `√3 / (√2 * (2√2 - 1))`. -/
theorem nonvacuity_sections_5_2_and_5_3 :
    (powerOfTwoSimplexTree 3 (by decide)).IsFull ∧
    (powerOfTwoSimplexTree 3 (by decide)).IsCandidateOptimal ∧
    (powerOfTwoSimplexTree 3 (by decide)).steinerPoints.card = 6 ∧
    Filter.Tendsto
      (fun k : ℕ ↦ treeSteinerRatio
        (iterateDoubleSimplexTree k baseFourSimplexTree
          isDoublable_and_cost_baseFourSimplexTree.1))
      Filter.atTop
      (nhds (Real.sqrt 3 / (Real.sqrt 2 * (2 * Real.sqrt 2 - 1)))) := by
  obtain ⟨hfull, hcand⟩ := powerOfTwoSimplexTree_isFull_and_isCandidateOptimal 3 (by decide)
  have hsp : (powerOfTwoSimplexTree 3 (by decide)).steinerPoints.card = 6 := by
    rw [hfull.2, card_regularSimplexTerminals]; decide
  exact ⟨hfull, hcand, hsp,
    (prop_5_16_tendsto_steinerRatio baseFourSimplexTree
      isDoublable_and_cost_baseFourSimplexTree.1).2⟩

end Papers.arxiv_2312_01252
