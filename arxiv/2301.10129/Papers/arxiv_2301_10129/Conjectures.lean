module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: István Tomon, "Coloring lines and Delaunay
   graphs with respect to boxes", arXiv:2301.10129, https://arxiv.org/abs/2301.10129, DOI:
   https://doi.org/10.1002/rsa.21193. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_10129.Defs
public import Papers.arxiv_2301_10129.PosetsAndBenchmarks
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Girth

/-!
# Open Conjectures and Order-Dimension Poset Equivalences

Formalization of the Section 5 open conjectures of István Tomon's *Coloring lines and Delaunay
graphs with respect to boxes* (`main.tex`, `arXiv:2301.10129`),
with `_def` characterizations, sanity checks, and Dushnik–Miller realization equivalences between
point posets in $\mathbb{R}^d$ and bounded-dimension posets (under standard Lean axioms).
-/

public section

namespace Papers.arxiv_2301_10129

open Finset
open scoped SimpleGraph

/-! ### 1. Girth–Chromatic Conjecture for Affine Lines in `ℝ³` -/

/-- A simple graph has extended girth at least `4` if and only if it is triangle-free. -/
theorem four_le_egirth_iff_cliqueFree_three {V : Type*} (G : SimpleGraph V) :
    (4 : ℕ∞) ≤ G.egirth ↔ G.CliqueFree 3 := by
  refine ⟨fun h s hs ↦ ?_, fun hcf ↦ SimpleGraph.le_egirth.mpr fun a w hw ↦ ?_⟩
  · obtain ⟨u, w, hw, hlen⟩ := SimpleGraph.is3Clique_iff_exists_cycle_length_three.mp ⟨s, hs⟩
    exact absurd (hlen ▸ SimpleGraph.le_egirth.mp h u w hw) (by decide)
  · by_contra! hlt
    have hlt_nat : w.length < 4 := by exact_mod_cast hlt
    have h3 : 3 ≤ w.length := hw.three_le_length
    exact hcf _ (SimpleGraph.is3Clique_iff_exists_cycle_length_three.mpr
      ⟨a, w, hw, by omega⟩).choose_spec

/-- High-girth polynomial chromatic-number conjecture for lines in `ℝ³`: for every `g : ℕ`, some
`ε > 0` gives `n`-line families of girth at least `g` and chromatic number at least `n ^ ε`. -/
def girthLineChromaticPolyConjecture : Prop :=
  ∀ g : ℕ, ∃ ε : ℝ, 0 < ε ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∃ ℒ : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))),
      ℒ.card = n ∧
      (∀ ℓ ∈ ℒ, Module.finrank ℝ ℓ.direction = 1) ∧
      (g : ℕ∞) ≤ (lineIntersectionGraph ℒ).egirth ∧
      ∃ k : ℕ, (lineIntersectionGraph ℒ).chromaticNumber = k ∧ (n : ℝ) ^ ε ≤ (k : ℝ)

/-- Definitional characterization of `girthLineChromaticPolyConjecture`. -/
theorem girthLineChromaticPolyConjecture_def :
    girthLineChromaticPolyConjecture ↔
      ∀ g : ℕ, ∃ ε : ℝ, 0 < ε ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
        ∃ ℒ : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))),
          ℒ.card = n ∧
          (∀ ℓ ∈ ℒ, Module.finrank ℝ ℓ.direction = 1) ∧
          (g : ℕ∞) ≤ (lineIntersectionGraph ℒ).egirth ∧
          ∃ k : ℕ, (lineIntersectionGraph ℒ).chromaticNumber = k ∧ (n : ℝ) ^ ε ≤ (k : ℝ) :=
  Iff.rfl

/-- Non-vacuity check on `benchmarkLineFamily3D`: the benchmark family of `3` lines in `ℝ³` has
extended girth at least `4` and chromatic number at least `3 ^ (1 / 2)`. -/
theorem benchmarkLineFamily3D_egirth_and_chromatic :
    benchmarkLineFamily3D.card = 3 ∧
      (∀ ℓ ∈ benchmarkLineFamily3D, Module.finrank ℝ ℓ.direction = 1) ∧
      (4 : ℕ∞) ≤ (lineIntersectionGraph benchmarkLineFamily3D).egirth ∧
      ∃ k : ℕ, (lineIntersectionGraph benchmarkLineFamily3D).chromaticNumber = k ∧
        (3 : ℝ) ^ (1 / 2 : ℝ) ≤ (k : ℝ) := by
  obtain ⟨hcard, hdir, hcf⟩ := cliqueFree_lineIntersectionGraph_benchmarkLineFamily3D
  obtain ⟨k, hk⟩ := exists_chromaticNumber_eq_coe (lineIntersectionGraph benchmarkLineFamily3D)
  have hk2 : 2 ≤ k := by exact_mod_cast hk ▸ two_le_chromaticNumber_benchmarkLineFamily3D
  exact ⟨hcard, hdir, (four_le_egirth_iff_cliqueFree_three _).mpr hcf, k, hk, by
    rw [← Real.sqrt_eq_rpow]
    exact (show Real.sqrt 3 ≤ 2 from
      Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩).trans (by exact_mod_cast hk2)⟩

/-! ### 2. Triangle-Free Chromatic Conjecture for Projective Lines in `ℙ³(ℝ)` -/

/-- Triangle-free polynomial chromatic-number conjecture for lines in `ℙ³(ℝ)`: some `ε > 0`
gives `n`-line triangle-free families of chromatic number at least `n ^ ε` for large `n`. -/
def projLineTriangleFreeChromaticPolyConjecture : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∃ ℒ : Finset (Projectivization.ProjLine ℝ),
      ℒ.card = n ∧
      (projLineIntersectionGraph ℒ).CliqueFree 3 ∧
      ∃ k : ℕ, (projLineIntersectionGraph ℒ).chromaticNumber = k ∧ (n : ℝ) ^ ε ≤ (k : ℝ)

/-- Definitional characterization of `projLineTriangleFreeChromaticPolyConjecture`. -/
theorem projLineTriangleFreeChromaticPolyConjecture_def :
    projLineTriangleFreeChromaticPolyConjecture ↔
      ∃ ε : ℝ, 0 < ε ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
        ∃ ℒ : Finset (Projectivization.ProjLine ℝ),
          ℒ.card = n ∧
          (projLineIntersectionGraph ℒ).CliqueFree 3 ∧
          ∃ k : ℕ, (projLineIntersectionGraph ℒ).chromaticNumber = k ∧
            (n : ℝ) ^ ε ≤ (k : ℝ) :=
  Iff.rfl

private lemma linearIndependent_pair_unit {j : Fin 4} (hj : j ≠ 0) :
    LinearIndependent ℝ
      ![Pi.single (M := fun _ ↦ ℝ) (0 : Fin 4) 1, Pi.single (M := fun _ ↦ ℝ) j 1] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h0 := congr_fun hg 0; have hj' := congr_fun hg j
  simp only [Fin.sum_univ_two, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Pi.single_apply, hj, hj.symm, ↓reduceIte,
    mul_one, mul_zero, add_zero, zero_add] at h0 hj'
  fin_cases i <;> assumption

/-- Non-vacuity check for `projLineTriangleFreeChromaticPolyConjecture`: two intersecting
projective lines in `ℙ³(ℝ)` yield a triangle-free `2`-vertex graph of chromatic number `≥ √2`. -/
theorem exists_two_projLines_triangleFree_chromatic :
    ∃ ℒ : Finset (Projectivization.ProjLine ℝ),
      ℒ.card = 2 ∧
      (projLineIntersectionGraph ℒ).CliqueFree 3 ∧
      ∃ k : ℕ, (projLineIntersectionGraph ℒ).chromaticNumber = k ∧
        (2 : ℝ) ^ (1 / 2 : ℝ) ≤ (k : ℝ) := by
  have hli1 := linearIndependent_pair_unit (j := 1) (by decide)
  have hli2 := linearIndependent_pair_unit (j := 2) (by decide)
  let L₁ := Projectivization.ProjLine.ofBasis hli1
  let L₂ := Projectivization.ProjLine.ofBasis hli2
  have hne : L₁ ≠ L₂ := fun h ↦ by
    have hmem : Pi.single (M := fun _ ↦ ℝ) (1 : Fin 4) 1 ∈ (L₂ : Submodule ℝ (Fin 4 → ℝ)) := by
      rw [← h]; exact Projectivization.ProjLine.mem_ofBasis_right hli1
    rcases (Projectivization.ProjLine.mem_ofBasis_iff hli2).mp hmem with ⟨s, t, hst⟩
    have h1 := congr_fun hst 1; simp at h1
  let ℒ : Finset (Projectivization.ProjLine ℝ) := Finset.cons L₁ {L₂} (by simp [hne])
  have hcard : ℒ.card = 2 := by rw [Finset.card_cons, Finset.card_singleton]
  have hadj : (projLineIntersectionGraph ℒ).Adj ⟨L₁, by simp [ℒ]⟩ ⟨L₂, by simp [ℒ]⟩ := by
    rw [projLineIntersectionGraph_adj_iff_meets,
      Projectivization.ProjLine.meets_iff_exists_ne_zero]
    refine ⟨fun h ↦ hne (congr_arg Subtype.val h), Pi.single (M := fun _ ↦ ℝ) 0 1,
      fun h0 ↦ by simpa using congr_fun h0 0,
      Projectivization.ProjLine.mem_ofBasis_left hli1,
      Projectivization.ProjLine.mem_ofBasis_left hli2⟩
  obtain ⟨k, hk⟩ := exists_chromaticNumber_eq_coe (projLineIntersectionGraph ℒ)
  have hk2 : 2 ≤ k := by exact_mod_cast hk ▸ SimpleGraph.two_le_chromaticNumber_of_adj hadj
  exact ⟨ℒ, hcard, SimpleGraph.cliqueFree_of_card_lt (by rw [Fintype.card_coe, hcard]; norm_num),
    k, hk, by rw [← Real.sqrt_eq_rpow]; exact (show Real.sqrt 2 ≤ 2 from
      Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩).trans (by exact_mod_cast hk2)⟩

/-! ### 3. Small Independent Sets in Box Intersection Graphs in `ℝ³` -/

/-- Small-independence conjecture for closed boxes in `ℝ³`: for every `α > 0`, some nonempty
finite box family has triangle-free intersection graph with independence number `≤ α * n`. -/
def boxTriangleFreeSmallIndepConjecture : Prop :=
  ∀ α : ℝ, 0 < α → ∃ n : ℕ, 1 ≤ n ∧
    ∃ ℬ : Finset (AxisBox 3),
      ℬ.card = n ∧
      (boxIntersectionGraph ℬ).CliqueFree 3 ∧
      ((boxIntersectionGraph ℬ).indepNum : ℝ) ≤ α * (n : ℝ)

/-- Definitional characterization of `boxTriangleFreeSmallIndepConjecture`. -/
theorem boxTriangleFreeSmallIndepConjecture_def :
    boxTriangleFreeSmallIndepConjecture ↔
      ∀ α : ℝ, 0 < α → ∃ n : ℕ, 1 ≤ n ∧
        ∃ ℬ : Finset (AxisBox 3),
          ℬ.card = n ∧
          (boxIntersectionGraph ℬ).CliqueFree 3 ∧
          ((boxIntersectionGraph ℬ).indepNum : ℝ) ≤ α * (n : ℝ) :=
  Iff.rfl

/-- Non-vacuity check for `boxTriangleFreeSmallIndepConjecture`: when `1 / 2 ≤ α`, two
intersecting axis-parallel boxes in `ℝ³` have independence number `1 ≤ α * 2`. -/
theorem exists_two_boxes_triangleFree_indep_le {α : ℝ} (hα : 1 / 2 ≤ α) :
    ∃ n : ℕ, 1 ≤ n ∧
      ∃ ℬ : Finset (AxisBox 3),
        ℬ.card = n ∧
        (boxIntersectionGraph ℬ).CliqueFree 3 ∧
        ((boxIntersectionGraph ℬ).indepNum : ℝ) ≤ α * (n : ℝ) := by
  classical
  let p₀ : EuclideanSpace ℝ (Fin 3) := 0
  let B₁ := AxisBox.span p₀ (WithLp.toLp 2 ![1, 0, 0])
  let B₂ := AxisBox.span p₀ (WithLp.toLp 2 ![0, 1, 0])
  have hne : B₁ ≠ B₂ := fun h ↦ by
    have h0 := congr_arg (fun B : AxisBox 3 ↦ B.upper 0) h
    simp only [B₁, B₂, AxisBox.upper_span, p₀] at h0; norm_num at h0
  let ℬ : Finset (AxisBox 3) := Finset.cons B₁ {B₂} (by simp [hne])
  have hcard : ℬ.card = 2 := by rw [Finset.card_cons, Finset.card_singleton]
  let b₁ : ℬ := ⟨B₁, by simp [ℬ]⟩; let b₂ : ℬ := ⟨B₂, by simp [ℬ]⟩
  have hadj : (boxIntersectionGraph ℬ).Adj b₁ b₂ := by
    rw [boxIntersectionGraph_adj]
    exact ⟨fun h ↦ hne (congr_arg Subtype.val h), p₀,
      SetLike.mem_coe.mpr (AxisBox.left_mem_span _ _),
      SetLike.mem_coe.mpr (AxisBox.left_mem_span _ _)⟩
  have hindep : (boxIntersectionGraph ℬ).indepNum ≤ 1 := by
    obtain ⟨s, hs⟩ := (boxIntersectionGraph ℬ).exists_isNIndepSet_indepNum
    rw [← hs.card_eq]
    by_contra! hgt
    have hsub : s ⊆ ({b₁, b₂} : Finset ℬ) := fun ⟨B, hB⟩ _ ↦ by
      simp only [ℬ, mem_cons, mem_singleton] at hB; rcases hB with rfl | rfl <;> simp [b₁, b₂]
    have hs_eq : s = {b₁, b₂} := eq_of_subset_of_card_le hsub
      (by have := card_le_two (a := b₁) (b := b₂); omega)
    exact hs.isIndepSet (by simp [hs_eq]) (by simp [hs_eq]) hadj.ne hadj
  exact ⟨2, by omega, ℬ, hcard,
    SimpleGraph.cliqueFree_of_card_lt (by rw [Fintype.card_coe, hcard]; norm_num),
    (by exact_mod_cast hindep : ((boxIntersectionGraph ℬ).indepNum : ℝ) ≤ 1).trans
      (by push_cast; nlinarith)⟩

/-- `boxTriangleFreeSmallIndepConjecture` implies non-`χ`-boundedness of triangle-free box
intersection graphs in `ℝ³`. -/
theorem boxTriangleFreeSmallIndepConjecture.exists_chromaticNumber_ge
    (h : boxTriangleFreeSmallIndepConjecture) (m : ℕ) :
    ∃ ℬ : Finset (AxisBox 3),
      (boxIntersectionGraph ℬ).CliqueFree 3 ∧
      (m : ℕ∞) ≤ (boxIntersectionGraph ℬ).chromaticNumber := by
  by_cases hm : m = 0
  · subst hm; exact ⟨∅, SimpleGraph.cliqueFree_of_card_lt (by simp), by simp⟩
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
  obtain ⟨n, hn, ℬ, hcard, hcf, hind⟩ := h (1 / (m : ℝ)) (one_div_pos.mpr hm_pos)
  obtain ⟨k, hk, hmk⟩ := exists_chromaticNumber_eq_coe_and_le_of_indepNum
    (by rw [Fintype.card_coe, hcard]; omega)
    (by rw [Fintype.card_coe, hcard]
        exact (mul_le_mul_of_nonneg_left hind hm_pos.le).trans_eq (by field_simp [hm_pos.ne']))
  exact ⟨ℬ, hcf, by rw [hk, Nat.cast_le]; exact_mod_cast hmk⟩

/-! ### 4. Order Dimension, Coordinatewise Point Posets, and Poset Conjectures -/

private lemma hasOrderDimensionLE_of_orderIso {V W : Type*} [PartialOrder V] [PartialOrder W]
    (e : V ≃o W) {d : ℕ} (h : HasOrderDimensionLE V d) : HasOrderDimensionLE W d := by
  rw [hasOrderDimensionLE_def] at h ⊢
  rcases h with ⟨L, hLlin, hLiff⟩
  refine ⟨fun i u v ↦ L i (e.symm u) (e.symm v), fun i ↦ ?_,
    fun u v ↦ by rw [← e.symm.le_iff_le]; exact hLiff (e.symm u) (e.symm v)⟩
  have := hLlin i
  exact
    { refl := fun u ↦ refl (e.symm u)
      trans := fun _ _ _ ↦ _root_.trans
      antisymm := fun _ _ huv hvu ↦ e.symm.injective (antisymm huv hvu)
      total := fun u v ↦ total_of (L i) (e.symm u) (e.symm v) }

/-- Dushnik–Miller order dimension is invariant under order isomorphism. -/
theorem hasOrderDimensionLE_congr {V W : Type*} [PartialOrder V] [PartialOrder W]
    (e : V ≃o W) {d : ℕ} :
    HasOrderDimensionLE V d ↔ HasOrderDimensionLE W d :=
  ⟨hasOrderDimensionLE_of_orderIso e, hasOrderDimensionLE_of_orderIso e.symm⟩

/-- Order isomorphisms preserve and reflect the covering relation `⋖`. -/
theorem orderIso_covBy_iff {α β : Type*} [Preorder α] [Preorder β] (e : α ≃o β) {a b : α} :
    e a ⋖ e b ↔ a ⋖ b :=
  ⟨fun ⟨hab, hcov⟩ ↦ ⟨e.lt_iff_lt.mp hab, fun c hac hcb ↦
    hcov (e.lt_iff_lt.mpr hac) (e.lt_iff_lt.mpr hcb)⟩, fun ⟨hab, hcov⟩ ↦
    ⟨e.lt_iff_lt.mpr hab, fun y hay hyb ↦ hcov (c := e.symm y)
      (by rw [← e.lt_iff_lt, e.apply_symm_apply]; exact hay)
      (by rw [← e.lt_iff_lt, e.apply_symm_apply]; exact hyb)⟩⟩

/-- An order isomorphism induces a graph isomorphism between Hasse diagrams. -/
@[expose] def orderIsoHasseIso {α β : Type*} [Preorder α] [Preorder β] (e : α ≃o β) :
    SimpleGraph.hasse α ≃g SimpleGraph.hasse β where
  toEquiv := e.toEquiv
  map_rel_iff' := by simp [SimpleGraph.hasse_adj]

@[simp, grind =]
theorem orderIsoHasseIso_apply {α β : Type*} [Preorder α] [Preorder β] (e : α ≃o β) (a : α) :
    orderIsoHasseIso e a = e a := rfl

private lemma exists_isNIndepSet_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {n : ℕ} (h : ∃ s : Finset V, G.IsNIndepSet n s) :
    ∃ t : Finset W, H.IsNIndepSet n t := by
  classical
  rcases h with ⟨s, hs⟩
  refine ⟨s.map e.toEquiv.toEmbedding, fun u hu v hv huv hadj ↦ ?_, by simp [hs.card_eq]⟩
  rw [coe_map, Set.mem_image] at hu hv
  rcases hu, hv with ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩
  exact hs.isIndepSet ha hb (fun h ↦ huv (by simp [h])) (e.map_rel_iff.mp hadj)

/-- Graph isomorphisms preserve the independence number `indepNum`. -/
theorem indepNum_congr {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.indepNum = H.indepNum := by
  simp only [SimpleGraph.indepNum, show {n : ℕ | ∃ s : Finset V, G.IsNIndepSet n s} =
    {n : ℕ | ∃ t : Finset W, H.IsNIndepSet n t} from
    Set.ext fun _ ↦ ⟨exists_isNIndepSet_of_iso e, exists_isNIndepSet_of_iso e.symm⟩]

/-- Dushnik–Miller realization theorem: any finite poset `V` of order dimension at most `d` is
order-isomorphic to `PointPoset P` for some `P : Finset (EuclideanSpace ℝ (Fin d))` with
`P.card = Fintype.card V`. -/
theorem exists_pointPoset_orderIso_of_hasOrderDimensionLE
    {V : Type*} [Fintype V] [PartialOrder V] {d : ℕ} (hdim : HasOrderDimensionLE V d) :
    ∃ P : Finset (EuclideanSpace ℝ (Fin d)),
      P.card = Fintype.card V ∧ Nonempty (V ≃o PointPoset P) := by
  classical
  rw [hasOrderDimensionLE_def] at hdim
  obtain ⟨L, hLlin, hLiff⟩ := hdim
  let rank : Fin d → V → ℕ := fun i x ↦ (univ.filter fun y : V ↦ L i y x).card
  have hrank_iff : ∀ i (x y : V), rank i x ≤ rank i y ↔ L i x y := fun i x y ↦ by
    have := hLlin i
    refine ⟨fun hle ↦ ?_, fun hxy ↦ card_le_card fun z hz ↦ ?_⟩
    · by_contra hnot
      have hyx : L i y x := (total_of (L i) x y).resolve_left hnot
      have hss : (univ.filter fun z : V ↦ L i z y) ⊂ (univ.filter fun z : V ↦ L i z x) := by
        rw [ssubset_iff_of_subset]
        · exact ⟨x, by simp [refl x], by simp [hnot]⟩
        · intro z hz
          simp only [mem_filter, mem_univ, true_and] at hz ⊢; exact _root_.trans hz hyx
      have hlt : rank i y < rank i x := card_lt_card hss; omega
    · simp only [mem_filter, mem_univ, true_and] at hz ⊢; exact _root_.trans hz hxy
  let φ : V → EuclideanSpace ℝ (Fin d) := fun x ↦ WithLp.toLp 2 fun i : Fin d ↦ (rank i x : ℝ)
  have hφ_le : ∀ x y : V, (∀ i : Fin d, φ x i ≤ φ y i) ↔ x ≤ y := fun x y ↦ by
    rw [hLiff]
    exact forall_congr' fun i ↦ by
      change (rank i x : ℝ) ≤ (rank i y : ℝ) ↔ L i x y; rw [Nat.cast_le, hrank_iff]
  have hφ_inj : Function.Injective φ := fun x y hxy ↦
    le_antisymm ((hφ_le x y).mp fun i ↦ by rw [hxy]) ((hφ_le y x).mp fun i ↦ by rw [hxy])
  let P : Finset (EuclideanSpace ℝ (Fin d)) := univ.image φ
  have hP_card : P.card = Fintype.card V := by rw [card_image_of_injective _ hφ_inj, card_univ]
  let f : V → PointPoset P := fun x ↦
    (PointPoset.equiv P).symm ⟨φ x, mem_image_of_mem φ (mem_univ x)⟩
  have hf_bij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨fun x y hxy ↦ hφ_inj <| by
      simpa [f] using congr_arg
        (fun p : PointPoset P ↦ (PointPoset.equiv P p : EuclideanSpace ℝ (Fin d))) hxy,
      by rw [PointPoset.card_pointPoset, hP_card]⟩
  exact ⟨P, hP_card, ⟨
    { toEquiv := Equiv.ofBijective f hf_bij
      map_rel_iff' := fun {x y} ↦ by
        change f x ≤ f y ↔ x ≤ y; rw [PointPoset.le_iff]; exact hφ_le x y }⟩⟩

/-- Realization of any finite poset `V` of cardinality `n` and order dimension at most `d` as a
coordinatewise point poset `PointPoset P` in `ℝᵈ` with isomorphic Hasse diagram and equal
independence number. -/
theorem realize_pointPoset_of_hasOrderDimensionLE
    {V : Type*} [Fintype V] [PartialOrder V] {d n : ℕ}
    (hcard : Fintype.card V = n) (hdim : HasOrderDimensionLE V d) :
    ∃ P : Finset (EuclideanSpace ℝ (Fin d)),
      P.card = n ∧
      ∃ _ : V ≃o PointPoset P,
        Nonempty (SimpleGraph.hasse V ≃g SimpleGraph.hasse (PointPoset P)) ∧
        (SimpleGraph.hasse V).indepNum = (SimpleGraph.hasse (PointPoset P)).indepNum := by
  obtain ⟨P, hP_card, ⟨e⟩⟩ := exists_pointPoset_orderIso_of_hasOrderDimensionLE hdim
  exact ⟨P, hP_card.trans hcard, e, ⟨orderIsoHasseIso e⟩, indepNum_congr (orderIsoHasseIso e)⟩

/-- Every coordinatewise point poset `PointPoset P` of cardinality `n` in `ℝᵈ` is order-isomorphic
to `Fin n` equipped with some `PartialOrder` of order dimension at most `d`. -/
theorem exists_fin_partialOrder_orderIso_pointPoset {d n : ℕ}
    (P : Finset (EuclideanSpace ℝ (Fin d))) (hP : P.card = n) :
    ∃ po : PartialOrder (Fin n),
      @HasOrderDimensionLE (Fin n) po d ∧
      Nonempty (@OrderIso (PointPoset P) (Fin n) _ po.toLE) := by
  let e : PointPoset P ≃ Fin n :=
    Fintype.equivFinOfCardEq ((PointPoset.card_pointPoset P).trans hP)
  let po : PartialOrder (Fin n) := PartialOrder.lift e.symm e.symm.injective
  let eOrd : @OrderIso (PointPoset P) (Fin n) _ po.toLE :=
    { toEquiv := e
      map_rel_iff' := fun {x y} ↦ by
        change (PointPoset.instPartialOrder P).le (e.symm (e x)) (e.symm (e y)) ↔ x ≤ y; simp }
  exact ⟨po, (@hasOrderDimensionLE_congr (PointPoset P) (Fin n) _ po eOrd).mp
    (hasOrderDimensionLE_pointPoset P), ⟨eOrd⟩⟩

/-- Small-independence conjecture for Hasse diagrams of `d`-dimensional point posets in `ℝᵈ`:
some `c > 0` yields `n`-point posets of Hasse independence number `≤ n / (log n) ^ (c * d)`. -/
def posetHasseSmallIndepConjecture : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ d : ℕ, 3 ≤ d → ∃ n₀ : ℕ, 2 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
    ∃ P : Finset (EuclideanSpace ℝ (Fin d)),
      P.card = n ∧
      ((SimpleGraph.hasse (PointPoset P)).indepNum : ℝ) ≤
        (n : ℝ) / (Real.log (n : ℝ)) ^ (c * (d : ℝ))

/-- Definitional characterization of `posetHasseSmallIndepConjecture`. -/
theorem posetHasseSmallIndepConjecture_def :
    posetHasseSmallIndepConjecture ↔
      ∃ c : ℝ, 0 < c ∧ ∀ d : ℕ, 3 ≤ d → ∃ n₀ : ℕ, 2 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
        ∃ P : Finset (EuclideanSpace ℝ (Fin d)),
          P.card = n ∧
          ((SimpleGraph.hasse (PointPoset P)).indepNum : ℝ) ≤
            (n : ℝ) / (Real.log (n : ℝ)) ^ (c * (d : ℝ)) :=
  Iff.rfl

/-- Equivalence between `posetHasseSmallIndepConjecture` (for point posets in `ℝᵈ`) and the
abstract formulation over partial orders on `Fin n` of order dimension at most `d`. -/
theorem posetHasseSmallIndepConjecture_iff_orderDim :
    posetHasseSmallIndepConjecture ↔
      ∃ c : ℝ, 0 < c ∧ ∀ d : ℕ, 3 ≤ d → ∃ n₀ : ℕ, 2 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
        ∃ (_ : PartialOrder (Fin n)),
          HasOrderDimensionLE (Fin n) d ∧
          ((SimpleGraph.hasse (Fin n)).indepNum : ℝ) ≤
            (n : ℝ) / (Real.log (n : ℝ)) ^ (c * (d : ℝ)) := by
  rw [posetHasseSmallIndepConjecture_def]
  refine ⟨fun ⟨c, hc, h⟩ ↦ ⟨c, hc, fun d hd ↦ ?_⟩, fun ⟨c, hc, h⟩ ↦ ⟨c, hc, fun d hd ↦ ?_⟩⟩
  · rcases h d hd with ⟨n₀, hn₀, hn⟩
    exact ⟨n₀, hn₀, fun n hnn₀ ↦ by
      rcases hn n hnn₀ with ⟨P, hPcard, hPind⟩
      rcases exists_fin_partialOrder_orderIso_pointPoset P hPcard with ⟨po, hdim, ⟨e⟩⟩
      exact ⟨po, hdim,
        indepNum_congr (@orderIsoHasseIso (PointPoset P) (Fin n) _ po.toPreorder e) ▸ hPind⟩⟩
  · rcases h d hd with ⟨n₀, hn₀, hn⟩
    exact ⟨n₀, hn₀, fun n hnn₀ ↦ by
      rcases hn n hnn₀ with ⟨po, hdim, hpo⟩
      rcases @exists_pointPoset_orderIso_of_hasOrderDimensionLE (Fin n) _ po d hdim with
        ⟨P, hPcard, ⟨e⟩⟩
      exact ⟨P, by simpa using hPcard,
        indepNum_congr (@orderIsoHasseIso (Fin n) (PointPoset P) po.toPreorder _ e) ▸ hpo⟩⟩

/-- Chen–Pach–Szegedy–Tardos conjecture: for every `d ≥ 2` and `ε > 0`, every large `n`-element
poset of order dimension at most `d` has Hasse independence number at least `n ^ (1 - ε)`. -/
def cpstBoundedDimHasseIndepConjecture : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 1 ≤ n →
    ∀ (_ : PartialOrder (Fin n)), HasOrderDimensionLE (Fin n) d →
      (n : ℝ) ^ (1 - ε) ≤ ((SimpleGraph.hasse (Fin n)).indepNum : ℝ)

/-- Definitional characterization of `cpstBoundedDimHasseIndepConjecture`. -/
theorem cpstBoundedDimHasseIndepConjecture_def :
    cpstBoundedDimHasseIndepConjecture ↔
      ∀ d : ℕ, 2 ≤ d → ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 1 ≤ n →
        ∀ (_ : PartialOrder (Fin n)), HasOrderDimensionLE (Fin n) d →
          (n : ℝ) ^ (1 - ε) ≤ ((SimpleGraph.hasse (Fin n)).indepNum : ℝ) :=
  Iff.rfl

/-- Equivalence between `cpstBoundedDimHasseIndepConjecture` (for abstract `Fin n` posets of
order dimension at most `d`) and the coordinatewise point-poset formulation in `ℝᵈ`. -/
theorem cpstBoundedDimHasseIndepConjecture_iff_pointPoset :
    cpstBoundedDimHasseIndepConjecture ↔
      ∀ d : ℕ, 2 ≤ d → ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 1 ≤ n →
        ∀ P : Finset (EuclideanSpace ℝ (Fin d)), P.card = n →
          (n : ℝ) ^ (1 - ε) ≤ ((SimpleGraph.hasse (PointPoset P)).indepNum : ℝ) := by
  rw [cpstBoundedDimHasseIndepConjecture_def]
  refine ⟨fun h d hd ε hε ↦ ?_, fun h d hd ε hε ↦ ?_⟩
  · rcases h d hd ε hε with ⟨n₀, hn₀⟩
    exact ⟨n₀, fun n hnn₀ hn1 P hPcard ↦ by
      rcases exists_fin_partialOrder_orderIso_pointPoset P hPcard with ⟨po, hdim, ⟨e⟩⟩
      exact indepNum_congr (@orderIsoHasseIso (PointPoset P) (Fin n) _ po.toPreorder e) ▸
        hn₀ n hnn₀ hn1 po hdim⟩
  · rcases h d hd ε hε with ⟨n₀, hn₀⟩
    exact ⟨n₀, fun n hnn₀ hn1 po hdim ↦ by
      rcases @exists_pointPoset_orderIso_of_hasOrderDimensionLE (Fin n) _ po d hdim with
        ⟨P, hPcard, ⟨e⟩⟩
      exact indepNum_congr (@orderIsoHasseIso (Fin n) (PointPoset P) po.toPreorder _ e) ▸
        hn₀ n hnn₀ hn1 P (by simpa using hPcard)⟩

/-- Sanity check for `cpstBoundedDimHasseIndepConjecture`: when `1 ≤ ε`, every nonempty poset on
`Fin n` satisfies `n ^ (1 - ε) ≤ 1 ≤ α(Hasse(P))`. -/
theorem cpstBoundedDimHasseIndep_of_one_le_eps {n : ℕ} (hn : 1 ≤ n)
    (_ : PartialOrder (Fin n)) {ε : ℝ} (hε : 1 ≤ ε) :
    (n : ℝ) ^ (1 - ε) ≤ ((SimpleGraph.hasse (Fin n)).indepNum : ℝ) := by
  have h1 : 1 ≤ (SimpleGraph.hasse (Fin n)).indepNum := by
    simpa using SimpleGraph.IsIndepSet.card_le_indepNum
      (t := ({⟨0, hn⟩} : Finset (Fin n))) (by simp)
  exact ((Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith)).trans_eq
    (Real.rpow_zero _)).trans (by exact_mod_cast h1)

end Papers.arxiv_2301_10129
