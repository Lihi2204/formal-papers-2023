module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad Biniaz, "Improved Bounds for Covering
   Paths and Trees in the Plane", arXiv:2303.04350, https://arxiv.org/abs/2303.04350. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_04350.Defs

import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Noncrossing Spanning Paths in Convex Regions (Lemma 1) and Planar Cups–Caps

This module formalizes:

* **Strictly linear-functional monotone paths**: `isNoncrossing_of_strictMono_linear`, showing
  that any polygonal path whose vertices strictly increase under a real linear functional is
  noncrossing.
* **Lemma 1 (`\label{convex-lemma}`, `main.tex:182-190`)**:
  - `convex_lemma_empty_boundary_counterexample`: when `P = ∅` and `p, q` lie on the same flat
    boundary face of a convex region `C` (e.g. the unit square `[0, 1]^2`), the unique 1-edge
    spanning path has relative interior on `frontier C`, not in `interior C`.
  - `convex_lemma_general` and `convex_lemma`: sharp proof via strong induction on `P.card`
    (valid for arbitrary finite `P ⊆ interior C`, even with collinear points) yielding a
    noncrossing spanning path with `P.card + 1` edges, endpoints `p` and `q`, contained in
    `closure C`, and with `relInterior ⊆ interior C` whenever
    `P.Nonempty ∨ openSegment ℝ p q ⊆ interior C`.
* **Erdős–Szekeres Cups–Caps Theorem (`main.tex:166-172`)**: `IsCupSeq`, `IsCapSeq`,
  `erdos_szekeres_cup_cap`, and the `k = 5` specialization `exists_five_cup_or_cap_of_card_ge`.
-/

public section

namespace Papers.arxiv_2303_04350

open Set
open scoped EuclideanSpace

/-! ### Strictly Linear-Functional Monotone Paths -/

section MonotonePaths

/-- Any polygonal path whose vertices strictly increase along a real linear functional `L`
is noncrossing. -/
theorem isNoncrossing_of_strictMono_linear {m : ℕ} (δ : PolygonalPath m)
    (L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ) (hmono : StrictMono (L ∘ δ.verts)) :
    δ.IsNoncrossing := by
  rw [PolygonalPath.isNoncrossing_iff]
  have hinj : Function.Injective δ.verts := fun i j hij ↦
    hmono.injective (congrArg L hij)
  refine ⟨hinj, fun i j hij ↦ ?_⟩
  have hlt_case : ∀ a b : Fin m, a < b →
      SegmentsNoncrossing (δ.verts a.castSucc) (δ.verts a.succ)
        (δ.verts b.castSucc) (δ.verts b.succ) := by
    intro a b hab
    by_cases hadj : a.1 + 1 = b.1
    · have hEq : a.succ = b.castSucc := Fin.ext (by simp [hadj])
      rw [← hEq]
      have h1 : L (δ.verts a.castSucc) < L (δ.verts a.succ) :=
        hmono Fin.castSucc_lt_succ
      have h2 : L (δ.verts a.succ) ≤ L (δ.verts b.succ) :=
        (hmono (by rw [hEq]; exact Fin.castSucc_lt_succ)).le
      exact (segmentsNoncrossing_of_linear_lt_le_shared L h1 h2).2.swap_left
    · have h1 : L (δ.verts a.castSucc) < L (δ.verts a.succ) :=
        hmono Fin.castSucc_lt_succ
      have h2 : L (δ.verts a.succ) < L (δ.verts b.castSucc) :=
        hmono (Fin.mk_lt_mk.mpr (by omega))
      have h3 : L (δ.verts b.castSucc) < L (δ.verts b.succ) :=
        hmono Fin.castSucc_lt_succ
      have hsep : max (L (δ.verts a.castSucc)) (L (δ.verts a.succ)) <
          min (L (δ.verts b.castSucc)) (L (δ.verts b.succ)) := by
        rw [max_eq_right h1.le, min_eq_left h3.le]
        exact h2
      exact (segmentsNoncrossing_of_linear_lt L hsep).2
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact hlt_case i j hlt
  · exact (hij rfl).elim
  · exact (hlt_case j i hgt).symm

/-- Given a finite set `S` on which a linear functional `L` is injective, construct the strictly
`L`-increasing ordering `Fin S.card → EuclideanSpace ℝ (Fin 2)` enumerating `S`. -/
noncomputable def sortByLinear (S : Finset (EuclideanSpace ℝ (Fin 2)))
    (L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ)
    (hinj : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → L a ≠ L b) :
    Fin S.card → EuclideanSpace ℝ (Fin 2) := by
  classical
  have hcard : (S.image L).card = S.card :=
    Finset.card_image_iff.mpr fun a ha b hb h ↦ by_contra fun hab ↦ hinj a ha b hb hab h
  let e : Fin S.card ↪o ℝ := (S.image L).orderEmbOfFin hcard
  exact fun i ↦ (Finset.mem_image.mp (Finset.orderEmbOfFin_mem (S.image L) hcard i)).choose

/-- Every value of `sortByLinear S L hinj` belongs to `S`. -/
theorem sortByLinear_mem {S : Finset (EuclideanSpace ℝ (Fin 2))}
    {L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ}
    (hinj : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → L a ≠ L b) (i : Fin S.card) :
    sortByLinear S L hinj i ∈ S := by
  classical
  exact (Finset.mem_image.mp (Finset.orderEmbOfFin_mem (S.image L) _ i)).choose_spec.1

/-- `L ∘ sortByLinear S L hinj` is strictly increasing. -/
theorem strictMono_sortByLinear {S : Finset (EuclideanSpace ℝ (Fin 2))}
    {L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ}
    (hinj : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → L a ≠ L b) :
    StrictMono (L ∘ sortByLinear S L hinj) := by
  classical
  intro i j hij
  have hcard : (S.image L).card = S.card :=
    Finset.card_image_iff.mpr fun a ha b hb h ↦ by_contra fun hab ↦ hinj a ha b hb hab h
  have hi : L (sortByLinear S L hinj i) = (S.image L).orderEmbOfFin hcard i :=
    (Finset.mem_image.mp (Finset.orderEmbOfFin_mem (S.image L) hcard i)).choose_spec.2
  have hj : L (sortByLinear S L hinj j) = (S.image L).orderEmbOfFin hcard j :=
    (Finset.mem_image.mp (Finset.orderEmbOfFin_mem (S.image L) hcard j)).choose_spec.2
  simp only [Function.comp_apply, hi, hj]
  exact ((S.image L).orderEmbOfFin hcard).strictMono hij

/-- The sorted enumeration `sortByLinear S L hinj` has range equal to `S`. -/
theorem range_sortByLinear {S : Finset (EuclideanSpace ℝ (Fin 2))}
    {L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ}
    (hinj : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → L a ≠ L b) :
    Set.range (sortByLinear S L hinj) = (S : Set (EuclideanSpace ℝ (Fin 2))) := by
  classical
  have hsub : Finset.univ.image (sortByLinear S L hinj) ⊆ S := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    exact sortByLinear_mem hinj i
  have hinj_f : Function.Injective (sortByLinear S L hinj) := fun i j hij ↦
    (strictMono_sortByLinear hinj).injective (congrArg L hij)
  have heq : Finset.univ.image (sortByLinear S L hinj) = S :=
    Finset.eq_of_subset_of_card_le hsub (by
      rw [Finset.card_image_of_injective _ hinj_f, Finset.card_fin])
  conv_rhs => rw [← heq]
  ext x
  simp [Set.mem_range]

end MonotonePaths

/-! ### Lemma 1: Noncrossing Spanning Paths in Convex Regions -/

section ConvexLemma

/-- Counterexample showing that in Lemma 1 (`main.tex:182-190`), when `P = ∅` and `p, q` lie on
the same flat boundary face of a convex region `C`, the unique 1-edge spanning path from `p` to
`q` does not have its relative interior inside `interior C`. -/
theorem convex_lemma_empty_boundary_counterexample :
    ∃ (C : Set (EuclideanSpace ℝ (Fin 2))) (P : Finset (EuclideanSpace ℝ (Fin 2)))
      (p q : EuclideanSpace ℝ (Fin 2)),
      Convex ℝ C ∧ (P : Set (EuclideanSpace ℝ (Fin 2))) ⊆ interior C ∧
      p ∈ frontier C ∧ q ∈ frontier C ∧ p ≠ q ∧
      ∀ δ : PolygonalPath (P.card + 1),
        δ.IsSpanning (insert p (insert q P)) → δ.startPt = p → δ.endPt = q →
        ¬ (δ.relInterior ⊆ interior C) := by
  let C : Set (EuclideanSpace ℝ (Fin 2)) :=
    {x | x 0 ∈ Set.Icc (0 : ℝ) 1 ∧ x 1 ∈ Set.Icc (0 : ℝ) 1}
  let p := mkPt 0 0
  let q := mkPt 1 0
  have hC_conv : Convex ℝ C := by
    rintro x ⟨hx0, hx1⟩ y ⟨hy0, hy1⟩ a b ha hb hab
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    · nlinarith [hx0.1, hy0.1]
    · nlinarith [hx0.2, hy0.2]
    · nlinarith [hx1.1, hy1.1]
    · nlinarith [hx1.2, hy1.2]
  have hC_closed : IsClosed C := by
    have heq : C = (EuclideanSpace.proj (0 : Fin 2) ⁻¹' Set.Icc (0 : ℝ) 1) ∩
        (EuclideanSpace.proj (1 : Fin 2) ⁻¹' Set.Icc (0 : ℝ) 1) := by
      ext x; simp [C]
    rw [heq]
    exact (isClosed_Icc.preimage (EuclideanSpace.proj (0 : Fin 2)).continuous).inter
      (isClosed_Icc.preimage (EuclideanSpace.proj (1 : Fin 2)).continuous)
  have hnot_int : ∀ x : EuclideanSpace ℝ (Fin 2), x 1 = 0 → x ∉ interior C := by
    intro x hx1 hxint
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hxint
    obtain ⟨ε, hε, hball⟩ := hxint
    let y := mkPt (x 0) (-(ε / 2))
    have hy_ball : y ∈ Metric.ball x ε := by
      rw [Metric.mem_ball, EuclideanSpace.dist_eq]
      have hsum : ∑ i : Fin 2, dist (y i) (x i) ^ 2 = (ε / 2) ^ 2 := by
        rw [Fin.sum_univ_two]
        simp only [y, mkPt_zero, mkPt_one, hx1, dist_self, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, zero_add, Real.dist_eq, sub_zero, abs_neg,
          abs_of_pos (half_pos hε)]
      rw [hsum, Real.sqrt_sq (half_pos hε).le]
      linarith
    have hyC := hball hy_ball
    have hy1 : 0 ≤ y 1 := hyC.2.1
    simp only [y, mkPt_one] at hy1
    linarith
  have hp_fr : p ∈ frontier C := by
    rw [frontier, hC_closed.closure_eq]
    refine ⟨?_, hnot_int p (mkPt_one 0 0)⟩
    simp only [C, p, Set.mem_ofPred_eq, mkPt_zero, mkPt_one]
    exact ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩
  have hq_fr : q ∈ frontier C := by
    rw [frontier, hC_closed.closure_eq]
    refine ⟨?_, hnot_int q (mkPt_one 1 0)⟩
    simp only [C, q, Set.mem_ofPred_eq, mkPt_zero, mkPt_one]
    exact ⟨⟨zero_le_one, le_rfl⟩, ⟨le_rfl, zero_le_one⟩⟩
  refine ⟨C, ∅, p, q, hC_conv, by simp, hp_fr, hq_fr, fun h ↦ by
    have := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h; simp [p, q] at this, ?_⟩
  intro δ _ hstart hend hsub
  let mid := mkPt (1 / 2) 0
  have hmid_seg : mid ∈ segment ℝ (δ.verts 0) (δ.verts 1) := by
    have hv0 : δ.verts 0 = p := (PolygonalPath.startPt_eq δ).symm.trans hstart
    have hv1 : δ.verts 1 = q := (PolygonalPath.endPt_eq δ).symm.trans hend
    rw [hv0, hv1]
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    apply pt_ext <;> simp [mid, p, q]
  have hmid_rel : mid ∈ δ.relInterior := by
    rw [PolygonalPath.mem_relInterior_iff, PolygonalPath.mem_pointSet_iff, hstart, hend]
    refine ⟨Or.inr ⟨0, hmid_seg⟩, ?_, ?_⟩ <;>
      intro h <;> have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h <;>
      norm_num [mid, p, q] at h0
  exact hnot_int mid (mkPt_one (1 / 2) 0) (hsub hmid_rel)

private lemma linear_pos_of_openSegment {L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ}
    {p q z : EuclideanSpace ℝ (Fin 2)} (hp : 0 ≤ L p) (hq : 0 < L q)
    (hz : z ∈ openSegment ℝ p q) : 0 < L z := by
  rcases hz with ⟨a, b, ha, hb, _, rfl⟩
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  exact add_pos_of_nonneg_of_pos (mul_nonneg ha.le hp) (mul_pos hb hq)

private lemma linear_nonneg_of_segment {L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ}
    {p q z : EuclideanSpace ℝ (Fin 2)} (hp : 0 ≤ L p) (hq : 0 ≤ L q)
    (hz : z ∈ segment ℝ p q) : 0 ≤ L z := by
  rcases hz with ⟨a, b, ha, hb, _, rfl⟩
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  exact add_nonneg (mul_nonneg ha hp) (mul_nonneg hb hq)

private lemma mem_interior_halfspace_of_pos {L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ}
    {c : ℝ} {x : EuclideanSpace ℝ (Fin 2)} (hx : c < L x) :
    x ∈ interior {z | c ≤ L z} :=
  mem_interior.mpr ⟨{z | c < L z},
    fun _ hz ↦ Set.mem_ofPred_eq.mpr (le_of_lt (Set.mem_ofPred_eq.mp hz)),
    isOpen_lt continuous_const L.continuous_of_finiteDimensional, hx⟩

private lemma notMem_interior_halfspace_of_eq {L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ}
    {c : ℝ} {d x : EuclideanSpace ℝ (Fin 2)} (hd : 0 < L d) (hx : L x = c) :
    x ∉ interior {z | c ≤ L z} := by
  intro hint
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hint
  obtain ⟨ε, hε, hball⟩ := hint
  have hd_ne : d ≠ 0 := fun h ↦ by rw [h, map_zero] at hd; exact hd.ne' rfl
  have hnorm_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd_ne
  let t : ℝ := ε / (2 * ‖d‖)
  have ht_pos : 0 < t := div_pos hε (by positivity)
  let y := x - t • d
  have hy_ball : y ∈ Metric.ball x ε := by
    rw [Metric.mem_ball, dist_eq_norm, show y - x = -(t • d) by simp [y],
      norm_neg, norm_smul, Real.norm_of_nonneg ht_pos.le]
    have hmul : t * ‖d‖ = ε / 2 := by
      dsimp only [t]
      field_simp [hnorm_pos.ne']
    rw [hmul]
    linarith
  have hy_ge : c ≤ L y := hball hy_ball
  have hy_val : L y = c - t * L d := by
    simp only [y, map_sub, map_smul, smul_eq_mul, hx]
  linarith [mul_pos ht_pos hd]

private lemma mem_closure_inter_halfspace_of_interior {C : Set (EuclideanSpace ℝ (Fin 2))}
    {L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ} {c : ℝ} {d x : EuclideanSpace ℝ (Fin 2)}
    (hxC : x ∈ interior C) (hd : 0 < L d) (hxL : L x = c) :
    x ∈ closure (C ∩ {z | c ≤ L z}) := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hxC
  obtain ⟨δ, hδ, hball⟩ := hxC
  have hd_ne : d ≠ 0 := fun h ↦ by rw [h, map_zero] at hd; exact hd.ne' rfl
  have hnorm_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd_ne
  let t : ℝ := min ε δ / (2 * ‖d‖)
  have ht_pos : 0 < t := div_pos (lt_min hε hδ) (by positivity)
  let y := x + t • d
  have hdist : dist x y < min ε δ := by
    rw [dist_comm, dist_eq_norm, show y - x = t • d by simp [y], norm_smul,
      Real.norm_of_nonneg ht_pos.le]
    have hmul : t * ‖d‖ = min ε δ / 2 := by
      dsimp only [t]
      field_simp [hnorm_pos.ne']
    rw [hmul]
    linarith [lt_min hε hδ]
  refine ⟨y, ⟨hball (by rw [Metric.mem_ball, dist_comm]; exact hdist.trans_le (min_le_right _ _)),
    ?_⟩, hdist.trans_le (min_le_left _ _)⟩
  simp only [Set.mem_ofPred_eq, y, map_add, map_smul, smul_eq_mul, hxL]
  linarith [mul_pos ht_pos hd]

private lemma frontier_halfspace_step {C : Set (EuclideanSpace ℝ (Fin 2))}
    {L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ} {c : ℝ} {d p' q : EuclideanSpace ℝ (Fin 2)}
    (hd : 0 < L d) (hp'C : p' ∈ interior C) (hp'L : L p' = c)
    (hqfr : q ∈ frontier C) (hqL : c < L q) :
    p' ∈ frontier (C ∩ {z | c ≤ L z}) ∧ q ∈ frontier (C ∩ {z | c ≤ L z}) := by
  refine ⟨⟨mem_closure_inter_halfspace_of_interior hp'C hd hp'L, fun hint ↦
    notMem_interior_halfspace_of_eq hd hp'L (interior_mono Set.inter_subset_right hint)⟩,
    ⟨?_, fun hint ↦ hqfr.2 (interior_mono Set.inter_subset_left hint)⟩⟩
  rw [mem_closure_iff]
  intro U hUo hqU
  have hopen : IsOpen (U ∩ {z | c < L z}) :=
    hUo.inter (isOpen_lt continuous_const L.continuous_of_finiteDimensional)
  obtain ⟨z, ⟨hzU, hzL⟩, hzC⟩ := mem_closure_iff.mp hqfr.1 _ hopen ⟨hqU, hqL⟩
  exact ⟨z, hzU, hzC, Set.mem_ofPred_eq.mpr (le_of_lt (Set.mem_ofPred_eq.mp hzL))⟩

/-- For two distinct planar points `p ≠ q`, `openSegment ℝ p q` equals `segment ℝ p q \ {p, q}`. -/
theorem openSegment_eq_segment_sdiff {p q : EuclideanSpace ℝ (Fin 2)} (hpq : p ≠ q) :
    openSegment ℝ p q = segment ℝ p q \ {p, q} := by
  ext z
  simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
  constructor
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    refine ⟨⟨a, b, ha.le, hb.le, hab, rfl⟩, ?_, ?_⟩
    · intro h
      have hsub : b • (q - p) = 0 := by
        calc b • (q - p) = (a • p + b • q) - p := by rw [show a = 1 - b by linarith]; module
          _ = 0 := sub_eq_zero.mpr h
      exact hpq (sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_left hb.ne')).symm
    · intro h
      have hsub : a • (p - q) = 0 := by
        calc a • (p - q) = (a • p + b • q) - q := by rw [show b = 1 - a by linarith]; module
          _ = 0 := sub_eq_zero.mpr h
      exact hpq (sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_left ha.ne'))
  · rintro ⟨⟨a, b, ha, hb, hab, rfl⟩, hzp, hzq⟩
    refine ⟨a, b, ?_, ?_, hab, rfl⟩
    · refine lt_of_le_of_ne ha (fun ha0 ↦ hzq ?_)
      rw [← ha0, zero_smul, zero_add, show b = 1 by linarith, one_smul]
    · refine lt_of_le_of_ne hb (fun hb0 ↦ hzp ?_)
      rw [← hb0, zero_smul, add_zero, show a = 1 by linarith, one_smul]

private lemma openSegment_relInterior_edgePath {p q : EuclideanSpace ℝ (Fin 2)} (hpq : p ≠ q) :
    (PolygonalPath.edgePath p q).relInterior = openSegment ℝ p q := by
  rw [PolygonalPath.relInterior_eq, PolygonalPath.pointSet_edgePath, PolygonalPath.edgePath_startPt,
    PolygonalPath.edgePath_endPt, openSegment_eq_segment_sdiff hpq]

private lemma convex_lemma_ray_step {C : Set (EuclideanSpace ℝ (Fin 2))} (hC : Convex ℝ C)
    {P : Finset (EuclideanSpace ℝ (Fin 2))} (hP : (P : Set (EuclideanSpace ℝ (Fin 2))) ⊆ interior C)
    {p q : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ frontier C) (hq : q ∈ frontier C)
    (X Y : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ)
    (hXY_inj : ∀ a b : EuclideanSpace ℝ (Fin 2), X a = X b → Y a = Y b → a = b)
    (hY_pos : ∀ z ∈ P, Y p < Y z)
    (m : ℝ) (hX_ge : ∀ z ∈ P, m * (Y z - Y p) ≤ X z - X p)
    (hXq_gt : m * (Y q - Y p) < X q - X p)
    (hR_nonempty : (P.filter (fun z ↦ X z - X p = m * (Y z - Y p))).Nonempty)
    (hd_pos : ∃ d : EuclideanSpace ℝ (Fin 2), 0 < X d - m * Y d)
    (ih : ∀ (C' : Set (EuclideanSpace ℝ (Fin 2))) (P' : Finset (EuclideanSpace ℝ (Fin 2)))
      (p' q' : EuclideanSpace ℝ (Fin 2)),
      P'.card < P.card → Convex ℝ C' → (P' : Set _) ⊆ interior C' →
      p' ∈ frontier C' → q' ∈ frontier C' → p' ≠ q' →
      ∃ δ : PolygonalPath (P'.card + 1),
        δ.IsNoncrossing ∧ δ.IsSpanning (insert p' (insert q' P')) ∧
        δ.startPt = p' ∧ δ.endPt = q' ∧ δ.pointSet ⊆ closure C' ∧
        (P'.Nonempty ∨ openSegment ℝ p' q' ⊆ interior C' → δ.relInterior ⊆ interior C')) :
    ∃ δ : PolygonalPath (P.card + 1),
      δ.IsNoncrossing ∧ δ.IsSpanning (insert p (insert q P)) ∧
      δ.startPt = p ∧ δ.endPt = q ∧ δ.pointSet ⊆ closure C ∧
      δ.relInterior ⊆ interior C := by
  classical
  let R : Finset (EuclideanSpace ℝ (Fin 2)) :=
    P.filter (fun z ↦ X z - X p = m * (Y z - Y p))
  let P' : Finset (EuclideanSpace ℝ (Fin 2)) :=
    P.filter (fun z ↦ m * (Y z - Y p) < X z - X p)
  have hRP_disj : Disjoint R P' := by
    rw [Finset.disjoint_left]
    intro z hzR hzP'
    have h1 := (Finset.mem_filter.mp hzR).2
    have h2 := (Finset.mem_filter.mp hzP').2
    linarith
  have hRP_union : R ∪ P' = P := by
    ext z
    simp only [Finset.mem_union, R, P', Finset.mem_filter]
    constructor
    · rintro (⟨hz, _⟩ | ⟨hz, _⟩) <;> exact hz
    · intro hz
      rcases eq_or_lt_of_le (hX_ge z hz) with h | h
      · exact Or.inl ⟨hz, h.symm⟩
      · exact Or.inr ⟨hz, h⟩
  have hcard_sum : R.card + P'.card = P.card := by
    rw [← Finset.card_union_of_disjoint hRP_disj, hRP_union]
  have hR_pos : 0 < R.card := hR_nonempty.card_pos
  have hP'_lt : P'.card < P.card := by omega
  have hY_inj_R : ∀ a ∈ R, ∀ b ∈ R, a ≠ b → Y a ≠ Y b := by
    intro a ha b hb hab hYa
    apply hab
    have hXa : X a - X p = m * (Y a - Y p) := (Finset.mem_filter.mp ha).2
    have hXb : X b - X p = m * (Y b - Y p) := (Finset.mem_filter.mp hb).2
    rw [hYa] at hXa
    exact hXY_inj a b (by linarith) hYa
  let sR : Fin R.card → EuclideanSpace ℝ (Fin 2) := sortByLinear R Y hY_inj_R
  have hsR_range : Set.range sR = (R : Set _) := range_sortByLinear hY_inj_R
  have hsR_mono : StrictMono (Y ∘ sR) := strictMono_sortByLinear hY_inj_R
  let δR : PolygonalPath R.card :=
    ⟨fun i ↦ if h : i.1 = 0 then p else sR ⟨i.1 - 1, by omega⟩⟩
  have hδR_start : δR.startPt = p := by rw [PolygonalPath.startPt_eq]; simp [δR]
  let p' : EuclideanSpace ℝ (Fin 2) := sR ⟨R.card - 1, by omega⟩
  have hδR_end : δR.endPt = p' := by
    rw [PolygonalPath.endPt_eq]
    simp only [δR, Fin.val_last]
    split_ifs with h
    · omega
    · rfl
  have hp'_mem_R : p' ∈ R := by
    have : p' ∈ Set.range sR := ⟨⟨R.card - 1, by omega⟩, rfl⟩
    rwa [hsR_range, Finset.mem_coe] at this
  have hp'_mem_P : p' ∈ P := (Finset.mem_filter.mp hp'_mem_R).1
  have hδR_mono : StrictMono (Y ∘ δR.verts) := by
    intro i j hij
    simp only [Function.comp_apply, δR]
    split_ifs with hi hj
    · exact (hij.ne (Fin.ext (by omega))).elim
    · have hmem : sR ⟨j.1 - 1, by omega⟩ ∈ R := by
        have : sR ⟨j.1 - 1, by omega⟩ ∈ Set.range sR := ⟨_, rfl⟩
        rwa [hsR_range, Finset.mem_coe] at this
      exact hY_pos _ (Finset.mem_filter.mp hmem).1
    · omega
    · exact hsR_mono (Fin.mk_lt_mk.mpr (by omega))
  have hδR_nc : δR.IsNoncrossing := isNoncrossing_of_strictMono_linear δR Y hδR_mono
  have hδR_verts_range : Set.range δR.verts = insert p (R : Set _) := by
    ext x
    simp only [Set.mem_range, Set.mem_insert_iff, δR]
    constructor
    · rintro ⟨i, rfl⟩
      split_ifs with hi
      · exact Or.inl rfl
      · right
        rw [← hsR_range]
        exact ⟨⟨i.1 - 1, by omega⟩, rfl⟩
    · rintro (rfl | hx)
      · exact ⟨0, by simp⟩
      · rw [← hsR_range] at hx
        rcases hx with ⟨j, rfl⟩
        refine ⟨⟨j.1 + 1, by omega⟩, ?_⟩
        simp
  let Lg : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ := X - m • Y
  have hLg_apply : ∀ z, Lg z = X z - m * Y z := fun z ↦ by simp [Lg]
  have hLg_on_δR_vert : ∀ i : Fin (R.card + 1), Lg (δR.verts i) = Lg p := by
    intro i
    simp only [δR]
    split_ifs with hi
    · rfl
    · have hmem : sR ⟨i.1 - 1, by omega⟩ ∈ R := by
        have : sR ⟨i.1 - 1, by omega⟩ ∈ Set.range sR := ⟨_, rfl⟩
        rwa [hsR_range, Finset.mem_coe] at this
      have hEq := (Finset.mem_filter.mp hmem).2
      simp only [hLg_apply]
      linarith
  have hLg_on_δR : ∀ z ∈ δR.pointSet, Lg z = Lg p := by
    intro z hz
    rw [PolygonalPath.mem_pointSet_iff] at hz
    rcases hz with ⟨i, rfl⟩ | ⟨i, a, b, _, _, hab, rfl⟩
    · exact hLg_on_δR_vert i
    · simp only [map_add, map_smul, smul_eq_mul, hLg_on_δR_vert]
      linear_combination Lg p * hab
  have hδR_in_cl : δR.pointSet ⊆ closure C := by
    have hverts : ∀ i : Fin (R.card + 1), δR.verts i ∈ closure C := by
      intro i
      have hmem : δR.verts i ∈ insert p (R : Set _) := hδR_verts_range ▸ Set.mem_range_self i
      rcases hmem with h0 | hR
      · rw [h0]; exact hp.1
      · exact subset_closure (interior_subset (hP (Finset.mem_filter.mp hR).1))
    intro z hz
    rw [PolygonalPath.mem_pointSet_iff] at hz
    rcases hz with ⟨i, rfl⟩ | ⟨i, hz⟩
    · exact hverts i
    · exact hC.closure.segment_subset (hverts i.castSucc) (hverts i.succ) hz
  have hδR_int_verts : ∀ i : Fin (R.card + 1), i ≠ 0 → δR.verts i ∈ interior C := by
    intro i hi
    have hi0 : i.1 ≠ 0 := fun h ↦ hi (Fin.ext h)
    have hmem : sR ⟨i.1 - 1, by omega⟩ ∈ R := by
      have : sR ⟨i.1 - 1, by omega⟩ ∈ Set.range sR := ⟨_, rfl⟩
      rwa [hsR_range, Finset.mem_coe] at this
    simpa [δR, hi0] using hP (Finset.mem_filter.mp hmem).1
  have hδR_nonstart_int : ∀ z ∈ δR.pointSet, z ≠ p → z ∈ interior C := by
    intro z hz hzp
    rw [PolygonalPath.mem_pointSet_iff] at hz
    rcases hz with ⟨i, rfl⟩ | ⟨i, hz⟩
    · refine hδR_int_verts i (fun hi0 ↦ hzp ?_)
      simp [hi0, δR]
    · by_cases hze : z = δR.verts i.succ
      · rw [hze]; exact hδR_int_verts i.succ (Fin.succ_ne_zero i)
      · by_cases hzs : z = δR.verts i.castSucc
        · rw [hzs]
          refine hδR_int_verts i.castSucc (fun hi0 ↦ hzp ?_)
          rw [hzs, hi0]; exact (PolygonalPath.startPt_eq δR).symm.trans hδR_start
        · have hne_e : δR.verts i.castSucc ≠ δR.verts i.succ := fun heq ↦
            (Fin.castSucc_lt_succ (i := i)).ne
              (((PolygonalPath.isNoncrossing_iff _).mp hδR_nc).1 heq)
          have hopen : z ∈ openSegment ℝ (δR.verts i.castSucc) (δR.verts i.succ) := by
            rw [openSegment_eq_segment_sdiff hne_e]
            exact ⟨hz, by simp [hzs, hze]⟩
          have hcl : δR.verts i.castSucc ∈ closure C :=
            hδR_in_cl (δR.vert_mem_pointSet i.castSucc)
          exact hC.openSegment_closure_interior_subset_interior hcl
            (hδR_int_verts i.succ (Fin.succ_ne_zero i)) hopen
  -- Apply induction to `C' = C ∩ {z | Lg p ≤ Lg z}` and `P'` from `p'` to `q`.
  let C' : Set (EuclideanSpace ℝ (Fin 2)) := C ∩ {z | Lg p ≤ Lg z}
  have hC'_conv : Convex ℝ C' :=
    hC.inter (convex_halfSpace_ge Lg.isLinear (Lg p))
  have hLg_p' : Lg p' = Lg p := by
    have hEq := (Finset.mem_filter.mp hp'_mem_R).2
    simp only [hLg_apply]; linarith
  have hLg_q : Lg p < Lg q := by
    simp only [hLg_apply]; linarith
  have hp'q_ne : p' ≠ q := fun h ↦ hLg_q.ne (h ▸ hLg_p').symm
  obtain ⟨d, hd⟩ := hd_pos
  have hd_Lg : 0 < Lg d := by simpa [hLg_apply] using hd
  obtain ⟨hp'_fr, hq_fr⟩ :=
    frontier_halfspace_step hd_Lg (hP hp'_mem_P) hLg_p' hq hLg_q
  have hP'_int : (P' : Set (EuclideanSpace ℝ (Fin 2))) ⊆ interior C' := by
    intro z hz
    have hzP : z ∈ P := (Finset.mem_filter.mp hz).1
    have hz_gt : Lg p < Lg z := by
      have h := (Finset.mem_filter.mp hz).2
      simp only [hLg_apply]; linarith
    have hopen : IsOpen (interior C ∩ {w | Lg p < Lg w}) :=
      isOpen_interior.inter (isOpen_lt continuous_const Lg.continuous_of_finiteDimensional)
    exact mem_interior.mpr ⟨interior C ∩ {w | Lg p < Lg w},
      fun _ hw ↦ ⟨interior_subset hw.1,
        Set.mem_ofPred_eq.mpr (le_of_lt (Set.mem_ofPred_eq.mp hw.2))⟩,
      hopen, ⟨hP hzP, hz_gt⟩⟩
  have hop_sub : openSegment ℝ p' q ⊆ interior C' := by
    intro z hz
    have hzC : z ∈ interior C :=
      hC.openSegment_interior_closure_subset_interior (hP hp'_mem_P) hq.1 hz
    have hzL : Lg p < Lg z := by
      rcases hz with ⟨a, b, ha, hb, hab, rfl⟩
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hLg_p',
        show a = 1 - b by linarith]
      nlinarith
    have hopen : IsOpen (interior C ∩ {w | Lg p < Lg w}) :=
      isOpen_interior.inter (isOpen_lt continuous_const Lg.continuous_of_finiteDimensional)
    exact mem_interior.mpr ⟨interior C ∩ {w | Lg p < Lg w},
      fun _ hw ↦ ⟨interior_subset hw.1,
        Set.mem_ofPred_eq.mpr (le_of_lt (Set.mem_ofPred_eq.mp hw.2))⟩,
      hopen, ⟨hzC, hzL⟩⟩
  obtain ⟨δ', hδ'_nc, hδ'_span, hδ'_start, hδ'_end, hδ'_cl, hδ'_rel⟩ :=
    ih C' P' p' q hP'_lt hC'_conv hP'_int hp'_fr hq_fr hp'q_ne
  have hδ'_rel_int : δ'.relInterior ⊆ interior C' := hδ'_rel (Or.inr hop_sub)
  have hLg_gt_on_intC' : ∀ z ∈ interior C', Lg p < Lg z := by
    intro z hz
    have hge : Lg p ≤ Lg z := (interior_subset hz).2
    refine lt_of_le_of_ne hge (fun heq ↦ ?_)
    exact notMem_interior_halfspace_of_eq hd_Lg heq.symm
      (interior_mono Set.inter_subset_right hz)
  have hjoin : δR.endPt = δ'.startPt := by rw [hδR_end, hδ'_start]
  have hinter : δR.pointSet ∩ δ'.pointSet ⊆ {δR.endPt} := by
    intro z ⟨hz1, hz2⟩
    by_contra hne
    rw [Set.mem_singleton_iff, hδR_end] at hne
    have hL1 : Lg z = Lg p := hLg_on_δR z hz1
    by_cases hzq : z = q
    · rw [hzq] at hL1; linarith
    · have hz_rel : z ∈ δ'.relInterior := by
        rw [PolygonalPath.mem_relInterior_iff, hδ'_start, hδ'_end]
        exact ⟨hz2, hne, hzq⟩
      have hL2 : Lg p < Lg z := hLg_gt_on_intC' z (hδ'_rel_int hz_rel)
      linarith
  let δraw := δR.concat δ'
  have hraw_nc : δraw.IsNoncrossing := hδR_nc.concat hδ'_nc hjoin hinter
  have hlen : R.card + (P'.card + 1) = P.card + 1 := by omega
  let δ : PolygonalPath (P.card + 1) := δraw.cast hlen
  have hδ_start : δ.startPt = p := by
    rw [PolygonalPath.cast_startPt, PolygonalPath.concat_startPt, hδR_start]
  have hδ_end : δ.endPt = q := by
    rw [PolygonalPath.cast_endPt, PolygonalPath.concat_endPt _ _ hjoin, hδ'_end]
  have hδ_ps : δ.pointSet = δR.pointSet ∪ δ'.pointSet := by
    rw [PolygonalPath.pointSet_cast, PolygonalPath.pointSet_concat _ _ hjoin]
  refine ⟨δ, hraw_nc.cast hlen, ?_, hδ_start, hδ_end, ?_, ?_⟩
  · rw [PolygonalPath.isSpanning_iff, PolygonalPath.range_verts_cast,
      PolygonalPath.range_verts_concat _ _ hjoin, hδR_verts_range,
      (PolygonalPath.isSpanning_iff _ _).mp hδ'_span]
    ext x
    simp only [Set.mem_union, Set.mem_insert_iff, Finset.mem_coe, Finset.mem_insert, ← hRP_union,
      Finset.mem_union]
    constructor
    · rintro ((rfl | hxR) | (rfl | rfl | hxP'))
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inl hxR))
      · exact Or.inr (Or.inr (Or.inl hp'_mem_R))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr hxP'))
    · rintro (rfl | rfl | (hxR | hxP'))
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inl (Or.inr hxR)
      · exact Or.inr (Or.inr (Or.inr hxP'))
  · rw [hδ_ps]
    exact Set.union_subset hδR_in_cl (hδ'_cl.trans (closure_mono Set.inter_subset_left))
  · intro z hz
    rw [PolygonalPath.mem_relInterior_iff, hδ_ps, hδ_start, hδ_end] at hz
    rcases hz with ⟨hz1 | hz2, hzp, hzq⟩
    · exact hδR_nonstart_int z hz1 hzp
    · by_cases hzp' : z = p'
      · rw [hzp']; exact hP hp'_mem_P
      · have hz_rel : z ∈ δ'.relInterior := by
          rw [PolygonalPath.mem_relInterior_iff, hδ'_start, hδ'_end]
          exact ⟨hz2, hzp', hzq⟩
        exact interior_mono Set.inter_subset_left (hδ'_rel_int hz_rel)

/-- Strong form of **Lemma 1 (`\label{convex-lemma}`, `main.tex:182-190`)**:
For any convex set `C ⊆ ℝ²`, any finite `P ⊆ interior C`, and any distinct `p, q ∈ frontier C`,
there exists a noncrossing spanning path `δ` for `insert p (insert q P)` with `P.card + 1` edges,
endpoints `p` and `q`, contained in `closure C`, such that `δ.relInterior ⊆ interior C` whenever
`P.Nonempty ∨ openSegment ℝ p q ⊆ interior C`. -/
theorem convex_lemma_general {C : Set (EuclideanSpace ℝ (Fin 2))} (hC : Convex ℝ C)
    (P : Finset (EuclideanSpace ℝ (Fin 2)))
    (hP : (P : Set (EuclideanSpace ℝ (Fin 2))) ⊆ interior C)
    {p q : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ frontier C) (hq : q ∈ frontier C)
    (hpq : p ≠ q) :
    ∃ δ : PolygonalPath (P.card + 1),
      δ.IsNoncrossing ∧ δ.IsSpanning (insert p (insert q P)) ∧
      δ.startPt = p ∧ δ.endPt = q ∧ δ.pointSet ⊆ closure C ∧
      (P.Nonempty ∨ openSegment ℝ p q ⊆ interior C → δ.relInterior ⊆ interior C) := by
  classical
  induction hn : P.card using Nat.strong_induction_on generalizing C P p q with
  | ind n ih =>
    subst hn
    rcases Finset.eq_empty_or_nonempty P with rfl | hPne
    · simp only [Finset.card_empty]
      refine ⟨PolygonalPath.edgePath p q, PolygonalPath.isNoncrossing_edgePath_iff.mpr hpq, ?_,
        PolygonalPath.edgePath_startPt p q, PolygonalPath.edgePath_endPt p q, ?_, ?_⟩
      · rw [PolygonalPath.isSpanning_iff, PolygonalPath.range_verts_edgePath]
        simp
      · rw [PolygonalPath.pointSet_edgePath]
        exact hC.closure.segment_subset hp.1 hq.1
      · rintro (h | hop)
        · exact (Finset.not_nonempty_empty h).elim
        · rw [openSegment_relInterior_edgePath hpq]
          exact hop
    · -- Nonempty `P`: separate `p` from `interior C` by Hahn–Banach.
      obtain ⟨f, hf⟩ := geometric_hahn_banach_point_open hC.interior isOpen_interior hp.2
      let u0 : ℝ := f (mkPt 1 0)
      let u1 : ℝ := f (mkPt 0 1)
      have hf_eq : ∀ z : EuclideanSpace ℝ (Fin 2), f z = u0 * z 0 + u1 * z 1 := by
        intro z
        have hz : z = z 0 • mkPt 1 0 + z 1 • mkPt 0 1 := by
          apply pt_ext <;> simp
        conv_lhs => rw [hz]
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        ring
      have hu_pos : 0 < u0 ^ 2 + u1 ^ 2 := by
        obtain ⟨z₀, hz₀⟩ := hPne
        have hlt := hf z₀ (hP hz₀)
        rw [hf_eq, hf_eq] at hlt
        by_contra hle
        have hu0 : u0 = 0 := by nlinarith
        have hu1 : u1 = 0 := by nlinarith
        rw [hu0, hu1] at hlt
        linarith
      let Y : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ := f.toLinearMap
      let X : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
        u1 • (EuclideanSpace.proj (0 : Fin 2)).toLinearMap -
          u0 • (EuclideanSpace.proj (1 : Fin 2)).toLinearMap
      have hY_apply : ∀ z, Y z = u0 * z 0 + u1 * z 1 := hf_eq
      have hX_apply : ∀ z, X z = u1 * z 0 - u0 * z 1 := fun z ↦ by
        simp [X]
      have hXY_inj : ∀ a b : EuclideanSpace ℝ (Fin 2), X a = X b → Y a = Y b → a = b := by
        intro a b hX hY
        rw [hX_apply, hX_apply] at hX
        rw [hY_apply, hY_apply] at hY
        have h0 : (u0 ^ 2 + u1 ^ 2) * (a 0 - b 0) = 0 := by
          linear_combination u0 * hY + u1 * hX
        have h1 : (u0 ^ 2 + u1 ^ 2) * (a 1 - b 1) = 0 := by
          linear_combination u1 * hY - u0 * hX
        exact pt_ext (sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hu_pos.ne'))
          (sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hu_pos.ne'))
      have hY_pos : ∀ z ∈ P, Y p < Y z := fun z hz ↦ hf z (hP hz)
      have hYq_ge : Y p ≤ Y q := by
        obtain ⟨z₀, hz₀⟩ := hPne
        by_contra hlt
        push Not at hlt
        have hz₀_gt : Y p < Y z₀ := hY_pos z₀ hz₀
        let t : ℝ := (Y p - Y q) / (2 * (Y z₀ - Y q))
        have ht_pos : 0 < t := div_pos (by linarith) (by linarith)
        have ht_lt1 : t < 1 := by
          dsimp only [t]
          rw [div_lt_one (by linarith)]
          linarith
        let w := (1 - t) • q + t • z₀
        have hw_int : w ∈ interior C :=
          hC.openSegment_closure_interior_subset_interior hq.1 (hP hz₀)
            ⟨1 - t, t, by linarith, ht_pos, by ring, rfl⟩
        have hw_gt : Y p < Y w := hf w hw_int
        have hw_val : Y w = (1 - t) * Y q + t * Y z₀ := by
          simp only [w, map_add, map_smul, smul_eq_mul]
        have hcalc : t * (Y z₀ - Y q) = (Y p - Y q) / 2 := by
          dsimp only [t]
          have hne : Y z₀ - Y q ≠ 0 := by linarith
          field_simp [hne]
        linarith
      let cot : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ (X z - X p) / (Y z - Y p)
      obtain ⟨zmin, hzmin, hmin⟩ := Finset.exists_min_image P cot hPne
      obtain ⟨zmax, hzmax, hmax⟩ := Finset.exists_max_image P cot hPne
      let mmin : ℝ := cot zmin
      let mmax : ℝ := cot zmax
      have hmmin_le : ∀ z ∈ P, mmin * (Y z - Y p) ≤ X z - X p := by
        intro z hz
        have hpos : 0 < Y z - Y p := sub_pos.mpr (hY_pos z hz)
        exact (le_div_iff₀ hpos).mp (hmin z hz)
      have hmmax_ge : ∀ z ∈ P, X z - X p ≤ mmax * (Y z - Y p) := by
        intro z hz
        have hpos : 0 < Y z - Y p := sub_pos.mpr (hY_pos z hz)
        exact (div_le_iff₀ hpos).mp (hmax z hz)
      have hih_wrap : ∀ (C' : Set (EuclideanSpace ℝ (Fin 2)))
          (P' : Finset (EuclideanSpace ℝ (Fin 2))) (p' q' : EuclideanSpace ℝ (Fin 2)),
          P'.card < P.card → Convex ℝ C' → (P' : Set _) ⊆ interior C' →
          p' ∈ frontier C' → q' ∈ frontier C' → p' ≠ q' →
          ∃ δ : PolygonalPath (P'.card + 1),
            δ.IsNoncrossing ∧ δ.IsSpanning (insert p' (insert q' P')) ∧
            δ.startPt = p' ∧ δ.endPt = q' ∧ δ.pointSet ⊆ closure C' ∧
            (P'.Nonempty ∨ openSegment ℝ p' q' ⊆ interior C' → δ.relInterior ⊆ interior C') :=
        fun C' P' p' q' hlt hC' hP' hp' hq' hpq' ↦
          ih P'.card hlt hC' P' hP' hp' hq' hpq' rfl
      by_cases hcase1 : mmin * (Y q - Y p) < X q - X p
      · have hRne : (P.filter (fun z ↦ X z - X p = mmin * (Y z - Y p))).Nonempty := by
          refine ⟨zmin, Finset.mem_filter.mpr ⟨hzmin, ?_⟩⟩
          have hpos : 0 < Y zmin - Y p := sub_pos.mpr (hY_pos zmin hzmin)
          dsimp only [mmin, cot]
          field_simp [hpos.ne']
        have hd_pos : ∃ d : EuclideanSpace ℝ (Fin 2), 0 < X d - mmin * Y d := by
          refine ⟨mkPt (u1 - mmin * u0) (-u0 - mmin * u1), ?_⟩
          rw [hX_apply, hY_apply]
          simp only [mkPt_zero, mkPt_one]
          nlinarith [sq_nonneg mmin]
        obtain ⟨δ, h1, h2, h3, h4, h5, h6⟩ :=
          convex_lemma_ray_step hC hP hp hq X Y hXY_inj hY_pos mmin hmmin_le hcase1 hRne hd_pos
            hih_wrap
        exact ⟨δ, h1, h2, h3, h4, h5, fun _ ↦ h6⟩
      · by_cases hcase2 : X q - X p < mmax * (Y q - Y p)
        · -- Mirror image with `X' = -X` and `m = -mmax`.
          have hRne : (P.filter (fun z ↦ (-X) z - (-X) p = (-mmax) * (Y z - Y p))).Nonempty := by
            refine ⟨zmax, Finset.mem_filter.mpr ⟨hzmax, ?_⟩⟩
            have hpos : 0 < Y zmax - Y p := sub_pos.mpr (hY_pos zmax hzmax)
            simp only [LinearMap.neg_apply]
            have heq : X zmax - X p = mmax * (Y zmax - Y p) := by
              dsimp only [mmax, cot]
              field_simp [hpos.ne']
            linarith
          have hd_pos : ∃ d : EuclideanSpace ℝ (Fin 2), 0 < (-X) d - (-mmax) * Y d := by
            refine ⟨mkPt (-u1 + mmax * u0) (u0 + mmax * u1), ?_⟩
            simp only [LinearMap.neg_apply, hX_apply, hY_apply, mkPt_zero, mkPt_one]
            nlinarith [sq_nonneg mmax]
          obtain ⟨δ, h1, h2, h3, h4, h5, h6⟩ :=
            convex_lemma_ray_step hC hP hp hq (-X) Y
              (fun a b hXa hYa ↦ hXY_inj a b (by simpa using hXa) hYa) hY_pos (-mmax)
              (fun z hz ↦ by simp only [LinearMap.neg_apply]; linarith [hmmax_ge z hz])
              (by simp only [LinearMap.neg_apply]; linarith) hRne hd_pos hih_wrap
          exact ⟨δ, h1, h2, h3, h4, h5, fun _ ↦ h6⟩
        · -- Case 3: all points of `P` lie on the open segment `p q`!
          push Not at hcase1 hcase2
          have hYq_pos : Y p < Y q := by
            rcases eq_or_lt_of_le hYq_ge with hEq | hlt
            · exfalso
              rw [← hEq, sub_self, mul_zero] at hcase1 hcase2
              have hXq : X q = X p := by linarith
              exact hpq (hXY_inj p q hXq.symm hEq)
            · exact hlt
          have hm_eq : ∀ z ∈ P, X z - X p = cot q * (Y z - Y p) := by
            intro z hz
            have hpos : 0 < Y z - Y p := sub_pos.mpr (hY_pos z hz)
            have hqpos : 0 < Y q - Y p := sub_pos.mpr hYq_pos
            have hc1 : cot q ≤ mmin := (div_le_iff₀ hqpos).mpr (by linarith)
            have hc2 : mmax ≤ cot q := (le_div_iff₀ hqpos).mpr (by linarith)
            have hle : cot z ≤ mmax := hmax z hz
            have hge : mmin ≤ cot z := hmin z hz
            have hcz : cot z = cot q := by linarith
            dsimp only [cot] at hcz
            have := (div_eq_iff hpos.ne').mp hcz
            linarith
          have hY_lt_q : ∀ z ∈ P, Y z < Y q := by
            intro z hz
            by_contra hge
            push Not at hge
            rcases eq_or_lt_of_le hge with hEq | hlt
            · have hXz : X z = X q := by
                have h1 := hm_eq z hz
                have hqpos : 0 < Y q - Y p := sub_pos.mpr hYq_pos
                have h2 : X q - X p = cot q * (Y q - Y p) := by
                  dsimp only [cot]; field_simp [hqpos.ne']
                rw [← hEq] at h1
                linarith
              exact hq.2 (hXY_inj z q hXz hEq.symm ▸ hP hz)
            · -- `q ∈ openSegment ℝ p z ⊆ interior C`, contradicting `q ∈ frontier C`.
              let t : ℝ := (Y q - Y p) / (Y z - Y p)
              have hz_pos : 0 < Y z - Y p := sub_pos.mpr (hY_pos z hz)
              have ht_pos : 0 < t := div_pos (sub_pos.mpr hYq_pos) hz_pos
              have ht_lt1 : t < 1 := (div_lt_one hz_pos).mpr (by linarith)
              have hq_eq : (1 - t) • p + t • z = q := by
                apply hXY_inj
                · simp only [map_add, map_smul, smul_eq_mul]
                  have h1 := hm_eq z hz
                  have h2 : X q - X p = cot q * (Y q - Y p) := by
                    dsimp only [cot]; field_simp [(sub_pos.mpr hYq_pos).ne']
                  have h3 : t * (Y z - Y p) = Y q - Y p := by
                    dsimp only [t]; field_simp [hz_pos.ne']
                  have h4 : (1 - t) * X p + t * X z = X p + t * (X z - X p) := by ring
                  rw [h4, h1]
                  linear_combination cot q * h3 - h2
                · simp only [map_add, map_smul, smul_eq_mul]
                  have h3 : t * (Y z - Y p) = Y q - Y p := by
                    dsimp only [t]; field_simp [hz_pos.ne']
                  linarith
              exact hq.2 (hC.openSegment_closure_interior_subset_interior hp.1 (hP hz)
                ⟨1 - t, t, by linarith, ht_pos, by ring, hq_eq⟩)
          have hY_inj_P : ∀ a ∈ P, ∀ b ∈ P, a ≠ b → Y a ≠ Y b := by
            intro a ha b hb hab hYa
            have h1 := hm_eq a ha
            have h2 := hm_eq b hb
            rw [hYa] at h1
            exact hab (hXY_inj a b (by linarith) hYa)
          let sP := sortByLinear P Y hY_inj_P
          have hsP_range : Set.range sP = (P : Set _) := range_sortByLinear hY_inj_P
          have hsP_mono : StrictMono (Y ∘ sP) := strictMono_sortByLinear hY_inj_P
          let δ : PolygonalPath (P.card + 1) :=
            ⟨fun i ↦
              if h0 : i.1 = 0 then p
              else if h1 : i.1 ≤ P.card then sP ⟨i.1 - 1, by omega⟩
              else q⟩
          have hδ_start : δ.startPt = p := by rw [PolygonalPath.startPt_eq]; simp [δ]
          have hδ_end : δ.endPt = q := by
            rw [PolygonalPath.endPt_eq]
            dsimp only [δ]
            rw [dite_eq_right (fun h ↦ by simp at h), dite_eq_right (fun h ↦ by simp at h)]
          have hδ_mono : StrictMono (Y ∘ δ.verts) := by
            intro i j hij
            simp only [Function.comp_apply, δ]
            split_ifs with hi0 hj0 hj1 hi1 hj0' hj1' hi0' hj0''
            · exact (hij.ne (Fin.ext (by omega))).elim
            · have hmem : sP ⟨j.1 - 1, by omega⟩ ∈ P := sortByLinear_mem hY_inj_P _
              exact hY_pos _ hmem
            · exact hYq_pos
            · omega
            · exact hsP_mono (Fin.mk_lt_mk.mpr (by omega))
            · have hmem : sP ⟨i.1 - 1, by omega⟩ ∈ P := sortByLinear_mem hY_inj_P _
              exact hY_lt_q _ hmem
            · omega
            · omega
            · exact (hij.ne (Fin.ext (by omega))).elim
          have hδ_nc : δ.IsNoncrossing := isNoncrossing_of_strictMono_linear δ Y hδ_mono
          have hδ_span : δ.IsSpanning (insert p (insert q P)) := by
            rw [PolygonalPath.isSpanning_iff]
            ext x
            simp only [Set.mem_range, Finset.coe_insert, Set.mem_insert_iff, δ]
            constructor
            · rintro ⟨i, rfl⟩
              split_ifs with h0 h1
              · exact Or.inl rfl
              · right; right
                rw [← hsP_range]; exact ⟨⟨i.1 - 1, by omega⟩, rfl⟩
              · exact Or.inr (Or.inl rfl)
            · rintro (rfl | rfl | hxP)
              · exact ⟨0, by simp⟩
              · exact ⟨Fin.last (P.card + 1), by
                  rw [dite_eq_right (fun h ↦ by simp at h),
                    dite_eq_right (fun h ↦ by simp at h)]⟩
              · rw [← hsP_range] at hxP
                rcases hxP with ⟨j, rfl⟩
                refine ⟨⟨j.1 + 1, by omega⟩, ?_⟩
                rw [dite_eq_right (fun h ↦ by dsimp only at h; omega),
                  dite_eq_left (by dsimp only; omega)]
                congr 1
          have hverts_cl : ∀ i : Fin (P.card + 2), δ.verts i ∈ closure C := by
            intro i
            have hm : δ.verts i ∈ (insert p (insert q P) : Finset _) := by
              have : δ.verts i ∈ Set.range δ.verts := ⟨i, rfl⟩
              rwa [(PolygonalPath.isSpanning_iff _ _).mp hδ_span, Finset.mem_coe] at this
            simp only [Finset.mem_insert] at hm
            rcases hm with h1 | h2 | h3
            · rw [h1]; exact hp.1
            · rw [h2]; exact hq.1
            · exact subset_closure (interior_subset (hP h3))
          have hverts_int : ∀ i : Fin (P.card + 2), i ≠ 0 → i ≠ Fin.last (P.card + 1) →
              δ.verts i ∈ interior C := by
            intro i hi0 hil
            have h1 : i.1 ≠ 0 := fun h ↦ hi0 (Fin.ext h)
            have h2 : i.1 ≤ P.card := by
              have hne : i.1 ≠ P.card + 1 := fun h ↦ hil (Fin.ext (by simp [Fin.val_last, h]))
              omega
            simpa [δ, h1, h2] using hP (sortByLinear_mem hY_inj_P ⟨i.1 - 1, by omega⟩)
          have hv0_p : δ.verts 0 = p := (PolygonalPath.startPt_eq δ).symm.trans hδ_start
          have hvl_q : δ.verts (Fin.last (P.card + 1)) = q :=
            (PolygonalPath.endPt_eq δ).symm.trans hδ_end
          refine ⟨δ, hδ_nc, hδ_span, hδ_start, hδ_end, ?_, fun _ z hz ↦ ?_⟩
          · intro z hz
            rw [PolygonalPath.mem_pointSet_iff] at hz
            rcases hz with ⟨i, rfl⟩ | ⟨i, hz⟩
            · exact hverts_cl i
            · exact hC.closure.segment_subset (hverts_cl i.castSucc) (hverts_cl i.succ) hz
          · rw [PolygonalPath.mem_relInterior_iff, PolygonalPath.mem_pointSet_iff,
              hδ_start, hδ_end] at hz
            rcases hz with ⟨⟨i, rfl⟩ | ⟨i, hz⟩, hzp, hzq⟩
            · exact hverts_int i (fun h ↦ hzp (by rw [h, hv0_p]))
                (fun h ↦ hzq (by rw [h, hvl_q]))
            · by_cases hzs : z = δ.verts i.castSucc
              · rw [hzs]
                exact hverts_int i.castSucc (fun h ↦ hzp (by rw [hzs, h, hv0_p]))
                  (fun h ↦ hzq (by rw [hzs, h, hvl_q]))
              · by_cases hze : z = δ.verts i.succ
                · rw [hze]
                  exact hverts_int i.succ (fun h ↦ hzp (by rw [hze, h, hv0_p]))
                    (fun h ↦ hzq (by rw [hze, h, hvl_q]))
                · have hne_e : δ.verts i.castSucc ≠ δ.verts i.succ := fun heq ↦
                    (Fin.castSucc_lt_succ (i := i)).ne
                      ((PolygonalPath.isNoncrossing_iff _).mp hδ_nc |>.1 heq)
                  have hopen : z ∈ openSegment ℝ (δ.verts i.castSucc) (δ.verts i.succ) := by
                    rw [openSegment_eq_segment_sdiff hne_e]
                    exact ⟨hz, by simp [hzs, hze]⟩
                  by_cases hi0 : i.castSucc = 0
                  · have hsucc_ne_last : i.succ ≠ Fin.last (P.card + 1) := by
                      intro heq
                      have h0 : i.1 = 0 := congrArg Fin.val hi0
                      have h1 : i.1 + 1 = P.card + 1 := congrArg Fin.val heq
                      have hpos := hPne.card_pos
                      omega
                    exact hC.openSegment_closure_interior_subset_interior (hverts_cl i.castSucc)
                      (hverts_int i.succ (Fin.succ_ne_zero i) hsucc_ne_last) hopen
                  · exact hC.openSegment_interior_closure_subset_interior
                      (hverts_int i.castSucc hi0 (Fin.castSucc_lt_last i).ne)
                      (hverts_cl i.succ) hopen

/-- **Lemma 1 (`\label{convex-lemma}`, `main.tex:182-190`)**:
Let `P` be a finite set of points in the interior of a convex region `C ⊆ ℝ²`, and let `p, q` be
two distinct points on the boundary of `C` with `P.Nonempty ∨ openSegment ℝ p q ⊆ interior C`.
Then `insert p (insert q P)` admits a noncrossing spanning path with `P.card + 1` edges whose
endpoints are `p` and `q` and whose relative interior lies in `interior C`. -/
theorem convex_lemma {C : Set (EuclideanSpace ℝ (Fin 2))} (hC : Convex ℝ C)
    (P : Finset (EuclideanSpace ℝ (Fin 2)))
    (hP : (P : Set (EuclideanSpace ℝ (Fin 2))) ⊆ interior C)
    {p q : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ frontier C) (hq : q ∈ frontier C)
    (hpq : p ≠ q) (hnondeg : P.Nonempty ∨ openSegment ℝ p q ⊆ interior C) :
    ∃ δ : PolygonalPath (P.card + 1),
      δ.IsNoncrossing ∧ δ.IsSpanning (insert p (insert q P)) ∧
      δ.startPt = p ∧ δ.endPt = q ∧ δ.pointSet ⊆ closure C ∧
      δ.relInterior ⊆ interior C := by
  obtain ⟨δ, h1, h2, h3, h4, h5, h6⟩ := convex_lemma_general hC P hP hp hq hpq
  exact ⟨δ, h1, h2, h3, h4, h5, h6 hnondeg⟩

end ConvexLemma

/-! ### Planar Cups, Caps, and the Erdős–Szekeres Theorem -/

section CupsAndCaps

/-- A sequence `p : Fin k → ℝ²` is a **`k`-cup** if its `x`-coordinates strictly increase and
consecutive slopes strictly increase (`main.tex:166-169`). -/
def IsCupSeq {k : ℕ} (p : Fin k → EuclideanSpace ℝ (Fin 2)) : Prop :=
  (∀ i j : Fin k, i < j → (p i) 0 < (p j) 0) ∧
    ∀ (i : ℕ) (hi : i + 2 < k),
      slope (p ⟨i, by omega⟩) (p ⟨i + 1, by omega⟩) <
        slope (p ⟨i + 1, by omega⟩) (p ⟨i + 2, by omega⟩)

/-- Characterization of `IsCupSeq`. -/
theorem isCupSeq_iff {k : ℕ} {p : Fin k → EuclideanSpace ℝ (Fin 2)} :
    IsCupSeq p ↔
      (∀ i j : Fin k, i < j → (p i) 0 < (p j) 0) ∧
        ∀ (i : ℕ) (hi : i + 2 < k),
          slope (p ⟨i, by omega⟩) (p ⟨i + 1, by omega⟩) <
            slope (p ⟨i + 1, by omega⟩) (p ⟨i + 2, by omega⟩) := by rfl

/-- A `k`-cup has strictly increasing `x`-coordinates. -/
theorem IsCupSeq.strictMono_x {k : ℕ} {p : Fin k → EuclideanSpace ℝ (Fin 2)}
    (h : IsCupSeq p) : StrictMono (fun i ↦ (p i) 0) :=
  h.1

/-- Consecutive slopes of a `k`-cup strictly increase. -/
theorem IsCupSeq.slope_lt {k : ℕ} {p : Fin k → EuclideanSpace ℝ (Fin 2)}
    (h : IsCupSeq p) (i : ℕ) (hi : i + 2 < k) :
    slope (p ⟨i, by omega⟩) (p ⟨i + 1, by omega⟩) <
      slope (p ⟨i + 1, by omega⟩) (p ⟨i + 2, by omega⟩) :=
  h.2 i hi

/-- A sequence `p : Fin k → ℝ²` is a **`k`-cap** if its `x`-coordinates strictly increase and
consecutive slopes strictly decrease (`main.tex:166-169`). -/
def IsCapSeq {k : ℕ} (p : Fin k → EuclideanSpace ℝ (Fin 2)) : Prop :=
  (∀ i j : Fin k, i < j → (p i) 0 < (p j) 0) ∧
    ∀ (i : ℕ) (hi : i + 2 < k),
      slope (p ⟨i + 1, by omega⟩) (p ⟨i + 2, by omega⟩) <
        slope (p ⟨i, by omega⟩) (p ⟨i + 1, by omega⟩)

/-- Characterization of `IsCapSeq`. -/
theorem isCapSeq_iff {k : ℕ} {p : Fin k → EuclideanSpace ℝ (Fin 2)} :
    IsCapSeq p ↔
      (∀ i j : Fin k, i < j → (p i) 0 < (p j) 0) ∧
        ∀ (i : ℕ) (hi : i + 2 < k),
          slope (p ⟨i + 1, by omega⟩) (p ⟨i + 2, by omega⟩) <
            slope (p ⟨i, by omega⟩) (p ⟨i + 1, by omega⟩) := by rfl

/-- A `k`-cap has strictly increasing `x`-coordinates. -/
theorem IsCapSeq.strictMono_x {k : ℕ} {p : Fin k → EuclideanSpace ℝ (Fin 2)}
    (h : IsCapSeq p) : StrictMono (fun i ↦ (p i) 0) :=
  h.1

/-- Consecutive slopes of a `k`-cap strictly decrease. -/
theorem IsCapSeq.slope_lt {k : ℕ} {p : Fin k → EuclideanSpace ℝ (Fin 2)}
    (h : IsCapSeq p) (i : ℕ) (hi : i + 2 < k) :
    slope (p ⟨i + 1, by omega⟩) (p ⟨i + 2, by omega⟩) <
      slope (p ⟨i, by omega⟩) (p ⟨i + 1, by omega⟩) :=
  h.2 i hi

/-- Vertical reflection `reflectY` turns a `k`-cap into a `k`-cup. -/
theorem isCupSeq_reflectY_iff {k : ℕ} (p : Fin k → EuclideanSpace ℝ (Fin 2)) :
    IsCupSeq (fun i ↦ reflectY (p i)) ↔ IsCapSeq p := by
  simp only [IsCupSeq, IsCapSeq, reflectY_apply_zero, slope_eq, reflectY_apply_one]
  refine and_congr Iff.rfl (forall_congr' fun i ↦ forall_congr' fun hi ↦ ?_)
  have hneg : ∀ a b c d : ℝ, (-b - -a) / (d - c) = -((b - a) / (d - c)) := fun a b c d ↦ by
    rw [show -b - -a = -(b - a) by ring, neg_div]
  rw [hneg, hneg, neg_lt_neg_iff]

/-- Horizontal reflection `reflectX` combined with index reversal preserves `IsCupSeq`. -/
theorem isCupSeq_reflectX_rev_iff {k : ℕ} (p : Fin k → EuclideanSpace ℝ (Fin 2)) :
    IsCupSeq (fun i ↦ reflectX (p i.rev)) ↔ IsCupSeq p := by
  have aux : ∀ q : Fin k → EuclideanSpace ℝ (Fin 2),
      IsCupSeq q → IsCupSeq (fun i ↦ reflectX (q i.rev)) := by
    intro q hq
    refine ⟨fun i j hij ↦ ?_, fun i hi ↦ ?_⟩
    · simp only [reflectX_apply_zero, neg_lt_neg_iff]
      exact hq.1 j.rev i.rev (Fin.rev_lt_rev.mpr hij)
    · let j : ℕ := k - 1 - (i + 2)
      have h0 : (⟨i, by omega⟩ : Fin k).rev = ⟨j + 2, by omega⟩ :=
        Fin.ext (by simp [Fin.val_rev, j]; omega)
      have h1 : (⟨i + 1, by omega⟩ : Fin k).rev = ⟨j + 1, by omega⟩ :=
        Fin.ext (by simp [Fin.val_rev, j]; omega)
      have h2 : (⟨i + 2, hi⟩ : Fin k).rev = ⟨j, by omega⟩ :=
        Fin.ext (by simp [Fin.val_rev, j]; omega)
      have hsl : ∀ a b : EuclideanSpace ℝ (Fin 2), slope (reflectX a) (reflectX b) = -slope a b :=
        fun a b ↦ by
          simp only [slope_eq, reflectX_apply_zero, reflectX_apply_one]
          rw [show -b 0 - -a 0 = -(b 0 - a 0) by ring, div_neg]
      rw [hsl, hsl, h0, h1, h2, slope_comm (q ⟨j + 2, by omega⟩) (q ⟨j + 1, by omega⟩),
        slope_comm (q ⟨j + 1, by omega⟩) (q ⟨j, by omega⟩), neg_lt_neg_iff]
      exact hq.2 j (by dsimp [j]; omega)
  refine ⟨fun h ↦ ?_, aux p⟩
  have h' := aux _ h
  have heq : (fun i : Fin k ↦ reflectX (reflectX (p i.rev.rev))) = p := by
    ext i j; simp
  rwa [heq] at h'

/-- Appending a point `y` to a cup sequence `p : Fin (k + 2) → ℝ²` yields a `(k + 3)`-cup
provided `(p (Fin.last _)) 0 < y 0` and the last slope increases. -/
private lemma isCupSeq_snoc {k : ℕ} {p : Fin (k + 2) → EuclideanSpace ℝ (Fin 2)}
    (hp : IsCupSeq p) {y : EuclideanSpace ℝ (Fin 2)}
    (hx : (p (Fin.last (k + 1))) 0 < y 0)
    (hsl : slope (p ⟨k, by omega⟩) (p (Fin.last (k + 1))) <
      slope (p (Fin.last (k + 1))) y) :
    IsCupSeq (Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin 2)) p y) := by
  have hcast : ∀ (i : Fin (k + 3)) (hi : i.1 < k + 2),
      Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin 2)) p y i = p ⟨i.1, hi⟩ := by
    intro i hi
    have hEq : i = (⟨i.1, hi⟩ : Fin (k + 2)).castSucc := Fin.ext rfl
    conv_lhs => rw [hEq]
    rw [Fin.snoc_castSucc]
  have hlast : Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin 2)) p y (Fin.last (k + 2)) = y :=
    Fin.snoc_last _ _
  refine ⟨fun i j hij ↦ ?_, fun i hi ↦ ?_⟩
  · by_cases hj : j.1 < k + 2
    · rw [hcast i (by omega), hcast j hj]
      exact hp.1 ⟨i.1, by omega⟩ ⟨j.1, hj⟩ hij
    · have hj_eq : j = Fin.last (k + 2) := Fin.ext (by simp [Fin.val_last]; omega)
      rw [hj_eq, hlast, hcast i (by omega)]
      by_cases hi_last : i.1 = k + 1
      · have hi_eq : (⟨i.1, by omega⟩ : Fin (k + 2)) = Fin.last (k + 1) :=
          Fin.ext (by simp [Fin.val_last, hi_last])
        rw [hi_eq]; exact hx
      · exact (hp.1 ⟨i.1, by omega⟩ (Fin.last (k + 1)) (by simp [Fin.lt_def]; omega)).trans hx
  · by_cases hi2 : i + 2 < k + 2
    · rw [hcast ⟨i, by omega⟩ (by dsimp only; omega),
        hcast ⟨i + 1, by omega⟩ (by dsimp only; omega), hcast ⟨i + 2, hi⟩ hi2]
      exact hp.2 i hi2
    · have hik : i = k := by omega
      have h0 : (⟨i, by omega⟩ : Fin (k + 3)) = ⟨k, by omega⟩ := Fin.ext hik
      have h1 : (⟨i + 1, by omega⟩ : Fin (k + 3)) = ⟨k + 1, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      have h2 : (⟨i + 2, hi⟩ : Fin (k + 3)) = Fin.last (k + 2) :=
        Fin.ext (by simp [Fin.val_last]; omega)
      rw [h0, h1, h2, hcast ⟨k, by omega⟩ (by dsimp only; omega),
        hcast ⟨k + 1, by omega⟩ (by dsimp only; omega), hlast]
      exact hsl

/-- Prepending a point `x` to a cap sequence `q : Fin (l + 2) → ℝ²` yields an `(l + 3)`-cap
provided `x 0 < (q 0) 0` and the first slope decreases. -/
private lemma isCapSeq_cons {l : ℕ} {q : Fin (l + 2) → EuclideanSpace ℝ (Fin 2)}
    (hq : IsCapSeq q) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x 0 < (q 0) 0)
    (hsl : slope (q 0) (q 1) < slope x (q 0)) :
    IsCapSeq (Fin.cons (α := fun _ ↦ EuclideanSpace ℝ (Fin 2)) x q) := by
  have hsucc : ∀ (i : Fin (l + 3)) (hi : 0 < i.1),
      Fin.cons (α := fun _ ↦ EuclideanSpace ℝ (Fin 2)) x q i = q ⟨i.1 - 1, by omega⟩ := by
    intro i hi
    have hEq : i = (⟨i.1 - 1, by omega⟩ : Fin (l + 2)).succ := Fin.ext (by simp; omega)
    conv_lhs => rw [hEq]
    rw [Fin.cons_succ]
  refine ⟨fun i j hij ↦ ?_, fun i hi ↦ ?_⟩
  · by_cases hi0 : i.1 = 0
    · have hi_eq : i = 0 := Fin.ext hi0
      rw [hi_eq, Fin.cons_zero, hsucc j (by omega)]
      by_cases hj1 : j.1 = 1
      · have hj_eq : (⟨j.1 - 1, by omega⟩ : Fin (l + 2)) = 0 := Fin.ext (by simp; omega)
        rw [hj_eq]; exact hx
      · exact hx.trans (hq.1 0 ⟨j.1 - 1, by omega⟩ (by simp [Fin.lt_def]; omega))
    · rw [hsucc i (by omega), hsucc j (by omega)]
      exact hq.1 ⟨i.1 - 1, by omega⟩ ⟨j.1 - 1, by omega⟩ (by simp [Fin.lt_def]; omega)
  · by_cases hi0 : i = 0
    · have h0 : (⟨i, by omega⟩ : Fin (l + 3)) = 0 := Fin.ext hi0
      have h1 : (⟨i + 1, by omega⟩ : Fin (l + 3)) = (0 : Fin (l + 2)).succ :=
        Fin.ext (by simp [hi0])
      have h2 : (⟨i + 2, hi⟩ : Fin (l + 3)) = (1 : Fin (l + 2)).succ :=
        Fin.ext (by simp [hi0, Nat.mod_eq_of_lt (show 2 < l + 3 by omega)])
      rw [h0, h1, h2, Fin.cons_zero, Fin.cons_succ, Fin.cons_succ]
      exact hsl
    · have hi_pos : 0 < i := Nat.pos_of_ne_zero hi0
      rw [hsucc ⟨i, by omega⟩ hi_pos, hsucc ⟨i + 1, by omega⟩ (by dsimp only; omega),
        hsucc ⟨i + 2, hi⟩ (by dsimp only; omega)]
      have hspec := hq.2 (i - 1) (by omega)
      have e1 : (⟨i + 1 - 1, by omega⟩ : Fin (l + 2)) = ⟨i - 1 + 1, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      have e2 : (⟨i + 2 - 1, by omega⟩ : Fin (l + 2)) = ⟨i - 1 + 2, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rwa [e1, e2]

/-- **Erdős–Szekeres Cups–Caps Theorem (1935)** (`main.tex:170-172`):
Every planar point set `P` in general position with distinct `x`-coordinates and cardinality at
least `((k + l - 4).choose (k - 2)) + 1` (`2 ≤ k`, `2 ≤ l`) contains a `k`-cup or an `l`-cap. -/
theorem erdos_szekeres_cup_cap :
    ∀ (s k l : ℕ), 2 ≤ k → 2 ≤ l → k + l = s →
      ∀ P : Finset (EuclideanSpace ℝ (Fin 2)),
        InGeneralPosition P → DistinctX P →
        (k + l - 4).choose (k - 2) + 1 ≤ P.card →
        (∃ p : Fin k → EuclideanSpace ℝ (Fin 2),
          Set.range p ⊆ (P : Set (EuclideanSpace ℝ (Fin 2))) ∧ IsCupSeq p) ∨
        (∃ q : Fin l → EuclideanSpace ℝ (Fin 2),
          Set.range q ⊆ (P : Set (EuclideanSpace ℝ (Fin 2))) ∧ IsCapSeq q) := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro k l hk hl hkl P hgen hdx hcard
    classical
    rcases eq_or_lt_of_le hk with rfl | hk3
    · have h2 : 2 ≤ P.card := by
        have hch : (2 + l - 4).choose (2 - 2) = 1 := Nat.choose_zero_right _
        omega
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < P.card)
      have hne := hdx.ne_x ha hb hab
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · refine Or.inl ⟨![a, b], ?_, ?_, fun i hi ↦ by omega⟩
        · rintro _ ⟨i, rfl⟩; fin_cases i <;> [exact ha; exact hb]
        · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
      · refine Or.inl ⟨![b, a], ?_, ?_, fun i hi ↦ by omega⟩
        · rintro _ ⟨i, rfl⟩; fin_cases i <;> [exact hb; exact ha]
        · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
    · rcases eq_or_lt_of_le hl with rfl | hl3
      · have h2 : 2 ≤ P.card := by
          have hch : (k + 2 - 4).choose (k - 2) = 1 := by
            rw [show k + 2 - 4 = k - 2 by omega, Nat.choose_self]
          omega
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < P.card)
        have hne := hdx.ne_x ha hb hab
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · refine Or.inr ⟨![a, b], ?_, ?_, fun i hi ↦ by omega⟩
          · rintro _ ⟨i, rfl⟩; fin_cases i <;> [exact ha; exact hb]
          · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
        · refine Or.inr ⟨![b, a], ?_, ?_, fun i hi ↦ by omega⟩
          · rintro _ ⟨i, rfl⟩; fin_cases i <;> [exact hb; exact ha]
          · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
      · -- Inductive step: `3 ≤ k` and `3 ≤ l`.
        obtain ⟨k', rfl⟩ : ∃ k', k = k' + 3 := ⟨k - 3, by omega⟩
        obtain ⟨l', rfl⟩ : ∃ l', l = l' + 3 := ⟨l - 3, by omega⟩
        let A : Finset (EuclideanSpace ℝ (Fin 2)) :=
          P.filter (fun x ↦ ∃ p : Fin (k' + 2) → EuclideanSpace ℝ (Fin 2),
            Set.range p ⊆ (P : Set _) ∧ IsCupSeq p ∧ p (Fin.last (k' + 1)) = x)
        let B : Finset (EuclideanSpace ℝ (Fin 2)) := P \ A
        have hAB_card : A.card + B.card = P.card := by
          rw [add_comm]
          exact Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ P)
        have hchoose : (k' + 3 + (l' + 3) - 4).choose (k' + 3 - 2) =
            (k' + 2 + (l' + 3) - 4).choose (k' + 2 - 2) +
              (k' + 3 + (l' + 2) - 4).choose (k' + 3 - 2) := by
          have ha : k' + 3 + (l' + 3) - 4 = (k' + l' + 1) + 1 := by omega
          have hb : k' + 3 - 2 = k' + 1 := by omega
          have hc : k' + 2 + (l' + 3) - 4 = k' + l' + 1 := by omega
          have hd : k' + 2 - 2 = k' := by omega
          have he : k' + 3 + (l' + 2) - 4 = k' + l' + 1 := by omega
          rw [ha, hb, Nat.choose_succ_succ, hc, hd, he]
        by_cases hB : (k' + 2 + (l' + 3) - 4).choose (k' + 2 - 2) + 1 ≤ B.card
        · rcases ih (k' + 2 + (l' + 3)) (by omega) (k' + 2) (l' + 3) (by omega) (by omega) rfl B
            (hgen.subset Finset.sdiff_subset) (hdx.subset Finset.sdiff_subset) hB with
            ⟨p, hpB, hpcup⟩ | ⟨q, hqB, hqcap⟩
          · exfalso
            have hlastB : p (Fin.last (k' + 1)) ∈ B :=
              Finset.mem_coe.mp (hpB (Set.mem_range_self _))
            have hlastA : p (Fin.last (k' + 1)) ∈ A :=
              Finset.mem_filter.mpr ⟨Finset.sdiff_subset hlastB, p,
                hpB.trans (Finset.coe_subset.mpr Finset.sdiff_subset), hpcup, rfl⟩
            exact (Finset.mem_sdiff.mp hlastB).2 hlastA
          · exact Or.inr ⟨q, hqB.trans (Finset.coe_subset.mpr Finset.sdiff_subset), hqcap⟩
        · have hA : (k' + 3 + (l' + 2) - 4).choose (k' + 3 - 2) + 1 ≤ A.card := by omega
          rcases ih (k' + 3 + (l' + 2)) (by omega) (k' + 3) (l' + 2) (by omega) (by omega) rfl A
            (hgen.subset (Finset.filter_subset _ P)) (hdx.subset (Finset.filter_subset _ P)) hA with
            ⟨p, hpA, hpcup⟩ | ⟨q, hqA, hqcap⟩
          · exact Or.inl ⟨p, hpA.trans (Finset.coe_subset.mpr (Finset.filter_subset _ P)), hpcup⟩
          · have hq0A : q 0 ∈ A := Finset.mem_coe.mp (hqA (Set.mem_range_self 0))
            obtain ⟨p, hpP, hpcup, hpend⟩ := (Finset.mem_filter.mp hq0A).2
            let x := p ⟨k', by omega⟩
            let y := q 0
            let z := q 1
            have hx_lt_y : x 0 < y 0 := by
              dsimp only [x, y]
              rw [← hpend]
              exact hpcup.1 ⟨k', by omega⟩ (Fin.last (k' + 1)) (by simp [Fin.lt_def])
            have hy_lt_z : y 0 < z 0 := hqcap.1 0 1 (Fin.mk_lt_mk.mpr Nat.zero_lt_one)
            have hxP : x ∈ P := Finset.mem_coe.mp (hpP (Set.mem_range_self _))
            have hyP : y ∈ P := Finset.filter_subset _ P hq0A
            have hzP : z ∈ P := Finset.filter_subset _ P
              (Finset.mem_coe.mp (hqA (Set.mem_range_self 1)))
            have hne_slope : slope x y ≠ slope y z := by
              intro hEq
              have hor : orient2 x y z = 0 := by
                rw [orient2_eq_mul_slope_sub hx_lt_y.ne hy_lt_z.ne, hEq, sub_self, mul_zero]
              exact hgen.not_collinear hxP hyP hzP
                (fun h ↦ hx_lt_y.ne (congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) h))
                (fun h ↦ (hx_lt_y.trans hy_lt_z).ne
                  (congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) h))
                (fun h ↦ hy_lt_z.ne (congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) h))
                ((collinear_triple_iff_orient2_eq_zero x y z).mpr hor)
            rcases lt_or_gt_of_ne hne_slope with hlt | hgt
            · refine Or.inl ⟨Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin 2)) p z, ?_,
                isCupSeq_snoc hpcup (hpend.symm ▸ hy_lt_z) (by rwa [hpend])⟩
              rintro _ ⟨i, rfl⟩
              refine Fin.lastCases ?_ (fun j ↦ ?_) i
              · simpa using hzP
              · simpa using hpP (Set.mem_range_self j)
            · refine Or.inr ⟨Fin.cons (α := fun _ ↦ EuclideanSpace ℝ (Fin 2)) x q, ?_,
                isCapSeq_cons hqcap hx_lt_y hgt⟩
              rintro _ ⟨i, rfl⟩
              refine Fin.cases ?_ (fun j ↦ ?_) i
              · simpa using hxP
              · simpa using Finset.filter_subset _ P
                  (Finset.mem_coe.mp (hqA (Set.mem_range_self j)))

/-- Specialization of `erdos_szekeres_cup_cap` for `k = l = 5` (`main.tex:206`): every set of at
least `21` points in general position with distinct `x`-coordinates contains a `5`-cup or a
`5`-cap. -/
theorem exists_five_cup_or_cap_of_card_ge {P : Finset (EuclideanSpace ℝ (Fin 2))}
    (hgen : InGeneralPosition P) (hdx : DistinctX P) (hcard : 21 ≤ P.card) :
    (∃ p : Fin 5 → EuclideanSpace ℝ (Fin 2),
      Set.range p ⊆ (P : Set (EuclideanSpace ℝ (Fin 2))) ∧ IsCupSeq p) ∨
    (∃ q : Fin 5 → EuclideanSpace ℝ (Fin 2),
      Set.range q ⊆ (P : Set (EuclideanSpace ℝ (Fin 2))) ∧ IsCapSeq q) :=
  erdos_szekeres_cup_cap 10 5 5 (by omega) (by omega) rfl P hgen hdx (by
    have hch : (5 + 5 - 4).choose (5 - 2) = 20 := by decide
    omega)

end CupsAndCaps

end Papers.arxiv_2303_04350
