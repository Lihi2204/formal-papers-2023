module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shira Zerbib, "Bounds on piercing and
   line-piercing numbers in families of convex sets in the plane", arXiv:2303.16240,
   https://arxiv.org/abs/2303.16240, DOI: https://doi.org/10.1016/j.disc.2023.113787. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2303_16240/README.md.
-/

public import Papers.arxiv_2303_16240.LinePiercing

import Mathlib.Topology.Order.IntermediateValue

/-!
# Regular `(2p + 1)`-Gon Edge Families and Exact Tightness of Planar Line Piercing

This module constructs the inscribed regular `(2p + 1)`-gon edge family `regularOddGonEdges p`
(and its `ConvexBody` counterpart `regularOddGonConvexBodies p`) in `EuclideanSpace ℝ (Fin 2)`
from Shira Zerbib's paper *Bounds on piercing and line-piercing numbers in families of convex sets
in the plane* (`arXiv:2303.16240`), proving that it has cardinality `2 * p + 1`, satisfies the
`(p + 1, 2)` property, meets every affine line in at most `4` edges, achieves exact line-piercing
number `p / 2 + 1` for all `1 ≤ p`, and furnishes an intended-domain colorful witness and `k = 2`
sharpness example, all under standard Lean axioms.

## Main declarations

- **Unit-circle injectivity and regular polygon vertices**:
  `Papers.arxiv_2303_16240.injOn_unitCircleMap_Ico`,
  `Papers.arxiv_2303_16240.regularPolygonVertex`,
  `Papers.arxiv_2303_16240.norm_regularPolygonVertex`,
  `Papers.arxiv_2303_16240.regularPolygonVertex_add_period`,
  `Papers.arxiv_2303_16240.regularPolygonVertex_mod`,
  `Papers.arxiv_2303_16240.regularPolygonVertex_injOn_range`,
  `Papers.arxiv_2303_16240.regularPolygonVertex_ne_succ`.
- **Regular `(2p + 1)`-gon edge family, `ConvexBody` family, and exact tightness**:
  `Papers.arxiv_2303_16240.regularOddGonEdges`,
  `Papers.arxiv_2303_16240.mem_regularOddGonEdges_iff`,
  `Papers.arxiv_2303_16240.card_regularOddGonEdges`,
  `Papers.arxiv_2303_16240.hasPQProperty_regularOddGonEdges`,
  `Papers.arxiv_2303_16240.card_le_four_of_subset_regularOddGonEdges_inter_line`,
  `Papers.arxiv_2303_16240.div_two_add_one_le_of_isPiercedByLines_regularOddGonEdges`,
  `Papers.arxiv_2303_16240.not_isPiercedByLines_regularOddGonEdges_div_two`,
  `Papers.arxiv_2303_16240.linePiercingNumber_regularOddGonEdges`,
  `Papers.arxiv_2303_16240.regularOddGonConvexBodies`,
  `Papers.arxiv_2303_16240.map_coe_regularOddGonConvexBodies`,
  `Papers.arxiv_2303_16240.linePiercingNumber_regularOddGonConvexBodies`,
  `Papers.arxiv_2303_16240.colorful_regularOddGonEdges_witness`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2303.16240`, lines 234–240):

- Tightness construction for `\label{main2}` (line 234):
  `regularPolygonVertex`, `regularOddGonEdges`, `card_regularOddGonEdges`,
  `hasPQProperty_regularOddGonEdges`, `card_le_four_of_subset_regularOddGonEdges_inter_line`,
  `div_two_add_one_le_of_isPiercedByLines_regularOddGonEdges`,
  `not_isPiercedByLines_regularOddGonEdges_div_two`, `linePiercingNumber_regularOddGonEdges`,
  `regularOddGonConvexBodies`, `linePiercingNumber_regularOddGonConvexBodies`.
- Colorful witness and `k = 2` sharpness for `\label{main3}` (lines 238–240):
  `colorful_regularOddGonEdges_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_16240

open SetFamily
open scoped Affine

/-! ### 1. Unit-circle injectivity and regular polygon vertices -/

section RegularPolygonVertices

/-- The period-1 parametrization `unitCircleMap` is injective on `Set.Ico (0 : ℝ) 1`. -/
theorem injOn_unitCircleMap_Ico : Set.InjOn unitCircleMap (Set.Ico (0 : ℝ) 1) := by
  have haux : ∀ {s t : ℝ}, 0 ≤ s → s ≤ t → t < 1 →
      unitCircleMap s = unitCircleMap t → s = t := by
    intro s t hs hst ht1 heq
    have hinner : inner ℝ (unitCircleMap s) (unitCircleMap t) = 1 := by
      rw [← heq, inner_unitCircleMap_self]
    rw [PiLp.inner_apply, Fin.sum_univ_two] at hinner
    simp only [RCLike.inner_apply, conj_trivial, unitCircleMap_ofLp_zero,
      unitCircleMap_ofLp_one] at hinner
    have hcos : Real.cos (2 * Real.pi * (t - s)) = 1 := by
      rw [show 2 * Real.pi * (t - s) = 2 * Real.pi * t - 2 * Real.pi * s by ring, Real.cos_sub]
      linarith
    have hsin_sq : 2 * Real.sin (Real.pi * (t - s)) ^ 2 = 0 := by
      have h2 := Real.cos_two_mul (Real.pi * (t - s))
      have hsc := Real.sin_sq_add_cos_sq (Real.pi * (t - s))
      rw [show 2 * (Real.pi * (t - s)) = 2 * Real.pi * (t - s) by ring] at h2; linarith
    by_contra hne
    have hpos : 0 < Real.sin (Real.pi * (t - s)) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (sub_pos.mpr (lt_of_le_of_ne hst hne)))
        (by nlinarith [Real.pi_pos])
    nlinarith
  intro s hs t ht heq
  rcases le_total s t with hst | hts
  · exact haux hs.1 hst ht.2 heq
  · exact (haux ht.1 hts hs.2 heq.symm).symm

/-- The `i`-th vertex `unitCircleMap (i / N)` of the regular `N`-gon inscribed in the unit circle
of `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def regularPolygonVertex (N i : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  unitCircleMap ((i : ℝ) / (N : ℝ))

/-- Definitional formula for `regularPolygonVertex`. -/
theorem regularPolygonVertex_def (N i : ℕ) :
    regularPolygonVertex N i = unitCircleMap ((i : ℝ) / (N : ℝ)) := by rfl

/-- Every vertex `regularPolygonVertex N i` has Euclidean norm `1`. -/
@[simp, grind =]
theorem norm_regularPolygonVertex (N i : ℕ) : ‖regularPolygonVertex N i‖ = 1 :=
  norm_unitCircleMap _

/-- Periodicity `regularPolygonVertex N (i + N) = regularPolygonVertex N i` when `1 ≤ N`. -/
theorem regularPolygonVertex_add_period {N : ℕ} (hN : 1 ≤ N) (i : ℕ) :
    regularPolygonVertex N (i + N) = regularPolygonVertex N i := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [regularPolygonVertex_def, regularPolygonVertex_def, Nat.cast_add, add_div,
    div_self hN_ne, unitCircleMap_add_one]

/-- Modulo-`N` reduction `regularPolygonVertex N (i % N) = regularPolygonVertex N i` when
`1 ≤ N`. -/
theorem regularPolygonVertex_mod {N : ℕ} (hN : 1 ≤ N) (i : ℕ) :
    regularPolygonVertex N (i % N) = regularPolygonVertex N i := by
  have hdiv : i % N + N * (i / N) = i := Nat.mod_add_div i N
  conv_rhs => rw [← hdiv]
  generalize i / N = q
  induction q with
  | zero => simp
  | succ q ih => rw [Nat.mul_succ, ← add_assoc, regularPolygonVertex_add_period hN, ih]

/-- For `1 ≤ N`, the first `N` vertices `regularPolygonVertex N i` (`i < N`) are pairwise
distinct. -/
theorem regularPolygonVertex_injOn_range {N : ℕ} (hN : 1 ≤ N) :
    Set.InjOn (regularPolygonVertex N) (Finset.range N) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  intro i hi j hj heq
  rw [Finset.mem_coe, Finset.mem_range] at hi hj
  have hi_mem : (i : ℝ) / (N : ℝ) ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨div_nonneg (Nat.cast_nonneg i) hN_pos.le, (div_lt_one hN_pos).mpr (Nat.cast_lt.mpr hi)⟩
  have hj_mem : (j : ℝ) / (N : ℝ) ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨div_nonneg (Nat.cast_nonneg j) hN_pos.le, (div_lt_one hN_pos).mpr (Nat.cast_lt.mpr hj)⟩
  exact Nat.cast_injective
    ((div_left_inj₀ hN_pos.ne').mp (injOn_unitCircleMap_Ico hi_mem hj_mem heq))

private lemma mod_ne_succ_mod {N : ℕ} (hN : 2 ≤ N) (i : ℕ) : i % N ≠ (i + 1) % N := by
  have hlt : i % N < N := Nat.mod_lt i (by omega)
  rw [show (i + 1) % N = (i % N + 1) % N by rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < N)]]
  by_cases h1 : i % N + 1 < N
  · rw [Nat.mod_eq_of_lt h1]; omega
  · rw [show i % N + 1 = N by omega, Nat.mod_self]; omega

/-- When `3 ≤ N`, consecutive vertices `regularPolygonVertex N i` and
`regularPolygonVertex N (i + 1)` are distinct. -/
theorem regularPolygonVertex_ne_succ {N : ℕ} (hN : 3 ≤ N) (i : ℕ) :
    regularPolygonVertex N i ≠ regularPolygonVertex N (i + 1) := by
  have hN1 : 1 ≤ N := by omega
  rw [← regularPolygonVertex_mod hN1 i, ← regularPolygonVertex_mod hN1 (i + 1)]
  exact fun heq ↦ mod_ne_succ_mod (by omega) i (regularPolygonVertex_injOn_range hN1
    (Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.mod_lt i hN1)))
    (Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.mod_lt (i + 1) hN1))) heq)

private lemma mem_pair_of_mem_segment_of_norm_eq_one {u v z : EuclideanSpace ℝ (Fin 2)}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : u ≠ v)
    (hz_seg : z ∈ segment ℝ u v) (hz_norm : ‖z‖ = 1) : z = u ∨ z = v := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz_seg
  have hnorm_sq : ‖a • u + b • v‖ ^ 2 = 1 - a * b * ‖u - v‖ ^ 2 := by
    rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha,
      Real.norm_of_nonneg hb, inner_smul_left, inner_smul_right, conj_trivial, hu, hv]
    calc
      (a * 1) ^ 2 + 2 * (a * (b * inner ℝ u v)) + (b * 1) ^ 2 =
          (a + b) ^ 2 - a * b * (1 ^ 2 - 2 * inner ℝ u v + 1 ^ 2) := by ring
      _ = 1 - a * b * (1 ^ 2 - 2 * inner ℝ u v + 1 ^ 2) := by rw [hab, one_pow]
  rw [hz_norm, one_pow] at hnorm_sq
  have hdiff_ne : ‖u - v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_sub_eq_zero_iff.not.mpr huv)
  have hab_zero : a * b = 0 :=
    (mul_eq_zero.mp (by linarith : a * b * ‖u - v‖ ^ 2 = 0)).resolve_right hdiff_ne
  rcases mul_eq_zero.mp hab_zero with rfl | rfl
  · right; simp [show b = 1 by linarith]
  · left; simp [show a = 1 by linarith]

private lemma injOn_regularPolygonEdge_range {N : ℕ} (hN : 3 ≤ N) :
    Set.InjOn
      (fun i ↦ segment ℝ (regularPolygonVertex N i) (regularPolygonVertex N (i + 1)))
      (Finset.range N) := by
  have hN1 : 1 ≤ N := by omega
  intro i hi j hj heq
  rw [Finset.mem_coe, Finset.mem_range] at hi hj; dsimp only at heq
  have hvi_mem : regularPolygonVertex N i ∈
      segment ℝ (regularPolygonVertex N j) (regularPolygonVertex N (j + 1)) :=
    heq ▸ left_mem_segment ℝ _ _
  have hvi1_mem : regularPolygonVertex N (i + 1) ∈
      segment ℝ (regularPolygonVertex N j) (regularPolygonVertex N (j + 1)) :=
    heq ▸ right_mem_segment ℝ _ _
  rcases mem_pair_of_mem_segment_of_norm_eq_one (norm_regularPolygonVertex N j)
      (norm_regularPolygonVertex N (j + 1)) (regularPolygonVertex_ne_succ hN j)
      hvi_mem (norm_regularPolygonVertex N i) with hij | hij1
  · exact regularPolygonVertex_injOn_range hN1 (Finset.mem_coe.mpr (Finset.mem_range.mpr hi))
      (Finset.mem_coe.mpr (Finset.mem_range.mpr hj)) hij
  · rcases mem_pair_of_mem_segment_of_norm_eq_one (norm_regularPolygonVertex N j)
        (norm_regularPolygonVertex N (j + 1)) (regularPolygonVertex_ne_succ hN j)
        hvi1_mem (norm_regularPolygonVertex N (i + 1)) with hi1j | hi1j1
    · rw [← regularPolygonVertex_mod hN1 (j + 1)] at hij1
      rw [← regularPolygonVertex_mod hN1 (i + 1)] at hi1j
      have h1 : i = (j + 1) % N := regularPolygonVertex_injOn_range hN1
        (Finset.mem_coe.mpr (Finset.mem_range.mpr hi))
        (Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.mod_lt _ hN1))) hij1
      have h2 : (i + 1) % N = j := regularPolygonVertex_injOn_range hN1
        (Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.mod_lt _ hN1)))
        (Finset.mem_coe.mpr (Finset.mem_range.mpr hj)) hi1j
      by_cases hj1 : j + 1 < N
      · rw [Nat.mod_eq_of_lt hj1] at h1; subst h1
        by_cases hj2 : j + 1 + 1 < N
        · rw [Nat.mod_eq_of_lt hj2] at h2; omega
        · rw [show j + 1 + 1 = N by omega, Nat.mod_self] at h2; omega
      · rw [show j + 1 = N by omega, Nat.mod_self] at h1; subst h1
        rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)] at h2; omega
    · exact absurd (hij1.trans hi1j1.symm) (regularPolygonVertex_ne_succ hN i)

end RegularPolygonVertices

/-! ### 2. Edge family of the regular `(2p + 1)`-gon and exact line-piercing tightness -/

section RegularOddGonEdges

/-- The finite family of `2 * p + 1` Euclidean edge segments of the regular `(2p + 1)`-gon
inscribed in the unit circle of `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def regularOddGonEdges (p : ℕ) : Finset (Set (EuclideanSpace ℝ (Fin 2))) := by
  classical
  exact (Finset.range (2 * p + 1)).image fun i ↦
    segment ℝ (regularPolygonVertex (2 * p + 1) i) (regularPolygonVertex (2 * p + 1) (i + 1))

/-- Definitional formula for `regularOddGonEdges`. -/
theorem regularOddGonEdges_def [DecidableEq (Set (EuclideanSpace ℝ (Fin 2)))] (p : ℕ) :
    regularOddGonEdges p =
      (Finset.range (2 * p + 1)).image fun i ↦
        segment ℝ (regularPolygonVertex (2 * p + 1) i)
          (regularPolygonVertex (2 * p + 1) (i + 1)) := by
  rw [regularOddGonEdges]; congr!

/-- Membership in `regularOddGonEdges p` holds iff the set equals one of the `2 * p + 1`
consecutive vertex segments. -/
@[simp, grind =]
theorem mem_regularOddGonEdges_iff {p : ℕ} {S : Set (EuclideanSpace ℝ (Fin 2))} :
    S ∈ regularOddGonEdges p ↔
      ∃ i < 2 * p + 1,
        segment ℝ (regularPolygonVertex (2 * p + 1) i)
          (regularPolygonVertex (2 * p + 1) (i + 1)) = S := by
  classical simp [regularOddGonEdges_def]

/-- Every edge in `regularOddGonEdges p` is nonempty. -/
theorem nonempty_of_mem_regularOddGonEdges {p : ℕ} {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS : S ∈ regularOddGonEdges p) : S.Nonempty := by
  obtain ⟨i, -, rfl⟩ := mem_regularOddGonEdges_iff.mp hS
  exact ⟨regularPolygonVertex (2 * p + 1) i, left_mem_segment ℝ _ _⟩

/-- Every edge in `regularOddGonEdges p` is compact. -/
theorem isCompact_of_mem_regularOddGonEdges {p : ℕ} {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS : S ∈ regularOddGonEdges p) : IsCompact S := by
  obtain ⟨i, -, rfl⟩ := mem_regularOddGonEdges_iff.mp hS
  rw [segment_eq_image]; exact isCompact_Icc.image (by fun_prop)

/-- Every edge in `regularOddGonEdges p` is convex. -/
theorem convex_of_mem_regularOddGonEdges {p : ℕ} {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS : S ∈ regularOddGonEdges p) : Convex ℝ S := by
  obtain ⟨i, -, rfl⟩ := mem_regularOddGonEdges_iff.mp hS; exact convex_segment _ _

/-- For `1 ≤ p`, `regularOddGonEdges p` has exact cardinality `2 * p + 1`. -/
theorem card_regularOddGonEdges {p : ℕ} (hp : 1 ≤ p) :
    (regularOddGonEdges p).card = 2 * p + 1 := by
  classical
  rw [regularOddGonEdges_def,
    Finset.card_image_of_injOn (injOn_regularPolygonEdge_range (by omega)), Finset.card_range]

/-- For `1 ≤ p`, the edge family `regularOddGonEdges p` of the regular `(2p + 1)`-gon satisfies
the `(p + 1, 2)` property. -/
theorem hasPQProperty_regularOddGonEdges {p : ℕ} (hp : 1 ≤ p) :
    HasPQProperty (p + 1) 2 (regularOddGonEdges p) := by
  classical
  rw [hasPQProperty_succ_two_iff_matchingNumber_le, matchingNumber_le_iff]
  intro ℳ hℳ hdisj
  let N : ℕ := 2 * p + 1
  have hN : 3 ≤ N := by omega
  have hN1 : 1 ≤ N := by omega
  let edge : ℕ → Set (EuclideanSpace ℝ (Fin 2)) := fun i ↦
    segment ℝ (regularPolygonVertex N i) (regularPolygonVertex N (i + 1))
  let I : Finset ℕ := (Finset.range N).filter fun i ↦ edge i ∈ ℳ
  have hℳ_sub_img : ℳ ⊆ I.image edge := fun S hS ↦ by
    obtain ⟨i, hi, rfl⟩ := mem_regularOddGonEdges_iff.mp (hℳ hS)
    exact Finset.mem_image_of_mem edge (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hS⟩)
  have hℳ_le_I : ℳ.card ≤ I.card := (Finset.card_le_card hℳ_sub_img).trans Finset.card_image_le
  let V : ℕ → Finset (Fin N) := fun i ↦
    {⟨i % N, Nat.mod_lt i hN1⟩, ⟨(i + 1) % N, Nat.mod_lt (i + 1) hN1⟩}
  have hV_card : ∀ i : ℕ, (V i).card = 2 := fun i ↦
    Finset.card_pair fun heq ↦ mod_ne_succ_mod (by omega) i (congrArg Fin.val heq)
  have hV_mem_edge : ∀ (i : ℕ) (k : Fin N), k ∈ V i → regularPolygonVertex N k.1 ∈ edge i := by
    intro i k hk; rcases Finset.mem_insert.mp hk with rfl | hk1
    · rw [regularPolygonVertex_mod hN1]; exact left_mem_segment ℝ _ _
    · rw [Finset.mem_singleton.mp hk1, regularPolygonVertex_mod hN1]
      exact right_mem_segment ℝ _ _
  have hV_disj : (I : Set ℕ).PairwiseDisjoint V := by
    intro i hi j hj hij; rw [Finset.mem_coe, Finset.mem_filter] at hi hj
    have hedge_ne : edge i ≠ edge j := (injOn_regularPolygonEdge_range hN).ne
      (Finset.mem_coe.mpr hi.1) (Finset.mem_coe.mpr hj.1) hij
    exact Finset.disjoint_left.mpr fun k hki hkj ↦
      Set.disjoint_left.mp (hdisj hi.2 hj.2 hedge_ne) (hV_mem_edge i k hki) (hV_mem_edge j k hkj)
  have h1 : (I.biUnion V).card = 2 * I.card := by
    rw [Finset.card_biUnion hV_disj, Finset.sum_congr rfl fun i _ ↦ hV_card i,
      Finset.sum_const, smul_eq_mul, mul_comm]
  have h2 : (I.biUnion V).card ≤ N := by simpa using (I.biUnion V).card_le_univ
  omega

private lemma exists_unit_ortho_hyperplane_of_isAffineLine
    {ℓ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))} (hℓ : IsAffineLine ℓ) :
    ∃ (u n : EuclideanSpace ℝ (Fin 2)) (c : ℝ), ‖u‖ = 1 ∧ ‖n‖ = 1 ∧
      (∀ w : EuclideanSpace ℝ (Fin 2), w = (inner ℝ u w) • u + (inner ℝ n w) • n) ∧
      (∀ w : EuclideanSpace ℝ (Fin 2), (inner ℝ u w) ^ 2 + (inner ℝ n w) ^ 2 = ‖w‖ ^ 2) ∧
      (∀ z : EuclideanSpace ℝ (Fin 2),
        z ∈ (ℓ : Set (EuclideanSpace ℝ (Fin 2))) ↔ inner ℝ n z = c) := by
  obtain ⟨p₀, v, hv, rfl⟩ := isAffineLine_iff_exists_mk'_span_singleton.mp hℓ
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let u : EuclideanSpace ℝ (Fin 2) := ‖v‖⁻¹ • v
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne']
  have hu_sq : u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2 = 1 := by
    have hsq : ‖u‖ ^ 2 = 1 := by rw [hu_norm, one_pow]
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two] at hsq
    simpa [Real.norm_eq_abs, sq_abs] using hsq
  let n : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-u.ofLp 1, u.ofLp 0]
  have hn_norm : ‖n‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp only [n, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]; linarith
  have hexp : ∀ w : EuclideanSpace ℝ (Fin 2), w = (inner ℝ u w) • u + (inner ℝ n w) • n := by
    intro w; ext k
    rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, PiLp.inner_apply, Fin.sum_univ_two,
      PiLp.inner_apply, Fin.sum_univ_two]
    fin_cases k <;> simp only [n, RCLike.inner_apply, conj_trivial, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    · calc
        w.ofLp 0 = (u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2) * w.ofLp 0 := by rw [hu_sq, one_mul]
        _ = (w.ofLp 0 * u.ofLp 0 + w.ofLp 1 * u.ofLp 1) * u.ofLp 0 +
              (w.ofLp 0 * -u.ofLp 1 + w.ofLp 1 * u.ofLp 0) * -u.ofLp 1 := by ring
    · calc
        w.ofLp 1 = (u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2) * w.ofLp 1 := by rw [hu_sq, one_mul]
        _ = (w.ofLp 0 * u.ofLp 0 + w.ofLp 1 * u.ofLp 1) * u.ofLp 1 +
              (w.ofLp 0 * -u.ofLp 1 + w.ofLp 1 * u.ofLp 0) * u.ofLp 0 := by ring
  have hpyth : ∀ w : EuclideanSpace ℝ (Fin 2),
      (inner ℝ u w) ^ 2 + (inner ℝ n w) ^ 2 = ‖w‖ ^ 2 := by
    intro w; rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, PiLp.inner_apply, Fin.sum_univ_two,
      PiLp.inner_apply, Fin.sum_univ_two]
    simp only [n, RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero,
      Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    calc
      (w.ofLp 0 * u.ofLp 0 + w.ofLp 1 * u.ofLp 1) ^ 2 +
          (w.ofLp 0 * -u.ofLp 1 + w.ofLp 1 * u.ofLp 0) ^ 2 =
        (u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2) * (w.ofLp 0 ^ 2 + w.ofLp 1 ^ 2) := by ring
      _ = w.ofLp 0 ^ 2 + w.ofLp 1 ^ 2 := by rw [hu_sq, one_mul]
  have hnu : inner ℝ n u = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [n, RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hnv : inner ℝ n v = 0 := by
    rw [show v = ‖v‖ • u by dsimp [u]; rw [smul_smul, mul_inv_cancel₀ hv_pos.ne', one_smul],
      inner_smul_right, hnu, mul_zero]
  refine ⟨u, n, inner ℝ n p₀, hu_norm, hn_norm, hexp, hpyth, fun z ↦ ?_⟩
  change z ∈ AffineSubspace.mk' p₀ (ℝ ∙ v) ↔ inner ℝ n z = inner ℝ n p₀
  rw [AffineSubspace.mem_mk', vsub_eq_sub, Submodule.mem_span_singleton]
  refine ⟨fun ⟨t, htv⟩ ↦ ?_, fun heq ↦ ?_⟩
  · rw [sub_eq_iff_eq_add.mp htv.symm, inner_add_right, inner_smul_right, hnv, mul_zero, zero_add]
  · have hsub0 : inner ℝ n (z - p₀) = 0 := by rw [inner_sub_right, heq, sub_self]
    refine ⟨inner ℝ u (z - p₀) * ‖v‖⁻¹, ?_⟩
    calc
      (inner ℝ u (z - p₀) * ‖v‖⁻¹) • v = inner ℝ u (z - p₀) • u := by dsimp [u]; rw [smul_smul]
      _ = inner ℝ u (z - p₀) • u + inner ℝ n (z - p₀) • n := by rw [hsub0, zero_smul, add_zero]
      _ = z - p₀ := (hexp (z - p₀)).symm

private lemma exists_finset_card_le_two_unitSphere_inter_isAffineLine
    {ℓ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))} (hℓ : IsAffineLine ℓ) :
    ∃ Q : Finset (EuclideanSpace ℝ (Fin 2)), Q.card ≤ 2 ∧
      ∀ z : EuclideanSpace ℝ (Fin 2), ‖z‖ = 1 →
        z ∈ (ℓ : Set (EuclideanSpace ℝ (Fin 2))) → z ∈ Q := by
  classical
  obtain ⟨u, n, c, -, -, hexp, hpyth, hmem⟩ := exists_unit_ortho_hyperplane_of_isAffineLine hℓ
  let s : ℝ := Real.sqrt (1 - c ^ 2)
  let q₁ : EuclideanSpace ℝ (Fin 2) := s • u + c • n
  let q₂ : EuclideanSpace ℝ (Fin 2) := (-s) • u + c • n
  refine ⟨{q₁, q₂}, (Finset.card_insert_le _ _).trans (by simp), fun z hz_norm hz_ℓ ↦ ?_⟩
  have hnz : inner ℝ n z = c := (hmem z).mp hz_ℓ
  have huz_sq : (inner ℝ u z) ^ 2 = s ^ 2 := by
    have hp := hpyth z; rw [hnz, hz_norm, one_pow] at hp
    dsimp [s]; rw [Real.sq_sqrt (by nlinarith [sq_nonneg (inner ℝ u z)])]; linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp huz_sq with huz | huz
  · rw [show z = q₁ by conv_lhs => rw [hexp z, huz, hnz]]
    exact Finset.mem_insert_self q₁ {q₂}
  · rw [show z = q₂ by conv_lhs => rw [hexp z, huz, hnz]]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self q₂)

private lemma exists_Ioo_unitCircleMap_mem_line_of_segment_inter
    {ℓ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))} (hℓ : IsAffineLine ℓ)
    {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    (hinter : (segment ℝ (unitCircleMap t₀) (unitCircleMap t₁) ∩
      (ℓ : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty)
    (hnot₀ : unitCircleMap t₀ ∉ (ℓ : Set (EuclideanSpace ℝ (Fin 2))))
    (hnot₁ : unitCircleMap t₁ ∉ (ℓ : Set (EuclideanSpace ℝ (Fin 2)))) :
    ∃ t ∈ Set.Ioo t₀ t₁, unitCircleMap t ∈ (ℓ : Set (EuclideanSpace ℝ (Fin 2))) := by
  obtain ⟨_, n, c, -, -, -, -, hmem⟩ := exists_unit_ortho_hyperplane_of_isAffineLine hℓ
  obtain ⟨z, ⟨a, b, ha, hb, hab, rfl⟩, hz_ℓ⟩ := hinter
  let g : ℝ → ℝ := fun t ↦ inner ℝ n (unitCircleMap t) - c
  have hg_cont : Continuous g :=
    (Continuous.inner continuous_const continuous_unitCircleMap).sub continuous_const
  have hg₀_ne : g t₀ ≠ 0 := fun h0 ↦ hnot₀ ((hmem _).mpr (sub_eq_zero.mp h0))
  have hg₁_ne : g t₁ ≠ 0 := fun h0 ↦ hnot₁ ((hmem _).mpr (sub_eq_zero.mp h0))
  have hcomb : a * g t₀ + b * g t₁ = 0 := by
    have hnz : inner ℝ n (a • unitCircleMap t₀ + b • unitCircleMap t₁) = c := (hmem _).mp hz_ℓ
    rw [inner_add_right, inner_smul_right, inner_smul_right] at hnz
    calc
      a * g t₀ + b * g t₁ =
          (a * inner ℝ n (unitCircleMap t₀) + b * inner ℝ n (unitCircleMap t₁)) -
            (a + b) * c := by dsimp [g]; ring
      _ = 0 := by rw [hnz, hab]; ring
  have hex_Icc : ∃ t ∈ Set.Icc t₀ t₁, g t = 0 := by
    rcases lt_or_gt_of_ne hg₀_ne with hg₀_lt | hg₀_gt
    · have hg₁_gt : 0 < g t₁ := by
        by_contra! hg₁_le
        rcases ha.eq_or_lt with rfl | ha_pos
        · rw [zero_mul, zero_add, show b = 1 by linarith, one_mul] at hcomb; exact hg₁_ne hcomb
        · linarith [mul_neg_of_pos_of_neg ha_pos hg₀_lt, mul_nonpos_of_nonneg_of_nonpos hb hg₁_le]
      exact intermediate_value_Icc ht hg_cont.continuousOn ⟨hg₀_lt.le, hg₁_gt.le⟩
    · have hg₁_lt : g t₁ < 0 := by
        by_contra! hg₁_ge
        rcases ha.eq_or_lt with rfl | ha_pos
        · rw [zero_mul, zero_add, show b = 1 by linarith, one_mul] at hcomb; exact hg₁_ne hcomb
        · linarith [mul_pos ha_pos hg₀_gt, mul_nonneg hb hg₁_ge]
      exact intermediate_value_Icc' ht hg_cont.continuousOn ⟨hg₁_lt.le, hg₀_gt.le⟩
  obtain ⟨t, ht_Icc, hgt⟩ := hex_Icc
  exact ⟨t, ⟨lt_of_le_of_ne ht_Icc.1 (fun h ↦ hg₀_ne (h.symm ▸ hgt)),
    lt_of_le_of_ne ht_Icc.2 (fun h ↦ hg₁_ne (h ▸ hgt))⟩, (hmem _).mpr (sub_eq_zero.mp hgt)⟩

/-- Every affine line `ℓ` in `EuclideanSpace ℝ (Fin 2)` intersects at most `4` edges of the
regular `(2p + 1)`-gon (`1 ≤ p`). -/
theorem card_le_four_of_subset_regularOddGonEdges_inter_line {p : ℕ}
    {ℓ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    {𝒢 : Finset (Set (EuclideanSpace ℝ (Fin 2)))} (hp : 1 ≤ p)
    (hℓ : IsAffineLine ℓ) (h𝒢 : 𝒢 ⊆ regularOddGonEdges p)
    (hhit : ∀ S ∈ 𝒢, (S ∩ (ℓ : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty) :
    𝒢.card ≤ 4 := by
  classical
  let N : ℕ := 2 * p + 1
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  let edge : ℕ → Set (EuclideanSpace ℝ (Fin 2)) := fun i ↦
    segment ℝ (regularPolygonVertex N i) (regularPolygonVertex N (i + 1))
  let H : Finset ℕ := (Finset.range N).filter fun i ↦ edge i ∈ 𝒢
  have h𝒢_sub_img : 𝒢 ⊆ H.image edge := fun S hS ↦ by
    obtain ⟨i, hi, rfl⟩ := mem_regularOddGonEdges_iff.mp (h𝒢 hS)
    exact Finset.mem_image_of_mem edge (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hS⟩)
  have h𝒢_le_H : 𝒢.card ≤ H.card := (Finset.card_le_card h𝒢_sub_img).trans Finset.card_image_le
  obtain ⟨Q, hQ_card, hQ_mem⟩ := exists_finset_card_le_two_unitSphere_inter_isAffineLine hℓ
  have hinterior : ∀ i : H,
      regularPolygonVertex N i.1 ∉ (ℓ : Set (EuclideanSpace ℝ (Fin 2))) →
      regularPolygonVertex N (i.1 + 1) ∉ (ℓ : Set (EuclideanSpace ℝ (Fin 2))) →
      ∃ t ∈ Set.Ioo ((i.1 : ℝ) / (N : ℝ)) (((i.1 + 1 : ℕ) : ℝ) / (N : ℝ)),
        unitCircleMap t ∈ (ℓ : Set (EuclideanSpace ℝ (Fin 2))) := fun i hnot₀ hnot₁ ↦
    exists_Ioo_unitCircleMap_mem_line_of_segment_inter hℓ
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ i.1)) hN_pos.le)
      (hhit _ (Finset.mem_filter.mp i.2).2) hnot₀ hnot₁
  let φ : H → Q × Bool := fun i ↦
    if h0 : regularPolygonVertex N i.1 ∈ (ℓ : Set (EuclideanSpace ℝ (Fin 2))) then
      (⟨regularPolygonVertex N i.1, hQ_mem _ (norm_regularPolygonVertex N i.1) h0⟩, false)
    else if h1 : regularPolygonVertex N (i.1 + 1) ∈ (ℓ : Set (EuclideanSpace ℝ (Fin 2))) then
      (⟨regularPolygonVertex N (i.1 + 1),
        hQ_mem _ (norm_regularPolygonVertex N (i.1 + 1)) h1⟩, true)
    else
      let hex := hinterior i h0 h1
      (⟨unitCircleMap hex.choose, hQ_mem _ (norm_unitCircleMap _) hex.choose_spec.2⟩, false)
  have ht_Ico : ∀ (i : H) (h0 : regularPolygonVertex N i.1 ∉ (ℓ : Set _))
      (h1 : regularPolygonVertex N (i.1 + 1) ∉ (ℓ : Set _)),
      (hinterior i h0 h1).choose ∈ Set.Ico (0 : ℝ) 1 := by
    intro i h0 h1
    have hi_lt : i.1 < N := Finset.mem_range.mp (Finset.mem_filter.mp i.2).1
    have hIoo := (hinterior i h0 h1).choose_spec.1
    exact ⟨(lt_of_le_of_lt (div_nonneg (Nat.cast_nonneg i.1) hN_pos.le) hIoo.1).le,
      lt_of_lt_of_le hIoo.2 ((div_le_one hN_pos).mpr (Nat.cast_le.mpr hi_lt))⟩
  have hnot_vertex : ∀ (i : H) (h0 : regularPolygonVertex N i.1 ∉ (ℓ : Set _))
      (h1 : regularPolygonVertex N (i.1 + 1) ∉ (ℓ : Set _)) (k : ℕ),
      k < N → unitCircleMap (hinterior i h0 h1).choose ≠ regularPolygonVertex N k := by
    intro i h0 h1 k hk heq
    have hk_Ico : (k : ℝ) / (N : ℝ) ∈ Set.Ico (0 : ℝ) 1 :=
      ⟨div_nonneg (Nat.cast_nonneg k) hN_pos.le, (div_lt_one hN_pos).mpr (Nat.cast_lt.mpr hk)⟩
    have ht_eq := injOn_unitCircleMap_Ico (ht_Ico i h0 h1) hk_Ico heq
    obtain ⟨h1_lt, h2_lt⟩ := (hinterior i h0 h1).choose_spec.1
    rw [ht_eq, div_lt_div_iff_of_pos_right hN_pos] at h1_lt h2_lt
    have := Nat.cast_lt.mp h1_lt; have := Nat.cast_lt.mp h2_lt; omega
  have hφ_inj : Function.Injective φ := by
    intro i j heq
    have hi_lt : i.1 < N := Finset.mem_range.mp (Finset.mem_filter.mp i.2).1
    have hj_lt : j.1 < N := Finset.mem_range.mp (Finset.mem_filter.mp j.2).1
    dsimp only [φ] at heq
    split_ifs at heq with hi0 hj0 hj1 hi1 hj0' hj1' hj0'' hj1''
    · exact Subtype.ext (regularPolygonVertex_injOn_range hN1
        (Finset.mem_coe.mpr (Finset.mem_range.mpr hi_lt))
        (Finset.mem_coe.mpr (Finset.mem_range.mpr hj_lt))
        (congrArg (fun p : Q × Bool ↦ p.1.1) heq))
    · exact False.elim (Bool.false_ne_true (congrArg Prod.snd heq))
    · exact absurd (congrArg (fun p : Q × Bool ↦ p.1.1) heq).symm
        (hnot_vertex j hj0 hj1 i.1 hi_lt)
    · exact False.elim (Bool.false_ne_true (congrArg Prod.snd heq).symm)
    · have hv := congrArg (fun p : Q × Bool ↦ p.1.1) heq; dsimp only at hv
      rw [← regularPolygonVertex_mod hN1 (i.1 + 1),
        ← regularPolygonVertex_mod hN1 (j.1 + 1)] at hv
      have hmod := regularPolygonVertex_injOn_range hN1
        (Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.mod_lt _ hN1)))
        (Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.mod_lt _ hN1))) hv
      apply Subtype.ext
      by_cases hi1_lt : i.1 + 1 < N <;> by_cases hj1_lt : j.1 + 1 < N
      · rw [Nat.mod_eq_of_lt hi1_lt, Nat.mod_eq_of_lt hj1_lt] at hmod; omega
      · rw [Nat.mod_eq_of_lt hi1_lt, show j.1 + 1 = N by omega, Nat.mod_self] at hmod; omega
      · rw [show i.1 + 1 = N by omega, Nat.mod_self, Nat.mod_eq_of_lt hj1_lt] at hmod; omega
      · omega
    · exact False.elim (Bool.false_ne_true (congrArg Prod.snd heq).symm)
    · exact absurd (congrArg (fun p : Q × Bool ↦ p.1.1) heq) (hnot_vertex i hi0 hi1 j.1 hj_lt)
    · exact False.elim (Bool.false_ne_true (congrArg Prod.snd heq))
    · have ht_eq := injOn_unitCircleMap_Ico (ht_Ico i hi0 hi1) (ht_Ico j hj0'' hj1'')
        (congrArg (fun p : Q × Bool ↦ p.1.1) heq)
      have hIoo_i := (hinterior i hi0 hi1).choose_spec.1
      have hIoo_j := (hinterior j hj0'' hj1'').choose_spec.1
      have hij1 : (i.1 : ℝ) / (N : ℝ) < ((j.1 + 1 : ℕ) : ℝ) / (N : ℝ) := by
        linarith [hIoo_i.1, hIoo_j.2]
      have hji1 : (j.1 : ℝ) / (N : ℝ) < ((i.1 + 1 : ℕ) : ℝ) / (N : ℝ) := by
        linarith [hIoo_j.1, hIoo_i.2]
      rw [div_lt_div_iff_of_pos_right hN_pos] at hij1 hji1
      have := Nat.cast_lt.mp hij1; have := Nat.cast_lt.mp hji1; exact Subtype.ext (by omega)
  have hcard := Fintype.card_le_of_injective φ hφ_inj
  simp only [Fintype.card_coe, Fintype.card_prod, Fintype.card_bool] at hcard; omega

/-- Any `m`-line piercing of `regularOddGonEdges p` (`1 ≤ p`) satisfies `p / 2 + 1 ≤ m`. -/
theorem div_two_add_one_le_of_isPiercedByLines_regularOddGonEdges {p m : ℕ} (hp : 1 ≤ p)
    (hm : IsPiercedByLines (regularOddGonEdges p) m) :
    p / 2 + 1 ≤ m := by
  classical
  obtain ⟨ℒ, hcard, hlines, hhit⟩ := isPiercedByLines_iff.mp hm
  let hitEdges : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) →
      Finset (Set (EuclideanSpace ℝ (Fin 2))) :=
    fun ℓ ↦ (regularOddGonEdges p).filter fun S ↦
      (S ∩ (ℓ : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty
  have hsub : regularOddGonEdges p ⊆ ℒ.biUnion hitEdges := fun S hS ↦ by
    obtain ⟨z, hzS, hzU⟩ := hhit S hS
    obtain ⟨ℓ, hℓ, hzℓ⟩ := Set.mem_iUnion₂.mp hzU
    exact Finset.mem_biUnion.mpr ⟨ℓ, hℓ, Finset.mem_filter.mpr ⟨hS, ⟨z, hzS, hzℓ⟩⟩⟩
  have hcard_le : 2 * p + 1 ≤ 4 * m := calc
    2 * p + 1 = (regularOddGonEdges p).card := (card_regularOddGonEdges hp).symm
    _ ≤ (ℒ.biUnion hitEdges).card := Finset.card_le_card hsub
    _ ≤ ∑ ℓ ∈ ℒ, (hitEdges ℓ).card := Finset.card_biUnion_le
    _ ≤ ∑ _ℓ ∈ ℒ, 4 := Finset.sum_le_sum fun ℓ hℓ ↦
        card_le_four_of_subset_regularOddGonEdges_inter_line hp (hlines ℓ hℓ)
          (Finset.filter_subset _ _) fun S hS ↦ (Finset.mem_filter.mp hS).2
    _ = 4 * m := by rw [Finset.sum_const, smul_eq_mul, hcard, mul_comm]
  omega

/-- For `1 ≤ p`, `regularOddGonEdges p` cannot be pierced by `p / 2` affine lines. -/
theorem not_isPiercedByLines_regularOddGonEdges_div_two {p : ℕ} (hp : 1 ≤ p) :
    ¬ IsPiercedByLines (regularOddGonEdges p) (p / 2) := fun h ↦ by
  have := div_two_add_one_le_of_isPiercedByLines_regularOddGonEdges hp h; omega

/-- **Tightness on the regular `(2p + 1)`-gon**: for every `1 ≤ p`, the edge family
`regularOddGonEdges p` has exact extended line-piercing number `p / 2 + 1`. -/
theorem linePiercingNumber_regularOddGonEdges {p : ℕ} (hp : 1 ≤ p) :
    linePiercingNumber (regularOddGonEdges p) = ((p / 2 + 1 : ℕ) : ℕ∞) := by
  have hpierce : IsPiercedByLines (regularOddGonEdges p) (p / 2 + 1) :=
    isPiercedByLines_div_two_add_one (fun _ ↦ isCompact_of_mem_regularOddGonEdges)
      (fun _ ↦ convex_of_mem_regularOddGonEdges) (fun _ ↦ nonempty_of_mem_regularOddGonEdges)
      (hasPQProperty_regularOddGonEdges hp)
  refine le_antisymm (linePiercingNumber_le_of_isPiercedByLines hpierce) ?_
  rw [linePiercingNumber_def]
  refine le_csInf ⟨((p / 2 + 1 : ℕ) : ℕ∞), p / 2 + 1, rfl, hpierce⟩ ?_
  rintro _ ⟨m, rfl, hm⟩
  exact_mod_cast div_two_add_one_le_of_isPiercedByLines_regularOddGonEdges hp hm

end RegularOddGonEdges

/-! ### 3. `ConvexBody` edge family and colorful witness -/

section ConvexBodiesAndColorfulWitness

/-- The finite family of `2 * p + 1` Euclidean edges of the regular `(2p + 1)`-gon inscribed in
the unit circle of `EuclideanSpace ℝ (Fin 2)`, packaged as `ConvexBody` elements. -/
noncomputable def regularOddGonConvexBodies (p : ℕ) :
    Finset (ConvexBody (EuclideanSpace ℝ (Fin 2))) :=
  (regularOddGonEdges p).attach.map
    ⟨fun S ↦ ⟨S.1, convex_of_mem_regularOddGonEdges S.2,
        isCompact_of_mem_regularOddGonEdges S.2,
        nonempty_of_mem_regularOddGonEdges S.2⟩,
      fun _ _ h ↦ Subtype.ext (congrArg SetLike.coe h)⟩

/-- Definitional formula for `regularOddGonConvexBodies`. -/
theorem regularOddGonConvexBodies_def (p : ℕ) :
    regularOddGonConvexBodies p =
      (regularOddGonEdges p).attach.map
        ⟨fun S ↦ ⟨S.1, convex_of_mem_regularOddGonEdges S.2,
            isCompact_of_mem_regularOddGonEdges S.2,
            nonempty_of_mem_regularOddGonEdges S.2⟩,
          fun _ _ h ↦ Subtype.ext (congrArg SetLike.coe h)⟩ := by
  rfl

/-- Coercing `regularOddGonConvexBodies p` to underlying subsets yields `regularOddGonEdges p`. -/
@[simp, grind =]
theorem map_coe_regularOddGonConvexBodies (p : ℕ) :
    (regularOddGonConvexBodies p).map ⟨SetLike.coe, SetLike.coe_injective⟩ =
      regularOddGonEdges p := by
  ext S
  simp only [regularOddGonConvexBodies, Finset.map_map, Finset.mem_map, Finset.mem_attach,
    Function.Embedding.trans_apply, Function.Embedding.coeFn_mk, true_and, Subtype.exists]
  exact ⟨fun ⟨T, hT, hEq⟩ ↦ hEq ▸ hT, fun hS ↦ ⟨S, hS, rfl⟩⟩

/-- Membership of `K` in `regularOddGonConvexBodies p` holds iff its underlying carrier set lies
in `regularOddGonEdges p`. -/
@[simp, grind =]
theorem mem_regularOddGonConvexBodies_iff {p : ℕ} {K : ConvexBody (EuclideanSpace ℝ (Fin 2))} :
    K ∈ regularOddGonConvexBodies p ↔
      (K : Set (EuclideanSpace ℝ (Fin 2))) ∈ regularOddGonEdges p := by
  refine ⟨fun hK ↦ ?_, fun hK ↦ ?_⟩
  · rw [← map_coe_regularOddGonConvexBodies]
    exact Finset.mem_map_of_mem ⟨SetLike.coe, SetLike.coe_injective⟩ hK
  · rw [← map_coe_regularOddGonConvexBodies] at hK
    obtain ⟨K', hK', hEq⟩ := Finset.mem_map.mp hK
    dsimp only [Function.Embedding.coeFn_mk] at hEq
    exact SetLike.coe_injective hEq ▸ hK'

/-- For `1 ≤ p`, `regularOddGonConvexBodies p` has exact cardinality `2 * p + 1`. -/
theorem card_regularOddGonConvexBodies {p : ℕ} (hp : 1 ≤ p) :
    (regularOddGonConvexBodies p).card = 2 * p + 1 := by
  rw [← Finset.card_map ⟨SetLike.coe, SetLike.coe_injective⟩,
    map_coe_regularOddGonConvexBodies, card_regularOddGonEdges hp]

/-- For `1 ≤ p`, `regularOddGonConvexBodies p` satisfies the `(p + 1, 2)` property. -/
theorem hasPQProperty_regularOddGonConvexBodies {p : ℕ} (hp : 1 ≤ p) :
    HasPQProperty (p + 1) 2
      ((regularOddGonConvexBodies p).map ⟨SetLike.coe, SetLike.coe_injective⟩) := by
  rw [map_coe_regularOddGonConvexBodies]; exact hasPQProperty_regularOddGonEdges hp

/-- For `1 ≤ p`, `regularOddGonConvexBodies p` cannot be pierced by `p / 2` affine lines. -/
theorem not_isPiercedByLines_regularOddGonConvexBodies_div_two {p : ℕ} (hp : 1 ≤ p) :
    ¬ IsPiercedByLines
      ((regularOddGonConvexBodies p).map ⟨SetLike.coe, SetLike.coe_injective⟩) (p / 2) := by
  rw [map_coe_regularOddGonConvexBodies]; exact not_isPiercedByLines_regularOddGonEdges_div_two hp

/-- Exact tightness on `ConvexBody`: for `1 ≤ p`, `regularOddGonConvexBodies p` has exact
extended line-piercing number `p / 2 + 1`. -/
theorem linePiercingNumber_regularOddGonConvexBodies {p : ℕ} (hp : 1 ≤ p) :
    linePiercingNumber ((regularOddGonConvexBodies p).map ⟨SetLike.coe, SetLike.coe_injective⟩) =
      ((p / 2 + 1 : ℕ) : ℕ∞) := by
  rw [map_coe_regularOddGonConvexBodies]; exact linePiercingNumber_regularOddGonEdges hp

/-- Intended-domain colorful witness and `k = 2` sharpness for
`exists_isPiercedByLines_of_colorful`: for every `1 ≤ k`, the constant `2 * k`-tuple of regular
`(2k + 1)`-gon edge families satisfies compactness, convexity, and the rainbow pairwise
intersection hypothesis across `2 * k + 1` distinct nonempty segments, and at `k = 2` (the
regular pentagon) cannot be pierced by `1` affine line. -/
theorem colorful_regularOddGonEdges_witness {k : ℕ} (hk : 1 ≤ k) :
    (regularOddGonEdges k).card = 2 * k + 1 ∧
      (∀ S ∈ regularOddGonEdges k, IsCompact S ∧ Convex ℝ S ∧ S.Nonempty) ∧
      (∀ F : Fin (2 * k) → Set (EuclideanSpace ℝ (Fin 2)),
        (∀ i, F i ∈ regularOddGonEdges k) → ∃ i j, i ≠ j ∧ (F i ∩ F j).Nonempty) ∧
      ¬ IsPiercedByLines (regularOddGonEdges 2) 1 := by
  classical
  refine ⟨card_regularOddGonEdges hk, fun _ hS ↦ ⟨isCompact_of_mem_regularOddGonEdges hS,
    convex_of_mem_regularOddGonEdges hS, nonempty_of_mem_regularOddGonEdges hS⟩, fun F hF ↦ ?_,
    not_isPiercedByLines_regularOddGonEdges_div_two (p := 2) (by omega)⟩
  by_cases hinj : Function.Injective F
  · let 𝒢 : Finset (Set (EuclideanSpace ℝ (Fin 2))) := Finset.univ.image F
    have h𝒢_sub : 𝒢 ⊆ regularOddGonEdges k := fun S hS ↦ by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hS; exact hF i
    have h𝒢_card : k + 1 ≤ 𝒢.card := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]; omega
    obtain ⟨𝒢', h𝒢'sub, h𝒢'card⟩ := Finset.exists_subset_card_eq h𝒢_card
    obtain ⟨ℋ, hℋ, hℋcard, hne⟩ :=
      hasPQProperty_iff.mp (hasPQProperty_regularOddGonEdges hk)
        𝒢' (h𝒢'sub.trans h𝒢_sub) h𝒢'card
    obtain ⟨A, B, hAB, rfl⟩ := Finset.card_eq_two.mp hℋcard
    obtain ⟨i, -, hiA⟩ := Finset.mem_image.mp (h𝒢'sub (hℋ (Finset.mem_insert_self A {B})))
    obtain ⟨j, -, hjB⟩ :=
      Finset.mem_image.mp (h𝒢'sub (hℋ (Finset.mem_insert_of_mem (Finset.mem_singleton_self B))))
    subst hiA hjB
    rw [Finset.coe_insert, Finset.coe_singleton, Set.sInter_insert, Set.sInter_singleton] at hne
    exact ⟨i, j, fun h ↦ hAB (congrArg F h), hne⟩
  · rw [Function.not_injective_iff] at hinj
    obtain ⟨i, j, hEq, hij⟩ := hinj
    obtain ⟨z, hz⟩ := nonempty_of_mem_regularOddGonEdges (hF i)
    exact ⟨i, j, hij, ⟨z, hz, hEq ▸ hz⟩⟩

end ConvexBodiesAndColorfulWitness

end Papers.arxiv_2303_16240
