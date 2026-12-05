module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Daniel McGinnis,
"A complex analogue of the Goodman-Pollack-Wenger theorem",
arXiv:2303.16467 (arXiv:2303.16467v1), https://arxiv.org/abs/2303.16467.
Original paper copyright (c) 2023 Daniel McGinnis, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.Geometry.Convex.GoodmanPollackWenger

import Mathlib.Analysis.Normed.Affine.Convex

/-!
# Real Line and Hyperplane Transversal Background

This module formalizes the real geometric transversal results recalled in Sections 1 and 2 of
Daniel McGinnis, *A complex analogue of the Goodman-Pollack-Wenger theorem* (`arXiv:2303.16467v1`),
under standard Lean axioms:

1. **Hadwiger's planar line transversal theorem**: a finite family `𝓕` of pairwise disjoint
   nonempty convex sets in `ℝ^2` (`EuclideanSpace ℝ (Fin 2)`) admits a `1`-transversal if and only
   if `𝓕` can be linearly ordered so that every strictly ordered triple admits an ordered line
   transversal (`hadwiger_transversal`).
2. **Kirchberger's `(k + 2)`-subfamily reduction for consistent separation**: a finite family `𝓕`
   in `ℝ^d` separates consistently with `P ⊆ ℝ^k` if and only if convex-hull disjointness is
   preserved for all subfamily pairs `𝓕₁, 𝓕₂ ⊆ 𝓕` satisfying `𝓕₁.card + 𝓕₂.card ≤ k + 2`
   (`separatesConsistently_iff_card_add_le_two`).
3. **The Goodman–Pollack–Wenger hyperplane transversal theorem**: for `1 ≤ d`, a finite family `𝓕`
   of convex sets in `ℝ^d` (`EuclideanSpace ℝ (Fin d)`) admits a `(d - 1)`-transversal if and only
   if `𝓕` separates consistently with some subset `P ⊆ ℝ^(d - 1)` (`goodman_pollack_wenger`).
4. **Contrapositive and real affine-dependence lifting characterizations**: equivalent rephrasings
   of consistent separation via nonempty convex-hull intersections
   (`separatesConsistently_iff_convexHull_inter_nonempty`) and lifting of sign-separated real
   affine dependences (`separatesConsistently_iff_real_affine_dependence`), together with the
   combined hyperplane transversal criterion (`goodman_pollack_wenger_iff_affine_dependence`)
   motivating complex dependency-consistency.
5. **Planar (`d = 2`) and spatial (`d = 3`) non-degenerate witnesses**: positive and negative
   consistent-separation corollaries on three-disk families in `ℝ^2`, together with a concrete
   family `threeBallsCoplanar` of three pairwise disjoint closed Euclidean balls in `ℝ^3` admitting
   a `2`-transversal hyperplane and separating consistently with a subset of `ℝ^2`.

## Main declarations

- `Papers.arxiv_2303_16467.hadwiger_transversal`: Hadwiger's planar line transversal theorem.
- `Papers.arxiv_2303_16467.separatesConsistently_iff_card_add_le_two`: Kirchberger `(k + 2)`
  subfamily reduction for consistent separation in `ℝ^d` and `ℝ^k`.
- `Papers.arxiv_2303_16467.goodman_pollack_wenger`: Goodman–Pollack–Wenger hyperplane transversal
  theorem in `ℝ^d`.
- `Papers.arxiv_2303_16467.separatesConsistently_iff_convexHull_inter_nonempty`,
  `Papers.arxiv_2303_16467.separatesConsistently_iff_real_affine_dependence`,
  `Papers.arxiv_2303_16467.goodman_pollack_wenger_iff_affine_dependence`: contrapositive and
  real affine-dependence lifting rephrasings of consistent separation and `(d - 1)`-transversals.
- `Papers.arxiv_2303_16467.threeDisksCollinear_exists_separatesConsistently`,
  `Papers.arxiv_2303_16467.threeDisksCollinear_exists_ordered_triples`,
  `Papers.arxiv_2303_16467.threeDisksTriangle_not_exists_separatesConsistently`,
  `Papers.arxiv_2303_16467.threeDisksTriangle_not_exists_ordered_triples`: planar `d = 2`
  positive and negative witnesses.
- `Papers.arxiv_2303_16467.threeBallsCoplanar`,
  `Papers.arxiv_2303_16467.mem_threeBallsCoplanar`,
  `Papers.arxiv_2303_16467.threeBallsCoplanar_def`,
  `Papers.arxiv_2303_16467.threeBallsCoplanar_card`,
  `Papers.arxiv_2303_16467.threeBallsCoplanar_nonempty`,
  `Papers.arxiv_2303_16467.threeBallsCoplanar_convex`,
  `Papers.arxiv_2303_16467.threeBallsCoplanar_pairwise_disjoint`,
  `Papers.arxiv_2303_16467.threeBallsCoplanar_hasTransversal`,
  `Papers.arxiv_2303_16467.threeBallsCoplanar_exists_separatesConsistently`: concrete `d = 3`
  spatial ball witness for `goodman_pollack_wenger`.

## Source correspondence

- Section 1, Hadwiger's theorem (`main.tex`, lines 116–118,
  `arXiv:2303.16467v1`): `Papers.arxiv_2303_16467.hadwiger_transversal`.
- Section 2 (`\label{sec:hyperplanes}`, `main.tex`, lines 129–138,
  `arXiv:2303.16467v1`): `Papers.arxiv_2303_16467.separatesConsistently_iff_card_add_le_two`.
- `\label{thm:GPW}` (`main.tex`, lines 140–142,
  `arXiv:2303.16467v1`): `Papers.arxiv_2303_16467.goodman_pollack_wenger`.
- Section 2 contrapositive and real affine-dependence lifting rephrasings
  (`main.tex`, lines 144–157, `arXiv:2303.16467v1`):
  `Papers.arxiv_2303_16467.separatesConsistently_iff_convexHull_inter_nonempty`,
  `Papers.arxiv_2303_16467.separatesConsistently_iff_real_affine_dependence`,
  `Papers.arxiv_2303_16467.goodman_pollack_wenger_iff_affine_dependence`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_16467

section RealTransversalTheorems

/-- **Hadwiger's Planar Line Transversal Theorem**: a finite family `𝓕` of pairwise disjoint
nonempty convex sets in `ℝ^2` (`EuclideanSpace ℝ (Fin 2)`) admits a `1`-dimensional affine line
transversal if and only if there exists a linear ordering of `𝓕` such that every strictly ordered
triple `A < B < C` admits an ordered line transversal. -/
theorem hadwiger_transversal
    {𝓕 : Finset (Set (EuclideanSpace ℝ (Fin 2)))}
    (h𝓕_ne : ∀ F ∈ 𝓕, F.Nonempty)
    (h𝓕_conv : ∀ F ∈ 𝓕, Convex ℝ F)
    (h𝓕_disj : (𝓕 : Set (Set (EuclideanSpace ℝ (Fin 2)))).Pairwise Disjoint) :
    AffineSubspace.HasTransversal ℝ 1
      (𝓕 : Set (Set (EuclideanSpace ℝ (Fin 2)))) ↔
      ∃ ord : LinearOrder ↥𝓕,
        ∀ A B C : ↥𝓕, ord.lt A B → ord.lt B C →
          AffineSubspace.HasOrderedLineTransversal A.1 B.1 C.1 :=
  Convex.hadwiger_line_transversal h𝓕_ne h𝓕_conv h𝓕_disj

/-- **Kirchberger `(k + 2)`-Subfamily Reduction for Consistent Separation**: a finite family `𝓕` of
subsets of `ℝ^d` (`EuclideanSpace ℝ (Fin d)`) separates consistently with `P ⊆ ℝ^k`
(`EuclideanSpace ℝ (Fin k)`) if and only if there exists `φ : ↥𝓕 → EuclideanSpace ℝ (Fin k)`
taking values in `P` that preserves convex-hull disjointness for all subfamily pairs
`𝓕₁, 𝓕₂ ⊆ 𝓕` satisfying `𝓕₁.card + 𝓕₂.card ≤ k + 2`. -/
theorem separatesConsistently_iff_card_add_le_two {d k : ℕ}
    {𝓕 : Finset (Set (EuclideanSpace ℝ (Fin d)))}
    {P : Set (EuclideanSpace ℝ (Fin k))} :
    Convex.SeparatesConsistently 𝓕 P ↔
      ∃ φ : ↥𝓕 → EuclideanSpace ℝ (Fin k), (∀ F, φ F ∈ P) ∧
        ∀ 𝓕₁ 𝓕₂ : Finset ↥𝓕, 𝓕₁.card + 𝓕₂.card ≤ k + 2 →
          Disjoint (convexHull ℝ (⋃ F ∈ 𝓕₁, (F : Set (EuclideanSpace ℝ (Fin d)))))
            (convexHull ℝ (⋃ G ∈ 𝓕₂, (G : Set (EuclideanSpace ℝ (Fin d))))) →
          Disjoint (convexHull ℝ (φ '' (𝓕₁ : Set ↥𝓕)))
            (convexHull ℝ (φ '' (𝓕₂ : Set ↥𝓕))) :=
  Convex.separatesConsistently_euclidean_iff_card_add_le

/-- **Goodman–Pollack–Wenger Hyperplane Transversal Theorem**: for `1 ≤ d`, a finite family `𝓕` of
convex sets in `ℝ^d` (`EuclideanSpace ℝ (Fin d)`) admits a `(d - 1)`-dimensional affine
transversal if and only if `𝓕` separates consistently with some subset `P` of `ℝ^(d - 1)`
(`EuclideanSpace ℝ (Fin (d - 1))`). -/
theorem goodman_pollack_wenger {d : ℕ} (hd : 1 ≤ d)
    {𝓕 : Finset (Set (EuclideanSpace ℝ (Fin d)))}
    (h𝓕_conv : ∀ F ∈ 𝓕, Convex ℝ F) :
    AffineSubspace.HasTransversal ℝ (d - 1)
      (𝓕 : Set (Set (EuclideanSpace ℝ (Fin d)))) ↔
      ∃ P : Set (EuclideanSpace ℝ (Fin (d - 1))),
        Convex.SeparatesConsistently 𝓕 P :=
  Convex.hasTransversal_iff_exists_separatesConsistently hd h𝓕_conv

/-- Contrapositive characterization of consistent separation between a finite family `𝓕` in `ℝ^d`
and a target set `P ⊆ ℝ^k`: `Convex.SeparatesConsistently 𝓕 P` holds if and only if there exists
`φ : ↥𝓕 → EuclideanSpace ℝ (Fin k)` landing in `P` such that nonempty intersection of
`convexHull ℝ (φ '' 𝓕₁)` and `convexHull ℝ (φ '' 𝓕₂)` implies nonempty intersection of the convex
hulls of the unions of `𝓕₁` and `𝓕₂` in `ℝ^d`. -/
theorem separatesConsistently_iff_convexHull_inter_nonempty {d k : ℕ}
    {𝓕 : Finset (Set (EuclideanSpace ℝ (Fin d)))}
    {P : Set (EuclideanSpace ℝ (Fin k))} :
    Convex.SeparatesConsistently 𝓕 P ↔
      ∃ φ : ↥𝓕 → EuclideanSpace ℝ (Fin k), (∀ F, φ F ∈ P) ∧
        ∀ 𝓕₁ 𝓕₂ : Finset ↥𝓕,
          (convexHull ℝ (φ '' (𝓕₁ : Set ↥𝓕)) ∩
            convexHull ℝ (φ '' (𝓕₂ : Set ↥𝓕))).Nonempty →
          (convexHull ℝ (⋃ F ∈ 𝓕₁, (F : Set (EuclideanSpace ℝ (Fin d)))) ∩
            convexHull ℝ (⋃ G ∈ 𝓕₂, (G : Set (EuclideanSpace ℝ (Fin d))))).Nonempty :=
  Convex.separatesConsistently_iff_nonempty_inter

/-- Real affine-dependence lifting characterization of consistent separation: for a finite family
`𝓕` of nonempty convex subsets of `ℝ^d` and `P ⊆ ℝ^k`, `Convex.SeparatesConsistently 𝓕 P` holds if
and only if there exists `φ : ↥𝓕 → EuclideanSpace ℝ (Fin k)` landing in `P` such that every
sign-separated real affine dependence `∑ F ∈ 𝓕₁ ∪ 𝓕₂, a F = 0`,
`∑ F ∈ 𝓕₁ ∪ 𝓕₂, a F • φ F = 0` (`a ≥ 0` on `𝓕₁` not identically zero, `a ≤ 0` on `𝓕₂`) lifts via
nonnegative weights `r F ≥ 0` and points `p F ∈ F` to a nontrivial real affine dependence
`∑ F ∈ 𝓕₁ ∪ 𝓕₂, r F * a F = 0`, `∑ F ∈ 𝓕₁ ∪ 𝓕₂, (r F * a F) • p F = 0` in `ℝ^d`. -/
theorem separatesConsistently_iff_real_affine_dependence {d k : ℕ}
    {𝓕 : Finset (Set (EuclideanSpace ℝ (Fin d)))}
    {P : Set (EuclideanSpace ℝ (Fin k))}
    (h𝓕_conv : ∀ F ∈ 𝓕, Convex ℝ F)
    (h𝓕_ne : ∀ F ∈ 𝓕, F.Nonempty) :
    Convex.SeparatesConsistently 𝓕 P ↔
      ∃ φ : ↥𝓕 → EuclideanSpace ℝ (Fin k), (∀ F, φ F ∈ P) ∧
        ∀ (𝓕₁ 𝓕₂ : Finset ↥𝓕) (a : ↥𝓕 → ℝ),
          (∀ F ∈ 𝓕₁, 0 ≤ a F) →
          (∃ F ∈ 𝓕₁, a F ≠ 0) →
          (∀ G ∈ 𝓕₂, a G ≤ 0) →
          ∑ F ∈ 𝓕₁ ∪ 𝓕₂, a F = 0 →
          ∑ F ∈ 𝓕₁ ∪ 𝓕₂, a F • φ F = 0 →
          ∃ (r : ↥𝓕 → ℝ) (p : ↥𝓕 → EuclideanSpace ℝ (Fin d)),
            (∀ F ∈ 𝓕₁ ∪ 𝓕₂, 0 ≤ r F) ∧
            (∀ F ∈ 𝓕₁ ∪ 𝓕₂, p F ∈ (F : Set (EuclideanSpace ℝ (Fin d)))) ∧
            (∃ F ∈ 𝓕₁ ∪ 𝓕₂, r F * a F ≠ 0) ∧
            ∑ F ∈ 𝓕₁ ∪ 𝓕₂, r F * a F = 0 ∧
            ∑ F ∈ 𝓕₁ ∪ 𝓕₂, (r F * a F) • p F = 0 :=
  Convex.separatesConsistently_iff_affine_dependence h𝓕_conv h𝓕_ne

/-- Combined real affine-dependence lifting form of the Goodman–Pollack–Wenger theorem: for
`1 ≤ d`, a finite family `𝓕` of nonempty convex sets in `ℝ^d` admits a `(d - 1)`-transversal if
and only if there exist `P ⊆ ℝ^(d - 1)` and `φ : ↥𝓕 → EuclideanSpace ℝ (Fin (d - 1))` landing in
`P` that lift every sign-separated real affine dependence in `ℝ^(d - 1)` via nonnegative real
rescalings to a nontrivial real affine dependence of witness points in `ℝ^d`. -/
theorem goodman_pollack_wenger_iff_affine_dependence {d : ℕ} (hd : 1 ≤ d)
    {𝓕 : Finset (Set (EuclideanSpace ℝ (Fin d)))}
    (h𝓕_ne : ∀ F ∈ 𝓕, F.Nonempty)
    (h𝓕_conv : ∀ F ∈ 𝓕, Convex ℝ F) :
    AffineSubspace.HasTransversal ℝ (d - 1)
      (𝓕 : Set (Set (EuclideanSpace ℝ (Fin d)))) ↔
      ∃ (P : Set (EuclideanSpace ℝ (Fin (d - 1))))
        (φ : ↥𝓕 → EuclideanSpace ℝ (Fin (d - 1))),
        (∀ F, φ F ∈ P) ∧
        ∀ (𝓕₁ 𝓕₂ : Finset ↥𝓕) (a : ↥𝓕 → ℝ),
          (∀ F ∈ 𝓕₁, 0 ≤ a F) →
          (∃ F ∈ 𝓕₁, a F ≠ 0) →
          (∀ G ∈ 𝓕₂, a G ≤ 0) →
          ∑ F ∈ 𝓕₁ ∪ 𝓕₂, a F = 0 →
          ∑ F ∈ 𝓕₁ ∪ 𝓕₂, a F • φ F = 0 →
          ∃ (r : ↥𝓕 → ℝ) (p : ↥𝓕 → EuclideanSpace ℝ (Fin d)),
            (∀ F ∈ 𝓕₁ ∪ 𝓕₂, 0 ≤ r F) ∧
            (∀ F ∈ 𝓕₁ ∪ 𝓕₂, p F ∈ (F : Set (EuclideanSpace ℝ (Fin d)))) ∧
            (∃ F ∈ 𝓕₁ ∪ 𝓕₂, r F * a F ≠ 0) ∧
            ∑ F ∈ 𝓕₁ ∪ 𝓕₂, r F * a F = 0 ∧
            ∑ F ∈ 𝓕₁ ∪ 𝓕₂, (r F * a F) • p F = 0 := by
  rw [goodman_pollack_wenger hd h𝓕_conv]
  exact exists_congr fun _ ↦ separatesConsistently_iff_real_affine_dependence h𝓕_conv h𝓕_ne

end RealTransversalTheorems

section PlanarAndSpatialWitnesses

/-- The collinear planar three-disk family `Convex.threeDisksCollinear` separates consistently with
some subset of `ℝ^1` (`EuclideanSpace ℝ (Fin 1)`). -/
theorem threeDisksCollinear_exists_separatesConsistently :
    ∃ P : Set (EuclideanSpace ℝ (Fin 1)),
      Convex.SeparatesConsistently Convex.threeDisksCollinear P :=
  (goodman_pollack_wenger (d := 2) (by omega) Convex.threeDisksCollinear_convex).mp
    Convex.threeDisksCollinear_hasTransversal

/-- The collinear planar three-disk family `Convex.threeDisksCollinear` admits a linear ordering
under which every strictly ordered triple has an ordered line transversal. -/
theorem threeDisksCollinear_exists_ordered_triples :
    ∃ ord : LinearOrder ↥Convex.threeDisksCollinear,
      ∀ A B C : ↥Convex.threeDisksCollinear, ord.lt A B → ord.lt B C →
        AffineSubspace.HasOrderedLineTransversal A.1 B.1 C.1 :=
  (hadwiger_transversal Convex.threeDisksCollinear_nonempty Convex.threeDisksCollinear_convex
    Convex.threeDisksCollinear_pairwise_disjoint).mp Convex.threeDisksCollinear_hasTransversal

/-- The triangular planar three-disk family `Convex.threeDisksTriangle` does not separate
consistently with any subset of `ℝ^1` (`EuclideanSpace ℝ (Fin 1)`). -/
theorem threeDisksTriangle_not_exists_separatesConsistently :
    ¬ ∃ P : Set (EuclideanSpace ℝ (Fin 1)),
      Convex.SeparatesConsistently Convex.threeDisksTriangle P := fun h ↦
  Convex.threeDisksTriangle_not_hasTransversal
    ((goodman_pollack_wenger (d := 2) (by omega) Convex.threeDisksTriangle_convex).mpr h)

/-- The triangular planar three-disk family `Convex.threeDisksTriangle` admits no linear ordering
under which every strictly ordered triple has an ordered line transversal. -/
theorem threeDisksTriangle_not_exists_ordered_triples :
    ¬ ∃ ord : LinearOrder ↥Convex.threeDisksTriangle,
      ∀ A B C : ↥Convex.threeDisksTriangle, ord.lt A B → ord.lt B C →
        AffineSubspace.HasOrderedLineTransversal A.1 B.1 C.1 := fun h ↦
  Convex.threeDisksTriangle_not_hasTransversal
    ((hadwiger_transversal Convex.threeDisksTriangle_nonempty Convex.threeDisksTriangle_convex
      Convex.threeDisksTriangle_pairwise_disjoint).mpr h)

private noncomputable def coplanarBallCenter (i : Fin 3) : EuclideanSpace ℝ (Fin 3) :=
  match i with
  | ⟨0, _⟩ => WithLp.toLp 2 ![0, 0, 0]
  | ⟨1, _⟩ => WithLp.toLp 2 ![1, 0, 0]
  | ⟨2, _⟩ => WithLp.toLp 2 ![0, 1, 0]

private lemma disjoint_closedBall_three_of_coord_dist {x y : EuclideanSpace ℝ (Fin 3)} {k : Fin 3}
    (hxy : 1 / 2 < |x k - y k|) :
    Disjoint (Metric.closedBall x (1 / 4 : ℝ)) (Metric.closedBall y (1 / 4 : ℝ)) := by
  refine Set.disjoint_left.mpr fun z hzx hzy ↦ ?_
  have hx : |z k - x k| ≤ 1 / 4 := by
    have hle := PiLp.norm_apply_le (z - x) k
    rw [← dist_eq_norm] at hle; exact hle.trans (Metric.mem_closedBall.mp hzx)
  have hy : |z k - y k| ≤ 1 / 4 := by
    have hle := PiLp.norm_apply_le (z - y) k
    rw [← dist_eq_norm] at hle; exact hle.trans (Metric.mem_closedBall.mp hzy)
  have htri : |x k - y k| ≤ |z k - x k| + |z k - y k| := by
    calc |x k - y k| = |(z k - y k) - (z k - x k)| := by ring_nf
      _ ≤ |z k - y k| + |z k - x k| := abs_sub _ _
      _ = |z k - x k| + |z k - y k| := add_comm _ _
  linarith

private lemma coplanarBallCenter_coord_sep (i j : Fin 3) (hij : i ≠ j) :
    ∃ k : Fin 3, (1 / 2 : ℝ) < |coplanarBallCenter i k - coplanarBallCenter j k| := by
  fin_cases i <;> fin_cases j
  all_goals try exact absurd rfl hij
  · exact ⟨0, by norm_num [coplanarBallCenter]⟩
  · exact ⟨1, by norm_num [coplanarBallCenter]⟩
  · exact ⟨0, by norm_num [coplanarBallCenter]⟩
  · exact ⟨0, by norm_num [coplanarBallCenter]⟩
  · exact ⟨1, by norm_num [coplanarBallCenter]⟩
  · exact ⟨0, by norm_num [coplanarBallCenter]⟩

private lemma coplanarBallCenter_disjoint (i j : Fin 3) (hij : i ≠ j) :
    Disjoint (Metric.closedBall (coplanarBallCenter i) (1 / 4 : ℝ))
      (Metric.closedBall (coplanarBallCenter j) (1 / 4 : ℝ)) := by
  obtain ⟨k, hk⟩ := coplanarBallCenter_coord_sep i j hij
  exact disjoint_closedBall_three_of_coord_dist hk

private noncomputable def coplanarBallEmb : Fin 3 ↪ Set (EuclideanSpace ℝ (Fin 3)) where
  toFun i := Metric.closedBall (coplanarBallCenter i) (1 / 4 : ℝ)
  inj' i j heq := by
    by_contra hij
    dsimp only at heq
    have hmem : coplanarBallCenter i ∈ Metric.closedBall (coplanarBallCenter i) (1 / 4 : ℝ) :=
      Metric.mem_closedBall_self (by norm_num)
    exact Set.disjoint_left.mp (coplanarBallCenter_disjoint i j hij) hmem (heq ▸ hmem)

/-- Concrete three-dimensional (`d = 3`) witness for `goodman_pollack_wenger`: three pairwise
disjoint closed Euclidean balls of radius `1 / 4` in `ℝ^3` (`EuclideanSpace ℝ (Fin 3)`) centered
at the non-collinear points `(0, 0, 0)`, `(1, 0, 0)`, and `(0, 1, 0)` on the plane `x 2 = 0`. -/
noncomputable def threeBallsCoplanar : Finset (Set (EuclideanSpace ℝ (Fin 3))) :=
  (Finset.univ : Finset (Fin 3)).map coplanarBallEmb

/-- Membership criterion for `threeBallsCoplanar`. -/
@[simp, grind =]
theorem mem_threeBallsCoplanar {F : Set (EuclideanSpace ℝ (Fin 3))} :
    F ∈ threeBallsCoplanar ↔
      F = Metric.closedBall (WithLp.toLp 2 ![0, 0, 0]) (1 / 4) ∨
        F = Metric.closedBall (WithLp.toLp 2 ![1, 0, 0]) (1 / 4) ∨
        F = Metric.closedBall (WithLp.toLp 2 ![0, 1, 0]) (1 / 4) := by
  simp only [threeBallsCoplanar, Finset.mem_map, Finset.mem_univ, true_and]
  refine ⟨by rintro ⟨i, rfl⟩; fin_cases i <;> simp [coplanarBallEmb, coplanarBallCenter],
    by rintro (rfl | rfl | rfl) <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩]⟩

/-- Explicit set characterization of `threeBallsCoplanar`. -/
theorem threeBallsCoplanar_def :
    (threeBallsCoplanar : Set (Set (EuclideanSpace ℝ (Fin 3)))) =
      { Metric.closedBall (WithLp.toLp 2 ![0, 0, 0]) (1 / 4),
        Metric.closedBall (WithLp.toLp 2 ![1, 0, 0]) (1 / 4),
        Metric.closedBall (WithLp.toLp 2 ![0, 1, 0]) (1 / 4) } := by
  ext F; rw [Finset.mem_coe, mem_threeBallsCoplanar]; simp

/-- `threeBallsCoplanar` consists of exactly `3` balls. -/
theorem threeBallsCoplanar_card : threeBallsCoplanar.card = 3 := by
  simp [threeBallsCoplanar]

/-- Every ball in `threeBallsCoplanar` is nonempty. -/
theorem threeBallsCoplanar_nonempty : ∀ F ∈ threeBallsCoplanar, F.Nonempty := fun F hF ↦ by
  rw [mem_threeBallsCoplanar] at hF
  rcases hF with rfl | rfl | rfl <;> exact ⟨_, Metric.mem_closedBall_self (by norm_num)⟩

/-- Every ball in `threeBallsCoplanar` is convex. -/
theorem threeBallsCoplanar_convex : ∀ F ∈ threeBallsCoplanar, Convex ℝ F := fun F hF ↦ by
  rw [mem_threeBallsCoplanar] at hF
  rcases hF with rfl | rfl | rfl <;> exact convex_closedBall _ _

/-- The balls in `threeBallsCoplanar` are pairwise disjoint. -/
theorem threeBallsCoplanar_pairwise_disjoint :
    (threeBallsCoplanar : Set (Set (EuclideanSpace ℝ (Fin 3)))).Pairwise Disjoint := by
  intro F hF G hG hFG
  simp only [Finset.mem_coe, threeBallsCoplanar, Finset.mem_map, Finset.mem_univ, true_and] at hF hG
  obtain ⟨i, rfl⟩ := hF; obtain ⟨j, rfl⟩ := hG
  exact coplanarBallCenter_disjoint i j fun h ↦ hFG (congrArg coplanarBallEmb h)

/-- `threeBallsCoplanar` admits a `2`-dimensional affine hyperplane transversal in `ℝ^3` (the
coordinate plane `x 2 = 0`). -/
theorem threeBallsCoplanar_hasTransversal :
    AffineSubspace.HasTransversal ℝ 2
      (threeBallsCoplanar : Set (Set (EuclideanSpace ℝ (Fin 3)))) := by
  let u : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 1]
  have hu : u ≠ 0 := fun h ↦ by
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) h; norm_num [u] at h2
  let T := AffineSubspace.hyperplaneOfInner u 0
  rw [AffineSubspace.hasTransversal_iff]
  refine ⟨T, AffineSubspace.isTransversal_iff_of_finite.mpr
    ⟨AffineSubspace.hyperplaneOfInner_nonempty u 0,
      AffineSubspace.finrank_direction_hyperplaneOfInner hu 0, fun F hF ↦ ?_⟩⟩
  rw [Finset.mem_coe, mem_threeBallsCoplanar] at hF
  have hmem_T : ∀ c : EuclideanSpace ℝ (Fin 3), c 2 = 0 → c ∈ T := fun c hc2 ↦
    (AffineSubspace.mem_hyperplaneOfInner_iff hu).mpr (by
      simp [PiLp.inner_apply, Fin.sum_univ_three, u, hc2])
  rcases hF with rfl | rfl | rfl <;>
    exact ⟨_, hmem_T _ (by norm_num), Metric.mem_closedBall_self (by norm_num)⟩

/-- By `goodman_pollack_wenger` at `d = 3`, `threeBallsCoplanar` separates consistently with some
subset `P` of `ℝ^2` (`EuclideanSpace ℝ (Fin 2)`). -/
theorem threeBallsCoplanar_exists_separatesConsistently :
    ∃ P : Set (EuclideanSpace ℝ (Fin 2)),
      Convex.SeparatesConsistently threeBallsCoplanar P :=
  (goodman_pollack_wenger (d := 3) (by omega) threeBallsCoplanar_convex).mp
    threeBallsCoplanar_hasTransversal

end PlanarAndSpatialWitnesses

end Papers.arxiv_2303_16467
