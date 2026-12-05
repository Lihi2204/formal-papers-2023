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

public import PaperLib.Geometry.Convex.Piercing.LinePiercing
public import PaperLib.Topology.FixedPoint.StdSimplexKKM
public import Mathlib.Analysis.Convex.Body
public import Papers.arxiv_2303_16240.DiskRegions

/-!
# Topological KKM Proofs of Planar and Colorful Planar Line-Piercing Bounds

This module formalizes the topological KKM and Gale colorful KKM line-piercing theorems in the
Euclidean plane `EuclideanSpace ℝ (Fin 2)` from Shira Zerbib's paper *Bounds on piercing and
line-piercing numbers in families of convex sets in the plane* (`arXiv:2303.16240`), together with
`ConvexBody` specializations and empty-set boundary sharpness, all proved under standard Lean
axioms.

## Main declarations

- **Open KKM and Gale colorful open KKM on the standard simplex**:
  `Papers.arxiv_2303_16240.kkm_open_simplex`,
  `Papers.arxiv_2303_16240.colorful_kkm_open_simplex`.
- **Planar `(p + 1, 2)` line-piercing bound**:
  `Papers.arxiv_2303_16240.isPiercedByLines_div_two_add_one`,
  `Papers.arxiv_2303_16240.linePiercingNumber_le_div_two_add_one`,
  `Papers.arxiv_2303_16240.isPiercedByLines_convexBody_div_two_add_one`,
  `Papers.arxiv_2303_16240.linePiercingNumber_convexBody_le_div_two_add_one`,
  `Papers.arxiv_2303_16240.not_isPiercedByLines_singleton_empty_div_two_add_one`.
- **Unconditional colorful planar line-piercing bound**:
  `Papers.arxiv_2303_16240.exists_isPiercedByLines_of_colorful`,
  `Papers.arxiv_2303_16240.exists_linePiercingNumber_le_of_colorful`,
  `Papers.arxiv_2303_16240.exists_isPiercedByLines_convexBody_of_colorful`,
  `Papers.arxiv_2303_16240.exists_linePiercingNumber_convexBody_le_of_colorful`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2303.16240`, lines 230–351):

- `\label{kkm}` (lines 250–254): `kkm_open_simplex`.
- `\label{colorfulkkm}` (lines 259–262): `colorful_kkm_open_simplex`.
- `\label{main2}` (lines 230–232, proof lines 289–326):
  `isPiercedByLines_div_two_add_one`, `linePiercingNumber_le_div_two_add_one`,
  `isPiercedByLines_convexBody_div_two_add_one`,
  `linePiercingNumber_convexBody_le_div_two_add_one`,
  `not_isPiercedByLines_singleton_empty_div_two_add_one`.
- `\label{main3}` (lines 238–240, proof lines 328–350):
  `exists_isPiercedByLines_of_colorful`, `exists_linePiercingNumber_le_of_colorful`,
  `exists_isPiercedByLines_convexBody_of_colorful`,
  `exists_linePiercingNumber_convexBody_le_of_colorful`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_16240

open SetFamily
open scoped Affine

/-! ### 1. Open KKM and colorful open KKM theorems on the standard simplex -/

section PaperKKM

/-- **Open KKM theorem on the standard `k`-simplex**: if `A : Fin (k + 1) → Set _` consists of
open subsets of `Convexity.StdSimplex ℝ (Fin (k + 1))` such that every nonempty coordinate face
`Convexity.StdSimplex.face ℝ s` is contained in `⋃ i ∈ s, A i`, then `⋂ i : Fin (k + 1), A i` is
nonempty. -/
theorem kkm_open_simplex {k : ℕ}
    {A : Fin (k + 1) → Set (Convexity.StdSimplex ℝ (Fin (k + 1)))}
    (hopen : ∀ i, IsOpen (A i))
    (hface : ∀ s : Finset (Fin (k + 1)), s.Nonempty →
      Convexity.StdSimplex.face ℝ s ⊆ ⋃ i ∈ s, A i) :
    (⋂ i : Fin (k + 1), A i).Nonempty :=
  Convexity.StdSimplex.nonempty_iInter_of_isOpenKKMCover
    (Convexity.StdSimplex.isOpenKKMCover_iff.mpr ⟨hopen, hface⟩)

/-- **Gale's colorful open KKM theorem on the standard `k`-simplex**: given `k + 1` open KKM
covers `A c` (`c : Fin (k + 1)`) of `Convexity.StdSimplex ℝ (Fin (k + 1))`, there exists a
permutation `π : Equiv.Perm (Fin (k + 1))` such that `⋂ i : Fin (k + 1), A (π i) i` is
nonempty. -/
theorem colorful_kkm_open_simplex {k : ℕ}
    {A : Fin (k + 1) → Fin (k + 1) → Set (Convexity.StdSimplex ℝ (Fin (k + 1)))}
    (hA : ∀ c : Fin (k + 1), Convexity.StdSimplex.IsOpenKKMCover (A c)) :
    ∃ π : Equiv.Perm (Fin (k + 1)), (⋂ i : Fin (k + 1), A (π i) i).Nonempty :=
  Convexity.StdSimplex.exists_perm_nonempty_iInter_of_isOpenKKMCover hA

end PaperKKM

/-! ### 2. Planar `(p + 1, 2)` line-piercing bound -/

section MonochromaticLinePiercing

private lemma isAffineLine_diskChordLine (m : ℕ) (hm : 1 ≤ m)
    (x : Convexity.StdSimplex ℝ (Fin (2 * m))) (r : Fin m) :
    IsAffineLine (diskChordLine m hm x r) :=
  isAffineLine_iff.mpr ⟨nonempty_diskChordLine m hm x r, finrank_direction_diskChordLine m hm x r⟩

private lemma isPiercedByLines_of_subset_ball_of_forall_not_subset_diskRegion
    {m : ℕ} (hm : 1 ≤ m) {ℱ : Finset (Set (EuclideanSpace ℝ (Fin 2)))}
    (hball : ∀ S ∈ ℱ, S ⊆ Metric.ball 0 1)
    (hne : ∀ S ∈ ℱ, S.Nonempty)
    (hconv : ∀ S ∈ ℱ, Convex ℝ S)
    (x : Convexity.StdSimplex ℝ (Fin (2 * m)))
    (hx : ∀ S ∈ ℱ, ∀ i : Fin (2 * m), ¬ S ⊆ diskRegion m hm x i) :
    IsPiercedByLines ℱ m := by
  have hdim : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by simp
  refine (isPiercedByLines_iff_exists_fin hdim).mpr
    ⟨diskChordLine m hm x, isAffineLine_diskChordLine m hm x, fun S hS ↦ ?_⟩
  obtain ⟨r, z, hzS, hzr⟩ :=
    exists_nonempty_inter_diskChordLine_of_not_subset_diskRegion m hm x
      (hball S hS) (hne S hS) (hconv S hS) (hx S hS)
  exact ⟨z, hzS, Set.mem_iUnion.mpr ⟨r, hzr⟩⟩

/-- **Planar `(p + 1, 2)` line-piercing theorem**: every finite family `ℱ` of nonempty compact
convex subsets of `EuclideanSpace ℝ (Fin 2)` with the `(p + 1, 2)` property is pierced by
`p / 2 + 1` affine lines. -/
theorem isPiercedByLines_div_two_add_one {p : ℕ}
    {ℱ : Finset (Set (EuclideanSpace ℝ (Fin 2)))}
    (hcomp : ∀ S ∈ ℱ, IsCompact S)
    (hconv : ∀ S ∈ ℱ, Convex ℝ S)
    (hne : ∀ S ∈ ℱ, S.Nonempty)
    (hpq : HasPQProperty (p + 1) 2 ℱ) :
    IsPiercedByLines ℱ (p / 2 + 1) := by
  classical
  obtain ⟨e, he_cont, -, hball⟩ := exists_affineEquiv_image_subset_ball ℱ hcomp
  let ℱ' : Finset (Set (EuclideanSpace ℝ (Fin 2))) := mapFamily e ℱ
  rw [← isPiercedByLines_mapFamily_affineEquiv_iff e]
  change IsPiercedByLines ℱ' (p / 2 + 1)
  have hpq' : HasPQProperty (p + 1) 2 ℱ' := (hasPQProperty_mapFamily_affineEquiv_iff e).mpr hpq
  have hcomp' : ∀ T ∈ ℱ', IsCompact T := by
    intro T hT
    obtain ⟨S, hS, rfl⟩ := mem_mapFamily_iff.mp hT
    exact (hcomp S hS).image he_cont
  have hconv' : ∀ T ∈ ℱ', Convex ℝ T := by
    intro T hT
    obtain ⟨S, hS, rfl⟩ := mem_mapFamily_iff.mp hT
    exact (hconv S hS).affine_image e.toAffineMap
  have hne' : ∀ T ∈ ℱ', T.Nonempty := by
    intro T hT
    obtain ⟨S, hS, rfl⟩ := mem_mapFamily_iff.mp hT
    exact (hne S hS).image e
  have hball' : ∀ T ∈ ℱ', T ⊆ Metric.ball 0 1 := by
    intro T hT
    obtain ⟨S, hS, rfl⟩ := mem_mapFamily_iff.mp hT
    exact hball S hS
  let m : ℕ := p / 2 + 1
  have hm : 1 ≤ m := Nat.le_add_left 1 (p / 2)
  let A : Fin (2 * m) → Set (Convexity.StdSimplex ℝ (Fin (2 * m))) :=
    fun i ↦ { x | ∃ T ∈ ℱ', T ⊆ diskRegion m hm x i }
  have hA_open : ∀ i, IsOpen (A i) :=
    fun i ↦ isOpen_setOf_exists_subset_diskRegion m hm i hcomp'
  have h_not_univ : ¬ (⋃ i : Fin (2 * m), A i) = Set.univ := by
    intro hcov
    have hbdy : ∀ (i : Fin (2 * m)) (x : Convexity.StdSimplex ℝ (Fin (2 * m))),
        x.weights i = 0 → x ∉ A i := by
      rintro i x h0 ⟨T, hT, hsub⟩
      rw [diskRegion_eq_empty_of_weights_eq_zero m hm x i h0, Set.subset_empty_iff] at hsub
      exact Set.not_nonempty_empty (hsub ▸ hne' T hT)
    have hKKM : Convexity.StdSimplex.IsOpenKKMCover A :=
      Convexity.StdSimplex.isOpenKKMCover_of_iUnion_eq_univ hA_open hcov hbdy
    obtain ⟨x₀, hx₀⟩ :=
      kkm_open_simplex (k := 2 * (p / 2) + 1) hA_open (fun _ hs ↦ hKKM.face_subset hs)
    choose F hF_mem hF_sub using fun i : Fin (2 * m) ↦ Set.mem_iInter.mp hx₀ i
    have hinj : Function.Injective F := by
      intro i j hEq
      by_contra hij
      have hdisj : Disjoint (F i) (F j) :=
        (pairwise_disjoint_diskRegion m hm x₀ hij).mono (hF_sub i) (hF_sub j)
      rw [hEq, disjoint_self] at hdisj
      exact Set.not_nonempty_empty (hdisj ▸ hne' (F j) (hF_mem j))
    let ℳ : Finset (Set (EuclideanSpace ℝ (Fin 2))) := Finset.univ.image F
    have hℳ_sub : ℳ ⊆ ℱ' := by
      intro T hT
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hT
      exact hF_mem i
    have hℳ_disj : (ℳ : Set (Set (EuclideanSpace ℝ (Fin 2)))).Pairwise Disjoint := by
      intro T₁ hT₁ T₂ hT₂ hneT
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hT₁)
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hT₂)
      have hij : i ≠ j := fun h ↦ hneT (congrArg F h)
      exact (pairwise_disjoint_diskRegion m hm x₀ hij).mono (hF_sub i) (hF_sub j)
    have hcard_le : 2 * m ≤ p := by
      have hle_match : ℳ.card ≤ matchingNumber ℱ' :=
        card_le_matchingNumber_of_pairwiseDisjoint hℳ_sub hℳ_disj
      have hmatch_le : matchingNumber ℱ' ≤ p :=
        hasPQProperty_succ_two_iff_matchingNumber_le.mp hpq'
      have hcard : ℳ.card = 2 * m := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
      omega
    omega
  have hex_x : ∃ x : Convexity.StdSimplex ℝ (Fin (2 * m)), ∀ i, x ∉ A i := by
    by_contra hall
    push Not at hall
    exact h_not_univ (Set.eq_univ_iff_forall.mpr fun x ↦ Set.mem_iUnion.mpr (hall x))
  obtain ⟨x, hx⟩ := hex_x
  exact isPiercedByLines_of_subset_ball_of_forall_not_subset_diskRegion hm hball' hne' hconv' x
    fun T hT i hsub ↦ hx i ⟨T, hT, hsub⟩

/-- Extended line-piercing number bound `linePiercingNumber ℱ ≤ p / 2 + 1` for any finite family
`ℱ` of nonempty compact convex subsets of `EuclideanSpace ℝ (Fin 2)` with the `(p + 1, 2)`
property. -/
theorem linePiercingNumber_le_div_two_add_one {p : ℕ}
    {ℱ : Finset (Set (EuclideanSpace ℝ (Fin 2)))}
    (hcomp : ∀ S ∈ ℱ, IsCompact S)
    (hconv : ∀ S ∈ ℱ, Convex ℝ S)
    (hne : ∀ S ∈ ℱ, S.Nonempty)
    (hpq : HasPQProperty (p + 1) 2 ℱ) :
    linePiercingNumber ℱ ≤ ((p / 2 + 1 : ℕ) : ℕ∞) :=
  linePiercingNumber_le_of_isPiercedByLines (isPiercedByLines_div_two_add_one hcomp hconv hne hpq)

/-- Planar `(p + 1, 2)` line piercing on `ConvexBody`: every finite family `ℱ` of planar convex
bodies whose underlying sets satisfy the `(p + 1, 2)` property is pierced by `p / 2 + 1` affine
lines. -/
theorem isPiercedByLines_convexBody_div_two_add_one {p : ℕ}
    {ℱ : Finset (ConvexBody (EuclideanSpace ℝ (Fin 2)))}
    (hpq : HasPQProperty (p + 1) 2 (ℱ.map ⟨SetLike.coe, SetLike.coe_injective⟩)) :
    IsPiercedByLines (ℱ.map ⟨SetLike.coe, SetLike.coe_injective⟩) (p / 2 + 1) := by
  refine isPiercedByLines_div_two_add_one ?_ ?_ ?_ hpq
  · intro S hS
    obtain ⟨K, -, rfl⟩ := Finset.mem_map.mp hS
    exact K.isCompact
  · intro S hS
    obtain ⟨K, -, rfl⟩ := Finset.mem_map.mp hS
    exact K.convex
  · intro S hS
    obtain ⟨K, -, rfl⟩ := Finset.mem_map.mp hS
    exact K.nonempty

/-- Extended line-piercing number bound `≤ p / 2 + 1` for finite families of planar `ConvexBody`
sets satisfying the `(p + 1, 2)` property. -/
theorem linePiercingNumber_convexBody_le_div_two_add_one {p : ℕ}
    {ℱ : Finset (ConvexBody (EuclideanSpace ℝ (Fin 2)))}
    (hpq : HasPQProperty (p + 1) 2 (ℱ.map ⟨SetLike.coe, SetLike.coe_injective⟩)) :
    linePiercingNumber (ℱ.map ⟨SetLike.coe, SetLike.coe_injective⟩) ≤
      ((p / 2 + 1 : ℕ) : ℕ∞) :=
  linePiercingNumber_le_of_isPiercedByLines (isPiercedByLines_convexBody_div_two_add_one hpq)

/-- Boundary sharpness of member nonemptiness on raw `Set` families: for every `1 ≤ p`, the
singleton family `{∅}` in `EuclideanSpace ℝ (Fin 2)` consists of compact convex sets and
satisfies the `(p + 1, 2)` property, yet cannot be pierced by `p / 2 + 1` affine lines. -/
theorem not_isPiercedByLines_singleton_empty_div_two_add_one {p : ℕ} (hp : 1 ≤ p) :
    (∀ S ∈ ({∅} : Finset (Set (EuclideanSpace ℝ (Fin 2)))), IsCompact S) ∧
      (∀ S ∈ ({∅} : Finset (Set (EuclideanSpace ℝ (Fin 2)))), Convex ℝ S) ∧
      HasPQProperty (p + 1) 2 ({∅} : Finset (Set (EuclideanSpace ℝ (Fin 2)))) ∧
      ¬ IsPiercedByLines ({∅} : Finset (Set (EuclideanSpace ℝ (Fin 2)))) (p / 2 + 1) := by
  refine ⟨?_, ?_, ?_, not_isPiercedByLines_singleton_empty (p / 2 + 1)⟩
  · intro S hS
    rw [Finset.mem_singleton.mp hS]
    exact isCompact_empty
  · intro S hS
    rw [Finset.mem_singleton.mp hS]
    exact convex_empty
  · refine hasPQProperty_of_card_lt ?_
    rw [Finset.card_singleton]
    omega

end MonochromaticLinePiercing

/-! ### 3. Unconditional colorful planar line-piercing theorem -/

section ColorfulLinePiercing

private lemma exists_isPiercedByLines_of_colorful_subset_ball {k d : ℕ} (hk : 1 ≤ k)
    {ℱ' : Fin (2 * k) → Finset (Set (EuclideanSpace ℝ (Fin 2)))}
    (idx : Fin (d + 1) ↪ Fin (2 * k))
    (hcomp' : ∀ c, ∀ T ∈ ℱ' (idx c), IsCompact T)
    (hconv' : ∀ c, ∀ T ∈ ℱ' (idx c), Convex ℝ T)
    (hball' : ∀ c, ∀ T ∈ ℱ' (idx c), T ⊆ Metric.ball 0 1)
    (hne' : ∀ c, ∀ T ∈ ℱ' (idx c), T.Nonempty) :
    (∃ c : Fin (d + 1), IsPiercedByLines (ℱ' (idx c)) k) ∨
      ∃ (π : Equiv.Perm (Fin (d + 1))) (G : Fin (d + 1) → Set (EuclideanSpace ℝ (Fin 2))),
        (∀ r, G r ∈ ℱ' (idx (π r))) ∧ Pairwise (Function.onFun Disjoint G) := by
  let pad : Convexity.StdSimplex ℝ (Fin (d + 1)) → Convexity.StdSimplex ℝ (Fin (2 * k)) :=
    Convexity.StdSimplex.map idx
  have hpad_cont : Continuous pad := Convexity.StdSimplex.continuous_map ℝ idx
  have hpad_idx : ∀ (y : Convexity.StdSimplex ℝ (Fin (d + 1))) (r : Fin (d + 1)),
      (pad y).weights (idx r) = y.weights r := by
    intro y r
    dsimp [pad]
    rw [Convexity.StdSimplex.weights_map, Finsupp.mapDomain_apply_of_injective idx.injective]
  have hpad_outside : ∀ (y : Convexity.StdSimplex ℝ (Fin (d + 1))) (s : Fin (2 * k)),
      s ∉ Set.range idx → (pad y).weights s = 0 := by
    intro y s hs
    dsimp [pad]
    rw [Convexity.StdSimplex.weights_map]
    exact Finsupp.mapDomain_of_notMem_range y.weights s hs
  let A : Fin (d + 1) → Fin (d + 1) → Set (Convexity.StdSimplex ℝ (Fin (d + 1))) :=
    fun c r ↦ pad ⁻¹' { x | ∃ T ∈ ℱ' (idx c), T ⊆ diskRegion k hk x (idx r) }
  have hA_open : ∀ c r, IsOpen (A c r) := fun c r ↦
    (isOpen_setOf_exists_subset_diskRegion k hk (idx r) (hcomp' c)).preimage hpad_cont
  by_cases hex_uncov : ∃ (c : Fin (d + 1)) (y : Convexity.StdSimplex ℝ (Fin (d + 1))),
      ∀ r : Fin (d + 1), y ∉ A c r
  · left
    obtain ⟨c, y, hy⟩ := hex_uncov
    refine ⟨c, isPiercedByLines_of_subset_ball_of_forall_not_subset_diskRegion hk
      (hball' c) (hne' c) (hconv' c) (pad y) ?_⟩
    intro T hT s hsub
    by_cases hs : s ∈ Set.range idx
    · obtain ⟨r, rfl⟩ := hs
      exact hy r ⟨T, hT, hsub⟩
    · have hw0 : (pad y).weights s = 0 := hpad_outside y s hs
      rw [diskRegion_eq_empty_of_weights_eq_zero k hk (pad y) s hw0,
        Set.subset_empty_iff] at hsub
      exact Set.not_nonempty_empty (hsub ▸ hne' c T hT)
  · right
    push Not at hex_uncov
    have hKKM : ∀ c : Fin (d + 1), Convexity.StdSimplex.IsOpenKKMCover (A c) := by
      intro c
      refine Convexity.StdSimplex.isOpenKKMCover_of_iUnion_eq_univ (hA_open c)
        (Set.eq_univ_iff_forall.mpr fun y ↦ Set.mem_iUnion.mpr (hex_uncov c y)) ?_
      rintro r y hy0 ⟨T, hT, hsub⟩
      have hw0 : (pad y).weights (idx r) = 0 := (hpad_idx y r).trans hy0
      rw [diskRegion_eq_empty_of_weights_eq_zero k hk (pad y) (idx r) hw0,
        Set.subset_empty_iff] at hsub
      exact Set.not_nonempty_empty (hsub ▸ hne' c T hT)
    obtain ⟨π, y₀, hy₀⟩ := colorful_kkm_open_simplex hKKM
    choose G hG_mem hG_sub using fun r : Fin (d + 1) ↦ Set.mem_iInter.mp hy₀ r
    refine ⟨π, G, hG_mem, fun r₁ r₂ hr₁₂ ↦ ?_⟩
    exact (pairwise_disjoint_diskRegion k hk (pad y₀) (idx.injective.ne hr₁₂)).mono
      (hG_sub r₁) (hG_sub r₂)

/-- **Colorful planar line-piercing theorem**: if `ℱ : Fin (2 * k) → Finset (Set _)` is a
collection of `2 * k` finite families of compact convex subsets of `EuclideanSpace ℝ (Fin 2)`
such that every rainbow selection `F i ∈ ℱ i` (`i : Fin (2 * k)`) contains at least two distinct
indices with nonempty intersection, then some family `ℱ i` is pierced by `k` affine lines. -/
theorem exists_isPiercedByLines_of_colorful {k : ℕ}
    {ℱ : Fin (2 * k) → Finset (Set (EuclideanSpace ℝ (Fin 2)))}
    (hcomp : ∀ i, ∀ S ∈ ℱ i, IsCompact S)
    (hconv : ∀ i, ∀ S ∈ ℱ i, Convex ℝ S)
    (hinter : ∀ F : Fin (2 * k) → Set (EuclideanSpace ℝ (Fin 2)),
      (∀ i, F i ∈ ℱ i) → ∃ i j, i ≠ j ∧ (F i ∩ F j).Nonempty) :
    ∃ i : Fin (2 * k), IsPiercedByLines (ℱ i) k := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · obtain ⟨i, -⟩ := hinter Fin.elim0 (fun i ↦ Fin.elim0 i)
    exact Fin.elim0 i
  · by_cases hemp_fam : ∃ i₀ : Fin (2 * k), ℱ i₀ = ∅
    · obtain ⟨i₀, hi₀⟩ := hemp_fam
      refine ⟨i₀, ?_⟩
      rw [hi₀]
      have hdim : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by simp
      let x₀ : Convexity.StdSimplex ℝ (Fin (2 * k)) :=
        Convexity.StdSimplex.single ⟨0, by omega⟩
      exact (isPiercedByLines_iff_exists_fin hdim).mpr
        ⟨diskChordLine k hk x₀, isAffineLine_diskChordLine k hk x₀, by simp⟩
    · push Not at hemp_fam
      let NZ : Finset (Fin (2 * k)) :=
        Finset.univ.filter fun i ↦ (∅ : Set (EuclideanSpace ℝ (Fin 2))) ∉ ℱ i
      have hNZ_two : 2 ≤ NZ.card := by
        let F₀ : Fin (2 * k) → Set (EuclideanSpace ℝ (Fin 2)) := fun i ↦
          if (∅ : Set (EuclideanSpace ℝ (Fin 2))) ∈ ℱ i then ∅ else (hemp_fam i).choose
        have hF₀_mem : ∀ i, F₀ i ∈ ℱ i := by
          intro i
          dsimp only [F₀]
          split_ifs with hi
          · exact hi
          · exact (hemp_fam i).choose_spec
        obtain ⟨i₁, i₂, hi₁₂, hne₁₂⟩ := hinter F₀ hF₀_mem
        have hi₁_NZ : i₁ ∈ NZ := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ i₁, fun hemp ↦ ?_⟩
          have h0 : F₀ i₁ = ∅ := by simp [F₀, hemp]
          rw [h0, Set.empty_inter] at hne₁₂
          exact Set.not_nonempty_empty hne₁₂
        have hi₂_NZ : i₂ ∈ NZ := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ i₂, fun hemp ↦ ?_⟩
          have h0 : F₀ i₂ = ∅ := by simp [F₀, hemp]
          rw [h0, Set.inter_empty] at hne₁₂
          exact Set.not_nonempty_empty hne₁₂
        have hpair_sub : ({i₁, i₂} : Finset (Fin (2 * k))) ⊆ NZ := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx₂
          · exact hi₁_NZ
          · exact (Finset.mem_singleton.mp hx₂) ▸ hi₂_NZ
        calc
          2 = ({i₁, i₂} : Finset (Fin (2 * k))).card := (Finset.card_pair hi₁₂).symm
          _ ≤ NZ.card := Finset.card_le_card hpair_sub
      let d : ℕ := NZ.card - 1
      have hd_card : NZ.card = d + 1 := by omega
      let eNZ : Fin (d + 1) ≃ NZ := (Finset.equivFinOfCardEq hd_card).symm
      let idx : Fin (d + 1) ↪ Fin (2 * k) :=
        ⟨fun c ↦ (eNZ c).1, Subtype.val_injective.comp eNZ.injective⟩
      have hidx_notMem_empty : ∀ c : Fin (d + 1),
          (∅ : Set (EuclideanSpace ℝ (Fin 2))) ∉ ℱ (idx c) :=
        fun c ↦ (Finset.mem_filter.mp (eNZ c).2).2
      let ℱ_all : Finset (Set (EuclideanSpace ℝ (Fin 2))) := Finset.univ.biUnion ℱ
      have hcomp_all : ∀ S ∈ ℱ_all, IsCompact S := by
        intro S hS
        obtain ⟨i, -, hSi⟩ := Finset.mem_biUnion.mp hS
        exact hcomp i S hSi
      obtain ⟨e, he_cont, -, hball_all⟩ := exists_affineEquiv_image_subset_ball ℱ_all hcomp_all
      let ℱ' : Fin (2 * k) → Finset (Set (EuclideanSpace ℝ (Fin 2))) :=
        fun i ↦ mapFamily e (ℱ i)
      have hres := exists_isPiercedByLines_of_colorful_subset_ball hk (ℱ' := ℱ') idx
        (fun c T hT ↦ by
          obtain ⟨S, hS, rfl⟩ := mem_mapFamily_iff.mp hT
          exact (hcomp _ S hS).image he_cont)
        (fun c T hT ↦ by
          obtain ⟨S, hS, rfl⟩ := mem_mapFamily_iff.mp hT
          exact (hconv _ S hS).affine_image e.toAffineMap)
        (fun c T hT ↦ by
          obtain ⟨S, hS, rfl⟩ := mem_mapFamily_iff.mp hT
          exact hball_all S (Finset.mem_biUnion.mpr ⟨idx c, Finset.mem_univ _, hS⟩))
        (fun c T hT ↦ by
          obtain ⟨S, hS, rfl⟩ := mem_mapFamily_iff.mp hT
          exact (Set.nonempty_iff_ne_empty.mpr fun heq ↦ hidx_notMem_empty c (heq ▸ hS)).image e)
      rcases hres with ⟨c, hc⟩ | ⟨π, G', hG'_mem, hG'_disj⟩
      · exact ⟨idx c, (isPiercedByLines_mapFamily_affineEquiv_iff e).mp hc⟩
      · choose G hG_mem hG_eq using fun r ↦ mem_mapFamily_iff.mp (hG'_mem r)
        let F : Fin (2 * k) → Set (EuclideanSpace ℝ (Fin 2)) := fun i ↦
          if hi : i ∈ NZ then G (π.symm (eNZ.symm ⟨i, hi⟩)) else ∅
        have hF_mem : ∀ i : Fin (2 * k), F i ∈ ℱ i := by
          intro i
          dsimp only [F]
          split_ifs with hi
          · have hidx_eq : idx (π (π.symm (eNZ.symm ⟨i, hi⟩))) = i := by simp [idx]
            have hmem := hG_mem (π.symm (eNZ.symm ⟨i, hi⟩))
            rwa [hidx_eq] at hmem
          · by_contra hemp_not
            exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hemp_not⟩)
        obtain ⟨i₁, i₂, hi₁₂, hne₁₂⟩ := hinter F hF_mem
        exfalso
        by_cases hi₁ : i₁ ∈ NZ
        · by_cases hi₂ : i₂ ∈ NZ
          · let r₁ : Fin (d + 1) := π.symm (eNZ.symm ⟨i₁, hi₁⟩)
            let r₂ : Fin (d + 1) := π.symm (eNZ.symm ⟨i₂, hi₂⟩)
            have hr₁₂ : r₁ ≠ r₂ := fun heq ↦ hi₁₂ (congrArg Subtype.val
              (eNZ.symm.injective (π.symm.injective heq)))
            have hF₁ : F i₁ = G r₁ := by simp [F, hi₁, r₁]
            have hF₂ : F i₂ = G r₂ := by simp [F, hi₂, r₂]
            rw [hF₁, hF₂, ← Set.image_nonempty (f := e), Set.image_inter e.injective,
              hG_eq r₁, hG_eq r₂] at hne₁₂
            exact Set.not_disjoint_iff_nonempty_inter.mpr hne₁₂ (hG'_disj hr₁₂)
          · have hF₂ : F i₂ = ∅ := by simp [F, hi₂]
            rw [hF₂, Set.inter_empty] at hne₁₂
            exact Set.not_nonempty_empty hne₁₂
        · have hF₁ : F i₁ = ∅ := by simp [F, hi₁]
          rw [hF₁, Set.empty_inter] at hne₁₂
          exact Set.not_nonempty_empty hne₁₂

/-- Extended line-piercing number form of colorful planar line piercing: under the rainbow
pairwise-intersection hypothesis on `2 * k` finite families of compact convex planar sets, some
family `ℱ i` satisfies `linePiercingNumber (ℱ i) ≤ k`. -/
theorem exists_linePiercingNumber_le_of_colorful {k : ℕ}
    {ℱ : Fin (2 * k) → Finset (Set (EuclideanSpace ℝ (Fin 2)))}
    (hcomp : ∀ i, ∀ S ∈ ℱ i, IsCompact S)
    (hconv : ∀ i, ∀ S ∈ ℱ i, Convex ℝ S)
    (hinter : ∀ F : Fin (2 * k) → Set (EuclideanSpace ℝ (Fin 2)),
      (∀ i, F i ∈ ℱ i) → ∃ i j, i ≠ j ∧ (F i ∩ F j).Nonempty) :
    ∃ i : Fin (2 * k), linePiercingNumber (ℱ i) ≤ (k : ℕ∞) := by
  obtain ⟨i, hi⟩ := exists_isPiercedByLines_of_colorful hcomp hconv hinter
  exact ⟨i, linePiercingNumber_le_of_isPiercedByLines hi⟩

/-- `ConvexBody` specialization of colorful planar line piercing. -/
theorem exists_isPiercedByLines_convexBody_of_colorful {k : ℕ}
    {ℱ : Fin (2 * k) → Finset (ConvexBody (EuclideanSpace ℝ (Fin 2)))}
    (hinter : ∀ F : Fin (2 * k) → ConvexBody (EuclideanSpace ℝ (Fin 2)),
      (∀ i, F i ∈ ℱ i) → ∃ i j, i ≠ j ∧
        ((F i : Set (EuclideanSpace ℝ (Fin 2))) ∩
          (F j : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty) :
    ∃ i : Fin (2 * k),
      IsPiercedByLines ((ℱ i).map ⟨SetLike.coe, SetLike.coe_injective⟩) k := by
  let ℱs : Fin (2 * k) → Finset (Set (EuclideanSpace ℝ (Fin 2))) :=
    fun i ↦ (ℱ i).map ⟨SetLike.coe, SetLike.coe_injective⟩
  refine exists_isPiercedByLines_of_colorful (ℱ := ℱs) ?_ ?_ ?_
  · intro i S hS
    obtain ⟨K, -, rfl⟩ := Finset.mem_map.mp hS
    exact K.isCompact
  · intro i S hS
    obtain ⟨K, -, rfl⟩ := Finset.mem_map.mp hS
    exact K.convex
  · intro F hF
    have hex : ∀ i, ∃ K ∈ ℱ i, (K : Set (EuclideanSpace ℝ (Fin 2))) = F i :=
      fun i ↦ Finset.mem_map.mp (hF i)
    choose K hK_mem hK_eq using hex
    obtain ⟨i, j, hij, hne⟩ := hinter K hK_mem
    exact ⟨i, j, hij, hK_eq i ▸ hK_eq j ▸ hne⟩

/-- Extended line-piercing number bound `≤ k` for colorful families of planar `ConvexBody`
sets. -/
theorem exists_linePiercingNumber_convexBody_le_of_colorful {k : ℕ}
    {ℱ : Fin (2 * k) → Finset (ConvexBody (EuclideanSpace ℝ (Fin 2)))}
    (hinter : ∀ F : Fin (2 * k) → ConvexBody (EuclideanSpace ℝ (Fin 2)),
      (∀ i, F i ∈ ℱ i) → ∃ i j, i ≠ j ∧
        ((F i : Set (EuclideanSpace ℝ (Fin 2))) ∩
          (F j : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty) :
    ∃ i : Fin (2 * k),
      linePiercingNumber ((ℱ i).map ⟨SetLike.coe, SetLike.coe_injective⟩) ≤ (k : ℕ∞) := by
  obtain ⟨i, hi⟩ := exists_isPiercedByLines_convexBody_of_colorful hinter
  exact ⟨i, linePiercingNumber_le_of_isPiercedByLines hi⟩

end ColorfulLinePiercing

end Papers.arxiv_2303_16240
