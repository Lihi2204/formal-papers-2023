module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jason Vander Woude, Peter Dixon, A. Pavan,
   Jamie Radcliffe, N. V. Vinodchandran, "Neighborhood Variants of the KKM Lemma, Lebesgue
   Covering Theorem, and Sperner's Lemma on the Cube", arXiv:2306.12593v1,
   https://arxiv.org/abs/2306.12593v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_12593.Defs
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic.Linarith

/-!
# Equivalence of KKM-Lebesgue, Lebesgue Covering, and Cubical KKM

This module formalizes the equivalence between the finite SLKKM coloring theorem
(`kkm_lebesgue_theorem`), the Lebesgue covering theorem (`lebesgue_covering_theorem`), and the
cubical KKM lemma (`cubical_kkm_lemma`), following the introduction and appendix proofs of
Vander Woude, Dixon, Pavan, Radcliffe, and Vinodchandran, *Neighborhood Variants of the KKM Lemma,
Lebesgue Covering Theorem, and Sperner's Lemma on the Cube* (`arXiv:2306.12593`).

## Main declarations

- `kkm_lebesgue_implies_cubical_kkm`: derives the cubical KKM lemma from the KKM-Lebesgue theorem
  via lexicographic minimum selection inside each point's smallest enclosing face.
- `kkm_lebesgue_implies_lebesgue_covering_fin`, `kkm_lebesgue_implies_lebesgue_covering`:
  derives the Lebesgue covering theorem (both `Fin N`-indexed and arbitrary `[Finite ι]`) from
  the KKM-Lebesgue theorem via minimal-index coloring.
- `lebesgue_covering_implies_kkm_lebesgue`: derives the KKM-Lebesgue theorem from the Lebesgue
  covering theorem via clamping on the centered cube `[-1 / 2, 1 / 2]^d`, extension to
  `[-1 / 2 - ε, 1 / 2 + ε]^d`, and rescaling back to `[0, 1]^d`.
- `cubical_kkm_implies_open_nhd_multiplicity`: shows for any (possibly infinite) SLKKM coloring
  that the cubical KKM lemma produces a point every open neighborhood of which meets at least
  `d + 1` colors.
- `cubical_kkm_implies_kkm_lebesgue`: derives the KKM-Lebesgue theorem from the cubical KKM lemma
  by projecting colors to Boolean vertices and taking closures of finite unions.
- `kkm_lebesgue_theorem`, `kkm_lebesgue_theorem_finset`, `lebesgue_covering_theorem`,
  `lebesgue_covering_theorem_fin`, `lebesgue_covering_theorem_finset`, `cubical_kkm_lemma`,
  `cubical_kkm_lemma_finset`: unconditional proofs under standard Lean axioms (`propext`,
  `Classical.choice`, `Quot.sound`), together with `not_kkm_lebesgue_id` showing finiteness
  cannot be omitted.
-/

public section

namespace Papers.arxiv_2306_12593

open Set CubicalKKM

section EquivalenceImplications

/-- **KKM-Lebesgue implies Cubical KKM**: given a KKM-Lebesgue theorem in dimension `d`, every
cubical KKM cover of `[0, 1]^d` has a point belonging to at least `d + 1` sets of the cover. -/
theorem kkm_lebesgue_implies_cubical_kkm {d : ℕ}
    (hKKMLeb : ∀ {C : Type} {χ : unitCube d → C},
      IsFiniteSLKKMColoring (unitCube d) χ →
      ∃ p ∈ unitCube d,
        (d + 1 : ℕ∞) ≤ {c : C | p ∈ closure (Subtype.val '' (χ ⁻¹' {c}))}.encard)
    {C : (Fin d → Bool) → Set (Fin d → ℝ)} (hC : IsKKMCover C) :
    ∃ p ∈ unitCube d, (d + 1 : ℕ∞) ≤ {v : Fin d → Bool | p ∈ C v}.encard := by
  classical
  rcases isKKMCover_iff.mp hC with ⟨hC_closed, hC_cov⟩
  let S : unitCube d → Finset (Lex (Fin d → Bool)) := fun x ↦
    (Finset.univ.filter fun v : Fin d → Bool ↦
      vertexVec v ∈ smallestFace x.1 ∧ x.1 ∈ C v).image toLex
  have hS_ne : ∀ x : unitCube d, (S x).Nonempty := by
    intro x
    have hx_sub := hC_cov (smallestFace x.1) (isCubeFace_smallestFace x.1)
    obtain ⟨v, hv_face, hxv⟩ := Set.mem_iUnion₂.mp (hx_sub (mem_smallestFace_self x.2))
    exact ⟨toLex v, Finset.mem_image_of_mem toLex (Finset.mem_filter.mpr
      ⟨Finset.mem_univ v, hv_face, hxv⟩)⟩
  let χ : unitCube d → (Fin d → Bool) := fun x ↦ ofLex ((S x).min' (hS_ne x))
  have hχ_prop : ∀ x : unitCube d, vertexVec (χ x) ∈ smallestFace x.1 ∧ x.1 ∈ C (χ x) := by
    intro x
    have hmem := Finset.min'_mem (S x) (hS_ne x)
    rcases Finset.mem_image.mp hmem with ⟨v, hv_filt, hv_eq⟩
    have hv_spec := (Finset.mem_filter.mp hv_filt).2
    have hveq : χ x = v := by
      dsimp only [χ]
      rw [← hv_eq, ofLex_toLex]
    exact hveq ▸ hv_spec
  have hχ_fin : IsFiniteSLKKMColoring (unitCube d) χ := by
    refine isFiniteSLKKMColoring_iff.mpr
      ⟨inferInstance, isSLKKMColoring_iff.mpr fun x y hxy hEq ↦ ?_⟩
    obtain ⟨F₀, F₁, hOpp, hxF₀, hyF₁⟩ := onOppositeFaces_iff_exists_oppositeFaces.mp hxy
    have hsub₀ : smallestFace x.1 ⊆ F₀ :=
      smallestFace_subset_of_mem (isCubeFace_of_oppositeFaces_left hOpp) hxF₀
    have hsub₁ : smallestFace y.1 ⊆ F₁ :=
      smallestFace_subset_of_mem (isCubeFace_of_oppositeFaces_right hOpp) hyF₁
    have hv₀ : vertexVec (χ x) ∈ F₀ := hsub₀ (hχ_prop x).1
    have hv₁ : vertexVec (χ x) ∈ F₁ := hEq ▸ hsub₁ (hχ_prop y).1
    exact Set.disjoint_left.mp (disjoint_of_oppositeFaces hOpp) hv₀ hv₁
  obtain ⟨p, hp, hcard⟩ := hKKMLeb hχ_fin
  refine ⟨p, hp, le_trans hcard (Set.encard_le_encard fun v hv ↦ ?_)⟩
  have hsub : Subtype.val '' (χ ⁻¹' {v}) ⊆ C v := by
    rintro _ ⟨x, hx, rfl⟩
    have hveq : χ x = v := hx
    exact hveq ▸ (hχ_prop x).2
  exact closure_minimal hsub (hC_closed v) hv

/-- **KKM-Lebesgue implies Lebesgue Covering (`Fin N`-indexed)**: given a KKM-Lebesgue theorem in
dimension `d`, every `Fin N`-indexed Lebesgue cover of `[0, 1]^d` has a point belonging to at
least `d + 1` sets of the cover. -/
theorem kkm_lebesgue_implies_lebesgue_covering_fin {d N : ℕ}
    (hKKMLeb : ∀ {C : Type} {χ : unitCube d → C},
      IsFiniteSLKKMColoring (unitCube d) χ →
      ∃ p ∈ unitCube d,
        (d + 1 : ℕ∞) ≤ {c : C | p ∈ closure (Subtype.val '' (χ ⁻¹' {c}))}.encard)
    {C : Fin N → Set (Fin d → ℝ)} (hC : IsLebesgueCover C) :
    ∃ p ∈ unitCube d, (d + 1 : ℕ∞) ≤ {n : Fin N | p ∈ C n}.encard := by
  classical
  rcases isLebesgueCover_iff.mp hC with ⟨hC_closed, hC_cov, hC_opp⟩
  let S : unitCube d → Finset (Fin N) := fun x ↦ Finset.univ.filter fun n : Fin N ↦ x.1 ∈ C n
  have hS_ne : ∀ x : unitCube d, (S x).Nonempty := by
    intro x
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (hC_cov x.2)
    exact ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_univ n, hn⟩⟩
  let χ : unitCube d → Fin N := fun x ↦ (S x).min' (hS_ne x)
  have hχ_mem : ∀ x : unitCube d, x.1 ∈ C (χ x) := fun x ↦
    (Finset.mem_filter.mp (Finset.min'_mem (S x) (hS_ne x))).2
  have hχ_fin : IsFiniteSLKKMColoring (unitCube d) χ := by
    refine isFiniteSLKKMColoring_iff.mpr
      ⟨inferInstance, isSLKKMColoring_iff.mpr fun x y hxy hEq ↦ ?_⟩
    exact hC_opp (χ x) x.1 (hχ_mem x) y.1 (hEq ▸ hχ_mem y) hxy
  obtain ⟨p, hp, hcard⟩ := hKKMLeb hχ_fin
  refine ⟨p, hp, le_trans hcard (Set.encard_le_encard fun n hn ↦ ?_)⟩
  have hsub : Subtype.val '' (χ ⁻¹' {n}) ⊆ C n := by
    rintro _ ⟨x, hx, rfl⟩
    have hneq : χ x = n := hx
    exact hneq ▸ hχ_mem x
  exact closure_minimal hsub (hC_closed n) hn

/-- **KKM-Lebesgue implies Lebesgue Covering (`[Finite ι]`-indexed)**: generalization of
`kkm_lebesgue_implies_lebesgue_covering_fin` to arbitrary finite index types `ι`. -/
theorem kkm_lebesgue_implies_lebesgue_covering {d : ℕ}
    (hKKMLeb : ∀ {C : Type} {χ : unitCube d → C},
      IsFiniteSLKKMColoring (unitCube d) χ →
      ∃ p ∈ unitCube d,
        (d + 1 : ℕ∞) ≤ {c : C | p ∈ closure (Subtype.val '' (χ ⁻¹' {c}))}.encard)
    {ι : Type*} [Finite ι] {C : ι → Set (Fin d → ℝ)} (hC : IsLebesgueCover C) :
    ∃ p ∈ unitCube d, (d + 1 : ℕ∞) ≤ {i : ι | p ∈ C i}.encard := by
  obtain ⟨N, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  rcases isLebesgueCover_iff.mp hC with ⟨hC_closed, hC_cov, hC_opp⟩
  have hC'_cov : unitCube d ⊆ ⋃ n : Fin N, C (e.symm n) := by
    intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hC_cov hx)
    exact Set.mem_iUnion.mpr ⟨e i, by simpa using hi⟩
  have hC' : IsLebesgueCover (fun n : Fin N ↦ C (e.symm n)) :=
    isLebesgueCover_iff.mpr
      ⟨fun n ↦ hC_closed (e.symm n), hC'_cov, fun n ↦ hC_opp (e.symm n)⟩
  obtain ⟨p, hp, hcard⟩ := kkm_lebesgue_implies_lebesgue_covering_fin hKKMLeb hC'
  refine ⟨p, hp, ?_⟩
  have himg : e.symm '' {n : Fin N | p ∈ C (e.symm n)} = {i : ι | p ∈ C i} := by
    ext i
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    exact ⟨fun ⟨n, hn, hni⟩ ↦ hni ▸ hn, fun hi ↦ ⟨e i, by simpa using hi, by simp⟩⟩
  rw [← himg, e.symm.injective.encard_image]
  exact hcard

private noncomputable def clampCentered1D (t : ℝ) : ℝ :=
  max (-1 / 2) (min (1 / 2) t)

private lemma continuous_clampCentered1D : Continuous clampCentered1D :=
  continuous_const.max (continuous_const.min continuous_id)

private lemma clampCentered1D_mem (t : ℝ) :
    -1 / 2 ≤ clampCentered1D t ∧ clampCentered1D t ≤ 1 / 2 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

private lemma clampCentered1D_eq_neg_half {t : ℝ} (ht : t ≤ -1 / 2) :
    clampCentered1D t = -1 / 2 := by
  rw [clampCentered1D, min_eq_right (le_trans ht (by norm_num)), max_eq_left ht]

private lemma clampCentered1D_eq_half {t : ℝ} (ht : 1 / 2 ≤ t) :
    clampCentered1D t = 1 / 2 := by
  rw [clampCentered1D, min_eq_left ht, max_eq_right (by norm_num)]

private noncomputable def clampCentered {d : ℕ} (y : Fin d → ℝ) : Fin d → ℝ :=
  fun i ↦ clampCentered1D (y i)

private lemma continuous_clampCentered {d : ℕ} : Continuous (@clampCentered d) :=
  continuous_pi fun i ↦ continuous_clampCentered1D.comp (continuous_apply i)

private lemma clampCentered_mem {d : ℕ} (y : Fin d → ℝ) : clampCentered y ∈ centeredCube d :=
  mem_centeredCube_iff.mpr fun i ↦ clampCentered1D_mem (y i)

private noncomputable def extCube (d : ℕ) (ε : ℝ) : Set (Fin d → ℝ) :=
  Set.Icc (fun _ ↦ (-1 / 2 - ε : ℝ)) (fun _ ↦ (1 / 2 + ε : ℝ))

private lemma mem_extCube_iff {d : ℕ} {ε : ℝ} {y : Fin d → ℝ} :
    y ∈ extCube d ε ↔ ∀ i : Fin d, -1 / 2 - ε ≤ y i ∧ y i ≤ 1 / 2 + ε := by
  rw [extCube, Set.mem_Icc, Pi.le_def, Pi.le_def]
  exact ⟨fun h i ↦ ⟨h.1 i, h.2 i⟩, fun h ↦ ⟨fun i ↦ (h i).1, fun i ↦ (h i).2⟩⟩

private noncomputable def unitToExt {d : ℕ} (ε : ℝ) (x : Fin d → ℝ) : Fin d → ℝ :=
  fun i ↦ (1 + 2 * ε) * x i - (1 / 2 + ε)

private lemma continuous_unitToExt {d : ℕ} (ε : ℝ) : Continuous (@unitToExt d ε) :=
  continuous_pi fun i ↦ (continuous_const.mul (continuous_apply i)).sub continuous_const

private lemma unitToExt_mem_extCube {d : ℕ} {ε : ℝ} (hε : 0 < ε) {x : Fin d → ℝ}
    (hx : x ∈ unitCube d) : unitToExt ε x ∈ extCube d ε := by
  refine mem_extCube_iff.mpr fun i ↦ ?_
  have hxi := mem_unitCube_iff.mp hx i
  have hpos : 0 < 1 + 2 * ε := by linarith
  dsimp only [unitToExt]
  constructor
  · nlinarith
  · nlinarith

private lemma lebesgue_covering_implies_kkm_lebesgue_at_eps {d : ℕ} (ε : ℝ) (hε : 0 < ε)
    (hLeb : ∀ {ι : Type} [Finite ι] {K : ι → Set (Fin d → ℝ)},
      IsLebesgueCover K → ∃ q ∈ unitCube d, (d + 1 : ℕ∞) ≤ {i : ι | q ∈ K i}.encard)
    {C : Type*} {χ : unitCube d → C} (hχ : IsFiniteSLKKMColoring (unitCube d) χ) :
    ∃ p ∈ unitCube d,
      (d + 1 : ℕ∞) ≤ {c : C | p ∈ closure (Subtype.val '' (χ ⁻¹' {c}))}.encard := by
  classical
  have : Finite C := hχ.finite
  have hχ_sl : IsSLKKMColoring (unitCube d) χ := hχ.isSLKKMColoring
  let χc : centeredCube d → C := fun y ↦
    χ ⟨centeredToUnit y.1, mem_unitCube_centeredToUnit_iff.mpr y.2⟩
  let γ : extCube d ε → C := fun y ↦ χc ⟨clampCentered y.1, clampCentered_mem y.1⟩
  let X : C → Set (Fin d → ℝ) := fun c ↦ Subtype.val '' (χc ⁻¹' {c})
  let Y : C → Set (Fin d → ℝ) := fun c ↦ Subtype.val '' (γ ⁻¹' {c})
  have h_no_both : ∀ c : C, ∀ i : Fin d,
      ¬ ((∃ y₀ ∈ Y c, y₀ i ≤ -1 / 2) ∧ (∃ y₁ ∈ Y c, 1 / 2 ≤ y₁ i)) := by
    rintro c i ⟨⟨_, ⟨z₀, hz₀, rfl⟩, hz₀_le⟩, ⟨_, ⟨z₁, hz₁, rfl⟩, hz₁_ge⟩⟩
    let x₀ : unitCube d :=
      ⟨centeredToUnit (clampCentered z₀.1),
        mem_unitCube_centeredToUnit_iff.mpr (clampCentered_mem z₀.1)⟩
    let x₁ : unitCube d :=
      ⟨centeredToUnit (clampCentered z₁.1),
        mem_unitCube_centeredToUnit_iff.mpr (clampCentered_mem z₁.1)⟩
    have h0 : x₀.1 i = 0 := by
      dsimp only [x₀]
      rw [centeredToUnit_apply]
      change clampCentered1D (z₀.1 i) + 1 / 2 = 0
      rw [clampCentered1D_eq_neg_half hz₀_le]
      ring
    have h1 : x₁.1 i = 1 := by
      dsimp only [x₁]
      rw [centeredToUnit_apply]
      change clampCentered1D (z₁.1 i) + 1 / 2 = 1
      rw [clampCentered1D_eq_half hz₁_ge]
      ring
    have hne := hχ_sl.ne_of_coord_zero_one x₀.2 x₁.2 h0 h1
    exact hne (hz₀.trans hz₁.symm)
  have h_cl_side : ∀ c : C, ∀ i : Fin d,
      (∀ y ∈ closure (Y c), -1 / 2 ≤ y i) ∨ (∀ y ∈ closure (Y c), y i ≤ 1 / 2) := by
    intro c i
    by_cases h0 : ∀ y ∈ Y c, -1 / 2 ≤ y i
    · left
      exact closure_minimal (fun y hy ↦ h0 y hy) (isClosed_le continuous_const (continuous_apply i))
    · right
      push Not at h0
      obtain ⟨y₀, hy₀, hy₀_lt⟩ := h0
      have h1 : ∀ y ∈ Y c, y i ≤ 1 / 2 := by
        intro y hy
        by_contra hgt
        exact h_no_both c i ⟨⟨y₀, hy₀, hy₀_lt.le⟩, ⟨y, hy, (not_le.mp hgt).le⟩⟩
      exact closure_minimal (fun y hy ↦ h1 y hy) (isClosed_le (continuous_apply i) continuous_const)
  let K_col : C → Set (Fin d → ℝ) := fun c ↦ unitToExt ε ⁻¹' closure (Y c)
  obtain ⟨N, ⟨e⟩⟩ := Finite.exists_equiv_fin C
  let K : Fin N → Set (Fin d → ℝ) := fun n ↦ K_col (e.symm n)
  have hK_leb : IsLebesgueCover K := by
    refine isLebesgueCover_iff.mpr ⟨fun n ↦ ?_, fun x hx ↦ ?_, fun n x hx x' hx' hOpp ↦ ?_⟩
    · exact isClosed_closure.preimage (continuous_unitToExt ε)
    · let y : extCube d ε := ⟨unitToExt ε x, unitToExt_mem_extCube hε hx⟩
      refine Set.mem_iUnion.mpr ⟨e (γ y), ?_⟩
      change unitToExt ε x ∈ closure (Y (e.symm (e (γ y))))
      rw [e.symm_apply_apply]
      exact subset_closure ⟨y, rfl, rfl⟩
    · rcases onOppositeFaces_iff.mp hOpp with ⟨_, _, i, ⟨hx0, hx'1⟩ | ⟨hx1, hx'0⟩⟩
      · have hy0 : unitToExt ε x i = -1 / 2 - ε := by
          simp only [unitToExt, hx0]; ring
        have hy1 : unitToExt ε x' i = 1 / 2 + ε := by
          simp only [unitToExt, hx'1, mul_one]; ring
        rcases h_cl_side (e.symm n) i with hge | hle
        · linarith [hge (unitToExt ε x) hx]
        · linarith [hle (unitToExt ε x') hx']
      · have hy1 : unitToExt ε x i = 1 / 2 + ε := by
          simp only [unitToExt, hx1, mul_one]; ring
        have hy0 : unitToExt ε x' i = -1 / 2 - ε := by
          simp only [unitToExt, hx'0]; ring
        rcases h_cl_side (e.symm n) i with hge | hle
        · linarith [hge (unitToExt ε x') hx']
        · linarith [hle (unitToExt ε x) hx]
  obtain ⟨q, _, hcard⟩ := hLeb hK_leb
  let q_ext : Fin d → ℝ := unitToExt ε q
  have hsubclaim : ∀ c : C, q_ext ∈ closure (Y c) →
      clampCentered q_ext ∈ closure (X c) := by
    intro c hqY
    have himg : clampCentered '' Y c ⊆ X c := by
      rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨⟨clampCentered z.1, clampCentered_mem z.1⟩, hz, rfl⟩
    exact closure_mono himg
      (image_closure_subset_closure_image continuous_clampCentered ⟨q_ext, hqY, rfl⟩)
  let p : Fin d → ℝ := centeredToUnit (clampCentered q_ext)
  have hp_cube : p ∈ unitCube d :=
    mem_unitCube_centeredToUnit_iff.mpr (clampCentered_mem q_ext)
  have hcont_c2u : Continuous (@centeredToUnit d) := by
    have heq : (@centeredToUnit d) = fun y i ↦ y i + 1 / 2 := funext centeredToUnit_def
    rw [heq]
    exact continuous_pi fun i ↦ (continuous_apply i).add continuous_const
  refine ⟨p, hp_cube, ?_⟩
  have h_e_card :
      (d + 1 : ℕ∞) ≤ {c : C | q_ext ∈ closure (Y c)}.encard := by
    have himg : e.symm '' {n : Fin N | q ∈ K n} = {c : C | q_ext ∈ closure (Y c)} := by
      ext c
      simp only [Set.mem_image, Set.mem_ofPred_eq, K, K_col, Set.mem_preimage]
      refine ⟨fun ⟨n, hn, hnc⟩ ↦ hnc ▸ hn, fun hc ↦ ⟨e c, ?_, by simp⟩⟩
      simpa [q_ext] using hc
    rw [← himg, e.symm.injective.encard_image]
    exact hcard
  refine le_trans h_e_card (Set.encard_le_encard fun c hc ↦ ?_)
  have himg_u : centeredToUnit '' X c ⊆ Subtype.val '' (χ ⁻¹' {c}) := by
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨⟨centeredToUnit y.1, mem_unitCube_centeredToUnit_iff.mpr y.2⟩, hy, rfl⟩
  exact closure_mono himg_u
    (image_closure_subset_closure_image hcont_c2u ⟨clampCentered q_ext, hsubclaim c hc, rfl⟩)

/-- **Lebesgue Covering implies KKM-Lebesgue**: given a Lebesgue covering theorem in dimension `d`,
every finite SLKKM coloring of `[0, 1]^d` has a point belonging to the closure of at least `d + 1`
color classes. -/
theorem lebesgue_covering_implies_kkm_lebesgue {d : ℕ}
    (hLeb : ∀ {ι : Type} [Finite ι] {K : ι → Set (Fin d → ℝ)},
      IsLebesgueCover K → ∃ q ∈ unitCube d, (d + 1 : ℕ∞) ≤ {i : ι | q ∈ K i}.encard)
    {C : Type*} {χ : unitCube d → C} (hχ : IsFiniteSLKKMColoring (unitCube d) χ) :
    ∃ p ∈ unitCube d,
      (d + 1 : ℕ∞) ≤ {c : C | p ∈ closure (Subtype.val '' (χ ⁻¹' {c}))}.encard :=
  lebesgue_covering_implies_kkm_lebesgue_at_eps 1 zero_lt_one hLeb hχ

/-- **Lebesgue Covering (`Fin N`) implies KKM-Lebesgue**: variant accepting the `Fin N`-indexed
Lebesgue covering hypothesis directly. -/
theorem lebesgue_covering_fin_implies_kkm_lebesgue {d : ℕ}
    (hLeb : ∀ {N : ℕ} {K : Fin N → Set (Fin d → ℝ)},
      IsLebesgueCover K → ∃ q ∈ unitCube d, (d + 1 : ℕ∞) ≤ {n : Fin N | q ∈ K n}.encard)
    {C : Type*} {χ : unitCube d → C} (hχ : IsFiniteSLKKMColoring (unitCube d) χ) :
    ∃ p ∈ unitCube d,
      (d + 1 : ℕ∞) ≤ {c : C | p ∈ closure (Subtype.val '' (χ ⁻¹' {c}))}.encard := by
  refine lebesgue_covering_implies_kkm_lebesgue (fun {ι} _ K hK ↦ ?_) hχ
  obtain ⟨N, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  rcases isLebesgueCover_iff.mp hK with ⟨hK_closed, hK_cov, hK_opp⟩
  have hK'_cov : unitCube d ⊆ ⋃ n : Fin N, K (e.symm n) := by
    intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hK_cov hx)
    exact Set.mem_iUnion.mpr ⟨e i, by simpa using hi⟩
  have hK' : IsLebesgueCover (fun n : Fin N ↦ K (e.symm n)) :=
    isLebesgueCover_iff.mpr
      ⟨fun n ↦ hK_closed (e.symm n), hK'_cov, fun n ↦ hK_opp (e.symm n)⟩
  obtain ⟨q, hq, hcard⟩ := hLeb hK'
  refine ⟨q, hq, ?_⟩
  have himg : e.symm '' {n : Fin N | q ∈ K (e.symm n)} = {i : ι | q ∈ K i} := by
    ext i
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    exact ⟨fun ⟨n, hn, hni⟩ ↦ hni ▸ hn, fun hi ↦ ⟨e i, by simpa using hi, by simp⟩⟩
  rw [← himg, e.symm.injective.encard_image]
  exact hcard

private noncomputable def vertexProj {d : ℕ} {C : Type*} (χ : unitCube d → C) (c : C)
    (i : Fin d) : Bool :=
  by classical exact decide (∃ x : unitCube d, x.1 i = 1 ∧ χ x = c)

private lemma isKKMCover_closure_vertexProj {d : ℕ} {C : Type*} {χ : unitCube d → C}
    (hχ : IsSLKKMColoring (unitCube d) χ) :
    IsKKMCover (fun v : Fin d → Bool ↦
      closure (Subtype.val '' ((vertexProj χ ∘ χ) ⁻¹' {v}))) := by
  classical
  let f : C → (Fin d → Bool) := vertexProj χ
  let ζ : unitCube d → (Fin d → Bool) := f ∘ χ
  refine isKKMCover_iff.mpr ⟨fun _ ↦ isClosed_closure, fun F hF x hxF ↦ ?_⟩
  rcases isCubeFace_iff.mp hF with ⟨S, hS, rfl⟩
  have hx_cube : x ∈ unitCube d := isCubeFace_subset_unitCube (isCubeFace_iff.mpr ⟨S, hS, rfl⟩) hxF
  let x_sub : unitCube d := ⟨x, hx_cube⟩
  let c : C := χ x_sub
  let v₀ : Fin d → Bool := ζ x_sub
  have hv₀_face : vertexVec v₀ ∈ Set.pi Set.univ S := by
    intro i _
    have hxi : x i ∈ S i := hxF i trivial
    have hfi : vertexVec (f c) i ∈ S i := by
      rcases hS i with h0 | h1 | hI
      · have hx0 : x i = 0 := Set.mem_singleton_iff.mp (h0 ▸ hxi)
        have hnot1 : ¬ ∃ y : unitCube d, y.1 i = 1 ∧ χ y = c := by
          rintro ⟨y, hy1, hyc⟩
          exact hχ.ne_of_coord_zero_one hx_cube y.2 hx0 hy1 hyc.symm
        have hf_false : f c i = false := by
          dsimp only [f, vertexProj]
          exact decide_eq_false hnot1
        rw [vertexVec_apply, hf_false, h0]
        simp
      · have hx1 : x i = 1 := Set.mem_singleton_iff.mp (h1 ▸ hxi)
        have hex1 : ∃ y : unitCube d, y.1 i = 1 ∧ χ y = c := ⟨x_sub, hx1, rfl⟩
        have hf_true : f c i = true := by
          dsimp only [f, vertexProj]
          exact decide_eq_true hex1
        rw [vertexVec_apply, hf_true, h1]
        simp
      · rw [hI]
        exact mem_unitCube_iff.mp (vertexVec_mem_unitCube (f c)) i
    simpa only [v₀, ζ, Function.comp_apply, c] using hfi
  refine Set.mem_iUnion₂.mpr ⟨v₀, hv₀_face, ?_⟩
  exact subset_closure ⟨x_sub, rfl, rfl⟩

/-- **Cubical KKM implies open-neighborhood multiplicity (no finiteness needed)**: given the
cubical KKM lemma in dimension `d` and an arbitrary (possibly infinite-color) SLKKM coloring
`χ : unitCube d → C`, there exists a point `p ∈ [0, 1]^d` such that every open set `U`
containing `p` intersects at least `d + 1` distinct color classes of `χ`. -/
theorem cubical_kkm_implies_open_nhd_multiplicity {d : ℕ}
    (hKKM : ∀ {K : (Fin d → Bool) → Set (Fin d → ℝ)},
      IsKKMCover K → ∃ p ∈ unitCube d, (d + 1 : ℕ∞) ≤ {v : Fin d → Bool | p ∈ K v}.encard)
    {C : Type*} {χ : unitCube d → C} (hχ : IsSLKKMColoring (unitCube d) χ) :
    ∃ p ∈ unitCube d, ∀ U : Set (Fin d → ℝ), IsOpen U → p ∈ U →
      (d + 1 : ℕ∞) ≤ {c : C | ∃ x : unitCube d, x.1 ∈ U ∧ χ x = c}.encard := by
  let f : C → (Fin d → Bool) := vertexProj χ
  let ζ : unitCube d → (Fin d → Bool) := f ∘ χ
  let K : (Fin d → Bool) → Set (Fin d → ℝ) := fun v ↦ closure (Subtype.val '' (ζ ⁻¹' {v}))
  obtain ⟨p, hp, hcard⟩ := hKKM (isKKMCover_closure_vertexProj hχ)
  refine ⟨p, hp, fun U hU_open hpU ↦ ?_⟩
  have hsub : {v : Fin d → Bool | p ∈ K v} ⊆
      f '' {c : C | ∃ x : unitCube d, x.1 ∈ U ∧ χ x = c} := by
    intro v hv
    obtain ⟨_, hyU, x, hxζ, rfl⟩ := mem_closure_iff.mp hv U hU_open hpU
    have hfx : f (χ x) = v := hxζ
    exact ⟨χ x, ⟨x, hyU, rfl⟩, hfx⟩
  exact le_trans hcard (le_trans (Set.encard_le_encard hsub) (Set.encard_image_le f _))

/-- **Cubical KKM implies KKM-Lebesgue**: given the cubical KKM lemma in dimension `d`, every
finite SLKKM coloring of `[0, 1]^d` has a point belonging to the closure of at least `d + 1`
color classes. -/
theorem cubical_kkm_implies_kkm_lebesgue {d : ℕ}
    (hKKM : ∀ {K : (Fin d → Bool) → Set (Fin d → ℝ)},
      IsKKMCover K → ∃ p ∈ unitCube d, (d + 1 : ℕ∞) ≤ {v : Fin d → Bool | p ∈ K v}.encard)
    {C : Type*} {χ : unitCube d → C} (hχ : IsFiniteSLKKMColoring (unitCube d) χ) :
    ∃ p ∈ unitCube d,
      (d + 1 : ℕ∞) ≤ {c : C | p ∈ closure (Subtype.val '' (χ ⁻¹' {c}))}.encard := by
  have : Finite C := hχ.finite
  let f : C → (Fin d → Bool) := vertexProj χ
  let ζ : unitCube d → (Fin d → Bool) := f ∘ χ
  let K : (Fin d → Bool) → Set (Fin d → ℝ) := fun v ↦ closure (Subtype.val '' (ζ ⁻¹' {v}))
  obtain ⟨p, hp, hcard⟩ := hKKM (isKKMCover_closure_vertexProj hχ.isSLKKMColoring)
  refine ⟨p, hp, ?_⟩
  have hsub : {v : Fin d → Bool | p ∈ K v} ⊆
      f '' {c : C | p ∈ closure (Subtype.val '' (χ ⁻¹' {c}))} := by
    intro v hv
    have hpre : Subtype.val '' (ζ ⁻¹' {v}) =
        ⋃ c ∈ f ⁻¹' {v}, Subtype.val '' (χ ⁻¹' {c}) := by
      ext y
      simp only [Set.mem_image, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion,
        exists_prop, ζ, Function.comp_apply]
      constructor
      · rintro ⟨x, hfx, rfl⟩
        exact ⟨χ x, hfx, x, rfl, rfl⟩
      · rintro ⟨c, hfc, x, hxc, rfl⟩
        exact ⟨x, hxc ▸ hfc, rfl⟩
    have hKv_eq : K v = ⋃ c ∈ f ⁻¹' {v}, closure (Subtype.val '' (χ ⁻¹' {c})) := by
      dsimp only [K]
      rw [hpre, (Set.toFinite (f ⁻¹' {v})).closure_biUnion]
    have hv' : p ∈ K v := hv
    rw [hKv_eq] at hv'
    obtain ⟨c, hfc, hpc⟩ := Set.mem_iUnion₂.mp hv'
    exact ⟨c, hpc, hfc⟩
  exact le_trans hcard (le_trans (Set.encard_le_encard hsub) (Set.encard_image_le f _))

end EquivalenceImplications

section ClassicalTheorems

/-- **KKM-Lebesgue Theorem**: every finite SLKKM coloring of `[0, 1]^d` admits a point
`p ∈ [0, 1]^d` belonging to the closure of at least `d + 1` color classes. -/
theorem kkm_lebesgue_theorem {d : ℕ} {C : Type*} {χ : unitCube d → C}
    (hχ : IsFiniteSLKKMColoring (unitCube d) χ) :
    ∃ p ∈ unitCube d,
      (d + 1 : ℕ∞) ≤ {c : C | p ∈ closure (Subtype.val '' (χ ⁻¹' {c}))}.encard :=
  lebesgue_covering_implies_kkm_lebesgue CubicalKKM.lebesgue_covering_theorem hχ

/-- `Finset` form of `kkm_lebesgue_theorem`. -/
theorem kkm_lebesgue_theorem_finset {d : ℕ} {C : Type*} {χ : unitCube d → C}
    (hχ : IsFiniteSLKKMColoring (unitCube d) χ) :
    ∃ p ∈ unitCube d, ∃ s : Finset C,
      d + 1 ≤ s.card ∧ ∀ c ∈ s, p ∈ closure (Subtype.val '' (χ ⁻¹' {c})) := by
  classical
  have : Finite C := hχ.finite
  obtain ⟨p, hp, hcard⟩ := kkm_lebesgue_theorem hχ
  have hfin : {c : C | p ∈ closure (Subtype.val '' (χ ⁻¹' {c}))}.Finite := Set.toFinite _
  refine ⟨p, hp, hfin.toFinset, ?_, fun c hc ↦ (hfin.mem_toFinset).mp hc⟩
  rw [hfin.encard_eq_coe_toFinset_card] at hcard
  exact Nat.cast_le.mp hcard

/-- **Lebesgue Covering Theorem**: every finite closed cover of `[0, 1]^d` with no member
containing opposite-face points has a point belonging to at least `d + 1` members. -/
theorem lebesgue_covering_theorem {d : ℕ} {ι : Type*} [Finite ι]
    {C : ι → Set (Fin d → ℝ)} (hC : IsLebesgueCover C) :
    ∃ p ∈ unitCube d, (d + 1 : ℕ∞) ≤ {i : ι | p ∈ C i}.encard :=
  CubicalKKM.lebesgue_covering_theorem hC

/-- `Fin N`-indexed specialization of `lebesgue_covering_theorem`. -/
theorem lebesgue_covering_theorem_fin {d N : ℕ}
    {C : Fin N → Set (Fin d → ℝ)} (hC : IsLebesgueCover C) :
    ∃ p ∈ unitCube d, (d + 1 : ℕ∞) ≤ {n : Fin N | p ∈ C n}.encard :=
  CubicalKKM.lebesgue_covering_theorem hC

/-- `Finset` form of `lebesgue_covering_theorem`. -/
theorem lebesgue_covering_theorem_finset {d : ℕ} {ι : Type*} [Finite ι]
    {C : ι → Set (Fin d → ℝ)} (hC : IsLebesgueCover C) :
    ∃ p ∈ unitCube d, ∃ s : Finset ι, d + 1 ≤ s.card ∧ ∀ i ∈ s, p ∈ C i :=
  CubicalKKM.lebesgue_covering_theorem_finset hC

/-- **Cubical KKM Lemma**: every cubical KKM cover of `[0, 1]^d` has a point belonging to at least
`d + 1` members of the cover. -/
theorem cubical_kkm_lemma {d : ℕ} {C : (Fin d → Bool) → Set (Fin d → ℝ)}
    (hC : IsKKMCover C) :
    ∃ p ∈ unitCube d, (d + 1 : ℕ∞) ≤ {v : Fin d → Bool | p ∈ C v}.encard :=
  CubicalKKM.cubical_kkm_lemma hC

/-- `Finset` form of `cubical_kkm_lemma`. -/
theorem cubical_kkm_lemma_finset {d : ℕ} {C : (Fin d → Bool) → Set (Fin d → ℝ)}
    (hC : IsKKMCover C) :
    ∃ p ∈ unitCube d, ∃ s : Finset (Fin d → Bool),
      d + 1 ≤ s.card ∧ ∀ v ∈ s, p ∈ C v :=
  CubicalKKM.cubical_kkm_lemma_finset hC

/-- **Open-neighborhood multiplicity without finiteness**: for any (possibly infinite) SLKKM
coloring of `[0, 1]^d`, there exists a point `p ∈ [0, 1]^d` such that every open set containing
`p` intersects at least `d + 1` distinct color classes. -/
theorem exists_point_open_nhd_multiplicity {d : ℕ} {C : Type*} {χ : unitCube d → C}
    (hχ : IsSLKKMColoring (unitCube d) χ) :
    ∃ p ∈ unitCube d, ∀ U : Set (Fin d → ℝ), IsOpen U → p ∈ U →
      (d + 1 : ℕ∞) ≤ {c : C | ∃ x : unitCube d, x.1 ∈ U ∧ χ x = c}.encard :=
  cubical_kkm_implies_open_nhd_multiplicity CubicalKKM.cubical_kkm_lemma hχ

/-- The identity coloring assigning each point of `[0, 1]^d` its own unique color is an SLKKM
coloring. -/
theorem isSLKKMColoring_id (d : ℕ) :
    IsSLKKMColoring (unitCube d) (id : unitCube d → unitCube d) := by
  refine isSLKKMColoring_iff.mpr fun x y hxy hEq ↦ ?_
  have hd := dist_eq_one_of_onOppositeFaces hxy
  have hxy_eq : x.1 = y.1 := congrArg Subtype.val hEq
  rw [hxy_eq, dist_self] at hd
  norm_num at hd

/-- Under the identity coloring on `[0, 1]^d`, every point `p ∈ [0, 1]^d` lies in the closure of
exactly one color class. -/
theorem encard_closure_preimage_id_eq_one {d : ℕ} {p : Fin d → ℝ} (hp : p ∈ unitCube d) :
    {c : unitCube d |
      p ∈ closure (Subtype.val '' ((id : unitCube d → unitCube d) ⁻¹' {c}))}.encard = 1 := by
  have heq :
      {c : unitCube d |
        p ∈ closure (Subtype.val '' ((id : unitCube d → unitCube d) ⁻¹' {c}))} =
          {(⟨p, hp⟩ : unitCube d)} := by
    ext c
    have hpre : (id : unitCube d → unitCube d) ⁻¹' {c} = {c} := rfl
    rw [Set.mem_ofPred_eq, hpre, Set.image_singleton, closure_singleton,
      Set.mem_singleton_iff, Set.mem_singleton_iff, Subtype.ext_iff]
    exact eq_comm
  rw [heq, Set.encard_singleton]

/-- Finiteness cannot be omitted from `kkm_lebesgue_theorem` for `1 ≤ d`: the identity SLKKM
coloring has every point lying in the closure of only `1 < d + 1` color class. -/
theorem not_kkm_lebesgue_id {d : ℕ} (hd : 1 ≤ d) :
    ¬ ∃ p ∈ unitCube d,
      (d + 1 : ℕ∞) ≤
        {c : unitCube d |
          p ∈ closure (Subtype.val '' ((id : unitCube d → unitCube d) ⁻¹' {c}))}.encard := by
  rintro ⟨p, hp, hcard⟩
  rw [encard_closure_preimage_id_eq_one hp] at hcard
  have hlt : (1 : ℕ∞) < (d : ℕ∞) + 1 := by
    have : (1 : ℕ∞) < ((d + 1 : ℕ) : ℕ∞) := Nat.cast_lt.mpr (by omega)
    simpa using this
  exact not_le_of_gt hlt hcard

end ClassicalTheorems

end Papers.arxiv_2306_12593
