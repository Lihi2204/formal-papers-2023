module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladyslav Oles, "Computing the
   Gromov--Hausdorff distance using gradient methods", arXiv:2307.13660 (v1),
   https://arxiv.org/abs/2307.13660. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_13660.Relaxation
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Convex.Intrinsic
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Facial Geometry of the Bi-Mapping Polytope and Vertex-Projection Guarantees

This module formalizes the facial geometry of the bi-mapping polytope $\mathcal{S}$, the
equivalence between algebraic relative interior and Mathlib's `intrinsicInterior ℝ`, and the
exactness guarantees for nearest-vertex projection $\mathrm{proj}_{\mathcal{R}}$ from Section 2.3
and Appendix A of Vladyslav Oles, *Computing the Gromov--Hausdorff distance using gradient
methods* (`arXiv:2307.13660v1`), using standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `Papers.arxiv_2307_13660.IsPolytopeFace`, `Papers.arxiv_2307_13660.faceZeroSet`,
  `Papers.arxiv_2307_13660.faceOfZeroSet`, `Papers.arxiv_2307_13660.face_eq_zeroSet`:
  Lemma 1 characterizing faces of $\mathcal{S}$ by zero sets.
- `Papers.arxiv_2307_13660.IsRelInterior`,
  `Papers.arxiv_2307_13660.isRelInterior_iff_pos_outside_faceZeroSet`,
  `Papers.arxiv_2307_13660.mem_intrinsicInterior_iff_isRelInterior`,
  `Papers.arxiv_2307_13660.face_subset_argmin_of_relInterior_mem`,
  `Papers.arxiv_2307_13660.face_subset_argmin_of_mem_intrinsicInterior`:
  Lemma 2.
- `Papers.arxiv_2307_13660.isVertexProj_mem_face`,
  `Papers.arxiv_2307_13660.vertexProj_mem_face`: Lemma 3.
- `Papers.arxiv_2307_13660.isVertexProj_mem_argmin_matrixDistortion`,
  `Papers.arxiv_2307_13660.vertexProj_mem_argmin_matrixDistortion`,
  `Papers.arxiv_2307_13660.vertexProj_mem_argmin_of_three_le_card`: Theorem 2.

## Source correspondence

In `sections/2_relaxation.tex` and `sections/A_proofs.tex`:
- Section 2.3 & Appendix A: `IsPolytopeFace`, `faceZeroSet`,
  `faceOfZeroSet`, `isPolytopeFace_faceOfZeroSet`, `face_eq_zeroSet`.
- Section 2.3 & Appendix A: `IsRelInterior`,
  `isRelInterior_iff_pos_outside_faceZeroSet`, `mem_intrinsicInterior_iff_isRelInterior`,
  `face_subset_argmin_of_relInterior_mem`, `face_subset_argmin_of_mem_intrinsicInterior`.
- Section 2.3 & Appendix A: `isVertexProj_mem_face`,
  `vertexProj_mem_face`.
- Section 2.3 & Appendix A:
  `isVertexProj_mem_argmin_matrixDistortion`, `vertexProj_mem_argmin_matrixDistortion`,
  `vertexProj_mem_argmin_of_three_le_card`.

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

public section

open Filter Metric Set
open scoped Matrix

namespace Papers.arxiv_2307_13660

/-! ### Facial Geometry of the Bi-Mapping Polytope and Lemmas 1--3 -/

section PolytopeFaces

variable {X : Type*} {Y : Type*}

private theorem two_le_rpow_add_rpow_neg {c : ℝ} (hc : 1 ≤ c) (t : ℝ) :
    2 ≤ c ^ t + c ^ (-t) := by
  have hc_pos : 0 < c := by linarith
  have hx : 0 < c ^ t := Real.rpow_pos_of_pos hc_pos t
  have hsq : 0 ≤ (c ^ t - 1) ^ 2 := sq_nonneg _
  have hinv : c ^ t * (c ^ t)⁻¹ = 1 := mul_inv_cancel₀ hx.ne'
  rw [Real.rpow_neg hc_pos.le]
  nlinarith

/-- A face $\Phi$ of the bi-mapping polytope $\mathcal{S}$: a convex extreme subset of
`biMappingPolytope X Y`. -/
@[nolint defsWithUnderscore, expose]
def IsPolytopeFace (X Y : Type*) [Fintype X] [Fintype Y]
    (Φ : Set (Matrix (X ⊕ Y) (Y ⊕ X) ℝ)) : Prop :=
  Convex ℝ Φ ∧ IsExtreme ℝ (biMappingPolytope X Y) Φ

/-- Definitional formula for `IsPolytopeFace`. -/
theorem isPolytopeFace_def (X Y : Type*) [Fintype X] [Fintype Y]
    (Φ : Set (Matrix (X ⊕ Y) (Y ⊕ X) ℝ)) :
    IsPolytopeFace X Y Φ = (Convex ℝ Φ ∧ IsExtreme ℝ (biMappingPolytope X Y) Φ) :=
  rfl

/-- The coordinate index set of entries vanishing identically across $\Phi$. -/
@[nolint defsWithUnderscore, expose]
def faceZeroSet {X Y : Type*} (Φ : Set (Matrix (X ⊕ Y) (Y ⊕ X) ℝ)) :
    Set ((X ⊕ Y) × (Y ⊕ X)) :=
  {p | ∀ S ∈ Φ, S p.1 p.2 = 0}

/-- Definitional formula for `faceZeroSet`. -/
theorem faceZeroSet_def {X Y : Type*} (Φ : Set (Matrix (X ⊕ Y) (Y ⊕ X) ℝ)) :
    faceZeroSet Φ = {p | ∀ S ∈ Φ, S p.1 p.2 = 0} :=
  rfl

/-- Membership characterization for `faceZeroSet`. -/
@[simp]
theorem mem_faceZeroSet_iff {X Y : Type*} {Φ : Set (Matrix (X ⊕ Y) (Y ⊕ X) ℝ)}
    {p : (X ⊕ Y) × (Y ⊕ X)} :
    p ∈ faceZeroSet Φ ↔ ∀ S ∈ Φ, S p.1 p.2 = 0 :=
  Iff.rfl

/-- The face of `biMappingPolytope X Y` cut out by requiring all entries in $Z$ to vanish. -/
@[nolint defsWithUnderscore, expose]
def faceOfZeroSet (X Y : Type*) [Fintype X] [Fintype Y]
    (Z : Set ((X ⊕ Y) × (Y ⊕ X))) : Set (Matrix (X ⊕ Y) (Y ⊕ X) ℝ) :=
  {S ∈ biMappingPolytope X Y | ∀ p ∈ Z, S p.1 p.2 = 0}

/-- Definitional formula for `faceOfZeroSet`. -/
theorem faceOfZeroSet_def (X Y : Type*) [Fintype X] [Fintype Y]
    (Z : Set ((X ⊕ Y) × (Y ⊕ X))) :
    faceOfZeroSet X Y Z = {S ∈ biMappingPolytope X Y | ∀ p ∈ Z, S p.1 p.2 = 0} :=
  rfl

/-- Membership characterization for `faceOfZeroSet`. -/
@[simp]
theorem mem_faceOfZeroSet_iff [Fintype X] [Fintype Y]
    {Z : Set ((X ⊕ Y) × (Y ⊕ X))} {S : Matrix (X ⊕ Y) (Y ⊕ X) ℝ} :
    S ∈ faceOfZeroSet X Y Z ↔ S ∈ biMappingPolytope X Y ∧ ∀ p ∈ Z, S p.1 p.2 = 0 :=
  Iff.rfl

/-- Every zero-coordinate locus `faceOfZeroSet X Y Z` is a face of `biMappingPolytope X Y`. -/
theorem isPolytopeFace_faceOfZeroSet (X Y : Type*) [Fintype X] [Fintype Y]
    (Z : Set ((X ⊕ Y) × (Y ⊕ X))) :
    IsPolytopeFace X Y (faceOfZeroSet X Y Z) := by
  refine ⟨?_,
    { subset := fun _ hS ↦ (mem_faceOfZeroSet_iff.mp hS).1
      left_mem_of_mem_openSegment := fun S₁ hS₁ S₂ hS₂ S hS ⟨a, b, ha, hb, _, habS⟩ ↦
        mem_faceOfZeroSet_iff.mpr ⟨hS₁, fun p hp ↦ by
          have heq : a * S₁ p.1 p.2 + b * S₂ p.1 p.2 = 0 := by
            simpa [(mem_faceOfZeroSet_iff.mp hS).2 p hp] using congrFun (congrFun habS p.1) p.2
          nlinarith [hS₁.1 p.1 p.2, hS₂.1 p.1 p.2]⟩ }⟩
  rintro S₁ hS₁ S₂ hS₂ a b ha hb hab
  have h1 := mem_faceOfZeroSet_iff.mp hS₁
  have h2 := mem_faceOfZeroSet_iff.mp hS₂
  exact mem_faceOfZeroSet_iff.mpr
    ⟨convex_biMappingPolytope X Y h1.1 h2.1 ha hb hab, fun p hp ↦ by
      simp [h1.2 p hp, h2.2 p hp]⟩

private theorem exists_pos_outside_faceZeroSet [Fintype X] [Fintype Y]
    {Φ : Set (Matrix (X ⊕ Y) (Y ⊕ X) ℝ)} (hΦ : IsPolytopeFace X Y Φ) (hne : Φ.Nonempty) :
    ∃ S₀ ∈ Φ, ∀ p, p ∉ faceZeroSet Φ → 0 < S₀ p.1 p.2 := by
  classical
  let A : Finset ((X ⊕ Y) × (Y ⊕ X)) := Finset.univ.filter fun p ↦ p ∉ faceZeroSet Φ
  have hex : ∀ p ∈ A, ∃ M ∈ Φ, 0 < M p.1 p.2 := by
    intro p hp
    have hp_not : ¬ ∀ S ∈ Φ, S p.1 p.2 = 0 := (Finset.mem_filter.mp hp).2
    push Not at hp_not
    obtain ⟨M, hM, hMne⟩ := hp_not
    exact ⟨M, hM, lt_of_le_of_ne ((hΦ.2.1 hM).1 p.1 p.2) (Ne.symm hMne)⟩
  choose M hM_mem hM_pos using hex
  obtain ⟨M₀, hM₀⟩ := hne
  let w : ℝ := 1 / ((A.card : ℝ) + 1)
  have hw_pos : 0 < w := by positivity
  let S₀ : Matrix (X ⊕ Y) (Y ⊕ X) ℝ := w • (M₀ + ∑ p ∈ A.attach, M p.1 p.2)
  have hS₀_mem : S₀ ∈ Φ := by
    suffices h : ∀ (s : Finset {p // p ∈ A}),
        (1 / ((s.card : ℝ) + 1)) • (M₀ + ∑ q ∈ s, M q.1 q.2) ∈ Φ by
      simpa [S₀, w, Finset.card_attach] using h A.attach
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using hM₀
    | @insert a s ha ih =>
      let k : ℝ := (s.card : ℝ) + 1
      have hk_pos : 0 < k := by positivity
      have hcard_ins : ((insert a s).card : ℝ) + 1 = k + 1 := by
        rw [Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
      have hcomb : (1 / (((insert a s).card : ℝ) + 1)) • (M₀ + ∑ q ∈ insert a s, M q.1 q.2) =
          (k / (k + 1)) • ((1 / k) • (M₀ + ∑ q ∈ s, M q.1 q.2)) +
            (1 / (k + 1)) • M a.1 a.2 := by
        rw [hcard_ins, Finset.sum_insert ha]
        ext i j
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        field_simp [hk_pos.ne', (show k + 1 ≠ 0 by linarith)]; ring
      rw [hcomb]
      exact hΦ.1 ih (hM_mem a.1 a.2) (by positivity) (by positivity)
        (by dsimp [k]; field_simp [(show k + 1 ≠ 0 by linarith)])
  refine ⟨S₀, hS₀_mem, fun p hp ↦ ?_⟩
  have hpA : p ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩
  have hsum_ge : M p hpA p.1 p.2 ≤ ∑ q ∈ A.attach, M q.1 q.2 p.1 p.2 :=
    Finset.single_le_sum (fun q _ ↦ ((hΦ.2.1 (hM_mem q.1 q.2)).1 p.1 p.2))
      (Finset.mem_attach A ⟨p, hpA⟩)
  have hM₀_nn : 0 ≤ M₀ p.1 p.2 := (hΦ.2.1 hM₀).1 p.1 p.2
  have hval : S₀ p.1 p.2 = w * (M₀ p.1 p.2 + ∑ q ∈ A.attach, M q.1 q.2 p.1 p.2) := by
    simp [S₀, Matrix.sum_apply]; ring
  rw [hval]; exact mul_pos hw_pos (by linarith [hM_pos p hpA])

private theorem perturbation_mem_biMappingPolytope [Fintype X] [Fintype Y]
    {Z : Set ((X ⊕ Y) × (Y ⊕ X))}
    {S₀ S : Matrix (X ⊕ Y) (Y ⊕ X) ℝ}
    (hS₀_poly : S₀ ∈ biMappingPolytope X Y) (hS_poly : S ∈ biMappingPolytope X Y)
    (hS₀_zero : ∀ p ∈ Z, S₀ p.1 p.2 = 0) (hS_zero : ∀ p ∈ Z, S p.1 p.2 = 0)
    (hS₀_pos : ∀ p, p ∉ Z → 0 < S₀ p.1 p.2) :
    ∃ t : ℝ, 0 < t ∧ (1 + t) • S₀ - t • S ∈ biMappingPolytope X Y := by
  classical
  let B : Finset ((X ⊕ Y) × (Y ⊕ X)) := Finset.univ.filter fun p ↦ p ∉ Z
  let t : ℝ := if hB : B.Nonempty then (B.image fun p ↦ S₀ p.1 p.2).min' (hB.image _) else 1
  have ht_pos : 0 < t := by
    dsimp [t]; split_ifs with hB
    · rw [Finset.lt_min'_iff]; intro v hv; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hv
      exact hS₀_pos p (Finset.mem_filter.mp hp).2
    · exact zero_lt_one
  have ht_le : ∀ p, p ∉ Z → t ≤ S₀ p.1 p.2 := by
    intro p hp
    have hpB : p ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩
    dsimp [t]; split_ifs with hB2
    · exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨p, hpB, rfl⟩)
    · exact absurd ⟨p, hpB⟩ hB2
  refine ⟨t, ht_pos, fun i j ↦ ?_, fun x x' ↦ ?_, fun y y' ↦ ?_, fun i ↦ ?_⟩
  · simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    by_cases hp : (i, j) ∈ Z
    · rw [hS₀_zero (i, j) hp, hS_zero (i, j) hp]; norm_num
    · have h1 := ht_le (i, j) hp
      have h2 := (mem_Icc_of_mem_biMappingPolytope hS_poly i j).2
      have h3 := hS₀_poly.1 i j
      nlinarith
  · simp [hS₀_poly.2.1 x x', hS_poly.2.1 x x']
  · simp [hS₀_poly.2.2.1 y y', hS_poly.2.2.1 y y']
  · simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
      ← Finset.mul_sum, hS₀_poly.2.2.2 i, hS_poly.2.2.2 i]; ring

/-- Lemma 1: every face $\Phi$ of the bi-mapping polytope
$\mathcal{S}$ equals the set of matrices in $\mathcal{S}$ vanishing on `faceZeroSet Φ`. -/
theorem face_eq_zeroSet [Fintype X] [Fintype Y] [Nonempty X]
    {Φ : Set (Matrix (X ⊕ Y) (Y ⊕ X) ℝ)} (hΦ : IsPolytopeFace X Y Φ) :
    Φ = faceOfZeroSet X Y (faceZeroSet Φ) := by
  refine le_antisymm
    (fun S hS ↦ mem_faceOfZeroSet_iff.mpr
      ⟨hΦ.2.1 hS, fun _ hp ↦ (mem_faceZeroSet_iff.mp hp) S hS⟩) ?_
  rcases Φ.eq_empty_or_nonempty with rfl | hne
  · intro S hS
    obtain ⟨x₀⟩ := ‹Nonempty X›
    have hS_mem := mem_faceOfZeroSet_iff.mp hS
    have hsum := hS_mem.1.2.2.2 (Sum.inl x₀)
    have hzero : ∀ j : Y ⊕ X, S (Sum.inl x₀) j = 0 := fun j ↦
      hS_mem.2 (Sum.inl x₀, j) (fun _ h ↦ False.elim h)
    simp [hzero] at hsum
  · obtain ⟨S₀, hS₀, hS₀_pos⟩ := exists_pos_outside_faceZeroSet hΦ hne
    intro S hS
    have hS_mem := mem_faceOfZeroSet_iff.mp hS
    obtain ⟨t, ht_pos, hSt⟩ := perturbation_mem_biMappingPolytope (hΦ.2.1 hS₀) hS_mem.1
      (fun _ hp ↦ (mem_faceZeroSet_iff.mp hp) S₀ hS₀) hS_mem.2 hS₀_pos
    have hseg : S₀ ∈ openSegment ℝ S ((1 + t) • S₀ - t • S) := by
      refine ⟨t / (1 + t), 1 / (1 + t), by positivity, by positivity, ?_, ?_⟩
      · field_simp [(show 1 + t ≠ 0 by linarith)]; ring
      · ext i j
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        field_simp [(show 1 + t ≠ 0 by linarith)]; ring
    exact hΦ.2.left_mem_of_mem_openSegment hS_mem.1 hSt hS₀ hseg

/-- Relative interior of a subset $\Phi$: $S \in \Phi$ can be extended strictly past itself toward
any $S' \in \Phi$. -/
@[nolint defsWithUnderscore, expose]
def IsRelInterior {X Y : Type*} (S : Matrix (X ⊕ Y) (Y ⊕ X) ℝ)
    (Φ : Set (Matrix (X ⊕ Y) (Y ⊕ X) ℝ)) : Prop :=
  S ∈ Φ ∧ ∀ S' ∈ Φ, ∃ t : ℝ, 1 < t ∧ (1 - t) • S' + t • S ∈ Φ

/-- Definitional formula for `IsRelInterior`. -/
theorem isRelInterior_def {X Y : Type*} (S : Matrix (X ⊕ Y) (Y ⊕ X) ℝ)
    (Φ : Set (Matrix (X ⊕ Y) (Y ⊕ X) ℝ)) :
    IsRelInterior S Φ = (S ∈ Φ ∧ ∀ S' ∈ Φ, ∃ t : ℝ, 1 < t ∧ (1 - t) • S' + t • S ∈ Φ) :=
  rfl

/-- Characterization of the relative interior of a face $\Phi$ of $\mathcal{S}$: a point
$S \in \Phi$ lies in `IsRelInterior S Φ` if and only if $S_{ij} > 0$ for all $(i, j) \notin
\mathrm{faceZeroSet}(\Phi)$. -/
theorem isRelInterior_iff_pos_outside_faceZeroSet [Fintype X] [Fintype Y] [Nonempty X]
    {Φ : Set (Matrix (X ⊕ Y) (Y ⊕ X) ℝ)} (hΦ : IsPolytopeFace X Y Φ)
    {S : Matrix (X ⊕ Y) (Y ⊕ X) ℝ} (hS : S ∈ Φ) :
    IsRelInterior S Φ ↔ ∀ p, p ∉ faceZeroSet Φ → 0 < S p.1 p.2 := by
  refine ⟨fun hint p hp ↦ ?_, fun hpos ↦ ⟨hS, fun S' hS' ↦ ?_⟩⟩
  · have hp_not : ¬ ∀ M ∈ Φ, M p.1 p.2 = 0 := hp
    push Not at hp_not
    obtain ⟨S', hS', hS'ne⟩ := hp_not
    have hS'pos : 0 < S' p.1 p.2 := lt_of_le_of_ne ((hΦ.2.1 hS').1 p.1 p.2) (Ne.symm hS'ne)
    obtain ⟨t, ht1, hSt⟩ := hint.2 S' hS'
    have hnn : 0 ≤ ((1 - t) • S' + t • S) p.1 p.2 := (hΦ.2.1 hSt).1 p.1 p.2
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hnn
    nlinarith
  · obtain ⟨ε, hε_pos, hε_poly⟩ := perturbation_mem_biMappingPolytope (hΦ.2.1 hS) (hΦ.2.1 hS')
      (fun _ hp ↦ (mem_faceZeroSet_iff.mp hp) S hS)
      (fun _ hp ↦ (mem_faceZeroSet_iff.mp hp) S' hS') hpos
    refine ⟨1 + ε, by linarith, ?_⟩
    have heq : (1 - (1 + ε)) • S' + (1 + ε) • S = (1 + ε) • S - ε • S' := by
      ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [heq, face_eq_zeroSet hΦ]
    exact mem_faceOfZeroSet_iff.mpr ⟨hε_poly, fun p hp ↦ by simp [hp S hS, hp S' hS']⟩

private def faceAffineSubspace [Fintype X] [Fintype Y]
    (Φ : Set (Matrix (X ⊕ Y) (Y ⊕ X) ℝ)) :
    AffineSubspace ℝ (Matrix (X ⊕ Y) (Y ⊕ X) ℝ) where
  carrier := {M |
    (∀ p ∈ faceZeroSet Φ, M p.1 p.2 = 0) ∧
    (∀ x x', M (Sum.inl x) (Sum.inr x') = 0) ∧
    (∀ y y', M (Sum.inr y) (Sum.inl y') = 0) ∧
    (∀ i, ∑ j, M i j = 1)}
  smul_vsub_vadd_mem' r M₁ M₂ M₃ h₁ h₂ h₃ := by
    simp only [Set.mem_ofPred_eq, vsub_eq_sub, vadd_eq_add, Matrix.add_apply, Matrix.smul_apply,
      Matrix.sub_apply, smul_eq_mul] at h₁ h₂ h₃ ⊢
    refine ⟨fun p hp ↦ by simp [h₁.1 p hp, h₂.1 p hp, h₃.1 p hp],
      fun x x' ↦ by simp [h₁.2.1 x x', h₂.2.1 x x', h₃.2.1 x x'],
      fun y y' ↦ by simp [h₁.2.2.1 y y', h₂.2.2.1 y y', h₃.2.2.1 y y'],
      fun i ↦ ?_⟩
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
      h₁.2.2.2 i, h₂.2.2.2 i, h₃.2.2.2 i]
    ring

/-- Equivalence between Mathlib's `intrinsicInterior ℝ Φ` and `IsRelInterior S Φ` for any face
$\Phi$ of the bi-mapping polytope $\mathcal{S}$. -/
theorem mem_intrinsicInterior_iff_isRelInterior [Fintype X] [Fintype Y] [Nonempty X]
    {Φ : Set (Matrix (X ⊕ Y) (Y ⊕ X) ℝ)} (hΦ : IsPolytopeFace X Y Φ)
    {S : Matrix (X ⊕ Y) (Y ⊕ X) ℝ} :
    S ∈ intrinsicInterior ℝ Φ ↔ IsRelInterior S Φ := by
  classical
  constructor
  · intro hint
    have hSΦ : S ∈ Φ := intrinsicInterior_subset hint
    rw [TauCeti.mem_intrinsicInterior_iff_eventually] at hint
    refine ⟨hSΦ, fun S' hS' ↦ ?_⟩
    let line : ℝ → Matrix (X ⊕ Y) (Y ⊕ X) ℝ := fun t ↦ (1 - t) • S' + t • S
    have hcont : Continuous line :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    have hline1 : line 1 = S := by
      ext i j; simp [line]
    have hev : ∀ᶠ t in nhds (1 : ℝ), line t ∈ Φ := by
      have hev' := hcont.continuousAt.eventually (hline1 ▸ hint.2)
      filter_upwards [hev'] with t ht
      refine ht ?_
      have hmem : AffineMap.lineMap S' S t ∈ affineSpan ℝ Φ :=
        AffineMap.lineMap_mem t (subset_affineSpan ℝ Φ hS') (subset_affineSpan ℝ Φ hSΦ)
      have heq : AffineMap.lineMap S' S t = line t := by
        ext i j
        simp [line, AffineMap.lineMap_apply_module']
        ring
      rwa [heq] at hmem
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hev
    refine ⟨1 + δ / 2, by linarith, hball ?_⟩
    rw [Metric.mem_ball, Real.dist_eq]
    rw [abs_of_pos (by linarith)]
    linarith
  · intro hint
    have hSΦ : S ∈ Φ := hint.1
    rw [TauCeti.mem_intrinsicInterior_iff_eventually]
    refine ⟨subset_affineSpan ℝ Φ hSΦ, ?_⟩
    have hspan_le : affineSpan ℝ Φ ≤ faceAffineSubspace Φ := by
      rw [affineSpan_le]
      intro M hM
      have hMpoly := hΦ.2.1 hM
      exact ⟨fun _ hp ↦ hp M hM, hMpoly.2.1, hMpoly.2.2.1, hMpoly.2.2.2⟩
    have hpos := (isRelInterior_iff_pos_outside_faceZeroSet hΦ hSΦ).mp hint
    let U : Set (Matrix (X ⊕ Y) (Y ⊕ X) ℝ) :=
      ⋂ (p : (X ⊕ Y) × (Y ⊕ X)) (_ : p ∉ faceZeroSet Φ), {M | 0 < M p.1 p.2}
    have hU_open : IsOpen U :=
      (Set.toFinite {p : (X ⊕ Y) × (Y ⊕ X) | p ∉ faceZeroSet Φ}).isOpen_biInter fun p _ ↦
        isOpen_lt continuous_const (continuous_apply_apply p.1 p.2)
    have hSU : S ∈ U := Set.mem_iInter₂.mpr fun p hp ↦ hpos p hp
    filter_upwards [hU_open.mem_nhds hSU] with M hMU hMspan
    have hMA : M ∈ faceAffineSubspace Φ := hspan_le hMspan
    rw [face_eq_zeroSet hΦ]
    refine ⟨⟨fun i j ↦ ?_, hMA.2.1, hMA.2.2.1, hMA.2.2.2⟩, hMA.1⟩
    by_cases hp : (i, j) ∈ faceZeroSet Φ
    · exact (hMA.1 (i, j) hp).ge
    · exact (Set.mem_iInter₂.mp hMU (i, j) hp).le

private theorem gradRelaxObj_linear [Fintype X] [Fintype Y]
    [PseudoMetricSpace X] [PseudoMetricSpace Y] (c : ℝ)
    (A B : Matrix (X ⊕ Y) (Y ⊕ X) ℝ) :
    gradRelaxObj X Y c (A + B) = gradRelaxObj X Y c A + gradRelaxObj X Y c B := by
  ext i j
  simp only [gradRelaxObj_def, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.transpose_apply, Matrix.mul_apply, Finset.sum_add_distrib, mul_add, add_mul]
  ring

private theorem gradRelaxObj_sub [Fintype X] [Fintype Y]
    [PseudoMetricSpace X] [PseudoMetricSpace Y] (c : ℝ)
    (A B : Matrix (X ⊕ Y) (Y ⊕ X) ℝ) :
    gradRelaxObj X Y c (A - B) = gradRelaxObj X Y c A - gradRelaxObj X Y c B := by
  have h := gradRelaxObj_linear c (A - B) B
  rw [sub_add_cancel] at h
  ext i j
  have hij := congrFun (congrFun h i) j
  simp only [Matrix.add_apply, Matrix.sub_apply] at hij ⊢
  linarith

private theorem gradRelaxObj_smul [Fintype X] [Fintype Y]
    [PseudoMetricSpace X] [PseudoMetricSpace Y] (c r : ℝ)
    (A : Matrix (X ⊕ Y) (Y ⊕ X) ℝ) :
    gradRelaxObj X Y c (r • A) = r • gradRelaxObj X Y c A := by
  have hmul : ∀ (P : Matrix (X ⊕ Y) (X ⊕ Y) ℝ) (Q : Matrix (Y ⊕ X) (Y ⊕ X) ℝ),
      P * (r • A) * Q = r • (P * A * Q) := fun P Q ↦ by
    rw [Matrix.mul_smul, Matrix.smul_mul]
  have hmulW : ∀ (W₁ W₂ : Matrix (Y ⊕ X) (X ⊕ Y) ℝ),
      (W₁ * (r • A) * W₂)ᵀ = r • (W₁ * A * W₂)ᵀ := fun W₁ W₂ ↦ by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.transpose_smul]
  simp only [gradRelaxObj_def, Matrix.transpose_add, hmul, hmulW, smul_add, smul_comm (2 : ℝ) r]

private theorem frobInner_gradRelaxObj_symm [Fintype X] [Fintype Y]
    [PseudoMetricSpace X] [PseudoMetricSpace Y] (c : ℝ)
    (A B : Matrix (X ⊕ Y) (Y ⊕ X) ℝ) :
    frobInner A (gradRelaxObj X Y c B) = frobInner B (gradRelaxObj X Y c A) := by
  have hsymm : ∀ (P : Matrix (X ⊕ Y) (X ⊕ Y) ℝ) (Q : Matrix (Y ⊕ X) (Y ⊕ X) ℝ),
      Pᵀ = P → Qᵀ = Q → frobInner A (P * B * Q) = frobInner B (P * A * Q) := by
    intro P Q hP hQ
    calc frobInner A (P * B * Q)
        = frobInner (A * Qᵀ) (P * B) := frobInner_mul_left _ _ _
      _ = frobInner (Pᵀ * (A * Qᵀ)) B := frobInner_mul_right _ _ _
      _ = frobInner B (P * A * Q) := by rw [hP, hQ, Matrix.mul_assoc, frobInner_comm]
  have hW : ∀ W₁ W₂ : Matrix (Y ⊕ X) (X ⊕ Y) ℝ,
      frobInner A ((W₁ * B * W₂)ᵀ) = frobInner B ((W₂ * A * W₁)ᵀ) := by
    intro W₁ W₂
    calc frobInner A ((W₁ * B * W₂)ᵀ)
        = frobInner Aᵀ (W₁ * B * W₂) := by
          rw [← frobInner_transpose Aᵀ (W₁ * B * W₂), Matrix.transpose_transpose]
      _ = frobInner (Aᵀ * W₂ᵀ) (W₁ * B) := frobInner_mul_left _ _ _
      _ = frobInner (W₁ᵀ * (Aᵀ * W₂ᵀ)) B := frobInner_mul_right _ _ _
      _ = frobInner Bᵀ ((W₁ᵀ * (Aᵀ * W₂ᵀ))ᵀ) := by
          rw [frobInner_comm, ← frobInner_transpose]
      _ = frobInner Bᵀ (W₂ * A * W₁) := by
          simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = frobInner B ((W₂ * A * W₁)ᵀ) := by
          rw [← frobInner_transpose Bᵀ (W₂ * A * W₁), Matrix.transpose_transpose]
  have hVsymm : ∀ i j, blockV X Y j i = blockV X Y i j := fun i j ↦
    congrFun (congrFun (blockV_transpose X Y) i) j
  have hUsymm : ∀ i j, blockU X Y j i = blockU X Y i j := fun i j ↦
    congrFun (congrFun (blockU_transpose X Y) i) j
  have hV1 : (entrywisePow c (blockV X Y))ᵀ = entrywisePow c (blockV X Y) := by
    ext i j; simp [hVsymm]
  have hV2 : (entrywisePow c (-blockV X Y))ᵀ = entrywisePow c (-blockV X Y) := by
    ext i j; simp [hVsymm]
  have hU1 : (entrywisePow c (blockU X Y))ᵀ = entrywisePow c (blockU X Y) := by
    ext i j; simp [hUsymm]
  have hU2 : (entrywisePow c (-blockU X Y))ᵀ = entrywisePow c (-blockU X Y) := by
    ext i j; simp [hUsymm]
  simp only [gradRelaxObj_def, Matrix.transpose_add, frobInner_smul_right, frobInner_add_right]
  rw [hsymm _ _ hV1 hU2, hsymm _ _ hV2 hU1, hW _ _, hW _ _]
  ring

private theorem relaxObj_comb_identity [Fintype X] [Fintype Y]
    [PseudoMetricSpace X] [PseudoMetricSpace Y] (c α : ℝ)
    (A B : Matrix (X ⊕ Y) (Y ⊕ X) ℝ) :
    relaxObj X Y c (α • A + (1 - α) • B) =
      α ^ 2 * relaxObj X Y c A +
        α * (1 - α) * frobInner B (gradRelaxObj X Y c A) +
        (1 - α) ^ 2 * relaxObj X Y c B := by
  rw [relaxObj_eq_half_frobInner_grad, gradRelaxObj_linear, gradRelaxObj_smul,
    gradRelaxObj_smul, frobInner_add_left, frobInner_add_right, frobInner_add_right,
    frobInner_smul_left, frobInner_smul_left, frobInner_smul_left, frobInner_smul_left,
    frobInner_smul_right, frobInner_smul_right, frobInner_smul_right, frobInner_smul_right,
    frobInner_gradRelaxObj_symm c A B,
    relaxObj_eq_half_frobInner_grad X Y c A, relaxObj_eq_half_frobInner_grad X Y c B]
  ring

private theorem three_collinear_min_eq [Fintype X] [Fintype Y]
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {c m : ℝ}
    {A B C D : Matrix (X ⊕ Y) (Y ⊕ X) ℝ}
    (hA : relaxObj X Y c A = m) (hB : relaxObj X Y c B = m)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hC_eq : C = (1 - t) • A + t • B) (hC : relaxObj X Y c C = m)
    {s : ℝ} (hD_eq : D = (1 - s) • A + s • B) :
    relaxObj X Y c D = m := by
  have hidC := relaxObj_comb_identity c (1 - t) A B
  rw [sub_sub_cancel, ← hC_eq, hC, hA, hB] at hidC
  have hcross : frobInner B (gradRelaxObj X Y c A) = 2 * m := by
    have hprod : (1 - t) * t * (frobInner B (gradRelaxObj X Y c A) - 2 * m) = 0 := by linarith
    have hne : (1 - t) * t ≠ 0 := mul_ne_zero (sub_ne_zero.mpr ht1.ne') ht0.ne'
    linarith [(mul_eq_zero.mp hprod).resolve_left hne]
  have hidD := relaxObj_comb_identity c (1 - s) A B
  rw [sub_sub_cancel, ← hD_eq, hA, hB, hcross] at hidD
  linarith

private def rowMassShift {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (M : Matrix (X ⊕ Y) (Y ⊕ X) ℝ) (h : X ⊕ Y) (k l : Y ⊕ X) (δ : ℝ) :
    Matrix (X ⊕ Y) (Y ⊕ X) ℝ :=
  Matrix.of fun i j ↦
    if i = h ∧ j = k then M h k + δ else if i = h ∧ j = l then M h l - δ else M i j

private theorem rowMassShift_apply {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (M : Matrix (X ⊕ Y) (Y ⊕ X) ℝ) (h : X ⊕ Y) (k l : Y ⊕ X) (δ : ℝ) (i : X ⊕ Y) (j : Y ⊕ X) :
    rowMassShift M h k l δ i j =
      if i = h ∧ j = k then M h k + δ else if i = h ∧ j = l then M h l - δ else M i j := rfl
private theorem rowMassShift_apply_fst {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (M : Matrix (X ⊕ Y) (Y ⊕ X) ℝ) (h : X ⊕ Y) (k l : Y ⊕ X) (δ : ℝ) :
    rowMassShift M h k l δ h k = M h k + δ := by simp [rowMassShift_apply]
private theorem rowMassShift_apply_snd {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (M : Matrix (X ⊕ Y) (Y ⊕ X) ℝ) (h : X ⊕ Y) {k l : Y ⊕ X} (hkl : k ≠ l) (δ : ℝ) :
    rowMassShift M h k l δ h l = M h l - δ := by simp [rowMassShift_apply, hkl.symm]
private theorem rowMassShift_apply_of_row_ne {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (M : Matrix (X ⊕ Y) (Y ⊕ X) ℝ) {h i : X ⊕ Y} (hi : i ≠ h) (k l : Y ⊕ X) (δ : ℝ) (j : Y ⊕ X) :
    rowMassShift M h k l δ i j = M i j := by simp [rowMassShift_apply, hi]
private theorem rowMassShift_apply_of_col_ne {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (M : Matrix (X ⊕ Y) (Y ⊕ X) ℝ) (h : X ⊕ Y) {k l j : Y ⊕ X} (hk : j ≠ k) (hl : j ≠ l)
    (δ : ℝ) (i : X ⊕ Y) :
    rowMassShift M h k l δ i j = M i j := by simp [rowMassShift_apply, hk, hl]

private theorem rowMassShift_mem_biMappingPolytope [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y]
    {M : Matrix (X ⊕ Y) (Y ⊕ X) ℝ} (hM : M ∈ biMappingPolytope X Y)
    {h : X ⊕ Y} {k l : Y ⊕ X} (hkl : k ≠ l) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδl : δ ≤ M h l)
    (hblk1 : ∀ x x', ¬ (h = Sum.inl x ∧ k = Sum.inr x'))
    (hblk2 : ∀ y y', ¬ (h = Sum.inr y ∧ k = Sum.inl y')) :
    rowMassShift M h k l δ ∈ biMappingPolytope X Y := by
  refine ⟨fun i j ↦ ?_, fun x x' ↦ ?_, fun y y' ↦ ?_, fun i ↦ ?_⟩
  · simp only [rowMassShift_apply]; split_ifs <;> linarith [hM.1 i j, hM.1 h k]
  · simp only [rowMassShift_apply]
    split_ifs with c1 c2
    · exact False.elim (hblk1 x x' ⟨c1.1.symm, c1.2.symm⟩)
    · rw [← c2.1, ← c2.2] at hδl ⊢; linarith [hM.2.1 x x']
    · exact hM.2.1 x x'
  · simp only [rowMassShift_apply]
    split_ifs with c1 c2
    · exact False.elim (hblk2 y y' ⟨c1.1.symm, c1.2.symm⟩)
    · rw [← c2.1, ← c2.2] at hδl ⊢; linarith [hM.2.2.1 y y']
    · exact hM.2.2.1 y y'
  · by_cases hih : i = h
    · subst hih
      have hrow : ∑ j : Y ⊕ X, rowMassShift M i k l δ i j = ∑ j : Y ⊕ X, M i j := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k),
          ← Finset.add_sum_erase (Finset.univ.erase k) _
            (Finset.mem_erase.mpr ⟨hkl.symm, Finset.mem_univ l⟩),
          ← Finset.add_sum_erase Finset.univ (fun j ↦ M i j) (Finset.mem_univ k),
          ← Finset.add_sum_erase (Finset.univ.erase k) (fun j ↦ M i j)
            (Finset.mem_erase.mpr ⟨hkl.symm, Finset.mem_univ l⟩),
          rowMassShift_apply_fst, rowMassShift_apply_snd M i hkl δ,
          Finset.sum_congr rfl fun j hj ↦ rowMassShift_apply_of_col_ne M i
            (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1 (Finset.mem_erase.mp hj).1 δ i]
        ring
      rw [hrow, hM.2.2.2 i]
    · simp [rowMassShift_apply_of_row_ne M hih, hM.2.2.2 i]

private theorem frobInner_rowMassShift_sub [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y]
    (M G : Matrix (X ⊕ Y) (Y ⊕ X) ℝ) {h : X ⊕ Y} {k l : Y ⊕ X} (hkl : k ≠ l) (δ : ℝ) :
    frobInner (rowMassShift M h k l δ) G - frobInner M G = δ * (G h k - G h l) := by
  simp only [frobInner_def, ← Finset.sum_sub_distrib]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ h),
    Finset.sum_eq_zero (fun i hi ↦ Finset.sum_eq_zero fun j _ ↦ by
      simp [rowMassShift_apply_of_row_ne M (Finset.mem_erase.mp hi).1]),
    add_zero,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k),
    ← Finset.add_sum_erase (Finset.univ.erase k) _
      (Finset.mem_erase.mpr ⟨hkl.symm, Finset.mem_univ l⟩),
    Finset.sum_eq_zero (fun j hj ↦ by
      simp [rowMassShift_apply_of_col_ne M h
        (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1 (Finset.mem_erase.mp hj).1]),
    add_zero, rowMassShift_apply_fst, rowMassShift_apply_snd M h hkl δ]
  ring

private theorem split_pair_step [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {c : ℝ} (hc : 1 ≤ c)
    {S₀ : Matrix (X ⊕ Y) (Y ⊕ X) ℝ} (hS₀ : S₀ ∈ biMappingPolytope X Y)
    (hmin : IsMinOn (relaxObj X Y c) (biMappingPolytope X Y) S₀)
    {h : X ⊕ Y} {k l : Y ⊕ X} (hkl : k ≠ l)
    (hk_pos : 0 < S₀ h k) (hl_pos : 0 < S₀ h l) :
    let S' := rowMassShift S₀ h k l (S₀ h l)
    let S'' := rowMassShift S₀ h l k (S₀ h k)
    S' ∈ biMappingPolytope X Y ∧ S'' ∈ biMappingPolytope X Y ∧
      IsMinOn (relaxObj X Y c) (biMappingPolytope X Y) S' ∧
      IsMinOn (relaxObj X Y c) (biMappingPolytope X Y) S'' := by
  intro S' S''
  let s := S₀ h k + S₀ h l
  have hs_pos : 0 < s := add_pos hk_pos hl_pos
  have hblk1 : ∀ j, 0 < S₀ h j → ∀ x x', ¬ (h = Sum.inl x ∧ j = Sum.inr x') := by
    rintro j hj x x' ⟨rfl, rfl⟩; linarith [hS₀.2.1 x x']
  have hblk2 : ∀ j, 0 < S₀ h j → ∀ y y', ¬ (h = Sum.inr y ∧ j = Sum.inl y') := by
    rintro j hj y y' ⟨rfl, rfl⟩; linarith [hS₀.2.2.1 y y']
  have hS'_mem : S' ∈ biMappingPolytope X Y :=
    rowMassShift_mem_biMappingPolytope hS₀ hkl hl_pos.le le_rfl (hblk1 k hk_pos) (hblk2 k hk_pos)
  have hS''_mem : S'' ∈ biMappingPolytope X Y :=
    rowMassShift_mem_biMappingPolytope hS₀ hkl.symm hk_pos.le le_rfl
      (hblk1 l hl_pos) (hblk2 l hl_pos)
  let α := S₀ h k / s
  have hα0 : 0 < α := div_pos hk_pos hs_pos
  have hα1 : α < 1 := (div_lt_one hs_pos).mpr (by dsimp [s]; linarith)
  have hcomb : α • S' + (1 - α) • S'' = S₀ := by
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    dsimp [S', S'']; simp only [rowMassShift_apply]
    by_cases hk : i = h ∧ j = k
    · rcases hk with ⟨rfl, rfl⟩
      simp only [and_self, ↓reduceIte, hkl, and_false]
      dsimp [α]; rw [div_mul_cancel₀ _ hs_pos.ne']; ring
    · by_cases hl : i = h ∧ j = l
      · rcases hl with ⟨rfl, rfl⟩
        simp only [and_self, ↓reduceIte, hkl.symm, and_false]
        dsimp [α]; field_simp [hs_pos.ne']; dsimp [s]; ring
      · simp only [hk, hl, ↓reduceIte]; ring
  have hpol := relaxObj_comb_identity c α S' S''
  rw [hcomb] at hpol
  have hmin1 : relaxObj X Y c S₀ ≤ relaxObj X Y c S' := hmin hS'_mem
  have hmin2 : relaxObj X Y c S₀ ≤ relaxObj X Y c S'' := hmin hS''_mem
  have hcross1 : frobInner S'' (gradRelaxObj X Y c S') ≤ 2 * relaxObj X Y c S₀ := by
    have hle : relaxObj X Y c S₀ ≥
        α ^ 2 * relaxObj X Y c S₀ + α * (1 - α) * frobInner S'' (gradRelaxObj X Y c S') +
          (1 - α) ^ 2 * relaxObj X Y c S₀ := by nlinarith [sq_nonneg α, sq_nonneg (1 - α)]
    have hle0 : 0 ≤ α * (1 - α) * (2 * relaxObj X Y c S₀ -
        frobInner S'' (gradRelaxObj X Y c S')) := by linarith
    linarith [nonneg_of_mul_nonneg_right hle0 (mul_pos hα0 (sub_pos.mpr hα1))]
  rw [relaxObj_eq_half_frobInner_grad X Y c S'] at hmin1
  rw [relaxObj_eq_half_frobInner_grad X Y c S''] at hmin2
  have hdiff_inner : ∀ G : Matrix (X ⊕ Y) (Y ⊕ X) ℝ,
      frobInner S' G - frobInner S'' G = s * (G h k - G h l) := fun G ↦ by
    have d1 := frobInner_rowMassShift_sub S₀ G (h := h) hkl (S₀ h l)
    have d2 := frobInner_rowMassShift_sub S₀ G (h := h) hkl.symm (S₀ h k)
    rw [show S' = rowMassShift S₀ h k l (S₀ h l) from rfl,
      show S'' = rowMassShift S₀ h l k (S₀ h k) from rfl]
    dsimp [s]; linarith [d1, d2]
  have hg1 : gradRelaxObj X Y c S' h l ≤ gradRelaxObj X Y c S' h k := by
    have h1 := hdiff_inner (gradRelaxObj X Y c S')
    have h3 : 0 ≤ s * (gradRelaxObj X Y c S' h k - gradRelaxObj X Y c S' h l) := by linarith
    linarith [nonneg_of_mul_nonneg_right h3 hs_pos]
  have hg2 : gradRelaxObj X Y c S'' h k ≤ gradRelaxObj X Y c S'' h l := by
    have h1 := hdiff_inner (gradRelaxObj X Y c S'')
    rw [frobInner_gradRelaxObj_symm] at h1
    have hneg : s * (gradRelaxObj X Y c S'' h l - gradRelaxObj X Y c S'' h k) =
        -(s * (gradRelaxObj X Y c S'' h k - gradRelaxObj X Y c S'' h l)) := by ring
    have h3 : 0 ≤ s * (gradRelaxObj X Y c S'' h l - gradRelaxObj X Y c S'' h k) := by linarith
    linarith [nonneg_of_mul_nonneg_right h3 hs_pos]
  have hgrad_diff : ∀ i j,
      (gradRelaxObj X Y c S') i j - (gradRelaxObj X Y c S'') i j =
        2 * s *
          ((c ^ blockV X Y i h * c ^ (-blockU X Y k j) +
            c ^ (-blockV X Y i h) * c ^ blockU X Y k j +
            c ^ blockW X Y j h * c ^ (-blockW X Y k i) +
            c ^ (-blockW X Y j h) * c ^ blockW X Y k i) -
           (c ^ blockV X Y i h * c ^ (-blockU X Y l j) +
            c ^ (-blockV X Y i h) * c ^ blockU X Y l j +
            c ^ blockW X Y j h * c ^ (-blockW X Y l i) +
            c ^ (-blockW X Y j h) * c ^ blockW X Y l i)) := by
    intro i j
    have hsub_grad : (gradRelaxObj X Y c S') i j - (gradRelaxObj X Y c S'') i j =
        (gradRelaxObj X Y c (S' - S'')) i j := by
      rw [gradRelaxObj_sub]; rfl
    rw [hsub_grad]
    have hsub_entry : ∀ a b, (S' - S'') a b =
        (if a = h ∧ b = k then s else 0) + (if a = h ∧ b = l then -s else 0) := by
      intro a b
      simp only [Matrix.sub_apply]
      dsimp [S', S'']
      simp only [rowMassShift_apply]
      by_cases hk : a = h ∧ b = k
      · rcases hk with ⟨rfl, rfl⟩
        simp only [and_self, ↓reduceIte, hkl, and_false]; dsimp [s]; ring
      · by_cases hl : a = h ∧ b = l
        · rcases hl with ⟨rfl, rfl⟩
          simp only [and_self, ↓reduceIte, hkl.symm, and_false]; dsimp [s]; ring
        · simp only [hk, hl, ↓reduceIte]; ring
    simp only [gradRelaxObj_def, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply,
      Matrix.transpose_apply, Matrix.mul_apply, entrywisePow_apply, Matrix.neg_apply, hsub_entry]
    have hsum_collapse : ∀ F : (X ⊕ Y) → (Y ⊕ X) → ℝ,
        ∑ b : Y ⊕ X, ∑ a : X ⊕ Y,
          ((if a = h ∧ b = k then s else 0) + (if a = h ∧ b = l then -s else 0)) * F a b =
        s * (F h k - F h l) := by
      intro F
      rw [Finset.sum_comm]
      simp only [add_mul, Finset.sum_add_distrib]
      have hk_term : ∑ a : X ⊕ Y, ∑ b : Y ⊕ X, (if a = h ∧ b = k then s else 0) * F a b =
          s * F h k := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ h),
          Finset.sum_eq_zero (fun a ha ↦ Finset.sum_eq_zero fun b _ ↦ by
            simp [(Finset.mem_erase.mp ha).1]),
          add_zero,
          ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k),
          Finset.sum_eq_zero (fun b hb ↦ by simp [(Finset.mem_erase.mp hb).1]),
          add_zero]
        simp
      have hl_term : ∑ a : X ⊕ Y, ∑ b : Y ⊕ X, (if a = h ∧ b = l then -s else 0) * F a b =
          -s * F h l := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ h),
          Finset.sum_eq_zero (fun a ha ↦ Finset.sum_eq_zero fun b _ ↦ by
            simp [(Finset.mem_erase.mp ha).1]),
          add_zero,
          ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ l),
          Finset.sum_eq_zero (fun b hb ↦ by simp [(Finset.mem_erase.mp hb).1]),
          add_zero]
        simp
      rw [hk_term, hl_term]; ring
    have h1 := hsum_collapse (fun a b ↦ c ^ blockV X Y i a * c ^ (-blockU X Y b j))
    have h2 := hsum_collapse (fun a b ↦ c ^ (-blockV X Y i a) * c ^ blockU X Y b j)
    have h3 := hsum_collapse (fun a b ↦ c ^ blockW X Y j a * c ^ (-blockW X Y b i))
    have h4 := hsum_collapse (fun a b ↦ c ^ (-blockW X Y j a) * c ^ blockW X Y b i)
    simp only [Finset.sum_mul, mul_assoc, mul_left_comm] at h1 h2 h3 h4 ⊢
    linarith
  have hV_hh : blockV X Y h h = 0 := by rcases h with x | y <;> simp
  have hU_kk : blockU X Y k k = 0 := by rcases k with y | x <;> simp
  have hU_ll : blockU X Y l l = 0 := by rcases l with y | x <;> simp
  have hW_pos : ∀ j, 0 < S₀ h j → blockW X Y j h = 0 := by
    intro j hj
    rcases h with x | y <;> rcases j with y' | x'
    · simp
    · exfalso; linarith [hS₀.2.1 x x']
    · exfalso; linarith [hS₀.2.2.1 y y']
    · simp
  have hW_kh : blockW X Y k h = 0 := hW_pos k hk_pos
  have hW_lh : blockW X Y l h = 0 := hW_pos l hl_pos
  have hg3 : gradRelaxObj X Y c S' h k ≤ gradRelaxObj X Y c S'' h k := by
    have hd := hgrad_diff h k
    simp only [hV_hh, hU_kk, hW_kh, neg_zero, Real.rpow_zero] at hd
    have hU_ge := two_le_rpow_add_rpow_neg hc (blockU X Y l k)
    have hW_ge := two_le_rpow_add_rpow_neg hc (blockW X Y l h)
    nlinarith
  have hg4 : gradRelaxObj X Y c S'' h l ≤ gradRelaxObj X Y c S' h l := by
    have hd := hgrad_diff h l
    simp only [hV_hh, hU_ll, hW_lh, neg_zero, Real.rpow_zero] at hd
    have hU_ge := two_le_rpow_add_rpow_neg hc (blockU X Y k l)
    have hW_ge := two_le_rpow_add_rpow_neg hc (blockW X Y k h)
    nlinarith
  have hg_eq : gradRelaxObj X Y c S' h k = gradRelaxObj X Y c S' h l := by linarith
  have hg_eq'' : gradRelaxObj X Y c S'' h k = gradRelaxObj X Y c S'' h l := by linarith
  have hd' : frobInner S' (gradRelaxObj X Y c S') = frobInner S'' (gradRelaxObj X Y c S') := by
    have h1 := hdiff_inner (gradRelaxObj X Y c S'); rw [hg_eq] at h1; linarith
  have hd'' : frobInner S' (gradRelaxObj X Y c S'') = frobInner S'' (gradRelaxObj X Y c S'') := by
    have h1 := hdiff_inner (gradRelaxObj X Y c S''); rw [hg_eq''] at h1; linarith
  have hinner_eq' : frobInner S' (gradRelaxObj X Y c S') = 2 * relaxObj X Y c S₀ := by
    have hle : α ^ 2 * relaxObj X Y c S₀ + α * (1 - α) * frobInner S' (gradRelaxObj X Y c S') +
        (1 - α) ^ 2 * relaxObj X Y c S₀ ≤ relaxObj X Y c S₀ := by
      nlinarith [sq_nonneg α, sq_nonneg (1 - α), sub_pos.mpr hα1]
    have hle0 : frobInner S' (gradRelaxObj X Y c S') - 2 * relaxObj X Y c S₀ ≤ 0 :=
      nonpos_of_mul_nonpos_right (by linarith) (mul_pos hα0 (sub_pos.mpr hα1))
    linarith
  have hinner_eq'' : frobInner S'' (gradRelaxObj X Y c S'') = 2 * relaxObj X Y c S₀ := by
    have hcross' : frobInner S'' (gradRelaxObj X Y c S') =
        frobInner S'' (gradRelaxObj X Y c S'') := by
      rw [frobInner_gradRelaxObj_symm]; exact hd''
    have hle : α ^ 2 * relaxObj X Y c S₀ + α * (1 - α) * frobInner S'' (gradRelaxObj X Y c S'') +
        (1 - α) ^ 2 * relaxObj X Y c S₀ ≤ relaxObj X Y c S₀ := by
      nlinarith [sq_nonneg α, sq_nonneg (1 - α), sub_pos.mpr hα1]
    have hle0 : frobInner S'' (gradRelaxObj X Y c S'') - 2 * relaxObj X Y c S₀ ≤ 0 :=
      nonpos_of_mul_nonpos_right (by linarith) (mul_pos hα0 (sub_pos.mpr hα1))
    linarith
  refine ⟨hS'_mem, hS''_mem, fun M hM ↦ ?_, fun M hM ↦ ?_⟩
  · rw [relaxObj_eq_half_frobInner_grad X Y c S', hinner_eq']; ring_nf; exact hmin hM
  · rw [relaxObj_eq_half_frobInner_grad X Y c S'', hinner_eq'']; ring_nf; exact hmin hM

private theorem isClosed_faceOfZeroSet [Fintype X] [Fintype Y]
    (Z : Set ((X ⊕ Y) × (Y ⊕ X))) :
    IsClosed (faceOfZeroSet X Y Z) := by
  classical
  have heq : faceOfZeroSet X Y Z =
      biMappingPolytope X Y ∩ ⋂ p ∈ Z, {S : Matrix (X ⊕ Y) (Y ⊕ X) ℝ | S p.1 p.2 = 0} := by
    ext S; simp [faceOfZeroSet]
  rw [heq]
  refine (isClosed_biMappingPolytope X Y).inter (isClosed_biInter fun p _ ↦ ?_)
  exact isClosed_eq
    (continuous_apply_apply p.1 p.2 : Continuous fun f : (X ⊕ Y) → (Y ⊕ X) → ℝ ↦ f p.1 p.2)
    continuous_const

private theorem isRelInterior_self_faceOfZeroSet [Fintype X] [Fintype Y] [Nonempty X]
    {S : Matrix (X ⊕ Y) (Y ⊕ X) ℝ} (hS : S ∈ biMappingPolytope X Y) :
    IsRelInterior S (faceOfZeroSet X Y {p | S p.1 p.2 = 0}) := by
  let Φ := faceOfZeroSet X Y {p | S p.1 p.2 = 0}
  have hΦ : IsPolytopeFace X Y Φ := isPolytopeFace_faceOfZeroSet X Y _
  rw [isRelInterior_iff_pos_outside_faceZeroSet hΦ ⟨hS, fun _ hp ↦ hp⟩]
  intro p hp
  exact lt_of_le_of_ne (hS.1 p.1 p.2) (Ne.symm fun h0 ↦ hp fun M hM ↦ hM.2 p h0)

private theorem exists_second_pos_in_row [Fintype X] [Fintype Y]
    {S : Matrix (X ⊕ Y) (Y ⊕ X) ℝ} (hS : S ∈ biMappingPolytope X Y)
    {h : X ⊕ Y} {k : Y ⊕ X} (_hk_pos : 0 < S h k) (hk_lt : S h k < 1) :
    ∃ l : Y ⊕ X, k ≠ l ∧ 0 < S h l := by
  classical
  by_contra hall; push Not at hall
  have hsum : ∑ j : Y ⊕ X, S h j = 1 := hS.2.2.2 h
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k),
    Finset.sum_eq_zero (fun j hj ↦ le_antisymm (hall j (Finset.mem_erase.mp hj).1.symm) (hS.1 h j)),
    add_zero] at hsum
  linarith

/-- Lemma 2: if $c \ge 1$ and $\mathbf{S}^*$ minimizes
$\sigma_c$ on $\mathcal{S}$ while lying in the relative interior of a face $\Phi$, then every
point of $\Phi$ minimizes $\sigma_c$ on $\mathcal{S}$. -/
theorem face_subset_argmin_of_relInterior_mem {X Y : Type*} [Fintype X] [Fintype Y]
    [Nonempty X] [PseudoMetricSpace X] [PseudoMetricSpace Y] {c : ℝ} (hc : 1 ≤ c)
    {Φ : Set (Matrix (X ⊕ Y) (Y ⊕ X) ℝ)} (hΦ : IsPolytopeFace X Y Φ)
    {S_star : Matrix (X ⊕ Y) (Y ⊕ X) ℝ}
    (hmin : IsMinOn (relaxObj X Y c) (biMappingPolytope X Y) S_star)
    (hint : IsRelInterior S_star Φ) :
    ∀ S ∈ Φ, IsMinOn (relaxObj X Y c) (biMappingPolytope X Y) S := by
  classical
  let active : Set (Matrix (X ⊕ Y) (Y ⊕ X) ℝ) → Finset ((X ⊕ Y) × (Y ⊕ X)) :=
    fun Ψ ↦ Finset.univ.filter fun p ↦ p ∉ faceZeroSet Ψ
  suffices hind : ∀ n : ℕ,
      ∀ (Ψ : Set (Matrix (X ⊕ Y) (Y ⊕ X) ℝ)), IsPolytopeFace X Y Ψ → (active Ψ).card ≤ n →
        ∀ S₀ : Matrix (X ⊕ Y) (Y ⊕ X) ℝ,
          IsMinOn (relaxObj X Y c) (biMappingPolytope X Y) S₀ →
          IsRelInterior S₀ Ψ →
          ∀ S ∈ Ψ, IsMinOn (relaxObj X Y c) (biMappingPolytope X Y) S from
    hind (active Φ).card Φ hΦ le_rfl S_star hmin hint
  intro n
  induction n with
  | zero =>
    intro Ψ hΨ hcard S₀ _ hint₀ S _
    have hempty : active Ψ = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
    have hzero : ∀ p : (X ⊕ Y) × (Y ⊕ X), p ∈ faceZeroSet Ψ := fun p ↦ by
      by_contra hp
      have hmem : p ∈ active Ψ := Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩
      rw [hempty] at hmem; exact Finset.notMem_empty p hmem
    obtain ⟨x₀⟩ := ‹Nonempty X›
    have hsum := (hΨ.2.1 hint₀.1).2.2.2 (Sum.inl x₀)
    simp [fun j ↦ hzero (Sum.inl x₀, j) S₀ hint₀.1] at hsum
  | succ n ih =>
    intro Ψ hΨ hcard S₀ hmin₀ hint₀
    have hpos₀ : ∀ p, p ∉ faceZeroSet Ψ → 0 < S₀ p.1 p.2 :=
      (isRelInterior_iff_pos_outside_faceZeroSet hΨ hint₀.1).mp hint₀
    have hproper : ∀ (Ψ' : Set (Matrix (X ⊕ Y) (Y ⊕ X) ℝ)),
        IsPolytopeFace X Y Ψ' → Ψ' ⊆ Ψ → Ψ' ≠ Ψ →
        ∀ S ∈ Ψ', IsMinOn (relaxObj X Y c) (biMappingPolytope X Y) S := by
      intro Ψ' hΨ' hsub hne S_target hS_target
      have hex_p : ∃ p₀, p₀ ∈ faceZeroSet Ψ' ∧ p₀ ∉ faceZeroSet Ψ := by
        by_contra hall; push Not at hall; apply hne
        rw [face_eq_zeroSet hΨ', face_eq_zeroSet hΨ]
        ext M
        exact ⟨fun hM ↦ ⟨hM.1, fun p hp ↦ hM.2 p fun M' hM' ↦ hp M' (hsub hM')⟩,
               fun hM ↦ ⟨hM.1, fun p hp ↦ hM.2 p (hall p hp)⟩⟩
      obtain ⟨⟨h, k⟩, hk_zero', hk_not_zero⟩ := hex_p
      have hk_pos : 0 < S₀ h k := hpos₀ (h, k) hk_not_zero
      have hk_lt : S₀ h k < 1 := by
        refine lt_of_le_of_ne (mem_Icc_of_mem_biMappingPolytope (hΨ.2.1 hint₀.1) h k).2 fun heq ↦ ?_
        have hS₀_other : ∀ j, j ≠ k → S₀ h j = 0 := fun j hj ↦ by
          have hsum := (hΨ.2.1 hint₀.1).2.2.2 h
          have hle2 : S₀ h k + S₀ h j ≤ ∑ j₀ : Y ⊕ X, S₀ h j₀ :=
            Finset.add_le_sum (fun j₀ _ ↦ (hΨ.2.1 hint₀.1).1 h j₀)
              (Finset.mem_univ k) (Finset.mem_univ j) hj.symm
          linarith [(hΨ.2.1 hint₀.1).1 h j]
        have htarget_other : ∀ j, j ≠ k → S_target h j = 0 := fun j hj ↦ by
          have hpz : (h, j) ∈ faceZeroSet Ψ := by
            by_contra hpz; linarith [hpos₀ (h, j) hpz, hS₀_other j hj]
          exact hpz S_target (hsub hS_target)
        have hsum_t := (hΨ'.2.1 hS_target).2.2.2 h
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k),
          Finset.sum_eq_zero (fun j hj ↦ htarget_other j (Finset.mem_erase.mp hj).1),
          add_zero, hk_zero' S_target hS_target] at hsum_t
        norm_num at hsum_t
      obtain ⟨l, hkl, hl_pos⟩ := exists_second_pos_in_row (hΨ.2.1 hint₀.1) hk_pos hk_lt
      let S'' := rowMassShift S₀ h l k (S₀ h k)
      have hstep := split_pair_step hc (hΨ.2.1 hint₀.1) hmin₀ hkl hk_pos hl_pos
      have hS''_poly : S'' ∈ biMappingPolytope X Y := hstep.2.1
      have hS''_min : IsMinOn (relaxObj X Y c) (biMappingPolytope X Y) S'' := hstep.2.2.2
      let Z'' : Set ((X ⊕ Y) × (Y ⊕ X)) := {p | S'' p.1 p.2 = 0}
      let Ψ'' := faceOfZeroSet X Y Z''
      have hΨ'' : IsPolytopeFace X Y Ψ'' := isPolytopeFace_faceOfZeroSet X Y Z''
      have hS''_mem : S'' ∈ Ψ'' := ⟨hS''_poly, fun _ hp ↦ hp⟩
      have hint'' : IsRelInterior S'' Ψ'' := isRelInterior_self_faceOfZeroSet hS''_poly
      have hsub_act : active Ψ'' ⊆ (active Ψ).erase (h, k) := by
        intro p hp
        have hS''_pos : 0 < S'' p.1 p.2 :=
          (isRelInterior_iff_pos_outside_faceZeroSet hΨ'' hS''_mem).mp hint'' p
            (Finset.mem_filter.mp hp).2
        rw [Finset.mem_erase]
        refine ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ p, fun hpz ↦ ?_⟩⟩
        · intro heq; subst heq
          dsimp [S''] at hS''_pos
          rw [rowMassShift_apply_snd S₀ h hkl.symm, sub_self] at hS''_pos
          exact lt_irrefl 0 hS''_pos
        · have hS₀_0 : S₀ p.1 p.2 = 0 := hpz S₀ hint₀.1
          have hS''_0 : S'' p.1 p.2 = 0 := by
            dsimp [S'']; simp only [rowMassShift_apply]
            split_ifs with c1 c2
            · exfalso; have h2 := c1.1 ▸ c1.2 ▸ hS₀_0; linarith
            · ring
            · exact hS₀_0
          linarith
      have hhk_mem : (h, k) ∈ active Ψ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk_not_zero⟩
      have hcard'' : (active Ψ'').card ≤ n := by
        have hlt_card : (active Ψ'').card < (active Ψ).card :=
          (Finset.card_le_card hsub_act).trans_lt (Finset.card_erase_lt_of_mem hhk_mem)
        omega
      have htarget_in : S_target ∈ Ψ'' := by
        refine ⟨hΨ'.2.1 hS_target, fun p hp ↦ ?_⟩
        by_cases hc1 : p.1 = h ∧ p.2 = k
        · rw [hc1.1, hc1.2]; exact hk_zero' S_target hS_target
        · have hp_not : p ∉ faceZeroSet Ψ → False := fun hp_not ↦ by
            have hS₀_p := hpos₀ p hp_not
            have hS''_pos : 0 < S'' p.1 p.2 := by
              dsimp [S'']; simp only [rowMassShift_apply]
              split_ifs with h_eq1
              · linarith
              · exact hS₀_p
            linarith [show S'' p.1 p.2 = 0 from hp]
          exact (by_contra hp_not : p ∈ faceZeroSet Ψ) S_target (hsub hS_target)
      exact ih Ψ'' hΨ'' hcard'' S'' hS''_min hint'' S_target htarget_in
    intro S hS
    by_cases hSS₀ : S = S₀
    · rwa [hSS₀]
    · have hΨ_closed : IsClosed Ψ := by
        rw [face_eq_zeroSet hΨ]; exact isClosed_faceOfZeroSet (faceZeroSet Ψ)
      obtain ⟨i₀, j₀, hij₀⟩ : ∃ i j, S i j ≠ S₀ i j := by
        by_contra hall; push Not at hall; exact hSS₀ (Matrix.ext hall)
      let δ := |S₀ i₀ j₀ - S i₀ j₀|
      have hδ : 0 < δ := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hij₀))
      have hray_bdd : ∀ P Q : Matrix (X ⊕ Y) (Y ⊕ X) ℝ, P ∈ Ψ →
          |Q i₀ j₀ - P i₀ j₀| = δ →
          ∀ u : ℝ, 0 ≤ u → (1 - u) • P + u • Q ∈ Ψ → u ≤ 2 / δ := by
        intro P Q hP hPQ u hu0 huΨ
        have hcc := mem_Icc_of_mem_biMappingPolytope (hΨ.2.1 huΨ) i₀ j₀
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hcc
        have heq : (1 - u) * P i₀ j₀ + u * Q i₀ j₀ - P i₀ j₀ = u * (Q i₀ j₀ - P i₀ j₀) := by ring
        have habs : u * δ ≤ 2 := by
          rw [← abs_of_nonneg hu0, ← hPQ, ← abs_mul, ← heq]
          have h1 : |(1 - u) * P i₀ j₀ + u * Q i₀ j₀| ≤ 1 := abs_le.mpr ⟨by linarith [hcc.1], hcc.2⟩
          have h2 : |P i₀ j₀| ≤ 1 := abs_le.mpr ⟨by linarith [(hΨ.2.1 hP).1 i₀ j₀],
            (mem_Icc_of_mem_biMappingPolytope (hΨ.2.1 hP) i₀ j₀).2⟩
          linarith [abs_sub ((1 - u) * P i₀ j₀ + u * Q i₀ j₀) (P i₀ j₀)]
        exact (le_div_iff₀ hδ).mpr habs
      have hray_comp : ∀ P Q : Matrix (X ⊕ Y) (Y ⊕ X) ℝ, P ∈ Ψ →
          |Q i₀ j₀ - P i₀ j₀| = δ →
          IsCompact {u : ℝ | 0 ≤ u ∧ (1 - u) • P + u • Q ∈ Ψ} := by
        intro P Q hP hPQ
        refine isCompact_Icc.of_isClosed_subset ?_
          (fun u hu ↦ ⟨hu.1, hray_bdd P Q hP hPQ u hu.1 hu.2⟩)
        exact isClosed_Ici.inter (hΨ_closed.preimage
          (((continuous_const.sub continuous_id).smul continuous_const).add
            (continuous_id.smul continuous_const)))
      let rayPos : Set ℝ := {u : ℝ | 0 ≤ u ∧ (1 - u) • S + u • S₀ ∈ Ψ}
      let rayNeg : Set ℝ := {v : ℝ | 0 ≤ v ∧ (1 - v) • S₀ + v • S ∈ Ψ}
      have hrayPos_comp : IsCompact rayPos := hray_comp S S₀ hS rfl
      have hrayNeg_comp : IsCompact rayNeg := hray_comp S₀ S hint₀.1 (abs_sub_comm _ _)
      obtain ⟨t, ht1, hSt⟩ := hint₀.2 S hS
      have ht_mem : t ∈ rayPos := ⟨by linarith, hSt⟩
      have h1_neg : (1 : ℝ) ∈ rayNeg := ⟨zero_le_one, by simpa using hS⟩
      let u_max := sSup rayPos
      let v_max := sSup rayNeg
      have hu_mem : u_max ∈ rayPos := hrayPos_comp.sSup_mem ⟨t, ht_mem⟩
      have hv_mem : v_max ∈ rayNeg := hrayNeg_comp.sSup_mem ⟨1, h1_neg⟩
      have hu_gt1 : 1 < u_max := lt_of_lt_of_le ht1 (le_csSup hrayPos_comp.bddAbove ht_mem)
      have hv_ge1 : 1 ≤ v_max := le_csSup hrayNeg_comp.bddAbove h1_neg
      let B := (1 - u_max) • S + u_max • S₀
      let A := (1 - v_max) • S₀ + v_max • S
      have hray_end_min : ∀ P Q : Matrix (X ⊕ Y) (Y ⊕ X) ℝ, P ∈ Ψ →
          ∀ u : ℝ, 1 ≤ u →
            (∀ r ∈ {u : ℝ | 0 ≤ u ∧ (1 - u) • P + u • Q ∈ Ψ}, r ≤ u) →
            (1 - u) • P + u • Q ∈ Ψ →
            IsMinOn (relaxObj X Y c) (biMappingPolytope X Y) ((1 - u) • P + u • Q) := by
        intro P Q hP u hu1 hsup huΨ
        let E := (1 - u) • P + u • Q
        have hE_not_int : ¬ IsRelInterior E Ψ := by
          intro hEint
          obtain ⟨τ, hτ1, hτE⟩ := hEint.2 P hP
          have heq : (1 - τ) • P + τ • E = (1 - τ * u) • P + (τ * u) • Q := by
            ext i j; simp only [E, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
          rw [heq] at hτE
          nlinarith [hsup (τ * u) ⟨by positivity, hτE⟩]
        let Ψ_E := faceOfZeroSet X Y {p | E p.1 p.2 = 0}
        have hΨ_E : IsPolytopeFace X Y Ψ_E := isPolytopeFace_faceOfZeroSet X Y _
        have hsub_E : Ψ_E ⊆ Ψ := by
          rw [face_eq_zeroSet hΨ]; exact fun M hM ↦ ⟨hM.1, fun p hp ↦ hM.2 p (hp E huΨ)⟩
        have hne_E : Ψ_E ≠ Ψ := fun heq ↦
          hE_not_int (heq ▸ isRelInterior_self_faceOfZeroSet (hΨ.2.1 huΨ))
        exact hproper Ψ_E hΨ_E hsub_E hne_E E ⟨hΨ.2.1 huΨ, fun _ hp ↦ hp⟩
      let m := relaxObj X Y c S₀
      have hA_eq : relaxObj X Y c A = m := le_antisymm
        (hray_end_min S₀ S hint₀.1 v_max hv_ge1 (fun _ hr ↦ le_csSup hrayNeg_comp.bddAbove hr)
          hv_mem.2 (hΨ.2.1 hint₀.1)) (hmin₀ (hΨ.2.1 hv_mem.2))
      have hB_eq : relaxObj X Y c B = m := le_antisymm
        (hray_end_min S S₀ hS u_max hu_gt1.le (fun _ hr ↦ le_csSup hrayPos_comp.bddAbove hr)
          hu_mem.2 (hΨ.2.1 hint₀.1)) (hmin₀ (hΨ.2.1 hu_mem.2))
      let D := u_max + v_max - 1
      have hD_pos : 0 < D := by dsimp [D]; linarith
      let t₀ := v_max / D
      let s₀ := (v_max - 1) / D
      have hS₀_comb : S₀ = (1 - t₀) • A + t₀ • B := by
        ext i j; simp only [A, B, t₀, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        field_simp [hD_pos.ne']; dsimp [D]; ring
      have hS_comb : S = (1 - s₀) • A + s₀ • B := by
        ext i j; simp only [A, B, s₀, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        field_simp [hD_pos.ne']; dsimp [D]; ring
      have hS_eq : relaxObj X Y c S = m :=
        three_collinear_min_eq hA_eq hB_eq (div_pos (by linarith) hD_pos)
          ((div_lt_one hD_pos).mpr (by dsimp [D]; linarith)) hS₀_comb rfl hS_comb
      intro M hM; rw [hS_eq]; exact hmin₀ hM

/-- Lemma 2, `intrinsicInterior` form: if $c \ge 1$ and
$\mathbf{S}^* \in \mathrm{intrinsicInterior}_{\mathbb{R}}(\Phi)$ minimizes $\sigma_c$ on
$\mathcal{S}$, then every point of $\Phi$ minimizes $\sigma_c$ on $\mathcal{S}$. -/
theorem face_subset_argmin_of_mem_intrinsicInterior {X Y : Type*} [Fintype X] [Fintype Y]
    [Nonempty X] [PseudoMetricSpace X] [PseudoMetricSpace Y] {c : ℝ} (hc : 1 ≤ c)
    {Φ : Set (Matrix (X ⊕ Y) (Y ⊕ X) ℝ)} (hΦ : IsPolytopeFace X Y Φ)
    {S_star : Matrix (X ⊕ Y) (Y ⊕ X) ℝ}
    (hmin : IsMinOn (relaxObj X Y c) (biMappingPolytope X Y) S_star)
    (hint : S_star ∈ intrinsicInterior ℝ Φ) :
    ∀ S ∈ Φ, IsMinOn (relaxObj X Y c) (biMappingPolytope X Y) S :=
  face_subset_argmin_of_relInterior_mem hc hΦ hmin
    ((mem_intrinsicInterior_iff_isRelInterior hΦ).mp hint)

/-- Lemma 3: every nearest vertex $\mathbf{R} \in \mathcal{R}$ to a
point $\mathbf{S}$ in a face $\Phi$ of $\mathcal{S}$ belongs to $\Phi$. -/
theorem isVertexProj_mem_face [Fintype X] [Fintype Y] [Nonempty X]
    {Φ : Set (Matrix (X ⊕ Y) (Y ⊕ X) ℝ)} (hΦ : IsPolytopeFace X Y Φ)
    {S : Matrix (X ⊕ Y) (Y ⊕ X) ℝ} (hS : S ∈ Φ)
    {R : Matrix (X ⊕ Y) (Y ⊕ X) ℝ} (hR : IsVertexProj X Y S R) :
    R ∈ Φ := by
  classical
  rw [face_eq_zeroSet hΦ]
  refine ⟨hR.1.1, fun p hp ↦ ?_⟩
  by_contra hRne
  have hR1 : R p.1 p.2 = 1 := (hR.1.2 p.1 p.2).resolve_left hRne
  have hS0 : S p.1 p.2 = 0 := hp S hS
  have hex_pos : ∃ j₁ : Y ⊕ X, 0 < S p.1 j₁ ∧
      (∀ x x', ¬ (p.1 = Sum.inl x ∧ j₁ = Sum.inr x')) ∧
      (∀ y y', ¬ (p.1 = Sum.inr y ∧ j₁ = Sum.inl y')) := by
    rcases p with ⟨x | y, _⟩
    · obtain ⟨y₁, -, hy₁⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ)
        (by rw [sum_inl_inl_eq_one_of_mem_biMappingPolytope (hΦ.2.1 hS) x]; exact one_ne_zero)
      refine ⟨Sum.inl y₁, lt_of_le_of_ne ((hΦ.2.1 hS).1 _ _) (Ne.symm hy₁), ?_, ?_⟩
      · intro _ _ h; cases h.2
      · intro _ _ h; cases h.1
    · obtain ⟨x₁, -, hx₁⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ)
        (by rw [sum_inr_inr_eq_one_of_mem_biMappingPolytope (hΦ.2.1 hS) y]; exact one_ne_zero)
      refine ⟨Sum.inr x₁, lt_of_le_of_ne ((hΦ.2.1 hS).1 _ _) (Ne.symm hx₁), ?_, ?_⟩
      · intro _ _ h; cases h.1
      · intro _ _ h; cases h.2
  obtain ⟨j₁, hj₁_pos, hblk1, hblk2⟩ := hex_pos
  have hjne : j₁ ≠ p.2 := fun heq ↦ by rw [heq, hS0] at hj₁_pos; linarith
  have hR_j₁ : R p.1 j₁ = 0 := by
    have hsum := hR.1.1.2.2.2 p.1
    have hle : R p.1 p.2 + R p.1 j₁ ≤ ∑ j : Y ⊕ X, R p.1 j :=
      Finset.add_le_sum (fun j _ ↦ hR.1.1.1 p.1 j)
        (Finset.mem_univ p.2) (Finset.mem_univ j₁) hjne.symm
    linarith [hR.1.1.1 p.1 j₁]
  let R' := rowMassShift R p.1 j₁ p.2 1
  have hR'_mem : R' ∈ biMappingVertices X Y := by
    refine ⟨rowMassShift_mem_biMappingPolytope hR.1.1 hjne zero_le_one (by linarith) hblk1 hblk2,
      fun i j ↦ ?_⟩
    dsimp [R']; simp only [rowMassShift_apply]
    split_ifs
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)
    · exact hR.1.2 i j
  have hinner_diff : frobInner S R' - frobInner S R = S p.1 j₁ := by
    rw [frobInner_comm S R', frobInner_comm S R]
    have hd := frobInner_rowMassShift_sub R S (h := p.1) hjne 1
    dsimp [R']; linarith
  have hsq1 := entrywiseFrobNormSq_sub S R
  have hsq2 := entrywiseFrobNormSq_sub S R'
  rw [entrywiseFrobNormSq_eq_card_of_mem_biMappingVertices hR.1] at hsq1
  rw [entrywiseFrobNormSq_eq_card_of_mem_biMappingVertices hR'_mem] at hsq2
  linarith [hR.2 R' hR'_mem]

/-- Lemma 3, chosen projection form: if $\mathbf{S} \in \Phi$ for
a face $\Phi$ of $\mathcal{S}$, then $\mathrm{proj}_{\mathcal{R}}(\mathbf{S}) \in \Phi$. -/
theorem vertexProj_mem_face [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {Φ : Set (Matrix (X ⊕ Y) (Y ⊕ X) ℝ)} (hΦ : IsPolytopeFace X Y Φ)
    {S : Matrix (X ⊕ Y) (Y ⊕ X) ℝ} (hS : S ∈ Φ) :
    vertexProj X Y S ∈ Φ :=
  isVertexProj_mem_face hΦ hS (vertexProj_isVertexProj X Y S)

/-- Theorem 2, pseudometric form: if
$c \ge \left(\frac{(n+m)^2 - n - m}{2}\right)^{1/\rho}$ and $\mathbf{S}^* \in \mathcal{S}$
minimizes $\sigma_c$ on $\mathcal{S}$, then any nearest vertex $\mathbf{R}^*$ to $\mathbf{S}^*$
minimizes `matrixDistortion` on $\mathcal{R}$. -/
theorem isVertexProj_mem_argmin_matrixDistortion [Fintype X] [Fintype Y] [Nonempty X]
    [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (hcard : 3 ≤ Fintype.card (X ⊕ Y)) (hrho : 0 < distortionGap X Y)
    {c : ℝ}
    (hc : (((Fintype.card (X ⊕ Y) : ℝ) ^ 2 - (Fintype.card (X ⊕ Y) : ℝ)) / 2) ^
      (1 / distortionGap X Y) ≤ c)
    {S_star : Matrix (X ⊕ Y) (Y ⊕ X) ℝ} (hS : S_star ∈ biMappingPolytope X Y)
    (hmin : IsMinOn (relaxObj X Y c) (biMappingPolytope X Y) S_star)
    {R_star : Matrix (X ⊕ Y) (Y ⊕ X) ℝ} (hproj : IsVertexProj X Y S_star R_star) :
    IsMinOn (matrixDistortion X Y) (biMappingVertices X Y) R_star := by
  have hc1 : 1 ≤ c := by
    have hN : 3 ≤ (Fintype.card (X ⊕ Y) : ℝ) := by exact_mod_cast hcard
    have hbase : 1 ≤ ((Fintype.card (X ⊕ Y) : ℝ) ^ 2 - (Fintype.card (X ⊕ Y) : ℝ)) / 2 := by
      nlinarith
    exact (Real.one_le_rpow hbase (div_nonneg zero_le_one hrho.le)).trans hc
  let Φ := faceOfZeroSet X Y {p | S_star p.1 p.2 = 0}
  have hΦ : IsPolytopeFace X Y Φ := isPolytopeFace_faceOfZeroSet X Y _
  have hSΦ : S_star ∈ Φ := ⟨hS, fun _ hp ↦ hp⟩
  have hR_min_S : IsMinOn (relaxObj X Y c) (biMappingPolytope X Y) R_star :=
    face_subset_argmin_of_relInterior_mem hc1 hΦ hmin (isRelInterior_self_faceOfZeroSet hS)
      R_star (isVertexProj_mem_face hΦ hSΦ hproj)
  exact argmin_relaxObj_vertices_subset_argmin_matrixDistortion hcard hrho hc hproj.1
    fun R hR ↦ hR_min_S (biMappingVertices_subset_biMappingPolytope X Y hR)

/-- Theorem 2: for finite nonempty metric spaces $X, Y$ with
$|X \oplus Y| \ge 3$, positive distortion gap $\rho > 0$, and
$c \ge \left(\frac{(n+m)^2 - n - m}{2}\right)^{1/\rho}$, if $\mathbf{S}^* \in \mathcal{S}$
minimizes $\sigma_c$ on $\mathcal{S}$, then $\mathrm{proj}_{\mathcal{R}}(\mathbf{S}^*)$ minimizes
`matrixDistortion` on $\mathcal{R}$ and delivers the Gromov--Hausdorff distance
$d_{\mathrm{GH}}(X, Y) = \frac{1}{2}\mathrm{dis}(\mathrm{proj}_{\mathcal{R}}(\mathbf{S}^*))$. -/
theorem vertexProj_mem_argmin_matrixDistortion [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    [MetricSpace X] [MetricSpace Y]
    (hcard : 3 ≤ Fintype.card (X ⊕ Y)) (hrho : 0 < distortionGap X Y)
    {c : ℝ}
    (hc : (((Fintype.card (X ⊕ Y) : ℝ) ^ 2 - (Fintype.card (X ⊕ Y) : ℝ)) / 2) ^
      (1 / distortionGap X Y) ≤ c)
    {S_star : Matrix (X ⊕ Y) (Y ⊕ X) ℝ} (hS : S_star ∈ biMappingPolytope X Y)
    (hmin : IsMinOn (relaxObj X Y c) (biMappingPolytope X Y) S_star) :
    IsMinOn (matrixDistortion X Y) (biMappingVertices X Y) (vertexProj X Y S_star) ∧
      GromovHausdorff.ghDist X Y = (1 / 2) * matrixDistortion X Y (vertexProj X Y S_star) := by
  have hproj := vertexProj_isVertexProj X Y S_star
  have hargmin := isVertexProj_mem_argmin_matrixDistortion hcard hrho hc hS hmin hproj
  refine ⟨hargmin, ?_⟩
  rw [ghDist_eq_half_sInf_matrixDistortion]
  congr 1
  have himg_bdd : BddBelow (matrixDistortion X Y '' biMappingVertices X Y) :=
    ⟨0, by rintro _ ⟨R, _, rfl⟩; exact entrywiseSupNorm_nonneg _⟩
  refine le_antisymm (csInf_le himg_bdd ⟨vertexProj X Y S_star, hproj.1, rfl⟩)
    (le_csInf ⟨_, ⟨vertexProj X Y S_star, hproj.1, rfl⟩⟩ ?_)
  rintro _ ⟨R, hR, rfl⟩
  exact hargmin hR

/-- Unconditional metric-space form of Theorem 2: for finite nonempty
metric spaces with $|X \oplus Y| \ge 3$, positivity of $\rho(X, Y)$ holds automatically, so the
threshold condition alone guarantees exactness of $\mathrm{proj}_{\mathcal{R}}(\mathbf{S}^*)$. -/
theorem vertexProj_mem_argmin_of_three_le_card [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    [MetricSpace X] [MetricSpace Y]
    (hcard : 3 ≤ Fintype.card (X ⊕ Y))
    {c : ℝ}
    (hc : (((Fintype.card (X ⊕ Y) : ℝ) ^ 2 - (Fintype.card (X ⊕ Y) : ℝ)) / 2) ^
      (1 / distortionGap X Y) ≤ c)
    {S_star : Matrix (X ⊕ Y) (Y ⊕ X) ℝ} (hS : S_star ∈ biMappingPolytope X Y)
    (hmin : IsMinOn (relaxObj X Y c) (biMappingPolytope X Y) S_star) :
    IsMinOn (matrixDistortion X Y) (biMappingVertices X Y) (vertexProj X Y S_star) ∧
      GromovHausdorff.ghDist X Y = (1 / 2) * matrixDistortion X Y (vertexProj X Y S_star) :=
  vertexProj_mem_argmin_matrixDistortion hcard (distortionGap_pos_of_three_le_card hcard) hc hS hmin

end PolytopeFaces

end Papers.arxiv_2307_13660

end
