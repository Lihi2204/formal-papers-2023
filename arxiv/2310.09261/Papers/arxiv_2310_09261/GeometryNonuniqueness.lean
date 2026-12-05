module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mireille Boutin, Gregor Kemper, "Global
   Positioning: the Uniqueness Question and a New Solution Method", arXiv:2310.09261 (v1),
   https://arxiv.org/abs/2310.09261v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_09261.Defs
public import Papers.arxiv_2310_09261.SolutionMethod
public import Papers.arxiv_2310_09261.FocusQuadrics

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Section 3.1: Geometric Characterization of Nonuniqueness

This module formalizes Theorem 3.1 (, Parts –)
of Mireille Boutin and Gregor Kemper, *Global Positioning: the Uniqueness Question and a New
Solution Method* (`arXiv:2310.09261v1`), entirely under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main results

* `Papers.arxiv_2310_09261.theorem_tUnique_partA`,
  `Papers.arxiv_2310_09261.theorem_tUnique_partA_eq`,
  `Papers.arxiv_2310_09261.theorem_tUnique_partA_unique`:
  equivalence between `rank(A) < n + 2` and all `a_i` lying on the same sheet of a unique
  `FocusQuadric n` with focus `x`.
* `Papers.arxiv_2310_09261.theorem_tUnique_partB` through
  `Papers.arxiv_2310_09261.theorem_tUnique_partF`:
  eccentricity, discriminant `4 l^2`, spheroid/sphere, hyperboloid, cone, and paraboloid
  interpretations of , , , and
   (–).
* `Papers.arxiv_2310_09261.theorem_tUnique`:
  complete geometric characterization of when  has two solutions vs. a unique
  solution `(t, x)`.

## Source correspondence

* `unknown_emission.tex`, Section 3 (`sGeometry`, lines 1085–1344):
  (–).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_09261

open scoped RealInnerProductSpace
open Finset

noncomputable section

private lemma not_collinear_of_not_mem_affineHyperplane {m n : ℕ} (hn : 2 ≤ n)
    {a : Fin m → EuclideanSpace ℝ (Fin n)}
    (hnh : ¬ ∃ H, IsAffineHyperplane H ∧ ∀ i, a i ∈ H) :
    ¬ Collinear ℝ (Set.range a) := by
  intro hcol
  rw [collinear_iff_exists_forall_eq_smul_vadd] at hcol
  rcases hcol with ⟨p₀, v, hv⟩
  let L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n)) := AffineSubspace.mk' p₀ (ℝ ∙ v)
  have hle : affineSpan ℝ (Set.range a) ≤ L := by
    refine affineSpan_le.mpr ?_
    rintro p ⟨i, rfl⟩
    obtain ⟨r, hr⟩ := hv (a i) ⟨i, rfl⟩
    change a i ∈ AffineSubspace.mk' p₀ (ℝ ∙ v)
    rw [AffineSubspace.mem_mk', hr, vadd_vsub]
    exact Submodule.smul_mem _ r (Submodule.mem_span_singleton_self v)
  have htop : affineSpan ℝ (Set.range a) = ⊤ :=
    (not_mem_affineHyperplane_iff_affineSpan_eq_top (by omega) a).mp hnh
  rw [htop, top_le_iff] at hle
  have hdir : (ℝ ∙ v : Submodule ℝ (EuclideanSpace ℝ (Fin n))) = ⊤ := by
    have := congrArg AffineSubspace.direction hle
    simpa [L] using this
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) ≤ 1 := by
    rw [← finrank_top ℝ (EuclideanSpace ℝ (Fin n)), ← hdir]
    simpa using finrank_span_le_card ({v} : Set _)
  rw [finrank_euclideanSpace_fin] at hfin
  omega

private lemma pos_card_of_not_mem_affineHyperplane {m n : ℕ} (hn : 2 ≤ n)
    {a : Fin m → EuclideanSpace ℝ (Fin n)}
    (hnh : ¬ ∃ H, IsAffineHyperplane H ∧ ∀ i, a i ∈ H) : 0 < m := by
  have hm := not_mem_affineHyperplane_le_card (by omega) hnh
  omega

/-- Under `Setup` and `rank(A) < n + 2`, the quadric locus defined by `(x, vecU, scalarAlpha)` at
`t = 0` is non-collinear. -/
theorem not_collinear_focusQuadricSet_of_rank_lt {m n : ℕ} (hn : 2 ≤ n)
    {a : Fin m → EuclideanSpace ℝ (Fin n)}
    (hnh : ¬ ∃ H, IsAffineHyperplane H ∧ ∀ i, a i ∈ H)
    (x : EuclideanSpace ℝ (Fin n))
    (hA : (matrixA a (setupTimes a x 0)).rank < n + 2) :
    ¬ Collinear ℝ
      (focusQuadricSet x (vecU a (setupTimes a x 0)) (scalarAlpha a (setupTimes a x 0))) := by
  have hside := (lemma_lSide_rank_lt_iff (by omega) hnh x).mp hA
  have hsub :
      Set.range a ⊆
        focusQuadricSet x (vecU a (setupTimes a x 0)) (scalarAlpha a (setupTimes a x 0)) := by
    rintro _ ⟨i, rfl⟩
    rw [focusQuadricSet_eq_union_sheets]
    exact Or.inl ((hside i).symm)
  exact fun hcol ↦ not_collinear_of_not_mem_affineHyperplane hn hnh (hcol.subset hsub)

/-- Explicit characterization of the unique `FocusQuadric n` whose sheet contains all `a_i`. -/
theorem theorem_tUnique_partA_eq {m n : ℕ} (hn : 2 ≤ n)
    {a : Fin m → EuclideanSpace ℝ (Fin n)}
    (hnh : ¬ ∃ H, IsAffineHyperplane H ∧ ∀ i, a i ∈ H)
    (x : EuclideanSpace ℝ (Fin n)) {Q : FocusQuadric n}
    (hF : Q.focus = x) (hS : ∃ S, Q.IsSheet S ∧ ∀ i, a i ∈ S)
    (hnc :
      ¬ Collinear ℝ
        (focusQuadricSet x (vecU a (setupTimes a x 0)) (scalarAlpha a (setupTimes a x 0)))) :
    Q =
      FocusQuadric.mk x (vecU a (setupTimes a x 0)) (scalarAlpha a (setupTimes a x 0)) hnc := by
  obtain ⟨S, hSQ, haS⟩ := hS
  induction Q using FocusQuadric.ind with
  | h F u' α' hnc' =>
    simp only [FocusQuadric.focus_mk, FocusQuadric.isSheet_mk] at hF hSQ
    rcases hF with rfl
    rw [FocusQuadric.mk_eq_mk_iff]
    refine ⟨rfl, ?_⟩
    rcases hSQ.2 with rfl | rfl
    · have hside : ∀ i : Fin m, ⟪u', a i⟫ - α' = ‖a i - F‖ := fun i ↦
        (mem_posSheet.mp (haS i)).symm
      exact Or.inl (lemma_lSide_unique (by omega) hnh F u' α' hside)
    · have hside : ∀ i : Fin m, ⟪-u', a i⟫ - (-α') = ‖a i - F‖ := fun i ↦ by
        have hi := mem_negSheet.mp (haS i)
        rw [inner_neg_left]
        linarith
      obtain ⟨hu, hα⟩ := lemma_lSide_unique (by omega) hnh F (-u') (-α') hside
      exact Or.inr ⟨by rw [← hu, neg_neg], by linarith⟩

private lemma setupTimes_zero_eq_sub {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    setupTimes a x 0 = fun i ↦ setupTimes a x t i - t := by
  conv_lhs => rw [← sub_self t]
  exact setupTimes_sub_const a x t t

/-- Part (a) of Theorem 3.1: `rank(A) < n + 2` if and only if all `a_i` lie
on the same sheet of some `FocusQuadric n` with focus `x`. -/
theorem theorem_tUnique_partA {m n : ℕ} (hn : 2 ≤ n)
    {a : Fin m → EuclideanSpace ℝ (Fin n)}
    (hnh : ¬ ∃ H, IsAffineHyperplane H ∧ ∀ i, a i ∈ H)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    (matrixA a (setupTimes a x t)).rank < n + 2 ↔
      ∃ Q : FocusQuadric n, Q.focus = x ∧ ∃ S, Q.IsSheet S ∧ ∀ i, a i ∈ S := by
  have h0eq := setupTimes_zero_eq_sub a x t
  have hrk0 : (matrixA a (setupTimes a x 0)).rank = (matrixA a (setupTimes a x t)).rank := by
    rw [h0eq, rank_matrixA_shift]
  constructor
  · intro hA
    have hA0 : (matrixA a (setupTimes a x 0)).rank < n + 2 := hrk0 ▸ hA
    have hnc := not_collinear_focusQuadricSet_of_rank_lt hn hnh x hA0
    let u₀ := vecU a (setupTimes a x 0)
    let α₀ := scalarAlpha a (setupTimes a x 0)
    have hside := (lemma_lSide_rank_lt_iff (by omega) hnh x).mp hA0
    have hm : 0 < m := pos_card_of_not_mem_affineHyperplane hn hnh
    let i₀ : Fin m := ⟨0, hm⟩
    refine ⟨FocusQuadric.mk x u₀ α₀ hnc, rfl, posSheet x u₀ α₀, ?_, fun i ↦ (hside i).symm⟩
    rw [FocusQuadric.isSheet_mk]
    exact ⟨⟨a i₀, (hside i₀).symm⟩, Or.inl rfl⟩
  · rintro ⟨Q, hF, S, hSQ, haS⟩
    obtain ⟨u', α', hside⟩ :
        ∃ (u' : EuclideanSpace ℝ (Fin n)) (α' : ℝ), ∀ i : Fin m, ⟪u', a i⟫ - α' = ‖a i - x‖ := by
      induction Q using FocusQuadric.ind with
      | h F u' α' hnc' =>
        simp only [FocusQuadric.focus_mk, FocusQuadric.isSheet_mk] at hF hSQ
        rcases hF with rfl
        rcases hSQ.2 with rfl | rfl
        · exact ⟨u', α', fun i ↦ (mem_posSheet.mp (haS i)).symm⟩
        · exact ⟨-u', -α', fun i ↦ by
            have hi := mem_negSheet.mp (haS i)
            rw [inner_neg_left]
            linarith⟩
    obtain ⟨hu, hα⟩ := lemma_lSide_unique (by omega) hnh x u' α' hside
    have hside0 :
        ∀ i : Fin m,
          ⟪vecU a (setupTimes a x 0), a i⟫ - scalarAlpha a (setupTimes a x 0) = ‖a i - x‖ := by
      simpa [hu, hα] using hside
    have hA0 : (matrixA a (setupTimes a x 0)).rank < n + 2 :=
      (lemma_lSide_rank_lt_iff (by omega) hnh x).mpr hside0
    rwa [hrk0] at hA0

/-- Uniqueness in Part (a) of Theorem 3.1. -/
theorem theorem_tUnique_partA_unique {m n : ℕ} (hn : 2 ≤ n)
    {a : Fin m → EuclideanSpace ℝ (Fin n)}
    (hnh : ¬ ∃ H, IsAffineHyperplane H ∧ ∀ i, a i ∈ H)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ)
    (hA : (matrixA a (setupTimes a x t)).rank < n + 2) :
    ∃! Q : FocusQuadric n, Q.focus = x ∧ ∃ S, Q.IsSheet S ∧ ∀ i, a i ∈ S := by
  have h0eq := setupTimes_zero_eq_sub a x t
  have hA0 : (matrixA a (setupTimes a x 0)).rank < n + 2 := by
    rwa [h0eq, rank_matrixA_shift]
  have hnc := not_collinear_focusQuadricSet_of_rank_lt hn hnh x hA0
  obtain ⟨Q₀, hF₀, hS₀⟩ := (theorem_tUnique_partA hn hnh x t).mp hA
  refine ⟨Q₀, ⟨hF₀, hS₀⟩, ?_⟩
  rintro Q ⟨hF, hS⟩
  have hQ :
      Q = FocusQuadric.mk x (vecU a (setupTimes a x 0)) (scalarAlpha a (setupTimes a x 0)) hnc :=
    theorem_tUnique_partA_eq hn hnh x hF hS hnc
  have hQ₀ :
      Q₀ =
        FocusQuadric.mk x (vecU a (setupTimes a x 0)) (scalarAlpha a (setupTimes a x 0)) hnc :=
    theorem_tUnique_partA_eq hn hnh x hF₀ hS₀ hnc
  exact hQ.trans hQ₀.symm

private lemma quadric_facts_of_sheet {m n : ℕ} (hn : 2 ≤ n)
    {a : Fin m → EuclideanSpace ℝ (Fin n)}
    (hnh : ¬ ∃ H, IsAffineHyperplane H ∧ ∀ i, a i ∈ H)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) {Q : FocusQuadric n}
    (hF : Q.focus = x) (hS : ∃ S, Q.IsSheet S ∧ ∀ i, a i ∈ S) :
    (matrixA a (setupTimes a x 0)).rank = n + 1 ∧
      (matrixA a (setupTimes a x t)).rank = n + 1 ∧
      Q.eccentricity = ‖vecU a (setupTimes a x 0)‖ ∧
      Q.eccentricity = ‖vecU a (setupTimes a x t)‖ ∧
      Q.semilatusRectum = |⟪vecU a (setupTimes a x 0), x⟫ - scalarAlpha a (setupTimes a x 0)| ∧
      (∀ i : Fin m,
        a i ∈ posSheet x (vecU a (setupTimes a x 0)) (scalarAlpha a (setupTimes a x 0))) ∧
      quadDiscriminant a (setupTimes a x t) = 4 * Q.semilatusRectum ^ 2 ∧
      quadLeadCoeff a (setupTimes a x t) = Q.eccentricity ^ 2 - 1 ∧
      ∃ hnc :
          ¬ Collinear ℝ
            (focusQuadricSet x (vecU a (setupTimes a x 0)) (scalarAlpha a (setupTimes a x 0))),
        Q = FocusQuadric.mk x (vecU a (setupTimes a x 0))
          (scalarAlpha a (setupTimes a x 0)) hnc := by
  have hB : (matrixB a).rank = n + 1 :=
    (not_mem_affineHyperplane_iff_matrixB_rank (by omega) a).mp hnh
  have h0eq := setupTimes_zero_eq_sub a x t
  have hAt_lt : (matrixA a (setupTimes a x t)).rank < n + 2 :=
    (theorem_tUnique_partA hn hnh x t).mpr ⟨Q, hF, hS⟩
  have hA0_lt : (matrixA a (setupTimes a x 0)).rank < n + 2 := by
    rwa [h0eq, rank_matrixA_shift]
  have hAt_eq : (matrixA a (setupTimes a x t)).rank = n + 1 := by
    have hle := hB ▸ rank_matrixB_le_rank_matrixA a (setupTimes a x t)
    omega
  have hA0_eq : (matrixA a (setupTimes a x 0)).rank = n + 1 := by
    rwa [h0eq, rank_matrixA_shift]
  have hnc := not_collinear_focusQuadricSet_of_rank_lt hn hnh x hA0_lt
  have hQ_eq := theorem_tUnique_partA_eq hn hnh x hF hS hnc
  have hu_shift : vecU a (setupTimes a x 0) = vecU a (setupTimes a x t) := by
    rw [h0eq, vecU_shift a hB]
  have hecc : Q.eccentricity = ‖vecU a (setupTimes a x 0)‖ := by
    rw [hQ_eq, FocusQuadric.eccentricity_mk]
  have hsl :
      Q.semilatusRectum = |⟪vecU a (setupTimes a x 0), x⟫ - scalarAlpha a (setupTimes a x 0)| := by
    rw [hQ_eq, FocusQuadric.semilatusRectum_mk]
  have hside := (lemma_lSide_rank_lt_iff (by omega) hnh x).mp hA0_lt
  obtain ⟨hv0, hβ0⟩ := lemma_lSide_vecV_scalarBeta (by omega) hnh x
  have hdisc : quadDiscriminant a (setupTimes a x t) = 4 * Q.semilatusRectum ^ 2 := by
    rw [← quadDiscriminant_shift a hB (setupTimes a x t) t, ← h0eq, quadDiscriminant_def,
      quadHalfLinearCoeff_def, quadConstCoeff_def, hv0, hβ0, hsl, sq_abs]
    ring
  have hlead : quadLeadCoeff a (setupTimes a x t) = Q.eccentricity ^ 2 - 1 := by
    rw [quadLeadCoeff_def, ← hu_shift, ← hecc]
  exact ⟨hA0_eq, hAt_eq, hecc, hu_shift ▸ hecc, hsl, fun i ↦ (hside i).symm,
    hdisc, hlead, hnc, hQ_eq⟩

private lemma shiftSol_image_of_iff {n : ℕ} (P₀ Pₜ : ℝ × EuclideanSpace ℝ (Fin n) → Prop)
    (t : ℝ) (hiff : ∀ r y, P₀ (r - t, y) ↔ Pₜ (r, y)) :
    (fun s : ℝ × EuclideanSpace ℝ (Fin n) ↦ (s.1 + t, s.2)) '' {sol | P₀ sol} =
      {sol | Pₜ sol} := by
  ext ⟨r, y⟩
  simp only [Set.mem_image, Set.mem_ofPred_eq, Prod.exists]
  constructor
  · rintro ⟨r₀, y₀, h, hxy⟩
    have hr : r = r₀ + t := (congrArg Prod.fst hxy).symm
    have hy : y = y₀ := (congrArg Prod.snd hxy).symm
    subst hr hy
    rw [← hiff (r₀ + t) y]
    simpa [add_sub_cancel_right] using h
  · intro h
    refine ⟨r - t, y, (hiff r y).mpr h, Prod.ext (sub_add_cancel r t) rfl⟩

private lemma shiftSol_image_basic {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    (fun s : ℝ × EuclideanSpace ℝ (Fin n) ↦ (s.1 + t, s.2)) ''
        {sol | IsBasicSolution a (setupTimes a x 0) sol} =
      {sol | IsBasicSolution a (setupTimes a x t) sol} :=
  shiftSol_image_of_iff _ _ t fun r y ↦ by
    rw [setupTimes_zero_eq_sub, isBasicSolution_shift]

private lemma shiftSol_image_abs {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    (fun s : ℝ × EuclideanSpace ℝ (Fin n) ↦ (s.1 + t, s.2)) ''
        {sol | IsAbsoluteSolution a (setupTimes a x 0) sol} =
      {sol | IsAbsoluteSolution a (setupTimes a x t) sol} :=
  shiftSol_image_of_iff _ _ t fun r y ↦ by
    rw [setupTimes_zero_eq_sub, isAbsoluteSolution_shift]

private lemma shiftSol_image_quad {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n))
    (hB : (matrixB a).rank = n + 1) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    (fun s : ℝ × EuclideanSpace ℝ (Fin n) ↦ (s.1 + t, s.2)) ''
        {sol | IsQuadraticSolution a (setupTimes a x 0) sol} =
      {sol | IsQuadraticSolution a (setupTimes a x t) sol} :=
  shiftSol_image_of_iff _ _ t fun r y ↦ by
    rw [setupTimes_zero_eq_sub, isQuadraticSolution_shift a hB]

private lemma shiftSol_inj (t : ℝ) {n : ℕ} :
    Function.Injective (fun s : ℝ × EuclideanSpace ℝ (Fin n) ↦ (s.1 + t, s.2)) := by
  rintro ⟨r₁, y₁⟩ ⟨r₂, y₂⟩ h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  exact Prod.ext (add_right_cancel h1) h2

private lemma isQuadraticSolution_t0_iff {m n : ℕ} (hn : 2 ≤ n)
    {a : Fin m → EuclideanSpace ℝ (Fin n)}
    (hnh : ¬ ∃ H, IsAffineHyperplane H ∧ ∀ i, a i ∈ H)
    (x : EuclideanSpace ℝ (Fin n)) (sol : ℝ × EuclideanSpace ℝ (Fin n)) :
    IsQuadraticSolution a (setupTimes a x 0) sol ↔
      ((‖vecU a (setupTimes a x 0)‖ ^ 2 - 1) * sol.1 ^ 2 +
          2 * (⟪vecU a (setupTimes a x 0), x⟫ - scalarAlpha a (setupTimes a x 0)) * sol.1 = 0) ∧
        sol.2 = sol.1 • vecU a (setupTimes a x 0) + x := by
  obtain ⟨hv0, hβ0⟩ := lemma_lSide_vecV_scalarBeta (by omega) hnh x
  simp only [isQuadraticSolution_iff, quadLeadCoeff_def, quadHalfLinearCoeff_def,
    quadConstCoeff_def, hv0, hβ0, sub_self, add_zero]

/-- Part (b) of Theorem 3.1: eccentricity equals `‖vecU‖`, and when
`e ≠ 1`, the quadratic discriminant equals `4 |l|^2`. -/
theorem theorem_tUnique_partB {m n : ℕ} (hn : 2 ≤ n)
    {a : Fin m → EuclideanSpace ℝ (Fin n)}
    (hnh : ¬ ∃ H, IsAffineHyperplane H ∧ ∀ i, a i ∈ H)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) {Q : FocusQuadric n}
    (hF : Q.focus = x) (hS : ∃ S, Q.IsSheet S ∧ ∀ i, a i ∈ S) :
    Q.eccentricity = ‖vecU a (setupTimes a x t)‖ ∧
      (Q.eccentricity ≠ 1 →
        quadDiscriminant a (setupTimes a x t) = 4 * Q.semilatusRectum ^ 2) := by
  obtain ⟨_, _, _, hecc_t, _, _, hdisc, _⟩ := quadric_facts_of_sheet hn hnh x t hF hS
  exact ⟨hecc_t, fun _ ↦ hdisc⟩

private lemma spheroid_or_sphere_forward {m n : ℕ} (hn : 2 ≤ n)
    {a : Fin m → EuclideanSpace ℝ (Fin n)}
    (hnh : ¬ ∃ H, IsAffineHyperplane H ∧ ∀ i, a i ∈ H)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) {Q : FocusQuadric n}
    (hF : Q.focus = x) (hS : ∃ S, Q.IsSheet S ∧ ∀ i, a i ∈ S)
    (hsph : Q.IsProlateSpheroid ∨ Q.IsSphere) :
    {sol | IsAbsoluteSolution a (setupTimes a x t) sol}.ncard = 2 ∧
      {sol | IsBasicSolution a (setupTimes a x t) sol}.ncard = 1 ∧
      (∃! sol : ℝ × EuclideanSpace ℝ (Fin n),
        sol ≠ (t, x) ∧ IsAbsoluteSolution a (setupTimes a x t) sol) ∧
      ∀ t' x', (t', x') ≠ (t, x) → IsAbsoluteSolution a (setupTimes a x t) (t', x') →
        ¬ IsArrivalBound (setupTimes a x t) t' ∧
          (∀ i, setupTimes a x t i < t') ∧
          IsFocusOfQuadricSet Q.pointSet x' ∧
          (x' = x ↔ Q.IsSphere) := by
  obtain ⟨hA0_eq, _, hecc, _, hsl, hmem_pos, _, _, hnc, hQ_eq⟩ :=
    quadric_facts_of_sheet hn hnh x t hF hS
  let u₀ := vecU a (setupTimes a x 0)
  let α₀ := scalarAlpha a (setupTimes a x 0)
  let l := ⟪u₀, x⟫ - α₀
  have he_lt : ‖u₀‖ < 1 := by
    rw [← hecc]
    exact hsph.elim (fun h ↦ h.2.1) (fun h ↦ by linarith [h.1])
  have hl_ne : l ≠ 0 := by
    have hsl' : 0 < Q.semilatusRectum := hsph.elim (fun h ↦ h.2.2) (fun h ↦ h.2)
    rw [hsl] at hsl'
    exact abs_pos.mp hsl'
  have hl_pos : 0 < l := by
    rcases lt_or_gt_of_ne hl_ne with hlt | hgt
    · have hm := pos_card_of_not_mem_affineHyperplane hn hnh
      have hempty := posSheet_eq_empty_of_le_one_of_neg (F := x) he_lt.le hlt
      have hmem := hmem_pos ⟨0, hm⟩
      rw [hempty] at hmem
      exact False.elim hmem
    · exact hgt
  have h1e_pos : 0 < 1 - ‖u₀‖ ^ 2 := by nlinarith [norm_nonneg u₀]
  have h1e_ne : ‖u₀‖ ^ 2 - 1 ≠ 0 := by linarith
  let r₂ : ℝ := 2 * l / (1 - ‖u₀‖ ^ 2)
  have hr₂_pos : 0 < r₂ := div_pos (by linarith) h1e_pos
  have hr₂_ne : r₂ ≠ 0 := ne_of_gt hr₂_pos
  let x' : EuclideanSpace ℝ (Fin n) := r₂ • u₀ + x
  have hx'_other : x' = otherFocus x u₀ α₀ := by
    simp only [x', r₂, otherFocus_def]
    abel
  have hx'_Q : x' = Q.otherFocus := by
    rw [hx'_other, hQ_eq, FocusQuadric.otherFocus_mk]
  have hquad_iff : ∀ r : ℝ,
      (‖u₀‖ ^ 2 - 1) * r ^ 2 + 2 * l * r = 0 ↔ r = 0 ∨ r = r₂ := fun r ↦ by
    have hfac : (‖u₀‖ ^ 2 - 1) * r ^ 2 + 2 * l * r =
        r * ((‖u₀‖ ^ 2 - 1) * (r - r₂)) := by
      simp only [r₂]
      field_simp [ne_of_gt h1e_pos]
      ring
    rw [hfac, mul_eq_zero, mul_eq_zero, or_iff_right h1e_ne, sub_eq_zero]
  have habs0_eq :
      {sol | IsAbsoluteSolution a (setupTimes a x 0) sol} = {(0, x), (r₂, x')} := by
    ext ⟨r, y⟩
    rw [Set.mem_ofPred_eq, theorem_tLateration_partB hn hnh x 0 hA0_eq (r, y),
      isQuadraticSolution_t0_iff hn hnh x (r, y), hquad_iff r]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl | rfl, rfl⟩
      · left; exact ⟨rfl, by simp⟩
      · right; exact ⟨rfl, rfl⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨Or.inl rfl, by simp⟩
      · exact ⟨Or.inr rfl, rfl⟩
  have hne0 : (0, x) ≠ (r₂, x') := fun h ↦ hr₂_ne (congrArg Prod.fst h).symm
  have habs0_card : {sol | IsAbsoluteSolution a (setupTimes a x 0) sol}.ncard = 2 := by
    rw [habs0_eq, Set.ncard_pair hne0]
  have habs_card : {sol | IsAbsoluteSolution a (setupTimes a x t) sol}.ncard = 2 := by
    rw [← shiftSol_image_abs a x t, Set.ncard_image_of_injective _ (shiftSol_inj t), habs0_card]
  have hdist_r₂ : ∀ i : Fin m, setupTimes a x 0 i < r₂ := by
    intro i
    have hi := dist_otherFocus_of_lt_one_posSheet he_lt (hmem_pos i)
    have hnot : otherFocus x u₀ α₀ ∉ Q.pointSet := by
      rw [hQ_eq, FocusQuadric.pointSet_mk]
      exact otherFocus_not_mem_focusQuadricSet (ne_of_lt he_lt) hl_ne
    have hmem : a i ∈ Q.pointSet := by
      rw [hQ_eq, FocusQuadric.pointSet_mk, focusQuadricSet_eq_union_sheets]
      exact Or.inl (hmem_pos i)
    have hne_ai : a i - otherFocus x u₀ α₀ ≠ 0 :=
      sub_ne_zero.mpr (fun h ↦ hnot (h ▸ hmem))
    have hpos_norm : 0 < ‖a i - otherFocus x u₀ α₀‖ := norm_pos_iff.mpr hne_ai
    change ‖a i - x‖ + 0 < r₂
    dsimp only [r₂]
    linarith
  have hbasic0_eq : {sol | IsBasicSolution a (setupTimes a x 0) sol} = {(0, x)} := by
    ext sol
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · intro hb
      have ha : sol ∈ {s | IsAbsoluteSolution a (setupTimes a x 0) s} :=
        ((isBasicSolution_iff_isAbsoluteSolution_and_isArrivalBound a
          (setupTimes a x 0) sol).mp hb).1
      rw [habs0_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at ha
      rcases ha with rfl | rfl
      · rfl
      · exfalso
        have hbound := ((isBasicSolution_iff_isAbsoluteSolution_and_isArrivalBound a
          (setupTimes a x 0) (r₂, x')).mp hb).2
        have hm := pos_card_of_not_mem_affineHyperplane hn hnh
        have hlt := hdist_r₂ ⟨0, hm⟩
        have hle := hbound ⟨0, hm⟩
        linarith
    · rintro rfl
      exact setupTimes_isBasicSolution a x 0
  have hbasic_card : {sol | IsBasicSolution a (setupTimes a x t) sol}.ncard = 1 := by
    rw [← shiftSol_image_basic a x t, Set.ncard_image_of_injective _ (shiftSol_inj t),
      hbasic0_eq, Set.ncard_singleton]
  have habs_eq :
      {sol | IsAbsoluteSolution a (setupTimes a x t) sol} = {(t, x), (r₂ + t, x')} := by
    rw [← shiftSol_image_abs a x t, habs0_eq, Set.image_insert_eq, Set.image_singleton]
    simp
  have hne_t : (r₂ + t, x') ≠ (t, x) := fun h ↦
    hr₂_ne (by linarith [congrArg Prod.fst h])
  have huniq : ∃! sol : ℝ × EuclideanSpace ℝ (Fin n),
      sol ≠ (t, x) ∧ IsAbsoluteSolution a (setupTimes a x t) sol := by
    refine ⟨(r₂ + t, x'), ⟨hne_t, ?_⟩, ?_⟩
    · have : (r₂ + t, x') ∈ {sol | IsAbsoluteSolution a (setupTimes a x t) sol} := by
        rw [habs_eq]
        simp
      exact this
    · rintro sol ⟨hnes, hsol⟩
      have hsol' : sol ∈ ({(t, x), (r₂ + t, x')} : Set (ℝ × EuclideanSpace ℝ (Fin n))) := by
        rwa [← habs_eq]
      rcases hsol' with rfl | rfl
      · exact False.elim (hnes rfl)
      · rfl
  refine ⟨habs_card, hbasic_card, huniq, ?_⟩
  intro t' x'₀ hne' hsol'
  have hmem' : (t' - t, x'₀) ∈ {sol | IsAbsoluteSolution a (setupTimes a x 0) sol} := by
    rw [Set.mem_ofPred_eq, setupTimes_zero_eq_sub, isAbsoluteSolution_shift]
    exact hsol'
  rw [habs0_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem'
  rcases hmem' with h0 | hr2
  · exfalso
    apply hne'
    have h1 : t' - t = 0 := congrArg Prod.fst h0
    have h2 : x'₀ = x := congrArg Prod.snd h0
    exact Prod.ext (by linarith) h2
  · have ht' : t' = r₂ + t := by linarith [congrArg Prod.fst hr2]
    have hx'₀ : x'₀ = x' := congrArg Prod.snd hr2
    subst ht' hx'₀
    have hlt_all : ∀ i : Fin m, setupTimes a x t i < r₂ + t := fun i ↦ by
      have hi := hdist_r₂ i
      simp only [setupTimes_apply, add_zero] at hi
      simp only [setupTimes_apply]
      linarith
    have hnot_bound : ¬ IsArrivalBound (setupTimes a x t) (r₂ + t) := by
      intro hb
      have hm := pos_card_of_not_mem_affineHyperplane hn hnh
      linarith [hlt_all ⟨0, hm⟩, hb ⟨0, hm⟩]
    have hfocus : IsFocusOfQuadricSet Q.pointSet x' := by
      rw [hx'_Q]
      exact Q.isFocusOfQuadricSet_otherFocus (by rw [hecc]; exact ne_of_lt he_lt)
    have hsphere_iff : x' = x ↔ Q.IsSphere := by
      rw [hx'_Q, ← hF]
      exact Q.otherFocus_eq_focus_iff (by rw [hecc]; exact ne_of_lt he_lt)
        (hsph.elim (fun h ↦ h.2.2) (fun h ↦ h.2))
    exact ⟨hnot_bound, hlt_all, hfocus, hsphere_iff⟩

private lemma hyperboloid_forward {m n : ℕ} (hn : 2 ≤ n)
    {a : Fin m → EuclideanSpace ℝ (Fin n)}
    (hnh : ¬ ∃ H, IsAffineHyperplane H ∧ ∀ i, a i ∈ H)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) {Q : FocusQuadric n}
    (hF : Q.focus = x) (hS : ∃ S, Q.IsSheet S ∧ ∀ i, a i ∈ S)
    (hhyp : Q.IsHyperboloidOfRevolution) :
    {sol | IsBasicSolution a (setupTimes a x t) sol}.ncard = 2 ∧
      {sol | IsAbsoluteSolution a (setupTimes a x t) sol}.ncard = 2 ∧
      {sol | IsQuadraticSolution a (setupTimes a x t) sol}.ncard = 2 ∧
      (∃! sol : ℝ × EuclideanSpace ℝ (Fin n),
        sol ≠ (t, x) ∧ IsBasicSolution a (setupTimes a x t) sol) ∧
      ∀ t' x', (t', x') ≠ (t, x) → IsBasicSolution a (setupTimes a x t) (t', x') →
        IsFocusOfQuadricSet Q.pointSet x' ∧ x' ≠ x ∧
          ∀ S₁ S₂, Q.IsSheet S₁ → Q.IsSheet S₂ → S₁ ≠ S₂ →
            |t - t'| = setDistance S₁ S₂ := by
  obtain ⟨hA0_eq, _, hecc, _, hsl, hmem_pos, _, _, _, hQ_eq⟩ :=
    quadric_facts_of_sheet hn hnh x t hF hS
  have hB : (matrixB a).rank = n + 1 :=
    (not_mem_affineHyperplane_iff_matrixB_rank (by omega) a).mp hnh
  let u₀ := vecU a (setupTimes a x 0)
  let α₀ := scalarAlpha a (setupTimes a x 0)
  let l := ⟪u₀, x⟫ - α₀
  have he_gt : 1 < ‖u₀‖ := by
    rw [← hecc]
    exact hhyp.1
  have hl_ne : l ≠ 0 := by
    have hsl' : 0 < Q.semilatusRectum := hhyp.2
    rw [hsl] at hsl'
    exact abs_pos.mp hsl'
  have h1e_ne : ‖u₀‖ ^ 2 - 1 ≠ 0 := by nlinarith
  have h1e_neg : 1 - ‖u₀‖ ^ 2 ≠ 0 := by
    intro h0
    apply h1e_ne
    linarith
  let r₂ : ℝ := 2 * l / (1 - ‖u₀‖ ^ 2)
  have hr₂_ne : r₂ ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero hl_ne) h1e_neg
  let x' : EuclideanSpace ℝ (Fin n) := r₂ • u₀ + x
  have hx'_other : x' = otherFocus x u₀ α₀ := by
    simp only [x', r₂, otherFocus_def]
    abel
  have hx'_Q : x' = Q.otherFocus := by
    rw [hx'_other, hQ_eq, FocusQuadric.otherFocus_mk]
  have hx'_ne : x' ≠ x := by
    rw [hx'_Q, ← hF, ne_eq,
      Q.otherFocus_eq_focus_iff (by rw [hecc]; exact ne_of_gt he_gt) hhyp.2]
    exact fun hs ↦ FocusQuadric.isSphere_not_isHyperboloidOfRevolution hs hhyp
  have hquad_iff : ∀ r : ℝ,
      (‖u₀‖ ^ 2 - 1) * r ^ 2 + 2 * l * r = 0 ↔ r = 0 ∨ r = r₂ := fun r ↦ by
    have hfac : (‖u₀‖ ^ 2 - 1) * r ^ 2 + 2 * l * r =
        r * ((‖u₀‖ ^ 2 - 1) * (r - r₂)) := by
      simp only [r₂]
      field_simp [h1e_neg]
      ring
    rw [hfac, mul_eq_zero, mul_eq_zero, or_iff_right h1e_ne, sub_eq_zero]
  have hquad0_eq :
      {sol | IsQuadraticSolution a (setupTimes a x 0) sol} = {(0, x), (r₂, x')} := by
    ext ⟨r, y⟩
    rw [Set.mem_ofPred_eq, isQuadraticSolution_t0_iff hn hnh x (r, y), hquad_iff r]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl | rfl, rfl⟩
      · left; exact ⟨rfl, by simp⟩
      · right; exact ⟨rfl, rfl⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨Or.inl rfl, by simp⟩
      · exact ⟨Or.inr rfl, rfl⟩
  have habs0_eq :
      {sol | IsAbsoluteSolution a (setupTimes a x 0) sol} = {(0, x), (r₂, x')} := by
    rw [← hquad0_eq]
    ext sol
    exact theorem_tLateration_partB hn hnh x 0 hA0_eq sol
  have hbasic_r₂ : IsBasicSolution a (setupTimes a x 0) (r₂, x') := by
    intro i
    have hi := dist_otherFocus_of_one_lt_posSheet he_gt (hmem_pos i)
    rw [← hx'_other] at hi
    rw [hi]
    change ‖a i - x‖ - r₂ = setupTimes a x 0 i - r₂
    simp [setupTimes_apply]
  have hbasic0_eq : {sol | IsBasicSolution a (setupTimes a x 0) sol} = {(0, x), (r₂, x')} := by
    ext sol
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hb
      have ha : sol ∈ {s | IsAbsoluteSolution a (setupTimes a x 0) s} :=
        ((isBasicSolution_iff_isAbsoluteSolution_and_isArrivalBound a
          (setupTimes a x 0) sol).mp hb).1
      rwa [habs0_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    · rintro (rfl | rfl)
      · exact setupTimes_isBasicSolution a x 0
      · exact hbasic_r₂
  have hne0 : (0, x) ≠ (r₂, x') := fun h ↦ hr₂_ne (congrArg Prod.fst h).symm
  have hbasic_card : {sol | IsBasicSolution a (setupTimes a x t) sol}.ncard = 2 := by
    rw [← shiftSol_image_basic a x t, Set.ncard_image_of_injective _ (shiftSol_inj t),
      hbasic0_eq, Set.ncard_pair hne0]
  have habs_card : {sol | IsAbsoluteSolution a (setupTimes a x t) sol}.ncard = 2 := by
    rw [← shiftSol_image_abs a x t, Set.ncard_image_of_injective _ (shiftSol_inj t),
      habs0_eq, Set.ncard_pair hne0]
  have hquad_card : {sol | IsQuadraticSolution a (setupTimes a x t) sol}.ncard = 2 := by
    rw [← shiftSol_image_quad a hB x t, Set.ncard_image_of_injective _ (shiftSol_inj t),
      hquad0_eq, Set.ncard_pair hne0]
  have hbasic_eq :
      {sol | IsBasicSolution a (setupTimes a x t) sol} = {(t, x), (r₂ + t, x')} := by
    rw [← shiftSol_image_basic a x t, hbasic0_eq, Set.image_insert_eq, Set.image_singleton]
    simp
  have hne_t : (r₂ + t, x') ≠ (t, x) := fun h ↦
    hr₂_ne (by linarith [congrArg Prod.fst h])
  have huniq : ∃! sol : ℝ × EuclideanSpace ℝ (Fin n),
      sol ≠ (t, x) ∧ IsBasicSolution a (setupTimes a x t) sol := by
    refine ⟨(r₂ + t, x'), ⟨hne_t, ?_⟩, ?_⟩
    · have : (r₂ + t, x') ∈ {sol | IsBasicSolution a (setupTimes a x t) sol} := by
        rw [hbasic_eq]
        simp
      exact this
    · rintro sol ⟨hnes, hsol⟩
      have hsol' : sol ∈ ({(t, x), (r₂ + t, x')} : Set (ℝ × EuclideanSpace ℝ (Fin n))) := by
        rwa [← hbasic_eq]
      rcases hsol' with rfl | rfl
      · exact False.elim (hnes rfl)
      · rfl
  refine ⟨hbasic_card, habs_card, hquad_card, huniq, ?_⟩
  intro t' x'₀ hne' hsol'
  have hmem' : (t' - t, x'₀) ∈ {sol | IsBasicSolution a (setupTimes a x 0) sol} := by
    rw [Set.mem_ofPred_eq, setupTimes_zero_eq_sub, isBasicSolution_shift]
    exact hsol'
  rw [hbasic0_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem'
  rcases hmem' with h0 | hr2
  · exfalso
    apply hne'
    have h1 : t' - t = 0 := congrArg Prod.fst h0
    have h2 : x'₀ = x := congrArg Prod.snd h0
    exact Prod.ext (by linarith) h2
  · have ht' : t' = r₂ + t := by linarith [congrArg Prod.fst hr2]
    have hx'₀ : x'₀ = x' := congrArg Prod.snd hr2
    subst ht' hx'₀
    have hfocus : IsFocusOfQuadricSet Q.pointSet x' := by
      rw [hx'_Q]
      exact Q.isFocusOfQuadricSet_otherFocus (by rw [hecc]; exact ne_of_gt he_gt)
    refine ⟨hfocus, hx'_ne, fun S₁ S₂ hS₁ hS₂ hneS ↦ ?_⟩
    rw [Q.setDistance_sheets_hyperboloid hhyp hS₁ hS₂ hneS, hecc, hsl]
    have habs_sub : |t - (r₂ + t)| = |r₂| := by
      rw [show t - (r₂ + t) = -r₂ by ring, abs_neg]
    rw [habs_sub]
    dsimp only [r₂]
    have h1e_pos : 0 < ‖u₀‖ ^ 2 - 1 := by nlinarith
    rw [show 2 * l / (1 - ‖u₀‖ ^ 2) = -(2 * l / (‖u₀‖ ^ 2 - 1)) by
      field_simp [h1e_neg, ne_of_gt h1e_pos]; ring, abs_neg, abs_div, abs_mul, abs_two,
      abs_of_pos h1e_pos]

private lemma cone_forward {m n : ℕ} (hn : 2 ≤ n)
    {a : Fin m → EuclideanSpace ℝ (Fin n)}
    (hnh : ¬ ∃ H, IsAffineHyperplane H ∧ ∀ i, a i ∈ H)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) {Q : FocusQuadric n}
    (hF : Q.focus = x) (hS : ∃ S, Q.IsSheet S ∧ ∀ i, a i ∈ S)
    (hcone : Q.IsConeOfRevolution) :
    quadDiscriminant a (setupTimes a x t) = 0 ∧
      {sol | IsQuadraticSolution a (setupTimes a x t) sol} = {(t, x)} ∧
      {sol | IsAbsoluteSolution a (setupTimes a x t) sol} = {(t, x)} ∧
      {sol | IsBasicSolution a (setupTimes a x t) sol} = {(t, x)} := by
  obtain ⟨_, hAt_eq, hecc, _, hsl, _, hdisc, _⟩ := quadric_facts_of_sheet hn hnh x t hF hS
  have hB : (matrixB a).rank = n + 1 :=
    (not_mem_affineHyperplane_iff_matrixB_rank (by omega) a).mp hnh
  have hdisc0 : quadDiscriminant a (setupTimes a x t) = 0 := by
    rw [hdisc, hcone.2, sq, mul_zero, mul_zero]
  let u₀ := vecU a (setupTimes a x 0)
  let α₀ := scalarAlpha a (setupTimes a x 0)
  have he_gt : 1 < ‖u₀‖ := by
    rw [← hecc]
    exact hcone.1
  have hl0 : ⟪u₀, x⟫ - α₀ = 0 := by
    have hsl' := hcone.2
    rw [hsl, abs_eq_zero] at hsl'
    exact hsl'
  have h1e_ne : ‖u₀‖ ^ 2 - 1 ≠ 0 := by nlinarith
  have hquad0 : {sol | IsQuadraticSolution a (setupTimes a x 0) sol} = {(0, x)} := by
    ext ⟨r, y⟩
    rw [Set.mem_ofPred_eq, isQuadraticSolution_t0_iff hn hnh x (r, y)]
    change ((‖u₀‖ ^ 2 - 1) * r ^ 2 + 2 * (⟪u₀, x⟫ - α₀) * r = 0 ∧ y = r • u₀ + x) ↔
      (r, y) ∈ {(0, x)}
    rw [hl0, mul_zero, zero_mul, add_zero, mul_eq_zero, or_iff_right h1e_ne, sq_eq_zero_iff]
    simp only [Set.mem_singleton_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩
      exact ⟨rfl, by simp⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨rfl, by simp⟩
  have hquad_t : {sol | IsQuadraticSolution a (setupTimes a x t) sol} = {(t, x)} := by
    rw [← shiftSol_image_quad a hB x t, hquad0, Set.image_singleton]
    simp
  have habs_t : {sol | IsAbsoluteSolution a (setupTimes a x t) sol} = {(t, x)} := by
    rw [← hquad_t]
    ext sol
    exact theorem_tLateration_partB hn hnh x t hAt_eq sol
  have hbasic_t : {sol | IsBasicSolution a (setupTimes a x t) sol} = {(t, x)} := by
    ext sol
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · intro hb
      have ha : sol ∈ {s | IsAbsoluteSolution a (setupTimes a x t) s} :=
        ((isBasicSolution_iff_isAbsoluteSolution_and_isArrivalBound a
          (setupTimes a x t) sol).mp hb).1
      rwa [habs_t, Set.mem_singleton_iff] at ha
    · rintro rfl
      exact setupTimes_isBasicSolution a x t
  exact ⟨hdisc0, hquad_t, habs_t, hbasic_t⟩

private lemma paraboloid_forward {m n : ℕ} (hn : 2 ≤ n)
    {a : Fin m → EuclideanSpace ℝ (Fin n)}
    (hnh : ¬ ∃ H, IsAffineHyperplane H ∧ ∀ i, a i ∈ H)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) {Q : FocusQuadric n}
    (hF : Q.focus = x) (hS : ∃ S, Q.IsSheet S ∧ ∀ i, a i ∈ S)
    (hpar : Q.IsParaboloidOfRevolution) :
    quadLeadCoeff a (setupTimes a x t) = 0 ∧
      {sol | IsQuadraticSolution a (setupTimes a x t) sol} = {(t, x)} ∧
      {sol | IsAbsoluteSolution a (setupTimes a x t) sol} = {(t, x)} ∧
      {sol | IsBasicSolution a (setupTimes a x t) sol} = {(t, x)} := by
  obtain ⟨_, hAt_eq, hecc, _, hsl, _, _, hlead, _⟩ :=
    quadric_facts_of_sheet hn hnh x t hF hS
  have hB : (matrixB a).rank = n + 1 :=
    (not_mem_affineHyperplane_iff_matrixB_rank (by omega) a).mp hnh
  have hlead0 : quadLeadCoeff a (setupTimes a x t) = 0 := by
    rw [hlead, hpar.1, one_pow, sub_self]
  let u₀ := vecU a (setupTimes a x 0)
  let α₀ := scalarAlpha a (setupTimes a x 0)
  have hu_norm : ‖u₀‖ = 1 := by
    rw [← hecc]
    exact hpar.1
  have hl_ne : ⟪u₀, x⟫ - α₀ ≠ 0 := by
    have hsl' := hpar.2
    rw [hsl] at hsl'
    exact abs_pos.mp hsl'
  have hquad0 : {sol | IsQuadraticSolution a (setupTimes a x 0) sol} = {(0, x)} := by
    ext ⟨r, y⟩
    rw [Set.mem_ofPred_eq, isQuadraticSolution_t0_iff hn hnh x (r, y)]
    change ((‖u₀‖ ^ 2 - 1) * r ^ 2 + 2 * (⟪u₀, x⟫ - α₀) * r = 0 ∧ y = r • u₀ + x) ↔
      (r, y) ∈ {(0, x)}
    rw [hu_norm, one_pow, sub_self, zero_mul, zero_add, mul_eq_zero,
      or_iff_right (mul_ne_zero two_ne_zero hl_ne)]
    simp only [Set.mem_singleton_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩
      exact ⟨rfl, by simp⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨rfl, by simp⟩
  have hquad_t : {sol | IsQuadraticSolution a (setupTimes a x t) sol} = {(t, x)} := by
    rw [← shiftSol_image_quad a hB x t, hquad0, Set.image_singleton]
    simp
  have habs_t : {sol | IsAbsoluteSolution a (setupTimes a x t) sol} = {(t, x)} := by
    rw [← hquad_t]
    ext sol
    exact theorem_tLateration_partB hn hnh x t hAt_eq sol
  have hbasic_t : {sol | IsBasicSolution a (setupTimes a x t) sol} = {(t, x)} := by
    ext sol
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · intro hb
      have ha : sol ∈ {s | IsAbsoluteSolution a (setupTimes a x t) s} :=
        ((isBasicSolution_iff_isAbsoluteSolution_and_isArrivalBound a
          (setupTimes a x t) sol).mp hb).1
      rwa [habs_t, Set.mem_singleton_iff] at ha
    · rintro rfl
      exact setupTimes_isBasicSolution a x t
  exact ⟨hlead0, hquad_t, habs_t, hbasic_t⟩

/-- Part (c) of Theorem 3.1: `Q` is a prolate spheroid or sphere iff
 has two solutions while  has one, and the discarded solution
`(t', x')` has `t_i < t'`, `x'` a focus of `Q`, and `x' = x ↔ Q.IsSphere`. -/
theorem theorem_tUnique_partC {m n : ℕ} (hn : 2 ≤ n)
    {a : Fin m → EuclideanSpace ℝ (Fin n)}
    (hnh : ¬ ∃ H, IsAffineHyperplane H ∧ ∀ i, a i ∈ H)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) {Q : FocusQuadric n}
    (hF : Q.focus = x) (hS : ∃ S, Q.IsSheet S ∧ ∀ i, a i ∈ S) :
    ((Q.IsProlateSpheroid ∨ Q.IsSphere) ↔
      ({sol | IsAbsoluteSolution a (setupTimes a x t) sol}.ncard = 2 ∧
        {sol | IsBasicSolution a (setupTimes a x t) sol}.ncard = 1)) ∧
    ((Q.IsProlateSpheroid ∨ Q.IsSphere) →
      (∃! sol : ℝ × EuclideanSpace ℝ (Fin n),
        sol ≠ (t, x) ∧ IsAbsoluteSolution a (setupTimes a x t) sol) ∧
      ∀ t' x', (t', x') ≠ (t, x) → IsAbsoluteSolution a (setupTimes a x t) (t', x') →
        ¬ IsArrivalBound (setupTimes a x t) t' ∧
          (∀ i, setupTimes a x t i < t') ∧
          IsFocusOfQuadricSet Q.pointSet x' ∧
          (x' = x ↔ Q.IsSphere)) := by
  refine ⟨⟨fun h ↦ ?_, fun ⟨habs, hbasic⟩ ↦ ?_⟩, fun h ↦ ?_⟩
  · obtain ⟨c1, c2, _⟩ := spheroid_or_sphere_forward hn hnh x t hF hS h
    exact ⟨c1, c2⟩
  · rcases focusQuadric_cases Q with hs | hp | hh | hc | hpa
    · exact Or.inr hs
    · exact Or.inl hp
    · obtain ⟨hb2, _⟩ := hyperboloid_forward hn hnh x t hF hS hh
      omega
    · obtain ⟨_, _, habs1, _⟩ := cone_forward hn hnh x t hF hS hc
      rw [habs1, Set.ncard_singleton] at habs
      omega
    · obtain ⟨_, _, habs1, _⟩ := paraboloid_forward hn hnh x t hF hS hpa
      rw [habs1, Set.ncard_singleton] at habs
      omega
  · obtain ⟨_, _, huniq, hprop⟩ := spheroid_or_sphere_forward hn hnh x t hF hS h
    exact ⟨huniq, hprop⟩

/-- Part (d) of Theorem 3.1: `Q` is a hyperboloid of revolution iff
 has two solutions, and the second solution `(t', x')` has `x'` equal to the
other focus of `Q` and `|t - t'|` equal to the distance between the two sheets of `Q`. -/
theorem theorem_tUnique_partD {m n : ℕ} (hn : 2 ≤ n)
    {a : Fin m → EuclideanSpace ℝ (Fin n)}
    (hnh : ¬ ∃ H, IsAffineHyperplane H ∧ ∀ i, a i ∈ H)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) {Q : FocusQuadric n}
    (hF : Q.focus = x) (hS : ∃ S, Q.IsSheet S ∧ ∀ i, a i ∈ S) :
    (Q.IsHyperboloidOfRevolution ↔
      {sol | IsBasicSolution a (setupTimes a x t) sol}.ncard = 2) ∧
    (Q.IsHyperboloidOfRevolution →
      {sol | IsAbsoluteSolution a (setupTimes a x t) sol}.ncard = 2 ∧
      {sol | IsQuadraticSolution a (setupTimes a x t) sol}.ncard = 2 ∧
      (∃! sol : ℝ × EuclideanSpace ℝ (Fin n),
        sol ≠ (t, x) ∧ IsBasicSolution a (setupTimes a x t) sol) ∧
      ∀ t' x', (t', x') ≠ (t, x) → IsBasicSolution a (setupTimes a x t) (t', x') →
        IsFocusOfQuadricSet Q.pointSet x' ∧ x' ≠ x ∧
          ∀ S₁ S₂, Q.IsSheet S₁ → Q.IsSheet S₂ → S₁ ≠ S₂ →
            |t - t'| = setDistance S₁ S₂) := by
  refine ⟨⟨fun h ↦ (hyperboloid_forward hn hnh x t hF hS h).1, fun hcard ↦ ?_⟩, fun h ↦ ?_⟩
  · rcases focusQuadric_cases Q with hs | hp | hh | hc | hpa
    · have hb := (spheroid_or_sphere_forward hn hnh x t hF hS (Or.inr hs)).2.1
      omega
    · have hb := (spheroid_or_sphere_forward hn hnh x t hF hS (Or.inl hp)).2.1
      omega
    · exact hh
    · obtain ⟨_, _, _, hbasic1⟩ := cone_forward hn hnh x t hF hS hc
      rw [hbasic1, Set.ncard_singleton] at hcard
      omega
    · obtain ⟨_, _, _, hbasic1⟩ := paraboloid_forward hn hnh x t hF hS hpa
      rw [hbasic1, Set.ncard_singleton] at hcard
      omega
  · exact (hyperboloid_forward hn hnh x t hF hS h).2

/-- Part (e) of Theorem 3.1: `Q` is a cone of revolution iff the quadratic
discriminant vanishes, in which case , , and
each have the unique solution `(t, x)`. -/
theorem theorem_tUnique_partE {m n : ℕ} (hn : 2 ≤ n)
    {a : Fin m → EuclideanSpace ℝ (Fin n)}
    (hnh : ¬ ∃ H, IsAffineHyperplane H ∧ ∀ i, a i ∈ H)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) {Q : FocusQuadric n}
    (hF : Q.focus = x) (hS : ∃ S, Q.IsSheet S ∧ ∀ i, a i ∈ S) :
    (Q.IsConeOfRevolution ↔ quadDiscriminant a (setupTimes a x t) = 0) ∧
    (Q.IsConeOfRevolution →
      {sol | IsQuadraticSolution a (setupTimes a x t) sol} = {(t, x)} ∧
      {sol | IsAbsoluteSolution a (setupTimes a x t) sol} = {(t, x)} ∧
      {sol | IsBasicSolution a (setupTimes a x t) sol} = {(t, x)}) := by
  obtain ⟨_, _, _, _, _, _, hdisc, _⟩ := quadric_facts_of_sheet hn hnh x t hF hS
  refine ⟨⟨fun h ↦ (cone_forward hn hnh x t hF hS h).1, fun hdisc0 ↦ ?_⟩, fun h ↦ ?_⟩
  · rw [hdisc, mul_eq_zero, or_iff_right (by norm_num), sq_eq_zero_iff] at hdisc0
    exact Q.semilatusRectum_eq_zero_iff_isConeOfRevolution.mp hdisc0
  · exact (cone_forward hn hnh x t hF hS h).2

/-- Part (f) of Theorem 3.1: `Q` is a paraboloid of revolution iff
`quadLeadCoeff` vanishes, in which case , , and
 each have the unique solution `(t, x)`. -/
theorem theorem_tUnique_partF {m n : ℕ} (hn : 2 ≤ n)
    {a : Fin m → EuclideanSpace ℝ (Fin n)}
    (hnh : ¬ ∃ H, IsAffineHyperplane H ∧ ∀ i, a i ∈ H)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) {Q : FocusQuadric n}
    (hF : Q.focus = x) (hS : ∃ S, Q.IsSheet S ∧ ∀ i, a i ∈ S) :
    (Q.IsParaboloidOfRevolution ↔ quadLeadCoeff a (setupTimes a x t) = 0) ∧
    (Q.IsParaboloidOfRevolution →
      {sol | IsQuadraticSolution a (setupTimes a x t) sol} = {(t, x)} ∧
      {sol | IsAbsoluteSolution a (setupTimes a x t) sol} = {(t, x)} ∧
      {sol | IsBasicSolution a (setupTimes a x t) sol} = {(t, x)}) := by
  obtain ⟨_, _, _, _, _, _, _, hlead, _⟩ := quadric_facts_of_sheet hn hnh x t hF hS
  refine ⟨⟨fun h ↦ (paraboloid_forward hn hnh x t hF hS h).1, fun hlead0 ↦ ?_⟩, fun h ↦ ?_⟩
  · rw [hlead] at hlead0
    have hecc1 : Q.eccentricity = 1 := by
      nlinarith [Q.eccentricity_nonneg]
    exact ⟨hecc1, Q.semilatusRectum_pos_of_eccentricity_le_one hecc1.le⟩
  · exact (paraboloid_forward hn hnh x t hF hS h).2

/-- Theorem 3.1:  has two solutions iff all `a_i` lie on
the same sheet of a hyperboloid of revolution with focus `x`; otherwise  has
the unique solution `(t, x)`. -/
theorem theorem_tUnique {m n : ℕ} (hn : 2 ≤ n)
    {a : Fin m → EuclideanSpace ℝ (Fin n)}
    (hnh : ¬ ∃ H, IsAffineHyperplane H ∧ ∀ i, a i ∈ H)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    ({sol | IsBasicSolution a (setupTimes a x t) sol}.ncard = 2 ↔
      ∃ Q : FocusQuadric n, Q.IsHyperboloidOfRevolution ∧ Q.focus = x ∧
        ∃ S, Q.IsSheet S ∧ ∀ i, a i ∈ S) ∧
    ((¬ ∃ Q : FocusQuadric n, Q.IsHyperboloidOfRevolution ∧ Q.focus = x ∧
        ∃ S, Q.IsSheet S ∧ ∀ i, a i ∈ S) ↔
      {sol | IsBasicSolution a (setupTimes a x t) sol} = {(t, x)}) := by
  have h1 :
      {sol | IsBasicSolution a (setupTimes a x t) sol}.ncard = 2 ↔
        ∃ Q : FocusQuadric n, Q.IsHyperboloidOfRevolution ∧ Q.focus = x ∧
          ∃ S, Q.IsSheet S ∧ ∀ i, a i ∈ S := by
    constructor
    · intro hcard
      have hnot_full : (matrixA a (setupTimes a x t)).rank ≠ n + 2 := by
        intro hfull
        obtain ⟨_, _, hbasic⟩ := theorem_tLateration_partA x t hfull
        rw [hbasic, Set.ncard_singleton] at hcard
        omega
      have hlt : (matrixA a (setupTimes a x t)).rank < n + 2 :=
        lt_of_le_of_ne (rank_matrixA_le a (setupTimes a x t)) hnot_full
      obtain ⟨Q, hF, hS⟩ := (theorem_tUnique_partA hn hnh x t).mp hlt
      exact ⟨Q, (theorem_tUnique_partD hn hnh x t hF hS).1.mpr hcard, hF, hS⟩
    · rintro ⟨Q, hhyp, hF, hS⟩
      exact (theorem_tUnique_partD hn hnh x t hF hS).1.mp hhyp
  refine ⟨h1, ?_⟩
  obtain ⟨_, hfin, hcard⟩ := theorem_tLateration_procedure hn hnh x t
  have htx : (t, x) ∈ {sol | IsBasicSolution a (setupTimes a x t) sol} :=
    setupTimes_isBasicSolution a x t
  constructor
  · intro hnot
    have hne2 : {sol | IsBasicSolution a (setupTimes a x t) sol}.ncard ≠ 2 :=
      fun hc ↦ hnot (h1.mp hc)
    have hcard1 : {sol | IsBasicSolution a (setupTimes a x t) sol}.ncard = 1 := by
      rcases hcard with h1' | h2'
      · exact h1'
      · exact False.elim (hne2 h2')
    obtain ⟨sol₀, hsol₀⟩ := Set.ncard_eq_one.mp hcard1
    have hmem : (t, x) ∈ ({sol₀} : Set _) := hsol₀ ▸ htx
    rw [Set.mem_singleton_iff] at hmem
    rw [hsol₀, hmem]
  · intro hsing ⟨Q, hhyp, hF, hS⟩
    have hc2 := h1.mpr ⟨Q, hhyp, hF, hS⟩
    rw [hsing, Set.ncard_singleton] at hc2
    omega

end

end Papers.arxiv_2310_09261
