module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrei Comăneci, "Tropical convexity in
   location problems", arXiv:2307.04465, https://arxiv.org/abs/2307.04465, DOI:
   https://doi.org/10.1007/s00186-024-00869-w. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.TropicalConvexity.ConvexHull

import PaperLib.Geometry.Convex.TropicalConvexity.Projection

/-!
# Uniform Orthant Dissimilarities and Tropical Projection

Provides the orthant monotonicity helpers (`strictMonoOn_sum_orthantNonneg`,
`monotoneOn_sup'_orthantNonneg`, `monotoneOn_simplexGauge_coord`), uniform orthant point/set
dissimilarities `orthantDissim` / `orthantSetDissim`, and tropical projection
`liftedTropProj` / `tropProj` onto nonempty closed max-tropically convex subsets of `ProjTorus ι`
(Section 6, Lemma 29 and Eq. (4), lines 1089–1121 of `arXiv:2307.04465v1`), bridging to
`PaperLib.Geometry.Convex.TropicalConvexity.Projection`.
-/

public section

namespace Papers.arxiv_2307_04465

open PaperLib.Tropical
  (ProjTorus projTorusMk canonCoord orthantNonneg asymDist IsMaxTropConvex
    projTorusMk_surjective projTorusMk_add_smul_one projTorusMk_canonCoord)

section OrthantMonotonicity

/-- Coordinate sum is strictly monotone on `orthantNonneg ι`. -/
theorem strictMonoOn_sum_orthantNonneg {ι : Type*} [Fintype ι] :
    StrictMonoOn (fun x : ι → ℝ ↦ ∑ i, x i) (orthantNonneg ι) :=
  PaperLib.Tropical.strictMonoOn_sum_orthantNonneg

/-- Coordinate maximum (`Finset.univ.sup'`) is monotone on `orthantNonneg ι`. -/
theorem monotoneOn_sup'_orthantNonneg {ι : Type*} [Fintype ι] [Nonempty ι] :
    MonotoneOn (fun x : ι → ℝ ↦ Finset.univ.sup' Finset.univ_nonempty x) (orthantNonneg ι) :=
  PaperLib.Tropical.monotoneOn_sup'_orthantNonneg

/-- Weighted coordinate sum `fun z ↦ ∑ i, w i * z i` is monotone on `orthantNonneg ι` for
nonnegative weights `w`. -/
theorem monotoneOn_simplexGauge_coord {ι : Type*} [Fintype ι] {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) :
    MonotoneOn (fun z : ι → ℝ ↦ ∑ i, w i * z i) (orthantNonneg ι) :=
  PaperLib.Tropical.monotoneOn_simplexGauge_coord hw

end OrthantMonotonicity

section OrthantDissim

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Uniform orthant dissimilarity `d_γ(a, b) = γ(canonCoord (b - a))` on `ProjTorus ι`. -/
noncomputable def orthantDissim (γ : (ι → ℝ) → ℝ) (a b : ProjTorus ι) : ℝ :=
  γ (canonCoord (b - a))

/-- Definitional expansion of `orthantDissim`. -/
theorem orthantDissim_def (γ : (ι → ℝ) → ℝ) (a b : ProjTorus ι) :
    orthantDissim γ a b = γ (canonCoord (b - a)) := by rfl

private lemma orthantDissim_eq_paperLib (γ : (ι → ℝ) → ℝ) (a b : ProjTorus ι) :
    orthantDissim γ a b = PaperLib.Tropical.orthantDissim γ a b := by
  rw [orthantDissim_def, PaperLib.Tropical.orthantDissim_def]

/-- Monotonicity lower bound `γ 0 ≤ orthantDissim γ a b`. -/
theorem apply_zero_le_orthantDissim {γ : (ι → ℝ) → ℝ}
    (hγ : MonotoneOn γ (orthantNonneg ι)) (a b : ProjTorus ι) :
    γ 0 ≤ orthantDissim γ a b := by
  rw [orthantDissim_eq_paperLib]
  exact PaperLib.Tropical.apply_zero_le_orthantDissim hγ a b

/-- For `γ z = ∑ j, z j`, `orthantDissim γ a b` coincides with `asymDist a b`. -/
theorem orthantDissim_sum_eq_asymDist (a b : ProjTorus ι) :
    orthantDissim (fun z ↦ ∑ j, z j) a b = asymDist a b := by
  rw [orthantDissim_eq_paperLib]
  exact PaperLib.Tropical.orthantDissim_sum_eq_asymDist a b

/-- Set-valued orthant dissimilarity `d_γ(A, x) = inf_{a ∈ A} d_γ(a, x)`. -/
noncomputable def orthantSetDissim (γ : (ι → ℝ) → ℝ) (A : Set (ProjTorus ι))
    (x : ProjTorus ι) : ℝ :=
  sInf ((fun a ↦ orthantDissim γ a x) '' A)

/-- Definitional expansion of `orthantSetDissim`. -/
theorem orthantSetDissim_def (γ : (ι → ℝ) → ℝ) (A : Set (ProjTorus ι))
    (x : ProjTorus ι) :
    orthantSetDissim γ A x = sInf ((fun a ↦ orthantDissim γ a x) '' A) := by rfl

private lemma orthantSetDissim_eq_paperLib (γ : (ι → ℝ) → ℝ) (A : Set (ProjTorus ι))
    (x : ProjTorus ι) :
    orthantSetDissim γ A x = PaperLib.Tropical.orthantSetDissim γ A x := by
  rw [orthantSetDissim_def, PaperLib.Tropical.orthantSetDissim_def]
  simp_rw [orthantDissim_eq_paperLib]

/-- Membership upper bound `orthantSetDissim γ A x ≤ orthantDissim γ a x` for monotone `γ`. -/
theorem orthantSetDissim_le_of_mem {γ : (ι → ℝ) → ℝ} {A : Set (ProjTorus ι)} {a x : ProjTorus ι}
    (hγ : MonotoneOn γ (orthantNonneg ι)) (ha : a ∈ A) :
    orthantSetDissim γ A x ≤ orthantDissim γ a x := by
  rw [orthantSetDissim_eq_paperLib, orthantDissim_eq_paperLib]
  exact PaperLib.Tropical.orthantSetDissim_le_of_mem hγ ha

/-- Lower bound characterization of `orthantSetDissim`. -/
theorem le_orthantSetDissim {γ : (ι → ℝ) → ℝ} {A : Set (ProjTorus ι)} {x : ProjTorus ι} {c : ℝ}
    (hA_ne : A.Nonempty) (h : ∀ a ∈ A, c ≤ orthantDissim γ a x) :
    c ≤ orthantSetDissim γ A x := by
  rw [orthantSetDissim_eq_paperLib]
  refine PaperLib.Tropical.le_orthantSetDissim hA_ne fun a ha ↦ ?_
  simpa only [orthantDissim_eq_paperLib] using h a ha

end OrthantDissim

section LiftedProjection

/-- Lifted coordinatewise supremum defining the tropical projection of `x : ι → ℝ` onto the
cone `projTorusMk ⁻¹' A`. -/
noncomputable def liftedTropProj {ι : Type*} (A : Set (ProjTorus ι)) (x : ι → ℝ) : ι → ℝ :=
  fun i ↦ sSup {t : ℝ | ∃ y ∈ projTorusMk ⁻¹' A, y ≤ x ∧ y i = t}

/-- Definitional expansion of `liftedTropProj`. -/
theorem liftedTropProj_def {ι : Type*} (A : Set (ProjTorus ι)) (x : ι → ℝ) :
    liftedTropProj A x = fun i ↦ sSup {t : ℝ | ∃ y ∈ projTorusMk ⁻¹' A, y ≤ x ∧ y i = t} := by rfl

private lemma liftedTropProj_coord_nonempty {ι : Type*} [Finite ι] [Nonempty ι]
    {A : Set (ProjTorus ι)} (hA_ne : A.Nonempty) (x : ι → ℝ) (i : ι) :
    {t : ℝ | ∃ y ∈ projTorusMk ⁻¹' A, y ≤ x ∧ y i = t}.Nonempty := by
  have : Fintype ι := Fintype.ofFinite ι
  obtain ⟨a, ha⟩ := hA_ne
  obtain ⟨y₀, rfl⟩ := projTorusMk_surjective a
  set c : ℝ := Finset.univ.inf' Finset.univ_nonempty (x - y₀)
  refine ⟨(y₀ + c • (1 : ι → ℝ)) i, y₀ + c • (1 : ι → ℝ), ?_, fun j ↦ ?_, rfl⟩
  · change projTorusMk (y₀ + c • (1 : ι → ℝ)) ∈ A
    rwa [projTorusMk_add_smul_one]
  · have hc : c ≤ x j - y₀ j := Finset.inf'_le (x - y₀) (Finset.mem_univ j)
    simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
    linarith

private lemma liftedTropProj_coord_bddAbove {ι : Type*} (A : Set (ProjTorus ι)) (x : ι → ℝ)
    (i : ι) :
    BddAbove {t : ℝ | ∃ y ∈ projTorusMk ⁻¹' A, y ≤ x ∧ y i = t} :=
  ⟨x i, by rintro t ⟨y, _, hyx, rfl⟩; exact hyx i⟩

private lemma liftedTropProj_eq_paperLib {ι : Type*} [Fintype ι] [Nonempty ι]
    (A : Set (ProjTorus ι)) (x : ι → ℝ) (i : ι) :
    liftedTropProj A x i = PaperLib.Tropical.liftedTropProj A x i := by
  by_cases hA_ne : A.Nonempty
  · rw [liftedTropProj_def, PaperLib.Tropical.liftedTropProj_def]
    refine le_antisymm ?_ ?_
    · refine csSup_le (liftedTropProj_coord_nonempty hA_ne x i) ?_
      rintro _ ⟨y, hyK, hyx, rfl⟩
      have h0 : 0 ≤ Finset.univ.inf' Finset.univ_nonempty (x - y) :=
        Finset.le_inf' Finset.univ_nonempty (x - y) fun j _ ↦ sub_nonneg.mpr (hyx j)
      exact (le_add_of_nonneg_right h0).trans
        (le_csSup (PaperLib.Tropical.bddAbove_liftedTropProj_coord_image A x i) ⟨y, hyK, rfl⟩)
    · refine csSup_le (PaperLib.Tropical.nonempty_liftedTropProj_coord_image hA_ne x i) ?_
      rintro _ ⟨a, haK, rfl⟩
      set c : ℝ := Finset.univ.inf' Finset.univ_nonempty (x - a)
      refine le_csSup (liftedTropProj_coord_bddAbove A x i) ⟨a + c • (1 : ι → ℝ), ?_, ?_, ?_⟩
      · change projTorusMk (a + c • (1 : ι → ℝ)) ∈ A
        rwa [projTorusMk_add_smul_one]
      · intro j
        have hc : c ≤ x j - a j := Finset.inf'_le (x - a) (Finset.mem_univ j)
        simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
        linarith
      · simp [c]
  · rw [Set.not_nonempty_iff_eq_empty] at hA_ne
    subst hA_ne
    simp [liftedTropProj_def, PaperLib.Tropical.liftedTropProj_def]

/-- Explicit coordinate formula for the lifted tropical projection (Eq. (4), Lemma 29):
`liftedTropProj A x i = sSup {a i + min_j (x j - a j) | a ∈ projTorusMk ⁻¹' A}`. -/
theorem liftedTropProj_eq_sSup_coord {ι : Type*} [Fintype ι] [Nonempty ι]
    (A : Set (ProjTorus ι)) (x : ι → ℝ) (i : ι) :
    liftedTropProj A x i =
      sSup ((fun a : ι → ℝ ↦ a i + Finset.univ.inf' Finset.univ_nonempty (x - a)) ''
        (projTorusMk ⁻¹' A)) :=
  (liftedTropProj_eq_paperLib A x i).trans (PaperLib.Tropical.liftedTropProj_def A x i)

private lemma image_coord_val_eq_image_preimage {ι : Type*} [Fintype ι] [Nonempty ι]
    (A : Set (ProjTorus ι)) (x : ι → ℝ) (i : ι) :
    ((fun a : ProjTorus ι ↦
        canonCoord a i + Finset.univ.inf' Finset.univ_nonempty (x - canonCoord a)) '' A) =
      ((fun a : ι → ℝ ↦ a i + Finset.univ.inf' Finset.univ_nonempty (x - a)) ''
        (projTorusMk ⁻¹' A)) := by
  ext t
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨canonCoord a, by simpa [Set.mem_preimage, projTorusMk_canonCoord] using ha, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    refine ⟨projTorusMk a, ha, ?_⟩
    obtain ⟨c, hc⟩ := PaperLib.Tropical.projTorusMk_eq_iff.mp
      (projTorusMk_canonCoord (projTorusMk a))
    have hinf : Finset.univ.inf' Finset.univ_nonempty (x - (a + c • (1 : ι → ℝ))) =
        Finset.univ.inf' Finset.univ_nonempty (x - a) - c := by
      refine le_antisymm ?_ ?_
      · obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (x - a)
        refine (Finset.inf'_le (x - (a + c • (1 : ι → ℝ))) (Finset.mem_univ j)).trans_eq ?_
        rw [hj]
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
        ring
      · refine Finset.le_inf' Finset.univ_nonempty _ fun j _ ↦ ?_
        have hj : Finset.univ.inf' Finset.univ_nonempty (x - a) ≤ (x - a) j :=
          Finset.inf'_le (x - a) (Finset.mem_univ j)
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul,
          mul_one] at hj ⊢
        linarith
    dsimp only
    rw [hc, hinf]
    simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
    ring

/-- Quotient-set coordinate formula for `liftedTropProj` (Eq. (4), Lemma 29):
`liftedTropProj A x i = sSup {canonCoord a i + min_j (x j - canonCoord a j) | a ∈ A}`. -/
theorem liftedTropProj_eq_sSup_mem {ι : Type*} [Fintype ι] [Nonempty ι]
    (A : Set (ProjTorus ι)) (x : ι → ℝ) (i : ι) :
    liftedTropProj A x i =
      sSup ((fun a : ProjTorus ι ↦
        canonCoord a i + Finset.univ.inf' Finset.univ_nonempty (x - canonCoord a)) '' A) := by
  rw [liftedTropProj_eq_sSup_coord, image_coord_val_eq_image_preimage]

/-- For nonempty `A`, `liftedTropProj A x ≤ x`. -/
theorem liftedTropProj_le_self {ι : Type*} [Finite ι] [Nonempty ι] {A : Set (ProjTorus ι)}
    (hA_ne : A.Nonempty) (x : ι → ℝ) :
    liftedTropProj A x ≤ x := by
  have : Fintype ι := Fintype.ofFinite ι
  intro i
  rw [liftedTropProj_eq_paperLib]
  exact PaperLib.Tropical.liftedTropProj_le_self hA_ne x i

/-- Every element `y ∈ projTorusMk ⁻¹' A` with `y ≤ x` satisfies `y ≤ liftedTropProj A x`. -/
theorem le_liftedTropProj_of_mem_of_le {ι : Type*} {A : Set (ProjTorus ι)} {x y : ι → ℝ}
    (hy : y ∈ projTorusMk ⁻¹' A) (hyx : y ≤ x) :
    y ≤ liftedTropProj A x := fun i ↦
  le_csSup (liftedTropProj_coord_bddAbove A x i) ⟨y, hy, hyx, rfl⟩

/-- For nonempty, closed, max-tropically convex `A`, `liftedTropProj A x ∈ projTorusMk ⁻¹' A`. -/
theorem liftedTropProj_mem_preimage {ι : Type*} [Finite ι] [Nonempty ι] {A : Set (ProjTorus ι)}
    (hA_ne : A.Nonempty) (hA_closed : IsClosed A) (hA_conv : IsMaxTropConvex A) (x : ι → ℝ) :
    liftedTropProj A x ∈ projTorusMk ⁻¹' A := by
  have : Fintype ι := Fintype.ofFinite ι
  have heq : liftedTropProj A x = PaperLib.Tropical.liftedTropProj A x :=
    funext (liftedTropProj_eq_paperLib A x)
  rw [heq]
  exact PaperLib.Tropical.liftedTropProj_mem_preimage hA_ne hA_closed hA_conv x

/-- Greatest-element characterization of `liftedTropProj A x`. -/
theorem isGreatest_liftedTropProj {ι : Type*} [Finite ι] [Nonempty ι] {A : Set (ProjTorus ι)}
    (hA_ne : A.Nonempty) (hA_closed : IsClosed A) (hA_conv : IsMaxTropConvex A) (x : ι → ℝ) :
    IsGreatest {y | y ∈ projTorusMk ⁻¹' A ∧ y ≤ x} (liftedTropProj A x) :=
  ⟨⟨liftedTropProj_mem_preimage hA_ne hA_closed hA_conv x, liftedTropProj_le_self hA_ne x⟩,
    fun _ ⟨hy, hyx⟩ ↦ le_liftedTropProj_of_mem_of_le hy hyx⟩

/-- Attainment of the coordinate maximum in Eq. (4) over `projTorusMk ⁻¹' A` (Lemma 29). -/
theorem isGreatest_liftedTropProj_coord_val {ι : Type*} [Fintype ι] [Nonempty ι]
    {A : Set (ProjTorus ι)} (hA_ne : A.Nonempty) (hA_closed : IsClosed A)
    (hA_conv : IsMaxTropConvex A) (x : ι → ℝ) (i : ι) :
    IsGreatest
      ((fun a : ι → ℝ ↦ a i + Finset.univ.inf' Finset.univ_nonempty (x - a)) ''
        (projTorusMk ⁻¹' A))
      (liftedTropProj A x i) := by
  rw [liftedTropProj_eq_paperLib]
  exact PaperLib.Tropical.isGreatest_liftedTropProj_coord_val hA_ne hA_closed hA_conv x i

/-- Attainment of the coordinate maximum in Eq. (4) over `a ∈ A` (Lemma 29). -/
theorem isGreatest_liftedTropProj_mem_coord_val {ι : Type*} [Fintype ι] [Nonempty ι]
    {A : Set (ProjTorus ι)} (hA_ne : A.Nonempty) (hA_closed : IsClosed A)
    (hA_conv : IsMaxTropConvex A) (x : ι → ℝ) (i : ι) :
    IsGreatest
      ((fun a : ProjTorus ι ↦
        canonCoord a i + Finset.univ.inf' Finset.univ_nonempty (x - canonCoord a)) '' A)
      (liftedTropProj A x i) := by
  rw [image_coord_val_eq_image_preimage]
  exact isGreatest_liftedTropProj_coord_val hA_ne hA_closed hA_conv x i

end LiftedProjection

section TropicalProjection

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Tropical projection of `x : ProjTorus ι` onto `A : Set (ProjTorus ι)`. -/
noncomputable def tropProj (A : Set (ProjTorus ι)) (x : ProjTorus ι) : ProjTorus ι :=
  projTorusMk (liftedTropProj A (canonCoord x))

/-- Definitional expansion of `tropProj`. -/
theorem tropProj_def (A : Set (ProjTorus ι)) (x : ProjTorus ι) :
    tropProj A x = projTorusMk (liftedTropProj A (canonCoord x)) := by rfl

private lemma tropProj_eq_paperLib (A : Set (ProjTorus ι)) (x : ProjTorus ι) :
    tropProj A x = PaperLib.Tropical.tropProj A x := by
  rw [tropProj_def]
  have heq : liftedTropProj A (canonCoord x) = PaperLib.Tropical.liftedTropProj A (canonCoord x) :=
    funext (liftedTropProj_eq_paperLib A (canonCoord x))
  rw [heq, ← PaperLib.Tropical.tropProj_projTorusMk, projTorusMk_canonCoord]

/-- Representative formula `tropProj A (projTorusMk x) = projTorusMk (liftedTropProj A x)`. -/
theorem tropProj_projTorusMk (A : Set (ProjTorus ι)) (x : ι → ℝ) :
    tropProj A (projTorusMk x) = projTorusMk (liftedTropProj A x) := by
  rw [tropProj_eq_paperLib, PaperLib.Tropical.tropProj_projTorusMk]
  congr 1
  exact funext fun i ↦ (liftedTropProj_eq_paperLib A x i).symm

/-- The tropical projection of `x` onto nonempty, closed, max-tropically convex `A` lies in `A`. -/
theorem tropProj_mem {A : Set (ProjTorus ι)}
    (hA_ne : A.Nonempty) (hA_closed : IsClosed A) (hA_conv : IsMaxTropConvex A) (x : ProjTorus ι) :
    tropProj A x ∈ A := by
  rw [tropProj_eq_paperLib]
  exact PaperLib.Tropical.tropProj_mem hA_ne hA_closed hA_conv x

/-- Canonical coordinate representation of `projTorusMk x - tropProj A (projTorusMk x)`. -/
theorem canonCoord_sub_tropProj {A : Set (ProjTorus ι)}
    (hA_ne : A.Nonempty) (hA_closed : IsClosed A) (hA_conv : IsMaxTropConvex A) (x : ι → ℝ) :
    canonCoord (projTorusMk x - tropProj A (projTorusMk x)) = x - liftedTropProj A x := by
  rw [tropProj_eq_paperLib, PaperLib.Tropical.canonCoord_sub_tropProj hA_ne hA_closed hA_conv x]
  congr 1
  exact funext fun i ↦ (liftedTropProj_eq_paperLib A x i).symm

/-- Closest-point optimality of tropical projection (Lemma 29):
`orthantSetDissim γ A x = orthantDissim γ (tropProj A x) x` for monotone `γ`. -/
theorem orthantSetDissim_eq_tropProj {A : Set (ProjTorus ι)}
    (hA_ne : A.Nonempty) (hA_closed : IsClosed A) (hA_conv : IsMaxTropConvex A)
    {γ : (ι → ℝ) → ℝ} (hγ : MonotoneOn γ (orthantNonneg ι)) (x : ProjTorus ι) :
    orthantSetDissim γ A x = orthantDissim γ (tropProj A x) x := by
  rw [orthantSetDissim_eq_paperLib, orthantDissim_eq_paperLib, tropProj_eq_paperLib]
  exact PaperLib.Tropical.orthantSetDissim_eq_tropProj hA_ne hA_closed hA_conv hγ x

/-- Uniqueness characterization of closest points in `A` (Lemma 29):
for strictly monotone `γ` on `orthantNonneg ι` and `a ∈ A`,
`orthantDissim γ a x = orthantSetDissim γ A x ↔ a = tropProj A x`. -/
theorem eq_tropProj_iff_orthantDissim_eq {A : Set (ProjTorus ι)}
    (hA_ne : A.Nonempty) (hA_closed : IsClosed A) (hA_conv : IsMaxTropConvex A)
    {γ : (ι → ℝ) → ℝ} (hγ : StrictMonoOn γ (orthantNonneg ι))
    {x a : ProjTorus ι} (ha : a ∈ A) :
    orthantDissim γ a x = orthantSetDissim γ A x ↔ a = tropProj A x := by
  rw [orthantDissim_eq_paperLib, orthantSetDissim_eq_paperLib, tropProj_eq_paperLib]
  exact PaperLib.Tropical.eq_tropProj_iff_orthantDissim_eq hA_ne hA_closed hA_conv hγ ha

/-- Unique existence of the `orthantDissim γ`-closest point in `A` to `x` when `γ` is strictly
monotone on `orthantNonneg ι` (Lemma 29). -/
theorem existsUnique_mem_orthantDissim_eq {A : Set (ProjTorus ι)}
    (hA_ne : A.Nonempty) (hA_closed : IsClosed A) (hA_conv : IsMaxTropConvex A)
    {γ : (ι → ℝ) → ℝ} (hγ : StrictMonoOn γ (orthantNonneg ι)) (x : ProjTorus ι) :
    ∃! a, a ∈ A ∧ orthantDissim γ a x = orthantSetDissim γ A x := by
  simp_rw [orthantDissim_eq_paperLib, orthantSetDissim_eq_paperLib]
  exact PaperLib.Tropical.existsUnique_mem_orthantDissim_eq hA_ne hA_closed hA_conv hγ x

end TropicalProjection

end Papers.arxiv_2307_04465
