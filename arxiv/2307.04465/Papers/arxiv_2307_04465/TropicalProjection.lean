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

/-!
# Uniform Orthant Dissimilarities and Tropical Projection

Provides the orthant monotonicity helpers, uniform orthant point/set dissimilarities
`orthantDissim` / `orthantSetDissim`, and tropical projection `liftedTropProj` / `tropProj` onto
nonempty closed max-tropically convex subsets of `ProjTorus ι` (Section 6,
Lemma `\label{lem:tropProj}`, of `arXiv:2307.04465v1`).
-/

public section

namespace Papers.arxiv_2307_04465

open PaperLib.Tropical

section OrthantMonotonicity

/-- Coordinate sum is strictly monotone on `orthantNonneg ι`. -/
theorem strictMonoOn_sum_orthantNonneg {ι : Type*} [Fintype ι] :
    StrictMonoOn (fun x : ι → ℝ ↦ ∑ i, x i) (orthantNonneg ι) := by
  intro a _ b _ hab
  obtain ⟨hle, i, hi⟩ := Pi.lt_def.mp hab
  exact Finset.sum_lt_sum (fun j _ ↦ hle j) ⟨i, Finset.mem_univ i, hi⟩

/-- Coordinate maximum (`Finset.univ.sup'`) is monotone on `orthantNonneg ι`. -/
theorem monotoneOn_sup'_orthantNonneg {ι : Type*} [Fintype ι] [Nonempty ι] :
    MonotoneOn (fun x : ι → ℝ ↦ Finset.univ.sup' Finset.univ_nonempty x) (orthantNonneg ι) := by
  intro a _ b _ hab
  exact Finset.sup'_le Finset.univ_nonempty a fun i hi ↦
    (hab i).trans (Finset.le_sup' b hi)

/-- Weighted coordinate sum `fun z ↦ ∑ i, w i * z i` is monotone on `orthantNonneg ι` for
nonnegative weights `w`. -/
theorem monotoneOn_simplexGauge_coord {ι : Type*} [Fintype ι] {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) :
    MonotoneOn (fun z : ι → ℝ ↦ ∑ i, w i * z i) (orthantNonneg ι) :=
  fun _ _ _ _ hab ↦ Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hab i) (hw i)

end OrthantMonotonicity

section OrthantDissim

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Uniform orthant dissimilarity `d_γ(a, b) = γ(canonCoord (b - a))` on `ProjTorus ι`. -/
noncomputable def orthantDissim (γ : (ι → ℝ) → ℝ) (a b : ProjTorus ι) : ℝ :=
  γ (canonCoord (b - a))

/-- Definitional expansion of `orthantDissim`. -/
theorem orthantDissim_def (γ : (ι → ℝ) → ℝ) (a b : ProjTorus ι) :
    orthantDissim γ a b = γ (canonCoord (b - a)) := by rfl

/-- Monotonicity lower bound `γ 0 ≤ orthantDissim γ a b`. -/
theorem apply_zero_le_orthantDissim {γ : (ι → ℝ) → ℝ}
    (hγ : MonotoneOn γ (orthantNonneg ι)) (a b : ProjTorus ι) :
    γ 0 ≤ orthantDissim γ a b :=
  hγ (mem_orthantNonneg_iff.mpr fun _ ↦ le_rfl) (canonCoord_mem_orthantNonneg _)
    (canonCoord_nonneg _)

/-- For `γ z = ∑ j, z j`, `orthantDissim γ a b` coincides with `asymDist a b`. -/
theorem orthantDissim_sum_eq_asymDist (a b : ProjTorus ι) :
    orthantDissim (fun z ↦ ∑ j, z j) a b = asymDist a b := by
  simp [orthantDissim_def, asymDist_def, simplexGauge_def]

/-- Set-valued orthant dissimilarity `d_γ(A, x) = inf_{a ∈ A} d_γ(a, x)`. -/
noncomputable def orthantSetDissim (γ : (ι → ℝ) → ℝ) (A : Set (ProjTorus ι))
    (x : ProjTorus ι) : ℝ :=
  sInf ((fun a ↦ orthantDissim γ a x) '' A)

/-- Definitional expansion of `orthantSetDissim`. -/
theorem orthantSetDissim_def (γ : (ι → ℝ) → ℝ) (A : Set (ProjTorus ι))
    (x : ProjTorus ι) :
    orthantSetDissim γ A x = sInf ((fun a ↦ orthantDissim γ a x) '' A) := by rfl

/-- Membership upper bound `orthantSetDissim γ A x ≤ orthantDissim γ a x` for monotone `γ`. -/
theorem orthantSetDissim_le_of_mem {γ : (ι → ℝ) → ℝ} {A : Set (ProjTorus ι)} {a x : ProjTorus ι}
    (hγ : MonotoneOn γ (orthantNonneg ι)) (ha : a ∈ A) :
    orthantSetDissim γ A x ≤ orthantDissim γ a x := by
  refine csInf_le ⟨γ 0, ?_⟩ ⟨a, ha, rfl⟩
  rintro _ ⟨b, _, rfl⟩
  exact apply_zero_le_orthantDissim hγ b x

/-- Lower bound characterization of `orthantSetDissim`. -/
theorem le_orthantSetDissim {γ : (ι → ℝ) → ℝ} {A : Set (ProjTorus ι)} {x : ProjTorus ι} {c : ℝ}
    (hA_ne : A.Nonempty) (h : ∀ a ∈ A, c ≤ orthantDissim γ a x) :
    c ≤ orthantSetDissim γ A x := by
  refine le_csInf (hA_ne.image _) ?_
  rintro _ ⟨a, ha, rfl⟩
  exact h a ha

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

/-- For nonempty `A`, `liftedTropProj A x ≤ x`. -/
theorem liftedTropProj_le_self {ι : Type*} [Finite ι] [Nonempty ι] {A : Set (ProjTorus ι)}
    (hA_ne : A.Nonempty) (x : ι → ℝ) :
    liftedTropProj A x ≤ x := fun i ↦
  csSup_le (liftedTropProj_coord_nonempty hA_ne x i) fun _ ⟨_, _, hyx, ht⟩ ↦ ht ▸ hyx i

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
  have hK_closed : IsClosed (projTorusMk ⁻¹' A) := hA_closed.preimage continuous_projTorusMk
  have hK_cone : IsMaxTropCone (projTorusMk ⁻¹' A) := isMaxTropConvex_iff_preimage.mp hA_conv
  rw [← hK_closed.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  have happrox : ∀ i : ι, ∃ y ∈ projTorusMk ⁻¹' A, y ≤ x ∧ liftedTropProj A x i - ε < y i := by
    intro i
    obtain ⟨t, ⟨y, hyK, hyx, rfl⟩, ht⟩ :=
      exists_lt_of_lt_csSup (liftedTropProj_coord_nonempty hA_ne x i) (sub_lt_self _ hε)
    exact ⟨y, hyK, hyx, ht⟩
  choose f hfK hfx hflt using happrox
  set z : ι → ℝ := Finset.univ.sup' Finset.univ_nonempty f
  have hzK : z ∈ projTorusMk ⁻¹' A := hK_cone.finset_sup'_mem Finset.univ Finset.univ_nonempty
    fun i _ ↦ hfK i
  have hzx : z ≤ x := Finset.sup'_le Finset.univ_nonempty f fun i _ ↦ hfx i
  have hzp : z ≤ liftedTropProj A x := le_liftedTropProj_of_mem_of_le hzK hzx
  refine ⟨z, hzK, ?_⟩
  rw [dist_pi_lt_iff hε]
  intro i
  have hfi : f i i ≤ z i := by
    have hle : f i ≤ z := Finset.le_sup' f (Finset.mem_univ i)
    exact hle i
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [hflt i, hzp i]

/-- Greatest-element characterization of `liftedTropProj A x`. -/
theorem isGreatest_liftedTropProj {ι : Type*} [Finite ι] [Nonempty ι] {A : Set (ProjTorus ι)}
    (hA_ne : A.Nonempty) (hA_closed : IsClosed A) (hA_conv : IsMaxTropConvex A) (x : ι → ℝ) :
    IsGreatest {y | y ∈ projTorusMk ⁻¹' A ∧ y ≤ x} (liftedTropProj A x) :=
  ⟨⟨liftedTropProj_mem_preimage hA_ne hA_closed hA_conv x, liftedTropProj_le_self hA_ne x⟩,
    fun _ ⟨hy, hyx⟩ ↦ le_liftedTropProj_of_mem_of_le hy hyx⟩

private lemma sSup_image_add_right_real {S : Set ℝ} (hS_ne : S.Nonempty) (hS_bdd : BddAbove S)
    (c : ℝ) : sSup ((· + c) '' S) = sSup S + c := by
  refine le_antisymm ?_ ?_
  · refine csSup_le (hS_ne.image _) ?_
    rintro _ ⟨s, hs, rfl⟩
    exact add_le_add (le_csSup hS_bdd hs) le_rfl
  · have hbdd : BddAbove ((· + c) '' S) := by
      obtain ⟨M, hM⟩ := hS_bdd
      refine ⟨M + c, ?_⟩
      rintro _ ⟨s, hs, rfl⟩
      exact add_le_add (hM hs) le_rfl
    have hle : sSup S ≤ sSup ((· + c) '' S) - c :=
      csSup_le hS_ne fun s hs ↦ le_sub_iff_add_le.mpr (le_csSup hbdd ⟨s, hs, rfl⟩)
    linarith

private lemma liftedTropProj_add_smul_one_of_nonempty {ι : Type*} [Finite ι] [Nonempty ι]
    {A : Set (ProjTorus ι)} (hA_ne : A.Nonempty) (x : ι → ℝ) (c : ℝ) :
    liftedTropProj A (x + c • (1 : ι → ℝ)) = liftedTropProj A x + c • (1 : ι → ℝ) := by
  ext i
  simp only [liftedTropProj_def, Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
  set S : Set ℝ := {t : ℝ | ∃ y ∈ projTorusMk ⁻¹' A, y ≤ x ∧ y i = t}
  have hEq : {t : ℝ | ∃ y ∈ projTorusMk ⁻¹' A, y ≤ x + c • (1 : ι → ℝ) ∧ y i = t} =
      (· + c) '' S := by
    ext t
    constructor
    · rintro ⟨y, hyK, hyx, rfl⟩
      refine ⟨(y - c • (1 : ι → ℝ)) i, ⟨y - c • (1 : ι → ℝ), ?_, fun j ↦ ?_, rfl⟩, ?_⟩
      · change projTorusMk (y - c • (1 : ι → ℝ)) ∈ A
        rwa [projTorusMk_sub_smul_one]
      · have hj := hyx j
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul,
          mul_one] at hj ⊢
        linarith
      · simp
    · rintro ⟨s, ⟨y, hyK, hyx, rfl⟩, rfl⟩
      refine ⟨y + c • (1 : ι → ℝ), ?_, fun j ↦ ?_, by simp⟩
      · change projTorusMk (y + c • (1 : ι → ℝ)) ∈ A
        rwa [projTorusMk_add_smul_one]
      · have hj := hyx j
        simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
        linarith
  rw [hEq, sSup_image_add_right_real (liftedTropProj_coord_nonempty hA_ne x i)
    (liftedTropProj_coord_bddAbove A x i) c]

end LiftedProjection

section TropicalProjection

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Tropical projection of `x : ProjTorus ι` onto `A : Set (ProjTorus ι)`. -/
noncomputable def tropProj (A : Set (ProjTorus ι)) (x : ProjTorus ι) : ProjTorus ι :=
  projTorusMk (liftedTropProj A (canonCoord x))

/-- Definitional expansion of `tropProj`. -/
theorem tropProj_def (A : Set (ProjTorus ι)) (x : ProjTorus ι) :
    tropProj A x = projTorusMk (liftedTropProj A (canonCoord x)) := by rfl

/-- Representative formula `tropProj A (projTorusMk x) = projTorusMk (liftedTropProj A x)`. -/
theorem tropProj_projTorusMk (A : Set (ProjTorus ι)) (x : ι → ℝ) :
    tropProj A (projTorusMk x) = projTorusMk (liftedTropProj A x) := by
  rw [tropProj_def]
  obtain ⟨c, hc⟩ := projTorusMk_eq_iff.mp (projTorusMk_canonCoord (projTorusMk x))
  by_cases hA_ne : A.Nonempty
  · rw [hc, liftedTropProj_add_smul_one_of_nonempty hA_ne x c, projTorusMk_add_smul_one]
  · rw [Set.not_nonempty_iff_eq_empty] at hA_ne
    subst hA_ne
    have h0 : ∀ v : ι → ℝ, liftedTropProj (∅ : Set (ProjTorus ι)) v = 0 := fun v ↦ by
      ext i
      simp [liftedTropProj_def]
    rw [h0, h0]

/-- The tropical projection of `x` onto nonempty, closed, max-tropically convex `A` lies in `A`. -/
theorem tropProj_mem {A : Set (ProjTorus ι)}
    (hA_ne : A.Nonempty) (hA_closed : IsClosed A) (hA_conv : IsMaxTropConvex A) (x : ProjTorus ι) :
    tropProj A x ∈ A :=
  liftedTropProj_mem_preimage hA_ne hA_closed hA_conv (canonCoord x)

/-- Canonical coordinate representation of `projTorusMk x - tropProj A (projTorusMk x)`. -/
theorem canonCoord_sub_tropProj {A : Set (ProjTorus ι)}
    (hA_ne : A.Nonempty) (hA_closed : IsClosed A) (hA_conv : IsMaxTropConvex A) (x : ι → ℝ) :
    canonCoord (projTorusMk x - tropProj A (projTorusMk x)) = x - liftedTropProj A x := by
  rw [tropProj_projTorusMk, ← map_sub]
  refine canonCoord_projTorusMk_eq_self (mem_orthantBoundary_iff.mpr ⟨fun i ↦ ?_, ?_⟩)
  · exact sub_nonneg.mpr (liftedTropProj_le_self hA_ne x i)
  · by_contra hno
    push Not at hno
    have hpos : ∀ i, 0 < (x - liftedTropProj A x) i := fun i ↦
      (sub_nonneg.mpr (liftedTropProj_le_self hA_ne x i)).lt_of_ne' (hno i)
    set δ : ℝ := Finset.univ.inf' Finset.univ_nonempty (x - liftedTropProj A x)
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (x - liftedTropProj A x)
    have hδ_pos : 0 < δ := by
      have hδ_eq : δ = (x - liftedTropProj A x) i₀ := hi₀
      rw [hδ_eq]
      exact hpos i₀
    have hmem : liftedTropProj A x + δ • (1 : ι → ℝ) ∈ projTorusMk ⁻¹' A := by
      change projTorusMk (liftedTropProj A x + δ • (1 : ι → ℝ)) ∈ A
      rw [projTorusMk_add_smul_one]
      exact liftedTropProj_mem_preimage hA_ne hA_closed hA_conv x
    have hle : liftedTropProj A x + δ • (1 : ι → ℝ) ≤ x := by
      intro i
      have hδi : δ ≤ x i - liftedTropProj A x i :=
        Finset.inf'_le (x - liftedTropProj A x) (Finset.mem_univ i)
      simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
      linarith
    have hback := le_liftedTropProj_of_mem_of_le hmem hle i₀
    simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one] at hback
    linarith

/-- Closest-point optimality of tropical projection (`\label{lem:tropProj}`):
`orthantSetDissim γ A x = orthantDissim γ (tropProj A x) x` for monotone `γ`. -/
theorem orthantSetDissim_eq_tropProj {A : Set (ProjTorus ι)}
    (hA_ne : A.Nonempty) (hA_closed : IsClosed A) (hA_conv : IsMaxTropConvex A)
    {γ : (ι → ℝ) → ℝ} (hγ : MonotoneOn γ (orthantNonneg ι)) (x : ProjTorus ι) :
    orthantSetDissim γ A x = orthantDissim γ (tropProj A x) x := by
  refine le_antisymm
    (orthantSetDissim_le_of_mem hγ (tropProj_mem hA_ne hA_closed hA_conv x))
    (le_orthantSetDissim hA_ne fun a ha ↦ ?_)
  obtain ⟨x_rep, rfl⟩ := projTorusMk_surjective x
  set a_rep : ι → ℝ := x_rep - canonCoord (projTorusMk x_rep - a)
  have ha_proj : projTorusMk a_rep = a := by
    simp [a_rep, map_sub, projTorusMk_canonCoord]
  have ha_pre : a_rep ∈ projTorusMk ⁻¹' A := by
    change projTorusMk a_rep ∈ A
    rwa [ha_proj]
  have ha_le_x : a_rep ≤ x_rep := fun i ↦ by
    have h0 : 0 ≤ canonCoord (projTorusMk x_rep - a) i := canonCoord_nonneg _ i
    simp only [a_rep, Pi.sub_apply]
    linarith
  have ha_le_p : a_rep ≤ liftedTropProj A x_rep := le_liftedTropProj_of_mem_of_le ha_pre ha_le_x
  rw [orthantDissim_def, orthantDissim_def]
  refine hγ (canonCoord_mem_orthantNonneg _) (canonCoord_mem_orthantNonneg _) fun i ↦ ?_
  rw [canonCoord_sub_tropProj hA_ne hA_closed hA_conv x_rep]
  have hi := ha_le_p i
  simp only [a_rep, Pi.sub_apply] at hi ⊢
  linarith

end TropicalProjection

end Papers.arxiv_2307_04465
