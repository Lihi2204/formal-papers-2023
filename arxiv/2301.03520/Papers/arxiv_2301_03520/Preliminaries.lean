module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. G. Casazza, F. Akrami, "Classifying weak
   phase retrieval", arXiv:2301.03520, https://arxiv.org/abs/2301.03520. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.FiniteFrame
public import PaperLib.Analysis.SeipSamplingInterpolation.HilbertFrame
public import PaperLib.Analysis.EquiangularTightFrame.Spark

/-!
# Preliminary Frame, Phase Retrieval, and Weak Phase Retrieval Theory

Formalizes the Section 2 background of Casazza and Akrami (*Classifying weak phase retrieval*,
`arXiv:2301.03520`) together with the weak phase retrieval definitions from Section 3:
Hilbert and finite frames, Riesz sequences, phase retrieval, norm retrieval, scaling invariance,
the complement property in real Hilbert spaces, full-spark families and the `2n - 1` phase
retrieval characterization, weak sign and weak phase equality, orthogonal support splitting for
weak phase retrieval, and non-vacuity and sharpness witnesses.

## Main declarations

- Frame and Riesz bridges (`Papers.arxiv_2301_03520`):
  `isHilbertFrame_topologicalClosure_span_range_eq_top`, `isFrame_implies_span_range_eq_top`,
  `isFrame_iff_exists_isHilbertFrame`, `isRieszBasis_topologicalClosure_span_range_eq_top`.
- Phase retrieval, norm retrieval, and complement property:
  `DoesPhaseRetrieval`, `DoesNormRetrieval`, `DoesPhaseRetrieval.doesNormRetrieval`,
  `doesPhaseRetrieval_smul_iff`, `doesNormRetrieval_smul_iff`, `isHilbertFrame_smul_of_bounds`,
  `HasComplementProperty`, `hasComplementProperty_iff_span_eq_top`,
  `doesPhaseRetrieval_iff_hasComplementProperty`, `doesPhaseRetrieval_iff_complement_span_eq_top`.
- Full spark and `2n - 1` characterization:
  `IsFullSparkFamily`, `vecMatrix`, `isFullSparkFamily_iff_inGeneralLinearPosition`,
  `isFullSparkFamily_iff_isFullSpark`, `card_ge_two_mul_sub_one_of_doesPhaseRetrieval`,
  `doesPhaseRetrieval_iff_isFullSparkFamily_of_eq`,
  `isFullSparkFamily_implies_doesPhaseRetrieval_of_le`, `isFullSparkFamily_implies_isFrame_of_le`.
- Weak phase retrieval and orthogonal support splitting:
  `realSgn`, `WeaklySameSign`, `WeaklyOppositeSign`, `WeaklySamePhase`,
  `weaklySamePhase_iff_weaklySameSign_or_weaklyOppositeSign`, `weaklySamePhase_iff_exists_mul_pos`,
  `DoesWeakPhaseRetrieval`, `DoesPhaseRetrieval.doesWeakPhaseRetrieval`,
  `doesWeakPhaseRetrieval_smul_iff`, `DisjointSupport`,
  `disjointSupport_of_weaklySamePhase_of_inner_eq_zero`,
  `disjointSupport_add_sub_of_doesWeakPhaseRetrieval`.
- Concrete witnesses:
  `remarkS18Frame`, `isTight_remarkS18Frame`, `isFrame_remarkS18Frame`,
  `doesWeakPhaseRetrieval_remarkS18Frame`, `not_doesPhaseRetrieval_remarkS18Frame`,
  `not_disjointSupport_remarkS18_unequalNorms`, `disjointSupport_remarkS18_equalNorms`,
  `disjointSupport_remarkS18_unitNorms`, `stdTwoFrame`, `isFullSparkFamily_stdTwoFrame`,
  `doesPhaseRetrieval_stdTwoFrame`, `hasComplementProperty_stdTwoFrame`.

## Source correspondence

Corresponds to `main.tex`:
- `\label{s:pre}`, `\label{D:Riesz sequence}`:
  frame and Riesz sequence bridges via `FiniteFrame.IsFrame`, `InnerProductSpace.IsHilbertFrame`,
  `InnerProductSpace.IsBesselFamily`, `InnerProductSpace.IsTightFrame`,
  `InnerProductSpace.IsParsevalFrame`, `InnerProductSpace.IsRieszSequence`, and
  `InnerProductSpace.IsRieszBasis`.
- `\label{D:phase(norm) retrieval by vectors}` and scaling remarks (lines 156–158):
  `DoesPhaseRetrieval`, `DoesNormRetrieval`, `doesPhaseRetrieval_smul_iff`,
  `doesNormRetrieval_smul_iff`, `isHilbertFrame_smul_of_bounds`.
- `\label{D:complement pro in infinite case}` and `\label{T:p34}`:
  `HasComplementProperty`, `hasComplementProperty_iff_span_eq_top`,
  `doesPhaseRetrieval_iff_hasComplementProperty`.
- `\label{D:full spark}` and `\label{T:xx11}`:
  `IsFullSparkFamily`, `vecMatrix`, `card_ge_two_mul_sub_one_of_doesPhaseRetrieval`,
  `doesPhaseRetrieval_iff_isFullSparkFamily_of_eq`.
- `\label{T52}` and `\label{s18}`:
  `disjointSupport_add_sub_of_doesWeakPhaseRetrieval`, `remarkS18Frame`,
  `doesWeakPhaseRetrieval_remarkS18Frame`, `not_disjointSupport_remarkS18_unequalNorms`,
  `disjointSupport_remarkS18_equalNorms`.
- `\label{D:Weakly have the same phase}` and `\label{D:Weak phase retrieval by vectors}`:
  `realSgn`, `WeaklySameSign`, `WeaklyOppositeSign`, `WeaklySamePhase`, `DoesWeakPhaseRetrieval`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2301_03520

/-! ### Frames and Riesz Sequences -/

section FramesAndRiesz

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Every real Hilbert frame has dense linear span in `H`. -/
theorem isHilbertFrame_topologicalClosure_span_range_eq_top [CompleteSpace H]
    {x : ι → H} {A B : ℝ} (hx : InnerProductSpace.IsHilbertFrame ℝ x A B) :
    (Submodule.span ℝ (Set.range x)).topologicalClosure = ⊤ := by
  rw [← Submodule.orthogonal_orthogonal_eq_closure]
  suffices hbot : (Submodule.span ℝ (Set.range x))ᗮ = ⊥ by
    rw [hbot, Submodule.bot_orthogonal_eq_top]
  rw [eq_bot_iff]
  intro y hy
  rw [Submodule.mem_bot]
  exact hx.eq_zero_of_forall_inner_eq_zero fun i ↦ hy (x i) (Submodule.subset_span ⟨i, rfl⟩)

/-- Every finite frame in a finite-dimensional real inner product space spans the ambient space. -/
theorem isFrame_implies_span_range_eq_top [FiniteDimensional ℝ H] [Fintype ι]
    {x : ι → H} (hx : FiniteFrame.IsFrame ℝ x) :
    Submodule.span ℝ (Set.range x) = ⊤ := by
  have : CompleteSpace H := FiniteDimensional.completeSpace ℝ H
  exact FiniteFrame.isFrame_iff_span_range_eq_top.mp hx

/-- A finite family in a real inner product space is a finite frame if and only if it satisfies
some `(A, B)`-Hilbert frame bounds. -/
theorem isFrame_iff_exists_isHilbertFrame [Fintype ι] {x : ι → H} :
    FiniteFrame.IsFrame ℝ x ↔ ∃ A B, InnerProductSpace.IsHilbertFrame ℝ x A B := by
  simp_rw [FiniteFrame.isFrame_iff, FiniteFrame.hasBounds_iff_isHilbertFrame]

/-- Every Riesz basis has dense linear span in `H`. -/
theorem isRieszBasis_topologicalClosure_span_range_eq_top
    {x : ι → H} {A B : ℝ} (hx : InnerProductSpace.IsRieszBasis ℝ x A B) :
    (Submodule.span ℝ (Set.range x)).topologicalClosure = ⊤ :=
  Submodule.dense_iff_topologicalClosure_eq_top.mp (InnerProductSpace.isRieszBasis_iff.mp hx).2

end FramesAndRiesz

/-! ### Phase Retrieval, Norm Retrieval, and Complement Property -/

section PhaseAndNormRetrieval

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A family `x : ι → H` in a real inner product space does *phase retrieval* if every pair of
vectors `u, v : H` having equal frame-coefficient magnitudes `|⟪u, x i⟫| = |⟪v, x i⟫|`
satisfies `u = v` or `u = -v`. -/
def DoesPhaseRetrieval (x : ι → H) : Prop :=
  ∀ u v : H, (∀ i, |⟪u, x i⟫_ℝ| = |⟪v, x i⟫_ℝ|) → u = v ∨ u = -v

/-- Definitional equation for `DoesPhaseRetrieval`. -/
theorem doesPhaseRetrieval_def (x : ι → H) :
    DoesPhaseRetrieval x =
      (∀ u v : H, (∀ i, |⟪u, x i⟫_ℝ| = |⟪v, x i⟫_ℝ|) → u = v ∨ u = -v) := rfl

@[simp, grind =]
theorem doesPhaseRetrieval_iff {x : ι → H} :
    DoesPhaseRetrieval x ↔
      ∀ u v : H, (∀ i, |⟪u, x i⟫_ℝ| = |⟪v, x i⟫_ℝ|) → u = v ∨ u = -v := Iff.rfl

/-- A family `x : ι → H` in a real inner product space does *norm retrieval* if every pair of
vectors `u, v : H` having equal frame-coefficient magnitudes `|⟪u, x i⟫| = |⟪v, x i⟫|` has
equal norms `‖u‖ = ‖v‖`. -/
def DoesNormRetrieval (x : ι → H) : Prop :=
  ∀ u v : H, (∀ i, |⟪u, x i⟫_ℝ| = |⟪v, x i⟫_ℝ|) → ‖u‖ = ‖v‖

/-- Definitional equation for `DoesNormRetrieval`. -/
theorem doesNormRetrieval_def (x : ι → H) :
    DoesNormRetrieval x =
      (∀ u v : H, (∀ i, |⟪u, x i⟫_ℝ| = |⟪v, x i⟫_ℝ|) → ‖u‖ = ‖v‖) := rfl

@[simp, grind =]
theorem doesNormRetrieval_iff {x : ι → H} :
    DoesNormRetrieval x ↔
      ∀ u v : H, (∀ i, |⟪u, x i⟫_ℝ| = |⟪v, x i⟫_ℝ|) → ‖u‖ = ‖v‖ := Iff.rfl

/-- Every family doing phase retrieval also does norm retrieval. -/
theorem DoesPhaseRetrieval.doesNormRetrieval {x : ι → H} (hx : DoesPhaseRetrieval x) :
    DoesNormRetrieval x := by
  intro u v huv
  rcases hx u v huv with rfl | rfl
  · rfl
  · exact norm_neg v

private lemma abs_inner_smul_eq_iff {u v : H} {c : ℝ} (hc : c ≠ 0) (w : H) :
    |⟪u, c • w⟫_ℝ| = |⟪v, c • w⟫_ℝ| ↔ |⟪u, w⟫_ℝ| = |⟪v, w⟫_ℝ| := by
  simp only [inner_smul_right, abs_mul]
  exact mul_right_inj' (abs_ne_zero.mpr hc)

/-- Nonzero pointwise rescaling preserves and reflects `DoesPhaseRetrieval`. -/
theorem doesPhaseRetrieval_smul_iff {x : ι → H} {c : ι → ℝ} (hc : ∀ i, c i ≠ 0) :
    DoesPhaseRetrieval (fun i ↦ c i • x i) ↔ DoesPhaseRetrieval x := by
  simp only [doesPhaseRetrieval_iff]
  refine forall₂_congr fun u v ↦ imp_congr_left ?_
  exact forall_congr' fun i ↦ abs_inner_smul_eq_iff (hc i) (x i)

/-- Positive pointwise rescaling preserves and reflects `DoesPhaseRetrieval`. -/
theorem doesPhaseRetrieval_smul_iff_of_pos {x : ι → H} {c : ι → ℝ} (hc : ∀ i, 0 < c i) :
    DoesPhaseRetrieval (fun i ↦ c i • x i) ↔ DoesPhaseRetrieval x :=
  doesPhaseRetrieval_smul_iff fun i ↦ (hc i).ne'

/-- Nonzero pointwise rescaling preserves and reflects `DoesNormRetrieval`. -/
theorem doesNormRetrieval_smul_iff {x : ι → H} {c : ι → ℝ} (hc : ∀ i, c i ≠ 0) :
    DoesNormRetrieval (fun i ↦ c i • x i) ↔ DoesNormRetrieval x := by
  simp only [doesNormRetrieval_iff]
  refine forall₂_congr fun u v ↦ imp_congr_left ?_
  exact forall_congr' fun i ↦ abs_inner_smul_eq_iff (hc i) (x i)

/-- Positive pointwise rescaling preserves and reflects `DoesNormRetrieval`. -/
theorem doesNormRetrieval_smul_iff_of_pos {x : ι → H} {c : ι → ℝ} (hc : ∀ i, 0 < c i) :
    DoesNormRetrieval (fun i ↦ c i • x i) ↔ DoesNormRetrieval x :=
  doesNormRetrieval_smul_iff fun i ↦ (hc i).ne'

/-- Scaling an `(A, B)`-Hilbert frame by weights bounded in `[c_min, c_max]` with
`0 < c_min ≤ c_max` produces a `(c_min ^ 2 * A, c_max ^ 2 * B)`-Hilbert frame. -/
theorem isHilbertFrame_smul_of_bounds {x : ι → H} {A B c_min c_max : ℝ}
    (hx : InnerProductSpace.IsHilbertFrame ℝ x A B) {c : ι → ℝ}
    (hc_min : 0 < c_min) (hc_le : c_min ≤ c_max) (hc : ∀ i, c_min ≤ c i ∧ c i ≤ c_max) :
    InnerProductSpace.IsHilbertFrame ℝ (fun i ↦ c i • x i) (c_min ^ 2 * A) (c_max ^ 2 * B) := by
  rw [InnerProductSpace.isHilbertFrame_iff] at hx ⊢
  rcases hx with ⟨hA, hAB, hx_sum⟩
  have hsq_le : c_min ^ 2 ≤ c_max ^ 2 :=
    pow_le_pow_left₀ hc_min.le hc_le 2
  refine ⟨mul_pos (pow_pos hc_min 2) hA,
    mul_le_mul hsq_le hAB hA.le (sq_nonneg c_max), fun u ↦ ?_⟩
  rcases hx_sum u with ⟨hsumm, hlow, hupp⟩
  have hterm (i : ι) : ‖⟪c i • x i, u⟫_ℝ‖ ^ 2 = c i ^ 2 * ‖⟪x i, u⟫_ℝ‖ ^ 2 := by
    rw [inner_smul_left, starRingEnd_apply, star_trivial, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_mul, mul_pow, sq_abs, sq_abs]
  have hcsq_le (i : ι) : c i ^ 2 ≤ c_max ^ 2 :=
    pow_le_pow_left₀ (hc_min.le.trans (hc i).1) (hc i).2 2
  have hcsq_ge (i : ι) : c_min ^ 2 ≤ c i ^ 2 :=
    pow_le_pow_left₀ hc_min.le (hc i).1 2
  have hsumm_scaled : Summable (fun i ↦ ‖⟪c i • x i, u⟫_ℝ‖ ^ 2) := by
    simp_rw [hterm]
    refine Summable.of_nonneg_of_le (fun i ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (fun i ↦ mul_le_mul_of_nonneg_right (hcsq_le i) (sq_nonneg _)) (hsumm.mul_left _)
  refine ⟨hsumm_scaled, ?_, ?_⟩
  · have h1 : c_min ^ 2 * (A * ‖u‖ ^ 2) ≤ c_min ^ 2 * ∑' i, ‖⟪x i, u⟫_ℝ‖ ^ 2 :=
      mul_le_mul_of_nonneg_left hlow (sq_nonneg c_min)
    have h2 : (∑' i, c_min ^ 2 * ‖⟪x i, u⟫_ℝ‖ ^ 2) ≤ ∑' i, ‖⟪c i • x i, u⟫_ℝ‖ ^ 2 := by
      refine (hsumm.mul_left (c_min ^ 2)).tsum_le_tsum (fun i ↦ ?_) hsumm_scaled
      rw [hterm]
      exact mul_le_mul_of_nonneg_right (hcsq_ge i) (sq_nonneg _)
    rw [tsum_mul_left] at h2
    linarith [mul_assoc (c_min ^ 2) A (‖u‖ ^ 2)]
  · have h1 : (∑' i, ‖⟪c i • x i, u⟫_ℝ‖ ^ 2) ≤ ∑' i, c_max ^ 2 * ‖⟪x i, u⟫_ℝ‖ ^ 2 := by
      refine hsumm_scaled.tsum_le_tsum (fun i ↦ ?_) (hsumm.mul_left (c_max ^ 2))
      rw [hterm]
      exact mul_le_mul_of_nonneg_right (hcsq_le i) (sq_nonneg _)
    have h2 : c_max ^ 2 * ∑' i, ‖⟪x i, u⟫_ℝ‖ ^ 2 ≤ c_max ^ 2 * (B * ‖u‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hupp (sq_nonneg c_max)
    rw [tsum_mul_left] at h1
    linarith [mul_assoc (c_max ^ 2) B (‖u‖ ^ 2)]

/-- Nonempty-index variant of `isHilbertFrame_smul_of_bounds`, deriving `c_min ≤ c_max` from a
witness index. -/
theorem isHilbertFrame_smul_of_bounds_of_nonempty [Nonempty ι] {x : ι → H}
    {A B c_min c_max : ℝ} (hx : InnerProductSpace.IsHilbertFrame ℝ x A B) {c : ι → ℝ}
    (hc_min : 0 < c_min) (hc : ∀ i, c_min ≤ c i ∧ c i ≤ c_max) :
    InnerProductSpace.IsHilbertFrame ℝ (fun i ↦ c i • x i) (c_min ^ 2 * A) (c_max ^ 2 * B) :=
  let ⟨i₀⟩ := ‹Nonempty ι›
  isHilbertFrame_smul_of_bounds hx hc_min ((hc i₀).1.trans (hc i₀).2) hc

/-- A family `x : ι → H` has the *complement property* if for every subset `J : Set ι`, either
`x '' J` or `x '' Jᶜ` has dense linear span in `H`. -/
def HasComplementProperty (x : ι → H) : Prop :=
  ∀ J : Set ι,
    (Submodule.span ℝ (x '' J)).topologicalClosure = ⊤ ∨
      (Submodule.span ℝ (x '' Jᶜ)).topologicalClosure = ⊤

/-- Definitional equation for `HasComplementProperty`. -/
theorem hasComplementProperty_def (x : ι → H) :
    HasComplementProperty x =
      (∀ J : Set ι,
        (Submodule.span ℝ (x '' J)).topologicalClosure = ⊤ ∨
          (Submodule.span ℝ (x '' Jᶜ)).topologicalClosure = ⊤) := rfl

@[simp, grind =]
theorem hasComplementProperty_iff {x : ι → H} :
    HasComplementProperty x ↔
      ∀ J : Set ι,
        (Submodule.span ℝ (x '' J)).topologicalClosure = ⊤ ∨
          (Submodule.span ℝ (x '' Jᶜ)).topologicalClosure = ⊤ := Iff.rfl

/-- In finite dimension, `HasComplementProperty x` holds if and only if for every `J : Set ι`,
either `Submodule.span ℝ (x '' J) = ⊤` or `Submodule.span ℝ (x '' Jᶜ) = ⊤`. -/
theorem hasComplementProperty_iff_span_eq_top [FiniteDimensional ℝ H] {x : ι → H} :
    HasComplementProperty x ↔
      ∀ J : Set ι, Submodule.span ℝ (x '' J) = ⊤ ∨ Submodule.span ℝ (x '' Jᶜ) = ⊤ := by
  have hcl (S : Submodule ℝ H) : S.topologicalClosure = S :=
    (Submodule.isClosed_of_finiteDimensional S).submodule_topologicalClosure_eq
  simp only [hasComplementProperty_iff, hcl]

private lemma mem_orthogonal_span_image_of_forall_inner_eq_zero {x : ι → H} {J : Set ι} {u : H}
    (hu : ∀ i ∈ J, ⟪u, x i⟫_ℝ = 0) :
    u ∈ (Submodule.span ℝ (x '' J))ᗮ := by
  rw [Submodule.mem_orthogonal]
  intro w hw
  refine Submodule.span_induction (p := fun y _ ↦ ⟪y, u⟫_ℝ = 0) ?_ (inner_zero_left u)
    (fun a b _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
    (fun r a _ ha ↦ by rw [inner_smul_left, starRingEnd_apply, star_trivial, ha, mul_zero]) hw
  rintro _ ⟨i, hi, rfl⟩
  rw [real_inner_comm]
  exact hu i hi

/-- **Complement Property Characterization of Phase Retrieval**: in any real Hilbert space, a
family `x : ι → H` does phase retrieval if and only if it has the complement property. -/
theorem doesPhaseRetrieval_iff_hasComplementProperty [CompleteSpace H] {x : ι → H} :
    DoesPhaseRetrieval x ↔ HasComplementProperty x := by
  refine ⟨fun hpr J ↦ ?_, fun hcp u v huv ↦ ?_⟩
  · by_contra hnot
    push Not at hnot
    rcases hnot with ⟨h1, h2⟩
    have hbot1 : (Submodule.span ℝ (x '' J))ᗮ ≠ ⊥ := fun hbot ↦ by
      apply h1
      rw [← Submodule.orthogonal_orthogonal_eq_closure, hbot, Submodule.bot_orthogonal_eq_top]
    have hbot2 : (Submodule.span ℝ (x '' Jᶜ))ᗮ ≠ ⊥ := fun hbot ↦ by
      apply h2
      rw [← Submodule.orthogonal_orthogonal_eq_closure, hbot, Submodule.bot_orthogonal_eq_top]
    obtain ⟨a, ha_mem, ha_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot1
    obtain ⟨b, hb_mem, hb_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot2
    have ha_orth : ∀ i ∈ J, ⟪a, x i⟫_ℝ = 0 := fun i hi ↦ by
      rw [real_inner_comm]
      exact ha_mem (x i) (Submodule.subset_span ⟨i, hi, rfl⟩)
    have hb_orth : ∀ i ∉ J, ⟪b, x i⟫_ℝ = 0 := fun i hi ↦ by
      rw [real_inner_comm]
      exact hb_mem (x i) (Submodule.subset_span ⟨i, hi, rfl⟩)
    have heq : ∀ i, |⟪a + b, x i⟫_ℝ| = |⟪a - b, x i⟫_ℝ| := fun i ↦ by
      by_cases hi : i ∈ J
      · rw [inner_add_left, inner_sub_left, ha_orth i hi, zero_add, zero_sub, abs_neg]
      · rw [inner_add_left, inner_sub_left, hb_orth i hi, add_zero, sub_zero]
    rcases hpr (a + b) (a - b) heq with hab | hab
    · have h2b : (2 : ℝ) • b = 0 := by
        rw [two_smul]
        have hsub := congrArg (· - a) hab
        simp only [add_sub_cancel_left, sub_sub_cancel_left] at hsub
        exact eq_neg_iff_add_eq_zero.mp hsub
      exact hb_ne ((smul_eq_zero.mp h2b).resolve_left two_ne_zero)
    · have h2a : (2 : ℝ) • a = 0 := by
        rw [two_smul]
        have hadd := congrArg (· + (a - b)) hab
        simp only [neg_add_cancel] at hadd
        have hsum : a + b + (a - b) = a + a := by abel
        rwa [hsum] at hadd
      exact ha_ne ((smul_eq_zero.mp h2a).resolve_left two_ne_zero)
  · let J : Set ι := {i | ⟪u, x i⟫_ℝ = ⟪v, x i⟫_ℝ}
    rcases hcp J with hJ | hJc
    · left
      apply sub_eq_zero.mp
      have horth : u - v ∈ (Submodule.span ℝ (x '' J))ᗮ :=
        mem_orthogonal_span_image_of_forall_inner_eq_zero fun i hi ↦ by
          rw [inner_sub_left, hi, sub_self]
      rw [← Submodule.orthogonal_closure, hJ, Submodule.top_orthogonal_eq_bot,
        Submodule.mem_bot] at horth
      exact horth
    · right
      apply eq_neg_iff_add_eq_zero.mpr
      have horth : u + v ∈ (Submodule.span ℝ (x '' Jᶜ))ᗮ :=
        mem_orthogonal_span_image_of_forall_inner_eq_zero fun i hi ↦ by
          rw [inner_add_left]
          rcases abs_eq_abs.mp (huv i) with hpos | hneg
          · exact False.elim (hi hpos)
          · exact add_eq_zero_iff_eq_neg.mpr hneg
      rw [← Submodule.orthogonal_closure, hJc, Submodule.top_orthogonal_eq_bot,
        Submodule.mem_bot] at horth
      exact horth

/-- Finite-dimensional complement characterization of phase retrieval without topological closure.
-/
theorem doesPhaseRetrieval_iff_complement_span_eq_top [FiniteDimensional ℝ H] {x : ι → H} :
    DoesPhaseRetrieval x ↔
      ∀ J : Set ι, Submodule.span ℝ (x '' J) = ⊤ ∨ Submodule.span ℝ (x '' Jᶜ) = ⊤ := by
  have : CompleteSpace H := FiniteDimensional.completeSpace ℝ H
  rw [doesPhaseRetrieval_iff_hasComplementProperty, hasComplementProperty_iff_span_eq_top]

end PhaseAndNormRetrieval

/-! ### Full Spark and `2n - 1` Characterization -/

section FullSpark

/-- A family `x : ι → EuclideanSpace ℝ (Fin n)` is *full spark* if every finite subfamily of
size `n` is linearly independent over `ℝ`. -/
def IsFullSparkFamily {n : ℕ} {ι : Type*}
    (x : ι → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ I : Finset ι, I.card = n → LinearIndependent ℝ (fun i : I ↦ x i)

/-- Definitional equation for `IsFullSparkFamily`. -/
theorem isFullSparkFamily_def {n : ℕ} {ι : Type*}
    (x : ι → EuclideanSpace ℝ (Fin n)) :
    IsFullSparkFamily x =
      (∀ I : Finset ι, I.card = n → LinearIndependent ℝ (fun i : I ↦ x i)) := rfl

@[simp, grind =]
theorem isFullSparkFamily_iff {n : ℕ} {ι : Type*}
    {x : ι → EuclideanSpace ℝ (Fin n)} :
    IsFullSparkFamily x ↔
      ∀ I : Finset ι, I.card = n → LinearIndependent ℝ (fun i : I ↦ x i) := Iff.rfl

/-- Synthesis matrix of a family `x : ι → EuclideanSpace ℝ (Fin n)` with `i`-th column `x i`. -/
def vecMatrix {n : ℕ} {ι : Type*} (x : ι → EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) ι ℝ :=
  Matrix.of fun r i ↦ x i r

/-- Definitional equation for `vecMatrix`. -/
theorem vecMatrix_def {n : ℕ} {ι : Type*} (x : ι → EuclideanSpace ℝ (Fin n)) :
    vecMatrix x = Matrix.of fun r i ↦ x i r := rfl

@[simp, grind =]
theorem vecMatrix_apply {n : ℕ} {ι : Type*} (x : ι → EuclideanSpace ℝ (Fin n))
    (r : Fin n) (i : ι) : vecMatrix x r i = x i r := rfl

/-- The `i`-th column vector `Matrix.frameCol (vecMatrix x) i` equals `x i`. -/
@[simp]
theorem frameCol_vecMatrix {n : ℕ} {ι : Type*} (x : ι → EuclideanSpace ℝ (Fin n)) (i : ι) :
    Matrix.frameCol (vecMatrix x) i = x i :=
  PiLp.ext fun r ↦ by rw [Matrix.frameCol_apply, vecMatrix_apply]

private lemma linearIndependent_vecMatrix_col_iff {n : ℕ} {ι : Type*}
    (x : ι → EuclideanSpace ℝ (Fin n)) (S : Finset ι) :
    LinearIndependent ℝ (fun i : S ↦ (vecMatrix x).col i) ↔
      LinearIndependent ℝ (fun i : S ↦ x i) := by
  let e := (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm
  have hfun : (fun i : S ↦ x i) = e.toLinearMap ∘ fun i : S ↦ (vecMatrix x).col i :=
    funext fun _ ↦ PiLp.ext fun _ ↦ rfl
  rw [hfun, e.toLinearMap.linearIndependent_iff e.ker]

/-- When `n ≤ Fintype.card ι`, `IsFullSparkFamily x` is equivalent to `vecMatrix x` being in
General Linear Position. -/
theorem isFullSparkFamily_iff_inGeneralLinearPosition {n : ℕ} {ι : Type*} [Fintype ι]
    {x : ι → EuclideanSpace ℝ (Fin n)} (hle : n ≤ Fintype.card ι) :
    IsFullSparkFamily x ↔ (vecMatrix x).InGeneralLinearPosition := by
  rw [isFullSparkFamily_iff, Matrix.inGeneralLinearPosition_iff_card_eq_min,
    Fintype.card_fin, min_eq_left hle]
  exact forall_congr' fun S ↦ imp_congr_right fun _ ↦
    (linearIndependent_vecMatrix_col_iff x S).symm

/-- When `n < Fintype.card ι`, `IsFullSparkFamily x` is equivalent to `Matrix.IsFullSpark` of
`vecMatrix x`. -/
theorem isFullSparkFamily_iff_isFullSpark {n : ℕ} {ι : Type*} [Fintype ι]
    {x : ι → EuclideanSpace ℝ (Fin n)} (hlt : n < Fintype.card ι) :
    IsFullSparkFamily x ↔ (vecMatrix x).IsFullSpark := by
  rw [Matrix.isFullSpark_iff_inGeneralLinearPosition, Fintype.card_fin,
    iff_true_intro hlt, true_and]
  exact isFullSparkFamily_iff_inGeneralLinearPosition hlt.le

/-- Any subfamily of cardinality at most `n` of a full-spark family with `n ≤ Fintype.card ι`
is linearly independent. -/
theorem IsFullSparkFamily.linearIndependent_of_card_le {n : ℕ} {ι : Type*} [Fintype ι]
    {x : ι → EuclideanSpace ℝ (Fin n)} (hx : IsFullSparkFamily x)
    (hle : n ≤ Fintype.card ι) {S : Finset ι} (hS : S.card ≤ n) :
    LinearIndependent ℝ (fun i : S ↦ x i) := by
  obtain ⟨T, hST, hTcard⟩ := Finset.exists_superset_card_eq hS (by simpa using hle)
  exact (hx T hTcard).comp (Set.inclusion hST) (Set.inclusion_injective hST)

/-- Any subfamily of cardinality at least `n` of a full-spark family spans
`EuclideanSpace ℝ (Fin n)`. -/
theorem IsFullSparkFamily.span_image_eq_top_of_le_card {n : ℕ} {ι : Type*}
    {x : ι → EuclideanSpace ℝ (Fin n)} (hx : IsFullSparkFamily x)
    {S : Finset ι} (hS : n ≤ S.card) :
    Submodule.span ℝ (x '' (S : Set ι)) = ⊤ := by
  obtain ⟨I, hIS, hIcard⟩ := Finset.exists_subset_card_eq hS
  have hli := hx I hIcard
  have hrng : Set.range (fun i : I ↦ x i) = x '' (I : Set ι) := by ext; simp
  have hfin : Module.finrank ℝ (Submodule.span ℝ (x '' (I : Set ι))) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [← hrng, finrank_span_eq_card hli, Fintype.card_coe, hIcard, finrank_euclideanSpace_fin]
  have hI_top : Submodule.span ℝ (x '' (I : Set ι)) = ⊤ :=
    Submodule.eq_top_of_finrank_eq hfin
  exact top_unique
    (hI_top.ge.trans (Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr hIS))))

/-- Any full-spark family of at least `n` vectors in `EuclideanSpace ℝ (Fin n)` is a finite
frame. -/
theorem IsFullSparkFamily.isFrame_of_le {n : ℕ} {ι : Type*} [Fintype ι]
    {x : ι → EuclideanSpace ℝ (Fin n)} (hx : IsFullSparkFamily x) (hle : n ≤ Fintype.card ι) :
    FiniteFrame.IsFrame ℝ x := by
  refine FiniteFrame.isFrame_iff_span_range_eq_top.mpr ?_
  have hspan := hx.span_image_eq_top_of_le_card (S := Finset.univ) (by simpa using hle)
  simpa using hspan

/-- Any full-spark family `x : Fin m → EuclideanSpace ℝ (Fin n)` with `1 ≤ n` and `2 * n - 1 ≤ m`
is a finite frame. -/
theorem isFullSparkFamily_implies_isFrame_of_le {n m : ℕ}
    {x : Fin m → EuclideanSpace ℝ (Fin n)} (hn : 1 ≤ n) (hm : 2 * n - 1 ≤ m)
    (hx : IsFullSparkFamily x) : FiniteFrame.IsFrame ℝ x :=
  hx.isFrame_of_le (by rw [Fintype.card_fin]; omega)

/-- Any full-spark family `x : Fin m → EuclideanSpace ℝ (Fin n)` with `1 ≤ n` and `2 * n - 1 ≤ m`
does phase retrieval. -/
theorem isFullSparkFamily_implies_doesPhaseRetrieval_of_le {n m : ℕ}
    {x : Fin m → EuclideanSpace ℝ (Fin n)} (hn : 1 ≤ n) (hm : 2 * n - 1 ≤ m)
    (hx : IsFullSparkFamily x) : DoesPhaseRetrieval x := by
  classical
  rw [doesPhaseRetrieval_iff_complement_span_eq_top]
  intro J
  let S₁ : Finset (Fin m) := Finset.univ.filter (· ∈ J)
  let S₂ : Finset (Fin m) := Finset.univ.filter (· ∉ J)
  have hsum : S₁.card + S₂.card = m := by
    simpa [S₁, S₂] using (Finset.univ : Finset (Fin m)).card_filter_add_card_filter_not (· ∈ J)
  have hge : n ≤ S₁.card ∨ n ≤ S₂.card := by omega
  rcases hge with h1 | h2
  · left
    have hsp := hx.span_image_eq_top_of_le_card h1
    have himg : x '' (S₁ : Set (Fin m)) = x '' J := by
      congr 1; ext i; simp [S₁]
    rwa [← himg]
  · right
    have hsp := hx.span_image_eq_top_of_le_card h2
    have himg : x '' (S₂ : Set (Fin m)) = x '' Jᶜ := by
      congr 1; ext i; simp [S₂]
    rwa [← himg]

/-- If `x : Fin m → EuclideanSpace ℝ (Fin n)` does phase retrieval (`1 ≤ n`), then
`2 * n - 1 ≤ m`. -/
theorem card_ge_two_mul_sub_one_of_doesPhaseRetrieval {n m : ℕ}
    {x : Fin m → EuclideanSpace ℝ (Fin n)} (hn : 1 ≤ n) (hpr : DoesPhaseRetrieval x) :
    2 * n - 1 ≤ m := by
  classical
  by_contra hm
  have hm_le : m ≤ 2 * n - 2 := by omega
  let J : Set (Fin m) := {i : Fin m | i.1 < n - 1}
  let S₁ : Finset (Fin m) := Finset.univ.filter (fun i ↦ i.1 < n - 1)
  let S₂ : Finset (Fin m) := Finset.univ.filter (fun i ↦ ¬ i.1 < n - 1)
  have hsum : S₁.card + S₂.card = m := by
    simpa [S₁, S₂] using (Finset.univ : Finset (Fin m)).card_filter_add_card_filter_not
      (fun i : Fin m ↦ i.1 < n - 1)
  have hS₁_le : S₁.card ≤ n - 1 := by
    have himg : S₁.image Fin.val ⊆ Finset.range (n - 1) := fun k hk ↦ by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
    have hcard_eq : (S₁.image Fin.val).card = S₁.card :=
      Finset.card_image_of_injective S₁ Fin.val_injective
    calc S₁.card = (S₁.image Fin.val).card := hcard_eq.symm
      _ ≤ (Finset.range (n - 1)).card := Finset.card_le_card himg
      _ = n - 1 := Finset.card_range (n - 1)
  have hS₂_le : S₂.card ≤ n - 1 := by
    by_cases hmn : m ≤ n - 1
    · have hS₂_empty : S₂ = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro i hi
        exact (Finset.mem_filter.mp hi).2 (i.2.trans_le hmn)
      rw [hS₂_empty, Finset.card_empty]
      exact Nat.zero_le _
    · have hnm : n - 1 ≤ m := Nat.le_of_not_ge hmn
      have hS₁_eq : S₁.card = n - 1 := by
        refine le_antisymm hS₁_le ?_
        have himg : Finset.range (n - 1) ⊆ S₁.image Fin.val := fun k hk ↦ by
          have hk' : k < n - 1 := Finset.mem_range.mp hk
          exact Finset.mem_image.mpr ⟨⟨k, hk'.trans_le hnm⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk'⟩, rfl⟩
        calc n - 1 = (Finset.range (n - 1)).card := (Finset.card_range (n - 1)).symm
          _ ≤ (S₁.image Fin.val).card := Finset.card_le_card himg
          _ = S₁.card := Finset.card_image_of_injective S₁ Fin.val_injective
      omega
  have hnot_top (S : Finset (Fin m)) (hS : S.card ≤ n - 1) :
      Submodule.span ℝ (x '' (S : Set (Fin m))) ≠ ⊤ := fun htop ↦ by
    have hrng : Set.range (fun i : S ↦ x i) = x '' (S : Set (Fin m)) := by ext; simp
    have hfin := finrank_range_le_card (R := ℝ) (fun i : S ↦ x i)
    rw [hrng, Set.finrank, htop, finrank_top, finrank_euclideanSpace_fin, Fintype.card_coe] at hfin
    omega
  have hJ_eq : x '' J = x '' (S₁ : Set (Fin m)) := by
    congr 1; ext i; simp [J, S₁]
  have hJc_eq : x '' Jᶜ = x '' (S₂ : Set (Fin m)) := by
    congr 1; ext i; simp [J, S₂]
  rcases (doesPhaseRetrieval_iff_complement_span_eq_top.mp hpr) J with h1 | h2
  · rw [hJ_eq] at h1; exact hnot_top S₁ hS₁_le h1
  · rw [hJc_eq] at h2; exact hnot_top S₂ hS₂_le h2

/-- A family of `2 * n - 1` vectors in `EuclideanSpace ℝ (Fin n)` (`1 ≤ n`) does phase retrieval
if and only if it is full spark. -/
theorem doesPhaseRetrieval_iff_isFullSparkFamily_of_eq {n : ℕ}
    {x : Fin (2 * n - 1) → EuclideanSpace ℝ (Fin n)} (hn : 1 ≤ n) :
    DoesPhaseRetrieval x ↔ IsFullSparkFamily x := by
  classical
  refine ⟨fun hpr I hI ↦ ?_, isFullSparkFamily_implies_doesPhaseRetrieval_of_le hn le_rfl⟩
  have hIc_card : Iᶜ.card = n - 1 := by
    have h := Finset.card_compl_add_card I
    rw [Fintype.card_fin, hI] at h
    omega
  have hIc_not_top :
      Submodule.span ℝ (x '' ((I : Set (Fin (2 * n - 1)))ᶜ)) ≠ ⊤ := fun htop ↦ by
    have hrng : Set.range (fun i : (Iᶜ : Finset (Fin (2 * n - 1))) ↦ x i) =
        x '' ((I : Set (Fin (2 * n - 1)))ᶜ) := by
      rw [← Finset.coe_compl]; ext; simp
    have hfin := finrank_range_le_card (R := ℝ) (fun i : (Iᶜ : Finset (Fin (2 * n - 1))) ↦ x i)
    rw [hrng, Set.finrank, htop, finrank_top, finrank_euclideanSpace_fin,
      Fintype.card_coe, hIc_card] at hfin
    omega
  have hI_top : Submodule.span ℝ (x '' (I : Set (Fin (2 * n - 1)))) = ⊤ :=
    ((doesPhaseRetrieval_iff_complement_span_eq_top.mp hpr)
      (I : Set (Fin (2 * n - 1)))).resolve_right hIc_not_top
  have hrng : Set.range (fun i : I ↦ x i) = x '' (I : Set (Fin (2 * n - 1))) := by ext; simp
  refine linearIndependent_iff_card_eq_finrank_span.mpr ?_
  rw [Set.finrank, hrng, hI_top, finrank_top, finrank_euclideanSpace_fin, Fintype.card_coe, hI]

end FullSpark

/-! ### Weak Phase, Weak Phase Retrieval, and Support Splitting -/

section WeakPhase

/-- Sign function on `ℝ`, returning `1` for positive numbers, `-1` for negative numbers, and `0`
for `0`. -/
def realSgn (r : ℝ) : ℝ :=
  if 0 < r then 1 else if r < 0 then -1 else 0

/-- Definitional equation for `realSgn`. -/
theorem realSgn_def (r : ℝ) :
    realSgn r = if 0 < r then 1 else if r < 0 then -1 else 0 := rfl

@[simp, grind =]
theorem realSgn_pos {r : ℝ} (hr : 0 < r) : realSgn r = 1 := by
  rw [realSgn_def]; split_ifs; rfl

@[simp, grind =]
theorem realSgn_neg {r : ℝ} (hr : r < 0) : realSgn r = -1 := by
  rw [realSgn_def]
  split_ifs with h1
  · exact False.elim (hr.not_gt h1)
  · rfl

@[simp, grind =]
theorem realSgn_zero : realSgn 0 = 0 := by
  simp [realSgn_def]

@[simp]
theorem realSgn_neg_arg (r : ℝ) : realSgn (-r) = - realSgn r := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · rw [realSgn_neg hr, realSgn_pos (neg_pos.mpr hr), neg_neg]
  · simp
  · rw [realSgn_pos hr, realSgn_neg (neg_neg_of_pos hr)]

/-- Multiplicativity of `realSgn` on `ℝ`. -/
theorem realSgn_mul (a b : ℝ) : realSgn (a * b) = realSgn a * realSgn b := by
  rcases lt_trichotomy a 0 with ha | rfl | ha <;>
    rcases lt_trichotomy b 0 with hb | rfl | hb
  · rw [realSgn_pos (mul_pos_of_neg_of_neg ha hb), realSgn_neg ha, realSgn_neg hb]; norm_num
  · simp
  · rw [realSgn_neg (mul_neg_of_neg_of_pos ha hb), realSgn_neg ha, realSgn_pos hb]; norm_num
  · simp
  · simp
  · simp
  · rw [realSgn_neg (mul_neg_of_pos_of_neg ha hb), realSgn_pos ha, realSgn_neg hb]; norm_num
  · simp
  · rw [realSgn_pos (mul_pos ha hb), realSgn_pos ha, realSgn_pos hb]; norm_num

/-- Square of `realSgn r` equals `1` whenever `r ≠ 0`. -/
theorem realSgn_sq_of_ne_zero {r : ℝ} (hr : r ≠ 0) : realSgn r ^ 2 = 1 := by
  rcases lt_trichotomy r 0 with h | h | h
  · rw [realSgn_neg h]; norm_num
  · exact False.elim (hr h)
  · rw [realSgn_pos h]; norm_num

/-- Absolute value of `realSgn r` equals `1` whenever `r ≠ 0`. -/
theorem abs_realSgn_of_ne_zero {r : ℝ} (hr : r ≠ 0) : |realSgn r| = 1 := by
  rcases lt_trichotomy r 0 with h | h | h
  · rw [realSgn_neg h]; norm_num
  · exact False.elim (hr h)
  · rw [realSgn_pos h]; norm_num

/-- `realSgn r = 0` if and only if `r = 0`. -/
@[simp]
theorem realSgn_eq_zero_iff {r : ℝ} : realSgn r = 0 ↔ r = 0 := by
  rcases lt_trichotomy r 0 with h | rfl | h
  · simp [realSgn_neg h, h.ne]
  · simp
  · simp [realSgn_pos h, h.ne']

/-- Two vectors `x, y : EuclideanSpace ℝ (Fin n)` *weakly have the same signs* if their signs
agree at every coordinate where both are nonzero. -/
def WeaklySameSign {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ i : Fin n, x i ≠ 0 → y i ≠ 0 → realSgn (x i) = realSgn (y i)

/-- Definitional equation for `WeaklySameSign`. -/
theorem weaklySameSign_def {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    WeaklySameSign x y =
      (∀ i : Fin n, x i ≠ 0 → y i ≠ 0 → realSgn (x i) = realSgn (y i)) := rfl

@[simp, grind =]
theorem weaklySameSign_iff {n : ℕ} {x y : EuclideanSpace ℝ (Fin n)} :
    WeaklySameSign x y ↔
      ∀ i : Fin n, x i ≠ 0 → y i ≠ 0 → realSgn (x i) = realSgn (y i) := Iff.rfl

/-- Two vectors `x, y : EuclideanSpace ℝ (Fin n)` *weakly have the opposite signs* if their signs
are negatives of each other at every coordinate where both are nonzero. -/
def WeaklyOppositeSign {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ i : Fin n, x i ≠ 0 → y i ≠ 0 → realSgn (x i) = - realSgn (y i)

/-- Definitional equation for `WeaklyOppositeSign`. -/
theorem weaklyOppositeSign_def {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    WeaklyOppositeSign x y =
      (∀ i : Fin n, x i ≠ 0 → y i ≠ 0 → realSgn (x i) = - realSgn (y i)) := rfl

@[simp, grind =]
theorem weaklyOppositeSign_iff {n : ℕ} {x y : EuclideanSpace ℝ (Fin n)} :
    WeaklyOppositeSign x y ↔
      ∀ i : Fin n, x i ≠ 0 → y i ≠ 0 → realSgn (x i) = - realSgn (y i) := Iff.rfl

/-- Two vectors `x, y : EuclideanSpace ℝ (Fin n)` *weakly have the same phase* if there exists
`θ ∈ ℝ` with `|θ| = 1` such that `realSgn (x i) = θ * realSgn (y i)` at all coordinates where
both `x i` and `y i` are nonzero. -/
def WeaklySamePhase {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ θ : ℝ, |θ| = 1 ∧ ∀ i : Fin n, x i ≠ 0 → y i ≠ 0 → realSgn (x i) = θ * realSgn (y i)

/-- Definitional equation for `WeaklySamePhase`. -/
theorem weaklySamePhase_def {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    WeaklySamePhase x y =
      (∃ θ : ℝ, |θ| = 1 ∧
        ∀ i : Fin n, x i ≠ 0 → y i ≠ 0 → realSgn (x i) = θ * realSgn (y i)) := rfl

@[simp, grind =]
theorem weaklySamePhase_iff {n : ℕ} {x y : EuclideanSpace ℝ (Fin n)} :
    WeaklySamePhase x y ↔
      ∃ θ : ℝ, |θ| = 1 ∧
        ∀ i : Fin n, x i ≠ 0 → y i ≠ 0 → realSgn (x i) = θ * realSgn (y i) := Iff.rfl

/-- `WeaklySamePhase x y` holds if and only if `x` and `y` weakly have the same signs or weakly
have the opposite signs. -/
theorem weaklySamePhase_iff_weaklySameSign_or_weaklyOppositeSign {n : ℕ}
    {x y : EuclideanSpace ℝ (Fin n)} :
    WeaklySamePhase x y ↔ WeaklySameSign x y ∨ WeaklyOppositeSign x y := by
  refine ⟨?_, ?_⟩
  · rintro ⟨θ, hθ, h⟩
    rcases abs_eq zero_le_one |>.mp hθ with rfl | rfl
    · left; intro i hxi hyi; simpa using h i hxi hyi
    · right; intro i hxi hyi; simpa using h i hxi hyi
  · rintro (h | h)
    · exact ⟨1, abs_one, fun i hxi hyi ↦ by simpa using h i hxi hyi⟩
    · exact ⟨-1, by norm_num, fun i hxi hyi ↦ by simpa using h i hxi hyi⟩

private lemma realSgn_eq_mul_realSgn_iff_mul_pos {a b θ : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hθ : θ = 1 ∨ θ = -1) :
    realSgn a = θ * realSgn b ↔ 0 < θ * (a * b) := by
  rcases hθ with rfl | rfl <;> rcases lt_trichotomy a 0 with ha0 | rfl | ha0 <;>
    rcases lt_trichotomy b 0 with hb0 | rfl | hb0
  all_goals
    try exact False.elim (ha rfl)
    try exact False.elim (hb rfl)
  · rw [realSgn_neg ha0, realSgn_neg hb0]
    exact iff_of_true (by norm_num) (by linarith [mul_pos_of_neg_of_neg ha0 hb0])
  · rw [realSgn_neg ha0, realSgn_pos hb0]
    exact iff_of_false (by norm_num) (by linarith [mul_neg_of_neg_of_pos ha0 hb0])
  · rw [realSgn_pos ha0, realSgn_neg hb0]
    exact iff_of_false (by norm_num) (by linarith [mul_neg_of_pos_of_neg ha0 hb0])
  · rw [realSgn_pos ha0, realSgn_pos hb0]
    exact iff_of_true (by norm_num) (by linarith [mul_pos ha0 hb0])
  · rw [realSgn_neg ha0, realSgn_neg hb0]
    exact iff_of_false (by norm_num) (by linarith [mul_pos_of_neg_of_neg ha0 hb0])
  · rw [realSgn_neg ha0, realSgn_pos hb0]
    exact iff_of_true (by norm_num) (by linarith [mul_neg_of_neg_of_pos ha0 hb0])
  · rw [realSgn_pos ha0, realSgn_neg hb0]
    exact iff_of_true (by norm_num) (by linarith [mul_neg_of_pos_of_neg ha0 hb0])
  · rw [realSgn_pos ha0, realSgn_pos hb0]
    exact iff_of_false (by norm_num) (by linarith [mul_pos ha0 hb0])

/-- Product-sign characterization of `WeaklySamePhase`. -/
theorem weaklySamePhase_iff_exists_mul_pos {n : ℕ} {x y : EuclideanSpace ℝ (Fin n)} :
    WeaklySamePhase x y ↔
      ∃ θ : ℝ, (θ = 1 ∨ θ = -1) ∧ ∀ i, x i ≠ 0 → y i ≠ 0 → 0 < θ * (x i * y i) := by
  rw [weaklySamePhase_iff]
  constructor
  · rintro ⟨θ, hθ, h⟩
    have hθ1 : θ = 1 ∨ θ = -1 := (abs_eq zero_le_one).mp hθ
    exact ⟨θ, hθ1, fun i hxi hyi ↦
      (realSgn_eq_mul_realSgn_iff_mul_pos hxi hyi hθ1).mp (h i hxi hyi)⟩
  · rintro ⟨θ, hθ1, h⟩
    have hθ : |θ| = 1 := by rcases hθ1 with rfl | rfl <;> norm_num
    exact ⟨θ, hθ, fun i hxi hyi ↦
      (realSgn_eq_mul_realSgn_iff_mul_pos hxi hyi hθ1).mpr (h i hxi hyi)⟩

/-- The zero vector weakly has the same phase as every vector on the left. -/
theorem weaklySamePhase_zero_left {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    WeaklySamePhase 0 y :=
  ⟨1, abs_one, fun _ hx _ ↦ False.elim (hx rfl)⟩

/-- The zero vector weakly has the same phase as every vector on the right. -/
theorem weaklySamePhase_zero_right {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    WeaklySamePhase x 0 :=
  ⟨1, abs_one, fun _ _ hy ↦ False.elim (hy rfl)⟩

/-- Reflexivity of `WeaklySamePhase`. -/
theorem weaklySamePhase_refl {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    WeaklySamePhase x x :=
  ⟨1, abs_one, fun _ _ _ ↦ (one_mul _).symm⟩

/-- Symmetry of `WeaklySamePhase`. -/
theorem weaklySamePhase_symm {n : ℕ} {x y : EuclideanSpace ℝ (Fin n)}
    (h : WeaklySamePhase x y) : WeaklySamePhase y x := by
  rcases h with ⟨θ, hθ, hsign⟩
  refine ⟨θ, hθ, fun i hyi hxi ↦ ?_⟩
  have h1 := hsign i hxi hyi
  rcases (abs_eq zero_le_one).mp hθ with rfl | rfl
  · simpa using h1.symm
  · linarith

/-- A family `x : ι → EuclideanSpace ℝ (Fin n)` does *weak phase retrieval* if whenever
`|⟪u, x i⟫| = |⟪v, x i⟫|` for all `i`, the vectors `u` and `v` weakly have the same phase. -/
def DoesWeakPhaseRetrieval {n : ℕ} {ι : Type*} (x : ι → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ u v : EuclideanSpace ℝ (Fin n),
    (∀ i, |⟪u, x i⟫_ℝ| = |⟪v, x i⟫_ℝ|) → WeaklySamePhase u v

/-- Definitional equation for `DoesWeakPhaseRetrieval`. -/
theorem doesWeakPhaseRetrieval_def {n : ℕ} {ι : Type*} (x : ι → EuclideanSpace ℝ (Fin n)) :
    DoesWeakPhaseRetrieval x =
      (∀ u v : EuclideanSpace ℝ (Fin n),
        (∀ i, |⟪u, x i⟫_ℝ| = |⟪v, x i⟫_ℝ|) → WeaklySamePhase u v) := rfl

@[simp, grind =]
theorem doesWeakPhaseRetrieval_iff {n : ℕ} {ι : Type*} {x : ι → EuclideanSpace ℝ (Fin n)} :
    DoesWeakPhaseRetrieval x ↔
      ∀ u v : EuclideanSpace ℝ (Fin n),
        (∀ i, |⟪u, x i⟫_ℝ| = |⟪v, x i⟫_ℝ|) → WeaklySamePhase u v := Iff.rfl

/-- Every family doing phase retrieval also does weak phase retrieval. -/
theorem DoesPhaseRetrieval.doesWeakPhaseRetrieval {n : ℕ} {ι : Type*}
    {x : ι → EuclideanSpace ℝ (Fin n)} (hx : DoesPhaseRetrieval x) :
    DoesWeakPhaseRetrieval x := by
  intro u v huv
  rcases hx u v huv with rfl | rfl
  · exact weaklySamePhase_refl u
  · exact ⟨-1, by norm_num, fun i _ _ ↦ by simp⟩

/-- Nonzero pointwise rescaling preserves and reflects `DoesWeakPhaseRetrieval`. -/
theorem doesWeakPhaseRetrieval_smul_iff {n : ℕ} {ι : Type*}
    {x : ι → EuclideanSpace ℝ (Fin n)} {c : ι → ℝ} (hc : ∀ i, c i ≠ 0) :
    DoesWeakPhaseRetrieval (fun i ↦ c i • x i) ↔ DoesWeakPhaseRetrieval x := by
  simp only [doesWeakPhaseRetrieval_iff]
  refine forall₂_congr fun u v ↦ imp_congr_left ?_
  exact forall_congr' fun i ↦ abs_inner_smul_eq_iff (hc i) (x i)

/-- Positive pointwise rescaling preserves and reflects `DoesWeakPhaseRetrieval`. -/
theorem doesWeakPhaseRetrieval_smul_iff_of_pos {n : ℕ} {ι : Type*}
    {x : ι → EuclideanSpace ℝ (Fin n)} {c : ι → ℝ} (hc : ∀ i, 0 < c i) :
    DoesWeakPhaseRetrieval (fun i ↦ c i • x i) ↔ DoesWeakPhaseRetrieval x :=
  doesWeakPhaseRetrieval_smul_iff fun i ↦ (hc i).ne'

/-- Two vectors `u, v : EuclideanSpace ℝ (Fin n)` are *disjointly supported* if at every
coordinate `i : Fin n`, either `u i = 0` or `v i = 0`. -/
def DisjointSupport {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ i : Fin n, u i = 0 ∨ v i = 0

/-- Definitional equation for `DisjointSupport`. -/
theorem disjointSupport_def {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    DisjointSupport u v = (∀ i : Fin n, u i = 0 ∨ v i = 0) := rfl

@[simp, grind =]
theorem disjointSupport_iff {n : ℕ} {u v : EuclideanSpace ℝ (Fin n)} :
    DisjointSupport u v ↔ ∀ i : Fin n, u i = 0 ∨ v i = 0 := Iff.rfl

/-- `DisjointSupport u v` holds if and only if the coordinatewise product vanishes everywhere. -/
theorem disjointSupport_iff_mul_eq_zero {n : ℕ} {u v : EuclideanSpace ℝ (Fin n)} :
    DisjointSupport u v ↔ ∀ i : Fin n, u i * v i = 0 := by
  simp only [disjointSupport_iff, mul_eq_zero]

/-- Orthogonal vectors that weakly have the same phase must be disjointly supported. -/
theorem disjointSupport_of_weaklySamePhase_of_inner_eq_zero {n : ℕ}
    {a b : EuclideanSpace ℝ (Fin n)} (hwp : WeaklySamePhase a b) (horth : ⟪a, b⟫_ℝ = 0) :
    DisjointSupport a b := by
  obtain ⟨θ, hθ1, hpos⟩ := weaklySamePhase_iff_exists_mul_pos.mp hwp
  have hsum : ∑ i : Fin n, θ * (a i * b i) = 0 := by
    rw [← Finset.mul_sum]
    have hdot : ∑ i : Fin n, a i * b i = 0 := by
      simpa [PiLp.inner_apply, mul_comm] using horth
    rw [hdot, mul_zero]
  have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 ≤ θ * (a i * b i) := fun i _ ↦ by
    by_cases hai : a i = 0
    · simp [hai]
    · by_cases hbi : b i = 0
      · simp [hbi]
      · exact (hpos i hai hbi).le
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum
  intro i
  by_contra hne
  push Not at hne
  exact (hpos i hne.1 hne.2).ne' (hzero i (Finset.mem_univ i))

/-- Equal-norm orthogonal splitting theorem: if `x` does weak phase retrieval, `‖u‖ = ‖v‖`,
`u ⊥ x '' I`, and `v ⊥ x '' Iᶜ`, then `u + v` and `u - v` are disjointly supported. -/
theorem disjointSupport_add_sub_of_doesWeakPhaseRetrieval_of_norm_eq {n : ℕ} {ι : Type*}
    {x : ι → EuclideanSpace ℝ (Fin n)} (hx : DoesWeakPhaseRetrieval x) (I : Set ι)
    {u v : EuclideanSpace ℝ (Fin n)} (hnorm : ‖u‖ = ‖v‖)
    (hu_orth : ∀ i ∈ I, ⟪u, x i⟫_ℝ = 0) (hv_orth : ∀ i ∉ I, ⟪v, x i⟫_ℝ = 0) :
    DisjointSupport (u + v) (u - v) := by
  have heq : ∀ i, |⟪u + v, x i⟫_ℝ| = |⟪u - v, x i⟫_ℝ| := fun i ↦ by
    by_cases hi : i ∈ I
    · rw [inner_add_left, inner_sub_left, hu_orth i hi, zero_add, zero_sub, abs_neg]
    · rw [inner_add_left, inner_sub_left, hv_orth i hi, add_zero, sub_zero]
  have horth : ⟪u + v, u - v⟫_ℝ = 0 := by
    calc ⟪u + v, u - v⟫_ℝ
        = ⟪u, u⟫_ℝ - ⟪u, v⟫_ℝ + (⟪v, u⟫_ℝ - ⟪v, v⟫_ℝ) := by
          rw [inner_add_left, inner_sub_right, inner_sub_right]
      _ = ‖u‖ ^ 2 - ‖v‖ ^ 2 := by
          rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm v u]
          ring
      _ = 0 := by rw [hnorm, sub_self]
  exact disjointSupport_of_weaklySamePhase_of_inner_eq_zero (hx (u + v) (u - v) heq) horth

/-- **Orthogonal Splitting Theorem for Weak Phase Retrieval**: if `x` does weak phase retrieval
in `EuclideanSpace ℝ (Fin n)`, `‖u‖ = 1`, `‖v‖ = 1`, `⟪u, x i⟫ = 0` for all `i ∈ I`, and
`⟪v, x i⟫ = 0` for all `i ∉ I`, then `u + v` and `u - v` are disjointly supported. -/
theorem disjointSupport_add_sub_of_doesWeakPhaseRetrieval {n : ℕ} {ι : Type*}
    {x : ι → EuclideanSpace ℝ (Fin n)} (hx : DoesWeakPhaseRetrieval x) (I : Set ι)
    {u v : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hu_orth : ∀ i ∈ I, ⟪u, x i⟫_ℝ = 0) (hv_orth : ∀ i ∉ I, ⟪v, x i⟫_ℝ = 0) :
    DisjointSupport (u + v) (u - v) :=
  disjointSupport_add_sub_of_doesWeakPhaseRetrieval_of_norm_eq hx I (hu.trans hv.symm)
    hu_orth hv_orth

end WeakPhase

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- The canonical 4-element frame in `EuclideanSpace ℝ (Fin 3)` with rows `(1, 1, 1)`,
`(-1, 1, 1)`, `(1, -1, 1)`, and `(1, 1, -1)`. -/
def remarkS18Frame : Fin 4 → EuclideanSpace ℝ (Fin 3)
  | 0 => WithLp.toLp 2 ![1, 1, 1]
  | 1 => WithLp.toLp 2 ![-1, 1, 1]
  | 2 => WithLp.toLp 2 ![1, -1, 1]
  | 3 => WithLp.toLp 2 ![1, 1, -1]

/-- Definitional equation for `remarkS18Frame`. -/
theorem remarkS18Frame_def :
    remarkS18Frame =
      fun i : Fin 4 ↦ match i with
        | 0 => WithLp.toLp 2 ![1, 1, 1]
        | 1 => WithLp.toLp 2 ![-1, 1, 1]
        | 2 => WithLp.toLp 2 ![1, -1, 1]
        | 3 => WithLp.toLp 2 ![1, 1, -1] := by
  funext i; fin_cases i <;> rfl

@[simp, grind =]
theorem remarkS18Frame_apply_zero : remarkS18Frame 0 = WithLp.toLp 2 ![1, 1, 1] := rfl
@[simp, grind =]
theorem remarkS18Frame_apply_one : remarkS18Frame 1 = WithLp.toLp 2 ![-1, 1, 1] := rfl
@[simp, grind =]
theorem remarkS18Frame_apply_two : remarkS18Frame 2 = WithLp.toLp 2 ![1, -1, 1] := rfl
@[simp, grind =]
theorem remarkS18Frame_apply_three : remarkS18Frame 3 = WithLp.toLp 2 ![1, 1, -1] := rfl

private lemma inner_remarkS18Frame_eq (u : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, remarkS18Frame 0⟫_ℝ = u 0 + u 1 + u 2 ∧
    ⟪u, remarkS18Frame 1⟫_ℝ = -u 0 + u 1 + u 2 ∧
    ⟪u, remarkS18Frame 2⟫_ℝ = u 0 - u 1 + u 2 ∧
    ⟪u, remarkS18Frame 3⟫_ℝ = u 0 + u 1 - u 2 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply,
    starRingEnd_apply, star_trivial]
  have h : ∀ i : Fin 4, ∀ a b c : ℝ,
      remarkS18Frame i 0 = a → remarkS18Frame i 1 = b → remarkS18Frame i 2 = c →
      remarkS18Frame i 0 * u 0 + remarkS18Frame i 1 * u 1 + remarkS18Frame i 2 * u 2 =
        a * u 0 + b * u 1 + c * u 2 := by
    rintro i a b c rfl rfl rfl; rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h 0 1 1 1 rfl rfl rfl]; ring
  · rw [h 1 (-1) 1 1 rfl rfl rfl]; ring
  · rw [h 2 1 (-1) 1 rfl rfl rfl]; ring
  · rw [h 3 1 1 (-1) rfl rfl rfl]; ring

/-- `remarkS18Frame` is a `4`-tight finite frame in `EuclideanSpace ℝ (Fin 3)`. -/
theorem isTight_remarkS18Frame : FiniteFrame.IsTight ℝ 4 remarkS18Frame := by
  refine FiniteFrame.isTight_iff.mpr ⟨by norm_num, fun u ↦ ?_⟩
  obtain ⟨h0, h1, h2, h3⟩ := inner_remarkS18Frame_eq u
  rw [Fin.sum_univ_four, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]
  rw [real_inner_comm u (remarkS18Frame 0), real_inner_comm u (remarkS18Frame 1),
    real_inner_comm u (remarkS18Frame 2), real_inner_comm u (remarkS18Frame 3), h0, h1, h2, h3]
  ring

/-- `remarkS18Frame` is a finite frame in `EuclideanSpace ℝ (Fin 3)`. -/
theorem isFrame_remarkS18Frame : FiniteFrame.IsFrame ℝ remarkS18Frame :=
  isTight_remarkS18Frame.isFrame

/-- `remarkS18Frame` does weak phase retrieval in `EuclideanSpace ℝ (Fin 3)`. -/
theorem doesWeakPhaseRetrieval_remarkS18Frame : DoesWeakPhaseRetrieval remarkS18Frame := by
  intro u v huv
  have hsq (i : Fin 4) : ⟪u, remarkS18Frame i⟫_ℝ ^ 2 = ⟪v, remarkS18Frame i⟫_ℝ ^ 2 := by
    rw [← sq_abs, huv i, sq_abs]
  obtain ⟨hu0, hu1, hu2, hu3⟩ := inner_remarkS18Frame_eq u
  obtain ⟨hv0, hv1, hv2, hv3⟩ := inner_remarkS18Frame_eq v
  have e0 := hsq 0; rw [hu0, hv0] at e0
  have e1 := hsq 1; rw [hu1, hv1] at e1
  have e2 := hsq 2; rw [hu2, hv2] at e2
  have e3 := hsq 3; rw [hu3, hv3] at e3
  have p01 : u 0 * u 1 = v 0 * v 1 := by linarith
  have p02 : u 0 * u 2 = v 0 * v 2 := by linarith
  have p12 : u 1 * u 2 = v 1 * v 2 := by linarith
  have hprod (i j : Fin 3) : u i * u j = v i * v j ∨ i = j := by
    fin_cases i <;> fin_cases j
    · exact Or.inr rfl
    · exact Or.inl p01
    · exact Or.inl p02
    · change u 1 * u 0 = v 1 * v 0 ∨ _; exact Or.inl (by rw [mul_comm, p01, mul_comm])
    · exact Or.inr rfl
    · exact Or.inl p12
    · change u 2 * u 0 = v 2 * v 0 ∨ _; exact Or.inl (by rw [mul_comm, p02, mul_comm])
    · change u 2 * u 1 = v 2 * v 1 ∨ _; exact Or.inl (by rw [mul_comm, p12, mul_comm])
    · exact Or.inr rfl
  rw [weaklySamePhase_iff_exists_mul_pos]
  by_cases hex : ∃ i₀ : Fin 3, u i₀ ≠ 0 ∧ v i₀ ≠ 0
  · obtain ⟨i₀, hui₀, hvi₀⟩ := hex
    let θ := realSgn (u i₀ * v i₀)
    have hθ_ne : u i₀ * v i₀ ≠ 0 := mul_ne_zero hui₀ hvi₀
    have hθ : θ = 1 ∨ θ = -1 := by
      rcases lt_trichotomy (u i₀ * v i₀) 0 with hlt | heq | hlt
      · right; simp [θ, hlt]
      · exact False.elim (hθ_ne heq)
      · left; simp [θ, hlt]
    refine ⟨θ, hθ, fun i hui hvi ↦ ?_⟩
    by_cases hi : i = i₀
    · subst hi
      rcases lt_trichotomy (u i * v i) 0 with hlt | heq | hlt
      · have : θ = -1 := by simp [θ, hlt]
        rw [this]; linarith
      · exact False.elim (hθ_ne heq)
      · have : θ = 1 := by simp [θ, hlt]
        rw [this]; linarith
    · have hpair : u i₀ * u i = v i₀ * v i := (hprod i₀ i).resolve_right (Ne.symm hi)
      have hmul_pos : 0 < (u i₀ * v i₀) * (u i * v i) := by
        have heq : (u i₀ * v i₀) * (u i * v i) = (u i₀ * u i) ^ 2 := by
          calc (u i₀ * v i₀) * (u i * v i) = (u i₀ * u i) * (v i₀ * v i) := by ring
            _ = (u i₀ * u i) * (u i₀ * u i) := by rw [hpair]
            _ = (u i₀ * u i) ^ 2 := by ring
        rw [heq]
        exact sq_pos_of_ne_zero (mul_ne_zero hui₀ hui)
      rcases hθ with h1 | hm1
      · have hpos0 : 0 < u i₀ * v i₀ := by
          by_contra hle
          have hlt : u i₀ * v i₀ < 0 := lt_of_le_of_ne (not_lt.mp hle) hθ_ne
          have : θ = -1 := by simp [θ, hlt]
          linarith
        rw [h1, one_mul]
        exact pos_of_mul_pos_right hmul_pos hpos0.le
      · have hneg0 : u i₀ * v i₀ < 0 := by
          by_contra hle
          have hpos : 0 < u i₀ * v i₀ := lt_of_le_of_ne (not_lt.mp hle) hθ_ne.symm
          have : θ = 1 := by simp [θ, hpos]
          linarith
        rw [hm1, neg_one_mul, neg_pos]
        exact neg_of_mul_pos_right hmul_pos hneg0.le
  · push Not at hex
    exact ⟨1, Or.inl rfl, fun i hui hvi ↦ False.elim (hvi (hex i hui))⟩

/-- `remarkS18Frame` does weak phase retrieval but does NOT do phase retrieval (witnessed by
`(1, 0, 0)` and `(0, 1, 0)`). -/
theorem not_doesPhaseRetrieval_remarkS18Frame : ¬ DoesPhaseRetrieval remarkS18Frame := by
  intro hpr
  let u : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
  let v : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 1, 0]
  have heq : ∀ i : Fin 4, |⟪u, remarkS18Frame i⟫_ℝ| = |⟪v, remarkS18Frame i⟫_ℝ| := by
    obtain ⟨hu0, hu1, hu2, hu3⟩ := inner_remarkS18Frame_eq u
    obtain ⟨hv0, hv1, hv2, hv3⟩ := inner_remarkS18Frame_eq v
    intro i; fin_cases i
    · change |⟪u, remarkS18Frame 0⟫_ℝ| = |⟪v, remarkS18Frame 0⟫_ℝ|
      rw [hu0, hv0]; norm_num [u, v]
    · change |⟪u, remarkS18Frame 1⟫_ℝ| = |⟪v, remarkS18Frame 1⟫_ℝ|
      rw [hu1, hv1]; norm_num [u, v]
    · change |⟪u, remarkS18Frame 2⟫_ℝ| = |⟪v, remarkS18Frame 2⟫_ℝ|
      rw [hu2, hv2]; norm_num [u, v]
    · change |⟪u, remarkS18Frame 3⟫_ℝ| = |⟪v, remarkS18Frame 3⟫_ℝ|
      rw [hu3, hv3]; norm_num [u, v]
  rcases hpr u v heq with h | h
  · have := congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 0) h
    norm_num [u, v] at this
  · have := congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 0) h
    norm_num [u, v] at this

private lemma remarkS18_orth_left {x : EuclideanSpace ℝ (Fin 3)}
    (hx0 : x 0 = 0) (hx12 : x 1 + x 2 = 0) :
    ∀ i ∈ ({0, 1} : Set (Fin 4)), ⟪x, remarkS18Frame i⟫_ℝ = 0 := by
  obtain ⟨h0, h1, _, _⟩ := inner_remarkS18Frame_eq x
  intro i hi
  rcases hi with rfl | rfl
  · rw [h0, hx0, zero_add, hx12]
  · rw [h1, hx0, neg_zero, zero_add, hx12]

private lemma remarkS18_orth_right {y : EuclideanSpace ℝ (Fin 3)}
    (hy0 : y 0 = 0) (hy12 : y 1 = y 2) :
    ∀ i ∉ ({0, 1} : Set (Fin 4)), ⟪y, remarkS18Frame i⟫_ℝ = 0 := by
  obtain ⟨_, _, h2, h3⟩ := inner_remarkS18Frame_eq y
  intro i hi
  fin_cases i
  · exact False.elim (hi (Or.inl rfl))
  · exact False.elim (hi (Or.inr rfl))
  · change ⟪y, remarkS18Frame 2⟫_ℝ = 0; rw [h2, hy0, hy12]; ring
  · change ⟪y, remarkS18Frame 3⟫_ℝ = 0; rw [h3, hy0, hy12]; ring

/-- Equal-norm necessity witness in `remarkS18Frame`: taking `x = (0, 1, -1)` (orthogonal to rows
`0, 1`) and `y = (0, 1/2, 1/2)` (orthogonal to rows `2, 3`), we have `‖x‖ ≠ ‖y‖` and
`x + y` and `x - y` are not disjointly supported. -/
theorem not_disjointSupport_remarkS18_unequalNorms :
    let x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 1, -1]
    let y : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 1 / 2, 1 / 2]
    ‖x‖ ≠ ‖y‖ ∧
      (∀ i ∈ ({0, 1} : Set (Fin 4)), ⟪x, remarkS18Frame i⟫_ℝ = 0) ∧
      (∀ i ∉ ({0, 1} : Set (Fin 4)), ⟪y, remarkS18Frame i⟫_ℝ = 0) ∧
      ¬ DisjointSupport (x + y) (x - y) := by
  intro x y
  refine ⟨?_, remarkS18_orth_left rfl (by norm_num [x]),
    remarkS18_orth_right rfl (by norm_num [y]), ?_⟩
  · intro hnorm
    have hsq : ‖x‖ ^ 2 = ‖y‖ ^ 2 := congrArg (· ^ 2) hnorm
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three,
      Fin.sum_univ_three] at hsq
    norm_num [x, y] at hsq
  · intro hdisj
    rcases hdisj 1 with h1 | h1
    · norm_num [x, y] at h1
    · norm_num [x, y] at h1

/-- Equal-norm witness in `remarkS18Frame`: taking `x = (0, 1, -1)` (orthogonal to rows `0, 1`)
and `y' = (0, 1, 1)` (orthogonal to rows `2, 3`), we have `‖x‖ = ‖y'‖` and
`DisjointSupport (x + y') (x - y')` (specifically `x + y' = (0, 2, 0)` and
`x - y' = (0, 0, -2)`). -/
theorem disjointSupport_remarkS18_equalNorms :
    let x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 1, -1]
    let y' : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 1, 1]
    ‖x‖ = ‖y'‖ ∧
      (∀ i ∈ ({0, 1} : Set (Fin 4)), ⟪x, remarkS18Frame i⟫_ℝ = 0) ∧
      (∀ i ∉ ({0, 1} : Set (Fin 4)), ⟪y', remarkS18Frame i⟫_ℝ = 0) ∧
      DisjointSupport (x + y') (x - y') := by
  intro x y'
  refine ⟨?_, remarkS18_orth_left rfl (by norm_num [x]),
    remarkS18_orth_right rfl (by norm_num [y']), ?_⟩
  · have hsq : ‖x‖ ^ 2 = ‖y'‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three,
        Fin.sum_univ_three]
      norm_num [x, y']
    exact (sq_eq_sq₀ (norm_nonneg x) (norm_nonneg y')).mp hsq
  · intro i
    fin_cases i
    · left; norm_num [x, y']
    · right; norm_num [x, y']
    · left; norm_num [x, y']

/-- Unit-norm non-vacuity witness for the orthogonal splitting theorem on `remarkS18Frame`. -/
theorem disjointSupport_remarkS18_unitNorms :
    ∃ (I : Set (Fin 4)) (u v : EuclideanSpace ℝ (Fin 3)),
      ‖u‖ = 1 ∧ ‖v‖ = 1 ∧
      (∀ i ∈ I, ⟪u, remarkS18Frame i⟫_ℝ = 0) ∧
      (∀ i ∉ I, ⟪v, remarkS18Frame i⟫_ℝ = 0) ∧
      DisjointSupport (u + v) (u - v) := by
  let x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 1, -1]
  let y' : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 1, 1]
  let u := (Real.sqrt 2)⁻¹ • x
  let v := (Real.sqrt 2)⁻¹ • y'
  have hx_norm : ‖x‖ = Real.sqrt 2 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    norm_num [x]
  have hy_norm : ‖y'‖ = Real.sqrt 2 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    norm_num [y']
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, hx_norm, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2))]
    exact inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr two_pos)
  have hv : ‖v‖ = 1 := by
    rw [norm_smul, hy_norm, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2))]
    exact inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr two_pos)
  have hu_orth : ∀ i ∈ ({0, 1} : Set (Fin 4)), ⟪u, remarkS18Frame i⟫_ℝ = 0 :=
    remarkS18_orth_left (by simp [u, x]) (by simp [u, x])
  have hv_orth : ∀ i ∉ ({0, 1} : Set (Fin 4)), ⟪v, remarkS18Frame i⟫_ℝ = 0 :=
    remarkS18_orth_right (by simp [v, y']) (by simp [v, y'])
  exact ⟨{0, 1}, u, v, hu, hv, hu_orth, hv_orth,
    disjointSupport_add_sub_of_doesWeakPhaseRetrieval doesWeakPhaseRetrieval_remarkS18Frame
      {0, 1} hu hv hu_orth hv_orth⟩

/-- Canonical 3-element full-spark frame `{e₀, e₁, e₀ + e₁}` in `EuclideanSpace ℝ (Fin 2)`. -/
def stdTwoFrame : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![1, 0]
  | 1 => WithLp.toLp 2 ![0, 1]
  | 2 => WithLp.toLp 2 ![1, 1]

@[simp, grind =]
theorem stdTwoFrame_apply_zero : stdTwoFrame 0 = WithLp.toLp 2 ![1, 0] := rfl
@[simp, grind =]
theorem stdTwoFrame_apply_one : stdTwoFrame 1 = WithLp.toLp 2 ![0, 1] := rfl
@[simp, grind =]
theorem stdTwoFrame_apply_two : stdTwoFrame 2 = WithLp.toLp 2 ![1, 1] := rfl

/-- `stdTwoFrame` is full spark in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isFullSparkFamily_stdTwoFrame : IsFullSparkFamily stdTwoFrame := by
  rw [isFullSparkFamily_iff_isFullSpark (by decide : 2 < Fintype.card (Fin 3)),
    Matrix.isFullSpark_iff_forall_det_submatrix_ne_zero (by decide)]
  intro cols
  have hne : cols 0 ≠ cols 1 := cols.injective.ne (by decide)
  rw [Matrix.det_fin_two]
  simp only [Matrix.submatrix_apply, id_eq, vecMatrix_apply]
  revert hne
  generalize cols 0 = a
  generalize cols 1 = b
  fin_cases a <;> fin_cases b <;> simp

/-- `stdTwoFrame` is a finite frame in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isFrame_stdTwoFrame : FiniteFrame.IsFrame ℝ stdTwoFrame :=
  isFullSparkFamily_implies_isFrame_of_le (by decide) (by decide) isFullSparkFamily_stdTwoFrame

/-- `stdTwoFrame` does phase retrieval in `EuclideanSpace ℝ (Fin 2)`. -/
theorem doesPhaseRetrieval_stdTwoFrame : DoesPhaseRetrieval stdTwoFrame :=
  (doesPhaseRetrieval_iff_isFullSparkFamily_of_eq (n := 2) (by decide)).mpr
    isFullSparkFamily_stdTwoFrame

/-- `stdTwoFrame` has the complement property in `EuclideanSpace ℝ (Fin 2)`. -/
theorem hasComplementProperty_stdTwoFrame : HasComplementProperty stdTwoFrame :=
  doesPhaseRetrieval_iff_hasComplementProperty.mp doesPhaseRetrieval_stdTwoFrame

/-- `stdTwoFrame` does norm retrieval and weak phase retrieval in `EuclideanSpace ℝ (Fin 2)`. -/
theorem doesNormRetrieval_and_weakPhaseRetrieval_stdTwoFrame :
    DoesNormRetrieval stdTwoFrame ∧ DoesWeakPhaseRetrieval stdTwoFrame :=
  ⟨doesPhaseRetrieval_stdTwoFrame.doesNormRetrieval,
    doesPhaseRetrieval_stdTwoFrame.doesWeakPhaseRetrieval⟩

end Witnesses

end Papers.arxiv_2301_03520
