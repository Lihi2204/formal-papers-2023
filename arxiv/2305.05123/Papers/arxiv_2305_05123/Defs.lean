module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michiya Mori, Peter Å emrl, "Nonexpansive
   and noncontractive mappings on the set of quantum pure states", arXiv:2305.05123,
   https://arxiv.org/abs/2305.05123, DOI: https://doi.org/10.1017/prm.2023.133. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorTheory.OperatorTransform.Wigner
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Definitions and Core API for Quantum Pure States and Nonexpansive/Noncontractive Maps

Core definitions, canonical carriers, and foundational API lemmas for the formalization of
Michiya Mori and Peter Šemrl, *"Nonexpansive and noncontractive mappings on the set of quantum
pure states"* (`arXiv:2305.05123v1`).

## Main declarations

- `Papers.arxiv_2305_05123.PureState`, `Papers.arxiv_2305_05123.pureStateVec`,
  `Papers.arxiv_2305_05123.pureStateRay`.
- `Papers.arxiv_2305_05123.IsNonexpansive`, `Papers.arxiv_2305_05123.IsNoncontractive`,
  `Papers.arxiv_2305_05123.IsWignerSymmetry`.
- `Papers.arxiv_2305_05123.IsOrthogonal`, `Papers.arxiv_2305_05123.IsOSP`,
  `Papers.arxiv_2305_05123.IsCOSP`, `Papers.arxiv_2305_05123.IsOSPSet`,
  `Papers.arxiv_2305_05123.IsCOSPSet`, `Papers.arxiv_2305_05123.hilbertBasisOfIsCOSP`.
- `Papers.arxiv_2305_05123.diagAbsVec`, `Papers.arxiv_2305_05123.diagAbsMap`,
  `Papers.arxiv_2305_05123.IsDiagonalUnitary`,
  `Papers.arxiv_2305_05123.unitaryBasisEquiv`.
- `Papers.arxiv_2305_05123.stdProj`, `Papers.arxiv_2305_05123.pureStateMatrix`,
  `Papers.arxiv_2305_05123.entryAbsMap`, `Papers.arxiv_2305_05123.coordConjEquiv`,
  `Papers.arxiv_2305_05123.transposePureState`.

## Source correspondence

- `main.tex` (`arXiv:2305.05123v1`): Section 1 (Pure states
  `P(H)`, Wigner symmetries, nonexpansive/noncontractive mappings, OSP/COSP, and `Φ`), Section 3
  (matrix representations `\eqref{ab}`, diagonal unitaries, and matrix transpose).

## Formalization Notes

None.
-/

public section

open scoped InnerProductSpace ComplexConjugate ENNReal
open InnerProductSpace (rankOne rankOne_apply)
open ContinuousLinearMap PaperLib.ContinuousLinearMap PaperLib.LinearIsometryEquiv

namespace Papers.arxiv_2305_05123

/-! ### Quantum Pure States -/

section PureStates

/-- The set `P(H)` of quantum pure states on a complex inner product space `H`, realized as the
subtype of rank-one orthogonal projections `H →L[ℂ] H`. -/
abbrev PureState (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] : Type _ :=
  {P : H →L[ℂ] H // IsRankOneProjection P}

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- The rank-one orthogonal projection `P_v` onto `ℂ v` for a unit vector `v : H`. -/
noncomputable def pureStateVec (v : H) (hv : ‖v‖ = 1) : PureState H :=
  ⟨rankOne ℂ v v, isRankOneProjection_rankOne_self hv⟩

theorem pureStateVec_def (v : H) (hv : ‖v‖ = 1) :
    pureStateVec v hv = ⟨rankOne ℂ v v, isRankOneProjection_rankOne_self hv⟩ := by rfl

@[simp]
theorem coe_pureStateVec (v : H) (hv : ‖v‖ = 1) :
    ((pureStateVec v hv : PureState H) : H →L[ℂ] H) = rankOne ℂ v v := by rfl

theorem pureStateVec_eq_iff {v w : H} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    pureStateVec v hv = pureStateVec w hw ↔ ∃ c : ℂ, ‖c‖ = 1 ∧ w = c • v := by
  rw [Subtype.ext_iff, coe_pureStateVec, coe_pureStateVec, rankOne_self_eq_rankOne_self_iff hv hw]

theorem exists_pureStateVec (P : PureState H) :
    ∃ (v : H) (hv : ‖v‖ = 1), P = pureStateVec v hv := by
  rcases (isRankOneProjection_iff P.1).mp P.2 with ⟨v, hv, hP⟩
  exact ⟨v, hv, Subtype.ext hP⟩

theorem norm_pureStateVec_sub {v w : H} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    ‖(pureStateVec v hv : H →L[ℂ] H) - (pureStateVec w hw : H →L[ℂ] H)‖ =
      √(1 - ‖⟪v, w⟫_ℂ‖ ^ 2) :=
  norm_rankOne_sub_rankOne hv hw

theorem dist_pureStateVec {v w : H} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    dist (pureStateVec v hv) (pureStateVec w hw) = √(1 - ‖⟪v, w⟫_ℂ‖ ^ 2) := by
  rw [Subtype.dist_eq, dist_eq_norm, norm_pureStateVec_sub]

theorem pureStateVec_mul_eq_zero_iff {v w : H} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    (pureStateVec v hv : H →L[ℂ] H) * (pureStateVec w hw : H →L[ℂ] H) = 0 ↔ ⟪v, w⟫_ℂ = 0 :=
  rankOne_self_mul_rankOne_self_eq_zero_iff
    (fun h0 ↦ by rw [h0, norm_zero] at hv; exact zero_ne_one hv)
    (fun h0 ↦ by rw [h0, norm_zero] at hw; exact zero_ne_one hw)

private lemma norm_inv_norm_smul {v : H} (hv : v ≠ 0) :
    ‖((‖v‖⁻¹ : ℝ) : ℂ) • v‖ = 1 := by
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

/-- The rank-one orthogonal projection onto `ℂ v` for an arbitrary nonzero vector `v : H`. -/
noncomputable def pureStateRay (v : H) (hv : v ≠ 0) : PureState H :=
  pureStateVec (((‖v‖⁻¹ : ℝ) : ℂ) • v) (norm_inv_norm_smul hv)

theorem pureStateRay_eq_pureStateVec (v : H) (hv : v ≠ 0)
    (hnorm : ‖((‖v‖⁻¹ : ℝ) : ℂ) • v‖ = 1) :
    pureStateRay v hv = pureStateVec (((‖v‖⁻¹ : ℝ) : ℂ) • v) hnorm := by rfl

@[simp]
theorem coe_pureStateRay (v : H) (hv : v ≠ 0) :
    ((pureStateRay v hv : PureState H) : H →L[ℂ] H) =
      rankOne ℂ (((‖v‖⁻¹ : ℝ) : ℂ) • v) (((‖v‖⁻¹ : ℝ) : ℂ) • v) := by rfl

theorem pureStateRay_of_norm_eq_one {v : H} (hv : ‖v‖ = 1)
    (hv0 : v ≠ 0 := fun h ↦ by rw [h, norm_zero] at hv; exact zero_ne_one hv) :
    pureStateRay v hv0 = pureStateVec v hv := by
  refine Subtype.ext ?_
  simp [coe_pureStateRay, hv]

theorem pureStateRay_smul {c : ℂ} {v : H} (hc : c ≠ 0) (hv : v ≠ 0) :
    pureStateRay (c • v) (smul_ne_zero hc hv) = pureStateRay v hv := by
  rw [pureStateRay_eq_pureStateVec _ _ (norm_inv_norm_smul (smul_ne_zero hc hv)),
    pureStateRay_eq_pureStateVec _ _ (norm_inv_norm_smul hv), pureStateVec_eq_iff]
  refine ⟨(‖c‖ : ℂ) / c, ?_, ?_⟩
  · simp [norm_ne_zero_iff.mpr hc]
  · have hcn : (‖c‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hc)
    have hvn : (‖v‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hv)
    rw [smul_smul, smul_smul, norm_smul]
    congr 1
    push_cast
    field_simp [hc, hcn, hvn]

theorem pureStateRay_eq_iff {v w : H} (hv : v ≠ 0) (hw : w ≠ 0) :
    pureStateRay v hv = pureStateRay w hw ↔ ∃ c : ℂ, c ≠ 0 ∧ w = c • v := by
  constructor
  · intro h
    rw [pureStateRay_eq_pureStateVec _ _ (norm_inv_norm_smul hv),
      pureStateRay_eq_pureStateVec _ _ (norm_inv_norm_smul hw), pureStateVec_eq_iff] at h
    rcases h with ⟨μ, hμ, h_eq⟩
    have hwn : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw)
    have hvn : (‖v‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hv)
    have hμ0 : μ ≠ 0 := norm_ne_zero_iff.mp (by rw [hμ]; exact one_ne_zero)
    have h1 := congrArg ((‖w‖ : ℂ) • ·) h_eq
    rw [smul_smul, smul_smul, ← Complex.ofReal_mul,
      mul_inv_cancel₀ (norm_ne_zero_iff.mpr hw), Complex.ofReal_one, one_smul] at h1
    refine ⟨(‖w‖ : ℂ) * μ * ((‖v‖⁻¹ : ℝ) : ℂ),
      mul_ne_zero (mul_ne_zero hwn hμ0)
        (Complex.ofReal_ne_zero.mpr (inv_ne_zero (norm_ne_zero_iff.mpr hv))), ?_⟩
    rwa [smul_smul] at h1
  · rintro ⟨c, hc, rfl⟩
    exact (pureStateRay_smul hc hv).symm

end PureStates

/-! ### Nonexpansive, Noncontractive, and Wigner Symmetry Predicates -/

section MapProperties

/-- A map `φ : X → Y` between pseudometric spaces is **nonexpansive** if
`dist (φ x) (φ y) ≤ dist x y` for all `x, y : X`. -/
def IsNonexpansive {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] (φ : X → Y) : Prop :=
  ∀ x y : X, dist (φ x) (φ y) ≤ dist x y

theorem isNonexpansive_def {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] (φ : X → Y) :
    IsNonexpansive φ = (∀ x y : X, dist (φ x) (φ y) ≤ dist x y) := by rfl

@[simp]
theorem isNonexpansive_iff {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] (φ : X → Y) :
    IsNonexpansive φ ↔ ∀ x y : X, dist (φ x) (φ y) ≤ dist x y := by exact Iff.rfl

/-- A map `φ : X → Y` between pseudometric spaces is **noncontractive** if
`dist x y ≤ dist (φ x) (φ y)` for all `x, y : X`. -/
def IsNoncontractive {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (φ : X → Y) : Prop :=
  ∀ x y : X, dist x y ≤ dist (φ x) (φ y)

theorem isNoncontractive_def {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (φ : X → Y) :
    IsNoncontractive φ = (∀ x y : X, dist x y ≤ dist (φ x) (φ y)) := by rfl

@[simp]
theorem isNoncontractive_iff {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (φ : X → Y) :
    IsNoncontractive φ ↔ ∀ x y : X, dist x y ≤ dist (φ x) (φ y) := by exact Iff.rfl

theorem IsNonexpansive.continuous {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {φ : X → Y} (hφ : IsNonexpansive φ) : Continuous φ :=
  Metric.continuous_iff.mpr fun _ ε hε ↦ ⟨ε, hε, fun _ hy ↦ (hφ _ _).trans_lt hy⟩

theorem IsNonexpansive.comp {X Y Z : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    [PseudoMetricSpace Z] {ψ : Y → Z} {φ : X → Y}
    (hψ : IsNonexpansive ψ) (hφ : IsNonexpansive φ) : IsNonexpansive (ψ ∘ φ) :=
  fun x y ↦ (hψ (φ x) (φ y)).trans (hφ x y)

theorem Isometry.isNonexpansive {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {φ : X → Y} (hφ : Isometry φ) : IsNonexpansive φ :=
  fun x y ↦ (hφ.dist_eq x y).le

theorem Isometry.isNoncontractive {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {φ : X → Y} (hφ : Isometry φ) : IsNoncontractive φ :=
  fun x y ↦ (hφ.dist_eq x y).ge

theorem IsNoncontractive.injective {X Y : Type*} [MetricSpace X] [PseudoMetricSpace Y]
    {φ : X → Y} (hφ : IsNoncontractive φ) : Function.Injective φ := fun x y hxy ↦ by
  have hle : dist x y ≤ 0 := by simpa [hxy] using hφ x y
  exact dist_le_zero.mp hle

section PureStateMaps

variable {H K L : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L]

theorem isNonexpansive_pureState_iff (φ : PureState H → PureState K) :
    IsNonexpansive φ ↔ ∀ P Q : PureState H,
      ‖(φ P : K →L[ℂ] K) - (φ Q : K →L[ℂ] K)‖ ≤ ‖(P : H →L[ℂ] H) - (Q : H →L[ℂ] H)‖ := by
  simp only [isNonexpansive_iff, Subtype.dist_eq, dist_eq_norm]

theorem isNoncontractive_pureState_iff (φ : PureState H → PureState K) :
    IsNoncontractive φ ↔ ∀ P Q : PureState H,
      ‖(P : H →L[ℂ] H) - (Q : H →L[ℂ] H)‖ ≤ ‖(φ P : K →L[ℂ] K) - (φ Q : K →L[ℂ] K)‖ := by
  simp only [isNoncontractive_iff, Subtype.dist_eq, dist_eq_norm]

theorem isNonexpansive_pureState_iff_re_trace [CompleteSpace H] [CompleteSpace K]
    (φ : PureState H → PureState K) :
    IsNonexpansive φ ↔ ∀ P Q : PureState H,
      ((P : H →L[ℂ] H) * (Q : H →L[ℂ] H)).operatorTrace.re ≤
        ((φ P : K →L[ℂ] K) * (φ Q : K →L[ℂ] K)).operatorTrace.re := by
  rw [isNonexpansive_pureState_iff]
  refine forall₂_congr fun P Q ↦ ?_
  simpa using ((φ P).2.norm_sub_le_iff (φ Q).2 P.2 Q.2)

theorem isNoncontractive_pureState_iff_re_trace [CompleteSpace H] [CompleteSpace K]
    (φ : PureState H → PureState K) :
    IsNoncontractive φ ↔ ∀ P Q : PureState H,
      ((φ P : K →L[ℂ] K) * (φ Q : K →L[ℂ] K)).operatorTrace.re ≤
        ((P : H →L[ℂ] H) * (Q : H →L[ℂ] H)).operatorTrace.re := by
  rw [isNoncontractive_pureState_iff]
  refine forall₂_congr fun P Q ↦ ?_
  simpa using (P.2.norm_sub_le_iff Q.2 (φ P).2 (φ Q).2)

/-- A map `φ : PureState H → PureState K` is a **Wigner symmetry** if it is implemented by
conjugation `P ↦ U P U⁻¹` for some unitary `U : H ≃ₗᵢ[ℂ] K` or antiunitary `U : H ≃ₗᵢ⋆[ℂ] K`. -/
def IsWignerSymmetry (φ : PureState H → PureState K) : Prop :=
  (∃ U : H ≃ₗᵢ[ℂ] K, ∀ P : PureState H, (φ P : K →L[ℂ] K) = unitaryConj U (P : H →L[ℂ] H)) ∨
  (∃ U : H ≃ₗᵢ⋆[ℂ] K, ∀ P : PureState H, (φ P : K →L[ℂ] K) = antiunitaryConj U (P : H →L[ℂ] H))

theorem isWignerSymmetry_def (φ : PureState H → PureState K) :
    IsWignerSymmetry φ =
      ((∃ U : H ≃ₗᵢ[ℂ] K, ∀ P : PureState H,
          (φ P : K →L[ℂ] K) = unitaryConj U (P : H →L[ℂ] H)) ∨
        (∃ U : H ≃ₗᵢ⋆[ℂ] K, ∀ P : PureState H,
          (φ P : K →L[ℂ] K) = antiunitaryConj U (P : H →L[ℂ] H))) := by rfl

@[simp]
theorem isWignerSymmetry_iff (φ : PureState H → PureState K) :
    IsWignerSymmetry φ ↔
      (∃ U : H ≃ₗᵢ[ℂ] K, ∀ P : PureState H,
          (φ P : K →L[ℂ] K) = unitaryConj U (P : H →L[ℂ] H)) ∨
        (∃ U : H ≃ₗᵢ⋆[ℂ] K, ∀ P : PureState H,
          (φ P : K →L[ℂ] K) = antiunitaryConj U (P : H →L[ℂ] H)) := by exact Iff.rfl

/-- Unitary conjugation map on `PureState`. -/
noncomputable def unitaryConjPureState (U : H ≃ₗᵢ[ℂ] K) (P : PureState H) : PureState K :=
  ⟨unitaryConj U P.1, P.2.unitaryConj U⟩

@[simp]
theorem coe_unitaryConjPureState (U : H ≃ₗᵢ[ℂ] K) (P : PureState H) :
    ((unitaryConjPureState U P : PureState K) : K →L[ℂ] K) = unitaryConj U P.1 := by rfl

/-- Antiunitary conjugation map on `PureState`. -/
noncomputable def antiunitaryConjPureState (U : H ≃ₗᵢ⋆[ℂ] K) (P : PureState H) : PureState K :=
  ⟨antiunitaryConj U P.1, P.2.antiunitaryConj U⟩

@[simp]
theorem coe_antiunitaryConjPureState (U : H ≃ₗᵢ⋆[ℂ] K) (P : PureState H) :
    ((antiunitaryConjPureState U P : PureState K) : K →L[ℂ] K) = antiunitaryConj U P.1 := by rfl

theorem isWignerSymmetry_unitaryConjPureState (U : H ≃ₗᵢ[ℂ] K) :
    IsWignerSymmetry (unitaryConjPureState U) :=
  Or.inl ⟨U, fun _ ↦ rfl⟩

theorem isWignerSymmetry_antiunitaryConjPureState (U : H ≃ₗᵢ⋆[ℂ] K) :
    IsWignerSymmetry (antiunitaryConjPureState U) :=
  Or.inr ⟨U, fun _ ↦ rfl⟩

private lemma opNorm_unitaryConj (U : H ≃ₗᵢ[ℂ] K) (T : H →L[ℂ] H) :
    ‖unitaryConj U T‖ = ‖T‖ := by
  refine le_antisymm (opNorm_le_bound _ (norm_nonneg _) fun y ↦ ?_)
    (opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_)
  · rw [unitaryConj_apply, U.norm_map]
    exact (le_opNorm T (U.symm y)).trans_eq (by rw [U.symm.norm_map])
  · simpa [unitaryConj_apply, U.norm_map] using le_opNorm (unitaryConj U T) (U x)

private lemma opNorm_antiunitaryConj (U : H ≃ₗᵢ⋆[ℂ] K) (T : H →L[ℂ] H) :
    ‖antiunitaryConj U T‖ = ‖T‖ := by
  refine le_antisymm (opNorm_le_bound _ (norm_nonneg _) fun y ↦ ?_)
    (opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_)
  · rw [antiunitaryConj_apply, U.norm_map]
    exact (le_opNorm T (U.symm y)).trans_eq (by rw [U.symm.norm_map])
  · simpa [antiunitaryConj_apply, U.norm_map] using le_opNorm (antiunitaryConj U T) (U x)

theorem isometry_unitaryConjPureState (U : H ≃ₗᵢ[ℂ] K) :
    Isometry (unitaryConjPureState U) := by
  rw [isometry_iff_dist_eq]
  intro P Q
  rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm,
    coe_unitaryConjPureState, coe_unitaryConjPureState, ← unitaryConj_sub, opNorm_unitaryConj]

theorem isometry_antiunitaryConjPureState (U : H ≃ₗᵢ⋆[ℂ] K) :
    Isometry (antiunitaryConjPureState U) := by
  rw [isometry_iff_dist_eq]
  intro P Q
  rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm,
    coe_antiunitaryConjPureState, coe_antiunitaryConjPureState, ← antiunitaryConj_sub,
    opNorm_antiunitaryConj]

theorem IsWignerSymmetry.isometry {φ : PureState H → PureState K} (hφ : IsWignerSymmetry φ) :
    Isometry φ := by
  rw [isometry_iff_dist_eq]
  intro P Q
  rcases hφ with ⟨U, hU⟩ | ⟨U, hU⟩
  · rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm, hU P, hU Q,
      ← unitaryConj_sub, opNorm_unitaryConj]
  · rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm, hU P, hU Q,
      ← antiunitaryConj_sub, opNorm_antiunitaryConj]

theorem IsWignerSymmetry.isNonexpansive {φ : PureState H → PureState K} (hφ : IsWignerSymmetry φ) :
    IsNonexpansive φ :=
  Isometry.isNonexpansive hφ.isometry

theorem IsWignerSymmetry.isNoncontractive {φ : PureState H → PureState K}
    (hφ : IsWignerSymmetry φ) : IsNoncontractive φ :=
  Isometry.isNoncontractive hφ.isometry

theorem IsWignerSymmetry.bijective {φ : PureState H → PureState K} (hφ : IsWignerSymmetry φ) :
    Function.Bijective φ := by
  refine ⟨hφ.isometry.injective, fun Q ↦ ?_⟩
  rcases hφ with ⟨U, hU⟩ | ⟨U, hU⟩
  · refine ⟨⟨unitaryConj U.symm Q.1, Q.2.unitaryConj U.symm⟩, Subtype.ext ?_⟩
    rw [hU]
    simpa using symm_unitaryConj U.symm Q.1
  · refine ⟨⟨antiunitaryConj U.symm Q.1, Q.2.antiunitaryConj U.symm⟩, Subtype.ext ?_⟩
    rw [hU]
    simpa using symm_antiunitaryConj U.symm Q.1

theorem IsWignerSymmetry.comp {ψ : PureState K → PureState L} {φ : PureState H → PureState K}
    (hψ : IsWignerSymmetry ψ) (hφ : IsWignerSymmetry φ) : IsWignerSymmetry (ψ ∘ φ) := by
  rcases hψ with ⟨V, hV⟩ | ⟨V, hV⟩ <;> rcases hφ with ⟨U, hU⟩ | ⟨U, hU⟩
  · refine Or.inl ⟨U.trans V, fun P ↦ ?_⟩
    simp only [Function.comp_apply, hV, hU]
    rcases exists_pureStateVec P with ⟨x, _, rfl⟩
    rw [coe_pureStateVec, unitaryConj_rankOne, unitaryConj_rankOne, unitaryConj_rankOne]
    rfl
  · refine Or.inr ⟨U.trans V, fun P ↦ ?_⟩
    simp only [Function.comp_apply, hV, hU]
    rcases exists_pureStateVec P with ⟨x, _, rfl⟩
    rw [coe_pureStateVec, antiunitaryConj_rankOne, unitaryConj_rankOne, antiunitaryConj_rankOne]
    rfl
  · refine Or.inr ⟨U.trans V, fun P ↦ ?_⟩
    simp only [Function.comp_apply, hV, hU]
    rcases exists_pureStateVec P with ⟨x, _, rfl⟩
    rw [coe_pureStateVec, unitaryConj_rankOne, antiunitaryConj_rankOne, antiunitaryConj_rankOne]
    rfl
  · refine Or.inl ⟨U.trans V, fun P ↦ ?_⟩
    simp only [Function.comp_apply, hV, hU]
    rcases exists_pureStateVec P with ⟨x, _, rfl⟩
    rw [coe_pureStateVec, antiunitaryConj_rankOne, antiunitaryConj_rankOne, unitaryConj_rankOne]
    rfl

theorem isWignerSymmetry_symm {φ : PureState H → PureState K} {ψ : PureState K → PureState H}
    (hφ : IsWignerSymmetry φ) (hright : Function.RightInverse ψ φ) : IsWignerSymmetry ψ := by
  rcases hφ with ⟨U, hU⟩ | ⟨U, hU⟩
  · refine Or.inl ⟨U.symm, fun Q ↦ ?_⟩
    have hinv : (φ (ψ Q) : K →L[ℂ] K) = Q.1 := congrArg Subtype.val (hright Q)
    rw [hU (ψ Q)] at hinv
    have h1 := congrArg (unitaryConj U.symm) hinv
    rwa [symm_unitaryConj] at h1
  · refine Or.inr ⟨U.symm, fun Q ↦ ?_⟩
    have hinv : (φ (ψ Q) : K →L[ℂ] K) = Q.1 := congrArg Subtype.val (hright Q)
    rw [hU (ψ Q)] at hinv
    have h1 := congrArg (antiunitaryConj U.symm) hinv
    rwa [symm_antiunitaryConj] at h1

theorem isWignerSymmetry_of_surjective_isometry (φ : PureState H → PureState K)
    (hisom : Isometry φ) (hsurj : Function.Surjective φ) : IsWignerSymmetry φ :=
  exists_unitary_or_antiunitary_of_rankOneProjection_isometry φ hisom hsurj

end PureStateMaps

end MapProperties

/-! ### Orthogonality, OSP, and COSP -/

section OrthogonalityAndCOSP

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Two pure states `P, Q : PureState H` are **orthogonal** (`P ⊥ Q`) if `P * Q = 0`. -/
def IsOrthogonal (P Q : PureState H) : Prop :=
  (P : H →L[ℂ] H) * (Q : H →L[ℂ] H) = 0

theorem isOrthogonal_def (P Q : PureState H) :
    IsOrthogonal P Q = ((P : H →L[ℂ] H) * (Q : H →L[ℂ] H) = 0) := by rfl

@[simp]
theorem isOrthogonal_iff (P Q : PureState H) :
    IsOrthogonal P Q ↔ (P : H →L[ℂ] H) * (Q : H →L[ℂ] H) = 0 := by exact Iff.rfl

theorem isOrthogonal_iff_norm_sub_eq_one (P Q : PureState H) :
    IsOrthogonal P Q ↔ ‖(P : H →L[ℂ] H) - (Q : H →L[ℂ] H)‖ = 1 :=
  (P.2.norm_sub_eq_one_iff_mul_eq_zero Q.2).symm

theorem isOrthogonal_symm {P Q : PureState H} (h : IsOrthogonal P Q) : IsOrthogonal Q P := by
  rw [isOrthogonal_iff_norm_sub_eq_one, norm_sub_rev]
  exact (isOrthogonal_iff_norm_sub_eq_one P Q).mp h

theorem IsNoncontractive.isOrthogonal {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {φ : PureState H → PureState K} (hφ : IsNoncontractive φ) {P Q : PureState H}
    (hPQ : IsOrthogonal P Q) : IsOrthogonal (φ P) (φ Q) := by
  rw [isOrthogonal_iff_norm_sub_eq_one] at hPQ ⊢
  refine le_antisymm ((φ P).2.norm_sub_le_one (φ Q).2) ?_
  have hd : ‖(P : H →L[ℂ] H) - (Q : H →L[ℂ] H)‖ ≤
      ‖(φ P : K →L[ℂ] K) - (φ Q : K →L[ℂ] K)‖ := by
    simpa [Subtype.dist_eq, dist_eq_norm] using hφ P Q
  linarith

/-- An indexed family `P : ι → PureState H` is an **orthogonal system of projections of rank one**
(OSP) if distinct elements are orthogonal. -/
def IsOSP (P : ι → PureState H) : Prop :=
  Pairwise fun i j ↦ IsOrthogonal (P i) (P j)

theorem isOSP_def (P : ι → PureState H) :
    IsOSP P = Pairwise fun i j ↦ IsOrthogonal (P i) (P j) := by rfl

@[simp]
theorem isOSP_iff (P : ι → PureState H) :
    IsOSP P ↔ Pairwise fun i j ↦ IsOrthogonal (P i) (P j) := by exact Iff.rfl

/-- An indexed family `P : ι → PureState H` is a **complete orthogonal system of projections of
rank one** (COSP) if it is an OSP and no pure state is orthogonal to every `P i`. -/
def IsCOSP (P : ι → PureState H) : Prop :=
  IsOSP P ∧ ∀ R : PureState H, ¬ ∀ i : ι, IsOrthogonal R (P i)

theorem isCOSP_def (P : ι → PureState H) :
    IsCOSP P = (IsOSP P ∧ ∀ R : PureState H, ¬ ∀ i : ι, IsOrthogonal R (P i)) := by rfl

@[simp]
theorem isCOSP_iff (P : ι → PureState H) :
    IsCOSP P ↔ IsOSP P ∧ ∀ R : PureState H, ¬ ∀ i : ι, IsOrthogonal R (P i) := by exact Iff.rfl

/-- A subset `S : Set (PureState H)` is an **OSP** if distinct elements of `S` are orthogonal. -/
def IsOSPSet (S : Set (PureState H)) : Prop :=
  S.Pairwise IsOrthogonal

theorem isOSPSet_def (S : Set (PureState H)) :
    IsOSPSet S = S.Pairwise IsOrthogonal := by rfl

@[simp]
theorem isOSPSet_iff (S : Set (PureState H)) :
    IsOSPSet S ↔ S.Pairwise IsOrthogonal := by exact Iff.rfl

/-- A subset `S : Set (PureState H)` is a **COSP** if it is an OSP and no pure state is orthogonal
to every `P ∈ S`. -/
def IsCOSPSet (S : Set (PureState H)) : Prop :=
  IsOSPSet S ∧ ∀ R : PureState H, ¬ ∀ P ∈ S, IsOrthogonal R P

theorem isCOSPSet_def (S : Set (PureState H)) :
    IsCOSPSet S = (IsOSPSet S ∧ ∀ R : PureState H, ¬ ∀ P ∈ S, IsOrthogonal R P) := by rfl

@[simp]
theorem isCOSPSet_iff (S : Set (PureState H)) :
    IsCOSPSet S ↔ IsOSPSet S ∧ ∀ R : PureState H, ¬ ∀ P ∈ S, IsOrthogonal R P := by exact Iff.rfl

theorem IsOSP.injective {P : ι → PureState H} (hP : IsOSP P) : Function.Injective P := by
  intro i j hij
  by_contra hne
  have horth : (P i : H →L[ℂ] H) * (P j : H →L[ℂ] H) = 0 := hP hne
  rw [hij] at horth
  rcases exists_pureStateVec (P j) with ⟨v, hv, hv_eq⟩
  have h1 := congrArg (fun T : H →L[ℂ] H ↦ T v) horth
  rw [hv_eq, coe_pureStateVec] at h1
  simp only [mul_def, comp_apply, rankOne_apply, inner_self_eq_norm_sq_to_K, hv,
    RCLike.ofReal_one, one_pow, one_smul, zero_apply] at h1
  rw [h1, norm_zero] at hv
  exact zero_ne_one hv

theorem IsOSP.isOSPSet_range {P : ι → PureState H} (hP : IsOSP P) : IsOSPSet (Set.range P) := by
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
  exact hP (fun h ↦ hij (congrArg P h))

theorem IsCOSP.isCOSPSet_range {P : ι → PureState H} (hP : IsCOSP P) :
    IsCOSPSet (Set.range P) := by
  refine ⟨hP.1.isOSPSet_range, fun R hR ↦ hP.2 R fun i ↦ hR (P i) ⟨i, rfl⟩⟩

theorem isOSP_pureStateVec_iff {v : ι → H} (hv : ∀ i, ‖v i‖ = 1) :
    IsOSP (fun i ↦ pureStateVec (v i) (hv i)) ↔ Orthonormal ℂ v := by
  classical
  rw [orthonormal_iff_ite, isOSP_iff]
  constructor
  · intro h i j
    by_cases hij : i = j
    · subst hij; simp [hv i]
    · have h0 : IsOrthogonal (pureStateVec (v i) (hv i)) (pureStateVec (v j) (hv j)) := h hij
      rw [isOrthogonal_iff, pureStateVec_mul_eq_zero_iff (hv i) (hv j)] at h0
      simp [hij, h0]
  · intro h i j hij
    rw [isOrthogonal_iff, pureStateVec_mul_eq_zero_iff (hv i) (hv j)]
    simpa [hij] using h i j

theorem isCOSP_pureStateVec_iff {v : ι → H} (hv : ∀ i, ‖v i‖ = 1) :
    IsCOSP (fun i ↦ pureStateVec (v i) (hv i)) ↔
      Orthonormal ℂ v ∧ (Submodule.span ℂ (Set.range v))ᗮ = ⊥ := by
  rw [isCOSP_iff, isOSP_pureStateVec_iff hv]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro h
    rw [eq_bot_iff]
    intro w hw
    by_contra hw0
    have hw_norm : ‖((‖w‖⁻¹ : ℝ) : ℂ) • w‖ = 1 := norm_inv_norm_smul hw0
    refine h (pureStateVec _ hw_norm) fun i ↦ ?_
    rw [isOrthogonal_iff, pureStateVec_mul_eq_zero_iff hw_norm (hv i), inner_smul_left]
    have hwi : ⟪w, v i⟫_ℂ = 0 := by
      have hvw := (Submodule.mem_orthogonal (Submodule.span ℂ (Set.range v)) w).mp hw (v i)
        (Submodule.subset_span ⟨i, rfl⟩)
      exact inner_eq_zero_symm.mp hvw
    rw [hwi, mul_zero]
  · intro hbot R hR
    rcases exists_pureStateVec R with ⟨w, hw, rfl⟩
    have hw_orth : w ∈ (Submodule.span ℂ (Set.range v))ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro z hz
      induction hz using Submodule.span_induction with
      | mem x hx =>
          rcases hx with ⟨i, rfl⟩
          have hi := hR i
          change IsOrthogonal (pureStateVec w hw) (pureStateVec (v i) (hv i)) at hi
          rw [isOrthogonal_iff, pureStateVec_mul_eq_zero_iff hw (hv i)] at hi
          exact inner_eq_zero_symm.mp hi
      | zero => simp
      | add _ _ _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
      | smul c _ _ hx => rw [inner_smul_left, hx, mul_zero]
    rw [hbot, Submodule.mem_bot] at hw_orth
    rw [hw_orth, norm_zero] at hw
    exact zero_ne_one hw

theorem isCOSP_hilbertBasis (b : HilbertBasis ι ℂ H) :
    IsCOSP (fun i ↦ pureStateVec (b i) (b.orthonormal.1 i)) := by
  rw [isCOSP_pureStateVec_iff (b.orthonormal.1)]
  refine ⟨b.orthonormal, ?_⟩
  rw [eq_bot_iff]
  intro x hx
  rw [Submodule.mem_bot]
  apply b.repr.injective
  ext i
  rw [map_zero, lp.coeFn_zero, Pi.zero_apply, b.repr_apply_apply]
  exact (Submodule.mem_orthogonal _ x).mp hx (b i) (Submodule.subset_span ⟨i, rfl⟩)

/-- Construct a `HilbertBasis` from unit vectors forming a COSP. -/
noncomputable def hilbertBasisOfIsCOSP [CompleteSpace H] {v : ι → H} (hv : ∀ i, ‖v i‖ = 1)
    (hcosp : IsCOSP (fun i ↦ pureStateVec (v i) (hv i))) : HilbertBasis ι ℂ H :=
  HilbertBasis.mkOfOrthogonalEqBot ((isCOSP_pureStateVec_iff hv).mp hcosp).1
    ((isCOSP_pureStateVec_iff hv).mp hcosp).2

@[simp]
theorem coe_hilbertBasisOfIsCOSP [CompleteSpace H] {v : ι → H} (hv : ∀ i, ‖v i‖ = 1)
    (hcosp : IsCOSP (fun i ↦ pureStateVec (v i) (hv i))) :
    ⇑(hilbertBasisOfIsCOSP hv hcosp) = v :=
  HilbertBasis.coe_mkOfOrthogonalEqBot _ _

end OrthogonalityAndCOSP

/-! ### Canonical Entrywise-Modulus Map `Φ` and Diagonal Unitaries -/

section DiagAbsMap

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma memℓp_norm_repr (b : HilbertBasis ι ℂ H) (v : H) :
    Memℓp (fun i ↦ (‖b.repr v i‖ : ℂ)) 2 := by
  have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  rw [memℓp_gen_iff h2]
  have hs := ((memℓp_gen_iff h2).mp (lp.memℓp (b.repr v)))
  simpa using hs

/-- Given a Hilbert basis `b : HilbertBasis ι ℂ H` and `v : H`, `diagAbsVec b v` is the vector
`∑ i, |⟨b_i, v⟩| b_i`. -/
noncomputable def diagAbsVec (b : HilbertBasis ι ℂ H) (v : H) : H :=
  b.repr.symm ⟨fun i ↦ (‖b.repr v i‖ : ℂ), memℓp_norm_repr b v⟩

theorem diagAbsVec_repr (b : HilbertBasis ι ℂ H) (v : H) (i : ι) :
    b.repr (diagAbsVec b v) i = (‖b.repr v i‖ : ℂ) := by
  rw [diagAbsVec, b.repr.apply_symm_apply]

theorem norm_diagAbsVec (b : HilbertBasis ι ℂ H) (v : H) : ‖diagAbsVec b v‖ = ‖v‖ := by
  have hsq : ‖diagAbsVec b v‖ ^ 2 = ‖v‖ ^ 2 := by
    have h1 : ((‖diagAbsVec b v‖ ^ 2 : ℝ) : ℂ) =
        ⟪b.repr (diagAbsVec b v), b.repr (diagAbsVec b v)⟫_ℂ := by
      rw [b.repr.inner_map_map, inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]; rfl
    have h2 : ((‖v‖ ^ 2 : ℝ) : ℂ) = ⟪b.repr v, b.repr v⟫_ℂ := by
      rw [b.repr.inner_map_map, inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]; rfl
    have hin : ⟪b.repr (diagAbsVec b v), b.repr (diagAbsVec b v)⟫_ℂ = ⟪b.repr v, b.repr v⟫_ℂ := by
      rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
      refine tsum_congr fun i ↦ ?_
      rw [diagAbsVec_repr, RCLike.inner_apply, Complex.conj_ofReal, RCLike.inner_apply,
        ← Complex.ofReal_mul, ← sq, Complex.ofReal_pow, Complex.mul_conj']
    rw [hin, ← h2] at h1
    exact Complex.ofReal_injective h1
  nlinarith [norm_nonneg (diagAbsVec b v), norm_nonneg v]

theorem diagAbsVec_smul_unit (b : HilbertBasis ι ℂ H) {c : ℂ} (hc : ‖c‖ = 1) (v : H) :
    diagAbsVec b (c • v) = diagAbsVec b v := by
  apply b.repr.injective
  ext i
  rw [diagAbsVec_repr, diagAbsVec_repr, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    norm_mul, hc, one_mul]

@[simp]
theorem diagAbsVec_basis (b : HilbertBasis ι ℂ H) (i : ι) : diagAbsVec b (b i) = b i := by
  classical
  apply b.repr.injective
  ext j
  rw [diagAbsVec_repr, b.repr_self, lp.single_apply, Pi.single_apply]
  split_ifs with h <;> simp

theorem inner_diagAbsVec_eq_tsum (b : HilbertBasis ι ℂ H) (v w : H) :
    ⟪diagAbsVec b v, diagAbsVec b w⟫_ℂ = ∑' i : ι, ((‖⟪b i, v⟫_ℂ‖ * ‖⟪b i, w⟫_ℂ‖ : ℝ) : ℂ) := by
  rw [← b.repr.inner_map_map, lp.inner_eq_tsum]
  refine tsum_congr fun i ↦ ?_
  rw [diagAbsVec_repr, diagAbsVec_repr, b.repr_apply_apply, b.repr_apply_apply,
    RCLike.inner_apply, Complex.conj_ofReal, Complex.ofReal_mul, mul_comm]

theorem norm_inner_le_re_inner_diagAbsVec (b : HilbertBasis ι ℂ H) (v w : H) :
    ‖⟪v, w⟫_ℂ‖ ≤ (⟪diagAbsVec b v, diagAbsVec b w⟫_ℂ).re := by
  have h1 : ⟪v, w⟫_ℂ = ∑' i : ι, ⟪v, b i⟫_ℂ * ⟪b i, w⟫_ℂ := (b.tsum_inner_mul_inner v w).symm
  have hs : Summable fun i : ι ↦ ‖⟪v, b i⟫_ℂ * ⟪b i, w⟫_ℂ‖ := by
    have hsum := lp.summable_inner (𝕜 := ℂ) (b.repr (diagAbsVec b v)) (b.repr (diagAbsVec b w))
    have hnorm : (fun i ↦ ‖⟪v, b i⟫_ℂ * ⟪b i, w⟫_ℂ‖) =
        fun i ↦ (⟪b.repr (diagAbsVec b v) i, b.repr (diagAbsVec b w) i⟫_ℂ).re := by
      ext i
      rw [diagAbsVec_repr, diagAbsVec_repr, b.repr_apply_apply, b.repr_apply_apply,
        RCLike.inner_apply, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re,
        norm_mul, ← inner_conj_symm (b i) v, Complex.norm_conj, mul_comm]
    rw [hnorm]
    exact Complex.reCLM.summable hsum
  have hle : ‖⟪v, w⟫_ℂ‖ ≤ ∑' i : ι, ‖⟪v, b i⟫_ℂ * ⟪b i, w⟫_ℂ‖ := by
    rw [h1]
    exact norm_tsum_le_tsum_norm hs
  have hre : (⟪diagAbsVec b v, diagAbsVec b w⟫_ℂ).re = ∑' i : ι, ‖⟪v, b i⟫_ℂ * ⟪b i, w⟫_ℂ‖ := by
    rw [← b.repr.inner_map_map, lp.inner_eq_tsum]
    have hsum := lp.summable_inner (𝕜 := ℂ) (b.repr (diagAbsVec b v)) (b.repr (diagAbsVec b w))
    rw [Complex.re_tsum hsum]
    refine tsum_congr fun i ↦ ?_
    rw [diagAbsVec_repr, diagAbsVec_repr, b.repr_apply_apply, b.repr_apply_apply,
      RCLike.inner_apply, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re,
      norm_mul, ← inner_conj_symm (b i) v, Complex.norm_conj, mul_comm]
  linarith

/-- The canonical nonexpansive map `Φ` on `PureState H` associated with a Hilbert basis
`b : HilbertBasis ι ℂ H`, sending the projection onto `ℂ (∑ c_i b_i)` to the projection onto
`ℂ (∑ |c_i| b_i)`. -/
noncomputable def diagAbsMap (b : HilbertBasis ι ℂ H) (P : PureState H) : PureState H :=
  let v := Classical.choose ((isRankOneProjection_iff P.1).mp P.2)
  let hv := (Classical.choose_spec ((isRankOneProjection_iff P.1).mp P.2)).1
  pureStateVec (diagAbsVec b v) ((norm_diagAbsVec b v).trans hv)

@[simp]
theorem diagAbsMap_pureStateVec (b : HilbertBasis ι ℂ H) {v : H} (hv : ‖v‖ = 1) :
    diagAbsMap b (pureStateVec v hv) =
      pureStateVec (diagAbsVec b v) ((norm_diagAbsVec b v).trans hv) := by
  unfold diagAbsMap
  dsimp only
  let hP := (isRankOneProjection_iff (pureStateVec v hv).1).mp (pureStateVec v hv).2
  let v' := Classical.choose hP
  have hv'1 : ‖v'‖ = 1 := (Classical.choose_spec hP).1
  have hv'_eq : rankOne ℂ v v = rankOne ℂ v' v' := (Classical.choose_spec hP).2
  obtain ⟨c, hc, hv'c⟩ := (rankOne_self_eq_rankOne_self_iff hv hv'1).mp hv'_eq
  have hd : diagAbsVec b v' = diagAbsVec b v := by
    rw [hv'c]
    exact diagAbsVec_smul_unit b hc v
  refine Subtype.ext ?_
  change (pureStateVec (diagAbsVec b v') ((norm_diagAbsVec b v').trans hv'1) : H →L[ℂ] H) =
    (pureStateVec (diagAbsVec b v) ((norm_diagAbsVec b v).trans hv) : H →L[ℂ] H)
  rw [coe_pureStateVec, coe_pureStateVec, hd]

theorem diagAbsMap_pureStateRay (b : HilbertBasis ι ℂ H) {v : H} (hv : v ≠ 0) :
    diagAbsMap b (pureStateRay v hv) =
      pureStateRay (diagAbsVec b v)
        (norm_ne_zero_iff.mp ((norm_diagAbsVec b v).symm ▸ norm_ne_zero_iff.mpr hv)) := by
  rw [pureStateRay_eq_pureStateVec _ _ (norm_inv_norm_smul hv), diagAbsMap_pureStateVec]
  refine Subtype.ext ?_
  have hscale : diagAbsVec b (((‖v‖⁻¹ : ℝ) : ℂ) • v) =
      ((‖diagAbsVec b v‖⁻¹ : ℝ) : ℂ) • diagAbsVec b v := by
    apply b.repr.injective
    ext i
    have hsm : b.repr (((‖diagAbsVec b v‖⁻¹ : ℝ) : ℂ) • diagAbsVec b v) i =
        ((‖diagAbsVec b v‖⁻¹ : ℝ) : ℂ) * b.repr (diagAbsVec b v) i := by
      rw [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    rw [hsm, diagAbsVec_repr, diagAbsVec_repr, map_smul, lp.coeFn_smul, Pi.smul_apply,
      smul_eq_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)), norm_diagAbsVec, Complex.ofReal_mul]
  simp only [coe_pureStateVec, coe_pureStateRay, hscale]

theorem diagAbsMap_hilbertBasis (b : HilbertBasis ι ℂ H) (i : ι) :
    diagAbsMap b (pureStateVec (b i) (b.orthonormal.1 i)) =
      pureStateVec (b i) (b.orthonormal.1 i) := by
  rw [diagAbsMap_pureStateVec]
  exact Subtype.ext (by simp [diagAbsVec_basis])

theorem isNonexpansive_diagAbsMap (b : HilbertBasis ι ℂ H) : IsNonexpansive (diagAbsMap b) := by
  rw [isNonexpansive_pureState_iff]
  intro P Q
  rcases exists_pureStateVec P with ⟨v, hv, rfl⟩
  rcases exists_pureStateVec Q with ⟨w, hw, rfl⟩
  rw [diagAbsMap_pureStateVec, diagAbsMap_pureStateVec,
    coe_pureStateVec, coe_pureStateVec, coe_pureStateVec, coe_pureStateVec,
    norm_rankOne_sub_rankOne ((norm_diagAbsVec b v).trans hv) ((norm_diagAbsVec b w).trans hw),
    norm_rankOne_sub_rankOne hv hw]
  refine Real.sqrt_le_sqrt (sub_le_sub_left ?_ 1)
  have hre : ‖⟪v, w⟫_ℂ‖ ≤ (⟪diagAbsVec b v, diagAbsVec b w⟫_ℂ).re :=
    norm_inner_le_re_inner_diagAbsVec b v w
  have him : (⟪diagAbsVec b v, diagAbsVec b w⟫_ℂ).im = 0 := by
    rw [inner_diagAbsVec_eq_tsum]
    have hsum : Summable fun i : ι ↦ ((‖⟪b i, v⟫_ℂ‖ * ‖⟪b i, w⟫_ℂ‖ : ℝ) : ℂ) := by
      rw [Complex.summable_ofReal]
      have hin := lp.summable_inner (𝕜 := ℂ) (b.repr (diagAbsVec b v)) (b.repr (diagAbsVec b w))
      have hterm : (fun i ↦ ‖⟪b i, v⟫_ℂ‖ * ‖⟪b i, w⟫_ℂ‖) =
          fun i ↦ (⟪b.repr (diagAbsVec b v) i, b.repr (diagAbsVec b w) i⟫_ℂ).re := by
        ext i
        rw [diagAbsVec_repr, diagAbsVec_repr, b.repr_apply_apply, b.repr_apply_apply,
          RCLike.inner_apply, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re,
          mul_comm]
      rw [hterm]
      exact Complex.reCLM.summable hin
    rw [Complex.im_tsum hsum]
    simp
  have hnorm : ‖⟪diagAbsVec b v, diagAbsVec b w⟫_ℂ‖ =
      (⟪diagAbsVec b v, diagAbsVec b w⟫_ℂ).re := by
    have hre0 : 0 ≤ (⟪diagAbsVec b v, diagAbsVec b w⟫_ℂ).re :=
      (norm_nonneg _).trans hre
    have hre_eq : ⟪diagAbsVec b v, diagAbsVec b w⟫_ℂ =
        (((⟪diagAbsVec b v, diagAbsVec b w⟫_ℂ).re : ℝ) : ℂ) := by
      apply Complex.ext
      · simp
      · exact him
    nth_rw 1 [hre_eq]
    rw [Complex.norm_real, Real.norm_of_nonneg hre0]
  rw [hnorm]
  exact pow_le_pow_left₀ (norm_nonneg _) hre 2

/-- A unitary operator `V : H ≃ₗᵢ[ℂ] H` is **diagonal** with respect to a Hilbert basis
`b : HilbertBasis ι ℂ H` if every basis vector `b i` is an eigenvector of `V` (with eigenvalue on
the unit circle). -/
def IsDiagonalUnitary (b : HilbertBasis ι ℂ H) (V : H ≃ₗᵢ[ℂ] H) : Prop :=
  ∀ i : ι, ∃ z : Circle, V (b i) = (z : ℂ) • b i

theorem isDiagonalUnitary_def (b : HilbertBasis ι ℂ H) (V : H ≃ₗᵢ[ℂ] H) :
    IsDiagonalUnitary b V = (∀ i : ι, ∃ z : Circle, V (b i) = (z : ℂ) • b i) := by rfl

@[simp]
theorem isDiagonalUnitary_iff (b : HilbertBasis ι ℂ H) (V : H ≃ₗᵢ[ℂ] H) :
    IsDiagonalUnitary b V ↔ ∀ i : ι, ∃ z : Circle, V (b i) = (z : ℂ) • b i := by exact Iff.rfl

private lemma memℓp_comp_equiv {α β : Type*} (e : α ≃ β) {f : β → ℂ} (hf : Memℓp f 2) :
    Memℓp (fun i ↦ f (e i)) 2 := by
  have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  rw [memℓp_gen_iff h2] at hf ⊢
  exact (e.summable_iff).mpr hf

private noncomputable def lpEquiv {α β : Type*} (e : α ≃ β) :
    lp (fun _ : α ↦ ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : β ↦ ℂ) 2 where
  toFun f := ⟨fun j ↦ f (e.symm j), memℓp_comp_equiv e.symm (lp.memℓp f)⟩
  invFun g := ⟨fun i ↦ g (e i), memℓp_comp_equiv e (lp.memℓp g)⟩
  left_inv f := by ext i; simp
  right_inv g := by ext j; simp
  map_add' _ _ := by ext j; rfl
  map_smul' _ _ := by ext j; rfl
  norm_map' f := by
    let g : lp (fun _ : β ↦ ℂ) 2 :=
      ⟨fun j ↦ f (e.symm j), memℓp_comp_equiv e.symm (lp.memℓp f)⟩
    have hsq : ‖g‖ ^ 2 = ‖f‖ ^ 2 := by
      have hl : ((‖g‖ ^ 2 : ℝ) : ℂ) = ⟪g, g⟫_ℂ := by
        rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]; rfl
      have hr : ((‖f‖ ^ 2 : ℝ) : ℂ) = ⟪f, f⟫_ℂ := by
        rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]; rfl
      rw [lp.inner_eq_tsum] at hl hr
      have heq : (∑' j : β, ⟪g j, g j⟫_ℂ) = ∑' i : α, ⟪f i, f i⟫_ℂ :=
        e.symm.tsum_eq (fun i ↦ ⟪f i, f i⟫_ℂ)
      rw [heq, ← hr] at hl
      exact Complex.ofReal_injective hl
    change ‖g‖ = ‖f‖
    nlinarith [norm_nonneg g, norm_nonneg f]

/-- Given two Hilbert bases `b₁ : HilbertBasis ι ℂ H` and `b₂ : HilbertBasis κ ℂ K` together
with an equivalence `σ : ι ≃ κ`, the canonical unitary operator `H ≃ₗᵢ[ℂ] K` mapping
`b₁ i ↦ b₂ (σ i)`. -/
noncomputable def unitaryBasisEquiv {κ K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (b₁ : HilbertBasis ι ℂ H) (b₂ : HilbertBasis κ ℂ K) (σ : ι ≃ κ) :
    H ≃ₗᵢ[ℂ] K :=
  (b₁.repr.trans (lpEquiv σ)).trans b₂.repr.symm

theorem unitaryBasisEquiv_repr_apply {κ K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (b₁ : HilbertBasis ι ℂ H) (b₂ : HilbertBasis κ ℂ K) (σ : ι ≃ κ)
    (x : H) (j : κ) :
    b₂.repr (unitaryBasisEquiv b₁ b₂ σ x) j = b₁.repr x (σ.symm j) := by
  simp [unitaryBasisEquiv, lpEquiv]

@[simp]
theorem unitaryBasisEquiv_apply {κ K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (b₁ : HilbertBasis ι ℂ H) (b₂ : HilbertBasis κ ℂ K) (σ : ι ≃ κ) (i : ι) :
    unitaryBasisEquiv b₁ b₂ σ (b₁ i) = b₂ (σ i) := by
  classical
  apply b₂.repr.injective
  ext j
  rw [unitaryBasisEquiv_repr_apply, b₁.repr_self, b₂.repr_self, lp.single_apply, lp.single_apply,
    Pi.single_apply, Pi.single_apply]
  simp [σ.symm_apply_eq]

theorem diagAbsMap_unitaryConj_basisEquiv {κ K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] (b₁ : HilbertBasis ι ℂ H)
    (b₂ : HilbertBasis κ ℂ K) (σ : ι ≃ κ) (P : PureState H) :
    unitaryConjPureState (unitaryBasisEquiv b₁ b₂ σ) (diagAbsMap b₁ P) =
      diagAbsMap b₂ (unitaryConjPureState (unitaryBasisEquiv b₁ b₂ σ) P) := by
  let W := unitaryBasisEquiv b₁ b₂ σ
  rcases exists_pureStateVec P with ⟨v, hv, rfl⟩
  rw [diagAbsMap_pureStateVec]
  have h1 : unitaryConjPureState W (pureStateVec (diagAbsVec b₁ v)
      ((norm_diagAbsVec b₁ v).trans hv)) =
      pureStateVec (W (diagAbsVec b₁ v)) ((W.norm_map _).trans ((norm_diagAbsVec b₁ v).trans hv)) :=
    Subtype.ext (by simp)
  have h2 : unitaryConjPureState W (pureStateVec v hv) =
      pureStateVec (W v) ((W.norm_map v).trans hv) :=
    Subtype.ext (by simp)
  change unitaryConjPureState W (pureStateVec (diagAbsVec b₁ v) _) =
    diagAbsMap b₂ (unitaryConjPureState W (pureStateVec v hv))
  rw [h1, h2, diagAbsMap_pureStateVec]
  refine Subtype.ext ?_
  have hW_vec : W (diagAbsVec b₁ v) = diagAbsVec b₂ (W v) := by
    apply b₂.repr.injective
    ext j
    have hj : W (b₁ (σ.symm j)) = b₂ j := by simp [W]
    have hinner1 : ⟪b₂ j, W v⟫_ℂ = ⟪b₁ (σ.symm j), v⟫_ℂ := by
      rw [← hj, W.inner_map_map]
    have hinner2 : ⟪b₂ j, W (diagAbsVec b₁ v)⟫_ℂ = ⟪b₁ (σ.symm j), diagAbsVec b₁ v⟫_ℂ := by
      rw [← hj, W.inner_map_map]
    rw [diagAbsVec_repr, b₂.repr_apply_apply, b₂.repr_apply_apply, hinner1, hinner2,
      ← b₁.repr_apply_apply, diagAbsVec_repr, b₁.repr_apply_apply]
  simp [hW_vec]

end DiagAbsMap

/-! ### Finite-Dimensional Matrix Bridge -/

section MatrixBridge

/-- Standard diagonal rank-one projection `E_{jj}` on `EuclideanSpace ℂ (Fin n)`. -/
noncomputable def stdProj (n : ℕ) (j : Fin n) : PureState (EuclideanSpace ℂ (Fin n)) :=
  pureStateVec (EuclideanSpace.single j (1 : ℂ)) (by rw [PiLp.norm_single, norm_one])

theorem isOSP_stdProj (n : ℕ) : IsOSP (stdProj n) := by
  change IsOSP (fun j ↦ pureStateVec (EuclideanSpace.single j (1 : ℂ))
    (by rw [PiLp.norm_single, norm_one]))
  rw [isOSP_pureStateVec_iff]
  exact EuclideanSpace.orthonormal_single

theorem isCOSP_stdProj (n : ℕ) : IsCOSP (stdProj n) := by
  change IsCOSP (fun j ↦ pureStateVec (EuclideanSpace.single j (1 : ℂ))
    (by rw [PiLp.norm_single, norm_one]))
  rw [isCOSP_pureStateVec_iff]
  refine ⟨EuclideanSpace.orthonormal_single, ?_⟩
  rw [Submodule.eq_bot_iff]
  intro x hx
  ext j
  have hj := (Submodule.mem_orthogonal _ x).mp hx (EuclideanSpace.single j (1 : ℂ))
    (Submodule.subset_span ⟨j, rfl⟩)
  simpa [EuclideanSpace.inner_single_left] using hj

/-- The `n × n` complex matrix corresponding to a pure state
`P : PureState (EuclideanSpace ℂ (Fin n))` under the standard orthonormal basis. -/
noncomputable def pureStateMatrix {n : ℕ} (P : PureState (EuclideanSpace ℂ (Fin n))) :
    Matrix (Fin n) (Fin n) ℂ :=
  (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)).symm P.1

theorem pureStateMatrix_def {n : ℕ} (P : PureState (EuclideanSpace ℂ (Fin n))) :
    pureStateMatrix P = (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)).symm P.1 := by rfl

@[simp]
theorem toEuclideanCLM_pureStateMatrix {n : ℕ} (P : PureState (EuclideanSpace ℂ (Fin n))) :
    Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (pureStateMatrix P) = P.1 :=
  Matrix.toEuclideanCLM.apply_symm_apply P.1

theorem pureStateMatrix_apply {n : ℕ} (P : PureState (EuclideanSpace ℂ (Fin n))) (i j : Fin n) :
    pureStateMatrix P i j =
      ⟪EuclideanSpace.single i (1 : ℂ), P.1 (EuclideanSpace.single j (1 : ℂ))⟫_ℂ := by
  have h1 : (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (pureStateMatrix P)
      (EuclideanSpace.single j (1 : ℂ))).ofLp i = pureStateMatrix P i j := by
    rw [Matrix.ofLp_toEuclideanCLM]
    change Matrix.mulVec (pureStateMatrix P) (EuclideanSpace.single j (1 : ℂ)).ofLp i = _
    simp [Matrix.mulVec, dotProduct, EuclideanSpace.single]
  rw [toEuclideanCLM_pureStateMatrix] at h1
  rw [← h1, EuclideanSpace.inner_single_left]
  simp

@[simp]
theorem pureStateMatrix_pureStateVec {n : ℕ} {v : EuclideanSpace ℂ (Fin n)} (hv : ‖v‖ = 1)
    (i j : Fin n) :
    pureStateMatrix (pureStateVec v hv) i j = v.ofLp i * conj (v.ofLp j) := by
  rw [pureStateMatrix_apply, coe_pureStateVec, rankOne_apply, inner_smul_right,
    EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right]
  simp [mul_comm]

theorem pureStateMatrix_isHermitian {n : ℕ} (P : PureState (EuclideanSpace ℂ (Fin n))) :
    (pureStateMatrix P).IsHermitian := by
  have hstar : star P.1 = P.1 := P.2.isStarProjection.isSelfAdjoint.star_eq
  rw [Matrix.IsHermitian, ← Matrix.star_eq_conjTranspose, pureStateMatrix_def,
    ← map_star, hstar]

theorem pureStateMatrix_idem {n : ℕ} (P : PureState (EuclideanSpace ℂ (Fin n))) :
    pureStateMatrix P * pureStateMatrix P = pureStateMatrix P := by
  rw [pureStateMatrix_def, ← map_mul, P.2.isStarProjection.isIdempotentElem.eq]

theorem pureStateMatrix_diag_nonneg {n : ℕ} (P : PureState (EuclideanSpace ℂ (Fin n))) (i : Fin n) :
    (pureStateMatrix P i i).im = 0 ∧ 0 ≤ (pureStateMatrix P i i).re := by
  rcases exists_pureStateVec P with ⟨v, hv, rfl⟩
  rw [pureStateMatrix_pureStateVec, Complex.mul_conj', ← Complex.ofReal_pow]
  exact ⟨Complex.ofReal_im _, sq_nonneg _⟩

theorem pureStateMatrix_trace {n : ℕ} (P : PureState (EuclideanSpace ℂ (Fin n))) :
    (pureStateMatrix P).trace = 1 := by
  rcases exists_pureStateVec P with ⟨v, hv, rfl⟩
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, pureStateMatrix_pureStateVec]
  have hsum : (∑ i : Fin n, v.ofLp i * conj (v.ofLp i)) =
      ((∑ i : Fin n, ‖v.ofLp i‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Complex.mul_conj', ← Complex.ofReal_pow]
  rw [hsum, ← EuclideanSpace.norm_sq_eq, hv, one_pow, Complex.ofReal_one]

theorem pureStateMatrix_stdProj {n : ℕ} (j : Fin n) :
    pureStateMatrix (stdProj n j) = Matrix.single j j (1 : ℂ) := by
  ext a b
  rw [stdProj, pureStateMatrix_pureStateVec]
  by_cases ha : a = j <;> by_cases hb : b = j
  · subst ha hb; simp [EuclideanSpace.single]
  · subst ha; simp [hb, Ne.symm, EuclideanSpace.single]
  · subst hb; simp [ha, Ne.symm, EuclideanSpace.single]
  · simp [ha, hb, Ne.symm, EuclideanSpace.single]

/-- The entrywise absolute-value map on `PureState (EuclideanSpace ℂ (Fin n))` induced by the
standard orthonormal basis. -/
noncomputable def entryAbsMap (n : ℕ) :
    PureState (EuclideanSpace ℂ (Fin n)) → PureState (EuclideanSpace ℂ (Fin n)) :=
  diagAbsMap (EuclideanSpace.basisFun (Fin n) ℂ).toHilbertBasis

theorem entryAbsMap_def (n : ℕ) :
    entryAbsMap n = diagAbsMap (EuclideanSpace.basisFun (Fin n) ℂ).toHilbertBasis := by rfl

theorem entryAbsMap_pureStateVec {n : ℕ} {v : EuclideanSpace ℂ (Fin n)} (hv : ‖v‖ = 1) :
    entryAbsMap n (pureStateVec v hv) =
      pureStateVec (WithLp.toLp 2 (fun i ↦ (‖v.ofLp i‖ : ℂ)))
        (by
          have hsq : ‖(WithLp.toLp 2 (fun i ↦ (‖v.ofLp i‖ : ℂ)) :
              EuclideanSpace ℂ (Fin n))‖ ^ 2 = 1 := by
            rw [EuclideanSpace.norm_sq_eq]
            simp only [Complex.norm_real, norm_norm]
            rw [← EuclideanSpace.norm_sq_eq, hv, one_pow]
          nlinarith [norm_nonneg (WithLp.toLp 2 (fun i ↦ (‖v.ofLp i‖ : ℂ)) :
            EuclideanSpace ℂ (Fin n))]) := by
  rw [entryAbsMap_def, diagAbsMap_pureStateVec]
  refine Subtype.ext ?_
  have hvec : diagAbsVec (EuclideanSpace.basisFun (Fin n) ℂ).toHilbertBasis v =
      WithLp.toLp 2 (fun i ↦ (‖v.ofLp i‖ : ℂ)) := by
    apply (EuclideanSpace.basisFun (Fin n) ℂ).toHilbertBasis.repr.injective
    ext i
    rw [diagAbsVec_repr, HilbertBasis.repr_apply_apply, OrthonormalBasis.coe_toHilbertBasis,
      EuclideanSpace.basisFun_inner, HilbertBasis.repr_apply_apply,
      OrthonormalBasis.coe_toHilbertBasis, EuclideanSpace.basisFun_inner]
  simp [hvec]

theorem pureStateMatrix_entryAbsMap {n : ℕ} (P : PureState (EuclideanSpace ℂ (Fin n)))
    (i j : Fin n) :
    pureStateMatrix (entryAbsMap n P) i j = ((‖pureStateMatrix P i j‖ : ℝ) : ℂ) := by
  rcases exists_pureStateVec P with ⟨v, hv, rfl⟩
  rw [entryAbsMap_pureStateVec, pureStateMatrix_pureStateVec, pureStateMatrix_pureStateVec]
  simp [Complex.ofReal_mul]

theorem isNonexpansive_entryAbsMap (n : ℕ) : IsNonexpansive (entryAbsMap n) :=
  isNonexpansive_diagAbsMap _

/-- Coordinatewise complex conjugation antiunitary operator on `EuclideanSpace ℂ (Fin n)`. -/
def coordConjEquiv (n : ℕ) :
    EuclideanSpace ℂ (Fin n) ≃ₗᵢ⋆[ℂ] EuclideanSpace ℂ (Fin n) where
  toFun x := WithLp.toLp 2 (fun i ↦ conj (x.ofLp i))
  invFun x := WithLp.toLp 2 (fun i ↦ conj (x.ofLp i))
  map_add' x y := by ext i; simp [PiLp.add_apply]
  map_smul' c x := by ext i; simp [PiLp.smul_apply, smul_eq_mul]
  left_inv x := by ext i; simp
  right_inv x := by ext i; simp
  norm_map' x := by
    let y : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 (fun i ↦ conj (x.ofLp i))
    have hsq : ‖y‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]; simp [y]
    change ‖y‖ = ‖x‖
    nlinarith [norm_nonneg y, norm_nonneg x]

/-- Transpose of a pure state matrix on `EuclideanSpace ℂ (Fin n)`, realized via coordinatewise
complex conjugation (`P^t = C P C` since `P` is Hermitian). -/
noncomputable def transposePureState {n : ℕ} (P : PureState (EuclideanSpace ℂ (Fin n))) :
    PureState (EuclideanSpace ℂ (Fin n)) :=
  antiunitaryConjPureState (coordConjEquiv n) P

theorem transposePureState_def {n : ℕ} (P : PureState (EuclideanSpace ℂ (Fin n))) :
    transposePureState P = antiunitaryConjPureState (coordConjEquiv n) P := by rfl

theorem pureStateMatrix_transposePureState {n : ℕ} (P : PureState (EuclideanSpace ℂ (Fin n))) :
    pureStateMatrix (transposePureState P) = Matrix.transpose (pureStateMatrix P) := by
  rcases exists_pureStateVec P with ⟨v, hv, rfl⟩
  ext i j
  have hanti : (transposePureState (pureStateVec v hv) : EuclideanSpace ℂ (Fin n) →L[ℂ]
      EuclideanSpace ℂ (Fin n)) =
      rankOne ℂ (coordConjEquiv n v) (coordConjEquiv n v) := by
    simp [transposePureState]
  rw [pureStateMatrix_apply, hanti, rankOne_apply, inner_smul_right,
    EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right,
    Matrix.transpose_apply, pureStateMatrix_pureStateVec]
  simp [coordConjEquiv]

theorem transposePureState_conj_eq_antiunitaryConj {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ)
    (P : PureState (EuclideanSpace ℂ (Fin n))) :
    unitaryConjPureState (Matrix.UnitaryGroup.toLinearIsometryEquiv U) (transposePureState P) =
      antiunitaryConjPureState
        ((coordConjEquiv n).trans (Matrix.UnitaryGroup.toLinearIsometryEquiv U)) P := by
  refine Subtype.ext ?_
  rcases exists_pureStateVec P with ⟨v, hv, rfl⟩
  simp [transposePureState]

end MatrixBridge

end Papers.arxiv_2305_05123
