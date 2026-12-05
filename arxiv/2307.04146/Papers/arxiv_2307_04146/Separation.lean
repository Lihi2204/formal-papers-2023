module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Houska, "Intrinsic Separation
   Principles", arXiv:2307.04146 (v1), https://arxiv.org/abs/2307.04146. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_04146.IntrinsicInfo
public import PaperLib.Optimization.Control.InvariantSet
public import PaperLib.Optimization.Control.Controllability.Basic
public import PaperLib.LinearAlgebra.KalmanObservability.Decomposition

/-!
# Intrinsic Separation Principle and Control Invariance for Linear Systems

This module formalizes Section 4 (`\label{sec::IntrinsicSP}`, subsections 4.1--4.4) of Boris
Houska, *Intrinsic Separation Principles* (`arXiv:2307.04146v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2307_04146.matLin`: canonical continuous linear map `StateSpace q →L[ℝ]
  StateSpace p` associated with a matrix `M : Matrix (Fin p) (Fin q) ℝ`.
- `Papers.arxiv_2307_04146.sensorEnsemble`: closed sensor information ensemble
  `𝔙 = {X | ∃ η, η - C X ⊆ 𝕍}` and its translation invariance.
- `Papers.arxiv_2307_04146.PolicySpace`, `Papers.arxiv_2307_04146.IsAdmissiblePolicy`,
  `Papers.arxiv_2307_04146.infoStep`, `Papers.arxiv_2307_04146.closedInfoStep`,
  `Papers.arxiv_2307_04146.closedInfoStepCompact`: the set-valued information operator `F`,
  its closure `\overline{F}`, Proposition 5 (`isInformationEnsemble_closedInfoStep`), and
  compactness preservation for compact ensembles.
- `Papers.arxiv_2307_04146.IsControlInvariant`, `Papers.arxiv_2307_04146.IsInformationTube`,
  `Papers.arxiv_2307_04146.IsTightTube`, and the bridge to
  `Dynamics.IsRobustControlInvariantSet` and `Dynamics.IsControlInvariantSet`.
- `Papers.arxiv_2307_04146.isIntrinsicallyEquiv_infoStep`,
  `Papers.arxiv_2307_04146.intrinsic_separation`,
  `Papers.arxiv_2307_04146.intrinsicMeasure_eq_of_isTightTube`: Theorem 1
  establishing policy invariance of tight information tubes up to intrinsic equivalence.
- `Papers.arxiv_2307_04146.exists_trivial_bot_controlInvariant`,
  `Papers.arxiv_2307_04146.not_exists_nontrivial_compact_controlInvariant`,
  `Papers.arxiv_2307_04146.observability_diam_bound_of_isObservable`,
  `Papers.arxiv_2307_04146.isRobustControlInvariantSet_convexHull`,
  `Papers.arxiv_2307_04146.exists_nontrivial_compact_controlInvariant_of_robust`: Section 4.4
  counterexample to literal Lemma 2, finite-horizon observability
  diameter bound, and the repaired control-invariance theorem under error-enlarged disturbance.

## Source correspondence

- `paper.tex` lines 541--590 (Sections 4.1--4.2,
  Proposition 5): `matLin`, `sensorEnsemble`, `PolicySpace`, `IsAdmissiblePolicy`, `infoStep`,
  `closedInfoStep`, `isInformationEnsemble_closedInfoStep`, `closedInfoStepCompact`.
- `paper.tex` lines 595--619 (Definitions 4--6): `IsControlInvariant`, `IsInformationTube`,
  `IsTightTube`, `IsTightTube.isInformationTube`.
- `paper.tex` lines 624--668 (Section 4.3): `isIntrinsicallyEquiv_infoStep`,
  `intrinsic_separation`, `intrinsicMeasure_eq_of_isTightTube`.
- `paper.tex` lines 670--763 (Section 4.4): `exists_trivial_bot_controlInvariant`,
  `not_exists_nontrivial_compact_controlInvariant`, `observability_diam_bound_of_isObservable`,
  `isRobustControlInvariantSet_convexHull`,
  `exists_nontrivial_compact_controlInvariant_of_robust`.
-/

public section

namespace Papers.arxiv_2307_04146

open Set Filter Topology TopologicalSpace Metric Pointwise ENNReal
open scoped Matrix

/-! ### Section 4.1: Matrix linear maps and sensor ensemble -/

section LinearMapsAndSensor

/-- Continuous linear map `StateSpace q →L[ℝ] StateSpace p` represented by a real matrix
`M : Matrix (Fin p) (Fin q) ℝ`. -/
noncomputable def matLin {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) :
    StateSpace q →L[ℝ] StateSpace p :=
  M.toEuclideanLin.toContinuousLinearMap

/-- Definitional unfolding of `matLin`. -/
theorem matLin_def {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) :
    matLin M = M.toEuclideanLin.toContinuousLinearMap := by
  unfold matLin
  rfl

/-- Pointwise evaluation of `matLin`. -/
@[simp, grind =]
theorem matLin_apply {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) (x : StateSpace q) :
    matLin M x = M.toEuclideanLin x := by
  unfold matLin
  rfl

/-- Underlying linear map of `matLin M`. -/
@[simp, grind =]
theorem coe_matLin {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) :
    (matLin M : StateSpace q →ₗ[ℝ] StateSpace p) = M.toEuclideanLin :=
  LinearMap.ext fun x ↦ matLin_apply M x

/-- Coordinate evaluation of `matLin M x` matches `M *ᵥ x.ofLp`. -/
theorem matLin_apply_coord {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) (x : StateSpace q)
    (i : Fin p) :
    matLin M x i = (M *ᵥ x.ofLp) i := by
  rw [matLin_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply]

/-- Composition of `matLin` matches matrix multiplication. -/
theorem matLin_mul {p q r : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) (N : Matrix (Fin q) (Fin r) ℝ)
    (x : StateSpace r) :
    matLin (M * N) x = matLin M (matLin N x) := by
  ext i
  rw [matLin_apply_coord, matLin_apply_coord]
  have hN : (matLin N x).ofLp = N *ᵥ x.ofLp := by
    ext j
    exact matLin_apply_coord N x j
  rw [hN, Matrix.mulVec_mulVec]

/-- Identity matrix induces the identity continuous linear map. -/
theorem matLin_one {p : ℕ} (x : StateSpace p) :
    matLin (1 : Matrix (Fin p) (Fin p) ℝ) x = x := by
  rw [matLin_apply, Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply]

/-- Matrix powers match iterates of `matLin`. -/
theorem matLin_pow_succ {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ) (k : ℕ) (x : StateSpace p) :
    matLin (A ^ (k + 1)) x = matLin A (matLin (A ^ k) x) := by
  rw [pow_succ', matLin_mul]

/-- The closed sensor information ensemble `\label{eq::V}` (line 557):
`𝔙 = {X : Compacts (StateSpace n) | ∃ η, η - C X ⊆ 𝕍}`. -/
noncomputable def sensorEnsemble {n n_v : ℕ} (C : Matrix (Fin n_v) (Fin n) ℝ)
    (𝕍 : Compacts (StateSpace n_v)) : ClosedEnsemble (StateSpace n) where
  carrier :=
    { carrier := {X : Compacts (StateSpace n) |
        ∃ η : StateSpace n_v, ∀ x ∈ (X : Set (StateSpace n)),
          η - matLin C x ∈ (𝕍 : Set (StateSpace n_v))}
      isClosed' := by
        rw [← isSeqClosed_iff_isClosed]
        intro X X₀ hX hX₀
        by_cases hbot : X₀ = ⊥
        · refine ⟨0, fun _ hx ↦ False.elim ?_⟩
          rw [hbot] at hx
          exact hx
        · have hne : (X₀ : Set (StateSpace n)).Nonempty := by
            rw [nonempty_iff_ne_empty]
            intro hemp
            exact hbot (Compacts.ext hemp)
          obtain ⟨x₀, hx₀⟩ := hne
          choose η hη using hX
          have hedist_tendsto : Tendsto (fun k ↦ edist (X k) X₀) atTop (𝓝 0) :=
            tendsto_iff_edist_tendsto_0.mp hX₀
          obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp
            (hedist_tendsto.eventually (gt_mem_nhds zero_lt_one))
          obtain ⟨R_V, hR_V⟩ := 𝕍.isCompact.isBounded.subset_closedBall (0 : StateSpace n_v)
          let R_η : ℝ := max R_V 0 + ‖matLin C‖ * (‖x₀‖ + 1)
          have hη_bdd : ∀ k ≥ K₀, η k ∈ closedBall (0 : StateSpace n_v) R_η := by
            intro k hk
            have hk1 : edist (X k) X₀ < ENNReal.ofReal 1 := by simpa using hK₀ k hk
            have hinf1 : infEDist x₀ (X k : Set (StateSpace n)) < ENNReal.ofReal 1 := by
              have h1 : infEDist x₀ (X k : Set (StateSpace n)) ≤ edist (X k) X₀ := by
                rw [Compacts.edist_eq, hausdorffEDist_comm]
                exact infEDist_le_hausdorffEDist_of_mem hx₀
              exact h1.trans_lt hk1
            obtain ⟨z, hz, hzx₀⟩ := (infEDist_lt_iff).mp hinf1
            have hdist_lt1 : dist z x₀ < 1 := by
              rw [edist_comm, edist_dist] at hzx₀
              exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mp hzx₀
            have hz_norm : ‖z‖ ≤ ‖x₀‖ + 1 := by
              have hsub : ‖z‖ - ‖x₀‖ ≤ ‖z - x₀‖ := norm_sub_norm_le z x₀
              rw [← dist_eq_norm] at hsub
              linarith
            have hv_norm : ‖η k - matLin C z‖ ≤ R_V := by
              simpa [Metric.mem_closedBall, dist_zero_right] using hR_V (hη k z hz)
            have hη_eq : η k = (η k - matLin C z) + matLin C z := (sub_add_cancel _ _).symm
            rw [Metric.mem_closedBall, dist_zero_right]
            calc
              ‖η k‖ = ‖(η k - matLin C z) + matLin C z‖ := congrArg norm hη_eq
              _ ≤ ‖η k - matLin C z‖ + ‖matLin C z‖ := norm_add_le _ _
              _ ≤ R_V + ‖matLin C‖ * ‖z‖ := add_le_add hv_norm ((matLin C).le_opNorm z)
              _ ≤ max R_V 0 + ‖matLin C‖ * (‖x₀‖ + 1) := by
                have hC_nonneg : 0 ≤ ‖matLin C‖ := norm_nonneg _
                exact add_le_add (le_max_left R_V 0)
                  (mul_le_mul_of_nonneg_left hz_norm hC_nonneg)
          obtain ⟨η₀, _, φ, hφ_mono, hηφ⟩ := (isCompact_closedBall (0 : StateSpace n_v)
            R_η).tendsto_subseq (fun m ↦ hη_bdd (m + K₀) (Nat.le_add_left K₀ m))
          refine ⟨η₀, fun x hx ↦ ?_⟩
          have hedist_φ : Tendsto (fun m ↦ edist (X (φ m + K₀)) X₀) atTop (𝓝 0) :=
            hedist_tendsto.comp ((tendsto_add_atTop_nat K₀).comp hφ_mono.tendsto_atTop)
          rw [← 𝕍.isCompact.isClosed.closure_eq, Metric.mem_closure_iff]
          intro ε hε
          let δ : ℝ := ε / (2 * (‖matLin C‖ + 1))
          have hδ_pos : 0 < δ := div_pos hε (by positivity)
          have hev_x : ∀ᶠ m in atTop,
              edist (X (φ m + K₀)) X₀ < ENNReal.ofReal δ :=
            hedist_φ.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hδ_pos))
          have hev_η : ∀ᶠ m in atTop, dist (η (φ m + K₀)) η₀ < ε / 2 :=
            hηφ.eventually (Metric.ball_mem_nhds η₀ (half_pos hε))
          obtain ⟨m, hm1, hm2⟩ := (hev_x.and hev_η).exists
          have hinf_δ : infEDist x (X (φ m + K₀) : Set (StateSpace n)) < ENNReal.ofReal δ := by
            have h1 : infEDist x (X (φ m + K₀) : Set (StateSpace n)) ≤
                edist (X (φ m + K₀)) X₀ := by
              rw [Compacts.edist_eq, hausdorffEDist_comm]
              exact infEDist_le_hausdorffEDist_of_mem hx
            exact h1.trans_lt hm1
          obtain ⟨z, hz, hzx⟩ := (infEDist_lt_iff).mp hinf_δ
          have hdist_δ : dist z x < δ := by
            rw [edist_comm, edist_dist] at hzx
            exact (ENNReal.ofReal_lt_ofReal_iff hδ_pos).mp hzx
          refine ⟨η (φ m + K₀) - matLin C z, hη (φ m + K₀) z hz, ?_⟩
          rw [dist_comm]
          calc
            dist (η (φ m + K₀) - matLin C z) (η₀ - matLin C x)
                = ‖(η (φ m + K₀) - η₀) - matLin C (z - x)‖ := by
              rw [dist_eq_norm, map_sub]
              congr 1
              abel
            _ ≤ ‖η (φ m + K₀) - η₀‖ + ‖matLin C (z - x)‖ := norm_sub_le _ _
            _ ≤ dist (η (φ m + K₀)) η₀ + ‖matLin C‖ * dist z x := by
              rw [dist_eq_norm, dist_eq_norm]
              gcongr
              exact (matLin C).le_opNorm (z - x)
            _ < ε / 2 + ‖matLin C‖ * δ := by
              have hC_nonneg : 0 ≤ ‖matLin C‖ := norm_nonneg _
              rcases eq_or_lt_of_le hC_nonneg with hC0 | hCpos
              · rw [← hC0]
                linarith
              · exact add_lt_add hm2 (mul_lt_mul_of_pos_left hdist_δ hCpos)
            _ ≤ ε / 2 + (‖matLin C‖ + 1) * δ := by
              gcongr
              linarith
            _ = ε := by
              dsimp only [δ]
              have hpos : ‖matLin C‖ + 1 ≠ 0 := by positivity
              field_simp [hpos]
              ring }
  isEnsemble :=
    ⟨⟨0, fun _ hx ↦ False.elim hx⟩, fun _ ⟨η, hη⟩ _ ↦ ⟨η, fun x hx ↦ hη x hx.1⟩⟩

/-- Underlying set characterization for `sensorEnsemble C 𝕍`. -/
theorem coe_sensorEnsemble {n n_v : ℕ} (C : Matrix (Fin n_v) (Fin n) ℝ)
    (𝕍 : Compacts (StateSpace n_v)) :
    (sensorEnsemble C 𝕍 : Set (Compacts (StateSpace n))) =
      {X : Compacts (StateSpace n) |
        ∃ η : StateSpace n_v, ∀ x ∈ (X : Set (StateSpace n)),
          η - matLin C x ∈ (𝕍 : Set (StateSpace n_v))} := by
  unfold sensorEnsemble
  rfl

/-- Membership characterization for `sensorEnsemble C 𝕍`. -/
@[simp, grind =]
theorem mem_sensorEnsemble_iff {n n_v : ℕ} {C : Matrix (Fin n_v) (Fin n) ℝ}
    {𝕍 : Compacts (StateSpace n_v)} {X : Compacts (StateSpace n)} :
    X ∈ sensorEnsemble C 𝕍 ↔
      ∃ η : StateSpace n_v, ∀ x ∈ (X : Set (StateSpace n)),
        η - matLin C x ∈ (𝕍 : Set (StateSpace n_v)) := by
  rw [← SetLike.mem_coe, coe_sensorEnsemble]
  rfl

/-- `sensorEnsemble C 𝕍` is an information ensemble. -/
theorem isInformationEnsemble_sensorEnsemble {n n_v : ℕ} (C : Matrix (Fin n_v) (Fin n) ℝ)
    (𝕍 : Compacts (StateSpace n_v)) :
    IsInformationEnsemble (sensorEnsemble C 𝕍 : Set (Compacts (StateSpace n))) :=
  (sensorEnsemble C 𝕍).isEnsemble

/-- Translation invariance of the sensor ensemble (`paper.tex` line 644): if `X ∈ 𝔙` and
`a : StateSpace n`, then `X + a ∈ 𝔙`. -/
theorem sensorEnsemble_translate {n n_v : ℕ} {C : Matrix (Fin n_v) (Fin n) ℝ}
    {𝕍 : Compacts (StateSpace n_v)} {X : Compacts (StateSpace n)}
    (hX : X ∈ sensorEnsemble C 𝕍) (a : StateSpace n) :
    compactTranslate X a ∈ sensorEnsemble C 𝕍 := by
  rw [mem_sensorEnsemble_iff] at hX ⊢
  rcases hX with ⟨η, hη⟩
  refine ⟨η + matLin C a, fun x hx ↦ ?_⟩
  rw [SetLike.mem_coe, mem_compactTranslate_iff] at hx
  have hmem := hη (x - a) hx
  have heq : η + matLin C a - matLin C x = η - matLin C (x - a) := by
    rw [map_sub]
    abel
  rwa [heq]

/-- Every singleton `{x}` lies in `sensorEnsemble C 𝕍` whenever `𝕍` is nonempty. -/
theorem singleton_mem_sensorEnsemble {n n_v : ℕ} (C : Matrix (Fin n_v) (Fin n) ℝ)
    {𝕍 : Compacts (StateSpace n_v)} (hV : (𝕍 : Set (StateSpace n_v)).Nonempty)
    (x : StateSpace n) :
    ({x} : Compacts (StateSpace n)) ∈ sensorEnsemble C 𝕍 := by
  rw [mem_sensorEnsemble_iff]
  obtain ⟨v, hv⟩ := hV
  refine ⟨v + matLin C x, fun z hz ↦ ?_⟩
  have hzx : z = x := hz
  rw [hzx, add_sub_cancel_right]
  exact hv

end LinearMapsAndSensor

/-! ### Section 4.2: Policy space, information operator `F`, and `\overline{F}` -/

section InformationOperators

/-- Control feedback policy type `Compacts (StateSpace n) → StateSpace n_u` (Section 4.2). -/
abbrev PolicySpace (n n_u : ℕ) : Type :=
  Compacts (StateSpace n) → StateSpace n_u

/-- A policy `μ : PolicySpace n n_u` is admissible for control constraints
`𝕌 : Compacts (StateSpace n_u)` if `μ X ∈ 𝕌` for every compact state set `X` (line 568). -/
def IsAdmissiblePolicy {n n_u : ℕ} (𝕌 : Compacts (StateSpace n_u))
    (μ : PolicySpace n n_u) : Prop :=
  ∀ X : Compacts (StateSpace n), μ X ∈ (𝕌 : Set (StateSpace n_u))

/-- Unapplied definitional unfolding of `IsAdmissiblePolicy`. -/
theorem isAdmissiblePolicy_def {n n_u : ℕ} (𝕌 : Compacts (StateSpace n_u)) :
    (IsAdmissiblePolicy (n := n) 𝕌 : PolicySpace n n_u → Prop) =
      fun μ ↦ ∀ X : Compacts (StateSpace n), μ X ∈ (𝕌 : Set (StateSpace n_u)) := by
  unfold IsAdmissiblePolicy
  rfl

/-- Characterization of `IsAdmissiblePolicy`. -/
@[simp, grind =]
theorem isAdmissiblePolicy_iff {n n_u : ℕ} {𝕌 : Compacts (StateSpace n_u)}
    {μ : PolicySpace n n_u} :
    IsAdmissiblePolicy 𝕌 μ ↔ ∀ X : Compacts (StateSpace n), μ X ∈ (𝕌 : Set (StateSpace n_u)) :=
  Iff.rfl

/-- Every point `u ∈ 𝕌` defines a constant admissible policy. -/
theorem isAdmissiblePolicy_const {n n_u : ℕ} {𝕌 : Compacts (StateSpace n_u)} {u : StateSpace n_u}
    (hu : u ∈ (𝕌 : Set (StateSpace n_u))) :
    IsAdmissiblePolicy 𝕌 (fun _ : Compacts (StateSpace n) ↦ u) :=
  fun _ ↦ hu

/-- The one-step information operator `F(𝔛, μ)` (Section 4.2, line 561):
`{X⁺ | ∃ X ∈ 𝔛 ∩ 𝔙, X⁺ ⊆ A X + B μ(X) + 𝕎}`. -/
noncomputable def infoStep {n n_u n_v : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin n_u) ℝ)
    (C : Matrix (Fin n_v) (Fin n) ℝ)
    (𝕎 : Compacts (StateSpace n)) (𝕍 : Compacts (StateSpace n_v))
    (𝔛 : Set (Compacts (StateSpace n))) (μ : PolicySpace n n_u) :
    Set (Compacts (StateSpace n)) :=
  {Xplus : Compacts (StateSpace n) |
    ∃ X ∈ 𝔛 ∩ (sensorEnsemble C 𝕍 : Set (Compacts (StateSpace n))),
      Xplus ≤ compactAdd (compactAffineMap (matLin A) (matLin B (μ X)) X) 𝕎}

/-- Unapplied definitional unfolding of `infoStep`. -/
theorem infoStep_def {n n_u n_v : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin n_u) ℝ)
    (C : Matrix (Fin n_v) (Fin n) ℝ)
    (𝕎 : Compacts (StateSpace n)) (𝕍 : Compacts (StateSpace n_v))
    (𝔛 : Set (Compacts (StateSpace n))) (μ : PolicySpace n n_u) :
    infoStep A B C 𝕎 𝕍 𝔛 μ = {Xplus : Compacts (StateSpace n) |
      ∃ X ∈ 𝔛 ∩ (sensorEnsemble C 𝕍 : Set (Compacts (StateSpace n))),
        Xplus ≤ compactAdd (compactAffineMap (matLin A) (matLin B (μ X)) X) 𝕎} := by
  unfold infoStep
  rfl

/-- Membership characterization for `infoStep`. -/
@[simp, grind =]
theorem mem_infoStep_iff {n n_u n_v : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin n_u) ℝ}
    {C : Matrix (Fin n_v) (Fin n) ℝ}
    {𝕎 : Compacts (StateSpace n)} {𝕍 : Compacts (StateSpace n_v)}
    {𝔛 : Set (Compacts (StateSpace n))} {μ : PolicySpace n n_u}
    {Xplus : Compacts (StateSpace n)} :
    Xplus ∈ infoStep A B C 𝕎 𝕍 𝔛 μ ↔
      ∃ X ∈ 𝔛 ∩ (sensorEnsemble C 𝕍 : Set (Compacts (StateSpace n))),
        Xplus ≤ compactAdd (compactAffineMap (matLin A) (matLin B (μ X)) X) 𝕎 :=
  Iff.rfl

/-- `infoStep` preserves information ensembles whenever `𝔛` is an information ensemble. -/
theorem isInformationEnsemble_infoStep {n n_u n_v : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin n_u) ℝ)
    (C : Matrix (Fin n_v) (Fin n) ℝ)
    (𝕎 : Compacts (StateSpace n)) (𝕍 : Compacts (StateSpace n_v))
    {𝔛 : Set (Compacts (StateSpace n))} (h𝔛 : IsInformationEnsemble 𝔛)
    (μ : PolicySpace n n_u) :
    IsInformationEnsemble (infoStep A B C 𝕎 𝕍 𝔛 μ) where
  bot_mem :=
    ⟨⊥, ⟨h𝔛.bot_mem, (sensorEnsemble C 𝕍).isEnsemble.bot_mem⟩, bot_le⟩
  inf_mem Xplus hXplus Y := by
    rcases hXplus with ⟨X, hX, hle⟩
    exact ⟨X, hX, inf_le_left.trans hle⟩

/-- Monotonicity of `infoStep` in the prior ensemble `𝔛`. -/
theorem infoStep_mono {n n_u n_v : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin n_u) ℝ)
    (C : Matrix (Fin n_v) (Fin n) ℝ)
    (𝕎 : Compacts (StateSpace n)) (𝕍 : Compacts (StateSpace n_v))
    {𝔛 𝔜 : Set (Compacts (StateSpace n))} (hXY : 𝔛 ⊆ 𝔜) (μ : PolicySpace n n_u) :
    infoStep A B C 𝕎 𝕍 𝔛 μ ⊆ infoStep A B C 𝕎 𝕍 𝔜 μ := by
  rintro Xplus ⟨X, ⟨hX1, hX2⟩, hle⟩
  exact ⟨X, ⟨hXY hX1, hX2⟩, hle⟩

/-- **Proposition 5** (`paper.tex` lines 576--587): for any information ensemble `𝔛`, the closure
`closure (infoStep A B C 𝕎 𝕍 𝔛 μ)` is an information ensemble. -/
theorem isInformationEnsemble_closedInfoStep {n n_u n_v : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin n_u) ℝ)
    (C : Matrix (Fin n_v) (Fin n) ℝ)
    (𝕎 : Compacts (StateSpace n)) (𝕍 : Compacts (StateSpace n_v))
    {𝔛 : Set (Compacts (StateSpace n))} (h𝔛 : IsInformationEnsemble 𝔛)
    (μ : PolicySpace n n_u) :
    IsInformationEnsemble (closure (infoStep A B C 𝕎 𝕍 𝔛 μ)) :=
  (isInformationEnsemble_infoStep A B C 𝕎 𝕍 h𝔛 μ).closure

/-- The closed information operator `\overline{F}(𝔛, μ) := cl(F(𝔛, μ))` packaged as a
`ClosedEnsemble (StateSpace n)` (Proposition 5, line 579). -/
noncomputable def closedInfoStep {n n_u n_v : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin n_u) ℝ)
    (C : Matrix (Fin n_v) (Fin n) ℝ)
    (𝕎 : Compacts (StateSpace n)) (𝕍 : Compacts (StateSpace n_v))
    (𝔛 : ClosedEnsemble (StateSpace n)) (μ : PolicySpace n n_u) :
    ClosedEnsemble (StateSpace n) where
  carrier :=
    { carrier := closure (infoStep A B C 𝕎 𝕍 (𝔛 : Set (Compacts (StateSpace n))) μ)
      isClosed' := isClosed_closure }
  isEnsemble := isInformationEnsemble_closedInfoStep A B C 𝕎 𝕍 𝔛.isEnsemble μ

/-- Underlying set characterization of `closedInfoStep`. -/
theorem coe_closedInfoStep {n n_u n_v : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin n_u) ℝ)
    (C : Matrix (Fin n_v) (Fin n) ℝ)
    (𝕎 : Compacts (StateSpace n)) (𝕍 : Compacts (StateSpace n_v))
    (𝔛 : ClosedEnsemble (StateSpace n)) (μ : PolicySpace n n_u) :
    (closedInfoStep A B C 𝕎 𝕍 𝔛 μ : Set (Compacts (StateSpace n))) =
      closure (infoStep A B C 𝕎 𝕍 (𝔛 : Set (Compacts (StateSpace n))) μ) := by
  unfold closedInfoStep
  rfl

/-- Membership characterization for `closedInfoStep`. -/
@[simp, grind =]
theorem mem_closedInfoStep_iff {n n_u n_v : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin n_u) ℝ}
    {C : Matrix (Fin n_v) (Fin n) ℝ}
    {𝕎 : Compacts (StateSpace n)} {𝕍 : Compacts (StateSpace n_v)}
    {𝔛 : ClosedEnsemble (StateSpace n)} {μ : PolicySpace n n_u}
    {Xplus : Compacts (StateSpace n)} :
    Xplus ∈ closedInfoStep A B C 𝕎 𝕍 𝔛 μ ↔
      Xplus ∈ closure (infoStep A B C 𝕎 𝕍 (𝔛 : Set (Compacts (StateSpace n))) μ) := by
  rw [← SetLike.mem_coe, coe_closedInfoStep]

/-- When `𝔛 : CompactEnsemble (StateSpace n)` and `μ` is admissible for `𝕌`,
`closure (infoStep A B C 𝕎 𝕍 (𝔛 : Set _) μ)` is compact in `Compacts (StateSpace n)`. -/
theorem isCompact_closedInfoStep {n n_u n_v : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin n_u) ℝ)
    (C : Matrix (Fin n_v) (Fin n) ℝ)
    {𝕌 : Compacts (StateSpace n_u)} (𝕎 : Compacts (StateSpace n))
    (𝕍 : Compacts (StateSpace n_v))
    (𝔛 : CompactEnsemble (StateSpace n)) {μ : PolicySpace n n_u}
    (hμ : IsAdmissiblePolicy 𝕌 μ) :
    IsCompact (closure (infoStep A B C 𝕎 𝕍 (𝔛 : Set (Compacts (StateSpace n))) μ)) := by
  let K_bnd : Compacts (StateSpace n) :=
    compactAdd (compactAffineMap (matLin A) 0 (ensembleUnion 𝔛))
      (compactAdd (𝕌.map (matLin B) (matLin B).continuous) 𝕎)
  have hupper : Compacts.vietorisUpper (K_bnd : Set (StateSpace n)) =
      {X : Compacts (StateSpace n) | (X : Set (StateSpace n)) ⊆ (K_bnd : Set (StateSpace n))} :=
    rfl
  have hcomp_upper : IsCompact (Compacts.vietorisUpper (K_bnd : Set (StateSpace n))) :=
    Compacts.isCompact_vietorisUpper K_bnd.isCompact
  have hsub : infoStep A B C 𝕎 𝕍 (𝔛 : Set (Compacts (StateSpace n))) μ ⊆
      Compacts.vietorisUpper (K_bnd : Set (StateSpace n)) := by
    rintro Xplus ⟨X, ⟨hX𝔛, _⟩, hle⟩
    rw [hupper]
    intro y hy
    have hy' : y ∈ (compactAdd (compactAffineMap (matLin A) (matLin B (μ X)) X) 𝕎 :
        Set (StateSpace n)) := hle hy
    rw [coe_compactAdd, Set.mem_add] at hy'
    rcases hy' with ⟨z, hz, w, hw, rfl⟩
    rw [coe_compactAffineMap] at hz
    rcases hz with ⟨x, hxX, rfl⟩
    have hxU : x ∈ (ensembleUnion 𝔛 : Set (StateSpace n)) :=
      mem_ensembleUnion_iff.mpr ⟨X, hX𝔛, hxX⟩
    have hAx : matLin A x ∈ (compactAffineMap (matLin A) 0 (ensembleUnion 𝔛) :
        Set (StateSpace n)) := by
      rw [coe_compactAffineMap]
      exact ⟨x, hxU, add_zero (matLin A x)⟩
    have hBu : matLin B (μ X) ∈ (𝕌.map (matLin B) (matLin B).continuous :
        Set (StateSpace n)) := by
      rw [Compacts.coe_map]
      exact ⟨μ X, hμ X, rfl⟩
    have hBuw : matLin B (μ X) + w ∈
        (compactAdd (𝕌.map (matLin B) (matLin B).continuous) 𝕎 : Set (StateSpace n)) := by
      rw [coe_compactAdd]
      exact Set.add_mem_add hBu hw
    change matLin A x + matLin B (μ X) + w ∈ (K_bnd : Set (StateSpace n))
    rw [add_assoc]
    change matLin A x + (matLin B (μ X) + w) ∈
      (compactAffineMap (matLin A) 0 (ensembleUnion 𝔛) : Set (StateSpace n)) +
        (compactAdd (𝕌.map (matLin B) (matLin B).continuous) 𝕎 : Set (StateSpace n))
    exact Set.add_mem_add hAx hBuw
  exact hcomp_upper.of_isClosed_subset isClosed_closure
    (hcomp_upper.isClosed.closure_subset_iff.mpr hsub)

/-- Compact-ensemble packaging of `\overline{F}(𝔛, μ)` for compact `𝔛` and admissible `μ`. -/
noncomputable def closedInfoStepCompact {n n_u n_v : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin n_u) ℝ)
    (C : Matrix (Fin n_v) (Fin n) ℝ)
    {𝕌 : Compacts (StateSpace n_u)} (𝕎 : Compacts (StateSpace n))
    (𝕍 : Compacts (StateSpace n_v))
    (𝔛 : CompactEnsemble (StateSpace n)) {μ : PolicySpace n n_u}
    (hμ : IsAdmissiblePolicy 𝕌 μ) :
    CompactEnsemble (StateSpace n) where
  carrier :=
    { carrier := closure (infoStep A B C 𝕎 𝕍 (𝔛 : Set (Compacts (StateSpace n))) μ)
      isCompact' := isCompact_closedInfoStep A B C 𝕎 𝕍 𝔛 hμ }
  isEnsemble := isInformationEnsemble_closedInfoStep A B C 𝕎 𝕍 𝔛.isEnsemble μ

/-- Underlying set characterization of `closedInfoStepCompact`. -/
theorem coe_closedInfoStepCompact {n n_u n_v : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin n_u) ℝ)
    (C : Matrix (Fin n_v) (Fin n) ℝ)
    {𝕌 : Compacts (StateSpace n_u)} (𝕎 : Compacts (StateSpace n))
    (𝕍 : Compacts (StateSpace n_v))
    (𝔛 : CompactEnsemble (StateSpace n)) {μ : PolicySpace n n_u}
    (hμ : IsAdmissiblePolicy 𝕌 μ) :
    (closedInfoStepCompact A B C 𝕎 𝕍 𝔛 hμ : Set (Compacts (StateSpace n))) =
      closure (infoStep A B C 𝕎 𝕍 (𝔛 : Set (Compacts (StateSpace n))) μ) := by
  unfold closedInfoStepCompact
  rfl

/-- Membership characterization for `closedInfoStepCompact`. -/
@[simp, grind =]
theorem mem_closedInfoStepCompact_iff {n n_u n_v : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin n_u) ℝ}
    {C : Matrix (Fin n_v) (Fin n) ℝ}
    {𝕌 : Compacts (StateSpace n_u)} {𝕎 : Compacts (StateSpace n)}
    {𝕍 : Compacts (StateSpace n_v)}
    {𝔛 : CompactEnsemble (StateSpace n)} {μ : PolicySpace n n_u}
    {hμ : IsAdmissiblePolicy 𝕌 μ} {Xplus : Compacts (StateSpace n)} :
    Xplus ∈ closedInfoStepCompact A B C 𝕎 𝕍 𝔛 hμ ↔
      Xplus ∈ closure (infoStep A B C 𝕎 𝕍 (𝔛 : Set (Compacts (StateSpace n))) μ) := by
  rw [← SetLike.mem_coe, coe_closedInfoStepCompact]

end InformationOperators

/-! ### Section 4.2: Control invariant ensembles and information tubes (Definitions 4--6) -/

section TubesAndInvariance

/-- **Definition 4** (`paper.tex` lines 595--600): an information ensemble `𝔛_s` is control
invariant for `(A, B, C, 𝕌, 𝕎, 𝕍)` if there exists an admissible policy `μ_s` with
`F(𝔛_s, μ_s) ⊆ 𝔛_s`. -/
def IsControlInvariant {n n_u n_v : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin n_u) ℝ)
    (C : Matrix (Fin n_v) (Fin n) ℝ)
    (𝕌 : Compacts (StateSpace n_u)) (𝕎 : Compacts (StateSpace n))
    (𝕍 : Compacts (StateSpace n_v))
    (𝔛_s : Set (Compacts (StateSpace n))) : Prop :=
  IsInformationEnsemble 𝔛_s ∧
    ∃ μ_s : PolicySpace n n_u, IsAdmissiblePolicy 𝕌 μ_s ∧
      infoStep A B C 𝕎 𝕍 𝔛_s μ_s ⊆ 𝔛_s

/-- Characterization of `IsControlInvariant`. -/
theorem isControlInvariant_iff {n n_u n_v : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin n_u) ℝ}
    {C : Matrix (Fin n_v) (Fin n) ℝ}
    {𝕌 : Compacts (StateSpace n_u)} {𝕎 : Compacts (StateSpace n)}
    {𝕍 : Compacts (StateSpace n_v)} {𝔛_s : Set (Compacts (StateSpace n))} :
    IsControlInvariant A B C 𝕌 𝕎 𝕍 𝔛_s ↔
      IsInformationEnsemble 𝔛_s ∧
        ∃ μ_s : PolicySpace n n_u, IsAdmissiblePolicy 𝕌 μ_s ∧
          infoStep A B C 𝕎 𝕍 𝔛_s μ_s ⊆ 𝔛_s :=
  Iff.rfl

/-- Bridge to `Dynamics.IsRobustControlInvariantSet`: for any control invariant compact ensemble
`𝔛_s` and nonempty sensor noise `𝕍`, the extrinsic union `ensembleUnion 𝔛_s` is robustly
control invariant in state space. -/
theorem isRobustControlInvariantSet_ensembleUnion_of_isControlInvariant {n n_u n_v : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin n_u) ℝ}
    {C : Matrix (Fin n_v) (Fin n) ℝ}
    {𝕌 : Compacts (StateSpace n_u)} {𝕎 : Compacts (StateSpace n)}
    {𝕍 : Compacts (StateSpace n_v)} (hV : (𝕍 : Set (StateSpace n_v)).Nonempty)
    {𝔛_s : CompactEnsemble (StateSpace n)}
    (hinv : IsControlInvariant A B C 𝕌 𝕎 𝕍 (𝔛_s : Set (Compacts (StateSpace n)))) :
    Dynamics.IsRobustControlInvariantSet
      (fun x u w ↦ matLin A x + matLin B u + w)
      Set.univ (𝕌 : Set (StateSpace n_u)) (𝕎 : Set (StateSpace n))
      (ensembleUnion 𝔛_s : Set (StateSpace n)) := by
  rcases hinv with ⟨hEns, μ_s, hμ_adm, hsub⟩
  refine ⟨Set.subset_univ _, fun x hx ↦ ?_⟩
  obtain ⟨X, hX𝔛, hxX⟩ := mem_ensembleUnion_iff.mp hx
  have hsing_X : ({x} : Compacts (StateSpace n)) ∈
      (𝔛_s : Set (Compacts (StateSpace n))) := by
    have hinf : X ⊓ ({x} : Compacts (StateSpace n)) = {x} :=
      inf_of_le_right (singleton_subset_iff.mpr hxX)
    rw [← hinf]
    exact hEns.inf_mem X hX𝔛 {x}
  have hsing_V : ({x} : Compacts (StateSpace n)) ∈ sensorEnsemble C 𝕍 :=
    singleton_mem_sensorEnsemble C hV x
  refine ⟨μ_s {x}, hμ_adm {x}, fun w hw ↦ ?_⟩
  let xplus : StateSpace n := matLin A x + matLin B (μ_s {x}) + w
  have hxplus_mem : ({xplus} : Compacts (StateSpace n)) ∈
      infoStep A B C 𝕎 𝕍 (𝔛_s : Set (Compacts (StateSpace n))) μ_s := by
    refine ⟨{x}, ⟨hsing_X, hsing_V⟩, fun z hz ↦ ?_⟩
    have hzx : z = xplus := hz
    rw [hzx]
    change xplus ∈ (compactAdd (compactAffineMap (matLin A) (matLin B (μ_s {x})) {x}) 𝕎 :
      Set (StateSpace n))
    rw [coe_compactAdd, coe_compactAffineMap]
    refine Set.add_mem_add ?_ hw
    exact ⟨x, mem_singleton x, rfl⟩
  exact mem_ensembleUnion_iff.mpr ⟨{xplus}, hsub hxplus_mem, mem_singleton xplus⟩

/-- Bridge to `Dynamics.IsControlInvariantSet`: when `𝕍` is nonempty and `0 ∈ 𝕎`,
`ensembleUnion 𝔛_s` is nominally control invariant. -/
theorem isControlInvariantSet_ensembleUnion_of_isControlInvariant {n n_u n_v : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin n_u) ℝ}
    {C : Matrix (Fin n_v) (Fin n) ℝ}
    {𝕌 : Compacts (StateSpace n_u)} {𝕎 : Compacts (StateSpace n)}
    {𝕍 : Compacts (StateSpace n_v)} (hV : (𝕍 : Set (StateSpace n_v)).Nonempty)
    (hW0 : (0 : StateSpace n) ∈ (𝕎 : Set (StateSpace n)))
    {𝔛_s : CompactEnsemble (StateSpace n)}
    (hinv : IsControlInvariant A B C 𝕌 𝕎 𝕍 (𝔛_s : Set (Compacts (StateSpace n)))) :
    Dynamics.IsControlInvariantSet
      (fun x u ↦ matLin A x + matLin B u)
      Set.univ (𝕌 : Set (StateSpace n_u))
      (ensembleUnion 𝔛_s : Set (StateSpace n)) := by
  have hrob := (isRobustControlInvariantSet_ensembleUnion_of_isControlInvariant hV
    hinv).mono_disturbance (Set.singleton_subset_iff.mpr hW0)
  rw [Dynamics.isRobustControlInvariantSet_singleton_zero_iff] at hrob
  simpa only [add_zero] using hrob

/-- **Definition 5** (`paper.tex` lines 604--609): a sequence `𝔛` of information ensembles is an
information tube if there exists a sequence of admissible policies `μ_k` with
`F(𝔛_k, μ_k) ⊆ 𝔛_{k+1}` for all `k`. -/
def IsInformationTube {n n_u n_v : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin n_u) ℝ)
    (C : Matrix (Fin n_v) (Fin n) ℝ)
    (𝕌 : Compacts (StateSpace n_u)) (𝕎 : Compacts (StateSpace n))
    (𝕍 : Compacts (StateSpace n_v))
    (𝔛 : ℕ → Set (Compacts (StateSpace n))) : Prop :=
  (∀ k : ℕ, IsInformationEnsemble (𝔛 k)) ∧
    ∃ μ : ℕ → PolicySpace n n_u, ∀ k : ℕ,
      IsAdmissiblePolicy 𝕌 (μ k) ∧ infoStep A B C 𝕎 𝕍 (𝔛 k) (μ k) ⊆ 𝔛 (k + 1)

/-- Characterization of `IsInformationTube`. -/
theorem isInformationTube_iff {n n_u n_v : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin n_u) ℝ}
    {C : Matrix (Fin n_v) (Fin n) ℝ}
    {𝕌 : Compacts (StateSpace n_u)} {𝕎 : Compacts (StateSpace n)}
    {𝕍 : Compacts (StateSpace n_v)} {𝔛 : ℕ → Set (Compacts (StateSpace n))} :
    IsInformationTube A B C 𝕌 𝕎 𝕍 𝔛 ↔
      (∀ k : ℕ, IsInformationEnsemble (𝔛 k)) ∧
        ∃ μ : ℕ → PolicySpace n n_u, ∀ k : ℕ,
          IsAdmissiblePolicy 𝕌 (μ k) ∧ infoStep A B C 𝕎 𝕍 (𝔛 k) (μ k) ⊆ 𝔛 (k + 1) :=
  Iff.rfl

/-- **Definition 6** (`paper.tex` lines 613--619): a sequence `𝔛` of information ensembles is a
tight information tube if there exists a sequence of admissible policies `μ_k` such that
`𝔛_{k+1} = \overline{F}(𝔛_k, μ_k)` for all `k`. -/
def IsTightTube {n n_u n_v : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin n_u) ℝ)
    (C : Matrix (Fin n_v) (Fin n) ℝ)
    (𝕌 : Compacts (StateSpace n_u)) (𝕎 : Compacts (StateSpace n))
    (𝕍 : Compacts (StateSpace n_v))
    (𝔛 : ℕ → Set (Compacts (StateSpace n))) : Prop :=
  (∀ k : ℕ, IsInformationEnsemble (𝔛 k)) ∧
    ∃ μ : ℕ → PolicySpace n n_u, ∀ k : ℕ,
      IsAdmissiblePolicy 𝕌 (μ k) ∧ 𝔛 (k + 1) = closure (infoStep A B C 𝕎 𝕍 (𝔛 k) (μ k))

/-- Characterization of `IsTightTube`. -/
theorem isTightTube_iff {n n_u n_v : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin n_u) ℝ}
    {C : Matrix (Fin n_v) (Fin n) ℝ}
    {𝕌 : Compacts (StateSpace n_u)} {𝕎 : Compacts (StateSpace n)}
    {𝕍 : Compacts (StateSpace n_v)} {𝔛 : ℕ → Set (Compacts (StateSpace n))} :
    IsTightTube A B C 𝕌 𝕎 𝕍 𝔛 ↔
      (∀ k : ℕ, IsInformationEnsemble (𝔛 k)) ∧
        ∃ μ : ℕ → PolicySpace n n_u, ∀ k : ℕ,
          IsAdmissiblePolicy 𝕌 (μ k) ∧ 𝔛 (k + 1) = closure (infoStep A B C 𝕎 𝕍 (𝔛 k) (μ k)) :=
  Iff.rfl

/-- Every tight information tube is an information tube. -/
theorem IsTightTube.isInformationTube {n n_u n_v : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin n_u) ℝ}
    {C : Matrix (Fin n_v) (Fin n) ℝ}
    {𝕌 : Compacts (StateSpace n_u)} {𝕎 : Compacts (StateSpace n)}
    {𝕍 : Compacts (StateSpace n_v)} {𝔛 : ℕ → Set (Compacts (StateSpace n))}
    (h : IsTightTube A B C 𝕌 𝕎 𝕍 𝔛) :
    IsInformationTube A B C 𝕌 𝕎 𝕍 𝔛 := by
  rcases h with ⟨hEns, μ, hμ⟩
  refine ⟨hEns, μ, fun k ↦ ⟨(hμ k).1, ?_⟩⟩
  rw [(hμ k).2]
  exact subset_closure

end TubesAndInvariance

/-! ### Section 4.3: Intrinsic Separation Principle (Theorem 1) -/

section IntrinsicSeparation

private theorem compactTranslate_compactAdd_compactAffineMap {n n_u : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin n_u) ℝ)
    (𝕎 : Compacts (StateSpace n)) (X : Compacts (StateSpace n))
    (a : StateSpace n) (u v : StateSpace n_u) :
    compactTranslate (compactAdd (compactAffineMap (matLin A) (matLin B u) X) 𝕎)
        (matLin A a + matLin B (v - u)) =
      compactAdd (compactAffineMap (matLin A) (matLin B v) (compactTranslate X a)) 𝕎 := by
  ext z
  change z ∈ compactTranslate (compactAdd (compactAffineMap (matLin A) (matLin B u) X) 𝕎)
      (matLin A a + matLin B (v - u)) ↔
    z ∈ (compactAdd (compactAffineMap (matLin A) (matLin B v) (compactTranslate X a)) 𝕎 :
      Set (StateSpace n))
  rw [mem_compactTranslate_iff]
  change z - (matLin A a + matLin B (v - u)) ∈
      (compactAdd (compactAffineMap (matLin A) (matLin B u) X) 𝕎 : Set (StateSpace n)) ↔
    z ∈ (compactAdd (compactAffineMap (matLin A) (matLin B v) (compactTranslate X a)) 𝕎 :
      Set (StateSpace n))
  simp only [coe_compactAdd, Set.mem_add, coe_compactAffineMap, coe_compactTranslate]
  constructor
  · rintro ⟨_, ⟨x, hxX, rfl⟩, w, hw, hzw⟩
    dsimp only at hzw
    refine ⟨matLin A (x + a) + matLin B v, ⟨x + a, ⟨x, hxX, rfl⟩, rfl⟩, w, hw, ?_⟩
    have hlinA : matLin A (x + a) = matLin A x + matLin A a := map_add (matLin A) x a
    have hlinB : matLin B (v - u) = matLin B v - matLin B u := map_sub (matLin B) v u
    have hzeq := eq_add_of_sub_eq hzw.symm
    rw [hzeq, hlinA, hlinB]
    abel
  · rintro ⟨_, ⟨_, ⟨x, hxX, rfl⟩, rfl⟩, w, hw, rfl⟩
    refine ⟨matLin A x + matLin B u, ⟨x, hxX, rfl⟩, w, hw, ?_⟩
    dsimp only
    have hlinA : matLin A (x + a) = matLin A x + matLin A a := map_add (matLin A) x a
    have hlinB : matLin B (v - u) = matLin B v - matLin B u := map_sub (matLin B) v u
    rw [hlinA, hlinB]
    abel

private theorem infoStep_translate_subset {n n_u n_v : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin n_u) ℝ)
    (C : Matrix (Fin n_v) (Fin n) ℝ)
    (𝕎 : Compacts (StateSpace n)) (𝕍 : Compacts (StateSpace n_v))
    {𝔛 𝔜 : Set (Compacts (StateSpace n))}
    (hXY : ∀ X ∈ 𝔛, ∃ a : StateSpace n, compactTranslate X a ∈ 𝔜)
    (μ ν : PolicySpace n n_u)
    {Xplus : Compacts (StateSpace n)} (hXplus : Xplus ∈ infoStep A B C 𝕎 𝕍 𝔛 μ) :
    ∃ b : StateSpace n, compactTranslate Xplus b ∈ infoStep A B C 𝕎 𝕍 𝔜 ν := by
  rcases hXplus with ⟨X, ⟨hX𝔛, hX𝕍⟩, hle⟩
  obtain ⟨a, ha𝔜⟩ := hXY X hX𝔛
  have ha𝕍 : compactTranslate X a ∈ (sensorEnsemble C 𝕍 : Set (Compacts (StateSpace n))) :=
    sensorEnsemble_translate hX𝕍 a
  let b : StateSpace n := matLin A a + matLin B (ν (compactTranslate X a) - μ X)
  refine ⟨b, compactTranslate X a, ⟨ha𝔜, ha𝕍⟩, ?_⟩
  calc
    compactTranslate Xplus b
        ≤ compactTranslate (compactAdd (compactAffineMap (matLin A) (matLin B (μ X)) X) 𝕎) b :=
      compactTranslate_mono hle b
    _ = compactAdd (compactAffineMap (matLin A) (matLin B (ν (compactTranslate X a)))
          (compactTranslate X a)) 𝕎 :=
      compactTranslate_compactAdd_compactAffineMap A B 𝕎 X a (μ X) (ν (compactTranslate X a))

/-- Policy-independent intrinsic equivalence of one-step information operators (`paper.tex`
lines 646--658): if `𝔛 ∼ 𝔜`, then `F(𝔛, μ) ∼ F(𝔜, ν)` for arbitrary policies `μ, ν`. -/
theorem isIntrinsicallyEquiv_infoStep {n n_u n_v : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin n_u) ℝ)
    (C : Matrix (Fin n_v) (Fin n) ℝ)
    (𝕎 : Compacts (StateSpace n)) (𝕍 : Compacts (StateSpace n_v))
    {𝔛 𝔜 : Set (Compacts (StateSpace n))} (hXY : IsIntrinsicallyEquiv 𝔛 𝔜)
    (μ ν : PolicySpace n n_u) :
    IsIntrinsicallyEquiv (infoStep A B C 𝕎 𝕍 𝔛 μ) (infoStep A B C 𝕎 𝕍 𝔜 ν) := by
  rw [isIntrinsicallyEquiv_iff] at hXY ⊢
  exact ⟨fun _ hX ↦ infoStep_translate_subset A B C 𝕎 𝕍 hXY.1 μ ν hX,
    fun _ hY ↦ infoStep_translate_subset A B C 𝕎 𝕍 hXY.2 ν μ hY⟩

/-- **Theorem 1: Intrinsic Separation Principle** (`\label{thm::1}`, lines 629--660): if `𝔛, 𝔜`
are tight information tubes of compact ensembles with intrinsically equivalent initial ensembles
`𝔛_0 ∼ 𝔜_0`, then `𝔛_k ∼ 𝔜_k` for all `k : ℕ`. -/
theorem intrinsic_separation {n n_u n_v : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin n_u) ℝ}
    {C : Matrix (Fin n_v) (Fin n) ℝ}
    {𝕌 : Compacts (StateSpace n_u)} {𝕎 : Compacts (StateSpace n)}
    {𝕍 : Compacts (StateSpace n_v)}
    {𝔛 𝔜 : ℕ → CompactEnsemble (StateSpace n)}
    (h𝔛 : IsTightTube A B C 𝕌 𝕎 𝕍 (fun k ↦ (𝔛 k : Set (Compacts (StateSpace n)))))
    (h𝔜 : IsTightTube A B C 𝕌 𝕎 𝕍 (fun k ↦ (𝔜 k : Set (Compacts (StateSpace n)))))
    (h0 : IsIntrinsicallyEquiv (𝔛 0 : Set (Compacts (StateSpace n)))
      (𝔜 0 : Set (Compacts (StateSpace n)))) :
    ∀ k : ℕ, IsIntrinsicallyEquiv (𝔛 k : Set (Compacts (StateSpace n)))
      (𝔜 k : Set (Compacts (StateSpace n))) := by
  rcases h𝔛 with ⟨_, μ, hμ⟩
  rcases h𝔜 with ⟨_, ν, hν⟩
  intro k
  induction k with
  | zero => exact h0
  | succ k ih =>
    have hstep := isIntrinsicallyEquiv_infoStep A B C 𝕎 𝕍 ih (μ k) (ν k)
    have hXk : (𝔛 (k + 1) : Set (Compacts (StateSpace n))) =
        closure (infoStep A B C 𝕎 𝕍 (𝔛 k : Set (Compacts (StateSpace n))) (μ k)) := (hμ k).2
    have hYk : (𝔜 (k + 1) : Set (Compacts (StateSpace n))) =
        closure (infoStep A B C 𝕎 𝕍 (𝔜 k : Set (Compacts (StateSpace n))) (ν k)) := (hν k).2
    have hXc : IsCompact (closure (infoStep A B C 𝕎 𝕍
        (𝔛 k : Set (Compacts (StateSpace n))) (μ k))) := by
      rw [← hXk]
      exact (𝔛 (k + 1)).carrier.isCompact
    have hYc : IsCompact (closure (infoStep A B C 𝕎 𝕍
        (𝔜 k : Set (Compacts (StateSpace n))) (ν k))) := by
      rw [← hYk]
      exact (𝔜 (k + 1)).carrier.isCompact
    rw [hXk, hYk]
    exact IsIntrinsicallyEquiv.closure_of_isCompact hXc hYc
      (isInformationEnsemble_infoStep A B C 𝕎 𝕍 (𝔛 k).isEnsemble (μ k))
      (isInformationEnsemble_infoStep A B C 𝕎 𝕍 (𝔜 k).isEnsemble (ν k)) hstep

/-- **Intrinsic separation corollary** (`paper.tex` lines 663--667): every intrinsic information
measure takes identical values along any two tight information tubes with intrinsically equivalent
initial ensembles, regardless of the control policies generating them. -/
theorem intrinsicMeasure_eq_of_isTightTube {n n_u n_v : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin n_u) ℝ}
    {C : Matrix (Fin n_v) (Fin n) ℝ}
    {𝕌 : Compacts (StateSpace n_u)} {𝕎 : Compacts (StateSpace n)}
    {𝕍 : Compacts (StateSpace n_v)}
    {𝔛 𝔜 : ℕ → CompactEnsemble (StateSpace n)}
    (h𝔛 : IsTightTube A B C 𝕌 𝕎 𝕍 (fun k ↦ (𝔛 k : Set (Compacts (StateSpace n)))))
    (h𝔜 : IsTightTube A B C 𝕌 𝕎 𝕍 (fun k ↦ (𝔜 k : Set (Compacts (StateSpace n)))))
    (h0 : IsIntrinsicallyEquiv (𝔛 0 : Set (Compacts (StateSpace n)))
      (𝔜 0 : Set (Compacts (StateSpace n))))
    {f : CompactEnsemble (StateSpace n) → ℝ} (hf : IsIntrinsicMeasure f) :
    ∀ k : ℕ, f (𝔛 k) = f (𝔜 k) :=
  fun k ↦ (isIntrinsicMeasure_iff_invariant.mp hf) (𝔛 k) (𝔜 k)
    (intrinsic_separation h𝔛 h𝔜 h0 k)

end IntrinsicSeparation

/-! ### Section 4.4: Control invariance, Lemma 2 counterexample, and observability repair -/

section ControlInvarianceSection

/-- The trivial empty ensemble `botEnsemble n` is always compact and control invariant whenever
`𝕌` is nonempty. -/
theorem exists_trivial_bot_controlInvariant {n n_u n_v : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin n_u) ℝ)
    (C : Matrix (Fin n_v) (Fin n) ℝ)
    {𝕌 : Compacts (StateSpace n_u)} (hU : (𝕌 : Set (StateSpace n_u)).Nonempty)
    (𝕎 : Compacts (StateSpace n)) (𝕍 : Compacts (StateSpace n_v)) :
    IsControlInvariant A B C 𝕌 𝕎 𝕍 (botEnsemble n : Set (Compacts (StateSpace n))) := by
  refine ⟨(botEnsemble n).isEnsemble, ?_⟩
  obtain ⟨u₀, hu₀⟩ := hU
  refine ⟨fun _ ↦ u₀, isAdmissiblePolicy_const hu₀, ?_⟩
  rintro Xplus ⟨X, ⟨hX, _⟩, hle⟩
  change X ∈ botEnsemble n at hX
  rw [mem_botEnsemble_iff] at hX
  subst hX
  change Xplus ∈ botEnsemble n
  rw [mem_botEnsemble_iff, ← le_bot_iff]
  refine hle.trans (le_of_eq ?_)
  ext z
  simp [coe_compactAdd, coe_compactAffineMap]

/-- Compact closed ball `Metric.closedBall (0 : StateSpace n) r` packaged as a `Compacts`. -/
noncomputable def closedBallCompact {n : ℕ} (r : ℝ) : Compacts (StateSpace n) :=
  ⟨Metric.closedBall 0 r, isCompact_closedBall 0 r⟩

/-- Underlying set characterization of `closedBallCompact`. -/
@[simp, grind =]
theorem coe_closedBallCompact {n : ℕ} (r : ℝ) :
    (closedBallCompact (n := n) r : Set (StateSpace n)) = Metric.closedBall 0 r := by
  unfold closedBallCompact
  rfl

/-- Membership in `closedBallCompact (n := 1) r` in terms of the single coordinate `x 0`. -/
theorem mem_closedBallCompact_one_iff {r : ℝ} {x : StateSpace 1} :
    x ∈ closedBallCompact (n := 1) r ↔ -r ≤ x 0 ∧ x 0 ≤ r := by
  change x ∈ Metric.closedBall (0 : StateSpace 1) r ↔ _
  rw [Metric.mem_closedBall, dist_zero_right]
  have hnorm : ‖x‖ = |x 0| := by
    have hsq : ‖x‖ ^ 2 = |x 0| ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
      simp [Real.norm_eq_abs]
    nlinarith [norm_nonneg x, abs_nonneg (x 0)]
  rw [hnorm, abs_le]

/-- 1D system matrix `A = [[2]]` for the Section 4.4 counterexample. -/
def ex44A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 2

/-- 1D input matrix `B = [[1]]` for the Section 4.4 counterexample. -/
def ex44B : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1

/-- 1D output matrix `C = [[1]]` for the Section 4.4 counterexample. -/
def ex44C : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1

/-- Input constraint set `𝕌 = [-2, 2]` for the Section 4.4 counterexample. -/
noncomputable def ex44U : Compacts (StateSpace 1) := closedBallCompact 2

/-- Disturbance constraint set `𝕎 = [-1, 1]` for the Section 4.4 counterexample. -/
noncomputable def ex44W : Compacts (StateSpace 1) := closedBallCompact 1

/-- Measurement noise set `𝕍 = [-1, 1]` for the Section 4.4 counterexample. -/
noncomputable def ex44V : Compacts (StateSpace 1) := closedBallCompact 1

/-- Robustly control invariant state set `\overline{X} = [-1, 1]` for the Section 4.4
counterexample. -/
noncomputable def ex44XBar : Compacts (StateSpace 1) := closedBallCompact 1

private theorem matLin_ex44A (x : StateSpace 1) : matLin ex44A x 0 = 2 * x 0 := by
  rw [matLin_apply_coord]
  simp [ex44A, Matrix.mulVec, dotProduct]

private theorem matLin_ex44B (u : StateSpace 1) : matLin ex44B u 0 = u 0 := by
  rw [matLin_apply_coord]
  simp [ex44B, Matrix.mulVec, dotProduct]

private theorem matLin_ex44C (x : StateSpace 1) : matLin ex44C x 0 = x 0 := by
  rw [matLin_apply_coord]
  simp [ex44C, Matrix.mulVec, dotProduct]

/-- Verification of all four standing assumptions of Section 4.4 (`paper.tex` lines 676--683) on
the counterexample `(ex44A, ex44B, ex44C, ex44U, ex44W, ex44V, ex44XBar)`. -/
theorem ex44_standing_assumptions :
    (ex44V : Set (StateSpace 1)).Nonempty ∧
      (ex44W : Set (StateSpace 1)).Nonempty ∧
      (ex44U : Set (StateSpace 1)).Nonempty ∧
      Convex ℝ (ex44U : Set (StateSpace 1)) ∧
      Matrix.IsObservable ex44A ex44C ∧
      Dynamics.IsRobustControlInvariantSet
        (fun x u w ↦ matLin ex44A x + matLin ex44B u + w)
        Set.univ (ex44U : Set (StateSpace 1)) (ex44W : Set (StateSpace 1))
        (ex44XBar : Set (StateSpace 1)) := by
  refine ⟨⟨0, ?_⟩, ⟨0, ?_⟩, ⟨0, ?_⟩, ?_, ?_, ⟨Set.subset_univ _, fun x hx ↦ ?_⟩⟩
  · exact mem_closedBallCompact_one_iff.mpr (by simp)
  · exact mem_closedBallCompact_one_iff.mpr (by simp)
  · exact mem_closedBallCompact_one_iff.mpr (by simp)
  · change Convex ℝ (Metric.closedBall (0 : StateSpace 1) 2)
    exact convex_closedBall 0 2
  · rw [Matrix.isObservable_iff_forall_eq_zero]
    intro x hx
    have h0 := hx 0
    simp only [pow_zero, Matrix.mul_one] at h0
    ext i
    fin_cases i
    have h00 := congrFun h0 0
    simpa [ex44C, Matrix.mulVec, dotProduct] using h00
  · have hx' : -1 ≤ x 0 ∧ x 0 ≤ 1 := mem_closedBallCompact_one_iff.mp hx
    refine ⟨(-2 : ℝ) • x, mem_closedBallCompact_one_iff.mpr ?_, fun w hw ↦ ?_⟩
    · simp only [PiLp.smul_apply, smul_eq_mul]
      constructor <;> linarith [hx'.1, hx'.2]
    · have hw' : -1 ≤ w 0 ∧ w 0 ≤ 1 := mem_closedBallCompact_one_iff.mp hw
      refine mem_closedBallCompact_one_iff.mpr ?_
      change -1 ≤ matLin ex44A x 0 + matLin ex44B ((-2 : ℝ) • x) 0 + w 0 ∧
        matLin ex44A x 0 + matLin ex44B ((-2 : ℝ) • x) 0 + w 0 ≤ 1
      rw [matLin_ex44A, matLin_ex44B]
      simp only [PiLp.smul_apply, smul_eq_mul]
      constructor <;> linarith [hw'.1, hw'.2]

/-- **Counterexample to literal Lemma 2** (`\label{lem::InvariantSet}`, `paper.tex` lines
693--756): although `(ex44A, ex44B, ex44C, ex44U, ex44W, ex44V, ex44XBar)` satisfies all four
standing assumptions of Section 4.4, no nontrivial compact information ensemble (containing at
least one nonempty state set) is control invariant. -/
theorem not_exists_nontrivial_compact_controlInvariant :
    ¬ ∃ 𝔛_s : CompactEnsemble (StateSpace 1),
      (∃ X₀ ∈ (𝔛_s : Set (Compacts (StateSpace 1))), (X₀ : Set (StateSpace 1)).Nonempty) ∧
        IsControlInvariant ex44A ex44B ex44C ex44U ex44W ex44V
          (𝔛_s : Set (Compacts (StateSpace 1))) := by
  rintro ⟨𝔛_s, ⟨X₀, hX₀𝔛, x₀, hx₀X₀⟩, hEns, μ_s, hμ_adm, hFsub⟩
  have hS_comp : IsCompact (ensembleUnion 𝔛_s : Set (StateSpace 1)) :=
    (ensembleUnion 𝔛_s).isCompact
  have hS_ne : (ensembleUnion 𝔛_s : Set (StateSpace 1)).Nonempty :=
    ⟨x₀, mem_ensembleUnion_iff.mpr ⟨X₀, hX₀𝔛, hx₀X₀⟩⟩
  have hproj_cont : ContinuousOn (fun x : StateSpace 1 ↦ x 0)
      (ensembleUnion 𝔛_s : Set (StateSpace 1)) :=
    (EuclideanSpace.proj (0 : Fin 1)).continuous.continuousOn
  obtain ⟨xMax, hxMax_mem, hMax⟩ := hS_comp.exists_isMaxOn hS_ne hproj_cont
  obtain ⟨xMin, hxMin_mem, hMin⟩ := hS_comp.exists_isMinOn hS_ne hproj_cont
  have hsing_mem : ∀ x ∈ (ensembleUnion 𝔛_s : Set (StateSpace 1)),
      ({x} : Compacts (StateSpace 1)) ∈ (𝔛_s : Set (Compacts (StateSpace 1))) := by
    intro x hx
    obtain ⟨X, hX𝔛, hxX⟩ := mem_ensembleUnion_iff.mp hx
    have hinf : X ⊓ ({x} : Compacts (StateSpace 1)) = {x} :=
      inf_of_le_right (singleton_subset_iff.mpr hxX)
    rw [← hinf]
    exact hEns.inf_mem X hX𝔛 {x}
  have hV_ne : (ex44V : Set (StateSpace 1)).Nonempty :=
    ⟨0, mem_closedBallCompact_one_iff.mpr (by simp)⟩
  let wPlus : StateSpace 1 := EuclideanSpace.single 0 1
  let wMinus : StateSpace 1 := EuclideanSpace.single 0 (-1)
  have hwPlus : wPlus ∈ (ex44W : Set (StateSpace 1)) :=
    mem_closedBallCompact_one_iff.mpr (by simp [wPlus])
  have hwMinus : wMinus ∈ (ex44W : Set (StateSpace 1)) :=
    mem_closedBallCompact_one_iff.mpr (by simp [wMinus])
  have hxMax_le : xMax 0 ≤ 1 := by
    have hsing_step : ({matLin ex44A xMax + matLin ex44B (μ_s {xMax}) + wPlus} :
        Compacts (StateSpace 1)) ∈
        infoStep ex44A ex44B ex44C ex44W ex44V (𝔛_s : Set (Compacts (StateSpace 1))) μ_s := by
      refine ⟨{xMax}, ⟨hsing_mem xMax hxMax_mem,
        singleton_mem_sensorEnsemble ex44C hV_ne xMax⟩, fun z hz ↦ ?_⟩
      have hzx : z = matLin ex44A xMax + matLin ex44B (μ_s {xMax}) + wPlus := by
        simpa using hz
      rw [hzx]
      change matLin ex44A xMax + matLin ex44B (μ_s {xMax}) + wPlus ∈
        (compactAdd (compactAffineMap (matLin ex44A) (matLin ex44B (μ_s {xMax})) {xMax}) ex44W :
          Set (StateSpace 1))
      rw [coe_compactAdd, coe_compactAffineMap]
      exact Set.add_mem_add ⟨xMax, mem_singleton xMax, rfl⟩ hwPlus
    have hmem_S : matLin ex44A xMax + matLin ex44B (μ_s {xMax}) + wPlus ∈
        (ensembleUnion 𝔛_s : Set (StateSpace 1)) :=
      mem_ensembleUnion_iff.mpr ⟨_, hFsub hsing_step, mem_singleton _⟩
    have hle := hMax hmem_S
    have hu : -2 ≤ (μ_s {xMax}) 0 ∧ (μ_s {xMax}) 0 ≤ 2 :=
      mem_closedBallCompact_one_iff.mp (hμ_adm {xMax})
    change (matLin ex44A xMax + matLin ex44B (μ_s {xMax}) + wPlus) 0 ≤ xMax 0 at hle
    have hcoord : (matLin ex44A xMax + matLin ex44B (μ_s {xMax}) + wPlus) 0 =
        2 * xMax 0 + (μ_s {xMax}) 0 + 1 := by
      change matLin ex44A xMax 0 + matLin ex44B (μ_s {xMax}) 0 + wPlus 0 = _
      rw [matLin_ex44A, matLin_ex44B]
      simp [wPlus]
    linarith [hu.1, hu.2]
  have hxMin_ge : -1 ≤ xMin 0 := by
    have hsing_step : ({matLin ex44A xMin + matLin ex44B (μ_s {xMin}) + wMinus} :
        Compacts (StateSpace 1)) ∈
        infoStep ex44A ex44B ex44C ex44W ex44V (𝔛_s : Set (Compacts (StateSpace 1))) μ_s := by
      refine ⟨{xMin}, ⟨hsing_mem xMin hxMin_mem,
        singleton_mem_sensorEnsemble ex44C hV_ne xMin⟩, fun z hz ↦ ?_⟩
      have hzx : z = matLin ex44A xMin + matLin ex44B (μ_s {xMin}) + wMinus := hz
      rw [hzx]
      change matLin ex44A xMin + matLin ex44B (μ_s {xMin}) + wMinus ∈
        (compactAdd (compactAffineMap (matLin ex44A) (matLin ex44B (μ_s {xMin})) {xMin}) ex44W :
          Set (StateSpace 1))
      rw [coe_compactAdd, coe_compactAffineMap]
      exact Set.add_mem_add ⟨xMin, mem_singleton xMin, rfl⟩ hwMinus
    have hmem_S : matLin ex44A xMin + matLin ex44B (μ_s {xMin}) + wMinus ∈
        (ensembleUnion 𝔛_s : Set (StateSpace 1)) :=
      mem_ensembleUnion_iff.mpr ⟨_, hFsub hsing_step, mem_singleton _⟩
    have hle := hMin hmem_S
    have hu : -2 ≤ (μ_s {xMin}) 0 ∧ (μ_s {xMin}) 0 ≤ 2 :=
      mem_closedBallCompact_one_iff.mp (hμ_adm {xMin})
    change xMin 0 ≤ (matLin ex44A xMin + matLin ex44B (μ_s {xMin}) + wMinus) 0 at hle
    have hcoord : (matLin ex44A xMin + matLin ex44B (μ_s {xMin}) + wMinus) 0 =
        2 * xMin 0 + (μ_s {xMin}) 0 - 1 := by
      change matLin ex44A xMin 0 + matLin ex44B (μ_s {xMin}) 0 + wMinus 0 = _
      rw [matLin_ex44A, matLin_ex44B]
      simp [wMinus]
      ring
    linarith [hu.1, hu.2]
  have hS_range : ∀ x ∈ (ensembleUnion 𝔛_s : Set (StateSpace 1)), -1 ≤ x 0 ∧ x 0 ≤ 1 :=
    fun x hx ↦ ⟨hxMin_ge.trans (hMin hx), (hMax hx).trans hxMax_le⟩
  have hx₀S : x₀ ∈ (ensembleUnion 𝔛_s : Set (StateSpace 1)) :=
    mem_ensembleUnion_iff.mpr ⟨X₀, hX₀𝔛, hx₀X₀⟩
  let I₁ : Compacts (StateSpace 1) :=
    compactAdd (compactAffineMap (matLin ex44A) (matLin ex44B (μ_s {x₀})) {x₀}) ex44W
  have hI₁_𝔛 : I₁ ∈ (𝔛_s : Set (Compacts (StateSpace 1))) := by
    refine hFsub ⟨{x₀}, ⟨hsing_mem x₀ hx₀S, singleton_mem_sensorEnsemble ex44C hV_ne x₀⟩, le_rfl⟩
  let c : ℝ := 2 * x₀ 0 + (μ_s {x₀}) 0
  have hI₁_V : I₁ ∈ sensorEnsemble ex44C ex44V := by
    rw [mem_sensorEnsemble_iff]
    let η : StateSpace 1 := EuclideanSpace.single 0 c
    refine ⟨η, fun y hy ↦ ?_⟩
    rw [coe_compactAdd, coe_compactAffineMap] at hy
    rcases hy with ⟨_, ⟨z, hz, rfl⟩, w, hw, rfl⟩
    have hzx : z = x₀ := hz
    rw [hzx]
    have hw' : -1 ≤ w 0 ∧ w 0 ≤ 1 := mem_closedBallCompact_one_iff.mp hw
    refine mem_closedBallCompact_one_iff.mpr ?_
    have hsub : (η - matLin ex44C (matLin ex44A x₀ + matLin ex44B (μ_s {x₀}) + w)) 0 =
        -w 0 := by
      change η 0 - matLin ex44C (matLin ex44A x₀ + matLin ex44B (μ_s {x₀}) + w) 0 = -w 0
      rw [matLin_ex44C]
      change η 0 - (matLin ex44A x₀ 0 + matLin ex44B (μ_s {x₀}) 0 + w 0) = -w 0
      rw [matLin_ex44A, matLin_ex44B]
      have hη0 : η 0 = c := by simp [η]
      rw [hη0]
      dsimp only [c]
      ring
    rw [hsub]
    constructor <;> linarith [hw'.1, hw'.2]
  let I₂ : Compacts (StateSpace 1) :=
    compactAdd (compactAffineMap (matLin ex44A) (matLin ex44B (μ_s I₁)) I₁) ex44W
  have hI₂_𝔛 : I₂ ∈ (𝔛_s : Set (Compacts (StateSpace 1))) :=
    hFsub ⟨I₁, ⟨hI₁_𝔛, hI₁_V⟩, le_rfl⟩
  let yMin : StateSpace 1 := matLin ex44A x₀ + matLin ex44B (μ_s {x₀}) + wMinus
  let yMax : StateSpace 1 := matLin ex44A x₀ + matLin ex44B (μ_s {x₀}) + wPlus
  have hyMin_I₁ : yMin ∈ (I₁ : Set (StateSpace 1)) := by
    rw [coe_compactAdd, coe_compactAffineMap]
    exact Set.add_mem_add ⟨x₀, mem_singleton x₀, rfl⟩ hwMinus
  have hyMax_I₁ : yMax ∈ (I₁ : Set (StateSpace 1)) := by
    rw [coe_compactAdd, coe_compactAffineMap]
    exact Set.add_mem_add ⟨x₀, mem_singleton x₀, rfl⟩ hwPlus
  let zMin : StateSpace 1 := matLin ex44A yMin + matLin ex44B (μ_s I₁) + wMinus
  let zMax : StateSpace 1 := matLin ex44A yMax + matLin ex44B (μ_s I₁) + wPlus
  have hzMin_S : zMin ∈ (ensembleUnion 𝔛_s : Set (StateSpace 1)) := by
    refine mem_ensembleUnion_iff.mpr ⟨I₂, hI₂_𝔛, ?_⟩
    rw [coe_compactAdd, coe_compactAffineMap]
    exact Set.add_mem_add ⟨yMin, hyMin_I₁, rfl⟩ hwMinus
  have hzMax_S : zMax ∈ (ensembleUnion 𝔛_s : Set (StateSpace 1)) := by
    refine mem_ensembleUnion_iff.mpr ⟨I₂, hI₂_𝔛, ?_⟩
    rw [coe_compactAdd, coe_compactAffineMap]
    exact Set.add_mem_add ⟨yMax, hyMax_I₁, rfl⟩ hwPlus
  have hzMin_val : zMin 0 = 2 * c + (μ_s I₁) 0 - 3 := by
    change matLin ex44A yMin 0 + matLin ex44B (μ_s I₁) 0 + wMinus 0 = _
    rw [matLin_ex44A, matLin_ex44B]
    have hyMin0 : yMin 0 = c - 1 := by
      change matLin ex44A x₀ 0 + matLin ex44B (μ_s {x₀}) 0 + wMinus 0 = _
      rw [matLin_ex44A, matLin_ex44B]
      simp [wMinus, c]
      ring
    rw [hyMin0]
    simp [wMinus]
    ring
  have hzMax_val : zMax 0 = 2 * c + (μ_s I₁) 0 + 3 := by
    change matLin ex44A yMax 0 + matLin ex44B (μ_s I₁) 0 + wPlus 0 = _
    rw [matLin_ex44A, matLin_ex44B]
    have hyMax0 : yMax 0 = c + 1 := by
      change matLin ex44A x₀ 0 + matLin ex44B (μ_s {x₀}) 0 + wPlus 0 = _
      rw [matLin_ex44A, matLin_ex44B]
      simp [wPlus, c]
    rw [hyMax0]
    simp [wPlus]
    ring
  have h1 := (hS_range zMin hzMin_S).1
  have h2 := (hS_range zMax hzMax_S).2
  linarith

/-- **Finite-horizon observability diameter bound**: if `(A, C)` is observable, then there exists
`K > 0` such that any compact state set `X` whose `n`-step images `A^j X` (`j < n`) lie in the
sensor ensemble `𝔙` has diameter bounded by `K * diam(𝕍)`. -/
theorem observability_diam_bound_of_isObservable {n n_v : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {C : Matrix (Fin n_v) (Fin n) ℝ}
    (hobs : Matrix.IsObservable A C) (𝕍 : Compacts (StateSpace n_v)) :
    ∃ K : ℝ, 0 < K ∧ ∀ X : Compacts (StateSpace n),
      (∀ j : ℕ, j < n → compactAffineMap (matLin (A ^ j)) 0 X ∈ sensorEnsemble C 𝕍) →
      Metric.diam (X : Set (StateSpace n)) ≤ K * Metric.diam (𝕍 : Set (StateSpace n_v)) := by
  by_cases hn : n = 0
  · subst hn
    refine ⟨1, zero_lt_one, fun X _ ↦ ?_⟩
    have hdiam0 : Metric.diam (X : Set (StateSpace 0)) = 0 := by
      refine le_antisymm (Metric.diam_le_of_forall_dist_le le_rfl fun x _ y _ ↦ ?_)
        Metric.diam_nonneg
      rw [Subsingleton.elim x y, dist_self]
    rw [hdiam0]
    exact mul_nonneg zero_le_one Metric.diam_nonneg
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    let O := Matrix.observabilityMatrix A C
    let OLin : StateSpace n →L[ℝ] EuclideanSpace ℝ (Fin (Fintype.card (Fin n)) × Fin n_v) :=
      O.toEuclideanLin.toContinuousLinearMap
    have hOinj : Function.Injective O.mulVec :=
      (Matrix.observabilityRank_eq_card_iff_mulVec_injective A C).mp
        ((Matrix.observabilityRank_eq_card_iff_isObservable A C).mpr hobs)
    have hOLin_pos : ∀ z : StateSpace n, z ≠ 0 → 0 < ‖OLin z‖ := by
      intro z hz
      rw [norm_pos_iff]
      intro h0
      apply hz
      have hmul0 : O *ᵥ z.ofLp = 0 := by
        ext p
        have hp := congrArg (fun v : EuclideanSpace ℝ (Fin (Fintype.card (Fin n)) × Fin n_v) ↦
          v p) h0
        change (OLin z) p = 0 at hp
        change (O.toEuclideanLin z) p = 0 at hp
        rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply] at hp
        exact hp
      have hz0 : z.ofLp = 0 := hOinj (hmul0.trans (Matrix.mulVec_zero O).symm)
      ext i
      exact congrFun hz0 i
    let e₀ : StateSpace n := EuclideanSpace.single ⟨0, hn_pos⟩ 1
    have he₀_sphere : e₀ ∈ Metric.sphere (0 : StateSpace n) 1 := by
      rw [Metric.mem_sphere, dist_zero_right]
      simp [e₀]
    obtain ⟨zStar, hzStar_mem, hzStar_min⟩ :=
      (isCompact_sphere (0 : StateSpace n) 1).exists_isMinOn ⟨e₀, he₀_sphere⟩
        OLin.continuous.norm.continuousOn
    let c : ℝ := ‖OLin zStar‖
    have hzStar_ne : zStar ≠ 0 := by
      intro h0
      rw [Metric.mem_sphere, dist_zero_right, h0, norm_zero] at hzStar_mem
      norm_num at hzStar_mem
    have hc_pos : 0 < c := hOLin_pos zStar hzStar_ne
    have hlower : ∀ z : StateSpace n, c * ‖z‖ ≤ ‖OLin z‖ := by
      intro z
      by_cases hz : z = 0
      · simp [hz]
      · have hz_norm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
        have hunit : (‖z‖⁻¹ • z) ∈ Metric.sphere (0 : StateSpace n) 1 := by
          rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr hz_norm_pos), inv_mul_cancel₀ hz_norm_pos.ne']
        have hmin := hzStar_min hunit
        change c ≤ ‖OLin (‖z‖⁻¹ • z)‖ at hmin
        rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hz_norm_pos)] at hmin
        have hmul := mul_le_mul_of_nonneg_right hmin hz_norm_pos.le
        rwa [inv_mul_eq_div, div_mul_cancel₀ _ hz_norm_pos.ne'] at hmul
    refine ⟨Real.sqrt n / c, div_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn_pos)) hc_pos,
      fun X hX ↦ ?_⟩
    refine Metric.diam_le_of_forall_dist_le
      (mul_nonneg (div_nonneg (Real.sqrt_nonneg n) hc_pos.le) Metric.diam_nonneg)
      fun x hx y hy ↦ ?_
    have hnorm_sq :
        ‖OLin (x - y)‖ ^ 2 ≤ (n : ℝ) * Metric.diam (𝕍 : Set (StateSpace n_v)) ^ 2 := by
      have hsq : ‖OLin (x - y)‖ ^ 2 = ∑ j : Fin (Fintype.card (Fin n)),
          ‖matLin C (matLin (A ^ (j : ℕ)) (x - y))‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        have hterm : ∀ p : Fin (Fintype.card (Fin n)) × Fin n_v,
            ‖OLin (x - y) p‖ ^ 2 =
              ‖matLin C (matLin (A ^ (p.1 : ℕ)) (x - y)) p.2‖ ^ 2 := by
          intro p
          have hp1 : OLin (x - y) p = (O *ᵥ (x - y).ofLp) p := by
            change (O.toEuclideanLin (x - y)) p = _
            rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
          have hp2 : matLin C (matLin (A ^ (p.1 : ℕ)) (x - y)) p.2 =
              ((C * A ^ (p.1 : ℕ)) *ᵥ (x - y).ofLp) p.2 := by
            rw [← matLin_mul, matLin_apply_coord]
          rw [hp1, hp2, Matrix.observabilityMatrix_mulVec_apply]
        simp_rw [hterm, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [EuclideanSpace.norm_sq_eq]
      rw [hsq]
      have hj_bound : ∀ j : Fin (Fintype.card (Fin n)),
          ‖matLin C (matLin (A ^ (j : ℕ)) (x - y))‖ ^ 2 ≤
            Metric.diam (𝕍 : Set (StateSpace n_v)) ^ 2 := by
        intro j
        have hj_lt : (j : ℕ) < n := by simpa [Fintype.card_fin] using j.isLt
        obtain ⟨η, hη⟩ := mem_sensorEnsemble_iff.mp (hX (j : ℕ) hj_lt)
        have hvx : η - matLin C (matLin (A ^ (j : ℕ)) x) ∈ (𝕍 : Set (StateSpace n_v)) := by
          refine hη (matLin (A ^ (j : ℕ)) x) ?_
          rw [coe_compactAffineMap]
          exact ⟨x, hx, add_zero _⟩
        have hvy : η - matLin C (matLin (A ^ (j : ℕ)) y) ∈ (𝕍 : Set (StateSpace n_v)) := by
          refine hη (matLin (A ^ (j : ℕ)) y) ?_
          rw [coe_compactAffineMap]
          exact ⟨y, hy, add_zero _⟩
        have hdiff : matLin C (matLin (A ^ (j : ℕ)) (x - y)) =
            (η - matLin C (matLin (A ^ (j : ℕ)) y)) -
              (η - matLin C (matLin (A ^ (j : ℕ)) x)) := by
          rw [map_sub, map_sub]
          abel
        have hdist : ‖matLin C (matLin (A ^ (j : ℕ)) (x - y))‖ ≤
            Metric.diam (𝕍 : Set (StateSpace n_v)) := by
          rw [hdiff, ← dist_eq_norm]
          exact Metric.dist_le_diam_of_mem 𝕍.isCompact.isBounded hvy hvx
        nlinarith [norm_nonneg (matLin C (matLin (A ^ (j : ℕ)) (x - y)))]
      calc
        ∑ j : Fin (Fintype.card (Fin n)),
            ‖matLin C (matLin (A ^ (j : ℕ)) (x - y))‖ ^ 2
            ≤ ∑ _j : Fin (Fintype.card (Fin n)),
                Metric.diam (𝕍 : Set (StateSpace n_v)) ^ 2 :=
          Finset.sum_le_sum fun j _ ↦ hj_bound j
        _ = (n : ℝ) * Metric.diam (𝕍 : Set (StateSpace n_v)) ^ 2 := by
          simp [Fintype.card_fin]
    have hnorm_le : ‖OLin (x - y)‖ ≤ Real.sqrt n * Metric.diam (𝕍 : Set (StateSpace n_v)) := by
      have hsq_le : ‖OLin (x - y)‖ ^ 2 ≤
          (Real.sqrt n * Metric.diam (𝕍 : Set (StateSpace n_v))) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
        exact hnorm_sq
      have hmul_nn : 0 ≤ Real.sqrt n * Metric.diam (𝕍 : Set (StateSpace n_v)) :=
        mul_nonneg (Real.sqrt_nonneg n) Metric.diam_nonneg
      nlinarith [norm_nonneg (OLin (x - y)), hmul_nn]
    have hcx : c * dist x y ≤ Real.sqrt n * Metric.diam (𝕍 : Set (StateSpace n_v)) := by
      rw [dist_eq_norm]
      exact (hlower (x - y)).trans hnorm_le
    rw [div_mul_eq_mul_div, le_div_iff₀ hc_pos]
    linarith

/-- Part I of Lemma 2 (`paper.tex` lines 704--714): the unforced observability cascade
`𝔛_0^∘ = univ`, `𝔛_{k+1}^∘ = {X⁺ | ∃ X ∈ 𝔛_k^∘ ∩ 𝔙, X⁺ = A X}` is antitone in `k`. -/
noncomputable def obsCascade {n n_v : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin n_v) (Fin n) ℝ)
    (𝕍 : Compacts (StateSpace n_v)) : ℕ → Set (Compacts (StateSpace n))
  | 0 => Set.univ
  | k + 1 => {Xplus | ∃ X ∈ obsCascade A C 𝕍 k ∩ (sensorEnsemble C 𝕍 : Set _),
      Xplus = compactAffineMap (matLin A) 0 X}

/-- Antitonicity of `obsCascade` (`paper.tex` lines 709--713). -/
theorem obsCascade_antitone {n n_v : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin n_v) (Fin n) ℝ)
    (𝕍 : Compacts (StateSpace n_v)) :
    Antitone (obsCascade A C 𝕍) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  induction k with
  | zero => exact Set.subset_univ _
  | succ k ih =>
    rintro Xplus ⟨X, ⟨hX1, hX2⟩, rfl⟩
    exact ⟨X, ⟨ih hX1, hX2⟩, rfl⟩

/-- Convexity of `𝕌` implies that `convexHull ℝ Xbar` inherits robust control invariance from
`Xbar` (`paper.tex` lines 722--725). -/
theorem isRobustControlInvariantSet_convexHull {n n_u : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin n_u) ℝ}
    {𝕌 : Set (StateSpace n_u)} (hU : Convex ℝ 𝕌)
    {𝕎_eff Xbar : Set (StateSpace n)}
    (hinv : Dynamics.IsRobustControlInvariantSet
      (fun x u w ↦ matLin A x + matLin B u + w) Set.univ 𝕌 𝕎_eff Xbar) :
    Dynamics.IsRobustControlInvariantSet
      (fun x u w ↦ matLin A x + matLin B u + w) Set.univ 𝕌 𝕎_eff (convexHull ℝ Xbar) := by
  refine ⟨Set.subset_univ _, fun x hx ↦ ?_⟩
  rw [mem_convexHull_iff_exists_fintype] at hx
  rcases hx with ⟨ι, _, c, y, hc_nonneg, hc_sum, hy_mem, rfl⟩
  choose u hu_mem hu_step using fun i : ι ↦ hinv.2 (y i) (hy_mem i)
  refine ⟨∑ i : ι, c i • u i, hU.sum_mem (fun i _ ↦ hc_nonneg i) hc_sum (fun i _ ↦ hu_mem i),
    fun w hw ↦ ?_⟩
  have hsum_eq : matLin A (∑ i : ι, c i • y i) + matLin B (∑ i : ι, c i • u i) + w =
      ∑ i : ι, c i • (matLin A (y i) + matLin B (u i) + w) := by
    rw [map_sum, map_sum]
    simp only [map_smul, smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, hc_sum, one_smul]
  dsimp only
  rw [hsum_eq]
  exact (convex_convexHull ℝ Xbar).sum_mem (fun i _ ↦ hc_nonneg i) hc_sum fun i _ ↦
    subset_convexHull ℝ Xbar (hu_step i w hw)

/-- **Repaired Lemma 2**: when `𝕌` is convex, `Xbar` is nonempty,
`B_err` bounds the estimation error `X - E(X)` on sets `X ∈ 𝔙` inside `convexHull ℝ Xbar`, and
`Xbar` is robustly control invariant under the enlarged disturbance `𝕎 + A(B_err)`, the ensemble
`{X : Compacts (StateSpace n) | (X : Set _) ⊆ convexHull ℝ Xbar}` is a nontrivial compact
control invariant information ensemble under the state-estimate feedback `μ(X) = μbar(E(X))`. -/
theorem exists_nontrivial_compact_controlInvariant_of_robust {n n_u n_v : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin n_u) ℝ}
    {C : Matrix (Fin n_v) (Fin n) ℝ}
    {𝕌 : Compacts (StateSpace n_u)} (hU : Convex ℝ (𝕌 : Set (StateSpace n_u)))
    {𝕎 : Compacts (StateSpace n)} {𝕍 : Compacts (StateSpace n_v)}
    {Xbar : Compacts (StateSpace n)} (hXbar_ne : (Xbar : Set (StateSpace n)).Nonempty)
    {B_err : Set (StateSpace n)}
    (herr : ∀ X : Compacts (StateSpace n),
      (X : Set (StateSpace n)) ⊆ convexHull ℝ (Xbar : Set (StateSpace n)) →
      X ∈ sensorEnsemble C 𝕍 → ∀ x ∈ (X : Set (StateSpace n)), x - compactExpectation X ∈ B_err)
    (hrob : Dynamics.IsRobustControlInvariantSet
      (fun x u w ↦ matLin A x + matLin B u + w) Set.univ
      (𝕌 : Set (StateSpace n_u)) ((𝕎 : Set (StateSpace n)) + (matLin A) '' B_err)
      (Xbar : Set (StateSpace n))) :
    ∃ 𝔛_s : CompactEnsemble (StateSpace n),
      (∃ X₀ ∈ (𝔛_s : Set (Compacts (StateSpace n))), (X₀ : Set (StateSpace n)).Nonempty) ∧
        IsControlInvariant A B C 𝕌 𝕎 𝕍 (𝔛_s : Set (Compacts (StateSpace n))) := by
  have hHull_comp : IsCompact (convexHull ℝ (Xbar : Set (StateSpace n))) :=
    Xbar.isCompact.convexHull
  let 𝔛_s : CompactEnsemble (StateSpace n) :=
    { carrier :=
        { carrier := Compacts.vietorisUpper (convexHull ℝ (Xbar : Set (StateSpace n)))
          isCompact' := Compacts.isCompact_vietorisUpper hHull_comp }
      isEnsemble :=
        ⟨fun _ hx ↦ False.elim hx, fun _ hX _ x hx ↦ hX hx.1⟩ }
  have hinv_hull := isRobustControlInvariantSet_convexHull hU hrob
  obtain ⟨x₀, hx₀⟩ := hXbar_ne
  obtain ⟨u₀, hu₀, _⟩ := hrob.2 x₀ hx₀
  classical
  let μbar : StateSpace n → StateSpace n_u := fun e ↦
    if he : e ∈ convexHull ℝ (Xbar : Set (StateSpace n)) then
      (hinv_hull.2 e he).choose
    else
      u₀
  have hμbar_U : ∀ e : StateSpace n, μbar e ∈ (𝕌 : Set (StateSpace n_u)) := by
    intro e
    dsimp only [μbar]
    split_ifs with he
    · exact (hinv_hull.2 e he).choose_spec.1
    · exact hu₀
  have hμbar_step : ∀ e ∈ convexHull ℝ (Xbar : Set (StateSpace n)),
      ∀ w ∈ (𝕎 : Set (StateSpace n)) + (matLin A) '' B_err,
      matLin A e + matLin B (μbar e) + w ∈ convexHull ℝ (Xbar : Set (StateSpace n)) := by
    intro e he w hw
    dsimp only [μbar]
    split_ifs
    exact (hinv_hull.2 e he).choose_spec.2 w hw
  let μ_s : PolicySpace n n_u := fun X ↦ μbar (compactExpectation X)
  refine ⟨𝔛_s, ⟨Xbar, fun _ hx ↦ subset_convexHull ℝ (Xbar : Set (StateSpace n)) hx,
    ⟨x₀, hx₀⟩⟩, 𝔛_s.isEnsemble, μ_s, fun X ↦ hμbar_U (compactExpectation X), ?_⟩
  rintro Xplus ⟨X, ⟨hX𝔛, hX𝕍⟩, hle⟩
  change (Xplus : Set (StateSpace n)) ⊆ convexHull ℝ (Xbar : Set (StateSpace n))
  intro y hy
  have hy' : y ∈ (compactAdd (compactAffineMap (matLin A) (matLin B (μ_s X)) X) 𝕎 :
      Set (StateSpace n)) := hle hy
  rw [coe_compactAdd, Set.mem_add] at hy'
  rcases hy' with ⟨_, hz, w, hw, rfl⟩
  rw [coe_compactAffineMap] at hz
  rcases hz with ⟨x, hxX, rfl⟩
  have hX_hull : (X : Set (StateSpace n)) ⊆ convexHull ℝ (Xbar : Set (StateSpace n)) := hX𝔛
  have he_hull : compactExpectation X ∈ convexHull ℝ (Xbar : Set (StateSpace n)) :=
    (convexHull_min hX_hull (convex_convexHull ℝ _)) (compactExpectation_mem_convexHull ⟨x, hxX⟩)
  have herr_mem : matLin A (x - compactExpectation X) ∈ (matLin A) '' B_err :=
    ⟨x - compactExpectation X, herr X hX_hull hX𝕍 x hxX, rfl⟩
  have hw_enl : w + matLin A (x - compactExpectation X) ∈
      (𝕎 : Set (StateSpace n)) + (matLin A) '' B_err :=
    Set.add_mem_add hw herr_mem
  have heq : matLin A x + matLin B (μ_s X) + w =
      matLin A (compactExpectation X) + matLin B (μbar (compactExpectation X)) +
        (w + matLin A (x - compactExpectation X)) := by
    change matLin A x + matLin B (μbar (compactExpectation X)) + w = _
    rw [map_sub]
    abel
  rw [heq]
  exact hμbar_step (compactExpectation X) he_hull _ hw_enl

/-- Canonical `closedBall` error bound for `exists_nontrivial_compact_controlInvariant_of_robust`:
for nonempty `X ⊆ convexHull ℝ Xbar` and `x ∈ X`, `‖x - compactExpectation X‖ ≤ diam Xbar`. -/
theorem sub_compactExpectation_mem_closedBall_diam {n : ℕ}
    {Xbar X : Compacts (StateSpace n)}
    (hX : (X : Set (StateSpace n)) ⊆ convexHull ℝ (Xbar : Set (StateSpace n)))
    {x : StateSpace n} (hx : x ∈ (X : Set (StateSpace n))) :
    x - compactExpectation X ∈
      Metric.closedBall (0 : StateSpace n) (Metric.diam (Xbar : Set (StateSpace n))) := by
  have hHull_diam : ∀ a ∈ convexHull ℝ (Xbar : Set (StateSpace n)),
      ∀ b ∈ convexHull ℝ (Xbar : Set (StateSpace n)),
      dist a b ≤ Metric.diam (Xbar : Set (StateSpace n)) := by
    intro a ha b hb
    have h_ball_b : ∀ y ∈ (Xbar : Set (StateSpace n)),
        convexHull ℝ (Xbar : Set (StateSpace n)) ⊆
          Metric.closedBall y (Metric.diam (Xbar : Set (StateSpace n))) := fun y hy ↦
      convexHull_min (fun z hz ↦ Metric.mem_closedBall.mpr
        (Metric.dist_le_diam_of_mem Xbar.isCompact.isBounded hz hy))
        (convex_closedBall y _)
    have h_Xbar_sub : (Xbar : Set (StateSpace n)) ⊆
        Metric.closedBall b (Metric.diam (Xbar : Set (StateSpace n))) := fun y hy ↦
      Metric.mem_closedBall.mpr
        (by rw [dist_comm]; exact Metric.mem_closedBall.mp (h_ball_b y hy hb))
    exact Metric.mem_closedBall.mp
      (convexHull_min h_Xbar_sub (convex_closedBall b _) ha)
  rw [Metric.mem_closedBall, dist_zero_right, ← dist_eq_norm]
  exact hHull_diam x (hX hx) (compactExpectation X)
    ((convexHull_min hX (convex_convexHull ℝ _)) (compactExpectation_mem_convexHull ⟨x, hx⟩))

/-- Non-vacuity witness for `exists_nontrivial_compact_controlInvariant_of_robust`: on the
observable 1D system `x⁺ = x + u + w`, `y = x + v` with `𝕌 = [-2, 2]`, `𝕎 = [-1/2, 1/2]`,
`𝕍 = [-1/4, 1/4]`, and `Xbar = [-1, 1]`, the repaired Lemma 2 produces a nontrivial compact
control invariant information ensemble. -/
theorem ex44_repaired_nontrivial_witness :
    let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
    let B : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
    let C : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
    let 𝕌 : Compacts (StateSpace 1) := closedBallCompact 2
    let 𝕎 : Compacts (StateSpace 1) := closedBallCompact (1 / 2)
    let 𝕍 : Compacts (StateSpace 1) := closedBallCompact (1 / 4)
    ∃ 𝔛_s : CompactEnsemble (StateSpace 1),
      (∃ X₀ ∈ (𝔛_s : Set (Compacts (StateSpace 1))), (X₀ : Set (StateSpace 1)).Nonempty) ∧
        IsControlInvariant A B C 𝕌 𝕎 𝕍 (𝔛_s : Set (Compacts (StateSpace 1))) := by
  intro A B C 𝕌 𝕎 𝕍
  let Xbar : Compacts (StateSpace 1) := closedBallCompact 1
  let B_err : Set (StateSpace 1) := Metric.closedBall 0 (1 / 2)
  have hU_conv : Convex ℝ (𝕌 : Set (StateSpace 1)) := convex_closedBall 0 2
  have hXbar_ne : (Xbar : Set (StateSpace 1)).Nonempty :=
    ⟨0, mem_closedBallCompact_one_iff.mpr (by simp)⟩
  have hlin1 : ∀ (M : Matrix (Fin 1) (Fin 1) ℝ),
      M = (Matrix.of fun _ _ ↦ 1) → ∀ z : StateSpace 1, matLin M z = z := by
    intro M hM z
    subst hM
    ext i
    fin_cases i
    rw [matLin_apply_coord]
    simp [Matrix.mulVec, dotProduct]
  have herr : ∀ X : Compacts (StateSpace 1),
      (X : Set (StateSpace 1)) ⊆ convexHull ℝ (Xbar : Set (StateSpace 1)) →
      X ∈ sensorEnsemble C 𝕍 → ∀ x ∈ (X : Set (StateSpace 1)),
        x - compactExpectation X ∈ B_err := by
    intro X _ hXV x hx
    obtain ⟨η, hη⟩ := mem_sensorEnsemble_iff.mp hXV
    have hX_sub : (X : Set (StateSpace 1)) ⊆ Metric.closedBall η (1 / 4) := by
      intro z hz
      have hmem := hη z hz
      rw [hlin1 C rfl z] at hmem
      have hmem' := mem_closedBallCompact_one_iff.mp hmem
      simp only [PiLp.sub_apply] at hmem'
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hnorm : ‖z - η‖ = |z 0 - η 0| := by
        have hsq : ‖z - η‖ ^ 2 = |z 0 - η 0| ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
          simp [Real.norm_eq_abs]
        nlinarith [norm_nonneg (z - η), abs_nonneg (z 0 - η 0)]
      rw [hnorm, abs_le]
      constructor <;> linarith [hmem'.1, hmem'.2]
    have hE_mem : compactExpectation X ∈ Metric.closedBall η (1 / 4) :=
      (convexHull_min hX_sub (convex_closedBall η (1 / 4)))
        (compactExpectation_mem_convexHull ⟨x, hx⟩)
    have hdx : dist x η ≤ 1 / 4 := Metric.mem_closedBall.mp (hX_sub hx)
    have hdE : dist (compactExpectation X) η ≤ 1 / 4 := Metric.mem_closedBall.mp hE_mem
    change x - compactExpectation X ∈ Metric.closedBall (0 : StateSpace 1) (1 / 2)
    rw [Metric.mem_closedBall, dist_zero_right, ← dist_eq_norm]
    linarith [dist_triangle x η (compactExpectation X), dist_comm η (compactExpectation X)]
  have hrob : Dynamics.IsRobustControlInvariantSet
      (fun x u w ↦ matLin A x + matLin B u + w) Set.univ
      (𝕌 : Set (StateSpace 1)) ((𝕎 : Set (StateSpace 1)) + (matLin A) '' B_err)
      (Xbar : Set (StateSpace 1)) := by
    refine ⟨Set.subset_univ _, fun x hx ↦ ?_⟩
    have hx' := mem_closedBallCompact_one_iff.mp hx
    refine ⟨-x, mem_closedBallCompact_one_iff.mpr ?_, ?_⟩
    · simp only [PiLp.neg_apply]
      constructor <;> linarith [hx'.1, hx'.2]
    rintro _ ⟨w, hw, _, ⟨e, he, rfl⟩, rfl⟩
    have hw' := mem_closedBallCompact_one_iff.mp hw
    have he' : -(1 / 2 : ℝ) ≤ e 0 ∧ e 0 ≤ 1 / 2 := by
      have he_ball : e ∈ Metric.closedBall (0 : StateSpace 1) (1 / 2) := he
      rw [Metric.mem_closedBall, dist_zero_right] at he_ball
      have hle : |e 0| ≤ ‖e‖ := by simpa using PiLp.norm_apply_le e 0
      exact abs_le.mp (hle.trans he_ball)
    dsimp only
    rw [hlin1 A rfl x, hlin1 B rfl (-x), hlin1 A rfl e]
    refine mem_closedBallCompact_one_iff.mpr ?_
    change -1 ≤ (x + -x + (w + e)) 0 ∧ (x + -x + (w + e)) 0 ≤ 1
    simp only [PiLp.add_apply, PiLp.neg_apply]
    constructor <;> linarith [hw'.1, hw'.2, he'.1, he'.2]
  exact exists_nontrivial_compact_controlInvariant_of_robust hU_conv hXbar_ne herr hrob

end ControlInvarianceSection

end Papers.arxiv_2307_04146
