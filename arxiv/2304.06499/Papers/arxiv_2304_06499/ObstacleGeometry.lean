module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Segal, Aharon Bar-Gill, Nahum
   Shimkin, "Altitude-Loss Optimal Glides in Engine Failure Emergencies -- Accounting for Ground
   Obstacles and Wind", arXiv:2304.06499 (v1), https://arxiv.org/abs/2304.06499v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_06499.TrajectoryCalculus

/-!
# Free Tangent Points, Polygonal Boundary Separation, and Theorem 2 (`arXiv:2304.06499v1`)

This module formalizes Section III.B (Definitions 4–5 and Theorem 2) of Segal, Bar-Gill, and
Shimkin (`arXiv:2304.06499v1`), proved under standard Lean axioms. Definition 6
(`def:EssentialFTP`) and Theorem 3 (`thrm:TangentCountToObstacle`) live in
`Papers.arxiv_2304_06499.EssentialFTPs`.

* **Definitions 4–5 (`def:OBTangents`, `def:FTP`)**: non-degenerate obstacle boundary tangents
  (`HasObstacleBoundaryTangents`, `boundaryTangentPos`, `boundaryTangentNeg`), standard and
  boundary Free Tangent Points (`IsStandardFTP`, `IsBoundaryPosFTP`, `IsBoundaryNegFTP`, `IsFTP`),
  FTP ray extensions and barriers (`ftpExtension`, `ftpBarrier`, bridged to
  `EuclideanGeometry.chordExtension`), and existence of a standard FTP extension for interior exit
  points.
* **Non-pinched polygonal free-space regularity**: purely local geometric regularity
  `IsNonPinchedPolygonal` and proof of `IsNonPinchedPolygonal.boundary_separation` showing that
  the separation boundary between `F_1` and `F_2` is covered by chord extensions of standard FTPs.
* **Theorem 2 (`thrm:TangentToObstacle`)**: every ALO trajectory (`theorem2_tangentToObstacle`,
  `theorem2_tangentToObstacle_isFTP`, `theorem2_interior_exit`) and every cost-minimal
  `FREE`-staying free-space trajectory inside a non-pinched polygonal `FREE`
  (`theorem2_localFreeSpace`) to a non-directly-reachable destination begins with a fixed-heading
  ALO glide segment to a standard FTP.
-/

public section

namespace Papers.arxiv_2304_06499

open Real MeasureTheory
open scoped Topology

/-! ### 1. Obstacle Boundary Tangents, FTPs, and FTP Extensions (Definitions 4–5) -/

/-- One-sided non-degenerate tangent vectors `v_pos`, `v_neg` to the obstacle boundary `∂O` at
`P ∈ ∂O` via a locally non-constant curve (Section III.B, Definition 4 `def:OBTangents`). -/
def HasObstacleBoundaryTangents (O : Set (EuclideanSpace ℝ (Fin 2)))
    (P v_pos v_neg : EuclideanSpace ℝ (Fin 2)) : Prop :=
  P ∈ frontier O ∧ v_pos ≠ 0 ∧ v_neg ≠ 0 ∧ ∃ c : ℝ → EuclideanSpace ℝ (Fin 2),
    c 0 = P ∧ (∃ δ > 0, (∀ s ∈ Set.Ioo (-δ) δ, c s ∈ frontier O) ∧
      (∀ s ∈ Set.Ioo (-δ) δ, s ≠ 0 → c s ≠ P)) ∧
    HasDerivWithinAt c v_pos (Set.Ici 0) 0 ∧ HasDerivWithinAt c v_neg (Set.Iic 0) 0

/-- Definitional unfolding of `HasObstacleBoundaryTangents`. -/
theorem hasObstacleBoundaryTangents_def (O : Set (EuclideanSpace ℝ (Fin 2)))
    (P v_pos v_neg : EuclideanSpace ℝ (Fin 2)) :
    HasObstacleBoundaryTangents O P v_pos v_neg =
      (P ∈ frontier O ∧ v_pos ≠ 0 ∧ v_neg ≠ 0 ∧ ∃ c : ℝ → EuclideanSpace ℝ (Fin 2),
        c 0 = P ∧ (∃ δ > 0, (∀ s ∈ Set.Ioo (-δ) δ, c s ∈ frontier O) ∧
          (∀ s ∈ Set.Ioo (-δ) δ, s ≠ 0 → c s ≠ P)) ∧
        HasDerivWithinAt c v_pos (Set.Ici 0) 0 ∧ HasDerivWithinAt c v_neg (Set.Iic 0) 0) := by rfl

/-- Forward obstacle boundary tangent line `P^+(t) = P + t • v_pos`
(Section III.B, Definition 4 `def:OBTangents`). -/
def boundaryTangentPos (P v_pos : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    EuclideanSpace ℝ (Fin 2) := P + t • v_pos

/-- Definitional unfolding of `boundaryTangentPos`. -/
theorem boundaryTangentPos_def (P v_pos : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    boundaryTangentPos P v_pos t = P + t • v_pos := by rfl

/-- Backward obstacle boundary tangent line `P^-(t) = P + t • v_neg`
(Section III.B, Definition 4 `def:OBTangents`). -/
def boundaryTangentNeg (P v_neg : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    EuclideanSpace ℝ (Fin 2) := P + t • v_neg

/-- Definitional unfolding of `boundaryTangentNeg`. -/
theorem boundaryTangentNeg_def (P v_neg : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    boundaryTangentNeg P v_neg t = P + t • v_neg := by rfl

/-- Standard Free Tangent Point (FTP): `P_T` is directly reachable from `P_A`, lies on
`∂FREE = ∂OBST`, and for some `ε > 0` every `P_T(t)` with `t ∈ (1, 1 + ε)` is directly
reachable and off `∂FREE` (Section III.B, Definition 5 `def:FTP` first clause). -/
def IsStandardFTP (FREE : Set (EuclideanSpace ℝ (Fin 2)))
    (P_A P_T : EuclideanSpace ℝ (Fin 2)) : Prop :=
  DirectlyReachable FREE P_A P_T ∧ P_T ∈ frontier FREE ∧ ∃ ε > 0, ∀ t ∈ Set.Ioo (1 : ℝ) (1 + ε),
    DirectlyReachable FREE P_A (convexCombFrom P_A P_T t) ∧
    convexCombFrom P_A P_T t ∉ frontier FREE

/-- Definitional unfolding of `IsStandardFTP`. -/
theorem isStandardFTP_def (FREE : Set (EuclideanSpace ℝ (Fin 2)))
    (P_A P_T : EuclideanSpace ℝ (Fin 2)) :
    IsStandardFTP FREE P_A P_T =
      (DirectlyReachable FREE P_A P_T ∧ P_T ∈ frontier FREE ∧
        ∃ ε > 0, ∀ t ∈ Set.Ioo (1 : ℝ) (1 + ε),
          DirectlyReachable FREE P_A (convexCombFrom P_A P_T t) ∧
          convexCombFrom P_A P_T t ∉ frontier FREE) := by rfl

/-- Any standard FTP is directly reachable from `P_A`. -/
theorem IsStandardFTP.directlyReachable {FREE : Set (EuclideanSpace ℝ (Fin 2))}
    {P_A P_T : EuclideanSpace ℝ (Fin 2)} (hFTP : IsStandardFTP FREE P_A P_T) :
    DirectlyReachable FREE P_A P_T := hFTP.1

/-- Any standard FTP is distinct from the source point `P_A`. -/
theorem IsStandardFTP.ne_source {FREE : Set (EuclideanSpace ℝ (Fin 2))}
    {P_A P_T : EuclideanSpace ℝ (Fin 2)} (hFTP : IsStandardFTP FREE P_A P_T) : P_T ≠ P_A := by
  intro hEq; subst hEq; obtain ⟨_, hfr, ε, hε, hray⟩ := hFTP
  have hnot := (hray (1 + ε / 2) ⟨by linarith, by linarith⟩).2
  rw [convexCombFrom_eq_add_smul, sub_self, smul_zero, add_zero] at hnot; exact hnot hfr

/-- Boundary-source forward FTP at scale `ε₂ > 0` when `P_A ∈ ∂O` for a connected obstacle
`O ⊆ FREEᶜ` (Section III.B, Definition 5 `def:FTP`, positive tangent clause). -/
def IsBoundaryPosFTP (FREE : Set (EuclideanSpace ℝ (Fin 2))) (ε₂ : ℝ)
    (P_A P_T : EuclideanSpace ℝ (Fin 2)) : Prop :=
  0 < ε₂ ∧ ∃ O v_pos v_neg, O ⊆ FREEᶜ ∧ IsConnected O ∧
    HasObstacleBoundaryTangents O P_A v_pos v_neg ∧
    (∃ ε₁ > 0, ∀ t ∈ Set.Ioo (0 : ℝ) ε₁, boundaryTangentPos P_A v_pos t ∈ FREE) ∧
    DirectlyReachable FREE P_A P_T ∧
    {t : ℝ | 0 < t ∧ boundaryTangentPos P_A v_pos t ∉ frontier FREE}.Nonempty ∧
    (0 < sInf {t : ℝ | 0 < t ∧ boundaryTangentPos P_A v_pos t ∉ frontier FREE} →
      ε₂ ≤ sInf {t : ℝ | 0 < t ∧ boundaryTangentPos P_A v_pos t ∉ frontier FREE}) ∧
    P_T = boundaryTangentPos P_A v_pos
      (max (sInf {t : ℝ | 0 < t ∧ boundaryTangentPos P_A v_pos t ∉ frontier FREE}) ε₂)

/-- Definitional unfolding of `IsBoundaryPosFTP`. -/
theorem isBoundaryPosFTP_def (FREE : Set (EuclideanSpace ℝ (Fin 2))) (ε₂ : ℝ)
    (P_A P_T : EuclideanSpace ℝ (Fin 2)) :
    IsBoundaryPosFTP FREE ε₂ P_A P_T =
      (0 < ε₂ ∧ ∃ O v_pos v_neg, O ⊆ FREEᶜ ∧ IsConnected O ∧
        HasObstacleBoundaryTangents O P_A v_pos v_neg ∧
        (∃ ε₁ > 0, ∀ t ∈ Set.Ioo (0 : ℝ) ε₁, boundaryTangentPos P_A v_pos t ∈ FREE) ∧
        DirectlyReachable FREE P_A P_T ∧
        {t : ℝ | 0 < t ∧ boundaryTangentPos P_A v_pos t ∉ frontier FREE}.Nonempty ∧
        (0 < sInf {t : ℝ | 0 < t ∧ boundaryTangentPos P_A v_pos t ∉ frontier FREE} →
          ε₂ ≤ sInf {t : ℝ | 0 < t ∧ boundaryTangentPos P_A v_pos t ∉ frontier FREE}) ∧
        P_T = boundaryTangentPos P_A v_pos
          (max (sInf {t : ℝ | 0 < t ∧ boundaryTangentPos P_A v_pos t ∉ frontier FREE}) ε₂)) := by
  rfl

/-- Any boundary-source forward FTP is directly reachable from `P_A`. -/
theorem IsBoundaryPosFTP.directlyReachable {FREE : Set (EuclideanSpace ℝ (Fin 2))} {ε₂ : ℝ}
    {P_A P_T : EuclideanSpace ℝ (Fin 2)} (hFTP : IsBoundaryPosFTP FREE ε₂ P_A P_T) :
    DirectlyReachable FREE P_A P_T := by
  obtain ⟨_, _, _, _, _, _, _, _, hreach, _⟩ := hFTP; exact hreach

/-- Any boundary-source forward FTP is distinct from the source point `P_A`. -/
theorem IsBoundaryPosFTP.ne_source {FREE : Set (EuclideanSpace ℝ (Fin 2))} {ε₂ : ℝ}
    {P_A P_T : EuclideanSpace ℝ (Fin 2)} (hFTP : IsBoundaryPosFTP FREE ε₂ P_A P_T) :
    P_T ≠ P_A := by
  obtain ⟨hε₂, _, v_pos, _, _, _, htan, _, _, _, _, hEq⟩ := hFTP
  set t := max (sInf {t : ℝ | 0 < t ∧ boundaryTangentPos P_A v_pos t ∉ frontier FREE}) ε₂
  have ht_pos : 0 < t := lt_of_lt_of_le hε₂ (le_max_right _ _)
  intro hPA; rw [hEq, boundaryTangentPos_def] at hPA
  exact (smul_eq_zero.mp (by simpa using congrArg (· - P_A) hPA : t • v_pos = 0)).elim
    (ne_of_gt ht_pos) htan.2.1

/-- Boundary-source backward FTP at scale `ε₂ > 0` when `P_A ∈ ∂O` for a connected obstacle
`O ⊆ FREEᶜ` (Section III.B, Definition 5 `def:FTP`, negative tangent clause). -/
def IsBoundaryNegFTP (FREE : Set (EuclideanSpace ℝ (Fin 2))) (ε₂ : ℝ)
    (P_A P_T : EuclideanSpace ℝ (Fin 2)) : Prop :=
  0 < ε₂ ∧ ∃ O v_pos v_neg, O ⊆ FREEᶜ ∧ IsConnected O ∧
    HasObstacleBoundaryTangents O P_A v_pos v_neg ∧
    (∃ ε₁ > 0, ∀ t ∈ Set.Ioo (-ε₁) (0 : ℝ), boundaryTangentNeg P_A v_neg t ∈ FREE) ∧
    DirectlyReachable FREE P_A P_T ∧
    {t : ℝ | t < 0 ∧ boundaryTangentNeg P_A v_neg t ∉ frontier FREE}.Nonempty ∧
    (sSup {t : ℝ | t < 0 ∧ boundaryTangentNeg P_A v_neg t ∉ frontier FREE} < 0 →
      ε₂ ≤ -sSup {t : ℝ | t < 0 ∧ boundaryTangentNeg P_A v_neg t ∉ frontier FREE}) ∧
    P_T = boundaryTangentNeg P_A v_neg
      (min (sSup {t : ℝ | t < 0 ∧ boundaryTangentNeg P_A v_neg t ∉ frontier FREE}) (-ε₂))

/-- Definitional unfolding of `IsBoundaryNegFTP`. -/
theorem isBoundaryNegFTP_def (FREE : Set (EuclideanSpace ℝ (Fin 2))) (ε₂ : ℝ)
    (P_A P_T : EuclideanSpace ℝ (Fin 2)) :
    IsBoundaryNegFTP FREE ε₂ P_A P_T =
      (0 < ε₂ ∧ ∃ O v_pos v_neg, O ⊆ FREEᶜ ∧ IsConnected O ∧
        HasObstacleBoundaryTangents O P_A v_pos v_neg ∧
        (∃ ε₁ > 0, ∀ t ∈ Set.Ioo (-ε₁) (0 : ℝ), boundaryTangentNeg P_A v_neg t ∈ FREE) ∧
        DirectlyReachable FREE P_A P_T ∧
        {t : ℝ | t < 0 ∧ boundaryTangentNeg P_A v_neg t ∉ frontier FREE}.Nonempty ∧
        (sSup {t : ℝ | t < 0 ∧ boundaryTangentNeg P_A v_neg t ∉ frontier FREE} < 0 →
          ε₂ ≤ -sSup {t : ℝ | t < 0 ∧ boundaryTangentNeg P_A v_neg t ∉ frontier FREE}) ∧
        P_T = boundaryTangentNeg P_A v_neg
          (min (sSup {t : ℝ | t < 0 ∧ boundaryTangentNeg P_A v_neg t ∉ frontier FREE})
            (-ε₂))) := by rfl

/-- Any boundary-source backward FTP is directly reachable from `P_A`. -/
theorem IsBoundaryNegFTP.directlyReachable {FREE : Set (EuclideanSpace ℝ (Fin 2))} {ε₂ : ℝ}
    {P_A P_T : EuclideanSpace ℝ (Fin 2)} (hFTP : IsBoundaryNegFTP FREE ε₂ P_A P_T) :
    DirectlyReachable FREE P_A P_T := by
  obtain ⟨_, _, _, _, _, _, _, _, hreach, _⟩ := hFTP; exact hreach

/-- Any boundary-source backward FTP is distinct from the source point `P_A`. -/
theorem IsBoundaryNegFTP.ne_source {FREE : Set (EuclideanSpace ℝ (Fin 2))} {ε₂ : ℝ}
    {P_A P_T : EuclideanSpace ℝ (Fin 2)} (hFTP : IsBoundaryNegFTP FREE ε₂ P_A P_T) :
    P_T ≠ P_A := by
  obtain ⟨hε₂, _, _, v_neg, _, _, htan, _, _, _, _, hEq⟩ := hFTP
  set t := min (sSup {t : ℝ | t < 0 ∧ boundaryTangentNeg P_A v_neg t ∉ frontier FREE}) (-ε₂)
  have ht_neg : t < 0 := lt_of_le_of_lt (min_le_right _ _) (neg_lt_zero.mpr hε₂)
  intro hPA; rw [hEq, boundaryTangentNeg_def] at hPA
  exact (smul_eq_zero.mp (by simpa using congrArg (· - P_A) hPA : t • v_neg = 0)).elim
    (ne_of_lt ht_neg) htan.2.2.1

/-- Combined Free Tangent Point predicate covering standard and boundary-source FTPs at scale
`ε₂ > 0` (Section III.B, Definition 5 `def:FTP`). -/
def IsFTP (FREE : Set (EuclideanSpace ℝ (Fin 2))) (ε₂ : ℝ)
    (P_A P_T : EuclideanSpace ℝ (Fin 2)) : Prop :=
  IsStandardFTP FREE P_A P_T ∨ IsBoundaryPosFTP FREE ε₂ P_A P_T ∨
    IsBoundaryNegFTP FREE ε₂ P_A P_T

/-- Definitional unfolding of `IsFTP`. -/
theorem isFTP_def (FREE : Set (EuclideanSpace ℝ (Fin 2))) (ε₂ : ℝ)
    (P_A P_T : EuclideanSpace ℝ (Fin 2)) :
    IsFTP FREE ε₂ P_A P_T = (IsStandardFTP FREE P_A P_T ∨
      IsBoundaryPosFTP FREE ε₂ P_A P_T ∨ IsBoundaryNegFTP FREE ε₂ P_A P_T) := by rfl

/-- Every standard FTP is an FTP. -/
theorem IsStandardFTP.isFTP {FREE : Set (EuclideanSpace ℝ (Fin 2))} {ε₂ : ℝ}
    {P_A P_T : EuclideanSpace ℝ (Fin 2)} (hFTP : IsStandardFTP FREE P_A P_T) :
    IsFTP FREE ε₂ P_A P_T := Or.inl hFTP

/-- Any FTP is directly reachable from `P_A`. -/
theorem IsFTP.directlyReachable {FREE : Set (EuclideanSpace ℝ (Fin 2))} {ε₂ : ℝ}
    {P_A P_T : EuclideanSpace ℝ (Fin 2)} (hFTP : IsFTP FREE ε₂ P_A P_T) :
    DirectlyReachable FREE P_A P_T := by rcases hFTP with h | h | h <;> exact h.directlyReachable

/-- Any FTP is distinct from the source point `P_A`. -/
theorem IsFTP.ne_source {FREE : Set (EuclideanSpace ℝ (Fin 2))} {ε₂ : ℝ}
    {P_A P_T : EuclideanSpace ℝ (Fin 2)} (hFTP : IsFTP FREE ε₂ P_A P_T) :
    P_T ≠ P_A := by rcases hFTP with h | h | h <;> exact h.ne_source

/-- The extension segment `E_i` past an FTP `P_T` along the ray from `P_A` until hitting
`∂FREE` again (proof of Theorem 2 `thrm:TangentToObstacle`). -/
def ftpExtension (FREE : Set (EuclideanSpace ℝ (Fin 2)))
    (P_A P_T : EuclideanSpace ℝ (Fin 2)) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {q | ∃ t ≥ (1 : ℝ), q = convexCombFrom P_A P_T t ∧ DirectlyReachable FREE P_A q ∧
    ∀ s ∈ Set.Ioo (1 : ℝ) t, convexCombFrom P_A P_T s ∉ frontier FREE}

/-- Definitional unfolding of `ftpExtension`. -/
theorem ftpExtension_def (FREE : Set (EuclideanSpace ℝ (Fin 2)))
    (P_A P_T : EuclideanSpace ℝ (Fin 2)) :
    ftpExtension FREE P_A P_T =
      {q | ∃ t ≥ (1 : ℝ), q = convexCombFrom P_A P_T t ∧ DirectlyReachable FREE P_A q ∧
        ∀ s ∈ Set.Ioo (1 : ℝ) t, convexCombFrom P_A P_T s ∉ frontier FREE} := by rfl

/-- Every FTP extension lies inside `EuclideanGeometry.chordExtension FREE P_T P_A`. -/
theorem ftpExtension_subset_chordExtension (FREE : Set (EuclideanSpace ℝ (Fin 2)))
    (P_A P_T : EuclideanSpace ℝ (Fin 2)) :
    ftpExtension FREE P_A P_T ⊆ EuclideanGeometry.chordExtension FREE P_T P_A := by
  rintro q ⟨t, ht, rfl, hreach, _⟩; rw [EuclideanGeometry.mem_chordExtension_iff]
  refine ⟨mem_segment_iff_convexCombFrom.mpr ⟨t⁻¹,
    ⟨inv_nonneg.mpr (by linarith), inv_le_one_of_one_le₀ ht⟩, ?_⟩,
    (directlyReachable_iff_visibleIn.mp hreach).segment_subset⟩
  rw [convexCombFrom_comp, inv_mul_cancel₀ (by linarith), convexCombFrom_one]

/-- Full FTP barrier `[P_A, P_T] ∪ E_T` from `P_A` through an FTP `P_T` along its ray
extension up to the next obstacle boundary (Section III.B, Definition 6 `def:EssentialFTP` and
proof of Theorem 2 `thrm:TangentToObstacle`). -/
def ftpBarrier (FREE : Set (EuclideanSpace ℝ (Fin 2)))
    (P_A P_T : EuclideanSpace ℝ (Fin 2)) : Set (EuclideanSpace ℝ (Fin 2)) :=
  segment ℝ P_A P_T ∪ ftpExtension FREE P_A P_T

/-- Definitional unfolding of `ftpBarrier`. -/
theorem ftpBarrier_def (FREE : Set (EuclideanSpace ℝ (Fin 2)))
    (P_A P_T : EuclideanSpace ℝ (Fin 2)) :
    ftpBarrier FREE P_A P_T = segment ℝ P_A P_T ∪ ftpExtension FREE P_A P_T := by rfl

/-- The segment `[P_A, P_T]` is contained in `ftpBarrier FREE P_A P_T`. -/
theorem subset_ftpBarrier_segment (FREE : Set (EuclideanSpace ℝ (Fin 2)))
    (P_A P_T : EuclideanSpace ℝ (Fin 2)) :
    segment ℝ P_A P_T ⊆ ftpBarrier FREE P_A P_T := Set.subset_union_left

/-- The FTP extension `ftpExtension FREE P_A P_T` is contained in `ftpBarrier FREE P_A P_T`. -/
theorem ftpExtension_subset_ftpBarrier (FREE : Set (EuclideanSpace ℝ (Fin 2)))
    (P_A P_T : EuclideanSpace ℝ (Fin 2)) :
    ftpExtension FREE P_A P_T ⊆ ftpBarrier FREE P_A P_T := Set.subset_union_right

/-- Every point on `ftpBarrier FREE P_A P_T` is directly reachable from `P_A` whenever `P_T` is
directly reachable from `P_A`. -/
theorem ftpBarrier_directlyReachable {FREE : Set (EuclideanSpace ℝ (Fin 2))}
    {P_A P_T q : EuclideanSpace ℝ (Fin 2)} (hreach : DirectlyReachable FREE P_A P_T)
    (hq : q ∈ ftpBarrier FREE P_A P_T) : DirectlyReachable FREE P_A q := by
  rw [ftpBarrier_def, Set.mem_union] at hq; rcases hq with hseg | hext
  · exact directlyReachable_of_mem_segment hreach hseg
  · rw [ftpExtension_def, Set.mem_ofPred_eq] at hext
    obtain ⟨_, _, _, hq_reach, _⟩ := hext; exact hq_reach

/-- Every point on the segment `[P_A, Q]` to a point `Q ∈ ftpBarrier FREE P_A P_T` again lies in
`ftpBarrier FREE P_A P_T`. -/
theorem mem_ftpBarrier_of_mem_segment {FREE : Set (EuclideanSpace ℝ (Fin 2))}
    {P_A P_T Q P_k : EuclideanSpace ℝ (Fin 2)} (hQ : Q ∈ ftpBarrier FREE P_A P_T)
    (hPk : P_k ∈ segment ℝ P_A Q) : P_k ∈ ftpBarrier FREE P_A P_T := by
  rw [ftpBarrier_def, Set.mem_union] at hQ; rcases hQ with hQ_seg | hQ_ext
  · exact subset_ftpBarrier_segment FREE P_A P_T
      ((convex_segment P_A P_T).segment_subset (left_mem_segment ℝ P_A P_T) hQ_seg hPk)
  · rw [ftpExtension_def, Set.mem_ofPred_eq] at hQ_ext
    obtain ⟨t, ht1, rfl, hreach, hclear⟩ := hQ_ext
    obtain ⟨s, hs, rfl⟩ := mem_segment_iff_convexCombFrom.mp hPk; rw [convexCombFrom_comp]
    by_cases hst : s * t ≤ 1
    · exact subset_ftpBarrier_segment FREE P_A P_T (mem_segment_iff_convexCombFrom.mpr
        ⟨s * t, ⟨mul_nonneg hs.1 (by linarith), hst⟩, rfl⟩)
    · push Not at hst
      refine ftpExtension_subset_ftpBarrier FREE P_A P_T ?_
      rw [ftpExtension_def, Set.mem_ofPred_eq]
      refine ⟨s * t, le_of_lt hst, rfl, ?_, fun u hu => hclear u ⟨hu.1, lt_of_lt_of_le hu.2 ?_⟩⟩
      · exact directlyReachable_of_mem_segment hreach (mem_segment_iff_convexCombFrom.mpr
          ⟨s, hs, convexCombFrom_comp P_A P_T t s⟩)
      · exact le_trans (mul_le_mul_of_nonneg_right hs.2 (by linarith)) (one_mul t).le

/-- Every interior boundary point between the directly reachable set `F_1` and the potentially
reachable set `F_2` lies on the FTP extension `ftpExtension FREE P_A P_T` of some standard FTP
`P_T`. -/
theorem exists_ftp_extension_of_mem_frontier_interior {FREE : Set (EuclideanSpace ℝ (Fin 2))}
    {P_A q : EuclideanSpace ℝ (Fin 2)} (hF : IsClosed FREE)
    (hPA : P_A ∈ interior FREE) (hq_int : q ∈ interior FREE)
    (hq_dir : q ∈ directlyReachableSet FREE P_A)
    (hq_cl : q ∈ closure (potentiallyReachableSet FREE P_A)) :
    ∃ P_T, IsStandardFTP FREE P_A P_T ∧ q ∈ ftpExtension FREE P_A P_T := by
  have hq_reach : DirectlyReachable FREE P_A q := mem_directlyReachableSet_iff.mp hq_dir
  have hnot_seg_int : ¬ segment ℝ P_A q ⊆ interior FREE := fun hsub => by
    refine Set.not_disjoint_iff.mpr ((mem_closure_iff.mp hq_cl) _
      (EuclideanGeometry.isOpen_visPolygon isOpen_interior P_A) ⟨hq_int, hsub⟩) ?_
    rw [Set.disjoint_left]; intro x hx_vis hx_pot
    exact (mem_potentiallyReachableSet_iff.mp hx_pot).2 (mem_directlyReachableSet_iff.mp
      (by rw [directlyReachableSet_eq_visPolygon]
          exact EuclideanGeometry.visPolygon_mono interior_subset P_A hx_vis))
  let S : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | convexCombFrom P_A q t ∈ frontier FREE}
  have hS_ne : S.Nonempty := by
    obtain ⟨x, hx_seg, hx_not_int⟩ := Set.not_subset.mp hnot_seg_int
    obtain ⟨t, ht, rfl⟩ := mem_segment_iff_convexCombFrom.mp hx_seg
    exact ⟨t, ht, by rw [hF.closure_eq]; exact directlyReachable_apply hq_reach ht, hx_not_int⟩
  have hS_bdd : BddAbove S := ⟨1, fun _ ht => ht.1.2⟩; set μ := sSup S
  have hμ_mem : μ ∈ S := (isClosed_Icc.inter
    (isClosed_frontier.preimage (continuous_convexCombFrom P_A q))).csSup_mem hS_ne hS_bdd
  have hμ_pos : 0 < μ := lt_of_le_of_ne hμ_mem.1.1 fun h0 =>
    (by simpa [← h0] using hμ_mem.2 : P_A ∈ frontier FREE).2 hPA
  have hμ_lt1 : μ < 1 := lt_of_le_of_ne hμ_mem.1.2 fun h1 =>
    (by simpa [h1] using hμ_mem.2 : q ∈ frontier FREE).2 hq_int
  set P_T := convexCombFrom P_A q μ
  have hray_clear : ∀ t ∈ Set.Ioo (1 : ℝ) (1 / μ),
      DirectlyReachable FREE P_A (convexCombFrom P_A P_T t) ∧
      convexCombFrom P_A P_T t ∉ frontier FREE := fun t ht => by
    have htm_gt : μ < t * μ := by nlinarith [ht.1]
    have htm_lt : t * μ < 1 := by linarith [(lt_div_iff₀ hμ_pos).mp ht.2]
    have htm_mem : t * μ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, le_of_lt htm_lt⟩
    rw [show convexCombFrom P_A P_T t = convexCombFrom P_A q (t * μ) from
      convexCombFrom_comp P_A q μ t]
    exact ⟨directlyReachable_of_mem_segment hq_reach
      (mem_segment_iff_convexCombFrom.mpr ⟨t * μ, htm_mem, rfl⟩),
      fun hfr => by linarith [le_csSup hS_bdd ⟨htm_mem, hfr⟩]⟩
  exact ⟨P_T, ⟨directlyReachable_of_mem_segment hq_reach
      (mem_segment_iff_convexCombFrom.mpr ⟨μ, hμ_mem.1, rfl⟩), hμ_mem.2, 1 / μ - 1,
      by linarith [(one_lt_div hμ_pos).mpr hμ_lt1], fun t ht => by
        rw [add_sub_cancel] at ht; exact hray_clear t ht⟩,
    ⟨1 / μ, le_of_lt ((one_lt_div hμ_pos).mpr hμ_lt1), by
      rw [convexCombFrom_comp, one_div_mul_cancel (ne_of_gt hμ_pos), convexCombFrom_one],
      hq_reach, fun s hs => (hray_clear s hs).2⟩⟩

/-! ### 2. Non-Pinched Polygonal Free Space and Boundary Separation -/

/-- A free-space region `FREE ⊆ ℝ²` is non-pinched polygonal if it is closed, its boundary is a
finite union of closed line segments, and at every boundary point `q`, `FREE` is locally either
convex (flat edge or concave obstacle corner) or the complement of a convex two-halfspace open
wedge (convex obstacle corner / reflex free-space vertex). -/
structure IsNonPinchedPolygonal (FREE : Set (EuclideanSpace ℝ (Fin 2))) : Prop where
  isClosed : IsClosed FREE
  boundary_segs : ∃ segs : Finset (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)),
    frontier FREE = ⋃ s ∈ segs, segment ℝ s.1 s.2
  local_corner : ∀ q ∈ frontier FREE,
    (∃ r > 0, Convex ℝ (Metric.ball q r ∩ FREE)) ∨
    (∃ r > 0, ∃ n₁ n₂ : EuclideanSpace ℝ (Fin 2),
      Metric.ball q r ∩ FREEᶜ =
        Metric.ball q r ∩ {x | 0 < inner ℝ n₁ (x - q) ∧ 0 < inner ℝ n₂ (x - q)})

private lemma exists_ball_inter_subset_directlyReachable
    {FREE : Set (EuclideanSpace ℝ (Fin 2))} (hpoly : IsNonPinchedPolygonal FREE)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ FREE) :
    ∃ r > 0, Metric.ball p r ∩ FREE ⊆ directlyReachableSet FREE p := by
  by_cases hp_int : p ∈ interior FREE
  · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior p hp_int
    refine ⟨r, hr, fun y hy => ?_⟩
    rw [mem_directlyReachableSet_iff, directlyReachable_iff_visibleIn,
      EuclideanGeometry.visibleIn_iff_segment_subset]
    exact ((convex_ball p r).segment_subset (Metric.mem_ball_self hr) hy.1).trans
      (hball.trans interior_subset)
  · rcases hpoly.local_corner p ⟨by rw [hpoly.isClosed.closure_eq]; exact hp, hp_int⟩ with
      ⟨r, hr, hconv⟩ | ⟨r, hr, n₁, n₂, hwedge⟩
    · refine ⟨r, hr, fun y hy => ?_⟩
      rw [mem_directlyReachableSet_iff, directlyReachable_iff_visibleIn,
        EuclideanGeometry.visibleIn_iff_segment_subset]
      exact (hconv.segment_subset ⟨Metric.mem_ball_self hr, hp⟩ hy).trans Set.inter_subset_right
    · refine ⟨r, hr, fun y hy => ?_⟩
      rw [mem_directlyReachableSet_iff, directlyReachable_def]
      have hy_not : ¬ (0 < inner ℝ n₁ (y - p) ∧ 0 < inner ℝ n₂ (y - p)) := fun hpos =>
        ((Set.ext_iff.mp hwedge y).mpr ⟨hy.1, hpos⟩).2 hy.2
      intro t ht; by_contra hx_not
      have hx_in : convexCombFrom p y t ∈ Metric.ball p r ∩ FREEᶜ :=
        ⟨(convex_ball p r).segment_subset (Metric.mem_ball_self hr) hy.1
          (mem_segment_iff_convexCombFrom.mpr ⟨t, ht, rfl⟩), hx_not⟩
      rw [hwedge] at hx_in
      have h1 : 0 < inner ℝ n₁ (convexCombFrom p y t - p) := hx_in.2.1
      have h2 : 0 < inner ℝ n₂ (convexCombFrom p y t - p) := hx_in.2.2
      rw [convexCombFrom_eq_add_smul, add_sub_cancel_left, inner_smul_right] at h1 h2
      exact hy_not ⟨by nlinarith [ht.1], by nlinarith [ht.1]⟩

private lemma isStandardFTP_of_halfspace_neg {FREE : Set (EuclideanSpace ℝ (Fin 2))}
    {P_A q n : EuclideanSpace ℝ (Fin 2)} {r_q : ℝ}
    (hq_dir : DirectlyReachable FREE P_A q) (hq_fr : q ∈ frontier FREE)
    (hr_q : 0 < r_q) (hv : q - P_A ≠ 0) (hlt : inner ℝ n (q - P_A) < 0)
    (hsub : ∀ x ∈ Metric.ball q r_q, inner ℝ n (x - q) < 0 → x ∈ FREE) :
    IsStandardFTP FREE P_A q := by
  have hv_pos : 0 < ‖q - P_A‖ := norm_pos_iff.mpr hv
  refine ⟨hq_dir, hq_fr, r_q / ‖q - P_A‖, div_pos hr_q hv_pos, fun s hs => ?_⟩
  have hmem_int : ∀ u ∈ Set.Ioo (1 : ℝ) (1 + r_q / ‖q - P_A‖),
      convexCombFrom P_A q u ∈ interior FREE := fun u hu => by
    have hsubu : convexCombFrom P_A q u - q = (u - 1) • (q - P_A) := by
      rw [convexCombFrom_eq_add_smul]; module
    refine mem_interior.mpr ⟨Metric.ball q r_q ∩ {x | inner ℝ n (x - q) < 0},
      fun x hx => hsub x hx.1 hx.2, Metric.isOpen_ball.inter
        (isOpen_lt (continuous_const.inner (continuous_id.sub continuous_const)) continuous_const),
      ?_, by change inner ℝ n (convexCombFrom P_A q u - q) < 0
             rw [hsubu, inner_smul_right]; exact mul_neg_of_pos_of_neg (by linarith [hu.1]) hlt⟩
    rw [Metric.mem_ball, dist_eq_norm, hsubu, norm_smul, Real.norm_of_nonneg (by linarith [hu.1])]
    have := (lt_div_iff₀ hv_pos).mp (by linarith [hu.2] : u - 1 < r_q / ‖q - P_A‖); linarith
  refine ⟨?_, fun hfr => hfr.2 (hmem_int s hs)⟩
  rw [directlyReachable_def]; intro u hu; rw [convexCombFrom_comp]
  by_cases hus : u * s ≤ 1
  · exact directlyReachable_apply hq_dir ⟨mul_nonneg hu.1 (by linarith [hs.1]), hus⟩
  · exact interior_subset (hmem_int (u * s)
      ⟨lt_of_not_ge hus, by nlinarith [hu.1, hu.2, hs.1, hs.2]⟩)

private lemma convex_ball_inter_free_le_zero {FREE : Set (EuclideanSpace ℝ (Fin 2))}
    {P_A q e : EuclideanSpace ℝ (Fin 2)} {t₀ r_q ρ : ℝ}
    (he_orth : inner ℝ e (q - P_A) = 0) (hρ : 0 < ρ)
    (hconv_q : Convex ℝ (Metric.ball q r_q ∩ FREE))
    (hφt₀ : convexCombFrom P_A q t₀ ∈ Metric.ball q r_q ∩ FREE)
    (hout : Metric.ball (convexCombFrom P_A q t₀) ρ ∩ {x | 0 < inner ℝ e (x - P_A)} ⊆ FREEᶜ) :
    ∀ y ∈ Metric.ball q r_q ∩ FREE, inner ℝ e (y - P_A) ≤ 0 := fun y hy => by
  by_contra hgt; push Not at hgt
  set p₀ := convexCombFrom P_A q t₀
  have hφ_in : inner ℝ e (p₀ - P_A) = 0 := by
    dsimp [p₀]; rw [convexCombFrom_eq_add_smul, add_sub_cancel_left, inner_smul_right, he_orth,
      mul_zero]
  have hdist_pos : 0 < dist y p₀ := by
    rw [dist_pos]; intro hEq; rw [hEq, hφ_in] at hgt; exact lt_irrefl 0 hgt
  set s := min (1 / 2) (ρ / (2 * dist y p₀))
  have hs_pos : 0 < s := lt_min (by norm_num) (by positivity)
  have hs_le1 : s ≤ 1 := le_trans (min_le_left _ _) (by norm_num)
  set z := (1 - s) • p₀ + s • y
  refine hout ⟨?_, ?_⟩ (hconv_q hφt₀ hy (by linarith) (le_of_lt hs_pos) (sub_add_cancel 1 s)).2
  · rw [Metric.mem_ball, dist_eq_norm, show z - p₀ = s • (y - p₀) by dsimp [z]; module,
      norm_smul, Real.norm_of_nonneg (le_of_lt hs_pos), ← dist_eq_norm]
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * dist y p₀)).mp
      (min_le_right (1 / 2) (ρ / (2 * dist y p₀))); linarith
  · change 0 < inner ℝ e (z - P_A)
    rw [show z - P_A = (1 - s) • (p₀ - P_A) + s • (y - P_A) by dsimp [z]; module,
      inner_add_right, inner_smul_right, inner_smul_right, hφ_in, mul_zero, zero_add]
    exact mul_pos hs_pos hgt

private lemma local_side_classification
    {FREE : Set (EuclideanSpace ℝ (Fin 2))} (hpoly : IsNonPinchedPolygonal FREE)
    {P_A q : EuclideanSpace ℝ (Fin 2)} (hq_ne : q ≠ P_A)
    {a t : ℝ} (ht : t ∈ Set.Ioo a 1)
    (hfr_seg : ∀ s ∈ Set.Icc a 1, convexCombFrom P_A q s ∈ frontier FREE) :
    let e := perpVec (q - P_A)
    (∃ r > 0, Metric.ball (convexCombFrom P_A q t) r ∩ {x | inner ℝ e (x - P_A) < 0} ⊆ FREE ∧
      Metric.ball (convexCombFrom P_A q t) r ∩ {x | 0 < inner ℝ e (x - P_A)} ⊆ FREEᶜ) ∨
    (∃ r > 0, Metric.ball (convexCombFrom P_A q t) r ∩ {x | 0 < inner ℝ e (x - P_A)} ⊆ FREE ∧
      Metric.ball (convexCombFrom P_A q t) r ∩ {x | inner ℝ e (x - P_A) < 0} ⊆ FREEᶜ) ∨
    (∃ r > 0, Metric.ball (convexCombFrom P_A q t) r ∩ {x | 0 < inner ℝ e (x - P_A)} ⊆ FREEᶜ ∧
      Metric.ball (convexCombFrom P_A q t) r ∩ {x | inner ℝ e (x - P_A) < 0} ⊆ FREEᶜ) := by
  set v := q - P_A; set e := perpVec v; set c := convexCombFrom P_A q t
  have hv : v ≠ 0 := sub_ne_zero.mpr hq_ne
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have he : e ≠ 0 := by rw [← norm_ne_zero_iff, norm_perpVec]; exact norm_ne_zero_iff.mpr hv
  have horth : inner ℝ e v = 0 := inner_perpVec_self v
  have hc_fr : c ∈ frontier FREE := hfr_seg t ⟨le_of_lt ht.1, le_of_lt ht.2⟩
  have hinner_shift : ∀ x, inner ℝ e (x - c) = inner ℝ e (x - P_A) := fun x => by
    have hsub : x - c = (x - P_A) - t • v := by dsimp [c, v]; rw [convexCombFrom_eq_add_smul]; abel
    rw [hsub, inner_sub_right, inner_smul_right, horth, mul_zero, sub_zero]
  set δ := min (t - a) (1 - t)
  have hδ_pos : 0 < δ := lt_min (sub_pos.mpr ht.1) (sub_pos.mpr ht.2)
  rcases hpoly.local_corner c hc_fr with ⟨r, hr, hconv⟩ | ⟨r, hr, n₁, n₂, hwedge⟩
  · set ε := min δ (r / (2 * ‖v‖)); have hε_pos : 0 < ε := lt_min hδ_pos (by positivity)
    have hseg : ∀ s ∈ Set.Ioo (-ε) ε, c + s • v ∈ Metric.ball c r ∩ FREE := fun s hs => by
      have hts : t + s ∈ Set.Icc a 1 := by
        have h1 : ε ≤ t - a := le_trans (min_le_left _ _) (min_le_left _ _)
        have h2 : ε ≤ 1 - t := le_trans (min_le_left _ _) (min_le_right _ _)
        exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hpt : c + s • v = convexCombFrom P_A q (t + s) := by
        dsimp [c, v]; rw [convexCombFrom_eq_add_smul, convexCombFrom_eq_add_smul, add_smul]; abel
      refine ⟨?_, by rw [hpt, ← hpoly.isClosed.closure_eq]; exact (hfr_seg (t + s) hts).1⟩
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
      have habs : |s| < r / (2 * ‖v‖) := lt_of_lt_of_le (abs_lt.mpr hs) (min_le_right _ _)
      have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * ‖v‖)).mp habs; linarith
    have he'_ne : -e ≠ 0 := neg_ne_zero.mpr he
    have he'_orth : inner ℝ (-e) v = 0 := by rw [inner_neg_left, horth, neg_zero]
    by_cases hneg : ∃ p ∈ Metric.ball c r ∩ FREE, inner ℝ e (p - c) < 0
    · obtain ⟨p₁, hp₁, hp₁_neg⟩ := hneg
      obtain ⟨ρ₁, hρ₁, hsub₁⟩ :=
        halfplane_convex_of_seg_and_point hε_pos hv he horth hconv hseg hp₁ hp₁_neg
      by_cases hpos : ∃ p ∈ Metric.ball c r ∩ FREE, 0 < inner ℝ e (p - c)
      · exfalso; obtain ⟨p₂, hp₂, hp₂_pos⟩ := hpos
        obtain ⟨ρ₂, hρ₂, hsub₂⟩ := halfplane_convex_of_seg_and_point hε_pos hv he'_ne he'_orth
          hconv hseg hp₂ (by rw [inner_neg_left]; linarith)
        exact hc_fr.2 (mem_interior.mpr ⟨Metric.ball c (min ρ₁ ρ₂), fun x hx => by
          rcases le_or_gt (inner ℝ e (x - c)) 0 with hle | hgt
          · exact hsub₁ ⟨Metric.ball_subset_ball (min_le_left _ _) hx, hle⟩
          · exact hsub₂ ⟨Metric.ball_subset_ball (min_le_right _ _) hx,
              by change inner ℝ (-e) (x - c) ≤ 0; rw [inner_neg_left]; linarith⟩,
          Metric.isOpen_ball, Metric.mem_ball_self (lt_min hρ₁ hρ₂)⟩)
      · push Not at hpos
        refine Or.inl ⟨min r ρ₁, lt_min hr hρ₁,
          fun x hx => hsub₁ ⟨Metric.ball_subset_ball (min_le_right _ _) hx.1,
            by change inner ℝ e (x - c) ≤ 0; rw [hinner_shift]; exact le_of_lt hx.2⟩,
          fun x hx hmem => by
            have hle := hpos x ⟨Metric.ball_subset_ball (min_le_left _ _) hx.1, hmem⟩
            have hx2 : 0 < inner ℝ e (x - P_A) := hx.2; rw [hinner_shift] at hle; linarith⟩
    · push Not at hneg
      by_cases hpos : ∃ p ∈ Metric.ball c r ∩ FREE, 0 < inner ℝ e (p - c)
      · obtain ⟨p₂, hp₂, hp₂_pos⟩ := hpos
        obtain ⟨ρ₂, hρ₂, hsub₂⟩ := halfplane_convex_of_seg_and_point hε_pos hv he'_ne he'_orth
          hconv hseg hp₂ (by rw [inner_neg_left]; linarith)
        refine Or.inr (Or.inl ⟨min r ρ₂, lt_min hr hρ₂,
          fun x hx => hsub₂ ⟨Metric.ball_subset_ball (min_le_right _ _) hx.1, by
            have hx2 : 0 < inner ℝ e (x - P_A) := hx.2
            change inner ℝ (-e) (x - c) ≤ 0; rw [inner_neg_left, hinner_shift]; linarith⟩,
          fun x hx hmem => by
            have hge := hneg x ⟨Metric.ball_subset_ball (min_le_left _ _) hx.1, hmem⟩
            have hx2 : inner ℝ e (x - P_A) < 0 := hx.2; rw [hinner_shift] at hge; linarith⟩)
      · push Not at hpos
        exact Or.inr (Or.inr ⟨r, hr,
          fun x hx hmem => by
            have hle := hpos x ⟨hx.1, hmem⟩; have hx2 : 0 < inner ℝ e (x - P_A) := hx.2
            rw [hinner_shift] at hle; linarith,
          fun x hx hmem => by
            have hge := hneg x ⟨hx.1, hmem⟩; have hx2 : inner ℝ e (x - P_A) < 0 := hx.2
            rw [hinner_shift] at hge; linarith⟩)
  · have hni_orth : ∀ n : EuclideanSpace ℝ (Fin 2),
        (∀ x ∈ Metric.ball c r, inner ℝ n (x - c) < 0 → x ∈ FREE) → inner ℝ n v = 0 := by
      intro n hsub; by_contra hne
      set ε := min (δ / 2) (r / (2 * ‖v‖))
      have hε_pos : 0 < ε := lt_min (by linarith) (by positivity)
      set s : ℝ := if inner ℝ n v < 0 then ε else -ε
      have hs_abs : |s| = ε := by dsimp [s]; split_ifs <;> simp [abs_of_pos hε_pos]
      have hs_inner : inner ℝ n (s • v) < 0 := by
        rw [inner_smul_right]; dsimp [s]; split_ifs with hlt
        · exact mul_neg_of_pos_of_neg hε_pos hlt
        · push Not at hlt
          exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hε_pos) (lt_of_le_of_ne hlt (Ne.symm hne))
      have hts_mem : t + s ∈ Set.Icc a 1 := by
        have hε_le : ε ≤ δ / 2 := min_le_left _ _
        have hδ1 : δ ≤ t - a := min_le_left _ _; have hδ2 : δ ≤ 1 - t := min_le_right _ _
        have hs_le := abs_le.mp (le_of_eq hs_abs)
        exact ⟨by linarith [hs_le.1], by linarith [hs_le.2]⟩
      have hpt : convexCombFrom P_A q (t + s) = c + s • v := by
        dsimp [c, v]; rw [convexCombFrom_eq_add_smul, convexCombFrom_eq_add_smul, add_smul]; abel
      have hpt_ball : c + s • v ∈ Metric.ball c r := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, hs_abs]
        have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * ‖v‖)).mp
          (min_le_right (δ / 2) (r / (2 * ‖v‖))); linarith
      let U := Metric.ball c r ∩ {x | inner ℝ n (x - c) < 0}
      exact (hfr_seg (t + s) hts_mem).2 (by
        rw [hpt]; refine mem_interior.mpr ⟨U, fun x hx => hsub x hx.1 hx.2, ?_,
          hpt_ball, by change inner ℝ n (c + s • v - c) < 0; simpa using hs_inner⟩
        exact Metric.isOpen_ball.inter (isOpen_lt
          (continuous_const.inner (continuous_id.sub continuous_const)) continuous_const))
    have hn1_orth : inner ℝ n₁ v = 0 := hni_orth n₁ fun x hx hlt => by
      by_contra hnot; have hm : x ∈ Metric.ball c r ∩ FREEᶜ := ⟨hx, hnot⟩
      rw [hwedge] at hm; linarith [hm.2.1]
    have hn2_orth : inner ℝ n₂ v = 0 := hni_orth n₂ fun x hx hlt => by
      by_contra hnot; have hm : x ∈ Metric.ball c r ∩ FREEᶜ := ⟨hx, hnot⟩
      rw [hwedge] at hm; linarith [hm.2.2]
    set c₁ := inner ℝ e n₁ / ‖e‖ ^ 2; set c₂ := inner ℝ e n₂ / ‖e‖ ^ 2
    have hn1_eq : n₁ = c₁ • e := eq_smul_of_inner_eq_zero hv he horth hn1_orth
    have hn2_eq : n₂ = c₂ • e := eq_smul_of_inner_eq_zero hv he horth hn2_orth
    have hmul : ∀ x, inner ℝ n₁ (x - c) = c₁ * inner ℝ e (x - P_A) ∧
        inner ℝ n₂ (x - c) = c₂ * inner ℝ e (x - P_A) := fun x =>
      ⟨by rw [hn1_eq, inner_smul_left, RCLike.conj_to_real, hinner_shift],
       by rw [hn2_eq, inner_smul_left, RCLike.conj_to_real, hinner_shift]⟩
    by_cases hpos : 0 < c₁ ∧ 0 < c₂
    · refine Or.inl ⟨r, hr, fun x hx => ?_, fun x hx => ?_⟩
      · by_contra hnot; have hm : x ∈ Metric.ball c r ∩ FREEᶜ := ⟨hx.1, hnot⟩
        rw [hwedge] at hm; have h1 : 0 < inner ℝ n₁ (x - c) := hm.2.1
        rw [(hmul x).1] at h1; have hx2 : inner ℝ e (x - P_A) < 0 := hx.2; nlinarith [hpos.1]
      · exact ((Set.ext_iff.mp hwedge x).mpr ⟨hx.1, by rw [(hmul x).1]; exact mul_pos hpos.1 hx.2,
          by rw [(hmul x).2]; exact mul_pos hpos.2 hx.2⟩).2
    · by_cases hneg : c₁ < 0 ∧ c₂ < 0
      · refine Or.inr (Or.inl ⟨r, hr, fun x hx => ?_, fun x hx => ?_⟩)
        · by_contra hnot; have hm : x ∈ Metric.ball c r ∩ FREEᶜ := ⟨hx.1, hnot⟩
          rw [hwedge] at hm; have h1 : 0 < inner ℝ n₁ (x - c) := hm.2.1
          rw [(hmul x).1] at h1; have hx2 : 0 < inner ℝ e (x - P_A) := hx.2; nlinarith [hneg.1]
        · exact ((Set.ext_iff.mp hwedge x).mpr ⟨hx.1,
            by rw [(hmul x).1]; exact mul_pos_of_neg_of_neg hneg.1 hx.2,
            by rw [(hmul x).2]; exact mul_pos_of_neg_of_neg hneg.2 hx.2⟩).2
      · exfalso
        exact hc_fr.2 (mem_interior.mpr ⟨Metric.ball c r, fun x hx => by
          by_contra hnot; have hm : x ∈ Metric.ball c r ∩ FREEᶜ := ⟨hx, hnot⟩
          rw [hwedge] at hm
          have h1 : 0 < c₁ * inner ℝ e (x - P_A) := by rw [← (hmul x).1]; exact hm.2.1
          have h2 : 0 < c₂ * inner ℝ e (x - P_A) := by rw [← (hmul x).2]; exact hm.2.2
          rcases lt_trichotomy (inner ℝ e (x - P_A)) 0 with hlt | heq | hgt
          · exact hneg ⟨by nlinarith, by nlinarith⟩
          · rw [heq, mul_zero] at h1; exact lt_irrefl 0 h1
          · exact hpos ⟨by nlinarith, by nlinarith⟩,
          Metric.isOpen_ball, Metric.mem_ball_self hr⟩)

private lemma subcase_B3_one_sided
    {FREE : Set (EuclideanSpace ℝ (Fin 2))} (hpoly : IsNonPinchedPolygonal FREE)
    {P_A q e : EuclideanSpace ℝ (Fin 2)} (hPA : P_A ∈ FREE) (hq_ne : q ≠ P_A)
    (hq_dir : DirectlyReachable FREE P_A q)
    (hq_cl : q ∈ closure (potentiallyReachableSet FREE P_A))
    (hnotFTP : ¬ IsStandardFTP FREE P_A q)
    {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1)
    (hint_seg : ∀ t ∈ Set.Ioo (0 : ℝ) a, convexCombFrom P_A q t ∈ interior FREE)
    (hfr_seg : ∀ t ∈ Set.Icc a 1, convexCombFrom P_A q t ∈ frontier FREE)
    (he_ne : e ≠ 0) (he_orth : inner ℝ e (q - P_A) = 0)
    (hside : ∀ t ∈ Set.Ioo a 1,
      ∃ r > 0, Metric.ball (convexCombFrom P_A q t) r ∩ {x | inner ℝ e (x - P_A) < 0} ⊆ FREE ∧
        Metric.ball (convexCombFrom P_A q t) r ∩ {x | 0 < inner ℝ e (x - P_A)} ⊆ FREEᶜ) :
    False := by
  set φ := convexCombFrom P_A q; set v := q - P_A
  have hv : v ≠ 0 := sub_ne_zero.mpr hq_ne
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have he_pos : 0 < ‖e‖ := norm_pos_iff.mpr he_ne
  have hinner_shift : ∀ (s : ℝ) (x : EuclideanSpace ℝ (Fin 2)),
      inner ℝ e (x - φ s) = inner ℝ e (x - P_A) := fun s x => by
    have hsub : x - φ s = (x - P_A) - s • v := by
      dsimp [φ, v]; rw [convexCombFrom_eq_add_smul]; abel
    rw [hsub, inner_sub_right, inner_smul_right, he_orth, mul_zero, sub_zero]
  have hside_le : ∀ t ∈ Set.Ioo a 1,
      ∃ r > 0, Metric.ball (φ t) r ∩ {x | inner ℝ e (x - P_A) ≤ 0} ⊆ FREE := fun t ht => by
    obtain ⟨r, hr, hneg, _⟩ := hside t ht
    refine ⟨r, hr, fun x hx => ?_⟩
    have hx2 : inner ℝ e (x - P_A) ≤ 0 := hx.2
    rcases lt_or_eq_of_le hx2 with hlt | heq
    · exact hneg ⟨hx.1, hlt⟩
    · have hseq : Filter.Tendsto (fun n : ℕ => x - ((1 : ℝ) / ((n : ℝ) + 1)) • e)
          Filter.atTop (𝓝 x) := by
        simpa using (tendsto_const_nhds (x := x)).sub
          ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul (tendsto_const_nhds (x := e)))
      refine hpoly.isClosed.mem_of_tendsto hseq ?_
      filter_upwards [hseq.eventually (Metric.isOpen_ball.mem_nhds hx.1)] with n hn
      refine hneg ⟨hn, ?_⟩
      change inner ℝ e (x - ((1 : ℝ) / ((n : ℝ) + 1)) • e - P_A) < 0
      rw [sub_right_comm, inner_sub_right, inner_smul_right, heq,
        real_inner_self_eq_norm_sq, zero_sub]
      nlinarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity, pow_pos he_pos 2]
  obtain ⟨r_A, hr_A, hball_A⟩ := exists_ball_inter_subset_directlyReachable hpoly hPA
  have hq_fr : q ∈ frontier FREE := by simpa [φ] using hfr_seg 1 ⟨le_of_lt ha1, le_rfl⟩
  have hq_local : ∃ r_q > 0, Convex ℝ (Metric.ball q r_q ∩ FREE) ∧
      ∀ y ∈ Metric.ball q r_q ∩ FREE, inner ℝ e (y - P_A) ≤ 0 := by
    rcases hpoly.local_corner q hq_fr with ⟨r_q, hr_q, hconv_q⟩ | ⟨r_q, hr_q, n₁, n₂, hwedge_q⟩
    · obtain ⟨t₀, ht₀, hφt₀_ball⟩ := exists_t0_near_right ha1 hr_q hv
      have hφt₀_free : φ t₀ ∈ FREE := by
        rw [← hpoly.isClosed.closure_eq]; exact (hfr_seg t₀ ⟨le_of_lt ht₀.1, le_of_lt ht₀.2⟩).1
      obtain ⟨ρ, hρ, _, hout⟩ := hside t₀ ht₀
      exact ⟨r_q, hr_q, hconv_q,
        convex_ball_inter_free_le_zero he_orth hρ hconv_q ⟨hφt₀_ball, hφt₀_free⟩ hout⟩
    · obtain ⟨t₀, ht₀, hφt₀_ball⟩ := exists_t0_near_right ha1 hr_q hv
      obtain ⟨ρ, hρ, _, hout⟩ := hside t₀ ht₀
      obtain ⟨η_max, hη_max_pos, hpert⟩ := wedge_perturb_out he_ne he_orth hρ hφt₀_ball hout
      have hwedge_pt : ∀ η ∈ Set.Ioo (0 : ℝ) η_max,
          0 < inner ℝ n₁ ((-(1 - t₀)) • v + η • e) ∧
          0 < inner ℝ n₂ ((-(1 - t₀)) • v + η • e) := fun η hη => by
        have hmem := hpert η hη; rw [hwedge_q] at hmem
        have hsub : φ t₀ + η • e - q = (-(1 - t₀)) • v + η • e := by
          dsimp [φ, v]; rw [convexCombFrom_eq_add_smul]; module
        exact ⟨by rw [← hsub]; exact hmem.2.1, by rw [← hsub]; exact hmem.2.2⟩
      have hn_orth : ∀ n : EuclideanSpace ℝ (Fin 2),
          (∀ η ∈ Set.Ioo (0 : ℝ) η_max, 0 < inner ℝ n ((-(1 - t₀)) • v + η • e)) →
          (∀ x ∈ Metric.ball q r_q, inner ℝ n (x - q) < 0 → x ∈ FREE) →
          inner ℝ n v = 0 := fun n hpos hsub =>
        le_antisymm (inner_nonpos_of_pos_eps (c := 1 - t₀) (by linarith [ht₀.2]) hη_max_pos hpos)
          (by by_contra hlt; push Not at hlt
              exact hnotFTP (isStandardFTP_of_halfspace_neg hq_dir hq_fr hr_q hv hlt hsub))
      have hn1_orth := hn_orth n₁ (fun η hη => (hwedge_pt η hη).1) fun x hx h => by
        by_contra hnot; have hm : x ∈ Metric.ball q r_q ∩ FREEᶜ := ⟨hx, hnot⟩
        rw [hwedge_q] at hm; linarith [hm.2.1]
      have hn2_orth := hn_orth n₂ (fun η hη => (hwedge_pt η hη).2) fun x hx h => by
        by_contra hnot; have hm : x ∈ Metric.ball q r_q ∩ FREEᶜ := ⟨hx, hnot⟩
        rw [hwedge_q] at hm; linarith [hm.2.2]
      set c₁ := inner ℝ e n₁ / ‖e‖ ^ 2; set c₂ := inner ℝ e n₂ / ‖e‖ ^ 2
      have hn1_eq : n₁ = c₁ • e := eq_smul_of_inner_eq_zero hv he_ne he_orth hn1_orth
      have hn2_eq : n₂ = c₂ • e := eq_smul_of_inner_eq_zero hv he_ne he_orth hn2_orth
      have hc_pos : 0 < c₁ ∧ 0 < c₂ := by
        have h := hwedge_pt (η_max / 2) ⟨by linarith, by linarith⟩
        rw [inner_add_right, inner_smul_right, inner_smul_right, hn1_orth, mul_zero, zero_add,
          inner_add_right, inner_smul_right, inner_smul_right, hn2_orth, mul_zero, zero_add,
          hn1_eq, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
          hn2_eq, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq] at h
        have hfac : 0 < η_max / 2 * ‖e‖ ^ 2 := by positivity
        exact ⟨by nlinarith [h.1], by nlinarith [h.2]⟩
      have hmul_q : ∀ x, inner ℝ n₁ (x - q) = c₁ * inner ℝ e (x - P_A) ∧
          inner ℝ n₂ (x - q) = c₂ * inner ℝ e (x - P_A) := fun x =>
        ⟨by rw [hn1_eq, inner_smul_left, RCLike.conj_to_real,
              show q = φ 1 by simp [φ], hinner_shift 1 x],
         by rw [hn2_eq, inner_smul_left, RCLike.conj_to_real,
              show q = φ 1 by simp [φ], hinner_shift 1 x]⟩
      have hfree_eq : Metric.ball q r_q ∩ FREE =
          Metric.ball q r_q ∩ {x | inner ℝ e (x - P_A) ≤ 0} := by
        ext x; constructor
        · intro hx; refine ⟨hx.1, ?_⟩; change inner ℝ e (x - P_A) ≤ 0
          by_contra hgt; push Not at hgt
          exact ((Set.ext_iff.mp hwedge_q x).mpr ⟨hx.1,
            by rw [(hmul_q x).1]; exact mul_pos hc_pos.1 hgt,
            by rw [(hmul_q x).2]; exact mul_pos hc_pos.2 hgt⟩).2 hx.2
        · intro hx; refine ⟨hx.1, ?_⟩; by_contra hnot
          have hm : x ∈ Metric.ball q r_q ∩ FREEᶜ := ⟨hx.1, hnot⟩
          rw [hwedge_q] at hm; have h1 : 0 < inner ℝ n₁ (x - q) := hm.2.1
          rw [(hmul_q x).1] at h1; have hx2 : inner ℝ e (x - P_A) ≤ 0 := hx.2; nlinarith [hc_pos.1]
      refine ⟨r_q, hr_q, ?_, fun y hy => by rw [hfree_eq] at hy; exact hy.2⟩
      rw [hfree_eq]
      refine (convex_ball q r_q).inter fun x hx y hy a₁ a₂ ha₁ ha₂ hsum => ?_
      have hsub : (a₁ • x + a₂ • y) - P_A = a₁ • (x - P_A) + a₂ • (y - P_A) := by
        rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hsum, one_smul]
      change inner ℝ e ((a₁ • x + a₂ • y) - P_A) ≤ 0
      rw [hsub, inner_add_right, inner_smul_right, inner_smul_right]
      have hx' : inner ℝ e (x - P_A) ≤ 0 := hx; have hy' : inner ℝ e (y - P_A) ≤ 0 := hy
      nlinarith
  obtain ⟨r_q, hr_q, hconv_q, hq_le0⟩ := hq_local
  have exists_half_tube : ∀ {s₁ s₂ : ℝ}, a < s₁ → s₁ ≤ s₂ → s₂ < 1 →
      ∃ δ > 0, ∀ t ∈ Set.Icc s₁ s₂, ∀ x, dist x (φ t) < δ →
        inner ℝ e (x - P_A) ≤ 0 → x ∈ FREE := by
    intro s₁ s₂ hs₁ _ hs₂; classical
    choose rad hrad_pos hrad_sub using fun (t : Set.Icc s₁ s₂) =>
      hside_le t.1 ⟨lt_of_lt_of_le hs₁ t.2.1, lt_of_le_of_lt t.2.2 hs₂⟩
    obtain ⟨δ, hδ, htube⟩ := exists_tube_of_compact_Icc
      (U := ⋃ t : Set.Icc s₁ s₂, Metric.ball (φ t.1) (rad t))
      (isOpen_iUnion fun _ => Metric.isOpen_ball) (P_A := P_A) (q := q) (s₁ := s₁) (s₂ := s₂)
      fun t ht => Set.mem_iUnion.mpr ⟨⟨t, ht⟩, Metric.mem_ball_self (hrad_pos ⟨t, ht⟩)⟩
    exact ⟨δ, hδ, fun t ht x hx_dist hx_le =>
      let ⟨u, hu⟩ := Set.mem_iUnion.mp (htube t ht x hx_dist); hrad_sub u ⟨hu, hx_le⟩⟩
  rcases eq_or_lt_of_le ha0 with rfl | ha_pos
  · set t₁ := min (1 / 3) (r_A / (4 * ‖v‖)); set t₂ := max (2 / 3) (1 - r_q / (4 * ‖v‖))
    have ht₁_pos : 0 < t₁ := lt_min (by norm_num) (by positivity)
    have ht₂_lt : t₂ < 1 := max_lt (by norm_num)
      (by linarith [div_pos hr_q (mul_pos (by norm_num : (0 : ℝ) < 4) hv_pos)])
    have ht₁_lt : t₁ < t₂ := by
      have h1 : t₁ ≤ 1 / 3 := min_le_left _ _; have h2 : 2 / 3 ≤ t₂ := le_max_left _ _; linarith
    obtain ⟨δ, hδ, htube⟩ := exists_half_tube ht₁_pos (le_of_lt ht₁_lt) ht₂_lt
    set r' := min r_q (min δ (min (r_A / 2) (r_q / 2)))
    have hr' : 0 < r' := lt_min hr_q (lt_min hδ (lt_min (by positivity) (by positivity)))
    exact not_mem_closure_of_mid_and_convex_end (r' := r') hv hr' (min_le_left _ _)
      (by simp only [r', min_le_iff, le_refl, true_or, or_true])
      (by simp only [r', min_le_iff, le_refl, or_true])
      ht₁_pos ht₁_lt ht₂_lt (min_le_right _ _)
      (by linarith [le_max_right (2 / 3 : ℝ) (1 - r_q / (4 * ‖v‖))]) hball_A hconv_q
      (fun y hy t ht => htube t ht _
        (lt_of_le_of_lt (dist_convexCombFrom_le ⟨by linarith [ht.1], by linarith [ht.2]⟩)
          (lt_of_lt_of_le (Metric.mem_ball.mp hy.1)
            (by simp only [r', min_le_iff, le_refl, true_or, or_true])))
        (by rw [convexCombFrom_eq_add_smul, add_sub_cancel_left, inner_smul_right]
            exact mul_nonpos_of_nonneg_of_nonpos (by linarith [ht.1])
              (hq_le0 y ⟨Metric.ball_subset_ball (min_le_left _ _) hy.1, hy.2⟩))) hq_cl
  · have ha_fr : φ a ∈ frontier FREE := hfr_seg a ⟨le_rfl, le_of_lt ha1⟩
    have ha_local : ∃ r_a > 0, (Convex ℝ (Metric.ball (φ a) r_a ∩ FREE)) ∨
        (Metric.ball (φ a) r_a ∩ {x | inner ℝ e (x - P_A) ≤ 0} ⊆ FREE) := by
      rcases hpoly.local_corner (φ a) ha_fr with
        ⟨r_a, hr_a, hconv_a⟩ | ⟨r_a, hr_a, n₁, n₂, hwedge_a⟩
      · exact ⟨r_a, hr_a, Or.inl hconv_a⟩
      · refine ⟨r_a, hr_a, Or.inr ?_⟩
        set t₀ := min ((a + 1) / 2) (a + r_a / (2 * ‖v‖))
        have ht₀_gt : a < t₀ :=
          lt_min (by linarith) (by linarith [div_pos hr_a (mul_pos two_pos hv_pos)])
        have ht₀_lt : t₀ < 1 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
        have hφt₀_ball : φ t₀ ∈ Metric.ball (φ a) r_a := by
          rw [Metric.mem_ball, dist_eq_norm, show φ t₀ - φ a = (t₀ - a) • v by
            dsimp [φ, v]; rw [convexCombFrom_eq_add_smul, convexCombFrom_eq_add_smul]; module,
            norm_smul, Real.norm_of_nonneg (by linarith)]
          have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * ‖v‖)).mp
            (by linarith [min_le_right ((a + 1) / 2) (a + r_a / (2 * ‖v‖))] :
              t₀ - a ≤ r_a / (2 * ‖v‖)); linarith
        have hφt₀_free : φ t₀ ∈ FREE := by
          rw [← hpoly.isClosed.closure_eq]; exact (hfr_seg t₀ ⟨le_of_lt ht₀_gt, le_of_lt ht₀_lt⟩).1
        obtain ⟨ρ, hρ, _, hout⟩ := hside t₀ ⟨ht₀_gt, ht₀_lt⟩
        obtain ⟨η_max, hη_max_pos, hpert⟩ := wedge_perturb_out he_ne he_orth hρ hφt₀_ball hout
        have hwedge_pt : ∀ η ∈ Set.Ioo (0 : ℝ) η_max,
            0 < inner ℝ n₁ ((t₀ - a) • v + η • e) ∧
            0 < inner ℝ n₂ ((t₀ - a) • v + η • e) := fun η hη => by
          have hmem := hpert η hη; rw [hwedge_a] at hmem
          have hsub : φ t₀ + η • e - φ a = (t₀ - a) • v + η • e := by
            dsimp [φ, v]; rw [convexCombFrom_eq_add_smul, convexCombFrom_eq_add_smul]; module
          exact ⟨by rw [← hsub]; exact hmem.2.1, by rw [← hsub]; exact hmem.2.2⟩
        have hn_ge0 : ∀ n : EuclideanSpace ℝ (Fin 2),
            (∀ η ∈ Set.Ioo (0 : ℝ) η_max, 0 < inner ℝ n ((t₀ - a) • v + η • e)) →
            0 ≤ inner ℝ n v := fun n hpos => by
          have h := inner_nonpos_of_pos_eps (v := -v) (e := e) (n := n) (c := t₀ - a)
            (sub_pos.mpr ht₀_gt) hη_max_pos fun η hη => by
              rw [show (-(t₀ - a)) • (-v) = (t₀ - a) • v by module]; exact hpos η hη
          rw [inner_neg_right] at h; linarith
        have horth_one : inner ℝ n₁ v = 0 ∨ inner ℝ n₂ v = 0 := by
          rcases eq_or_lt_of_le (hn_ge0 n₁ fun η hη => (hwedge_pt η hη).1) with h1 | h1
          · exact Or.inl h1.symm
          · rcases eq_or_lt_of_le (hn_ge0 n₂ fun η hη => (hwedge_pt η hη).2) with h2 | h2
            · exact Or.inr h2.symm
            · exfalso
              have hsub : φ t₀ - φ a = (t₀ - a) • v := by
                dsimp [φ, v]; rw [convexCombFrom_eq_add_smul, convexCombFrom_eq_add_smul]; module
              exact ((Set.ext_iff.mp hwedge_a (φ t₀)).mpr ⟨hφt₀_ball,
                by rw [hsub, inner_smul_right]; exact mul_pos (by linarith) h1,
                by rw [hsub, inner_smul_right]; exact mul_pos (by linarith) h2⟩).2 hφt₀_free
        intro x hx; by_contra hnot
        have hm : x ∈ Metric.ball (φ a) r_a ∩ FREEᶜ := ⟨hx.1, hnot⟩
        rw [hwedge_a] at hm; have hx2 : inner ℝ e (x - P_A) ≤ 0 := hx.2
        have hstep : ∀ n : EuclideanSpace ℝ (Fin 2), inner ℝ n v = 0 →
            0 < inner ℝ n ((t₀ - a) • v + (η_max / 2) • e) → 0 < inner ℝ n (x - φ a) → False :=
          fun n h0 hpos hm_n => by
            have hn_eq := eq_smul_of_inner_eq_zero hv he_ne he_orth h0
            rw [inner_add_right, inner_smul_right, inner_smul_right, h0, mul_zero, zero_add,
              hn_eq, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq] at hpos
            have hc_pos : 0 < inner ℝ e n / ‖e‖ ^ 2 := by
              nlinarith [show 0 < η_max / 2 * ‖e‖ ^ 2 by positivity]
            rw [hn_eq, inner_smul_left, RCLike.conj_to_real, hinner_shift a x] at hm_n
            nlinarith [hc_pos]
        have hmid_pt := hwedge_pt (η_max / 2) ⟨by linarith, by linarith⟩
        rcases horth_one with h1 | h2
        · exact hstep n₁ h1 hmid_pt.1 hm.2.1
        · exact hstep n₂ h2 hmid_pt.2 hm.2.2
    obtain ⟨r_a, hr_a, ha_case⟩ := ha_local
    set t₁ := min (a / 3) (r_A / (4 * ‖v‖)); set t_L := max (2 * a / 3) (a - r_a / (4 * ‖v‖))
    set t_R := min (a + (1 - a) / 3) (a + r_a / (4 * ‖v‖))
    set t₂ := max (a + 2 * (1 - a) / 3) (1 - r_q / (4 * ‖v‖))
    have ht₁_pos : 0 < t₁ := lt_min (by linarith) (by positivity)
    have ht₁_lt_L : t₁ < t_L := by
      have h1 : t₁ ≤ a / 3 := min_le_left _ _; have h2 : 2 * a / 3 ≤ t_L := le_max_left _ _
      linarith
    have htL_lt_a : t_L < a :=
      max_lt (by linarith) (by linarith [div_pos hr_a (mul_pos (by norm_num : (0 : ℝ) < 4) hv_pos)])
    have ha_lt_tR : a < t_R :=
      lt_min (by linarith) (by linarith [div_pos hr_a (mul_pos (by norm_num : (0 : ℝ) < 4) hv_pos)])
    have htR_lt_t₂ : t_R < t₂ := by
      have h1 : t_R ≤ a + (1 - a) / 3 := min_le_left _ _
      have h2 : a + 2 * (1 - a) / 3 ≤ t₂ := le_max_left _ _; linarith
    have ht₂_lt1 : t₂ < 1 :=
      max_lt (by linarith) (by linarith [div_pos hr_q (mul_pos (by norm_num : (0 : ℝ) < 4) hv_pos)])
    obtain ⟨δ₁, hδ₁, htube₁⟩ := exists_tube_of_compact_Icc isOpen_interior (P_A := P_A) (q := q)
      (s₁ := t₁) (s₂ := t_L) fun t ht =>
        hint_seg t ⟨lt_of_lt_of_le ht₁_pos ht.1, lt_of_le_of_lt ht.2 htL_lt_a⟩
    obtain ⟨δ₂, hδ₂, htube₂⟩ := exists_half_tube ha_lt_tR (le_of_lt htR_lt_t₂) ht₂_lt1
    set r' := min (min r_q (min δ₁ δ₂)) (min (r_A / 2) (min (r_a / 2) (r_q / 2)))
    have hr'_pos : 0 < r' := lt_min (lt_min hr_q (lt_min hδ₁ hδ₂))
      (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
    have hr'_rq : r' ≤ r_q := by simp only [r', min_le_iff, le_refl, true_or]
    have hr'_δ₁ : r' ≤ δ₁ := by simp only [r', min_le_iff, le_refl, true_or, or_true]
    have hr'_δ₂ : r' ≤ δ₂ := by simp only [r', min_le_iff, le_refl, true_or, or_true]
    have hr'_rA : r' ≤ r_A / 2 := by simp only [r', min_le_iff, le_refl, true_or, or_true]
    have hr'_ra : r' ≤ r_a / 2 := by simp only [r', min_le_iff, le_refl, true_or, or_true]
    have hr'_rq2 : r' ≤ r_q / 2 := by simp only [r', min_le_iff, le_refl, or_true]
    refine not_mem_closure_of_mid_and_convex_end (r' := r') hv hr'_pos hr'_rq hr'_rA hr'_rq2 ht₁_pos
      (by linarith) ht₂_lt1 (min_le_right _ _)
      (by linarith [le_max_right (a + 2 * (1 - a) / 3) (1 - r_q / (4 * ‖v‖))]) hball_A hconv_q
      (fun y hy t ht => ?_) hq_cl
    have hy_le0 : inner ℝ e (y - P_A) ≤ 0 :=
      hq_le0 y ⟨Metric.ball_subset_ball hr'_rq hy.1, hy.2⟩
    have hy_dist : dist y q < r' := Metric.mem_ball.mp hy.1
    have hseg1 : ∀ s ∈ Set.Icc t₁ t_L, convexCombFrom P_A y s ∈ FREE := fun s hs =>
      interior_subset (htube₁ s hs _ (lt_of_le_of_lt
        (dist_convexCombFrom_le ⟨by linarith [hs.1], by linarith [hs.2]⟩)
        (lt_of_lt_of_le hy_dist hr'_δ₁)))
    have hseg2 : ∀ s ∈ Set.Icc t_R t₂, convexCombFrom P_A y s ∈ FREE := fun s hs =>
      htube₂ s hs _ (lt_of_le_of_lt
        (dist_convexCombFrom_le ⟨by linarith [hs.1], by linarith [hs.2]⟩)
        (lt_of_lt_of_le hy_dist hr'_δ₂))
        (by rw [convexCombFrom_eq_add_smul, add_sub_cancel_left, inner_smul_right]
            exact mul_nonpos_of_nonneg_of_nonpos (by linarith [hs.1]) hy_le0)
    by_cases h2 : t ≤ t_L
    · exact hseg1 t ⟨ht.1, h2⟩
    · by_cases h3 : t ≤ t_R
      · have hnear_a : ∀ s ∈ Set.Icc (0 : ℝ) 1, |s - a| ≤ r_a / (4 * ‖v‖) →
            convexCombFrom P_A y s ∈ Metric.ball (φ a) r_a := fun s hs habs => by
          rw [Metric.mem_ball]
          have hd1 : dist (convexCombFrom P_A y s) (φ s) < r_a / 2 :=
            lt_of_le_of_lt (dist_convexCombFrom_le hs) (lt_of_lt_of_le hy_dist hr'_ra)
          have hd2 : dist (φ s) (φ a) < r_a / 2 := by
            rw [dist_eq_norm, show φ s - φ a = (s - a) • v by
              dsimp [φ, v]; rw [convexCombFrom_eq_add_smul, convexCombFrom_eq_add_smul]; module,
              norm_smul, Real.norm_eq_abs]
            have := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * ‖v‖)).mp habs; linarith
          linarith [dist_triangle (convexCombFrom P_A y s) (φ s) (φ a)]
        have hzL_ball : convexCombFrom P_A y t_L ∈ Metric.ball (φ a) r_a ∩ FREE :=
          ⟨hnear_a t_L ⟨by linarith, by linarith⟩ (by
            rw [abs_of_neg (by linarith)]
            linarith [le_max_right (2 * a / 3) (a - r_a / (4 * ‖v‖))]),
           hseg1 t_L ⟨le_of_lt ht₁_lt_L, le_rfl⟩⟩
        have hzR_ball : convexCombFrom P_A y t_R ∈ Metric.ball (φ a) r_a ∩ FREE :=
          ⟨hnear_a t_R ⟨by linarith, by linarith⟩ (by
            rw [abs_of_pos (by linarith)]
            linarith [min_le_right (a + (1 - a) / 3) (a + r_a / (4 * ‖v‖))]),
           hseg2 t_R ⟨le_rfl, le_of_lt htR_lt_t₂⟩⟩
        have hmem_seg := mem_segment_convexCombFrom_Icc (P_A := P_A) (y := y)
          (by linarith : t_L < t_R) ⟨le_of_not_ge h2, h3⟩
        rcases ha_case with hconv_a | hhalf_a
        · exact (hconv_a.segment_subset hzL_ball hzR_ball hmem_seg).2
        · refine hhalf_a ⟨(convex_ball (φ a) r_a).segment_subset hzL_ball.1 hzR_ball.1 hmem_seg, ?_⟩
          change inner ℝ e (convexCombFrom P_A y t - P_A) ≤ 0
          rw [convexCombFrom_eq_add_smul, add_sub_cancel_left, inner_smul_right]
          exact mul_nonpos_of_nonneg_of_nonpos (by linarith [ht.1]) hy_le0
      · exact hseg2 t ⟨le_of_not_ge h3, ht.2⟩

private lemma subcase_B3_both_out
    {FREE : Set (EuclideanSpace ℝ (Fin 2))} (hpoly : IsNonPinchedPolygonal FREE)
    {P_A q : EuclideanSpace ℝ (Fin 2)} (hq_ne : q ≠ P_A)
    (hq_dir : DirectlyReachable FREE P_A q)
    (hq_cl : q ∈ closure (potentiallyReachableSet FREE P_A))
    {a : ℝ} (ha1 : a < 1)
    (hfr_seg : ∀ t ∈ Set.Icc a 1, convexCombFrom P_A q t ∈ frontier FREE)
    (hboth : ∀ t ∈ Set.Ioo a 1, ∃ r > 0,
      Metric.ball (convexCombFrom P_A q t) r ∩ {x | 0 < inner ℝ (perpVec (q - P_A)) (x - P_A)} ⊆
        FREEᶜ ∧
      Metric.ball (convexCombFrom P_A q t) r ∩ {x | inner ℝ (perpVec (q - P_A)) (x - P_A) < 0} ⊆
        FREEᶜ) :
    False := by
  set φ := convexCombFrom P_A q; set v := q - P_A; set e := perpVec v
  have hv : v ≠ 0 := sub_ne_zero.mpr hq_ne
  have he : e ≠ 0 := by rw [← norm_ne_zero_iff, norm_perpVec]; exact norm_ne_zero_iff.mpr hv
  have horth : inner ℝ e v = 0 := inner_perpVec_self v
  have hq_fr : q ∈ frontier FREE := by simpa [φ] using hfr_seg 1 ⟨le_of_lt ha1, le_rfl⟩
  rcases hpoly.local_corner q hq_fr with ⟨r_q, hr_q, hconv_q⟩ | ⟨r_q, hr_q, n₁, n₂, hwedge_q⟩
  · set r' := min r_q (‖v‖ / 2); have hr'_pos : 0 < r' := lt_min hr_q (by positivity)
    obtain ⟨t₀, ht₀, hφt₀_ball'⟩ := exists_t0_near_right ha1 hr'_pos hv
    have hφt₀_mem : φ t₀ ∈ Metric.ball q r_q ∩ FREE :=
      ⟨Metric.ball_subset_ball (min_le_left _ _) hφt₀_ball',
        by rw [← hpoly.isClosed.closure_eq]; exact (hfr_seg t₀ ⟨le_of_lt ht₀.1, le_of_lt ht₀.2⟩).1⟩
    obtain ⟨ρ, hρ, hout_pos, hout_neg⟩ := hboth t₀ ht₀
    have hle_pos := convex_ball_inter_free_le_zero horth hρ hconv_q hφt₀_mem hout_pos
    have hle_neg := convex_ball_inter_free_le_zero (e := -e)
      (by rw [inner_neg_left, horth, neg_zero]) hρ hconv_q hφt₀_mem fun x hx =>
        hout_neg ⟨hx.1, by have h : 0 < inner ℝ (-e) (x - P_A) := hx.2
                           rw [inner_neg_left] at h; change inner ℝ e _ < 0; linarith⟩
    have hline : ∀ y ∈ Metric.ball q r' ∩ FREE, inner ℝ e (y - P_A) = 0 := fun y hy => by
      have hy_rq : y ∈ Metric.ball q r_q ∩ FREE :=
        ⟨Metric.ball_subset_ball (min_le_left _ _) hy.1, hy.2⟩
      have h1 := hle_pos y hy_rq; have h2 := hle_neg y hy_rq; rw [inner_neg_left] at h2; linarith
    refine not_mem_closure_potentiallyReachable_of_ball ⟨r', hr'_pos, fun y hy => ?_⟩ hq_cl
    set s := inner ℝ v (y - P_A) / ‖v‖ ^ 2
    have hy_eq : y = φ s := by
      have hdecomp := ortho_decomp_fin2 hv he horth (y - P_A)
      rw [hline y hy, zero_div, zero_smul, add_zero] at hdecomp
      dsimp [φ, v, s]; rw [convexCombFrom_eq_add_smul, ← hdecomp]; abel
    have hs_pos : 0 < s := by
      have hdist : dist y q < ‖v‖ / 2 := lt_of_lt_of_le (Metric.mem_ball.mp hy.1) (min_le_right _ _)
      rw [hy_eq, dist_eq_norm, show φ s - q = (s - 1) • v by
        dsimp [φ, v]; rw [convexCombFrom_eq_add_smul]; module, norm_smul, Real.norm_eq_abs] at hdist
      linarith [(abs_lt.mp (by nlinarith [abs_nonneg (s - 1), norm_pos_iff.mpr hv] :
        |s - 1| < 1 / 2)).1]
    rw [mem_directlyReachableSet_iff, directlyReachable_def]; intro u hu
    rw [hy_eq, convexCombFrom_comp]
    by_cases hus : u * s ≤ 1
    · exact directlyReachable_apply hq_dir ⟨mul_nonneg hu.1 (le_of_lt hs_pos), hus⟩
    · push Not at hus; have hs_gt1 : 1 < s := by nlinarith [hu.2]
      refine (hconv_q.segment_subset
        ⟨Metric.mem_ball_self hr_q, by rw [← hpoly.isClosed.closure_eq]; exact hq_fr.1⟩
        ⟨Metric.ball_subset_ball (min_le_left _ _) hy.1, hy.2⟩
        (mem_segment_iff_convexCombFrom.mpr ⟨(u * s - 1) / (s - 1),
          ⟨div_nonneg (by linarith) (by linarith),
            (div_le_one (by linarith)).mpr (by nlinarith [hu.2])⟩, ?_⟩)).2
      rw [hy_eq]; dsimp [φ]
      rw [convexCombFrom_eq_add_smul, convexCombFrom_eq_add_smul, convexCombFrom_eq_add_smul,
        show P_A + s • (q - P_A) - q = (s - 1) • (q - P_A) by module, smul_smul,
        div_mul_cancel₀ _ (by linarith : s - 1 ≠ 0)]; module
  · obtain ⟨t₀, ht₀, hφt₀_ball⟩ := exists_t0_near_right ha1 hr_q hv
    have hφt₀_free : φ t₀ ∈ FREE := by
      rw [← hpoly.isClosed.closure_eq]; exact (hfr_seg t₀ ⟨le_of_lt ht₀.1, le_of_lt ht₀.2⟩).1
    obtain ⟨ρ, hρ, hout_pos, hout_neg⟩ := hboth t₀ ht₀
    obtain ⟨η₁, hη₁, hpert_pos⟩ := wedge_perturb_out he horth hρ hφt₀_ball hout_pos
    obtain ⟨η₂, hη₂, hpert_neg⟩ := wedge_perturb_out (e := -e) (neg_ne_zero.mpr he)
      (by rw [inner_neg_left, horth, neg_zero]) hρ hφt₀_ball fun x hx =>
        hout_neg ⟨hx.1, by have h : 0 < inner ℝ (-e) (x - P_A) := hx.2
                           rw [inner_neg_left] at h; change inner ℝ e _ < 0; linarith⟩
    set η := min η₁ η₂ / 2; have hη_pos : 0 < η := by positivity
    have hη_lt : η < min η₁ η₂ := by dsimp [η]; linarith [lt_min hη₁ hη₂]
    have hplus_out := hpert_pos η ⟨hη_pos, lt_of_lt_of_le hη_lt (min_le_left η₁ η₂)⟩
    have hminus_out := hpert_neg η ⟨hη_pos, lt_of_lt_of_le hη_lt (min_le_right η₁ η₂)⟩
    rw [hwedge_q] at hplus_out hminus_out
    have hmid_pos : ∀ n : EuclideanSpace ℝ (Fin 2), 0 < inner ℝ n (φ t₀ + η • e - q) →
        0 < inner ℝ n (φ t₀ + η • (-e) - q) → 0 < inner ℝ n (φ t₀ - q) := fun n h1 h2 => by
      have hlin : inner ℝ n (φ t₀ + η • e - q) + inner ℝ n (φ t₀ + η • (-e) - q) =
          2 * inner ℝ n (φ t₀ - q) := by
        rw [← inner_add_right, show (φ t₀ + η • e - q) + (φ t₀ + η • (-e) - q) =
          (2 : ℝ) • (φ t₀ - q) by module, inner_smul_right]
      linarith
    have hmid_out : φ t₀ ∈ Metric.ball q r_q ∩ FREEᶜ := by
      rw [hwedge_q]
      exact ⟨hφt₀_ball, hmid_pos n₁ hplus_out.2.1 hminus_out.2.1,
        hmid_pos n₂ hplus_out.2.2 hminus_out.2.2⟩
    exact hmid_out.2 hφt₀_free

/-- Boundary separation theorem for non-pinched polygonal free spaces: every point on the
separation boundary `F_1 ∩ closure F_2` between the directly reachable set `F_1` and the
potentially reachable set `F_2` lies on the chord extension of a standard FTP. -/
theorem IsNonPinchedPolygonal.boundary_separation
    {FREE : Set (EuclideanSpace ℝ (Fin 2))} (hpoly : IsNonPinchedPolygonal FREE)
    {P_A : EuclideanSpace ℝ (Fin 2)} (hPA : P_A ∈ FREE) :
    directlyReachableSet FREE P_A ∩ closure (potentiallyReachableSet FREE P_A) ⊆
      ⋃ P_T ∈ {P | IsStandardFTP FREE P_A P}, EuclideanGeometry.chordExtension FREE P_T P_A := by
  intro q ⟨hq_dir_mem, hq_cl⟩
  have hq_dir : DirectlyReachable FREE P_A q := mem_directlyReachableSet_iff.mp hq_dir_mem
  obtain ⟨r_A, hr_A, hball_A⟩ := exists_ball_inter_subset_directlyReachable hpoly hPA
  have hq_ne : q ≠ P_A := fun hEq => by
    subst hEq; exact not_mem_closure_potentiallyReachable_of_ball ⟨r_A, hr_A, hball_A⟩ hq_cl
  set φ := convexCombFrom P_A q; set v := q - P_A
  have hv : v ≠ 0 := sub_ne_zero.mpr hq_ne
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let S : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | φ t ∈ frontier FREE}
  have hS_cl : IsClosed S :=
    isClosed_Icc.inter (isClosed_frontier.preimage (continuous_convexCombFrom P_A q))
  by_cases hSubA : ∃ t₀ ∈ Set.Ioo (0 : ℝ) 1, t₀ ∈ S ∧ ∃ ε > 0, ∀ t ∈ Set.Ioo t₀ (t₀ + ε), t ∉ S
  · obtain ⟨t₀, ht₀, ht₀S, ε, hε, hclear⟩ := hSubA
    set P_T := φ t₀
    have hPT_seg : P_T ∈ segment ℝ P_A q :=
      mem_segment_iff_convexCombFrom.mpr ⟨t₀, ⟨le_of_lt ht₀.1, le_of_lt ht₀.2⟩, rfl⟩
    have hFTP : IsStandardFTP FREE P_A P_T := by
      refine ⟨directlyReachable_of_mem_segment hq_dir hPT_seg, ht₀S.2,
        min (1 / t₀ - 1) (ε / t₀), lt_min (by linarith [(one_lt_div ht₀.1).mpr ht₀.2])
          (div_pos hε ht₀.1), fun s hs => ?_⟩
      have hst_gt : t₀ < s * t₀ := by nlinarith [hs.1, ht₀.1]
      have hst_lt1 : s * t₀ < 1 := by
        have hs1 : s < 1 / t₀ := by linarith [hs.2, min_le_left (1 / t₀ - 1) (ε / t₀)]
        linarith [(lt_div_iff₀ ht₀.1).mp hs1]
      have hst_ltε : s * t₀ < t₀ + ε := by
        have hs2 : s < 1 + ε / t₀ := by linarith [hs.2, min_le_right (1 / t₀ - 1) (ε / t₀)]
        have hmul := mul_lt_mul_of_pos_right hs2 ht₀.1
        rw [add_mul, one_mul, div_mul_cancel₀ ε (ne_of_gt ht₀.1)] at hmul; exact hmul
      have hst_mem : s * t₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht₀.1], le_of_lt hst_lt1⟩
      rw [show convexCombFrom P_A P_T s = φ (s * t₀) from convexCombFrom_comp P_A q t₀ s]
      exact ⟨directlyReachable_of_mem_segment hq_dir
        (mem_segment_iff_convexCombFrom.mpr ⟨s * t₀, hst_mem, rfl⟩),
        fun hfr => hclear (s * t₀) ⟨hst_gt, hst_ltε⟩ ⟨hst_mem, hfr⟩⟩
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    exact ⟨P_T, hFTP, EuclideanGeometry.mem_chordExtension_iff.mpr
      ⟨hPT_seg, (directlyReachable_iff_visibleIn.mp hq_dir).segment_subset⟩⟩
  · have hupward : ∀ t₀ ∈ S ∩ Set.Ioo (0 : ℝ) 1, ∀ u ∈ Set.Ioc t₀ 1, u ∈ S := by
      intro t₀ ⟨ht₀S, ht₀_oo⟩ u hu; by_contra hu_not
      let Su : Set ℝ := S ∩ Set.Icc t₀ u
      have hSu_bdd : BddAbove Su := ⟨u, fun _ hx => hx.2.2⟩
      set m := sSup Su
      have hm_mem : m ∈ Su :=
        (hS_cl.inter isClosed_Icc).csSup_mem ⟨t₀, ht₀S, le_rfl, le_of_lt hu.1⟩ hSu_bdd
      have hm_lt : m < u := lt_of_le_of_ne hm_mem.2.2 fun hEq => hu_not (hEq ▸ hm_mem.1)
      exact hSubA ⟨m, ⟨lt_of_lt_of_le ht₀_oo.1 hm_mem.2.1, lt_of_lt_of_le hm_lt hu.2⟩,
        hm_mem.1, u - m, sub_pos.mpr hm_lt, fun t ht htS => by
          linarith [le_csSup hSu_bdd ⟨htS, le_trans hm_mem.2.1 (le_of_lt ht.1),
            le_of_lt (by linarith [ht.2])⟩, ht.1]⟩
    have hmem_int_of_notS : ∀ {t : ℝ}, t ∈ Set.Icc (0 : ℝ) 1 → t ∉ S → φ t ∈ interior FREE := by
      intro t ht hnot; by_contra hnot_int
      exact hnot ⟨ht, by rw [hpoly.isClosed.closure_eq]; exact directlyReachable_apply hq_dir ht,
        hnot_int⟩
    by_cases hSne : (S ∩ Set.Ioo (0 : ℝ) 1).Nonempty
    · by_cases hqFTP : IsStandardFTP FREE P_A q
      · simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
        exact ⟨q, hqFTP, EuclideanGeometry.mem_chordExtension_self_iff.mpr
          (directlyReachable_iff_visibleIn.mp hq_dir)⟩
      · exfalso
        set a := sInf (S ∩ Set.Ioo (0 : ℝ) 1)
        have hbdd : BddBelow (S ∩ Set.Ioo (0 : ℝ) 1) := ⟨0, fun _ hx => le_of_lt hx.2.1⟩
        have ha0 : 0 ≤ a := le_csInf hSne fun _ hx => le_of_lt hx.2.1
        have ha1 : a < 1 := by
          obtain ⟨t₀, ht₀⟩ := hSne; exact lt_of_le_of_lt (csInf_le hbdd ht₀) ht₀.2.2
        have hint_seg : ∀ t ∈ Set.Ioo (0 : ℝ) a, φ t ∈ interior FREE := fun t ht =>
          hmem_int_of_notS ⟨le_of_lt ht.1, le_of_lt (lt_trans ht.2 ha1)⟩ fun htS =>
            not_le.mpr ht.2 (csInf_le hbdd ⟨htS, ht.1, lt_trans ht.2 ha1⟩)
        have hIoc_S : ∀ t ∈ Set.Ioc a 1, t ∈ S := fun t ht => by
          obtain ⟨t₀, ht₀, ht₀_lt⟩ := exists_lt_of_csInf_lt hSne ht.1
          exact hupward t₀ ht₀ t ⟨ht₀_lt, ht.2⟩
        have ha_S : a ∈ S := hS_cl.closure_eq ▸ Metric.mem_closure_iff.mpr fun ε hε => by
          obtain ⟨t₀, ht₀, ht₀_lt⟩ := exists_lt_of_csInf_lt hSne (by linarith : a < a + ε)
          exact ⟨t₀, ht₀.1, by rw [Real.dist_eq, abs_of_nonpos (by linarith [csInf_le hbdd ht₀])]
                               linarith⟩
        have hfr_seg : ∀ t ∈ Set.Icc a 1, φ t ∈ frontier FREE := fun t ht =>
          (eq_or_lt_of_le ht.1).elim (fun h => h ▸ ha_S.2) fun hgt => (hIoc_S t ⟨hgt, ht.2⟩).2
        set e := perpVec v
        have he_ne : e ≠ 0 := by
          rw [← norm_ne_zero_iff, norm_perpVec]; exact norm_ne_zero_iff.mpr hv
        have he_orth : inner ℝ e v = 0 := inner_perpVec_self v
        let Hp : Set (EuclideanSpace ℝ (Fin 2)) := {x | 0 < inner ℝ e (x - P_A)}
        let Hm : Set (EuclideanSpace ℝ (Fin 2)) := {x | inner ℝ e (x - P_A) < 0}
        let mkA (U₁ U₂ V₁ V₂ : Set (EuclideanSpace ℝ (Fin 2))) : Set ℝ :=
          {t | ∃ r > 0, Metric.ball (φ t) r ∩ U₁ ⊆ V₁ ∧ Metric.ball (φ t) r ∩ U₂ ⊆ V₂}
        let A₁ := mkA Hm Hp FREE FREEᶜ
        let A₂ := mkA Hp Hm FREE FREEᶜ
        let A₃ := mkA Hp Hm FREEᶜ FREEᶜ
        have hA₁ : IsOpen A₁ := isOpen_ball_inter_pair hq_ne _ _ _ _
        have hA₂ : IsOpen A₂ := isOpen_ball_inter_pair hq_ne _ _ _ _
        have hA₃ : IsOpen A₃ := isOpen_ball_inter_pair hq_ne _ _ _ _
        have hdisj_f : ∀ (f : EuclideanSpace ℝ (Fin 2)) (_ : f ≠ 0) (_ : inner ℝ f v = 0)
            (t r₁ r₂ : ℝ), 0 < r₁ → 0 < r₂ →
            (Metric.ball (φ t) r₁ ∩ {x | 0 < inner ℝ f (x - P_A)} ⊆ FREE) →
            (Metric.ball (φ t) r₂ ∩ {x | 0 < inner ℝ f (x - P_A)} ⊆ FREEᶜ) → False := by
          intro f hf hf_orth t r₁ r₂ hr₁ hr₂ h1 h2
          have hf_pos : 0 < ‖f‖ := norm_pos_iff.mpr hf
          set η := min r₁ r₂ / (2 * ‖f‖); have hη : 0 < η := by positivity
          set x := φ t + η • f
          have hx_in : 0 < inner ℝ f (x - P_A) := by
            have hsub : x - P_A = t • v + η • f := by
              dsimp [x, φ, v]; rw [convexCombFrom_eq_add_smul]; abel
            rw [hsub, inner_add_right, inner_smul_right, inner_smul_right, hf_orth, mul_zero,
              zero_add, real_inner_self_eq_norm_sq]; exact mul_pos hη (pow_pos hf_pos 2)
          have hdx : dist x (φ t) < min r₁ r₂ := by
            rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (le_of_lt hη)]
            have : η * ‖f‖ = min r₁ r₂ / 2 := by dsimp [η]; field_simp [ne_of_gt hf_pos]
            linarith [lt_min hr₁ hr₂]
          exact h2 ⟨lt_of_lt_of_le hdx (min_le_right _ _), hx_in⟩
            (h1 ⟨lt_of_lt_of_le hdx (min_le_left _ _), hx_in⟩)
        have hdisj_m : ∀ (t r₁ r₂ : ℝ), 0 < r₁ → 0 < r₂ →
            (Metric.ball (φ t) r₁ ∩ Hm ⊆ FREE) → (Metric.ball (φ t) r₂ ∩ Hm ⊆ FREEᶜ) → False :=
          fun t r₁ r₂ hr₁ hr₂ h1 h2 => hdisj_f (-e) (neg_ne_zero.mpr he_ne)
            (by rw [inner_neg_left, he_orth, neg_zero]) t r₁ r₂ hr₁ hr₂
            (fun x hx => h1 ⟨hx.1, by have h : 0 < inner ℝ (-e) (x - P_A) := hx.2
                                      rw [inner_neg_left] at h; change inner ℝ e _ < 0; linarith⟩)
            (fun x hx => h2 ⟨hx.1, by have h : 0 < inner ℝ (-e) (x - P_A) := hx.2
                                      rw [inner_neg_left] at h; change inner ℝ e _ < 0; linarith⟩)
        have hcover : Set.Ioo a 1 ⊆ A₁ ∪ (A₂ ∪ A₃) := fun t ht =>
          local_side_classification hpoly hq_ne ht hfr_seg
        have hdisj12 : ∀ t, t ∈ A₁ → t ∈ A₂ → False := fun t ⟨r₁, hr₁, _, h1o⟩ ⟨r₂, hr₂, h2f, _⟩ =>
          hdisj_f e he_ne he_orth t r₂ r₁ hr₂ hr₁ h2f h1o
        have hdisj13 : ∀ t, t ∈ A₁ → t ∈ A₃ → False := fun t ⟨r₁, hr₁, h1f, _⟩ ⟨r₂, hr₂, _, h2o⟩ =>
          hdisj_m t r₁ r₂ hr₁ hr₂ h1f h2o
        have hdisj23 : ∀ t, t ∈ A₂ → t ∈ A₃ → False := fun t ⟨r₁, hr₁, h1f, _⟩ ⟨r₂, hr₂, h2o, _⟩ =>
          hdisj_f e he_ne he_orth t r₁ r₂ hr₁ hr₂ h1f h2o
        have hdu : ∀ {X Y Z : Set ℝ}, (∀ t, t ∈ X → t ∈ Y → False) →
            (∀ t, t ∈ X → t ∈ Z → False) → Set.Ioo a 1 ∩ (X ∩ (Y ∪ Z)) = ∅ := fun hXY hXZ => by
          ext t; simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_empty_iff_false, iff_false]
          rintro ⟨_, hX, h⟩; exact h.elim (hXY t hX) (hXZ t hX)
        rcases hcover (⟨by linarith, by linarith⟩ : (a + 1) / 2 ∈ Set.Ioo a 1) with h1 | h2 | h3
        · exact subcase_B3_one_sided hpoly hPA hq_ne hq_dir hq_cl hqFTP ha0 ha1 hint_seg hfr_seg
            he_ne he_orth (preconnected_subset_of_disjoint_open ha1 hA₁ (hA₂.union hA₃) hcover
              (hdu hdisj12 hdisj13) h1)
        · have hall := preconnected_subset_of_disjoint_open ha1 hA₂ (hA₁.union hA₃)
            (fun t ht => by rcases hcover ht with ha | hb | hc <;> tauto)
            (hdu (fun t h2 h1 => hdisj12 t h1 h2) hdisj23) h2
          refine subcase_B3_one_sided hpoly hPA hq_ne hq_dir hq_cl hqFTP ha0 ha1 hint_seg hfr_seg
            (neg_ne_zero.mpr he_ne) (by rw [inner_neg_left, he_orth, neg_zero]) fun t ht => ?_
          obtain ⟨r, hr, hpf, hno⟩ := hall ht
          exact ⟨r, hr,
            fun x hx => hpf ⟨hx.1, by have h : inner ℝ (-e) (x - P_A) < 0 := hx.2
                                      rw [inner_neg_left] at h; change 0 < _; linarith⟩,
            fun x hx => hno ⟨hx.1, by have h : 0 < inner ℝ (-e) (x - P_A) := hx.2
                                      rw [inner_neg_left] at h; change _ < 0; linarith⟩⟩
        · exact subcase_B3_both_out hpoly hq_ne hq_dir hq_cl ha1 hfr_seg
            (preconnected_subset_of_disjoint_open ha1 hA₃ (hA₁.union hA₂)
              (fun t ht => by rcases hcover ht with ha | hb | hc <;> tauto)
              (hdu (fun t h3 h1 => hdisj13 t h1 h3) (fun t h3 h2 => hdisj23 t h2 h3)) h3)
    · have hIoo_int : ∀ t ∈ Set.Ioo (0 : ℝ) 1, φ t ∈ interior FREE := fun t ht =>
        hmem_int_of_notS ⟨le_of_lt ht.1, le_of_lt ht.2⟩ fun htS => hSne ⟨t, htS, ht⟩
      by_cases h1S : (1 : ℝ) ∈ S
      · have hq_fr : q ∈ frontier FREE := by simpa [φ] using h1S.2
        have hmid_setup : ∀ r_q > 0,
            ∃ t₁ t₂ δ, 0 < t₁ ∧ t₁ < t₂ ∧ t₂ < 1 ∧ 0 < δ ∧
              t₁ ≤ r_A / (4 * ‖v‖) ∧ 1 - t₂ ≤ r_q / (4 * ‖v‖) ∧
              ∀ t ∈ Set.Icc t₁ t₂, ∀ x, dist x (φ t) < δ → x ∈ interior FREE := fun r_q hr_q => by
          set t₁ := min (1 / 3) (r_A / (4 * ‖v‖)); set t₂ := max (2 / 3) (1 - r_q / (4 * ‖v‖))
          have ht₁_pos : 0 < t₁ := lt_min (by norm_num) (by positivity)
          have ht₂_lt : t₂ < 1 := max_lt (by norm_num)
            (by linarith [div_pos hr_q (mul_pos (by norm_num : (0 : ℝ) < 4) hv_pos)])
          have ht₁_lt : t₁ < t₂ := by
            have h1 : t₁ ≤ 1 / 3 := min_le_left _ _; have h2 : 2 / 3 ≤ t₂ := le_max_left _ _
            linarith
          obtain ⟨δ, hδ, htube⟩ := exists_tube_of_compact_Icc isOpen_interior (P_A := P_A) (q := q)
            (s₁ := t₁) (s₂ := t₂) fun t ht =>
              hIoo_int t ⟨lt_of_lt_of_le ht₁_pos ht.1, lt_of_le_of_lt ht.2 ht₂_lt⟩
          exact ⟨t₁, t₂, δ, ht₁_pos, ht₁_lt, ht₂_lt, hδ, min_le_right _ _,
            by linarith [le_max_right (2 / 3 : ℝ) (1 - r_q / (4 * ‖v‖))], htube⟩
        rcases hpoly.local_corner q hq_fr with ⟨r_q, hr_q, hconv_q⟩ | ⟨r_q, hr_q, n₁, n₂, hwedge_q⟩
        · exfalso
          obtain ⟨t₁, t₂, δ, ht₁_pos, ht₁_lt, ht₂_lt, hδ, ht₁_bd, ht₂_bd, htube⟩ :=
            hmid_setup r_q hr_q
          set r' := min r_q (min δ (min (r_A / 2) (r_q / 2)))
          have hr' : 0 < r' := lt_min hr_q (lt_min hδ (lt_min (by positivity) (by positivity)))
          exact not_mem_closure_of_mid_and_convex_end (r' := r') hv hr' (min_le_left _ _)
            (by simp only [r', min_le_iff, le_refl, true_or, or_true])
            (by simp only [r', min_le_iff, le_refl, or_true])
            ht₁_pos ht₁_lt ht₂_lt ht₁_bd ht₂_bd hball_A hconv_q
            (fun y hy t ht => interior_subset (htube t ht _ (lt_of_le_of_lt
              (dist_convexCombFrom_le ⟨by linarith [ht.1], by linarith [ht.2]⟩)
              (lt_of_lt_of_le (Metric.mem_ball.mp hy.1)
                (by simp only [r', min_le_iff, le_refl, true_or, or_true]))))) hq_cl
        · by_cases hneg : inner ℝ n₁ v < 0 ∨ inner ℝ n₂ v < 0
          · simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
            refine ⟨q, ?_, EuclideanGeometry.mem_chordExtension_self_iff.mpr
              (directlyReachable_iff_visibleIn.mp hq_dir)⟩
            rcases hneg with h1 | h2
            · exact isStandardFTP_of_halfspace_neg hq_dir hq_fr hr_q hv h1 fun x hx hlt => by
                by_contra hnot; have hm : x ∈ Metric.ball q r_q ∩ FREEᶜ := ⟨hx, hnot⟩
                rw [hwedge_q] at hm; linarith [hm.2.1]
            · exact isStandardFTP_of_halfspace_neg hq_dir hq_fr hr_q hv h2 fun x hx hlt => by
                by_contra hnot; have hm : x ∈ Metric.ball q r_q ∩ FREEᶜ := ⟨hx, hnot⟩
                rw [hwedge_q] at hm; linarith [hm.2.2]
          · exfalso; push Not at hneg
            obtain ⟨t₁, t₂, δ, ht₁_pos, ht₁_lt, ht₂_lt, hδ, ht₁_bd, ht₂_bd, htube⟩ :=
              hmid_setup r_q hr_q
            set r' := min r_q (min δ (min (r_A / 2) (r_q / 2)))
            have hr' : 0 < r' := lt_min hr_q (lt_min hδ (lt_min (by positivity) (by positivity)))
            refine not_mem_closure_of_tail_free (r' := r') hv hr'
              (by simp only [r', min_le_iff, le_refl, true_or, or_true])
              ht₁_pos (by linarith) ht₁_bd hball_A (fun y hy t ht => ?_) hq_cl
            have hy_dist : dist y q < r' := Metric.mem_ball.mp hy.1
            by_cases h2 : t ≤ t₂
            · exact interior_subset (htube t ⟨ht.1, h2⟩ _ (lt_of_le_of_lt
                (dist_convexCombFrom_le ⟨by linarith [ht.1], by linarith⟩)
                (lt_of_lt_of_le hy_dist
                  (by simp only [r', min_le_iff, le_refl, true_or, or_true]))))
            · push Not at h2
              have hx_ball : convexCombFrom P_A y t ∈ Metric.ball q r_q := by
                rw [Metric.mem_ball]
                have hd1 : dist (convexCombFrom P_A y t) (φ t) < r_q / 2 :=
                  lt_of_le_of_lt (dist_convexCombFrom_le ⟨by linarith [ht.1], ht.2⟩)
                    (lt_of_lt_of_le hy_dist
                      (by simp only [r', min_le_iff, le_refl, or_true]))
                have hd2 : dist (φ t) q < r_q / 2 := by
                  rw [dist_eq_norm, show φ t - q = -(1 - t) • v by
                    dsimp [φ, v]; rw [convexCombFrom_eq_add_smul]; module,
                    norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by linarith [ht.2])]
                  have := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * ‖v‖)).mp
                    (by linarith : 1 - t ≤ r_q / (4 * ‖v‖)); linarith
                linarith [dist_triangle (convexCombFrom P_A y t) (φ t) q]
              have hy_le : inner ℝ n₁ (y - q) ≤ 0 ∨ inner ℝ n₂ (y - q) ≤ 0 := by
                by_contra hboth; push Not at hboth
                exact ((Set.ext_iff.mp hwedge_q y).mpr
                  ⟨Metric.ball_subset_ball (min_le_left _ _) hy.1, hboth⟩).2 hy.2
              have hsub : convexCombFrom P_A y t - q = -(1 - t) • v + t • (y - q) := by
                dsimp [v]; rw [convexCombFrom_def]; module
              by_contra hnot
              have hm : convexCombFrom P_A y t ∈ Metric.ball q r_q ∩ FREEᶜ := ⟨hx_ball, hnot⟩
              rw [hwedge_q] at hm
              rcases hy_le with hle1 | hle2
              · have h : 0 < inner ℝ n₁ (convexCombFrom P_A y t - q) := hm.2.1
                rw [hsub, inner_add_right, inner_smul_right, inner_smul_right] at h
                nlinarith [ht.1, ht.2, hneg.1, hle1]
              · have h : 0 < inner ℝ n₂ (convexCombFrom P_A y t - q) := hm.2.2
                rw [hsub, inner_add_right, inner_smul_right, inner_smul_right] at h
                nlinarith [ht.1, ht.2, hneg.2, hle2]
      · exfalso
        set t₁ := min (1 / 2) (r_A / (4 * ‖v‖))
        have ht₁_pos : 0 < t₁ := lt_min (by norm_num) (by positivity)
        obtain ⟨δ, hδ, htube⟩ := exists_tube_of_compact_Icc isOpen_interior (P_A := P_A) (q := q)
          (s₁ := t₁) (s₂ := 1) fun t ht => (eq_or_lt_of_le ht.2).elim
            (fun h1 => h1 ▸ hmem_int_of_notS ⟨by norm_num, le_rfl⟩ h1S)
            (fun hlt => hIoo_int t ⟨lt_of_lt_of_le ht₁_pos ht.1, hlt⟩)
        exact not_mem_closure_of_tail_free hv (lt_min hδ (by linarith : 0 < r_A / 2))
          (min_le_right _ _) ht₁_pos (le_trans (min_le_left _ _) (by norm_num)) (min_le_right _ _)
          hball_A (fun y hy t ht => interior_subset (htube t ht _
            (lt_of_le_of_lt (dist_convexCombFrom_le ⟨by linarith [ht.1], ht.2⟩)
              (lt_of_lt_of_le (Metric.mem_ball.mp hy.1) (min_le_left _ _))))) hq_cl

/-! ### 3. Theorem 2 (`thrm:TangentToObstacle`) -/

section Theorem2

variable {p : AircraftParams} {W : EuclideanSpace ℝ (Fin 2)}
variable {DTM : EuclideanSpace ℝ (Fin 2) → ℝ} {P_A P_B P_T : EuclideanSpace ℝ (Fin 2)}
variable {Z_A : ℝ}

/-- Theorem 2 (`thrm:TangentToObstacle`): if the local free space `FREE` is non-pinched polygonal
and `P_B` is not directly reachable from `P_A`, then every ALO trajectory from `(P_A, Z_A)` to
`P_B` begins with a fixed-heading ALO glide segment to a standard FTP. -/
theorem theorem2_tangentToObstacle (hW : ‖W‖ < p.V_max)
    (hpoly : IsNonPinchedPolygonal (p.freeSpace W DTM P_A Z_A))
    (hnotReach : ¬ DirectlyReachable (p.freeSpace W DTM P_A Z_A) P_A P_B)
    (γ : FeasibleTrajectory p W DTM P_A Z_A P_B) (hALO : IsALOTrajectory γ) :
    ∃ P_T, IsStandardFTP (p.freeSpace W DTM P_A Z_A) P_A P_T ∧
      HasFixedHeadingSegmentTo p W γ P_T := by
  have hγF : ∀ t ∈ Set.Icc 0 γ.t_f, γ.pos t ∈ p.freeSpace W DTM P_A Z_A :=
    fun t ht => γ.pos_mem_freeSpace hW ht
  have hPA : P_A ∈ p.freeSpace W DTM P_A Z_A := by
    have h0 := hγF 0 ⟨le_rfl, γ.ht_f⟩; rwa [γ.pos_zero] at h0
  obtain ⟨t₀, ht₀, hdir, hcl⟩ := exists_first_exit_from_directlyReachable hpoly.isClosed
    γ.toFreeSpaceTrajectory hγF hPA hnotReach
  have hmem := hpoly.boundary_separation hPA ⟨hdir, hcl⟩
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hmem
  obtain ⟨P_T, hFTP, hchord⟩ := hmem
  exact ⟨P_T, hFTP,
    theorem2_of_crosses_chordExtension hW γ hALO hFTP.ne_source ⟨t₀, ht₀, hchord⟩⟩

/-- Corollary of Theorem 2 concluding existence of an FTP (`IsFTP`) at scale `ε₂` with a
fixed-heading ALO glide segment. -/
theorem theorem2_tangentToObstacle_isFTP (hW : ‖W‖ < p.V_max)
    (hpoly : IsNonPinchedPolygonal (p.freeSpace W DTM P_A Z_A))
    (hnotReach : ¬ DirectlyReachable (p.freeSpace W DTM P_A Z_A) P_A P_B)
    (γ : FeasibleTrajectory p W DTM P_A Z_A P_B) (hALO : IsALOTrajectory γ) (ε₂ : ℝ) :
    ∃ P_T, IsFTP (p.freeSpace W DTM P_A Z_A) ε₂ P_A P_T ∧
      HasFixedHeadingSegmentTo p W γ P_T := by
  obtain ⟨P_T, hFTP, hseg⟩ := theorem2_tangentToObstacle hW hpoly hnotReach γ hALO
  exact ⟨P_T, hFTP.isFTP, hseg⟩

/-- Local free-space version of Theorem 2 for any fixed non-pinched polygonal region `FREE` (for
example, a discretized Safe Squares free space): every cost-minimal `FREE`-staying free-space
trajectory to a non-directly-reachable target `P_B` begins with a fixed-heading ALO glide segment
to a standard FTP of `FREE`. -/
theorem theorem2_localFreeSpace {FREE : Set (EuclideanSpace ℝ (Fin 2))}
    (hW : ‖W‖ < p.V_max) (hpoly : IsNonPinchedPolygonal FREE)
    (hnotReach : ¬ DirectlyReachable FREE P_A P_B)
    (γ : FreeSpaceTrajectory p W P_A P_B)
    (hγF : ∀ t ∈ Set.Icc 0 γ.t_f, γ.pos t ∈ FREE)
    (hmin : ∀ γ' : FreeSpaceTrajectory p W P_A P_B,
      (∀ t ∈ Set.Icc 0 γ'.t_f, γ'.pos t ∈ FREE) → γ.cost ≤ γ'.cost) :
    ∃ P_T, IsStandardFTP FREE P_A P_T ∧ HasFixedHeadingFreeSpaceSegmentTo p W γ P_T := by
  have hPA : P_A ∈ FREE := by
    have h0 := hγF 0 ⟨le_rfl, γ.ht_f⟩; rwa [γ.pos_zero] at h0
  obtain ⟨t_s, ht_s, hdir, hcl⟩ :=
    exists_first_exit_from_directlyReachable hpoly.isClosed γ hγF hPA hnotReach
  have hmem := hpoly.boundary_separation hPA ⟨hdir, hcl⟩
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hmem
  obtain ⟨P_T, hFTP, hchord⟩ := hmem
  refine ⟨P_T, hFTP, freeSpace_fixedHeading_of_crosses_chordExtension hW γ hFTP.ne_source
    (fun {t₁} ht₁ hreach₁ => ?_) ⟨t_s, ht_s, hchord⟩⟩
  refine le_antisymm ?_ (theorem1_freeSpace_lower_bound hW (γ.prefix ht₁))
  let γ_str := straightGlideTrajectory hW P_A (γ.pos t₁)
  let γ' := γ_str.append (γ.suffix ht₁)
  have hγ'_F : ∀ t ∈ Set.Icc 0 γ'.t_f, γ'.pos t ∈ FREE := fun t ht => by
    rw [FreeSpaceTrajectory.append_pos]; split_ifs with hle
    · exact (directlyReachable_iff_visibleIn.mp hreach₁).segment_subset
        (straightGlideTrajectory_pos_mem_segment hW P_A (γ.pos t₁) ⟨ht.1, hle⟩)
    · push Not at hle; rw [FreeSpaceTrajectory.suffix_pos]
      have htf_eq : γ'.t_f = γ_str.t_f + (γ.t_f - t₁) := by
        dsimp [γ']; rw [FreeSpaceTrajectory.append_t_f, FreeSpaceTrajectory.suffix_t_f]
      exact hγF (t₁ + (t - γ_str.t_f)) ⟨by linarith [ht₁.1], by linarith [ht.2]⟩
  have hle := hmin γ' hγ'_F
  rw [FreeSpaceTrajectory.append_cost, straightGlideTrajectory_cost,
    FreeSpaceTrajectory.suffix_cost] at hle
  rw [FreeSpaceTrajectory.prefix_cost]; linarith

/-- Unconditional Theorem 2 when `P_A ∈ interior FREE` and the ALO trajectory exits
`directlyReachableSet` at an interior point of `FREE`. -/
theorem theorem2_interior_exit (hW : ‖W‖ < p.V_max) (hDTM : Continuous DTM)
    (hPA_int : P_A ∈ interior (p.freeSpace W DTM P_A Z_A))
    (γ : FeasibleTrajectory p W DTM P_A Z_A P_B) (hALO : IsALOTrajectory γ)
    (hexit : ∃ t₀ ∈ Set.Icc 0 γ.t_f,
      γ.pos t₀ ∈ interior (p.freeSpace W DTM P_A Z_A) ∧
      γ.pos t₀ ∈ directlyReachableSet (p.freeSpace W DTM P_A Z_A) P_A ∧
      γ.pos t₀ ∈ closure (potentiallyReachableSet (p.freeSpace W DTM P_A Z_A) P_A)) :
    ∃ P_T, IsStandardFTP (p.freeSpace W DTM P_A Z_A) P_A P_T ∧
      HasFixedHeadingSegmentTo p W γ P_T := by
  obtain ⟨t₀, ht₀, hint, hdir, hcl⟩ := hexit
  obtain ⟨P_T, hFTP, hext⟩ := exists_ftp_extension_of_mem_frontier_interior
    (p.isClosed_freeSpace hW hDTM P_A Z_A) hPA_int hint hdir hcl
  have hchord := ftpExtension_subset_chordExtension (p.freeSpace W DTM P_A Z_A) P_A P_T hext
  exact ⟨P_T, hFTP,
    theorem2_of_crosses_chordExtension hW γ hALO hFTP.ne_source ⟨t₀, ht₀, hchord⟩⟩

end Theorem2

end Papers.arxiv_2304_06499
