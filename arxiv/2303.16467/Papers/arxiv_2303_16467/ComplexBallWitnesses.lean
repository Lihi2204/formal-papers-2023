module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Daniel McGinnis,
"A complex analogue of the Goodman-Pollack-Wenger theorem",
arXiv:2303.16467 (arXiv:2303.16467v2), https://arxiv.org/abs/2303.16467.
Original paper copyright (c) 2023 Daniel McGinnis, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2303_16467.ComplexTransversal

import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Two-Dimensional Closed-Ball Witnesses for the Complex Goodman-Pollack-Wenger Theorem

This module constructs concrete positive and negative triples of pairwise disjoint closed balls of
radius `1 / 4` in `ℂ^2` (`EuclideanSpace ℂ (Fin 2)`) witnessing joint satisfiability and sharpness
of the complex Goodman-Pollack-Wenger hyperplane transversal theorem
(`Papers.arxiv_2303_16467.complex_goodman_pollack_wenger` and
`Papers.arxiv_2303_16467.complex_goodman_pollack_wenger_bounded`) from Daniel McGinnis,
*A complex analogue of the Goodman-Pollack-Wenger theorem* (`arXiv:2303.16467v2`), proved under
standard Lean axioms:

1. **Positive witness (`complexThreeBallsCollinear`)**: three pairwise disjoint closed balls of
   radius `1 / 4` centered at `(0, 0)`, `(1, 0)`, and `(Complex.I, 0)` in `ℂ^2`. Although their
   centers do not lie on any single real line
   (`complexThreeBallsCollinear_centers_not_hasRealLineTransversal`), the balls admit the complex
   `1`-transversal `{z ∈ ℂ^2 | z 1 = 0}` (`complexThreeBallsCollinear_hasTransversal`) and are
   therefore dependency-consistent with some subset `P ⊆ ℂ^1`
   (`complexThreeBallsCollinear_exists_isDependencyConsistent`).
2. **Negative witness (`complexThreeBallsNonCollinear`)**: three pairwise disjoint closed balls of
   radius `1 / 4` centered at `(0, 0)`, `(4, 0)`, and `(0, 4)` in `ℂ^2`, which admit no complex
   `1`-transversal (`complexThreeBallsNonCollinear_not_hasTransversal`) and are neither
   dependency-consistent nor `5`-bounded dependency-consistent with any subset `P ⊆ ℂ^1`
   (`complexThreeBallsNonCollinear_not_exists_isDependencyConsistent`,
   `complexThreeBallsNonCollinear_not_exists_isBoundedDependencyConsistent`).

## Main declarations

- `complexThreeBallsCollinear`, `complexThreeBallsCollinear_def`, `mem_complexThreeBallsCollinear`,
  `card_complexThreeBallsCollinear`, `complexThreeBallsCollinear_nonempty`,
  `complexThreeBallsCollinear_convex`, `complexThreeBallsCollinear_isCompact`,
  `complexThreeBallsCollinear_pairwiseDisjoint`,
  `complexThreeBallsCollinear_centers_not_hasRealLineTransversal`,
  `complexThreeBallsCollinear_hasTransversal`,
  `complexThreeBallsCollinear_exists_isDependencyConsistent`: positive three-ball witness in `ℂ^2`
  (in `namespace Papers.arxiv_2303_16467`).
- `complexThreeBallsNonCollinear`, `complexThreeBallsNonCollinear_def`,
  `mem_complexThreeBallsNonCollinear`, `card_complexThreeBallsNonCollinear`,
  `complexThreeBallsNonCollinear_nonempty`, `complexThreeBallsNonCollinear_convex`,
  `complexThreeBallsNonCollinear_isCompact`, `complexThreeBallsNonCollinear_pairwiseDisjoint`,
  `complexThreeBallsNonCollinear_not_hasTransversal`,
  `complexThreeBallsNonCollinear_not_exists_isDependencyConsistent`,
  `complexThreeBallsNonCollinear_not_exists_isBoundedDependencyConsistent`: negative three-ball
  witness in `ℂ^2` (in `namespace Papers.arxiv_2303_16467`).

## Source correspondence

- Theorem 3.4 and Remark 3.2 intended-domain witnesses (`d = 2` in `ℂ^2`,
  `main.tex`, lines 180–199, `arXiv:2303.16467v2`):
  `Papers.arxiv_2303_16467.complexThreeBallsCollinear`,
  `Papers.arxiv_2303_16467.complexThreeBallsNonCollinear`.
-/

public section

namespace Papers.arxiv_2303_16467

private lemma disjoint_closedBall_quarter_of_one_le_dist {E : Type*} [SeminormedAddCommGroup E]
    {c₁ c₂ : E} (hdist : 1 ≤ ‖c₁ - c₂‖) :
    Disjoint (Metric.closedBall c₁ (1 / 4 : ℝ)) (Metric.closedBall c₂ (1 / 4 : ℝ)) := by
  refine Metric.closedBall_disjoint_closedBall ?_
  rw [dist_eq_norm]
  linarith

private lemma closedBall_quarter_ne_of_disjoint {E : Type*} [SeminormedAddCommGroup E]
    {c₁ c₂ : E}
    (hdisj : Disjoint (Metric.closedBall c₁ (1 / 4 : ℝ)) (Metric.closedBall c₂ (1 / 4 : ℝ))) :
    Metric.closedBall c₁ (1 / 4 : ℝ) ≠ Metric.closedBall c₂ (1 / 4 : ℝ) := by
  intro heq
  have hc₁ : c₁ ∈ Metric.closedBall c₁ (1 / 4 : ℝ) :=
    Metric.mem_closedBall_self (by norm_num)
  exact Set.disjoint_left.mp hdisj hc₁ (heq ▸ hc₁)

/-- Positive witness in `ℂ^2`: three pairwise disjoint closed balls of radius `1 / 4` centered at
`(0, 0)`, `(1, 0)`, and `(Complex.I, 0)`. Although their centers do not lie on any single real line,
all three centers lie on the complex line `{z ∈ ℂ^2 | z 1 = 0}`. -/
noncomputable def complexThreeBallsCollinear : Finset (Set (EuclideanSpace ℂ (Fin 2))) :=
  {Metric.closedBall 0 (1 / 4 : ℝ),
   Metric.closedBall (EuclideanSpace.single 0 (1 : ℂ)) (1 / 4 : ℝ),
   Metric.closedBall (EuclideanSpace.single 0 Complex.I) (1 / 4 : ℝ)}

/-- Explicit finset unfolding of `complexThreeBallsCollinear`. -/
theorem complexThreeBallsCollinear_def :
    complexThreeBallsCollinear =
      {Metric.closedBall 0 (1 / 4 : ℝ),
       Metric.closedBall (EuclideanSpace.single 0 (1 : ℂ)) (1 / 4 : ℝ),
       Metric.closedBall (EuclideanSpace.single 0 Complex.I) (1 / 4 : ℝ)} := by
  rfl

/-- Membership criterion for `complexThreeBallsCollinear`. -/
@[simp, grind =]
theorem mem_complexThreeBallsCollinear {F : Set (EuclideanSpace ℂ (Fin 2))} :
    F ∈ complexThreeBallsCollinear ↔
      F = Metric.closedBall 0 (1 / 4 : ℝ) ∨
        F = Metric.closedBall (EuclideanSpace.single 0 (1 : ℂ)) (1 / 4 : ℝ) ∨
        F = Metric.closedBall (EuclideanSpace.single 0 Complex.I) (1 / 4 : ℝ) := by
  simp [complexThreeBallsCollinear_def]

private lemma disjoint_collinear_01 :
    Disjoint (Metric.closedBall (0 : EuclideanSpace ℂ (Fin 2)) (1 / 4 : ℝ))
      (Metric.closedBall (EuclideanSpace.single 0 (1 : ℂ)) (1 / 4 : ℝ)) := by
  refine disjoint_closedBall_quarter_of_one_le_dist ?_
  simp [PiLp.norm_single]

private lemma disjoint_collinear_0I :
    Disjoint (Metric.closedBall (0 : EuclideanSpace ℂ (Fin 2)) (1 / 4 : ℝ))
      (Metric.closedBall (EuclideanSpace.single 0 Complex.I) (1 / 4 : ℝ)) := by
  refine disjoint_closedBall_quarter_of_one_le_dist ?_
  simp [PiLp.norm_single]

private lemma disjoint_collinear_1I :
    Disjoint (Metric.closedBall (EuclideanSpace.single (0 : Fin 2) (1 : ℂ)) (1 / 4 : ℝ))
      (Metric.closedBall (EuclideanSpace.single 0 Complex.I) (1 / 4 : ℝ)) := by
  refine disjoint_closedBall_quarter_of_one_le_dist ?_
  let diff : EuclideanSpace ℂ (Fin 2) :=
    EuclideanSpace.single (0 : Fin 2) (1 : ℂ) - EuclideanSpace.single (0 : Fin 2) Complex.I
  have h0 : ‖diff 0‖ ≤ ‖diff‖ := PiLp.norm_apply_le diff 0
  have hre : (1 : ℝ) ≤ ‖(1 : ℂ) - Complex.I‖ := by
    calc (1 : ℝ) = |((1 : ℂ) - Complex.I).re| := by norm_num
      _ ≤ ‖(1 : ℂ) - Complex.I‖ := Complex.abs_re_le_norm _
  simpa [diff, PiLp.single_apply] using hre.trans h0

/-- `complexThreeBallsCollinear` consists of three distinct closed balls in `ℂ^2`. -/
theorem card_complexThreeBallsCollinear : complexThreeBallsCollinear.card = 3 := by
  have h01 := closedBall_quarter_ne_of_disjoint disjoint_collinear_01
  have h0I := closedBall_quarter_ne_of_disjoint disjoint_collinear_0I
  have h1I := closedBall_quarter_ne_of_disjoint disjoint_collinear_1I
  rw [complexThreeBallsCollinear_def, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_singleton]
  · simpa using h1I
  · rw [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨h01, h0I⟩

/-- Every member of `complexThreeBallsCollinear` is nonempty. -/
theorem complexThreeBallsCollinear_nonempty :
    ∀ F ∈ complexThreeBallsCollinear, F.Nonempty := by
  intro F hF
  rcases mem_complexThreeBallsCollinear.mp hF with rfl | rfl | rfl <;>
    exact Metric.nonempty_closedBall.mpr (by norm_num)

/-- Every member of `complexThreeBallsCollinear` is `ℝ`-convex. -/
theorem complexThreeBallsCollinear_convex :
    ∀ F ∈ complexThreeBallsCollinear, Convex ℝ F := by
  intro F hF
  rcases mem_complexThreeBallsCollinear.mp hF with rfl | rfl | rfl <;>
    exact convex_closedBall _ _

/-- Every member of `complexThreeBallsCollinear` is compact. -/
theorem complexThreeBallsCollinear_isCompact :
    ∀ F ∈ complexThreeBallsCollinear, IsCompact F := by
  intro F hF
  rcases mem_complexThreeBallsCollinear.mp hF with rfl | rfl | rfl <;>
    exact isCompact_closedBall _ _

/-- The three closed balls in `complexThreeBallsCollinear` are pairwise disjoint. -/
theorem complexThreeBallsCollinear_pairwiseDisjoint :
    (complexThreeBallsCollinear : Set (Set (EuclideanSpace ℂ (Fin 2)))).PairwiseDisjoint id := by
  intro A hA B hB hAB
  rw [Finset.mem_coe, mem_complexThreeBallsCollinear] at hA hB
  rcases hA with rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl
  · exact (hAB rfl).elim
  · exact disjoint_collinear_01
  · exact disjoint_collinear_0I
  · exact disjoint_collinear_01.symm
  · exact (hAB rfl).elim
  · exact disjoint_collinear_1I
  · exact disjoint_collinear_0I.symm
  · exact disjoint_collinear_1I.symm
  · exact (hAB rfl).elim

/-- The centers `(0, 0)`, `(1, 0)`, and `(Complex.I, 0)` of `complexThreeBallsCollinear` admit no
real `1`-transversal (no single real line in `ℂ^2` contains all three centers). -/
theorem complexThreeBallsCollinear_centers_not_hasRealLineTransversal :
    ¬ AffineSubspace.HasTransversal ℝ 1
      ({{(0 : EuclideanSpace ℂ (Fin 2))},
        {EuclideanSpace.single 0 (1 : ℂ)},
        {EuclideanSpace.single 0 Complex.I}} : Set (Set (EuclideanSpace ℂ (Fin 2)))) := by
  rw [AffineSubspace.hasTransversal_iff]
  rintro ⟨T, hT⟩
  rw [AffineSubspace.isTransversal_iff] at hT
  obtain ⟨-, -, hdim, hinter⟩ := hT
  obtain ⟨p₀, hp₀T, rfl⟩ := hinter {0} (by simp)
  obtain ⟨p₁, hp₁T, rfl⟩ := hinter {EuclideanSpace.single 0 (1 : ℂ)} (by simp)
  obtain ⟨p₂, hp₂T, rfl⟩ := hinter {EuclideanSpace.single 0 Complex.I} (by simp)
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 (1 : ℂ)
  let i₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 Complex.I
  have he₀_mem : e₀ ∈ T.direction := by
    simpa [e₀] using AffineSubspace.vsub_mem_direction hp₁T hp₀T
  have hi₀_mem : i₀ ∈ T.direction := by
    simpa [i₀] using AffineSubspace.vsub_mem_direction hp₂T hp₀T
  have he₀_ne : (⟨e₀, he₀_mem⟩ : T.direction) ≠ 0 := by
    intro h0
    have h1 := congrFun (congrArg (WithLp.equiv 2 (Fin 2 → ℂ)) (congrArg Subtype.val h0)) 0
    simp [e₀] at h1
  obtain ⟨t, ht⟩ := (finrank_eq_one_iff_of_ne_zero' ⟨e₀, he₀_mem⟩ he₀_ne).mp hdim ⟨i₀, hi₀_mem⟩
  have hcoord : (t • e₀) 0 = i₀ 0 :=
    congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) (congrArg Subtype.val ht)
  have him := congrArg Complex.im hcoord
  simp [e₀, i₀, PiLp.single_eq_same, Complex.real_smul] at him

/-- `complexThreeBallsCollinear` admits the complex `1`-transversal `{z ∈ ℂ^2 | z 1 = 0}`. -/
theorem complexThreeBallsCollinear_hasTransversal :
    AffineSubspace.HasTransversal ℂ 1
      (complexThreeBallsCollinear : Set (Set (EuclideanSpace ℂ (Fin 2)))) := by
  let u : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 (1 : ℂ)
  have hu : u ≠ 0 := by
    intro h0
    have h1 := congrFun (congrArg (WithLp.equiv 2 (Fin 2 → ℂ)) h0) 1
    simp [u] at h1
  rw [AffineSubspace.hasTransversal_iff]
  refine ⟨AffineSubspace.hyperplaneOfInner u 0, AffineSubspace.isTransversal_iff_of_finite.mpr
    ⟨AffineSubspace.hyperplaneOfInner_nonempty u 0,
     AffineSubspace.finrank_direction_hyperplaneOfInner hu 0, ?_⟩⟩
  intro F hF
  rw [Finset.mem_coe, mem_complexThreeBallsCollinear] at hF
  rcases hF with rfl | rfl | rfl
  · refine ⟨0, ?_, Metric.mem_closedBall_self (by norm_num)⟩
    rw [SetLike.mem_coe, AffineSubspace.mem_hyperplaneOfInner_iff hu, inner_zero_right]
  · refine ⟨EuclideanSpace.single 0 (1 : ℂ), ?_, Metric.mem_closedBall_self (by norm_num)⟩
    rw [SetLike.mem_coe, AffineSubspace.mem_hyperplaneOfInner_iff hu]
    simp [u, PiLp.inner_apply, PiLp.single_apply]
  · refine ⟨EuclideanSpace.single 0 Complex.I, ?_, Metric.mem_closedBall_self (by norm_num)⟩
    rw [SetLike.mem_coe, AffineSubspace.mem_hyperplaneOfInner_iff hu]
    simp [u, PiLp.inner_apply, PiLp.single_apply]

/-- `complexThreeBallsCollinear` is dependency-consistent with some subset `P ⊆ ℂ^1`. -/
theorem complexThreeBallsCollinear_exists_isDependencyConsistent :
    ∃ P : Set (EuclideanSpace ℂ (Fin 1)),
      IsDependencyConsistent complexThreeBallsCollinear P :=
  (complex_goodman_pollack_wenger (by decide)
    complexThreeBallsCollinear_nonempty
    complexThreeBallsCollinear_convex
    complexThreeBallsCollinear_isCompact).mp complexThreeBallsCollinear_hasTransversal

/-- Negative witness in `ℂ^2`: three pairwise disjoint closed balls of radius `1 / 4` centered at
`(0, 0)`, `(4, 0)`, and `(0, 4)`, which admit no complex `1`-transversal and are not
dependency-consistent with any subset `P ⊆ ℂ^1`. -/
noncomputable def complexThreeBallsNonCollinear : Finset (Set (EuclideanSpace ℂ (Fin 2))) :=
  {Metric.closedBall 0 (1 / 4 : ℝ),
   Metric.closedBall (EuclideanSpace.single 0 (4 : ℂ)) (1 / 4 : ℝ),
   Metric.closedBall (EuclideanSpace.single 1 (4 : ℂ)) (1 / 4 : ℝ)}

/-- Explicit finset unfolding of `complexThreeBallsNonCollinear`. -/
theorem complexThreeBallsNonCollinear_def :
    complexThreeBallsNonCollinear =
      {Metric.closedBall 0 (1 / 4 : ℝ),
       Metric.closedBall (EuclideanSpace.single 0 (4 : ℂ)) (1 / 4 : ℝ),
       Metric.closedBall (EuclideanSpace.single 1 (4 : ℂ)) (1 / 4 : ℝ)} := by
  rfl

/-- Membership criterion for `complexThreeBallsNonCollinear`. -/
@[simp, grind =]
theorem mem_complexThreeBallsNonCollinear {F : Set (EuclideanSpace ℂ (Fin 2))} :
    F ∈ complexThreeBallsNonCollinear ↔
      F = Metric.closedBall 0 (1 / 4 : ℝ) ∨
        F = Metric.closedBall (EuclideanSpace.single 0 (4 : ℂ)) (1 / 4 : ℝ) ∨
        F = Metric.closedBall (EuclideanSpace.single 1 (4 : ℂ)) (1 / 4 : ℝ) := by
  simp [complexThreeBallsNonCollinear_def]

private lemma disjoint_nonCollinear_01 :
    Disjoint (Metric.closedBall (0 : EuclideanSpace ℂ (Fin 2)) (1 / 4 : ℝ))
      (Metric.closedBall (EuclideanSpace.single 0 (4 : ℂ)) (1 / 4 : ℝ)) := by
  refine disjoint_closedBall_quarter_of_one_le_dist ?_
  simp [PiLp.norm_single]

private lemma disjoint_nonCollinear_02 :
    Disjoint (Metric.closedBall (0 : EuclideanSpace ℂ (Fin 2)) (1 / 4 : ℝ))
      (Metric.closedBall (EuclideanSpace.single 1 (4 : ℂ)) (1 / 4 : ℝ)) := by
  refine disjoint_closedBall_quarter_of_one_le_dist ?_
  simp [PiLp.norm_single]

private lemma disjoint_nonCollinear_12 :
    Disjoint (Metric.closedBall (EuclideanSpace.single (0 : Fin 2) (4 : ℂ)) (1 / 4 : ℝ))
      (Metric.closedBall (EuclideanSpace.single 1 (4 : ℂ)) (1 / 4 : ℝ)) := by
  refine disjoint_closedBall_quarter_of_one_le_dist ?_
  let diff : EuclideanSpace ℂ (Fin 2) :=
    EuclideanSpace.single (0 : Fin 2) (4 : ℂ) - EuclideanSpace.single (1 : Fin 2) (4 : ℂ)
  have h0 : ‖diff 0‖ ≤ ‖diff‖ := PiLp.norm_apply_le diff 0
  have hdiff0 : ‖diff 0‖ = 4 := by norm_num [diff]
  linarith

/-- `complexThreeBallsNonCollinear` consists of three distinct closed balls in `ℂ^2`. -/
theorem card_complexThreeBallsNonCollinear : complexThreeBallsNonCollinear.card = 3 := by
  have h01 := closedBall_quarter_ne_of_disjoint disjoint_nonCollinear_01
  have h02 := closedBall_quarter_ne_of_disjoint disjoint_nonCollinear_02
  have h12 := closedBall_quarter_ne_of_disjoint disjoint_nonCollinear_12
  rw [complexThreeBallsNonCollinear_def, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_singleton]
  · simpa using h12
  · rw [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨h01, h02⟩

/-- Every member of `complexThreeBallsNonCollinear` is nonempty. -/
theorem complexThreeBallsNonCollinear_nonempty :
    ∀ F ∈ complexThreeBallsNonCollinear, F.Nonempty := by
  intro F hF
  rcases mem_complexThreeBallsNonCollinear.mp hF with rfl | rfl | rfl <;>
    exact Metric.nonempty_closedBall.mpr (by norm_num)

/-- Every member of `complexThreeBallsNonCollinear` is `ℝ`-convex. -/
theorem complexThreeBallsNonCollinear_convex :
    ∀ F ∈ complexThreeBallsNonCollinear, Convex ℝ F := by
  intro F hF
  rcases mem_complexThreeBallsNonCollinear.mp hF with rfl | rfl | rfl <;>
    exact convex_closedBall _ _

/-- Every member of `complexThreeBallsNonCollinear` is compact. -/
theorem complexThreeBallsNonCollinear_isCompact :
    ∀ F ∈ complexThreeBallsNonCollinear, IsCompact F := by
  intro F hF
  rcases mem_complexThreeBallsNonCollinear.mp hF with rfl | rfl | rfl <;>
    exact isCompact_closedBall _ _

/-- The three closed balls in `complexThreeBallsNonCollinear` are pairwise disjoint. -/
theorem complexThreeBallsNonCollinear_pairwiseDisjoint :
    (complexThreeBallsNonCollinear :
      Set (Set (EuclideanSpace ℂ (Fin 2)))).PairwiseDisjoint id := by
  intro A hA B hB hAB
  rw [Finset.mem_coe, mem_complexThreeBallsNonCollinear] at hA hB
  rcases hA with rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl
  · exact (hAB rfl).elim
  · exact disjoint_nonCollinear_01
  · exact disjoint_nonCollinear_02
  · exact disjoint_nonCollinear_01.symm
  · exact (hAB rfl).elim
  · exact disjoint_nonCollinear_12
  · exact disjoint_nonCollinear_02.symm
  · exact disjoint_nonCollinear_12.symm
  · exact (hAB rfl).elim

/-- `complexThreeBallsNonCollinear` admits no complex `1`-transversal in `ℂ^2`. -/
theorem complexThreeBallsNonCollinear_not_hasTransversal :
    ¬ AffineSubspace.HasTransversal ℂ 1
      (complexThreeBallsNonCollinear : Set (Set (EuclideanSpace ℂ (Fin 2)))) := by
  rw [AffineSubspace.hasTransversal_iff]
  rintro ⟨T, hT⟩
  rw [AffineSubspace.isTransversal_iff] at hT
  obtain ⟨-, -, hdim, hinter⟩ := hT
  let c₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 (4 : ℂ)
  let c₂ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 (4 : ℂ)
  obtain ⟨z₀, hz₀T, hz₀B⟩ :=
    hinter (Metric.closedBall 0 (1 / 4 : ℝ)) (by simp [complexThreeBallsNonCollinear_def])
  obtain ⟨z₁, hz₁T, hz₁B⟩ :=
    hinter (Metric.closedBall c₁ (1 / 4 : ℝ)) (by simp [complexThreeBallsNonCollinear_def, c₁])
  obtain ⟨z₂, hz₂T, hz₂B⟩ :=
    hinter (Metric.closedBall c₂ (1 / 4 : ℝ)) (by simp [complexThreeBallsNonCollinear_def, c₂])
  rw [Metric.mem_closedBall, dist_zero_right] at hz₀B
  rw [Metric.mem_closedBall, dist_eq_norm] at hz₁B hz₂B
  have hz₀_0 : ‖z₀ 0‖ ≤ 1 / 4 := (PiLp.norm_apply_le z₀ 0).trans hz₀B
  have hz₀_1 : ‖z₀ 1‖ ≤ 1 / 4 := (PiLp.norm_apply_le z₀ 1).trans hz₀B
  have hz₁_0 : ‖z₁ 0 - 4‖ ≤ 1 / 4 := by
    simpa [c₁, PiLp.single_apply] using (PiLp.norm_apply_le (z₁ - c₁) 0).trans hz₁B
  have hz₁_1 : ‖z₁ 1‖ ≤ 1 / 4 := by
    simpa [c₁, PiLp.single_apply] using (PiLp.norm_apply_le (z₁ - c₁) 1).trans hz₁B
  have hz₂_0 : ‖z₂ 0‖ ≤ 1 / 4 := by
    simpa [c₂, PiLp.single_apply] using (PiLp.norm_apply_le (z₂ - c₂) 0).trans hz₂B
  have hz₂_1 : ‖z₂ 1 - 4‖ ≤ 1 / 4 := by
    simpa [c₂, PiLp.single_apply] using (PiLp.norm_apply_le (z₂ - c₂) 1).trans hz₂B
  let v₁ : EuclideanSpace ℂ (Fin 2) := z₁ - z₀
  let v₂ : EuclideanSpace ℂ (Fin 2) := z₂ - z₀
  have hv₁_0_ge : 7 / 2 ≤ ‖v₁ 0‖ := by
    have htri : ‖(4 : ℂ)‖ ≤ ‖v₁ 0‖ + ‖z₁ 0 - 4‖ + ‖z₀ 0‖ := by
      calc ‖(4 : ℂ)‖ = ‖(z₁ 0 - z₀ 0) - (z₁ 0 - 4) + z₀ 0‖ := by ring_nf
        _ ≤ ‖(z₁ 0 - z₀ 0) - (z₁ 0 - 4)‖ + ‖z₀ 0‖ := norm_add_le _ _
        _ ≤ ‖z₁ 0 - z₀ 0‖ + ‖z₁ 0 - 4‖ + ‖z₀ 0‖ := by
            linarith [norm_sub_le (z₁ 0 - z₀ 0) (z₁ 0 - 4)]
        _ = ‖v₁ 0‖ + ‖z₁ 0 - 4‖ + ‖z₀ 0‖ := rfl
    have h4 : ‖(4 : ℂ)‖ = 4 := by norm_num
    linarith
  have hv₁_1_le : ‖v₁ 1‖ ≤ 1 / 2 := by
    calc ‖v₁ 1‖ = ‖z₁ 1 - z₀ 1‖ := rfl
      _ ≤ ‖z₁ 1‖ + ‖z₀ 1‖ := norm_sub_le _ _
      _ ≤ 1 / 2 := by linarith
  have hv₂_0_le : ‖v₂ 0‖ ≤ 1 / 2 := by
    calc ‖v₂ 0‖ = ‖z₂ 0 - z₀ 0‖ := rfl
      _ ≤ ‖z₂ 0‖ + ‖z₀ 0‖ := norm_sub_le _ _
      _ ≤ 1 / 2 := by linarith
  have hv₂_1_ge : 7 / 2 ≤ ‖v₂ 1‖ := by
    have htri : ‖(4 : ℂ)‖ ≤ ‖v₂ 1‖ + ‖z₂ 1 - 4‖ + ‖z₀ 1‖ := by
      calc ‖(4 : ℂ)‖ = ‖(z₂ 1 - z₀ 1) - (z₂ 1 - 4) + z₀ 1‖ := by ring_nf
        _ ≤ ‖(z₂ 1 - z₀ 1) - (z₂ 1 - 4)‖ + ‖z₀ 1‖ := norm_add_le _ _
        _ ≤ ‖z₂ 1 - z₀ 1‖ + ‖z₂ 1 - 4‖ + ‖z₀ 1‖ := by
            linarith [norm_sub_le (z₂ 1 - z₀ 1) (z₂ 1 - 4)]
        _ = ‖v₂ 1‖ + ‖z₂ 1 - 4‖ + ‖z₀ 1‖ := rfl
    have h4 : ‖(4 : ℂ)‖ = 4 := by norm_num
    linarith
  have hv₁_dir : v₁ ∈ T.direction := by
    simpa [v₁, vsub_eq_sub] using AffineSubspace.vsub_mem_direction hz₁T hz₀T
  have hv₂_dir : v₂ ∈ T.direction := by
    simpa [v₂, vsub_eq_sub] using AffineSubspace.vsub_mem_direction hz₂T hz₀T
  have hv₁_ne : (⟨v₁, hv₁_dir⟩ : T.direction) ≠ 0 := by
    intro h0
    have h0' : v₁ 0 = 0 := by
      have h := congrFun (congrArg (WithLp.equiv 2 (Fin 2 → ℂ)) (congrArg Subtype.val h0)) 0
      simpa using h
    rw [h0', norm_zero] at hv₁_0_ge
    linarith
  obtain ⟨α, hα⟩ := (finrank_eq_one_iff_of_ne_zero' ⟨v₁, hv₁_dir⟩ hv₁_ne).mp hdim ⟨v₂, hv₂_dir⟩
  have hα_val : α • v₁ = v₂ := congrArg Subtype.val hα
  have hcoord0 : α * v₁ 0 = v₂ 0 := by
    have h := congrFun (congrArg (WithLp.equiv 2 (Fin 2 → ℂ)) hα_val) 0
    simpa using h
  have hcoord1 : α * v₁ 1 = v₂ 1 := by
    have h := congrFun (congrArg (WithLp.equiv 2 (Fin 2 → ℂ)) hα_val) 1
    simpa using h
  have hα_le : ‖α‖ ≤ 1 := by
    have hmul : ‖α‖ * (7 / 2) ≤ 1 / 2 := by
      calc ‖α‖ * (7 / 2) ≤ ‖α‖ * ‖v₁ 0‖ :=
          mul_le_mul_of_nonneg_left hv₁_0_ge (norm_nonneg α)
        _ = ‖α * v₁ 0‖ := (norm_mul α (v₁ 0)).symm
        _ = ‖v₂ 0‖ := by rw [hcoord0]
        _ ≤ 1 / 2 := hv₂_0_le
    linarith
  have hv₂_1_le : ‖v₂ 1‖ ≤ 1 / 2 := by
    calc ‖v₂ 1‖ = ‖α * v₁ 1‖ := by rw [hcoord1]
      _ = ‖α‖ * ‖v₁ 1‖ := norm_mul α (v₁ 1)
      _ ≤ 1 * (1 / 2) := mul_le_mul hα_le hv₁_1_le (norm_nonneg _) zero_le_one
      _ = 1 / 2 := one_mul _
  linarith

/-- By `complex_goodman_pollack_wenger`, `complexThreeBallsNonCollinear` is not
dependency-consistent with any subset `P ⊆ ℂ^1`. -/
theorem complexThreeBallsNonCollinear_not_exists_isDependencyConsistent :
    ¬ ∃ P : Set (EuclideanSpace ℂ (Fin 1)),
      IsDependencyConsistent complexThreeBallsNonCollinear P := by
  rw [← complex_goodman_pollack_wenger (by decide)
    complexThreeBallsNonCollinear_nonempty
    complexThreeBallsNonCollinear_convex
    complexThreeBallsNonCollinear_isCompact]
  exact complexThreeBallsNonCollinear_not_hasTransversal

/-- By `complex_goodman_pollack_wenger_bounded`, `complexThreeBallsNonCollinear` is not
`5`-bounded dependency-consistent with any subset `P ⊆ ℂ^1`. -/
theorem complexThreeBallsNonCollinear_not_exists_isBoundedDependencyConsistent :
    ¬ ∃ P : Set (EuclideanSpace ℂ (Fin 1)),
      IsBoundedDependencyConsistent 5 complexThreeBallsNonCollinear P := by
  rw [← complex_goodman_pollack_wenger_bounded (by decide)
    complexThreeBallsNonCollinear_nonempty
    complexThreeBallsNonCollinear_convex
    complexThreeBallsNonCollinear_isCompact]
  exact complexThreeBallsNonCollinear_not_hasTransversal

end Papers.arxiv_2303_16467
