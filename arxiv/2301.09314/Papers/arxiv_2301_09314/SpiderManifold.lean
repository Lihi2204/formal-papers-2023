module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giorgi Khimshiashvili, Dirk Siersma, "Hooke
   and Coulomn Energy of Tripod Spiders", arXiv:2301.09314 (v1),
   https://arxiv.org/abs/2301.09314. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_09314.Basic
public import PaperLib.Geometry.Euclidean.AnnulusTrilateration
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Topology.Connected.PathConnected
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Configuration Space, Fiber Cardinalities, and Coordinates of 3-Leg Spiders (`arXiv:2301.09314v1`)

This module formalizes the 3-leg planar spider configuration space $\mathcal{C}$, workspace
projection, exact fiber cardinalities, algebraic semicircle/circle-intersection coordinate charts,
and generic / 3-hole transversality hypotheses from Section 2.5 of Giorgi Khimshiashvili and Dirk
Siersma, *"Hooke and Coulomb Energy of Tripod Spiders"* (`arXiv:2301.09314v1`).

## Main declarations

- `Papers.arxiv_2301_09314.SpiderConfiguration`: the configuration space
  $\mathcal{C} \subset (\mathbb{R}^2)^4$ of 4-tuples $(X, P, Q, R)$ satisfying the six link-length
  constraints around foot points $A, B, C$, equipped with the subspace topology, `T2Space`,
  `SecondCountableTopology`, and `CompactSpace`.
- `Papers.arxiv_2301_09314.spiderProj`: the workspace projection $(X, P, Q, R) \mapsto X$.
- `Papers.arxiv_2301_09314.rotateConfig`, `rotateHomeomorph`: cyclic $C_3$ leg-rotation
  homeomorphism preserving `spiderProj`.
- `Papers.arxiv_2301_09314.circleInterSigned`, `circleArcPoint`, `rot90CLM`,
  `orientReflect`, `orientReflectCLM`: smooth ($C^\infty$) planar circle-intersection, semicircle,
  quarter-turn, and reflection building blocks.
- `Papers.arxiv_2301_09314.range_spiderProj_eq_threeHoleWorkspace`: exact equality between the
  range of `spiderProj` and `threeHoleWorkspace` with radii $R_i = a_i + b_i$ and
  $r_i = |a_i - b_i|$.
- `Papers.arxiv_2301_09314.LegFiber`, `spiderFiberEquiv`, `natCard_spiderFiber_interior`,
  `natCard_spiderFiber_boundary`, `natCard_spiderFiber_corner`: exact fiber cardinalities
  $(8, 4, 2)$ over the interior, smooth boundary strata, and corner strata of the workspace.
- `Papers.arxiv_2301_09314.IsGenericSpider`, `IsThreeHoleSpider`,
  `example_isThreeHoleSpider`: generic transversality predicate, 3-hole disc workspace predicate,
  and an explicit rational non-vacuity witness.

## Source correspondence

- Section 2.5 (`Spider3Leg_Jan12.tex`, lines 226–236, 253–261): configuration space $\mathcal{C}$,
  projection $\pi : \mathcal{C} \to W$ onto the two-sided length workspace with inner radii
  $|a_i - b_i|$ and outer radii $a_i + b_i$, and covering degrees $(8, 4, 2)$.

## Formalization Notes

None.
-/

public section

open Filter Function Metric Set Topology unitInterval
open scoped RealInnerProductSpace ContDiff

namespace Papers.arxiv_2301_09314

/-! ### Section 1: Configuration Space Carrier, Projections, and Point-Set Topology -/

/-- Configuration space $\mathcal{C}$ of a 3-leg planar spider linkage anchored at foot points
`A, B, C` with elbow link lengths `a₁, a₂, a₃` and central link lengths `b₁, b₂, b₃`. -/
@[ext]
structure SpiderConfiguration (A B C : Plane) (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) : Type where
  /-- Central body joint $X$. -/
  X : Plane
  /-- Elbow joint $P$ of leg 1 (anchored at $A$). -/
  P : Plane
  /-- Elbow joint $Q$ of leg 2 (anchored at $B$). -/
  Q : Plane
  /-- Elbow joint $R$ of leg 3 (anchored at $C$). -/
  R : Plane
  /-- Link constraint $d(P, A) = a_1$. -/
  dist_P_A : dist P A = a₁
  /-- Link constraint $d(X, P) = b_1$. -/
  dist_X_P : dist X P = b₁
  /-- Link constraint $d(Q, B) = a_2$. -/
  dist_Q_B : dist Q B = a₂
  /-- Link constraint $d(X, Q) = b_2$. -/
  dist_X_Q : dist X Q = b₂
  /-- Link constraint $d(R, C) = a_3$. -/
  dist_R_C : dist R C = a₃
  /-- Link constraint $d(X, R) = b_3$. -/
  dist_X_R : dist X R = b₃

section Topology

variable {A B C : Plane} {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}

/-- Workspace projection $\pi : \mathcal{C} \to \mathbb{R}^2$ sending $(X, P, Q, R) \mapsto X$. -/
def spiderProj (c : SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃) : Plane :=
  c.X

/-- Definitional unfolding of `spiderProj`. -/
theorem spiderProj_def (c : SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃) :
    spiderProj c = c.X := by
  rfl

/-- Canonical ambient embedding $(X, P, Q, R) \in (\mathbb{R}^2)^4$. -/
def SpiderConfiguration.toProd (c : SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃) :
    Plane × Plane × Plane × Plane :=
  (c.X, c.P, c.Q, c.R)

/-- Definitional unfolding of `SpiderConfiguration.toProd`. -/
theorem SpiderConfiguration.toProd_def (c : SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃) :
    c.toProd = (c.X, c.P, c.Q, c.R) := by
  rfl

/-- `SpiderConfiguration.toProd` is injective. -/
theorem SpiderConfiguration.toProd_injective :
    Function.Injective (SpiderConfiguration.toProd (A := A) (B := B) (C := C)
      (a₁ := a₁) (b₁ := b₁) (a₂ := a₂) (b₂ := b₂) (a₃ := a₃) (b₃ := b₃)) := by
  intro c₁ c₂ h
  simp only [SpiderConfiguration.toProd] at h
  rcases Prod.ext_iff.mp h with ⟨hX, h1⟩
  rcases Prod.ext_iff.mp h1 with ⟨hP, h2⟩
  rcases Prod.ext_iff.mp h2 with ⟨hQ, hR⟩
  exact SpiderConfiguration.ext hX hP hQ hR

instance instTopologicalSpaceSpiderConfiguration :
    TopologicalSpace (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃) :=
  TopologicalSpace.induced SpiderConfiguration.toProd inferInstance

/-- `SpiderConfiguration.toProd` is a topological inducing map. -/
theorem SpiderConfiguration.isInducing_toProd :
    Topology.IsInducing (SpiderConfiguration.toProd (A := A) (B := B) (C := C)
      (a₁ := a₁) (b₁ := b₁) (a₂ := a₂) (b₂ := b₂) (a₃ := a₃) (b₃ := b₃)) :=
  ⟨rfl⟩

/-- `SpiderConfiguration.toProd` is a topological embedding. -/
theorem SpiderConfiguration.isEmbedding_toProd :
    Topology.IsEmbedding (SpiderConfiguration.toProd (A := A) (B := B) (C := C)
      (a₁ := a₁) (b₁ := b₁) (a₂ := a₂) (b₂ := b₂) (a₃ := a₃) (b₃ := b₃)) :=
  ⟨SpiderConfiguration.isInducing_toProd, SpiderConfiguration.toProd_injective⟩

/-- Exact description of the range of `SpiderConfiguration.toProd` in $(\mathbb{R}^2)^4$. -/
theorem SpiderConfiguration.range_toProd :
    Set.range (SpiderConfiguration.toProd (A := A) (B := B) (C := C)
      (a₁ := a₁) (b₁ := b₁) (a₂ := a₂) (b₂ := b₂) (a₃ := a₃) (b₃ := b₃)) =
      { p : Plane × Plane × Plane × Plane |
        dist p.2.1 A = a₁ ∧ dist p.1 p.2.1 = b₁ ∧
        dist p.2.2.1 B = a₂ ∧ dist p.1 p.2.2.1 = b₂ ∧
        dist p.2.2.2 C = a₃ ∧ dist p.1 p.2.2.2 = b₃ } := by
  ext ⟨X, P, Q, R⟩
  simp only [Set.mem_range, Set.mem_ofPred_eq, SpiderConfiguration.toProd_def]
  constructor
  · rintro ⟨c, hc⟩
    rcases Prod.ext_iff.mp hc with ⟨rfl, h1⟩
    rcases Prod.ext_iff.mp h1 with ⟨rfl, h2⟩
    rcases Prod.ext_iff.mp h2 with ⟨rfl, rfl⟩
    exact ⟨c.dist_P_A, c.dist_X_P, c.dist_Q_B, c.dist_X_Q, c.dist_R_C, c.dist_X_R⟩
  · rintro ⟨hPA, hXP, hQB, hXQ, hRC, hXR⟩
    exact ⟨⟨X, P, Q, R, hPA, hXP, hQB, hXQ, hRC, hXR⟩, rfl⟩

/-- `Set.range SpiderConfiguration.toProd` is closed in $(\mathbb{R}^2)^4$. -/
theorem SpiderConfiguration.isClosed_range_toProd :
    IsClosed (Set.range (SpiderConfiguration.toProd (A := A) (B := B) (C := C)
      (a₁ := a₁) (b₁ := b₁) (a₂ := a₂) (b₂ := b₂) (a₃ := a₃) (b₃ := b₃))) := by
  rw [SpiderConfiguration.range_toProd]
  have h1 : IsClosed { p : Plane × Plane × Plane × Plane | dist p.2.1 A = a₁ } :=
    isClosed_eq (continuous_dist.comp ((continuous_fst.comp continuous_snd).prodMk
      continuous_const)) continuous_const
  have h2 : IsClosed { p : Plane × Plane × Plane × Plane | dist p.1 p.2.1 = b₁ } :=
    isClosed_eq (continuous_dist.comp (continuous_fst.prodMk
      (continuous_fst.comp continuous_snd))) continuous_const
  have h3 : IsClosed { p : Plane × Plane × Plane × Plane | dist p.2.2.1 B = a₂ } :=
    isClosed_eq (continuous_dist.comp ((continuous_fst.comp
      (continuous_snd.comp continuous_snd)).prodMk continuous_const)) continuous_const
  have h4 : IsClosed { p : Plane × Plane × Plane × Plane | dist p.1 p.2.2.1 = b₂ } :=
    isClosed_eq (continuous_dist.comp (continuous_fst.prodMk
      (continuous_fst.comp (continuous_snd.comp continuous_snd)))) continuous_const
  have h5 : IsClosed { p : Plane × Plane × Plane × Plane | dist p.2.2.2 C = a₃ } :=
    isClosed_eq (continuous_dist.comp ((continuous_snd.comp
      (continuous_snd.comp continuous_snd)).prodMk continuous_const)) continuous_const
  have h6 : IsClosed { p : Plane × Plane × Plane × Plane | dist p.1 p.2.2.2 = b₃ } :=
    isClosed_eq (continuous_dist.comp (continuous_fst.prodMk
      (continuous_snd.comp (continuous_snd.comp continuous_snd)))) continuous_const
  exact h1.inter (h2.inter (h3.inter (h4.inter (h5.inter h6))))

/-- `SpiderConfiguration.toProd` is a closed embedding. -/
theorem SpiderConfiguration.isClosedEmbedding_toProd :
    Topology.IsClosedEmbedding (SpiderConfiguration.toProd (A := A) (B := B) (C := C)
      (a₁ := a₁) (b₁ := b₁) (a₂ := a₂) (b₂ := b₂) (a₃ := a₃) (b₃ := b₃)) :=
  ⟨SpiderConfiguration.isEmbedding_toProd, SpiderConfiguration.isClosed_range_toProd⟩

/-- `SpiderConfiguration.toProd` is continuous. -/
@[fun_prop]
theorem SpiderConfiguration.continuous_toProd :
    Continuous (SpiderConfiguration.toProd (A := A) (B := B) (C := C)
      (a₁ := a₁) (b₁ := b₁) (a₂ := a₂) (b₂ := b₂) (a₃ := a₃) (b₃ := b₃)) :=
  SpiderConfiguration.isInducing_toProd.continuous

/-- The workspace projection `spiderProj` is continuous. -/
@[fun_prop]
theorem continuous_spiderProj :
    Continuous (spiderProj (A := A) (B := B) (C := C)
      (a₁ := a₁) (b₁ := b₁) (a₂ := a₂) (b₂ := b₂) (a₃ := a₃) (b₃ := b₃)) :=
  continuous_fst.comp SpiderConfiguration.continuous_toProd

/-- Continuity of the leg-1 elbow projection `c ↦ c.P`. -/
@[fun_prop]
theorem continuous_spiderP :
    Continuous (fun c : SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃ ↦ c.P) :=
  (continuous_fst.comp continuous_snd).comp SpiderConfiguration.continuous_toProd

/-- Continuity of the leg-2 elbow projection `c ↦ c.Q`. -/
@[fun_prop]
theorem continuous_spiderQ :
    Continuous (fun c : SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃ ↦ c.Q) :=
  (continuous_fst.comp (continuous_snd.comp continuous_snd)).comp
    SpiderConfiguration.continuous_toProd

/-- Continuity of the leg-3 elbow projection `c ↦ c.R`. -/
@[fun_prop]
theorem continuous_spiderR :
    Continuous (fun c : SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃ ↦ c.R) :=
  (continuous_snd.comp (continuous_snd.comp continuous_snd)).comp
    SpiderConfiguration.continuous_toProd

instance instT2SpaceSpiderConfiguration :
    T2Space (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃) :=
  SpiderConfiguration.isEmbedding_toProd.t2Space

instance instSecondCountableTopologySpiderConfiguration :
    SecondCountableTopology (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃) :=
  SpiderConfiguration.isEmbedding_toProd.secondCountableTopology

instance instCompactSpaceSpiderConfiguration :
    CompactSpace (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃) := by
  refine ⟨?_⟩
  rw [SpiderConfiguration.isInducing_toProd.isCompact_iff, Set.image_univ]
  have hsub :
      Set.range (SpiderConfiguration.toProd (A := A) (B := B) (C := C)
        (a₁ := a₁) (b₁ := b₁) (a₂ := a₂) (b₂ := b₂) (a₃ := a₃) (b₃ := b₃)) ⊆
        Metric.closedBall A (a₁ + b₁) ×ˢ Metric.closedBall A a₁ ×ˢ
          Metric.closedBall B a₂ ×ˢ Metric.closedBall C a₃ := by
    rintro p ⟨c, rfl⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [Metric.mem_closedBall, SpiderConfiguration.toProd_def]
      calc
        dist c.X A ≤ dist c.X c.P + dist c.P A := dist_triangle c.X c.P A
        _ = b₁ + a₁ := by rw [c.dist_X_P, c.dist_P_A]
        _ = a₁ + b₁ := add_comm _ _
    · simp only [Metric.mem_closedBall, SpiderConfiguration.toProd_def, c.dist_P_A, le_rfl]
    · simp only [Metric.mem_closedBall, SpiderConfiguration.toProd_def, c.dist_Q_B, le_rfl]
    · simp only [Metric.mem_closedBall, SpiderConfiguration.toProd_def, c.dist_R_C, le_rfl]
  have hcomp : IsCompact (Metric.closedBall A (a₁ + b₁) ×ˢ Metric.closedBall A a₁ ×ˢ
      Metric.closedBall B a₂ ×ˢ Metric.closedBall C a₃) :=
    (isCompact_closedBall A (a₁ + b₁)).prod ((isCompact_closedBall A a₁).prod
      ((isCompact_closedBall B a₂).prod (isCompact_closedBall C a₃)))
  exact hcomp.of_isClosed_subset SpiderConfiguration.isClosed_range_toProd hsub

/-- Cyclic $C_3$ leg rotation $(X, P, Q, R) \mapsto (X, Q, R, P)$. -/
def rotateConfig (c : SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃) :
    SpiderConfiguration B C A a₂ b₂ a₃ b₃ a₁ b₁ where
  X := c.X
  P := c.Q
  Q := c.R
  R := c.P
  dist_P_A := c.dist_Q_B
  dist_X_P := c.dist_X_Q
  dist_Q_B := c.dist_R_C
  dist_X_Q := c.dist_X_R
  dist_R_C := c.dist_P_A
  dist_X_R := c.dist_X_P

@[simp]
theorem rotateConfig_X (c : SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃) :
    (rotateConfig c).X = c.X := by
  rfl

@[simp]
theorem rotateConfig_P (c : SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃) :
    (rotateConfig c).P = c.Q := by
  rfl

@[simp]
theorem rotateConfig_Q (c : SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃) :
    (rotateConfig c).Q = c.R := by
  rfl

@[simp]
theorem rotateConfig_R (c : SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃) :
    (rotateConfig c).R = c.P := by
  rfl

@[simp]
theorem spiderProj_rotateConfig (c : SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃) :
    spiderProj (rotateConfig c) = spiderProj c := by
  rfl

/-- Continuity of `rotateConfig`. -/
@[fun_prop]
theorem continuous_rotateConfig :
    Continuous (rotateConfig (A := A) (B := B) (C := C)
      (a₁ := a₁) (b₁ := b₁) (a₂ := a₂) (b₂ := b₂) (a₃ := a₃) (b₃ := b₃)) := by
  rw [SpiderConfiguration.isInducing_toProd.continuous_iff]
  exact continuous_spiderProj.prodMk
    (continuous_spiderQ.prodMk (continuous_spiderR.prodMk continuous_spiderP))

/-- Homeomorphism given by cyclic leg rotation $(X, P, Q, R) \mapsto (X, Q, R, P)$. -/
def rotateHomeomorph :
    SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃ ≃ₜ
      SpiderConfiguration B C A a₂ b₂ a₃ b₃ a₁ b₁ where
  toFun := rotateConfig
  invFun := rotateConfig ∘ rotateConfig
  left_inv c := by ext <;> rfl
  right_inv c := by ext <;> rfl
  continuous_toFun := continuous_rotateConfig
  continuous_invFun := continuous_rotateConfig.comp continuous_rotateConfig

@[simp]
theorem rotateHomeomorph_apply (c : SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃) :
    rotateHomeomorph c = rotateConfig c := by
  rfl

@[simp]
theorem rotateHomeomorph_symm_apply (c : SpiderConfiguration B C A a₂ b₂ a₃ b₃ a₁ b₁) :
    rotateHomeomorph.symm c = rotateConfig (rotateConfig c) := by
  rfl

end Topology

/-! ### Section 2: Circle Intersection Smoothness and Algebraic Coordinate Maps -/

section AlgebraicCoordinates

/-- Signed circle-circle intersection selector: `circleInterPos` when `0 ≤ s` and
`circleInterNeg` when `s < 0`. -/
noncomputable def circleInterSigned (c₁ c₂ : Plane) (r₁ r₂ s : ℝ) : Plane :=
  if 0 ≤ s then EuclideanGeometry.circleInterPos c₁ c₂ r₁ r₂
  else EuclideanGeometry.circleInterNeg c₁ c₂ r₁ r₂

/-- Definitional unfolding of `circleInterSigned` when `0 ≤ s`. -/
theorem circleInterSigned_pos {c₁ c₂ : Plane} {r₁ r₂ s : ℝ} (hs : 0 ≤ s) :
    circleInterSigned c₁ c₂ r₁ r₂ s = EuclideanGeometry.circleInterPos c₁ c₂ r₁ r₂ := by
  simp [circleInterSigned, hs]

/-- Definitional unfolding of `circleInterSigned` when `s < 0`. -/
theorem circleInterSigned_neg {c₁ c₂ : Plane} {r₁ r₂ s : ℝ} (hs : s < 0) :
    circleInterSigned c₁ c₂ r₁ r₂ s = EuclideanGeometry.circleInterNeg c₁ c₂ r₁ r₂ := by
  simp [circleInterSigned, not_le.mpr hs]

theorem dist_circleInterSigned_left {c₁ c₂ : Plane} {r₁ r₂ s : ℝ} (hne : c₁ ≠ c₂)
    (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (hlo : |r₁ - r₂| ≤ dist c₁ c₂)
    (hhi : dist c₁ c₂ ≤ r₁ + r₂) :
    dist (circleInterSigned c₁ c₂ r₁ r₂ s) c₁ = r₁ := by
  by_cases hs : 0 ≤ s
  · rw [circleInterSigned_pos hs]
    exact EuclideanGeometry.dist_circleInterPos_left hne hr₁ hr₂ hlo hhi
  · rw [circleInterSigned_neg (not_le.mp hs)]
    exact EuclideanGeometry.dist_circleInterNeg_left hne hr₁ hr₂ hlo hhi

theorem dist_circleInterSigned_right {c₁ c₂ : Plane} {r₁ r₂ s : ℝ} (hne : c₁ ≠ c₂)
    (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (hlo : |r₁ - r₂| ≤ dist c₁ c₂)
    (hhi : dist c₁ c₂ ≤ r₁ + r₂) :
    dist (circleInterSigned c₁ c₂ r₁ r₂ s) c₂ = r₂ := by
  by_cases hs : 0 ≤ s
  · rw [circleInterSigned_pos hs]
    exact EuclideanGeometry.dist_circleInterPos_right hne hr₁ hr₂ hlo hhi
  · rw [circleInterSigned_neg (not_le.mp hs)]
    exact EuclideanGeometry.dist_circleInterNeg_right hne hr₁ hr₂ hlo hhi

private lemma circle_discriminant_pos {d r₁ r₂ : ℝ} (_hr₁ : 0 ≤ r₁) (_hr₂ : 0 ≤ r₂)
    (hlo : |r₁ - r₂| < d) (hhi : d < r₁ + r₂) :
    0 < r₁ ^ 2 - ((d ^ 2 + r₁ ^ 2 - r₂ ^ 2) / (2 * d)) ^ 2 := by
  have hd : 0 < d := lt_of_le_of_lt (abs_nonneg _) hlo
  have h1 : 0 < (r₁ + r₂) ^ 2 - d ^ 2 := by nlinarith
  have h2 : 0 < d ^ 2 - (r₁ - r₂) ^ 2 := by
    have : (r₁ - r₂) ^ 2 < d ^ 2 := by
      rw [← sq_abs (r₁ - r₂)]
      nlinarith [abs_nonneg (r₁ - r₂)]
    linarith
  have hid :
      4 * d ^ 2 * (r₁ ^ 2 - ((d ^ 2 + r₁ ^ 2 - r₂ ^ 2) / (2 * d)) ^ 2) =
        ((r₁ + r₂) ^ 2 - d ^ 2) * (d ^ 2 - (r₁ - r₂) ^ 2) := by
    field_simp [hd.ne']
    ring
  nlinarith [mul_pos h1 h2, sq_pos_of_pos hd]

theorem planarCross_circleInterSigned_pos_of_strict {c₁ c₂ : Plane} {r₁ r₂ s : ℝ}
    (hs : s ≠ 0) (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (hlo : |r₁ - r₂| < dist c₁ c₂) (hhi : dist c₁ c₂ < r₁ + r₂) :
    0 < s * EuclideanGeometry.planarCross (c₂ - c₁) (circleInterSigned c₁ c₂ r₁ r₂ s - c₁) := by
  have hd : 0 < dist c₁ c₂ := lt_of_le_of_lt (abs_nonneg _) hlo
  have hne : c₁ ≠ c₂ := dist_pos.mp hd
  have hdisc := circle_discriminant_pos hr₁ hr₂ hlo hhi
  have hsqrt : 0 < Real.sqrt (max 0
      (r₁ ^ 2 - ((dist c₁ c₂ ^ 2 + r₁ ^ 2 - r₂ ^ 2) / (2 * dist c₁ c₂)) ^ 2)) := by
    rw [max_eq_right hdisc.le]
    exact Real.sqrt_pos.mpr hdisc
  rcases lt_or_gt_of_ne hs with hlt | hgt
  · rw [circleInterSigned_neg hlt, EuclideanGeometry.planarCross_circleInterNeg hne]
    nlinarith [mul_pos hd hsqrt]
  · rw [circleInterSigned_pos hgt.le, EuclideanGeometry.planarCross_circleInterPos hne]
    nlinarith [mul_pos hd hsqrt]

theorem eq_circleInterSigned_of_dist_eq {c₁ c₂ x : Plane} {r₁ r₂ s : ℝ} (hne : c₁ ≠ c₂)
    (hx₁ : dist x c₁ = r₁) (hx₂ : dist x c₂ = r₂)
    (hside : 0 < s * EuclideanGeometry.planarCross (c₂ - c₁) (x - c₁)) :
    x = circleInterSigned c₁ c₂ r₁ r₂ s := by
  rcases lt_trichotomy s 0 with hlt | rfl | hgt
  · rw [circleInterSigned_neg hlt]
    have hcr : EuclideanGeometry.planarCross (c₂ - c₁) (x - c₁) < 0 := by nlinarith
    exact EuclideanGeometry.eq_circleInterNeg_of_dist_eq hne hx₁ hx₂ hcr.le
  · simp at hside
  · rw [circleInterSigned_pos hgt.le]
    have hcr : 0 < EuclideanGeometry.planarCross (c₂ - c₁) (x - c₁) := by nlinarith
    exact EuclideanGeometry.eq_circleInterPos_of_dist_eq hne hx₁ hx₂ hcr.le

/-- `circleInterPos` and `circleInterNeg` agree when `dist c₁ c₂ = |r₁ - r₂|` or `r₁ + r₂`. -/
theorem circleInterPos_eq_circleInterNeg_of_boundary {c₁ c₂ : Plane} {r₁ r₂ : ℝ}
    (hne : c₁ ≠ c₂) (hb : dist c₁ c₂ = |r₁ - r₂| ∨ dist c₁ c₂ = r₁ + r₂) :
    EuclideanGeometry.circleInterPos c₁ c₂ r₁ r₂ =
      EuclideanGeometry.circleInterNeg c₁ c₂ r₁ r₂ := by
  have hd : dist c₁ c₂ ≠ 0 := dist_ne_zero.mpr hne
  have hid :
      4 * dist c₁ c₂ ^ 2 *
          (r₁ ^ 2 - ((dist c₁ c₂ ^ 2 + r₁ ^ 2 - r₂ ^ 2) / (2 * dist c₁ c₂)) ^ 2) =
        ((r₁ + r₂) ^ 2 - dist c₁ c₂ ^ 2) * (dist c₁ c₂ ^ 2 - (r₁ - r₂) ^ 2) := by
    field_simp [hd]
    ring
  have hzero : r₁ ^ 2 - ((dist c₁ c₂ ^ 2 + r₁ ^ 2 - r₂ ^ 2) / (2 * dist c₁ c₂)) ^ 2 = 0 := by
    have hprod : ((r₁ + r₂) ^ 2 - dist c₁ c₂ ^ 2) * (dist c₁ c₂ ^ 2 - (r₁ - r₂) ^ 2) = 0 := by
      rcases hb with h | h
      · have hsq : dist c₁ c₂ ^ 2 = (r₁ - r₂) ^ 2 := by rw [h, sq_abs]
        rw [hsq, sub_self, mul_zero]
      · rw [h, sub_self, zero_mul]
    rw [hprod] at hid
    have hd2 : 4 * dist c₁ c₂ ^ 2 ≠ 0 := by positivity
    exact (mul_eq_zero.mp hid).resolve_left hd2
  simp only [EuclideanGeometry.circleInterPos_def, EuclideanGeometry.circleInterNeg_def,
    hzero, max_self, Real.sqrt_zero, zero_smul, add_zero, sub_zero]

/-- Counterclockwise $90^\circ$ rotation on `Plane` as a continuous linear map. -/
noncomputable def rot90CLM : Plane →L[ℝ] Plane :=
  ({ toFun := EuclideanGeometry.rot90
     map_add' := EuclideanGeometry.rot90_add
     map_smul' := fun c v ↦ EuclideanGeometry.rot90_smul c v } :
    Plane →ₗ[ℝ] Plane).toContinuousLinearMap

@[simp]
theorem rot90CLM_apply (v : Plane) : rot90CLM v = EuclideanGeometry.rot90 v := by
  rfl

private lemma continuousOn_circleInter_sgn (r₁ r₂ sgn : ℝ) :
    ContinuousOn (fun p : Plane × Plane ↦
      p.1 + ((dist p.1 p.2 ^ 2 + r₁ ^ 2 - r₂ ^ 2) / (2 * dist p.1 p.2)) •
          ((dist p.1 p.2)⁻¹ • (p.2 - p.1)) +
        (sgn * Real.sqrt (max 0 (r₁ ^ 2 - ((dist p.1 p.2 ^ 2 + r₁ ^ 2 - r₂ ^ 2) /
          (2 * dist p.1 p.2)) ^ 2))) • EuclideanGeometry.rot90
            ((dist p.1 p.2)⁻¹ • (p.2 - p.1)))
      { p : Plane × Plane | p.1 ≠ p.2 } := by
  have hL : (fun p : Plane × Plane ↦
      p.1 + ((dist p.1 p.2 ^ 2 + r₁ ^ 2 - r₂ ^ 2) / (2 * dist p.1 p.2)) •
          ((dist p.1 p.2)⁻¹ • (p.2 - p.1)) +
        (sgn * Real.sqrt (max 0 (r₁ ^ 2 - ((dist p.1 p.2 ^ 2 + r₁ ^ 2 - r₂ ^ 2) /
          (2 * dist p.1 p.2)) ^ 2))) • EuclideanGeometry.rot90
            ((dist p.1 p.2)⁻¹ • (p.2 - p.1))) =
      fun p : Plane × Plane ↦
        p.1 + ((dist p.1 p.2 ^ 2 + r₁ ^ 2 - r₂ ^ 2) / (2 * dist p.1 p.2)) •
            ((dist p.1 p.2)⁻¹ • (p.2 - p.1)) +
          (sgn * Real.sqrt (max 0 (r₁ ^ 2 - ((dist p.1 p.2 ^ 2 + r₁ ^ 2 - r₂ ^ 2) /
            (2 * dist p.1 p.2)) ^ 2))) • rot90CLM ((dist p.1 p.2)⁻¹ • (p.2 - p.1)) := by
    ext p; simp only [rot90CLM_apply]
  rw [hL]
  have hd : ContinuousOn (fun p : Plane × Plane ↦ dist p.1 p.2) { p | p.1 ≠ p.2 } :=
    continuous_dist.continuousOn
  have hdnz : ∀ p ∈ ({ p : Plane × Plane | p.1 ≠ p.2 } : Set (Plane × Plane)),
      dist p.1 p.2 ≠ 0 :=
    fun p hp ↦ dist_ne_zero.mpr hp
  have hu : ContinuousOn (fun p : Plane × Plane ↦ (dist p.1 p.2)⁻¹ • (p.2 - p.1))
      { p | p.1 ≠ p.2 } :=
    (hd.inv₀ hdnz).smul (continuous_snd.continuousOn.sub continuous_fst.continuousOn)
  have ha : ContinuousOn
      (fun p : Plane × Plane ↦ (dist p.1 p.2 ^ 2 + r₁ ^ 2 - r₂ ^ 2) / (2 * dist p.1 p.2))
      { p | p.1 ≠ p.2 } :=
    (((hd.pow 2).add continuousOn_const).sub continuousOn_const).div
      (continuousOn_const.mul hd) (fun p hp ↦ mul_ne_zero two_ne_zero (hdnz p hp))
  have hh : ContinuousOn (fun p : Plane × Plane ↦ sgn *
      Real.sqrt (max 0 (r₁ ^ 2 - ((dist p.1 p.2 ^ 2 + r₁ ^ 2 - r₂ ^ 2) /
        (2 * dist p.1 p.2)) ^ 2))) { p | p.1 ≠ p.2 } :=
    continuousOn_const.mul (continuousOn_const.sup (continuousOn_const.sub (ha.pow 2))).sqrt
  exact ((continuous_fst.continuousOn.add (ha.smul hu)).add
    (hh.smul (rot90CLM.continuous.comp_continuousOn hu)))

/-- Continuity of `circleInterPos` on `{ p : Plane × Plane | p.1 ≠ p.2 }`. -/
theorem continuousOn_circleInterPos (r₁ r₂ : ℝ) :
    ContinuousOn (fun p : Plane × Plane ↦ EuclideanGeometry.circleInterPos p.1 p.2 r₁ r₂)
      { p : Plane × Plane | p.1 ≠ p.2 } :=
  (continuousOn_circleInter_sgn r₁ r₂ 1).congr fun p _ ↦ by
    simp [EuclideanGeometry.circleInterPos_def]

/-- Continuity of `circleInterNeg` on `{ p : Plane × Plane | p.1 ≠ p.2 }`. -/
theorem continuousOn_circleInterNeg (r₁ r₂ : ℝ) :
    ContinuousOn (fun p : Plane × Plane ↦ EuclideanGeometry.circleInterNeg p.1 p.2 r₁ r₂)
      { p : Plane × Plane | p.1 ≠ p.2 } :=
  (continuousOn_circleInter_sgn r₁ r₂ (-1)).congr fun p _ ↦ by
    simp [EuclideanGeometry.circleInterNeg_def, sub_eq_add_neg, neg_smul]

/-- Continuity of `circleInterSigned` on `{ p : Plane × Plane | p.1 ≠ p.2 }`. -/
theorem continuousOn_circleInterSigned (r₁ r₂ s : ℝ) :
    ContinuousOn (fun p : Plane × Plane ↦ circleInterSigned p.1 p.2 r₁ r₂ s)
      { p : Plane × Plane | p.1 ≠ p.2 } := by
  by_cases hs : 0 ≤ s
  · simp only [circleInterSigned, hs, ↓reduceIte]
    exact continuousOn_circleInterPos r₁ r₂
  · simp only [circleInterSigned, hs, ↓reduceIte]
    exact continuousOn_circleInterNeg r₁ r₂

/-- Smoothness ($C^\infty$) of `circleInterSigned` on the open transverse annulus domain
`{ p : Plane × Plane | |r₁ - r₂| < dist p.1 p.2 ∧ dist p.1 p.2 < r₁ + r₂ }`. -/
theorem contDiffOn_circleInterSigned {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (s : ℝ) :
    ContDiffOn ℝ ∞ (fun p : Plane × Plane ↦ circleInterSigned p.1 p.2 r₁ r₂ s)
      { p : Plane × Plane | |r₁ - r₂| < dist p.1 p.2 ∧ dist p.1 p.2 < r₁ + r₂ } := by
  set U : Set (Plane × Plane) :=
    { p : Plane × Plane | |r₁ - r₂| < dist p.1 p.2 ∧ dist p.1 p.2 < r₁ + r₂ }
  have hdnz : ∀ p ∈ U, dist p.1 p.2 ≠ 0 := by
    rintro p ⟨hlo, -⟩
    exact (lt_of_le_of_lt (abs_nonneg _) hlo).ne'
  have hnorm_sq : ContDiffOn ℝ ∞ (fun p : Plane × Plane ↦ ‖p.1 - p.2‖ ^ 2) U :=
    (ContDiff.norm_sq (𝕜 := ℝ) (contDiff_fst.sub contDiff_snd)).contDiffOn
  have hd : ContDiffOn ℝ ∞ (fun p : Plane × Plane ↦ dist p.1 p.2) U := by
    have heq : (fun p : Plane × Plane ↦ dist p.1 p.2) =
        fun p : Plane × Plane ↦ Real.sqrt (‖p.1 - p.2‖ ^ 2) := by
      ext p
      rw [dist_eq_norm, Real.sqrt_sq (norm_nonneg _)]
    rw [heq]
    refine hnorm_sq.sqrt fun p hp ↦ ?_
    rw [← dist_eq_norm]
    exact pow_ne_zero 2 (hdnz p hp)
  have hu : ContDiffOn ℝ ∞ (fun p : Plane × Plane ↦ (dist p.1 p.2)⁻¹ • (p.2 - p.1)) U :=
    (hd.inv hdnz).smul (contDiff_snd.sub contDiff_fst).contDiffOn
  have ha : ContDiffOn ℝ ∞
      (fun p : Plane × Plane ↦ (dist p.1 p.2 ^ 2 + r₁ ^ 2 - r₂ ^ 2) / (2 * dist p.1 p.2)) U :=
    (((hd.pow 2).add contDiffOn_const).sub contDiffOn_const).div
      (contDiffOn_const.mul hd) (fun p hp ↦ mul_ne_zero two_ne_zero (hdnz p hp))
  have hrad_pos : ∀ p ∈ U,
      0 < r₁ ^ 2 - ((dist p.1 p.2 ^ 2 + r₁ ^ 2 - r₂ ^ 2) / (2 * dist p.1 p.2)) ^ 2 :=
    fun p ⟨hlo, hhi⟩ ↦ circle_discriminant_pos hr₁ hr₂ hlo hhi
  have hh_raw : ContDiffOn ℝ ∞ (fun p : Plane × Plane ↦
      Real.sqrt (r₁ ^ 2 - ((dist p.1 p.2 ^ 2 + r₁ ^ 2 - r₂ ^ 2) /
        (2 * dist p.1 p.2)) ^ 2)) U :=
    (contDiffOn_const.sub (ha.pow 2)).sqrt (fun p hp ↦ (hrad_pos p hp).ne')
  have hh : ContDiffOn ℝ ∞ (fun p : Plane × Plane ↦
      Real.sqrt (max 0 (r₁ ^ 2 - ((dist p.1 p.2 ^ 2 + r₁ ^ 2 - r₂ ^ 2) /
        (2 * dist p.1 p.2)) ^ 2))) U :=
    hh_raw.congr fun p hp ↦ by rw [max_eq_right (hrad_pos p hp).le]
  by_cases hs : 0 ≤ s
  · refine ((contDiff_fst.contDiffOn.add (ha.smul hu)).add
      (hh.smul (rot90CLM.contDiff.comp_contDiffOn hu))).congr ?_
    intro p _
    rw [circleInterSigned_pos hs, EuclideanGeometry.circleInterPos_def]
    simp only [Function.comp_def, rot90CLM_apply]
    rfl
  · refine ((contDiff_fst.contDiffOn.add (ha.smul hu)).sub
      (hh.smul (rot90CLM.contDiff.comp_contDiffOn hu))).congr ?_
    intro p _
    rw [circleInterSigned_neg (not_le.mp hs), EuclideanGeometry.circleInterNeg_def]
    simp only [Function.comp_def, rot90CLM_apply]
    rfl

/-- Smooth ($C^\infty$) semicircle parametrization around center `A` of radius `a` along unit
direction `u`: $y \mapsto A + \sqrt{a^2 - y^2} u + y \mathrm{rot90}(u)$. -/
noncomputable def circleArcPoint (A u : Plane) (a y : ℝ) : Plane :=
  A + Real.sqrt (a ^ 2 - y ^ 2) • u + y • EuclideanGeometry.rot90 u

/-- Definitional unfolding of `circleArcPoint`. -/
theorem circleArcPoint_def (A u : Plane) (a y : ℝ) :
    circleArcPoint A u a y =
      A + Real.sqrt (a ^ 2 - y ^ 2) • u + y • EuclideanGeometry.rot90 u := by
  rfl

theorem dist_circleArcPoint {A u : Plane} {a y : ℝ} (hu : ‖u‖ = 1) (ha : 0 < a)
    (hy : |y| ≤ a) :
    dist (circleArcPoint A u a y) A = a := by
  have hrad : 0 ≤ a ^ 2 - y ^ 2 := by
    have : y ^ 2 ≤ a ^ 2 := by rw [← sq_abs y]; nlinarith [abs_nonneg y]
    linarith
  have h1 : ‖Real.sqrt (a ^ 2 - y ^ 2) • u + y • EuclideanGeometry.rot90 u‖ ^ 2 = a ^ 2 := by
    rw [EuclideanGeometry.norm_sq_eq_inner_sq_add_inner_rot90_sq hu, inner_add_left,
      inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      EuclideanGeometry.norm_rot90, hu, EuclideanGeometry.inner_rot90_self,
      EuclideanGeometry.inner_self_rot90]
    have hsq : Real.sqrt (a ^ 2 - y ^ 2) ^ 2 = a ^ 2 - y ^ 2 := Real.sq_sqrt hrad
    nlinarith
  have h2 : dist (circleArcPoint A u a y) A ^ 2 = a ^ 2 := by
    rw [circleArcPoint_def, dist_eq_norm]
    simpa only [add_assoc, add_sub_cancel_left] using h1
  nlinarith [dist_nonneg (x := circleArcPoint A u a y) (y := A)]

theorem inner_circleArcPoint_sub {A u : Plane} {a y : ℝ} (hu : ‖u‖ = 1) :
    ⟪circleArcPoint A u a y - A, u⟫ = Real.sqrt (a ^ 2 - y ^ 2) := by
  rw [circleArcPoint_def, add_assoc, add_sub_cancel_left, inner_add_left,
    real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu,
    EuclideanGeometry.inner_rot90_self]
  ring

theorem inner_circleArcPoint_rot90 {A u : Plane} {a y : ℝ} (hu : ‖u‖ = 1) :
    ⟪circleArcPoint A u a y - A, EuclideanGeometry.rot90 u⟫ = y := by
  rw [circleArcPoint_def, add_assoc, add_sub_cancel_left, inner_add_left,
    real_inner_smul_left, real_inner_smul_left, EuclideanGeometry.inner_self_rot90,
    real_inner_self_eq_norm_sq, EuclideanGeometry.norm_rot90, hu]
  ring

theorem eq_circleArcPoint_of_dist_eq {A u P : Plane} {a : ℝ} (hu : ‖u‖ = 1)
    (hdist : dist P A = a) (hpos : 0 < ⟪P - A, u⟫) :
    P = circleArcPoint A u a ⟪P - A, EuclideanGeometry.rot90 u⟫ := by
  have hdecomp := EuclideanGeometry.eq_inner_smul_add_rot90_of_norm_eq_one hu (P - A)
  have hnorm : ‖P - A‖ ^ 2 = a ^ 2 := by rw [← dist_eq_norm, hdist]
  have hpy := EuclideanGeometry.norm_sq_eq_inner_sq_add_inner_rot90_sq hu (P - A)
  have hrad : ⟪P - A, u⟫ ^ 2 = a ^ 2 - ⟪P - A, EuclideanGeometry.rot90 u⟫ ^ 2 := by linarith
  have hsq : ⟪P - A, u⟫ = Real.sqrt (a ^ 2 - ⟪P - A, EuclideanGeometry.rot90 u⟫ ^ 2) := by
    rw [← hrad, Real.sqrt_sq hpos.le]
  rw [circleArcPoint_def, add_assoc]
  calc
    P = A + (P - A) := by abel
    _ = A + (⟪P - A, u⟫ • u + ⟪P - A, EuclideanGeometry.rot90 u⟫ • EuclideanGeometry.rot90 u) := by
          rw [← hdecomp]
    _ = _ := by rw [hsq]

@[simp]
theorem circleArcPoint_zero {A u : Plane} {a : ℝ} (ha : 0 ≤ a) :
    circleArcPoint A u a 0 = A + a • u := by
  simp [circleArcPoint_def, Real.sqrt_sq ha]

/-- Smoothness ($C^\infty$) of `circleArcPoint A u a` on `Ioo (-a) a`. -/
theorem contDiffOn_circleArcPoint (A u : Plane) (a : ℝ) :
    ContDiffOn ℝ ∞ (circleArcPoint A u a) (Ioo (-a) a) := by
  have hrad : ∀ y ∈ Ioo (-a) a, a ^ 2 - y ^ 2 ≠ 0 := by
    rintro y ⟨h1, h2⟩
    nlinarith
  have h1 : ContDiffOn ℝ ∞ (fun y : ℝ ↦ Real.sqrt (a ^ 2 - y ^ 2)) (Ioo (-a) a) :=
    (contDiff_const.sub (contDiff_id.pow 2)).contDiffOn.sqrt hrad
  exact ((contDiffOn_const.add (h1.smul contDiffOn_const)).add
    (contDiffOn_id.smul contDiffOn_const)).congr fun _ _ ↦ rfl

/-- Linear reflection across the horizontal axis when `b = true`, identity when `b = false`. -/
def orientReflect (b : Bool) (v : Plane) : Plane :=
  if b then WithLp.toLp 2 ![v 0, -v 1] else v

@[simp]
theorem orientReflect_false (v : Plane) : orientReflect false v = v := by
  rfl

@[simp]
theorem orientReflect_true (v : Plane) :
    orientReflect true v = WithLp.toLp 2 ![v 0, -v 1] := by
  rfl

@[simp]
theorem orientReflect_zero (b : Bool) : orientReflect b 0 = 0 := by
  cases b
  · rfl
  · ext i; fin_cases i <;> simp [orientReflect]

@[simp]
theorem orientReflect_orientReflect (b : Bool) (v : Plane) :
    orientReflect b (orientReflect b v) = v := by
  cases b
  · rfl
  · ext i; fin_cases i <;> simp [orientReflect]

theorem orientReflect_add (b : Bool) (u v : Plane) :
    orientReflect b (u + v) = orientReflect b u + orientReflect b v := by
  cases b
  · rfl
  · ext i; fin_cases i <;> simp [orientReflect, add_comm]

theorem orientReflect_smul (b : Bool) (c : ℝ) (v : Plane) :
    orientReflect b (c • v) = c • orientReflect b v := by
  cases b
  · rfl
  · ext i; fin_cases i <;> simp [orientReflect]

/-- Reflection `orientReflect b` on `Plane` as a continuous linear map. -/
noncomputable def orientReflectCLM (b : Bool) : Plane →L[ℝ] Plane :=
  ({ toFun := orientReflect b
     map_add' := orientReflect_add b
     map_smul' := orientReflect_smul b } : Plane →ₗ[ℝ] Plane).toContinuousLinearMap

@[simp]
theorem orientReflectCLM_apply (b : Bool) (v : Plane) :
    orientReflectCLM b v = orientReflect b v := by
  rfl

/-- `orientReflect b` is smooth ($C^\infty$) everywhere on `Plane`. -/
theorem contDiff_orientReflect (b : Bool) : ContDiff ℝ ∞ (orientReflect b) := by
  rw [show orientReflect b = orientReflectCLM b from
    funext fun v ↦ (orientReflectCLM_apply b v).symm]
  exact (orientReflectCLM b).contDiff

/-- Real sign $\pm 1$ indexed by `Bool`: `false ↦ 1`, `true ↦ -1`. -/
@[expose] def signBool (b : Bool) : ℝ :=
  if b then -1 else 1

@[simp]
theorem signBool_false : signBool false = 1 := by
  rfl

@[simp]
theorem signBool_true : signBool true = -1 := by
  rfl

@[simp]
theorem signBool_ne_zero (b : Bool) : signBool b ≠ 0 := by
  cases b <;> norm_num

@[simp]
theorem signBool_sq (b : Bool) : signBool b ^ 2 = 1 := by
  cases b <;> norm_num

@[simp]
theorem signBool_xor (a b : Bool) : signBool (xor a b) = signBool a * signBool b := by
  cases a <;> cases b <;> norm_num

@[simp]
theorem signBool_not (b : Bool) : signBool (!b) = -signBool b := by
  cases b <;> norm_num

@[simp]
theorem orientReflect_apply_zero (b : Bool) (v : Plane) : orientReflect b v 0 = v 0 := by
  cases b <;> simp

@[simp]
theorem orientReflect_apply_one (b : Bool) (v : Plane) :
    orientReflect b v 1 = signBool b * v 1 := by
  cases b <;> simp

theorem orientReflect_sub (b : Bool) (u v : Plane) :
    orientReflect b u - orientReflect b v = orientReflect b (u - v) := by
  have h : u - v = u + (-1 : ℝ) • v := by module
  rw [h, orientReflect_add, orientReflect_smul]
  module

@[simp]
theorem norm_orientReflect (b : Bool) (v : Plane) : ‖orientReflect b v‖ = ‖v‖ := by
  have hsq : ‖orientReflect b v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, PiLp.inner_apply,
      PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Fin.isValue, RCLike.inner_apply, conj_trivial, orientReflect_apply_zero,
      orientReflect_apply_one]
    have hsb := signBool_sq b
    nlinarith
  nlinarith [norm_nonneg (orientReflect b v), norm_nonneg v]

@[simp]
theorem dist_orientReflect (b : Bool) (u v : Plane) :
    dist (orientReflect b u) (orientReflect b v) = dist u v := by
  rw [dist_eq_norm, dist_eq_norm, orientReflect_sub]
  exact norm_orientReflect b (u - v)

end AlgebraicCoordinates

/-! ### Section 3: Workspace Projection Image and Exact Fiber Cardinalities (8, 4, 2) -/

section WorkspaceAndFibers

private lemma annulus_bounds_of_dist {A X P : Plane} {a b : ℝ} (hPA : dist P A = a)
    (hXP : dist X P = b) :
    |a - b| ≤ dist X A ∧ dist X A ≤ a + b := by
  have h1 : dist X A ≤ a + b := by
    calc
      dist X A ≤ dist X P + dist P A := dist_triangle X P A
      _ = b + a := by rw [hXP, hPA]
      _ = a + b := add_comm _ _
  have h2 : a - b ≤ dist X A := by
    have ht := dist_triangle P X A
    rw [dist_comm P X, hPA, hXP] at ht
    linarith
  have h3 : -(a - b) ≤ dist X A := by
    have ht := dist_triangle X A P
    rw [dist_comm A P, hPA, hXP] at ht
    linarith
  exact ⟨abs_le.mpr ⟨by linarith, h2⟩, h1⟩

private lemma annulus_discriminant_eq_cross {B X Q : Plane} {a b : ℝ}
    (hQB : dist Q B = a) (hXQ : dist X Q = b) :
    ((a + b) ^ 2 - dist X B ^ 2) * (dist X B ^ 2 - (a - b) ^ 2) =
      4 * EuclideanGeometry.planarCross (X - B) (Q - B) ^ 2 := by
  have hnormX : ‖X - B‖ ^ 2 = dist X B ^ 2 := by rw [dist_eq_norm]
  have hnormQ : ‖Q - B‖ ^ 2 = a ^ 2 := by rw [← dist_eq_norm, hQB]
  have hnormXQ : ‖(X - B) - (Q - B)‖ ^ 2 = b ^ 2 := by
    rw [show (X - B) - (Q - B) = X - Q by abel, ← dist_eq_norm, hXQ]
  rw [norm_sub_sq_real] at hnormXQ
  have hlag := EuclideanGeometry.planarCross_sq_add_inner_sq (X - B) (Q - B)
  rw [hnormX, hnormQ] at hlag
  nlinarith

/-- Nonzero `planarCross (X - B) (Q - B)` forces `X` strictly inside the open annulus around `B`. -/
theorem annulus_strict_of_planarCross_ne_zero {B X Q : Plane} {a b : ℝ}
    (hQB : dist Q B = a) (hXQ : dist X Q = b)
    (hcr : EuclideanGeometry.planarCross (X - B) (Q - B) ≠ 0) :
    |a - b| < dist X B ∧ dist X B < a + b := by
  have hb := annulus_bounds_of_dist hQB hXQ
  have hid := annulus_discriminant_eq_cross hQB hXQ
  have hpos : 0 < ((a + b) ^ 2 - dist X B ^ 2) * (dist X B ^ 2 - (a - b) ^ 2) := by
    rw [hid]
    have hsq : 0 < EuclideanGeometry.planarCross (X - B) (Q - B) ^ 2 := by
      rw [← sq_abs]
      exact sq_pos_of_pos (abs_pos.mpr hcr)
    linarith
  have h1 : dist X B ≠ a + b := by
    intro heq; rw [heq, sub_self, zero_mul] at hpos; exact lt_irrefl 0 hpos
  have h2 : dist X B ≠ |a - b| := by
    intro heq
    have hsq : dist X B ^ 2 = (a - b) ^ 2 := by rw [heq, sq_abs]
    rw [hsq, sub_self, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  exact ⟨lt_of_le_of_ne hb.1 h2.symm, lt_of_le_of_ne hb.2 h1⟩

/-- Vanishing `planarCross (X - B) (Q - B)` places `X` on one of the two boundary circles. -/
theorem boundary_of_planarCross_eq_zero {B X Q : Plane} {a b : ℝ}
    (hQB : dist Q B = a) (hXQ : dist X Q = b)
    (hcr : EuclideanGeometry.planarCross (X - B) (Q - B) = 0) :
    dist X B = |a - b| ∨ dist X B = a + b := by
  have hb := annulus_bounds_of_dist hQB hXQ
  have hid := annulus_discriminant_eq_cross hQB hXQ
  rw [hcr, zero_pow two_ne_zero, mul_zero] at hid
  rcases mul_eq_zero.mp hid with h1 | h2
  · right
    have hnn : 0 ≤ a + b := le_trans (abs_nonneg _) (hb.1.trans hb.2)
    nlinarith [dist_nonneg (x := X) (y := B)]
  · left
    have hsq : dist X B ^ 2 = |a - b| ^ 2 := by rw [sq_abs]; linarith
    nlinarith [dist_nonneg (x := X) (y := B), abs_nonneg (a - b)]

/-- On a boundary circle of an annulus, the two link vectors `P - A` and `X - P` are collinear
unit multiples along `u₁ = a⁻¹ • (P - A)`. -/
theorem fold_unit_dir_of_boundary {A P X : Plane} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hPA : dist P A = a) (hXP : dist X P = b)
    (hbnd : dist X A = |a - b| ∨ dist X A = a + b) :
    let u₁ := a⁻¹ • (P - A)
    ‖u₁‖ = 1 ∧ P - A = a • u₁ ∧
      ((dist X A = a + b ∧ X - P = b • u₁) ∨ (dist X A = |a - b| ∧ X - P = (-b) • u₁)) := by
  intro u₁
  have hu₁ : ‖u₁‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr ha).le, ← dist_eq_norm, hPA,
      inv_mul_cancel₀ ha.ne']
  have hPA_eq : P - A = a • u₁ := by
    dsimp [u₁]; rw [smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
  have hnorm_add : dist X A ^ 2 = b ^ 2 + 2 * ⟪X - P, P - A⟫ + a ^ 2 := by
    rw [dist_eq_norm, show X - A = (X - P) + (P - A) by abel, norm_add_sq_real,
      ← dist_eq_norm, ← dist_eq_norm, hXP, hPA]
  refine ⟨hu₁, hPA_eq, ?_⟩
  rcases hbnd with h | h
  · right
    have hsq : dist X A ^ 2 = (a - b) ^ 2 := by rw [h, sq_abs]
    have hin : ⟪X - P, P - A⟫ = -(a * b) := by linarith
    have hdiff : ‖(X - P) - (-b) • u₁‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, ← dist_eq_norm, hXP, norm_smul, norm_neg,
        Real.norm_of_nonneg hb.le, hu₁, mul_one, real_inner_smul_right,
        show u₁ = a⁻¹ • (P - A) from rfl, real_inner_smul_right, hin]
      field_simp [ha.ne']; ring
    exact ⟨h, sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff))⟩
  · left
    have hsq : dist X A ^ 2 = (a + b) ^ 2 := by rw [h]
    have hin : ⟪X - P, P - A⟫ = a * b := by linarith
    have hdiff : ‖(X - P) - b • u₁‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, ← dist_eq_norm, hXP, norm_smul, Real.norm_of_nonneg hb.le,
        hu₁, mul_one, real_inner_smul_right, show u₁ = a⁻¹ • (P - A) from rfl,
        real_inner_smul_right, hin]
      field_simp [ha.ne']; ring
    exact ⟨h, sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff))⟩

private lemma sub_eq_smul_sub_of_boundary {A P X : Plane} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hne : a ≠ b) (hPA : dist P A = a) (hXP : dist X P = b)
    (hbnd : dist X A = |a - b| ∨ dist X A = a + b) :
    ∃ c : ℝ, c ≠ 0 ∧ X - P = c • (X - A) := by
  obtain ⟨-, hPA_eq, h1'⟩ := fold_unit_dir_of_boundary ha hb hPA hXP hbnd
  have hPA_id : P - A = a • (a⁻¹ • (P - A)) := by
    rw [smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
  rcases h1' with ⟨_, hXP_eq⟩ | ⟨_, hXP_eq⟩
  · refine ⟨b / (a + b), div_ne_zero hb.ne' (by linarith), ?_⟩
    have hXA : X - A = (a + b) • (a⁻¹ • (P - A)) := by
      calc
        X - A = (X - P) + (P - A) := by abel
        _ = b • (a⁻¹ • (P - A)) + a • (a⁻¹ • (P - A)) := congrArg₂ (· + ·) hXP_eq hPA_id
        _ = (a + b) • (a⁻¹ • (P - A)) := by module
    rw [hXA, smul_smul, div_mul_cancel₀ _ (by linarith), hXP_eq]
  · refine ⟨(-b) / (a - b), div_ne_zero (neg_ne_zero.mpr hb.ne') (sub_ne_zero.mpr hne), ?_⟩
    have hXA : X - A = (a - b) • (a⁻¹ • (P - A)) := by
      calc
        X - A = (X - P) + (P - A) := by abel
        _ = (-b) • (a⁻¹ • (P - A)) + a • (a⁻¹ • (P - A)) := congrArg₂ (· + ·) hXP_eq hPA_id
        _ = (a - b) • (a⁻¹ • (P - A)) := by module
    rw [hXA, smul_smul, div_mul_cancel₀ _ (sub_ne_zero.mpr hne), hXP_eq]

/-- Transversality at a 2-leg corner gives `planarCross (Q - P) (X - P) ≠ 0`. -/
theorem corner_cross_ne_zero_of_transverse {A B P Q X : Plane} {a₁ b₁ a₂ b₂ : ℝ}
    (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (hne₁ : a₁ ≠ b₁)
    (ha₂ : 0 < a₂) (hb₂ : 0 < b₂) (hne₂ : a₂ ≠ b₂)
    (hPA : dist P A = a₁) (hXP : dist X P = b₁) (hQB : dist Q B = a₂) (hXQ : dist X Q = b₂)
    (h1 : dist X A = |a₁ - b₁| ∨ dist X A = a₁ + b₁)
    (h2 : dist X B = |a₂ - b₂| ∨ dist X B = a₂ + b₂)
    (htrans : EuclideanGeometry.planarCross (X - A) (X - B) ≠ 0) :
    EuclideanGeometry.planarCross (Q - P) (X - P) ≠ 0 := by
  obtain ⟨c₁, hc₁, hXPc⟩ := sub_eq_smul_sub_of_boundary ha₁ hb₁ hne₁ hPA hXP h1
  obtain ⟨c₂, hc₂, hXQc⟩ := sub_eq_smul_sub_of_boundary ha₂ hb₂ hne₂ hQB hXQ h2
  have hcr : EuclideanGeometry.planarCross (Q - P) (X - P) =
      (c₁ * c₂) * EuclideanGeometry.planarCross (X - A) (X - B) := by
    rw [show Q - P = (X - P) - (X - Q) by abel, EuclideanGeometry.planarCross_sub_left,
      EuclideanGeometry.planarCross_self, zero_sub, hXPc, hXQc,
      EuclideanGeometry.planarCross_smul_left, EuclideanGeometry.planarCross_smul_right,
      EuclideanGeometry.planarCross_antisymm (X - B) (X - A)]
    ring
  rw [hcr]
  exact mul_ne_zero (mul_ne_zero hc₁ hc₂) htrans

/-- The workspace image of `spiderProj` is `threeHoleWorkspace` with outer radii $a_i + b_i$ and
inner hole radii $|a_i - b_i|$. -/
theorem range_spiderProj_eq_threeHoleWorkspace {A B C : Plane} {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (ha₁ : 0 ≤ a₁) (hb₁ : 0 ≤ b₁) (ha₂ : 0 ≤ a₂) (hb₂ : 0 ≤ b₂)
    (ha₃ : 0 ≤ a₃) (hb₃ : 0 ≤ b₃) (hne₁ : a₁ ≠ b₁) (hne₂ : a₂ ≠ b₂) (hne₃ : a₃ ≠ b₃) :
    Set.range (spiderProj (A := A) (B := B) (C := C)
      (a₁ := a₁) (b₁ := b₁) (a₂ := a₂) (b₂ := b₂) (a₃ := a₃) (b₃ := b₃)) =
      threeHoleWorkspace A B C (a₁ + b₁) (a₂ + b₂) (a₃ + b₃)
        |a₁ - b₁| |a₂ - b₂| |a₃ - b₃| := by
  ext X
  rw [Set.mem_range, mem_threeHoleWorkspace_iff]
  constructor
  · rintro ⟨c, rfl⟩
    obtain ⟨h1lo, h1hi⟩ := annulus_bounds_of_dist c.dist_P_A c.dist_X_P
    obtain ⟨h2lo, h2hi⟩ := annulus_bounds_of_dist c.dist_Q_B c.dist_X_Q
    obtain ⟨h3lo, h3hi⟩ := annulus_bounds_of_dist c.dist_R_C c.dist_X_R
    exact ⟨h1lo, h1hi, h2lo, h2hi, h3lo, h3hi⟩
  · rintro ⟨h1lo, h1hi, h2lo, h2hi, h3lo, h3hi⟩
    rw [dist_comm X A] at h1lo h1hi
    rw [dist_comm X B] at h2lo h2hi
    rw [dist_comm X C] at h3lo h3hi
    have hAX : A ≠ X := dist_pos.mp (lt_of_lt_of_le (abs_pos.mpr (sub_ne_zero.mpr hne₁)) h1lo)
    have hBX : B ≠ X := dist_pos.mp (lt_of_lt_of_le (abs_pos.mpr (sub_ne_zero.mpr hne₂)) h2lo)
    have hCX : C ≠ X := dist_pos.mp (lt_of_lt_of_le (abs_pos.mpr (sub_ne_zero.mpr hne₃)) h3lo)
    refine ⟨⟨X, EuclideanGeometry.circleInterPos A X a₁ b₁,
        EuclideanGeometry.circleInterPos B X a₂ b₂,
        EuclideanGeometry.circleInterPos C X a₃ b₃,
        EuclideanGeometry.dist_circleInterPos_left hAX ha₁ hb₁ h1lo h1hi,
        by rw [dist_comm]; exact EuclideanGeometry.dist_circleInterPos_right hAX ha₁ hb₁ h1lo h1hi,
        EuclideanGeometry.dist_circleInterPos_left hBX ha₂ hb₂ h2lo h2hi,
        by rw [dist_comm]; exact EuclideanGeometry.dist_circleInterPos_right hBX ha₂ hb₂ h2lo h2hi,
        EuclideanGeometry.dist_circleInterPos_left hCX ha₃ hb₃ h3lo h3hi,
        by rw [dist_comm]; exact EuclideanGeometry.dist_circleInterPos_right hCX ha₃ hb₃ h3lo h3hi⟩,
      rfl⟩

/-- Single-leg elbow fiber over central joint `X` with foot `A` and link lengths `a, b`. -/
@[expose] def LegFiber (A X : Plane) (a b : ℝ) : Type :=
  { P : Plane // dist P A = a ∧ dist X P = b }

/-- Decomposition of the fiber of `spiderProj` over `X` into the Cartesian product of the three
independent single-leg elbow fibers. -/
def spiderFiberEquiv (A B C X : Plane) (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) :
    { c : SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃ // spiderProj c = X } ≃
      LegFiber A X a₁ b₁ × LegFiber B X a₂ b₂ × LegFiber C X a₃ b₃ where
  toFun := fun ⟨c, hX⟩ ↦
    (⟨c.P, c.dist_P_A, by rw [← hX, spiderProj_def]; exact c.dist_X_P⟩,
     ⟨c.Q, c.dist_Q_B, by rw [← hX, spiderProj_def]; exact c.dist_X_Q⟩,
     ⟨c.R, c.dist_R_C, by rw [← hX, spiderProj_def]; exact c.dist_X_R⟩)
  invFun f :=
    ⟨⟨X, f.1.1, f.2.1.1, f.2.2.1,
      f.1.2.1, f.1.2.2, f.2.1.2.1, f.2.1.2.2, f.2.2.2.1, f.2.2.2.2⟩, rfl⟩
  left_inv c := by
    rcases c with ⟨c, hX⟩
    exact Subtype.ext (SpiderConfiguration.ext hX.symm rfl rfl rfl)
  right_inv _ := rfl

/-- Over the open interior of an annulus, a single leg has exactly `2` elbow configurations. -/
noncomputable def legFiberEquivFinTwo {A X : Plane} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hlo : |a - b| < dist X A) (hhi : dist X A < a + b) :
    LegFiber A X a b ≃ Fin 2 := by
  rw [dist_comm X A] at hlo hhi
  have hAX : A ≠ X := dist_pos.mp (lt_of_le_of_lt (abs_nonneg _) hlo)
  let pPos : LegFiber A X a b :=
    ⟨EuclideanGeometry.circleInterPos A X a b,
      EuclideanGeometry.dist_circleInterPos_left hAX ha hb hlo.le hhi.le,
      by rw [dist_comm]; exact EuclideanGeometry.dist_circleInterPos_right hAX ha hb hlo.le hhi.le⟩
  let pNeg : LegFiber A X a b :=
    ⟨EuclideanGeometry.circleInterNeg A X a b,
      EuclideanGeometry.dist_circleInterNeg_left hAX ha hb hlo.le hhi.le,
      by rw [dist_comm]; exact EuclideanGeometry.dist_circleInterNeg_right hAX ha hb hlo.le hhi.le⟩
  have hne : pPos ≠ pNeg := by
    intro heq
    have h1 := planarCross_circleInterSigned_pos_of_strict (s := (1 : ℝ)) one_ne_zero ha hb hlo hhi
    have h2 := planarCross_circleInterSigned_pos_of_strict (s := (-1 : ℝ)) (by norm_num) ha hb hlo
      hhi
    rw [circleInterSigned_pos zero_le_one, one_mul] at h1
    rw [circleInterSigned_neg (by norm_num)] at h2
    have hval : EuclideanGeometry.circleInterPos A X a b =
        EuclideanGeometry.circleInterNeg A X a b := congrArg Subtype.val heq
    rw [hval] at h1
    linarith
  let f : Fin 2 → LegFiber A X a b := ![pPos, pNeg]
  have hbij : Function.Bijective f := by
    refine ⟨fun i j hij ↦ ?_, fun P ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp_all [f]
    · have hPX : dist P.1 X = b := by rw [dist_comm]; exact P.2.2
      have hor := EuclideanGeometry.eq_circleInterPos_or_circleInterNeg_of_dist_eq hAX P.2.1 hPX
      rcases hor with h | h
      · exact ⟨0, Subtype.ext h.symm⟩
      · exact ⟨1, Subtype.ext h.symm⟩
  exact (Equiv.ofBijective f hbij).symm

/-- On either boundary circle of an annulus ($d = |a - b|$ or $d = a + b$ with $a \ne b$), a
single leg has a unique (`Unit`) elbow configuration. -/
noncomputable def legFiberEquivUnit {A X : Plane} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hne : a ≠ b) (hbnd : dist X A = |a - b| ∨ dist X A = a + b) :
    LegFiber A X a b ≃ Unit := by
  rw [dist_comm X A] at hbnd
  have hab : |a - b| ≤ a + b := abs_le.mpr ⟨by linarith, by linarith⟩
  have hAX : A ≠ X := by
    apply dist_pos.mp
    rcases hbnd with h | h
    · rw [h]; exact abs_pos.mpr (sub_ne_zero.mpr hne)
    · rw [h]; exact lt_of_lt_of_le (abs_pos.mpr (sub_ne_zero.mpr hne)) hab
  have hlo : |a - b| ≤ dist A X := by
    rcases hbnd with h | h
    · exact h.ge
    · exact hab.trans h.ge
  have hhi : dist A X ≤ a + b := by
    rcases hbnd with h | h
    · exact h.le.trans hab
    · exact h.le
  let p₀ : LegFiber A X a b :=
    ⟨EuclideanGeometry.circleInterPos A X a b,
      EuclideanGeometry.dist_circleInterPos_left hAX ha hb hlo hhi,
      by rw [dist_comm]; exact EuclideanGeometry.dist_circleInterPos_right hAX ha hb hlo hhi⟩
  have huniq : ∀ P : LegFiber A X a b, P = p₀ := by
    intro P
    have hPX : dist P.1 X = b := by rw [dist_comm]; exact P.2.2
    have hor := EuclideanGeometry.eq_circleInterPos_or_circleInterNeg_of_dist_eq hAX P.2.1 hPX
    have hpeq := circleInterPos_eq_circleInterNeg_of_boundary hAX hbnd
    rcases hor with h | h
    · exact Subtype.ext h
    · exact Subtype.ext (h.trans hpeq.symm)
  exact ⟨fun _ ↦ (), fun _ ↦ p₀, fun P ↦ (huniq P).symm, fun _ ↦ rfl⟩

private def spiderFiberRotateEquiv (A B C X : Plane) (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) :
    { c : SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃ // spiderProj c = X } ≃
      { c : SpiderConfiguration B C A a₂ b₂ a₃ b₃ a₁ b₁ // spiderProj c = X } where
  toFun c := ⟨rotateConfig c.1, c.2⟩
  invFun c := ⟨rotateConfig (rotateConfig c.1), c.2⟩
  left_inv c := Subtype.ext (rotateHomeomorph.left_inv c.1)
  right_inv c := Subtype.ext (rotateHomeomorph.right_inv c.1)

/-- Over any strictly interior workspace point, the fiber has cardinality `8`. -/
theorem natCard_spiderFiber_interior {A B C X : Plane} {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (ha₁ : 0 ≤ a₁) (hb₁ : 0 ≤ b₁) (ha₂ : 0 ≤ a₂) (hb₂ : 0 ≤ b₂)
    (ha₃ : 0 ≤ a₃) (hb₃ : 0 ≤ b₃)
    (h1lo : |a₁ - b₁| < dist X A) (h1hi : dist X A < a₁ + b₁)
    (h2lo : |a₂ - b₂| < dist X B) (h2hi : dist X B < a₂ + b₂)
    (h3lo : |a₃ - b₃| < dist X C) (h3hi : dist X C < a₃ + b₃) :
    Nat.card { c : SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃ // spiderProj c = X } = 8 := by
  have e := (spiderFiberEquiv A B C X a₁ b₁ a₂ b₂ a₃ b₃).trans
    ((legFiberEquivFinTwo ha₁ hb₁ h1lo h1hi).prodCongr
      ((legFiberEquivFinTwo ha₂ hb₂ h2lo h2hi).prodCongr
        (legFiberEquivFinTwo ha₃ hb₃ h3lo h3hi)))
  rw [Nat.card_congr e]
  simp

/-- Over a smooth boundary point (1 leg on boundary circle, 2 legs strictly interior), the fiber
has cardinality `4`. -/
theorem natCard_spiderFiber_boundary_leg1 {A B C X : Plane} {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (ha₁ : 0 ≤ a₁) (hb₁ : 0 ≤ b₁) (ha₂ : 0 ≤ a₂) (hb₂ : 0 ≤ b₂)
    (ha₃ : 0 ≤ a₃) (hb₃ : 0 ≤ b₃) (hne₁ : a₁ ≠ b₁)
    (h1b : dist X A = |a₁ - b₁| ∨ dist X A = a₁ + b₁)
    (h2lo : |a₂ - b₂| < dist X B) (h2hi : dist X B < a₂ + b₂)
    (h3lo : |a₃ - b₃| < dist X C) (h3hi : dist X C < a₃ + b₃) :
    Nat.card { c : SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃ // spiderProj c = X } = 4 := by
  have e := (spiderFiberEquiv A B C X a₁ b₁ a₂ b₂ a₃ b₃).trans
    ((legFiberEquivUnit ha₁ hb₁ hne₁ h1b).prodCongr
      ((legFiberEquivFinTwo ha₂ hb₂ h2lo h2hi).prodCongr
        (legFiberEquivFinTwo ha₃ hb₃ h3lo h3hi)))
  rw [Nat.card_congr e]
  simp

/-- Fiber cardinality `4` over a smooth boundary point (any one of the 3 legs on its boundary
circle and the other two strictly interior). -/
theorem natCard_spiderFiber_boundary {A B C X : Plane} {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (ha₁ : 0 ≤ a₁) (hb₁ : 0 ≤ b₁) (ha₂ : 0 ≤ a₂) (hb₂ : 0 ≤ b₂)
    (ha₃ : 0 ≤ a₃) (hb₃ : 0 ≤ b₃) (hne₁ : a₁ ≠ b₁) (hne₂ : a₂ ≠ b₂) (hne₃ : a₃ ≠ b₃)
    (hcases :
      ((dist X A = |a₁ - b₁| ∨ dist X A = a₁ + b₁) ∧
        (|a₂ - b₂| < dist X B ∧ dist X B < a₂ + b₂) ∧
        (|a₃ - b₃| < dist X C ∧ dist X C < a₃ + b₃)) ∨
      ((dist X B = |a₂ - b₂| ∨ dist X B = a₂ + b₂) ∧
        (|a₃ - b₃| < dist X C ∧ dist X C < a₃ + b₃) ∧
        (|a₁ - b₁| < dist X A ∧ dist X A < a₁ + b₁)) ∨
      ((dist X C = |a₃ - b₃| ∨ dist X C = a₃ + b₃) ∧
        (|a₁ - b₁| < dist X A ∧ dist X A < a₁ + b₁) ∧
        (|a₂ - b₂| < dist X B ∧ dist X B < a₂ + b₂))) :
    Nat.card { c : SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃ // spiderProj c = X } = 4 := by
  rcases hcases with ⟨h1, ⟨h2l, h2h⟩, ⟨h3l, h3h⟩⟩ |
      ⟨h2, ⟨h3l, h3h⟩, ⟨h1l, h1h⟩⟩ | ⟨h3, ⟨h1l, h1h⟩, ⟨h2l, h2h⟩⟩
  · exact natCard_spiderFiber_boundary_leg1 ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ hne₁ h1 h2l h2h h3l h3h
  · rw [Nat.card_congr (spiderFiberRotateEquiv A B C X a₁ b₁ a₂ b₂ a₃ b₃)]
    exact natCard_spiderFiber_boundary_leg1 ha₂ hb₂ ha₃ hb₃ ha₁ hb₁ hne₂ h2 h3l h3h h1l h1h
  · rw [Nat.card_congr ((spiderFiberRotateEquiv A B C X a₁ b₁ a₂ b₂ a₃ b₃).trans
      (spiderFiberRotateEquiv B C A X a₂ b₂ a₃ b₃ a₁ b₁))]
    exact natCard_spiderFiber_boundary_leg1 ha₃ hb₃ ha₁ hb₁ ha₂ hb₂ hne₃ h3 h1l h1h h2l h2h

/-- Over a corner point with legs 1 and 2 on boundary circles and leg 3 interior, the fiber has
cardinality `2`. -/
theorem natCard_spiderFiber_corner_leg12 {A B C X : Plane} {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (ha₁ : 0 ≤ a₁) (hb₁ : 0 ≤ b₁) (ha₂ : 0 ≤ a₂) (hb₂ : 0 ≤ b₂)
    (ha₃ : 0 ≤ a₃) (hb₃ : 0 ≤ b₃) (hne₁ : a₁ ≠ b₁) (hne₂ : a₂ ≠ b₂)
    (h1b : dist X A = |a₁ - b₁| ∨ dist X A = a₁ + b₁)
    (h2b : dist X B = |a₂ - b₂| ∨ dist X B = a₂ + b₂)
    (h3lo : |a₃ - b₃| < dist X C) (h3hi : dist X C < a₃ + b₃) :
    Nat.card { c : SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃ // spiderProj c = X } = 2 := by
  have e := (spiderFiberEquiv A B C X a₁ b₁ a₂ b₂ a₃ b₃).trans
    ((legFiberEquivUnit ha₁ hb₁ hne₁ h1b).prodCongr
      ((legFiberEquivUnit ha₂ hb₂ hne₂ h2b).prodCongr
        (legFiberEquivFinTwo ha₃ hb₃ h3lo h3hi)))
  rw [Nat.card_congr e]
  simp

/-- Fiber cardinality `2` over a corner point (any two legs on their boundary circles and the third
strictly interior). -/
theorem natCard_spiderFiber_corner {A B C X : Plane} {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (ha₁ : 0 ≤ a₁) (hb₁ : 0 ≤ b₁) (ha₂ : 0 ≤ a₂) (hb₂ : 0 ≤ b₂)
    (ha₃ : 0 ≤ a₃) (hb₃ : 0 ≤ b₃) (hne₁ : a₁ ≠ b₁) (hne₂ : a₂ ≠ b₂) (hne₃ : a₃ ≠ b₃)
    (hcases :
      ((dist X A = |a₁ - b₁| ∨ dist X A = a₁ + b₁) ∧
        (dist X B = |a₂ - b₂| ∨ dist X B = a₂ + b₂) ∧
        (|a₃ - b₃| < dist X C ∧ dist X C < a₃ + b₃)) ∨
      ((dist X B = |a₂ - b₂| ∨ dist X B = a₂ + b₂) ∧
        (dist X C = |a₃ - b₃| ∨ dist X C = a₃ + b₃) ∧
        (|a₁ - b₁| < dist X A ∧ dist X A < a₁ + b₁)) ∨
      ((dist X C = |a₃ - b₃| ∨ dist X C = a₃ + b₃) ∧
        (dist X A = |a₁ - b₁| ∨ dist X A = a₁ + b₁) ∧
        (|a₂ - b₂| < dist X B ∧ dist X B < a₂ + b₂))) :
    Nat.card { c : SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃ // spiderProj c = X } = 2 := by
  rcases hcases with ⟨h1, h2, ⟨h3l, h3h⟩⟩ | ⟨h2, h3, ⟨h1l, h1h⟩⟩ | ⟨h3, h1, ⟨h2l, h2h⟩⟩
  · exact natCard_spiderFiber_corner_leg12 ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ hne₁ hne₂ h1 h2 h3l h3h
  · rw [Nat.card_congr (spiderFiberRotateEquiv A B C X a₁ b₁ a₂ b₂ a₃ b₃)]
    exact natCard_spiderFiber_corner_leg12 ha₂ hb₂ ha₃ hb₃ ha₁ hb₁ hne₂ hne₃ h2 h3 h1l h1h
  · rw [Nat.card_congr ((spiderFiberRotateEquiv A B C X a₁ b₁ a₂ b₂ a₃ b₃).trans
      (spiderFiberRotateEquiv B C A X a₂ b₂ a₃ b₃ a₁ b₁))]
    exact natCard_spiderFiber_corner_leg12 ha₃ hb₃ ha₁ hb₁ ha₂ hb₂ hne₃ hne₁ h3 h1 h2l h2h

end WorkspaceAndFibers

/-! ### Section 4: Generic Transversality, 3-Hole Workspace Hypothesis, and Rational Witness -/

section Hypotheses

/-- Generic non-degeneracy hypothesis ensuring $\mathcal{C}$ is a smooth boundaryless 2-manifold:
positive unequal link lengths per leg, no three concurrent boundary circles in the workspace, and
transverse intersections at every corner point where two boundary circles meet. -/
structure IsGenericSpider (A B C : Plane) (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) : Prop where
  a₁_pos : 0 < a₁
  b₁_pos : 0 < b₁
  a₁_ne_b₁ : a₁ ≠ b₁
  a₂_pos : 0 < a₂
  b₂_pos : 0 < b₂
  a₂_ne_b₂ : a₂ ≠ b₂
  a₃_pos : 0 < a₃
  b₃_pos : 0 < b₃
  a₃_ne_b₃ : a₃ ≠ b₃
  not_three_boundary : ∀ X ∈ threeHoleWorkspace A B C (a₁ + b₁) (a₂ + b₂) (a₃ + b₃)
      |a₁ - b₁| |a₂ - b₂| |a₃ - b₃|,
    ¬((dist X A = |a₁ - b₁| ∨ dist X A = a₁ + b₁) ∧
      (dist X B = |a₂ - b₂| ∨ dist X B = a₂ + b₂) ∧
      (dist X C = |a₃ - b₃| ∨ dist X C = a₃ + b₃))
  transverse_AB : ∀ X ∈ threeHoleWorkspace A B C (a₁ + b₁) (a₂ + b₂) (a₃ + b₃)
      |a₁ - b₁| |a₂ - b₂| |a₃ - b₃|,
    (dist X A = |a₁ - b₁| ∨ dist X A = a₁ + b₁) →
    (dist X B = |a₂ - b₂| ∨ dist X B = a₂ + b₂) →
    EuclideanGeometry.planarCross (X - A) (X - B) ≠ 0
  transverse_BC : ∀ X ∈ threeHoleWorkspace A B C (a₁ + b₁) (a₂ + b₂) (a₃ + b₃)
      |a₁ - b₁| |a₂ - b₂| |a₃ - b₃|,
    (dist X B = |a₂ - b₂| ∨ dist X B = a₂ + b₂) →
    (dist X C = |a₃ - b₃| ∨ dist X C = a₃ + b₃) →
    EuclideanGeometry.planarCross (X - B) (X - C) ≠ 0
  transverse_CA : ∀ X ∈ threeHoleWorkspace A B C (a₁ + b₁) (a₂ + b₂) (a₃ + b₃)
      |a₁ - b₁| |a₂ - b₂| |a₃ - b₃|,
    (dist X C = |a₃ - b₃| ∨ dist X C = a₃ + b₃) →
    (dist X A = |a₁ - b₁| ∨ dist X A = a₁ + b₁) →
    EuclideanGeometry.planarCross (X - C) (X - A) ≠ 0

private lemma mem_threeHoleWorkspace_rot_right {A B C X : Plane} {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (hX : X ∈ threeHoleWorkspace B C A (a₂ + b₂) (a₃ + b₃) (a₁ + b₁)
      |a₂ - b₂| |a₃ - b₃| |a₁ - b₁|) :
    X ∈ threeHoleWorkspace A B C (a₁ + b₁) (a₂ + b₂) (a₃ + b₃)
      |a₁ - b₁| |a₂ - b₂| |a₃ - b₃| := by
  rw [mem_threeHoleWorkspace_iff] at hX ⊢
  tauto

/-- Cyclic $C_3$ leg rotation preserves `IsGenericSpider`. -/
theorem IsGenericSpider.rotate {A B C : Plane} {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (h : IsGenericSpider A B C a₁ b₁ a₂ b₂ a₃ b₃) :
    IsGenericSpider B C A a₂ b₂ a₃ b₃ a₁ b₁ where
  a₁_pos := h.a₂_pos
  b₁_pos := h.b₂_pos
  a₁_ne_b₁ := h.a₂_ne_b₂
  a₂_pos := h.a₃_pos
  b₂_pos := h.b₃_pos
  a₂_ne_b₂ := h.a₃_ne_b₃
  a₃_pos := h.a₁_pos
  b₃_pos := h.b₁_pos
  a₃_ne_b₃ := h.a₁_ne_b₁
  not_three_boundary X hX h3 :=
    h.not_three_boundary X (mem_threeHoleWorkspace_rot_right hX) ⟨h3.2.2, h3.1, h3.2.1⟩
  transverse_AB X hX := h.transverse_BC X (mem_threeHoleWorkspace_rot_right hX)
  transverse_BC X hX := h.transverse_CA X (mem_threeHoleWorkspace_rot_right hX)
  transverse_CA X hX := h.transverse_AB X (mem_threeHoleWorkspace_rot_right hX)

/-- Two-sided 3-hole disc workspace hypothesis: the centroid lies in the interior of the
workspace, the three closed hole discs are pairwise disjoint and lie strictly inside the interiors
of the remaining outer discs, and outer boundary circle intersections in the workspace are
transverse and pairwise. -/
structure IsThreeHoleSpider (A B C : Plane) (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) : Prop where
  a₁_pos : 0 < a₁
  b₁_pos : 0 < b₁
  a₁_ne_b₁ : a₁ ≠ b₁
  a₂_pos : 0 < a₂
  b₂_pos : 0 < b₂
  a₂_ne_b₂ : a₂ ≠ b₂
  a₃_pos : 0 < a₃
  b₃_pos : 0 < b₃
  a₃_ne_b₃ : a₃ ≠ b₃
  centroid_A : |a₁ - b₁| < dist (centroid A B C) A ∧ dist (centroid A B C) A < a₁ + b₁
  centroid_B : |a₂ - b₂| < dist (centroid A B C) B ∧ dist (centroid A B C) B < a₂ + b₂
  centroid_C : |a₃ - b₃| < dist (centroid A B C) C ∧ dist (centroid A B C) C < a₃ + b₃
  disjoint_AB : |a₁ - b₁| + |a₂ - b₂| < dist A B
  disjoint_BC : |a₂ - b₂| + |a₃ - b₃| < dist B C
  disjoint_CA : |a₃ - b₃| + |a₁ - b₁| < dist C A
  hole_A_in_B : dist A B + |a₁ - b₁| < a₂ + b₂
  hole_A_in_C : dist A C + |a₁ - b₁| < a₃ + b₃
  hole_B_in_A : dist B A + |a₂ - b₂| < a₁ + b₁
  hole_B_in_C : dist B C + |a₂ - b₂| < a₃ + b₃
  hole_C_in_A : dist C A + |a₃ - b₃| < a₁ + b₁
  hole_C_in_B : dist C B + |a₃ - b₃| < a₂ + b₂
  not_three_outer : ∀ X ∈ threeHoleWorkspace A B C (a₁ + b₁) (a₂ + b₂) (a₃ + b₃)
      |a₁ - b₁| |a₂ - b₂| |a₃ - b₃|,
    ¬(dist X A = a₁ + b₁ ∧ dist X B = a₂ + b₂ ∧ dist X C = a₃ + b₃)
  outer_transverse_AB : ∀ X ∈ threeHoleWorkspace A B C (a₁ + b₁) (a₂ + b₂) (a₃ + b₃)
      |a₁ - b₁| |a₂ - b₂| |a₃ - b₃|,
    dist X A = a₁ + b₁ → dist X B = a₂ + b₂ →
    EuclideanGeometry.planarCross (X - A) (X - B) ≠ 0
  outer_transverse_BC : ∀ X ∈ threeHoleWorkspace A B C (a₁ + b₁) (a₂ + b₂) (a₃ + b₃)
      |a₁ - b₁| |a₂ - b₂| |a₃ - b₃|,
    dist X B = a₂ + b₂ → dist X C = a₃ + b₃ →
    EuclideanGeometry.planarCross (X - B) (X - C) ≠ 0
  outer_transverse_CA : ∀ X ∈ threeHoleWorkspace A B C (a₁ + b₁) (a₂ + b₂) (a₃ + b₃)
      |a₁ - b₁| |a₂ - b₂| |a₃ - b₃|,
    dist X C = a₃ + b₃ → dist X A = a₁ + b₁ →
    EuclideanGeometry.planarCross (X - C) (X - A) ≠ 0

private lemma ne_boundary_other_of_hole {P Q X : Plane} {rP Rq rq : ℝ}
    (hdisj : rP + rq < dist P Q) (hin : dist P Q + rP < Rq) (hXP : dist X P = rP) :
    ¬(dist X Q = rq ∨ dist X Q = Rq) := by
  rintro (h | h)
  · have ht := dist_triangle P X Q
    rw [dist_comm P X, hXP, h] at ht
    linarith
  · have ht := dist_triangle X P Q
    rw [hXP] at ht
    linarith

/-- Every 3-hole disc workspace satisfies `IsGenericSpider`. -/
theorem IsThreeHoleSpider.isGenericSpider {A B C : Plane} {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (h : IsThreeHoleSpider A B C a₁ b₁ a₂ b₂ a₃ b₃) :
    IsGenericSpider A B C a₁ b₁ a₂ b₂ a₃ b₃ where
  a₁_pos := h.a₁_pos
  b₁_pos := h.b₁_pos
  a₁_ne_b₁ := h.a₁_ne_b₁
  a₂_pos := h.a₂_pos
  b₂_pos := h.b₂_pos
  a₂_ne_b₂ := h.a₂_ne_b₂
  a₃_pos := h.a₃_pos
  b₃_pos := h.b₃_pos
  a₃_ne_b₃ := h.a₃_ne_b₃
  not_three_boundary X hX h3 := by
    rcases h3 with ⟨hA | hA, hB, hC⟩
    · exact absurd hB (ne_boundary_other_of_hole h.disjoint_AB h.hole_A_in_B hA)
    · rcases hB with hB | hB
      · exact absurd (Or.inr hA)
          (ne_boundary_other_of_hole (by rw [add_comm, dist_comm]; exact h.disjoint_AB)
            h.hole_B_in_A hB)
      · rcases hC with hC | hC
        · exact absurd (Or.inr hA)
            (ne_boundary_other_of_hole h.disjoint_CA h.hole_C_in_A hC)
        · exact h.not_three_outer X hX ⟨hA, hB, hC⟩
  transverse_AB X hX hA hB := by
    rcases hA with hA | hA
    · exact absurd hB (ne_boundary_other_of_hole h.disjoint_AB h.hole_A_in_B hA)
    · rcases hB with hB | hB
      · exact absurd (Or.inr hA)
          (ne_boundary_other_of_hole (by rw [add_comm, dist_comm]; exact h.disjoint_AB)
            h.hole_B_in_A hB)
      · exact h.outer_transverse_AB X hX hA hB
  transverse_BC X hX hB hC := by
    rcases hB with hB | hB
    · exact absurd hC (ne_boundary_other_of_hole h.disjoint_BC h.hole_B_in_C hB)
    · rcases hC with hC | hC
      · exact absurd (Or.inr hB)
          (ne_boundary_other_of_hole (by rw [add_comm, dist_comm]; exact h.disjoint_BC)
            h.hole_C_in_B hC)
      · exact h.outer_transverse_BC X hX hB hC
  transverse_CA X hX hC hA := by
    rcases hC with hC | hC
    · exact absurd hA (ne_boundary_other_of_hole h.disjoint_CA h.hole_C_in_A hC)
    · rcases hA with hA | hA
      · exact absurd (Or.inr hC)
          (ne_boundary_other_of_hole (by rw [add_comm, dist_comm]; exact h.disjoint_CA)
            h.hole_A_in_C hA)
      · exact h.outer_transverse_CA X hX hC hA

/-- Cyclic $C_3$ leg rotation preserves `IsThreeHoleSpider`. -/
theorem IsThreeHoleSpider.rotate {A B C : Plane} {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (h : IsThreeHoleSpider A B C a₁ b₁ a₂ b₂ a₃ b₃) :
    IsThreeHoleSpider B C A a₂ b₂ a₃ b₃ a₁ b₁ where
  a₁_pos := h.a₂_pos
  b₁_pos := h.b₂_pos
  a₁_ne_b₁ := h.a₂_ne_b₂
  a₂_pos := h.a₃_pos
  b₂_pos := h.b₃_pos
  a₂_ne_b₂ := h.a₃_ne_b₃
  a₃_pos := h.a₁_pos
  b₃_pos := h.b₁_pos
  a₃_ne_b₃ := h.a₁_ne_b₁
  centroid_A := by
    simpa only [centroid_def, add_comm, add_left_comm, add_assoc] using h.centroid_B
  centroid_B := by
    simpa only [centroid_def, add_comm, add_left_comm, add_assoc] using h.centroid_C
  centroid_C := by
    simpa only [centroid_def, add_comm, add_left_comm, add_assoc] using h.centroid_A
  disjoint_AB := h.disjoint_BC
  disjoint_BC := h.disjoint_CA
  disjoint_CA := h.disjoint_AB
  hole_A_in_B := h.hole_B_in_C
  hole_A_in_C := h.hole_B_in_A
  hole_B_in_A := h.hole_C_in_B
  hole_B_in_C := h.hole_C_in_A
  hole_C_in_A := h.hole_A_in_B
  hole_C_in_B := h.hole_A_in_C
  not_three_outer X hX h3 :=
    h.not_three_outer X (mem_threeHoleWorkspace_rot_right hX) ⟨h3.2.2, h3.1, h3.2.1⟩
  outer_transverse_AB X hX := h.outer_transverse_BC X (mem_threeHoleWorkspace_rot_right hX)
  outer_transverse_BC X hX := h.outer_transverse_CA X (mem_threeHoleWorkspace_rot_right hX)
  outer_transverse_CA X hX := h.outer_transverse_AB X (mem_threeHoleWorkspace_rot_right hX)

private lemma planarCross_ne_zero_of_dist_eq_of_lt {P Q X : Plane} {R : ℝ} (hPQ : P ≠ Q)
    (hR : dist P Q < 2 * R) (hXP : dist X P = R) (hXQ : dist X Q = R) :
    EuclideanGeometry.planarCross (X - P) (X - Q) ≠ 0 := by
  intro hzero
  have hlag := EuclideanGeometry.planarCross_sq_add_inner_sq (X - P) (X - Q)
  rw [hzero, zero_pow two_ne_zero, zero_add, ← dist_eq_norm, ← dist_eq_norm, hXP, hXQ] at hlag
  have hRnn : 0 ≤ R := hXP ▸ dist_nonneg
  have hinner : ⟪X - P, X - Q⟫ = R ^ 2 ∨ ⟪X - P, X - Q⟫ = -(R ^ 2) := by
    have : ⟪X - P, X - Q⟫ ^ 2 = (R ^ 2) ^ 2 := by linarith
    exact sq_eq_sq_iff_eq_or_eq_neg.mp this
  have hdist_sq : dist P Q ^ 2 = R ^ 2 - 2 * ⟪X - P, X - Q⟫ + R ^ 2 := by
    rw [dist_eq_norm, show P - Q = (X - Q) - (X - P) by abel, norm_sub_sq_real,
      real_inner_comm, ← dist_eq_norm, ← dist_eq_norm, hXQ, hXP]
  rcases hinner with heq | heq
  · rw [heq] at hdist_sq
    have hd0 : dist P Q = 0 := by nlinarith [dist_nonneg (x := P) (y := Q)]
    exact hPQ (dist_eq_zero.mp hd0)
  · rw [heq] at hdist_sq
    have h2R : dist P Q = 2 * R := by nlinarith [dist_nonneg (x := P) (y := Q)]
    linarith

private lemma plane_dist_sq_eq (x y : Plane) :
    dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, Fin.isValue, RCLike.inner_apply, conj_trivial]
  ring

/-- Concrete rational non-vacuity witness for `IsThreeHoleSpider` (and hence `IsGenericSpider`):
foot triangle $A = (-4, 0)$, $B = (4, 0)$, $C = (0, 3)$ with side lengths $(8, 5, 5)$ and uniform
link lengths $a_i = 11/2$, $b_i = 9/2$ ($r_i = 1$, $R_i = 10$). -/
theorem example_isThreeHoleSpider :
    IsThreeHoleSpider
      (WithLp.toLp 2 ![(-4 : ℝ), 0])
      (WithLp.toLp 2 ![(4 : ℝ), 0])
      (WithLp.toLp 2 ![(0 : ℝ), 3])
      (11 / 2) (9 / 2) (11 / 2) (9 / 2) (11 / 2) (9 / 2) := by
  set A : Plane := WithLp.toLp 2 ![(-4 : ℝ), 0]
  set B : Plane := WithLp.toLp 2 ![(4 : ℝ), 0]
  set C : Plane := WithLp.toLp 2 ![(0 : ℝ), 3]
  have hAB : dist A B = 8 := by
    have hsq : dist A B ^ 2 = 8 ^ 2 := by rw [plane_dist_sq_eq]; norm_num [A, B]
    nlinarith [dist_nonneg (x := A) (y := B)]
  have hBC : dist B C = 5 := by
    have hsq : dist B C ^ 2 = 5 ^ 2 := by rw [plane_dist_sq_eq]; norm_num [B, C]
    nlinarith [dist_nonneg (x := B) (y := C)]
  have hCA : dist C A = 5 := by
    have hsq : dist C A ^ 2 = 5 ^ 2 := by rw [plane_dist_sq_eq]; norm_num [C, A]
    nlinarith [dist_nonneg (x := C) (y := A)]
  have hZ0 : (centroid A B C) 0 = 0 := by simp [centroid_def, A, B, C]
  have hZ1 : (centroid A B C) 1 = 1 := by simp [centroid_def, A, B, C]
  have hZA : 1 < dist (centroid A B C) A ∧ dist (centroid A B C) A < 10 := by
    have hsq : dist (centroid A B C) A ^ 2 = 17 := by
      rw [plane_dist_sq_eq, hZ0, hZ1]; norm_num [A]
    constructor <;> nlinarith [dist_nonneg (x := centroid A B C) (y := A)]
  have hZB : 1 < dist (centroid A B C) B ∧ dist (centroid A B C) B < 10 := by
    have hsq : dist (centroid A B C) B ^ 2 = 17 := by
      rw [plane_dist_sq_eq, hZ0, hZ1]; norm_num [B]
    constructor <;> nlinarith [dist_nonneg (x := centroid A B C) (y := B)]
  have hZC : 1 < dist (centroid A B C) C ∧ dist (centroid A B C) C < 10 := by
    have hsq : dist (centroid A B C) C ^ 2 = 4 := by
      rw [plane_dist_sq_eq, hZ0, hZ1]; norm_num [C]
    constructor <;> nlinarith [dist_nonneg (x := centroid A B C) (y := C)]
  have hrad : |(11 / 2 : ℝ) - 9 / 2| = 1 := by norm_num
  have hsum : (11 / 2 : ℝ) + 9 / 2 = 10 := by norm_num
  have hneAB : A ≠ B := dist_pos.mp (by rw [hAB]; norm_num)
  have hneBC : B ≠ C := dist_pos.mp (by rw [hBC]; norm_num)
  have hneCA : C ≠ A := dist_pos.mp (by rw [hCA]; norm_num)
  refine
    { a₁_pos := by norm_num
      b₁_pos := by norm_num
      a₁_ne_b₁ := by norm_num
      a₂_pos := by norm_num
      b₂_pos := by norm_num
      a₂_ne_b₂ := by norm_num
      a₃_pos := by norm_num
      b₃_pos := by norm_num
      a₃_ne_b₃ := by norm_num
      centroid_A := by simpa only [hrad, hsum] using hZA
      centroid_B := by simpa only [hrad, hsum] using hZB
      centroid_C := by simpa only [hrad, hsum] using hZC
      disjoint_AB := by rw [hrad, hAB]; norm_num
      disjoint_BC := by rw [hrad, hBC]; norm_num
      disjoint_CA := by rw [hrad, hCA]; norm_num
      hole_A_in_B := by rw [hrad, hsum, hAB]; norm_num
      hole_A_in_C := by rw [hrad, hsum, dist_comm, hCA]; norm_num
      hole_B_in_A := by rw [hrad, hsum, dist_comm, hAB]; norm_num
      hole_B_in_C := by rw [hrad, hsum, hBC]; norm_num
      hole_C_in_A := by rw [hrad, hsum, hCA]; norm_num
      hole_C_in_B := by rw [hrad, hsum, dist_comm, hBC]; norm_num
      not_three_outer := by
        intro X _ ⟨hXA, hXB, hXC⟩
        rw [hsum] at hXA hXB hXC
        have hs1 : (X 0 + 4) ^ 2 + X 1 ^ 2 = 100 := by
          have := congrArg (· ^ 2) hXA; rw [plane_dist_sq_eq] at this
          norm_num [A] at this; linarith
        have hs2 : (X 0 - 4) ^ 2 + X 1 ^ 2 = 100 := by
          have := congrArg (· ^ 2) hXB; rw [plane_dist_sq_eq] at this
          norm_num [B] at this; linarith
        have hs3 : X 0 ^ 2 + (X 1 - 3) ^ 2 = 100 := by
          have := congrArg (· ^ 2) hXC; rw [plane_dist_sq_eq] at this
          norm_num [C] at this; linarith
        have hx0 : X 0 = 0 := by linarith
        rw [hx0] at hs1 hs3
        nlinarith
      outer_transverse_AB := fun X _ hXA hXB ↦
        planarCross_ne_zero_of_dist_eq_of_lt hneAB (by rw [hAB, hsum]; norm_num) hXA hXB
      outer_transverse_BC := fun X _ hXB hXC ↦
        planarCross_ne_zero_of_dist_eq_of_lt hneBC (by rw [hBC, hsum]; norm_num) hXB hXC
      outer_transverse_CA := fun X _ hXC hXA ↦
        planarCross_ne_zero_of_dist_eq_of_lt hneCA (by rw [hCA, hsum]; norm_num) hXC hXA }

end Hypotheses

end Papers.arxiv_2301_09314
