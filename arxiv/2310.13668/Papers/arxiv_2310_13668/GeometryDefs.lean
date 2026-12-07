module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christof Schötz, "Variance Inequalities for
   Transformed Fréchet Means in Hadamard Spaces", arXiv:2310.13668 (v4),
   https://arxiv.org/abs/2310.13668. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Topology.MetricSpace.CATZero
public import TauCeti.Topology.MetricSpace.Nonbranching
public import PaperLib.Geometry.Metric.HopfRinow
public import PaperLib.Geometry.Metric.Hadamard
public import Papers.arxiv_2310_13668.Defs

/-!
# Geometric Definitions and Canonical Bridges (Hadamard, Geodesics, Convexity)

This module defines the paper's metric-geometric predicates and sets on top of canonical
`Mathlib`, `TauCeti`, and `PaperLib` carriers: Hadamard spaces (`IsHadamardCN`, bridged to
`CompleteSpace` + `TauCeti.IsCATZeroSpace`), unit- and constant-speed geodesics (`IsGeodesicOn`,
`IsConstSpeedGeodesicOn`, `IsUnitSpeedGeodesicOn`, `catZeroUnitGeodesic`), $\mathcal{G}$-convexity
(`IsFConvex`, `inClassG`, `IsInClassG`, `IsGConvexOn`), strong convexity (`IsStronglyConvexOn`,
`subdifferential`), non-branching (`IsNonbranchingMidpoint`), geodesic convexity, left/right sets,
and the bowtie complement $A(p, q, \eta)$.

Reference: C. Schötz, *Variance Inequalities for Transformed Fréchet Means in Hadamard Spaces*,
`arXiv:2310.13668v4` (Sections 1, 4–6).
-/

public section

open Filter MeasureTheory Set
open scoped Topology ENNReal InnerProductSpace

namespace Papers.arxiv_2310_13668

noncomputable section

/-! ### Hadamard spaces and geodesics -/

section HadamardAndGeodesics

/-- The paper's definition of a Hadamard space (`eq:def:hadmard`): complete metric space
satisfying the two-point CN midpoint inequality. -/
def IsHadamardCN (Q : Type*) [MetricSpace Q] : Prop :=
  CompleteSpace Q ∧
    ∀ y₀ y₁ : Q, ∃ m : Q, ∀ q : Q,
      dist q m ^ 2 ≤ (dist y₀ q ^ 2 + dist y₁ q ^ 2) / 2 - dist y₀ y₁ ^ 2 / 4

lemma isHadamardCN_iff {Q : Type*} [MetricSpace Q] :
    IsHadamardCN Q ↔ CompleteSpace Q ∧ ∀ y₀ y₁ : Q, ∃ m : Q, ∀ q : Q,
      dist q m ^ 2 ≤ (dist y₀ q ^ 2 + dist y₁ q ^ 2) / 2 - dist y₀ y₁ ^ 2 / 4 := by
  rw [IsHadamardCN]

/-- Equivalence between `IsHadamardCN Q` (`eq:def:hadmard`) and `[CompleteSpace Q]` together
with `TauCeti.IsCATZeroSpace Q`. -/
theorem isHadamardCN_iff_nonempty_isCATZeroSpace {Q : Type*} [MetricSpace Q] :
    IsHadamardCN Q ↔ CompleteSpace Q ∧ Nonempty (TauCeti.IsCATZeroSpace Q) := by
  rw [isHadamardCN_iff]
  constructor
  · rintro ⟨hcomp, hcn⟩
    refine ⟨hcomp, ⟨?_⟩⟩
    have hmid : ∀ y₀ y₁ : Q, ∃ m : Q, Metric.IsMetricMidpoint y₀ m y₁ := by
      intro y₀ y₁
      obtain ⟨m, hm⟩ := hcn y₀ y₁
      refine ⟨m, Metric.isMetricMidpoint_iff_dist_le.2 ⟨?_, ?_⟩⟩
      · have h0 := hm y₀
        rw [dist_self, zero_pow two_ne_zero, zero_add, dist_comm y₁ y₀] at h0
        have hle : dist y₀ m ^ 2 ≤ (dist y₀ y₁ / 2) ^ 2 := by nlinarith
        nlinarith [dist_nonneg (x := y₀) (y := m), dist_nonneg (x := y₀) (y := y₁)]
      · have h1 := hm y₁
        rw [dist_self, zero_pow two_ne_zero, add_zero, dist_comm y₁ m] at h1
        have hle : dist m y₁ ^ 2 ≤ (dist y₀ y₁ / 2) ^ 2 := by nlinarith
        nlinarith [dist_nonneg (x := m) (y := y₁), dist_nonneg (x := y₀) (y := y₁)]
    have hgeod : TauCeti.IsGeodesicSpace Q :=
      (TauCeti.isGeodesicSpace_iff_exists_isMetricMidpoint (X := Q)).2 hmid
    refine { toIsGeodesicSpace := hgeod, dist_sq_le_of_dist_eq_half := ?_ }
    intro x y m' hx hy z
    obtain ⟨m, hm⟩ := hcn x y
    have hm'_eq : m' = m := by
      have hz := hm m'
      rw [hx, dist_comm y m', hy] at hz
      have hsq : dist m' m ^ 2 ≤ 0 := by linarith
      exact dist_eq_zero.1 (le_antisymm (by nlinarith [dist_nonneg (x := m') (y := m)]) dist_nonneg)
    rw [hm'_eq, dist_comm z x, dist_comm z y]
    exact hm z
  · rintro ⟨hcomp, ⟨hcat⟩⟩
    refine ⟨hcomp, fun y₀ y₁ ↦ ?_⟩
    refine ⟨TauCeti.catZeroGeodesic y₀ y₁ (1 / 2), fun q ↦ ?_⟩
    have hseg := (TauCeti.isGeodesicSegment_catZeroGeodesic y₀ y₁).dist_sq_le q
      (t := 1 / 2) ⟨by norm_num, by norm_num⟩
    rw [dist_comm y₀ q, dist_comm y₁ q]
    linarith

/-- Definition 4.2(i): $\gamma \colon I \to Q$ is a geodesic on a convex subset $I \subseteq \R$
if $d(\gamma(r), \gamma(t)) = d(\gamma(r), \gamma(s)) + d(\gamma(s), \gamma(t))$ for $r < s < t$.
-/
def IsGeodesicOn {Q : Type*} [PseudoMetricSpace Q] (γ : ℝ → Q) (I : Set ℝ) : Prop :=
  Convex ℝ I ∧
    ∀ r ∈ I, ∀ s ∈ I, ∀ t ∈ I, r < s → s < t →
      dist (γ r) (γ t) = dist (γ r) (γ s) + dist (γ s) (γ t)

/-- Definition 4.2(ii): constant-speed geodesic with speed $L \ge 0$ on convex $I \subseteq \R$.
-/
def IsConstSpeedGeodesicOn {Q : Type*} [PseudoMetricSpace Q]
    (γ : ℝ → Q) (I : Set ℝ) (L : ℝ) : Prop :=
  Convex ℝ I ∧ 0 ≤ L ∧ ∀ s ∈ I, ∀ t ∈ I, dist (γ s) (γ t) = L * |s - t|

/-- Definition 4.2(ii): unit-speed geodesic ($\gamma \in \Gamma_1$) on convex $I \subseteq \R$. -/
def IsUnitSpeedGeodesicOn {Q : Type*} [PseudoMetricSpace Q] (γ : ℝ → Q) (I : Set ℝ) : Prop :=
  Convex ℝ I ∧ ∀ s ∈ I, ∀ t ∈ I, dist (γ s) (γ t) = |s - t|

lemma isGeodesicOn_iff {Q : Type*} [PseudoMetricSpace Q] {γ : ℝ → Q} {I : Set ℝ} :
    IsGeodesicOn γ I ↔ Convex ℝ I ∧ ∀ r ∈ I, ∀ s ∈ I, ∀ t ∈ I, r < s → s < t →
      dist (γ r) (γ t) = dist (γ r) (γ s) + dist (γ s) (γ t) := by
  rw [IsGeodesicOn]

lemma isConstSpeedGeodesicOn_iff {Q : Type*} [PseudoMetricSpace Q] {γ : ℝ → Q} {I : Set ℝ}
    {L : ℝ} :
    IsConstSpeedGeodesicOn γ I L ↔
      Convex ℝ I ∧ 0 ≤ L ∧ ∀ s ∈ I, ∀ t ∈ I, dist (γ s) (γ t) = L * |s - t| := by
  rw [IsConstSpeedGeodesicOn]

lemma isUnitSpeedGeodesicOn_iff {Q : Type*} [PseudoMetricSpace Q] {γ : ℝ → Q} {I : Set ℝ} :
    IsUnitSpeedGeodesicOn γ I ↔ Convex ℝ I ∧ ∀ s ∈ I, ∀ t ∈ I, dist (γ s) (γ t) = |s - t| := by
  rw [IsUnitSpeedGeodesicOn]

lemma IsConstSpeedGeodesicOn.isGeodesicOn {Q : Type*} [PseudoMetricSpace Q]
    {γ : ℝ → Q} {I : Set ℝ} {L : ℝ} (hγ : IsConstSpeedGeodesicOn γ I L) :
    IsGeodesicOn γ I := by
  rw [isConstSpeedGeodesicOn_iff] at hγ
  rw [isGeodesicOn_iff]
  refine ⟨hγ.1, fun r hr s hs t ht hrs hst ↦ ?_⟩
  rw [hγ.2.2 r hr t ht, hγ.2.2 r hr s hs, hγ.2.2 s hs t ht]
  rw [abs_of_neg (sub_neg.2 (hrs.trans hst)), abs_of_neg (sub_neg.2 hrs),
    abs_of_neg (sub_neg.2 hst)]
  ring

lemma IsUnitSpeedGeodesicOn.isConstSpeedGeodesicOn {Q : Type*} [PseudoMetricSpace Q]
    {γ : ℝ → Q} {I : Set ℝ} (hγ : IsUnitSpeedGeodesicOn γ I) :
    IsConstSpeedGeodesicOn γ I 1 := by
  rw [isUnitSpeedGeodesicOn_iff] at hγ
  rw [isConstSpeedGeodesicOn_iff]
  exact ⟨hγ.1, zero_le_one, fun s hs t ht ↦ by simp [hγ.2 s hs t ht]⟩

lemma IsUnitSpeedGeodesicOn.isGeodesicOn {Q : Type*} [PseudoMetricSpace Q]
    {γ : ℝ → Q} {I : Set ℝ} (hγ : IsUnitSpeedGeodesicOn γ I) :
    IsGeodesicOn γ I :=
  hγ.isConstSpeedGeodesicOn.isGeodesicOn

lemma IsUnitSpeedGeodesicOn.mono {Q : Type*} [PseudoMetricSpace Q]
    {γ : ℝ → Q} {I J : Set ℝ} (hγ : IsUnitSpeedGeodesicOn γ J) (hIJ : I ⊆ J) (hconv : Convex ℝ I) :
    IsUnitSpeedGeodesicOn γ I := by
  rw [isUnitSpeedGeodesicOn_iff] at hγ ⊢
  exact ⟨hconv, fun s hs t ht ↦ hγ.2 s (hIJ hs) t (hIJ ht)⟩

/-- Definition 4.2(iii): geodesic metric space in the paper's sense. -/
def IsPaperGeodesicSpace (Q : Type*) [PseudoMetricSpace Q] : Prop :=
  ∀ x y : Q, ∃ γ : ℝ → Q, ∃ a b : ℝ, a ≤ b ∧
    IsGeodesicOn γ (Icc a b) ∧ γ a = x ∧ γ b = y

lemma isPaperGeodesicSpace_iff {Q : Type*} [PseudoMetricSpace Q] :
    IsPaperGeodesicSpace Q ↔ ∀ x y : Q, ∃ γ : ℝ → Q, ∃ a b : ℝ, a ≤ b ∧
      IsGeodesicOn γ (Icc a b) ∧ γ a = x ∧ γ b = y := by
  rw [IsPaperGeodesicSpace]

/-- Canonical unit-speed geodesic $\gamma_{q \to p} \colon [0, d(q, p)] \to Q$ in a CAT(0) space.
-/
noncomputable def catZeroUnitGeodesic {Q : Type*} [MetricSpace Q] [TauCeti.IsCATZeroSpace Q]
    (q p : Q) (t : ℝ) : Q :=
  TauCeti.catZeroGeodesic q p (t / dist q p)

lemma catZeroUnitGeodesic_def {Q : Type*} [MetricSpace Q] [TauCeti.IsCATZeroSpace Q]
    (q p : Q) (t : ℝ) :
    catZeroUnitGeodesic q p t = TauCeti.catZeroGeodesic q p (t / dist q p) := by
  rw [catZeroUnitGeodesic]

@[simp]
lemma catZeroUnitGeodesic_zero {Q : Type*} [MetricSpace Q] [TauCeti.IsCATZeroSpace Q]
    (q p : Q) : catZeroUnitGeodesic q p 0 = q := by
  simp [catZeroUnitGeodesic]

@[simp]
lemma catZeroUnitGeodesic_dist {Q : Type*} [MetricSpace Q] [TauCeti.IsCATZeroSpace Q]
    (q p : Q) : catZeroUnitGeodesic q p (dist q p) = p := by
  by_cases h : q = p
  · subst h; simp [catZeroUnitGeodesic]
  · simp [catZeroUnitGeodesic, div_self (dist_ne_zero.2 h)]

lemma isUnitSpeedGeodesicOn_catZeroUnitGeodesic {Q : Type*} [MetricSpace Q]
    [TauCeti.IsCATZeroSpace Q] (q p : Q) :
    IsUnitSpeedGeodesicOn (catZeroUnitGeodesic q p) (Icc 0 (dist q p)) := by
  rw [isUnitSpeedGeodesicOn_iff]
  refine ⟨convex_Icc 0 (dist q p), fun s hs t ht ↦ ?_⟩
  by_cases h : q = p
  · subst h
    simp only [dist_self, Icc_self, mem_singleton_iff] at hs ht
    simp [catZeroUnitGeodesic, hs, ht]
  · have hd : 0 < dist q p := dist_pos.2 h
    have hs' : s / dist q p ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hs.1 hd.le, (div_le_one hd).2 hs.2⟩
    have ht' : t / dist q p ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg ht.1 hd.le, (div_le_one hd).2 ht.2⟩
    simp only [catZeroUnitGeodesic]
    rw [(TauCeti.isGeodesicSegment_catZeroGeodesic q p).dist_eq _ hs' _ ht',
      ← sub_div, abs_div, abs_of_pos hd, div_mul_cancel₀ _ hd.ne']

lemma catZeroUnitGeodesic_mem_image {Q : Type*} [MetricSpace Q] [TauCeti.IsCATZeroSpace Q]
    {q p : Q} (t : ℝ) :
    TauCeti.catZeroGeodesic q p t = catZeroUnitGeodesic q p (t * dist q p) := by
  by_cases h : q = p
  · subst h; simp [catZeroUnitGeodesic]
  · have hd : dist q p ≠ 0 := dist_ne_zero.2 h
    simp [catZeroUnitGeodesic, mul_div_cancel_right₀ _ hd]

end HadamardAndGeodesics

/-! ### $\mathcal{G}$-convexity, strong convexity, and non-branching -/

section GConvexityAndStrong

/-- General $\mathcal{F}$-convexity (`def:Fconvex`): every $t_0 \in I$ admits a lower tangent
$g \in \mathcal{F}$ on $I$ with $g(t_0) = f(t_0)$. -/
def IsFConvex (G : Set (ℝ → ℝ)) (f : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∀ t₀ ∈ I, ∃ g ∈ G, g t₀ = f t₀ ∧ ∀ t ∈ I, g t ≤ f t

lemma isFConvex_iff {G : Set (ℝ → ℝ)} {f : ℝ → ℝ} {I : Set ℝ} :
    IsFConvex G f I ↔ ∀ t₀ ∈ I, ∃ g ∈ G, g t₀ = f t₀ ∧ ∀ t ∈ I, g t ≤ f t := by
  rw [IsFConvex]

/-- Canonical parametric family member $t \mapsto \sqrt{(t - t_0)^2 + h^2}$. -/
def inClassG (t₀ h : ℝ) (t : ℝ) : ℝ :=
  Real.sqrt ((t - t₀) ^ 2 + h ^ 2)

lemma inClassG_def (t₀ h t : ℝ) :
    inClassG t₀ h t = Real.sqrt ((t - t₀) ^ 2 + h ^ 2) := by
  rw [inClassG]

/-- Membership in $\mathcal{G} = \{t \mapsto \sqrt{(t - t_0)^2 + h^2} \mid t_0 \in \R, h \ge 0\}$.
-/
def IsInClassG (g : ℝ → ℝ) : Prop :=
  ∃ t₀ h : ℝ, 0 ≤ h ∧ g = inClassG t₀ h

lemma isInClassG_iff {g : ℝ → ℝ} :
    IsInClassG g ↔ ∃ t₀ h : ℝ, 0 ≤ h ∧ g = inClassG t₀ h := by
  rw [IsInClassG]

/-- $\mathcal{G}$-convexity on $I \subseteq \R$. -/
def IsGConvexOn (f : ℝ → ℝ) (I : Set ℝ) : Prop :=
  IsFConvex {g | IsInClassG g} f I

lemma isGConvexOn_iff {f : ℝ → ℝ} {I : Set ℝ} :
    IsGConvexOn f I ↔ ∀ t₀ ∈ I, ∃ g, IsInClassG g ∧ g t₀ = f t₀ ∧ ∀ t ∈ I, g t ≤ f t := by
  rw [IsGConvexOn, isFConvex_iff]; rfl

/-- Strong convexity with modulus $a > 0$ (`ssec:strongconvexity`). -/
def IsStronglyConvexOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (D : Set E) (a : ℝ)
    (f : E → ℝ) : Prop :=
  Convex ℝ D ∧ 0 < a ∧ ∀ x ∈ D, ∀ y ∈ D, ∀ t ∈ Icc (0 : ℝ) 1,
    f (t • x + (1 - t) • y) ≤ t * f x + (1 - t) * f y - a * t * (1 - t) * ‖x - y‖ ^ 2

lemma isStronglyConvexOn_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {D : Set E}
    {a : ℝ} {f : E → ℝ} :
    IsStronglyConvexOn D a f ↔ Convex ℝ D ∧ 0 < a ∧ ∀ x ∈ D, ∀ y ∈ D, ∀ t ∈ Icc (0 : ℝ) 1,
      f (t • x + (1 - t) • y) ≤ t * f x + (1 - t) * f y - a * t * (1 - t) * ‖x - y‖ ^ 2 := by
  rw [IsStronglyConvexOn]

/-- Bridge between the paper's `IsStronglyConvexOn D a f` and Mathlib's
`StrongConvexOn D (2 * a) f`. -/
theorem isStronglyConvexOn_iff_strongConvexOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Set E} {a : ℝ} (ha : 0 < a) {f : E → ℝ} :
    IsStronglyConvexOn D a f ↔ StrongConvexOn D (2 * a) f := by
  rw [isStronglyConvexOn_iff]
  constructor
  · rintro ⟨hD, -, h⟩
    refine ⟨hD, fun x hx y hy u v hu hv huv ↦ ?_⟩
    have hv1 : v = 1 - u := by linarith
    have hu1 : u ≤ 1 := by linarith
    rw [hv1]
    have hxy := h x hx y hy u ⟨hu, hu1⟩
    simp only [smul_eq_mul] at hxy ⊢
    nlinarith
  · rintro ⟨hD, h⟩
    refine ⟨hD, ha, fun x hx y hy t ht ↦ ?_⟩
    have hxy := h hx hy ht.1 (sub_nonneg.2 ht.2) (add_sub_cancel t 1)
    simp only [smul_eq_mul] at hxy ⊢
    nlinarith

/-- Subdifferential $\partial_D f(x_0)$ of $f$ on $D$ at $x_0 \in D$ in an inner product space. -/
def subdifferential {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (D : Set E) (f : E → ℝ) (x₀ : E) : Set E :=
  {v : E | ∀ x ∈ D, f x - f x₀ ≥ ⟪v, x - x₀⟫_ℝ}

lemma mem_subdifferential_iff {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    {D : Set E} {f : E → ℝ} {x₀ v : E} :
    v ∈ subdifferential D f x₀ ↔ ∀ x ∈ D, f x - f x₀ ≥ ⟪v, x - x₀⟫_ℝ := by
  rw [subdifferential]; rfl

/-- Non-branching geodesic space (`ssec:median:unique`): equal midpoints of unit-speed geodesics
from $y$ force equal endpoints. -/
def IsNonbranchingMidpoint (Q : Type*) [PseudoMetricSpace Q] : Prop :=
  ∀ y p q : Q, ∀ γ₁ γ₂ : ℝ → Q,
    IsUnitSpeedGeodesicOn γ₁ (Icc 0 (dist y p)) →
    IsUnitSpeedGeodesicOn γ₂ (Icc 0 (dist y q)) →
    γ₁ 0 = y → γ₁ (dist y p) = p →
    γ₂ 0 = y → γ₂ (dist y q) = q →
    γ₁ (dist y p / 2) = γ₂ (dist y q / 2) → p = q

lemma isNonbranchingMidpoint_iff {Q : Type*} [PseudoMetricSpace Q] :
    IsNonbranchingMidpoint Q ↔ ∀ y p q : Q, ∀ γ₁ γ₂ : ℝ → Q,
      IsUnitSpeedGeodesicOn γ₁ (Icc 0 (dist y p)) →
      IsUnitSpeedGeodesicOn γ₂ (Icc 0 (dist y q)) →
      γ₁ 0 = y → γ₁ (dist y p) = p →
      γ₂ 0 = y → γ₂ (dist y q) = q →
      γ₁ (dist y p / 2) = γ₂ (dist y q / 2) → p = q := by
  rw [IsNonbranchingMidpoint]

/-- Bridge from `TauCeti`'s non-branching geodesics property `Set.IsNonbranchingGeodesics` on
`TauCeti.geodesicPaths Q` to `IsNonbranchingMidpoint Q` in a CAT(0) metric space. -/
theorem isNonbranchingMidpoint_of_isNonbranchingGeodesics {Q : Type*} [MetricSpace Q]
    [TauCeti.IsCATZeroSpace Q] (hnb : (TauCeti.geodesicPaths Q).IsNonbranchingGeodesics) :
    IsNonbranchingMidpoint Q := by
  rw [isNonbranchingMidpoint_iff]
  intro y p q γ₁ γ₂ hγ₁ hγ₂ h10 h1d h20 h2d hmid
  rw [isUnitSpeedGeodesicOn_iff] at hγ₁ hγ₂
  have hhalf_nonneg (a : ℝ) (ha : 0 ≤ a) : 0 ≤ a / 2 := div_nonneg ha zero_le_two
  have hd_eq : dist y p = dist y q := by
    have h1 := hγ₁.2 0 (left_mem_Icc.2 dist_nonneg) (dist y p / 2)
      ⟨hhalf_nonneg _ dist_nonneg, half_le_self dist_nonneg⟩
    have h2 := hγ₂.2 0 (left_mem_Icc.2 dist_nonneg) (dist y q / 2)
      ⟨hhalf_nonneg _ dist_nonneg, half_le_self dist_nonneg⟩
    rw [h10, zero_sub, abs_neg, abs_of_nonneg (hhalf_nonneg _ dist_nonneg)] at h1
    rw [h20, zero_sub, abs_neg, abs_of_nonneg (hhalf_nonneg _ dist_nonneg)] at h2
    rw [hmid] at h1
    linarith
  rcases (dist_nonneg (x := y) (y := p)).eq_or_lt with h0 | hpos
  · have hq0 : dist y q = 0 := hd_eq ▸ h0.symm
    exact (dist_eq_zero.1 h0.symm).symm.trans (dist_eq_zero.1 hq0)
  · set L : ℝ := dist y p
    have hL : 0 < L := hpos
    have hqL : dist y q = L := hd_eq.symm
    have h2' : ∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L, dist (γ₂ s) (γ₂ t) = |s - t| := hqL ▸ hγ₂.2
    have hη₁ : TauCeti.IsGeodesicSegment (fun u ↦ γ₁ (u * L)) y p := by
      refine ⟨by simpa using h10, by simpa using h1d, fun s hs t ht ↦ ?_⟩
      rw [hγ₁.2 _ ⟨mul_nonneg hs.1 hL.le, mul_le_of_le_one_left hL.le hs.2⟩
        _ ⟨mul_nonneg ht.1 hL.le, mul_le_of_le_one_left hL.le ht.2⟩,
        ← sub_mul, abs_mul, abs_of_pos hL]
    have hη₂ : TauCeti.IsGeodesicSegment (fun u ↦ γ₂ (u * L)) y q := by
      refine ⟨by simpa using h20, by simpa [hqL] using h2d, fun s hs t ht ↦ ?_⟩
      rw [h2' _ ⟨mul_nonneg hs.1 hL.le, mul_le_of_le_one_left hL.le hs.2⟩
        _ ⟨mul_nonneg ht.1 hL.le, mul_le_of_le_one_left hL.le ht.2⟩,
        ← sub_mul, abs_mul, abs_of_pos hL, hqL]
    set m : Q := γ₁ (L / 2)
    have hdm : dist y m = L / 2 := by
      rw [← h10]
      simpa [zero_sub, abs_neg, abs_of_pos (half_pos hL)] using
        hγ₁.2 0 (left_mem_Icc.2 hL.le) (L / 2) ⟨(half_pos hL).le, half_le_self hL.le⟩
    have hseg₁ : TauCeti.IsGeodesicSegment (fun u ↦ γ₁ (u / 2 * L)) y m := by
      refine ⟨by simpa using h10, by simp [m, div_eq_mul_inv, mul_comm], fun s hs t ht ↦ ?_⟩
      have hsL : s / 2 * L ∈ Icc 0 L :=
        ⟨mul_nonneg (hhalf_nonneg _ hs.1) hL.le,
          mul_le_of_le_one_left hL.le (div_le_one_of_le₀ (by linarith [hs.2]) zero_le_two)⟩
      have htL : t / 2 * L ∈ Icc 0 L :=
        ⟨mul_nonneg (hhalf_nonneg _ ht.1) hL.le,
          mul_le_of_le_one_left hL.le (div_le_one_of_le₀ (by linarith [ht.2]) zero_le_two)⟩
      rw [hγ₁.2 _ hsL _ htL, hdm, show s / 2 * L - t / 2 * L = (s - t) * (L / 2) by ring,
        abs_mul, abs_of_pos (half_pos hL)]
    have hseg₂ : TauCeti.IsGeodesicSegment (fun u ↦ γ₂ (u / 2 * L)) y m := by
      refine ⟨by simpa using h20, by
        simp [m, hmid, ← hqL, div_eq_mul_inv, mul_comm], fun s hs t ht ↦ ?_⟩
      have hsL : s / 2 * L ∈ Icc 0 L :=
        ⟨mul_nonneg (hhalf_nonneg _ hs.1) hL.le,
          mul_le_of_le_one_left hL.le (div_le_one_of_le₀ (by linarith [hs.2]) zero_le_two)⟩
      have htL : t / 2 * L ∈ Icc 0 L :=
        ⟨mul_nonneg (hhalf_nonneg _ ht.1) hL.le,
          mul_le_of_le_one_left hL.le (div_le_one_of_le₀ (by linarith [ht.2]) zero_le_two)⟩
      rw [h2' _ hsL _ htL, hdm, show s / 2 * L - t / 2 * L = (s - t) * (L / 2) by ring,
        abs_mul, abs_of_pos (half_pos hL)]
    have heq := hnb.eq_of_eqOn_Iic hη₁.restrict_mem_geodesicPaths hη₂.restrict_mem_geodesicPaths
      (t := ⟨1 / 2, by norm_num, by norm_num⟩) (by norm_num) fun s hs ↦ ?_
    · have h1 := DFunLike.congr_fun heq 1
      simp only [ContinuousMap.coe_mk, domRestrict_apply, Set.Icc.coe_one, one_mul] at h1
      rw [h1d, ← hqL, h2d] at h1
      exact h1
    · have hu : (2 : ℝ) * s ∈ Icc (0 : ℝ) 1 :=
        ⟨mul_nonneg zero_le_two s.2.1, by linarith [(show (s : ℝ) ≤ 1 / 2 from hs)]⟩
      have heq_u := hseg₁.eqOn hseg₂ hu
      simpa [mul_div_cancel_left₀ _ two_ne_zero] using heq_u

end GConvexityAndStrong

/-! ### Geodesic convexity, left/right sets, and bowtie complement -/

section HadamardGeometrySets

variable {Q : Type*} [MetricSpace Q] [TauCeti.IsCATZeroSpace Q]

/-- Geodesic convexity of a set $A \subseteq Q$ in a CAT(0) space (`sec_varineq_hadamard`). -/
def IsGeodesicallyConvexSet (A : Set Q) : Prop :=
  ∀ q ∈ A, ∀ p ∈ A, q ≠ p →
    ∀ t ∈ Icc (0 : ℝ) (dist q p), catZeroUnitGeodesic q p t ∈ A

lemma isGeodesicallyConvexSet_iff {A : Set Q} :
    IsGeodesicallyConvexSet A ↔
      ∀ q ∈ A, ∀ p ∈ A, q ≠ p →
        ∀ t ∈ Icc (0 : ℝ) (dist q p), catZeroUnitGeodesic q p t ∈ A := by
  rw [IsGeodesicallyConvexSet]

/-- Equivalence between `IsGeodesicallyConvexSet` and `Metric.IsGeodesicallyConvex`. -/
theorem isGeodesicallyConvexSet_iff_isGeodesicallyConvex {A : Set Q} :
    IsGeodesicallyConvexSet A ↔ Metric.IsGeodesicallyConvex A := by
  rw [isGeodesicallyConvexSet_iff, Metric.isGeodesicallyConvex_iff]
  constructor
  · intro hA γ x y hγ hx hy t ht
    by_cases hxy : x = y
    · subst hxy
      rw [hγ.eqOn (TauCeti.isGeodesicSegment_const x) ht]
      exact hx
    · have ht' : t * dist x y ∈ Icc (0 : ℝ) (dist x y) :=
        ⟨mul_nonneg ht.1 dist_nonneg, mul_le_of_le_one_left dist_nonneg ht.2⟩
      rw [hγ.eq_catZeroGeodesic ht, catZeroUnitGeodesic_mem_image t]
      exact hA x hx y hy hxy (t * dist x y) ht'
  · intro hA q hq p hp _ t ht
    have h0 : 0 ≤ dist q p := dist_nonneg
    by_cases hd : dist q p = 0
    · obtain rfl : q = p := dist_eq_zero.1 hd
      simpa [catZeroUnitGeodesic] using hq
    · have hd_pos : 0 < dist q p := lt_of_le_of_ne h0 (Ne.symm hd)
      have ht' : t / dist q p ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg ht.1 h0, (div_le_one hd_pos).2 ht.2⟩
      simp only [catZeroUnitGeodesic]
      exact hA (TauCeti.isGeodesicSegment_catZeroGeodesic q p) hq hp (t / dist q p) ht'

/-- Geodesic convexity of a function $f \colon Q \to \R$ (`sec_varineq_hadamard`). -/
def IsGeodesicallyConvexFun (f : Q → ℝ) : Prop :=
  ∀ q p : Q, q ≠ p → ConvexOn ℝ (Icc (0 : ℝ) (dist q p)) (fun t ↦ f (catZeroUnitGeodesic q p t))

lemma isGeodesicallyConvexFun_iff {f : Q → ℝ} :
    IsGeodesicallyConvexFun f ↔
      ∀ q p : Q, q ≠ p →
        ConvexOn ℝ (Icc (0 : ℝ) (dist q p)) (fun t ↦ f (catZeroUnitGeodesic q p t)) := by
  rw [IsGeodesicallyConvexFun]

end HadamardGeometrySets

section MetricGeometrySets

variable {Q : Type*} [MetricSpace Q]

/-- Geodesic segment as a set: a closed and bounded set that is the image of a geodesic. -/
def IsGeodesicSegmentSet (S : Set Q) : Prop :=
  IsClosed S ∧ Bornology.IsBounded S ∧
    ∃ γ : ℝ → Q, ∃ I : Set ℝ, I.Nonempty ∧ IsUnitSpeedGeodesicOn γ I ∧ S = γ '' I

lemma isGeodesicSegmentSet_iff {S : Set Q} :
    IsGeodesicSegmentSet S ↔
      IsClosed S ∧ Bornology.IsBounded S ∧
        ∃ γ : ℝ → Q, ∃ I : Set ℝ, I.Nonempty ∧ IsUnitSpeedGeodesicOn γ I ∧ S = γ '' I := by
  rw [IsGeodesicSegmentSet]

end MetricGeometrySets

section MedianSets

variable {Q : Type*} [PseudoMetricSpace Q]

/-- Left set $L(\gamma) := \{y \in Q \mid \forall t \in I_\gamma^\oplus,\
\partial_+ d(y, \gamma(\cdot))(t) = 1\}$. -/
def geodesicLeftSet (γ : ℝ → Q) (I : Set ℝ) : Set Q :=
  {y : Q | ∀ t ∈ rightTrim I, HasRightDerivAt (fun s ↦ dist y (γ s)) 1 t}

/-- Right set $R(\gamma) := \{y \in Q \mid \forall t \in I_\gamma^\ominus,\
\partial_- d(y, \gamma(\cdot))(t) = -1\}$. -/
def geodesicRightSet (γ : ℝ → Q) (I : Set ℝ) : Set Q :=
  {y : Q | ∀ t ∈ leftTrim I, HasLeftDerivAt (fun s ↦ dist y (γ s)) (-1) t}

lemma mem_geodesicLeftSet_iff {γ : ℝ → Q} {I : Set ℝ} {y : Q} :
    y ∈ geodesicLeftSet γ I ↔
      ∀ t ∈ rightTrim I, HasRightDerivAt (fun s ↦ dist y (γ s)) 1 t := by
  rw [geodesicLeftSet]; rfl

lemma mem_geodesicRightSet_iff {γ : ℝ → Q} {I : Set ℝ} {y : Q} :
    y ∈ geodesicRightSet γ I ↔
      ∀ t ∈ leftTrim I, HasLeftDerivAt (fun s ↦ dist y (γ s)) (-1) t := by
  rw [geodesicRightSet]; rfl

/-- Bowtie complement $A(p, q, \eta)$ (`eq:bowtie`) in a CAT(0) space. -/
def bowtieComplement {Q' : Type*} [MetricSpace Q'] [TauCeti.IsCATZeroSpace Q']
    (p q : Q') (η : ℝ) : Set Q' :=
  {y : Q' |
    max (rightDeriv (fun t ↦ dist y (catZeroUnitGeodesic p q t)) 0 ^ 2)
      (leftDeriv (fun t ↦ dist y (catZeroUnitGeodesic p q t)) (dist q p) ^ 2) ≤ 1 - η ^ 2}

lemma mem_bowtieComplement_iff {Q' : Type*} [MetricSpace Q'] [TauCeti.IsCATZeroSpace Q']
    {p q y : Q'} {η : ℝ} :
    y ∈ bowtieComplement p q η ↔
      max (rightDeriv (fun t ↦ dist y (catZeroUnitGeodesic p q t)) 0 ^ 2)
        (leftDeriv (fun t ↦ dist y (catZeroUnitGeodesic p q t)) (dist q p) ^ 2) ≤ 1 - η ^ 2 := by
  rw [bowtieComplement]; rfl

end MedianSets

end

end Papers.arxiv_2310_13668
