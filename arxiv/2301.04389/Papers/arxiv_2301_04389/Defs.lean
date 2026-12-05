module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Magdalena Chmara, "Generalized version of
   the Lions-type lemma", arXiv:2301.04389, https://arxiv.org/abs/2301.04389. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Compactness.Compact

/-!
# Definitions and Level-Set Decomposition for the Generalized Lions-Type Lemma

Core definitions and level-set decomposition lemmas for Magdalena Chmara,
"Generalized version of the Lions-type lemma" (`arXiv:2301.04389`).

## Main declarations

- `IsVanishingOnlyAtZero`: nonnegativity and strict positivity away from `0` on `ℝ^n`.
- `IsSubcriticalAtZero`: condition `(\Psi_1)`, `\lim_{|v|\to 0} \Psi(v)/\Phi_1(v) = 0`.
- `IsSubcriticalAtInfty`: condition `(\Psi_2)`, `\lim_{|v|\to \infty} \Psi(v)/\Phi_2(v) = 0`.
- `IsLocallyVanishing`: uniform local vanishing
  `\lim_{k\to\infty} \sup_y \int_{B_r(y)} \Phi_1(u_k) = 0`.
- `smallLevelSet`, `midLevelSet`, `largeLevelSet`: partition `A_k`, `B_k`, `C_k` of `ℝ^N`.
- `integral_eq_add_midLevelSet_add_largeLevelSet`: additive decomposition of `\int \Psi(u)`.
- `HasAnnulusBounds`, `hasAnnulusBounds_of_continuous`: positive lower bound of `\Phi_1` and upper
  bound of `\Psi` on compact annuli `\{\delta \le \|v\| \le T\}`.
- `IsMidLevelTight`, `HasLocalBallInterpolation`: sharp concentration hypotheses repairing the
  intermediate-level estimate.

## Source correspondence

- `GenVerLioLe.tex`, Theorem `thm:lions` (lines 243–285).

## Formalization Notes

- Two discrepancies in Theorem `thm:lions` (`GenVerLioLe.tex`, lines 243–335) are documented in
  `README.md#formalization-notes` and refuted in `Papers/arxiv_2301_04389/Counterexamples.lean`:
  (1) `HasAnnulusBounds` (or continuity) is required for `c_\Phi > 0` and `C_\Psi < \infty`;
  (2) a non-dispersion hypothesis (`IsMidLevelTight` or `HasLocalBallInterpolation`) is required
  because `\sup_y |B_k \cap B_r(y)| \to 0` does not imply `|B_k| \to 0` for arbitrary sequences.
-/

public section

namespace Papers.arxiv_2301_04389

open Filter MeasureTheory Metric Set
open scoped Topology

/-- A function `Φ : ℝ^n → ℝ` is nonnegative and vanishes exclusively at `0`. -/
def IsVanishingOnlyAtZero {n : ℕ} (Φ : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  Φ 0 = 0 ∧ ∀ v : EuclideanSpace ℝ (Fin n), v ≠ 0 → 0 < Φ v

/-- Condition `(\Psi_1)`: `\lim_{\|v\| \to 0} \Psi(v) / \Phi_1(v) = 0` along punctured
neighborhoods of `0`. -/
def IsSubcriticalAtZero {n : ℕ} (Φ₁ Ψ : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  Tendsto (fun v : EuclideanSpace ℝ (Fin n) ↦ Ψ v / Φ₁ v) (𝓝[≠] 0) (𝓝 0)

/-- Condition `(\Psi_2)`: `\lim_{\|v\| \to \infty} \Psi(v) / \Phi_2(v) = 0` along the cobounded
filter on `ℝ^n`. -/
def IsSubcriticalAtInfty {n : ℕ} (Φ₂ Ψ : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  Tendsto (fun v : EuclideanSpace ℝ (Fin n) ↦ Ψ v / Φ₂ v)
    (Bornology.cobounded (EuclideanSpace ℝ (Fin n))) (𝓝 0)

/-- Lions-type vanishing hypothesis:
`\lim_{k \to \infty} \sup_{y \in ℝ^N} \int_{B_r(y)} \Phi_1(u_k) = 0`. -/
def IsLocallyVanishing {N n : ℕ} (Φ₁ : EuclideanSpace ℝ (Fin n) → ℝ)
    (u : ℕ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin n)) (r : ℝ) : Prop :=
  Tendsto
    (fun k ↦ ⨆ y : EuclideanSpace ℝ (Fin N), ∫ x in Metric.ball y r, Φ₁ (u k x))
    atTop (𝓝 0)

/-- Small-value level set `A_k = \{x \in ℝ^N : \|u(x)\| \le \delta\}`. -/
def smallLevelSet {N n : ℕ}
    (u : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin n)) (δ : ℝ) :
    Set (EuclideanSpace ℝ (Fin N)) :=
  {x | ‖u x‖ ≤ δ}

/-- Intermediate-value level set `B_k = \{x \in ℝ^N : \delta < \|u(x)\| < T\}`. -/
def midLevelSet {N n : ℕ}
    (u : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin n)) (δ T : ℝ) :
    Set (EuclideanSpace ℝ (Fin N)) :=
  {x | δ < ‖u x‖ ∧ ‖u x‖ < T}

/-- Large-value level set `C_k = \{x \in ℝ^N : \|u(x)\| \ge T\}`. -/
def largeLevelSet {N n : ℕ}
    (u : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin n)) (T : ℝ) :
    Set (EuclideanSpace ℝ (Fin N)) :=
  {x | T ≤ ‖u x‖}

/-- Positive lower bound for `\Phi_1` and finite upper bound for `\Psi` on every compact annulus
`\{\delta \le \|v\| \le T\}` with `0 < \delta \le T`. -/
def HasAnnulusBounds {n : ℕ} (Φ₁ Ψ : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ ⦃δ T : ℝ⦄, 0 < δ → δ ≤ T →
    (∃ c > 0, ∀ v : EuclideanSpace ℝ (Fin n), δ ≤ ‖v‖ → ‖v‖ ≤ T → c ≤ Φ₁ v) ∧
    (∃ C ≥ 0, ∀ v : EuclideanSpace ℝ (Fin n), δ ≤ ‖v‖ → ‖v‖ ≤ T → Ψ v ≤ C)

/-- Tightness of the intermediate level sets `B_k = \{x : \delta < \|u_k(x)\| < T\}` in Lebesgue
measure. -/
def IsMidLevelTight {N n : ℕ}
    (u : ℕ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ ⦃δ T : ℝ⦄, 0 < δ → δ < T → ∀ ⦃η : ℝ⦄, 0 < η →
    ∃ R > 0, ∀ k : ℕ,
      volume.real (midLevelSet (u k) δ T \ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R) < η

/-- Local superlinear interpolation bound on balls of radius `r`, capturing Poincaré–Sobolev
control on `B_r(y)` without spatial tightness on `ℝ^N`. -/
def HasLocalBallInterpolation {N n : ℕ} (Φ₁ Φ₂ Ψ : EuclideanSpace ℝ (Fin n) → ℝ)
    (u : ℕ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin n)) (r : ℝ) : Prop :=
  ∃ C ≥ 0, ∃ θ > 0, ∀ (k : ℕ) (y : EuclideanSpace ℝ (Fin N)),
    ∫ x in Metric.ball y r, Ψ (u k x) ≤
      C * (∫ x in Metric.ball y r, Φ₁ (u k x)) ^ θ *
        ((∫ x in Metric.ball y r, Φ₁ (u k x)) + (∫ x in Metric.ball y r, Φ₂ (u k x)))

section BasicAPI

variable {N n : ℕ} {Φ Φ₁ Φ₂ Ψ : EuclideanSpace ℝ (Fin n) → ℝ}
  {u : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin n)}

lemma isVanishingOnlyAtZero_def :
    IsVanishingOnlyAtZero Φ ↔
      Φ 0 = 0 ∧ ∀ v : EuclideanSpace ℝ (Fin n), v ≠ 0 → 0 < Φ v :=
  Iff.rfl

lemma isSubcriticalAtZero_def :
    IsSubcriticalAtZero Φ₁ Ψ ↔
      Tendsto (fun v : EuclideanSpace ℝ (Fin n) ↦ Ψ v / Φ₁ v) (𝓝[≠] 0) (𝓝 0) :=
  Iff.rfl

lemma isSubcriticalAtInfty_def :
    IsSubcriticalAtInfty Φ₂ Ψ ↔
      Tendsto (fun v : EuclideanSpace ℝ (Fin n) ↦ Ψ v / Φ₂ v)
        (Bornology.cobounded (EuclideanSpace ℝ (Fin n))) (𝓝 0) :=
  Iff.rfl

lemma isLocallyVanishing_def {u : ℕ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin n)}
    {r : ℝ} :
    IsLocallyVanishing Φ₁ u r ↔
      Tendsto
        (fun k ↦ ⨆ y : EuclideanSpace ℝ (Fin N), ∫ x in Metric.ball y r, Φ₁ (u k x))
        atTop (𝓝 0) :=
  Iff.rfl

lemma hasAnnulusBounds_def :
    HasAnnulusBounds Φ₁ Ψ ↔
      ∀ ⦃δ T : ℝ⦄, 0 < δ → δ ≤ T →
        (∃ c > 0, ∀ v : EuclideanSpace ℝ (Fin n), δ ≤ ‖v‖ → ‖v‖ ≤ T → c ≤ Φ₁ v) ∧
        (∃ C ≥ 0, ∀ v : EuclideanSpace ℝ (Fin n), δ ≤ ‖v‖ → ‖v‖ ≤ T → Ψ v ≤ C) :=
  Iff.rfl

lemma isMidLevelTight_def {u : ℕ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin n)} :
    IsMidLevelTight u ↔
      ∀ ⦃δ T : ℝ⦄, 0 < δ → δ < T → ∀ ⦃η : ℝ⦄, 0 < η →
        ∃ R > 0, ∀ k : ℕ,
          volume.real (midLevelSet (u k) δ T \ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R) < η :=
  Iff.rfl

lemma hasLocalBallInterpolation_def
    {u : ℕ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin n)} {r : ℝ} :
    HasLocalBallInterpolation Φ₁ Φ₂ Ψ u r ↔
      ∃ C ≥ 0, ∃ θ > 0, ∀ (k : ℕ) (y : EuclideanSpace ℝ (Fin N)),
        ∫ x in Metric.ball y r, Ψ (u k x) ≤
          C * (∫ x in Metric.ball y r, Φ₁ (u k x)) ^ θ *
            ((∫ x in Metric.ball y r, Φ₁ (u k x)) + (∫ x in Metric.ball y r, Φ₂ (u k x))) :=
  Iff.rfl

lemma IsVanishingOnlyAtZero.nonneg (hΦ : IsVanishingOnlyAtZero Φ)
    (v : EuclideanSpace ℝ (Fin n)) : 0 ≤ Φ v := by
  by_cases hv : v = 0
  · rw [hv, hΦ.1]
  · exact (hΦ.2 v hv).le

lemma IsVanishingOnlyAtZero.apply_zero (hΦ : IsVanishingOnlyAtZero Φ) : Φ 0 = 0 :=
  hΦ.1

lemma IsVanishingOnlyAtZero.pos_of_ne_zero (hΦ : IsVanishingOnlyAtZero Φ)
    {v : EuclideanSpace ℝ (Fin n)} (hv : v ≠ 0) : 0 < Φ v :=
  hΦ.2 v hv

lemma IsVanishingOnlyAtZero.eq_zero_iff (hΦ : IsVanishingOnlyAtZero Φ)
    (v : EuclideanSpace ℝ (Fin n)) : Φ v = 0 ↔ v = 0 := by
  constructor
  · intro hv0
    by_contra hv
    exact (hΦ.2 v hv).ne' hv0
  · rintro rfl
    exact hΦ.1

@[simp]
lemma mem_smallLevelSet {δ : ℝ} {x : EuclideanSpace ℝ (Fin N)} :
    x ∈ smallLevelSet u δ ↔ ‖u x‖ ≤ δ :=
  Iff.rfl

@[simp]
lemma mem_midLevelSet {δ T : ℝ} {x : EuclideanSpace ℝ (Fin N)} :
    x ∈ midLevelSet u δ T ↔ δ < ‖u x‖ ∧ ‖u x‖ < T :=
  Iff.rfl

@[simp]
lemma mem_largeLevelSet {T : ℝ} {x : EuclideanSpace ℝ (Fin N)} :
    x ∈ largeLevelSet u T ↔ T ≤ ‖u x‖ :=
  Iff.rfl

lemma measurableSet_smallLevelSet (hu : Measurable u) (δ : ℝ) :
    MeasurableSet (smallLevelSet u δ) :=
  measurableSet_le (hu.norm) measurable_const

lemma measurableSet_midLevelSet (hu : Measurable u) (δ T : ℝ) :
    MeasurableSet (midLevelSet u δ T) :=
  (measurableSet_lt measurable_const hu.norm).inter (measurableSet_lt hu.norm measurable_const)

lemma measurableSet_largeLevelSet (hu : Measurable u) (T : ℝ) :
    MeasurableSet (largeLevelSet u T) :=
  measurableSet_le measurable_const (hu.norm)

lemma disjoint_smallLevelSet_midLevelSet (δ T : ℝ) :
    Disjoint (smallLevelSet u δ) (midLevelSet u δ T) := by
  rw [Set.disjoint_left]
  intro x hxA hxB
  exact not_lt_of_ge hxA hxB.1

lemma disjoint_smallLevelSet_largeLevelSet {δ T : ℝ} (hδT : δ < T) :
    Disjoint (smallLevelSet u δ) (largeLevelSet u T) := by
  rw [Set.disjoint_left]
  intro x hxA hxC
  linarith [show ‖u x‖ ≤ δ from hxA, show T ≤ ‖u x‖ from hxC]

lemma disjoint_midLevelSet_largeLevelSet (δ T : ℝ) :
    Disjoint (midLevelSet u δ T) (largeLevelSet u T) := by
  rw [Set.disjoint_left]
  intro x hxB hxC
  exact not_lt_of_ge hxC hxB.2

lemma smallLevelSet_union_midLevelSet_union_largeLevelSet (δ T : ℝ) :
    smallLevelSet u δ ∪ midLevelSet u δ T ∪ largeLevelSet u T = univ := by
  ext x
  simp only [mem_union, mem_smallLevelSet, mem_midLevelSet, mem_largeLevelSet, mem_univ, iff_true]
  by_cases h1 : ‖u x‖ ≤ δ
  · exact Or.inl (Or.inl h1)
  · push Not at h1
    by_cases h2 : ‖u x‖ < T
    · exact Or.inl (Or.inr ⟨h1, h2⟩)
    · push Not at h2
      exact Or.inr h2

/-- Decomposition of `\int_{ℝ^N} f` into integrals over `A_k`, `B_k`, and `C_k`
(`GenVerLioLe.tex`, line 284). -/
lemma integral_eq_add_midLevelSet_add_largeLevelSet
    {f : EuclideanSpace ℝ (Fin N) → ℝ} (hu : Measurable u) (hf : Integrable f)
    {δ T : ℝ} (hδT : δ < T) :
    ∫ x, f x =
      (∫ x in smallLevelSet u δ, f x) +
        (∫ x in midLevelSet u δ T, f x) +
        (∫ x in largeLevelSet u T, f x) := by
  have hA : MeasurableSet (smallLevelSet u δ) := measurableSet_smallLevelSet hu δ
  have hB : MeasurableSet (midLevelSet u δ T) := measurableSet_midLevelSet hu δ T
  have hC : MeasurableSet (largeLevelSet u T) := measurableSet_largeLevelSet hu T
  have hAB : Disjoint (smallLevelSet u δ) (midLevelSet u δ T) :=
    disjoint_smallLevelSet_midLevelSet δ T
  have hABC : Disjoint (smallLevelSet u δ ∪ midLevelSet u δ T) (largeLevelSet u T) :=
    disjoint_union_left.mpr
      ⟨disjoint_smallLevelSet_largeLevelSet hδT, disjoint_midLevelSet_largeLevelSet δ T⟩
  have huniv : smallLevelSet u δ ∪ midLevelSet u δ T ∪ largeLevelSet u T = univ :=
    smallLevelSet_union_midLevelSet_union_largeLevelSet δ T
  rw [← setIntegral_univ, ← huniv,
    setIntegral_union hABC hC (hf.integrableOn) (hf.integrableOn),
    setIntegral_union hAB hB (hf.integrableOn) (hf.integrableOn)]

/-- Continuous functions with `\Phi_1` vanishing only at `0` satisfy `HasAnnulusBounds` by
compactness of closed annuli in `ℝ^n`. -/
lemma hasAnnulusBounds_of_continuous (hΦ₁_cont : Continuous Φ₁) (hΨ_cont : Continuous Ψ)
    (hΦ₁_zero : IsVanishingOnlyAtZero Φ₁) (hΨ_nonneg : ∀ v, 0 ≤ Ψ v) :
    HasAnnulusBounds Φ₁ Ψ := by
  intro δ T hδ hδT
  let K : Set (EuclideanSpace ℝ (Fin n)) := {v | δ ≤ ‖v‖ ∧ ‖v‖ ≤ T}
  have hK_closed : IsClosed K :=
    (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  have hK_sub : K ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) T := by
    intro v hv
    simpa [Metric.mem_closedBall, dist_zero_right] using hv.2
  have hK_compact : IsCompact K := (isCompact_closedBall 0 T).of_isClosed_subset hK_closed hK_sub
  by_cases hn : n = 0
  · subst hn
    have hno : ∀ v : EuclideanSpace ℝ (Fin 0), ¬ (δ ≤ ‖v‖) := by
      intro v hv
      have hv0 : ‖v‖ = 0 := by simp [Subsingleton.elim v 0]
      linarith
    exact ⟨⟨1, zero_lt_one, fun v hv _ ↦ absurd hv (hno v)⟩,
      ⟨0, le_rfl, fun v hv _ ↦ absurd hv (hno v)⟩⟩
  · have : NeZero n := ⟨hn⟩
    let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero hn⟩ 1
    have he₀ : ‖e₀‖ = 1 := by simp [e₀]
    have hK_nonempty : K.Nonempty := by
      refine ⟨δ • e₀, ?_, ?_⟩
      · simp [norm_smul, Real.norm_of_nonneg hδ.le, he₀]
      · simp [norm_smul, Real.norm_of_nonneg hδ.le, he₀, hδT]
    refine ⟨?_, ?_⟩
    · obtain ⟨v₀, hv₀K, hv₀_min⟩ := hK_compact.exists_isMinOn hK_nonempty hΦ₁_cont.continuousOn
      have hv₀_ne : v₀ ≠ 0 := by
        intro h0
        have : δ ≤ (0 : ℝ) := by simpa [h0] using hv₀K.1
        linarith
      exact ⟨Φ₁ v₀, hΦ₁_zero.pos_of_ne_zero hv₀_ne, fun v hv1 hv2 ↦ hv₀_min ⟨hv1, hv2⟩⟩
    · obtain ⟨v₁, hv₁K, hv₁_max⟩ := hK_compact.exists_isMaxOn hK_nonempty hΨ_cont.continuousOn
      exact ⟨Ψ v₁, hΨ_nonneg v₁, fun v hv1 hv2 ↦ hv₁_max ⟨hv1, hv2⟩⟩

end BasicAPI

end Papers.arxiv_2301_04389
