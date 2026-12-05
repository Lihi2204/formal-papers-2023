module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seung-Hyun Nam, Hyun-Young Park, Si-Hyeon
   Lee, "Achieving the Exactly Optimal Privacy-Utility Trade-Off with Low Communication Cost via
   Shared Randomness", arXiv:2307.03962, https://arxiv.org/abs/2307.03962. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.DifferentialPrivacy.Defs
public import PaperLib.InformationTheory.Entropy.SourceCoding

import PaperLib.InformationTheory.DifferentialPrivacy.Basic

/-!
# System Model, Privacy-Utility Trade-Off, and Shared Randomness

This module formalizes the system model for discrete distribution estimation under local
differential privacy (LDP) with and without shared randomness, worst-case $\ell_2^2$ estimation
loss, unbiasedness, and equivalence transport across finite output types.

## Main declarations

- `Papers.arxiv_2307_03962.activeOutputs`: active output set $\mathcal{Y}_u$ for a shared
  mechanism $Q$.
- `Papers.arxiv_2307_03962.IsSharedMechanism`, `Papers.arxiv_2307_03962.IsSharedLDP`,
  `Papers.arxiv_2307_03962.IsNoSharedMechanism`, `Papers.arxiv_2307_03962.IsNoSharedLDP`:
  privacy mechanisms and $\varepsilon$-LDP predicates with and without shared randomness, and
  bridges to `InformationTheory.IsDiscreteMarkovKernel` and `InformationTheory.IsPureDP`.
- `Papers.arxiv_2307_03962.singleClientWeight`, `Papers.arxiv_2307_03962.sampleWeight`,
  `Papers.arxiv_2307_03962.noSharedSampleWeight`: single-client and $n$-client product
  observation laws and bridge to `InformationTheory.sampleMeasure`.
- `Papers.arxiv_2307_03962.schemeExpectedSqError`, `Papers.arxiv_2307_03962.schemeLoss`,
  `Papers.arxiv_2307_03962.noSharedExpectedSqError`,
  `Papers.arxiv_2307_03962.noSharedSchemeLoss`, `Papers.arxiv_2307_03962.IsUnbiasedShared`,
  `Papers.arxiv_2307_03962.IsUnbiasedNoShared`: $\ell_2^2$ risk on
  `EuclideanSpace ℝ (Fin v)`, worst-case loss $L_n$, and unbiasedness.
- `Papers.arxiv_2307_03962.exists_typeZero_equiv_schemeLoss`,
  `Papers.arxiv_2307_03962.exists_typeZero_equiv_noSharedSchemeLoss`: finite-type equivalence
  invariance for universe-polymorphic reduction to `Type`.

## Source correspondence

From `model.tex`:

- Equations `(2)`–`(3)`: `Papers.arxiv_2307_03962.activeOutputs`,
  `Papers.arxiv_2307_03962.IsSharedMechanism`, `Papers.arxiv_2307_03962.IsNoSharedMechanism`.
- Local differential privacy (`model.tex:36-47`): `Papers.arxiv_2307_03962.IsSharedLDP`,
  `Papers.arxiv_2307_03962.IsNoSharedLDP`, `Papers.arxiv_2307_03962.isSharedLDP_iff_isPureDP`,
  `Papers.arxiv_2307_03962.isSharedLDP_iff_pointwise`,
  `Papers.arxiv_2307_03962.isNoSharedLDP_iff_isPureDP`,
  `Papers.arxiv_2307_03962.isNoSharedLDP_iff_pointwise`,
  `Papers.arxiv_2307_03962.isNoSharedLDP_iff_unit`.
- Estimation loss and unbiasedness (`model.tex:50-53`):
  `Papers.arxiv_2307_03962.schemeExpectedSqError`, `Papers.arxiv_2307_03962.schemeLoss`,
  `Papers.arxiv_2307_03962.noSharedExpectedSqError`,
  `Papers.arxiv_2307_03962.noSharedSchemeLoss`,
  `Papers.arxiv_2307_03962.IsUnbiasedShared`, `Papers.arxiv_2307_03962.IsUnbiasedNoShared`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2307_03962

open InformationTheory MeasureTheory ProbabilityTheory

section MechanismsAndLDP

variable {U X Y Z : Type*}

/-- The active output set $\mathcal{Y}_u = \{y \in \mathcal{Y} \mid \exists x \in \mathcal{X},\,
Q(y \mid u, x) > 0\}$ of a conditional distribution $Q : U \to X \to Y \to \mathbb{R}$ at $u$. -/
noncomputable def activeOutputs [Fintype Y] (Q : U → X → Y → ℝ) (u : U) : Finset Y := by
  classical exact Finset.univ.filter fun y ↦ ∃ x : X, 0 < Q u x y
lemma activeOutputs_def [Fintype Y] (Q : U → X → Y → ℝ) (u : U) :
    activeOutputs Q u = by classical exact Finset.univ.filter fun y ↦ ∃ x : X, 0 < Q u x y :=
  by rfl
@[simp, grind =]
lemma mem_activeOutputs_iff [Fintype Y] {Q : U → X → Y → ℝ} {u : U} {y : Y} :
    y ∈ activeOutputs Q u ↔ ∃ x : X, 0 < Q u x y := by
  classical simp [activeOutputs_def]
lemma activeOutputs_nonempty [Nonempty X] [Fintype Y] {Q : U → X → Y → ℝ} {u : U}
    (hQ : ∀ x : X, IsProbDist (Q u x)) : (activeOutputs Q u).Nonempty := by
  obtain ⟨x₀⟩ := ‹Nonempty X›; obtain ⟨y, hy⟩ := (hQ x₀).exists_pos
  exact ⟨y, mem_activeOutputs_iff.mpr ⟨x₀, hy⟩⟩
lemma eq_zero_of_notMem_activeOutputs [Fintype Y] {Q : U → X → Y → ℝ} {u : U} {y : Y}
    (hnonneg : ∀ x : X, 0 ≤ Q u x y) (hy : y ∉ activeOutputs Q u) (x : X) : Q u x y = 0 :=
  le_antisymm (by by_contra! hpos; exact hy (mem_activeOutputs_iff.mpr ⟨x, hpos⟩)) (hnonneg x)
lemma activeOutputs_eq_univ_of_forall_exists_pos [Fintype Y] {Q : U → X → Y → ℝ} {u : U}
    (hpos : ∀ y : Y, ∃ x : X, 0 < Q u x y) : activeOutputs Q u = Finset.univ := by
  ext y; simp [hpos y]
lemma card_activeOutputs_comp_equiv {Y₁ Y₂ : Type*} [Fintype Y₁] [Fintype Y₂]
    (Q : U → X → Y₁ → ℝ) (eY : Y₂ ≃ Y₁) (u : U) :
    (activeOutputs (fun u' x y ↦ Q u' x (eY y)) u).card = (activeOutputs Q u).card := by
  classical
  exact Finset.card_bij (fun y _ ↦ eY y) (fun y hy ↦ by simpa using hy)
    (fun _ _ _ _ h ↦ eY.injective h) (fun y hy ↦ ⟨eY.symm y, by simpa using hy, by simp⟩)

/-- A pair $(P_U, Q)$ is a privacy mechanism with shared randomness if $P_U$ is a strictly positive
probability distribution on $U$, each $Q(u, x, \cdot)$ is a probability distribution on $Y$, and
every $y \in Y$ has positive mass for some $(u, x)$. -/
def IsSharedMechanism [Fintype U] [Fintype Y] (P_U : U → ℝ) (Q : U → X → Y → ℝ) : Prop :=
  IsProbDist P_U ∧ (∀ u, 0 < P_U u) ∧ (∀ u x, IsProbDist (Q u x)) ∧ (∀ y, ∃ u x, 0 < Q u x y)
lemma isSharedMechanism_def [Fintype U] [Fintype Y] (P_U : U → ℝ) (Q : U → X → Y → ℝ) :
    IsSharedMechanism P_U Q =
      (IsProbDist P_U ∧ (∀ u, 0 < P_U u) ∧ (∀ u x, IsProbDist (Q u x)) ∧
        (∀ y, ∃ u x, 0 < Q u x y)) := by rfl
@[simp, grind =]
lemma isSharedMechanism_iff [Fintype U] [Fintype Y] {P_U : U → ℝ} {Q : U → X → Y → ℝ} :
    IsSharedMechanism P_U Q ↔
      IsProbDist P_U ∧ (∀ u, 0 < P_U u) ∧ (∀ u x, IsProbDist (Q u x)) ∧
        (∀ y, ∃ u x, 0 < Q u x y) := by exact Iff.rfl
lemma isSharedMechanism_iff_isDiscreteMarkovKernel [Fintype U] [Fintype Y]
    {P_U : U → ℝ} {Q : U → X → Y → ℝ} :
    IsSharedMechanism P_U Q ↔
      IsProbDist P_U ∧ (∀ u, 0 < P_U u) ∧ (∀ u, IsDiscreteMarkovKernel (Q u)) ∧
        (∀ y, ∃ u x, 0 < Q u x y) := by simp [isDiscreteMarkovKernel_iff]

lemma IsSharedMechanism.isProbDist_U [Fintype U] [Fintype Y] {P_U : U → ℝ}
    {Q : U → X → Y → ℝ} (h : IsSharedMechanism P_U Q) : IsProbDist P_U := h.1
lemma IsSharedMechanism.pos_U [Fintype U] [Fintype Y] {P_U : U → ℝ}
    {Q : U → X → Y → ℝ} (h : IsSharedMechanism P_U Q) (u : U) : 0 < P_U u := h.2.1 u
lemma IsSharedMechanism.isProbDist_Q [Fintype U] [Fintype Y] {P_U : U → ℝ}
    {Q : U → X → Y → ℝ} (h : IsSharedMechanism P_U Q) (u : U) (x : X) :
    IsProbDist (Q u x) := h.2.2.1 u x
lemma IsSharedMechanism.isDiscreteMarkovKernel [Fintype U] [Fintype Y] {P_U : U → ℝ}
    {Q : U → X → Y → ℝ} (h : IsSharedMechanism P_U Q) (u : U) :
    IsDiscreteMarkovKernel (Q u) := h.isProbDist_Q u
lemma IsSharedMechanism.exists_pos_Q [Fintype U] [Fintype Y] {P_U : U → ℝ}
    {Q : U → X → Y → ℝ} (h : IsSharedMechanism P_U Q) (y : Y) : ∃ u x, 0 < Q u x y := h.2.2.2 y
lemma IsSharedMechanism.nonempty_U [Fintype U] [Fintype Y] {P_U : U → ℝ}
    {Q : U → X → Y → ℝ} (h : IsSharedMechanism P_U Q) : Nonempty U := h.isProbDist_U.nonempty
lemma IsSharedMechanism.nonempty_Y [Nonempty X] [Fintype U] [Fintype Y] {P_U : U → ℝ}
    {Q : U → X → Y → ℝ} (h : IsSharedMechanism P_U Q) : Nonempty Y := by
  obtain ⟨u₀⟩ := h.nonempty_U; obtain ⟨x₀⟩ := ‹Nonempty X›; exact (h.isProbDist_Q u₀ x₀).nonempty

lemma IsSharedMechanism.comp_equiv {U₁ U₂ Y₁ Y₂ : Type*} [Fintype U₁] [Fintype U₂]
    [Fintype Y₁] [Fintype Y₂] {P_U : U₁ → ℝ} {Q : U₁ → X → Y₁ → ℝ}
    (h : IsSharedMechanism P_U Q) (eU : U₂ ≃ U₁) (eY : Y₂ ≃ Y₁) :
    IsSharedMechanism (P_U ∘ eU) (fun u x y ↦ Q (eU u) x (eY y)) := by
  refine ⟨h.isProbDist_U.comp_equiv eU, fun u ↦ h.pos_U (eU u),
    fun u x ↦ (h.isProbDist_Q (eU u) x).comp_equiv eY, fun y ↦ ?_⟩
  obtain ⟨u₀, x₀, hpos⟩ := h.exists_pos_Q (eY y)
  exact ⟨eU.symm u₀, x₀, by simpa using hpos⟩

/-- A shared-randomness mechanism $(P_U, Q)$ satisfies $\varepsilon$-LDP (`IsSharedLDP P_U Q ε`)
if $\varepsilon > 0$, `IsSharedMechanism P_U Q` holds, and for all $u \in U$,
$A \subseteq \mathcal{Y}_u$, and $x, x' \in X$,
$\sum_{y \in A} Q(y \mid u, x) \le e^\varepsilon \sum_{y \in A} Q(y \mid u, x')$. -/
def IsSharedLDP [Fintype U] [Fintype Y] (P_U : U → ℝ) (Q : U → X → Y → ℝ) (ε : ℝ) : Prop :=
  0 < ε ∧ IsSharedMechanism P_U Q ∧
    ∀ u : U, ∀ A : Finset Y, A ⊆ activeOutputs Q u → ∀ x x' : X,
      ∑ y ∈ A, Q u x y ≤ Real.exp ε * ∑ y ∈ A, Q u x' y
lemma isSharedLDP_def [Fintype U] [Fintype Y] (P_U : U → ℝ) (Q : U → X → Y → ℝ) (ε : ℝ) :
    IsSharedLDP P_U Q ε =
      (0 < ε ∧ IsSharedMechanism P_U Q ∧
        ∀ u : U, ∀ A : Finset Y, A ⊆ activeOutputs Q u → ∀ x x' : X,
          ∑ y ∈ A, Q u x y ≤ Real.exp ε * ∑ y ∈ A, Q u x' y) := by rfl
@[simp, grind =]
lemma isSharedLDP_iff [Fintype U] [Fintype Y] {P_U : U → ℝ} {Q : U → X → Y → ℝ} {ε : ℝ} :
    IsSharedLDP P_U Q ε ↔
      0 < ε ∧ IsSharedMechanism P_U Q ∧
        ∀ u : U, ∀ A : Finset Y, A ⊆ activeOutputs Q u → ∀ x x' : X,
          ∑ y ∈ A, Q u x y ≤ Real.exp ε * ∑ y ∈ A, Q u x' y := by exact Iff.rfl
lemma IsSharedLDP.pos_eps [Fintype U] [Fintype Y] {P_U : U → ℝ} {Q : U → X → Y → ℝ}
    {ε : ℝ} (h : IsSharedLDP P_U Q ε) : 0 < ε := h.1
lemma IsSharedLDP.isSharedMechanism [Fintype U] [Fintype Y] {P_U : U → ℝ} {Q : U → X → Y → ℝ}
    {ε : ℝ} (h : IsSharedLDP P_U Q ε) : IsSharedMechanism P_U Q := h.2.1
lemma IsSharedLDP.isProbDist_U [Fintype U] [Fintype Y] {P_U : U → ℝ} {Q : U → X → Y → ℝ}
    {ε : ℝ} (h : IsSharedLDP P_U Q ε) : IsProbDist P_U := h.isSharedMechanism.isProbDist_U
lemma IsSharedLDP.pos_U [Fintype U] [Fintype Y] {P_U : U → ℝ} {Q : U → X → Y → ℝ}
    {ε : ℝ} (h : IsSharedLDP P_U Q ε) (u : U) : 0 < P_U u := h.isSharedMechanism.pos_U u
lemma IsSharedLDP.isProbDist_Q [Fintype U] [Fintype Y] {P_U : U → ℝ} {Q : U → X → Y → ℝ}
    {ε : ℝ} (h : IsSharedLDP P_U Q ε) (u : U) (x : X) :
    IsProbDist (Q u x) := h.isSharedMechanism.isProbDist_Q u x
lemma IsSharedLDP.isDiscreteMarkovKernel [Fintype U] [Fintype Y] {P_U : U → ℝ}
    {Q : U → X → Y → ℝ} {ε : ℝ} (h : IsSharedLDP P_U Q ε) (u : U) :
    IsDiscreteMarkovKernel (Q u) := h.isSharedMechanism.isDiscreteMarkovKernel u
lemma IsSharedLDP.exists_pos_Q [Fintype U] [Fintype Y] {P_U : U → ℝ} {Q : U → X → Y → ℝ}
    {ε : ℝ} (h : IsSharedLDP P_U Q ε) (y : Y) : ∃ u x, 0 < Q u x y :=
  h.isSharedMechanism.exists_pos_Q y
lemma IsSharedLDP.sum_le [Fintype U] [Fintype Y] {P_U : U → ℝ} {Q : U → X → Y → ℝ}
    {ε : ℝ} (h : IsSharedLDP P_U Q ε) (u : U) {A : Finset Y} (hA : A ⊆ activeOutputs Q u)
    (x x' : X) : ∑ y ∈ A, Q u x y ≤ Real.exp ε * ∑ y ∈ A, Q u x' y := h.2.2 u A hA x x'

/-- Characterization of `InformationTheory.IsSharedLDP` via `IsDiscreteMarkovKernel` and
`IsPureDP` on every realization $u \in U$. -/
lemma isSharedLDP_iff_isPureDP [Fintype U] [Fintype Y] {P_U : U → ℝ} {Q : U → X → Y → ℝ}
    {ε : ℝ} :
    IsSharedLDP P_U Q ε ↔
      0 < ε ∧ IsProbDist P_U ∧ (∀ u, 0 < P_U u) ∧
        (∀ u, IsDiscreteMarkovKernel (Q u)) ∧ (∀ y, ∃ u x, 0 < Q u x y) ∧
        (∀ u, IsPureDP (fun _ _ : X ↦ True) (Q u) ε) := by
  classical
  constructor
  · intro h
    refine ⟨h.pos_eps, h.isProbDist_U, h.pos_U, h.isDiscreteMarkovKernel,
      h.exists_pos_Q, fun u ↦ ?_⟩
    rw [isPureDP_iff, isApproxDP_iff]
    intro x x' _ A
    have hsum : ∀ x₀ : X, ∑ y ∈ A, Q u x₀ y = ∑ y ∈ A ∩ activeOutputs Q u, Q u x₀ y := fun x₀ ↦
      (Finset.sum_subset Finset.inter_subset_left fun y hyA hyNot ↦
        eq_zero_of_notMem_activeOutputs (fun x₁ ↦ (h.isProbDist_Q u x₁).nonneg y)
          (fun hact ↦ hyNot (Finset.mem_inter.mpr ⟨hyA, hact⟩)) x₀).symm
    rw [hsum x, hsum x', add_zero]
    exact h.sum_le u Finset.inter_subset_right x x'
  · rintro ⟨hε, hPU, hPUpos, hK, hposQ, hDP⟩
    refine ⟨hε, isSharedMechanism_iff_isDiscreteMarkovKernel.mpr ⟨hPU, hPUpos, hK, hposQ⟩,
      fun u A _ x x' ↦ ?_⟩
    have hA := (isApproxDP_iff.mp (isPureDP_iff.mp (hDP u))) (x := x) (x' := x') trivial A
    linarith

lemma isSharedLDP_iff_pointwise [Fintype U] [Fintype Y] {P_U : U → ℝ} {Q : U → X → Y → ℝ}
    {ε : ℝ} :
    IsSharedLDP P_U Q ε ↔
      0 < ε ∧ IsSharedMechanism P_U Q ∧ ∀ u x x' y, Q u x y ≤ Real.exp ε * Q u x' y := by
  rw [isSharedLDP_iff_isPureDP, isSharedMechanism_iff_isDiscreteMarkovKernel]
  simp_rw [isPureDP_iff_pointwise]
  exact ⟨fun ⟨hε, h1, h2, h3, h4, h5⟩ ↦ ⟨hε, ⟨h1, h2, h3, h4⟩, fun u x x' y ↦ h5 u trivial y⟩,
    fun ⟨hε, ⟨h1, h2, h3, h4⟩, h5⟩ ↦ ⟨hε, h1, h2, h3, h4, fun u x x' _ y ↦ h5 u x x' y⟩⟩

lemma IsSharedLDP.isPureDP [Fintype U] [Fintype Y] {P_U : U → ℝ} {Q : U → X → Y → ℝ}
    {ε : ℝ} (h : IsSharedLDP P_U Q ε) (u : U) : IsPureDP (fun _ _ : X ↦ True) (Q u) ε :=
  (isSharedLDP_iff_isPureDP.mp h).2.2.2.2.2 u
lemma IsSharedLDP.pointwise [Fintype U] [Fintype Y] {P_U : U → ℝ} {Q : U → X → Y → ℝ}
    {ε : ℝ} (h : IsSharedLDP P_U Q ε) (u : U) (x x' : X) (y : Y) :
    Q u x y ≤ Real.exp ε * Q u x' y := (isSharedLDP_iff_pointwise.mp h).2.2 u x x' y
lemma IsSharedLDP.mono [Fintype U] [Fintype Y] {P_U : U → ℝ} {Q : U → X → Y → ℝ}
    {ε₁ ε₂ : ℝ} (h : IsSharedLDP P_U Q ε₁) (hε : ε₁ ≤ ε₂) : IsSharedLDP P_U Q ε₂ :=
  isSharedLDP_iff_pointwise.mpr ⟨lt_of_lt_of_le h.pos_eps hε, h.isSharedMechanism, fun u x x' y ↦
    (h.pointwise u x x' y).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hε)
      ((h.isProbDist_Q u x').nonneg y))⟩
lemma IsSharedLDP.comp_equiv {U₁ U₂ Y₁ Y₂ : Type*} [Fintype U₁] [Fintype U₂]
    [Fintype Y₁] [Fintype Y₂] {P_U : U₁ → ℝ} {Q : U₁ → X → Y₁ → ℝ} {ε : ℝ}
    (h : IsSharedLDP P_U Q ε) (eU : U₂ ≃ U₁) (eY : Y₂ ≃ Y₁) :
    IsSharedLDP (P_U ∘ eU) (fun u x y ↦ Q (eU u) x (eY y)) ε :=
  isSharedLDP_iff_pointwise.mpr ⟨h.pos_eps, h.isSharedMechanism.comp_equiv eU eY,
    fun u x x' y ↦ h.pointwise (eU u) x x' (eY y)⟩

/-- A mechanism without shared randomness $\tilde{Q} : X \to Z \to \mathbb{R}$ satisfies
`IsNoSharedMechanism tildeQ` if each $\tilde{Q}(x, \cdot)$ is a probability distribution on $Z$
and every output $z \in Z$ is active (has $\tilde{Q}(x, z) > 0$ for some $x \in X$). -/
def IsNoSharedMechanism [Fintype Z] (tildeQ : X → Z → ℝ) : Prop :=
  (∀ x, IsProbDist (tildeQ x)) ∧ (∀ z, ∃ x, 0 < tildeQ x z)
lemma isNoSharedMechanism_def [Fintype Z] (tildeQ : X → Z → ℝ) :
    IsNoSharedMechanism tildeQ =
      ((∀ x, IsProbDist (tildeQ x)) ∧ (∀ z, ∃ x, 0 < tildeQ x z)) := by rfl
@[simp, grind =]
lemma isNoSharedMechanism_iff [Fintype Z] {tildeQ : X → Z → ℝ} :
    IsNoSharedMechanism tildeQ ↔ (∀ x, IsProbDist (tildeQ x)) ∧ (∀ z, ∃ x, 0 < tildeQ x z) :=
  by exact Iff.rfl
lemma isNoSharedMechanism_iff_isDiscreteMarkovKernel [Fintype Z] {tildeQ : X → Z → ℝ} :
    IsNoSharedMechanism tildeQ ↔ IsDiscreteMarkovKernel tildeQ ∧ (∀ z, ∃ x, 0 < tildeQ x z) := by
  simp [isDiscreteMarkovKernel_iff]
lemma isNoSharedMechanism_iff_unit [Fintype Z] {tildeQ : X → Z → ℝ} :
    IsNoSharedMechanism tildeQ ↔ IsSharedMechanism (fun _ : Unit ↦ (1 : ℝ)) (fun _ ↦ tildeQ) := by
  simp

lemma IsNoSharedMechanism.isProbDist [Fintype Z] {tildeQ : X → Z → ℝ}
    (h : IsNoSharedMechanism tildeQ) (x : X) : IsProbDist (tildeQ x) := h.1 x
lemma IsNoSharedMechanism.isDiscreteMarkovKernel [Fintype Z] {tildeQ : X → Z → ℝ}
    (h : IsNoSharedMechanism tildeQ) : IsDiscreteMarkovKernel tildeQ := h.isProbDist
lemma IsNoSharedMechanism.exists_pos [Fintype Z] {tildeQ : X → Z → ℝ}
    (h : IsNoSharedMechanism tildeQ) (z : Z) : ∃ x, 0 < tildeQ x z := h.2 z
lemma IsNoSharedMechanism.nonempty [Nonempty X] [Fintype Z] {tildeQ : X → Z → ℝ}
    (h : IsNoSharedMechanism tildeQ) : Nonempty Z := by
  obtain ⟨x₀⟩ := ‹Nonempty X›; exact (h.isProbDist x₀).nonempty
lemma IsNoSharedMechanism.comp_equiv {Z₁ Z₂ : Type*} [Fintype Z₁] [Fintype Z₂]
    {tildeQ : X → Z₁ → ℝ} (h : IsNoSharedMechanism tildeQ) (eZ : Z₂ ≃ Z₁) :
    IsNoSharedMechanism (fun x z ↦ tildeQ x (eZ z)) :=
  ⟨fun x ↦ (h.isProbDist x).comp_equiv eZ, fun z ↦ h.exists_pos (eZ z)⟩

/-- A mechanism without shared randomness $\tilde{Q} : X \to Z \to \mathbb{R}$ satisfies
$\varepsilon$-LDP (`IsNoSharedLDP tildeQ ε`) if $\varepsilon > 0$, `IsNoSharedMechanism tildeQ`
holds, and $\sum_{z \in A} \tilde{Q}(x, z) \le e^\varepsilon \sum_{z \in A} \tilde{Q}(x', z)$
for all $A \subseteq Z$ and $x, x' \in X$. -/
def IsNoSharedLDP [Fintype Z] (tildeQ : X → Z → ℝ) (ε : ℝ) : Prop :=
  0 < ε ∧ IsNoSharedMechanism tildeQ ∧
    ∀ A : Finset Z, ∀ x x' : X, ∑ z ∈ A, tildeQ x z ≤ Real.exp ε * ∑ z ∈ A, tildeQ x' z

lemma isNoSharedLDP_def [Fintype Z] (tildeQ : X → Z → ℝ) (ε : ℝ) :
    IsNoSharedLDP tildeQ ε =
      (0 < ε ∧ IsNoSharedMechanism tildeQ ∧
        ∀ A : Finset Z, ∀ x x' : X, ∑ z ∈ A, tildeQ x z ≤ Real.exp ε * ∑ z ∈ A, tildeQ x' z) :=
  by rfl

@[simp, grind =]
lemma isNoSharedLDP_iff [Fintype Z] {tildeQ : X → Z → ℝ} {ε : ℝ} :
    IsNoSharedLDP tildeQ ε ↔
      0 < ε ∧ IsNoSharedMechanism tildeQ ∧
        ∀ A : Finset Z, ∀ x x' : X, ∑ z ∈ A, tildeQ x z ≤ Real.exp ε * ∑ z ∈ A, tildeQ x' z :=
  by exact Iff.rfl

lemma IsNoSharedLDP.pos_eps [Fintype Z] {tildeQ : X → Z → ℝ} {ε : ℝ}
    (h : IsNoSharedLDP tildeQ ε) : 0 < ε := h.1
lemma IsNoSharedLDP.isNoSharedMechanism [Fintype Z] {tildeQ : X → Z → ℝ} {ε : ℝ}
    (h : IsNoSharedLDP tildeQ ε) : IsNoSharedMechanism tildeQ := h.2.1
lemma IsNoSharedLDP.isProbDist [Fintype Z] {tildeQ : X → Z → ℝ} {ε : ℝ}
    (h : IsNoSharedLDP tildeQ ε) (x : X) : IsProbDist (tildeQ x) :=
  h.isNoSharedMechanism.isProbDist x
lemma IsNoSharedLDP.isDiscreteMarkovKernel [Fintype Z] {tildeQ : X → Z → ℝ} {ε : ℝ}
    (h : IsNoSharedLDP tildeQ ε) : IsDiscreteMarkovKernel tildeQ :=
  h.isNoSharedMechanism.isDiscreteMarkovKernel
lemma IsNoSharedLDP.exists_pos [Fintype Z] {tildeQ : X → Z → ℝ} {ε : ℝ}
    (h : IsNoSharedLDP tildeQ ε) (z : Z) : ∃ x, 0 < tildeQ x z := h.isNoSharedMechanism.exists_pos z
lemma IsNoSharedLDP.sum_le [Fintype Z] {tildeQ : X → Z → ℝ} {ε : ℝ}
    (h : IsNoSharedLDP tildeQ ε) (A : Finset Z) (x x' : X) :
    ∑ z ∈ A, tildeQ x z ≤ Real.exp ε * ∑ z ∈ A, tildeQ x' z := h.2.2 A x x'

/-- Equivalence between `IsNoSharedLDP tildeQ ε` and `IsSharedLDP` with `U = Unit`. -/
lemma isNoSharedLDP_iff_unit [Fintype Z] {tildeQ : X → Z → ℝ} {ε : ℝ} :
    IsNoSharedLDP tildeQ ε ↔ IsSharedLDP (fun _ : Unit ↦ (1 : ℝ)) (fun _ ↦ tildeQ) ε := by
  constructor
  · intro h
    exact ⟨h.pos_eps, isNoSharedMechanism_iff_unit.mp h.isNoSharedMechanism,
      fun _ A _ x x' ↦ h.sum_le A x x'⟩
  · intro h
    have hm : IsNoSharedMechanism tildeQ := isNoSharedMechanism_iff_unit.mpr h.isSharedMechanism
    refine ⟨h.pos_eps, hm, fun A x x' ↦ ?_⟩
    have huniv :=
      activeOutputs_eq_univ_of_forall_exists_pos (Q := fun (_ : Unit) ↦ tildeQ) (u := ())
        hm.exists_pos
    exact h.sum_le () (huniv ▸ Finset.subset_univ A) x x'

lemma isNoSharedLDP_iff_isPureDP [Fintype Z] {tildeQ : X → Z → ℝ} {ε : ℝ} :
    IsNoSharedLDP tildeQ ε ↔
      0 < ε ∧ IsDiscreteMarkovKernel tildeQ ∧ (∀ z, ∃ x, 0 < tildeQ x z) ∧
        IsPureDP (fun _ _ : X ↦ True) tildeQ ε := by
  rw [isNoSharedLDP_iff_unit, isSharedLDP_iff_isPureDP]
  simp

lemma isNoSharedLDP_iff_pointwise [Fintype Z] {tildeQ : X → Z → ℝ} {ε : ℝ} :
    IsNoSharedLDP tildeQ ε ↔
      0 < ε ∧ IsNoSharedMechanism tildeQ ∧ ∀ x x' z, tildeQ x z ≤ Real.exp ε * tildeQ x' z := by
  rw [isNoSharedLDP_iff_unit, isSharedLDP_iff_pointwise, ← isNoSharedMechanism_iff_unit]
  simp

lemma IsNoSharedLDP.isPureDP [Fintype Z] {tildeQ : X → Z → ℝ} {ε : ℝ}
    (h : IsNoSharedLDP tildeQ ε) : IsPureDP (fun _ _ : X ↦ True) tildeQ ε :=
  (isNoSharedLDP_iff_isPureDP.mp h).2.2.2

lemma IsNoSharedLDP.pointwise [Fintype Z] {tildeQ : X → Z → ℝ} {ε : ℝ}
    (h : IsNoSharedLDP tildeQ ε) (x x' : X) (z : Z) : tildeQ x z ≤ Real.exp ε * tildeQ x' z :=
  (isNoSharedLDP_iff_pointwise.mp h).2.2 x x' z

lemma IsNoSharedLDP.mono [Fintype Z] {tildeQ : X → Z → ℝ} {ε₁ ε₂ : ℝ}
    (h : IsNoSharedLDP tildeQ ε₁) (hε : ε₁ ≤ ε₂) : IsNoSharedLDP tildeQ ε₂ :=
  isNoSharedLDP_iff_unit.mpr ((isNoSharedLDP_iff_unit.mp h).mono hε)

lemma IsNoSharedLDP.comp_equiv {Z₁ Z₂ : Type*} [Fintype Z₁] [Fintype Z₂]
    {tildeQ : X → Z₁ → ℝ} {ε : ℝ} (h : IsNoSharedLDP tildeQ ε) (eZ : Z₂ ≃ Z₁) :
    IsNoSharedLDP (fun x z ↦ tildeQ x (eZ z)) ε :=
  isNoSharedLDP_iff_pointwise.mpr ⟨h.pos_eps, h.isNoSharedMechanism.comp_equiv eZ,
    fun x x' z ↦ h.pointwise x x' (eZ z)⟩

end MechanismsAndLDP

section SampleLawAndLoss

variable {U Y Z : Type*}

/-- Marginal probability weight $P_U(u) \sum_{x \in \mathrm{Fin}\,v} P_X(x) Q(y \mid u, x)$ of
observing $(u, y) \in U \times Y$ at a single client under $P_X$ and $(P_U, Q)$. -/
def singleClientWeight (v : ℕ) (P_X : Fin v → ℝ) (P_U : U → ℝ) (Q : U → Fin v → Y → ℝ)
    (w : U × Y) : ℝ := P_U w.1 * ∑ x : Fin v, P_X x * Q w.1 x w.2
lemma singleClientWeight_def (v : ℕ) (P_X : Fin v → ℝ) (P_U : U → ℝ) (Q : U → Fin v → Y → ℝ) :
    singleClientWeight v P_X P_U Q = fun w ↦ P_U w.1 * ∑ x : Fin v, P_X x * Q w.1 x w.2 := by rfl
@[simp, grind =]
lemma singleClientWeight_apply (v : ℕ) (P_X : Fin v → ℝ) (P_U : U → ℝ) (Q : U → Fin v → Y → ℝ)
    (w : U × Y) :
    singleClientWeight v P_X P_U Q w = P_U w.1 * ∑ x : Fin v, P_X x * Q w.1 x w.2 := by rfl
lemma singleClientWeight_nonneg {v : ℕ} {P_X : Fin v → ℝ} {P_U : U → ℝ} {Q : U → Fin v → Y → ℝ}
    (hX : ∀ x, 0 ≤ P_X x) (hU : ∀ u, 0 ≤ P_U u) (hQ : ∀ u x y, 0 ≤ Q u x y) (w : U × Y) :
    0 ≤ singleClientWeight v P_X P_U Q w :=
  mul_nonneg (hU w.1) (Finset.sum_nonneg fun x _ ↦ mul_nonneg (hX x) (hQ w.1 x w.2))

lemma isProbDist_singleClientWeight [Fintype U] [Fintype Y] {v : ℕ} {P_X : Fin v → ℝ}
    {P_U : U → ℝ} {Q : U → Fin v → Y → ℝ} (hX : IsProbDist P_X) (hU : IsProbDist P_U)
    (hQ : ∀ u x, IsProbDist (Q u x)) : IsProbDist (singleClientWeight v P_X P_U Q) := by
  refine isProbDist_iff.mpr ⟨singleClientWeight_nonneg hX.nonneg hU.nonneg
    (fun u x y ↦ (hQ u x).nonneg y), ?_⟩
  rw [Fintype.sum_prod_type]
  have hrow : ∀ u : U, (∑ y : Y, P_U u * ∑ x : Fin v, P_X x * Q u x y) = P_U u := fun u ↦ by
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp_rw [← Finset.mul_sum, fun x ↦ (hQ u x).sum_eq_one, mul_one, hX.sum_eq_one, mul_one]
  simpa [singleClientWeight_apply] using (Finset.sum_congr rfl fun u _ ↦ hrow u).trans hU.sum_eq_one

/-- Joint i.i.d. probability weight $\prod_{i=0}^{n-1} \mathrm{singleClientWeight}(w_i)$ of the
$n$-client transcript $w : \mathrm{Fin}\,n \to U \times Y$. -/
def sampleWeight (n v : ℕ) (P_X : Fin v → ℝ) (P_U : U → ℝ) (Q : U → Fin v → Y → ℝ)
    (w : Fin n → U × Y) : ℝ := ∏ i : Fin n, singleClientWeight v P_X P_U Q (w i)
lemma sampleWeight_def (n v : ℕ) (P_X : Fin v → ℝ) (P_U : U → ℝ) (Q : U → Fin v → Y → ℝ) :
    sampleWeight n v P_X P_U Q = fun w ↦ ∏ i : Fin n, singleClientWeight v P_X P_U Q (w i) := by rfl
@[simp, grind =]
lemma sampleWeight_apply (n v : ℕ) (P_X : Fin v → ℝ) (P_U : U → ℝ) (Q : U → Fin v → Y → ℝ)
    (w : Fin n → U × Y) :
    sampleWeight n v P_X P_U Q w = ∏ i : Fin n, singleClientWeight v P_X P_U Q (w i) := by rfl
lemma sampleWeight_nonneg {n v : ℕ} {P_X : Fin v → ℝ} {P_U : U → ℝ} {Q : U → Fin v → Y → ℝ}
    (hX : ∀ x, 0 ≤ P_X x) (hU : ∀ u, 0 ≤ P_U u) (hQ : ∀ u x y, 0 ≤ Q u x y)
    (w : Fin n → U × Y) : 0 ≤ sampleWeight n v P_X P_U Q w :=
  Finset.prod_nonneg fun i _ ↦ singleClientWeight_nonneg hX hU hQ (w i)

lemma isProbDist_sampleWeight [Fintype U] [Fintype Y] {n v : ℕ} {P_X : Fin v → ℝ}
    {P_U : U → ℝ} {Q : U → Fin v → Y → ℝ} (hX : IsProbDist P_X) (hU : IsProbDist P_U)
    (hQ : ∀ u x, IsProbDist (Q u x)) : IsProbDist (sampleWeight n v P_X P_U Q) := by
  have hSingle := isProbDist_singleClientWeight hX hU hQ
  refine isProbDist_iff.mpr ⟨sampleWeight_nonneg hX.nonneg hU.nonneg
    (fun u x y ↦ (hQ u x).nonneg y), ?_⟩
  simp only [sampleWeight_apply]; rw [← Fintype.prod_sum]
  exact Finset.prod_eq_one fun _ _ ↦ hSingle.sum_eq_one

/-- Exact measure-theoretic bridge identifying `sampleMeasure` on singletons with `sampleWeight`. -/
theorem sampleMeasure_real_singleton_eq_sampleWeight {n v : ℕ} [Fintype U] [Fintype Y]
    [MeasurableSpace (U × Y)] [MeasurableSingletonClass (U × Y)]
    {P_X : Fin v → ℝ} {P_U : U → ℝ} {Q : U → Fin v → Y → ℝ}
    (hSingle : IsProbDist (singleClientWeight v P_X P_U Q)) (w : Fin n → U × Y) :
    (sampleMeasure hSingle.toPMF.toMeasure n).real {w} = sampleWeight n v P_X P_U Q w := by
  rw [sampleMeasure_real_singleton]
  simp only [IsProbDist.measureReal_toMeasure_toPMF_singleton, sampleWeight_apply]

/-- Expansion of `sampleWeight` as a sum over client input vectors $x \in \mathrm{Fin}\,n \to
\mathrm{Fin}\,v$. -/
theorem sampleWeight_eq_sum_pi (n v : ℕ) (P_X : Fin v → ℝ) (P_U : U → ℝ) (Q : U → Fin v → Y → ℝ)
    (w : Fin n → U × Y) :
    sampleWeight n v P_X P_U Q w =
      ∑ xVec : Fin n → Fin v,
        ∏ i : Fin n, P_X (xVec i) * P_U (w i).1 * Q (w i).1 (xVec i) (w i).2 := by
  simp only [sampleWeight_apply, singleClientWeight_apply]
  have hfactor : ∀ i : Fin n,
      P_U (w i).1 * (∑ x : Fin v, P_X x * Q (w i).1 x (w i).2) =
        ∑ x : Fin v, P_X x * P_U (w i).1 * Q (w i).1 x (w i).2 := fun i ↦ by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by ring
  simp_rw [hfactor]
  exact Fintype.prod_sum fun i x ↦ P_X x * P_U (w i).1 * Q (w i).1 x (w i).2

/-- Expected squared $\ell_2$ error $\mathbb{E}[\|P_X - \hat{P}_n\|_2^2]$ on `EuclideanSpace ℝ
(Fin v)` for a shared-randomness mechanism $(P_U, Q)$ and estimator $\hat{P}_n$. -/
noncomputable def schemeExpectedSqError {n v : ℕ} [Fintype U] [Fintype Y] (P_X : Fin v → ℝ)
    (P_U : U → ℝ) (Q : U → Fin v → Y → ℝ) (P_hat : (Fin n → U × Y) → Fin v → ℝ) : ℝ :=
  ∑ w : Fin n → U × Y, sampleWeight n v P_X P_U Q w *
    ‖(WithLp.equiv 2 (Fin v → ℝ)).symm P_X - (WithLp.equiv 2 (Fin v → ℝ)).symm (P_hat w)‖ ^ 2
lemma schemeExpectedSqError_def {n v : ℕ} [Fintype U] [Fintype Y] (P_X : Fin v → ℝ)
    (P_U : U → ℝ) (Q : U → Fin v → Y → ℝ) (P_hat : (Fin n → U × Y) → Fin v → ℝ) :
    schemeExpectedSqError P_X P_U Q P_hat =
      ∑ w : Fin n → U × Y, sampleWeight n v P_X P_U Q w *
        ‖(WithLp.equiv 2 (Fin v → ℝ)).symm P_X -
          (WithLp.equiv 2 (Fin v → ℝ)).symm (P_hat w)‖ ^ 2 := by rfl
lemma schemeExpectedSqError_nonneg {n v : ℕ} [Fintype U] [Fintype Y] {P_X : Fin v → ℝ}
    {P_U : U → ℝ} {Q : U → Fin v → Y → ℝ} (P_hat : (Fin n → U × Y) → Fin v → ℝ)
    (hX : ∀ x, 0 ≤ P_X x) (hU : ∀ u, 0 ≤ P_U u) (hQ : ∀ u x y, 0 ≤ Q u x y) :
    0 ≤ schemeExpectedSqError P_X P_U Q P_hat :=
  Finset.sum_nonneg fun w _ ↦ mul_nonneg (sampleWeight_nonneg hX hU hQ w) (sq_nonneg _)
lemma schemeExpectedSqError_eq_sum {n v : ℕ} [Fintype U] [Fintype Y] (P_X : Fin v → ℝ)
    (P_U : U → ℝ) (Q : U → Fin v → Y → ℝ) (P_hat : (Fin n → U × Y) → Fin v → ℝ) :
    schemeExpectedSqError P_X P_U Q P_hat =
      ∑ w : Fin n → U × Y, sampleWeight n v P_X P_U Q w * ∑ x : Fin v, (P_X x - P_hat w x) ^ 2 := by
  rw [schemeExpectedSqError_def]
  exact Finset.sum_congr rfl fun w _ ↦ by rw [EuclideanSpace.real_norm_sq_eq]; rfl

lemma bddAbove_schemeExpectedSqError {n v : ℕ} [Fintype U] [Fintype Y] (P_U : U → ℝ)
    (Q : U → Fin v → Y → ℝ) (P_hat : (Fin n → U × Y) → Fin v → ℝ) :
    BddAbove { e : ℝ | ∃ P_X : Fin v → ℝ, IsProbDist P_X ∧
      e = schemeExpectedSqError P_X P_U Q P_hat } := by
  refine ⟨∑ w : Fin n → U × Y,
    (∏ i : Fin n, |P_U (w i).1| * ∑ x : Fin v, |Q (w i).1 x (w i).2|) *
      ∑ x : Fin v, (1 + |P_hat w x|) ^ 2, fun _ ⟨P_X, hX, he⟩ ↦ ?_⟩
  rw [he, schemeExpectedSqError_eq_sum]
  refine Finset.sum_le_sum fun w _ ↦ mul_le_mul ((le_abs_self _).trans ?_) ?_
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.prod_nonneg fun _ _ ↦
      mul_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
  · rw [sampleWeight_apply, Finset.abs_prod]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ ?_
    rw [singleClientWeight_apply, abs_mul]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun x _ ↦ ?_)) (abs_nonneg _)
    rw [abs_mul, abs_of_nonneg (hX.nonneg x)]
    exact mul_le_of_le_one_left (abs_nonneg _) (hX.le_one x)
  · refine Finset.sum_le_sum fun x _ ↦ ?_
    have habs : |P_X x - P_hat w x| ≤ 1 + |P_hat w x| := by
      have h1 : |P_X x| ≤ 1 := by rw [abs_of_nonneg (hX.nonneg x)]; exact hX.le_one x
      linarith [abs_sub (P_X x) (P_hat w x)]
    rw [← sq_abs (P_X x - P_hat w x)]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2

/-- Worst-case $\ell_2^2$ estimation loss $L_n(v, (P_U, Q), \hat{P}_n)$ of a shared-randomness
scheme. -/
noncomputable def schemeLoss {n v : ℕ} [Fintype U] [Fintype Y] (P_U : U → ℝ)
    (Q : U → Fin v → Y → ℝ) (P_hat : (Fin n → U × Y) → Fin v → ℝ) : ℝ :=
  sSup { e : ℝ | ∃ P_X : Fin v → ℝ, IsProbDist P_X ∧ e = schemeExpectedSqError P_X P_U Q P_hat }
lemma schemeLoss_def {n v : ℕ} [Fintype U] [Fintype Y] (P_U : U → ℝ)
    (Q : U → Fin v → Y → ℝ) (P_hat : (Fin n → U × Y) → Fin v → ℝ) :
    schemeLoss P_U Q P_hat =
      sSup { e : ℝ | ∃ P_X : Fin v → ℝ, IsProbDist P_X ∧
        e = schemeExpectedSqError P_X P_U Q P_hat } := by rfl
lemma schemeLoss_nonneg {n v : ℕ} [Fintype U] [Fintype Y] (P_U : U → ℝ)
    (Q : U → Fin v → Y → ℝ) (P_hat : (Fin n → U × Y) → Fin v → ℝ)
    (hU : ∀ u, 0 ≤ P_U u) (hQ : ∀ u x y, 0 ≤ Q u x y) : 0 ≤ schemeLoss P_U Q P_hat :=
  Real.sSup_nonneg fun _ ⟨_, hX, he⟩ ↦ he ▸ schemeExpectedSqError_nonneg P_hat hX.nonneg hU hQ
lemma schemeExpectedSqError_le_schemeLoss {n v : ℕ} [Fintype U] [Fintype Y]
    {P_X : Fin v → ℝ} (hX : IsProbDist P_X) (P_U : U → ℝ) (Q : U → Fin v → Y → ℝ)
    (P_hat : (Fin n → U × Y) → Fin v → ℝ) :
    schemeExpectedSqError P_X P_U Q P_hat ≤ schemeLoss P_U Q P_hat :=
  le_csSup (bddAbove_schemeExpectedSqError P_U Q P_hat) ⟨P_X, hX, rfl⟩
lemma schemeLoss_le_of_forall {n v : ℕ} [Fintype U] [Fintype Y] (hv : 0 < v)
    (P_U : U → ℝ) (Q : U → Fin v → Y → ℝ) (P_hat : (Fin n → U × Y) → Fin v → ℝ) {c : ℝ}
    (hc : ∀ P_X : Fin v → ℝ, IsProbDist P_X → schemeExpectedSqError P_X P_U Q P_hat ≤ c) :
    schemeLoss P_U Q P_hat ≤ c :=
  csSup_le ⟨_, ⟨Pi.single (⟨0, hv⟩ : Fin v) 1, isProbDist_pi_single (⟨0, hv⟩ : Fin v), rfl⟩⟩
    fun _ ⟨P_X, hX, he⟩ ↦ he ▸ hc P_X hX

/-- Probability weight $\prod_{i=0}^{n-1} \sum_{x \in \mathrm{Fin}\,v} P_X(x) \tilde{Q}(z_i \mid x)$
without shared randomness. -/
def noSharedSampleWeight (n v : ℕ) (P_X : Fin v → ℝ) (tildeQ : Fin v → Z → ℝ)
    (z : Fin n → Z) : ℝ := ∏ i : Fin n, ∑ x : Fin v, P_X x * tildeQ x (z i)
lemma noSharedSampleWeight_def (n v : ℕ) (P_X : Fin v → ℝ) (tildeQ : Fin v → Z → ℝ) :
    noSharedSampleWeight n v P_X tildeQ =
      fun z ↦ ∏ i : Fin n, ∑ x : Fin v, P_X x * tildeQ x (z i) := by rfl
@[simp, grind =]
lemma noSharedSampleWeight_apply (n v : ℕ) (P_X : Fin v → ℝ) (tildeQ : Fin v → Z → ℝ)
    (z : Fin n → Z) :
    noSharedSampleWeight n v P_X tildeQ z =
      ∏ i : Fin n, ∑ x : Fin v, P_X x * tildeQ x (z i) := by rfl
lemma noSharedSampleWeight_eq_sampleWeight_unit (n v : ℕ) (P_X : Fin v → ℝ)
    (tildeQ : Fin v → Z → ℝ) (z : Fin n → Z) :
    noSharedSampleWeight n v P_X tildeQ z =
      sampleWeight n v P_X (fun _ : Unit ↦ 1) (fun _ ↦ tildeQ) (fun i ↦ ((), z i)) := by
  simp [noSharedSampleWeight_apply, sampleWeight_apply, singleClientWeight_apply]
lemma noSharedSampleWeight_nonneg {n v : ℕ} {P_X : Fin v → ℝ} {tildeQ : Fin v → Z → ℝ}
    (hX : ∀ x, 0 ≤ P_X x) (hQ : ∀ x z, 0 ≤ tildeQ x z) (z : Fin n → Z) :
    0 ≤ noSharedSampleWeight n v P_X tildeQ z :=
  Finset.prod_nonneg fun i _ ↦ Finset.sum_nonneg fun x _ ↦ mul_nonneg (hX x) (hQ x (z i))
private lemma sum_sampleWeight_unit {n v : ℕ} [Fintype Z] (P_X : Fin v → ℝ)
    (tildeQ : Fin v → Z → ℝ) (g : (Fin n → Z) → ℝ) :
    ∑ w : Fin n → Unit × Z,
        sampleWeight n v P_X (fun _ : Unit ↦ 1) (fun _ ↦ tildeQ) w * g (fun i ↦ (w i).2) =
      ∑ z : Fin n → Z, noSharedSampleWeight n v P_X tildeQ z * g z := by
  let e : (Fin n → Z) ≃ (Fin n → Unit × Z) :=
    ⟨fun z i ↦ ((), z i), fun w i ↦ (w i).2, fun _ ↦ rfl, fun w ↦ by ext i; rfl⟩
  rw [← e.sum_comp]; exact Finset.sum_congr rfl fun z _ ↦ by simp [e]
lemma isProbDist_noSharedSampleWeight [Fintype Z] {n v : ℕ} {P_X : Fin v → ℝ}
    {tildeQ : Fin v → Z → ℝ} (hX : IsProbDist P_X) (hQ : ∀ x, IsProbDist (tildeQ x)) :
    IsProbDist (noSharedSampleWeight n v P_X tildeQ) := by
  have hS := isProbDist_sampleWeight (n := n) hX isProbDist_const_one (fun (_ : Unit) x ↦ hQ x)
  let e : (Fin n → Z) ≃ (Fin n → Unit × Z) :=
    ⟨fun z i ↦ ((), z i), fun w i ↦ (w i).2, fun _ ↦ rfl, fun w ↦ by ext i; rfl⟩
  have hcomp : noSharedSampleWeight n v P_X tildeQ =
      sampleWeight n v P_X (fun _ : Unit ↦ 1) (fun _ ↦ tildeQ) ∘ e := by
    ext z; exact noSharedSampleWeight_eq_sampleWeight_unit n v P_X tildeQ z
  exact hcomp ▸ hS.comp_equiv e

/-- Expected squared $\ell_2$ error without shared randomness. -/
noncomputable def noSharedExpectedSqError {n v : ℕ} [Fintype Z] (P_X : Fin v → ℝ)
    (tildeQ : Fin v → Z → ℝ) (tildeP_hat : (Fin n → Z) → Fin v → ℝ) : ℝ :=
  ∑ z : Fin n → Z, noSharedSampleWeight n v P_X tildeQ z *
    ‖(WithLp.equiv 2 (Fin v → ℝ)).symm P_X - (WithLp.equiv 2 (Fin v → ℝ)).symm (tildeP_hat z)‖ ^ 2
lemma noSharedExpectedSqError_def {n v : ℕ} [Fintype Z] (P_X : Fin v → ℝ)
    (tildeQ : Fin v → Z → ℝ) (tildeP_hat : (Fin n → Z) → Fin v → ℝ) :
    noSharedExpectedSqError P_X tildeQ tildeP_hat =
      ∑ z : Fin n → Z, noSharedSampleWeight n v P_X tildeQ z *
        ‖(WithLp.equiv 2 (Fin v → ℝ)).symm P_X -
          (WithLp.equiv 2 (Fin v → ℝ)).symm (tildeP_hat z)‖ ^ 2 := by rfl
lemma noSharedExpectedSqError_eq_schemeExpectedSqError_unit {n v : ℕ} [Fintype Z]
    (P_X : Fin v → ℝ) (tildeQ : Fin v → Z → ℝ) (tildeP_hat : (Fin n → Z) → Fin v → ℝ) :
    noSharedExpectedSqError P_X tildeQ tildeP_hat =
      schemeExpectedSqError P_X (fun _ : Unit ↦ 1) (fun _ ↦ tildeQ)
        (fun w ↦ tildeP_hat (fun i ↦ (w i).2)) :=
  (sum_sampleWeight_unit P_X tildeQ fun z ↦
    ‖(WithLp.equiv 2 (Fin v → ℝ)).symm P_X -
      (WithLp.equiv 2 (Fin v → ℝ)).symm (tildeP_hat z)‖ ^ 2).symm
lemma noSharedExpectedSqError_nonneg {n v : ℕ} [Fintype Z] {P_X : Fin v → ℝ}
    {tildeQ : Fin v → Z → ℝ} (tildeP_hat : (Fin n → Z) → Fin v → ℝ)
    (hX : ∀ x, 0 ≤ P_X x) (hQ : ∀ x z, 0 ≤ tildeQ x z) :
    0 ≤ noSharedExpectedSqError P_X tildeQ tildeP_hat :=
  (noSharedExpectedSqError_eq_schemeExpectedSqError_unit P_X tildeQ tildeP_hat) ▸
    schemeExpectedSqError_nonneg _ hX (fun _ ↦ zero_le_one) (fun _ ↦ hQ)
lemma noSharedExpectedSqError_eq_sum {n v : ℕ} [Fintype Z] (P_X : Fin v → ℝ)
    (tildeQ : Fin v → Z → ℝ) (tildeP_hat : (Fin n → Z) → Fin v → ℝ) :
    noSharedExpectedSqError P_X tildeQ tildeP_hat =
      ∑ z : Fin n → Z, noSharedSampleWeight n v P_X tildeQ z *
        ∑ x : Fin v, (P_X x - tildeP_hat z x) ^ 2 := by
  rw [noSharedExpectedSqError_def]
  exact Finset.sum_congr rfl fun z _ ↦ by rw [EuclideanSpace.real_norm_sq_eq]; rfl
lemma bddAbove_noSharedExpectedSqError {n v : ℕ} [Fintype Z] (tildeQ : Fin v → Z → ℝ)
    (tildeP_hat : (Fin n → Z) → Fin v → ℝ) :
    BddAbove { e : ℝ | ∃ P_X : Fin v → ℝ, IsProbDist P_X ∧
      e = noSharedExpectedSqError P_X tildeQ tildeP_hat } := by
  simp_rw [noSharedExpectedSqError_eq_schemeExpectedSqError_unit]
  exact bddAbove_schemeExpectedSqError (fun _ : Unit ↦ 1) (fun _ ↦ tildeQ)
    (fun w ↦ tildeP_hat (fun i ↦ (w i).2))

/-- Worst-case $\ell_2^2$ estimation loss $L_n(v, \tilde{Q}, \tilde{P}_n)$ without shared
randomness. -/
noncomputable def noSharedSchemeLoss {n v : ℕ} [Fintype Z] (tildeQ : Fin v → Z → ℝ)
    (tildeP_hat : (Fin n → Z) → Fin v → ℝ) : ℝ :=
  sSup { e : ℝ | ∃ P_X : Fin v → ℝ, IsProbDist P_X ∧
    e = noSharedExpectedSqError P_X tildeQ tildeP_hat }
lemma noSharedSchemeLoss_def {n v : ℕ} [Fintype Z] (tildeQ : Fin v → Z → ℝ)
    (tildeP_hat : (Fin n → Z) → Fin v → ℝ) :
    noSharedSchemeLoss tildeQ tildeP_hat =
      sSup { e : ℝ | ∃ P_X : Fin v → ℝ, IsProbDist P_X ∧
        e = noSharedExpectedSqError P_X tildeQ tildeP_hat } := by rfl
lemma noSharedSchemeLoss_eq_schemeLoss_unit {n v : ℕ} [Fintype Z] (tildeQ : Fin v → Z → ℝ)
    (tildeP_hat : (Fin n → Z) → Fin v → ℝ) :
    noSharedSchemeLoss tildeQ tildeP_hat =
      schemeLoss (fun _ : Unit ↦ 1) (fun _ ↦ tildeQ) (fun w ↦ tildeP_hat (fun i ↦ (w i).2)) := by
  simp_rw [noSharedSchemeLoss_def, schemeLoss_def,
    noSharedExpectedSqError_eq_schemeExpectedSqError_unit]
lemma noSharedSchemeLoss_nonneg {n v : ℕ} [Fintype Z] (tildeQ : Fin v → Z → ℝ)
    (tildeP_hat : (Fin n → Z) → Fin v → ℝ) (hQ : ∀ x z, 0 ≤ tildeQ x z) :
    0 ≤ noSharedSchemeLoss tildeQ tildeP_hat :=
  (noSharedSchemeLoss_eq_schemeLoss_unit tildeQ tildeP_hat) ▸
    schemeLoss_nonneg _ _ _ (fun _ ↦ zero_le_one) (fun _ ↦ hQ)
lemma noSharedExpectedSqError_le_noSharedSchemeLoss {n v : ℕ} [Fintype Z]
    {P_X : Fin v → ℝ} (hX : IsProbDist P_X) (tildeQ : Fin v → Z → ℝ)
    (tildeP_hat : (Fin n → Z) → Fin v → ℝ) :
    noSharedExpectedSqError P_X tildeQ tildeP_hat ≤ noSharedSchemeLoss tildeQ tildeP_hat :=
  le_csSup (bddAbove_noSharedExpectedSqError tildeQ tildeP_hat) ⟨P_X, hX, rfl⟩
lemma noSharedSchemeLoss_le_of_forall {n v : ℕ} [Fintype Z] (hv : 0 < v)
    (tildeQ : Fin v → Z → ℝ) (tildeP_hat : (Fin n → Z) → Fin v → ℝ) {c : ℝ}
    (hc : ∀ P_X : Fin v → ℝ, IsProbDist P_X → noSharedExpectedSqError P_X tildeQ tildeP_hat ≤ c) :
    noSharedSchemeLoss tildeQ tildeP_hat ≤ c := by
  rw [noSharedSchemeLoss_eq_schemeLoss_unit]
  exact schemeLoss_le_of_forall hv _ _ _ fun P_X hX ↦ by
    simpa [noSharedExpectedSqError_eq_schemeExpectedSqError_unit] using hc P_X hX

/-- Unbiasedness of an estimator $\hat{P}_n$ for a shared-randomness mechanism $(P_U, Q)$. -/
def IsUnbiasedShared {n v : ℕ} [Fintype U] [Fintype Y] (P_U : U → ℝ)
    (Q : U → Fin v → Y → ℝ) (P_hat : (Fin n → U × Y) → Fin v → ℝ) : Prop :=
  ∀ P_X : Fin v → ℝ, IsProbDist P_X → ∀ x : Fin v,
    ∑ w : Fin n → U × Y, sampleWeight n v P_X P_U Q w * P_hat w x = P_X x
lemma isUnbiasedShared_def {n v : ℕ} [Fintype U] [Fintype Y] (P_U : U → ℝ)
    (Q : U → Fin v → Y → ℝ) (P_hat : (Fin n → U × Y) → Fin v → ℝ) :
    IsUnbiasedShared P_U Q P_hat =
      (∀ P_X : Fin v → ℝ, IsProbDist P_X → ∀ x : Fin v,
        ∑ w : Fin n → U × Y, sampleWeight n v P_X P_U Q w * P_hat w x = P_X x) := by rfl
@[simp, grind =]
lemma isUnbiasedShared_iff {n v : ℕ} [Fintype U] [Fintype Y] {P_U : U → ℝ}
    {Q : U → Fin v → Y → ℝ} {P_hat : (Fin n → U × Y) → Fin v → ℝ} :
    IsUnbiasedShared P_U Q P_hat ↔
      ∀ P_X : Fin v → ℝ, IsProbDist P_X → ∀ x : Fin v,
        ∑ w : Fin n → U × Y, sampleWeight n v P_X P_U Q w * P_hat w x = P_X x := by exact Iff.rfl

/-- Unbiasedness of an estimator $\tilde{P}_n$ for a no-shared mechanism $\tilde{Q}$. -/
def IsUnbiasedNoShared {n v : ℕ} [Fintype Z] (tildeQ : Fin v → Z → ℝ)
    (tildeP_hat : (Fin n → Z) → Fin v → ℝ) : Prop :=
  ∀ P_X : Fin v → ℝ, IsProbDist P_X → ∀ x : Fin v,
    ∑ z : Fin n → Z, noSharedSampleWeight n v P_X tildeQ z * tildeP_hat z x = P_X x
lemma isUnbiasedNoShared_def {n v : ℕ} [Fintype Z] (tildeQ : Fin v → Z → ℝ)
    (tildeP_hat : (Fin n → Z) → Fin v → ℝ) :
    IsUnbiasedNoShared tildeQ tildeP_hat =
      (∀ P_X : Fin v → ℝ, IsProbDist P_X → ∀ x : Fin v,
        ∑ z : Fin n → Z, noSharedSampleWeight n v P_X tildeQ z * tildeP_hat z x = P_X x) := by rfl
@[simp, grind =]
lemma isUnbiasedNoShared_iff {n v : ℕ} [Fintype Z] {tildeQ : Fin v → Z → ℝ}
    {tildeP_hat : (Fin n → Z) → Fin v → ℝ} :
    IsUnbiasedNoShared tildeQ tildeP_hat ↔
      ∀ P_X : Fin v → ℝ, IsProbDist P_X → ∀ x : Fin v,
        ∑ z : Fin n → Z, noSharedSampleWeight n v P_X tildeQ z * tildeP_hat z x = P_X x := by
  exact Iff.rfl
lemma isUnbiasedNoShared_iff_unit {n v : ℕ} [Fintype Z] {tildeQ : Fin v → Z → ℝ}
    {tildeP_hat : (Fin n → Z) → Fin v → ℝ} :
    IsUnbiasedNoShared tildeQ tildeP_hat ↔
      IsUnbiasedShared (fun _ : Unit ↦ 1) (fun _ ↦ tildeQ)
        (fun w ↦ tildeP_hat (fun i ↦ (w i).2)) := by
  simp only [isUnbiasedNoShared_iff, isUnbiasedShared_iff]
  exact forall₃_congr fun P_X _ x ↦ by
    rw [sum_sampleWeight_unit P_X tildeQ fun z ↦ tildeP_hat z x]

private lemma sum_sampleWeight_comp_equiv {n v : ℕ} {U₁ U₂ Y₁ Y₂ : Type*}
    [Fintype U₁] [Fintype U₂] [Fintype Y₁] [Fintype Y₂]
    (eU : U₂ ≃ U₁) (eY : Y₂ ≃ Y₁) (P_X : Fin v → ℝ) (P_U : U₁ → ℝ)
    (Q : U₁ → Fin v → Y₁ → ℝ) (g : (Fin n → U₁ × Y₁) → ℝ) :
    ∑ w : Fin n → U₂ × Y₂,
        sampleWeight n v P_X (P_U ∘ eU) (fun u x y ↦ Q (eU u) x (eY y)) w *
          g (fun i ↦ (eU (w i).1, eY (w i).2)) =
      ∑ w : Fin n → U₁ × Y₁, sampleWeight n v P_X P_U Q w * g w := by
  let e : (Fin n → U₂ × Y₂) ≃ (Fin n → U₁ × Y₁) := Equiv.piCongrRight fun _ ↦ eU.prodCongr eY
  rw [← e.sum_comp]; rfl
lemma schemeExpectedSqError_comp_equiv {n v : ℕ} {U₁ U₂ Y₁ Y₂ : Type*}
    [Fintype U₁] [Fintype U₂] [Fintype Y₁] [Fintype Y₂]
    (eU : U₂ ≃ U₁) (eY : Y₂ ≃ Y₁) (P_X : Fin v → ℝ) (P_U : U₁ → ℝ)
    (Q : U₁ → Fin v → Y₁ → ℝ) (P_hat : (Fin n → U₁ × Y₁) → Fin v → ℝ) :
    schemeExpectedSqError P_X (P_U ∘ eU) (fun u x y ↦ Q (eU u) x (eY y))
        (fun w ↦ P_hat (fun i ↦ (eU (w i).1, eY (w i).2))) =
      schemeExpectedSqError P_X P_U Q P_hat :=
  sum_sampleWeight_comp_equiv eU eY P_X P_U Q fun w ↦
    ‖(WithLp.equiv 2 (Fin v → ℝ)).symm P_X - (WithLp.equiv 2 (Fin v → ℝ)).symm (P_hat w)‖ ^ 2
lemma schemeLoss_comp_equiv {n v : ℕ} {U₁ U₂ Y₁ Y₂ : Type*}
    [Fintype U₁] [Fintype U₂] [Fintype Y₁] [Fintype Y₂]
    (eU : U₂ ≃ U₁) (eY : Y₂ ≃ Y₁) (P_U : U₁ → ℝ)
    (Q : U₁ → Fin v → Y₁ → ℝ) (P_hat : (Fin n → U₁ × Y₁) → Fin v → ℝ) :
    schemeLoss (P_U ∘ eU) (fun u x y ↦ Q (eU u) x (eY y))
        (fun w ↦ P_hat (fun i ↦ (eU (w i).1, eY (w i).2))) =
      schemeLoss P_U Q P_hat := by
  simp_rw [schemeLoss_def, schemeExpectedSqError_comp_equiv]
lemma isUnbiasedShared_comp_equiv {n v : ℕ} {U₁ U₂ Y₁ Y₂ : Type*}
    [Fintype U₁] [Fintype U₂] [Fintype Y₁] [Fintype Y₂]
    (eU : U₂ ≃ U₁) (eY : Y₂ ≃ Y₁) {P_U : U₁ → ℝ}
    {Q : U₁ → Fin v → Y₁ → ℝ} {P_hat : (Fin n → U₁ × Y₁) → Fin v → ℝ} :
    IsUnbiasedShared (P_U ∘ eU) (fun u x y ↦ Q (eU u) x (eY y))
        (fun w ↦ P_hat (fun i ↦ (eU (w i).1, eY (w i).2))) ↔
      IsUnbiasedShared P_U Q P_hat := by
  simp only [isUnbiasedShared_iff]
  exact forall₃_congr fun P_X _ x ↦ by
    rw [sum_sampleWeight_comp_equiv eU eY P_X P_U Q fun w ↦ P_hat w x]
lemma noSharedSchemeLoss_comp_equiv {n v : ℕ} {Z₁ Z₂ : Type*} [Fintype Z₁] [Fintype Z₂]
    (eZ : Z₂ ≃ Z₁) (tildeQ : Fin v → Z₁ → ℝ) (tildeP_hat : (Fin n → Z₁) → Fin v → ℝ) :
    noSharedSchemeLoss (fun x z ↦ tildeQ x (eZ z)) (fun z ↦ tildeP_hat (fun i ↦ eZ (z i))) =
      noSharedSchemeLoss tildeQ tildeP_hat := by
  simp_rw [noSharedSchemeLoss_eq_schemeLoss_unit]
  exact schemeLoss_comp_equiv (Equiv.refl Unit) eZ (fun _ ↦ 1) (fun _ ↦ tildeQ)
    (fun w ↦ tildeP_hat (fun i ↦ (w i).2))
lemma isUnbiasedNoShared_comp_equiv {n v : ℕ} {Z₁ Z₂ : Type*} [Fintype Z₁] [Fintype Z₂]
    (eZ : Z₂ ≃ Z₁) {tildeQ : Fin v → Z₁ → ℝ} {tildeP_hat : (Fin n → Z₁) → Fin v → ℝ} :
    IsUnbiasedNoShared (fun x z ↦ tildeQ x (eZ z)) (fun z ↦ tildeP_hat (fun i ↦ eZ (z i))) ↔
      IsUnbiasedNoShared tildeQ tildeP_hat := by
  simp_rw [isUnbiasedNoShared_iff_unit]
  exact isUnbiasedShared_comp_equiv (Equiv.refl Unit) eZ (P_U := fun _ ↦ 1)
    (Q := fun _ ↦ tildeQ) (P_hat := fun w ↦ tildeP_hat (fun i ↦ (w i).2))

/-- Equivalence invariance across universes for shared-randomness schemes. -/
theorem exists_typeZero_equiv_schemeLoss {n v : ℕ} {U Y : Type*} [Fintype U] [Fintype Y]
    (P_U : U → ℝ) (Q : U → Fin v → Y → ℝ) (P_hat : (Fin n → U × Y) → Fin v → ℝ) (ε : ℝ) :
    ∃ (U₀ Y₀ : Type) (_ : Fintype U₀) (_ : Fintype Y₀)
      (P_U₀ : U₀ → ℝ) (Q₀ : U₀ → Fin v → Y₀ → ℝ) (P_hat₀ : (Fin n → U₀ × Y₀) → Fin v → ℝ),
      (IsSharedLDP P_U Q ε ↔ IsSharedLDP P_U₀ Q₀ ε) ∧
      (IsUnbiasedShared P_U Q P_hat ↔ IsUnbiasedShared P_U₀ Q₀ P_hat₀) ∧
      schemeLoss P_U₀ Q₀ P_hat₀ = schemeLoss P_U Q P_hat := by
  let eU : Fin (Fintype.card U) ≃ U := (Fintype.equivFin U).symm
  let eY : Fin (Fintype.card Y) ≃ Y := (Fintype.equivFin Y).symm
  refine ⟨Fin (Fintype.card U), Fin (Fintype.card Y), inferInstance, inferInstance,
    P_U ∘ eU, fun u x y ↦ Q (eU u) x (eY y),
    fun w ↦ P_hat (fun i ↦ (eU (w i).1, eY (w i).2)), ?_,
    (isUnbiasedShared_comp_equiv eU eY).symm, schemeLoss_comp_equiv eU eY P_U Q P_hat⟩
  exact ⟨fun h ↦ h.comp_equiv eU eY,
    fun h ↦ by simpa [Function.comp_def] using h.comp_equiv eU.symm eY.symm⟩
/-- Equivalence invariance across universes for no-shared schemes. -/
theorem exists_typeZero_equiv_noSharedSchemeLoss {n v : ℕ} {Z : Type*} [Fintype Z]
    (tildeQ : Fin v → Z → ℝ) (tildeP_hat : (Fin n → Z) → Fin v → ℝ) (ε : ℝ) :
    ∃ (Z₀ : Type) (_ : Fintype Z₀) (tildeQ₀ : Fin v → Z₀ → ℝ)
      (tildeP_hat₀ : (Fin n → Z₀) → Fin v → ℝ),
      (IsNoSharedLDP tildeQ ε ↔ IsNoSharedLDP tildeQ₀ ε) ∧
      (IsUnbiasedNoShared tildeQ tildeP_hat ↔ IsUnbiasedNoShared tildeQ₀ tildeP_hat₀) ∧
      noSharedSchemeLoss tildeQ₀ tildeP_hat₀ = noSharedSchemeLoss tildeQ tildeP_hat := by
  let eZ : Fin (Fintype.card Z) ≃ Z := (Fintype.equivFin Z).symm
  refine ⟨Fin (Fintype.card Z), inferInstance, fun x z ↦ tildeQ x (eZ z),
    fun z ↦ tildeP_hat (fun i ↦ eZ (z i)), ?_, (isUnbiasedNoShared_comp_equiv eZ).symm,
    noSharedSchemeLoss_comp_equiv eZ tildeQ tildeP_hat⟩
  exact ⟨fun h ↦ h.comp_equiv eZ, fun h ↦ by simpa using h.comp_equiv eZ.symm⟩


end SampleLawAndLoss

end Papers.arxiv_2307_03962
