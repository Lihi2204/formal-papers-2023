module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius Buliga, "Dissipation and the
   information content of the deviation from hamiltonian dynamics", arXiv:2304.14158,
   https://arxiv.org/abs/2304.14158, DOI: https://doi.org/10.56082/annalsarscimath.2023.1-2.366.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Tactic.TFAE
public import TauCeti.Analysis.Convex.FenchelMoreau
public import TauCeti.Geometry.Symplectic.AlmostComplex

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Dissipative Hamiltonian Dynamics and Bipotentials

Shared structures and definitions for Marius Buliga, *Dissipation and the information content of
the deviation from hamiltonian dynamics* (`arXiv:2304.14158v1`, Version: 27.04.2023).

## Main declarations

* `Papers.arxiv_2304_14158.IsTopDualPair`, `Papers.arxiv_2304_14158.dualitySymplecticForm`,
  `Papers.arxiv_2304_14158.partialT`, `Papers.arxiv_2304_14158.partialP`,
  `Papers.arxiv_2304_14158.partialQ`, `Papers.arxiv_2304_14158.symplecticGradient`,
  `Papers.arxiv_2304_14158.IsHamiltonianCurve`: Section 1 duality and Hamiltonian definitions.
* `Papers.arxiv_2304_14158.maxLikelihood`, `Papers.arxiv_2304_14158.infoContent3`,
  `Papers.arxiv_2304_14158.IsLikelihood`, `Papers.arxiv_2304_14158.IsTemperedLikelihood`,
  `Papers.arxiv_2304_14158.leftSubgradient`, `Papers.arxiv_2304_14158.leftPolar`,
  `Papers.arxiv_2304_14158.rightSubgradient`, `Papers.arxiv_2304_14158.rightPolar`,
  `Papers.arxiv_2304_14158.sepRightLikelihood`, `Papers.arxiv_2304_14158.sepLeftLikelihood`,
  `Papers.arxiv_2304_14158.separableBipotential`, `Papers.arxiv_2304_14158.bipotentialOf`,
  `Papers.arxiv_2304_14158.sympBipotential`, `Papers.arxiv_2304_14158.minSympBipotential`:
  Section 2 likelihood, polar, and bipotential definitions.
* `Papers.arxiv_2304_14158.IsDissipativeSolution`, `Papers.arxiv_2304_14158.gapSet`,
  `Papers.arxiv_2304_14158.dissipationFunctional`,
  `Papers.arxiv_2304_14158.realDissipationFunctional`,
  `Papers.arxiv_2304_14158.infoContentGap`: Section 3 dissipative dynamics and functionals.

## Source correspondence

* Section 1 (`main.tex:160–200`).
* Section 2 (`main.tex:212–334`).
* Section 3 (`main.tex:350–476`).

## Formalization notes

* `dissipationFunctional` (`\label{defdissip}`, `main.tex:433`) includes all three arguments
  `(c τ, dc τ, dc τ - XH(c τ, τ))` of `b_ω^π`, matching `main.tex:462, 478`.
* `infoContentGap` (`\label{icgap}`, `main.tex:474`) uses `dc τ - symplecticGradient B H (c τ) τ`,
  matching `main.tex:471, 478`.
-/

public section

noncomputable section

namespace Papers.arxiv_2304_14158

open MeasureTheory TauCeti

/-! ### Private `EReal` and semicontinuity helpers -/

section Helpers

private lemma ereal_add_coe_le_coe_iff {a : EReal} {b c : ℝ} :
    a + (b : EReal) ≤ (c : EReal) ↔ a ≤ ((c - b : ℝ) : EReal) := by
  induction a with
  | bot => simp
  | top =>
    rw [EReal.top_add_of_ne_bot (EReal.coe_ne_bot b)]
    exact iff_of_false (not_le.2 (EReal.coe_lt_top c)) (not_le.2 (EReal.coe_lt_top (c - b)))
  | coe r =>
    rw [← EReal.coe_add, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma ereal_add_coe_add_neg_coe (a : EReal) (b : ℝ) :
    a + (b : EReal) + ((-b : ℝ) : EReal) = a := by
  rw [add_assoc, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero, add_zero]

private lemma ereal_coe_lt_add_coe_iff {a : EReal} {b c : ℝ} :
    (c : EReal) < a + (b : EReal) ↔ ((c - b : ℝ) : EReal) < a := by
  induction a with
  | bot => simp
  | top =>
    rw [EReal.top_add_of_ne_bot (EReal.coe_ne_bot b)]
    exact iff_of_true (EReal.coe_lt_top c) (EReal.coe_lt_top (c - b))
  | coe r =>
    rw [← EReal.coe_add, EReal.coe_lt_coe_iff, EReal.coe_lt_coe_iff]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma ereal_add_coe_eq_coe_iff {a : EReal} {b c : ℝ} :
    a + (b : EReal) = (c : EReal) ↔ a = ((c - b : ℝ) : EReal) := by
  induction a with
  | bot =>
    rw [EReal.bot_add]
    exact iff_of_false (EReal.coe_ne_bot c).symm (EReal.coe_ne_bot (c - b)).symm
  | top =>
    rw [EReal.top_add_of_ne_bot (EReal.coe_ne_bot b)]
    exact iff_of_false (EReal.coe_ne_top c).symm (EReal.coe_ne_top (c - b)).symm
  | coe r =>
    rw [← EReal.coe_add, EReal.coe_eq_coe_iff, EReal.coe_eq_coe_iff]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma ereal_add_coe_le_add_coe_iff {a b : EReal} (c : ℝ) :
    a + (c : EReal) ≤ b + (c : EReal) ↔ a ≤ b := by
  constructor
  · intro h
    have h' := add_le_add h (le_refl ((-c : ℝ) : EReal))
    rwa [ereal_add_coe_add_neg_coe, ereal_add_coe_add_neg_coe] at h'
  · intro h
    exact add_le_add h (le_refl (c : EReal))

private lemma convex_epigraph_add_linear {E : Type*} [AddCommGroup E] [Module ℝ E]
    (g : E → EReal) (ℓ : E →ₗ[ℝ] ℝ)
    (hg : Convex ℝ {p : E × ℝ | g p.1 ≤ (p.2 : EReal)}) :
    Convex ℝ {p : E × ℝ | g p.1 + (ℓ p.1 : EReal) ≤ (p.2 : EReal)} := by
  let T : (E × ℝ) →ₗ[ℝ] (E × ℝ) :=
    LinearMap.prod (LinearMap.fst ℝ E ℝ)
      (LinearMap.snd ℝ E ℝ - ℓ.comp (LinearMap.fst ℝ E ℝ))
  have hpre : {p : E × ℝ | g p.1 + (ℓ p.1 : EReal) ≤ (p.2 : EReal)} =
      T ⁻¹' {p : E × ℝ | g p.1 ≤ (p.2 : EReal)} := by
    ext ⟨x, r⟩
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, T, LinearMap.prod_apply]
    exact ereal_add_coe_le_coe_iff
  rw [hpre]
  exact hg.linear_preimage T

private lemma convex_epigraph_add_const_coe {E : Type*} [AddCommGroup E] [Module ℝ E]
    {g : E → EReal} (c : ℝ)
    (hg : Convex ℝ {p : E × ℝ | g p.1 ≤ (p.2 : EReal)}) :
    Convex ℝ {p : E × ℝ | g p.1 + (c : EReal) ≤ (p.2 : EReal)} := by
  intro ⟨x₁, r₁⟩ hx₁ ⟨x₂, r₂⟩ hx₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hx₁ hx₂ ⊢
  rw [ereal_add_coe_le_coe_iff] at hx₁ hx₂ ⊢
  have hmem := hg (x := (x₁, r₁ - c)) hx₁ (y := (x₂, r₂ - c)) hx₂ ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hmem
  have heq : a * (r₁ - c) + b * (r₂ - c) = a * r₁ + b * r₂ - c := by
    linear_combination -c * hab
  rwa [heq] at hmem

private lemma lowerSemicontinuous_add_continuous_coe {X : Type*} [TopologicalSpace X]
    {g : X → EReal} {φ : X → ℝ} (hg_bot : ∀ x, g x ≠ ⊥)
    (hg : LowerSemicontinuous g) (hφ : Continuous φ) :
    LowerSemicontinuous fun x ↦ g x + (φ x : EReal) := by
  intro x y hy
  induction y with
  | bot =>
    filter_upwards with z
    cases hgz : g z with
    | bot => exact absurd hgz (hg_bot z)
    | top =>
      change (⊥ : EReal) < ⊤ + (φ z : EReal)
      rw [EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
      exact bot_lt_top
    | coe s =>
      change (⊥ : EReal) < (s : EReal) + (φ z : EReal)
      rw [← EReal.coe_add]
      exact EReal.bot_lt_coe _
  | top => exact absurd hy not_top_lt
  | coe r =>
    have hy' : (r : EReal) < g x + (φ x : EReal) := hy
    rw [ereal_coe_lt_add_coe_iff] at hy'
    obtain ⟨t, hrt, htg⟩ : ∃ t : ℝ, r - φ x < t ∧ (t : EReal) < g x := by
      cases hgx : g x with
      | bot => exact absurd hgx (hg_bot x)
      | top => exact ⟨r - φ x + 1, by linarith, EReal.coe_lt_top _⟩
      | coe s =>
        rw [hgx, EReal.coe_lt_coe_iff] at hy'
        exact ⟨(r - φ x + s) / 2, by linarith, by rw [EReal.coe_lt_coe_iff]; linarith⟩
    have h1 : ∀ᶠ z in nhds x, (t : EReal) < g z := hg x (t : EReal) htg
    have h2 : ∀ᶠ z in nhds x, r - t < φ z :=
      hφ.continuousAt.eventually (isOpen_Ioi.mem_nhds (Set.mem_Ioi.2 (by linarith)))
    filter_upwards [h1, h2] with z hz1 hz2
    change (r : EReal) < g z + (φ z : EReal)
    rw [ereal_coe_lt_add_coe_iff]
    exact lt_trans (EReal.coe_lt_coe_iff.2 (by linarith)) hz1

private lemma lowerSemicontinuous_add_const_coe {X : Type*} [TopologicalSpace X]
    {g : X → EReal} (hg_bot : ∀ x, g x ≠ ⊥) (hg : LowerSemicontinuous g) (c : ℝ) :
    LowerSemicontinuous fun x ↦ g x + (c : EReal) :=
  lowerSemicontinuous_add_continuous_coe hg_bot hg continuous_const

end Helpers

/-! ### Information content -/

section InfoContent

variable {E F : Type*}

/-- Information content `I(x, y) = -ln π(x, y) ∈ (-∞, +∞]` for `π : E → F → ℝ`. -/
@[expose] def infoContent (π : E → F → ℝ) (x : E) (y : F) : EReal :=
  if 0 < π x y then ((-Real.log (π x y) : ℝ) : EReal) else ⊤

/-- Defining formula for `infoContent`. -/
theorem infoContent_def (π : E → F → ℝ) (x : E) (y : F) :
    infoContent π x y = if 0 < π x y then ((-Real.log (π x y) : ℝ) : EReal) else ⊤ :=
  rfl

/-- Evaluation of `infoContent` at a positive likelihood value. -/
theorem infoContent_of_pos {π : E → F → ℝ} {x : E} {y : F} (h : 0 < π x y) :
    infoContent π x y = ((-Real.log (π x y) : ℝ) : EReal) := by
  simp [infoContent_def, h]

/-- Evaluation of `infoContent` at a nonpositive likelihood value. -/
theorem infoContent_of_nonpos {π : E → F → ℝ} {x : E} {y : F} (h : π x y ≤ 0) :
    infoContent π x y = ⊤ := by
  simp [infoContent_def, not_lt.2 h]

/-- `infoContent` never takes the value `⊥`. -/
theorem infoContent_ne_bot (π : E → F → ℝ) (x : E) (y : F) : infoContent π x y ≠ ⊥ := by
  rw [infoContent_def]
  split_ifs
  · exact EReal.coe_ne_bot _
  · exact top_ne_bot

/-- `infoContent` is nonnegative whenever `π x y ≤ 1`. -/
theorem infoContent_nonneg_of_le_one {π : E → F → ℝ} {x : E} {y : F} (h : π x y ≤ 1) :
    0 ≤ infoContent π x y := by
  by_cases hpos : 0 < π x y
  · rw [infoContent_of_pos hpos, ← EReal.coe_zero, EReal.coe_le_coe_iff, neg_nonneg]
    exact Real.log_nonpos hpos.le h
  · rw [infoContent_of_nonpos (not_lt.1 hpos)]
    exact le_top

/-- `infoContent π x y = 0` if and only if `π x y = 1`. -/
theorem infoContent_eq_zero_iff {π : E → F → ℝ} {x : E} {y : F} :
    infoContent π x y = 0 ↔ π x y = 1 := by
  by_cases hpos : 0 < π x y
  · rw [infoContent_of_pos hpos, ← EReal.coe_zero, EReal.coe_eq_coe_iff, neg_eq_zero,
      Real.log_eq_zero]
    constructor
    · rintro (h | h | h)
      · linarith
      · exact h
      · linarith
    · intro h
      exact Or.inr (Or.inl h)
  · rw [infoContent_of_nonpos (not_lt.1 hpos)]
    exact iff_of_false EReal.top_ne_zero (fun h ↦ hpos (by linarith))

end InfoContent

/-! ### Weak bipotentials, bipotentials, and likelihood pairs -/

section Bipotentials

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- Algebraic bipotential conditions with respect to a bilinear duality pairing `d`:
the Fenchel–Young bound `d(x, y) ≤ b(x, y)` and the left/right subdifferential equality
characterizations. -/
structure IsWeakBipotential (d : E →ₗ[ℝ] F →ₗ[ℝ] ℝ)
    (b : E → F → EReal) : Prop where
  le_bipotential : ∀ x y, (d x y : EReal) ≤ b x y
  eq_duality_iff_mem_subdifferential_left :
    ∀ x y, b x y = (d x y : EReal) ↔ y ∈ subdifferential d (fun w ↦ b w y) x
  eq_duality_iff_mem_subdifferential_right :
    ∀ x y, b x y = (d x y : EReal) ↔ x ∈ subdifferential d.flip (fun w ↦ b x w) y

/-- Characterizing equivalence for `IsWeakBipotential`. -/
theorem isWeakBipotential_def (d : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (b : E → F → EReal) :
    IsWeakBipotential d b ↔
      (∀ x y, (d x y : EReal) ≤ b x y) ∧
      (∀ x y, b x y = (d x y : EReal) ↔ y ∈ subdifferential d (fun w ↦ b w y) x) ∧
      (∀ x y, b x y = (d x y : EReal) ↔ x ∈ subdifferential d.flip (fun w ↦ b x w) y) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- A *bipotential* with respect to a duality pairing `d : E →ₗ[ℝ] F →ₗ[ℝ] ℝ`:
convex and lower semicontinuous in each variable separately, satisfying the Fenchel–Young bound
and subdifferential equality equivalences. -/
structure IsBipotential [TopologicalSpace E] [TopologicalSpace F]
    (d : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (b : E → F → EReal) : Prop where
  convex_left : ∀ y, Convex ℝ {p : E × ℝ | b p.1 y ≤ (p.2 : EReal)}
  lowerSemicontinuous_left : ∀ y, LowerSemicontinuous fun x ↦ b x y
  convex_right : ∀ x, Convex ℝ {p : F × ℝ | b x p.1 ≤ (p.2 : EReal)}
  lowerSemicontinuous_right : ∀ x, LowerSemicontinuous fun y ↦ b x y
  toIsWeakBipotential : IsWeakBipotential d b

/-- Characterizing equivalence for `IsBipotential`. -/
theorem isBipotential_def [TopologicalSpace E] [TopologicalSpace F]
    (d : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (b : E → F → EReal) :
    IsBipotential d b ↔
      (∀ y, Convex ℝ {p : E × ℝ | b p.1 y ≤ (p.2 : EReal)}) ∧
      (∀ y, LowerSemicontinuous fun x ↦ b x y) ∧
      (∀ x, Convex ℝ {p : F × ℝ | b x p.1 ≤ (p.2 : EReal)}) ∧
      (∀ x, LowerSemicontinuous fun y ↦ b x y) ∧
      IsWeakBipotential d b :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5⟩,
    fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩

/-- A *likelihood pair* `π : E → F → [0, 1]` whose information content `I = -ln π` is convex
and lower semicontinuous in each argument separately and attains `0` at every finite slice
minimum. -/
structure IsLikelihoodPair [TopologicalSpace E] [TopologicalSpace F]
    (π : E → F → ℝ) : Prop where
  mem_Icc : ∀ x y, π x y ∈ Set.Icc (0 : ℝ) 1
  convex_left : ∀ y, Convex ℝ {p : E × ℝ | infoContent π p.1 y ≤ (p.2 : EReal)}
  lowerSemicontinuous_left : ∀ y, LowerSemicontinuous fun x ↦ infoContent π x y
  convex_right : ∀ x, Convex ℝ {p : F × ℝ | infoContent π x p.1 ≤ (p.2 : EReal)}
  lowerSemicontinuous_right : ∀ x, LowerSemicontinuous fun y ↦ infoContent π x y
  max_left_eq_one :
    ∀ x y, infoContent π x y ≠ ⊤ →
      (∀ w, infoContent π x y ≤ infoContent π w y) → π x y = 1
  max_right_eq_one :
    ∀ x y, infoContent π x y ≠ ⊤ →
      (∀ w, infoContent π x y ≤ infoContent π x w) → π x y = 1

/-- Characterizing equivalence for `IsLikelihoodPair`. -/
theorem isLikelihoodPair_def [TopologicalSpace E] [TopologicalSpace F] (π : E → F → ℝ) :
    IsLikelihoodPair π ↔
      (∀ x y, π x y ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ y, Convex ℝ {p : E × ℝ | infoContent π p.1 y ≤ (p.2 : EReal)}) ∧
      (∀ y, LowerSemicontinuous fun x ↦ infoContent π x y) ∧
      (∀ x, Convex ℝ {p : F × ℝ | infoContent π x p.1 ≤ (p.2 : EReal)}) ∧
      (∀ x, LowerSemicontinuous fun y ↦ infoContent π x y) ∧
      (∀ x y, infoContent π x y ≠ ⊤ →
        (∀ w, infoContent π x y ≤ infoContent π w y) → π x y = 1) ∧
      (∀ x y, infoContent π x y ≠ ⊤ →
        (∀ w, infoContent π x y ≤ infoContent π x w) → π x y = 1) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7⟩⟩

/-- Separable Fenchel bipotential `b_f(x, y) = f(x) + f⋆_d(y)`. -/
@[expose] def fenchelBipotential (d : E →ₗ[ℝ] F →ₗ[ℝ] ℝ)
    (f : E → EReal) (x : E) (y : F) : EReal :=
  f x + fenchelConjugate d f y

/-- Defining formula for `fenchelBipotential`. -/
theorem fenchelBipotential_def (d : E →ₗ[ℝ] F →ₗ[ℝ] ℝ)
    (f : E → EReal) (x : E) (y : F) :
    fenchelBipotential d f x y = f x + fenchelConjugate d f y :=
  rfl

/-- Bipotential `b_d(x, y) = I(x, y) + d(x, y)` associated to a likelihood pair `π` and duality
pairing `d`. -/
@[expose] def likelihoodBipotential (d : E →ₗ[ℝ] F →ₗ[ℝ] ℝ)
    (π : E → F → ℝ) (x : E) (y : F) : EReal :=
  infoContent π x y + (d x y : EReal)

/-- Defining formula for `likelihoodBipotential`. -/
theorem likelihoodBipotential_def (d : E →ₗ[ℝ] F →ₗ[ℝ] ℝ)
    (π : E → F → ℝ) (x : E) (y : F) :
    likelihoodBipotential d π x y = infoContent π x y + (d x y : EReal) :=
  rfl

/-- Duality shift of a bipotential from pairing `d` to pairing `d'`. -/
@[expose] def bipotentialShift (d d' : E →ₗ[ℝ] F →ₗ[ℝ] ℝ)
    (b : E → F → EReal) (x : E) (y : F) : EReal :=
  b x y + ((d' x y - d x y : ℝ) : EReal)

/-- Defining formula for `bipotentialShift`. -/
theorem bipotentialShift_eq_add (d d' : E →ₗ[ℝ] F →ₗ[ℝ] ℝ)
    (b : E → F → EReal) (x : E) (y : F) :
    bipotentialShift d d' b x y = b x y + ((d' x y - d x y : ℝ) : EReal) :=
  rfl

/-- A separable Fenchel bipotential `f(x) + f⋆_d(y)` is a bipotential whenever `f` is proper,
convex, and lower semicontinuous on a locally convex space whose continuous dual is represented
by `d`. -/
theorem isBipotential_fenchelBipotential [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [TopologicalSpace F]
    {d : E →ₗ[ℝ] F →ₗ[ℝ] ℝ} (hdR : ∀ x, Continuous (d x))
    (hdRep : ∀ ℓ : E →L[ℝ] ℝ, ∃ y, ∀ x, d x y = ℓ x)
    {f : E → EReal}
    (hf_conv : Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hf_lsc : LowerSemicontinuous f) (hf_bot : ∀ x, f x ≠ ⊥)
    (hf_top : ∃ x₀, f x₀ ≠ ⊤) :
    IsBipotential d (fenchelBipotential d f) := by
  obtain ⟨x₀, hx₀⟩ := hf_top
  have hconj_bot : ∀ y, fenchelConjugate d f y ≠ ⊥ :=
    fun y ↦ fenchelConjugate_ne_bot d hx₀ y
  have hbic : fenchelConjugate d.flip (fenchelConjugate d f) = f :=
    fenchelConjugate_flip_fenchelConjugate_eq hdRep hf_conv hf_lsc hf_bot
  refine ⟨fun y ↦ ?_, fun y ↦ ?_, fun x ↦ ?_, fun x ↦ ?_,
    ⟨fun x y ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_⟩⟩
  · cases hcy : fenchelConjugate d f y with
    | bot => exact absurd hcy (hconj_bot y)
    | top =>
      have hempty : {p : E × ℝ | fenchelBipotential d f p.1 y ≤ (p.2 : EReal)} = ∅ := by
        ext ⟨w, r⟩
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, fenchelBipotential_def,
          hcy, EReal.add_top_of_ne_bot (hf_bot w), top_le_iff, EReal.coe_ne_top]
      rw [hempty]
      exact convex_empty
    | coe c =>
      simpa only [fenchelBipotential_def, hcy] using convex_epigraph_add_const_coe c hf_conv
  · cases hcy : fenchelConjugate d f y with
    | bot => exact absurd hcy (hconj_bot y)
    | top =>
      have hconst : (fun x ↦ fenchelBipotential d f x y) = fun _ ↦ (⊤ : EReal) := by
        funext x
        rw [fenchelBipotential_def, hcy, EReal.add_top_of_ne_bot (hf_bot x)]
      rw [hconst]
      exact lowerSemicontinuous_const
    | coe c =>
      simpa only [fenchelBipotential_def, hcy] using
        lowerSemicontinuous_add_const_coe hf_bot hf_lsc c
  · cases hfx : f x with
    | bot => exact absurd hfx (hf_bot x)
    | top =>
      have hempty : {p : F × ℝ | fenchelBipotential d f x p.1 ≤ (p.2 : EReal)} = ∅ := by
        ext ⟨w, r⟩
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, fenchelBipotential_def,
          hfx, EReal.top_add_of_ne_bot (hconj_bot w), top_le_iff, EReal.coe_ne_top]
      rw [hempty]
      exact convex_empty
    | coe c =>
      have hconv := convex_epigraph_add_const_coe c (convex_epigraph_fenchelConjugate d f)
      simpa only [fenchelBipotential_def, hfx, add_comm] using hconv
  · cases hfx : f x with
    | bot => exact absurd hfx (hf_bot x)
    | top =>
      have hconst : (fun y ↦ fenchelBipotential d f x y) = fun _ ↦ (⊤ : EReal) := by
        funext y
        rw [fenchelBipotential_def, hfx, EReal.top_add_of_ne_bot (hconj_bot y)]
      rw [hconst]
      exact lowerSemicontinuous_const
    | coe c =>
      have hlsc := lowerSemicontinuous_add_const_coe hconj_bot
        (lowerSemicontinuous_fenchelConjugate d hdR f) c
      simpa only [fenchelBipotential_def, hfx, add_comm] using hlsc
  · exact le_add_fenchelConjugate d (hf_bot x) (hconj_bot y)
  · rw [fenchelBipotential_def, mem_subdifferential_iff]
    constructor
    · intro heq
      have hsub : y ∈ subdifferential d f x :=
        (mem_subdifferential_iff_add_fenchelConjugate_eq d).2 heq
      rw [mem_subdifferential_iff] at hsub
      refine ⟨by rw [fenchelBipotential_def, heq]; exact EReal.coe_ne_bot _,
        by rw [fenchelBipotential_def, heq]; exact EReal.coe_ne_top _, fun w ↦ ?_⟩
      cases hcy : fenchelConjugate d f y with
      | bot => exact absurd hcy (hconj_bot y)
      | top =>
        rw [hcy, EReal.add_top_of_ne_bot (hf_bot x)] at heq
        exact absurd heq (EReal.coe_ne_top _).symm
      | coe c =>
        have h' := add_le_add (hsub.2.2 w) (le_refl (c : EReal))
        simpa only [fenchelBipotential_def, hcy, add_right_comm] using h'
    · rintro ⟨_, hne_top, hle⟩
      cases hcy : fenchelConjugate d f y with
      | bot => exact absurd hcy (hconj_bot y)
      | top =>
        exfalso
        apply hne_top
        rw [fenchelBipotential_def, hcy, EReal.add_top_of_ne_bot (hf_bot x)]
      | coe c =>
        have hfx_top : f x ≠ ⊤ := by
          intro hfx
          exact hne_top (by simp [fenchelBipotential_def, hfx, hcy])
        have hsub : y ∈ subdifferential d f x := by
          rw [mem_subdifferential_iff]
          refine ⟨hf_bot x, hfx_top, fun w ↦ ?_⟩
          have hw := hle w
          simp only [fenchelBipotential_def, hcy] at hw
          rw [add_right_comm] at hw
          exact (ereal_add_coe_le_add_coe_iff c).1 hw
        have heq := (mem_subdifferential_iff_add_fenchelConjugate_eq d).1 hsub
        rwa [hcy] at heq
  · rw [fenchelBipotential_def, mem_subdifferential_iff]
    constructor
    · intro heq
      have hsub : y ∈ subdifferential d f x :=
        (mem_subdifferential_iff_add_fenchelConjugate_eq d).2 heq
      have hsub' : x ∈ subdifferential d.flip (fenchelConjugate d f) y :=
        mem_subdifferential_fenchelConjugate_of_mem_subdifferential d hsub
      rw [mem_subdifferential_iff] at hsub'
      refine ⟨by rw [fenchelBipotential_def, heq]; exact EReal.coe_ne_bot _,
        by rw [fenchelBipotential_def, heq]; exact EReal.coe_ne_top _, fun w ↦ ?_⟩
      cases hfx : f x with
      | bot => exact absurd hfx (hf_bot x)
      | top =>
        rw [hfx, EReal.top_add_of_ne_bot (hconj_bot y)] at heq
        exact absurd heq (EReal.coe_ne_top _).symm
      | coe c =>
        have h' := add_le_add (le_refl (c : EReal)) (hsub'.2.2 w)
        simpa only [fenchelBipotential_def, hfx, add_assoc] using h'
    · rintro ⟨_, hne_top, hle⟩
      cases hfx : f x with
      | bot => exact absurd hfx (hf_bot x)
      | top =>
        exfalso
        apply hne_top
        rw [fenchelBipotential_def, hfx, EReal.top_add_of_ne_bot (hconj_bot y)]
      | coe c =>
        have hcy_top : fenchelConjugate d f y ≠ ⊤ := by
          intro hcy
          exact hne_top (by simp [fenchelBipotential_def, hfx, hcy])
        have hsub' : x ∈ subdifferential d.flip (fenchelConjugate d f) y := by
          rw [mem_subdifferential_iff]
          refine ⟨hconj_bot y, hcy_top, fun w ↦ ?_⟩
          have hw := hle w
          simp only [fenchelBipotential_def, hfx] at hw
          rw [add_comm (c : EReal), add_comm (c : EReal), add_right_comm] at hw
          exact (ereal_add_coe_le_add_coe_iff c).1 hw
        have heq' := (mem_subdifferential_iff_add_fenchelConjugate_eq d.flip).1 hsub'
        rw [hbic, add_comm, LinearMap.flip_apply] at heq'
        rwa [hfx] at heq'

/-- **Likelihood–bipotential equivalence**: for a function `π : E → F → [0, 1]` and a
bilinear pairing `d` with continuous slices, `π` is a likelihood pair if and only if
`likelihoodBipotential d π` is a bipotential with respect to `d`. -/
theorem isLikelihoodPair_iff_isBipotential [TopologicalSpace E] [TopologicalSpace F]
    {d : E →ₗ[ℝ] F →ₗ[ℝ] ℝ}
    (hdL : ∀ y, Continuous (d.flip y)) (hdR : ∀ x, Continuous (d x))
    {π : E → F → ℝ} (hπ : ∀ x y, π x y ∈ Set.Icc (0 : ℝ) 1) :
    IsLikelihoodPair π ↔ IsBipotential d (likelihoodBipotential d π) := by
  have hsub_left (x : E) (y : F) :
      y ∈ subdifferential d (fun w ↦ likelihoodBipotential d π w y) x ↔
        infoContent π x y ≠ ⊤ ∧ ∀ w, infoContent π x y ≤ infoContent π w y := by
    rw [mem_subdifferential_iff]
    constructor
    · rintro ⟨_, htop, hle⟩
      have hItop : infoContent π x y ≠ ⊤ := by
        intro h
        apply htop
        rw [likelihoodBipotential_def, h, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
      refine ⟨hItop, fun w ↦ ?_⟩
      have hw := hle w
      rw [likelihoodBipotential_def, likelihoodBipotential_def, add_assoc, ← EReal.coe_add,
        map_sub, LinearMap.sub_apply, add_sub_cancel] at hw
      exact (ereal_add_coe_le_add_coe_iff (d w y)).1 hw
    · rintro ⟨hItop, hle⟩
      have hIbot := infoContent_ne_bot π x y
      refine ⟨?_, ?_, fun w ↦ ?_⟩
      · rw [likelihoodBipotential_def]
        cases hI : infoContent π x y with
        | bot => exact absurd hI hIbot
        | top => exact absurd hI hItop
        | coe r => rw [← EReal.coe_add]; exact EReal.coe_ne_bot _
      · rw [likelihoodBipotential_def]
        cases hI : infoContent π x y with
        | bot => exact absurd hI hIbot
        | top => exact absurd hI hItop
        | coe r => rw [← EReal.coe_add]; exact EReal.coe_ne_top _
      · rw [likelihoodBipotential_def, likelihoodBipotential_def, add_assoc, ← EReal.coe_add,
          map_sub, LinearMap.sub_apply, add_sub_cancel]
        exact (ereal_add_coe_le_add_coe_iff (d w y)).2 (hle w)
  have hsub_right (x : E) (y : F) :
      x ∈ subdifferential d.flip (fun w ↦ likelihoodBipotential d π x w) y ↔
        infoContent π x y ≠ ⊤ ∧ ∀ w, infoContent π x y ≤ infoContent π x w := by
    rw [mem_subdifferential_iff]
    constructor
    · rintro ⟨_, htop, hle⟩
      have hItop : infoContent π x y ≠ ⊤ := by
        intro h
        apply htop
        rw [likelihoodBipotential_def, h, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
      refine ⟨hItop, fun w ↦ ?_⟩
      have hw := hle w
      rw [likelihoodBipotential_def, likelihoodBipotential_def, add_assoc, ← EReal.coe_add,
        LinearMap.flip_apply, map_sub, add_sub_cancel] at hw
      exact (ereal_add_coe_le_add_coe_iff (d x w)).1 hw
    · rintro ⟨hItop, hle⟩
      have hIbot := infoContent_ne_bot π x y
      refine ⟨?_, ?_, fun w ↦ ?_⟩
      · rw [likelihoodBipotential_def]
        cases hI : infoContent π x y with
        | bot => exact absurd hI hIbot
        | top => exact absurd hI hItop
        | coe r => rw [← EReal.coe_add]; exact EReal.coe_ne_bot _
      · rw [likelihoodBipotential_def]
        cases hI : infoContent π x y with
        | bot => exact absurd hI hIbot
        | top => exact absurd hI hItop
        | coe r => rw [← EReal.coe_add]; exact EReal.coe_ne_top _
      · rw [likelihoodBipotential_def, likelihoodBipotential_def, add_assoc, ← EReal.coe_add,
          LinearMap.flip_apply, map_sub, add_sub_cancel]
        exact (ereal_add_coe_le_add_coe_iff (d x w)).2 (hle w)
  have heq_iff (x : E) (y : F) :
      likelihoodBipotential d π x y = (d x y : EReal) ↔ π x y = 1 := by
    rw [likelihoodBipotential_def, ereal_add_coe_eq_coe_iff, sub_self, EReal.coe_zero,
      infoContent_eq_zero_iff]
  constructor
  · intro hL
    refine ⟨fun y ↦ ?_, fun y ↦ ?_, fun x ↦ ?_, fun x ↦ ?_,
      ⟨fun x y ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_⟩⟩
    · exact convex_epigraph_add_linear (fun x ↦ infoContent π x y) (d.flip y) (hL.convex_left y)
    · exact lowerSemicontinuous_add_continuous_coe (fun x ↦ infoContent_ne_bot π x y)
        (hL.lowerSemicontinuous_left y) (hdL y)
    · exact convex_epigraph_add_linear (fun y ↦ infoContent π x y) (d x) (hL.convex_right x)
    · exact lowerSemicontinuous_add_continuous_coe (fun y ↦ infoContent_ne_bot π x y)
        (hL.lowerSemicontinuous_right x) (hdR x)
    · rw [likelihoodBipotential_def]
      have hnn := infoContent_nonneg_of_le_one (hπ x y).2
      simpa only [zero_add] using add_le_add hnn (le_refl (d x y : EReal))
    · rw [heq_iff, hsub_left]
      exact ⟨fun h1 ↦ ⟨by rw [infoContent_eq_zero_iff.2 h1]; exact EReal.zero_ne_top,
          fun w ↦ by
            rw [infoContent_eq_zero_iff.2 h1]
            exact infoContent_nonneg_of_le_one (hπ w y).2⟩,
        fun ⟨htop, hmin⟩ ↦ hL.max_left_eq_one x y htop hmin⟩
    · rw [heq_iff, hsub_right]
      exact ⟨fun h1 ↦ ⟨by rw [infoContent_eq_zero_iff.2 h1]; exact EReal.zero_ne_top,
          fun w ↦ by
            rw [infoContent_eq_zero_iff.2 h1]
            exact infoContent_nonneg_of_le_one (hπ x w).2⟩,
        fun ⟨htop, hmin⟩ ↦ hL.max_right_eq_one x y htop hmin⟩
  · intro hB
    have hneg_left (y : F) :
        {p : E × ℝ | infoContent π p.1 y ≤ (p.2 : EReal)} =
          {p : E × ℝ | likelihoodBipotential d π p.1 y +
            ((-d.flip y) p.1 : EReal) ≤ (p.2 : EReal)} := by
      ext ⟨x, r⟩
      simp only [Set.mem_ofPred_eq, likelihoodBipotential_def, LinearMap.neg_apply,
        LinearMap.flip_apply, ereal_add_coe_add_neg_coe]
    have hneg_right (x : E) :
        {p : F × ℝ | infoContent π x p.1 ≤ (p.2 : EReal)} =
          {p : F × ℝ | likelihoodBipotential d π x p.1 +
            ((-d x) p.1 : EReal) ≤ (p.2 : EReal)} := by
      ext ⟨y, r⟩
      simp only [Set.mem_ofPred_eq, likelihoodBipotential_def, LinearMap.neg_apply,
        ereal_add_coe_add_neg_coe]
    have hlsc_bot (x : E) (y : F) : likelihoodBipotential d π x y ≠ ⊥ := by
      have hle := hB.toIsWeakBipotential.le_bipotential x y
      intro hbot
      rw [hbot] at hle
      exact (EReal.coe_ne_bot (d x y)) (le_bot_iff.1 hle)
    refine ⟨hπ, fun y ↦ ?_, fun y ↦ ?_, fun x ↦ ?_, fun x ↦ ?_, fun x y htop hmin ↦ ?_,
      fun x y htop hmin ↦ ?_⟩
    · rw [hneg_left y]
      exact convex_epigraph_add_linear (fun x ↦ likelihoodBipotential d π x y)
        (-d.flip y) (hB.convex_left y)
    · have hlsc := lowerSemicontinuous_add_continuous_coe (fun x ↦ hlsc_bot x y)
        (hB.lowerSemicontinuous_left y) (hdL y).neg
      convert hlsc using 1
      funext x
      simp only [likelihoodBipotential_def, Pi.neg_apply, LinearMap.flip_apply,
        ereal_add_coe_add_neg_coe]
    · rw [hneg_right x]
      exact convex_epigraph_add_linear (fun y ↦ likelihoodBipotential d π x y)
        (-d x) (hB.convex_right x)
    · have hlsc := lowerSemicontinuous_add_continuous_coe (fun y ↦ hlsc_bot x y)
        (hB.lowerSemicontinuous_right x) (hdR x).neg
      convert hlsc using 1
      funext y
      simp only [likelihoodBipotential_def, Pi.neg_apply, ereal_add_coe_add_neg_coe]
    · exact (heq_iff x y).1
        ((hB.toIsWeakBipotential.eq_duality_iff_mem_subdifferential_left x y).2
          ((hsub_left x y).2 ⟨htop, hmin⟩))
    · exact (heq_iff x y).1
        ((hB.toIsWeakBipotential.eq_duality_iff_mem_subdifferential_right x y).2
          ((hsub_right x y).2 ⟨htop, hmin⟩))

end Bipotentials

/-! ### Symplectic maximal likelihood and minimal symplectic bipotential -/

namespace SymplecticForm

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Maximal symplectic likelihood `π_max(z', z'') = exp(min 0 (ω(z', z'')))`. -/
@[expose] def maxSymplecticLikelihood (ω : TauCeti.SymplecticForm V) (x y : V) : ℝ :=
  Real.exp (min 0 (ω x y))

/-- Defining formula for `maxSymplecticLikelihood`. -/
theorem maxSymplecticLikelihood_def (ω : TauCeti.SymplecticForm V) (x y : V) :
    maxSymplecticLikelihood ω x y = Real.exp (min 0 (ω x y)) :=
  rfl

/-- `maxSymplecticLikelihood` is strictly positive. -/
theorem maxSymplecticLikelihood_pos (ω : TauCeti.SymplecticForm V) (x y : V) :
    0 < maxSymplecticLikelihood ω x y :=
  Real.exp_pos _

/-- `maxSymplecticLikelihood` is bounded above by `1`. -/
theorem maxSymplecticLikelihood_le_one (ω : TauCeti.SymplecticForm V) (x y : V) :
    maxSymplecticLikelihood ω x y ≤ 1 :=
  Real.exp_le_one_iff.2 (min_le_left _ _)

/-- `maxSymplecticLikelihood ω x y = 1` if and only if `0 ≤ ω x y`. -/
theorem maxSymplecticLikelihood_eq_one_iff (ω : TauCeti.SymplecticForm V) (x y : V) :
    maxSymplecticLikelihood ω x y = 1 ↔ 0 ≤ ω x y := by
  rw [maxSymplecticLikelihood_def, Real.exp_eq_one_iff, min_eq_left_iff]

/-- Collinear vectors `(x, c • x)` have maximal symplectic likelihood `1`. -/
theorem maxSymplecticLikelihood_smul_right (ω : TauCeti.SymplecticForm V) (x : V) (c : ℝ) :
    maxSymplecticLikelihood ω x (c • x) = 1 := by
  rw [maxSymplecticLikelihood_eq_one_iff]
  change 0 ≤ ω.toBilinForm x (c • x)
  rw [map_smul, smul_eq_mul, ω.isAlt.self_eq_zero, mul_zero]

/-- Collinear vectors `(c • y, y)` have maximal symplectic likelihood `1`. -/
theorem maxSymplecticLikelihood_smul_left (ω : TauCeti.SymplecticForm V) (y : V) (c : ℝ) :
    maxSymplecticLikelihood ω (c • y) y = 1 := by
  rw [maxSymplecticLikelihood_eq_one_iff]
  change 0 ≤ ω.toBilinForm (c • y) y
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul, ω.isAlt.self_eq_zero, mul_zero]

/-- Minimal symplectic bipotential `b_ω^{min}(x, y) = max 0 (ω(x, y))`. -/
@[expose] def minimalSymplecticBipotential (ω : TauCeti.SymplecticForm V) (x y : V) : ℝ :=
  max 0 (ω x y)

/-- Defining formula for `minimalSymplecticBipotential`. -/
theorem minimalSymplecticBipotential_def (ω : TauCeti.SymplecticForm V) (x y : V) :
    minimalSymplecticBipotential ω x y = max 0 (ω x y) :=
  rfl

/-- `maxSymplecticLikelihood ω` is a likelihood pair whenever `ω` has continuous right slices. -/
theorem isLikelihoodPair_maxSymplecticLikelihood [TopologicalSpace V]
    (ω : TauCeti.SymplecticForm V) (hωR : ∀ x, Continuous fun y ↦ ω x y) :
    IsLikelihoodPair (maxSymplecticLikelihood ω) := by
  have hωL : ∀ y, Continuous fun x ↦ ω x y := by
    intro y
    have heq : (fun x ↦ ω x y) = fun x ↦ -(ω y x) := by
      funext x
      linarith [ω.neg_eq x y]
    rw [heq]
    exact (hωR y).neg
  have hinfo (x y : V) :
      infoContent (maxSymplecticLikelihood ω) x y = ((max 0 (-ω x y) : ℝ) : EReal) := by
    rw [infoContent_of_pos (maxSymplecticLikelihood_pos ω x y), maxSymplecticLikelihood_def,
      Real.log_exp, EReal.coe_eq_coe_iff]
    rcases le_total 0 (ω x y) with h | h
    · rw [min_eq_left h, max_eq_left (by linarith), neg_zero]
    · rw [min_eq_right h, max_eq_right (by linarith)]
  refine ⟨fun x y ↦ ⟨(maxSymplecticLikelihood_pos ω x y).le,
      maxSymplecticLikelihood_le_one ω x y⟩,
    fun y ↦ ?_, fun y ↦ ?_, fun x ↦ ?_, fun x ↦ ?_,
    fun x y _ hmin ↦ ?_, fun x y _ hmin ↦ ?_⟩
  · intro ⟨x₁, r₁⟩ hx₁ ⟨x₂, r₂⟩ hx₂ a b ha hb hab
    simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, hinfo,
      EReal.coe_le_coe_iff, max_le_iff] at hx₁ hx₂ ⊢
    constructor
    · nlinarith
    · have hlin : ω.toBilinForm (a • x₁ + b • x₂) y =
          a * ω.toBilinForm x₁ y + b * ω.toBilinForm x₂ y := by
        simp [map_add, map_smul, smul_eq_mul]
      rw [hlin]
      nlinarith
  · have heq : (fun x ↦ infoContent (maxSymplecticLikelihood ω) x y) =
        fun x ↦ ((max 0 (-ω x y) : ℝ) : EReal) := funext fun x ↦ hinfo x y
    rw [heq]
    exact (continuous_coe_real_ereal.comp (continuous_const.max (hωL y).neg)).lowerSemicontinuous
  · intro ⟨y₁, r₁⟩ hy₁ ⟨y₂, r₂⟩ hy₂ a b ha hb hab
    simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, hinfo,
      EReal.coe_le_coe_iff, max_le_iff] at hy₁ hy₂ ⊢
    constructor
    · nlinarith
    · have hlin : ω.toBilinForm x (a • y₁ + b • y₂) =
          a * ω.toBilinForm x y₁ + b * ω.toBilinForm x y₂ := by
        simp [map_add, map_smul, smul_eq_mul]
      rw [hlin]
      nlinarith
  · have heq : (fun y ↦ infoContent (maxSymplecticLikelihood ω) x y) =
        fun y ↦ ((max 0 (-ω x y) : ℝ) : EReal) := funext fun y ↦ hinfo x y
    rw [heq]
    exact (continuous_coe_real_ereal.comp (continuous_const.max (hωR x).neg)).lowerSemicontinuous
  · have h0 := hmin 0
    rw [hinfo, hinfo] at h0
    have hω0 : ω 0 y = 0 := by change ω.toBilinForm 0 y = 0; simp
    rw [hω0, neg_zero, max_self, EReal.coe_le_coe_iff, max_le_iff] at h0
    exact (maxSymplecticLikelihood_eq_one_iff ω x y).2 (by linarith)
  · have h0 := hmin 0
    rw [hinfo, hinfo] at h0
    have hω0 : ω x 0 = 0 := by change ω.toBilinForm x 0 = 0; simp
    rw [hω0, neg_zero, max_self, EReal.coe_le_coe_iff, max_le_iff] at h0
    exact (maxSymplecticLikelihood_eq_one_iff ω x y).2 (by linarith)

/-- Equivalence of three characterizations of temperedness for a likelihood pair `π` with respect
to a symplectic form `ω`:
1. `∀ x y, π x y ≤ maxSymplecticLikelihood ω x y`
2. `∀ x y, 0 ≤ likelihoodBipotential ω.toBilinForm π x y`
3. `∀ x y, (minimalSymplecticBipotential ω x y : EReal) ≤
     likelihoodBipotential ω.toBilinForm π x y`
-/
theorem tempered_bipotential_tfae (ω : TauCeti.SymplecticForm V)
    {π : V → V → ℝ} (hπ : ∀ x y, π x y ∈ Set.Icc (0 : ℝ) 1) :
    List.TFAE [
      ∀ x y, π x y ≤ maxSymplecticLikelihood ω x y,
      ∀ x y, 0 ≤ likelihoodBipotential ω.toBilinForm π x y,
      ∀ x y, (minimalSymplecticBipotential ω x y : EReal) ≤
        likelihoodBipotential ω.toBilinForm π x y
    ] := by
  tfae_have 1 → 2 := by
    intro h x y
    rw [likelihoodBipotential_def]
    by_cases hpos : 0 < π x y
    · have hxy := h x y
      rw [maxSymplecticLikelihood_def, ← Real.log_le_iff_le_exp hpos, le_min_iff] at hxy
      rw [infoContent_of_pos hpos, ← EReal.coe_add, ← EReal.coe_zero, EReal.coe_le_coe_iff]
      change 0 ≤ -Real.log (π x y) + ω x y
      linarith [hxy.2]
    · rw [infoContent_of_nonpos (not_lt.1 hpos), EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
      exact le_top
  tfae_have 2 → 3 := by
    intro h x y
    rw [minimalSymplecticBipotential_def]
    rcases max_cases (0 : ℝ) (ω x y) with ⟨hm, _⟩ | ⟨hm, _⟩
    · rw [hm, EReal.coe_zero]
      exact h x y
    · rw [hm, likelihoodBipotential_def]
      have hnn := infoContent_nonneg_of_le_one (hπ x y).2
      simpa only [zero_add] using add_le_add hnn (le_refl (ω x y : EReal))
  tfae_have 3 → 1 := by
    intro h x y
    by_cases hpos : 0 < π x y
    · have hxy := h x y
      rw [minimalSymplecticBipotential_def, likelihoodBipotential_def] at hxy
      have h0 : (0 : EReal) ≤ infoContent π x y + (ω x y : EReal) :=
        le_trans (EReal.coe_le_coe_iff.2 (le_max_left _ _)) hxy
      rw [infoContent_of_pos hpos, ← EReal.coe_add, ← EReal.coe_zero,
        EReal.coe_le_coe_iff] at h0
      rw [maxSymplecticLikelihood_def, ← Real.log_le_iff_le_exp hpos, le_min_iff]
      exact ⟨Real.log_nonpos hpos.le (hπ x y).2, by linarith⟩
    · exact le_trans (not_lt.1 hpos) (maxSymplecticLikelihood_pos ω x y).le
  tfae_finish

end SymplecticForm

/-! ### Topological dual pairs, symplectic form, and symplectic gradients -/

section DualPairAndGrad

variable {Q P : Type*} [AddCommGroup Q] [Module ℝ Q] [AddCommGroup P] [Module ℝ P]

/-- A bilinear pairing `B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ` between topological vector spaces `Q` and `P` is a
*topological dual pair* when its slices are continuous and every continuous linear functional on
`Q` (resp. `P`) is uniquely represented by an element of `P` (resp. `Q`). -/
structure IsTopDualPair [TopologicalSpace Q] [TopologicalSpace P]
    (B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ) : Prop where
  continuous_left : ∀ p : P, Continuous fun q : Q ↦ B q p
  continuous_right : ∀ q : Q, Continuous fun p : P ↦ B q p
  existsUnique_right : ∀ A : Q →L[ℝ] ℝ, ∃! p : P, ∀ q : Q, B q p = A q
  existsUnique_left : ∀ C : P →L[ℝ] ℝ, ∃! q : Q, ∀ p : P, B q p = C p

/-- The underlying bilinear form `((q', p'), (q'', p'')) ↦ B q'' p' - B q' p''` on `Q × P`. -/
@[expose] def dualitySymplecticBilin (B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ) :
    LinearMap.BilinForm ℝ (Q × P) :=
  B.flip.compl₁₂ (LinearMap.snd ℝ Q P) (LinearMap.fst ℝ Q P) -
    B.compl₁₂ (LinearMap.fst ℝ Q P) (LinearMap.snd ℝ Q P)

@[simp]
theorem dualitySymplecticBilin_apply (B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ) (z' z'' : Q × P) :
    dualitySymplecticBilin B z' z'' = B z''.1 z'.2 - B z'.1 z''.2 :=
  rfl

/-- The canonical symplectic form `ω((q', p'), (q'', p'')) = B q'' p' - B q' p''` on `Q × P`. -/
@[expose] def dualitySymplecticForm {B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ} (hB : B.Nondegenerate) :
    SymplecticForm (Q × P) where
  toBilinForm := dualitySymplecticBilin B
  isAlt z := by simp
  nondegenerate := by
    have halt : (dualitySymplecticBilin B).IsAlt := fun z ↦ by simp
    refine (LinearMap.IsAlt.isRefl halt).nondegenerate_iff_separatingLeft.mpr ?_
    rintro ⟨q', p'⟩ h
    have hq : q' = 0 := hB.1 q' fun p'' ↦ by simpa using h (0, p'')
    have hp : p' = 0 := hB.2 p' fun q'' ↦ by simpa using h (q'', 0)
    exact Prod.ext hq hp

@[simp, grind =]
theorem dualitySymplecticForm_apply {B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ} (hB : B.Nondegenerate)
    (z' z'' : Q × P) :
    dualitySymplecticForm hB z' z'' = B z''.1 z'.2 - B z'.1 z''.2 :=
  rfl

/-- `dt ∈ ℝ` is the partial time derivative `∂H/∂t (q, p, t)`. -/
@[expose] def HasPartialT {Q P : Type*} (H : (Q × P) → ℝ → ℝ) (q : Q) (p : P) (t dt : ℝ) :
    Prop :=
  HasDerivAt (fun τ : ℝ ↦ H (q, p) τ) dt t

theorem hasPartialT_def {Q P : Type*} (H : (Q × P) → ℝ → ℝ) (q : Q) (p : P) (t dt : ℝ) :
    HasPartialT H q p t dt ↔ HasDerivAt (fun τ : ℝ ↦ H (q, p) τ) dt t := Iff.rfl

/-- Partial time derivative `∂H/∂t (q, p, t) ∈ ℝ`. -/
@[expose] def partialT {Q P : Type*} (H : (Q × P) → ℝ → ℝ) (q : Q) (p : P) (t : ℝ) : ℝ :=
  deriv (fun τ : ℝ ↦ H (q, p) τ) t

/-- `dp ∈ Q` is the partial derivative `∂H/∂p (q, p, t)` with respect to `B`. -/
@[expose] def HasPartialP (B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ) (H : (Q × P) → ℝ → ℝ)
    (q : Q) (p : P) (t : ℝ) (dp : Q) : Prop :=
  ∀ p' : P, HasDerivAt (fun ε : ℝ ↦ H (q, p + ε • p') t) (B dp p') 0

/-- `dq ∈ P` is the partial derivative `∂H/∂q (q, p, t)` with respect to `B`. -/
@[expose] def HasPartialQ (B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ) (H : (Q × P) → ℝ → ℝ)
    (q : Q) (p : P) (t : ℝ) (dq : P) : Prop :=
  ∀ q' : Q, HasDerivAt (fun ε : ℝ ↦ H (q + ε • q', p) t) (B q' dq) 0

/-- Partial derivative `∂H/∂p (q, p, t) ∈ Q` with respect to `B`. -/
@[expose] def partialP (B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ) (H : (Q × P) → ℝ → ℝ) (q : Q) (p : P) (t : ℝ) :
    Q := by
  classical
  exact if h : ∃ dp : Q, HasPartialP B H q p t dp then Classical.choose h else 0

theorem partialP_def (B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ) (H : (Q × P) → ℝ → ℝ) (q : Q) (p : P) (t : ℝ) :
    partialP B H q p t =
      @dite Q (∃ dp : Q, HasPartialP B H q p t dp) (Classical.propDecidable _)
        (fun h ↦ Classical.choose h) (fun _ ↦ 0) :=
  rfl

/-- Partial derivative `∂H/∂q (q, p, t) ∈ P` with respect to `B`. -/
@[expose] def partialQ (B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ) (H : (Q × P) → ℝ → ℝ) (q : Q) (p : P) (t : ℝ) :
    P := by
  classical
  exact if h : ∃ dq : P, HasPartialQ B H q p t dq then Classical.choose h else 0

theorem partialQ_def (B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ) (H : (Q × P) → ℝ → ℝ) (q : Q) (p : P) (t : ℝ) :
    partialQ B H q p t =
      @dite P (∃ dq : P, HasPartialQ B H q p t dq) (Classical.propDecidable _)
        (fun h ↦ Classical.choose h) (fun _ ↦ 0) :=
  rfl

/-- Symplectic gradient `XH(q, p, t) = (∂H/∂p (q, p, t), -∂H/∂q (q, p, t)) ∈ Q × P`. -/
@[expose] def symplecticGradient (B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ) (H : (Q × P) → ℝ → ℝ)
    (z : Q × P) (t : ℝ) : Q × P :=
  (partialP B H z.1 z.2 t, -partialQ B H z.1 z.2 t)

/-- Chain-rule regularity of `H` along `c` with velocity `dc` at time `t`. -/
@[expose] def HasHamiltonianChainRule (B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ) (H : (Q × P) → ℝ → ℝ)
    (c dc : ℝ → Q × P) (t : ℝ) : Prop :=
  HasDerivAt (fun τ : ℝ ↦ H (c τ) τ)
    (partialT H (c t).1 (c t).2 t +
      (B (partialP B H (c t).1 (c t).2 t) (dc t).2 +
        B (dc t).1 (partialQ B H (c t).1 (c t).2 t))) t

theorem hasHamiltonianChainRule_def (B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ) (H : (Q × P) → ℝ → ℝ)
    (c dc : ℝ → Q × P) (t : ℝ) :
    HasHamiltonianChainRule B H c dc t ↔
      HasDerivAt (fun τ : ℝ ↦ H (c τ) τ)
        (partialT H (c t).1 (c t).2 t +
          (B (partialP B H (c t).1 (c t).2 t) (dc t).2 +
            B (dc t).1 (partialQ B H (c t).1 (c t).2 t))) t := Iff.rfl

/-- Hamiltonian evolution curve `c'(t) = XH(c(t), t)` on `s ⊆ ℝ`. -/
@[expose] def IsHamiltonianCurve [TopologicalSpace Q] [ContinuousSMul ℝ Q]
    [TopologicalSpace P] [ContinuousSMul ℝ P]
    (B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ) (H : (Q × P) → ℝ → ℝ) (c : ℝ → Q × P) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, HasDerivAt c (symplecticGradient B H (c t) t) t

end DualPairAndGrad

/-! ### Likelihoods, polars, bipotentials, and dissipative dynamics -/

section LikelihoodsAndDynamics

variable {Q P : Type*} [AddCommGroup Q] [Module ℝ Q] [AddCommGroup P] [Module ℝ P]

/-- Maximal likelihood `π_max(z', z'') = exp(min 0 (ω(z', z'')))` on `Q × P`. -/
@[expose] def maxLikelihood {B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ} (hB : B.Nondegenerate)
    (z' z'' : Q × P) : ℝ :=
  SymplecticForm.maxSymplecticLikelihood (dualitySymplecticForm hB) z' z''

/-- Information content `I(z, z', z'') = -ln π(z, z', z'') ∈ [0, +∞]`. -/
@[expose] def infoContent3 {Q P : Type*}
    (π : (Q × P) → (Q × P) → (Q × P) → ℝ) (z z' z'' : Q × P) : EReal :=
  infoContent (π z) z' z''

/-- Likelihood function `π : (Q × P)³ → [0, 1]`. -/
@[expose] def IsLikelihood [TopologicalSpace Q] [TopologicalSpace P]
    (π : (Q × P) → (Q × P) → (Q × P) → ℝ) : Prop :=
  ∀ z : Q × P, IsLikelihoodPair (π z)

/-- Tempered likelihood function `π(z, z', z'') ≤ π_max(z', z'')`. -/
@[expose] def IsTemperedLikelihood [TopologicalSpace Q] [TopologicalSpace P]
    {B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ} (hB : B.Nondegenerate)
    (π : (Q × P) → (Q × P) → (Q × P) → ℝ) : Prop :=
  IsLikelihood π ∧ ∀ z z' z'' : Q × P, π z z' z'' ≤ maxLikelihood hB z' z''

/-- Left subgradient `∂_d^L f (q, p)` with respect to `d`. -/
@[expose] def leftSubgradient (d : (Q × P) →ₗ[ℝ] (Q × P) →ₗ[ℝ] ℝ)
    (f : (Q × P) → EReal) (z : Q × P) : Set (Q × P) :=
  subdifferential d.flip f z

/-- Left polar `f^{*L}_d(z'') = sup_{z'} (d(z'', z') - f(z'))` with respect to `d`. -/
@[expose] def leftPolar (d : (Q × P) →ₗ[ℝ] (Q × P) →ₗ[ℝ] ℝ)
    (f : (Q × P) → EReal) (z'' : Q × P) : EReal :=
  fenchelConjugate d.flip f z''

/-- Right subgradient `∂_d^R f (q, p)` with respect to `d`. -/
@[expose] def rightSubgradient (d : (Q × P) →ₗ[ℝ] (Q × P) →ₗ[ℝ] ℝ)
    (f : (Q × P) → EReal) (z : Q × P) : Set (Q × P) :=
  subdifferential d f z

/-- Right polar `f^{*R}_d(z'') = sup_{z'} (d(z', z'') - f(z'))` with respect to `d`. -/
@[expose] def rightPolar (d : (Q × P) →ₗ[ℝ] (Q × P) →ₗ[ℝ] ℝ)
    (f : (Q × P) → EReal) (z'' : Q × P) : EReal :=
  fenchelConjugate d f z''

/-- Helper converting `exp(d(z', z'') - a - b)` on `EReal` to `[0, 1]`. -/
@[expose] def expNegGap (r : ℝ) (a b : EReal) : ℝ :=
  if _ : a = ⊤ then 0 else if _ : b = ⊤ then 0 else Real.exp (r - a.toReal - b.toReal)

theorem expNegGap_def (r : ℝ) (a b : EReal) :
    expNegGap r a b =
      if _ : a = ⊤ then 0 else if _ : b = ⊤ then 0 else Real.exp (r - a.toReal - b.toReal) := rfl

/-- Right separable likelihood `π^R_f(z, z', z'') = exp(d(z', z'') - f(z') - f^{*R}_d(z''))`. -/
@[expose] def sepRightLikelihood (d : (Q × P) →ₗ[ℝ] (Q × P) →ₗ[ℝ] ℝ)
    (f : (Q × P) → EReal) (_ z' z'' : Q × P) : ℝ :=
  expNegGap (d z' z'') (f z') (rightPolar d f z'')

/-- Left separable likelihood `π^L_f(z, z', z'') = exp(d(z', z'') - f^{*L}_d(z') - f(z''))`. -/
@[expose] def sepLeftLikelihood (d : (Q × P) →ₗ[ℝ] (Q × P) →ₗ[ℝ] ℝ)
    (f : (Q × P) → EReal) (_ z' z'' : Q × P) : ℝ :=
  expNegGap (d z' z'') (leftPolar d f z') (f z'')

/-- Separable bipotential `b_f(z', z'') = f(z') + f^{*R}_d(z'')`. -/
@[expose] def separableBipotential (d : (Q × P) →ₗ[ℝ] (Q × P) →ₗ[ℝ] ℝ)
    (f : (Q × P) → EReal) (z' z'' : Q × P) : EReal :=
  fenchelBipotential d f z' z''

/-- Bipotential `b_d(z, z', z'') = I(z, z', z'') + d(z', z'')` associated to `π` and `d`. -/
@[expose] def bipotentialOf (d : (Q × P) →ₗ[ℝ] (Q × P) →ₗ[ℝ] ℝ)
    (π : (Q × P) → (Q × P) → (Q × P) → ℝ) (z z' z'' : Q × P) : EReal :=
  likelihoodBipotential d (π z) z' z''

/-- Symplectic bipotential `b_ω^π(z, z', z'') = I(z, z', z'') + ω(z', z'')`. -/
@[expose] def sympBipotential {B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ} (hB : B.Nondegenerate)
    (π : (Q × P) → (Q × P) → (Q × P) → ℝ) (z z' z'' : Q × P) : EReal :=
  bipotentialOf (dualitySymplecticForm hB).toBilinForm π z z' z''

/-- Minimal symplectic bipotential `b_ω^{min}(z', z'') = max 0 (ω(z', z''))`. -/
@[expose] def minSympBipotential {B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ} (hB : B.Nondegenerate)
    (z' z'' : Q × P) : ℝ :=
  SymplecticForm.minimalSymplecticBipotential (dualitySymplecticForm hB) z' z''

/-- Solution `(c, η)` of the dissipative Hamiltonian system on `[0, T]` with `c(0) = z₀`. -/
@[expose] def IsDissipativeSolution [TopologicalSpace Q] [ContinuousSMul ℝ Q]
    [TopologicalSpace P] [ContinuousSMul ℝ P]
    (B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ) (H : (Q × P) → ℝ → ℝ)
    (π : (Q × P) → (Q × P) → (Q × P) → ℝ)
    (z₀ : Q × P) (T : ℝ) (c η : ℝ → Q × P) : Prop :=
  c 0 = z₀ ∧
    (∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt c (symplecticGradient B H (c t) t + η t) t) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) T, π (c t) (symplecticGradient B H (c t) t + η t) (η t) = 1)

/-- Gap set `Gap(z, t) = {z'' | z'' ∈ ∂_d^R b_d(z, ·, z'')(z'' + XH(z, t))}`. -/
@[expose] def gapSet (B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ) (H : (Q × P) → ℝ → ℝ)
    (d : (Q × P) →ₗ[ℝ] (Q × P) →ₗ[ℝ] ℝ)
    (π : (Q × P) → (Q × P) → (Q × P) → ℝ) (z : Q × P) (t : ℝ) : Set (Q × P) :=
  {z'' : Q × P |
    z'' ∈ rightSubgradient d (fun w ↦ bipotentialOf d π z w z'')
      (z'' + symplecticGradient B H z t)}

/-- Extended-real dissipation functional `Diss^π(c, 0, t)` in `EReal`. -/
@[expose] def dissipationFunctional {B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ} (hB : B.Nondegenerate)
    (H : (Q × P) → ℝ → ℝ) (π : (Q × P) → (Q × P) → (Q × P) → ℝ)
    (c dc : ℝ → Q × P) (t : ℝ) : EReal :=
  ((∫⁻ τ in Set.Ioc (0 : ℝ) t,
      (sympBipotential hB π (c τ) (dc τ) (dc τ - symplecticGradient B H (c τ) τ)).toENNReal :
    ENNReal) : EReal)

theorem dissipationFunctional_def {B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ} (hB : B.Nondegenerate)
    (H : (Q × P) → ℝ → ℝ) (π : (Q × P) → (Q × P) → (Q × P) → ℝ)
    (c dc : ℝ → Q × P) (t : ℝ) :
    dissipationFunctional hB H π c dc t =
      ((∫⁻ τ in Set.Ioc (0 : ℝ) t,
        (sympBipotential hB π (c τ) (dc τ) (dc τ - symplecticGradient B H (c τ) τ)).toENNReal :
      ENNReal) : EReal) := rfl

/-- Real-valued Bochner integral form of the dissipation functional on `[0, t]`. -/
@[expose] def realDissipationFunctional {B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ} (hB : B.Nondegenerate)
    (H : (Q × P) → ℝ → ℝ) (π : (Q × P) → (Q × P) → (Q × P) → ℝ)
    (c dc : ℝ → Q × P) (t : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..t,
    (sympBipotential hB π (c τ) (dc τ) (dc τ - symplecticGradient B H (c τ) τ)).toReal

theorem realDissipationFunctional_def {B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ} (hB : B.Nondegenerate)
    (H : (Q × P) → ℝ → ℝ) (π : (Q × P) → (Q × P) → (Q × P) → ℝ)
    (c dc : ℝ → Q × P) (t : ℝ) :
    realDissipationFunctional hB H π c dc t =
      ∫ τ in (0 : ℝ)..t,
        (sympBipotential hB π (c τ) (dc τ) (dc τ - symplecticGradient B H (c τ) τ)).toReal := rfl

/-- Extended-real information content gap functional `G(c, 0, t)` in `EReal`. -/
@[expose] def infoContentGap (B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ)
    (H : (Q × P) → ℝ → ℝ) (π : (Q × P) → (Q × P) → (Q × P) → ℝ)
    (c dc : ℝ → Q × P) (t : ℝ) : EReal :=
  ((∫⁻ τ in Set.Ioc (0 : ℝ) t,
      (infoContent3 π (c τ) (dc τ) (dc τ - symplecticGradient B H (c τ) τ)).toENNReal :
    ENNReal) : EReal)

theorem infoContentGap_def (B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ)
    (H : (Q × P) → ℝ → ℝ) (π : (Q × P) → (Q × P) → (Q × P) → ℝ)
    (c dc : ℝ → Q × P) (t : ℝ) :
    infoContentGap B H π c dc t =
      ((∫⁻ τ in Set.Ioc (0 : ℝ) t,
        (infoContent3 π (c τ) (dc τ) (dc τ - symplecticGradient B H (c τ) τ)).toENNReal :
      ENNReal) : EReal) := rfl

end LikelihoodsAndDynamics

end Papers.arxiv_2304_14158

end
