module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masato Kimura, Takeshi Takaishi, Yoshimi
   Tanaka, "What is the physical origin of the gradient flow structure of variational fracture
   models?", arXiv:2311.00730, https://arxiv.org/abs/2311.00730. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Geometry.Euclidean.Volume.Measure

/-!
# Positive-Part Complementarity, Admissible Cracks, Crack Evolutions, and Crack Paths

Foundational algebraic, geometric-measure-theoretic, and topological definitions and theorems for
variational and velocity-dependent brittle fracture on Euclidean domains
`EuclideanSpace ℝ (Fin d)`:

1. **Positive-part complementarity**: the real positive part `posPart` (`(c)_+ := max c 0`), its
   order and `1`-Lipschitz properties, Karush–Kuhn–Tucker complementarity equivalences
   (`eq_posPart_sub_iff`, `eq_posPart_iff`), and quadratic dissipation identities
   (`mul_eq_sq_of_eq_posPart`, `mul_eq_smul_sq_of_smul_eq_posPart`).
2. **Normalized Euclidean Hausdorff crack measure and admissible crack sets**: equality of
   one-dimensional normalized Euclidean Hausdorff measure `μHE[1]` and raw Hausdorff measure
   `μH[1]` (`euclideanHausdorffMeasure_one_eq_hausdorffMeasure`), admissible crack families
   `admissibleCracks` and `connectedAdmissibleCracks` in a domain `Ω ⊆ EuclideanSpace ℝ (Fin d)`
   away from a Dirichlet boundary `ΓD`, the `(d - 1)`-dimensional crack measure `crackMeasure`,
   and Lebesgue nullity of admissible cracks (`volume_eq_zero_of_mem_admissibleCracks`).
3. **Crack evolutions and crack-path reparametrization**: `IsCrackEvolution`,
   `IsContinuousCrackEvolution`, `IsCrackPath`, and `IsCrackPathOn`, together with existence and
   uniqueness of the arc-length/area-parametrized crack path associated to any continuous crack
   evolution (`existsUnique_isCrackPathOn_of_isContinuousCrackEvolution`,
   `exists_isCrackPath_of_isContinuousCrackEvolution`, `eqOn_of_isCrackPath_of_forall_eq`).
4. **Planar slit-crack benchmark geometry**: explicit two-dimensional rectangular domain
   `planarRect`, top-and-bottom Dirichlet boundary `planarTopBottom`, rectilinear slit family
   `planarSlit` separating connected interior slits (`ℓ < 2`) from the domain-disconnecting
   through-crack (`ℓ = 2`), and a continuous crack evolution `planarArrestPropagationEvolution`
   exhibiting an arrest plateau followed by active propagation.

## Main declarations

- `Papers.arxiv_2311_00730.posPart`, `Papers.arxiv_2311_00730.posPart_def`,
  `Papers.arxiv_2311_00730.posPart_zero`, `Papers.arxiv_2311_00730.posPart_nonneg`,
  `Papers.arxiv_2311_00730.le_posPart`, `Papers.arxiv_2311_00730.posPart_eq_self`,
  `Papers.arxiv_2311_00730.posPart_eq_zero`, `Papers.arxiv_2311_00730.posPart_mono`,
  `Papers.arxiv_2311_00730.lipschitzWith_posPart`, `Papers.arxiv_2311_00730.continuous_posPart`,
  `Papers.arxiv_2311_00730.eq_posPart_iff`, `Papers.arxiv_2311_00730.eq_posPart_sub_iff`,
  `Papers.arxiv_2311_00730.mul_eq_sq_of_eq_posPart`,
  `Papers.arxiv_2311_00730.mul_eq_smul_sq_of_smul_eq_posPart`.
- `Papers.arxiv_2311_00730.euclideanHausdorffMeasure_one_eq_hausdorffMeasure`,
  `Papers.arxiv_2311_00730.admissibleCracks`,
  `Papers.arxiv_2311_00730.connectedAdmissibleCracks`,
  `Papers.arxiv_2311_00730.crackMeasure`,
  `Papers.arxiv_2311_00730.ofReal_crackMeasure_of_lt_top`,
  `Papers.arxiv_2311_00730.ofReal_crackMeasure_of_mem_admissibleCracks`,
  `Papers.arxiv_2311_00730.crackMeasure_mono`,
  `Papers.arxiv_2311_00730.crackMeasure_mono_of_mem_admissibleCracks`,
  `Papers.arxiv_2311_00730.crackMeasure_eq_iff_measure_eq`,
  `Papers.arxiv_2311_00730.volume_eq_zero_of_mem_admissibleCracks`.
- `Papers.arxiv_2311_00730.IsCrackEvolution`,
  `Papers.arxiv_2311_00730.IsContinuousCrackEvolution`,
  `Papers.arxiv_2311_00730.IsContinuousCrackEvolution.toIsCrackEvolution`,
  `Papers.arxiv_2311_00730.IsContinuousCrackEvolution.continuousOn_crackMeasure`,
  `Papers.arxiv_2311_00730.IsCrackPath`, `Papers.arxiv_2311_00730.IsCrackPathOn`,
  `Papers.arxiv_2311_00730.isCrackPathOn_restrict_iff`,
  `Papers.arxiv_2311_00730.crackPathOfEvolution`,
  `Papers.arxiv_2311_00730.IsCrackEvolution.crackMeasure_le`,
  `Papers.arxiv_2311_00730.IsCrackEvolution.crackMeasure_mem_Icc`,
  `Papers.arxiv_2311_00730.IsContinuousCrackEvolution.image_crackMeasure_Icc`,
  `Papers.arxiv_2311_00730.isCrackPath_crackPathOfEvolution`,
  `Papers.arxiv_2311_00730.existsUnique_isCrackPathOn_of_isContinuousCrackEvolution`,
  `Papers.arxiv_2311_00730.exists_isCrackPath_of_isContinuousCrackEvolution`,
  `Papers.arxiv_2311_00730.eqOn_of_isCrackPath_of_forall_eq`.
- `Papers.arxiv_2311_00730.planarRect`, `Papers.arxiv_2311_00730.planarTopBottom`,
  `Papers.arxiv_2311_00730.planarSlit`,
  `Papers.arxiv_2311_00730.crackMeasure_planarSlit_eq_min`,
  `Papers.arxiv_2311_00730.crackMeasure_planarSlit`,
  `Papers.arxiv_2311_00730.planarSlit_mem_admissibleCracks`,
  `Papers.arxiv_2311_00730.planarSlit_mem_connectedAdmissibleCracks`,
  `Papers.arxiv_2311_00730.planarSlit_two_mem_admissibleCracks`,
  `Papers.arxiv_2311_00730.planarSlit_two_notMem_connectedAdmissibleCracks`,
  `Papers.arxiv_2311_00730.isCrackPath_planarSlit`,
  `Papers.arxiv_2311_00730.isCrackPathOn_planarSlit`,
  `Papers.arxiv_2311_00730.planarArrestPropagationEvolution`,
  `Papers.arxiv_2311_00730.isContinuousCrackEvolution_planarArrestPropagationEvolution`,
  `Papers.arxiv_2311_00730.eqOn_crackPathOfEvolution_planarArrestPropagationEvolution`.

## Source correspondence

- `V-dep-Gc-v7.tex` (`arXiv:2311.00730`):
  - Appendix A: positive part `(c)_+ := max(c, 0)` and `\label{lemabc}`
    (`\eqref{ab+}`, `\eqref{ac+}`).
  - Section 2.1 and Appendix B: admissible
    crack classes `\mathcal{C}` and `\mathcal{C}_0`, crack measure `|\Sigma| :=
    \mathcal{H}^{d-1}(\Sigma)`, and
    `\label{prop:crackPathProp}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_00730

open MeasureTheory
open scoped ENNReal

/-! ### 1. Positive Part and Complementarity -/

/-- The positive part `(c)_+ := max c 0` of a real number `c`. -/
noncomputable def posPart (c : ℝ) : ℝ := max c 0

/-- Unfolding identity for `posPart`. -/
theorem posPart_def (c : ℝ) : posPart c = max c 0 := by rfl

@[simp high, grind =]
theorem posPart_zero : posPart 0 = 0 := max_self 0

/-- The positive part of any real number is nonnegative. -/
theorem posPart_nonneg (c : ℝ) : 0 ≤ posPart c := le_max_right c 0

/-- Every real number is bounded above by its positive part. -/
theorem le_posPart (c : ℝ) : c ≤ posPart c := le_max_left c 0

@[simp]
theorem posPart_eq_self {c : ℝ} (hc : 0 ≤ c) : posPart c = c := max_eq_left hc

@[simp]
theorem posPart_eq_zero {c : ℝ} (hc : c ≤ 0) : posPart c = 0 := max_eq_right hc

/-- `posPart` is monotone on `ℝ`. -/
theorem posPart_mono : Monotone posPart := fun _ _ h ↦ max_le_max_right 0 h

/-- `posPart` is `1`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_posPart : LipschitzWith 1 posPart := by
  have heq : posPart = fun c : ℝ ↦ max c 0 := rfl
  rw [heq]
  simpa using (LipschitzWith.id (α := ℝ)).max (LipschitzWith.const 0)

/-- `posPart` is continuous on `ℝ`. -/
theorem continuous_posPart : Continuous posPart := lipschitzWith_posPart.continuous

/-- Complementarity characterization of `a = posPart c`: a real number `a` equals `max c 0` if and
only if `0 ≤ a`, `c ≤ a`, and `a * (a - c) = 0`. -/
theorem eq_posPart_iff {a c : ℝ} :
    a = posPart c ↔ 0 ≤ a ∧ c ≤ a ∧ a * (a - c) = 0 := by
  rw [posPart_def]
  constructor
  · intro h
    refine ⟨h ▸ le_max_right c 0, h ▸ le_max_left c 0, ?_⟩
    rcases le_total 0 c with hc | hc
    · rw [max_eq_left hc] at h
      simp [h]
    · rw [max_eq_right hc] at h
      simp [h]
  · rintro ⟨ha0, hca, hmul⟩
    rcases mul_eq_zero.mp hmul with rfl | hac
    · exact (max_eq_right hca).symm
    · have hac_eq : a = c := sub_eq_zero.mp hac
      subst hac_eq
      exact (max_eq_left ha0).symm

/-- Complementarity characterization of `a = posPart (a - b)`: for real numbers `a` and `b`,
`a = max (a - b) 0` holds if and only if `0 ≤ a`, `0 ≤ b`, and `a * b = 0`. -/
theorem eq_posPart_sub_iff {a b : ℝ} :
    a = posPart (a - b) ↔ 0 ≤ a ∧ 0 ≤ b ∧ a * b = 0 := by
  rw [eq_posPart_iff]
  constructor <;> rintro ⟨h1, h2, h3⟩
  · refine ⟨h1, by linarith, ?_⟩
    linear_combination h3
  · refine ⟨h1, by linarith, ?_⟩
    linear_combination h3

/-- If `a = posPart c`, then `a * c = a ^ 2`. -/
theorem mul_eq_sq_of_eq_posPart {a c : ℝ} (h : a = posPart c) :
    a * c = a ^ 2 := by
  have ⟨_, _, hmul⟩ := eq_posPart_iff.mp h
  linear_combination -hmul

/-- If `0 < α` and `α * v = posPart c`, then `c * v = α * v ^ 2`. -/
theorem mul_eq_smul_sq_of_smul_eq_posPart {α v c : ℝ} (hα : 0 < α) (h : α * v = posPart c) :
    c * v = α * v ^ 2 := by
  have hsq := mul_eq_sq_of_eq_posPart h
  apply mul_left_cancel₀ hα.ne'
  linear_combination hsq

/-! ### 2. Normalized Euclidean Hausdorff Measure and Admissible Cracks -/

/-- On any Borel extended metric space, the one-dimensional normalized Euclidean Hausdorff measure
`μHE[1]` coincides with the raw one-dimensional Hausdorff measure `μH[1]`. -/
theorem euclideanHausdorffMeasure_one_eq_hausdorffMeasure {X : Type*} [EMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] :
    (μHE[1] : Measure X) = μH[1] := by
  have hℝ : (μHE[1] : Measure ℝ) = μH[1] := by
    rw [hausdorffMeasure_real, ← InnerProductSpace.euclideanHausdorffMeasure_eq_volume,
      Module.finrank_self]
  have hreal : (μH[((1 : ℕ) : ℝ)] : Measure ℝ) = volume := by
    rw [Nat.cast_one, hausdorffMeasure_real]
  have hc :
      Measure.addHaarScalarFactor (volume : Measure (EuclideanSpace ℝ (Fin 1)))
        μH[((1 : ℕ) : ℝ)] = 1 := by
    have h := congr($hℝ (Set.Icc (0 : ℝ) 1))
    rw [Measure.euclideanHausdorffMeasure_def, smul_apply, hreal, hausdorffMeasure_real] at h
    simpa using h
  rw [Measure.euclideanHausdorffMeasure_def, hc, one_smul, Nat.cast_one]

/-- The family of admissible cracks in a domain `Ω ⊆ EuclideanSpace ℝ (Fin d)` relative to a
Dirichlet boundary part `ΓD`: subsets `S ⊆ Ω` such that `Ω \ S` is open, `closure S` is disjoint
from `closure ΓD`, and `μHE[d - 1] S < ⊤`. -/
def admissibleCracks {d : ℕ} (Ω ΓD : Set (EuclideanSpace ℝ (Fin d))) :
    Set (Set (EuclideanSpace ℝ (Fin d))) :=
  {S | S ⊆ Ω ∧ IsOpen (Ω \ S) ∧ Disjoint (closure S) (closure ΓD) ∧ μHE[d - 1] S < ⊤}

/-- Unfolding identity for `admissibleCracks`. -/
theorem admissibleCracks_def {d : ℕ} (Ω ΓD : Set (EuclideanSpace ℝ (Fin d))) :
    admissibleCracks Ω ΓD =
      {S | S ⊆ Ω ∧ IsOpen (Ω \ S) ∧ Disjoint (closure S) (closure ΓD) ∧ μHE[d - 1] S < ⊤} := by rfl

@[simp, grind =]
theorem mem_admissibleCracks_iff {d : ℕ} {Ω ΓD S : Set (EuclideanSpace ℝ (Fin d))} :
    S ∈ admissibleCracks Ω ΓD ↔
      S ⊆ Ω ∧ IsOpen (Ω \ S) ∧ Disjoint (closure S) (closure ΓD) ∧ μHE[d - 1] S < ⊤ := by rfl

/-- The family of admissible cracks `S ∈ admissibleCracks Ω ΓD` whose cracked domain `Ω \ S` is
connected. -/
def connectedAdmissibleCracks {d : ℕ} (Ω ΓD : Set (EuclideanSpace ℝ (Fin d))) :
    Set (Set (EuclideanSpace ℝ (Fin d))) :=
  {S | S ∈ admissibleCracks Ω ΓD ∧ IsConnected (Ω \ S)}

/-- Unfolding identity for `connectedAdmissibleCracks`. -/
theorem connectedAdmissibleCracks_def {d : ℕ} (Ω ΓD : Set (EuclideanSpace ℝ (Fin d))) :
    connectedAdmissibleCracks Ω ΓD =
      {S | S ∈ admissibleCracks Ω ΓD ∧ IsConnected (Ω \ S)} := by rfl

@[simp, grind =]
theorem mem_connectedAdmissibleCracks_iff {d : ℕ} {Ω ΓD S : Set (EuclideanSpace ℝ (Fin d))} :
    S ∈ connectedAdmissibleCracks Ω ΓD ↔ S ∈ admissibleCracks Ω ΓD ∧ IsConnected (Ω \ S) := by rfl

/-- Every connected-complement admissible crack is an admissible crack. -/
theorem connectedAdmissibleCracks_subset_admissibleCracks {d : ℕ}
    (Ω ΓD : Set (EuclideanSpace ℝ (Fin d))) :
    connectedAdmissibleCracks Ω ΓD ⊆ admissibleCracks Ω ΓD := fun _ h ↦ h.1

/-- The real-valued `(d - 1)`-dimensional Euclidean Hausdorff measure `(μHE[d - 1] S).toReal` of a
crack `S ⊆ EuclideanSpace ℝ (Fin d)`. -/
noncomputable def crackMeasure {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  (μHE[d - 1] S).toReal

/-- Unfolding identity for `crackMeasure`. -/
theorem crackMeasure_def {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d))) :
    crackMeasure S = (μHE[d - 1] S).toReal := by rfl

@[simp]
theorem crackMeasure_empty {d : ℕ} :
    crackMeasure (∅ : Set (EuclideanSpace ℝ (Fin d))) = 0 := by simp [crackMeasure]

/-- `crackMeasure` is always nonnegative. -/
theorem crackMeasure_nonneg {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d))) :
    0 ≤ crackMeasure S := ENNReal.toReal_nonneg

/-- If `μHE[d - 1] S < ⊤`, `ENNReal.ofReal (crackMeasure S)` recovers `μHE[d - 1] S`. -/
theorem ofReal_crackMeasure_of_lt_top {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : μHE[d - 1] S < ⊤) :
    ENNReal.ofReal (crackMeasure S) = μHE[d - 1] S :=
  ENNReal.ofReal_toReal hS.ne

/-- For any admissible crack `S ∈ admissibleCracks Ω ΓD`, `ENNReal.ofReal (crackMeasure S)`
recovers `μHE[d - 1] S`. -/
theorem ofReal_crackMeasure_of_mem_admissibleCracks {d : ℕ}
    {Ω ΓD S : Set (EuclideanSpace ℝ (Fin d))} (hS : S ∈ admissibleCracks Ω ΓD) :
    ENNReal.ofReal (crackMeasure S) = μHE[d - 1] S :=
  ofReal_crackMeasure_of_lt_top hS.2.2.2

/-- Monotonicity of `crackMeasure` under set inclusion when the larger set has finite
`(d - 1)`-dimensional Euclidean Hausdorff measure. -/
theorem crackMeasure_mono {d : ℕ} {S₁ S₂ : Set (EuclideanSpace ℝ (Fin d))}
    (hsub : S₁ ⊆ S₂) (hfin : μHE[d - 1] S₂ < ⊤) :
    crackMeasure S₁ ≤ crackMeasure S₂ :=
  ENNReal.toReal_mono hfin.ne (measure_mono hsub)

/-- Monotonicity of `crackMeasure` when the larger set is an admissible crack. -/
theorem crackMeasure_mono_of_mem_admissibleCracks {d : ℕ}
    {Ω ΓD S₁ S₂ : Set (EuclideanSpace ℝ (Fin d))}
    (hsub : S₁ ⊆ S₂) (hS₂ : S₂ ∈ admissibleCracks Ω ΓD) :
    crackMeasure S₁ ≤ crackMeasure S₂ :=
  crackMeasure_mono hsub hS₂.2.2.2

/-- Two sets of finite `(d - 1)`-dimensional Euclidean Hausdorff measure have equal `crackMeasure`
if and only if their `μHE[d - 1]` measures are equal. -/
theorem crackMeasure_eq_iff_measure_eq {d : ℕ} {S₁ S₂ : Set (EuclideanSpace ℝ (Fin d))}
    (h₁ : μHE[d - 1] S₁ < ⊤) (h₂ : μHE[d - 1] S₂ < ⊤) :
    crackMeasure S₁ = crackMeasure S₂ ↔ μHE[d - 1] S₁ = μHE[d - 1] S₂ :=
  ENNReal.toReal_eq_toReal_iff' h₁.ne h₂.ne

/-- In positive ambient dimension `d`, every admissible crack `S ∈ admissibleCracks Ω ΓD` has zero
`d`-dimensional Lebesgue volume. -/
theorem volume_eq_zero_of_mem_admissibleCracks {d : ℕ} [NeZero d]
    {Ω ΓD S : Set (EuclideanSpace ℝ (Fin d))} (hS : S ∈ admissibleCracks Ω ΓD) :
    volume S = 0 := by
  have hd : d - 1 < d := Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne d)) zero_lt_one
  rw [← EuclideanSpace.euclideanHausdorffMeasure_eq_volume d]
  exact (Measure.euclideanHausdorffMeasure_zero_or_top hd S).resolve_right hS.2.2.2.ne

/-! ### 3. Crack Evolution, Crack Path, and Reparametrization -/

/-- A time-indexed family `S : ℝ → Set (EuclideanSpace ℝ (Fin d))` is a crack evolution in `(Ω, ΓD)`
on `[t₀, t₁]` if `S t ∈ connectedAdmissibleCracks Ω ΓD` for `t ∈ [t₀, t₁)`,
`S t₁ ∈ admissibleCracks Ω ΓD`, `S` is monotone under inclusion on `[t₀, t₁]`, and equality of
`(d - 1)`-dimensional Hausdorff measures on `[t₀, t₁]` implies equality of crack sets. -/
def IsCrackEvolution {d : ℕ} (Ω ΓD : Set (EuclideanSpace ℝ (Fin d))) (t₀ t₁ : ℝ)
    (S : ℝ → Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  (∀ t ∈ Set.Ico t₀ t₁, S t ∈ connectedAdmissibleCracks Ω ΓD) ∧
    S t₁ ∈ admissibleCracks Ω ΓD ∧
    (∀ ⦃t t' : ℝ⦄, t ∈ Set.Icc t₀ t₁ → t' ∈ Set.Icc t₀ t₁ → t ≤ t' → S t ⊆ S t') ∧
    (∀ ⦃t t' : ℝ⦄, t ∈ Set.Icc t₀ t₁ → t' ∈ Set.Icc t₀ t₁ →
      μHE[d - 1] (S t) = μHE[d - 1] (S t') → S t = S t')

/-- Unfolding identity for `IsCrackEvolution`. -/
theorem isCrackEvolution_def {d : ℕ} (Ω ΓD : Set (EuclideanSpace ℝ (Fin d))) (t₀ t₁ : ℝ)
    (S : ℝ → Set (EuclideanSpace ℝ (Fin d))) :
    IsCrackEvolution Ω ΓD t₀ t₁ S =
      ((∀ t ∈ Set.Ico t₀ t₁, S t ∈ connectedAdmissibleCracks Ω ΓD) ∧
        S t₁ ∈ admissibleCracks Ω ΓD ∧
        (∀ ⦃t t' : ℝ⦄, t ∈ Set.Icc t₀ t₁ → t' ∈ Set.Icc t₀ t₁ → t ≤ t' → S t ⊆ S t') ∧
        (∀ ⦃t t' : ℝ⦄, t ∈ Set.Icc t₀ t₁ → t' ∈ Set.Icc t₀ t₁ →
          μHE[d - 1] (S t) = μHE[d - 1] (S t') → S t = S t')) := by rfl

@[simp, grind =]
theorem isCrackEvolution_iff {d : ℕ} {Ω ΓD : Set (EuclideanSpace ℝ (Fin d))} {t₀ t₁ : ℝ}
    {S : ℝ → Set (EuclideanSpace ℝ (Fin d))} :
    IsCrackEvolution Ω ΓD t₀ t₁ S ↔
      (∀ t ∈ Set.Ico t₀ t₁, S t ∈ connectedAdmissibleCracks Ω ΓD) ∧
        S t₁ ∈ admissibleCracks Ω ΓD ∧
        (∀ ⦃t t' : ℝ⦄, t ∈ Set.Icc t₀ t₁ → t' ∈ Set.Icc t₀ t₁ → t ≤ t' → S t ⊆ S t') ∧
        (∀ ⦃t t' : ℝ⦄, t ∈ Set.Icc t₀ t₁ → t' ∈ Set.Icc t₀ t₁ →
          μHE[d - 1] (S t) = μHE[d - 1] (S t') → S t = S t') := by rfl

/-- Every state of a crack evolution on `[t₀, t₁]` belongs to `admissibleCracks Ω ΓD`. -/
theorem IsCrackEvolution.mem_admissibleCracks {d : ℕ} {Ω ΓD : Set (EuclideanSpace ℝ (Fin d))}
    {t₀ t₁ : ℝ} {S : ℝ → Set (EuclideanSpace ℝ (Fin d))}
    (hS : IsCrackEvolution Ω ΓD t₀ t₁ S) {t : ℝ} (ht : t ∈ Set.Icc t₀ t₁) :
    S t ∈ admissibleCracks Ω ΓD := by
  rcases lt_or_eq_of_le ht.2 with hlt | rfl
  · exact (hS.1 t ⟨ht.1, hlt⟩).1
  · exact hS.2.1

/-- Along any crack evolution on `[t₀, t₁]`, `t ↦ crackMeasure (S t)` is monotone on `[t₀, t₁]`. -/
theorem IsCrackEvolution.crackMeasure_mono {d : ℕ} {Ω ΓD : Set (EuclideanSpace ℝ (Fin d))}
    {t₀ t₁ : ℝ} {S : ℝ → Set (EuclideanSpace ℝ (Fin d))}
    (hS : IsCrackEvolution Ω ΓD t₀ t₁ S) :
    MonotoneOn (fun t ↦ crackMeasure (S t)) (Set.Icc t₀ t₁) :=
  fun _ ht _ ht' htt' ↦
    crackMeasure_mono_of_mem_admissibleCracks (hS.2.2.1 ht ht' htt') (hS.mem_admissibleCracks ht')

/-- Along any crack evolution on `[t₀, t₁]`, equality of real-valued `crackMeasure` values implies
equality of crack sets. -/
theorem IsCrackEvolution.eq_of_crackMeasure_eq {d : ℕ} {Ω ΓD : Set (EuclideanSpace ℝ (Fin d))}
    {t₀ t₁ : ℝ} {S : ℝ → Set (EuclideanSpace ℝ (Fin d))}
    (hS : IsCrackEvolution Ω ΓD t₀ t₁ S) {t t' : ℝ}
    (ht : t ∈ Set.Icc t₀ t₁) (ht' : t' ∈ Set.Icc t₀ t₁)
    (hm : crackMeasure (S t) = crackMeasure (S t')) :
    S t = S t' :=
  hS.2.2.2 ht ht'
    ((crackMeasure_eq_iff_measure_eq (hS.mem_admissibleCracks ht).2.2.2
      (hS.mem_admissibleCracks ht').2.2.2).mp hm)

/-- Along a crack evolution on `[t₀, t₁]` with `t₀ ≤ t₁`, the initial crack measure does not exceed
the final crack measure. -/
theorem IsCrackEvolution.crackMeasure_le {d : ℕ} {Ω ΓD : Set (EuclideanSpace ℝ (Fin d))}
    {t₀ t₁ : ℝ} {S : ℝ → Set (EuclideanSpace ℝ (Fin d))}
    (hS : IsCrackEvolution Ω ΓD t₀ t₁ S) (ht : t₀ ≤ t₁) :
    crackMeasure (S t₀) ≤ crackMeasure (S t₁) :=
  hS.crackMeasure_mono (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht) ht

/-- Along a crack evolution on `[t₀, t₁]`, `crackMeasure (S t)` lies in
`[crackMeasure (S t₀), crackMeasure (S t₁)]` for every `t ∈ [t₀, t₁]`. -/
theorem IsCrackEvolution.crackMeasure_mem_Icc {d : ℕ} {Ω ΓD : Set (EuclideanSpace ℝ (Fin d))}
    {t₀ t₁ : ℝ} {S : ℝ → Set (EuclideanSpace ℝ (Fin d))}
    (hS : IsCrackEvolution Ω ΓD t₀ t₁ S) {t : ℝ} (ht : t ∈ Set.Icc t₀ t₁) :
    crackMeasure (S t) ∈ Set.Icc (crackMeasure (S t₀)) (crackMeasure (S t₁)) := by
  have ht₀₁ : t₀ ≤ t₁ := ht.1.trans ht.2
  exact ⟨hS.crackMeasure_mono (Set.left_mem_Icc.mpr ht₀₁) ht ht.1,
    hS.crackMeasure_mono ht (Set.right_mem_Icc.mpr ht₀₁) ht.2⟩

/-- A continuous crack evolution on `[t₀, t₁]` is a crack evolution whose crack measure
`t ↦ crackMeasure (S t)` is continuous on `[t₀, t₁]`. -/
def IsContinuousCrackEvolution {d : ℕ} (Ω ΓD : Set (EuclideanSpace ℝ (Fin d))) (t₀ t₁ : ℝ)
    (S : ℝ → Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsCrackEvolution Ω ΓD t₀ t₁ S ∧
    ContinuousOn (fun t ↦ crackMeasure (S t)) (Set.Icc t₀ t₁)

/-- Unfolding identity for `IsContinuousCrackEvolution`. -/
theorem isContinuousCrackEvolution_def {d : ℕ} (Ω ΓD : Set (EuclideanSpace ℝ (Fin d)))
    (t₀ t₁ : ℝ) (S : ℝ → Set (EuclideanSpace ℝ (Fin d))) :
    IsContinuousCrackEvolution Ω ΓD t₀ t₁ S =
      (IsCrackEvolution Ω ΓD t₀ t₁ S ∧
        ContinuousOn (fun t ↦ crackMeasure (S t)) (Set.Icc t₀ t₁)) := by rfl

@[simp, grind =]
theorem isContinuousCrackEvolution_iff {d : ℕ} {Ω ΓD : Set (EuclideanSpace ℝ (Fin d))} {t₀ t₁ : ℝ}
    {S : ℝ → Set (EuclideanSpace ℝ (Fin d))} :
    IsContinuousCrackEvolution Ω ΓD t₀ t₁ S ↔
      IsCrackEvolution Ω ΓD t₀ t₁ S ∧
        ContinuousOn (fun t ↦ crackMeasure (S t)) (Set.Icc t₀ t₁) := by rfl

/-- Every continuous crack evolution is a crack evolution. -/
theorem IsContinuousCrackEvolution.toIsCrackEvolution {d : ℕ}
    {Ω ΓD : Set (EuclideanSpace ℝ (Fin d))} {t₀ t₁ : ℝ}
    {S : ℝ → Set (EuclideanSpace ℝ (Fin d))}
    (hS : IsContinuousCrackEvolution Ω ΓD t₀ t₁ S) :
    IsCrackEvolution Ω ΓD t₀ t₁ S := hS.1

/-- Along any continuous crack evolution, `t ↦ crackMeasure (S t)` is continuous on `[t₀, t₁]`. -/
theorem IsContinuousCrackEvolution.continuousOn_crackMeasure {d : ℕ}
    {Ω ΓD : Set (EuclideanSpace ℝ (Fin d))} {t₀ t₁ : ℝ}
    {S : ℝ → Set (EuclideanSpace ℝ (Fin d))}
    (hS : IsContinuousCrackEvolution Ω ΓD t₀ t₁ S) :
    ContinuousOn (fun t ↦ crackMeasure (S t)) (Set.Icc t₀ t₁) := hS.2

/-- For a continuous crack evolution on `[t₀, t₁]` with `t₀ ≤ t₁`, the image of `[t₀, t₁]` under
`t ↦ crackMeasure (S t)` is the closed interval `[crackMeasure (S t₀), crackMeasure (S t₁)]`. -/
theorem IsContinuousCrackEvolution.image_crackMeasure_Icc {d : ℕ}
    {Ω ΓD : Set (EuclideanSpace ℝ (Fin d))} {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    {S : ℝ → Set (EuclideanSpace ℝ (Fin d))}
    (hS : IsContinuousCrackEvolution Ω ΓD t₀ t₁ S) :
    (fun t ↦ crackMeasure (S t)) '' Set.Icc t₀ t₁ =
      Set.Icc (crackMeasure (S t₀)) (crackMeasure (S t₁)) := by
  refine Set.Subset.antisymm ?_ (intermediate_value_Icc ht hS.2)
  rintro _ ⟨t, ht', rfl⟩
  exact hS.1.crackMeasure_mem_Icc ht'

/-- A crack path in `(Ω, ΓD)` on `[ℓ₀, ℓ₁]` is a family `Sp : ℝ → Set (EuclideanSpace ℝ (Fin d))`
such that `Sp ℓ ∈ connectedAdmissibleCracks Ω ΓD` for `ℓ ∈ [ℓ₀, ℓ₁)`,
`Sp ℓ₁ ∈ admissibleCracks Ω ΓD`, `Sp` is monotone under inclusion on `[ℓ₀, ℓ₁]`, and
`crackMeasure (Sp ℓ) = ℓ` for every `ℓ ∈ [ℓ₀, ℓ₁]`. -/
def IsCrackPath {d : ℕ} (Ω ΓD : Set (EuclideanSpace ℝ (Fin d))) (ℓ₀ ℓ₁ : ℝ)
    (Sp : ℝ → Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  (∀ ℓ ∈ Set.Ico ℓ₀ ℓ₁, Sp ℓ ∈ connectedAdmissibleCracks Ω ΓD) ∧
    Sp ℓ₁ ∈ admissibleCracks Ω ΓD ∧
    (∀ ⦃ℓ ℓ' : ℝ⦄, ℓ ∈ Set.Icc ℓ₀ ℓ₁ → ℓ' ∈ Set.Icc ℓ₀ ℓ₁ → ℓ ≤ ℓ' → Sp ℓ ⊆ Sp ℓ') ∧
    (∀ ℓ ∈ Set.Icc ℓ₀ ℓ₁, crackMeasure (Sp ℓ) = ℓ)

/-- Unfolding identity for `IsCrackPath`. -/
theorem isCrackPath_def {d : ℕ} (Ω ΓD : Set (EuclideanSpace ℝ (Fin d))) (ℓ₀ ℓ₁ : ℝ)
    (Sp : ℝ → Set (EuclideanSpace ℝ (Fin d))) :
    IsCrackPath Ω ΓD ℓ₀ ℓ₁ Sp =
      ((∀ ℓ ∈ Set.Ico ℓ₀ ℓ₁, Sp ℓ ∈ connectedAdmissibleCracks Ω ΓD) ∧
        Sp ℓ₁ ∈ admissibleCracks Ω ΓD ∧
        (∀ ⦃ℓ ℓ' : ℝ⦄, ℓ ∈ Set.Icc ℓ₀ ℓ₁ → ℓ' ∈ Set.Icc ℓ₀ ℓ₁ → ℓ ≤ ℓ' → Sp ℓ ⊆ Sp ℓ') ∧
        (∀ ℓ ∈ Set.Icc ℓ₀ ℓ₁, crackMeasure (Sp ℓ) = ℓ)) := by rfl

@[simp, grind =]
theorem isCrackPath_iff {d : ℕ} {Ω ΓD : Set (EuclideanSpace ℝ (Fin d))} {ℓ₀ ℓ₁ : ℝ}
    {Sp : ℝ → Set (EuclideanSpace ℝ (Fin d))} :
    IsCrackPath Ω ΓD ℓ₀ ℓ₁ Sp ↔
      (∀ ℓ ∈ Set.Ico ℓ₀ ℓ₁, Sp ℓ ∈ connectedAdmissibleCracks Ω ΓD) ∧
        Sp ℓ₁ ∈ admissibleCracks Ω ΓD ∧
        (∀ ⦃ℓ ℓ' : ℝ⦄, ℓ ∈ Set.Icc ℓ₀ ℓ₁ → ℓ' ∈ Set.Icc ℓ₀ ℓ₁ → ℓ ≤ ℓ' → Sp ℓ ⊆ Sp ℓ') ∧
        (∀ ℓ ∈ Set.Icc ℓ₀ ℓ₁, crackMeasure (Sp ℓ) = ℓ) := by rfl

/-- Every state of a crack path on `[ℓ₀, ℓ₁]` belongs to `admissibleCracks Ω ΓD`. -/
theorem IsCrackPath.mem_admissibleCracks {d : ℕ} {Ω ΓD : Set (EuclideanSpace ℝ (Fin d))}
    {ℓ₀ ℓ₁ : ℝ} {Sp : ℝ → Set (EuclideanSpace ℝ (Fin d))}
    (hSp : IsCrackPath Ω ΓD ℓ₀ ℓ₁ Sp) {ℓ : ℝ} (hℓ : ℓ ∈ Set.Icc ℓ₀ ℓ₁) :
    Sp ℓ ∈ admissibleCracks Ω ΓD := by
  rcases lt_or_eq_of_le hℓ.2 with hlt | rfl
  · exact (hSp.1 ℓ ⟨hℓ.1, hlt⟩).1
  · exact hSp.2.1

/-- Every parameter value `ℓ ∈ [ℓ₀, ℓ₁]` of a crack path is nonnegative. -/
theorem IsCrackPath.nonneg_of_mem_Icc {d : ℕ} {Ω ΓD : Set (EuclideanSpace ℝ (Fin d))}
    {ℓ₀ ℓ₁ : ℝ} {Sp : ℝ → Set (EuclideanSpace ℝ (Fin d))}
    (hSp : IsCrackPath Ω ΓD ℓ₀ ℓ₁ Sp) {ℓ : ℝ} (hℓ : ℓ ∈ Set.Icc ℓ₀ ℓ₁) :
    0 ≤ ℓ := by
  rw [← hSp.2.2.2 ℓ hℓ]
  exact crackMeasure_nonneg (Sp ℓ)

/-- Every crack path on `[ℓ₀, ℓ₁]` is itself a continuous crack evolution on `[ℓ₀, ℓ₁]`. -/
theorem IsCrackPath.isContinuousCrackEvolution {d : ℕ} {Ω ΓD : Set (EuclideanSpace ℝ (Fin d))}
    {ℓ₀ ℓ₁ : ℝ} {Sp : ℝ → Set (EuclideanSpace ℝ (Fin d))}
    (hSp : IsCrackPath Ω ΓD ℓ₀ ℓ₁ Sp) :
    IsContinuousCrackEvolution Ω ΓD ℓ₀ ℓ₁ Sp := by
  refine ⟨⟨hSp.1, hSp.2.1, hSp.2.2.1, ?_⟩, ?_⟩
  · intro ℓ ℓ' hℓ hℓ' hm
    have hcm : crackMeasure (Sp ℓ) = crackMeasure (Sp ℓ') :=
      (crackMeasure_eq_iff_measure_eq (hSp.mem_admissibleCracks hℓ).2.2.2
        (hSp.mem_admissibleCracks hℓ').2.2.2).mpr hm
    rw [hSp.2.2.2 ℓ hℓ, hSp.2.2.2 ℓ' hℓ'] at hcm
    rw [hcm]
  · exact continuousOn_id.congr fun ℓ hℓ ↦ hSp.2.2.2 ℓ hℓ

/-- Interval-domain formulation of a crack path
`Sp : Set.Icc ℓ₀ ℓ₁ → Set (EuclideanSpace ℝ (Fin d))` for `ℓ₀ ≤ ℓ₁`. -/
def IsCrackPathOn {d : ℕ} (Ω ΓD : Set (EuclideanSpace ℝ (Fin d))) {ℓ₀ ℓ₁ : ℝ} (hℓ : ℓ₀ ≤ ℓ₁)
    (Sp : Set.Icc ℓ₀ ℓ₁ → Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  (∀ ℓ : Set.Icc ℓ₀ ℓ₁, (ℓ : ℝ) < ℓ₁ → Sp ℓ ∈ connectedAdmissibleCracks Ω ΓD) ∧
    Sp ⟨ℓ₁, Set.right_mem_Icc.mpr hℓ⟩ ∈ admissibleCracks Ω ΓD ∧
    Monotone Sp ∧
    (∀ ℓ : Set.Icc ℓ₀ ℓ₁, crackMeasure (Sp ℓ) = (ℓ : ℝ))

/-- Unfolding identity for `IsCrackPathOn`. -/
theorem isCrackPathOn_def {d : ℕ} (Ω ΓD : Set (EuclideanSpace ℝ (Fin d))) {ℓ₀ ℓ₁ : ℝ}
    (hℓ : ℓ₀ ≤ ℓ₁) (Sp : Set.Icc ℓ₀ ℓ₁ → Set (EuclideanSpace ℝ (Fin d))) :
    IsCrackPathOn Ω ΓD hℓ Sp =
      ((∀ ℓ : Set.Icc ℓ₀ ℓ₁, (ℓ : ℝ) < ℓ₁ → Sp ℓ ∈ connectedAdmissibleCracks Ω ΓD) ∧
        Sp ⟨ℓ₁, Set.right_mem_Icc.mpr hℓ⟩ ∈ admissibleCracks Ω ΓD ∧
        Monotone Sp ∧
        (∀ ℓ : Set.Icc ℓ₀ ℓ₁, crackMeasure (Sp ℓ) = (ℓ : ℝ))) := by rfl

@[simp, grind =]
theorem isCrackPathOn_iff {d : ℕ} {Ω ΓD : Set (EuclideanSpace ℝ (Fin d))} {ℓ₀ ℓ₁ : ℝ}
    {hℓ : ℓ₀ ≤ ℓ₁} {Sp : Set.Icc ℓ₀ ℓ₁ → Set (EuclideanSpace ℝ (Fin d))} :
    IsCrackPathOn Ω ΓD hℓ Sp ↔
      (∀ ℓ : Set.Icc ℓ₀ ℓ₁, (ℓ : ℝ) < ℓ₁ → Sp ℓ ∈ connectedAdmissibleCracks Ω ΓD) ∧
        Sp ⟨ℓ₁, Set.right_mem_Icc.mpr hℓ⟩ ∈ admissibleCracks Ω ΓD ∧
        Monotone Sp ∧
        (∀ ℓ : Set.Icc ℓ₀ ℓ₁, crackMeasure (Sp ℓ) = (ℓ : ℝ)) := by rfl

/-- For `ℓ₀ ≤ ℓ₁`, restricting a family `Sp : ℝ → Set (EuclideanSpace ℝ (Fin d))` to `Set.Icc ℓ₀ ℓ₁`
yields a crack path on `Set.Icc ℓ₀ ℓ₁` if and only if `Sp` satisfies `IsCrackPath Ω ΓD ℓ₀ ℓ₁`. -/
theorem isCrackPathOn_restrict_iff {d : ℕ} {Ω ΓD : Set (EuclideanSpace ℝ (Fin d))} {ℓ₀ ℓ₁ : ℝ}
    (hℓ : ℓ₀ ≤ ℓ₁) {Sp : ℝ → Set (EuclideanSpace ℝ (Fin d))} :
    IsCrackPathOn Ω ΓD hℓ (fun ℓ : Set.Icc ℓ₀ ℓ₁ ↦ Sp ℓ) ↔ IsCrackPath Ω ΓD ℓ₀ ℓ₁ Sp := by
  constructor
  · rintro ⟨hconn, hend, hmono, hlen⟩
    exact ⟨fun ℓ hℓ' ↦ hconn ⟨ℓ, ⟨hℓ'.1, hℓ'.2.le⟩⟩ hℓ'.2, hend,
      fun ℓ ℓ' h1 h2 hle ↦ @hmono ⟨ℓ, h1⟩ ⟨ℓ', h2⟩ (Subtype.mk_le_mk.mpr hle),
      fun ℓ h1 ↦ hlen ⟨ℓ, h1⟩⟩
  · rintro ⟨hconn, hend, hmono, hlen⟩
    exact ⟨fun ℓ hlt ↦ hconn ℓ ⟨ℓ.2.1, hlt⟩, hend, fun ℓ ℓ' hle ↦ hmono ℓ.2 ℓ'.2 hle,
      fun ℓ ↦ hlen ℓ ℓ.2⟩

/-- Restricting an `ℝ`-indexed crack path to `Set.Icc ℓ₀ ℓ₁` yields `IsCrackPathOn`. -/
theorem IsCrackPath.isCrackPathOn {d : ℕ} {Ω ΓD : Set (EuclideanSpace ℝ (Fin d))} {ℓ₀ ℓ₁ : ℝ}
    (hℓ : ℓ₀ ≤ ℓ₁) {Sp : ℝ → Set (EuclideanSpace ℝ (Fin d))}
    (hSp : IsCrackPath Ω ΓD ℓ₀ ℓ₁ Sp) :
    IsCrackPathOn Ω ΓD hℓ (fun ℓ : Set.Icc ℓ₀ ℓ₁ ↦ Sp ℓ) :=
  (isCrackPathOn_restrict_iff hℓ).mpr hSp

/-- Canonical choice-free crack path extracted from a time-indexed family `S` on `[t₀, t₁]` by
taking the union of `S t` over all `t ∈ [t₀, t₁]` with `crackMeasure (S t) = ℓ`. -/
def crackPathOfEvolution {d : ℕ} (t₀ t₁ : ℝ) (S : ℝ → Set (EuclideanSpace ℝ (Fin d))) (ℓ : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  ⋃ (t ∈ Set.Icc t₀ t₁) (_ : crackMeasure (S t) = ℓ), S t

/-- Unfolding identity for `crackPathOfEvolution`. -/
theorem crackPathOfEvolution_def {d : ℕ} (t₀ t₁ : ℝ)
    (S : ℝ → Set (EuclideanSpace ℝ (Fin d))) (ℓ : ℝ) :
    crackPathOfEvolution t₀ t₁ S ℓ =
      ⋃ (t ∈ Set.Icc t₀ t₁) (_ : crackMeasure (S t) = ℓ), S t := by rfl

/-- Along any crack evolution `S` on `[t₀, t₁]`, `crackPathOfEvolution t₀ t₁ S` recovers `S t` at
`ℓ = crackMeasure (S t)` for every `t ∈ [t₀, t₁]`. -/
theorem IsCrackEvolution.crackPathOfEvolution_crackMeasure_eq {d : ℕ}
    {Ω ΓD : Set (EuclideanSpace ℝ (Fin d))} {t₀ t₁ : ℝ}
    {S : ℝ → Set (EuclideanSpace ℝ (Fin d))} (hS : IsCrackEvolution Ω ΓD t₀ t₁ S)
    {t : ℝ} (ht : t ∈ Set.Icc t₀ t₁) :
    crackPathOfEvolution t₀ t₁ S (crackMeasure (S t)) = S t := by
  ext x
  simp only [crackPathOfEvolution, Set.mem_iUnion, exists_prop]
  exact ⟨fun ⟨t', ht', hm, hx⟩ ↦ (hS.eq_of_crackMeasure_eq ht' ht hm) ▸ hx,
    fun hx ↦ ⟨t, ht, rfl, hx⟩⟩

/-- For any continuous crack evolution `S` on `[t₀, t₁]` with `t₀ ≤ t₁`,
`crackPathOfEvolution t₀ t₁ S` is a crack path on `[crackMeasure (S t₀), crackMeasure (S t₁)]`. -/
theorem isCrackPath_crackPathOfEvolution {d : ℕ} {Ω ΓD : Set (EuclideanSpace ℝ (Fin d))}
    {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) {S : ℝ → Set (EuclideanSpace ℝ (Fin d))}
    (hS : IsContinuousCrackEvolution Ω ΓD t₀ t₁ S) :
    IsCrackPath Ω ΓD (crackMeasure (S t₀)) (crackMeasure (S t₁))
      (crackPathOfEvolution t₀ t₁ S) := by
  have himg := hS.image_crackMeasure_Icc ht
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ℓ hℓ
    have hℓ_mem : ℓ ∈ (fun t ↦ crackMeasure (S t)) '' Set.Icc t₀ t₁ := by
      rw [himg]
      exact ⟨hℓ.1, hℓ.2.le⟩
    rcases hℓ_mem with ⟨t, ht', rfl⟩
    rw [hS.1.crackPathOfEvolution_crackMeasure_eq ht']
    have ht_lt : t < t₁ := by
      refine lt_of_le_of_ne ht'.2 ?_
      rintro rfl
      exact lt_irrefl _ hℓ.2
    exact hS.1.1 t ⟨ht'.1, ht_lt⟩
  · rw [hS.1.crackPathOfEvolution_crackMeasure_eq (Set.right_mem_Icc.mpr ht)]
    exact hS.1.2.1
  · intro ℓ ℓ' hℓ hℓ' hle
    have hℓ_mem : ℓ ∈ (fun t ↦ crackMeasure (S t)) '' Set.Icc t₀ t₁ := himg.symm ▸ hℓ
    have hℓ'_mem : ℓ' ∈ (fun t ↦ crackMeasure (S t)) '' Set.Icc t₀ t₁ := himg.symm ▸ hℓ'
    rcases hℓ_mem with ⟨t, ht_mem, rfl⟩
    rcases hℓ'_mem with ⟨t', ht'_mem, rfl⟩
    rw [hS.1.crackPathOfEvolution_crackMeasure_eq ht_mem,
      hS.1.crackPathOfEvolution_crackMeasure_eq ht'_mem]
    rcases le_or_gt t t' with htt' | htt'
    · exact hS.1.2.2.1 ht_mem ht'_mem htt'
    · have hge : crackMeasure (S t') ≤ crackMeasure (S t) :=
        hS.1.crackMeasure_mono ht'_mem ht_mem htt'.le
      rw [hS.1.eq_of_crackMeasure_eq ht_mem ht'_mem (le_antisymm hle hge)]
  · intro ℓ hℓ
    have hℓ_mem : ℓ ∈ (fun t ↦ crackMeasure (S t)) '' Set.Icc t₀ t₁ := himg.symm ▸ hℓ
    rcases hℓ_mem with ⟨t, ht_mem, rfl⟩
    rw [hS.1.crackPathOfEvolution_crackMeasure_eq ht_mem]

/-- Existence and uniqueness of the interval-domain crack path associated to a continuous crack
evolution `S` on `[t₀, t₁]` (`t₀ ≤ t₁`): there exists a unique crack path
`Sp : Set.Icc (crackMeasure (S t₀)) (crackMeasure (S t₁)) → Set (EuclideanSpace ℝ (Fin d))`
satisfying `S t = Sp (crackMeasure (S t))` for all `t ∈ [t₀, t₁]`. -/
theorem existsUnique_isCrackPathOn_of_isContinuousCrackEvolution {d : ℕ}
    {Ω ΓD : Set (EuclideanSpace ℝ (Fin d))} {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    {S : ℝ → Set (EuclideanSpace ℝ (Fin d))}
    (hS : IsContinuousCrackEvolution Ω ΓD t₀ t₁ S) :
    ∃! Sp :
        Set.Icc (crackMeasure (S t₀)) (crackMeasure (S t₁)) → Set (EuclideanSpace ℝ (Fin d)),
      IsCrackPathOn Ω ΓD (hS.toIsCrackEvolution.crackMeasure_le ht) Sp ∧
        ∀ t (ht' : t ∈ Set.Icc t₀ t₁),
          S t = Sp ⟨crackMeasure (S t), hS.toIsCrackEvolution.crackMeasure_mem_Icc ht'⟩ := by
  refine ⟨fun ℓ ↦ crackPathOfEvolution t₀ t₁ S ℓ,
    ⟨(isCrackPath_crackPathOfEvolution ht hS).isCrackPathOn
        (hS.toIsCrackEvolution.crackMeasure_le ht),
      fun t ht' ↦ (hS.1.crackPathOfEvolution_crackMeasure_eq ht').symm⟩, ?_⟩
  rintro Sp' ⟨_, hSp'_eq⟩
  funext ℓ
  have hℓ_mem : (ℓ : ℝ) ∈ (fun t ↦ crackMeasure (S t)) '' Set.Icc t₀ t₁ := by
    rw [hS.image_crackMeasure_Icc ht]
    exact ℓ.2
  rcases hℓ_mem with ⟨t, ht', hcm⟩
  have hsub : (⟨crackMeasure (S t), hS.toIsCrackEvolution.crackMeasure_mem_Icc ht'⟩ :
      Set.Icc (crackMeasure (S t₀)) (crackMeasure (S t₁))) = ℓ := Subtype.ext hcm
  rw [← hsub, ← hSp'_eq t ht']
  exact (hS.1.crackPathOfEvolution_crackMeasure_eq ht').symm

/-- Existence of an `ℝ`-indexed crack path `Sp` on `[crackMeasure (S t₀), crackMeasure (S t₁)]`
representing a continuous crack evolution `S` on `[t₀, t₁]` (`t₀ ≤ t₁`) via
`S t = Sp (crackMeasure (S t))`. -/
theorem exists_isCrackPath_of_isContinuousCrackEvolution {d : ℕ}
    {Ω ΓD : Set (EuclideanSpace ℝ (Fin d))} {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    {S : ℝ → Set (EuclideanSpace ℝ (Fin d))}
    (hS : IsContinuousCrackEvolution Ω ΓD t₀ t₁ S) :
    ∃ Sp : ℝ → Set (EuclideanSpace ℝ (Fin d)),
      IsCrackPath Ω ΓD (crackMeasure (S t₀)) (crackMeasure (S t₁)) Sp ∧
        ∀ t ∈ Set.Icc t₀ t₁, S t = Sp (crackMeasure (S t)) :=
  ⟨crackPathOfEvolution t₀ t₁ S, isCrackPath_crackPathOfEvolution ht hS,
    fun _ ht' ↦ (hS.1.crackPathOfEvolution_crackMeasure_eq ht').symm⟩

/-- Uniqueness on `[crackMeasure (S t₀), crackMeasure (S t₁)]` of any two `ℝ`-indexed families
representing a continuous crack evolution `S` on `[t₀, t₁]` (`t₀ ≤ t₁`). -/
theorem eqOn_of_isCrackPath_of_forall_eq {d : ℕ}
    {Ω ΓD : Set (EuclideanSpace ℝ (Fin d))} {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    {S Sp₁ Sp₂ : ℝ → Set (EuclideanSpace ℝ (Fin d))}
    (hS : IsContinuousCrackEvolution Ω ΓD t₀ t₁ S)
    (h₁ : ∀ t ∈ Set.Icc t₀ t₁, S t = Sp₁ (crackMeasure (S t)))
    (h₂ : ∀ t ∈ Set.Icc t₀ t₁, S t = Sp₂ (crackMeasure (S t))) :
    Set.EqOn Sp₁ Sp₂ (Set.Icc (crackMeasure (S t₀)) (crackMeasure (S t₁))) := by
  intro ℓ hℓ
  have hℓ_mem : ℓ ∈ (fun t ↦ crackMeasure (S t)) '' Set.Icc t₀ t₁ := by
    rw [hS.image_crackMeasure_Icc ht]
    exact hℓ
  rcases hℓ_mem with ⟨t, ht', rfl⟩
  exact (h₁ t ht').symm.trans (h₂ t ht')

/-! ### 4. Planar Slit-Crack Benchmark Geometry -/

/-- Open planar rectangular domain `(0, 2) × (-1, 1)` in `EuclideanSpace ℝ (Fin 2)`. -/
def planarRect : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Set.Ioo 0 2 ∧ x 1 ∈ Set.Ioo (-1) 1}

/-- Unfolding identity for `planarRect`. -/
theorem planarRect_def :
    planarRect =
      {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Ioo 0 2 ∧ x 1 ∈ Set.Ioo (-1) 1} := by rfl

@[simp, grind =]
theorem mem_planarRect_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ planarRect ↔ x 0 ∈ Set.Ioo 0 2 ∧ x 1 ∈ Set.Ioo (-1) 1 := by rfl

/-- Top and bottom horizontal boundary segments `[0, 2] × {-1, 1}` of `planarRect`,
serving as the Dirichlet boundary `ΓD`. -/
def planarTopBottom : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Set.Icc 0 2 ∧ (x 1 = -1 ∨ x 1 = 1)}

/-- Unfolding identity for `planarTopBottom`. -/
theorem planarTopBottom_def :
    planarTopBottom =
      {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Icc 0 2 ∧ (x 1 = -1 ∨ x 1 = 1)} := by rfl

@[simp, grind =]
theorem mem_planarTopBottom_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ planarTopBottom ↔ x 0 ∈ Set.Icc 0 2 ∧ (x 1 = -1 ∨ x 1 = 1) := by rfl

/-- Horizontal rectilinear slit `{x ∈ planarRect | x 0 ≤ ℓ ∧ x 1 = 0}` inside
`planarRect` extending from `(0, 0)` up to `x 0 = ℓ`. For `ℓ < 2` this coincides with
`(0, ℓ] × {0}`; at `ℓ = 2` it is the open through-crack `(0, 2) × {0}` disconnecting
`planarRect`. -/
def planarSlit (ℓ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Set.Ioo 0 2 ∧ x 0 ≤ ℓ ∧ x 1 = 0}

/-- Unfolding identity for `planarSlit`. -/
theorem planarSlit_def (ℓ : ℝ) :
    planarSlit ℓ =
      {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Ioo 0 2 ∧ x 0 ≤ ℓ ∧ x 1 = 0} := by rfl

@[simp, grind =]
theorem mem_planarSlit_iff {ℓ : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ planarSlit ℓ ↔ x 0 ∈ Set.Ioo 0 2 ∧ x 0 ≤ ℓ ∧ x 1 = 0 := by rfl

/-- For `ℓ < 2`, `planarSlit ℓ` equals `{x | x 0 ∈ Set.Ioc 0 ℓ ∧ x 1 = 0}`. -/
theorem planarSlit_eq_setOf_mem_Ioc {ℓ : ℝ} (h2 : ℓ < 2) :
    planarSlit ℓ = {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Ioc 0 ℓ ∧ x 1 = 0} := by
  ext x
  simp only [mem_planarSlit_iff, Set.mem_Ioo, Set.mem_ofPred_eq, Set.mem_Ioc]
  exact ⟨fun ⟨h0, hle, hx1⟩ ↦ ⟨⟨h0.1, hle⟩, hx1⟩,
    fun ⟨⟨h0, hle⟩, hx1⟩ ↦ ⟨⟨h0, hle.trans_lt h2⟩, hle, hx1⟩⟩

/-- Monotonicity of `planarSlit` with respect to the slit parameter `ℓ`. -/
theorem planarSlit_mono : Monotone planarSlit :=
  fun _ _ hle _ hx ↦ ⟨hx.1, hx.2.1.trans hle, hx.2.2⟩

private noncomputable def pt2 (a b : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.single 0 a + EuclideanSpace.single 1 b

@[simp] private lemma pt2_zero (a b : ℝ) : pt2 a b 0 = a := by simp [pt2]

@[simp] private lemma pt2_one (a b : ℝ) : pt2 a b 1 = b := by simp [pt2]

private lemma pt2_eta (x : EuclideanSpace ℝ (Fin 2)) : pt2 (x 0) (x 1) = x := by
  ext i; fin_cases i <;> simp

private lemma isometry_pt2_zero : Isometry (fun s : ℝ ↦ pt2 s 0) := fun _ _ ↦ by simp [pt2]

private lemma continuous_coord (i : Fin 2) :
    Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i) := PiLp.continuous_apply 2 _ i

private lemma isOpen_planarRect : IsOpen planarRect :=
  (isOpen_Ioo.preimage (continuous_coord 0)).inter (isOpen_Ioo.preimage (continuous_coord 1))

private lemma planarSlit_subset_planarRect (ℓ : ℝ) : planarSlit ℓ ⊆ planarRect :=
  fun _ hx ↦ ⟨hx.1, by simp [hx.2.2]⟩

private lemma isOpen_planarRect_diff_planarSlit (ℓ : ℝ) :
    IsOpen (planarRect \ planarSlit ℓ) := by
  have heq :
      planarRect \ planarSlit ℓ =
        planarRect ∩ {x : EuclideanSpace ℝ (Fin 2) | x 0 ≤ ℓ ∧ x 1 = 0}ᶜ := by
    ext x
    simp only [Set.mem_sdiff, mem_planarRect_iff, mem_planarSlit_iff, Set.mem_inter_iff,
      Set.mem_compl_iff, Set.mem_ofPred_eq]
    tauto
  rw [heq]
  exact isOpen_planarRect.inter
    ((isClosed_Iic.preimage (continuous_coord 0)).inter
      (isClosed_eq (continuous_coord 1) continuous_const)).isOpen_compl

private lemma disjoint_closure_planarSlit_planarTopBottom (ℓ : ℝ) :
    Disjoint (closure (planarSlit ℓ)) (closure planarTopBottom) := by
  have hS : closure (planarSlit ℓ) ⊆ {x : EuclideanSpace ℝ (Fin 2) | x 1 = 0} :=
    closure_minimal (fun _ hx ↦ hx.2.2) (isClosed_eq (continuous_coord 1) continuous_const)
  have hG : closure planarTopBottom ⊆ {x : EuclideanSpace ℝ (Fin 2) | x 1 = -1 ∨ x 1 = 1} :=
    closure_minimal (fun _ hx ↦ hx.2)
      ((isClosed_eq (continuous_coord 1) continuous_const).union
        (isClosed_eq (continuous_coord 1) continuous_const))
  refine Disjoint.mono hS hG (Set.disjoint_left.mpr fun x hx0 hx1 ↦ ?_)
  rcases hx1 with h | h <;> linarith [show x 1 = 0 from hx0]

private lemma euclideanHausdorffMeasure_planarSlit (ℓ : ℝ) :
    μHE[2 - 1] (planarSlit ℓ) = ENNReal.ofReal (min ℓ 2) := by
  have himg : (fun s : ℝ ↦ pt2 s 0) '' (Set.Ioo 0 2 ∩ Set.Iic ℓ) = planarSlit ℓ := by
    ext x
    simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Iic, mem_planarSlit_iff]
    constructor
    · rintro ⟨s, ⟨hs02, hsℓ⟩, rfl⟩
      simp [hs02, hsℓ]
    · rintro ⟨hx02, hxℓ, hx1⟩
      exact ⟨x 0, ⟨hx02, hxℓ⟩, by simpa [hx1] using pt2_eta x⟩
  have h1 : (μHE[1] : Measure ℝ) = volume := by
    simpa using (InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := ℝ))
  rw [show (2 - 1 : ℕ) = 1 by rfl, ← himg, isometry_pt2_zero.euclideanHausdorffMeasure_image, h1]
  rcases lt_or_ge ℓ 2 with hlt | hge
  · have hset : Set.Ioo (0 : ℝ) 2 ∩ Set.Iic ℓ = Set.Ioc 0 ℓ := by
      ext s
      simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Iic, Set.mem_Ioc]
      exact ⟨fun ⟨h02, hℓ⟩ ↦ ⟨h02.1, hℓ⟩, fun ⟨h0, hℓ⟩ ↦ ⟨⟨h0, hℓ.trans_lt hlt⟩, hℓ⟩⟩
    rw [hset, Real.volume_Ioc, sub_zero, min_eq_left hlt.le]
  · have hset : Set.Ioo (0 : ℝ) 2 ∩ Set.Iic ℓ = Set.Ioo 0 2 :=
      Set.inter_eq_left.mpr fun _ hs ↦ hs.2.le.trans hge
    rw [hset, Real.volume_Ioo, sub_zero, min_eq_right hge]

/-- For every `ℓ ≥ 0`, the crack measure of `planarSlit ℓ` is `min ℓ 2`. -/
theorem crackMeasure_planarSlit_eq_min {ℓ : ℝ} (h0 : 0 ≤ ℓ) :
    crackMeasure (planarSlit ℓ) = min ℓ 2 := by
  rw [crackMeasure_def, euclideanHausdorffMeasure_planarSlit]
  exact ENNReal.toReal_ofReal (le_min h0 (by norm_num))

/-- For every `ℓ ∈ [0, 2]`, the crack measure of `planarSlit ℓ` equals `ℓ`. -/
theorem crackMeasure_planarSlit {ℓ : ℝ} (h0 : 0 ≤ ℓ) (h2 : ℓ ≤ 2) :
    crackMeasure (planarSlit ℓ) = ℓ := by
  rw [crackMeasure_planarSlit_eq_min h0, min_eq_left h2]

/-- Every slit `planarSlit ℓ` belongs to `admissibleCracks planarRect planarTopBottom`. -/
theorem planarSlit_mem_admissibleCracks (ℓ : ℝ) :
    planarSlit ℓ ∈ admissibleCracks planarRect planarTopBottom :=
  ⟨planarSlit_subset_planarRect ℓ, isOpen_planarRect_diff_planarSlit ℓ,
    disjoint_closure_planarSlit_planarTopBottom ℓ,
    by rw [euclideanHausdorffMeasure_planarSlit]; exact ENNReal.ofReal_lt_top⟩

/-- The through-crack `planarSlit 2` belongs to `admissibleCracks planarRect planarTopBottom`. -/
theorem planarSlit_two_mem_admissibleCracks :
    planarSlit 2 ∈ admissibleCracks planarRect planarTopBottom :=
  planarSlit_mem_admissibleCracks 2

private lemma convex_rect2 (a₁ b₁ a₂ b₂ : ℝ) :
    Convex ℝ {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Ioo a₁ b₁ ∧ x 1 ∈ Set.Ioo a₂ b₂} :=
  ((convex_Ioo a₁ b₁).linear_preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).toLinearMap).inter
    ((convex_Ioo a₂ b₂).linear_preimage (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).toLinearMap)

/-- For `0 ≤ ℓ < 2`, the slit `planarSlit ℓ` leaves `planarRect \ planarSlit ℓ` connected and
therefore belongs to `connectedAdmissibleCracks planarRect planarTopBottom`. -/
theorem planarSlit_mem_connectedAdmissibleCracks {ℓ : ℝ} (h0 : 0 ≤ ℓ) (h2 : ℓ < 2) :
    planarSlit ℓ ∈ connectedAdmissibleCracks planarRect planarTopBottom := by
  rw [mem_connectedAdmissibleCracks_iff]
  refine ⟨planarSlit_mem_admissibleCracks ℓ, ?_⟩
  let uTop : Set (EuclideanSpace ℝ (Fin 2)) :=
    {x | x 0 ∈ Set.Ioo 0 2 ∧ x 1 ∈ Set.Ioo 0 1}
  let uRight : Set (EuclideanSpace ℝ (Fin 2)) :=
    {x | x 0 ∈ Set.Ioo ℓ 2 ∧ x 1 ∈ Set.Ioo (-1) 1}
  let uBot : Set (EuclideanSpace ℝ (Fin 2)) :=
    {x | x 0 ∈ Set.Ioo 0 2 ∧ x 1 ∈ Set.Ioo (-1) 0}
  have hpTop : pt2 ((ℓ + 2) / 2) (1 / 2) ∈ uTop ∩ uRight := by
    simp only [uTop, uRight, Set.mem_inter_iff, Set.mem_ofPred_eq, pt2_zero, pt2_one, Set.mem_Ioo]
    exact ⟨⟨⟨by linarith, by linarith⟩, by norm_num⟩, ⟨by linarith, by linarith⟩, by norm_num⟩
  have hpBot : pt2 ((ℓ + 2) / 2) (-1 / 2) ∈ (uTop ∪ uRight) ∩ uBot := by
    refine ⟨Or.inr ?_, ?_⟩ <;>
      simp only [uRight, uBot, Set.mem_ofPred_eq, pt2_zero, pt2_one, Set.mem_Ioo]
    · exact ⟨⟨by linarith, by linarith⟩, by norm_num⟩
    · exact ⟨⟨by linarith, by linarith⟩, by norm_num⟩
  have hconnTop : IsConnected uTop :=
    (convex_rect2 0 2 0 1).isConnected ⟨_, hpTop.1⟩
  have hconnRight : IsConnected uRight :=
    (convex_rect2 ℓ 2 (-1) 1).isConnected ⟨_, hpTop.2⟩
  have hconnBot : IsConnected uBot :=
    (convex_rect2 0 2 (-1) 0).isConnected ⟨_, hpBot.2⟩
  have hconnUnion : IsConnected ((uTop ∪ uRight) ∪ uBot) :=
    IsConnected.union ⟨_, hpBot⟩ (IsConnected.union ⟨_, hpTop⟩ hconnTop hconnRight) hconnBot
  have heq : (uTop ∪ uRight) ∪ uBot = planarRect \ planarSlit ℓ := by
    ext x
    simp only [uTop, uRight, uBot, Set.mem_union, Set.mem_ofPred_eq, Set.mem_sdiff,
      mem_planarRect_iff, mem_planarSlit_iff, Set.mem_Ioo]
    constructor
    · rintro ((⟨hx0, hx1⟩ | ⟨hx0, hx1⟩) | ⟨hx0, hx1⟩)
      · exact ⟨⟨hx0, by linarith [hx1.1], hx1.2⟩, fun h ↦ by linarith [hx1.1, h.2.2]⟩
      · exact ⟨⟨⟨by linarith [hx0.1], hx0.2⟩, hx1⟩, fun h ↦ by linarith [hx0.1, h.2.1]⟩
      · exact ⟨⟨hx0, hx1.1, by linarith [hx1.2]⟩, fun h ↦ by linarith [hx1.2, h.2.2]⟩
    · rintro ⟨⟨hx0, hx1⟩, hnot⟩
      rcases lt_trichotomy (x 1) 0 with hlt | hzero | hgt
      · exact Or.inr ⟨hx0, hx1.1, hlt⟩
      · refine Or.inl (Or.inr ⟨⟨?_, hx0.2⟩, hx1⟩)
        by_contra hle
        exact hnot ⟨hx0, le_of_not_gt hle, hzero⟩
      · exact Or.inl (Or.inl ⟨hx0, hgt, hx1.2⟩)
  rwa [← heq]

/-- At `ℓ = 2`, the through-crack `planarSlit 2` disconnects `planarRect` into upper and lower
halves and therefore does not belong to `connectedAdmissibleCracks planarRect planarTopBottom`. -/
theorem planarSlit_two_notMem_connectedAdmissibleCracks :
    planarSlit 2 ∉ connectedAdmissibleCracks planarRect planarTopBottom := by
  rw [mem_connectedAdmissibleCracks_iff]
  rintro ⟨_, hconn⟩
  let vNeg : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 1 < 0}
  let vPos : Set (EuclideanSpace ℝ (Fin 2)) := {x | 0 < x 1}
  have hOpenNeg : IsOpen vNeg := isOpen_lt (continuous_coord 1) continuous_const
  have hOpenPos : IsOpen vPos := isOpen_lt continuous_const (continuous_coord 1)
  have hSub : planarRect \ planarSlit 2 ⊆ vNeg ∪ vPos := by
    intro x ⟨hxR, hxS⟩
    simp only [vNeg, vPos, Set.mem_union, Set.mem_ofPred_eq]
    have hxne : x 1 ≠ 0 := fun h0 ↦ hxS ⟨hxR.1, le_of_lt hxR.1.2, h0⟩
    exact lt_or_gt_of_ne hxne
  have hNeg : ((planarRect \ planarSlit 2) ∩ vNeg).Nonempty := by
    refine ⟨pt2 1 (-1 / 2), ?_⟩
    simp only [Set.mem_inter_iff, Set.mem_sdiff, mem_planarRect_iff, mem_planarSlit_iff, vNeg,
      Set.mem_ofPred_eq, pt2_zero, pt2_one, Set.mem_Ioo]
    norm_num
  have hPos : ((planarRect \ planarSlit 2) ∩ vPos).Nonempty := by
    refine ⟨pt2 1 (1 / 2), ?_⟩
    simp only [Set.mem_inter_iff, Set.mem_sdiff, mem_planarRect_iff, mem_planarSlit_iff, vPos,
      Set.mem_ofPred_eq, pt2_zero, pt2_one, Set.mem_Ioo]
    norm_num
  obtain ⟨x, _, hxNeg, hxPos⟩ :=
    hconn.isPreconnected vNeg vPos hOpenNeg hOpenPos hSub hNeg hPos
  simp only [vNeg, vPos, Set.mem_ofPred_eq] at hxNeg hxPos
  linarith

/-- On any interval `[ℓ₀, ℓ₁]` with `0 ≤ ℓ₀` and `ℓ₁ ≤ 2`, `planarSlit` is a crack path
in `(planarRect, planarTopBottom)`. -/
theorem isCrackPath_planarSlit {ℓ₀ ℓ₁ : ℝ} (h0 : 0 ≤ ℓ₀) (h2 : ℓ₁ ≤ 2) :
    IsCrackPath planarRect planarTopBottom ℓ₀ ℓ₁ planarSlit := by
  refine ⟨?_, planarSlit_mem_admissibleCracks ℓ₁, ?_, ?_⟩
  · intro ℓ hℓ
    exact planarSlit_mem_connectedAdmissibleCracks (h0.trans hℓ.1) (hℓ.2.trans_le h2)
  · intro ℓ ℓ' _ _ hle
    exact planarSlit_mono hle
  · intro ℓ hℓ
    exact crackMeasure_planarSlit (h0.trans hℓ.1) (hℓ.2.trans h2)

/-- Interval-domain crack path formulation for `planarSlit` on `Set.Icc ℓ₀ ℓ₁` when
`0 ≤ ℓ₀ ≤ ℓ₁ ≤ 2`. -/
theorem isCrackPathOn_planarSlit {ℓ₀ ℓ₁ : ℝ} (h0 : 0 ≤ ℓ₀) (h01 : ℓ₀ ≤ ℓ₁) (h2 : ℓ₁ ≤ 2) :
    IsCrackPathOn planarRect planarTopBottom h01 (fun ℓ : Set.Icc ℓ₀ ℓ₁ ↦ planarSlit ℓ) :=
  (isCrackPath_planarSlit h0 h2).isCrackPathOn h01

/-- Concrete planar crack evolution `t ↦ planarSlit (1 / 2 + posPart (t - 1))` on `[0, 2]`,
exhibiting crack arrest at length `1 / 2` on `[0, 1]` followed by unit-speed propagation from
length `1 / 2` to length `3 / 2` on `[1, 2]`. -/
noncomputable def planarArrestPropagationEvolution (t : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  planarSlit (1 / 2 + posPart (t - 1))

/-- Unfolding identity for `planarArrestPropagationEvolution`. -/
theorem planarArrestPropagationEvolution_def (t : ℝ) :
    planarArrestPropagationEvolution t = planarSlit (1 / 2 + posPart (t - 1)) := by
  rfl

/-- During the arrest phase `t ≤ 1`, `planarArrestPropagationEvolution t` remains equal to
`planarSlit (1 / 2)`. -/
theorem planarArrestPropagationEvolution_eq_of_le_one {t : ℝ} (ht : t ≤ 1) :
    planarArrestPropagationEvolution t = planarSlit (1 / 2) := by
  rw [planarArrestPropagationEvolution_def, posPart_eq_zero (by linarith), add_zero]

/-- During the active propagation phase `1 ≤ t`, `planarArrestPropagationEvolution t` equals
`planarSlit (t - 1 / 2)`. -/
theorem planarArrestPropagationEvolution_eq_of_one_le {t : ℝ} (ht : 1 ≤ t) :
    planarArrestPropagationEvolution t = planarSlit (t - 1 / 2) := by
  rw [planarArrestPropagationEvolution_def, posPart_eq_self (by linarith)]
  ring_nf

/-- For every `t ∈ [0, 2]`, the crack measure of `planarArrestPropagationEvolution t` equals
`1 / 2 + posPart (t - 1)`. -/
theorem crackMeasure_planarArrestPropagationEvolution {t : ℝ} (ht : t ∈ Set.Icc 0 2) :
    crackMeasure (planarArrestPropagationEvolution t) = 1 / 2 + posPart (t - 1) := by
  have hnonneg : 0 ≤ 1 / 2 + posPart (t - 1) := by
    linarith [posPart_nonneg (t - 1)]
  have hle : 1 / 2 + posPart (t - 1) ≤ 2 := by
    have h1 : posPart (t - 1) ≤ 1 := by
      rw [posPart_def]
      exact max_le (by linarith [ht.2]) zero_le_one
    linarith
  exact crackMeasure_planarSlit hnonneg hle

/-- `planarArrestPropagationEvolution` is a continuous crack evolution in
`(planarRect, planarTopBottom)` on `[0, 2]`. -/
theorem isContinuousCrackEvolution_planarArrestPropagationEvolution :
    IsContinuousCrackEvolution planarRect planarTopBottom 0 2
      planarArrestPropagationEvolution := by
  refine ⟨⟨?_, planarSlit_mem_admissibleCracks _, ?_, ?_⟩, ?_⟩
  · intro t ht
    have hnonneg : 0 ≤ 1 / 2 + posPart (t - 1) := by
      linarith [posPart_nonneg (t - 1)]
    have hlt : 1 / 2 + posPart (t - 1) < 2 := by
      have h1 : posPart (t - 1) ≤ 1 := by
        rw [posPart_def]
        exact max_le (by linarith [ht.2.le]) zero_le_one
      linarith
    exact planarSlit_mem_connectedAdmissibleCracks hnonneg hlt
  · intro t t' _ _ htt'
    exact planarSlit_mono (add_le_add_right (posPart_mono (sub_le_sub_right htt' 1)) (1 / 2))
  · intro t t' ht ht' hm
    have hfin₁ := (planarSlit_mem_admissibleCracks (1 / 2 + posPart (t - 1))).2.2.2
    have hfin₂ := (planarSlit_mem_admissibleCracks (1 / 2 + posPart (t' - 1))).2.2.2
    have hcm :
        crackMeasure (planarArrestPropagationEvolution t) =
          crackMeasure (planarArrestPropagationEvolution t') :=
      (crackMeasure_eq_iff_measure_eq hfin₁ hfin₂).mpr hm
    rw [crackMeasure_planarArrestPropagationEvolution ht,
      crackMeasure_planarArrestPropagationEvolution ht'] at hcm
    rw [planarArrestPropagationEvolution_def, hcm, ← planarArrestPropagationEvolution_def]
  · have hcont : Continuous (fun t : ℝ ↦ 1 / 2 + posPart (t - 1)) :=
      continuous_const.add (continuous_posPart.comp (continuous_id.sub continuous_const))
    exact hcont.continuousOn.congr fun t ht ↦ crackMeasure_planarArrestPropagationEvolution ht

/-- The canonical crack path extracted from `planarArrestPropagationEvolution` on `[0, 2]` agrees
with `planarSlit` across the attained length range `[1 / 2, 3 / 2]`. -/
theorem eqOn_crackPathOfEvolution_planarArrestPropagationEvolution :
    Set.EqOn (crackPathOfEvolution 0 2 planarArrestPropagationEvolution) planarSlit
      (Set.Icc (1 / 2) (3 / 2)) := by
  have hS := isContinuousCrackEvolution_planarArrestPropagationEvolution
  have h0 : crackMeasure (planarArrestPropagationEvolution 0) = 1 / 2 := by
    rw [crackMeasure_planarArrestPropagationEvolution ⟨le_rfl, by norm_num⟩,
      posPart_eq_zero (by norm_num), add_zero]
  have h2 : crackMeasure (planarArrestPropagationEvolution 2) = 3 / 2 := by
    rw [crackMeasure_planarArrestPropagationEvolution ⟨by norm_num, le_rfl⟩,
      posPart_eq_self (by norm_num)]
    norm_num
  rw [← h0, ← h2]
  exact eqOn_of_isCrackPath_of_forall_eq (by norm_num : (0 : ℝ) ≤ 2) hS
    (fun t ht ↦ (hS.1.crackPathOfEvolution_crackMeasure_eq ht).symm)
    (fun t ht ↦ by rw [crackMeasure_planarArrestPropagationEvolution ht,
      planarArrestPropagationEvolution_def])

end Papers.arxiv_2311_00730
