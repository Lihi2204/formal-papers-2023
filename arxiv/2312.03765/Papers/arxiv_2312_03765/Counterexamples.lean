module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Waldemar Sieg, "Linear extensions of
   Baire-one and Borel functions", arXiv:2312.03765, https://arxiv.org/abs/2312.03765. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_03765.FunctionClasses

import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# Sieg–Wójtowicz Piecewise Continuous Extensions, the Kalenda–Spurný Witness, and Sharpness

This module formalizes the Sieg–Wójtowicz piecewise continuous extension theorem from nonempty
$F_\sigma \cap G_\delta$ subsets, the rational unit-interval function-class identities, the
Kalenda–Spurný bounded Baire-one non-extensible function on $[0, 1] \cap \mathbb{Q}$, and the
resulting sharpness of the Jayne–Rogers piecewise continuous extension theorem from Section 3 of
Waldemar Sieg, "Linear extensions of Baire-one and Borel functions" (`arXiv:2312.03765`), under
standard Lean axioms:

1. **Piecewise continuous maps into $\mathbb{R}$ and Sieg–Wójtowicz extensions**: every real-valued
   piecewise continuous map on a pseudometrizable space belongs to Baire class one
   (`IsPiecewiseContinuous.isBaireClassOne_real`), precomposing a piecewise continuous map on an
   $F_\sigma \cap G_\delta$ subset $A \subseteq X$ with an algebraic retraction continuous on
   $X \setminus A$ preserves piecewise continuity (`sieg_wojtowicz_piecewiseContinuous_comp`), and
   consequently every piecewise continuous map on a nonempty $F_\sigma \cap G_\delta$ subset
   $A \subseteq X$ admits a linear (and general codomain) piecewise continuous extension to $X$
   (`sieg_wojtowicz_linear_piecewiseContinuous_extension`,
   `sieg_wojtowicz_piecewiseContinuous_extension`).
2. **Rational unit-interval identities**: for $A = [0, 1] \cap \mathbb{Q} \subset \mathbb{R}$
   (`ratUnitInterval`), $A$ is nonempty and $F_\sigma$ (`isBoldfaceSigma0_two_ratUnitInterval`)
   while failing to be $G_\delta$ (`not_isGδ_ratUnitInterval`), and every map $A \to \mathbb{R}$
   is both piecewise continuous and of Baire class one, giving
   $\mathscr{P}(A, \mathbb{R}) = \mathscr{B}_1(A, \mathbb{R}) = \mathbb{R}^A$
   (`isPiecewiseContinuous_ratUnitInterval_all`, `isBaireClassOne_ratUnitInterval_all`,
   `setOf_isPiecewiseContinuous_ratUnitInterval_eq_univ`,
   `setOf_isBaireClassOne_ratUnitInterval_eq_univ`).
3. **Kalenda–Spurný bounded Baire-one non-extensible witness**: the reduced even-denominator
   indicator `evenDenomIndicator : ratUnitInterval → ℝ` is bounded in supremum norm, piecewise
   continuous, and of Baire class one, yet admits no Baire-one extension to $[0, 1]$ or to
   $\mathbb{R}$ (`kalenda_spurny_no_baireClassOne_extension_Icc`,
   `kalenda_spurny_no_baireClassOne_extension_real`,
   `exists_bounded_baireClassOne_ratUnitInterval_no_extension`).
4. **Sharpness of the Jayne–Rogers extension domain**: `evenDenomIndicator` admits no piecewise
   continuous extension to any intermediate domain $A_1 \supseteq [0, 1] \cap \mathbb{Q}$ in
   $\mathbb{R}$ that is simultaneously $F_\sigma$ and $G_\delta$
   (`not_exists_piecewiseContinuous_delta02_extension_ratUnitInterval`), showing that the
   Jayne–Rogers piecewise continuous extension theorem cannot be strengthened to require the
   intermediate domain $A_1$ to be simultaneously $F_\sigma$ and $G_\delta$
   (`not_forall_jayne_rogers_simultaneous_fSigma_gDelta`).

## Main declarations

- `Papers.arxiv_2312_03765.IsPiecewiseContinuous.isBaireClassOne_real`.
- `Papers.arxiv_2312_03765.sieg_wojtowicz_piecewiseContinuous_comp`,
  `Papers.arxiv_2312_03765.sieg_wojtowicz_linear_piecewiseContinuous_extension`,
  `Papers.arxiv_2312_03765.sieg_wojtowicz_piecewiseContinuous_extension`.
- `Papers.arxiv_2312_03765.ratUnitInterval`,
  `Papers.arxiv_2312_03765.ratUnitInterval_nonempty`,
  `Papers.arxiv_2312_03765.isBoldfaceSigma0_two_ratUnitInterval`,
  `Papers.arxiv_2312_03765.not_isGδ_ratUnitInterval`,
  `Papers.arxiv_2312_03765.isPiecewiseContinuous_ratUnitInterval_all`,
  `Papers.arxiv_2312_03765.isBaireClassOne_ratUnitInterval_all`,
  `Papers.arxiv_2312_03765.setOf_isPiecewiseContinuous_ratUnitInterval_eq_univ`,
  `Papers.arxiv_2312_03765.setOf_isBaireClassOne_ratUnitInterval_eq_univ`.
- `Papers.arxiv_2312_03765.evenDenomIndicator`,
  `Papers.arxiv_2312_03765.evenDenomIndicator_ratCast`,
  `Papers.arxiv_2312_03765.memℓp_infty_evenDenomIndicator`,
  `Papers.arxiv_2312_03765.isPiecewiseContinuous_evenDenomIndicator`,
  `Papers.arxiv_2312_03765.isBaireClassOne_evenDenomIndicator`,
  `Papers.arxiv_2312_03765.kalenda_spurny_no_baireClassOne_extension_real`,
  `Papers.arxiv_2312_03765.kalenda_spurny_no_baireClassOne_extension_Icc`,
  `Papers.arxiv_2312_03765.exists_bounded_baireClassOne_ratUnitInterval_no_extension`.
- `Papers.arxiv_2312_03765.not_exists_piecewiseContinuous_delta02_extension_ratUnitInterval`,
  `Papers.arxiv_2312_03765.not_forall_jayne_rogers_simultaneous_fSigma_gDelta`.

## Source correspondence

- `main.tex`, Section 3 (lines 255–269):
  - Sieg–Wójtowicz piecewise continuous extension (`\cite[Theorem 2]{SiegWojtowicz}`, lines 255–256
    and 266–267): `IsPiecewiseContinuous.isBaireClassOne_real`,
    `sieg_wojtowicz_piecewiseContinuous_comp`,
    `sieg_wojtowicz_linear_piecewiseContinuous_extension`,
    `sieg_wojtowicz_piecewiseContinuous_extension`.
  - Rational unit-interval properties on $A = [0, 1] \cap \mathbb{Q}$ (line 265):
    `ratUnitInterval`, `isBoldfaceSigma0_two_ratUnitInterval`, `not_isGδ_ratUnitInterval`,
    `isPiecewiseContinuous_ratUnitInterval_all`, `isBaireClassOne_ratUnitInterval_all`,
    `setOf_isPiecewiseContinuous_ratUnitInterval_eq_univ`,
    `setOf_isBaireClassOne_ratUnitInterval_eq_univ`.
  - Kalenda–Spurný bounded Baire-one non-extensible witness (`\cite[Example 10]{KalendaSpurny}`,
    lines 256–257): `evenDenomIndicator`, `kalenda_spurny_no_baireClassOne_extension_Icc`,
    `kalenda_spurny_no_baireClassOne_extension_real`,
    `exists_bounded_baireClassOne_ratUnitInterval_no_extension`.
  - Remark 1 (`\begin{Uw} ... \end{Uw}`, lines 259–269):
    `not_exists_piecewiseContinuous_delta02_extension_ratUnitInterval`,
    `not_forall_jayne_rogers_simultaneous_fSigma_gDelta`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function Metric PaperLib Set TopologicalSpace Topology
open scoped ENNReal

namespace Papers.arxiv_2312_03765

/-! ### Piecewise continuous maps into $\mathbb{R}$ and Sieg–Wójtowicz extensions -/

section SiegWojtowicz

/-- Every real-valued piecewise continuous map on a pseudometrizable space belongs to Baire class
one (`IsBaireClassOne`). -/
theorem IsPiecewiseContinuous.isBaireClassOne_real {X : Type*} [TopologicalSpace X]
    [PseudoMetrizableSpace X] {f : X → ℝ} (hf : IsPiecewiseContinuous f) :
    IsBaireClassOne f :=
  Descriptive.isBaireOne_iff_isBaireClassOne_real.mp hf.isBaireOne

/-- **Sieg–Wójtowicz retraction pullback**: if `A` is a nonempty subset of a topological space `X`
that is both $F_\sigma$ and $G_\delta$ in `X`, `r : X → A` is an algebraic retraction whose
restriction to `Aᶜ` is continuous, and `f : A → Y` is piecewise continuous, then the extension
`f ∘ r : X → Y` is piecewise continuous and restricts to `f` on `A`. -/
theorem sieg_wojtowicz_piecewiseContinuous_comp {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {A : Set X} (hA : A.Nonempty)
    (hAFσ : Descriptive.IsBoldfaceSigma0 2 A) (hAGδ : IsGδ A) {r : X → A}
    (hr : IsAlgebraicRetraction r) (hr_compl : Continuous ((Aᶜ : Set X).domRestrict r))
    {f : A → Y} (hf : IsPiecewiseContinuous f) :
    IsPiecewiseContinuous (f ∘ r) := by
  have _ : Nonempty X := ⟨hA.some⟩
  obtain ⟨K, hKm, -, hKc, hKcov, hKcont⟩ := hf
  choose C₀ hC₀c hC₀eq using fun j ↦ isClosed_induced_iff.mp (hKc j)
  let g : (Aᶜ : Set X) → A := (Aᶜ : Set X).domRestrict r
  choose D₀ hD₀c hD₀eq using fun j ↦ isClosed_induced_iff.mp ((hKc j).preimage hr_compl)
  obtain ⟨F₀, hF₀c, hF₀eq⟩ := Descriptive.isBoldfaceSigma0_two_iff_exists_isClosed.mp hAFσ
  have hAcFσ : Descriptive.IsBoldfaceSigma0 2 Aᶜ :=
    (Descriptive.isBoldfacePi0_two_iff_isGδ.mpr hAGδ).isBoldfaceSigma0_compl
  obtain ⟨G₀, hG₀c, hG₀eq⟩ := Descriptive.isBoldfaceSigma0_two_iff_exists_isClosed.mp hAcFσ
  let C : ℕ → Set X := fun n ↦ ⋃ j ∈ Finset.range (n + 1), C₀ j
  let D : ℕ → Set X := fun n ↦ ⋃ j ∈ Finset.range (n + 1), D₀ j
  let F : ℕ → Set X := fun n ↦ ⋃ j ∈ Finset.range (n + 1), F₀ j
  let G : ℕ → Set X := fun n ↦ ⋃ j ∈ Finset.range (n + 1), G₀ j
  let M : ℕ → Set X := fun n ↦ (F n ∩ C n) ∪ (G n ∩ D n)
  have hCc (n : ℕ) : IsClosed (C n) := isClosed_biUnion_finset fun j _ ↦ hC₀c j
  have hDc (n : ℕ) : IsClosed (D n) := isClosed_biUnion_finset fun j _ ↦ hD₀c j
  have hFc (n : ℕ) : IsClosed (F n) := isClosed_biUnion_finset fun j _ ↦ hF₀c j
  have hGc (n : ℕ) : IsClosed (G n) := isClosed_biUnion_finset fun j _ ↦ hG₀c j
  have hMm : Monotone M := fun m n hmn ↦ by
    have hsub : Finset.range (m + 1) ⊆ Finset.range (n + 1) :=
      Finset.range_mono (Nat.add_le_add_right hmn 1)
    exact union_subset_union
      (inter_subset_inter (biUnion_subset_biUnion_left hsub) (biUnion_subset_biUnion_left hsub))
      (inter_subset_inter (biUnion_subset_biUnion_left hsub) (biUnion_subset_biUnion_left hsub))
  have hMc (n : ℕ) : IsClosed (M n) := ((hFc n).inter (hCc n)).union ((hGc n).inter (hDc n))
  have hFA (n : ℕ) : F n ⊆ A := by
    intro x hx
    obtain ⟨j, -, hxj⟩ := mem_iUnion₂.mp hx
    exact hF₀eq.symm ▸ mem_iUnion.mpr ⟨j, hxj⟩
  have hGAc (n : ℕ) : G n ⊆ Aᶜ := by
    intro x hx
    obtain ⟨j, -, hxj⟩ := mem_iUnion₂.mp hx
    exact hG₀eq.symm ▸ mem_iUnion.mpr ⟨j, hxj⟩
  have hCK (n : ℕ) {x : X} (hxA : x ∈ A) (hxC : x ∈ C n) : (⟨x, hxA⟩ : A) ∈ K n := by
    obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp hxC
    have hxjK : (⟨x, hxA⟩ : A) ∈ K j := hC₀eq j ▸ mem_preimage.mpr hxj
    exact hKm (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hxjK
  have hDK (n : ℕ) {x : X} (hxAc : x ∈ Aᶜ) (hxD : x ∈ D n) : r x ∈ K n := by
    obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp hxD
    have hxjK : (⟨x, hxAc⟩ : (Aᶜ : Set X)) ∈ g ⁻¹' K j := hD₀eq j ▸ mem_preimage.mpr hxj
    exact hKm (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hxjK
  have hMcov : (⋃ n, M n) = Set.univ := by
    refine eq_univ_of_forall fun x ↦ ?_
    by_cases hxA : x ∈ A
    · obtain ⟨n₁, hxn₁⟩ := mem_iUnion.mp (hF₀eq ▸ hxA)
      obtain ⟨n₂, hxn₂⟩ := mem_iUnion.mp (hKcov.ge (mem_univ (⟨x, hxA⟩ : A)))
      have hxC₀ : x ∈ C₀ n₂ := mem_preimage.mp ((hC₀eq n₂).symm ▸ hxn₂)
      refine mem_iUnion.mpr ⟨max n₁ n₂, Or.inl ⟨?_, ?_⟩⟩
      · exact mem_iUnion₂.mpr
          ⟨n₁, Finset.mem_range.mpr (Nat.lt_succ_of_le (le_max_left n₁ n₂)), hxn₁⟩
      · exact mem_iUnion₂.mpr
          ⟨n₂, Finset.mem_range.mpr (Nat.lt_succ_of_le (le_max_right n₁ n₂)), hxC₀⟩
    · have hxAc : x ∈ Aᶜ := hxA
      obtain ⟨n₁, hxn₁⟩ := mem_iUnion.mp (hG₀eq ▸ hxAc)
      obtain ⟨n₂, hxn₂⟩ := mem_iUnion.mp (hKcov.ge (mem_univ (r x)))
      have hxpre : (⟨x, hxAc⟩ : (Aᶜ : Set X)) ∈ g ⁻¹' K n₂ := hxn₂
      have hxD₀ : x ∈ D₀ n₂ := mem_preimage.mp ((hD₀eq n₂).symm ▸ hxpre)
      refine mem_iUnion.mpr ⟨max n₁ n₂, Or.inr ⟨?_, ?_⟩⟩
      · exact mem_iUnion₂.mpr
          ⟨n₁, Finset.mem_range.mpr (Nat.lt_succ_of_le (le_max_left n₁ n₂)), hxn₁⟩
      · exact mem_iUnion₂.mpr
          ⟨n₂, Finset.mem_range.mpr (Nat.lt_succ_of_le (le_max_right n₁ n₂)), hxD₀⟩
  rw [isPiecewiseContinuous_iff_exists_monotone_isClosed]
  refine ⟨M, hMm, hMc, hMcov, fun n ↦ ?_⟩
  rw [← continuousOn_iff_continuous_domRestrict]
  refine ContinuousOn.union_of_isClosed ?_ ?_ ((hFc n).inter (hCc n)) ((hGc n).inter (hDc n))
  · rw [continuousOn_iff_continuous_domRestrict]
    let incl₁ : (F n ∩ C n : Set X) → K n := fun z ↦
      ⟨⟨z.1, hFA n z.2.1⟩, hCK n (hFA n z.2.1) z.2.2⟩
    have hincl₁ : Continuous incl₁ :=
      Continuous.subtype_mk (Continuous.subtype_mk continuous_subtype_val _) _
    have heq₁ : (F n ∩ C n).domRestrict (f ∘ r) = (K n).domRestrict f ∘ incl₁ := by
      ext z
      change f (r z.1) = f ⟨z.1, hFA n z.2.1⟩
      exact congrArg f (Subtype.ext (hr z.1 (hFA n z.2.1)))
    rw [heq₁]
    exact (hKcont n).comp hincl₁
  · rw [continuousOn_iff_continuous_domRestrict]
    let incl₂ : (G n ∩ D n : Set X) → K n := fun z ↦
      ⟨g ⟨z.1, hGAc n z.2.1⟩, hDK n (hGAc n z.2.1) z.2.2⟩
    have hincl₂ : Continuous incl₂ :=
      Continuous.subtype_mk (hr_compl.comp (Continuous.subtype_mk continuous_subtype_val _)) _
    have heq₂ : (G n ∩ D n).domRestrict (f ∘ r) = (K n).domRestrict f ∘ incl₂ := rfl
    rw [heq₂]
    exact (hKcont n).comp hincl₂

/-- **Sieg–Wójtowicz piecewise continuous extension**: if `A` is a nonempty subset of a topological
space `X` that is simultaneously $F_\sigma$ and $G_\delta$ in `X`, then every piecewise continuous
map `f : A → Y` extends to a piecewise continuous map `fExt : X → Y`. -/
theorem sieg_wojtowicz_piecewiseContinuous_extension {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {A : Set X} (hA : A.Nonempty)
    (hAFσ : Descriptive.IsBoldfaceSigma0 2 A) (hAGδ : IsGδ A) {f : A → Y}
    (hf : IsPiecewiseContinuous f) :
    ∃ fExt : X → Y, IsPiecewiseContinuous fExt ∧ ∀ a : A, fExt a.1 = f a := by
  classical
  let a₀ : A := ⟨hA.some, hA.some_mem⟩
  let r : X → A := fun x ↦ if hx : x ∈ A then ⟨x, hx⟩ else a₀
  have hr : IsAlgebraicRetraction r := fun x hx ↦ by simp [r, hx]
  have hr_compl : Continuous ((Aᶜ : Set X).domRestrict r) := by
    have heq : (Aᶜ : Set X).domRestrict r = fun _ ↦ a₀ := by
      ext z
      have hznot : z.1 ∉ A := z.2
      simp [r, hznot]
    rw [heq]
    exact continuous_const
  exact ⟨f ∘ r, sieg_wojtowicz_piecewiseContinuous_comp hA hAFσ hAGδ hr hr_compl hf,
    fun a ↦ congrArg f (hr.apply_coe a)⟩

/-- **Sieg–Wójtowicz linear piecewise continuous extension**: if `A` is a nonempty subset of a
topological space `X` that is simultaneously $F_\sigma$ and $G_\delta$ in `X`, then there exists a
linear extension operator `T : (A → ℝ) →ₗ[ℝ] (X → ℝ)` mapping piecewise continuous functions on `A`
to piecewise continuous functions on `X`. -/
theorem sieg_wojtowicz_linear_piecewiseContinuous_extension {X : Type*}
    [TopologicalSpace X] {A : Set X} (hA : A.Nonempty)
    (hAFσ : Descriptive.IsBoldfaceSigma0 2 A) (hAGδ : IsGδ A) :
    ∃ T : (A → ℝ) →ₗ[ℝ] (X → ℝ),
      (∀ f : A → ℝ, IsPiecewiseContinuous f → IsPiecewiseContinuous (T f)) ∧
      ∀ (f : A → ℝ) (a : A), T f a.1 = f a := by
  classical
  let a₀ : A := ⟨hA.some, hA.some_mem⟩
  let r : X → A := fun x ↦ if hx : x ∈ A then ⟨x, hx⟩ else a₀
  have hr : IsAlgebraicRetraction r := fun x hx ↦ by simp [r, hx]
  have hr_compl : Continuous ((Aᶜ : Set X).domRestrict r) := by
    have heq : (Aᶜ : Set X).domRestrict r = fun _ ↦ a₀ := by
      ext z
      have hznot : z.1 ∉ A := z.2
      simp [r, hznot]
    rw [heq]
    exact continuous_const
  refine ⟨{ toFun := fun f ↦ f ∘ r, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl },
    fun f hf ↦ sieg_wojtowicz_piecewiseContinuous_comp hA hAFσ hAGδ hr hr_compl hf,
    fun f a ↦ congrArg f (hr.apply_coe a)⟩

end SiegWojtowicz

/-! ### The rational unit interval $[0, 1] \cap \mathbb{Q}$ and its function classes -/

section RatUnitInterval

/-- The rational unit interval $[0, 1] \cap \mathbb{Q}$ viewed as a subset of `ℝ`. -/
def ratUnitInterval : Set ℝ :=
  Set.Icc (0 : ℝ) 1 ∩ Set.range ((↑) : ℚ → ℝ)

/-- Definitional unfolding of `ratUnitInterval`. -/
theorem ratUnitInterval_def :
    ratUnitInterval = Set.Icc (0 : ℝ) 1 ∩ Set.range ((↑) : ℚ → ℝ) :=
  rfl

/-- Membership characterization for `ratUnitInterval`. -/
@[simp, grind =]
theorem mem_ratUnitInterval_iff {x : ℝ} :
    x ∈ ratUnitInterval ↔ x ∈ Set.Icc (0 : ℝ) 1 ∧ ∃ q : ℚ, (q : ℝ) = x :=
  Iff.rfl

/-- Zero belongs to `ratUnitInterval`. -/
theorem zero_mem_ratUnitInterval : (0 : ℝ) ∈ ratUnitInterval :=
  ⟨⟨le_rfl, zero_le_one⟩, 0, Rat.cast_zero⟩

/-- The rational unit interval $[0, 1] \cap \mathbb{Q}$ is nonempty. -/
theorem ratUnitInterval_nonempty : ratUnitInterval.Nonempty :=
  ⟨0, zero_mem_ratUnitInterval⟩

/-- `Nonempty` instance for the subtype `ratUnitInterval`. -/
instance instNonemptyRatUnitInterval : Nonempty ratUnitInterval :=
  ratUnitInterval_nonempty.to_subtype

/-- The rational unit interval $[0, 1] \cap \mathbb{Q}$ is countable. -/
theorem countable_ratUnitInterval : ratUnitInterval.Countable :=
  (Set.countable_range ((↑) : ℚ → ℝ)).mono Set.inter_subset_right

/-- The rational unit interval $[0, 1] \cap \mathbb{Q}$ is an $F_\sigma$ subset of `ℝ`. -/
theorem isBoldfaceSigma0_two_ratUnitInterval :
    Descriptive.IsBoldfaceSigma0 2 ratUnitInterval := by
  have heq : ratUnitInterval = ⋃ a : ratUnitInterval, {(a : ℝ)} := by
    ext x
    simp
  rw [heq]
  have _ : Countable ratUnitInterval := countable_ratUnitInterval.to_subtype
  exact PaperLib.Descriptive.IsBoldfaceSigma0.iUnion fun _ ↦
    (Descriptive.isBoldfacePi0_one_iff.mpr isClosed_singleton).isBoldfaceSigma0_succ

/-- The rational unit interval $[0, 1] \cap \mathbb{Q}$ is not a $G_\delta$ subset of `ℝ`. -/
theorem not_isGδ_ratUnitInterval : ¬ IsGδ ratUnitInterval := by
  intro hGδ
  obtain ⟨U, hUo, hUeq⟩ := isGδ_iff_eq_iInter_nat.mp hGδ
  let V : ℕ → Set ℝ := fun n ↦ U n ∪ (Set.Icc (0 : ℝ) 1)ᶜ
  have hVo (n : ℕ) : IsOpen (V n) := (hUo n).union isClosed_Icc.isOpen_compl
  have hVd (n : ℕ) : Dense (V n) := by
    rw [dense_iff_inter_open]
    intro W hWo hWne
    by_cases hWcompl : (W ∩ (Set.Icc (0 : ℝ) 1)ᶜ).Nonempty
    · obtain ⟨x, hxW, hxnot⟩ := hWcompl
      exact ⟨x, hxW, Or.inr hxnot⟩
    · obtain ⟨_, hqW, q, rfl⟩ := Rat.denseRange_cast.inter_open_nonempty W hWo hWne
      have hqIcc : (q : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
        by_contra hnot
        exact hWcompl ⟨(q : ℝ), hqW, hnot⟩
      have hqrat : (q : ℝ) ∈ ratUnitInterval := ⟨hqIcc, q, rfl⟩
      have hqU : (q : ℝ) ∈ U n := mem_iInter.mp (hUeq ▸ hqrat) n
      exact ⟨(q : ℝ), hqW, Or.inl hqU⟩
  have hV_res : (⋂ n : ℕ, V n) ∈ residual ℝ :=
    countable_iInter_mem.mpr fun n ↦ residual_of_dense_open (hVo n) (hVd n)
  have hrat_res : (⋂ q : ℚ, {(q : ℝ)}ᶜ) ∈ residual ℝ :=
    countable_iInter_mem.mpr fun q ↦
      residual_of_dense_open isClosed_singleton.isOpen_compl (dense_compl_singleton (q : ℝ))
  have hinter_dense : Dense ((⋂ n : ℕ, V n) ∩ (⋂ q : ℚ, {(q : ℝ)}ᶜ)) :=
    dense_of_mem_residual (inter_mem hV_res hrat_res)
  obtain ⟨x, hxIoo, hxV, hxQ⟩ :=
    hinter_dense.inter_open_nonempty (Set.Ioo (0 : ℝ) 1) isOpen_Ioo ⟨1 / 2, by norm_num⟩
  have hxIcc : x ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hxIoo
  have hxU : x ∈ ⋂ n : ℕ, U n := mem_iInter.mpr fun n ↦
    (mem_iInter.mp hxV n).resolve_right fun hnot ↦ hnot hxIcc
  obtain ⟨-, q, rfl⟩ := hUeq.symm ▸ hxU
  exact mem_iInter.mp hxQ q rfl

/-- Every real-valued function on `ratUnitInterval` ($[0, 1] \cap \mathbb{Q}$) is piecewise
continuous. -/
theorem isPiecewiseContinuous_ratUnitInterval_all (f : ratUnitInterval → ℝ) :
    IsPiecewiseContinuous f := by
  have _ : Countable ratUnitInterval := countable_ratUnitInterval.to_subtype
  obtain ⟨e, he⟩ := exists_surjective_nat ratUnitInterval
  let K : ℕ → Set ratUnitInterval := fun n ↦ ↑(Finset.image e (Finset.range (n + 1)))
  have hKm : Monotone K := fun m n hmn ↦ by
    exact Finset.coe_subset.mpr
      (Finset.image_subset_image (Finset.range_mono (Nat.add_le_add_right hmn 1)))
  have hKne (n : ℕ) : (K n).Nonempty :=
    ⟨e 0, Finset.mem_coe.mpr (Finset.mem_image_of_mem e (Finset.mem_range.mpr (Nat.succ_pos n)))⟩
  have hKfin (n : ℕ) : (K n).Finite := Finset.finite_toSet _
  have hKc (n : ℕ) : IsClosed (K n) := (hKfin n).isClosed
  have hKcov : (⋃ n, K n) = Set.univ := by
    refine eq_univ_of_forall fun a ↦ ?_
    obtain ⟨n, rfl⟩ := he a
    exact mem_iUnion.mpr ⟨n,
      Finset.mem_coe.mpr (Finset.mem_image_of_mem e (Finset.mem_range.mpr (Nat.lt_succ_self n)))⟩
  have hKcont (n : ℕ) : Continuous ((K n).domRestrict f) := by
    have _ : Finite (K n) := (hKfin n).to_subtype
    have _ : DiscreteTopology (K n) := Finite.instDiscreteTopology
    exact continuous_of_discreteTopology
  exact ⟨K, hKm, hKne, hKc, hKcov, hKcont⟩

/-- Every real-valued function on `ratUnitInterval` ($[0, 1] \cap \mathbb{Q}$) belongs to Baire
class one (`IsBaireClassOne`). -/
theorem isBaireClassOne_ratUnitInterval_all (f : ratUnitInterval → ℝ) :
    IsBaireClassOne f :=
  (isPiecewiseContinuous_ratUnitInterval_all f).isBaireClassOne_real

/-- On $A = [0, 1] \cap \mathbb{Q}$, $\mathscr{P}(A, \mathbb{R}) = \mathbb{R}^A$. -/
theorem setOf_isPiecewiseContinuous_ratUnitInterval_eq_univ :
    {f : ratUnitInterval → ℝ | IsPiecewiseContinuous f} = Set.univ :=
  eq_univ_of_forall isPiecewiseContinuous_ratUnitInterval_all

/-- On $A = [0, 1] \cap \mathbb{Q}$, $\mathscr{B}_1(A, \mathbb{R}) = \mathbb{R}^A$. -/
theorem setOf_isBaireClassOne_ratUnitInterval_eq_univ :
    {f : ratUnitInterval → ℝ | IsBaireClassOne f} = Set.univ :=
  eq_univ_of_forall isBaireClassOne_ratUnitInterval_all

end RatUnitInterval

/-! ### Kalenda–Spurný bounded Baire-one non-extensible witness -/

section KalendaSpurny

/-- The Kalenda–Spurný indicator function on `ratUnitInterval` ($[0, 1] \cap \mathbb{Q}$), taking
value `1` when the reduced denominator of the unique rational representation is even and `0` when it
is odd. -/
noncomputable def evenDenomIndicator (a : ratUnitInterval) : ℝ := by
  classical
  exact if 2 ∣ (Classical.choose a.2.2).den then 1 else 0

/-- Definitional unfolding of `evenDenomIndicator`. -/
theorem evenDenomIndicator_def (a : ratUnitInterval) :
    evenDenomIndicator a =
      by classical exact if 2 ∣ (Classical.choose a.2.2).den then 1 else 0 :=
  rfl

/-- Evaluating `evenDenomIndicator` at a rational number `q : ℚ` in `[0, 1]` tests whether `q.den`
is divisible by `2`. -/
@[simp]
theorem evenDenomIndicator_ratCast (q : ℚ) (hq : (q : ℝ) ∈ ratUnitInterval) :
    evenDenomIndicator ⟨(q : ℝ), hq⟩ = if 2 ∣ q.den then 1 else 0 := by
  classical
  have hchoose : Classical.choose hq.2 = q := Rat.cast_injective (Classical.choose_spec hq.2)
  rw [evenDenomIndicator_def, hchoose]

/-- `evenDenomIndicator` is everywhere nonnegative. -/
theorem evenDenomIndicator_nonneg (a : ratUnitInterval) : 0 ≤ evenDenomIndicator a := by
  classical
  rw [evenDenomIndicator_def]
  split_ifs <;> norm_num

/-- `evenDenomIndicator` is bounded above by `1`. -/
theorem evenDenomIndicator_le_one (a : ratUnitInterval) : evenDenomIndicator a ≤ 1 := by
  classical
  rw [evenDenomIndicator_def]
  split_ifs <;> norm_num

/-- Pointwise norm bound `‖evenDenomIndicator a‖ ≤ 1`. -/
theorem norm_evenDenomIndicator_le_one (a : ratUnitInterval) : ‖evenDenomIndicator a‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_of_nonneg (evenDenomIndicator_nonneg a)]
  exact evenDenomIndicator_le_one a

/-- `evenDenomIndicator` is bounded (`Memℓp evenDenomIndicator ∞`). -/
theorem memℓp_infty_evenDenomIndicator : Memℓp evenDenomIndicator ∞ :=
  memℓp_infty ⟨1, by rintro _ ⟨a, rfl⟩; exact norm_evenDenomIndicator_le_one a⟩

/-- `evenDenomIndicator` is piecewise continuous on `ratUnitInterval`. -/
theorem isPiecewiseContinuous_evenDenomIndicator : IsPiecewiseContinuous evenDenomIndicator :=
  isPiecewiseContinuous_ratUnitInterval_all evenDenomIndicator

/-- `evenDenomIndicator` belongs to Baire class one on `ratUnitInterval`. -/
theorem isBaireClassOne_evenDenomIndicator : IsBaireClassOne evenDenomIndicator :=
  isBaireClassOne_ratUnitInterval_all evenDenomIndicator

private lemma exists_rat_mem_Ioo_two_dvd_den {u v : ℝ} (huv : u < v) :
    ∃ q : ℚ, (q : ℝ) ∈ Set.Ioo u v ∧ 2 ∣ q.den := by
  obtain ⟨k, hk⟩ :=
    exists_pow_lt_of_lt_one (by linarith : 0 < (v - u) / 5) (by norm_num : (2 : ℝ)⁻¹ < 1)
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hpow_succ_pos : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
  have hk_mul : 5 < (v - u) * (2 : ℝ) ^ k := by
    rw [inv_pow, inv_eq_one_div, div_lt_div_iff₀ hpow_pos (by norm_num)] at hk
    linarith
  have hk_succ : 10 < (v - u) * (2 : ℝ) ^ (k + 1) := by
    have hsucc : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by rw [pow_succ]; ring
    rw [hsucc]
    linarith
  let m : ℤ := 2 * ⌊u * (2 : ℝ) ^ k⌋ + 3
  have hfl_le : (⌊u * (2 : ℝ) ^ k⌋ : ℝ) ≤ u * (2 : ℝ) ^ k := Int.floor_le _
  have hfl_gt : u * (2 : ℝ) ^ k < (⌊u * (2 : ℝ) ^ k⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  have hsucc_u : u * (2 : ℝ) ^ (k + 1) = 2 * (u * (2 : ℝ) ^ k) := by rw [pow_succ]; ring
  have hsucc_v : v * (2 : ℝ) ^ (k + 1) = u * (2 : ℝ) ^ (k + 1) + (v - u) * (2 : ℝ) ^ (k + 1) := by
    ring
  have hm_cast : (m : ℝ) = 2 * (⌊u * (2 : ℝ) ^ k⌋ : ℝ) + 3 := by push_cast [m]; rfl
  have hm_lo : u * (2 : ℝ) ^ (k + 1) < (m : ℝ) := by linarith
  have hm_hi : (m : ℝ) < v * (2 : ℝ) ^ (k + 1) := by linarith
  let q : ℚ := (m : ℚ) / (2 : ℚ) ^ (k + 1)
  have hq_cast : (q : ℝ) = (m : ℝ) / (2 : ℝ) ^ (k + 1) := by push_cast [q]; rfl
  refine ⟨q, ⟨by rw [hq_cast]; exact (lt_div_iff₀ hpow_succ_pos).mpr hm_lo,
    by rw [hq_cast]; exact (div_lt_iff₀ hpow_succ_pos).mpr hm_hi⟩, ?_⟩
  have hden_ne : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hreal_eq : (q.num : ℝ) * (2 : ℝ) ^ (k + 1) = (m : ℝ) * (q.den : ℝ) :=
    (div_eq_div_iff hden_ne hpow_succ_pos.ne').mp ((Rat.cast_def q).symm.trans hq_cast)
  have hint_eq : q.num * (2 : ℤ) ^ (k + 1) = m * (q.den : ℤ) := by exact_mod_cast hreal_eq
  by_contra hndvd
  have hden_mod : q.den % 2 = 1 := by omega
  have hlhs : (q.num * (2 : ℤ) ^ (k + 1)) % 2 = 0 := by
    rw [pow_succ, ← mul_assoc]
    exact Int.mul_emod_left _ 2
  have hrhs : (m * (q.den : ℤ)) % 2 = 1 := by
    rw [Int.mul_emod]
    have hm_mod : m % 2 = 1 := by dsimp [m]; omega
    have hq_mod : (q.den : ℤ) % 2 = 1 := by exact_mod_cast hden_mod
    rw [hm_mod, hq_mod]
    norm_num
  omega

private lemma exists_rat_mem_Ioo_not_two_dvd_den {u v : ℝ} (huv : u < v) :
    ∃ q : ℚ, (q : ℝ) ∈ Set.Ioo u v ∧ ¬ 2 ∣ q.den := by
  obtain ⟨k, hk⟩ :=
    exists_pow_lt_of_lt_one (by linarith : 0 < (v - u) / 2) (by norm_num : (3 : ℝ)⁻¹ < 1)
  have hpow_pos : (0 : ℝ) < (3 : ℝ) ^ k := by positivity
  have hk_mul : 2 < (v - u) * (3 : ℝ) ^ k := by
    rw [inv_pow, inv_eq_one_div, div_lt_div_iff₀ hpow_pos (by norm_num)] at hk
    linarith
  let m : ℤ := ⌊u * (3 : ℝ) ^ k⌋ + 1
  have hfl_le : (⌊u * (3 : ℝ) ^ k⌋ : ℝ) ≤ u * (3 : ℝ) ^ k := Int.floor_le _
  have hfl_gt : u * (3 : ℝ) ^ k < (⌊u * (3 : ℝ) ^ k⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  have hv_split : v * (3 : ℝ) ^ k = u * (3 : ℝ) ^ k + (v - u) * (3 : ℝ) ^ k := by ring
  have hm_cast : (m : ℝ) = (⌊u * (3 : ℝ) ^ k⌋ : ℝ) + 1 := by push_cast [m]; rfl
  have hm_lo : u * (3 : ℝ) ^ k < (m : ℝ) := by linarith
  have hm_hi : (m : ℝ) < v * (3 : ℝ) ^ k := by linarith
  let q : ℚ := (m : ℚ) / (3 : ℚ) ^ k
  have hq_cast : (q : ℝ) = (m : ℝ) / (3 : ℝ) ^ k := by push_cast [q]; rfl
  refine ⟨q, ⟨by rw [hq_cast]; exact (lt_div_iff₀ hpow_pos).mpr hm_lo,
    by rw [hq_cast]; exact (div_lt_iff₀ hpow_pos).mpr hm_hi⟩, ?_⟩
  have hden_ne : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hreal_eq : (q.num : ℝ) * (3 : ℝ) ^ k = (m : ℝ) * (q.den : ℝ) :=
    (div_eq_div_iff hden_ne hpow_pos.ne').mp ((Rat.cast_def q).symm.trans hq_cast)
  have hint_eq : q.num * (3 : ℤ) ^ k = m * (q.den : ℤ) := by exact_mod_cast hreal_eq
  have hnat_eq : q.num.natAbs * 3 ^ k = m.natAbs * q.den := by
    have h1 := congrArg Int.natAbs hint_eq
    simpa [Int.natAbs_mul, Int.natAbs_pow] using h1
  intro hdvd
  have hdvd_lhs : 2 ∣ q.num.natAbs * 3 ^ k :=
    hnat_eq ▸ dvd_mul_of_dvd_right hdvd m.natAbs
  rcases Nat.prime_two.dvd_mul.mp hdvd_lhs with hdvd_num | hdvd_pow
  · have hdvd_gcd : 2 ∣ Nat.gcd q.num.natAbs q.den := Nat.dvd_gcd hdvd_num hdvd
    have hcop : Nat.gcd q.num.natAbs q.den = 1 := q.reduced
    rw [hcop] at hdvd_gcd
    omega
  · have hdvd3 : 2 ∣ 3 := Nat.prime_two.dvd_of_dvd_pow hdvd_pow
    omega

/-- **Kalenda–Spurný non-extensibility on $\mathbb{R}$**: the bounded Baire-one function
`evenDenomIndicator` on $[0, 1] \cap \mathbb{Q}$ admits no Baire-one extension to `ℝ`. -/
theorem kalenda_spurny_no_baireClassOne_extension_real :
    ¬ ∃ F : ℝ → ℝ, IsBaireClassOne F ∧ ∀ a : ratUnitInterval, F a.1 = evenDenomIndicator a := by
  rintro ⟨F, hF, hFext⟩
  obtain ⟨x₀, hx₀Ioo, hx₀cont⟩ :=
    hF.dense_setOf_continuousAt.inter_open_nonempty (Set.Ioo (0 : ℝ) 1) isOpen_Ioo
      ⟨1 / 2, by norm_num⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hx₀cont (1 / 2) (by norm_num)
  let u : ℝ := max 0 (x₀ - δ / 2)
  let v : ℝ := min 1 (x₀ + δ / 2)
  have hu0 : 0 ≤ u := le_max_left 0 _
  have hv1 : v ≤ 1 := min_le_left 1 _
  have hux₀ : u < x₀ := max_lt hx₀Ioo.1 (by linarith)
  have hx₀v : x₀ < v := lt_min hx₀Ioo.2 (by linarith)
  have huv : u < v := hux₀.trans hx₀v
  obtain ⟨q₁, hq₁Ioo, hq₁dvd⟩ := exists_rat_mem_Ioo_two_dvd_den huv
  obtain ⟨q₂, hq₂Ioo, hq₂ndvd⟩ := exists_rat_mem_Ioo_not_two_dvd_den huv
  have hq₁rat : (q₁ : ℝ) ∈ ratUnitInterval :=
    ⟨⟨hu0.trans hq₁Ioo.1.le, hq₁Ioo.2.le.trans hv1⟩, q₁, rfl⟩
  have hq₂rat : (q₂ : ℝ) ∈ ratUnitInterval :=
    ⟨⟨hu0.trans hq₂Ioo.1.le, hq₂Ioo.2.le.trans hv1⟩, q₂, rfl⟩
  have hdist₁ : dist (q₁ : ℝ) x₀ < δ := by
    rw [Real.dist_eq, abs_lt]
    have hlo : x₀ - δ / 2 ≤ u := le_max_right 0 _
    have hhi : v ≤ x₀ + δ / 2 := min_le_right 1 _
    exact ⟨by linarith [hq₁Ioo.1], by linarith [hq₁Ioo.2]⟩
  have hdist₂ : dist (q₂ : ℝ) x₀ < δ := by
    rw [Real.dist_eq, abs_lt]
    have hlo : x₀ - δ / 2 ≤ u := le_max_right 0 _
    have hhi : v ≤ x₀ + δ / 2 := min_le_right 1 _
    exact ⟨by linarith [hq₂Ioo.1], by linarith [hq₂Ioo.2]⟩
  have hF₁ : F (q₁ : ℝ) = 1 := by
    rw [hFext ⟨(q₁ : ℝ), hq₁rat⟩, evenDenomIndicator_ratCast q₁ hq₁rat, ite_eq_left hq₁dvd]
  have hF₂ : F (q₂ : ℝ) = 0 := by
    rw [hFext ⟨(q₂ : ℝ), hq₂rat⟩, evenDenomIndicator_ratCast q₂ hq₂rat, ite_eq_right hq₂ndvd]
  have hb₁ : dist (F (q₁ : ℝ)) (F x₀) < 1 / 2 := hball hdist₁
  have hb₂ : dist (F (q₂ : ℝ)) (F x₀) < 1 / 2 := hball hdist₂
  rw [hF₁, Real.dist_eq] at hb₁
  rw [hF₂, Real.dist_eq, zero_sub, abs_neg] at hb₂
  have htri : (1 : ℝ) ≤ |(1 : ℝ) - F x₀| + |F x₀| := by
    simpa using abs_sub_le (1 : ℝ) (F x₀) 0
  linarith

/-- **Kalenda–Spurný non-extensibility on $[0, 1]$**: the bounded Baire-one function
`evenDenomIndicator` on $[0, 1] \cap \mathbb{Q}$ admits no Baire-one extension to `[0, 1]`. -/
theorem kalenda_spurny_no_baireClassOne_extension_Icc :
    ¬ ∃ F : Set.Icc (0 : ℝ) 1 → ℝ, IsBaireClassOne F ∧
      ∀ a : ratUnitInterval, F ⟨a.1, a.2.1⟩ = evenDenomIndicator a := by
  rintro ⟨F, hF, hFext⟩
  let proj : ℝ → Set.Icc (0 : ℝ) 1 := fun x ↦
    ⟨max 0 (min 1 x), le_max_left 0 _, max_le zero_le_one (min_le_left 1 x)⟩
  have hproj_cont : Continuous proj :=
    Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _
  refine kalenda_spurny_no_baireClassOne_extension_real ⟨F ∘ proj, hF.comp_continuous hproj_cont,
    fun a ↦ ?_⟩
  have hproj_eq : proj a.1 = ⟨a.1, a.2.1⟩ := by
    ext
    change max 0 (min 1 a.1) = a.1
    rw [min_eq_right a.2.1.2, max_eq_right a.2.1.1]
  change F (proj a.1) = evenDenomIndicator a
  rw [hproj_eq, hFext a]

/-- Existence of a bounded Baire-one function in `boundedBaireOneSubmodule ratUnitInterval`
($\mathscr{B}_1^b([0, 1] \cap \mathbb{Q}, \mathbb{R})$) admitting no Baire-one extension to
`[0, 1]`. -/
theorem exists_bounded_baireClassOne_ratUnitInterval_no_extension :
    ∃ f : boundedBaireOneSubmodule ratUnitInterval,
      ¬ ∃ F : Set.Icc (0 : ℝ) 1 → ℝ, IsBaireClassOne F ∧
        ∀ a : ratUnitInterval, F ⟨a.1, a.2.1⟩ = (f.1 : ratUnitInterval → ℝ) a :=
  ⟨⟨⟨evenDenomIndicator, memℓp_infty_evenDenomIndicator⟩, isBaireClassOne_evenDenomIndicator⟩,
    kalenda_spurny_no_baireClassOne_extension_Icc⟩

end KalendaSpurny

/-! ### Sharpness of the Jayne–Rogers intermediate extension domain -/

section JayneRogersSharpness

/-- On $A = [0, 1] \cap \mathbb{Q} \subset \mathbb{R}$, the piecewise continuous function
`evenDenomIndicator` admits no piecewise continuous extension to any intermediate subset
`A₁ ⊇ A` of `ℝ` that is simultaneously $F_\sigma$ and $G_\delta$ in `ℝ`. -/
theorem not_exists_piecewiseContinuous_delta02_extension_ratUnitInterval :
    ¬ ∃ (A₁ : Set ℝ) (hA : ratUnitInterval ⊆ A₁) (fBar : A₁ → ℝ),
      Descriptive.IsBoldfaceSigma0 2 A₁ ∧ IsGδ A₁ ∧ IsPiecewiseContinuous fBar ∧
      ∀ a : ratUnitInterval, fBar ⟨a.1, hA a.2⟩ = evenDenomIndicator a := by
  rintro ⟨A₁, hA, fBar, hAFσ, hAGδ, hfBar, hfBar_ext⟩
  obtain ⟨F, hFpc, hFext⟩ := sieg_wojtowicz_piecewiseContinuous_extension
    (ratUnitInterval_nonempty.mono hA) hAFσ hAGδ hfBar
  refine kalenda_spurny_no_baireClassOne_extension_real ⟨F, hFpc.isBaireClassOne_real, fun a ↦ ?_⟩
  rw [hFext ⟨a.1, hA a.2⟩, hfBar_ext a]

/-- In the Jayne–Rogers piecewise continuous extension theorem, one cannot strengthen the conclusion
that the intermediate domain `A₁ ⊇ A` is the intersection of a $G_\delta$ set and an $F_\sigma$ set
to require `A₁` itself to be simultaneously $F_\sigma$ and $G_\delta$ in `X`. -/
theorem not_forall_jayne_rogers_simultaneous_fSigma_gDelta :
    ¬ ∀ (X : Type) [MetricSpace X] (A : Set X), A.Nonempty →
      ∀ f : A → ℝ, IsPiecewiseContinuous f →
        ∃ (A₁ : Set X) (hAA₁ : A ⊆ A₁) (fBar : A₁ → ℝ),
          Descriptive.IsBoldfaceSigma0 2 A₁ ∧ IsGδ A₁ ∧
          IsPiecewiseContinuous fBar ∧
          ∀ a : A, fBar ⟨a.1, hAA₁ a.2⟩ = f a := by
  intro hall
  exact not_exists_piecewiseContinuous_delta02_extension_ratUnitInterval
    (hall ℝ ratUnitInterval ratUnitInterval_nonempty evenDenomIndicator
      isPiecewiseContinuous_evenDenomIndicator)

end JayneRogersSharpness

end Papers.arxiv_2312_03765
