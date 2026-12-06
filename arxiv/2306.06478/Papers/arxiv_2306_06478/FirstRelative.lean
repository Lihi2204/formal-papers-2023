module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enrique Macías-Virgós, Reihaneh Mehrabi,
   "Relative De Rham cohomology in diffeological spaces", arXiv:2306.06478,
   https://arxiv.org/abs/2306.06478. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Diffeology.ExteriorProduct
public import Papers.arxiv_2306_06478.Join

/-!
# First Relative De Rham Cohomology, Relative Cup Product, and Vanishing for Generating Families

This module formalizes the first relative De Rham complex
$\Omega^\bullet(X, \alpha) = \ker\alpha^*$, its relative cohomology $H^\bullet(X, \alpha)$, the
relative cup product on binary joins, and the vanishing theorem for generating families from
Enrique Macías-Virgós and Reihaneh Mehrabi, *Relative De Rham cohomology in diffeological spaces*
(`arXiv:2306.06478v1`, Sections 5, 6, and 7):

1. **First relative De Rham complex and cohomology**: for any smooth map $\alpha : U \to X$ between
   diffeological spaces, we define the subcomplex `firstRelForms k α hα = ker(α*)`, its exterior
   derivative `firstRelExtDeriv`, closed and exact submodules `firstRelClosedForms` and
   `firstRelExactForms`, quotient cohomology `FirstRelCohomology k α hα`, canonical map
   `firstRelToAbs` into absolute De Rham cohomology, invariance under diffeomorphisms over `X`
   (`firstRelCohomEquivOfDiffeo`), and vanishing for subductions.
2. **First relative cup product**: for smooth maps $\alpha : U \to X$ and $\beta : V \to X$, we
   prove that $\omega \in \ker\alpha^*$ and $\mu \in \ker\beta^*$ satisfy
   $\omega \wedge \mu \in \ker(\alpha * \beta)^*$ via local plot factorization on `Join α β`,
   construct the bilinear relative cup product
   `firstRelCup : H^r(X, α) →ₗ[ℝ] H^s(X, β) →ₗ[ℝ] H^{r+s}(X, α * β)`, prove compatibility with the
   absolute cup product (`firstRelToAbs_firstRelCup`), and establish graded commutativity across
   `joinSwap` (`firstRelCup_comm`).
3. **Vanishing for generating families**: for any generating family $\alpha$, the multi-join and
   iterated binary join complexes vanish (`firstRelForms_eq_bot_of_isGeneratingFamily`,
   `subsingleton_firstRelCohomology_of_isGeneratingFamily`,
   `subsingleton_firstRelCohomology_iterJoin_of_isGeneratingFamily`), implying that iterated
   relative and lifted absolute cup products of $n + 1$ classes vanish.

## Main declarations

* `Papers.arxiv_2306_06478.firstRelForms`, `Papers.arxiv_2306_06478.firstRelCastDeg`,
  `Papers.arxiv_2306_06478.firstRelExtDeriv`, `Papers.arxiv_2306_06478.firstRelClosedForms`,
  `Papers.arxiv_2306_06478.firstRelExactForms`,
  `Papers.arxiv_2306_06478.firstRelExactForms_le_closedForms`.
* `Papers.arxiv_2306_06478.FirstRelCohomology`, `Papers.arxiv_2306_06478.firstRelCohomMk`,
  `Papers.arxiv_2306_06478.firstRelCohomCastDeg`, `Papers.arxiv_2306_06478.firstRelToAbs`,
  `Papers.arxiv_2306_06478.firstRelCohomEquivOfDiffeo`,
  `Papers.arxiv_2306_06478.firstRelForms_eq_bot_of_isSubduction`,
  `Papers.arxiv_2306_06478.subsingleton_firstRelCohomology_of_isSubduction`.
* `Papers.arxiv_2306_06478.wedge_mem_firstRelForms`, `Papers.arxiv_2306_06478.firstRelCup`,
  `Papers.arxiv_2306_06478.firstRelCup_mk`, `Papers.arxiv_2306_06478.firstRelToAbs_firstRelCup`,
  `Papers.arxiv_2306_06478.firstRelCup_comm`.
* `Papers.arxiv_2306_06478.firstRelForms_eq_bot_of_isGeneratingFamily`,
  `Papers.arxiv_2306_06478.subsingleton_firstRelCohomology_of_isGeneratingFamily`,
  `Papers.arxiv_2306_06478.subsingleton_firstRelCohomology_iterJoin_of_isGeneratingFamily`,
  `Papers.arxiv_2306_06478.iterFirstRelCup`, `Papers.arxiv_2306_06478.iterAbsCup`,
  `Papers.arxiv_2306_06478.iterAbsCup_firstRelToAbs_eq_zero_of_isGeneratingFamily`.

## Source correspondence

* `arXiv:2306.06478v1` (`main.tex`):
  Section 5, Section 6 (Definition 6.1, well-definedness Proposition 6.2),
  Section 7, Section 9 (first half of Theorem 9.7).

## Formalization Notes

None.
-/

public section

noncomputable section

open Function Set Diffeology TauCeti.Diffeology
open scoped Topology Diffeology

namespace Papers.arxiv_2306_06478

/-! ### 1. First relative De Rham complex and cohomology -/

section FirstRelComplex

variable {U X : Type*} [DiffeologicalSpace U] [DiffeologicalSpace X]

/-- The submodule $\Omega^k(X, \alpha) = \ker \alpha^*$ of real differential `k`-forms on `X` whose
pullback along a smooth map `α : U → X` vanishes. -/
@[expose] def firstRelForms (k : ℕ) (α : U → X) (hα : DSmooth α) :
    Submodule ℝ (RealDifferentialForm k X) :=
  LinearMap.ker (DifferentialForm.pullback hα)

/-- Definitional unfolding of `firstRelForms k α hα` as `LinearMap.ker (pullback hα)`. -/
theorem firstRelForms_def (k : ℕ) (α : U → X) (hα : DSmooth α) :
    firstRelForms k α hα = LinearMap.ker (DifferentialForm.pullback hα) := rfl

@[simp, grind =] theorem mem_firstRelForms_iff {k : ℕ} {α : U → X} {hα : DSmooth α}
    {ω : RealDifferentialForm k X} :
    ω ∈ firstRelForms k α hα ↔ DifferentialForm.pullback hα ω = 0 := Iff.rfl

/-- Exterior differentiation preserves the kernel `firstRelForms k α hα`. -/
theorem extDeriv_mem_firstRelForms {k : ℕ} {α : U → X} {hα : DSmooth α}
    {ω : RealDifferentialForm k X} (hω : ω ∈ firstRelForms k α hα) :
    DifferentialForm.extDeriv ω ∈ firstRelForms (k + 1) α hα := by
  rw [mem_firstRelForms_iff] at hω ⊢
  rw [DifferentialForm.pullback_extDeriv, hω, map_zero]

/-- Degree transport preserves membership in `firstRelForms`. -/
theorem castDeg_mem_firstRelForms {k l : ℕ} (h : k = l) {α : U → X} {hα : DSmooth α}
    {ω : RealDifferentialForm k X} :
    DifferentialForm.castDeg h ω ∈ firstRelForms l α hα ↔ ω ∈ firstRelForms k α hα := by
  subst h
  exact Iff.rfl

/-- Canonical `ℝ`-linear equivalence transporting first relative forms across a degree equality
`h : k = l`. -/
@[expose] def firstRelCastDeg {k l : ℕ} (h : k = l) (α : U → X) (hα : DSmooth α) :
    firstRelForms k α hα ≃ₗ[ℝ] firstRelForms l α hα :=
  h ▸ LinearEquiv.refl ℝ (firstRelForms k α hα)

@[simp, grind =] theorem coe_firstRelCastDeg {k l : ℕ} (h : k = l) (α : U → X) (hα : DSmooth α)
    (ω : firstRelForms k α hα) :
    (firstRelCastDeg h α hα ω : RealDifferentialForm l X) = DifferentialForm.castDeg h ω.1 := by
  subst h
  rfl

@[simp] theorem firstRelCastDeg_refl (k : ℕ) (α : U → X) (hα : DSmooth α) :
    firstRelCastDeg (rfl : k = k) α hα = LinearEquiv.refl ℝ (firstRelForms k α hα) := rfl

@[simp] theorem firstRelCastDeg_symm {k l : ℕ} (h : k = l) (α : U → X) (hα : DSmooth α) :
    (firstRelCastDeg h α hα).symm = firstRelCastDeg h.symm α hα := by
  subst h
  rfl

@[simp] theorem firstRelCastDeg_firstRelCastDeg {k l m : ℕ} (h₁ : k = l) (h₂ : l = m)
    (α : U → X) (hα : DSmooth α) (ω : firstRelForms k α hα) :
    firstRelCastDeg h₂ α hα (firstRelCastDeg h₁ α hα ω) =
      firstRelCastDeg (h₁.trans h₂) α hα ω := by
  subst h₁ h₂
  rfl

/-- Exterior derivative restricted to the first relative De Rham complex
$\Omega^k(X, \alpha) \to_{\mathbb{R}} \Omega^{k+1}(X, \alpha)$. -/
@[expose] def firstRelExtDeriv (k : ℕ) (α : U → X) (hα : DSmooth α) :
    firstRelForms k α hα →ₗ[ℝ] firstRelForms (k + 1) α hα :=
  LinearMap.codRestrict (firstRelForms (k + 1) α hα)
    (DifferentialForm.extDeriv.comp (firstRelForms k α hα).subtype)
    fun ω ↦ extDeriv_mem_firstRelForms ω.2

@[simp, grind =] theorem firstRelExtDeriv_coe {k : ℕ} {α : U → X} {hα : DSmooth α}
    (ω : firstRelForms k α hα) :
    (firstRelExtDeriv k α hα ω : RealDifferentialForm (k + 1) X) =
      DifferentialForm.extDeriv ω.1 := rfl

/-- Nilpotency $d^2 = 0$ on the first relative De Rham complex. -/
@[simp] theorem firstRelExtDeriv_firstRelExtDeriv {k : ℕ} {α : U → X} {hα : DSmooth α}
    (ω : firstRelForms k α hα) :
    firstRelExtDeriv (k + 1) α hα (firstRelExtDeriv k α hα ω) = 0 :=
  Subtype.ext (DifferentialForm.extDeriv_extDeriv ω.1)

/-- Operator form of $d^2 = 0$ on the first relative De Rham complex. -/
@[simp] theorem firstRelExtDeriv_comp_firstRelExtDeriv (k : ℕ) (α : U → X) (hα : DSmooth α) :
    (firstRelExtDeriv (k + 1) α hα).comp (firstRelExtDeriv k α hα) = 0 :=
  LinearMap.ext firstRelExtDeriv_firstRelExtDeriv

/-- Exterior differentiation on `firstRelForms` commutes with degree transport. -/
theorem firstRelExtDeriv_firstRelCastDeg {k l : ℕ} (h : k = l) (α : U → X) (hα : DSmooth α)
    (ω : firstRelForms k α hα) :
    firstRelExtDeriv l α hα (firstRelCastDeg h α hα ω) =
      firstRelCastDeg (congrArg (· + 1) h) α hα (firstRelExtDeriv k α hα ω) := by
  subst h
  rfl

/-- Closed `k`-forms (relative `k`-cocycles) in the first relative De Rham complex
$\Omega^\bullet(X, \alpha)$. -/
@[expose] def firstRelClosedForms (k : ℕ) (α : U → X) (hα : DSmooth α) :
    Submodule ℝ (firstRelForms k α hα) :=
  LinearMap.ker (firstRelExtDeriv k α hα)

/-- Exact `k`-forms (relative `k`-coboundaries) in the first relative De Rham complex
$\Omega^\bullet(X, \alpha)$: `⊥` in degree `0` and `range (firstRelExtDeriv k α hα)` in degree
`k + 1`. -/
@[expose] def firstRelExactForms : (k : ℕ) → {U X : Type*} → [DiffeologicalSpace U] →
    [DiffeologicalSpace X] → (α : U → X) → (hα : DSmooth α) →
    Submodule ℝ (firstRelForms k α hα)
  | 0, _, _, _, _, _, _ => ⊥
  | k + 1, _, _, _, _, α, hα => LinearMap.range (firstRelExtDeriv k α hα)

@[simp, grind =] theorem mem_firstRelClosedForms_iff {k : ℕ} {α : U → X} {hα : DSmooth α}
    {ω : firstRelForms k α hα} :
    ω ∈ firstRelClosedForms k α hα ↔ firstRelExtDeriv k α hα ω = 0 := Iff.rfl

/-- Membership in `firstRelClosedForms` is equivalent to vanishing of the ambient exterior
derivative. -/
theorem mem_firstRelClosedForms_iff_extDeriv {k : ℕ} {α : U → X} {hα : DSmooth α}
    {ω : firstRelForms k α hα} :
    ω ∈ firstRelClosedForms k α hα ↔ DifferentialForm.extDeriv ω.1 = 0 := by
  rw [mem_firstRelClosedForms_iff, Subtype.ext_iff, firstRelExtDeriv_coe, ZeroMemClass.coe_zero]

/-- Underlying form of a relative cocycle is a closed differential form on `X`. -/
theorem coe_mem_closedForms_of_mem_firstRelClosedForms {k : ℕ} {α : U → X} {hα : DSmooth α}
    {ω : firstRelForms k α hα} (hω : ω ∈ firstRelClosedForms k α hα) :
    ω.1 ∈ DifferentialForm.closedForms k X ℝ :=
  mem_firstRelClosedForms_iff_extDeriv.mp hω

@[simp, grind =] theorem mem_firstRelExactForms_zero_iff {α : U → X} {hα : DSmooth α}
    {ω : firstRelForms 0 α hα} :
    ω ∈ firstRelExactForms 0 α hα ↔ ω = 0 := Submodule.mem_bot ℝ

@[simp, grind =] theorem mem_firstRelExactForms_succ_iff {k : ℕ} {α : U → X} {hα : DSmooth α}
    {ω : firstRelForms (k + 1) α hα} :
    ω ∈ firstRelExactForms (k + 1) α hα ↔
      ∃ η : firstRelForms k α hα, firstRelExtDeriv k α hα η = ω := LinearMap.mem_range

/-- The exterior derivative of any first relative `k`-form is exact in degree `k + 1`. -/
theorem firstRelExtDeriv_mem_exactForms {k : ℕ} {α : U → X} {hα : DSmooth α}
    (ω : firstRelForms k α hα) :
    firstRelExtDeriv k α hα ω ∈ firstRelExactForms (k + 1) α hα := ⟨ω, rfl⟩

/-- Every exact form in the first relative De Rham complex is closed. -/
theorem firstRelExactForms_le_closedForms (k : ℕ) (α : U → X) (hα : DSmooth α) :
    firstRelExactForms k α hα ≤ firstRelClosedForms k α hα := by
  cases k with
  | zero => exact bot_le
  | succ k =>
    rintro _ ⟨η, rfl⟩
    exact firstRelExtDeriv_firstRelExtDeriv η

/-- Underlying form of a relative coboundary is an exact differential form on `X`. -/
theorem coe_mem_exactForms_of_mem_firstRelExactForms {k : ℕ} {α : U → X} {hα : DSmooth α}
    {ω : firstRelForms k α hα} (hω : ω ∈ firstRelExactForms k α hα) :
    ω.1 ∈ DifferentialForm.exactForms k X ℝ := by
  cases k with
  | zero =>
    rw [mem_firstRelExactForms_zero_iff] at hω
    rw [DifferentialForm.mem_exactForms_zero_iff, hω, ZeroMemClass.coe_zero]
  | succ k =>
    rw [mem_firstRelExactForms_succ_iff] at hω
    obtain ⟨η, rfl⟩ := hω
    exact ⟨η.1, rfl⟩

/-- Degree transport preserves membership in `firstRelClosedForms`. -/
theorem firstRelCastDeg_mem_closedForms {k l : ℕ} (h : k = l) {α : U → X} {hα : DSmooth α}
    {ω : firstRelForms k α hα} :
    firstRelCastDeg h α hα ω ∈ firstRelClosedForms l α hα ↔ ω ∈ firstRelClosedForms k α hα := by
  subst h
  exact Iff.rfl

@[simp] theorem firstRelCastDeg_mem_exactForms {k l : ℕ} (h : k = l) {α : U → X} {hα : DSmooth α}
    {ω : firstRelForms k α hα} :
    firstRelCastDeg h α hα ω ∈ firstRelExactForms l α hα ↔ ω ∈ firstRelExactForms k α hα := by
  subst h
  exact Iff.rfl

/-- The `k`-th first relative De Rham cohomology space $H^k(X, \alpha)$ of a smooth map
$\alpha : U \to X$, defined as the cohomology of the kernel complex
$(\Omega^\bullet(X, \alpha), d)$. -/
@[expose] def FirstRelCohomology (k : ℕ) (α : U → X) (hα : DSmooth α) : Type _ :=
  firstRelClosedForms k α hα ⧸
    (firstRelExactForms k α hα).comap (firstRelClosedForms k α hα).subtype

/-- Additive commutative group structure on `FirstRelCohomology k α hα`. -/
instance instAddCommGroupFirstRelCohomology {k : ℕ} {α : U → X} {hα : DSmooth α} :
    AddCommGroup (FirstRelCohomology k α hα) :=
  inferInstanceAs (AddCommGroup (firstRelClosedForms k α hα ⧸
    (firstRelExactForms k α hα).comap (firstRelClosedForms k α hα).subtype))

/-- Real vector space structure on `FirstRelCohomology k α hα`. -/
instance instModuleFirstRelCohomology {k : ℕ} {α : U → X} {hα : DSmooth α} :
    Module ℝ (FirstRelCohomology k α hα) :=
  inferInstanceAs (Module ℝ (firstRelClosedForms k α hα ⧸
    (firstRelExactForms k α hα).comap (firstRelClosedForms k α hα).subtype))

/-- Canonical quotient map sending a closed relative `k`-form to its class in
`FirstRelCohomology k α hα`. -/
@[expose] def firstRelCohomMk (k : ℕ) (α : U → X) (hα : DSmooth α) :
    firstRelClosedForms k α hα →ₗ[ℝ] FirstRelCohomology k α hα :=
  Submodule.mkQ ((firstRelExactForms k α hα).comap (firstRelClosedForms k α hα).subtype)

/-- Every class in `FirstRelCohomology k α hα` is represented by a closed relative `k`-form. -/
theorem firstRelCohomMk_surjective (k : ℕ) (α : U → X) (hα : DSmooth α) :
    Surjective (firstRelCohomMk k α hα) :=
  Submodule.mkQ_surjective _

@[simp, grind =] theorem firstRelCohomMk_eq_zero_iff {k : ℕ} {α : U → X} {hα : DSmooth α}
    {ω : firstRelClosedForms k α hα} :
    firstRelCohomMk k α hα ω = 0 ↔ ω.1 ∈ firstRelExactForms k α hα :=
  Submodule.Quotient.mk_eq_zero _

/-- Two closed relative `k`-forms represent the same class in `FirstRelCohomology k α hα` if and
only if their difference is exact in `firstRelForms k α hα`. -/
theorem firstRelCohomMk_eq_mk_iff {k : ℕ} {α : U → X} {hα : DSmooth α}
    {ω₁ ω₂ : firstRelClosedForms k α hα} :
    firstRelCohomMk k α hα ω₁ = firstRelCohomMk k α hα ω₂ ↔
      (ω₁.1 - ω₂.1) ∈ firstRelExactForms k α hα := by
  rw [← sub_eq_zero, ← map_sub, firstRelCohomMk_eq_zero_iff, Submodule.coe_sub]

/-- Canonical `ℝ`-linear equivalence transporting first relative cohomology classes across a degree
equality `h : k = l`. -/
@[expose] def firstRelCohomCastDeg {k l : ℕ} (h : k = l) (α : U → X) (hα : DSmooth α) :
    FirstRelCohomology k α hα ≃ₗ[ℝ] FirstRelCohomology l α hα :=
  h ▸ LinearEquiv.refl ℝ (FirstRelCohomology k α hα)

@[simp, grind =] theorem firstRelCohomCastDeg_mk {k l : ℕ} (h : k = l) (α : U → X) (hα : DSmooth α)
    (ω : firstRelClosedForms k α hα) :
    firstRelCohomCastDeg h α hα (firstRelCohomMk k α hα ω) =
      firstRelCohomMk l α hα
        ⟨firstRelCastDeg h α hα ω.1, (firstRelCastDeg_mem_closedForms h).mpr ω.2⟩ := by
  subst h
  rfl

@[simp] theorem firstRelCohomCastDeg_refl (k : ℕ) (α : U → X) (hα : DSmooth α) :
    firstRelCohomCastDeg (rfl : k = k) α hα = LinearEquiv.refl ℝ (FirstRelCohomology k α hα) := rfl

@[simp] theorem firstRelCohomCastDeg_symm {k l : ℕ} (h : k = l) (α : U → X) (hα : DSmooth α) :
    (firstRelCohomCastDeg h α hα).symm = firstRelCohomCastDeg h.symm α hα := by
  subst h
  rfl

@[simp] theorem firstRelCohomCastDeg_castDeg {k l m : ℕ} (h₁ : k = l) (h₂ : l = m)
    (α : U → X) (hα : DSmooth α) (c : FirstRelCohomology k α hα) :
    firstRelCohomCastDeg h₂ α hα (firstRelCohomCastDeg h₁ α hα c) =
      firstRelCohomCastDeg (h₁.trans h₂) α hα c := by
  subst h₁ h₂
  rfl

/-- Canonical `ℝ`-linear map $H^k(X, \alpha) \to H^k_{\mathrm{dR}}(X)$ induced by the inclusion
$\Omega^\bullet(X, \alpha) \hookrightarrow \Omega^\bullet(X)$. -/
@[expose] def firstRelToAbs (k : ℕ) (α : U → X) (hα : DSmooth α) :
    FirstRelCohomology k α hα →ₗ[ℝ] RealDeRhamCohomology k X :=
  Submodule.mapQ
    ((firstRelExactForms k α hα).comap (firstRelClosedForms k α hα).subtype)
    ((DifferentialForm.exactForms k X ℝ).comap (DifferentialForm.closedForms k X ℝ).subtype)
    (LinearMap.codRestrict (DifferentialForm.closedForms k X ℝ)
      ((firstRelForms k α hα).subtype.comp (firstRelClosedForms k α hα).subtype)
      fun ω ↦ coe_mem_closedForms_of_mem_firstRelClosedForms ω.2)
    fun _ hω ↦ coe_mem_exactForms_of_mem_firstRelExactForms hω

@[simp, grind =] theorem firstRelToAbs_mk {k : ℕ} {α : U → X} {hα : DSmooth α}
    (ω : firstRelClosedForms k α hα) :
    firstRelToAbs k α hα (firstRelCohomMk k α hα ω) =
      DeRhamCohomology.mk ⟨ω.1.1, coe_mem_closedForms_of_mem_firstRelClosedForms ω.2⟩ := rfl

/-- The map `firstRelToAbs` commutes with degree transport. -/
theorem firstRelToAbs_castDeg {k l : ℕ} (h : k = l) (α : U → X) (hα : DSmooth α)
    (c : FirstRelCohomology k α hα) :
    firstRelToAbs l α hα (firstRelCohomCastDeg h α hα c) =
      DeRhamCohomology.castDeg h (firstRelToAbs k α hα c) := by
  subst h
  rfl

/-- If a diffeomorphism `e : U ≃ᵈ V` satisfies `β ∘ e = α`, then `α` and `β` define the exact same
submodule of first relative `k`-forms on `X`. -/
theorem firstRelForms_eq_of_diffeo {V : Type*} [DiffeologicalSpace V] {k : ℕ}
    (e : U ≃ᵈ V) {α : U → X} {β : V → X} (hα : DSmooth α) (hβ : DSmooth β) (he : β ∘ e = α) :
    firstRelForms k α hα = firstRelForms k β hβ := by
  ext ω
  simp only [mem_firstRelForms_iff]
  have hpull : DifferentialForm.pullback hα ω =
      e.differentialFormPullback (DifferentialForm.pullback hβ ω) := by
    ext m p hp z v
    simp only [DifferentialForm.pullback_evalPlot, DDiffeomorph.differentialFormPullback_apply]
    have hcomp : α ∘ p = β ∘ (e ∘ p) := by rw [← Function.comp_assoc, he]
    rw [ω.evalPlot_congr (hp₂ := (hp.dSmooth_comp e.dSmooth_toFun).dSmooth_comp hβ) hcomp]
    rfl
  rw [hpull, map_eq_zero_iff _ e.differentialFormPullback.injective]

/-- Canonical `ℝ`-linear equivalence `firstRelForms k α hα ≃ₗ[ℝ] firstRelForms k β hβ` induced by a
diffeomorphism `e : U ≃ᵈ V` over `X`. -/
@[expose] def firstRelFormsEquivOfDiffeo {V : Type*} [DiffeologicalSpace V] {k : ℕ}
    (e : U ≃ᵈ V) {α : U → X} {β : V → X} (hα : DSmooth α) (hβ : DSmooth β) (he : β ∘ e = α) :
    firstRelForms k α hα ≃ₗ[ℝ] firstRelForms k β hβ :=
  LinearEquiv.ofEq _ _ (firstRelForms_eq_of_diffeo e hα hβ he)

@[simp] theorem coe_firstRelFormsEquivOfDiffeo {V : Type*} [DiffeologicalSpace V] {k : ℕ}
    (e : U ≃ᵈ V) {α : U → X} {β : V → X} (hα : DSmooth α) (hβ : DSmooth β) (he : β ∘ e = α)
    (ω : firstRelForms k α hα) :
    (firstRelFormsEquivOfDiffeo e hα hβ he ω : RealDifferentialForm k X) = ω.1 := rfl

/-- `firstRelFormsEquivOfDiffeo` preserves closedness of relative forms. -/
theorem firstRelFormsEquivOfDiffeo_mem_closed {V : Type*} [DiffeologicalSpace V] {k : ℕ}
    (e : U ≃ᵈ V) {α : U → X} {β : V → X} (hα : DSmooth α) (hβ : DSmooth β) (he : β ∘ e = α)
    {ω : firstRelForms k α hα} :
    firstRelFormsEquivOfDiffeo e hα hβ he ω ∈ firstRelClosedForms k β hβ ↔
      ω ∈ firstRelClosedForms k α hα := by
  simp only [mem_firstRelClosedForms_iff_extDeriv, coe_firstRelFormsEquivOfDiffeo]

/-- `firstRelFormsEquivOfDiffeo` preserves exactness of relative forms. -/
theorem firstRelFormsEquivOfDiffeo_mem_exact {V : Type*} [DiffeologicalSpace V] {k : ℕ}
    (e : U ≃ᵈ V) {α : U → X} {β : V → X} (hα : DSmooth α) (hβ : DSmooth β) (he : β ∘ e = α)
    {ω : firstRelForms k α hα} :
    firstRelFormsEquivOfDiffeo e hα hβ he ω ∈ firstRelExactForms k β hβ ↔
      ω ∈ firstRelExactForms k α hα := by
  cases k with
  | zero =>
    simp only [mem_firstRelExactForms_zero_iff, Subtype.ext_iff, coe_firstRelFormsEquivOfDiffeo,
      ZeroMemClass.coe_zero]
  | succ k =>
    simp only [mem_firstRelExactForms_succ_iff, Subtype.ext_iff, firstRelExtDeriv_coe,
      coe_firstRelFormsEquivOfDiffeo]
    constructor
    · rintro ⟨η, hη⟩
      exact ⟨(firstRelFormsEquivOfDiffeo e hα hβ he).symm η, hη⟩
    · rintro ⟨η, hη⟩
      exact ⟨firstRelFormsEquivOfDiffeo e hα hβ he η, hη⟩

/-- Canonical `ℝ`-linear equivalence `firstRelClosedForms k α hα ≃ₗ[ℝ] firstRelClosedForms k β hβ`
induced by a diffeomorphism `e : U ≃ᵈ V` over `X`. -/
@[expose] def firstRelClosedEquivOfDiffeo {V : Type*} [DiffeologicalSpace V] {k : ℕ}
    (e : U ≃ᵈ V) {α : U → X} {β : V → X} (hα : DSmooth α) (hβ : DSmooth β) (he : β ∘ e = α) :
    firstRelClosedForms k α hα ≃ₗ[ℝ] firstRelClosedForms k β hβ where
  toFun ω := ⟨firstRelFormsEquivOfDiffeo e hα hβ he ω.1,
    (firstRelFormsEquivOfDiffeo_mem_closed e hα hβ he).mpr ω.2⟩
  invFun ω := ⟨(firstRelFormsEquivOfDiffeo e hα hβ he).symm ω.1,
    (firstRelFormsEquivOfDiffeo_mem_closed e hα hβ he).mp (by
      simpa only [LinearEquiv.apply_symm_apply] using ω.2)⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext (Subtype.ext rfl)
  map_add' _ _ := Subtype.ext (Subtype.ext rfl)
  map_smul' _ _ := Subtype.ext (Subtype.ext rfl)

/-- Diffeomorphism invariance of first relative De Rham cohomology over `X`: if `e : U ≃ᵈ V`
satisfies `β ∘ e = α`, then `FirstRelCohomology k α hα ≃ₗ[ℝ] FirstRelCohomology k β hβ`. -/
@[expose] def firstRelCohomEquivOfDiffeo {V : Type*} [DiffeologicalSpace V] {k : ℕ}
    (e : U ≃ᵈ V) {α : U → X} {β : V → X} (hα : DSmooth α) (hβ : DSmooth β) (he : β ∘ e = α) :
    FirstRelCohomology k α hα ≃ₗ[ℝ] FirstRelCohomology k β hβ :=
  { Submodule.mapQ
      ((firstRelExactForms k α hα).comap (firstRelClosedForms k α hα).subtype)
      ((firstRelExactForms k β hβ).comap (firstRelClosedForms k β hβ).subtype)
      (firstRelClosedEquivOfDiffeo e hα hβ he).toLinearMap
      (fun _ hω ↦ (firstRelFormsEquivOfDiffeo_mem_exact e hα hβ he).mpr hω) with
    invFun := Submodule.mapQ
      ((firstRelExactForms k β hβ).comap (firstRelClosedForms k β hβ).subtype)
      ((firstRelExactForms k α hα).comap (firstRelClosedForms k α hα).subtype)
      (firstRelClosedEquivOfDiffeo e hα hβ he).symm.toLinearMap
      (fun ω hω ↦ by
        refine (firstRelFormsEquivOfDiffeo_mem_exact e hα hβ he).mp ?_
        change firstRelFormsEquivOfDiffeo e hα hβ he
          ((firstRelFormsEquivOfDiffeo e hα hβ he).symm ω.1) ∈ firstRelExactForms k β hβ
        rw [LinearEquiv.apply_symm_apply]
        exact hω)
    left_inv := fun c ↦ by
      obtain ⟨ω, rfl⟩ := firstRelCohomMk_surjective k α hα c
      change firstRelCohomMk k α hα ((firstRelClosedEquivOfDiffeo e hα hβ he).symm
        ((firstRelClosedEquivOfDiffeo e hα hβ he) ω)) = firstRelCohomMk k α hα ω
      rw [LinearEquiv.symm_apply_apply]
    right_inv := fun c ↦ by
      obtain ⟨ω, rfl⟩ := firstRelCohomMk_surjective k β hβ c
      change firstRelCohomMk k β hβ ((firstRelClosedEquivOfDiffeo e hα hβ he)
        ((firstRelClosedEquivOfDiffeo e hα hβ he).symm ω)) = firstRelCohomMk k β hβ ω
      rw [LinearEquiv.apply_symm_apply] }

@[simp, grind =] theorem firstRelCohomEquivOfDiffeo_mk {V : Type*} [DiffeologicalSpace V] {k : ℕ}
    (e : U ≃ᵈ V) {α : U → X} {β : V → X} (hα : DSmooth α) (hβ : DSmooth β) (he : β ∘ e = α)
    (ω : firstRelClosedForms k α hα) :
    firstRelCohomEquivOfDiffeo e hα hβ he (firstRelCohomMk k α hα ω) =
      firstRelCohomMk k β hβ ⟨firstRelFormsEquivOfDiffeo e hα hβ he ω.1,
        (firstRelFormsEquivOfDiffeo_mem_closed e hα hβ he).mpr ω.2⟩ :=
  rfl

/-- `firstRelCohomEquivOfDiffeo` commutes with the canonical map into absolute De Rham
cohomology. -/
@[simp] theorem firstRelToAbs_firstRelCohomEquivOfDiffeo {V : Type*} [DiffeologicalSpace V] {k : ℕ}
    (e : U ≃ᵈ V) {α : U → X} {β : V → X} (hα : DSmooth α) (hβ : DSmooth β) (he : β ∘ e = α)
    (c : FirstRelCohomology k α hα) :
    firstRelToAbs k β hβ (firstRelCohomEquivOfDiffeo e hα hβ he c) =
      firstRelToAbs k α hα c := by
  obtain ⟨ω, rfl⟩ := firstRelCohomMk_surjective k α hα c
  rfl

/-- **Subduction vanishing (complex level)**: if `π : U → X` is a subduction, then
$\Omega^k(X, \pi) = \ker \pi^* = 0$. -/
theorem firstRelForms_eq_bot_of_isSubduction {k : ℕ} {π : U → X} (hπ : IsSubduction π) :
    firstRelForms k π hπ.dSmooth = ⊥ :=
  LinearMap.ker_eq_bot.mpr (DifferentialForm.pullback_injective_of_isSubduction hπ)

/-- **Subduction vanishing (cohomology level)**: if `π : U → X` is a subduction, then
$H^k(X, \pi) = 0$. -/
theorem subsingleton_firstRelCohomology_of_isSubduction {k : ℕ} {π : U → X}
    (hπ : IsSubduction π) : Subsingleton (FirstRelCohomology k π hπ.dSmooth) := by
  refine ⟨fun a b ↦ ?_⟩
  obtain ⟨ω₁, rfl⟩ := firstRelCohomMk_surjective k π hπ.dSmooth a
  obtain ⟨ω₂, rfl⟩ := firstRelCohomMk_surjective k π hπ.dSmooth b
  have hbot : firstRelForms k π hπ.dSmooth = ⊥ := firstRelForms_eq_bot_of_isSubduction hπ
  have h₁ : ω₁.1.1 = 0 := Submodule.mem_bot ℝ |>.mp (hbot ▸ ω₁.1.2)
  have h₂ : ω₂.1.1 = 0 := Submodule.mem_bot ℝ |>.mp (hbot ▸ ω₂.1.2)
  congr 1
  exact Subtype.ext (Subtype.ext (h₁.trans h₂.symm))

end FirstRelComplex

/-! ### 2. First relative cup product on binary joins -/

section FirstRelCup

variable {U V X : Type*} [DiffeologicalSpace U] [DiffeologicalSpace V] [DiffeologicalSpace X]

open scoped ContDiff in
private lemma evalPlot_eq_zero_of_univBall {k m : ℕ} {Y : Type*} [DiffeologicalSpace Y]
    (ρ : RealDifferentialForm k Y) {γ : EuclideanSpace ℝ (Fin m) → Y} (hγ : IsPlot γ)
    {z : EuclideanSpace ℝ (Fin m)} {rad : ℝ} (hrad : 0 < rad)
    (hzero : ρ.evalPlot (γ ∘ OpenPartialHomeomorph.univBall z rad)
      (isPlot_reparam hγ OpenPartialHomeomorph.contDiff_univBall) = 0) :
    ρ.evalPlot γ hγ z = 0 := by
  let φ := OpenPartialHomeomorph.univBall z rad
  have htarget : φ.target = Metric.ball z rad := OpenPartialHomeomorph.univBall_target z hrad
  have hz_ball : z ∈ Metric.ball z rad := Metric.mem_ball_self hrad
  have hzt : z ∈ φ.target := htarget.symm ▸ hz_ball
  have hφ_diff : DifferentiableAt ℝ φ (φ.symm z) :=
    (OpenPartialHomeomorph.contDiff_univBall : ContDiff ℝ ∞ φ).differentiable (by simp) (φ.symm z)
  have hsymm_diff : DifferentiableAt ℝ φ.symm z :=
    ((OpenPartialHomeomorph.contDiffOn_univBall_symm :
      ContDiffOn ℝ ∞ φ.symm (Metric.ball z rad)).contDiffAt
      (Metric.isOpen_ball.mem_nhds hz_ball)).differentiableAt (by simp)
  have hcomp : (φ ∘ φ.symm) =ᶠ[𝓝 z] id := by
    filter_upwards [φ.open_target.mem_nhds hzt] with y hy
    exact φ.right_inv hy
  have hfderiv : (fderiv ℝ φ (φ.symm z)).comp (fderiv ℝ φ.symm z) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m)) := by
    rw [← fderiv_comp z hφ_diff hsymm_diff, hcomp.fderiv_eq, fderiv_id]
  have hrep := ρ.evalPlot_reparam γ hγ φ OpenPartialHomeomorph.contDiff_univBall (φ.symm z)
  rw [hzero, Pi.zero_apply, φ.right_inv hzt] at hrep
  have hcomp0 := congrArg
    (fun L : ContinuousAlternatingMap ℝ (EuclideanSpace ℝ (Fin m)) ℝ (Fin k) ↦
      L.compContinuousLinearMap (fderiv ℝ φ.symm z)) hrep
  rw [ContinuousAlternatingMap.compContinuousLinearMap_compContinuousLinearMap, hfderiv] at hcomp0
  ext v
  have hv := congrFun (congrArg DFunLike.coe hcomp0.symm) v
  simpa only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousLinearMap.coe_id', Function.id_comp, ContinuousAlternatingMap.coe_zero,
    Pi.zero_apply] using hv

/-- **Wedge product lands in the join relative complex**: if $\alpha^*\omega = 0$ and
$\beta^*\mu = 0$, then $(\alpha * \beta)^*(\omega \wedge \mu) = 0$. -/
theorem wedge_mem_firstRelForms {r s : ℕ}
    {α : U → X} {β : V → X} (hα : DSmooth α) (hβ : DSmooth β)
    {ω : RealDifferentialForm r X} {μ : RealDifferentialForm s X}
    (hω : ω ∈ firstRelForms r α hα) (hμ : μ ∈ firstRelForms s β hβ) :
    DifferentialForm.wedge ω μ ∈
      firstRelForms (r + s) (joinMap α β) (dSmooth_joinMap hα hβ) := by
  rw [mem_firstRelForms_iff] at hω hμ ⊢
  ext m γ hγ z v
  suffices h0 : (DifferentialForm.pullback (dSmooth_joinMap hα hβ)
      (DifferentialForm.wedge ω μ)).evalPlot γ hγ z = 0 by
    simp only [h0, DifferentialForm.zero_evalPlot, Pi.zero_apply]
  obtain ⟨rad, hrad, ⟨h, hh, hEq⟩ | ⟨h, hh, hEq⟩⟩ := locally_factor_join hγ z
  · refine evalPlot_eq_zero_of_univBall _ hγ hrad ?_
    have hcomp : joinMap α β ∘ (γ ∘ OpenPartialHomeomorph.univBall z rad) = α ∘ h := by
      rw [← hEq, ← Function.comp_assoc, joinMap_comp_joinInl]
    have hpull : DifferentialForm.pullback hα (DifferentialForm.wedge ω μ) = 0 := by
      rw [DifferentialForm.pullback_wedge, hω, map_zero, LinearMap.zero_apply]
    change (DifferentialForm.wedge ω μ).evalPlot
      (joinMap α β ∘ (γ ∘ OpenPartialHomeomorph.univBall z rad)) _ = 0
    rw [(DifferentialForm.wedge ω μ).evalPlot_congr (hp₂ := hh.dSmooth_comp hα) hcomp,
      ← DifferentialForm.pullback_evalPlot hα (DifferentialForm.wedge ω μ) h hh, hpull,
      DifferentialForm.zero_evalPlot]
  · refine evalPlot_eq_zero_of_univBall _ hγ hrad ?_
    have hcomp : joinMap α β ∘ (γ ∘ OpenPartialHomeomorph.univBall z rad) = β ∘ h := by
      rw [← hEq, ← Function.comp_assoc, joinMap_comp_joinInr]
    have hpull : DifferentialForm.pullback hβ (DifferentialForm.wedge ω μ) = 0 := by
      rw [DifferentialForm.pullback_wedge, hμ, map_zero]
    change (DifferentialForm.wedge ω μ).evalPlot
      (joinMap α β ∘ (γ ∘ OpenPartialHomeomorph.univBall z rad)) _ = 0
    rw [(DifferentialForm.wedge ω μ).evalPlot_congr (hp₂ := hh.dSmooth_comp hβ) hcomp,
      ← DifferentialForm.pullback_evalPlot hβ (DifferentialForm.wedge ω μ) h hh, hpull,
      DifferentialForm.zero_evalPlot]

/-- The wedge product of a closed form in $\Omega^r(X, \alpha)$ with a closed form in
$\Omega^s(X, \beta)$ is closed in $\Omega^{r+s}(X, \alpha * \beta)$. -/
theorem wedge_mem_firstRelClosedForms {r s : ℕ}
    {α : U → X} {β : V → X} (hα : DSmooth α) (hβ : DSmooth β)
    {ω : firstRelForms r α hα} {μ : firstRelForms s β hβ}
    (hω : ω ∈ firstRelClosedForms r α hα) (hμ : μ ∈ firstRelClosedForms s β hβ) :
    (⟨DifferentialForm.wedge ω.1 μ.1, wedge_mem_firstRelForms hα hβ ω.2 μ.2⟩ :
        firstRelForms (r + s) (joinMap α β) (dSmooth_joinMap hα hβ)) ∈
      firstRelClosedForms (r + s) (joinMap α β) (dSmooth_joinMap hα hβ) := by
  rw [mem_firstRelClosedForms_iff_extDeriv]
  exact DifferentialForm.wedge_mem_closedForms
    (coe_mem_closedForms_of_mem_firstRelClosedForms hω)
    (coe_mem_closedForms_of_mem_firstRelClosedForms hμ)

/-- The wedge product of an exact form in $\Omega^r(X, \alpha)$ with a closed form in
$\Omega^s(X, \beta)$ is exact in $\Omega^{r+s}(X, \alpha * \beta)$. -/
theorem wedge_mem_firstRelExactForms_left {r s : ℕ}
    {α : U → X} {β : V → X} (hα : DSmooth α) (hβ : DSmooth β)
    {ω : firstRelForms r α hα} {μ : firstRelForms s β hβ}
    (hω : ω ∈ firstRelExactForms r α hα) (hμ : μ ∈ firstRelClosedForms s β hβ) :
    (⟨DifferentialForm.wedge ω.1 μ.1, wedge_mem_firstRelForms hα hβ ω.2 μ.2⟩ :
        firstRelForms (r + s) (joinMap α β) (dSmooth_joinMap hα hβ)) ∈
      firstRelExactForms (r + s) (joinMap α β) (dSmooth_joinMap hα hβ) := by
  cases r with
  | zero =>
    rw [mem_firstRelExactForms_zero_iff] at hω
    subst hω
    have h0 : (⟨DifferentialForm.wedge (0 : firstRelForms 0 α hα).1 μ.1,
        wedge_mem_firstRelForms hα hβ (0 : firstRelForms 0 α hα).2 μ.2⟩ :
        firstRelForms (0 + s) (joinMap α β) (dSmooth_joinMap hα hβ)) = 0 :=
      Subtype.ext (by simp only [ZeroMemClass.coe_zero, map_zero, LinearMap.zero_apply])
    rw [h0]
    exact Submodule.zero_mem _
  | succ k =>
    rw [mem_firstRelExactForms_succ_iff] at hω
    obtain ⟨η, rfl⟩ := hω
    have hμd : DifferentialForm.extDeriv μ.1 = 0 := mem_firstRelClosedForms_iff_extDeriv.mp hμ
    have hdeg : k + s + 1 = k + 1 + s := by omega
    let θ : firstRelForms (k + s) (joinMap α β) (dSmooth_joinMap hα hβ) :=
      ⟨DifferentialForm.wedge η.1 μ.1, wedge_mem_firstRelForms hα hβ η.2 μ.2⟩
    have hderiv : firstRelCastDeg hdeg (joinMap α β) (dSmooth_joinMap hα hβ)
        (firstRelExtDeriv (k + s) (joinMap α β) (dSmooth_joinMap hα hβ) θ) =
        ⟨DifferentialForm.wedge (firstRelExtDeriv k α hα η).1 μ.1,
          wedge_mem_firstRelForms hα hβ (firstRelExtDeriv k α hα η).2 μ.2⟩ := by
      apply Subtype.ext
      rw [coe_firstRelCastDeg, firstRelExtDeriv_coe]
      change DifferentialForm.castDeg hdeg
        (DifferentialForm.extDeriv (DifferentialForm.wedge η.1 μ.1)) =
        DifferentialForm.wedge (DifferentialForm.extDeriv η.1) μ.1
      rw [DifferentialForm.extDeriv_wedge, hμd, map_zero, map_zero, smul_zero, add_zero,
        DifferentialForm.castDeg_castDeg]
      rfl
    rw [← hderiv, firstRelCastDeg_mem_exactForms]
    exact firstRelExtDeriv_mem_exactForms θ

/-- The wedge product of a closed form in $\Omega^r(X, \alpha)$ with an exact form in
$\Omega^s(X, \beta)$ is exact in $\Omega^{r+s}(X, \alpha * \beta)$. -/
theorem wedge_mem_firstRelExactForms_right {r s : ℕ}
    {α : U → X} {β : V → X} (hα : DSmooth α) (hβ : DSmooth β)
    {ω : firstRelForms r α hα} {μ : firstRelForms s β hβ}
    (hω : ω ∈ firstRelClosedForms r α hα) (hμ : μ ∈ firstRelExactForms s β hβ) :
    (⟨DifferentialForm.wedge ω.1 μ.1, wedge_mem_firstRelForms hα hβ ω.2 μ.2⟩ :
        firstRelForms (r + s) (joinMap α β) (dSmooth_joinMap hα hβ)) ∈
      firstRelExactForms (r + s) (joinMap α β) (dSmooth_joinMap hα hβ) := by
  cases s with
  | zero =>
    rw [mem_firstRelExactForms_zero_iff] at hμ
    subst hμ
    have h0 : (⟨DifferentialForm.wedge ω.1 (0 : firstRelForms 0 β hβ).1,
        wedge_mem_firstRelForms hα hβ ω.2 (0 : firstRelForms 0 β hβ).2⟩ :
        firstRelForms (r + 0) (joinMap α β) (dSmooth_joinMap hα hβ)) = 0 :=
      Subtype.ext (by simp only [ZeroMemClass.coe_zero, map_zero])
    rw [h0]
    exact Submodule.zero_mem _
  | succ l =>
    rw [mem_firstRelExactForms_succ_iff] at hμ
    obtain ⟨ζ, rfl⟩ := hμ
    have hωd : DifferentialForm.extDeriv ω.1 = 0 := mem_firstRelClosedForms_iff_extDeriv.mp hω
    let θ : firstRelForms (r + l) (joinMap α β) (dSmooth_joinMap hα hβ) :=
      (-1 : ℝ) ^ r • ⟨DifferentialForm.wedge ω.1 ζ.1, wedge_mem_firstRelForms hα hβ ω.2 ζ.2⟩
    refine ⟨θ, Subtype.ext ?_⟩
    rw [firstRelExtDeriv_coe]
    change DifferentialForm.extDeriv ((-1 : ℝ) ^ r • DifferentialForm.wedge ω.1 ζ.1) =
      DifferentialForm.wedge ω.1 (DifferentialForm.extDeriv ζ.1)
    rw [map_smul, DifferentialForm.extDeriv_wedge, hωd, map_zero, LinearMap.zero_apply,
      map_zero, zero_add, smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]
    rfl

/-- **First relative cup product**
$\smile : H^r(X, \alpha) \to_{\mathbb{R}} H^s(X, \beta) \to_{\mathbb{R}} H^{r+s}(X, \alpha * \beta)$
induced by the exterior product of differential forms on $X$. -/
@[expose] def firstRelCup (r s : ℕ) (α : U → X) (β : V → X) (hα : DSmooth α) (hβ : DSmooth β) :
    FirstRelCohomology r α hα →ₗ[ℝ] FirstRelCohomology s β hβ →ₗ[ℝ]
      FirstRelCohomology (r + s) (joinMap α β) (dSmooth_joinMap hα hβ) :=
  Submodule.liftQ
    ((firstRelExactForms r α hα).comap (firstRelClosedForms r α hα).subtype)
    ({ toFun := fun ω ↦
        Submodule.liftQ
          ((firstRelExactForms s β hβ).comap (firstRelClosedForms s β hβ).subtype)
          ((firstRelCohomMk (r + s) (joinMap α β) (dSmooth_joinMap hα hβ)).comp
            ({ toFun := fun μ ↦
                ⟨⟨DifferentialForm.wedge ω.1.1 μ.1.1,
                    wedge_mem_firstRelForms hα hβ ω.1.2 μ.1.2⟩,
                  wedge_mem_firstRelClosedForms hα hβ ω.2 μ.2⟩
               map_add' := fun _ _ ↦ Subtype.ext (Subtype.ext (map_add _ _ _))
               map_smul' := fun _ _ ↦ Subtype.ext (Subtype.ext (map_smul _ _ _)) } :
              firstRelClosedForms s β hβ →ₗ[ℝ]
                firstRelClosedForms (r + s) (joinMap α β) (dSmooth_joinMap hα hβ)))
          (fun μ hμ ↦ by
            rw [LinearMap.mem_ker, LinearMap.comp_apply, firstRelCohomMk_eq_zero_iff]
            exact wedge_mem_firstRelExactForms_right hα hβ ω.2 hμ)
       map_add' := fun ω₁ ω₂ ↦ by
         apply LinearMap.ext
         refine (firstRelCohomMk_surjective s β hβ).forall.mpr fun μ ↦ ?_
         change firstRelCohomMk (r + s) (joinMap α β) (dSmooth_joinMap hα hβ)
             ⟨⟨DifferentialForm.wedge (ω₁.1.1 + ω₂.1.1) μ.1.1, _⟩, _⟩ =
           firstRelCohomMk (r + s) (joinMap α β) (dSmooth_joinMap hα hβ) _ +
           firstRelCohomMk (r + s) (joinMap α β) (dSmooth_joinMap hα hβ) _
         rw [← map_add]
         congr 1
         exact Subtype.ext (Subtype.ext (by simp only [map_add, LinearMap.add_apply]; rfl))
       map_smul' := fun c ω ↦ by
         apply LinearMap.ext
         refine (firstRelCohomMk_surjective s β hβ).forall.mpr fun μ ↦ ?_
         change firstRelCohomMk (r + s) (joinMap α β) (dSmooth_joinMap hα hβ)
             ⟨⟨DifferentialForm.wedge (c • ω.1.1) μ.1.1, _⟩, _⟩ =
           c • firstRelCohomMk (r + s) (joinMap α β) (dSmooth_joinMap hα hβ) _
         rw [← map_smul]
         congr 1
         exact Subtype.ext (Subtype.ext (by simp only [map_smul, LinearMap.smul_apply]; rfl)) } :
      firstRelClosedForms r α hα →ₗ[ℝ] FirstRelCohomology s β hβ →ₗ[ℝ]
        FirstRelCohomology (r + s) (joinMap α β) (dSmooth_joinMap hα hβ))
    (fun ω hω ↦ by
      rw [LinearMap.mem_ker]
      apply LinearMap.ext
      refine (firstRelCohomMk_surjective s β hβ).forall.mpr fun μ ↦ ?_
      change firstRelCohomMk (r + s) (joinMap α β) (dSmooth_joinMap hα hβ) _ = 0
      rw [firstRelCohomMk_eq_zero_iff]
      exact wedge_mem_firstRelExactForms_left hα hβ hω μ.2)

@[simp, grind =] theorem firstRelCup_mk {r s : ℕ} {α : U → X} {β : V → X}
    (hα : DSmooth α) (hβ : DSmooth β)
    (ω : firstRelClosedForms r α hα) (μ : firstRelClosedForms s β hβ) :
    firstRelCup r s α β hα hβ (firstRelCohomMk r α hα ω) (firstRelCohomMk s β hβ μ) =
      firstRelCohomMk (r + s) (joinMap α β) (dSmooth_joinMap hα hβ)
        ⟨⟨DifferentialForm.wedge ω.1.1 μ.1.1, wedge_mem_firstRelForms hα hβ ω.1.2 μ.1.2⟩,
          wedge_mem_firstRelClosedForms hα hβ ω.2 μ.2⟩ := rfl

/-- The canonical map `firstRelToAbs` intertwines the first relative cup product with the absolute
De Rham cup product. -/
theorem firstRelToAbs_firstRelCup {r s : ℕ} {α : U → X} {β : V → X}
    (hα : DSmooth α) (hβ : DSmooth β)
    (a : FirstRelCohomology r α hα) (b : FirstRelCohomology s β hβ) :
    firstRelToAbs (r + s) (joinMap α β) (dSmooth_joinMap hα hβ)
        (firstRelCup r s α β hα hβ a b) =
      DeRhamCohomology.cup (firstRelToAbs r α hα a) (firstRelToAbs s β hβ b) := by
  obtain ⟨ω, rfl⟩ := firstRelCohomMk_surjective r α hα a
  obtain ⟨μ, rfl⟩ := firstRelCohomMk_surjective s β hβ b
  rfl

/-- **Graded commutativity of the first relative cup product** across the symmetry diffeomorphism
`joinSwap` and degree transport `firstRelCohomCastDeg`. -/
theorem firstRelCup_comm {r s : ℕ} {α : U → X} {β : V → X}
    (hα : DSmooth α) (hβ : DSmooth β)
    (a : FirstRelCohomology r α hα) (b : FirstRelCohomology s β hβ) :
    firstRelCup r s α β hα hβ a b =
      (-1 : ℝ) ^ (r * s) •
        firstRelCohomEquivOfDiffeo (joinSwap β α)
          (dSmooth_joinMap hβ hα) (dSmooth_joinMap hα hβ) (joinMap_comp_joinSwap β α)
          (firstRelCohomCastDeg (Nat.add_comm s r) (joinMap β α) (dSmooth_joinMap hβ hα)
            (firstRelCup s r β α hβ hα b a)) := by
  obtain ⟨ω, rfl⟩ := firstRelCohomMk_surjective r α hα a
  obtain ⟨μ, rfl⟩ := firstRelCohomMk_surjective s β hβ b
  simp only [firstRelCup_mk, firstRelCohomCastDeg_mk, firstRelCohomEquivOfDiffeo_mk, ← map_smul]
  congr 1
  apply Subtype.ext
  apply Subtype.ext
  simp only [SetLike.val_smul, coe_firstRelFormsEquivOfDiffeo, coe_firstRelCastDeg]
  exact DifferentialForm.wedge_comm ω.1.1 μ.1.1

end FirstRelCup

/-! ### 3. Vanishing for generating families and iterated cup products -/

section GeneratingFamilyVanishing

universe u v

variable {X : Type v} [DiffeologicalSpace X]

/-- If `α : ι → OpenPlot X` is a generating family for the diffeology of `X`, then the first
relative De Rham complex of the multi-join map `multiJoinMap` vanishes identically. -/
theorem firstRelForms_eq_bot_of_isGeneratingFamily {ι : Type*} (α : ι → OpenPlot X)
    (hgen : IsGeneratingFamily α) (k : ℕ) :
    firstRelForms k (multiJoinMap (fun i ↦ (α i).toFun))
      (dSmooth_multiJoinMap fun i ↦ (α i).dSmooth_toFun) = ⊥ :=
  firstRelForms_eq_bot_of_isSubduction (isSubduction_multiJoinMap_of_isGeneratingFamily α hgen)

/-- **Vanishing for generating families (multi-join form)**: if `α : ι → OpenPlot X` is a
generating family of `X`, then `FirstRelCohomology k (multiJoinMap _) _ = 0`. -/
theorem subsingleton_firstRelCohomology_of_isGeneratingFamily {ι : Type*} (α : ι → OpenPlot X)
    (hgen : IsGeneratingFamily α) (k : ℕ) :
    Subsingleton (FirstRelCohomology k (multiJoinMap (fun i ↦ (α i).toFun))
      (dSmooth_multiJoinMap fun i ↦ (α i).dSmooth_toFun)) :=
  subsingleton_firstRelCohomology_of_isSubduction
    (isSubduction_multiJoinMap_of_isGeneratingFamily α hgen)

/-- If `α : Fin (n + 1) → OpenPlot X` is a finite generating family of `X`, then the first relative
De Rham complex of the iterated binary join map `iterJoinMap` vanishes identically. -/
theorem firstRelForms_iterJoin_eq_bot_of_isGeneratingFamily {n : ℕ}
    (α : Fin (n + 1) → OpenPlot X) (hgen : IsGeneratingFamily α) (k : ℕ) :
    firstRelForms k (iterJoinMap (fun i ↦ (α i).toFun))
      (dSmooth_iterJoinMap fun i ↦ (α i).dSmooth_toFun) = ⊥ :=
  firstRelForms_eq_bot_of_isSubduction (isSubduction_iterJoinMap_of_isGeneratingFamily α hgen)

/-- **Vanishing for generating families (iterated binary join form)**: if
`α : Fin (n + 1) → OpenPlot X` is a generating family of `X`, then
$H^k(X, \alpha_0 * \cdots * \alpha_n) = 0$. -/
theorem subsingleton_firstRelCohomology_iterJoin_of_isGeneratingFamily {n : ℕ}
    (α : Fin (n + 1) → OpenPlot X) (hgen : IsGeneratingFamily α) (k : ℕ) :
    Subsingleton (FirstRelCohomology k (iterJoinMap (fun i ↦ (α i).toFun))
      (dSmooth_iterJoinMap fun i ↦ (α i).dSmooth_toFun)) :=
  subsingleton_firstRelCohomology_of_isSubduction
    (isSubduction_iterJoinMap_of_isGeneratingFamily α hgen)

/-- Left-associated sum of `n + 1` degrees `deg : Fin (n + 1) → ℕ`, matching the recursive
parenthesization of `IterJoin`. -/
@[expose] def iterDeg : ∀ {n : ℕ}, (Fin (n + 1) → ℕ) → ℕ
  | 0, d => d 0
  | n + 1, d => iterDeg (fun i : Fin (n + 1) ↦ d i.castSucc) + d (Fin.last (n + 1))

/-- `iterDeg deg` equals the finite sum `∑ i, deg i`. -/
theorem iterDeg_eq_sum : ∀ {n : ℕ} (deg : Fin (n + 1) → ℕ), iterDeg deg = ∑ i, deg i
  | 0, deg => (Fin.sum_univ_one deg).symm
  | n + 1, deg => by
      rw [Fin.sum_univ_castSucc, ← iterDeg_eq_sum (fun i : Fin (n + 1) ↦ deg i.castSucc)]
      rfl

/-- Iterated left-associated absolute cup product of `n + 1` real De Rham cohomology classes on
`X`. -/
@[expose] def iterAbsCup : ∀ {n : ℕ} {deg : Fin (n + 1) → ℕ},
    (∀ i, RealDeRhamCohomology (deg i) X) → RealDeRhamCohomology (iterDeg deg) X
  | 0, _, c => c 0
  | n + 1, deg, c =>
      DeRhamCohomology.cup
        (iterAbsCup (deg := fun i : Fin (n + 1) ↦ deg i.castSucc) (fun i ↦ c i.castSucc))
        (c (Fin.last (n + 1)))

/-- Iterated left-associated first relative cup product of `n + 1` relative classes, landing in the
first relative cohomology of the iterated binary join `iterJoinMap α`. -/
@[expose] def iterFirstRelCup :
    ∀ {n : ℕ} {U : Fin (n + 1) → Type u} [∀ i, DiffeologicalSpace (U i)]
      {α : ∀ i, U i → X} (hα : ∀ i, DSmooth (α i)) {deg : Fin (n + 1) → ℕ},
      (∀ i, FirstRelCohomology (deg i) (α i) (hα i)) →
        FirstRelCohomology (iterDeg deg) (iterJoinMap α) (dSmooth_iterJoinMap hα)
  | 0, _, _, _, _, _, c => c 0
  | n + 1, _, _, α, hα, deg, c =>
      firstRelCup
        (iterDeg (fun i : Fin (n + 1) ↦ deg i.castSucc)) (deg (Fin.last (n + 1)))
        (iterJoinMap (fun i : Fin (n + 1) ↦ α i.castSucc)) (α (Fin.last (n + 1)))
        (dSmooth_iterJoinMap fun i ↦ hα i.castSucc) (hα (Fin.last (n + 1)))
        (iterFirstRelCup (fun i ↦ hα i.castSucc) (fun i ↦ c i.castSucc))
        (c (Fin.last (n + 1)))

/-- The canonical map `firstRelToAbs` sends the iterated first relative cup product to the iterated
absolute cup product. -/
theorem firstRelToAbs_iterFirstRelCup :
    ∀ {n : ℕ} {U : Fin (n + 1) → Type u} [∀ i, DiffeologicalSpace (U i)]
      {α : ∀ i, U i → X} (hα : ∀ i, DSmooth (α i)) {deg : Fin (n + 1) → ℕ}
      (c : ∀ i, FirstRelCohomology (deg i) (α i) (hα i)),
      firstRelToAbs (iterDeg deg) (iterJoinMap α) (dSmooth_iterJoinMap hα)
          (iterFirstRelCup hα c) =
        iterAbsCup (fun i ↦ firstRelToAbs (deg i) (α i) (hα i) (c i))
  | 0, _, _, _, _, _, _ => rfl
  | n + 1, _, _, α, hα, deg, c =>
      (firstRelToAbs_firstRelCup
          (r := iterDeg (fun i : Fin (n + 1) ↦ deg i.castSucc))
          (s := deg (Fin.last (n + 1)))
          (α := iterJoinMap (fun i : Fin (n + 1) ↦ α i.castSucc))
          (β := α (Fin.last (n + 1)))
          (dSmooth_iterJoinMap fun i ↦ hα i.castSucc) (hα (Fin.last (n + 1)))
          (iterFirstRelCup (fun i ↦ hα i.castSucc) (fun i ↦ c i.castSucc))
          (c (Fin.last (n + 1)))).trans (by
        dsimp only [iterAbsCup]
        rw [firstRelToAbs_iterFirstRelCup (fun i ↦ hα i.castSucc) (fun i ↦ c i.castSucc)])

/-- For any finite generating family `α : Fin (n + 1) → OpenPlot X`, the iterated first relative
cup product of `n + 1` relative classes vanishes. -/
theorem iterFirstRelCup_eq_zero_of_isGeneratingFamily {n : ℕ}
    (α : Fin (n + 1) → OpenPlot X) (hgen : IsGeneratingFamily α)
    {deg : Fin (n + 1) → ℕ}
    (c : ∀ i, FirstRelCohomology (deg i) (α i).toFun (α i).dSmooth_toFun) :
    iterFirstRelCup (fun i ↦ (α i).dSmooth_toFun) c = 0 :=
  @Subsingleton.elim _
    (subsingleton_firstRelCohomology_iterJoin_of_isGeneratingFamily α hgen (iterDeg deg)) _ _

/-- **Cup-product vanishing corollary**: if `α : Fin (n + 1) → OpenPlot X` is a generating family
and `c i ∈ H^{deg i}(X, α i)` are first relative classes, then the iterated absolute cup product
of their images `firstRelToAbs (c i)` vanishes in $H^{\sum \mathrm{deg}_i}_{\mathrm{dR}}(X)$. -/
theorem iterAbsCup_firstRelToAbs_eq_zero_of_isGeneratingFamily {n : ℕ}
    (α : Fin (n + 1) → OpenPlot X) (hgen : IsGeneratingFamily α)
    {deg : Fin (n + 1) → ℕ}
    (c : ∀ i, FirstRelCohomology (deg i) (α i).toFun (α i).dSmooth_toFun) :
    iterAbsCup (fun i ↦ firstRelToAbs (deg i) (α i).toFun (α i).dSmooth_toFun (c i)) = 0 := by
  rw [← firstRelToAbs_iterFirstRelCup (fun i ↦ (α i).dSmooth_toFun) c,
    iterFirstRelCup_eq_zero_of_isGeneratingFamily α hgen c, map_zero]

end GeneratingFamilyVanishing

end Papers.arxiv_2306_06478
