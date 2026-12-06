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

public import Papers.arxiv_2306_06478.HorizontalForms
public import Papers.arxiv_2306_06478.FirstRelative

/-!
# Second Relative De Rham Complex, Long Exact Sequence, and Subduction Vanishing

This module formalizes the second relative De Rham complex $\varOmega^\bullet(X, \alpha)$, its
short and long exact sequences, reparametrization functoriality, and vanishing for subductions and
generating families from Enrique Macías-Virgós and Reihaneh Mehrabi, *Relative De Rham cohomology
in diffeological spaces* (`arXiv:2306.06478v1`, Sections 8.2 and 9):

1. **Shifted horizontal forms and second relative De Rham complex**: for any smooth map
   $\alpha : U \to X$ between diffeological spaces, we define the shifted horizontal spaces
   `horizShift r α` (`PUnit` in degree `0` and `horizForms r α` in degree `r + 1`), the second
   relative cochain spaces `SecondRelForms r α = RealDifferentialForm r X × horizShift r α`, the
   mapping-cone differential `secondRelDiff r α hα (ω, θ) = (d ω, α* ω - d θ)`, nilpotency
   `d ∘ d = 0`, and degree transport `secondRelCastDeg`.
2. **Short exact sequence of complexes**: the inclusion `secondRelInl` (and `secondRelInlSucc`)
   and projection `secondRelFst`, anti-commutation of `secondRelInl` with differentials,
   commutation of `secondRelFst` with differentials, and exactness of Equation (8.1).
3. **Second relative De Rham cohomology**: closed and exact submodules `secondRelClosedForms` and
   `secondRelExactForms`, the quotient vector spaces `SecondRelCohomology r α hα`, canonical
   projection `secondRelCohomMk`, and degree transport `secondRelCohomCastDeg`.
4. **Long exact sequence in cohomology**: the induced morphisms `secondRelInlCohom`,
   `secondRelProjCohom`, and connecting morphism `horizPullbackCohom`, all four exactness
   identities of Equation (8.2), the surjectivity criterion when `horizPullbackCohom = 0`, and
   vanishing from horizontal cohomology isomorphism.
5. **Functoriality along map reparametrizations**: contravariant maps `secondRelMapForms` and
   `secondRelMapCohom` for smooth factorizations `β ∘ f = α`, compatibility with
   `secondRelProjCohom`, identity/composition laws, and diffeomorphism invariance
   `secondRelCohomEquivOfDiffeo`.
6. **Contracting homotopy and vanishing for subductions and generating families**: the explicit
   contracting homotopy `secondRelSubductionHomotopy` for any subduction `π : U → X`, its homotopy
   identities `d ∘ h + h ∘ d = id`, vanishing of `SecondRelCohomology` (and jointly
   `FirstRelCohomology`) for subductions, and Corollary 9.6 for both multi-joins
   and iterated binary joins of generating families.

All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2306_06478.horizShift`, `Papers.arxiv_2306_06478.SecondRelForms`,
  `Papers.arxiv_2306_06478.secondRelDiff`,
  `Papers.arxiv_2306_06478.secondRelDiff_comp_secondRelDiff`,
  `Papers.arxiv_2306_06478.secondRelInl`, `Papers.arxiv_2306_06478.secondRelInlSucc`,
  `Papers.arxiv_2306_06478.secondRelFst`,
  `Papers.arxiv_2306_06478.range_secondRelInl_eq_ker_secondRelFst`.
* `Papers.arxiv_2306_06478.SecondRelCohomology`, `Papers.arxiv_2306_06478.secondRelCohomMk`,
  `Papers.arxiv_2306_06478.secondRelInlCohom`, `Papers.arxiv_2306_06478.secondRelProjCohom`,
  `Papers.arxiv_2306_06478.secondRelProjCohom_zero_injective`,
  `Papers.arxiv_2306_06478.range_secondRelInlCohom_eq_ker_secondRelProjCohom`,
  `Papers.arxiv_2306_06478.range_secondRelProjCohom_eq_ker_horizPullbackCohom`,
  `Papers.arxiv_2306_06478.range_horizPullbackCohom_eq_ker_secondRelInlCohom`.
* `Papers.arxiv_2306_06478.secondRelMapForms`, `Papers.arxiv_2306_06478.secondRelMapCohom`,
  `Papers.arxiv_2306_06478.secondRelCohomEquivOfDiffeo`.
* `Papers.arxiv_2306_06478.secondRelSubductionHomotopy`,
  `Papers.arxiv_2306_06478.subsingleton_secondRelCohomology_of_isSubduction`,
  `Papers.arxiv_2306_06478.subsingleton_firstAndSecondRelCohomology_of_isSubduction`,
  `Papers.arxiv_2306_06478.subsingleton_secondRelCohomology_of_isGeneratingFamily`,
  `Papers.arxiv_2306_06478.subsingleton_secondRelCohomology_iterJoin_of_isGeneratingFamily`.

## Source correspondence

* `arXiv:2306.06478v1` (`main.tex`):
  Section 8.2, Section 9 (Corollary 9.6, Theorem 9.7 subduction
  vanishing and contracting homotopy).

## Formalization Notes

None.
-/

public section

noncomputable section

open Function Set Diffeology TauCeti.Diffeology
open scoped Topology Diffeology

namespace Papers.arxiv_2306_06478

/-! ### 1. Shifted horizontal forms and the second relative De Rham complex -/

section SecondRelComplex

universe u v

variable {U : Type u} {X : Type v} [DiffeologicalSpace U]

/-- Shifted space of `α`-horizontal forms `Ω^{r-1}(α)`: trivial (`PUnit`) in degree `0`, and
`horizForms r α` in degree `r + 1`. -/
abbrev horizShift : (r : ℕ) → (α : U → X) → Type u
  | 0, _ => PUnit.{u + 1}
  | r + 1, α => horizForms r α

/-- Additive commutative group structure on `horizShift r α`. -/
@[reducible]
instance instAddCommGroupHorizShift (r : ℕ) (α : U → X) : AddCommGroup (horizShift r α) :=
  match r with
  | 0 => inferInstanceAs (AddCommGroup PUnit.{u + 1})
  | r + 1 => inferInstanceAs (AddCommGroup (horizForms r α))

/-- Real vector space structure on `horizShift r α`. -/
@[reducible]
instance instModuleHorizShift (r : ℕ) (α : U → X) : Module ℝ (horizShift r α) :=
  match r with
  | 0 => inferInstanceAs (Module ℝ PUnit.{u + 1})
  | r + 1 => inferInstanceAs (Module ℝ (horizForms r α))

/-- In degree `0`, any two elements of `horizShift 0 α` are equal. -/
theorem horizShift_zero_eq (α : U → X) (x y : horizShift 0 α) : x = y := by
  cases x
  cases y
  rfl

/-- Exterior derivative `d : horizShift r α →ₗ[ℝ] horizForms r α`, equal to `0` in degree `0`
and `horizExtDeriv r α` in degree `r + 1`. -/
@[expose] def horizShiftExtDeriv :
    (r : ℕ) → (α : U → X) → horizShift r α →ₗ[ℝ] horizForms r α
  | 0, _ => 0
  | r + 1, α => horizExtDeriv r α

/-- In degree `0`, `horizShiftExtDeriv` vanishes identically. -/
theorem horizShiftExtDeriv_zero (α : U → X) (θ : horizShift 0 α) :
    horizShiftExtDeriv 0 α θ = 0 :=
  rfl

/-- In degree `r + 1`, `horizShiftExtDeriv` agrees with `horizExtDeriv`. -/
theorem horizShiftExtDeriv_succ (r : ℕ) (α : U → X) (θ : horizForms r α) :
    horizShiftExtDeriv (r + 1) α θ = horizExtDeriv r α θ :=
  rfl

/-- Composing `horizExtDeriv` with `horizShiftExtDeriv` gives `0` in every degree. -/
@[simp]
theorem horizExtDeriv_horizShiftExtDeriv (r : ℕ) (α : U → X) (θ : horizShift r α) :
    horizExtDeriv r α (horizShiftExtDeriv r α θ) = 0 := by
  cases r with
  | zero => exact map_zero (horizExtDeriv 0 α)
  | succ r => exact horizExtDeriv_horizExtDeriv r α θ

/-- The image of `horizShiftExtDeriv r α` always lies in `horizExactForms r α`. -/
theorem horizShiftExtDeriv_mem_horizExactForms (r : ℕ) (α : U → X) (θ : horizShift r α) :
    horizShiftExtDeriv r α θ ∈ horizExactForms r α := by
  cases r with
  | zero => exact Submodule.zero_mem _
  | succ r => exact ⟨θ, rfl⟩

/-- Canonical `ℝ`-linear equivalence transporting `horizShift` across a degree equality
`h : r = s`. -/
@[expose] def horizShiftCastDeg {r s : ℕ} (h : r = s) (α : U → X) :
    horizShift r α ≃ₗ[ℝ] horizShift s α :=
  h ▸ LinearEquiv.refl ℝ (horizShift r α)

/-- Degree transport on `horizShift` along `rfl` is the identity. -/
@[simp]
theorem horizShiftCastDeg_refl (r : ℕ) (α : U → X) :
    horizShiftCastDeg (rfl : r = r) α = LinearEquiv.refl ℝ (horizShift r α) :=
  rfl

/-- Inverse of `horizShiftCastDeg h α`. -/
@[simp]
theorem horizShiftCastDeg_symm {r s : ℕ} (h : r = s) (α : U → X) :
    (horizShiftCastDeg h α).symm = horizShiftCastDeg h.symm α := by
  subst h
  rfl

/-- Composition of degree transports on `horizShift`. -/
@[simp]
theorem horizShiftCastDeg_trans {r s t : ℕ} (h₁ : r = s) (h₂ : s = t) (α : U → X) :
    (horizShiftCastDeg h₁ α).trans (horizShiftCastDeg h₂ α) =
      horizShiftCastDeg (h₁.trans h₂) α := by
  subst h₁ h₂
  rfl

/-- Applying `horizShiftCastDeg h₂` after `horizShiftCastDeg h₁`. -/
@[simp]
theorem horizShiftCastDeg_horizShiftCastDeg {r s t : ℕ} (h₁ : r = s) (h₂ : s = t)
    (α : U → X) (θ : horizShift r α) :
    horizShiftCastDeg h₂ α (horizShiftCastDeg h₁ α θ) =
      horizShiftCastDeg (h₁.trans h₂) α θ := by
  subst h₁ h₂
  rfl

/-- In successor degrees, `horizShiftCastDeg` coincides with `horizCastDeg`. -/
theorem horizShiftCastDeg_succ {r s : ℕ} (h : r = s) (α : U → X) (θ : horizForms r α) :
    horizShiftCastDeg (congrArg (· + (1 : ℕ)) h) α θ = horizCastDeg h α θ := by
  subst h
  rfl

/-- `horizShiftExtDeriv` commutes with degree transport. -/
theorem horizShiftExtDeriv_castDeg {r s : ℕ} (h : r = s) (α : U → X) (θ : horizShift r α) :
    horizShiftExtDeriv s α (horizShiftCastDeg h α θ) =
      horizCastDeg h α (horizShiftExtDeriv r α θ) := by
  subst h
  rfl

variable [DiffeologicalSpace X]

/-- Degree-`r` cochain space $\varOmega^r(X, \alpha) = \Omega^r(X) \oplus \Omega^{r-1}(\alpha)$
of the second relative De Rham complex (`main.tex:433`). -/
abbrev SecondRelForms (r : ℕ) (α : U → X) : Type (max u v) :=
  RealDifferentialForm r X × horizShift r α

/-- Differential $d : \varOmega^r(X, \alpha) \to_{\mathbb{R}} \varOmega^{r+1}(X, \alpha)$
of the second relative De Rham complex (`main.tex:437`), sending
`(ω, θ) ↦ (d ω, α* ω - d θ)`. -/
@[expose] def secondRelDiff (r : ℕ) (α : U → X) (hα : DSmooth α) :
    SecondRelForms r α →ₗ[ℝ] SecondRelForms (r + 1) α where
  toFun x :=
    (DifferentialForm.extDeriv x.1, horizPullback r α hα x.1 - horizShiftExtDeriv r α x.2)
  map_add' x y := by
    apply Prod.ext
    · exact map_add DifferentialForm.extDeriv x.1 y.1
    · change horizPullback r α hα (x.1 + y.1) - horizShiftExtDeriv r α (x.2 + y.2) =
        (horizPullback r α hα x.1 - horizShiftExtDeriv r α x.2) +
          (horizPullback r α hα y.1 - horizShiftExtDeriv r α y.2)
      rw [map_add, map_add]
      abel
  map_smul' c x := by
    apply Prod.ext
    · exact map_smul DifferentialForm.extDeriv c x.1
    · change horizPullback r α hα (c • x.1) - horizShiftExtDeriv r α (c • x.2) =
        c • (horizPullback r α hα x.1 - horizShiftExtDeriv r α x.2)
      rw [map_smul, map_smul, smul_sub]

/-- Explicit formula for `secondRelDiff r α hα` on pairs `(ω, θ)`. -/
theorem secondRelDiff_apply (r : ℕ) (α : U → X) (hα : DSmooth α) (x : SecondRelForms r α) :
    secondRelDiff r α hα x =
      (DifferentialForm.extDeriv x.1, horizPullback r α hα x.1 - horizShiftExtDeriv r α x.2) :=
  rfl

/-- Nilpotency $d(d x) = 0$ on the second relative De Rham complex (`main.tex:440`). -/
theorem secondRelDiff_secondRelDiff (r : ℕ) (α : U → X) (hα : DSmooth α)
    (x : SecondRelForms r α) :
    secondRelDiff (r + 1) α hα (secondRelDiff r α hα x) = 0 := by
  apply Prod.ext
  · exact DifferentialForm.extDeriv_extDeriv x.1
  · change horizPullback (r + 1) α hα (DifferentialForm.extDeriv x.1) -
        horizExtDeriv r α (horizPullback r α hα x.1 - horizShiftExtDeriv r α x.2) = 0
    rw [horizPullback_extDeriv, map_sub, horizExtDeriv_horizShiftExtDeriv, sub_zero, sub_self]

/-- Operator form of nilpotency $d \circ d = 0$ on the second relative De Rham complex. -/
theorem secondRelDiff_comp_secondRelDiff (r : ℕ) (α : U → X) (hα : DSmooth α) :
    (secondRelDiff (r + 1) α hα).comp (secondRelDiff r α hα) = 0 :=
  LinearMap.ext (secondRelDiff_secondRelDiff r α hα)

/-- Canonical `ℝ`-linear equivalence transporting `SecondRelForms` across a degree equality
`h : r = s`. -/
@[expose] def secondRelCastDeg {r s : ℕ} (h : r = s) (α : U → X) :
    SecondRelForms r α ≃ₗ[ℝ] SecondRelForms s α :=
  h ▸ LinearEquiv.refl ℝ (SecondRelForms r α)

/-- Componentwise description of `secondRelCastDeg`. -/
theorem secondRelCastDeg_apply {r s : ℕ} (h : r = s) (α : U → X) (x : SecondRelForms r α) :
    secondRelCastDeg h α x = (DifferentialForm.castDeg h x.1, horizShiftCastDeg h α x.2) := by
  subst h
  rfl

/-- First component of `secondRelCastDeg h α x`. -/
@[simp, grind =]
theorem secondRelCastDeg_fst {r s : ℕ} (h : r = s) (α : U → X) (x : SecondRelForms r α) :
    (secondRelCastDeg h α x).1 = DifferentialForm.castDeg h x.1 := by
  subst h
  rfl

/-- Second component of `secondRelCastDeg h α x`. -/
@[simp, grind =]
theorem secondRelCastDeg_snd {r s : ℕ} (h : r = s) (α : U → X) (x : SecondRelForms r α) :
    (secondRelCastDeg h α x).2 = horizShiftCastDeg h α x.2 := by
  subst h
  rfl

/-- Degree transport on `SecondRelForms` along `rfl` is the identity. -/
@[simp]
theorem secondRelCastDeg_refl (r : ℕ) (α : U → X) :
    secondRelCastDeg (rfl : r = r) α = LinearEquiv.refl ℝ (SecondRelForms r α) :=
  rfl

/-- Inverse of `secondRelCastDeg h α`. -/
@[simp]
theorem secondRelCastDeg_symm {r s : ℕ} (h : r = s) (α : U → X) :
    (secondRelCastDeg h α).symm = secondRelCastDeg h.symm α := by
  subst h
  rfl

/-- Composition of degree transports on `SecondRelForms`. -/
@[simp]
theorem secondRelCastDeg_trans {r s t : ℕ} (h₁ : r = s) (h₂ : s = t) (α : U → X) :
    (secondRelCastDeg h₁ α).trans (secondRelCastDeg h₂ α) =
      secondRelCastDeg (h₁.trans h₂) α := by
  subst h₁ h₂
  rfl

/-- Applying `secondRelCastDeg h₂` after `secondRelCastDeg h₁`. -/
@[simp]
theorem secondRelCastDeg_secondRelCastDeg {r s t : ℕ} (h₁ : r = s) (h₂ : s = t)
    (α : U → X) (x : SecondRelForms r α) :
    secondRelCastDeg h₂ α (secondRelCastDeg h₁ α x) =
      secondRelCastDeg (h₁.trans h₂) α x := by
  subst h₁ h₂
  rfl

/-- The differential `secondRelDiff` commutes with degree transport. -/
theorem secondRelDiff_secondRelCastDeg {r s : ℕ} (h : r = s) (α : U → X) (hα : DSmooth α)
    (x : SecondRelForms r α) :
    secondRelDiff s α hα (secondRelCastDeg h α x) =
      secondRelCastDeg (congrArg (· + 1) h) α (secondRelDiff r α hα x) := by
  subst h
  rfl

/-! ### 2. Short exact sequence of complexes -/

/-- Canonical inclusion $i : \Omega^{r-1}(\alpha) \to_{\mathbb{R}} \varOmega^r(X, \alpha)$
sending `θ ↦ (0, θ)` (`SHORT`, `main.tex:444-450`). -/
@[expose] def secondRelInl (r : ℕ) (α : U → X) : horizShift r α →ₗ[ℝ] SecondRelForms r α :=
  LinearMap.inr ℝ (RealDifferentialForm r X) (horizShift r α)

/-- Evaluation formula for `secondRelInl`. -/
@[simp, grind =]
theorem secondRelInl_apply (r : ℕ) (α : U → X) (θ : horizShift r α) :
    secondRelInl r α θ = (0, θ) :=
  rfl

/-- Canonical inclusion $i : \Omega^r(\alpha) \to_{\mathbb{R}} \varOmega^{r+1}(X, \alpha)$ in
successor degree sending `θ ↦ (0, θ)`. -/
@[expose]
def secondRelInlSucc (r : ℕ) (α : U → X) : horizForms r α →ₗ[ℝ] SecondRelForms (r + 1) α :=
  secondRelInl (r + 1) α

/-- Evaluation formula for `secondRelInlSucc`. -/
theorem secondRelInlSucc_apply (r : ℕ) (α : U → X) (θ : horizForms r α) :
    secondRelInlSucc r α θ = (0, θ) :=
  rfl

/-- Canonical projection $\pi : \varOmega^r(X, \alpha) \to_{\mathbb{R}} \Omega^r(X)$ sending
`(ω, θ) ↦ ω` (`SHORT`, `main.tex:444-450`). -/
@[expose]
def secondRelFst (r : ℕ) (α : U → X) : SecondRelForms r α →ₗ[ℝ] RealDifferentialForm r X :=
  LinearMap.fst ℝ (RealDifferentialForm r X) (horizShift r α)

/-- Evaluation formula for `secondRelFst`. -/
@[simp, grind =]
theorem secondRelFst_apply (r : ℕ) (α : U → X) (x : SecondRelForms r α) :
    secondRelFst r α x = x.1 :=
  rfl

/-- Anti-commutation of `secondRelInl` with differentials (`main.tex:458`). -/
theorem secondRelDiff_secondRelInl (r : ℕ) (α : U → X) (hα : DSmooth α) (θ : horizShift r α) :
    secondRelDiff r α hα (secondRelInl r α θ) =
      -secondRelInlSucc r α (horizShiftExtDeriv r α θ) := by
  apply Prod.ext
  · change DifferentialForm.extDeriv (0 : RealDifferentialForm r X) =
      -(0 : RealDifferentialForm (r + 1) X)
    rw [map_zero, neg_zero]
  · change horizPullback r α hα 0 - horizShiftExtDeriv r α θ = -horizShiftExtDeriv r α θ
    rw [map_zero, zero_sub]

/-- Anti-commutation of `secondRelInlSucc` with differentials (`main.tex:458`). -/
theorem secondRelDiff_secondRelInlSucc (r : ℕ) (α : U → X) (hα : DSmooth α)
    (θ : horizForms r α) :
    secondRelDiff (r + 1) α hα (secondRelInlSucc r α θ) =
      -secondRelInlSucc (r + 1) α (horizExtDeriv r α θ) :=
  secondRelDiff_secondRelInl (r + 1) α hα θ

/-- Commutation of `secondRelFst` with differentials. -/
theorem secondRelFst_secondRelDiff (r : ℕ) (α : U → X) (hα : DSmooth α)
    (x : SecondRelForms r α) :
    secondRelFst (r + 1) α (secondRelDiff r α hα x) =
      DifferentialForm.extDeriv (secondRelFst r α x) :=
  rfl

/-- Left exactness of `SHORT`: `secondRelInl r α` is injective. -/
theorem secondRelInl_injective (r : ℕ) (α : U → X) : Function.Injective (secondRelInl r α) :=
  fun _ _ h ↦ congrArg Prod.snd h

/-- Left exactness of `SHORT` in successor degrees: `secondRelInlSucc r α` is
injective. -/
theorem secondRelInlSucc_injective (r : ℕ) (α : U → X) :
    Function.Injective (secondRelInlSucc r α) :=
  secondRelInl_injective (r + 1) α

/-- Right exactness of `SHORT`: `secondRelFst r α` is surjective. -/
theorem secondRelFst_surjective (r : ℕ) (α : U → X) : Function.Surjective (secondRelFst r α) :=
  fun ω ↦ ⟨(ω, 0), rfl⟩

/-- Pointwise vanishing of `secondRelFst ∘ secondRelInl`. -/
theorem secondRelFst_secondRelInl (r : ℕ) (α : U → X) (θ : horizShift r α) :
    secondRelFst r α (secondRelInl r α θ) = 0 :=
  rfl

/-- Composition `secondRelFst ∘ secondRelInl = 0`. -/
@[simp]
theorem secondRelFst_comp_secondRelInl (r : ℕ) (α : U → X) :
    (secondRelFst r α).comp (secondRelInl r α) = 0 :=
  LinearMap.ext (secondRelFst_secondRelInl r α)

/-- Middle exactness of `SHORT`: `range (secondRelInl r α) = ker (secondRelFst r α)`. -/
theorem range_secondRelInl_eq_ker_secondRelFst (r : ℕ) (α : U → X) :
    LinearMap.range (secondRelInl r α) = LinearMap.ker (secondRelFst r α) := by
  ext x
  simp only [LinearMap.mem_range, LinearMap.mem_ker, secondRelInl_apply, secondRelFst_apply]
  refine ⟨fun ⟨θ, hθ⟩ ↦ by rw [← hθ], fun hx ↦ ⟨x.2, Prod.ext hx.symm rfl⟩⟩

/-- Middle exactness of `SHORT` in successor degrees:
`range (secondRelInlSucc r α) = ker (secondRelFst (r + 1) α)`. -/
theorem range_secondRelInlSucc_eq_ker_secondRelFst (r : ℕ) (α : U → X) :
    LinearMap.range (secondRelInlSucc r α) = LinearMap.ker (secondRelFst (r + 1) α) :=
  range_secondRelInl_eq_ker_secondRelFst (r + 1) α

/-! ### 3. Second relative De Rham cohomology `SecondRelCohomology` -/

/-- The submodule of closed `r`-forms (cocycles) in the second relative De Rham complex. -/
@[expose] def secondRelClosedForms (r : ℕ) (α : U → X) (hα : DSmooth α) :
    Submodule ℝ (SecondRelForms r α) :=
  LinearMap.ker (secondRelDiff r α hα)

/-- The submodule of exact `r`-forms (coboundaries) in the second relative De Rham complex:
`⊥` in degree `0` and `LinearMap.range (secondRelDiff r α hα)` in degree `r + 1`. -/
@[expose] def secondRelExactForms : (r : ℕ) → (α : U → X) → (hα : DSmooth α) →
    Submodule ℝ (SecondRelForms r α)
  | 0, _, _ => ⊥
  | r + 1, α, hα => LinearMap.range (secondRelDiff r α hα)

/-- A form in `SecondRelForms r α` is closed iff its differential vanishes. -/
@[simp, grind =]
theorem mem_secondRelClosedForms_iff {r : ℕ} {α : U → X} {hα : DSmooth α}
    {x : SecondRelForms r α} :
    x ∈ secondRelClosedForms r α hα ↔ secondRelDiff r α hα x = 0 :=
  Iff.rfl

/-- Componentwise characterization of cocycles in the second relative De Rham complex
(`main.tex:440`): `(ω, θ)` is closed iff `d ω = 0` and `α* ω = d θ`. -/
theorem mem_secondRelClosedForms_iff_components {r : ℕ} {α : U → X} {hα : DSmooth α}
    {x : SecondRelForms r α} :
    x ∈ secondRelClosedForms r α hα ↔
      DifferentialForm.extDeriv x.1 = 0 ∧
        horizPullback r α hα x.1 = horizShiftExtDeriv r α x.2 := by
  rw [mem_secondRelClosedForms_iff, secondRelDiff_apply, Prod.mk_eq_zero, sub_eq_zero]

/-- In degree `0`, exact second relative forms form `⊥`. -/
theorem secondRelExactForms_zero (α : U → X) (hα : DSmooth α) :
    secondRelExactForms 0 α hα = ⊥ :=
  rfl

/-- In degree `r + 1`, exact second relative forms form `range (secondRelDiff r α hα)`. -/
theorem secondRelExactForms_succ (r : ℕ) (α : U → X) (hα : DSmooth α) :
    secondRelExactForms (r + 1) α hα = LinearMap.range (secondRelDiff r α hα) :=
  rfl

/-- A degree-`0` second relative form is exact iff it is `0`. -/
theorem mem_secondRelExactForms_zero_iff {α : U → X} {hα : DSmooth α}
    {x : SecondRelForms 0 α} :
    x ∈ secondRelExactForms 0 α hα ↔ x = 0 :=
  Submodule.mem_bot ℝ

/-- A degree-`(r + 1)` second relative form is exact iff it lies in the range of
`secondRelDiff r α hα`. -/
theorem mem_secondRelExactForms_succ_iff {r : ℕ} {α : U → X} {hα : DSmooth α}
    {x : SecondRelForms (r + 1) α} :
    x ∈ secondRelExactForms (r + 1) α hα ↔
      ∃ y : SecondRelForms r α, secondRelDiff r α hα y = x :=
  LinearMap.mem_range

/-- The differential of any second relative `r`-form is exact in degree `r + 1`. -/
theorem secondRelDiff_mem_exactForms {r : ℕ} {α : U → X} {hα : DSmooth α}
    (x : SecondRelForms r α) :
    secondRelDiff r α hα x ∈ secondRelExactForms (r + 1) α hα :=
  ⟨x, rfl⟩

/-- Every exact form in the second relative De Rham complex is closed. -/
theorem secondRelExactForms_le_closedForms (r : ℕ) (α : U → X) (hα : DSmooth α) :
    secondRelExactForms r α hα ≤ secondRelClosedForms r α hα := by
  cases r with
  | zero => exact bot_le
  | succ r =>
    rintro _ ⟨y, rfl⟩
    exact secondRelDiff_secondRelDiff r α hα y

/-- Degree transport preserves membership in `secondRelClosedForms`. -/
theorem secondRelCastDeg_mem_closedForms {r s : ℕ} (h : r = s) {α : U → X} {hα : DSmooth α}
    {x : SecondRelForms r α} :
    secondRelCastDeg h α x ∈ secondRelClosedForms s α hα ↔
      x ∈ secondRelClosedForms r α hα := by
  subst h
  exact Iff.rfl

/-- Degree transport preserves membership in `secondRelExactForms`. -/
@[simp]
theorem secondRelCastDeg_mem_exactForms {r s : ℕ} (h : r = s) {α : U → X} {hα : DSmooth α}
    {x : SecondRelForms r α} :
    secondRelCastDeg h α x ∈ secondRelExactForms s α hα ↔
      x ∈ secondRelExactForms r α hα := by
  subst h
  exact Iff.rfl

/-- The `r`-th second relative De Rham cohomology space $\mathcal{H}^r(X, \alpha)$ of a smooth map
$\alpha : U \to X$ (`main.tex:440`), defined as the cohomology of
$(\varOmega^\bullet(X, \alpha), d)$. -/
@[expose] def SecondRelCohomology (r : ℕ) (α : U → X) (hα : DSmooth α) : Type (max u v) :=
  secondRelClosedForms r α hα ⧸
    (secondRelExactForms r α hα).comap (secondRelClosedForms r α hα).subtype

/-- Additive commutative group structure on `SecondRelCohomology r α hα`. -/
instance instAddCommGroupSecondRelCohomology {r : ℕ} {α : U → X} {hα : DSmooth α} :
    AddCommGroup (SecondRelCohomology r α hα) :=
  inferInstanceAs
    (AddCommGroup (secondRelClosedForms r α hα ⧸
      (secondRelExactForms r α hα).comap (secondRelClosedForms r α hα).subtype))

/-- Real vector space structure on `SecondRelCohomology r α hα`. -/
instance instModuleSecondRelCohomology {r : ℕ} {α : U → X} {hα : DSmooth α} :
    Module ℝ (SecondRelCohomology r α hα) :=
  inferInstanceAs
    (Module ℝ (secondRelClosedForms r α hα ⧸
      (secondRelExactForms r α hα).comap (secondRelClosedForms r α hα).subtype))

/-- Canonical quotient map sending a closed second relative `r`-form to its class in
`SecondRelCohomology r α hα`. -/
@[expose] def secondRelCohomMk (r : ℕ) (α : U → X) (hα : DSmooth α) :
    secondRelClosedForms r α hα →ₗ[ℝ] SecondRelCohomology r α hα :=
  Submodule.mkQ ((secondRelExactForms r α hα).comap (secondRelClosedForms r α hα).subtype)

/-- Every class in `SecondRelCohomology r α hα` is represented by a closed form. -/
theorem secondRelCohomMk_surjective (r : ℕ) (α : U → X) (hα : DSmooth α) :
    Function.Surjective (secondRelCohomMk r α hα) :=
  Submodule.mkQ_surjective _

/-- A closed second relative `r`-form represents `0` iff it is exact. -/
@[simp, grind =]
theorem secondRelCohomMk_eq_zero_iff {r : ℕ} {α : U → X} {hα : DSmooth α}
    {x : secondRelClosedForms r α hα} :
    secondRelCohomMk r α hα x = 0 ↔ x.1 ∈ secondRelExactForms r α hα :=
  Submodule.Quotient.mk_eq_zero _

/-- Two closed second relative `r`-forms represent the same cohomology class iff their difference
is exact. -/
theorem secondRelCohomMk_eq_mk_iff {r : ℕ} {α : U → X} {hα : DSmooth α}
    {x₁ x₂ : secondRelClosedForms r α hα} :
    secondRelCohomMk r α hα x₁ = secondRelCohomMk r α hα x₂ ↔
      x₁.1 - x₂.1 ∈ secondRelExactForms r α hα := by
  rw [← sub_eq_zero, ← map_sub, secondRelCohomMk_eq_zero_iff, Submodule.coe_sub]

/-- Canonical `ℝ`-linear equivalence transporting `SecondRelCohomology` across a degree equality
`h : r = s`. -/
@[expose] def secondRelCohomCastDeg {r s : ℕ} (h : r = s) (α : U → X) (hα : DSmooth α) :
    SecondRelCohomology r α hα ≃ₗ[ℝ] SecondRelCohomology s α hα :=
  h ▸ LinearEquiv.refl ℝ (SecondRelCohomology r α hα)

/-- Action of `secondRelCohomCastDeg` on classes represented by closed forms. -/
@[simp, grind =]
theorem secondRelCohomCastDeg_mk {r s : ℕ} (h : r = s) (α : U → X) (hα : DSmooth α)
    (x : secondRelClosedForms r α hα) :
    secondRelCohomCastDeg h α hα (secondRelCohomMk r α hα x) =
      secondRelCohomMk s α hα
        ⟨secondRelCastDeg h α x.1, (secondRelCastDeg_mem_closedForms h).mpr x.2⟩ := by
  subst h
  rfl

/-- Degree transport on `SecondRelCohomology` along `rfl` is the identity. -/
@[simp]
theorem secondRelCohomCastDeg_refl (r : ℕ) (α : U → X) (hα : DSmooth α) :
    secondRelCohomCastDeg (rfl : r = r) α hα =
      LinearEquiv.refl ℝ (SecondRelCohomology r α hα) :=
  rfl

/-- Inverse of `secondRelCohomCastDeg h α hα`. -/
@[simp]
theorem secondRelCohomCastDeg_symm {r s : ℕ} (h : r = s) (α : U → X) (hα : DSmooth α) :
    (secondRelCohomCastDeg h α hα).symm = secondRelCohomCastDeg h.symm α hα := by
  subst h
  rfl

/-- Composition of degree transports on `SecondRelCohomology`. -/
@[simp]
theorem secondRelCohomCastDeg_trans {r s t : ℕ} (h₁ : r = s) (h₂ : s = t)
    (α : U → X) (hα : DSmooth α) :
    (secondRelCohomCastDeg h₁ α hα).trans (secondRelCohomCastDeg h₂ α hα) =
      secondRelCohomCastDeg (h₁.trans h₂) α hα := by
  subst h₁ h₂
  rfl

/-- Applying `secondRelCohomCastDeg h₂` after `secondRelCohomCastDeg h₁`. -/
@[simp]
theorem secondRelCohomCastDeg_secondRelCohomCastDeg {r s t : ℕ} (h₁ : r = s) (h₂ : s = t)
    (α : U → X) (hα : DSmooth α) (c : SecondRelCohomology r α hα) :
    secondRelCohomCastDeg h₂ α hα (secondRelCohomCastDeg h₁ α hα c) =
      secondRelCohomCastDeg (h₁.trans h₂) α hα c := by
  subst h₁ h₂
  rfl

/-! ### 4. Long exact sequence in cohomology -/

/-- The inclusion `secondRelInlSucc r α` sends closed horizontal `r`-forms to closed second
relative `(r + 1)`-forms. -/
theorem secondRelInlSucc_mem_closedForms {r : ℕ} {α : U → X} {hα : DSmooth α}
    {θ : horizForms r α} (hθ : θ ∈ horizClosedForms r α) :
    secondRelInlSucc r α θ ∈ secondRelClosedForms (r + 1) α hα := by
  rw [mem_secondRelClosedForms_iff, secondRelDiff_secondRelInlSucc,
    mem_horizClosedForms_iff.mp hθ, map_zero, neg_zero]

/-- The projection `secondRelFst r α` sends closed second relative `r`-forms to closed forms
on `X`. -/
theorem secondRelFst_mem_closedForms {r : ℕ} {α : U → X} {hα : DSmooth α}
    {x : SecondRelForms r α} (hx : x ∈ secondRelClosedForms r α hα) :
    x.1 ∈ DifferentialForm.closedForms r X ℝ :=
  (mem_secondRelClosedForms_iff_components.mp hx).1

/-- Cohomology morphism $i^* : H^r(\alpha) \to_{\mathbb{R}} \mathcal{H}^{r+1}(X, \alpha)$ in the
long exact sequence `LONG` (`main.tex:453`), sending `[θ] ↦ [(0, θ)]`. -/
@[expose] def secondRelInlCohom (r : ℕ) (α : U → X) (hα : DSmooth α) :
    HorizCohomology r α →ₗ[ℝ] SecondRelCohomology (r + 1) α hα :=
  Submodule.mapQ
    ((horizExactForms r α).comap (horizClosedForms r α).subtype)
    ((secondRelExactForms (r + 1) α hα).comap (secondRelClosedForms (r + 1) α hα).subtype)
    (LinearMap.codRestrict (secondRelClosedForms (r + 1) α hα)
      ((secondRelInlSucc r α).comp (horizClosedForms r α).subtype)
      fun θ ↦ secondRelInlSucc_mem_closedForms θ.2)
    fun θ hθ ↦ by
      cases r with
      | zero =>
        simp only [Submodule.mem_comap, Submodule.coe_subtype, mem_horizExactForms_zero_iff]
          at hθ
        refine ⟨0, ?_⟩
        change secondRelDiff 0 α hα 0 = secondRelInlSucc 0 α θ.1
        rw [hθ, map_zero, map_zero]
      | succ r =>
        simp only [Submodule.mem_comap, Submodule.coe_subtype, mem_horizExactForms_succ_iff]
          at hθ
        obtain ⟨η, hη⟩ := hθ
        refine ⟨secondRelInlSucc r α (-η), ?_⟩
        change secondRelDiff (r + 1) α hα (secondRelInlSucc r α (-η)) =
          secondRelInlSucc (r + 1) α θ.1
        rw [secondRelDiff_secondRelInlSucc, map_neg, map_neg, neg_neg, hη]

/-- Action of `secondRelInlCohom` on the class of a closed horizontal form. -/
@[simp, grind =]
theorem secondRelInlCohom_mk (r : ℕ) (α : U → X) (hα : DSmooth α) (θ : horizClosedForms r α) :
    secondRelInlCohom r α hα (horizCohomMk r α θ) =
      secondRelCohomMk (r + 1) α hα
        ⟨secondRelInlSucc r α θ.1, secondRelInlSucc_mem_closedForms θ.2⟩ :=
  rfl

/-- Cohomology morphism $\pi^* : \mathcal{H}^r(X, \alpha) \to_{\mathbb{R}} H^r_{\mathrm{dR}}(X)$ in
the long exact sequence `LONG` (`main.tex:453`), sending `[(ω, θ)] ↦ [ω]`. -/
@[expose] def secondRelProjCohom (r : ℕ) (α : U → X) (hα : DSmooth α) :
    SecondRelCohomology r α hα →ₗ[ℝ] RealDeRhamCohomology r X :=
  Submodule.mapQ
    ((secondRelExactForms r α hα).comap (secondRelClosedForms r α hα).subtype)
    ((DifferentialForm.exactForms r X ℝ).comap (DifferentialForm.closedForms r X ℝ).subtype)
    (LinearMap.codRestrict (DifferentialForm.closedForms r X ℝ)
      ((secondRelFst r α).comp (secondRelClosedForms r α hα).subtype)
      fun x ↦ secondRelFst_mem_closedForms x.2)
    fun x hx ↦ by
      cases r with
      | zero =>
        simp only [Submodule.mem_comap, Submodule.coe_subtype,
          DifferentialForm.mem_exactForms_zero_iff] at hx ⊢
        change x.1.1 = 0
        rw [mem_secondRelExactForms_zero_iff.mp hx]
        rfl
      | succ r =>
        simp only [Submodule.mem_comap, Submodule.coe_subtype,
          DifferentialForm.mem_exactForms_succ_iff] at hx ⊢
        obtain ⟨y, hy⟩ := mem_secondRelExactForms_succ_iff.mp hx
        exact ⟨y.1, congrArg Prod.fst hy⟩

/-- Action of `secondRelProjCohom` on the class of a closed second relative form. -/
@[simp, grind =]
theorem secondRelProjCohom_mk (r : ℕ) (α : U → X) (hα : DSmooth α)
    (x : secondRelClosedForms r α hα) :
    secondRelProjCohom r α hα (secondRelCohomMk r α hα x) =
      DeRhamCohomology.mk ⟨x.1.1, secondRelFst_mem_closedForms x.2⟩ :=
  rfl

/-- `secondRelProjCohom` commutes with degree transport. -/
theorem secondRelProjCohom_castDeg {r s : ℕ} (h : r = s) (α : U → X) (hα : DSmooth α)
    (c : SecondRelCohomology r α hα) :
    secondRelProjCohom s α hα (secondRelCohomCastDeg h α hα c) =
      DeRhamCohomology.castDeg h (secondRelProjCohom r α hα c) := by
  subst h
  rfl

/-- **Exactness of `LONG` at degree `0`**:
`secondRelProjCohom 0 α hα : \mathcal{H}^0(X, α) → H^0(X)` is injective. -/
theorem secondRelProjCohom_zero_injective (α : U → X) (hα : DSmooth α) :
    Function.Injective (secondRelProjCohom 0 α hα) := by
  rw [injective_iff_map_eq_zero]
  intro c hc
  obtain ⟨x, rfl⟩ := secondRelCohomMk_surjective 0 α hα c
  rw [secondRelProjCohom_mk, DeRhamCohomology.mk_eq_zero_iff,
    DifferentialForm.mem_exactForms_zero_iff] at hc
  rw [secondRelCohomMk_eq_zero_iff, mem_secondRelExactForms_zero_iff]
  exact Prod.ext hc (horizShift_zero_eq α x.1.2 0)

/-- Composition `secondRelProjCohom (r + 1) α hα ∘ secondRelInlCohom r α hα` vanishes
pointwise. -/
@[simp]
theorem secondRelProjCohom_secondRelInlCohom (r : ℕ) (α : U → X) (hα : DSmooth α)
    (c : HorizCohomology r α) :
    secondRelProjCohom (r + 1) α hα (secondRelInlCohom r α hα c) = 0 := by
  obtain ⟨θ, rfl⟩ := horizCohomMk_surjective r α c
  rw [secondRelInlCohom_mk, secondRelProjCohom_mk, DeRhamCohomology.mk_eq_zero_iff]
  exact Submodule.zero_mem _

/-- Operator identity `secondRelProjCohom (r + 1) ∘ secondRelInlCohom r = 0`. -/
@[simp]
theorem secondRelProjCohom_comp_secondRelInlCohom (r : ℕ) (α : U → X) (hα : DSmooth α) :
    (secondRelProjCohom (r + 1) α hα).comp (secondRelInlCohom r α hα) = 0 :=
  LinearMap.ext (secondRelProjCohom_secondRelInlCohom r α hα)

/-- **Exactness of `LONG` at `\mathcal{H}^{r+1}(X, α)`**:
`range (secondRelInlCohom r α hα) = ker (secondRelProjCohom (r + 1) α hα)`. -/
theorem range_secondRelInlCohom_eq_ker_secondRelProjCohom (r : ℕ) (α : U → X) (hα : DSmooth α) :
    LinearMap.range (secondRelInlCohom r α hα) =
      LinearMap.ker (secondRelProjCohom (r + 1) α hα) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨c, rfl⟩
    exact secondRelProjCohom_secondRelInlCohom r α hα c
  · intro c hc
    obtain ⟨x, rfl⟩ := secondRelCohomMk_surjective (r + 1) α hα c
    rw [LinearMap.mem_ker, secondRelProjCohom_mk, DeRhamCohomology.mk_eq_zero_iff,
      DifferentialForm.mem_exactForms_succ_iff] at hc
    obtain ⟨η, hη⟩ := hc
    have hx := mem_secondRelClosedForms_iff_components.mp x.2
    let θ : horizForms r α := x.1.2 - horizPullback r α hα η
    have hθ_closed : θ ∈ horizClosedForms r α := by
      rw [mem_horizClosedForms_iff, map_sub, ← horizPullback_extDeriv, hη,
        show horizExtDeriv r α x.1.2 = horizPullback (r + 1) α hα x.1.1 from hx.2.symm, sub_self]
    refine ⟨horizCohomMk r α ⟨θ, hθ_closed⟩, ?_⟩
    rw [secondRelInlCohom_mk, secondRelCohomMk_eq_mk_iff, mem_secondRelExactForms_succ_iff]
    refine ⟨(-η, 0), Prod.ext ?_ ?_⟩
    · change DifferentialForm.extDeriv (-η) = 0 - x.1.1
      rw [map_neg, hη, zero_sub]
    · change horizPullback r α hα (-η) - horizShiftExtDeriv r α 0 = θ - x.1.2
      rw [map_neg, map_zero, sub_zero]
      change -horizPullback r α hα η = (x.1.2 - horizPullback r α hα η) - x.1.2
      abel

/-- Composition `horizPullbackCohom r α hα ∘ secondRelProjCohom r α hα` vanishes pointwise. -/
@[simp]
theorem horizPullbackCohom_secondRelProjCohom (r : ℕ) (α : U → X) (hα : DSmooth α)
    (c : SecondRelCohomology r α hα) :
    horizPullbackCohom r α hα (secondRelProjCohom r α hα c) = 0 := by
  obtain ⟨x, rfl⟩ := secondRelCohomMk_surjective r α hα c
  rw [secondRelProjCohom_mk, horizPullbackCohom_mk, horizCohomMk_eq_zero_iff]
  change horizPullback r α hα x.1.1 ∈ horizExactForms r α
  rw [(mem_secondRelClosedForms_iff_components.mp x.2).2]
  exact horizShiftExtDeriv_mem_horizExactForms r α x.1.2

/-- Operator identity `horizPullbackCohom r ∘ secondRelProjCohom r = 0`. -/
@[simp]
theorem horizPullbackCohom_comp_secondRelProjCohom (r : ℕ) (α : U → X) (hα : DSmooth α) :
    (horizPullbackCohom r α hα).comp (secondRelProjCohom r α hα) = 0 :=
  LinearMap.ext (horizPullbackCohom_secondRelProjCohom r α hα)

/-- **Exactness of `LONG` at `H^r(X)`**:
`range (secondRelProjCohom r α hα) = ker (horizPullbackCohom r α hα)`. -/
theorem range_secondRelProjCohom_eq_ker_horizPullbackCohom (r : ℕ) (α : U → X) (hα : DSmooth α) :
    LinearMap.range (secondRelProjCohom r α hα) =
      LinearMap.ker (horizPullbackCohom r α hα) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨c, rfl⟩
    exact horizPullbackCohom_secondRelProjCohom r α hα c
  · intro c hc
    obtain ⟨ω, rfl⟩ := DeRhamCohomology.mk_surjective c
    rw [LinearMap.mem_ker, horizPullbackCohom_mk, horizCohomMk_eq_zero_iff] at hc
    cases r with
    | zero =>
      rw [mem_horizExactForms_zero_iff] at hc
      have hx : ((ω.1, PUnit.unit) : SecondRelForms 0 α) ∈ secondRelClosedForms 0 α hα := by
        rw [mem_secondRelClosedForms_iff_components]
        exact ⟨ω.2, hc⟩
      exact ⟨secondRelCohomMk 0 α hα ⟨(ω.1, PUnit.unit), hx⟩, rfl⟩
    | succ r =>
      rw [mem_horizExactForms_succ_iff] at hc
      obtain ⟨θ, hθ⟩ := hc
      have hx : ((ω.1, θ) : SecondRelForms (r + 1) α) ∈ secondRelClosedForms (r + 1) α hα := by
        rw [mem_secondRelClosedForms_iff_components]
        exact ⟨ω.2, hθ.symm⟩
      exact ⟨secondRelCohomMk (r + 1) α hα ⟨(ω.1, θ), hx⟩, rfl⟩

/-- Composition `secondRelInlCohom r α hα ∘ horizPullbackCohom r α hα` vanishes pointwise. -/
@[simp]
theorem secondRelInlCohom_horizPullbackCohom (r : ℕ) (α : U → X) (hα : DSmooth α)
    (c : RealDeRhamCohomology r X) :
    secondRelInlCohom r α hα (horizPullbackCohom r α hα c) = 0 := by
  obtain ⟨ω, rfl⟩ := DeRhamCohomology.mk_surjective c
  rw [horizPullbackCohom_mk, secondRelInlCohom_mk, secondRelCohomMk_eq_zero_iff,
    mem_secondRelExactForms_succ_iff]
  refine ⟨(ω.1, 0), Prod.ext ?_ ?_⟩
  · exact ω.2
  · change horizPullback r α hα ω.1 - horizShiftExtDeriv r α 0 = horizPullback r α hα ω.1
    rw [map_zero, sub_zero]

/-- Operator identity `secondRelInlCohom r ∘ horizPullbackCohom r = 0`. -/
@[simp]
theorem secondRelInlCohom_comp_horizPullbackCohom (r : ℕ) (α : U → X) (hα : DSmooth α) :
    (secondRelInlCohom r α hα).comp (horizPullbackCohom r α hα) = 0 :=
  LinearMap.ext (secondRelInlCohom_horizPullbackCohom r α hα)

/-- **Exactness of `LONG` at `H^r(α)`**:
`range (horizPullbackCohom r α hα) = ker (secondRelInlCohom r α hα)`. -/
theorem range_horizPullbackCohom_eq_ker_secondRelInlCohom (r : ℕ) (α : U → X) (hα : DSmooth α) :
    LinearMap.range (horizPullbackCohom r α hα) =
      LinearMap.ker (secondRelInlCohom r α hα) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨c, rfl⟩
    exact secondRelInlCohom_horizPullbackCohom r α hα c
  · intro c hc
    obtain ⟨θ, rfl⟩ := horizCohomMk_surjective r α c
    rw [LinearMap.mem_ker, secondRelInlCohom_mk, secondRelCohomMk_eq_zero_iff,
      mem_secondRelExactForms_succ_iff] at hc
    obtain ⟨y, hy⟩ := hc
    have hy₁ : y.1 ∈ DifferentialForm.closedForms r X ℝ := congrArg Prod.fst hy
    have hy₂ : horizPullback r α hα y.1 - horizShiftExtDeriv r α y.2 = θ.1 :=
      congrArg Prod.snd hy
    refine ⟨DeRhamCohomology.mk ⟨y.1, hy₁⟩, ?_⟩
    rw [horizPullbackCohom_mk, horizCohomMk_eq_mk_iff]
    have hdiff : horizPullback r α hα y.1 - θ.1 = horizShiftExtDeriv r α y.2 := by
      rw [← hy₂, sub_sub_cancel]
    rw [hdiff]
    exact horizShiftExtDeriv_mem_horizExactForms r α y.2

/-- Surjectivity corollary of `LONG` used in the cohomological lower bound: if
`horizPullbackCohom r α hα = 0`, then `secondRelProjCohom r α hα` is surjective. -/
theorem secondRelProjCohom_surjective_of_horizPullbackCohom_eq_zero (r : ℕ) (α : U → X)
    (hα : DSmooth α) (hzero : horizPullbackCohom r α hα = 0) :
    Function.Surjective (secondRelProjCohom r α hα) := by
  intro c
  have hc : c ∈ LinearMap.ker (horizPullbackCohom r α hα) := by
    rw [LinearMap.mem_ker, hzero, LinearMap.zero_apply]
  rw [← range_secondRelProjCohom_eq_ker_horizPullbackCohom] at hc
  exact hc

/-- Cohomological vanishing from the long exact sequence `LONG` (`main.tex:520-523`): if
`horizPullbackCohom` is bijective in every degree, then `SecondRelCohomology r α hα = 0`. -/
theorem subsingleton_secondRelCohomology_of_horizPullbackCohom_bijective (r : ℕ) (α : U → X)
    (hα : DSmooth α) (hbij : ∀ k : ℕ, Function.Bijective (horizPullbackCohom k α hα)) :
    Subsingleton (SecondRelCohomology r α hα) := by
  suffices hzero : ∀ c : SecondRelCohomology r α hα, c = 0 from
    subsingleton_iff.mpr fun a b ↦ (hzero a).trans (hzero b).symm
  intro c
  have hker_bot : LinearMap.ker (horizPullbackCohom r α hα) = ⊥ :=
    LinearMap.ker_eq_bot.mpr (hbij r).1
  have hproj_zero : secondRelProjCohom r α hα c = 0 := by
    have hmem : secondRelProjCohom r α hα c ∈ LinearMap.ker (horizPullbackCohom r α hα) := by
      rw [← range_secondRelProjCohom_eq_ker_horizPullbackCohom]
      exact ⟨c, rfl⟩
    rw [hker_bot] at hmem
    exact hmem
  cases r with
  | zero =>
    exact secondRelProjCohom_zero_injective α hα (hproj_zero.trans (map_zero _).symm)
  | succ r =>
    have hmem : c ∈ LinearMap.range (secondRelInlCohom r α hα) := by
      rw [range_secondRelInlCohom_eq_ker_secondRelProjCohom]
      exact hproj_zero
    obtain ⟨d, rfl⟩ := hmem
    obtain ⟨e, rfl⟩ := (hbij r).2 d
    exact secondRelInlCohom_horizPullbackCohom r α hα e

end SecondRelComplex

/-! ### 5. Functoriality along map reparametrizations -/

section Functoriality

universe u v w z

section ShiftedPullback

variable {U : Type u} {V : Type w} {W : Type z} {X : Type v}
variable [DiffeologicalSpace U] [DiffeologicalSpace V] [DiffeologicalSpace W]

/-- Shifted pullback `f* : horizShift r β →ₗ[ℝ] horizShift r α` along a smooth factorization
`β ∘ f = α`. -/
@[expose] def horizShiftPullbackComp :
    (r : ℕ) → {f : U → V} → {α : U → X} → {β : V → X} →
    DSmooth f → β ∘ f = α → horizShift r β →ₗ[ℝ] horizShift r α
  | 0, _, _, _, _, _ => 0
  | r + 1, _, _, _, hf, hfac => horizPullbackComp r hf hfac

/-- In degree `0`, `horizShiftPullbackComp` is `0`. -/
theorem horizShiftPullbackComp_zero {f : U → V} {α : U → X} {β : V → X}
    (hf : DSmooth f) (hfac : β ∘ f = α) (θ : horizShift 0 β) :
    horizShiftPullbackComp 0 hf hfac θ = 0 :=
  rfl

/-- In degree `r + 1`, `horizShiftPullbackComp` equals `horizPullbackComp`. -/
theorem horizShiftPullbackComp_succ (r : ℕ) {f : U → V} {α : U → X} {β : V → X}
    (hf : DSmooth f) (hfac : β ∘ f = α) (θ : horizForms r β) :
    horizShiftPullbackComp (r + 1) hf hfac θ = horizPullbackComp r hf hfac θ :=
  rfl

/-- `horizPullbackComp` commutes with `horizShiftExtDeriv`. -/
theorem horizPullbackComp_horizShiftExtDeriv (r : ℕ) {f : U → V} {α : U → X} {β : V → X}
    (hf : DSmooth f) (hfac : β ∘ f = α) (θ : horizShift r β) :
    horizPullbackComp r hf hfac (horizShiftExtDeriv r β θ) =
      horizShiftExtDeriv r α (horizShiftPullbackComp r hf hfac θ) := by
  cases r with
  | zero =>
    rw [horizShiftExtDeriv_zero, map_zero, horizShiftPullbackComp_zero, horizShiftExtDeriv_zero]
  | succ r =>
    exact horizPullbackComp_extDeriv r hf hfac θ

/-- Pulling back a horizontal pullback `β* ω` along `f` with `β ∘ f = α` yields `α* ω`. -/
theorem horizPullbackComp_horizPullback [DiffeologicalSpace X] (r : ℕ)
    {f : U → V} {α : U → X} {β : V → X} (hf : DSmooth f) (hβ : DSmooth β)
    (hα : DSmooth α) (hfac : β ∘ f = α) (ω : RealDifferentialForm r X) :
    horizPullbackComp r hf hfac (horizPullback r β hβ ω) = horizPullback r α hα ω := by
  apply Subtype.ext
  change DifferentialForm.pullback hf (DifferentialForm.pullback hβ ω) =
    DifferentialForm.pullback hα ω
  rw [← DifferentialForm.pullback_comp_apply hf hβ ω]
  subst hfac
  rfl

/-- Identity law for `horizShiftPullbackComp`. -/
theorem horizShiftPullbackComp_id (r : ℕ) (α : U → X) (θ : horizShift r α) :
    horizShiftPullbackComp r (dSmooth_id (X := U)) (rfl : α ∘ id = α) θ = θ := by
  cases r with
  | zero => exact horizShift_zero_eq α _ θ
  | succ r =>
    apply Subtype.ext
    exact DifferentialForm.pullback_id_apply θ.1

/-- Composition law for `horizShiftPullbackComp`. -/
theorem horizShiftPullbackComp_comp (r : ℕ)
    {f : U → V} {g : V → W} {α : U → X} {β : V → X} {γ : W → X}
    (hf : DSmooth f) (hg : DSmooth g)
    (hfac₁ : γ ∘ g = β) (hfac₂ : β ∘ f = α) (hfac : γ ∘ (g ∘ f) = α)
    (θ : horizShift r γ) :
    horizShiftPullbackComp r (hg.comp hf) hfac θ =
      horizShiftPullbackComp r hf hfac₂ (horizShiftPullbackComp r hg hfac₁ θ) := by
  cases r with
  | zero => rfl
  | succ r =>
    apply Subtype.ext
    exact DifferentialForm.pullback_comp_apply hf hg θ.1

end ShiftedPullback

variable {U : Type u} {V : Type w} {W : Type z} {X : Type v}
variable [DiffeologicalSpace U] [DiffeologicalSpace V] [DiffeologicalSpace W]
variable [DiffeologicalSpace X]

/-- Functorial cochain map `SecondRelForms r β →ₗ[ℝ] SecondRelForms r α` induced by a smooth
reparametrization `f : U → V` with `β ∘ f = α`, sending `(ω, θ) ↦ (ω, f* θ)`. -/
@[expose] def secondRelMapForms (r : ℕ) {f : U → V} {α : U → X} {β : V → X}
    (hf : DSmooth f) (hfac : β ∘ f = α) :
    SecondRelForms r β →ₗ[ℝ] SecondRelForms r α :=
  LinearMap.prodMap (LinearMap.id (R := ℝ) (M := RealDifferentialForm r X))
    (horizShiftPullbackComp r hf hfac)

/-- Evaluation formula for `secondRelMapForms`. -/
@[simp, grind =]
theorem secondRelMapForms_apply (r : ℕ) {f : U → V} {α : U → X} {β : V → X}
    (hf : DSmooth f) (hfac : β ∘ f = α) (x : SecondRelForms r β) :
    secondRelMapForms r hf hfac x = (x.1, horizShiftPullbackComp r hf hfac x.2) :=
  rfl

/-- `secondRelMapForms` is a morphism of cochain complexes. -/
theorem secondRelDiff_secondRelMapForms (r : ℕ) {f : U → V} {α : U → X} {β : V → X}
    (hf : DSmooth f) (hβ : DSmooth β) (hα : DSmooth α) (hfac : β ∘ f = α)
    (x : SecondRelForms r β) :
    secondRelDiff r α hα (secondRelMapForms r hf hfac x) =
      secondRelMapForms (r + 1) hf hfac (secondRelDiff r β hβ x) := by
  apply Prod.ext
  · rfl
  · change horizPullback r α hα x.1 -
        horizShiftExtDeriv r α (horizShiftPullbackComp r hf hfac x.2) =
      horizPullbackComp r hf hfac (horizPullback r β hβ x.1 - horizShiftExtDeriv r β x.2)
    rw [map_sub, horizPullbackComp_horizPullback r hf hβ hα hfac,
      horizPullbackComp_horizShiftExtDeriv r hf hfac]

/-- `secondRelMapForms` preserves closed second relative forms. -/
theorem secondRelMapForms_mem_closedForms {r : ℕ} {f : U → V} {α : U → X} {β : V → X}
    (hf : DSmooth f) (hβ : DSmooth β) (hα : DSmooth α) (hfac : β ∘ f = α)
    {x : SecondRelForms r β} (hx : x ∈ secondRelClosedForms r β hβ) :
    secondRelMapForms r hf hfac x ∈ secondRelClosedForms r α hα := by
  rw [mem_secondRelClosedForms_iff, secondRelDiff_secondRelMapForms r hf hβ hα hfac,
    mem_secondRelClosedForms_iff.mp hx, map_zero]

/-- `secondRelMapForms` preserves exact second relative forms. -/
theorem secondRelMapForms_mem_exactForms {r : ℕ} {f : U → V} {α : U → X} {β : V → X}
    (hf : DSmooth f) (hβ : DSmooth β) (hα : DSmooth α) (hfac : β ∘ f = α)
    {x : SecondRelForms r β} (hx : x ∈ secondRelExactForms r β hβ) :
    secondRelMapForms r hf hfac x ∈ secondRelExactForms r α hα := by
  cases r with
  | zero =>
    rw [mem_secondRelExactForms_zero_iff] at hx ⊢
    rw [hx, map_zero]
  | succ r =>
    rw [mem_secondRelExactForms_succ_iff] at hx ⊢
    obtain ⟨y, rfl⟩ := hx
    exact ⟨secondRelMapForms r hf hfac y,
      secondRelDiff_secondRelMapForms r hf hβ hα hfac y⟩

/-- Identity law for `secondRelMapForms`. -/
theorem secondRelMapForms_id (r : ℕ) (α : U → X) (x : SecondRelForms r α) :
    secondRelMapForms r (dSmooth_id (X := U)) (rfl : α ∘ id = α) x = x :=
  Prod.ext rfl (horizShiftPullbackComp_id r α x.2)

/-- Composition law for `secondRelMapForms`. -/
theorem secondRelMapForms_comp (r : ℕ)
    {f : U → V} {g : V → W} {α : U → X} {β : V → X} {γ : W → X}
    (hf : DSmooth f) (hg : DSmooth g)
    (hfac₁ : γ ∘ g = β) (hfac₂ : β ∘ f = α) (hfac : γ ∘ (g ∘ f) = α)
    (x : SecondRelForms r γ) :
    secondRelMapForms r (hg.comp hf) hfac x =
      secondRelMapForms r hf hfac₂ (secondRelMapForms r hg hfac₁ x) :=
  Prod.ext rfl (horizShiftPullbackComp_comp r hf hg hfac₁ hfac₂ hfac x.2)

/-- `secondRelMapForms` commutes with degree transport. -/
theorem secondRelMapForms_castDeg {r s : ℕ} (h : r = s) {f : U → V} {α : U → X} {β : V → X}
    (hf : DSmooth f) (hfac : β ∘ f = α) (x : SecondRelForms r β) :
    secondRelMapForms s hf hfac (secondRelCastDeg h β x) =
      secondRelCastDeg h α (secondRelMapForms r hf hfac x) := by
  subst h
  rfl

private theorem secondRelMapForms_eq_self_of_eq_id (r : ℕ) {f : U → U} {α : U → X}
    (hf : DSmooth f) (hfid : f = id) (hfac : α ∘ f = α) (x : SecondRelForms r α) :
    secondRelMapForms r hf hfac x = x := by
  subst hfid
  exact secondRelMapForms_id r α x

/-- Induced functorial map
`SecondRelCohomology r β hβ →ₗ[ℝ] SecondRelCohomology r α (hfac ▸ hβ.comp hf)` along a smooth
reparametrization `f : U → V` satisfying `β ∘ f = α`. -/
@[expose] def secondRelMapCohom (r : ℕ) {f : U → V} {α : U → X} {β : V → X}
    (hf : DSmooth f) (hβ : DSmooth β) (hfac : β ∘ f = α) :
    SecondRelCohomology r β hβ →ₗ[ℝ] SecondRelCohomology r α (hfac ▸ hβ.comp hf) :=
  Submodule.mapQ
    ((secondRelExactForms r β hβ).comap (secondRelClosedForms r β hβ).subtype)
    ((secondRelExactForms r α (hfac ▸ hβ.comp hf)).comap
      (secondRelClosedForms r α (hfac ▸ hβ.comp hf)).subtype)
    (LinearMap.codRestrict (secondRelClosedForms r α (hfac ▸ hβ.comp hf))
      ((secondRelMapForms r hf hfac).comp (secondRelClosedForms r β hβ).subtype)
      fun x ↦ secondRelMapForms_mem_closedForms hf hβ (hfac ▸ hβ.comp hf) hfac x.2)
    fun _ hx ↦ secondRelMapForms_mem_exactForms hf hβ (hfac ▸ hβ.comp hf) hfac hx

/-- Action of `secondRelMapCohom` on classes represented by closed forms. -/
@[simp, grind =]
theorem secondRelMapCohom_mk (r : ℕ) {f : U → V} {α : U → X} {β : V → X}
    (hf : DSmooth f) (hβ : DSmooth β) (hfac : β ∘ f = α)
    (x : secondRelClosedForms r β hβ) :
    secondRelMapCohom r hf hβ hfac (secondRelCohomMk r β hβ x) =
      secondRelCohomMk r α (hfac ▸ hβ.comp hf)
        ⟨secondRelMapForms r hf hfac x.1,
          secondRelMapForms_mem_closedForms hf hβ (hfac ▸ hβ.comp hf) hfac x.2⟩ :=
  rfl

/-- `secondRelMapCohom` commutes with the canonical projection `secondRelProjCohom`. -/
@[simp]
theorem secondRelProjCohom_secondRelMapCohom (r : ℕ) {f : U → V} {α : U → X} {β : V → X}
    (hf : DSmooth f) (hβ : DSmooth β) (hfac : β ∘ f = α)
    (c : SecondRelCohomology r β hβ) :
    secondRelProjCohom r α (hfac ▸ hβ.comp hf) (secondRelMapCohom r hf hβ hfac c) =
      secondRelProjCohom r β hβ c := by
  obtain ⟨x, rfl⟩ := secondRelCohomMk_surjective r β hβ c
  rfl

/-- Identity law for `secondRelMapCohom`. -/
theorem secondRelMapCohom_id (r : ℕ) (α : U → X) (hα : DSmooth α)
    (c : SecondRelCohomology r α hα) :
    secondRelMapCohom r (dSmooth_id (X := U)) hα (rfl : α ∘ id = α) c = c := by
  obtain ⟨x, rfl⟩ := secondRelCohomMk_surjective r α hα c
  rw [secondRelMapCohom_mk]
  congr 1
  exact Subtype.ext (secondRelMapForms_id r α x.1)

/-- Composition law for `secondRelMapCohom`. -/
theorem secondRelMapCohom_comp (r : ℕ)
    {f : U → V} {g : V → W} {α : U → X} {β : V → X} {γ : W → X}
    (hf : DSmooth f) (hg : DSmooth g) (hβ : DSmooth β) (hγ : DSmooth γ)
    (hfac₁ : γ ∘ g = β) (hfac₂ : β ∘ f = α) (hfac : γ ∘ (g ∘ f) = α)
    (c : SecondRelCohomology r γ hγ) :
    secondRelMapCohom r (hg.comp hf) hγ hfac c =
      secondRelMapCohom r hf hβ hfac₂ (secondRelMapCohom r hg hγ hfac₁ c) := by
  obtain ⟨x, rfl⟩ := secondRelCohomMk_surjective r γ hγ c
  rw [secondRelMapCohom_mk, secondRelMapCohom_mk, secondRelMapCohom_mk]
  congr 1
  exact Subtype.ext (secondRelMapForms_comp r hf hg hfac₁ hfac₂ hfac x.1)

/-- `secondRelMapCohom` commutes with degree transport `secondRelCohomCastDeg`. -/
theorem secondRelMapCohom_castDeg {r s : ℕ} (h : r = s) {f : U → V} {α : U → X} {β : V → X}
    (hf : DSmooth f) (hβ : DSmooth β) (hfac : β ∘ f = α)
    (c : SecondRelCohomology r β hβ) :
    secondRelMapCohom s hf hβ hfac (secondRelCohomCastDeg h β hβ c) =
      secondRelCohomCastDeg h α (hfac ▸ hβ.comp hf) (secondRelMapCohom r hf hβ hfac c) := by
  subst h
  rfl

/-- Diffeomorphism invariance of second relative De Rham cohomology over `X`: a diffeomorphism
`e : U ≃ᵈ V` with `β ∘ e = α` induces an `ℝ`-linear equivalence
`SecondRelCohomology r β hβ ≃ₗ[ℝ] SecondRelCohomology r α hα`. -/
def secondRelCohomEquivOfDiffeo (r : ℕ) (e : U ≃ᵈ V) {α : U → X} {β : V → X}
    (hβ : DSmooth β) (hα : DSmooth α) (he : β ∘ e = α) :
    SecondRelCohomology r β hβ ≃ₗ[ℝ] SecondRelCohomology r α hα :=
  have he_inv : α ∘ e.symm = β := funext fun v ↦ by
    change α (e.symm v) = β v
    rw [← he, Function.comp_apply, e.apply_symm_apply]
  LinearEquiv.ofLinearMap
    (secondRelMapCohom r e.dSmooth_toFun hβ he)
    (secondRelMapCohom r e.dSmooth_invFun hα he_inv)
    (LinearMap.ext fun c ↦ by
      have hcomp : e.invFun ∘ e.toFun = id := funext e.left_inv
      have hfac : α ∘ (e.invFun ∘ e.toFun) = α := by rw [hcomp]; rfl
      change secondRelMapCohom r e.dSmooth_toFun hβ he
        (secondRelMapCohom r e.dSmooth_invFun hα he_inv c) = c
      rw [← secondRelMapCohom_comp r e.dSmooth_toFun e.dSmooth_invFun hβ hα he_inv he hfac c]
      obtain ⟨x, rfl⟩ := secondRelCohomMk_surjective r α hα c
      rw [secondRelMapCohom_mk]
      exact congrArg (secondRelCohomMk r α hα)
        (Subtype.ext (secondRelMapForms_eq_self_of_eq_id r _ hcomp hfac x.1)))
    (LinearMap.ext fun c ↦ by
      have hcomp : e.toFun ∘ e.invFun = id := funext e.right_inv
      have hfac : β ∘ (e.toFun ∘ e.invFun) = β := by rw [hcomp]; rfl
      change secondRelMapCohom r e.dSmooth_invFun hα he_inv
        (secondRelMapCohom r e.dSmooth_toFun hβ he c) = c
      rw [← secondRelMapCohom_comp r e.dSmooth_invFun e.dSmooth_toFun hα hβ he he_inv hfac c]
      obtain ⟨x, rfl⟩ := secondRelCohomMk_surjective r β hβ c
      rw [secondRelMapCohom_mk]
      exact congrArg (secondRelCohomMk r β hβ)
        (Subtype.ext (secondRelMapForms_eq_self_of_eq_id r _ hcomp hfac x.1)))

/-- Forward map of `secondRelCohomEquivOfDiffeo` equals `secondRelMapCohom`. -/
@[simp, grind =]
theorem secondRelCohomEquivOfDiffeo_apply (r : ℕ) (e : U ≃ᵈ V) {α : U → X} {β : V → X}
    (hβ : DSmooth β) (hα : DSmooth α) (he : β ∘ e = α)
    (c : SecondRelCohomology r β hβ) :
    secondRelCohomEquivOfDiffeo r e hβ hα he c =
      secondRelMapCohom r e.dSmooth_toFun hβ he c := by
  rfl

/-- `secondRelCohomEquivOfDiffeo` commutes with `secondRelProjCohom`. -/
theorem secondRelProjCohom_secondRelCohomEquivOfDiffeo (r : ℕ) (e : U ≃ᵈ V) {α : U → X}
    {β : V → X} (hβ : DSmooth β) (hα : DSmooth α) (he : β ∘ e = α)
    (c : SecondRelCohomology r β hβ) :
    secondRelProjCohom r α hα (secondRelCohomEquivOfDiffeo r e hβ hα he c) =
      secondRelProjCohom r β hβ c :=
  secondRelProjCohom_secondRelMapCohom r e.dSmooth_toFun hβ he c

/-- `secondRelCohomEquivOfDiffeo` commutes with degree transport `secondRelCohomCastDeg`. -/
theorem secondRelCohomEquivOfDiffeo_castDeg {r s : ℕ} (h : r = s) (e : U ≃ᵈ V) {α : U → X}
    {β : V → X} (hβ : DSmooth β) (hα : DSmooth α) (he : β ∘ e = α)
    (c : SecondRelCohomology r β hβ) :
    secondRelCohomEquivOfDiffeo s e hβ hα he (secondRelCohomCastDeg h β hβ c) =
      secondRelCohomCastDeg h α hα (secondRelCohomEquivOfDiffeo r e hβ hα he c) := by
  subst h
  rfl

end Functoriality

/-! ### 6. Contracting homotopy and vanishing for subductions and generating families -/

section SubductionVanishing

universe u v

variable {U : Type u} {X : Type v} [DiffeologicalSpace U] [DiffeologicalSpace X]

/-- Explicit contracting homotopy
$h^{r+1} : \varOmega^{r+1}(X, \pi) \to_{\mathbb{R}} \varOmega^r(X, \pi)$ for a subduction
`π : U → X` (`main.tex:532-536`), defined by `h(ω, θ) = ((π*)⁻¹ θ, 0)`. -/
@[expose] def secondRelSubductionHomotopy (r : ℕ) {π : U → X} (hπ : IsSubduction π) :
    SecondRelForms (r + 1) π →ₗ[ℝ] SecondRelForms r π where
  toFun x := ((subductionHorizLinearEquiv r hπ).symm x.2, 0)
  map_add' x y := Prod.ext (map_add _ x.2 y.2) (add_zero (0 : horizShift r π)).symm
  map_smul' c x := Prod.ext (map_smul _ c x.2) (smul_zero c).symm

/-- Evaluation formula for `secondRelSubductionHomotopy`. -/
theorem secondRelSubductionHomotopy_apply (r : ℕ) {π : U → X} (hπ : IsSubduction π)
    (x : SecondRelForms (r + 1) π) :
    secondRelSubductionHomotopy r hπ x = ((subductionHorizLinearEquiv r hπ).symm x.2, 0) :=
  rfl

/-- Degree-`0` contracting homotopy identity $h \circ d = \mathrm{id}$ for a subduction
(`main.tex:535`). -/
theorem secondRelSubductionHomotopy_zero_comp_diff {π : U → X} (hπ : IsSubduction π)
    (x : SecondRelForms 0 π) :
    secondRelSubductionHomotopy 0 hπ (secondRelDiff 0 π hπ.dSmooth x) = x := by
  apply Prod.ext
  · change (subductionHorizLinearEquiv 0 hπ).symm
        (horizPullback 0 π hπ.dSmooth x.1 - horizShiftExtDeriv 0 π x.2) = x.1
    rw [horizShiftExtDeriv_zero, sub_zero]
    exact (subductionHorizLinearEquiv 0 hπ).symm_apply_apply x.1
  · exact horizShift_zero_eq π 0 x.2

/-- Contracting homotopy identity $d \circ h + h \circ d = \mathrm{id}$ in degree `r + 1`
for a subduction (`main.tex:535`). -/
theorem secondRelSubductionHomotopy_succ_homotopy (r : ℕ) {π : U → X} (hπ : IsSubduction π)
    (x : SecondRelForms (r + 1) π) :
    secondRelDiff r π hπ.dSmooth (secondRelSubductionHomotopy r hπ x) +
      secondRelSubductionHomotopy (r + 1) hπ (secondRelDiff (r + 1) π hπ.dSmooth x) = x := by
  apply Prod.ext
  · change DifferentialForm.extDeriv ((subductionHorizLinearEquiv r hπ).symm x.2) +
        (subductionHorizLinearEquiv (r + 1) hπ).symm.toLinearMap
          (horizPullback (r + 1) π hπ.dSmooth x.1 - horizExtDeriv r π x.2) = x.1
    rw [map_sub, LinearEquiv.coe_toLinearMap, ← subductionHorizLinearEquiv_apply (r + 1) hπ,
      LinearEquiv.symm_apply_apply, subductionHorizLinearEquiv_symm_extDeriv r hπ x.2,
      add_sub_cancel]
  · change (horizPullback r π hπ.dSmooth ((subductionHorizLinearEquiv r hπ).symm x.2) -
        horizShiftExtDeriv r π 0) + 0 = x.2
    rw [map_zero, sub_zero, add_zero, ← subductionHorizLinearEquiv_apply r hπ,
      LinearEquiv.apply_symm_apply]

/-- **Subduction vanishing for second relative cohomology (`main.tex:527-537`)**: if
`π : U → X` is a subduction, then $\mathcal{H}^r(X, \pi) = 0$ in every degree `r`. -/
theorem subsingleton_secondRelCohomology_of_isSubduction (r : ℕ) {π : U → X}
    (hπ : IsSubduction π) :
    Subsingleton (SecondRelCohomology r π hπ.dSmooth) := by
  suffices hzero : ∀ c : SecondRelCohomology r π hπ.dSmooth, c = 0 from
    subsingleton_iff.mpr fun a b ↦ (hzero a).trans (hzero b).symm
  intro c
  obtain ⟨x, rfl⟩ := secondRelCohomMk_surjective r π hπ.dSmooth c
  rw [secondRelCohomMk_eq_zero_iff]
  have hx : secondRelDiff r π hπ.dSmooth x.1 = 0 := x.2
  cases r with
  | zero =>
    rw [mem_secondRelExactForms_zero_iff]
    have h0 := secondRelSubductionHomotopy_zero_comp_diff hπ x.1
    rw [hx, map_zero] at h0
    exact h0.symm
  | succ r =>
    rw [mem_secondRelExactForms_succ_iff]
    refine ⟨secondRelSubductionHomotopy r hπ x.1, ?_⟩
    have hr := secondRelSubductionHomotopy_succ_homotopy r hπ x.1
    rw [hx, map_zero, add_zero] at hr
    exact hr

/-- **Combined subduction vanishing (`main.tex:527`)**: if `π : U → X` is a subduction, then both
the first and second relative De Rham cohomology spaces vanish:
$H^r(X, \pi) = 0 = \mathcal{H}^r(X, \pi)$. -/
theorem subsingleton_firstAndSecondRelCohomology_of_isSubduction (r : ℕ) {π : U → X}
    (hπ : IsSubduction π) :
    Subsingleton (FirstRelCohomology r π hπ.dSmooth) ∧
      Subsingleton (SecondRelCohomology r π hπ.dSmooth) :=
  ⟨subsingleton_firstRelCohomology_of_isSubduction hπ,
    subsingleton_secondRelCohomology_of_isSubduction r hπ⟩

/-- **Corollary `GENER-NEW` (multi-join form, `main.tex:516-523`)**: if `α : ι → OpenPlot X` is a
generating family of the diffeology of `X`, then
`SecondRelCohomology r (multiJoinMap _) _ = 0`. -/
theorem subsingleton_secondRelCohomology_of_isGeneratingFamily {ι : Type*}
    (α : ι → OpenPlot X) (hgen : IsGeneratingFamily α) (r : ℕ) :
    Subsingleton (SecondRelCohomology r (multiJoinMap (fun i ↦ (α i).toFun))
      (dSmooth_multiJoinMap fun i ↦ (α i).dSmooth_toFun)) :=
  subsingleton_secondRelCohomology_of_isSubduction r
    (isSubduction_multiJoinMap_of_isGeneratingFamily α hgen)

/-- **Corollary `GENER-NEW` (iterated binary join form, `main.tex:516-523`)**: if
`α : Fin (n + 1) → OpenPlot X` is a finite generating family of `X`, then
$\mathcal{H}^r(X, \alpha_0 * \cdots * \alpha_n) = 0$. -/
theorem subsingleton_secondRelCohomology_iterJoin_of_isGeneratingFamily {n : ℕ}
    (α : Fin (n + 1) → OpenPlot X) (hgen : IsGeneratingFamily α) (r : ℕ) :
    Subsingleton (SecondRelCohomology r (iterJoinMap (fun i ↦ (α i).toFun))
      (dSmooth_iterJoinMap fun i ↦ (α i).dSmooth_toFun)) :=
  subsingleton_secondRelCohomology_of_isSubduction r
    (isSubduction_iterJoinMap_of_isGeneratingFamily α hgen)

end SubductionVanishing

end Papers.arxiv_2306_06478
