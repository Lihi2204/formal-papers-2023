module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tatjana Petek, Valery G. Romanovski,
   "Computation of Normal Forms for Systems with Many Parameters", arXiv:2305.01739,
   https://arxiv.org/abs/2305.01739. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_01739.GeneralizedVectorField
public import Papers.arxiv_2305_01739.NormalFormAlgorithm

/-!
# Generalized Parametric Systems and Homological Operators

This module formalizes parametric differential systems inside `GeneralizedVectorField Ltilde F`,
the generalized level normal form predicate `IsGVFLevelNormalFormUpTo`, its equivalence with
`IsLevelNormalFormUpTo` under `toParamFieldEquiv`, and the generalized homological operators
`gvfHomolStepGen` (`\hat\eta_s`) and `gvfHomolStepRes` (`\hat\zeta_s`) in `𝒜`.

## Main declarations

- `Papers.arxiv_2305_01739.gvfParamSystem`,
  `Papers.arxiv_2305_01739.gvfParamSystem_mem_admissible`,
  `Papers.arxiv_2305_01739.toParamFieldEquiv_gvfParamSystem`: parametric differential system
  `\lambda + \sum_q e_{\mathrm{eqIdx}(q)} a_q` inside `𝒜` and its `𝔗`-correspondence with
  `paramSystemVectorField`.
- `Papers.arxiv_2305_01739.IsGVFLevelNormalFormUpTo`,
  `Papers.arxiv_2305_01739.isGVFLevelNormalFormUpTo_iff_toParamFieldEquiv`: level normal form
  predicate in `𝒜` and equivalence with `IsLevelNormalFormUpTo` on `admissibleGVFSubalgebra`.
- `Papers.arxiv_2305_01739.coeffVec_lie_monomial_zero`,
  `Papers.arxiv_2305_01739.gvfHomolStepGen`, `Papers.arxiv_2305_01739.gvfHomolStepRes`,
  `Papers.arxiv_2305_01739.lie_monomial_zero_gvfHomolStepGen`,
  `Papers.arxiv_2305_01739.lie_monomial_zero_gvfHomolStepRes`: generalized homological operators
  `\hat\eta_s` and `\hat\zeta_s` in `𝒜`, their `toParamFieldEquiv` correspondence, and direct
  homological identities.

## Source correspondence

- `main.tex` (`arXiv:2305.01739v2`, Section 4):
  - Generalized parametric systems and `\eqref{als}`: `gvfParamSystem`,
    `toParamFieldEquiv_gvfParamSystem`.
  - Generalized level normal form (`IsGVFLevelNormalFormUpTo`) and `\eqref{ez}`:
    `gvfHomolStepGen`, `gvfHomolStepRes`, `toParamFieldEquiv_gvfHomolStepGen`,
    `toParamFieldEquiv_gvfHomolStepRes`, `lie_monomial_zero_gvfHomolStepGen`,
    `lie_monomial_zero_gvfHomolStepRes`.

## Formalization Notes

None beyond `GeneralizedVectorField` (`gvfParamSystem` always maps into `M`, while general elements
of `𝒜` require `IsAdmissibleGVF` when `Ltilde` has `-1` entries).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2305_01739

open PaperLib

/-! ### 1. Generalized parametric systems and level projections -/

section GVFParamSystem

variable {F : Type*} [CommRing F] {ℓ n : ℕ}

/-- A field in `gvfLevelSubmodule Ltilde t` has zero projection at every level `s ≠ t`. -/
theorem gvfLevelProj_eq_zero_of_mem_gvfLevelSubmodule_ne
    {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ} (s t : ℕ) (hst : s ≠ t)
    {θ : GeneralizedVectorField Ltilde F} (hθ : θ ∈ gvfLevelSubmodule (F := F) Ltilde t) :
    gvfLevelProj Ltilde s θ = 0 := by
  rw [← gvfLevelProj_eq_self_of_mem hθ, gvfLevelProj_gvfLevelProj, ite_eq_right hst]

/-- The parametric differential system `\lambda + \sum_q e_{\mathrm{eqIdx}(q)} a_q` inside
`GeneralizedVectorField Ltilde F`. -/
def gvfParamSystem (eqIdx : Fin ℓ → Fin n) (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ)
    (lam : Fin n → F) : GeneralizedVectorField Ltilde F :=
  monomial 0 lam + ∑ q : Fin ℓ, monomial (Finsupp.single q 1) (Pi.single (eqIdx q) (1 : F))

/-- Definitional unfolding of `gvfParamSystem`. -/
theorem gvfParamSystem_def (eqIdx : Fin ℓ → Fin n) (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ)
    (lam : Fin n → F) :
    gvfParamSystem (F := F) eqIdx Ltilde lam =
      monomial 0 lam +
        ∑ q : Fin ℓ, monomial (Finsupp.single q 1) (Pi.single (eqIdx q) (1 : F)) := rfl

@[simp] theorem gvfLevelProj_zero_gvfParamSystem (eqIdx : Fin ℓ → Fin n)
    (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (lam : Fin n → F) :
    gvfLevelProj Ltilde 0 (gvfParamSystem (F := F) eqIdx Ltilde lam) = monomial 0 lam := by
  rw [gvfParamSystem_def, map_add, map_sum,
    gvfLevelProj_eq_self_of_mem (monomial_mem_gvfLevelSubmodule (by simp) _),
    Finset.sum_eq_zero (fun q _ ↦ gvfLevelProj_eq_zero_of_mem_gvfLevelSubmodule_ne 0 1
      (by decide) (monomial_mem_gvfLevelSubmodule (by simp) _)), add_zero]

@[simp] theorem gvfLevelProj_one_gvfParamSystem (eqIdx : Fin ℓ → Fin n)
    (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (lam : Fin n → F) :
    gvfLevelProj Ltilde 1 (gvfParamSystem (F := F) eqIdx Ltilde lam) =
      ∑ q : Fin ℓ, monomial (Finsupp.single q 1) (Pi.single (eqIdx q) (1 : F)) := by
  rw [gvfParamSystem_def, map_add, map_sum,
    gvfLevelProj_eq_zero_of_mem_gvfLevelSubmodule_ne 1 0 (by decide)
      (monomial_mem_gvfLevelSubmodule (by simp) _), zero_add]
  exact Finset.sum_congr rfl fun q _ ↦
    gvfLevelProj_eq_self_of_mem (monomial_mem_gvfLevelSubmodule (by simp) _)

theorem gvfLevelProj_gvfParamSystem_of_two_le (eqIdx : Fin ℓ → Fin n)
    (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (lam : Fin n → F) {s : ℕ} (hs : 2 ≤ s) :
    gvfLevelProj Ltilde s (gvfParamSystem (F := F) eqIdx Ltilde lam) = 0 := by
  rw [gvfParamSystem_def, map_add, map_sum,
    gvfLevelProj_eq_zero_of_mem_gvfLevelSubmodule_ne s 0 (by omega)
      (monomial_mem_gvfLevelSubmodule (by simp) _), zero_add]
  exact Finset.sum_eq_zero fun q _ ↦ gvfLevelProj_eq_zero_of_mem_gvfLevelSubmodule_ne s 1
    (by omega) (monomial_mem_gvfLevelSubmodule (by simp) _)

/-- Under `IsParamExponents eqIdx Ltilde`, `gvfParamSystem eqIdx Ltilde lam` lies in
`admissibleGVFSubalgebra Ltilde`. -/
theorem gvfParamSystem_mem_admissible (eqIdx : Fin ℓ → Fin n)
    (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (hL : IsParamExponents eqIdx Ltilde) (lam : Fin n → F) :
    gvfParamSystem (F := F) eqIdx Ltilde lam ∈ admissibleGVFSubalgebra (F := F) Ltilde := by
  rw [gvfParamSystem_def]
  refine (admissibleGVFSubalgebra (F := F) Ltilde).add_mem ?_ ?_
  · exact isAdmissibleGVF_monomial
      ((paramExpMap_zero Ltilde).symm ▸ zero_mem_admissibleTargetSet Ltilde)
      fun i hi _ _ ↦ by simp at hi
  · refine Submodule.sum_mem (admissibleGVFSubalgebra (F := F) Ltilde).toSubmodule fun q _ ↦ ?_
    exact isAdmissibleGVF_monomial (paramExpMap_single_mem_admissibleTargetSet hL q)
      fun i hi j hji ↦ by
        rw [paramExpMap_single] at hi
        exact Pi.single_eq_of_ne (fun h ↦ hji (h.trans (hL.eq_eqIdx_of_eq_neg_one hi).symm)) 1

private lemma toParamField_sum {ι : Type*} (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (s : Finset ι)
    (f : ι → GeneralizedVectorField Ltilde F) :
    toParamField Ltilde (∑ i ∈ s, f i) = ∑ i ∈ s, toParamField Ltilde (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [toParamField_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, toParamField_add, ih]

/-- Under `toParamFieldEquiv`, `gvfParamSystem` corresponds to `paramSystemVectorField`. -/
theorem toParamFieldEquiv_gvfParamSystem (eqIdx : Fin ℓ → Fin n)
    (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (hL : IsParamExponents eqIdx Ltilde) (lam : Fin n → F) :
    toParamFieldEquiv (F := F) Ltilde
        ⟨gvfParamSystem eqIdx Ltilde lam, gvfParamSystem_mem_admissible eqIdx Ltilde hL lam⟩ =
      paramSystemVectorField eqIdx Ltilde hL lam := by
  apply Subtype.ext
  rw [coe_toParamFieldEquiv]
  change toParamField Ltilde (gvfParamSystem eqIdx Ltilde lam) =
    (paramSystemVectorField eqIdx Ltilde hL lam).1
  rw [gvfParamSystem_def, toParamField_add, toParamField_sum, paramSystemVectorField_def]
  have h0 : toParamField Ltilde (monomial (Ltilde := Ltilde) 0 lam) =
      Dynamics.FormalVectorField.diagLinear (R := MvPowerSeries (Fin ℓ) F)
        (MvPowerSeries.C ∘ lam) := by
    have hm := toParamFieldEquiv_monomial (F := F) (Ltilde := Ltilde) (μ := 0) (θ := lam)
      ((paramExpMap_zero Ltilde).symm ▸ zero_mem_admissibleTargetSet Ltilde)
      fun i hi _ _ ↦ by simp at hi
    rw [coe_toParamFieldEquiv] at hm
    exact hm.trans (diagLinear_eq_paramTerm Ltilde lam).symm
  have hq : ∀ q : Fin ℓ,
      toParamField Ltilde (monomial (Ltilde := Ltilde) (Finsupp.single q 1)
        (Pi.single (eqIdx q) (1 : F))) =
      paramTerm Ltilde (Finsupp.single q 1) (Pi.single (eqIdx q) (1 : F)) := fun q ↦ by
    have hm := toParamFieldEquiv_monomial (F := F) (Ltilde := Ltilde)
      (μ := Finsupp.single q 1) (θ := Pi.single (eqIdx q) (1 : F))
      (paramExpMap_single_mem_admissibleTargetSet hL q) fun i hi j hji ↦ by
        rw [paramExpMap_single] at hi
        exact Pi.single_eq_of_ne (fun h ↦ hji (h.trans (hL.eq_eqIdx_of_eq_neg_one hi).symm)) 1
    rwa [coe_toParamFieldEquiv] at hm
  rw [h0]; congr 1; exact Finset.sum_congr rfl fun q _ ↦ hq q

end GVFParamSystem

/-! ### 2. Generalized level normal form and homological operators -/

section GVFNormalForm

variable {F : Type*} [CommRing F] {ℓ n : ℕ}

/-- A generalized formal vector field `α ∈ 𝒜` is in normal form up to level `s` if all
nonresonant parameter coefficients `coeffVec α μ` with `1 ≤ μ.degree ≤ s` vanish. -/
def IsGVFLevelNormalFormUpTo (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (lam : Fin n → F) (s : ℕ)
    (α : GeneralizedVectorField Ltilde F) : Prop :=
  ∀ μ : Fin ℓ →₀ ℕ, 1 ≤ μ.degree → μ.degree ≤ s → ¬ IsParamResonant Ltilde lam μ →
    coeffVec α μ = 0

/-- Definitional unfolding of `IsGVFLevelNormalFormUpTo`. -/
theorem isGVFLevelNormalFormUpTo_def (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (lam : Fin n → F)
    (s : ℕ) (α : GeneralizedVectorField Ltilde F) :
    IsGVFLevelNormalFormUpTo Ltilde lam s α ↔
      ∀ μ : Fin ℓ →₀ ℕ, 1 ≤ μ.degree → μ.degree ≤ s → ¬ IsParamResonant Ltilde lam μ →
        coeffVec α μ = 0 := Iff.rfl

/-- Characterization of `IsGVFLevelNormalFormUpTo`. -/
theorem isGVFLevelNormalFormUpTo_iff (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (lam : Fin n → F)
    (s : ℕ) (α : GeneralizedVectorField Ltilde F) :
    IsGVFLevelNormalFormUpTo Ltilde lam s α ↔
      ∀ μ : Fin ℓ →₀ ℕ, 1 ≤ μ.degree → μ.degree ≤ s → ¬ IsParamResonant Ltilde lam μ →
        coeffVec α μ = 0 := Iff.rfl

@[simp] theorem isGVFLevelNormalFormUpTo_zero (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ)
    (lam : Fin n → F) (α : GeneralizedVectorField Ltilde F) :
    IsGVFLevelNormalFormUpTo Ltilde lam 0 α := fun _ h1 h0 _ ↦ absurd (h1.trans h0) (by decide)

theorem isGVFLevelNormalFormUpTo_mono {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ} {lam : Fin n → F}
    {s t : ℕ} (hst : s ≤ t) {α : GeneralizedVectorField Ltilde F}
    (hα : IsGVFLevelNormalFormUpTo Ltilde lam t α) :
    IsGVFLevelNormalFormUpTo Ltilde lam s α :=
  fun μ h1 hμs hnr ↦ hα μ h1 (hμs.trans hst) hnr

/-- Equivalence between `IsGVFLevelNormalFormUpTo` on `admissibleGVFSubalgebra` and
`IsLevelNormalFormUpTo` under `toParamFieldEquiv`. -/
theorem isGVFLevelNormalFormUpTo_iff_toParamFieldEquiv (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ)
    (lam : Fin n → F) (s : ℕ) (α : admissibleGVFSubalgebra (F := F) Ltilde) :
    IsGVFLevelNormalFormUpTo Ltilde lam s α.1 ↔
      IsLevelNormalFormUpTo Ltilde lam s (toParamFieldEquiv (F := F) Ltilde α) := by
  rw [isGVFLevelNormalFormUpTo_def, isLevelNormalFormUpTo_def]
  simp only [paramVecCoeff_toParamFieldEquiv]

/-- Bracket with the constant generalized vector field `monomial 0 lam` scales each `κ`-coefficient
by `⟨L(κ), λ⟩`. -/
theorem coeffVec_lie_monomial_zero (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (lam : Fin n → F)
    (θ : GeneralizedVectorField Ltilde F) (κ : Fin ℓ →₀ ℕ) :
    coeffVec ⁅(monomial 0 lam : GeneralizedVectorField Ltilde F), θ⁆ κ =
      (∑ j : Fin n, (paramExpMap Ltilde κ j : F) * lam j) • coeffVec θ κ := by
  classical
  rw [coeffVec_lie, Finset.sum_eq_single (0, κ)]
  · rw [coeffVec_monomial_same, bracketCoeffVec_def, paramExpMap_zero]
    simp
  · rintro ⟨a, b⟩ hab hne
    by_cases ha : a = 0
    · subst ha
      have hbk : b = κ := by simpa using Finset.mem_antidiagonal.mp hab
      exact False.elim (hne (Prod.ext rfl hbk))
    · rw [coeffVec_monomial_of_ne ha, bracketCoeffVec_zero_left]
  · intro hn; exact absurd (Finset.mem_antidiagonal.mpr (zero_add κ)) hn

end GVFNormalForm

section GVFHomologicalOperators

variable {K : Type*} [Field K] {ℓ n : ℕ}

/-- The generalized homological generator `\hat\eta_s` solving
`[\lambda, \hat\eta_s] = \hat\alpha_s - \hat\zeta_s` in `𝒜`. -/
def gvfHomolStepGen (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (lam : Fin n → K) (s : ℕ)
    (α : GeneralizedVectorField Ltilde K) : GeneralizedVectorField Ltilde K :=
  ⟨fun j μ ↦ @ite K (μ.degree = s ∧ ¬ IsParamResonant Ltilde lam μ) (Classical.propDecidable _)
    ((∑ i : Fin n, (paramExpMap Ltilde μ i : K) * lam i)⁻¹ * coeffVec α μ j) 0⟩

/-- The generalized resonant part `\hat\zeta_s` at parameter level `s` in `𝒜`. -/
def gvfHomolStepRes (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (lam : Fin n → K) (s : ℕ)
    (α : GeneralizedVectorField Ltilde K) : GeneralizedVectorField Ltilde K :=
  ⟨fun j μ ↦ @ite K (μ.degree = s ∧ IsParamResonant Ltilde lam μ) (Classical.propDecidable _)
    (coeffVec α μ j) 0⟩

@[simp] theorem coeffVec_gvfHomolStepGen (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (lam : Fin n → K)
    (s : ℕ) (α : GeneralizedVectorField Ltilde K) (μ : Fin ℓ →₀ ℕ) :
    coeffVec (gvfHomolStepGen Ltilde lam s α) μ =
      @ite (Fin n → K) (μ.degree = s ∧ ¬ IsParamResonant Ltilde lam μ)
        (Classical.propDecidable _)
        ((∑ i : Fin n, (paramExpMap Ltilde μ i : K) * lam i)⁻¹ • coeffVec α μ) 0 := by
  ext j
  change @ite K (μ.degree = s ∧ ¬ IsParamResonant Ltilde lam μ) (Classical.propDecidable _)
      ((∑ i : Fin n, (paramExpMap Ltilde μ i : K) * lam i)⁻¹ * coeffVec α μ j) 0 = _
  by_cases hc : μ.degree = s ∧ ¬ IsParamResonant Ltilde lam μ
  · rw [ite_eq_left hc, ite_eq_left hc]; rfl
  · rw [ite_eq_right hc, ite_eq_right hc, Pi.zero_apply]

@[simp] theorem coeffVec_gvfHomolStepRes (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (lam : Fin n → K)
    (s : ℕ) (α : GeneralizedVectorField Ltilde K) (μ : Fin ℓ →₀ ℕ) :
    coeffVec (gvfHomolStepRes Ltilde lam s α) μ =
      @ite (Fin n → K) (μ.degree = s ∧ IsParamResonant Ltilde lam μ)
        (Classical.propDecidable _) (coeffVec α μ) 0 := by
  ext j
  change @ite K (μ.degree = s ∧ IsParamResonant Ltilde lam μ) (Classical.propDecidable _)
      (coeffVec α μ j) 0 = _
  by_cases hc : μ.degree = s ∧ IsParamResonant Ltilde lam μ
  · rw [ite_eq_left hc, ite_eq_left hc]
  · rw [ite_eq_right hc, ite_eq_right hc, Pi.zero_apply]

theorem gvfHomolStepGen_mem_gvfLevelSubmodule (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (lam : Fin n → K)
    (s : ℕ) (α : GeneralizedVectorField Ltilde K) :
    gvfHomolStepGen Ltilde lam s α ∈ gvfLevelSubmodule Ltilde s := fun μ hμ ↦ by
  rw [coeffVec_gvfHomolStepGen, ite_eq_right fun h ↦ hμ h.1]

theorem gvfHomolStepRes_mem_gvfLevelSubmodule (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (lam : Fin n → K)
    (s : ℕ) (α : GeneralizedVectorField Ltilde K) :
    gvfHomolStepRes Ltilde lam s α ∈ gvfLevelSubmodule Ltilde s := fun μ hμ ↦ by
  rw [coeffVec_gvfHomolStepRes, ite_eq_right fun h ↦ hμ h.1]

theorem IsAdmissibleGVF.gvfHomolStepGen {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ} (lam : Fin n → K)
    (s : ℕ) {α : GeneralizedVectorField Ltilde K} (hα : IsAdmissibleGVF Ltilde α) :
    IsAdmissibleGVF Ltilde (gvfHomolStepGen Ltilde lam s α) := fun μ hμ ↦ by
  rw [coeffVec_gvfHomolStepGen] at hμ
  by_cases hc : μ.degree = s ∧ ¬ IsParamResonant Ltilde lam μ
  · rw [ite_eq_left hc] at hμ
    have hαμ : coeffVec α μ ≠ 0 := fun h0 ↦ hμ (by rw [h0, smul_zero])
    have hspec := hα μ hαμ
    refine ⟨hspec.1, fun i hi j hji ↦ ?_⟩
    rw [coeffVec_gvfHomolStepGen, ite_eq_left hc, Pi.smul_apply, hspec.2 i hi j hji, smul_zero]
  · rw [ite_eq_right hc] at hμ; exact (hμ rfl).elim

theorem IsAdmissibleGVF.gvfHomolStepRes {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ} (lam : Fin n → K)
    (s : ℕ) {α : GeneralizedVectorField Ltilde K} (hα : IsAdmissibleGVF Ltilde α) :
    IsAdmissibleGVF Ltilde (gvfHomolStepRes Ltilde lam s α) := fun μ hμ ↦ by
  rw [coeffVec_gvfHomolStepRes] at hμ
  by_cases hc : μ.degree = s ∧ IsParamResonant Ltilde lam μ
  · rw [ite_eq_left hc] at hμ
    have hspec := hα μ hμ
    refine ⟨hspec.1, fun i hi j hji ↦ ?_⟩
    rw [coeffVec_gvfHomolStepRes, ite_eq_left hc, hspec.2 i hi j hji]
  · rw [ite_eq_right hc] at hμ; exact (hμ rfl).elim

/-- Correspondence between `gvfHomolStepGen` and `homolStepGen` under `toParamFieldEquiv`. -/
theorem toParamFieldEquiv_gvfHomolStepGen (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (lam : Fin n → K)
    (s : ℕ) (α : admissibleGVFSubalgebra (F := K) Ltilde) :
    toParamFieldEquiv (F := K) Ltilde
        ⟨gvfHomolStepGen Ltilde lam s α.1, α.2.gvfHomolStepGen lam s⟩ =
      homolStepGen Ltilde lam s (toParamFieldEquiv (F := K) Ltilde α) := by
  apply Subtype.ext
  refine ext_paramVecCoeff (toParamFieldEquiv (F := K) Ltilde _).2 (homolStepGen _ _ _ _).2
    (funext fun μ ↦ ?_)
  rw [paramVecCoeff_toParamFieldEquiv, coeffVec_gvfHomolStepGen, paramVecCoeff_homolStepGen,
    paramVecCoeff_toParamFieldEquiv]

/-- Correspondence between `gvfHomolStepRes` and `homolStepRes` under `toParamFieldEquiv`. -/
theorem toParamFieldEquiv_gvfHomolStepRes (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (lam : Fin n → K)
    (s : ℕ) (α : admissibleGVFSubalgebra (F := K) Ltilde) :
    toParamFieldEquiv (F := K) Ltilde
        ⟨gvfHomolStepRes Ltilde lam s α.1, α.2.gvfHomolStepRes lam s⟩ =
      homolStepRes Ltilde lam s (toParamFieldEquiv (F := K) Ltilde α) := by
  apply Subtype.ext
  refine ext_paramVecCoeff (toParamFieldEquiv (F := K) Ltilde _).2 (homolStepRes _ _ _ _).2
    (funext fun μ ↦ ?_)
  rw [paramVecCoeff_toParamFieldEquiv, coeffVec_gvfHomolStepRes, paramVecCoeff_homolStepRes,
    paramVecCoeff_toParamFieldEquiv]

/-- Direct homological identity in `𝒜`:
`[λ, gvfHomolStepGen Ltilde lam s α] = gvfLevelProj Ltilde s α - gvfHomolStepRes Ltilde lam s α`.
-/
theorem lie_monomial_zero_gvfHomolStepGen (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (lam : Fin n → K)
    (s : ℕ) (α : GeneralizedVectorField Ltilde K) :
    ⁅(monomial 0 lam : GeneralizedVectorField Ltilde K), gvfHomolStepGen Ltilde lam s α⁆ =
      gvfLevelProj Ltilde s α - gvfHomolStepRes Ltilde lam s α := by
  refine ext_coeffVec fun μ ↦ ?_
  rw [coeffVec_lie_monomial_zero, coeffVec_gvfHomolStepGen, coeffVec_sub,
    coeffVec_gvfLevelProj, coeffVec_gvfHomolStepRes]
  by_cases hdeg : μ.degree = s <;> by_cases hres : IsParamResonant Ltilde lam μ
  · rw [ite_eq_right (fun h ↦ h.2 hres), ite_eq_left hdeg, ite_eq_left ⟨hdeg, hres⟩,
      smul_zero, sub_self]
  · rw [ite_eq_left ⟨hdeg, hres⟩, ite_eq_left hdeg, ite_eq_right (fun h ↦ hres h.2), sub_zero,
      smul_smul, mul_inv_cancel₀ hres, one_smul]
  · rw [ite_eq_right (fun h ↦ hdeg h.1), ite_eq_right hdeg, ite_eq_right (fun h ↦ hdeg h.1),
      smul_zero, sub_zero]
  · rw [ite_eq_right (fun h ↦ hdeg h.1), ite_eq_right hdeg, ite_eq_right (fun h ↦ hdeg h.1),
      smul_zero, sub_zero]

/-- `gvfHomolStepRes Ltilde lam s α` commutes with `monomial 0 lam`. -/
@[simp] theorem lie_monomial_zero_gvfHomolStepRes (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ)
    (lam : Fin n → K) (s : ℕ) (α : GeneralizedVectorField Ltilde K) :
    ⁅(monomial 0 lam : GeneralizedVectorField Ltilde K), gvfHomolStepRes Ltilde lam s α⁆ = 0 := by
  refine ext_coeffVec fun μ ↦ ?_
  rw [coeffVec_lie_monomial_zero, coeffVec_gvfHomolStepRes, coeffVec_zero]
  by_cases hc : μ.degree = s ∧ IsParamResonant Ltilde lam μ
  · rw [ite_eq_left hc, (isParamResonant_def Ltilde lam μ).mp hc.2, zero_smul]
  · rw [ite_eq_right hc, smul_zero]

end GVFHomologicalOperators

section AdmissibleHelpers

variable {F : Type*} [CommRing F] {ℓ n : ℕ}

theorem IsAdmissibleGVF.iterate_ad {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ}
    {b f : GeneralizedVectorField Ltilde F} (hb : IsAdmissibleGVF Ltilde b)
    (hf : IsAdmissibleGVF Ltilde f) (i : ℕ) :
    IsAdmissibleGVF Ltilde (((LieAlgebra.ad F (GeneralizedVectorField Ltilde F) b)^[i]) f) := by
  induction i with
  | zero => simpa using hf
  | succ i ih => rw [Function.iterate_succ_apply', LieAlgebra.ad_apply]; exact hb.lie ih

end AdmissibleHelpers

end Papers.arxiv_2305_01739
