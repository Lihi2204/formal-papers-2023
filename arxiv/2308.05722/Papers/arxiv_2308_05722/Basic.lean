module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Liehr, "Arithmetic progressions and
   holomorphic phase retrieval", arXiv:2308.05722 (v2), https://arxiv.org/abs/2308.05722 (DOI:
   https://doi.org/10.1112/blms.13134). Original paper copyright (c) 2023-2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Gabor.GaussianWindow
public import PaperLib.Analysis.SeipSamplingInterpolation.BeurlingDensity.UniformlyDiscrete

import Mathlib.NumberTheory.Real.Irrational

/-!
# Core Definitions, Arithmetic Progressions, and Lattice Lemma (`arxiv-2308.05722`)

Foundational definitions and structural lemmas for Lukas Liehr's paper
*Arithmetic progressions and holomorphic phase retrieval*:

1. Global phase equivalence (`Gabor.PhaseEquiv`, `Gabor.LpPhaseEquiv`) bridged to unit-modulus
   scalars, phase retrieval uniqueness sets (`IsPhaseRetrievalSet`), subset
   monotonicity/antitonicity, and invariance under injective linear maps and surjective domain
   maps.
2. Exponential systems `expSystem` ($\mathcal{E}(\Xi)$) and linear independence of distinct
   complex exponentials `linearIndependent_exp_mul` via Dedekind's lemma.
3. Arithmetic progressions `IsInArithProg` ($a\mathbb{Z} + b$, permitting $a = 0$), invariance under
   negation, translation, and nonzero scaling, cardinality bounds, positive-step normalization, and
   the rational-ratio characterization for triples.
4. Perturbed arithmetic progressions `perturbedArithProg` (`eq:perturbation`), proof of
   non-containment in any arithmetic progression, and `Metric.IsUniformlyDiscrete` helpers in `ℝ`,
   products, `EuclideanSpace ℝ (Fin 2)`, and `ℂ` (including scaling and rotation invariance).
5. Modulo-$y$ fractional part `fracMod` ($\{x\}_y \in [0, |y|)$) and the lattice inclusion lemma
   `lemma_lattice`.

## Main declarations

- Phase retrieval & invariance (`Papers.arxiv_2308_05722`): `phaseEquiv_iff_exists_unit`,
  `lpPhaseEquiv_iff_exists_unit`, `phaseEquiv_linearMap_iff`,
  `lpPhaseEquiv_iff_phaseEquiv_linearMap`, `lpPhaseEquiv_linearMap_iff`,
  `phaseEquiv_comp_of_surjective`, `IsPhaseRetrievalSet`, `isPhaseRetrievalSet_def`,
  `isPhaseRetrievalSet_iff`, `IsPhaseRetrievalSet.anti`, `IsPhaseRetrievalSet.mono`,
  `isPhaseRetrievalSet_comp_injective`, `isPhaseRetrievalSet_comp_surjective`,
  `isPhaseRetrievalSet_comp_equiv`, `isPhaseRetrievalSet_image_linearMap_iff`,
  and positive/negative witnesses.
- Exponential systems (`Papers.arxiv_2308_05722`): `expSystem`, `expSystem_def`,
  `mem_expSystem_iff`,
  `expSystem_mono`, `linearIndependent_exp_mul`, `linearIndepOn_expSystem`, and witnesses.
- Arithmetic progressions (`Papers.arxiv_2308_05722`): `IsInArithProg`, `isInArithProg_def`,
  `isInArithProg_iff`, `IsInArithProg.mono`, `isInArithProg_empty`, `isInArithProg_singleton`,
  `isInArithProg_pair`, `isInArithProg_neg_iff`, `isInArithProg_vadd_iff`, `IsInArithProg.smul`,
  `isInArithProg_smul_iff`, `exists_three_distinct_of_not_isInArithProg`,
  `three_le_encard_of_not_isInArithProg`, `three_le_ncard_of_not_isInArithProg`,
  `isInArithProg_iff_exists_pos`, `isInArithProg_exists_pos_of_mem_zero`,
  `isInArithProg_triple_iff_exists_rat`, and positive/negative witnesses.
- Perturbed arithmetic progressions & uniform discreteness (`Papers.arxiv_2308_05722`):
  `perturbedArithProg`, `perturbedArithProg_def`, `mem_perturbedArithProg_iff`,
  `not_isInArithProg_perturbedArithProg`, `isUniformlyDiscrete_insert`,
  `isUniformlyDiscrete_union_finite`, `isUniformlyDiscrete_perturbedArithProg`,
  `isUniformlyDiscrete_prod`, `isUniformlyDiscrete_euclideanFin2_prod`,
  `isUniformlyDiscrete_complex_re_im`, `isUniformlyDiscrete_complex_of_prod`,
  `isUniformlyDiscrete_image_of_isometry`, `isUniformlyDiscrete_smul_iff`,
  `isUniformlyDiscrete_mul_left_iff`, `isUniformlyDiscrete_rotate_iff`,
  `isUniformlyDiscrete_add_left_iff`, and concrete perturbation witnesses.
- Modulo-$y$ fractional part & lattice lemma (`Papers.arxiv_2308_05722`): `fracMod`, `fracMod_def`,
  `fracMod_zero_right`, `fracMod_one_right`, `fracMod_eq_mul_fract`,
  `fracMod_eq_mul_fracMod_one`, `fracMod_nonneg`, `fracMod_lt_abs`, `exists_int_fracMod_eq`,
  `fracMod_eq_iff`, `fracMod_add_int_mul`, `lemma_lattice_pos`, `lemma_lattice`,
  and positive/negative/sharpness witnesses.

## Source correspondence

From `main.tex`:
- Section 1.1 (`main.tex:84-91`): `phaseEquiv_iff_exists_unit`, `IsPhaseRetrievalSet`.
- Section 1.1 (`main.tex:106, 318`): `expSystem`, `linearIndependent_exp_mul`,
  `linearIndepOn_expSystem`.
- Section 1.1 (`main.tex:106`, `main.tex:294`): `IsInArithProg`, `isInArithProg_iff_exists_pos`,
  `isInArithProg_exists_pos_of_mem_zero`.
- Equation `\eqref{eq:perturbation}` (`main.tex:112-116, 140-143, 158`): `perturbedArithProg`,
  `not_isInArithProg_perturbedArithProg`, `isUniformlyDiscrete_perturbedArithProg`,
  `isUniformlyDiscrete_prod`, `isUniformlyDiscrete_euclideanFin2_prod`,
  `isUniformlyDiscrete_complex_of_prod`, `isUniformlyDiscrete_mul_left_iff`,
  `isUniformlyDiscrete_rotate_iff`.
- Theorem `\ref{thm:wright}` (`main.tex:194-198, 501`): `isInArithProg_triple_iff_exists_rat`.
- Section 2 (`main.tex:205-208`): `fracMod` and basic API.
- Lemma `\ref{lma:lattice}` (`main.tex:215-221`): `lemma_lattice` (generalized by omitting the
  redundant hypotheses `D ≠ {0}` and `d' ∈ D`).
- Remark (`main.tex:393-395`): `IsPhaseRetrievalSet.anti`.
- Section 3 (`main.tex:459`): `phaseEquiv_linearMap_iff`,
  `lpPhaseEquiv_iff_phaseEquiv_linearMap`, `lpPhaseEquiv_linearMap_iff`,
  `isPhaseRetrievalSet_comp_injective`.
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped Pointwise

namespace Papers.arxiv_2308_05722

/-! ### 1. Global phase equivalence, uniqueness sets, and invariance -/

/-- Global phase equivalence `Gabor.PhaseEquiv F H` holds if and only if `F` is a unit-modulus
complex scalar multiple of `H`. -/
theorem phaseEquiv_iff_exists_unit {α : Type*} {F H : α → ℂ} :
    Gabor.PhaseEquiv F H ↔ ∃ τ : ℂ, ‖τ‖ = 1 ∧ ∀ z, F z = τ * H z := by
  rw [Gabor.phaseEquiv_iff]
  constructor
  · rintro ⟨θ, hθ⟩
    refine ⟨Complex.exp (Complex.I * (θ : ℂ)), ?_, hθ⟩
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  · rintro ⟨τ, hτ, h⟩
    have hpe := Gabor.phaseEquiv_of_const_mul_unit_norm hτ h
    exact (Gabor.phaseEquiv_iff).mp hpe

/-- Global `Lp` phase equivalence `Gabor.LpPhaseEquiv f h` holds if and only if `f = τ • h` for
some complex scalar `τ` with `‖τ‖ = 1`. -/
theorem lpPhaseEquiv_iff_exists_unit {α : Type*} [MeasurableSpace α]
    {μ : MeasureTheory.Measure α} {p : ENNReal} {f h : MeasureTheory.Lp ℂ p μ} :
    Gabor.LpPhaseEquiv f h ↔ ∃ τ : ℂ, ‖τ‖ = 1 ∧ f = τ • h := by
  rw [Gabor.lpPhaseEquiv_iff]
  constructor
  · rintro ⟨θ, hθ⟩
    refine ⟨Complex.exp (Complex.I * (θ : ℂ)), ?_, hθ⟩
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  · rintro ⟨τ, hτ, h⟩
    have hpe := Gabor.lpPhaseEquiv_of_const_smul_unit_norm hτ h
    exact (Gabor.lpPhaseEquiv_iff).mp hpe

/-- Invariance of `Gabor.PhaseEquiv` under composition with an injective `ℂ`-linear operator. -/
theorem phaseEquiv_linearMap_iff {α β : Type*}
    {Q : (α → ℂ) →ₗ[ℂ] (β → ℂ)} (hQ : Function.Injective Q) {F H : α → ℂ} :
    Gabor.PhaseEquiv (Q F) (Q H) ↔ Gabor.PhaseEquiv F H := by
  rw [Gabor.phaseEquiv_iff, Gabor.phaseEquiv_iff]
  constructor
  · rintro ⟨θ, hθ⟩
    refine ⟨θ, fun x ↦ ?_⟩
    have hfun : Q F = Q (Complex.exp (Complex.I * (θ : ℂ)) • H) := by
      rw [map_smul]
      ext y
      exact hθ y
    exact congrFun (hQ hfun) x
  · rintro ⟨θ, hθ⟩
    refine ⟨θ, fun y ↦ ?_⟩
    have hfun : F = Complex.exp (Complex.I * (θ : ℂ)) • H := funext hθ
    rw [hfun, map_smul]
    rfl

/-- Equivalence between `Gabor.LpPhaseEquiv` and `Gabor.PhaseEquiv` after applying an injective
`ℂ`-linear operator into a complex function space. -/
theorem lpPhaseEquiv_iff_phaseEquiv_linearMap {α β : Type*} [MeasurableSpace α]
    {μ : MeasureTheory.Measure α} {p : ENNReal}
    {Q : MeasureTheory.Lp ℂ p μ →ₗ[ℂ] (β → ℂ)} (hQ : Function.Injective Q)
    {f h : MeasureTheory.Lp ℂ p μ} :
    Gabor.LpPhaseEquiv f h ↔ Gabor.PhaseEquiv (Q f) (Q h) := by
  rw [Gabor.lpPhaseEquiv_iff, Gabor.phaseEquiv_iff]
  constructor
  · rintro ⟨θ, rfl⟩
    refine ⟨θ, fun y ↦ ?_⟩
    rw [map_smul]
    rfl
  · rintro ⟨θ, hθ⟩
    refine ⟨θ, hQ ?_⟩
    rw [map_smul]
    ext y
    exact hθ y

/-- Invariance of `Gabor.LpPhaseEquiv` under an injective `ℂ`-linear map between `Lp` spaces. -/
theorem lpPhaseEquiv_linearMap_iff {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : MeasureTheory.Measure α} {ν : MeasureTheory.Measure β} {p q : ENNReal}
    {Q : MeasureTheory.Lp ℂ p μ →ₗ[ℂ] MeasureTheory.Lp ℂ q ν} (hQ : Function.Injective Q)
    {f h : MeasureTheory.Lp ℂ p μ} :
    Gabor.LpPhaseEquiv (Q f) (Q h) ↔ Gabor.LpPhaseEquiv f h := by
  rw [Gabor.lpPhaseEquiv_iff, Gabor.lpPhaseEquiv_iff]
  constructor
  · rintro ⟨θ, hθ⟩
    exact ⟨θ, hQ (by rw [map_smul]; exact hθ)⟩
  · rintro ⟨θ, rfl⟩
    exact ⟨θ, map_smul Q _ h⟩

/-- Invariance of `Gabor.PhaseEquiv` under precomposition with a surjective map. -/
theorem phaseEquiv_comp_of_surjective {α β : Type*} {g : β → α}
    (hg : Function.Surjective g) {F H : α → ℂ} :
    Gabor.PhaseEquiv (F ∘ g) (H ∘ g) ↔ Gabor.PhaseEquiv F H := by
  rw [Gabor.phaseEquiv_iff, Gabor.phaseEquiv_iff]
  constructor
  · rintro ⟨θ, hθ⟩
    refine ⟨θ, fun x ↦ ?_⟩
    obtain ⟨y, rfl⟩ := hg x
    exact hθ y
  · rintro ⟨θ, hθ⟩
    exact ⟨θ, fun y ↦ hθ (g y)⟩

/-- A subset `U ⊆ α` is a uniqueness set for the phase retrieval problem in `ℱ ⊆ (α → ℂ)` if
every pair `F, H ∈ ℱ` with equal pointwise moduli on `U` is globally phase-equivalent. -/
def IsPhaseRetrievalSet {α : Type*} (ℱ : Set (α → ℂ)) (U : Set α) : Prop :=
  ∀ F ∈ ℱ, ∀ H ∈ ℱ, (∀ z ∈ U, ‖F z‖ = ‖H z‖) → Gabor.PhaseEquiv F H

/-- Definitional equation for `IsPhaseRetrievalSet`. -/
theorem isPhaseRetrievalSet_def {α : Type*} (ℱ : Set (α → ℂ)) (U : Set α) :
    IsPhaseRetrievalSet ℱ U =
      (∀ F ∈ ℱ, ∀ H ∈ ℱ, (∀ z ∈ U, ‖F z‖ = ‖H z‖) → Gabor.PhaseEquiv F H) := by
  rfl

/-- Pointwise characterization of `IsPhaseRetrievalSet`. -/
@[simp, grind =]
theorem isPhaseRetrievalSet_iff {α : Type*} {ℱ : Set (α → ℂ)} {U : Set α} :
    IsPhaseRetrievalSet ℱ U ↔
      ∀ F ∈ ℱ, ∀ H ∈ ℱ, (∀ z ∈ U, ‖F z‖ = ‖H z‖) → Gabor.PhaseEquiv F H :=
  Iff.rfl

/-- Antitonicity in the function family: a uniqueness set for `ℱ` remains a uniqueness set for any
subfamily `ℱ' ⊆ ℱ`. -/
theorem IsPhaseRetrievalSet.anti {α : Type*} {ℱ ℱ' : Set (α → ℂ)} {U : Set α}
    (h : IsPhaseRetrievalSet ℱ U) (hsub : ℱ' ⊆ ℱ) : IsPhaseRetrievalSet ℱ' U :=
  fun _ hF _ hH hnorm ↦ h _ (hsub hF) _ (hsub hH) hnorm

/-- Monotonicity in the sampling set: a uniqueness set `U` remains a uniqueness set on any
superset `V ⊇ U`. -/
theorem IsPhaseRetrievalSet.mono {α : Type*} {ℱ : Set (α → ℂ)} {U V : Set α}
    (h : IsPhaseRetrievalSet ℱ U) (hsub : U ⊆ V) : IsPhaseRetrievalSet ℱ V :=
  fun F hF H hH hnorm ↦ h F hF H hH fun z hz ↦ hnorm z (hsub hz)

/-- Invariance of phase-retrieval uniqueness under composition with an injective `ℂ`-linear
operator `Q : (α → ℂ) →ₗ[ℂ] (β → ℂ)`. -/
theorem isPhaseRetrievalSet_comp_injective {α β : Type*}
    {Q : (α → ℂ) →ₗ[ℂ] (β → ℂ)} (hQ : Function.Injective Q)
    (ℱ : Set (α → ℂ)) (U : Set β) :
    IsPhaseRetrievalSet (Q '' ℱ) U ↔
      ∀ F ∈ ℱ, ∀ H ∈ ℱ, (∀ w ∈ U, ‖Q F w‖ = ‖Q H w‖) → Gabor.PhaseEquiv F H := by
  rw [isPhaseRetrievalSet_iff]
  constructor
  · intro h F hF H hH hnorm
    exact (phaseEquiv_linearMap_iff hQ).mp (h (Q F) ⟨F, hF, rfl⟩ (Q H) ⟨H, hH, rfl⟩ hnorm)
  · rintro h _ ⟨F, hF, rfl⟩ _ ⟨H, hH, rfl⟩ hnorm
    exact (phaseEquiv_linearMap_iff hQ).mpr (h F hF H hH hnorm)

/-- Transport of `IsPhaseRetrievalSet` across an injective `ℂ`-linear operator when modulus
equality on `V` corresponds to modulus equality on `U`. -/
theorem isPhaseRetrievalSet_image_linearMap_iff {α β : Type*}
    {Q : (α → ℂ) →ₗ[ℂ] (β → ℂ)} (hQ : Function.Injective Q)
    {ℱ : Set (α → ℂ)} {U : Set α} {V : Set β}
    (hnorm : ∀ F ∈ ℱ, ∀ H ∈ ℱ,
      (∀ w ∈ V, ‖Q F w‖ = ‖Q H w‖) ↔ (∀ z ∈ U, ‖F z‖ = ‖H z‖)) :
    IsPhaseRetrievalSet (Q '' ℱ) V ↔ IsPhaseRetrievalSet ℱ U := by
  rw [isPhaseRetrievalSet_comp_injective hQ, isPhaseRetrievalSet_iff]
  refine ⟨fun h F hF H hH hz ↦ h F hF H hH ((hnorm F hF H hH).mpr hz), ?_⟩
  exact fun h F hF H hH hw ↦ h F hF H hH ((hnorm F hF H hH).mp hw)

/-- Invariance of `IsPhaseRetrievalSet` under precomposition with a surjective domain map. -/
theorem isPhaseRetrievalSet_comp_surjective {α β : Type*} {g : β → α}
    (hg : Function.Surjective g) (ℱ : Set (α → ℂ)) (U : Set β) :
    IsPhaseRetrievalSet ((fun F : α → ℂ ↦ F ∘ g) '' ℱ) U ↔ IsPhaseRetrievalSet ℱ (g '' U) := by
  rw [isPhaseRetrievalSet_iff, isPhaseRetrievalSet_iff]
  constructor
  · intro h F hF H hH hnorm
    refine (phaseEquiv_comp_of_surjective hg).mp
      (h (F ∘ g) ⟨F, hF, rfl⟩ (H ∘ g) ⟨H, hH, rfl⟩ fun w hw ↦ ?_)
    exact hnorm (g w) ⟨w, hw, rfl⟩
  · rintro h _ ⟨F, hF, rfl⟩ _ ⟨H, hH, rfl⟩ hnorm
    refine (phaseEquiv_comp_of_surjective hg).mpr (h F hF H hH ?_)
    rintro _ ⟨w, hw, rfl⟩
    exact hnorm w hw

/-- Invariance of `IsPhaseRetrievalSet` under precomposition with a domain equivalence. -/
theorem isPhaseRetrievalSet_comp_equiv {α β : Type*} (e : β ≃ α) (ℱ : Set (α → ℂ))
    (U : Set β) :
    IsPhaseRetrievalSet ((fun F : α → ℂ ↦ F ∘ e) '' ℱ) U ↔ IsPhaseRetrievalSet ℱ (e '' U) :=
  isPhaseRetrievalSet_comp_surjective e.surjective ℱ U

/-- Positive witness for `IsPhaseRetrievalSet`: `{0}` is a uniqueness set for the family of all
constant functions `ℂ → ℂ`. -/
theorem isPhaseRetrievalSet_const_singleton_zero :
    IsPhaseRetrievalSet (Set.range (Function.const ℂ : ℂ → ℂ → ℂ)) {(0 : ℂ)} := by
  rintro _ ⟨c₁, rfl⟩ _ ⟨c₂, rfl⟩ hnorm
  have h0 : ‖c₁‖ = ‖c₂‖ := hnorm 0 rfl
  by_cases hc₂ : c₂ = 0
  · subst hc₂
    have hc₁ : c₁ = 0 := norm_eq_zero.mp (by simpa using h0)
    subst hc₁
    exact Gabor.phaseEquiv_refl _
  · refine phaseEquiv_iff_exists_unit.mpr ⟨c₁ / c₂, ?_, fun z ↦ ?_⟩
    · rw [norm_div, h0, div_self (norm_ne_zero_iff.mpr hc₂)]
    · simp [div_mul_cancel₀ _ hc₂]

/-- Negative witness for `IsPhaseRetrievalSet`: `{0}` is not a uniqueness set for
`{z ↦ 1, z ↦ 1 + z}` on `ℂ`. -/
theorem not_isPhaseRetrievalSet_one_add_id :
    ¬ IsPhaseRetrievalSet ({fun _ : ℂ ↦ (1 : ℂ), fun z : ℂ ↦ 1 + z} : Set (ℂ → ℂ)) {(0 : ℂ)} := by
  intro h
  have hpe := (isPhaseRetrievalSet_iff.mp h) (fun _ ↦ (1 : ℂ)) (Or.inl rfl)
    (fun z ↦ 1 + z) (Or.inr rfl) (fun z hz ↦ by simp [mem_singleton_iff.mp hz])
  obtain ⟨τ, hτ, hEq⟩ := phaseEquiv_iff_exists_unit.mp hpe
  have h1 := congrArg (fun w : ℂ ↦ ‖w‖) (hEq 1)
  simp only [norm_mul, hτ, one_mul, norm_one] at h1
  norm_num at h1

/-! ### 2. Exponential systems and linear independence -/

/-- The exponential system `ℰ(Ξ) = {z ↦ exp (ξ * z) | ξ ∈ Ξ}` with complex frequencies in `Ξ`. -/
def expSystem (Ξ : Set ℂ) : Set (ℂ → ℂ) :=
  {F : ℂ → ℂ | ∃ ξ ∈ Ξ, F = fun z : ℂ ↦ Complex.exp (ξ * z)}

/-- Definitional equation for `expSystem`. -/
theorem expSystem_def (Ξ : Set ℂ) :
    expSystem Ξ = {F : ℂ → ℂ | ∃ ξ ∈ Ξ, F = fun z : ℂ ↦ Complex.exp (ξ * z)} := by
  rfl

/-- Membership characterization for `expSystem`. -/
@[simp, grind =]
theorem mem_expSystem_iff {Ξ : Set ℂ} {F : ℂ → ℂ} :
    F ∈ expSystem Ξ ↔ ∃ ξ ∈ Ξ, F = fun z : ℂ ↦ Complex.exp (ξ * z) :=
  Iff.rfl

/-- Monotonicity of `expSystem` with respect to frequency-set inclusion. -/
theorem expSystem_mono {Ξ₁ Ξ₂ : Set ℂ} (h : Ξ₁ ⊆ Ξ₂) : expSystem Ξ₁ ⊆ expSystem Ξ₂ :=
  fun _ ⟨ξ, hξ, hF⟩ ↦ ⟨ξ, h hξ, hF⟩

/-- Positive witness for `expSystem`: `Complex.exp` belongs to `expSystem ({(0 : ℂ)}ᶜ)`. -/
theorem exp_mem_expSystem_compl_zero : Complex.exp ∈ expSystem ({(0 : ℂ)}ᶜ) :=
  ⟨1, by simp, funext fun z ↦ by simp⟩

/-- Negative witness for `expSystem`: the zero function is not in `expSystem Set.univ`. -/
theorem zero_notMem_expSystem : (0 : ℂ → ℂ) ∉ expSystem Set.univ := by
  rintro ⟨ξ, -, h⟩
  exact Complex.exp_ne_zero (ξ * 0) (congrFun h 0).symm

/-- Distinct complex exponential functions `z ↦ exp (ξ * z)` (`ξ : ℂ`) are linearly independent
over `ℂ`. -/
theorem linearIndependent_exp_mul :
    LinearIndependent ℂ (fun ξ : ℂ ↦ fun z : ℂ ↦ Complex.exp (ξ * z)) := by
  let χ : ℂ → (Multiplicative ℂ →* ℂ) := fun ξ ↦
    { toFun := fun z ↦ Complex.exp (ξ * Multiplicative.toAdd z)
      map_one' := by simp
      map_mul' := fun x y ↦ by simp [toAdd_mul, mul_add, Complex.exp_add] }
  have hχ_inj : Function.Injective χ := by
    intro ξ₁ ξ₂ h
    by_contra hne
    have hdiff : ξ₁ - ξ₂ ≠ 0 := sub_ne_zero.mpr hne
    have heval := DFunLike.congr_fun h (Multiplicative.ofAdd (ξ₁ - ξ₂)⁻¹)
    simp only [χ, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd] at heval
    have hexp1 : Complex.exp (1 : ℂ) = 1 := by
      calc Complex.exp (1 : ℂ) = Complex.exp ((ξ₁ - ξ₂) * (ξ₁ - ξ₂)⁻¹) := by
            rw [mul_inv_cancel₀ hdiff]
        _ = Complex.exp (ξ₁ * (ξ₁ - ξ₂)⁻¹ - ξ₂ * (ξ₁ - ξ₂)⁻¹) := by ring_nf
        _ = Complex.exp (ξ₁ * (ξ₁ - ξ₂)⁻¹) / Complex.exp (ξ₂ * (ξ₁ - ξ₂)⁻¹) :=
            Complex.exp_sub _ _
        _ = 1 := by rw [heval, div_self (Complex.exp_ne_zero _)]
    have hre : Real.exp 1 = 1 := by
      apply Complex.ofReal_inj.mp
      simpa [Complex.ofReal_exp] using hexp1
    exact (Real.one_lt_exp_iff.mpr zero_lt_one).ne' hre
  have hli : LinearIndependent ℂ (fun ξ : ℂ ↦ (χ ξ : Multiplicative ℂ → ℂ)) :=
    (linearIndependent_monoidHom (Multiplicative ℂ) ℂ).comp χ hχ_inj
  let evalHom : (Multiplicative ℂ → ℂ) →ₗ[ℂ] (ℂ → ℂ) :=
    { toFun := fun f z ↦ f (Multiplicative.ofAdd z)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hker : LinearMap.ker evalHom = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro f hf
    ext w
    have := congrFun hf (Multiplicative.toAdd w)
    simpa [evalHom] using this
  exact hli.map' evalHom hker

/-- The set `expSystem Ξ` is linearly independent over `ℂ` for any `Ξ ⊆ ℂ`. -/
theorem linearIndepOn_expSystem (Ξ : Set ℂ) : LinearIndepOn ℂ id (expSystem Ξ) := by
  have heq : (fun ξ : ℂ ↦ fun z : ℂ ↦ Complex.exp (ξ * z)) '' Ξ = expSystem Ξ := by
    ext F
    simp only [mem_image, mem_expSystem_iff]
    exact ⟨fun ⟨ξ, hξ, hF⟩ ↦ ⟨ξ, hξ, hF.symm⟩, fun ⟨ξ, hξ, hF⟩ ↦ ⟨ξ, hξ, hF.symm⟩⟩
  rw [← heq]
  exact (linearIndependent_exp_mul.linearIndepOn Ξ).id_image

/-! ### 3. Arithmetic progressions -/

/-- A subset `Λ ⊆ ℝ` is contained in an arithmetic progression if `Λ ⊆ aℤ + b` for some
`a, b : ℝ` (explicitly allowing the degenerate step `a = 0`). -/
def IsInArithProg (Λ : Set ℝ) : Prop :=
  ∃ a b : ℝ, ∀ x ∈ Λ, ∃ n : ℤ, x = a * n + b

/-- Definitional equation for `IsInArithProg`. -/
theorem isInArithProg_def (Λ : Set ℝ) :
    IsInArithProg Λ = (∃ a b : ℝ, ∀ x ∈ Λ, ∃ n : ℤ, x = a * n + b) := by
  rfl

/-- Characterization of `IsInArithProg`. -/
@[simp, grind =]
theorem isInArithProg_iff {Λ : Set ℝ} :
    IsInArithProg Λ ↔ ∃ a b : ℝ, ∀ x ∈ Λ, ∃ n : ℤ, x = a * n + b :=
  Iff.rfl

/-- Any subset of a set contained in an arithmetic progression is contained in an arithmetic
progression. -/
theorem IsInArithProg.mono {Λ₁ Λ₂ : Set ℝ} (h : IsInArithProg Λ₂) (hsub : Λ₁ ⊆ Λ₂) :
    IsInArithProg Λ₁ :=
  let ⟨a, b, hab⟩ := h
  ⟨a, b, fun x hx ↦ hab x (hsub hx)⟩

/-- The empty set is contained in an arithmetic progression. -/
theorem isInArithProg_empty : IsInArithProg ∅ :=
  ⟨1, 0, fun _ hx ↦ False.elim hx⟩

/-- Every singleton subset of `ℝ` is contained in an arithmetic progression. -/
theorem isInArithProg_singleton (x : ℝ) : IsInArithProg {x} :=
  ⟨0, x, fun _ hy ↦ ⟨0, by simp [mem_singleton_iff.mp hy]⟩⟩

/-- Every two-element subset of `ℝ` is contained in an arithmetic progression. -/
theorem isInArithProg_pair (x y : ℝ) : IsInArithProg {x, y} := by
  refine ⟨y - x, x, fun z hz ↦ ?_⟩
  rcases hz with rfl | rfl
  · exact ⟨0, by ring⟩
  · exact ⟨1, by ring⟩

/-- Containment in an arithmetic progression is invariant under negation `-Λ`. -/
theorem isInArithProg_neg_iff (Λ : Set ℝ) : IsInArithProg (-Λ) ↔ IsInArithProg Λ := by
  rw [isInArithProg_iff, isInArithProg_iff]
  constructor
  · rintro ⟨a, b, hab⟩
    refine ⟨-a, -b, fun x hx ↦ ?_⟩
    obtain ⟨n, hn⟩ := hab (-x) (mem_neg.mpr (by simpa using hx))
    exact ⟨n, by linarith⟩
  · rintro ⟨a, b, hab⟩
    refine ⟨-a, -b, fun x hx ↦ ?_⟩
    obtain ⟨n, hn⟩ := hab (-x) (mem_neg.mp hx)
    exact ⟨n, by linarith⟩

/-- Containment in an arithmetic progression is invariant under translation `b +ᵥ Λ`. -/
theorem isInArithProg_vadd_iff (b : ℝ) (Λ : Set ℝ) :
    IsInArithProg (b +ᵥ Λ) ↔ IsInArithProg Λ := by
  rw [isInArithProg_iff, isInArithProg_iff]
  constructor
  · rintro ⟨a, c, hac⟩
    refine ⟨a, c - b, fun x hx ↦ ?_⟩
    obtain ⟨n, hn⟩ := hac (b + x) ⟨x, hx, rfl⟩
    exact ⟨n, by linarith⟩
  · rintro ⟨a, c, hac⟩
    refine ⟨a, c + b, fun y hy ↦ ?_⟩
    simp only [mem_vadd_set, vadd_eq_add] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    obtain ⟨n, hn⟩ := hac x hx
    exact ⟨n, by linarith⟩

/-- Scaling preserves containment in an arithmetic progression. -/
theorem IsInArithProg.smul {Λ : Set ℝ} (c : ℝ) (h : IsInArithProg Λ) :
    IsInArithProg (c • Λ) := by
  obtain ⟨a, b, hab⟩ := h
  refine ⟨c * a, c * b, fun y hy ↦ ?_⟩
  simp only [mem_smul_set, smul_eq_mul] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  obtain ⟨n, hn⟩ := hab x hx
  exact ⟨n, by rw [hn]; ring⟩

/-- Nonzero scaling preserves and reflects containment in an arithmetic progression. -/
theorem isInArithProg_smul_iff {c : ℝ} (hc : c ≠ 0) (Λ : Set ℝ) :
    IsInArithProg (c • Λ) ↔ IsInArithProg Λ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.smul c⟩
  have hinv := h.smul c⁻¹
  have heq : c⁻¹ • (c • Λ) = Λ := by
    ext x
    simp only [mem_smul_set, smul_eq_mul, exists_exists_and_eq_and]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ by rwa [← hyx, inv_mul_cancel_left₀ hc],
      fun hx ↦ ⟨x, hx, inv_mul_cancel_left₀ hc x⟩⟩
  rwa [heq] at hinv

/-- Every set not contained in an arithmetic progression contains at least three distinct points. -/
theorem exists_three_distinct_of_not_isInArithProg {Λ : Set ℝ} (h : ¬ IsInArithProg Λ) :
    ∃ x ∈ Λ, ∃ y ∈ Λ, ∃ z ∈ Λ, x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  by_cases h0 : Λ = ∅
  · subst h0; exact False.elim (h isInArithProg_empty)
  obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.mpr h0
  have hy_ex : ∃ y ∈ Λ, y ≠ x := by
    by_contra hno
    push Not at hno
    exact h ((isInArithProg_singleton x).mono fun u hu ↦ mem_singleton_iff.mpr (hno u hu))
  obtain ⟨y, hy, hyx⟩ := hy_ex
  have hz_ex : ∃ z ∈ Λ, z ≠ x ∧ z ≠ y := by
    by_contra hno
    push Not at hno
    refine h ((isInArithProg_pair x y).mono fun u hu ↦ ?_)
    by_cases hux : u = x
    · exact Or.inl hux
    · exact Or.inr (hno u hu hux)
  obtain ⟨z, hz, hzx, hzy⟩ := hz_ex
  exact ⟨x, hx, y, hy, z, hz, hyx.symm, hzx.symm, hzy.symm⟩

/-- Every set not contained in an arithmetic progression has extended cardinality at least `3`. -/
theorem three_le_encard_of_not_isInArithProg {Λ : Set ℝ} (h : ¬ IsInArithProg Λ) :
    (3 : ℕ∞) ≤ Λ.encard := by
  obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := exists_three_distinct_of_not_isInArithProg h
  have hsub : ({x, y, z} : Set ℝ) ⊆ Λ := by
    intro u hu
    rcases hu with rfl | rfl | rfl <;> assumption
  have hcard : ({x, y, z} : Set ℝ).encard = 3 := by
    rw [encard_insert_of_notMem (by simp [hxy, hxz]), encard_pair hyz]
    norm_num
  exact hcard ▸ encard_le_encard hsub

/-- Every finite set not contained in an arithmetic progression has cardinality at least `3`. -/
theorem three_le_ncard_of_not_isInArithProg {Λ : Set ℝ} (hfin : Λ.Finite)
    (h : ¬ IsInArithProg Λ) : 3 ≤ Λ.ncard := by
  have he := three_le_encard_of_not_isInArithProg h
  rw [← hfin.cast_ncard_eq] at he
  exact_mod_cast he

/-- Any arithmetic progression containment `IsInArithProg Λ` can be realized with a strictly
positive step `a > 0`. -/
theorem isInArithProg_iff_exists_pos {Λ : Set ℝ} :
    IsInArithProg Λ ↔ ∃ a > 0, ∃ b : ℝ, ∀ x ∈ Λ, ∃ n : ℤ, x = a * n + b := by
  refine ⟨?_, fun ⟨a, _, b, hab⟩ ↦ ⟨a, b, hab⟩⟩
  rintro ⟨a, b, hab⟩
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · refine ⟨-a, neg_pos.mpr ha, b, fun x hx ↦ ?_⟩
    obtain ⟨n, hn⟩ := hab x hx
    exact ⟨-n, by push_cast; linarith⟩
  · refine ⟨1, zero_lt_one, b, fun x hx ↦ ?_⟩
    obtain ⟨_, hn⟩ := hab x hx
    exact ⟨0, by simpa using hn⟩
  · exact ⟨a, ha, b, hab⟩

/-- If `0 ∈ Λ` and `Λ` is contained in an arithmetic progression, then `Λ ⊆ aℤ` for some
strictly positive `a > 0`. -/
theorem isInArithProg_exists_pos_of_mem_zero {Λ : Set ℝ} (h0 : (0 : ℝ) ∈ Λ)
    (h : IsInArithProg Λ) : ∃ a > 0, ∀ x ∈ Λ, ∃ n : ℤ, x = a * n := by
  obtain ⟨a, ha, b, hab⟩ := isInArithProg_iff_exists_pos.mp h
  obtain ⟨n₀, hn₀⟩ := hab 0 h0
  refine ⟨a, ha, fun x hx ↦ ?_⟩
  obtain ⟨n, hn⟩ := hab x hx
  exact ⟨n - n₀, by push_cast; linarith⟩

/-- A three-element set `{α, β, γ}` with `β ≠ γ` is contained in an arithmetic progression if and
only if `(β - α) / (γ - β)` is rational. -/
theorem isInArithProg_triple_iff_exists_rat {α β γ : ℝ} (hβγ : β ≠ γ) :
    IsInArithProg ({α, β, γ} : Set ℝ) ↔ ∃ q : ℚ, (β - α) / (γ - β) = (q : ℝ) := by
  have hsub : γ - β ≠ 0 := sub_ne_zero.mpr hβγ.symm
  constructor
  · rintro ⟨a, b, hab⟩
    obtain ⟨n₁, hn₁⟩ := hab α (by simp)
    obtain ⟨n₂, hn₂⟩ := hab β (by simp)
    obtain ⟨n₃, hn₃⟩ := hab γ (by simp)
    have hdiff2 : β - α = a * ((n₂ - n₁ : ℤ) : ℝ) := by push_cast; linarith
    have hdiff3 : γ - β = a * ((n₃ - n₂ : ℤ) : ℝ) := by push_cast; linarith
    have ha : a ≠ 0 := fun ha0 ↦ hsub (by simp [hdiff3, ha0])
    refine ⟨(n₂ - n₁ : ℚ) / (n₃ - n₂ : ℚ), ?_⟩
    rw [hdiff2, hdiff3]
    push_cast
    field_simp [ha]
  · rintro ⟨q, hq⟩
    have hq_mul : β - α = (q : ℝ) * (γ - β) := (div_eq_iff hsub).mp hq
    have hden_ne : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.pos.ne'
    have hq_num_den : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := by
      exact_mod_cast q.num_div_den.symm
    refine ⟨(γ - β) / (q.den : ℝ), α, fun x hx ↦ ?_⟩
    simp only [mem_insert_iff, mem_singleton_iff] at hx
    rcases hx with hxα | hxβ | hxγ
    · exact ⟨0, by simp [hxα]⟩
    · refine ⟨q.num, ?_⟩
      have hsub_eq : β - α = ((γ - β) / (q.den : ℝ)) * (q.num : ℝ) := by
        rw [hq_mul, hq_num_den]
        ring
      linarith
    · refine ⟨q.num + q.den, ?_⟩
      have hsub_eq : β - α = ((γ - β) / (q.den : ℝ)) * (q.num : ℝ) := by
        rw [hq_mul, hq_num_den]
        ring
      have hstep : γ - β = ((γ - β) / (q.den : ℝ)) * (q.den : ℝ) := by
        field_simp [hden_ne]
      push_cast
      linarith

/-- Positive witness for `IsInArithProg`: `{0, 1, 2}` is contained in `1 * ℤ + 0`. -/
theorem isInArithProg_zero_one_two : IsInArithProg ({0, 1, 2} : Set ℝ) := by
  refine ⟨1, 0, fun x hx ↦ ?_⟩
  rcases hx with rfl | rfl | rfl
  · exact ⟨0, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨2, by norm_num⟩

/-- Infinite positive witness for `IsInArithProg`: `Set.range (Int.cast : ℤ → ℝ)` is contained in
an arithmetic progression. -/
theorem isInArithProg_intCast_range : IsInArithProg (Set.range (Int.cast : ℤ → ℝ)) :=
  ⟨1, 0, fun _ ⟨n, hn⟩ ↦ ⟨n, by simpa using hn.symm⟩⟩

/-- Negative witness for `IsInArithProg`: `{0, 1, √2}` is not contained in any arithmetic
progression. -/
theorem not_isInArithProg_zero_one_sqrt_two :
    ¬ IsInArithProg ({0, 1, Real.sqrt 2} : Set ℝ) := by
  have hset : ({0, 1, Real.sqrt 2} : Set ℝ) = {Real.sqrt 2, 0, 1} := by
    ext x
    simp only [mem_insert_iff, mem_singleton_iff]
    tauto
  rw [hset, isInArithProg_triple_iff_exists_rat zero_ne_one]
  rintro ⟨q, hq⟩
  simp only [zero_sub, sub_zero, div_one] at hq
  have hsqrt : Real.sqrt 2 = ((-q : ℚ) : ℝ) := by
    push_cast
    linarith
  exact irrational_sqrt_two ⟨-q, hsqrt.symm⟩

/-! ### 4. Perturbed arithmetic progressions and uniform discreteness helpers -/

/-- Perturbed arithmetic progression `{a * n + b + p n | n : ℤ}` with step `a`, shift `b`, and
perturbation sequence `p : ℤ → ℝ`. -/
def perturbedArithProg (a b : ℝ) (p : ℤ → ℝ) : Set ℝ :=
  {x : ℝ | ∃ n : ℤ, x = a * n + b + p n}

/-- Definitional equation for `perturbedArithProg`. -/
theorem perturbedArithProg_def (a b : ℝ) (p : ℤ → ℝ) :
    perturbedArithProg a b p = {x : ℝ | ∃ n : ℤ, x = a * n + b + p n} := by
  rfl

/-- Membership characterization for `perturbedArithProg`. -/
@[simp, grind =]
theorem mem_perturbedArithProg_iff {a b : ℝ} {p : ℤ → ℝ} {x : ℝ} :
    x ∈ perturbedArithProg a b p ↔ ∃ n : ℤ, x = a * n + b + p n :=
  Iff.rfl

/-- Any nonvanishing zero-tending perturbation `{a * n + b + p n | n : ℤ}` of a nondegenerate
arithmetic progression (`a ≠ 0`, `p n ≠ 0` for all `n`, `p → 0` along `cofinite`) is not
contained in any arithmetic progression. -/
theorem not_isInArithProg_perturbedArithProg {a b : ℝ} (ha : a ≠ 0) {p : ℤ → ℝ}
    (hp_ne : ∀ n : ℤ, p n ≠ 0) (hp_tend : Tendsto p cofinite (𝓝 0)) :
    ¬ IsInArithProg (perturbedArithProg a b p) := by
  rintro ⟨c, d, hcd⟩
  have hk_all : ∀ n : ℤ, ∃ k : ℤ, a * n + b + p n = c * k + d :=
    fun n ↦ hcd (a * n + b + p n) ⟨n, rfl⟩
  choose k hk using hk_all
  have hshift : Tendsto (fun n : ℤ ↦ p (n + 1)) cofinite (𝓝 0) :=
    hp_tend.comp (Function.Injective.tendsto_cofinite fun _ _ h ↦ add_right_cancel h)
  have hdiff_tend : Tendsto (fun n : ℤ ↦ p (n + 1) - p n) cofinite (𝓝 0) := by
    simpa only [sub_zero] using hshift.sub hp_tend
  have hstep : ∀ n : ℤ, a + (p (n + 1) - p n) = c * ((k (n + 1) - k n : ℤ) : ℝ) := fun n ↦ by
    have h1 := hk (n + 1)
    have h0 := hk n
    push_cast at h1 ⊢
    linarith
  have hc : c ≠ 0 := by
    intro hc0
    have hconst : (fun n : ℤ ↦ p (n + 1) - p n) = fun _ ↦ -a := by
      ext n
      have h := hstep n
      rw [hc0, zero_mul] at h
      linarith
    rw [hconst, tendsto_const_nhds_iff] at hdiff_tend
    exact ha (neg_eq_zero.mp hdiff_tend)
  have hhc : 0 < |c| / 2 := half_pos (abs_pos.mpr hc)
  have hev : ∀ᶠ n : ℤ in cofinite, |p (n + 1) - p n| < |c| / 2 := by
    have hball := (Metric.tendsto_nhds.mp hdiff_tend) (|c| / 2) hhc
    simpa [Real.dist_eq, sub_zero] using hball
  obtain ⟨n₀, hn₀⟩ := hev.exists
  set m₀ : ℤ := k (n₀ + 1) - k n₀
  have hm₀_bound : |c * (m₀ : ℝ) - a| < |c| / 2 := by
    have h0 := hstep n₀
    rw [show c * (m₀ : ℝ) - a = p (n₀ + 1) - p n₀ by linarith]
    exact hn₀
  have hconst_ev : ∀ᶠ n : ℤ in cofinite, k (n + 1) - k n = m₀ := by
    refine hev.mono fun n hn ↦ ?_
    have hn_eq := hstep n
    have hmul : |c * (((k (n + 1) - k n - m₀ : ℤ) : ℝ))| < |c| := by
      calc |c * (((k (n + 1) - k n - m₀ : ℤ) : ℝ))|
          = |(c * ((k (n + 1) - k n : ℤ) : ℝ) - a) - (c * (m₀ : ℝ) - a)| := by
            push_cast; ring_nf
        _ ≤ |c * ((k (n + 1) - k n : ℤ) : ℝ) - a| + |c * (m₀ : ℝ) - a| := abs_sub _ _
        _ = |p (n + 1) - p n| + |c * (m₀ : ℝ) - a| := by
            rw [show c * ((k (n + 1) - k n : ℤ) : ℝ) - a = p (n + 1) - p n by linarith]
        _ < |c| / 2 + |c| / 2 := add_lt_add hn hm₀_bound
        _ = |c| := add_halves _
    rw [abs_mul] at hmul
    have hlt1 : |((k (n + 1) - k n - m₀ : ℤ) : ℝ)| < 1 := by
      have hpos : 0 < |c| := abs_pos.mpr hc
      nlinarith
    have hlt1z : |k (n + 1) - k n - m₀| < 1 := by exact_mod_cast hlt1
    exact sub_eq_zero.mp (Int.abs_lt_one_iff.mp hlt1z)
  have hcm₀ : c * (m₀ : ℝ) = a := by
    have hev_eq : ∀ᶠ n : ℤ in cofinite, p (n + 1) - p n = c * (m₀ : ℝ) - a :=
      hconst_ev.mono fun n hn ↦ by
        have := hstep n
        rw [hn] at this
        linarith
    have hlim : Tendsto (fun _ : ℤ ↦ c * (m₀ : ℝ) - a) cofinite (𝓝 0) :=
      hdiff_tend.congr' hev_eq
    rw [tendsto_const_nhds_iff] at hlim
    linarith
  have htop : ∀ᶠ n : ℤ in atTop, k (n + 1) - k n = m₀ :=
    hconst_ev.filter_mono (atTop_le_cofinite (α := ℤ))
  obtain ⟨N, hN⟩ := eventually_atTop.mp htop
  have hk_lin : ∀ j : ℕ, k (N + j) = k N + m₀ * j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have hstepj := hN (N + j) (by omega)
      have hsum : N + (j + 1 : ℕ) = (N + j) + 1 := by push_cast; ring
      rw [hsum]
      push_cast
      linarith
  have hp_const : ∀ j : ℕ, p (N + j) = c * k N + d - a * N - b := by
    intro j
    have hkj := hk (N + j)
    rw [hk_lin j] at hkj
    push_cast at hkj ⊢
    nlinarith [hcm₀]
  have hp_nat_tend : Tendsto (fun j : ℕ ↦ p (N + j)) atTop (𝓝 0) := by
    refine hp_tend.comp (Function.Injective.tendsto_cofinite ?_|>.mono_left atTop_le_cofinite)
    intro i j hij
    exact Nat.cast_injective (add_left_cancel hij)
  have hp_val_tend : Tendsto (fun _ : ℕ ↦ c * k N + d - a * N - b) atTop (𝓝 0) :=
    hp_nat_tend.congr fun j ↦ hp_const j
  rw [tendsto_const_nhds_iff] at hp_val_tend
  have hpN : p N = 0 := by
    have h0 := hp_const 0
    simp only [Nat.cast_zero, add_zero] at h0
    rw [h0, hp_val_tend]
  exact hp_ne N hpN

/-- Inserting a single point into a uniformly discrete subset of a metric space preserves uniform
discreteness. -/
theorem isUniformlyDiscrete_insert {X : Type*} [MetricSpace X] {s : Set X}
    (hs : Metric.IsUniformlyDiscrete s) (x : X) : Metric.IsUniformlyDiscrete (insert x s) := by
  classical
  obtain ⟨δ, hδ⟩ := (Metric.isUniformlyDiscrete_iff).mp hs
  have hsub : ((s ∩ Metric.ball x (δ / 2)) \ {x}).Subsingleton := by
    intro u hu v hv
    by_contra huv
    have hdist_le : dist u v ≤ dist u x + dist x v := dist_triangle u x v
    have hux : dist u x < δ / 2 := Metric.mem_ball.mp hu.1.2
    have hxv : dist x v < δ / 2 := by rw [dist_comm]; exact Metric.mem_ball.mp hv.1.2
    have hδ_le : δ ≤ dist u v := hδ.2 u hu.1.1 v hv.1.1 huv
    linarith
  by_cases hne : ((s ∩ Metric.ball x (δ / 2)) \ {x}).Nonempty
  · obtain ⟨y₀, hy₀⟩ := hne
    have hy₀_ne : y₀ ≠ x := by simpa using hy₀.2
    refine (Metric.isUniformlyDiscrete_iff).mpr ⟨min (δ / 2) (dist x y₀),
      lt_min (half_pos hδ.1) (dist_pos.mpr hy₀_ne.symm), fun u hu v hv huv ↦ ?_⟩
    rcases hu with rfl | hu
    · rcases hv with rfl | hv
      · exact False.elim (huv rfl)
      · by_cases hball : v ∈ Metric.ball u (δ / 2)
        · have hv_eq : v = y₀ := hsub ⟨⟨hv, hball⟩, fun h ↦ huv h.symm⟩ hy₀
          subst hv_eq
          exact min_le_right _ _
        · have hle : δ / 2 ≤ dist u v := by
            rw [Metric.mem_ball, dist_comm, not_lt] at hball
            exact hball
          exact (min_le_left _ _).trans hle
    · rcases hv with rfl | hv
      · by_cases hball : u ∈ Metric.ball v (δ / 2)
        · have hu_eq : u = y₀ := hsub ⟨⟨hu, hball⟩, huv⟩ hy₀
          subst hu_eq
          rw [dist_comm]
          exact min_le_right _ _
        · have hle : δ / 2 ≤ dist u v := by
            rw [Metric.mem_ball, not_lt] at hball
            exact hball
          exact (min_le_left _ _).trans hle
      · exact (min_le_left _ _).trans ((half_le_self hδ.1.le).trans (hδ.2 u hu v hv huv))
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    refine (Metric.isUniformlyDiscrete_iff).mpr ⟨δ / 2, half_pos hδ.1, fun u hu v hv huv ↦ ?_⟩
    rcases hu with rfl | hu
    · rcases hv with rfl | hv
      · exact False.elim (huv rfl)
      · by_contra hlt
        push Not at hlt
        have hmem : v ∈ (s ∩ Metric.ball u (δ / 2)) \ {u} :=
          ⟨⟨hv, by simpa [Metric.mem_ball, dist_comm] using hlt⟩, fun h ↦ huv h.symm⟩
        rw [hne] at hmem
        exact hmem
    · rcases hv with rfl | hv
      · by_contra hlt
        push Not at hlt
        have hmem : u ∈ (s ∩ Metric.ball v (δ / 2)) \ {v} :=
          ⟨⟨hu, by simpa [Metric.mem_ball] using hlt⟩, huv⟩
        rw [hne] at hmem
        exact hmem
      · exact (half_le_self hδ.1.le).trans (hδ.2 u hu v hv huv)

/-- Taking the union of a finite set and a uniformly discrete set in a metric space yields a
uniformly discrete set. -/
theorem isUniformlyDiscrete_union_finite {X : Type*} [MetricSpace X] {f s : Set X}
    (hf : f.Finite) (hs : Metric.IsUniformlyDiscrete s) :
    Metric.IsUniformlyDiscrete (f ∪ s) := by
  induction f, hf using Set.Finite.induction_on with
  | empty => simpa using hs
  | @insert x t hxt ht ih =>
    rw [Set.insert_union]
    exact isUniformlyDiscrete_insert ih x

/-- A zero-tending perturbation `{a * n + b + p n | n : ℤ}` of a nondegenerate arithmetic
progression (`a ≠ 0`) is uniformly discrete in `ℝ`. -/
theorem isUniformlyDiscrete_perturbedArithProg {a b : ℝ} (ha : a ≠ 0) {p : ℤ → ℝ}
    (hp_tend : Tendsto p cofinite (𝓝 0)) :
    Metric.IsUniformlyDiscrete (perturbedArithProg a b p) := by
  have ha4 : 0 < |a| / 4 := div_pos (abs_pos.mpr ha) (by norm_num)
  have hev : ∀ᶠ n : ℤ in cofinite, |p n| < |a| / 4 := by
    have hball := (Metric.tendsto_nhds.mp hp_tend) (|a| / 4) ha4
    simpa [Real.dist_eq, sub_zero] using hball
  let F : Set ℤ := {n : ℤ | ¬ |p n| < |a| / 4}
  have hF_fin : F.Finite := Filter.eventually_cofinite.mp hev
  let S₁ : Set ℝ := (fun n : ℤ ↦ a * n + b + p n) '' F
  let S₂ : Set ℝ := (fun n : ℤ ↦ a * n + b + p n) '' Fᶜ
  have hS₁_fin : S₁.Finite := hF_fin.image _
  have hS₂_ud : Metric.IsUniformlyDiscrete S₂ := by
    rw [Metric.isUniformlyDiscrete_iff]
    refine ⟨|a| / 2, half_pos (abs_pos.mpr ha), ?_⟩
    rintro _ ⟨m, hm, rfl⟩ _ ⟨n, hn, rfl⟩ hne
    have hmn : m ≠ n := fun h ↦ hne (congrArg (fun k : ℤ ↦ a * k + b + p k) h)
    have hm' : |p m| < |a| / 4 := by simpa [F] using hm
    have hn' : |p n| < |a| / 4 := by simpa [F] using hn
    have hmn_ge : (1 : ℝ) ≤ |(m - n : ℤ)| := by
      exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hmn)
    have hmul : |a| ≤ |a * ((m - n : ℤ) : ℝ)| := by
      rw [abs_mul]
      exact le_mul_of_one_le_right (abs_nonneg a) (by simpa using hmn_ge)
    have htri : |a * ((m - n : ℤ) : ℝ)| ≤
        |(a * m + b + p m) - (a * n + b + p n)| + |p m - p n| := by
      have hid : a * ((m - n : ℤ) : ℝ) =
          ((a * m + b + p m) - (a * n + b + p n)) - (p m - p n) := by
        push_cast; ring
      rw [hid]
      exact abs_sub _ _
    have hp_diff : |p m - p n| < |a| / 2 := by
      calc |p m - p n| ≤ |p m| + |p n| := abs_sub _ _
        _ < |a| / 4 + |a| / 4 := add_lt_add hm' hn'
        _ = |a| / 2 := by ring
    rw [Real.dist_eq]
    linarith
  have hsub : perturbedArithProg a b p = S₁ ∪ S₂ := by
    ext x
    simp only [mem_perturbedArithProg_iff, mem_union, mem_image, mem_compl_iff, S₁, S₂]
    constructor
    · rintro ⟨n, rfl⟩
      by_cases hn : n ∈ F
      · exact Or.inl ⟨n, hn, rfl⟩
      · exact Or.inr ⟨n, hn, rfl⟩
    · rintro (⟨n, _, rfl⟩ | ⟨n, _, rfl⟩) <;> exact ⟨n, rfl⟩
  rw [hsub]
  exact isUniformlyDiscrete_union_finite hS₁_fin hS₂_ud

/-- Product of two uniformly discrete subsets in pseudo-metric spaces is uniformly discrete. -/
theorem isUniformlyDiscrete_prod {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {s : Set X} {t : Set Y} (hs : Metric.IsUniformlyDiscrete s)
    (ht : Metric.IsUniformlyDiscrete t) : Metric.IsUniformlyDiscrete (s ×ˢ t) := by
  rw [Metric.isUniformlyDiscrete_iff] at hs ht ⊢
  obtain ⟨δ₁, hδ₁, hs⟩ := hs
  obtain ⟨δ₂, hδ₂, ht⟩ := ht
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
  rintro ⟨x₁, y₁⟩ ⟨hx₁, hy₁⟩ ⟨x₂, y₂⟩ ⟨hx₂, hy₂⟩ hne
  rw [Prod.dist_eq]
  by_cases hx : x₁ = x₂
  · subst hx
    have hy : y₁ ≠ y₂ := fun h ↦ hne (congrArg (x₁, ·) h)
    exact (min_le_right _ _).trans ((ht y₁ hy₁ y₂ hy₂ hy).trans (le_max_right _ _))
  · exact (min_le_left _ _).trans ((hs x₁ hx₁ x₂ hx₂ hx).trans (le_max_left _ _))

/-- Coordinate product of two uniformly discrete subsets of `ℝ` is uniformly discrete in
`EuclideanSpace ℝ (Fin 2)`. -/
theorem isUniformlyDiscrete_euclideanFin2_prod {s t : Set ℝ}
    (hs : Metric.IsUniformlyDiscrete s) (ht : Metric.IsUniformlyDiscrete t) :
    Metric.IsUniformlyDiscrete {v : EuclideanSpace ℝ (Fin 2) | v 0 ∈ s ∧ v 1 ∈ t} := by
  rw [Metric.isUniformlyDiscrete_iff] at hs ht ⊢
  obtain ⟨δ₁, hδ₁, hs⟩ := hs
  obtain ⟨δ₂, hδ₂, ht⟩ := ht
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
  rintro u ⟨hu0, hu1⟩ v ⟨hv0, hv1⟩ huv
  rw [dist_eq_norm]
  by_cases h0 : u 0 = v 0
  · have h1 : u 1 ≠ v 1 := by
      intro h1
      apply huv
      ext i
      fin_cases i
      · exact h0
      · exact h1
    have hle : dist (u 1) (v 1) ≤ ‖u - v‖ := by
      rw [dist_eq_norm]
      simpa using PiLp.norm_apply_le (u - v) 1
    exact (min_le_right _ _).trans ((ht (u 1) hu1 (v 1) hv1 h1).trans hle)
  · have hle : dist (u 0) (v 0) ≤ ‖u - v‖ := by
      rw [dist_eq_norm]
      simpa using PiLp.norm_apply_le (u - v) 0
    exact (min_le_left _ _).trans ((hs (u 0) hu0 (v 0) hv0 h0).trans hle)

/-- Cartesian product `{z : ℂ | z.re ∈ s ∧ z.im ∈ t}` of two uniformly discrete sets in `ℝ` is
uniformly discrete in `ℂ`. -/
theorem isUniformlyDiscrete_complex_re_im {s t : Set ℝ}
    (hs : Metric.IsUniformlyDiscrete s) (ht : Metric.IsUniformlyDiscrete t) :
    Metric.IsUniformlyDiscrete {z : ℂ | z.re ∈ s ∧ z.im ∈ t} := by
  rw [Metric.isUniformlyDiscrete_iff] at hs ht ⊢
  obtain ⟨δ₁, hδ₁, hs⟩ := hs
  obtain ⟨δ₂, hδ₂, ht⟩ := ht
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
  rintro z₁ ⟨hz₁r, hz₁i⟩ z₂ ⟨hz₂r, hz₂i⟩ hne
  rw [Complex.dist_eq]
  by_cases hr : z₁.re = z₂.re
  · have hi : z₁.im ≠ z₂.im := fun hi ↦ hne (Complex.ext hr hi)
    have hle : dist z₁.im z₂.im ≤ ‖z₁ - z₂‖ := by
      rw [Real.dist_eq, ← Complex.sub_im]
      exact Complex.abs_im_le_norm (z₁ - z₂)
    exact (min_le_right _ _).trans ((ht z₁.im hz₁i z₂.im hz₂i hi).trans hle)
  · have hle : dist z₁.re z₂.re ≤ ‖z₁ - z₂‖ := by
      rw [Real.dist_eq, ← Complex.sub_re]
      exact Complex.abs_re_le_norm (z₁ - z₂)
    exact (min_le_left _ _).trans ((hs z₁.re hz₁r z₂.re hz₂r hr).trans hle)

/-- Planar product `{x + I * y | x ∈ s, y ∈ t}` of two uniformly discrete subsets of `ℝ` is
uniformly discrete in `ℂ`. -/
theorem isUniformlyDiscrete_complex_of_prod {s t : Set ℝ}
    (hs : Metric.IsUniformlyDiscrete s) (ht : Metric.IsUniformlyDiscrete t) :
    Metric.IsUniformlyDiscrete
      {z : ℂ | ∃ x ∈ s, ∃ y ∈ t, z = (x : ℂ) + Complex.I * (y : ℂ)} := by
  have heq : {z : ℂ | ∃ x ∈ s, ∃ y ∈ t, z = (x : ℂ) + Complex.I * (y : ℂ)} =
      {z : ℂ | z.re ∈ s ∧ z.im ∈ t} := by
    ext z
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x, hx, y, hy, rfl⟩
      simpa [Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im] using ⟨hx, hy⟩
    · rintro ⟨hr, hi⟩
      exact ⟨z.re, hr, z.im, hi, by rw [mul_comm Complex.I _, Complex.re_add_im]⟩
  rw [heq]
  exact isUniformlyDiscrete_complex_re_im hs ht

/-- An isometry between metric spaces preserves and reflects `Metric.IsUniformlyDiscrete`. -/
theorem isUniformlyDiscrete_image_of_isometry {X Y : Type*} [MetricSpace X] [PseudoMetricSpace Y]
    {f : X → Y} (hf : Isometry f) (s : Set X) :
    Metric.IsUniformlyDiscrete (f '' s) ↔ Metric.IsUniformlyDiscrete s := by
  rw [Metric.isUniformlyDiscrete_iff, Metric.isUniformlyDiscrete_iff]
  constructor
  · rintro ⟨δ, hδ, hsep⟩
    refine ⟨δ, hδ, fun x hx y hy hxy ↦ ?_⟩
    rw [← hf.dist_eq x y]
    exact hsep (f x) ⟨x, hx, rfl⟩ (f y) ⟨y, hy, rfl⟩ (fun h ↦ hxy (hf.injective h))
  · rintro ⟨δ, hδ, hsep⟩
    refine ⟨δ, hδ, ?_⟩
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
    rw [hf.dist_eq]
    exact hsep x hx y hy (fun h ↦ hxy (congrArg f h))

/-- Nonzero scaling preserves and reflects uniform discreteness in a normed vector space. -/
theorem isUniformlyDiscrete_smul_iff {𝕜 E : Type*} [NormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {c : 𝕜} (hc : c ≠ 0) (s : Set E) :
    Metric.IsUniformlyDiscrete ((c • ·) '' s) ↔ Metric.IsUniformlyDiscrete s := by
  have hc_norm : 0 < ‖c‖ := norm_pos_iff.mpr hc
  rw [Metric.isUniformlyDiscrete_iff, Metric.isUniformlyDiscrete_iff]
  constructor
  · rintro ⟨δ, hδ, hsep⟩
    refine ⟨δ / ‖c‖, div_pos hδ hc_norm, fun x hx y hy hxy ↦ ?_⟩
    have hdist := hsep (c • x) ⟨x, hx, rfl⟩ (c • y) ⟨y, hy, rfl⟩
      (fun h ↦ hxy (smul_right_injective E hc h))
    rw [dist_eq_norm, ← smul_sub, norm_smul, ← dist_eq_norm] at hdist
    exact (div_le_iff₀' hc_norm).mpr hdist
  · rintro ⟨δ, hδ, hsep⟩
    refine ⟨‖c‖ * δ, mul_pos hc_norm hδ, ?_⟩
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
    rw [dist_eq_norm, ← smul_sub, norm_smul, ← dist_eq_norm]
    exact mul_le_mul_of_nonneg_left (hsep x hx y hy (fun h ↦ hxy (congrArg (c • ·) h)))
      (norm_nonneg c)

/-- Nonzero complex multiplication preserves and reflects uniform discreteness in `ℂ`. -/
theorem isUniformlyDiscrete_mul_left_iff {c : ℂ} (hc : c ≠ 0) (s : Set ℂ) :
    Metric.IsUniformlyDiscrete ((c * ·) '' s) ↔ Metric.IsUniformlyDiscrete s :=
  isUniformlyDiscrete_smul_iff hc s

/-- Rotation `z ↦ exp (I * θ) * z` preserves and reflects uniform discreteness in `ℂ`. -/
theorem isUniformlyDiscrete_rotate_iff (θ : ℝ) (s : Set ℂ) :
    Metric.IsUniformlyDiscrete ((Complex.exp (Complex.I * (θ : ℂ)) * ·) '' s) ↔
      Metric.IsUniformlyDiscrete s :=
  isUniformlyDiscrete_mul_left_iff (Complex.exp_ne_zero _) s

/-- Translation preserves and reflects uniform discreteness in a seminormed additive group. -/
theorem isUniformlyDiscrete_add_left_iff {E : Type*} [SeminormedAddCommGroup E] (a : E)
    (s : Set E) : Metric.IsUniformlyDiscrete ((a + ·) '' s) ↔ Metric.IsUniformlyDiscrete s := by
  rw [Metric.isUniformlyDiscrete_iff, Metric.isUniformlyDiscrete_iff]
  constructor
  · rintro ⟨δ, hδ, hsep⟩
    refine ⟨δ, hδ, fun x hx y hy hxy ↦ ?_⟩
    simpa [dist_add_left] using
      hsep (a + x) ⟨x, hx, rfl⟩ (a + y) ⟨y, hy, rfl⟩ (fun h ↦ hxy (add_left_cancel h))
  · rintro ⟨δ, hδ, hsep⟩
    refine ⟨δ, hδ, ?_⟩
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
    simpa [dist_add_left] using hsep x hx y hy (fun h ↦ hxy (congrArg (a + ·) h))

/-- Concrete witness for perturbed arithmetic progressions: `n ↦ (|n| + 1)⁻¹` produces a
uniformly discrete set that is not contained in any arithmetic progression. -/
theorem not_isInArithProg_and_isUniformlyDiscrete_inv_natAbs :
    let p : ℤ → ℝ := fun n ↦ ((n.natAbs : ℝ) + 1)⁻¹
    ¬ IsInArithProg (perturbedArithProg 1 0 p) ∧
      Metric.IsUniformlyDiscrete (perturbedArithProg 1 0 p) := by
  intro p
  have hp_ne : ∀ n : ℤ, p n ≠ 0 := fun n ↦ inv_ne_zero (by positivity)
  have hp_tend : Tendsto p cofinite (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt ε⁻¹
    have hfin : ({n : ℤ | n.natAbs ≤ N} : Set ℤ).Finite := by
      have hsub : {n : ℤ | n.natAbs ≤ N} ⊆ Set.Icc (-(N : ℤ)) (N : ℤ) := by
        intro n hn
        simp only [Set.mem_ofPred_eq, Set.mem_Icc] at hn ⊢
        omega
      exact (Set.finite_Icc (-(N : ℤ)) (N : ℤ)).subset hsub
    rw [Filter.eventually_cofinite]
    refine hfin.subset fun n hn ↦ ?_
    simp only [Set.mem_ofPred_eq, not_lt] at hn ⊢
    by_contra hgt
    have hpos : (0 : ℝ) < (n.natAbs : ℝ) + 1 := by positivity
    have hlt_inv : ε⁻¹ < (n.natAbs : ℝ) + 1 :=
      hN.trans (by exact_mod_cast (by omega : N < n.natAbs + 1))
    have hlt : dist (((n.natAbs : ℝ) + 1)⁻¹) 0 < ε := by
      rw [Real.dist_eq, sub_zero, abs_of_pos (inv_pos.mpr hpos)]
      exact inv_lt_of_inv_lt₀ hε hlt_inv
    exact hn.not_gt hlt
  exact ⟨not_isInArithProg_perturbedArithProg one_ne_zero hp_ne hp_tend,
    isUniformlyDiscrete_perturbedArithProg one_ne_zero hp_tend⟩

/-! ### 5. Modulo-`y` fractional part and the lattice lemma -/

/-- Modulo-`y` fractional part `{x}_y = x - ⌊x / |y|⌋ * |y|`, returning `0` at the guarded
degenerate modulus `y = 0`. -/
def fracMod (x y : ℝ) : ℝ :=
  if y = 0 then 0 else x - ↑⌊x / |y|⌋ * |y|

/-- Definitional equation for `fracMod`. -/
theorem fracMod_def (x y : ℝ) :
    fracMod x y = if y = 0 then 0 else x - ↑⌊x / |y|⌋ * |y| := by
  rfl

/-- Guarded evaluation of `fracMod` at `y = 0`. -/
@[simp]
theorem fracMod_zero_right (x : ℝ) : fracMod x 0 = 0 := by
  rw [fracMod_def]
  simp

/-- At `y = 1`, `fracMod x 1` agrees with Mathlib's `Int.fract x`. -/
@[simp]
theorem fracMod_one_right (x : ℝ) : fracMod x 1 = Int.fract x := by
  rw [fracMod_def]
  split_ifs with h
  · exact False.elim (one_ne_zero h)
  · simp only [abs_one, div_one, mul_one]
    rfl

/-- Rescaling formula relating `fracMod x y` to `Int.fract (x / |y|)`. -/
theorem fracMod_eq_mul_fract (x y : ℝ) : fracMod x y = |y| * Int.fract (x / |y|) := by
  rw [fracMod_def]
  split_ifs with hy
  · simp [hy]
  · have habs : |y| ≠ 0 := abs_ne_zero.mpr hy
    rw [Int.fract, mul_sub, mul_div_cancel₀ _ habs, mul_comm |y|]

/-- Rescaling formula relating `fracMod x y` to `fracMod (x / |y|) 1`. -/
theorem fracMod_eq_mul_fracMod_one (x y : ℝ) : fracMod x y = |y| * fracMod (x / |y|) 1 := by
  rw [fracMod_eq_mul_fract, fracMod_one_right]

/-- Nonnegativity of `fracMod x y`. -/
theorem fracMod_nonneg (x y : ℝ) : 0 ≤ fracMod x y := by
  rw [fracMod_eq_mul_fract]
  exact mul_nonneg (abs_nonneg y) (Int.fract_nonneg _)

/-- Strict upper bound `fracMod x y < |y|` for `y ≠ 0`. -/
theorem fracMod_lt_abs {x y : ℝ} (hy : y ≠ 0) : fracMod x y < |y| := by
  rw [fracMod_eq_mul_fract]
  simpa only [mul_one] using mul_lt_mul_of_pos_left (Int.fract_lt_one _) (abs_pos.mpr hy)

/-- For `y ≠ 0`, `fracMod x y` differs from `x` by an integer multiple of `|y|`. -/
theorem exists_int_fracMod_eq {x y : ℝ} (hy : y ≠ 0) :
    ∃ n : ℤ, fracMod x y = x - n * |y| := by
  refine ⟨⌊x / |y|⌋, ?_⟩
  rw [fracMod_def]
  split_ifs with h
  · exact False.elim (hy h)
  · rfl

/-- Characterization of `fracMod x y = r` for `y ≠ 0`. -/
theorem fracMod_eq_iff {x y r : ℝ} (hy : y ≠ 0) :
    fracMod x y = r ↔ 0 ≤ r ∧ r < |y| ∧ ∃ n : ℤ, x - r = n * |y| := by
  have habs_pos : 0 < |y| := abs_pos.mpr hy
  have habs_ne : |y| ≠ 0 := habs_pos.ne'
  rw [fracMod_eq_mul_fract]
  constructor
  · intro h
    have hfract : Int.fract (x / |y|) = r / |y| := by rw [← h, mul_div_cancel_left₀ _ habs_ne]
    obtain ⟨h0, h1, n, hn⟩ := Int.fract_eq_iff.mp hfract
    refine ⟨?_, ?_, n, ?_⟩
    · exact (div_nonneg_iff.mp h0).elim (fun ⟨hr, _⟩ ↦ hr)
        fun ⟨_, hy_le⟩ ↦ False.elim (habs_pos.not_ge hy_le)
    · exact (div_lt_one habs_pos).mp h1
    · rw [div_sub_div_same, div_eq_iff habs_ne] at hn
      exact hn
  · rintro ⟨h0, hlt, n, hn⟩
    have hfract : Int.fract (x / |y|) = r / |y| := by
      refine Int.fract_eq_iff.mpr ⟨div_nonneg h0 habs_pos.le, (div_lt_one habs_pos).mpr hlt, n, ?_⟩
      rw [div_sub_div_same, hn, mul_div_cancel_right₀ _ habs_ne]
    rw [hfract, mul_div_cancel₀ _ habs_ne]

/-- Shifting `x` by an integer multiple of `|y|` preserves `fracMod x y`. -/
theorem fracMod_add_int_mul (x y : ℝ) (n : ℤ) : fracMod (x + n * |y|) y = fracMod x y := by
  by_cases hy : y = 0
  · subst hy; simp
  · rw [fracMod_eq_mul_fract, fracMod_eq_mul_fract, add_div,
      mul_div_cancel_right₀ _ (abs_ne_zero.mpr hy), Int.fract_add_intCast]

/-- Lattice inclusion lemma with strictly positive step `a > 0`: if `d' ≠ 0` and
`⋃ d ∈ D, {fracMod (x + d * n) d' | n : ℤ}` is finite, then `D ⊆ aℤ` for some `a > 0`. -/
theorem lemma_lattice_pos {D : Set ℝ} {x d' : ℝ} (hd'_ne : d' ≠ 0)
    (hfin : (⋃ d ∈ D, Set.range fun n : ℤ ↦ fracMod (x + d * n) d').Finite) :
    ∃ a > 0, ∀ d ∈ D, ∃ k : ℤ, d = a * k := by
  let S : Set ℝ := ⋃ d ∈ D, Set.range fun n : ℤ ↦ fracMod (x + d * n) d'
  let N : ℕ := S.ncard
  have habs_pos : 0 < |d'| := abs_pos.mpr hd'_ne
  have habs_ne : |d'| ≠ 0 := habs_pos.ne'
  have hfac_pos : 0 < (N.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos N)
  refine ⟨|d'| / (N.factorial : ℝ), div_pos habs_pos hfac_pos, fun d hd ↦ ?_⟩
  let W : Set ℝ := Set.range fun n : ℤ ↦ Int.fract (x / |d'| + (d / |d'|) * n)
  have hsub : (|d'| * ·) '' W ⊆ S := by
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    refine mem_biUnion hd ⟨n, ?_⟩
    dsimp only
    rw [fracMod_eq_mul_fract, add_div, mul_div_right_comm]
  have hW_fin : W.Finite :=
    Set.Finite.of_finite_image (hfin.subset hsub) ((mul_right_injective₀ habs_ne).injOn)
  have hW_card : W.ncard ≤ N := by
    rw [← Set.ncard_image_of_injective W (mul_right_injective₀ habs_ne)]
    exact Set.ncard_le_ncard hsub hfin
  have hnot_irr : ¬ Irrational (d / |d'|) := by
    intro hirr
    have hinj : Function.Injective (fun n : ℤ ↦ Int.fract (x / |d'| + (d / |d'|) * n)) := by
      intro m n hmn
      obtain ⟨z, hz⟩ := Int.fract_eq_fract.mp hmn
      have hmul : (d / |d'|) * ((m - n : ℤ) : ℝ) = (z : ℝ) := by push_cast; linarith
      by_contra hne
      have hmn_ne : (m : ℝ) - (n : ℝ) ≠ 0 :=
        sub_ne_zero.mpr (Int.cast_injective.ne hne)
      have hrat : (((z : ℚ) / ((m : ℚ) - (n : ℚ)) : ℚ) : ℝ) = d / |d'| := by
        push_cast
        exact ((eq_div_iff hmn_ne).mpr (by simpa using hmul)).symm
      exact hirr ⟨(z : ℚ) / ((m : ℚ) - (n : ℚ)), hrat⟩
    exact (Set.infinite_range_of_injective hinj) hW_fin
  obtain ⟨q, hq⟩ := exists_rat_of_not_irrational hnot_irr
  let g : Fin q.den → ℝ := fun k ↦ Int.fract (x / |d'| + (q : ℝ) * (k : ℕ))
  have hg_sub : Set.range g ⊆ W := by
    rintro _ ⟨k, rfl⟩
    refine ⟨(k : ℤ), ?_⟩
    simp only [g, hq, Int.cast_natCast]
  have hg_inj : Function.Injective g := by
    intro k₁ k₂ hk
    obtain ⟨z, hz⟩ := Int.fract_eq_fract.mp hk
    let diff : ℤ := (k₁ : ℤ) - (k₂ : ℤ)
    have hmul_r : (q : ℝ) * (diff : ℝ) = (z : ℝ) := by
      simp only [diff]
      push_cast
      linarith
    have hmul_q : q * (diff : ℚ) = (z : ℚ) :=
      Rat.cast_injective
        (show ((q * (diff : ℚ) : ℚ) : ℝ) = ((z : ℚ) : ℝ) by
          push_cast
          exact hmul_r)
    have hden_q : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.pos.ne'
    have hq_mul_den : q * (q.den : ℚ) = (q.num : ℚ) := by
      nth_rw 1 [← q.num_div_den]
      exact div_mul_cancel₀ _ hden_q
    have hnum_q : (q.num : ℚ) * (diff : ℚ) = (z : ℚ) * (q.den : ℚ) := by
      calc (q.num : ℚ) * (diff : ℚ)
          = (q * (q.den : ℚ)) * (diff : ℚ) := by rw [hq_mul_den]
        _ = (q * (diff : ℚ)) * (q.den : ℚ) := by ring
        _ = (z : ℚ) * (q.den : ℚ) := by rw [hmul_q]
    have hnum_z : q.num * diff = z * (q.den : ℤ) := by exact_mod_cast hnum_q
    have hnat_mul : q.num.natAbs * diff.natAbs = z.natAbs * q.den := by
      rw [← Int.natAbs_mul, hnum_z, Int.natAbs_mul]
      simp
    have hdvd_mul : q.den ∣ q.num.natAbs * diff.natAbs :=
      ⟨z.natAbs, by rw [hnat_mul, mul_comm]⟩
    have hdvd_nat : q.den ∣ diff.natAbs :=
      q.reduced.symm.dvd_of_dvd_mul_left hdvd_mul
    have hlt_nat : diff.natAbs < q.den := by
      dsimp only [diff]
      omega
    have hzero : diff.natAbs = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_nat hlt_nat
    exact Fin.ext (by dsimp only [diff] at hzero; omega)
  have hden_le_W : q.den ≤ W.ncard := by
    have hcard_g : (Set.range g).ncard = q.den := by
      rw [Set.ncard_range_of_injective hg_inj, Nat.card_eq_fintype_card, Fintype.card_fin]
    exact hcard_g ▸ Set.ncard_le_ncard hg_sub hW_fin
  have hden_le_N : q.den ≤ N := hden_le_W.trans hW_card
  have hdvd_fac : q.den ∣ N.factorial := Nat.dvd_factorial q.pos hden_le_N
  let m : ℕ := N.factorial / q.den
  have hm_eq : q.den * m = N.factorial := Nat.mul_div_cancel' hdvd_fac
  have hm_ne : (m : ℝ) ≠ 0 := by
    have hm_pos : 0 < m := by
      by_contra hm0
      have hm_zero : m = 0 := Nat.eq_zero_of_not_pos hm0
      rw [hm_zero, mul_zero] at hm_eq
      exact (Nat.factorial_pos N).ne hm_eq
    exact Nat.cast_ne_zero.mpr hm_pos.ne'
  refine ⟨q.num * (m : ℤ), ?_⟩
  have hden_r : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.pos.ne'
  have hq_eq : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := by exact_mod_cast q.num_div_den.symm
  have hN_eq : (N.factorial : ℝ) = (q.den : ℝ) * (m : ℝ) := by exact_mod_cast hm_eq.symm
  have hd_eq : d = |d'| * (q : ℝ) := by rw [(div_eq_iff habs_ne).mp hq, mul_comm]
  calc d = |d'| * ((q.num : ℝ) / (q.den : ℝ)) := by rw [hd_eq, hq_eq]
    _ = (|d'| / ((q.den : ℝ) * (m : ℝ))) * ((q.num : ℝ) * (m : ℝ)) := by
      field_simp [hden_r, hm_ne]
    _ = (|d'| / (N.factorial : ℝ)) * ((q.num * (m : ℤ) : ℤ) : ℝ) := by
      rw [hN_eq]; push_cast; ring

/-- Lattice inclusion lemma: if `d' ≠ 0` and `⋃ d ∈ D, {fracMod (x + d * n) d' | n : ℤ}` is
finite, then `D ⊆ aℤ` for some `a : ℝ`. -/
theorem lemma_lattice {D : Set ℝ} {x d' : ℝ} (hd'_ne : d' ≠ 0)
    (hfin : (⋃ d ∈ D, Set.range fun n : ℤ ↦ fracMod (x + d * n) d').Finite) :
    ∃ a : ℝ, ∀ d ∈ D, ∃ k : ℤ, d = a * k :=
  let ⟨a, _, ha⟩ := lemma_lattice_pos hd'_ne hfin
  ⟨a, ha⟩

private lemma not_exists_subset_zsmul_one_sqrt_two :
    ¬ ∃ a : ℝ, ∀ d ∈ ({1, Real.sqrt 2} : Set ℝ), ∃ k : ℤ, d = a * k := by
  rintro ⟨a, ha⟩
  obtain ⟨k₁, hk₁⟩ := ha 1 (Or.inl rfl)
  obtain ⟨k₂, hk₂⟩ := ha (Real.sqrt 2) (Or.inr rfl)
  have hk₁_ne : (k₁ : ℝ) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hk₁
    exact one_ne_zero hk₁
  have hsqrt : (((k₂ : ℚ) / (k₁ : ℚ) : ℚ) : ℝ) = Real.sqrt 2 := by
    push_cast
    rw [div_eq_iff hk₁_ne, hk₂]
    calc (k₂ : ℝ) = (k₂ : ℝ) * 1 := (mul_one _).symm
      _ = (k₂ : ℝ) * (a * (k₁ : ℝ)) := by rw [hk₁]
      _ = a * (k₂ : ℝ) * (k₁ : ℝ) := by ring
  exact irrational_sqrt_two ⟨(k₂ : ℚ) / (k₁ : ℚ), hsqrt⟩

/-- Active positive witness for `lemma_lattice`: for `D = {1, 2}`, `x = 0`, `d' = 1`, the
fractional-part union is `{0}` (finite) and `D ⊆ 1 * ℤ`. -/
theorem lemma_lattice_witness_pair :
    (⋃ d ∈ ({1, 2} : Set ℝ), Set.range fun n : ℤ ↦ fracMod (0 + d * n) 1).Finite ∧
      ∃ a : ℝ, ∀ d ∈ ({1, 2} : Set ℝ), ∃ k : ℤ, d = a * k := by
  have hsub : (⋃ d ∈ ({1, 2} : Set ℝ), Set.range fun n : ℤ ↦ fracMod (0 + d * n) 1) ⊆ {0} := by
    intro y hy
    rw [mem_iUnion₂] at hy
    rcases hy with ⟨d, hd, n, rfl⟩
    dsimp only
    rw [mem_singleton_iff, zero_add, fracMod_one_right]
    rcases hd with rfl | rfl
    · simp
    · rw [show (2 : ℝ) * (n : ℝ) = ((2 * n : ℤ) : ℝ) by push_cast; ring, Int.fract_intCast]
  have hfin : (⋃ d ∈ ({1, 2} : Set ℝ), Set.range fun n : ℤ ↦ fracMod (0 + d * n) 1).Finite :=
    (Set.finite_singleton 0).subset hsub
  exact ⟨hfin, lemma_lattice one_ne_zero hfin⟩

/-- Negative/contrapositive witness for `lemma_lattice`: for `D = {1, √2}`, `x = 0`, `d' = 1`,
the fractional-part union is infinite because `{1, √2}` is not contained in `aℤ`. -/
theorem infinite_fracMod_union_one_sqrt_two :
    (⋃ d ∈ ({1, Real.sqrt 2} : Set ℝ), Set.range fun n : ℤ ↦ fracMod (0 + d * n) 1).Infinite :=
  fun hfin ↦ not_exists_subset_zsmul_one_sqrt_two (lemma_lattice one_ne_zero hfin)

/-- Sharpness witness showing the hypothesis `d' ≠ 0` in `lemma_lattice` cannot be dropped:
at `d' = 0` and `D = {1, √2}`, the guarded fractional-part union is finite (`⊆ {0}`), yet `D` is
not contained in `aℤ` for any `a : ℝ`. -/
theorem finite_fracMod_union_zero_not_subset_zsmul :
    (⋃ d ∈ ({1, Real.sqrt 2} : Set ℝ), Set.range fun n : ℤ ↦ fracMod (0 + d * n) 0).Finite ∧
      ¬ ∃ a : ℝ, ∀ d ∈ ({1, Real.sqrt 2} : Set ℝ), ∃ k : ℤ, d = a * k := by
  have hsub :
      (⋃ d ∈ ({1, Real.sqrt 2} : Set ℝ), Set.range fun n : ℤ ↦ fracMod (0 + d * n) 0) ⊆ {0} := by
    intro y hy
    rw [mem_iUnion₂] at hy
    rcases hy with ⟨d, _, n, rfl⟩
    simp
  exact ⟨(Set.finite_singleton 0).subset hsub, not_exists_subset_zsmul_one_sqrt_two⟩

end Papers.arxiv_2308_05722
