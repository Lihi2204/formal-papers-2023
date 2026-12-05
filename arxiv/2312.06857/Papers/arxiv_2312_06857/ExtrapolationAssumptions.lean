module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitrii Lukashevich, Ivan Tyukin, Nikolay
   Brilliantov, "Knowledge-Informed Neuro-Integrators for Aggregation Kinetics",
   arXiv:2312.06857 (v1), https://arxiv.org/abs/2312.06857. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (Section 5, https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Papers.arxiv_2312_06857.ParamGenerationODE

/-!
# Indistinguishability Sets, Inferability Moduli, and Extrapolation Classes

This module formalizes Assumptions 2 and 3, indistinguishability sets, generalized inverses,
parametrization
classes (`\eqref{eq:parametrisation_class:h_exact}`, `\eqref{eq:parametrisation_class:h_big}`),
optimal parametrization sets, and extrapolation/approximation looseness constants
(`\eqref{eq:loosness_extrapolation:1}`--`\eqref{eq:error_optimal}`) in Appendix B of
`arXiv:2312.06857v1` under standard Lean axioms:

1. **Indistinguishability sets, generalized inverses, and parameter inferability**:
`indistinguishableSet`, compactness and minimum-distance
   attainment, `pseudoInv` (`\beta^\dagger`), `upperPseudoInv`, `IsParamInferableAt`, and
   `IsParamInferableOn`.
2. **Scaling regularity, parametrization classes, and looseness
   constants**: `IsUniformClusterLipschitz`, `exactParamClass`, `derivBoundedParamClass`,
   `maxClusterSupErr`, `bestParamSet`, optimal-error invariance, compact attainment of best
   parametrizations, and `IsExtrapolationDelta`, `IsIndistinguishableGamma`, `IsApproxLooseness`,
   and `IsOptimalClusterError`.

## Main declarations

* `Papers.arxiv_2312_06857.indistinguishableSet`,
  `Papers.arxiv_2312_06857.isCompact_indistinguishableSet`,
  `Papers.arxiv_2312_06857.exists_mem_indistinguishableSet_dist_eq_infDist`
* `Papers.arxiv_2312_06857.pseudoInv`, `Papers.arxiv_2312_06857.le_pseudoInv_of_strictMonoOn`,
  `Papers.arxiv_2312_06857.upperPseudoInv`, `Papers.arxiv_2312_06857.IsParamInferableAt`,
  `Papers.arxiv_2312_06857.IsParamInferableOn`
* `Papers.arxiv_2312_06857.IsUniformClusterLipschitz`,
  `Papers.arxiv_2312_06857.exactParamClass`, `Papers.arxiv_2312_06857.derivBoundedParamClass`,
  `Papers.arxiv_2312_06857.mem_derivBoundedParamClass_of_hasDerivWithinAt`
* `Papers.arxiv_2312_06857.maxClusterSupErr`, `Papers.arxiv_2312_06857.bestParamSet`,
  `Papers.arxiv_2312_06857.maxClusterSupErr_eq_of_mem_bestParamSet`,
  `Papers.arxiv_2312_06857.nonempty_bestParamSet_exactParamClass`
* `Papers.arxiv_2312_06857.IsExtrapolationDelta`,
  `Papers.arxiv_2312_06857.IsIndistinguishableGamma`,
  `Papers.arxiv_2312_06857.IsApproxLooseness`,
  `Papers.arxiv_2312_06857.IsOptimalClusterError`

## Source correspondence

From `main.tex` (`arXiv:2312.06857v1`):

* Appendix B, `\label{assume:parameters}` and pseudo-inverse `\beta^\dagger`:
  `indistinguishableSet`, `isCompact_indistinguishableSet`,
  `exists_mem_indistinguishableSet_dist_eq_infDist`, `pseudoInv`, `le_pseudoInv_of_strictMonoOn`,
  `upperPseudoInv`, `IsParamInferableAt`, `IsParamInferableOn`.
* Appendix B, `\label{assume:regularity:F}` and
  `\eqref{eq:parametrisation_class:h_exact}`--`\eqref{eq:error_optimal}`:
  `IsUniformClusterLipschitz`, `exactParamClass`, `derivBoundedParamClass`,
  `mem_derivBoundedParamClass_of_hasDerivWithinAt`, `maxClusterSupErr`, `bestParamSet`,
  `maxClusterSupErr_eq_of_mem_bestParamSet`, `nonempty_bestParamSet_exactParamClass`,
  `IsExtrapolationDelta`, `IsIndistinguishableGamma`, `IsApproxLooseness`,
  `IsOptimalClusterError`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_06857

open scoped ENNReal

/-! ### 1. Indistinguishability Sets, Pseudo-Inverses, and Parameter Inferability -/

/-- Set `ℰ(Θ, τ)` of combined initial conditions and parameters `Θ' ∈ Ω` whose readout coincides
with `paramODEReadout p h x Θ` across `[0, τ]`. -/
def indistinguishableSet (p : ℝ≥0∞) {ι_x ι_θ ι_p : Type*}
    (Ω_x : Set (EuclideanSpace ℝ ι_x)) (Ω_θ : Set (EuclideanSpace ℝ ι_θ))
    (h : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_θ → EuclideanSpace ℝ ι_p)
    (x : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_θ → ℝ → EuclideanSpace ℝ ι_x)
    (Θ : ParamInitLp p ι_x ι_θ) (τ : ℝ) : Set (ParamInitLp p ι_x ι_θ) :=
  { Θ' ∈ paramInitSet p Ω_x Ω_θ |
    ∀ t ∈ Set.Icc 0 τ, paramODEReadout p h x Θ t = paramODEReadout p h x Θ' t }

@[simp, grind =]
lemma mem_indistinguishableSet_iff {p : ℝ≥0∞} {ι_x ι_θ ι_p : Type*}
    {Ω_x : Set (EuclideanSpace ℝ ι_x)} {Ω_θ : Set (EuclideanSpace ℝ ι_θ)}
    {h : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_θ → EuclideanSpace ℝ ι_p}
    {x : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_θ → ℝ → EuclideanSpace ℝ ι_x}
    {Θ Θ' : ParamInitLp p ι_x ι_θ} {τ : ℝ} :
    Θ' ∈ indistinguishableSet p Ω_x Ω_θ h x Θ τ ↔
      Θ' ∈ paramInitSet p Ω_x Ω_θ ∧
        ∀ t ∈ Set.Icc 0 τ, paramODEReadout p h x Θ t = paramODEReadout p h x Θ' t := by rfl

/-- Reflexivity `Θ ∈ indistinguishableSet p Ω_x Ω_θ h x Θ τ` whenever `Θ ∈ paramInitSet`. -/
theorem self_mem_indistinguishableSet {p : ℝ≥0∞} {ι_x ι_θ ι_p : Type*}
    {Ω_x : Set (EuclideanSpace ℝ ι_x)} {Ω_θ : Set (EuclideanSpace ℝ ι_θ)}
    {h : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_θ → EuclideanSpace ℝ ι_p}
    {x : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_θ → ℝ → EuclideanSpace ℝ ι_x}
    {Θ : ParamInitLp p ι_x ι_θ} (hΘ : Θ ∈ paramInitSet p Ω_x Ω_θ) (τ : ℝ) :
    Θ ∈ indistinguishableSet p Ω_x Ω_θ h x Θ τ :=
  ⟨hΘ, fun _ _ ↦ rfl⟩

/-- `indistinguishableSet` is nonempty for every `Θ ∈ paramInitSet`. -/
theorem nonempty_indistinguishableSet {p : ℝ≥0∞} {ι_x ι_θ ι_p : Type*}
    {Ω_x : Set (EuclideanSpace ℝ ι_x)} {Ω_θ : Set (EuclideanSpace ℝ ι_θ)}
    {h : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_θ → EuclideanSpace ℝ ι_p}
    {x : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_θ → ℝ → EuclideanSpace ℝ ι_x}
    {Θ : ParamInitLp p ι_x ι_θ} (hΘ : Θ ∈ paramInitSet p Ω_x Ω_θ) (τ : ℝ) :
    (indistinguishableSet p Ω_x Ω_θ h x Θ τ).Nonempty :=
  ⟨Θ, self_mem_indistinguishableSet hΘ τ⟩

section IndistinguishableCompact

variable {ι_x ι_θ ι_p : Type*} [Fintype ι_x] [Fintype ι_θ] [Fintype ι_p]

/-- For any `IsLipschitzParamODE` system (`1 ≤ p`, `p ≠ ∞`, `τ ≤ T`), `indistinguishableSet` is
closed in `ParamInitLp p ι_x ι_θ`. -/
theorem isClosed_indistinguishableSet (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {Ω_x S_x : Set (EuclideanSpace ℝ ι_x)} {Ω_θ : Set (EuclideanSpace ℝ ι_θ)} {T τ : ℝ}
    {f : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_θ → EuclideanSpace ℝ ι_x}
    {h : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_θ → EuclideanSpace ℝ ι_p}
    {x : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_θ → ℝ → EuclideanSpace ℝ ι_x}
    {L_x L_θ L_h L_hθ : ℝ} (hsys : IsLipschitzParamODE Ω_x S_x Ω_θ T f h x L_x L_θ L_h L_hθ)
    (hτT : τ ≤ T) (Θ : ParamInitLp p ι_x ι_θ) :
    IsClosed (indistinguishableSet p Ω_x Ω_θ h x Θ τ) := by
  rw [← closure_subset_iff_isClosed]
  intro Θ₀ hΘ₀
  have hΘ₀' := Metric.mem_closure_iff.mp hΘ₀
  have hΘ₀_mem : Θ₀ ∈ paramInitSet p Ω_x Ω_θ :=
    (isClosed_paramInitSet p hsys.isClosed_init hsys.isClosed_param).closure_subset
      (Metric.mem_closure_iff.mpr fun ε hε ↦
        let ⟨Θ', hΘ', hd⟩ := hΘ₀' ε hε; ⟨Θ', hΘ'.1, hd⟩)
  refine ⟨hΘ₀_mem, fun t ht ↦ ?_⟩
  have htT : t ∈ Set.Icc 0 T := ⟨ht.1, ht.2.trans hτT⟩
  by_contra hne
  have hpos : 0 < ‖paramODEReadout p h x Θ t - paramODEReadout p h x Θ₀ t‖ :=
    norm_sub_pos_iff.mpr hne
  let C : ℝ := L_h * (((max L_x 1 + L_θ) / max L_x 1) * (Real.exp (max L_x 1 * T) - 1) + 1) + L_hθ
  have hC1 : 0 < C + 1 := by
    have hK : 0 < max L_x 1 := lt_of_lt_of_le zero_lt_one (le_max_right L_x 1)
    have hexp : 0 ≤ Real.exp (max L_x 1 * T) - 1 :=
      sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hK.le hsys.T_pos.le))
    have hLθ := hsys.lipschitz_nonneg.2.1; have hLh := hsys.lipschitz_nonneg.2.2.1
    have hLhθ := hsys.lipschitz_nonneg.2.2.2; dsimp [C]; positivity
  obtain ⟨Θ', hΘ', hd⟩ := hΘ₀' (‖paramODEReadout p h x Θ t - paramODEReadout p h x Θ₀ t‖ / (C + 1))
    (div_pos hpos hC1)
  have hlip := hsys.norm_paramODEReadout_sub_le p hp hΘ'.1 hΘ₀_mem htT
  rw [← hΘ'.2 t ht] at hlip; rw [dist_comm, dist_eq_norm] at hd
  have hlt : C * ‖Θ' - Θ₀‖ < ‖paramODEReadout p h x Θ t - paramODEReadout p h x Θ₀ t‖ := calc
    C * ‖Θ' - Θ₀‖ ≤ (C + 1) * ‖Θ' - Θ₀‖ := by nlinarith [norm_nonneg (Θ' - Θ₀)]
    _ < (C + 1) * (‖paramODEReadout p h x Θ t - paramODEReadout p h x Θ₀ t‖ / (C + 1)) :=
      mul_lt_mul_of_pos_left hd hC1
    _ = ‖paramODEReadout p h x Θ t - paramODEReadout p h x Θ₀ t‖ := mul_div_cancel₀ _ hC1.ne'
  linarith

/-- Compactness of `indistinguishableSet` in finite dimensions under `IsLipschitzParamODE`. -/
theorem isCompact_indistinguishableSet (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {Ω_x S_x : Set (EuclideanSpace ℝ ι_x)} {Ω_θ : Set (EuclideanSpace ℝ ι_θ)} {T τ : ℝ}
    {f : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_θ → EuclideanSpace ℝ ι_x}
    {h : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_θ → EuclideanSpace ℝ ι_p}
    {x : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_θ → ℝ → EuclideanSpace ℝ ι_x}
    {L_x L_θ L_h L_hθ : ℝ} (hsys : IsLipschitzParamODE Ω_x S_x Ω_θ T f h x L_x L_θ L_h L_hθ)
    (hτT : τ ≤ T) (Θ : ParamInitLp p ι_x ι_θ) :
    IsCompact (indistinguishableSet p Ω_x Ω_θ h x Θ τ) :=
  (isCompact_paramInitSet p hsys.isClosed_init hsys.isBounded_init hsys.isClosed_param
    hsys.isBounded_param).of_isClosed_subset
    (isClosed_indistinguishableSet p hp hsys hτT Θ) fun _ hΘ' ↦ hΘ'.1

/-- Attainment of the minimum distance `‖Θ - ℰ(Θ', τ)‖ = min_{Θ'' ∈ ℰ(Θ', τ)} ‖Θ - Θ''‖`. -/
theorem exists_mem_indistinguishableSet_dist_eq_infDist (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {Ω_x S_x : Set (EuclideanSpace ℝ ι_x)} {Ω_θ : Set (EuclideanSpace ℝ ι_θ)} {T τ : ℝ}
    {f : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_θ → EuclideanSpace ℝ ι_x}
    {h : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_θ → EuclideanSpace ℝ ι_p}
    {x : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_θ → ℝ → EuclideanSpace ℝ ι_x}
    {L_x L_θ L_h L_hθ : ℝ} (hsys : IsLipschitzParamODE Ω_x S_x Ω_θ T f h x L_x L_θ L_h L_hθ)
    (hτT : τ ≤ T) (Θ : ParamInitLp p ι_x ι_θ) {Θ' : ParamInitLp p ι_x ι_θ}
    (hΘ' : Θ' ∈ paramInitSet p Ω_x Ω_θ) :
    ∃ Θ'' ∈ indistinguishableSet p Ω_x Ω_θ h x Θ' τ,
      ‖Θ - Θ''‖ = Metric.infDist Θ (indistinguishableSet p Ω_x Ω_θ h x Θ' τ) := by
  have hcomp := isCompact_indistinguishableSet p hp hsys hτT Θ'
  obtain ⟨Θ'', hΘ'', hed⟩ :=
    hcomp.exists_infEDist_eq_edist (nonempty_indistinguishableSet hΘ' τ) Θ
  exact ⟨Θ'', hΘ'', by rw [← dist_eq_norm, Metric.infDist, hed, dist_edist]⟩

end IndistinguishableCompact

/-- Generalized lower pseudo-inverse `β†(s) = inf { r ≥ 0 | β(r) ≥ s }`. -/
noncomputable def pseudoInv (β : ℝ → ℝ) (s : ℝ) : ℝ :=
  sInf { r : ℝ | 0 ≤ r ∧ s ≤ β r }

lemma pseudoInv_def (β : ℝ → ℝ) (s : ℝ) :
    pseudoInv β s = sInf { r : ℝ | 0 ≤ r ∧ s ≤ β r } := by rfl

/-- `pseudoInv β s` is always nonnegative (`0 ≤ pseudoInv β s`). -/
theorem pseudoInv_nonneg (β : ℝ → ℝ) (s : ℝ) : 0 ≤ pseudoInv β s := by
  rw [pseudoInv_def]
  rcases Set.eq_empty_or_nonempty { r : ℝ | 0 ≤ r ∧ s ≤ β r } with hemp | hne
  · rw [hemp, Real.sInf_empty]
  · exact le_csInf hne fun r hr ↦ hr.1

/-- For `StrictMonoOn β (Set.Ici 0)` and `0 ≤ r`, `pseudoInv β (β r) = r`. -/
@[simp]
theorem pseudoInv_apply_of_strictMonoOn {β : ℝ → ℝ} (hβ : StrictMonoOn β (Set.Ici 0))
    {r : ℝ} (hr : 0 ≤ r) : pseudoInv β (β r) = r := by
  rw [pseudoInv_def]
  refine le_antisymm (csInf_le ⟨0, fun u hu ↦ hu.1⟩ ⟨hr, le_rfl⟩)
    (le_csInf ⟨r, hr, le_rfl⟩ fun u hu ↦ ?_)
  by_contra hlt; exact not_lt_of_ge hu.2 (hβ hu.1 hr (not_le.mp hlt))

/-- Fundamental inversion inequality for `StrictMonoOn β (Set.Ici 0)`: if `0 ≤ d`, `β d ≤ s`, and
`s` is bounded above by some value of `β` on `[0, ∞)`, then `d ≤ pseudoInv β s`. -/
theorem le_pseudoInv_of_strictMonoOn {β : ℝ → ℝ} (hβ : StrictMonoOn β (Set.Ici 0))
    {d s : ℝ} (hd : 0 ≤ d) (hds : β d ≤ s) (hne : ∃ r ≥ 0, s ≤ β r) :
    d ≤ pseudoInv β s := by
  obtain ⟨r₀, hr₀, hsr₀⟩ := hne
  rw [pseudoInv_def]
  refine le_csInf ⟨r₀, hr₀, hsr₀⟩ fun u hu ↦ ?_
  by_contra hlt; exact not_lt_of_ge (hds.trans hu.2) (hβ hu.1 hd (not_le.mp hlt))

/-- Monotonicity of `pseudoInv β` when `{ r ≥ 0 | s₂ ≤ β r }` is nonempty and `s₁ ≤ s₂`. -/
theorem pseudoInv_mono {β : ℝ → ℝ} {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) (hne : ∃ r ≥ 0, s₂ ≤ β r) :
    pseudoInv β s₁ ≤ pseudoInv β s₂ := by
  obtain ⟨r₀, hr₀, hsr₀⟩ := hne
  exact csInf_le_csInf ⟨0, fun u hu ↦ hu.1⟩ ⟨r₀, hr₀, hsr₀⟩ fun u hu ↦ ⟨hu.1, hs.trans hu.2⟩

/-- Right-continuous upper generalized inverse `inf { r ≥ 0 | s < β r }` valid for merely
non-decreasing functions `MonotoneOn β (Set.Ici 0)` even across flat plateaus. -/
noncomputable def upperPseudoInv (β : ℝ → ℝ) (s : ℝ) : ℝ :=
  sInf { r : ℝ | 0 ≤ r ∧ s < β r }

lemma upperPseudoInv_def (β : ℝ → ℝ) (s : ℝ) :
    upperPseudoInv β s = sInf { r : ℝ | 0 ≤ r ∧ s < β r } := by rfl

/-- Inversion inequality for `MonotoneOn β (Set.Ici 0)` via `upperPseudoInv`. -/
theorem le_upperPseudoInv_of_monotoneOn {β : ℝ → ℝ} (hβ : MonotoneOn β (Set.Ici 0))
    {d s : ℝ} (hd : 0 ≤ d) (hds : β d ≤ s) (hne : ∃ r ≥ 0, s < β r) :
    d ≤ upperPseudoInv β s := by
  obtain ⟨r₀, hr₀, hsr₀⟩ := hne
  rw [upperPseudoInv_def]
  refine le_csInf ⟨r₀, hr₀, hsr₀⟩ fun u hu ↦ ?_
  by_contra hlt; exact not_lt_of_ge ((hβ hu.1 hd (not_le.mp hlt).le).trans hds) hu.2

/-- Pointwise parameter-inferability assumption at `(Θ, τ)` with strictly monotone modulus `β`. -/
def IsParamInferableAt (p : ℝ≥0∞) [Fact (1 ≤ p)] {ι_x ι_θ ι_p : Type*}
    [Fintype ι_x] [Fintype ι_θ] [Fintype ι_p]
    (Ω_x : Set (EuclideanSpace ℝ ι_x)) (Ω_θ : Set (EuclideanSpace ℝ ι_θ))
    (h : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_θ → EuclideanSpace ℝ ι_p)
    (x : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_θ → ℝ → EuclideanSpace ℝ ι_x)
    (τ : ℝ) (Θ : ParamInitLp p ι_x ι_θ) (β : ℝ → ℝ) : Prop :=
  StrictMonoOn β (Set.Ici 0) ∧ (∀ r ≥ 0, 0 ≤ β r) ∧
    ∀ Θ' ∈ paramInitSet p Ω_x Ω_θ,
      β (Metric.infDist Θ (indistinguishableSet p Ω_x Ω_θ h x Θ' τ)) ≤
        supNormIcc 0 τ (fun t ↦ paramODEReadout p h x Θ t - paramODEReadout p h x Θ' t)

@[simp, grind =]
lemma isParamInferableAt_iff {p : ℝ≥0∞} [Fact (1 ≤ p)] {ι_x ι_θ ι_p : Type*}
    [Fintype ι_x] [Fintype ι_θ] [Fintype ι_p]
    {Ω_x : Set (EuclideanSpace ℝ ι_x)} {Ω_θ : Set (EuclideanSpace ℝ ι_θ)}
    {h : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_θ → EuclideanSpace ℝ ι_p}
    {x : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_θ → ℝ → EuclideanSpace ℝ ι_x}
    {τ : ℝ} {Θ : ParamInitLp p ι_x ι_θ} {β : ℝ → ℝ} :
    IsParamInferableAt p Ω_x Ω_θ h x τ Θ β ↔
      StrictMonoOn β (Set.Ici 0) ∧ (∀ r ≥ 0, 0 ≤ β r) ∧
        ∀ Θ' ∈ paramInitSet p Ω_x Ω_θ,
          β (Metric.infDist Θ (indistinguishableSet p Ω_x Ω_θ h x Θ' τ)) ≤
            supNormIcc 0 τ (fun t ↦ paramODEReadout p h x Θ t - paramODEReadout p h x Θ' t) :=
  Iff.rfl

/-- Global parameter-inferability assumption across all `Θ ∈ paramInitSet p Ω_x Ω_θ` on `[0, τ]`. -/
def IsParamInferableOn (p : ℝ≥0∞) [Fact (1 ≤ p)] {ι_x ι_θ ι_p : Type*}
    [Fintype ι_x] [Fintype ι_θ] [Fintype ι_p]
    (Ω_x : Set (EuclideanSpace ℝ ι_x)) (Ω_θ : Set (EuclideanSpace ℝ ι_θ))
    (h : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_θ → EuclideanSpace ℝ ι_p)
    (x : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_θ → ℝ → EuclideanSpace ℝ ι_x)
    (τ : ℝ) (β : ParamInitLp p ι_x ι_θ → ℝ → ℝ) : Prop :=
  ∀ Θ ∈ paramInitSet p Ω_x Ω_θ, IsParamInferableAt p Ω_x Ω_θ h x τ Θ (β Θ)

@[simp, grind =]
lemma isParamInferableOn_iff {p : ℝ≥0∞} [Fact (1 ≤ p)] {ι_x ι_θ ι_p : Type*}
    [Fintype ι_x] [Fintype ι_θ] [Fintype ι_p]
    {Ω_x : Set (EuclideanSpace ℝ ι_x)} {Ω_θ : Set (EuclideanSpace ℝ ι_θ)}
    {h : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_θ → EuclideanSpace ℝ ι_p}
    {x : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_θ → ℝ → EuclideanSpace ℝ ι_x}
    {τ : ℝ} {β : ParamInitLp p ι_x ι_θ → ℝ → ℝ} :
    IsParamInferableOn p Ω_x Ω_θ h x τ β ↔
      ∀ Θ ∈ paramInitSet p Ω_x Ω_θ, IsParamInferableAt p Ω_x Ω_θ h x τ Θ (β Θ) := Iff.rfl

/-! ### 2. Scaling Regularity, Parametrization Classes, and Looseness Bounds -/

/-- Worst-case supremum approximation error across clusters `1 ≤ k ≤ N` on `[0, τ]`. -/
noncomputable def maxClusterSupErr {ι_p : Type*} (N : ℕ) (τ : ℝ)
    (F : ℕ → EuclideanSpace ℝ ι_p → ℝ) (cHat : ℝ → ℕ → ℝ) (v : ℝ → EuclideanSpace ℝ ι_p) : ℝ :=
  sSup ((fun k ↦ supNormIcc 0 τ (fun t ↦ F k (v t) - cHat t k)) '' (Finset.Icc 1 N : Set ℕ))

lemma maxClusterSupErr_def {ι_p : Type*} (N : ℕ) (τ : ℝ)
    (F : ℕ → EuclideanSpace ℝ ι_p → ℝ) (cHat : ℝ → ℕ → ℝ) (v : ℝ → EuclideanSpace ℝ ι_p) :
    maxClusterSupErr N τ F cHat v =
      sSup ((fun k ↦ supNormIcc 0 τ (fun t ↦ F k (v t) - cHat t k)) ''
        (Finset.Icc 1 N : Set ℕ)) := by rfl

/-- Each cluster's supremum error on `[0, τ]` is bounded by `maxClusterSupErr N τ F cHat v`. -/
theorem supNormIcc_le_maxClusterSupErr {ι_p : Type*} {N k : ℕ} (hk : k ∈ Finset.Icc 1 N)
    (τ : ℝ) (F : ℕ → EuclideanSpace ℝ ι_p → ℝ) (cHat : ℝ → ℕ → ℝ)
    (v : ℝ → EuclideanSpace ℝ ι_p) :
    supNormIcc 0 τ (fun t ↦ F k (v t) - cHat t k) ≤ maxClusterSupErr N τ F cHat v :=
  le_csSup ((Finset.finite_toSet (Finset.Icc 1 N)).image _).bddAbove ⟨k, hk, rfl⟩

/-- Upper-bound characterization of `maxClusterSupErr` when `1 ≤ N`. -/
theorem maxClusterSupErr_le_iff {ι_p : Type*} {N : ℕ} (hN : 1 ≤ N) {τ C : ℝ}
    (F : ℕ → EuclideanSpace ℝ ι_p → ℝ) (cHat : ℝ → ℕ → ℝ) (v : ℝ → EuclideanSpace ℝ ι_p) :
    maxClusterSupErr N τ F cHat v ≤ C ↔
      ∀ k ∈ Finset.Icc 1 N, supNormIcc 0 τ (fun t ↦ F k (v t) - cHat t k) ≤ C := by
  have hne : ((fun k ↦ supNormIcc 0 τ (fun t ↦ F k (v t) - cHat t k)) ''
      (Finset.Icc 1 N : Set ℕ)).Nonempty :=
    ⟨_, 1, Finset.mem_Icc.mpr ⟨le_rfl, hN⟩, rfl⟩
  rw [maxClusterSupErr_def, csSup_le_iff ((Finset.finite_toSet _).image _).bddAbove hne]
  simp only [Set.mem_image, Finset.mem_coe, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]

/-- Set `𝒫(ℋ_τ)` of best parametrizations in `ℋ_τ` minimizing `maxClusterSupErr N τ F cHat`. -/
def bestParamSet {ι_p : Type*} (H : Set (ℝ → EuclideanSpace ℝ ι_p)) (N : ℕ) (τ : ℝ)
    (F : ℕ → EuclideanSpace ℝ ι_p → ℝ) (cHat : ℝ → ℕ → ℝ) : Set (ℝ → EuclideanSpace ℝ ι_p) :=
  { q ∈ H | ∀ v ∈ H, maxClusterSupErr N τ F cHat q ≤ maxClusterSupErr N τ F cHat v }

@[simp, grind =]
lemma mem_bestParamSet_iff {ι_p : Type*} {H : Set (ℝ → EuclideanSpace ℝ ι_p)} {N : ℕ} {τ : ℝ}
    {F : ℕ → EuclideanSpace ℝ ι_p → ℝ} {cHat : ℝ → ℕ → ℝ} {q : ℝ → EuclideanSpace ℝ ι_p} :
    q ∈ bestParamSet H N τ F cHat ↔
      q ∈ H ∧ ∀ v ∈ H, maxClusterSupErr N τ F cHat q ≤ maxClusterSupErr N τ F cHat v := Iff.rfl

/-- Optimal error invariance: any two elements of `bestParamSet H N τ F cHat` achieve the exact
same worst-cluster error `maxClusterSupErr N τ F cHat`. -/
theorem maxClusterSupErr_eq_of_mem_bestParamSet {ι_p : Type*}
    {H : Set (ℝ → EuclideanSpace ℝ ι_p)} {N : ℕ} {τ : ℝ}
    {F : ℕ → EuclideanSpace ℝ ι_p → ℝ} {cHat : ℝ → ℕ → ℝ}
    {q₁ q₂ : ℝ → EuclideanSpace ℝ ι_p} (hq₁ : q₁ ∈ bestParamSet H N τ F cHat)
    (hq₂ : q₂ ∈ bestParamSet H N τ F cHat) :
    maxClusterSupErr N τ F cHat q₁ = maxClusterSupErr N τ F cHat q₂ :=
  le_antisymm (hq₁.2 q₂ hq₂.1) (hq₂.2 q₁ hq₁.1)

/-- Optimal worst-case cluster error `ε_opt`: `maxClusterSupErr N T F cHat q = ε_opt` for
`q ∈ 𝒫(ℋ_T)` (with `P_T` nonempty). -/
def IsOptimalClusterError {ι_p : Type*} (P_T : Set (ℝ → EuclideanSpace ℝ ι_p)) (N : ℕ) (T : ℝ)
    (F : ℕ → EuclideanSpace ℝ ι_p → ℝ) (cHat : ℝ → ℕ → ℝ) (ε_opt : ℝ) : Prop :=
  P_T.Nonempty ∧ ∀ q ∈ P_T, maxClusterSupErr N T F cHat q = ε_opt

@[simp, grind =]
lemma isOptimalClusterError_iff {ι_p : Type*} {P_T : Set (ℝ → EuclideanSpace ℝ ι_p)} {N : ℕ}
    {T : ℝ} {F : ℕ → EuclideanSpace ℝ ι_p → ℝ} {cHat : ℝ → ℕ → ℝ} {ε_opt : ℝ} :
    IsOptimalClusterError P_T N T F cHat ε_opt ↔
      P_T.Nonempty ∧ ∀ q ∈ P_T, maxClusterSupErr N T F cHat q = ε_opt := Iff.rfl

section ScalingRegularity

variable {ι_p : Type*} [Fintype ι_p]

/-- Uniform Lipschitz regularity of the scaling map `F(k, ·)` with Lipschitz constant `L_p`
uniform across all cluster sizes `k : ℕ`. -/
def IsUniformClusterLipschitz (F : ℕ → EuclideanSpace ℝ ι_p → ℝ) (L_p : ℝ) : Prop :=
  0 ≤ L_p ∧ ∀ (k : ℕ) (q₁ q₂ : EuclideanSpace ℝ ι_p), |F k q₁ - F k q₂| ≤ L_p * ‖q₁ - q₂‖

@[simp, grind =]
lemma isUniformClusterLipschitz_iff {F : ℕ → EuclideanSpace ℝ ι_p → ℝ} {L_p : ℝ} :
    IsUniformClusterLipschitz F L_p ↔
      0 ≤ L_p ∧ ∀ (k : ℕ) (q₁ q₂ : EuclideanSpace ℝ ι_p), |F k q₁ - F k q₂| ≤ L_p * ‖q₁ - q₂‖ :=
  Iff.rfl

/-- Continuous dependence of `F k ∘ q` when `IsUniformClusterLipschitz F L_p` holds. -/
theorem IsUniformClusterLipschitz.continuousOn_comp
    {F : ℕ → EuclideanSpace ℝ ι_p → ℝ} {L_p a b : ℝ} (hF : IsUniformClusterLipschitz F L_p)
    (k : ℕ) {q : ℝ → EuclideanSpace ℝ ι_p} (hq : ContinuousOn q (Set.Icc a b)) :
    ContinuousOn (fun t ↦ F k (q t)) (Set.Icc a b) := by
  rw [Metric.continuousOn_iff]
  intro t ht ε hε
  rcases le_or_gt L_p 0 with hLp0 | hLp_pos
  · have hLp_eq : L_p = 0 := le_antisymm hLp0 hF.1
    refine ⟨1, zero_lt_one, fun s hs _ ↦ ?_⟩
    have h0 := hF.2 k (q s) (q t); rw [hLp_eq, zero_mul] at h0
    rw [Real.dist_eq]; exact lt_of_le_of_lt h0 hε
  · obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousOn_iff.mp hq t ht (ε / L_p) (div_pos hε hLp_pos)
    refine ⟨δ, hδ_pos, fun s hs hst ↦ ?_⟩
    rw [Real.dist_eq]; have hdist := hδ s hs hst; rw [dist_eq_norm] at hdist
    exact lt_of_le_of_lt (hF.2 k (q s) (q t))
      ((mul_lt_mul_of_pos_left hdist hLp_pos).trans_eq (mul_div_cancel₀ ε hLp_pos.ne'))

/-- Extrapolation looseness bound `Δ_τ`: `supNormIcc 0 τ (p' - p'') ≤ Δ_τ` for all
`p' ∈ 𝒫(ℋ_τ)` and `p'' ∈ 𝒫(ℋ_T)`. -/
def IsExtrapolationDelta (P_τ P_T : Set (ℝ → EuclideanSpace ℝ ι_p)) (τ Δ_τ : ℝ) : Prop :=
  0 ≤ Δ_τ ∧ ∀ q₁ ∈ P_τ, ∀ q₂ ∈ P_T, supNormIcc 0 τ (fun t ↦ q₁ t - q₂ t) ≤ Δ_τ

@[simp, grind =]
lemma isExtrapolationDelta_iff {P_τ P_T : Set (ℝ → EuclideanSpace ℝ ι_p)} {τ Δ_τ : ℝ} :
    IsExtrapolationDelta P_τ P_T τ Δ_τ ↔
      0 ≤ Δ_τ ∧ ∀ q₁ ∈ P_τ, ∀ q₂ ∈ P_T, supNormIcc 0 τ (fun t ↦ q₁ t - q₂ t) ≤ Δ_τ := Iff.rfl

end ScalingRegularity

/-- Exact ODE-generated parametrization class `ℋ_τ` consisting of continuous parameter trajectories
realizable on `[0, τ]` as `paramODEReadout p h x Θ` for some `Θ ∈ Ω`. -/
def exactParamClass (p : ℝ≥0∞) {ι_x ι_θ ι_p : Type*}
    (Ω_x : Set (EuclideanSpace ℝ ι_x)) (Ω_θ : Set (EuclideanSpace ℝ ι_θ))
    (h : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_θ → EuclideanSpace ℝ ι_p)
    (x : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_θ → ℝ → EuclideanSpace ℝ ι_x) (τ : ℝ) :
    Set (ℝ → EuclideanSpace ℝ ι_p) :=
  { q | ContinuousOn q (Set.Icc 0 τ) ∧
    ∃ Θ ∈ paramInitSet p Ω_x Ω_θ, ∀ t ∈ Set.Icc 0 τ, q t = paramODEReadout p h x Θ t }

@[simp, grind =]
lemma mem_exactParamClass_iff {p : ℝ≥0∞} {ι_x ι_θ ι_p : Type*}
    {Ω_x : Set (EuclideanSpace ℝ ι_x)} {Ω_θ : Set (EuclideanSpace ℝ ι_θ)}
    {h : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_θ → EuclideanSpace ℝ ι_p}
    {x : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_θ → ℝ → EuclideanSpace ℝ ι_x}
    {τ : ℝ} {q : ℝ → EuclideanSpace ℝ ι_p} :
    q ∈ exactParamClass p Ω_x Ω_θ h x τ ↔ ContinuousOn q (Set.Icc 0 τ) ∧
      ∃ Θ ∈ paramInitSet p Ω_x Ω_θ, ∀ t ∈ Set.Icc 0 τ, q t = paramODEReadout p h x Θ t := Iff.rfl

/-- Indistinguishability extrapolation bound `γ_τ`: any two parameter tuples `Θ' ∈ Ω` and
`Θ'' ∈ ℰ(Θ', τ)` agreeing on `[0, τ]` diverge by at most `γ_τ` on `[0, T]`. -/
def IsIndistinguishableGamma (p : ℝ≥0∞) {ι_x ι_θ ι_p : Type*} [Fintype ι_p]
    (Ω_x : Set (EuclideanSpace ℝ ι_x)) (Ω_θ : Set (EuclideanSpace ℝ ι_θ))
    (h : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_θ → EuclideanSpace ℝ ι_p)
    (x : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_θ → ℝ → EuclideanSpace ℝ ι_x)
    (τ T γ_τ : ℝ) : Prop :=
  0 ≤ γ_τ ∧ ∀ Θ₁ ∈ paramInitSet p Ω_x Ω_θ,
    ∀ Θ₂ ∈ indistinguishableSet p Ω_x Ω_θ h x Θ₁ τ,
      supNormIcc 0 T (fun t ↦ paramODEReadout p h x Θ₁ t - paramODEReadout p h x Θ₂ t) ≤ γ_τ

@[simp, grind =]
lemma isIndistinguishableGamma_iff {p : ℝ≥0∞} {ι_x ι_θ ι_p : Type*} [Fintype ι_p]
    {Ω_x : Set (EuclideanSpace ℝ ι_x)} {Ω_θ : Set (EuclideanSpace ℝ ι_θ)}
    {h : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_θ → EuclideanSpace ℝ ι_p}
    {x : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_θ → ℝ → EuclideanSpace ℝ ι_x}
    {τ T γ_τ : ℝ} :
    IsIndistinguishableGamma p Ω_x Ω_θ h x τ T γ_τ ↔
      0 ≤ γ_τ ∧ ∀ Θ₁ ∈ paramInitSet p Ω_x Ω_θ,
        ∀ Θ₂ ∈ indistinguishableSet p Ω_x Ω_θ h x Θ₁ τ,
          supNormIcc 0 T (fun t ↦ paramODEReadout p h x Θ₁ t - paramODEReadout p h x Θ₂ t) ≤ γ_τ :=
  Iff.rfl

/-- Approximation looseness bound `δ_τ`: for every `q ∈ 𝒫(ℋ_T)` there exists `Θ ∈ Ω` whose readout
approximates `q` within `δ_τ` on `[0, τ]`. -/
def IsApproxLooseness (p : ℝ≥0∞) {ι_x ι_θ ι_p : Type*} [Fintype ι_p]
    (Ω_x : Set (EuclideanSpace ℝ ι_x)) (Ω_θ : Set (EuclideanSpace ℝ ι_θ))
    (h : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_θ → EuclideanSpace ℝ ι_p)
    (x : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_θ → ℝ → EuclideanSpace ℝ ι_x)
    (P_T : Set (ℝ → EuclideanSpace ℝ ι_p)) (τ δ_τ : ℝ) : Prop :=
  0 ≤ δ_τ ∧ ∀ q ∈ P_T, ∃ Θ ∈ paramInitSet p Ω_x Ω_θ,
    supNormIcc 0 τ (fun t ↦ q t - paramODEReadout p h x Θ t) ≤ δ_τ

@[simp, grind =]
lemma isApproxLooseness_iff {p : ℝ≥0∞} {ι_x ι_θ ι_p : Type*} [Fintype ι_p]
    {Ω_x : Set (EuclideanSpace ℝ ι_x)} {Ω_θ : Set (EuclideanSpace ℝ ι_θ)}
    {h : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_θ → EuclideanSpace ℝ ι_p}
    {x : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_θ → ℝ → EuclideanSpace ℝ ι_x}
    {P_T : Set (ℝ → EuclideanSpace ℝ ι_p)} {τ δ_τ : ℝ} :
    IsApproxLooseness p Ω_x Ω_θ h x P_T τ δ_τ ↔
      0 ≤ δ_τ ∧ ∀ q ∈ P_T, ∃ Θ ∈ paramInitSet p Ω_x Ω_θ,
        supNormIcc 0 τ (fun t ↦ q t - paramODEReadout p h x Θ t) ≤ δ_τ := Iff.rfl

section ParamClasses

variable {ι_x ι_θ ι_p : Type*} [Fintype ι_x] [Fintype ι_θ] [Fintype ι_p]

/-- Derivative-bounded $C^1$ parametrization class `ℋ_τ` with derivative norm bounded by
`L_h * sup_{(x, θ) ∈ S_x × Ω_θ} ‖f x θ‖` on `[0, τ]`. -/
def derivBoundedParamClass
    (S_x : Set (EuclideanSpace ℝ ι_x)) (Ω_θ : Set (EuclideanSpace ℝ ι_θ))
    (f : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_θ → EuclideanSpace ℝ ι_x)
    (L_h τ : ℝ) : Set (ℝ → EuclideanSpace ℝ ι_p) :=
  { q | ∃ q' : ℝ → EuclideanSpace ℝ ι_p, ContinuousOn q' (Set.Icc 0 τ) ∧
    (∀ t ∈ Set.Icc 0 τ, HasDerivWithinAt q (q' t) (Set.Icc 0 τ) t) ∧
    ∀ t ∈ Set.Icc 0 τ, ‖q' t‖ ≤ L_h * sSup ((fun z : _ × _ ↦ ‖f z.1 z.2‖) '' (S_x ×ˢ Ω_θ)) }

/-- Any differentiable ODE readout `q(t) = paramODEReadout p h x Θ t` on `[0, τ]` (`0 < τ ≤ T`)
belongs to `derivBoundedParamClass` whenever `f` is bounded on `S_x × Ω_θ`. -/
theorem mem_derivBoundedParamClass_of_hasDerivWithinAt (p : ℝ≥0∞)
    {Ω_x S_x : Set (EuclideanSpace ℝ ι_x)} {Ω_θ : Set (EuclideanSpace ℝ ι_θ)} {T τ : ℝ}
    {f : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_θ → EuclideanSpace ℝ ι_x}
    {h : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_θ → EuclideanSpace ℝ ι_p}
    {x : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_θ → ℝ → EuclideanSpace ℝ ι_x}
    {L_x L_θ L_h L_hθ : ℝ} (hsys : IsLipschitzParamODE Ω_x S_x Ω_θ T f h x L_x L_θ L_h L_hθ)
    (hτ0 : 0 < τ) (hτT : τ ≤ T)
    (hf_bdd : BddAbove ((fun z : _ × _ ↦ ‖f z.1 z.2‖) '' (S_x ×ˢ Ω_θ)))
    {Θ : ParamInitLp p ι_x ι_θ} (hΘ : Θ ∈ paramInitSet p Ω_x Ω_θ)
    {q' : ℝ → EuclideanSpace ℝ ι_p} (hq'_cont : ContinuousOn q' (Set.Icc 0 τ))
    (hq' : ∀ t ∈ Set.Icc 0 τ,
      HasDerivWithinAt (paramODEReadout p h x Θ) (q' t) (Set.Icc 0 τ) t) :
    paramODEReadout p h x Θ ∈ derivBoundedParamClass S_x Ω_θ f L_h τ := by
  refine ⟨q', hq'_cont, hq', fun t ht ↦ ?_⟩
  have htT : t ∈ Set.Icc 0 T := ⟨ht.1, ht.2.trans hτT⟩
  have hΘ_mem := mem_paramInitSet_iff.mp hΘ
  have hx := hsys.traj_spec hΘ_mem.1 hΘ_mem.2
  have hxt_d : HasDerivWithinAt (x Θ.fst Θ.snd) (f (x Θ.fst Θ.snd t) Θ.snd) (Set.Icc 0 τ) t :=
    (hx.2.2 t htT).mono (Set.Icc_subset_Icc_right hτT)
  have hLh_nn := hsys.lipschitz_nonneg.2.2.1
  have hBound : ‖q' t‖ ≤ L_h * ‖f (x Θ.fst Θ.snd t) Θ.snd‖ := by
    by_contra hgt; push Not at hgt
    let ε := (‖q' t‖ - L_h * ‖f (x Θ.fst Θ.snd t) Θ.snd‖) / (2 * (L_h + 1))
    have hε : 0 < ε := div_pos (sub_pos.mpr hgt) (by positivity)
    obtain ⟨δ_q, hδ_q, hlim_q⟩ :=
      Metric.tendsto_nhdsWithin_nhds.mp (hasDerivWithinAt_iff_tendsto.mp (hq' t ht)) ε hε
    obtain ⟨δ_x, hδ_x, hlim_x⟩ :=
      Metric.tendsto_nhdsWithin_nhds.mp (hasDerivWithinAt_iff_tendsto.mp hxt_d) ε hε
    let δ := min δ_q δ_x
    have hδ : 0 < δ := lt_min hδ_q hδ_x
    obtain ⟨s, hsIcc, hpos_st, hlt_st⟩ :
        ∃ s ∈ Set.Icc 0 τ, 0 < ‖s - t‖ ∧ dist s t < δ := by
      rcases lt_or_eq_of_le ht.2 with hlt | rfl
      · let s := min (t + δ / 2) τ
        have hts : t < s := lt_min (by linarith) hlt
        refine ⟨s, ⟨by linarith [ht.1], min_le_right _ _⟩,
          norm_sub_pos_iff.mpr hts.ne', ?_⟩
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hts)]; linarith [min_le_left (t + δ / 2) τ]
      · let s := max (t - δ / 2) 0
        have hst : s < t := max_lt (by linarith) hτ0
        refine ⟨s, ⟨le_max_right _ _, max_le (by linarith) hτ0.le⟩,
          norm_sub_pos_iff.mpr hst.ne, ?_⟩
        rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hst)]
        linarith [le_max_left (t - δ / 2) 0]
    have hq_err := hlim_q hsIcc (hlt_st.trans_le (min_le_left _ _))
    have hx_err := hlim_x hsIcc (hlt_st.trans_le (min_le_right _ _))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hq_err hx_err
    have hq_mul : ‖paramODEReadout p h x Θ s - paramODEReadout p h x Θ t - (s - t) • q' t‖ <
        ε * ‖s - t‖ := by
      have h := mul_lt_mul_of_pos_left hq_err hpos_st
      rwa [← mul_assoc, mul_inv_cancel₀ hpos_st.ne', one_mul, mul_comm] at h
    have hx_mul : ‖x Θ.fst Θ.snd s - x Θ.fst Θ.snd t - (s - t) • f (x Θ.fst Θ.snd t) Θ.snd‖ <
        ε * ‖s - t‖ := by
      have h := mul_lt_mul_of_pos_left hx_err hpos_st
      rwa [← mul_assoc, mul_inv_cancel₀ hpos_st.ne', one_mul, mul_comm] at h
    have hsT : s ∈ Set.Icc 0 T := ⟨hsIcc.1, hsIcc.2.trans hτT⟩
    have hhlip : ‖paramODEReadout p h x Θ s - paramODEReadout p h x Θ t‖ ≤
        L_h * ‖x Θ.fst Θ.snd s - x Θ.fst Θ.snd t‖ := by
      simpa only [paramODEReadout_apply] using
        hsys.norm_readout_sub_left_le (hx.2.1 s hsT) (hx.2.1 t htT) hΘ_mem.2
    have h1 : ‖s - t‖ * ‖q' t‖ ≤
        ‖paramODEReadout p h x Θ s - paramODEReadout p h x Θ t‖ + ε * ‖s - t‖ := by
      have htri : ‖(s - t) • q' t‖ ≤
          ‖paramODEReadout p h x Θ s - paramODEReadout p h x Θ t‖ +
          ‖paramODEReadout p h x Θ s - paramODEReadout p h x Θ t - (s - t) • q' t‖ := by
        simpa [sub_sub_cancel] using
          norm_sub_le (paramODEReadout p h x Θ s - paramODEReadout p h x Θ t)
            (paramODEReadout p h x Θ s - paramODEReadout p h x Θ t - (s - t) • q' t)
      rw [norm_smul] at htri; linarith
    have h2 : ‖x Θ.fst Θ.snd s - x Θ.fst Θ.snd t‖ ≤
        ‖s - t‖ * ‖f (x Θ.fst Θ.snd t) Θ.snd‖ + ε * ‖s - t‖ := by
      have htri := norm_sub_norm_le (x Θ.fst Θ.snd s - x Θ.fst Θ.snd t)
        ((s - t) • f (x Θ.fst Θ.snd t) Θ.snd)
      rw [norm_smul] at htri; linarith
    have h3 : ‖s - t‖ * ‖q' t‖ ≤
        (L_h * (‖f (x Θ.fst Θ.snd t) Θ.snd‖ + ε) + ε) * ‖s - t‖ := calc
      ‖s - t‖ * ‖q' t‖ ≤ L_h * ‖x Θ.fst Θ.snd s - x Θ.fst Θ.snd t‖ + ε * ‖s - t‖ :=
        h1.trans (add_le_add_left hhlip _)
      _ ≤ L_h * (‖s - t‖ * ‖f (x Θ.fst Θ.snd t) Θ.snd‖ + ε * ‖s - t‖) + ε * ‖s - t‖ :=
        add_le_add_left (mul_le_mul_of_nonneg_left h2 hLh_nn) _
      _ = (L_h * (‖f (x Θ.fst Θ.snd t) Θ.snd‖ + ε) + ε) * ‖s - t‖ := by ring
    have h4 : ‖q' t‖ ≤ L_h * (‖f (x Θ.fst Θ.snd t) Θ.snd‖ + ε) + ε :=
      le_of_mul_le_mul_right (by rwa [mul_comm ‖s - t‖] at h3) hpos_st
    have hdef : (L_h + 1) * ε = (‖q' t‖ - L_h * ‖f (x Θ.fst Θ.snd t) Θ.snd‖) / 2 := by
      dsimp [ε]; field_simp [show (2 * (L_h + 1)) ≠ 0 by positivity]
    linarith
  exact hBound.trans (mul_le_mul_of_nonneg_left
    (le_csSup hf_bdd ⟨(x Θ.fst Θ.snd t, Θ.snd), ⟨hx.2.1 t htT, hΘ_mem.2⟩, rfl⟩)
    hLh_nn)

/-- Compactness guarantees that `bestParamSet (exactParamClass ...)` is nonempty whenever
`1 ≤ N`, `0 ≤ τ ≤ T`, `Ω_x` and `Ω_θ` are nonempty, and `cHat` is continuous on `[0, τ]`. -/
theorem nonempty_bestParamSet_exactParamClass (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {Ω_x S_x : Set (EuclideanSpace ℝ ι_x)} {Ω_θ : Set (EuclideanSpace ℝ ι_θ)} {N : ℕ}
    (hN : 1 ≤ N) {T τ : ℝ} (hτ0 : 0 ≤ τ) (hτT : τ ≤ T)
    {f : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_θ → EuclideanSpace ℝ ι_x}
    {h : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_θ → EuclideanSpace ℝ ι_p}
    {x : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_θ → ℝ → EuclideanSpace ℝ ι_x}
    {L_x L_θ L_h L_hθ L_p : ℝ} (hsys : IsLipschitzParamODE Ω_x S_x Ω_θ T f h x L_x L_θ L_h L_hθ)
    (hΩx_ne : Ω_x.Nonempty) (hΩθ_ne : Ω_θ.Nonempty)
    {F : ℕ → EuclideanSpace ℝ ι_p → ℝ} (hF : IsUniformClusterLipschitz F L_p)
    {cHat : ℝ → ℕ → ℝ}
    (hcHat : ∀ k ∈ Finset.Icc 1 N, ContinuousOn (fun t ↦ cHat t k) (Set.Icc 0 τ)) :
    (bestParamSet (exactParamClass p Ω_x Ω_θ h x τ) N τ F cHat).Nonempty := by
  let Ω := paramInitSet p Ω_x Ω_θ
  have hΩ_comp : IsCompact Ω := isCompact_paramInitSet p hsys.isClosed_init hsys.isBounded_init
    hsys.isClosed_param hsys.isBounded_param
  obtain ⟨x₀, hx₀⟩ := hΩx_ne; obtain ⟨θ₀, hθ₀⟩ := hΩθ_ne
  have hΩ_ne : Ω.Nonempty := ⟨WithLp.toLp p (x₀, θ₀), mem_paramInitSet_iff.mpr ⟨hx₀, hθ₀⟩⟩
  let φ : ParamInitLp p ι_x ι_θ → ℝ := fun Θ ↦
    maxClusterSupErr N τ F cHat (paramODEReadout p h x Θ)
  have hφ_cont : ContinuousOn φ Ω := by
    let C_Θ : ℝ := L_h * (((max L_x 1 + L_θ) / max L_x 1) *
      (Real.exp (max L_x 1 * T) - 1) + 1) + L_hθ
    have hle : ∀ Θa ∈ Ω, ∀ Θb ∈ Ω, φ Θa - φ Θb ≤ (L_p * C_Θ) * ‖Θa - Θb‖ := by
      intro Θa hΘa Θb hΘb
      rw [sub_le_iff_le_add, maxClusterSupErr_le_iff hN]
      intro k hk
      have hca : ContinuousOn (fun t ↦ F k (paramODEReadout p h x Θa t) - cHat t k)
          (Set.Icc 0 τ) :=
        (hF.continuousOn_comp k
          ((hsys.continuousOn_paramODEReadout p hΘa).mono (Set.Icc_subset_Icc_right hτT))).sub
          (hcHat k hk)
      have hcb : ContinuousOn (fun t ↦ F k (paramODEReadout p h x Θb t) - cHat t k)
          (Set.Icc 0 τ) :=
        (hF.continuousOn_comp k
          ((hsys.continuousOn_paramODEReadout p hΘb).mono (Set.Icc_subset_Icc_right hτT))).sub
          (hcHat k hk)
      refine (supNormIcc_le_iff hτ0 hca).mpr fun t ht ↦ ?_
      have htri : |F k (paramODEReadout p h x Θa t) - cHat t k| ≤
          |F k (paramODEReadout p h x Θa t) - F k (paramODEReadout p h x Θb t)| +
          |F k (paramODEReadout p h x Θb t) - cHat t k| := abs_sub_le _ _ _
      have hF_step := (hF.2 k _ _).trans (mul_le_mul_of_nonneg_left
        (hsys.norm_paramODEReadout_sub_le p hp hΘa hΘb ⟨ht.1, ht.2.trans hτT⟩) hF.1)
      have hb_norm : |F k (paramODEReadout p h x Θb t) - cHat t k| ≤
          supNormIcc 0 τ (fun s ↦ F k (paramODEReadout p h x Θb s) - cHat s k) := by
        simpa [Real.norm_eq_abs] using norm_le_supNormIcc hcb ht
      have hb_le : |F k (paramODEReadout p h x Θb t) - cHat t k| ≤ φ Θb :=
        hb_norm.trans (supNormIcc_le_maxClusterSupErr hk τ F cHat _)
      rw [Real.norm_eq_abs]; linarith
    rw [Metric.continuousOn_iff]
    intro Θ₁ hΘ₁ ε hε
    let M := L_p * C_Θ + 1
    have hM : 0 < M := by
      have hK : 0 < max L_x 1 := lt_of_lt_of_le zero_lt_one (le_max_right L_x 1)
      have hexp : 0 ≤ Real.exp (max L_x 1 * T) - 1 :=
        sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hK.le hsys.T_pos.le))
      have hLθ := hsys.lipschitz_nonneg.2.1; have hLh := hsys.lipschitz_nonneg.2.2.1
      have hLhθ := hsys.lipschitz_nonneg.2.2.2; have hLp := hF.1
      dsimp [M, C_Θ]; positivity
    refine ⟨ε / M, div_pos hε hM, fun Θ₂ hΘ₂ hd ↦ ?_⟩
    rw [Real.dist_eq]; rw [dist_eq_norm] at hd
    have hLip : |φ Θ₂ - φ Θ₁| ≤ (L_p * C_Θ) * ‖Θ₂ - Θ₁‖ :=
      abs_sub_le_iff.mpr ⟨hle Θ₂ hΘ₂ Θ₁ hΘ₁, by simpa [norm_sub_rev] using hle Θ₁ hΘ₁ Θ₂ hΘ₂⟩
    calc
      |φ Θ₂ - φ Θ₁| ≤ (L_p * C_Θ) * ‖Θ₂ - Θ₁‖ := hLip
      _ ≤ M * ‖Θ₂ - Θ₁‖ := by dsimp [M]; nlinarith [norm_nonneg (Θ₂ - Θ₁)]
      _ < M * (ε / M) := mul_lt_mul_of_pos_left hd hM
      _ = ε := mul_div_cancel₀ ε hM.ne'
  obtain ⟨Θ_min, hΘ_min, hmin⟩ := hΩ_comp.exists_isMinOn hΩ_ne hφ_cont
  refine ⟨paramODEReadout p h x Θ_min, ⟨⟨(hsys.continuousOn_paramODEReadout p hΘ_min).mono
    (Set.Icc_subset_Icc_right hτT), Θ_min, hΘ_min, fun _ _ ↦ rfl⟩, ?_⟩⟩
  rintro v ⟨_, Θ', hΘ', hv_eq⟩
  have heq : maxClusterSupErr N τ F cHat v = φ Θ' := by
    dsimp [φ, maxClusterSupErr]
    refine congrArg sSup (Set.image_congr fun k _ ↦ ?_)
    exact supNormIcc_congr fun t ht ↦ by rw [hv_eq t ht]
  rw [heq]; exact isMinOn_iff.mp hmin Θ' hΘ'

end ParamClasses

end Papers.arxiv_2312_06857
