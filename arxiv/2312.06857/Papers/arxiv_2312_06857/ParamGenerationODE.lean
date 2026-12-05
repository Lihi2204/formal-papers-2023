module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitrii Lukashevich, Ivan Tyukin, Nikolay
   Brilliantov, "Knowledge-Informed Neuro-Integrators for Aggregation Kinetics",
   arXiv:2312.06857 (v1), https://arxiv.org/abs/2312.06857. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (Section 5, https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Analysis.ODE.Gronwall

/-!
# Parameter-Generation ODE Systems and Gronwall Perturbation Estimates

This module formalizes the general dimensionality-reduction framework of Section II.C and
Assumption 1 of Appendix B in
`arXiv:2312.06857v1` under standard Lean axioms:

1. **Compact-interval supremum norm and $L^p$ state-parameter product spaces**: `supNormIcc`
   (`\|\psi\|_{\infty,[a,b]}`), maximum attainment on compact intervals, congruence and triangle
   inequalities, and `ParamInitLp` unifying the Euclidean product space `ParamInitEuclid` (`p = 2`)
   and additive product space `ParamInitL1` (`p = 1`).
2. **Scaling approximations and parameter-generation ODE systems**:
   `IsScalingParamApproxOn`, `paramODEReadout`, `IsLipschitzParamODE`, compact-interval trajectory
   uniqueness, Gronwall state-perturbation bounds via shifted trajectories, and uniform parameter
   Lipschitz continuity of `paramODEReadout`.

## Main declarations

* `Papers.arxiv_2312_06857.supNormIcc`, `Papers.arxiv_2312_06857.ParamInitLp`,
  `Papers.arxiv_2312_06857.ParamInitEuclid`, `Papers.arxiv_2312_06857.ParamInitL1`,
  `Papers.arxiv_2312_06857.paramInitSet`
* `Papers.arxiv_2312_06857.mul_norm_fst_add_mul_norm_snd_le_euclid`,
  `Papers.arxiv_2312_06857.mul_norm_fst_add_mul_norm_snd_le_l1`
* `Papers.arxiv_2312_06857.IsScalingParamApproxOn`,
  `Papers.arxiv_2312_06857.paramODEReadout`, `Papers.arxiv_2312_06857.IsLipschitzParamODE`
* `Papers.arxiv_2312_06857.IsLipschitzParamODE.traj_unique_on_Icc`,
  `Papers.arxiv_2312_06857.IsLipschitzParamODE.norm_traj_sub_le`,
  `Papers.arxiv_2312_06857.IsLipschitzParamODE.norm_paramODEReadout_sub_le`

## Source correspondence

From `main.tex` (`arXiv:2312.06857v1`):

* Section II.C, `\eqref{eq:family_of_distributions}`--`\eqref{eq:parameters_system}`:
  `IsScalingParamApproxOn`, `paramODEReadout`.
* Appendix, notation (`\|\psi\|_{\infty,[a,b]}` and Euclidean norm): `supNormIcc`,
  `exists_mem_Icc_norm_eq_supNormIcc`, `ParamInitLp`, `ParamInitEuclid`, `ParamInitL1`,
  `paramInitSet`, `mul_norm_fst_add_mul_norm_snd_le_euclid`,
  `mul_norm_fst_add_mul_norm_snd_le_l1`.
* Appendix B, `\label{assume:general}` and Gronwall ODE estimates: `IsLipschitzParamODE`,
  `IsLipschitzParamODE.traj_unique_on_Icc`, `IsLipschitzParamODE.norm_traj_sub_le`,
  `IsLipschitzParamODE.norm_paramODEReadout_sub_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_06857

open scoped ENNReal

/-! ### 1. Compact-Interval Supremum Norm and $L^p$ Product Parameter Spaces -/

/-- Uniform supremum norm `sup_{t ∈ [a, b]} ‖ψ t‖` of a vector-valued trajectory on `[a, b]`. -/
noncomputable def supNormIcc {E : Type*} [SeminormedAddCommGroup E] (a b : ℝ) (ψ : ℝ → E) : ℝ :=
  sSup ((fun t ↦ ‖ψ t‖) '' Set.Icc a b)

lemma supNormIcc_def {E : Type*} [SeminormedAddCommGroup E] (a b : ℝ) (ψ : ℝ → E) :
    supNormIcc a b ψ = sSup ((fun t ↦ ‖ψ t‖) '' Set.Icc a b) := by rfl

private lemma bddAbove_norm_image_Icc {E : Type*} [SeminormedAddCommGroup E] {a b : ℝ}
    {ψ : ℝ → E} (hψ : ContinuousOn ψ (Set.Icc a b)) :
    BddAbove ((fun t ↦ ‖ψ t‖) '' Set.Icc a b) :=
  (isCompact_Icc.image_of_continuousOn hψ.norm).bddAbove

/-- Congruence for `supNormIcc`: trajectories agreeing on `[a, b]` have identical `supNormIcc`. -/
theorem supNormIcc_congr {E : Type*} [SeminormedAddCommGroup E] {a b : ℝ} {ψ₁ ψ₂ : ℝ → E}
    (h : Set.EqOn ψ₁ ψ₂ (Set.Icc a b)) : supNormIcc a b ψ₁ = supNormIcc a b ψ₂ := by
  rw [supNormIcc_def, supNormIcc_def]
  exact congrArg sSup (Set.image_congr fun t ht ↦ congrArg norm (h ht))

/-- Pointwise evaluation is bounded by `supNormIcc a b ψ` whenever `ψ` is continuous on `[a, b]`. -/
theorem norm_le_supNormIcc {E : Type*} [SeminormedAddCommGroup E] {a b t : ℝ} {ψ : ℝ → E}
    (hψ : ContinuousOn ψ (Set.Icc a b)) (ht : t ∈ Set.Icc a b) :
    ‖ψ t‖ ≤ supNormIcc a b ψ :=
  le_csSup (bddAbove_norm_image_Icc hψ) ⟨t, ht, rfl⟩

/-- `supNormIcc a b ψ` is nonnegative on any nonempty interval (`a ≤ b`) for continuous `ψ`. -/
theorem supNormIcc_nonneg {E : Type*} [SeminormedAddCommGroup E] {a b : ℝ} (hab : a ≤ b)
    {ψ : ℝ → E} (hψ : ContinuousOn ψ (Set.Icc a b)) : 0 ≤ supNormIcc a b ψ :=
  (norm_nonneg (ψ a)).trans (norm_le_supNormIcc hψ ⟨le_rfl, hab⟩)

/-- Maximum attainment on `[a, b]`: for `a ≤ b` and `ContinuousOn ψ (Set.Icc a b)`, there exists
`t ∈ Set.Icc a b` with `‖ψ t‖ = supNormIcc a b ψ`. -/
theorem exists_mem_Icc_norm_eq_supNormIcc {E : Type*} [SeminormedAddCommGroup E] {a b : ℝ}
    (hab : a ≤ b) {ψ : ℝ → E} (hψ : ContinuousOn ψ (Set.Icc a b)) :
    ∃ t ∈ Set.Icc a b, ‖ψ t‖ = supNormIcc a b ψ := by
  simpa [supNormIcc_def] using
    (isCompact_Icc.image_of_continuousOn hψ.norm).sSup_mem ⟨‖ψ a‖, a, ⟨le_rfl, hab⟩, rfl⟩

/-- Characterization `supNormIcc a b ψ ≤ C ↔ ∀ t ∈ Set.Icc a b, ‖ψ t‖ ≤ C` for `a ≤ b`. -/
theorem supNormIcc_le_iff {E : Type*} [SeminormedAddCommGroup E] {a b C : ℝ} (hab : a ≤ b)
    {ψ : ℝ → E} (hψ : ContinuousOn ψ (Set.Icc a b)) :
    supNormIcc a b ψ ≤ C ↔ ∀ t ∈ Set.Icc a b, ‖ψ t‖ ≤ C := by
  rw [supNormIcc_def, csSup_le_iff (bddAbove_norm_image_Icc hψ) ⟨‖ψ a‖, a, ⟨le_rfl, hab⟩, rfl⟩]
  constructor
  · exact fun h t ht ↦ h ‖ψ t‖ ⟨t, ht, rfl⟩
  · rintro h _ ⟨t, ht, rfl⟩; exact h t ht

/-- Supremum norm of the zero trajectory vanishes: `supNormIcc a b (fun _ ↦ 0) = 0` for `a ≤ b`. -/
@[simp]
theorem supNormIcc_zero {E : Type*} [SeminormedAddCommGroup E] {a b : ℝ} (hab : a ≤ b) :
    supNormIcc a b (fun _ ↦ (0 : E)) = 0 := by
  have hc : ContinuousOn (fun _ : ℝ ↦ (0 : E)) (Set.Icc a b) := continuousOn_const
  exact le_antisymm ((supNormIcc_le_iff hab hc).mpr fun _ _ ↦ by simp) (supNormIcc_nonneg hab hc)

/-- Self-difference vanishes: `supNormIcc a b (fun t ↦ ψ t - ψ t) = 0` for `a ≤ b`. -/
theorem supNormIcc_sub_self {E : Type*} [SeminormedAddCommGroup E] {a b : ℝ} (hab : a ≤ b)
    (ψ : ℝ → E) : supNormIcc a b (fun t ↦ ψ t - ψ t) = 0 := by
  simpa only [sub_self] using supNormIcc_zero hab

/-- Symmetry `supNormIcc a b (fun t ↦ ψ₁ t - ψ₂ t) = supNormIcc a b (fun t ↦ ψ₂ t - ψ₁ t)`. -/
theorem supNormIcc_sub_comm {E : Type*} [SeminormedAddCommGroup E] (a b : ℝ) (ψ₁ ψ₂ : ℝ → E) :
    supNormIcc a b (fun t ↦ ψ₁ t - ψ₂ t) = supNormIcc a b (fun t ↦ ψ₂ t - ψ₁ t) := by
  rw [supNormIcc_def, supNormIcc_def]; congr 1; ext r; simp [norm_sub_rev]

/-- Triangle inequality for `supNormIcc` differences on `[a, b]` (`a ≤ b`). -/
theorem supNormIcc_sub_le {E : Type*} [SeminormedAddCommGroup E] {a b : ℝ} (hab : a ≤ b)
    {ψ₁ ψ₂ ψ₃ : ℝ → E} (h₁ : ContinuousOn ψ₁ (Set.Icc a b)) (h₂ : ContinuousOn ψ₂ (Set.Icc a b))
    (h₃ : ContinuousOn ψ₃ (Set.Icc a b)) :
    supNormIcc a b (fun t ↦ ψ₁ t - ψ₃ t) ≤
      supNormIcc a b (fun t ↦ ψ₁ t - ψ₂ t) + supNormIcc a b (fun t ↦ ψ₂ t - ψ₃ t) :=
  (supNormIcc_le_iff hab (h₁.sub h₃)).mpr fun t ht ↦
    (norm_sub_le_norm_sub_add_norm_sub (ψ₁ t) (ψ₂ t) (ψ₃ t)).trans
      (add_le_add (norm_le_supNormIcc (h₁.sub h₂) ht) (norm_le_supNormIcc (h₂.sub h₃) ht))

/-- Interval monotonicity `supNormIcc a τ ψ ≤ supNormIcc a T ψ` for `a ≤ τ ≤ T`. -/
theorem supNormIcc_mono_right {E : Type*} [SeminormedAddCommGroup E] {a τ T : ℝ}
    (haτ : a ≤ τ) (hτT : τ ≤ T) {ψ : ℝ → E} (hψ : ContinuousOn ψ (Set.Icc a T)) :
    supNormIcc a τ ψ ≤ supNormIcc a T ψ := by
  have hsub : Set.Icc a τ ⊆ Set.Icc a T := Set.Icc_subset_Icc_right hτT
  exact (supNormIcc_le_iff haτ (hψ.mono hsub)).mpr fun t ht ↦ norm_le_supNormIcc hψ (hsub ht)

/-- Combined $L^p$ initial-state and parameter space
`WithLp p (EuclideanSpace ℝ ι_x × EuclideanSpace ℝ ι_θ)`. -/
abbrev ParamInitLp (p : ℝ≥0∞) (ι_x ι_θ : Type*) : Type _ :=
  WithLp p (EuclideanSpace ℝ ι_x × EuclideanSpace ℝ ι_θ)

/-- Euclidean (`p = 2`) combined initial-state and parameter space `ℝ^n × ℝ^d`. -/
abbrev ParamInitEuclid (ι_x ι_θ : Type*) : Type _ := ParamInitLp 2 ι_x ι_θ

/-- Additive (`p = 1`) combined initial-state and parameter space `ℝ^n × ℝ^d`. -/
abbrev ParamInitL1 (ι_x ι_θ : Type*) : Type _ := ParamInitLp 1 ι_x ι_θ

/-- Product parameter-and-initial-state domain `Ω = Ω_x × Ω_θ` inside `ParamInitLp p ι_x ι_θ`. -/
def paramInitSet (p : ℝ≥0∞) {ι_x ι_θ : Type*} (Ω_x : Set (EuclideanSpace ℝ ι_x))
    (Ω_θ : Set (EuclideanSpace ℝ ι_θ)) : Set (ParamInitLp p ι_x ι_θ) :=
  { Θ | Θ.fst ∈ Ω_x ∧ Θ.snd ∈ Ω_θ }

@[simp, grind =]
lemma mem_paramInitSet_iff {p : ℝ≥0∞} {ι_x ι_θ : Type*} {Ω_x : Set (EuclideanSpace ℝ ι_x)}
    {Ω_θ : Set (EuclideanSpace ℝ ι_θ)} {Θ : ParamInitLp p ι_x ι_θ} :
    Θ ∈ paramInitSet p Ω_x Ω_θ ↔ Θ.fst ∈ Ω_x ∧ Θ.snd ∈ Ω_θ := by rfl

/-- `paramInitSet p Ω_x Ω_θ` is closed whenever `Ω_x` and `Ω_θ` are closed. -/
theorem isClosed_paramInitSet (p : ℝ≥0∞) {ι_x ι_θ : Type*}
    {Ω_x : Set (EuclideanSpace ℝ ι_x)} {Ω_θ : Set (EuclideanSpace ℝ ι_θ)}
    (hΩx : IsClosed Ω_x) (hΩθ : IsClosed Ω_θ) :
    IsClosed (paramInitSet p Ω_x Ω_θ) :=
  (hΩx.preimage (WithLp.continuous_fst p (EuclideanSpace ℝ ι_x) (EuclideanSpace ℝ ι_θ))).inter
    (hΩθ.preimage (WithLp.continuous_snd p (EuclideanSpace ℝ ι_x) (EuclideanSpace ℝ ι_θ)))

/-- `paramInitSet p Ω_x Ω_θ` is bounded in finite dimensions whenever `Ω_x` and `Ω_θ` are bounded
(`1 ≤ p`). -/
theorem isBounded_paramInitSet (p : ℝ≥0∞) [Fact (1 ≤ p)] {ι_x ι_θ : Type*}
    [Finite ι_x] [Finite ι_θ] {Ω_x : Set (EuclideanSpace ℝ ι_x)}
    {Ω_θ : Set (EuclideanSpace ℝ ι_θ)} (hΩx : Bornology.IsBounded Ω_x)
    (hΩθ : Bornology.IsBounded Ω_θ) :
    Bornology.IsBounded (paramInitSet p Ω_x Ω_θ) := by
  cases nonempty_fintype ι_x; cases nonempty_fintype ι_θ
  obtain ⟨Mx, hMx⟩ := isBounded_iff_forall_norm_le.mp hΩx
  obtain ⟨Mθ, hMθ⟩ := isBounded_iff_forall_norm_le.mp hΩθ
  let e : (EuclideanSpace ℝ ι_x × EuclideanSpace ℝ ι_θ) →L[ℝ] ParamInitLp p ι_x ι_θ :=
    ((WithLp.prodContinuousLinearEquiv p ℝ
      (EuclideanSpace ℝ ι_x) (EuclideanSpace ℝ ι_θ)).symm : _ →L[ℝ] _)
  refine isBounded_iff_forall_norm_le.mpr ⟨‖e‖ * max (max Mx Mθ) 0, fun Θ hΘ ↦ ?_⟩
  have hΘ_eq : e (Θ.fst, Θ.snd) = Θ := rfl
  rw [← hΘ_eq]
  refine (e.le_opNorm (Θ.fst, Θ.snd)).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg e))
  rw [Prod.norm_def]
  exact max_le ((hMx Θ.fst hΘ.1).trans ((le_max_left Mx Mθ).trans (le_max_left _ 0)))
    ((hMθ Θ.snd hΘ.2).trans ((le_max_right Mx Mθ).trans (le_max_left _ 0)))

/-- `paramInitSet p Ω_x Ω_θ` is compact in finite dimensions when `Ω_x` and `Ω_θ` are closed and
bounded (`1 ≤ p`). -/
theorem isCompact_paramInitSet (p : ℝ≥0∞) [Fact (1 ≤ p)] {ι_x ι_θ : Type*}
    [Finite ι_x] [Finite ι_θ] {Ω_x : Set (EuclideanSpace ℝ ι_x)}
    {Ω_θ : Set (EuclideanSpace ℝ ι_θ)} (hΩx_cl : IsClosed Ω_x)
    (hΩx_bd : Bornology.IsBounded Ω_x) (hΩθ_cl : IsClosed Ω_θ)
    (hΩθ_bd : Bornology.IsBounded Ω_θ) :
    IsCompact (paramInitSet p Ω_x Ω_θ) := by
  cases nonempty_fintype ι_x; cases nonempty_fintype ι_θ
  exact Metric.isCompact_of_isClosed_isBounded (isClosed_paramInitSet p hΩx_cl hΩθ_cl)
    (isBounded_paramInitSet p hΩx_bd hΩθ_bd)

section ParamInitNorms

variable {ι_x ι_θ : Type*} [Fintype ι_x] [Fintype ι_θ]

/-- Exact squared-norm identity `‖Θ‖ ^ 2 = ‖Θ.fst‖ ^ 2 + ‖Θ.snd‖ ^ 2` on `ParamInitEuclid`. -/
theorem norm_paramInitEuclid_sq (Θ : ParamInitEuclid ι_x ι_θ) :
    ‖Θ‖ ^ 2 = ‖Θ.fst‖ ^ 2 + ‖Θ.snd‖ ^ 2 := by
  rw [WithLp.prod_norm_eq_add (by norm_num)]
  norm_num
  rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]

/-- Exact norm identity `‖Θ‖ = ‖Θ.fst‖ + ‖Θ.snd‖` on `ParamInitL1`. -/
theorem norm_paramInitL1 (Θ : ParamInitL1 ι_x ι_θ) :
    ‖Θ‖ = ‖Θ.fst‖ + ‖Θ.snd‖ := by
  rw [WithLp.prod_norm_eq_add (by norm_num)]; norm_num

/-- First-component norm bound `‖Θ.fst‖ ≤ ‖Θ‖` for `1 ≤ p` (`p ≠ ∞`). -/
theorem norm_fst_le_paramInitLp {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (Θ : ParamInitLp p ι_x ι_θ) : ‖Θ.fst‖ ≤ ‖Θ‖ := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
  rw [WithLp.prod_norm_eq_add hp_pos]
  calc
    ‖Θ.fst‖ = (‖Θ.fst‖ ^ p.toReal) ^ (1 / p.toReal) := by
      rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp_pos.ne', Real.rpow_one]
    _ ≤ (‖Θ.fst‖ ^ p.toReal + ‖Θ.snd‖ ^ p.toReal) ^ (1 / p.toReal) :=
      Real.rpow_le_rpow (by positivity)
        (le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) _)) (by positivity)

/-- Second-component norm bound `‖Θ.snd‖ ≤ ‖Θ‖` for `1 ≤ p` (`p ≠ ∞`). -/
theorem norm_snd_le_paramInitLp {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (Θ : ParamInitLp p ι_x ι_θ) : ‖Θ.snd‖ ≤ ‖Θ‖ := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
  rw [WithLp.prod_norm_eq_add hp_pos]
  calc
    ‖Θ.snd‖ = (‖Θ.snd‖ ^ p.toReal) ^ (1 / p.toReal) := by
      rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp_pos.ne', Real.rpow_one]
    _ ≤ (‖Θ.fst‖ ^ p.toReal + ‖Θ.snd‖ ^ p.toReal) ^ (1 / p.toReal) :=
      Real.rpow_le_rpow (by positivity)
        (le_add_of_nonneg_left (Real.rpow_nonneg (norm_nonneg _) _)) (by positivity)

/-- Sharp Cauchy-Schwarz bound `L_x ‖Θ.fst‖ + L_θ ‖Θ.snd‖ ≤ √(L_x² + L_θ²) ‖Θ‖` on
`ParamInitEuclid`. -/
theorem mul_norm_fst_add_mul_norm_snd_le_euclid {L_x L_θ : ℝ} (hLx : 0 ≤ L_x) (hLθ : 0 ≤ L_θ)
    (Θ : ParamInitEuclid ι_x ι_θ) :
    L_x * ‖Θ.fst‖ + L_θ * ‖Θ.snd‖ ≤ Real.sqrt (L_x ^ 2 + L_θ ^ 2) * ‖Θ‖ := by
  rw [← sq_le_sq₀ (by positivity) (by positivity), mul_pow, Real.sq_sqrt (by positivity),
    norm_paramInitEuclid_sq]
  nlinarith [sq_nonneg (L_x * ‖Θ.snd‖ - L_θ * ‖Θ.fst‖)]

/-- Sharp $\ell^1$-product bound `L_x ‖Θ.fst‖ + L_θ ‖Θ.snd‖ ≤ max L_x L_θ * ‖Θ‖` on
`ParamInitL1`. -/
theorem mul_norm_fst_add_mul_norm_snd_le_l1 {L_x L_θ : ℝ} (Θ : ParamInitL1 ι_x ι_θ) :
    L_x * ‖Θ.fst‖ + L_θ * ‖Θ.snd‖ ≤ max L_x L_θ * ‖Θ‖ := by
  rw [norm_paramInitL1, mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left L_x L_θ) (norm_nonneg _))
    (mul_le_mul_of_nonneg_right (le_max_right L_x L_θ) (norm_nonneg _))

end ParamInitNorms

/-! ### 2. Scaling Approximations and Parameter-Generation ODE Systems -/

/-- Nonnegative parameterized scaling family `F` approximating truncated densities `cHat` within
uniform error `Δ` across clusters `1 ≤ k ≤ N` and times `t ∈ [0, T]`. -/
def IsScalingParamApproxOn {ι_p : Type*} (F : ℕ → EuclideanSpace ℝ ι_p → ℝ)
    (q : ℝ → EuclideanSpace ℝ ι_p) (cHat : ℝ → ℕ → ℝ) (N : ℕ) (T Δ : ℝ) : Prop :=
  (∀ (k : ℕ) (v : EuclideanSpace ℝ ι_p), 0 ≤ F k v) ∧ 0 ≤ Δ ∧
    ∀ k ∈ Finset.Icc 1 N, ∀ t ∈ Set.Icc 0 T, |F k (q t) - cHat t k| ≤ Δ

lemma isScalingParamApproxOn_def {ι_p : Type*} (F : ℕ → EuclideanSpace ℝ ι_p → ℝ)
    (q : ℝ → EuclideanSpace ℝ ι_p) (cHat : ℝ → ℕ → ℝ) (N : ℕ) (T Δ : ℝ) :
    IsScalingParamApproxOn F q cHat N T Δ ↔
      (∀ (k : ℕ) (v : EuclideanSpace ℝ ι_p), 0 ≤ F k v) ∧ 0 ≤ Δ ∧
        ∀ k ∈ Finset.Icc 1 N, ∀ t ∈ Set.Icc 0 T, |F k (q t) - cHat t k| ≤ Δ := by rfl

@[simp, grind =]
lemma isScalingParamApproxOn_iff {ι_p : Type*} {F : ℕ → EuclideanSpace ℝ ι_p → ℝ}
    {q : ℝ → EuclideanSpace ℝ ι_p} {cHat : ℝ → ℕ → ℝ} {N : ℕ} {T Δ : ℝ} :
    IsScalingParamApproxOn F q cHat N T Δ ↔
      (∀ (k : ℕ) (v : EuclideanSpace ℝ ι_p), 0 ≤ F k v) ∧ 0 ≤ Δ ∧
        ∀ k ∈ Finset.Icc 1 N, ∀ t ∈ Set.Icc 0 T, |F k (q t) - cHat t k| ≤ Δ := by rfl

/-- Parameter-generation system readout `h̃(x(t; Θ), Θ) = h(x(t; θ, x₀), θ)`. -/
def paramODEReadout (p : ℝ≥0∞) {ι_x ι_θ ι_p : Type*}
    (h : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_θ → EuclideanSpace ℝ ι_p)
    (x : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_θ → ℝ → EuclideanSpace ℝ ι_x)
    (Θ : ParamInitLp p ι_x ι_θ) (t : ℝ) : EuclideanSpace ℝ ι_p :=
  h (x Θ.fst Θ.snd t) Θ.snd

@[simp, grind =]
lemma paramODEReadout_apply (p : ℝ≥0∞) {ι_x ι_θ ι_p : Type*}
    (h : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_θ → EuclideanSpace ℝ ι_p)
    (x : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_θ → ℝ → EuclideanSpace ℝ ι_x)
    (Θ : ParamInitLp p ι_x ι_θ) (t : ℝ) :
    paramODEReadout p h x Θ t = h (x Θ.fst Θ.snd t) Θ.snd := by rfl

private lemma hasDerivWithinAt_Ici_of_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b s : ℝ} {g : ℝ → E} {g' : E} (hs : s ∈ Set.Ico a b)
    (hd : HasDerivWithinAt g g' (Set.Icc a b) s) :
    HasDerivWithinAt g g' (Set.Ici s) s := by
  refine hd.mono_of_mem_nhdsWithin ?_
  rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
  exact ⟨Set.Iio b, Iio_mem_nhds hs.2, fun _ hu ↦ ⟨hs.1.trans hu.2, hu.1.le⟩⟩

section ParamODESystem

variable {ι_x ι_θ ι_p : Type*} [Fintype ι_x] [Fintype ι_θ] [Fintype ι_p]

/-- General regularity and domain invariance assumption for a parameter-generation ODE system
`x' = f(x, θ)`, `p(t) = h(x(t; θ, x₀), θ)` on `[0, T]` with closed bounded domains `Ω_x`, `Ω_θ`,
closed invariant state set `S_x`, and Lipschitz constants `L_x, L_θ, L_h, L_hθ`. -/
def IsLipschitzParamODE
    (Ω_x S_x : Set (EuclideanSpace ℝ ι_x)) (Ω_θ : Set (EuclideanSpace ℝ ι_θ)) (T : ℝ)
    (f : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_θ → EuclideanSpace ℝ ι_x)
    (h : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_θ → EuclideanSpace ℝ ι_p)
    (x : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_θ → ℝ → EuclideanSpace ℝ ι_x)
    (L_x L_θ L_h L_hθ : ℝ) : Prop :=
  IsClosed Ω_x ∧ Bornology.IsBounded Ω_x ∧ IsClosed Ω_θ ∧ Bornology.IsBounded Ω_θ ∧
    0 < T ∧ IsClosed S_x ∧
    (∀ x₀ ∈ Ω_x, ∀ θ ∈ Ω_θ, x x₀ θ 0 = x₀ ∧ (∀ t ∈ Set.Icc 0 T, x x₀ θ t ∈ S_x) ∧
      ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt (x x₀ θ) (f (x x₀ θ t) θ) (Set.Icc 0 T) t) ∧
    0 ≤ L_x ∧ 0 ≤ L_θ ∧ 0 ≤ L_h ∧ 0 ≤ L_hθ ∧
    (∀ x₁ ∈ S_x, ∀ x₂ ∈ S_x, ∀ θ ∈ Ω_θ, ‖f x₁ θ - f x₂ θ‖ ≤ L_x * ‖x₁ - x₂‖) ∧
    (∀ x₁ ∈ S_x, ∀ θ₁ ∈ Ω_θ, ∀ θ₂ ∈ Ω_θ, ‖f x₁ θ₁ - f x₁ θ₂‖ ≤ L_θ * ‖θ₁ - θ₂‖) ∧
    (∀ x₁ ∈ S_x, ∀ x₂ ∈ S_x, ∀ θ ∈ Ω_θ, ‖h x₁ θ - h x₂ θ‖ ≤ L_h * ‖x₁ - x₂‖) ∧
    (∀ x₁ ∈ S_x, ∀ θ₁ ∈ Ω_θ, ∀ θ₂ ∈ Ω_θ, ‖h x₁ θ₁ - h x₁ θ₂‖ ≤ L_hθ * ‖θ₁ - θ₂‖)

lemma isLipschitzParamODE_def
    (Ω_x S_x : Set (EuclideanSpace ℝ ι_x)) (Ω_θ : Set (EuclideanSpace ℝ ι_θ)) (T : ℝ)
    (f : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_θ → EuclideanSpace ℝ ι_x)
    (h : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_θ → EuclideanSpace ℝ ι_p)
    (x : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_θ → ℝ → EuclideanSpace ℝ ι_x)
    (L_x L_θ L_h L_hθ : ℝ) :
    IsLipschitzParamODE Ω_x S_x Ω_θ T f h x L_x L_θ L_h L_hθ ↔
      IsClosed Ω_x ∧ Bornology.IsBounded Ω_x ∧ IsClosed Ω_θ ∧ Bornology.IsBounded Ω_θ ∧
        0 < T ∧ IsClosed S_x ∧
        (∀ x₀ ∈ Ω_x, ∀ θ ∈ Ω_θ, x x₀ θ 0 = x₀ ∧ (∀ t ∈ Set.Icc 0 T, x x₀ θ t ∈ S_x) ∧
          ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt (x x₀ θ) (f (x x₀ θ t) θ) (Set.Icc 0 T) t) ∧
        0 ≤ L_x ∧ 0 ≤ L_θ ∧ 0 ≤ L_h ∧ 0 ≤ L_hθ ∧
        (∀ x₁ ∈ S_x, ∀ x₂ ∈ S_x, ∀ θ ∈ Ω_θ, ‖f x₁ θ - f x₂ θ‖ ≤ L_x * ‖x₁ - x₂‖) ∧
        (∀ x₁ ∈ S_x, ∀ θ₁ ∈ Ω_θ, ∀ θ₂ ∈ Ω_θ, ‖f x₁ θ₁ - f x₁ θ₂‖ ≤ L_θ * ‖θ₁ - θ₂‖) ∧
        (∀ x₁ ∈ S_x, ∀ x₂ ∈ S_x, ∀ θ ∈ Ω_θ, ‖h x₁ θ - h x₂ θ‖ ≤ L_h * ‖x₁ - x₂‖) ∧
        (∀ x₁ ∈ S_x, ∀ θ₁ ∈ Ω_θ, ∀ θ₂ ∈ Ω_θ, ‖h x₁ θ₁ - h x₁ θ₂‖ ≤ L_hθ * ‖θ₁ - θ₂‖) := by rfl

/-- Initial-state domain `Ω_x` is closed under `IsLipschitzParamODE`. -/
theorem IsLipschitzParamODE.isClosed_init
    {Ω_x S_x : Set (EuclideanSpace ℝ ι_x)} {Ω_θ : Set (EuclideanSpace ℝ ι_θ)} {T : ℝ}
    {f : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_θ → EuclideanSpace ℝ ι_x}
    {h : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_θ → EuclideanSpace ℝ ι_p}
    {x : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_θ → ℝ → EuclideanSpace ℝ ι_x}
    {L_x L_θ L_h L_hθ : ℝ} (hsys : IsLipschitzParamODE Ω_x S_x Ω_θ T f h x L_x L_θ L_h L_hθ) :
    IsClosed Ω_x := hsys.1

/-- Initial-state domain `Ω_x` is bounded under `IsLipschitzParamODE`. -/
theorem IsLipschitzParamODE.isBounded_init
    {Ω_x S_x : Set (EuclideanSpace ℝ ι_x)} {Ω_θ : Set (EuclideanSpace ℝ ι_θ)} {T : ℝ}
    {f : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_θ → EuclideanSpace ℝ ι_x}
    {h : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_θ → EuclideanSpace ℝ ι_p}
    {x : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_θ → ℝ → EuclideanSpace ℝ ι_x}
    {L_x L_θ L_h L_hθ : ℝ} (hsys : IsLipschitzParamODE Ω_x S_x Ω_θ T f h x L_x L_θ L_h L_hθ) :
    Bornology.IsBounded Ω_x := hsys.2.1

/-- Parameter domain `Ω_θ` is closed under `IsLipschitzParamODE`. -/
theorem IsLipschitzParamODE.isClosed_param
    {Ω_x S_x : Set (EuclideanSpace ℝ ι_x)} {Ω_θ : Set (EuclideanSpace ℝ ι_θ)} {T : ℝ}
    {f : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_θ → EuclideanSpace ℝ ι_x}
    {h : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_θ → EuclideanSpace ℝ ι_p}
    {x : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_θ → ℝ → EuclideanSpace ℝ ι_x}
    {L_x L_θ L_h L_hθ : ℝ} (hsys : IsLipschitzParamODE Ω_x S_x Ω_θ T f h x L_x L_θ L_h L_hθ) :
    IsClosed Ω_θ := hsys.2.2.1

/-- Parameter domain `Ω_θ` is bounded under `IsLipschitzParamODE`. -/
theorem IsLipschitzParamODE.isBounded_param
    {Ω_x S_x : Set (EuclideanSpace ℝ ι_x)} {Ω_θ : Set (EuclideanSpace ℝ ι_θ)} {T : ℝ}
    {f : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_θ → EuclideanSpace ℝ ι_x}
    {h : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_θ → EuclideanSpace ℝ ι_p}
    {x : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_θ → ℝ → EuclideanSpace ℝ ι_x}
    {L_x L_θ L_h L_hθ : ℝ} (hsys : IsLipschitzParamODE Ω_x S_x Ω_θ T f h x L_x L_θ L_h L_hθ) :
    Bornology.IsBounded Ω_θ := hsys.2.2.2.1

/-- Horizon positivity `0 < T` under `IsLipschitzParamODE`. -/
theorem IsLipschitzParamODE.T_pos
    {Ω_x S_x : Set (EuclideanSpace ℝ ι_x)} {Ω_θ : Set (EuclideanSpace ℝ ι_θ)} {T : ℝ}
    {f : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_θ → EuclideanSpace ℝ ι_x}
    {h : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_θ → EuclideanSpace ℝ ι_p}
    {x : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_θ → ℝ → EuclideanSpace ℝ ι_x}
    {L_x L_θ L_h L_hθ : ℝ} (hsys : IsLipschitzParamODE Ω_x S_x Ω_θ T f h x L_x L_θ L_h L_hθ) :
    0 < T := hsys.2.2.2.2.1

/-- Invariant state set `S_x` is closed under `IsLipschitzParamODE`. -/
theorem IsLipschitzParamODE.isClosed_state
    {Ω_x S_x : Set (EuclideanSpace ℝ ι_x)} {Ω_θ : Set (EuclideanSpace ℝ ι_θ)} {T : ℝ}
    {f : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_θ → EuclideanSpace ℝ ι_x}
    {h : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_θ → EuclideanSpace ℝ ι_p}
    {x : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_θ → ℝ → EuclideanSpace ℝ ι_x}
    {L_x L_θ L_h L_hθ : ℝ} (hsys : IsLipschitzParamODE Ω_x S_x Ω_θ T f h x L_x L_θ L_h L_hθ) :
    IsClosed S_x := hsys.2.2.2.2.2.1

/-- Initial-condition, domain-invariance, and ODE-derivative properties of `x x₀ θ` on `[0, T]`. -/
theorem IsLipschitzParamODE.traj_spec
    {Ω_x S_x : Set (EuclideanSpace ℝ ι_x)} {Ω_θ : Set (EuclideanSpace ℝ ι_θ)} {T : ℝ}
    {f : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_θ → EuclideanSpace ℝ ι_x}
    {h : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_θ → EuclideanSpace ℝ ι_p}
    {x : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_θ → ℝ → EuclideanSpace ℝ ι_x}
    {L_x L_θ L_h L_hθ : ℝ} (hsys : IsLipschitzParamODE Ω_x S_x Ω_θ T f h x L_x L_θ L_h L_hθ)
    {x₀ : EuclideanSpace ℝ ι_x} (hx₀ : x₀ ∈ Ω_x) {θ : EuclideanSpace ℝ ι_θ} (hθ : θ ∈ Ω_θ) :
    x x₀ θ 0 = x₀ ∧ (∀ t ∈ Set.Icc 0 T, x x₀ θ t ∈ S_x) ∧
      ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt (x x₀ θ) (f (x x₀ θ t) θ) (Set.Icc 0 T) t :=
  hsys.2.2.2.2.2.2.1 x₀ hx₀ θ hθ

/-- Nonnegativity of `(L_x, L_θ, L_h, L_hθ)` under `IsLipschitzParamODE`. -/
theorem IsLipschitzParamODE.lipschitz_nonneg
    {Ω_x S_x : Set (EuclideanSpace ℝ ι_x)} {Ω_θ : Set (EuclideanSpace ℝ ι_θ)} {T : ℝ}
    {f : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_θ → EuclideanSpace ℝ ι_x}
    {h : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_θ → EuclideanSpace ℝ ι_p}
    {x : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_θ → ℝ → EuclideanSpace ℝ ι_x}
    {L_x L_θ L_h L_hθ : ℝ} (hsys : IsLipschitzParamODE Ω_x S_x Ω_θ T f h x L_x L_θ L_h L_hθ) :
    0 ≤ L_x ∧ 0 ≤ L_θ ∧ 0 ≤ L_h ∧ 0 ≤ L_hθ :=
  ⟨hsys.2.2.2.2.2.2.2.1, hsys.2.2.2.2.2.2.2.2.1, hsys.2.2.2.2.2.2.2.2.2.1,
    hsys.2.2.2.2.2.2.2.2.2.2.1⟩

/-- State-Lipschitz bound `‖f x₁ θ - f x₂ θ‖ ≤ L_x * ‖x₁ - x₂‖` under `IsLipschitzParamODE`. -/
theorem IsLipschitzParamODE.norm_field_sub_left_le
    {Ω_x S_x : Set (EuclideanSpace ℝ ι_x)} {Ω_θ : Set (EuclideanSpace ℝ ι_θ)} {T : ℝ}
    {f : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_θ → EuclideanSpace ℝ ι_x}
    {h : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_θ → EuclideanSpace ℝ ι_p}
    {x : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_θ → ℝ → EuclideanSpace ℝ ι_x}
    {L_x L_θ L_h L_hθ : ℝ} (hsys : IsLipschitzParamODE Ω_x S_x Ω_θ T f h x L_x L_θ L_h L_hθ)
    {x₁ x₂ : EuclideanSpace ℝ ι_x} (hx₁ : x₁ ∈ S_x) (hx₂ : x₂ ∈ S_x)
    {θ : EuclideanSpace ℝ ι_θ} (hθ : θ ∈ Ω_θ) :
    ‖f x₁ θ - f x₂ θ‖ ≤ L_x * ‖x₁ - x₂‖ :=
  hsys.2.2.2.2.2.2.2.2.2.2.2.1 x₁ hx₁ x₂ hx₂ θ hθ

/-- Parameter-Lipschitz bound `‖f x₁ θ₁ - f x₁ θ₂‖ ≤ L_θ * ‖θ₁ - θ₂‖` under
`IsLipschitzParamODE`. -/
theorem IsLipschitzParamODE.norm_field_sub_right_le
    {Ω_x S_x : Set (EuclideanSpace ℝ ι_x)} {Ω_θ : Set (EuclideanSpace ℝ ι_θ)} {T : ℝ}
    {f : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_θ → EuclideanSpace ℝ ι_x}
    {h : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_θ → EuclideanSpace ℝ ι_p}
    {x : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_θ → ℝ → EuclideanSpace ℝ ι_x}
    {L_x L_θ L_h L_hθ : ℝ} (hsys : IsLipschitzParamODE Ω_x S_x Ω_θ T f h x L_x L_θ L_h L_hθ)
    {x₁ : EuclideanSpace ℝ ι_x} (hx₁ : x₁ ∈ S_x)
    {θ₁ θ₂ : EuclideanSpace ℝ ι_θ} (hθ₁ : θ₁ ∈ Ω_θ) (hθ₂ : θ₂ ∈ Ω_θ) :
    ‖f x₁ θ₁ - f x₁ θ₂‖ ≤ L_θ * ‖θ₁ - θ₂‖ :=
  hsys.2.2.2.2.2.2.2.2.2.2.2.2.1 x₁ hx₁ θ₁ hθ₁ θ₂ hθ₂

/-- Readout state-Lipschitz bound `‖h x₁ θ - h x₂ θ‖ ≤ L_h * ‖x₁ - x₂‖` under
`IsLipschitzParamODE`. -/
theorem IsLipschitzParamODE.norm_readout_sub_left_le
    {Ω_x S_x : Set (EuclideanSpace ℝ ι_x)} {Ω_θ : Set (EuclideanSpace ℝ ι_θ)} {T : ℝ}
    {f : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_θ → EuclideanSpace ℝ ι_x}
    {h : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_θ → EuclideanSpace ℝ ι_p}
    {x : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_θ → ℝ → EuclideanSpace ℝ ι_x}
    {L_x L_θ L_h L_hθ : ℝ} (hsys : IsLipschitzParamODE Ω_x S_x Ω_θ T f h x L_x L_θ L_h L_hθ)
    {x₁ x₂ : EuclideanSpace ℝ ι_x} (hx₁ : x₁ ∈ S_x) (hx₂ : x₂ ∈ S_x)
    {θ : EuclideanSpace ℝ ι_θ} (hθ : θ ∈ Ω_θ) :
    ‖h x₁ θ - h x₂ θ‖ ≤ L_h * ‖x₁ - x₂‖ :=
  hsys.2.2.2.2.2.2.2.2.2.2.2.2.2.1 x₁ hx₁ x₂ hx₂ θ hθ

/-- Readout parameter-Lipschitz bound `‖h x₁ θ₁ - h x₁ θ₂‖ ≤ L_hθ * ‖θ₁ - θ₂‖` under
`IsLipschitzParamODE`. -/
theorem IsLipschitzParamODE.norm_readout_sub_right_le
    {Ω_x S_x : Set (EuclideanSpace ℝ ι_x)} {Ω_θ : Set (EuclideanSpace ℝ ι_θ)} {T : ℝ}
    {f : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_θ → EuclideanSpace ℝ ι_x}
    {h : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_θ → EuclideanSpace ℝ ι_p}
    {x : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_θ → ℝ → EuclideanSpace ℝ ι_x}
    {L_x L_θ L_h L_hθ : ℝ} (hsys : IsLipschitzParamODE Ω_x S_x Ω_θ T f h x L_x L_θ L_h L_hθ)
    {x₁ : EuclideanSpace ℝ ι_x} (hx₁ : x₁ ∈ S_x)
    {θ₁ θ₂ : EuclideanSpace ℝ ι_θ} (hθ₁ : θ₁ ∈ Ω_θ) (hθ₂ : θ₂ ∈ Ω_θ) :
    ‖h x₁ θ₁ - h x₁ θ₂‖ ≤ L_hθ * ‖θ₁ - θ₂‖ :=
  hsys.2.2.2.2.2.2.2.2.2.2.2.2.2.2 x₁ hx₁ θ₁ hθ₁ θ₂ hθ₂

/-- Every trajectory `x x₀ θ` of an `IsLipschitzParamODE` system is continuous on `[0, T]`. -/
theorem IsLipschitzParamODE.continuousOn_traj
    {Ω_x S_x : Set (EuclideanSpace ℝ ι_x)} {Ω_θ : Set (EuclideanSpace ℝ ι_θ)} {T : ℝ}
    {f : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_θ → EuclideanSpace ℝ ι_x}
    {h : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_θ → EuclideanSpace ℝ ι_p}
    {x : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_θ → ℝ → EuclideanSpace ℝ ι_x}
    {L_x L_θ L_h L_hθ : ℝ} (hsys : IsLipschitzParamODE Ω_x S_x Ω_θ T f h x L_x L_θ L_h L_hθ)
    {x₀ : EuclideanSpace ℝ ι_x} (hx₀ : x₀ ∈ Ω_x) {θ : EuclideanSpace ℝ ι_θ} (hθ : θ ∈ Ω_θ) :
    ContinuousOn (x x₀ θ) (Set.Icc 0 T) :=
  fun t ht ↦ ((hsys.2.2.2.2.2.2.1 x₀ hx₀ θ hθ).2.2 t ht).continuousWithinAt

/-- Every readout curve `paramODEReadout p h x Θ` is continuous on `[0, T]` when
`Θ ∈ paramInitSet p Ω_x Ω_θ`. -/
theorem IsLipschitzParamODE.continuousOn_paramODEReadout (p : ℝ≥0∞)
    {Ω_x S_x : Set (EuclideanSpace ℝ ι_x)} {Ω_θ : Set (EuclideanSpace ℝ ι_θ)} {T : ℝ}
    {f : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_θ → EuclideanSpace ℝ ι_x}
    {h : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_θ → EuclideanSpace ℝ ι_p}
    {x : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_θ → ℝ → EuclideanSpace ℝ ι_x}
    {L_x L_θ L_h L_hθ : ℝ} (hsys : IsLipschitzParamODE Ω_x S_x Ω_θ T f h x L_x L_θ L_h L_hθ)
    {Θ : ParamInitLp p ι_x ι_θ} (hΘ : Θ ∈ paramInitSet p Ω_x Ω_θ) :
    ContinuousOn (paramODEReadout p h x Θ) (Set.Icc 0 T) := by
  have hx_cont := hsys.continuousOn_traj hΘ.1 hΘ.2
  have hx_mem := (hsys.2.2.2.2.2.2.1 Θ.fst hΘ.1 Θ.snd hΘ.2).2.1
  have hLip := hsys.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [Metric.continuousOn_iff]
  intro t ht ε hε
  rcases le_or_gt L_h 0 with hLh0 | hLh_pos
  · have hLh_eq : L_h = 0 := le_antisymm hLh0 hsys.2.2.2.2.2.2.2.2.2.1
    refine ⟨1, zero_lt_one, fun s hs _ ↦ ?_⟩
    have h0 := hLip (x Θ.fst Θ.snd s) (hx_mem s hs) (x Θ.fst Θ.snd t) (hx_mem t ht) Θ.snd hΘ.2
    rw [hLh_eq, zero_mul] at h0; rw [dist_eq_norm]; exact lt_of_le_of_lt h0 hε
  · obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousOn_iff.mp hx_cont t ht (ε / L_h) (div_pos hε hLh_pos)
    refine ⟨δ, hδ_pos, fun s hs hst ↦ ?_⟩
    rw [dist_eq_norm]
    have hbound := hLip (x Θ.fst Θ.snd s) (hx_mem s hs) (x Θ.fst Θ.snd t) (hx_mem t ht) Θ.snd hΘ.2
    have hdist := hδ s hs hst; rw [dist_eq_norm] at hdist
    exact lt_of_le_of_lt hbound ((mul_lt_mul_of_pos_left hdist hLh_pos).trans_eq
      (mul_div_cancel₀ ε hLh_pos.ne'))

/-- Compact-interval uniqueness of solutions remaining in `S_x` for `IsLipschitzParamODE`. -/
theorem IsLipschitzParamODE.traj_unique_on_Icc
    {Ω_x S_x : Set (EuclideanSpace ℝ ι_x)} {Ω_θ : Set (EuclideanSpace ℝ ι_θ)} {T : ℝ}
    {f : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_θ → EuclideanSpace ℝ ι_x}
    {h : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_θ → EuclideanSpace ℝ ι_p}
    {x : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_θ → ℝ → EuclideanSpace ℝ ι_x}
    {L_x L_θ L_h L_hθ : ℝ} (hsys : IsLipschitzParamODE Ω_x S_x Ω_θ T f h x L_x L_θ L_h L_hθ)
    {x₀ : EuclideanSpace ℝ ι_x} (hx₀ : x₀ ∈ Ω_x) {θ : EuclideanSpace ℝ ι_θ} (hθ : θ ∈ Ω_θ)
    {y : ℝ → EuclideanSpace ℝ ι_x} (hy0 : y 0 = x₀) (hyS : ∀ t ∈ Set.Icc 0 T, y t ∈ S_x)
    (hyd : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt y (f (y t) θ) (Set.Icc 0 T) t) :
    ∀ t ∈ Set.Icc 0 T, y t = x x₀ θ t := by
  have hx := hsys.2.2.2.2.2.2.1 x₀ hx₀ θ hθ
  have hy_cont : ContinuousOn y (Set.Icc 0 T) := fun t ht ↦ (hyd t ht).continuousWithinAt
  have hzero := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    (hy_cont.sub (hsys.continuousOn_traj hx₀ hθ))
    (f' := fun t ↦ f (y t) θ - f (x x₀ θ t) θ)
    (fun s hs ↦ hasDerivWithinAt_Ici_of_Icc hs
      ((hyd s ⟨hs.1, hs.2.le⟩).sub (hx.2.2 s ⟨hs.1, hs.2.le⟩)))
    (by simp [hy0, hx.1])
    (fun s hs ↦ hsys.2.2.2.2.2.2.2.2.2.2.2.1 (y s) (hyS s ⟨hs.1, hs.2.le⟩)
      (x x₀ θ s) (hx.2.1 s ⟨hs.1, hs.2.le⟩) θ hθ)
  exact fun t ht ↦ sub_eq_zero.mp (hzero t ht)

/-- Gronwall state-perturbation bound on `[0, T]` via the shifted trajectory `ξ(t) = x₁(t) - Δx₀`:
for `0 < L_x`, `‖x₁ t - x₂ t‖ ≤ (L_x ‖x₀₁ - x₀₂‖ + L_θ ‖θ₁ - θ₂‖) / L_x * (exp(L_x t) - 1) +
‖x₀₁ - x₀₂‖`. -/
theorem IsLipschitzParamODE.norm_traj_sub_le
    {Ω_x S_x : Set (EuclideanSpace ℝ ι_x)} {Ω_θ : Set (EuclideanSpace ℝ ι_θ)} {T : ℝ}
    {f : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_θ → EuclideanSpace ℝ ι_x}
    {h : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_θ → EuclideanSpace ℝ ι_p}
    {x : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_θ → ℝ → EuclideanSpace ℝ ι_x}
    {L_x L_θ L_h L_hθ : ℝ} (hsys : IsLipschitzParamODE Ω_x S_x Ω_θ T f h x L_x L_θ L_h L_hθ)
    (hLx : 0 < L_x) {x₀₁ x₀₂ : EuclideanSpace ℝ ι_x} (hx₁ : x₀₁ ∈ Ω_x) (hx₂ : x₀₂ ∈ Ω_x)
    {θ₁ θ₂ : EuclideanSpace ℝ ι_θ} (hθ₁ : θ₁ ∈ Ω_θ) (hθ₂ : θ₂ ∈ Ω_θ)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ‖x x₀₁ θ₁ t - x x₀₂ θ₂ t‖ ≤
      (L_x * ‖x₀₁ - x₀₂‖ + L_θ * ‖θ₁ - θ₂‖) / L_x * (Real.exp (L_x * t) - 1) + ‖x₀₁ - x₀₂‖ := by
  have hs₁ := hsys.2.2.2.2.2.2.1 x₀₁ hx₁ θ₁ hθ₁
  have hs₂ := hsys.2.2.2.2.2.2.1 x₀₂ hx₂ θ₂ hθ₂
  let g : ℝ → EuclideanSpace ℝ ι_x := fun s ↦ (x x₀₁ θ₁ s - x x₀₂ θ₂ s) - (x₀₁ - x₀₂)
  let g' : ℝ → EuclideanSpace ℝ ι_x := fun s ↦ f (x x₀₁ θ₁ s) θ₁ - f (x x₀₂ θ₂ s) θ₂
  have hg_cont : ContinuousOn g (Set.Icc 0 T) :=
    ((hsys.continuousOn_traj hx₁ hθ₁).sub (hsys.continuousOn_traj hx₂ hθ₂)).sub continuousOn_const
  have hg_deriv : ∀ s ∈ Set.Ico 0 T, HasDerivWithinAt g (g' s) (Set.Ici s) s := fun s hs ↦
    hasDerivWithinAt_Ici_of_Icc hs
      (((hs₁.2.2 s ⟨hs.1, hs.2.le⟩).sub (hs₂.2.2 s ⟨hs.1, hs.2.le⟩)).sub_const (x₀₁ - x₀₂))
  let ε : ℝ := L_x * ‖x₀₁ - x₀₂‖ + L_θ * ‖θ₁ - θ₂‖
  have hbound : ∀ s ∈ Set.Ico 0 T, ‖g' s‖ ≤ L_x * ‖g s‖ + ε := by
    intro s hs
    have hsIcc : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.le⟩
    have hf1 := hsys.2.2.2.2.2.2.2.2.2.2.2.1 (x x₀₁ θ₁ s) (hs₁.2.1 s hsIcc)
      (x x₀₂ θ₂ s) (hs₂.2.1 s hsIcc) θ₁ hθ₁
    have hf2 := hsys.2.2.2.2.2.2.2.2.2.2.2.2.1 (x x₀₂ θ₂ s) (hs₂.2.1 s hsIcc) θ₁ hθ₁ θ₂ hθ₂
    have hsum : x x₀₁ θ₁ s - x x₀₂ θ₂ s = g s + (x₀₁ - x₀₂) := by simp [g]
    calc
      ‖g' s‖ ≤ ‖f (x x₀₁ θ₁ s) θ₁ - f (x x₀₂ θ₂ s) θ₁‖ +
          ‖f (x x₀₂ θ₂ s) θ₁ - f (x x₀₂ θ₂ s) θ₂‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ L_x * ‖x x₀₁ θ₁ s - x x₀₂ θ₂ s‖ + L_θ * ‖θ₁ - θ₂‖ := add_le_add hf1 hf2
      _ ≤ L_x * (‖g s‖ + ‖x₀₁ - x₀₂‖) + L_θ * ‖θ₁ - θ₂‖ := by
        rw [hsum]; exact add_le_add_left (mul_le_mul_of_nonneg_left (norm_add_le _ _) hLx.le) _
      _ = L_x * ‖g s‖ + ε := by dsimp [ε]; ring
  have hg0 : ‖g 0‖ ≤ 0 := by simp [g, hs₁.1, hs₂.1]
  have hgron := norm_le_gronwallBound_of_norm_deriv_right_le hg_cont hg_deriv hg0 hbound t ht
  rw [sub_zero, gronwallBound_of_K_ne_0 hLx.ne'] at hgron
  dsimp only at hgron; rw [zero_mul, zero_add] at hgron
  have hsplit : x x₀₁ θ₁ t - x x₀₂ θ₂ t = g t + (x₀₁ - x₀₂) := by simp [g]
  rw [hsplit]; exact (norm_add_le _ _).trans (add_le_add_left hgron _)

/-- Uniform Lipschitz bound for `(x₀, θ) ↦ paramODEReadout p h x Θ t` on `paramInitSet` across all
`t ∈ Set.Icc 0 T` (for any `L_x ≥ 0`, bounding via `K = max L_x 1 > 0`). -/
theorem IsLipschitzParamODE.norm_paramODEReadout_sub_le (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {Ω_x S_x : Set (EuclideanSpace ℝ ι_x)} {Ω_θ : Set (EuclideanSpace ℝ ι_θ)} {T : ℝ}
    {f : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_θ → EuclideanSpace ℝ ι_x}
    {h : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_θ → EuclideanSpace ℝ ι_p}
    {x : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_θ → ℝ → EuclideanSpace ℝ ι_x}
    {L_x L_θ L_h L_hθ : ℝ} (hsys : IsLipschitzParamODE Ω_x S_x Ω_θ T f h x L_x L_θ L_h L_hθ)
    {Θ₁ Θ₂ : ParamInitLp p ι_x ι_θ} (hΘ₁ : Θ₁ ∈ paramInitSet p Ω_x Ω_θ)
    (hΘ₂ : Θ₂ ∈ paramInitSet p Ω_x Ω_θ) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ‖paramODEReadout p h x Θ₁ t - paramODEReadout p h x Θ₂ t‖ ≤
      (L_h * (((max L_x 1 + L_θ) / max L_x 1) * (Real.exp (max L_x 1 * T) - 1) + 1) + L_hθ) *
        ‖Θ₁ - Θ₂‖ := by
  let K : ℝ := max L_x 1
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right L_x 1)
  have hsysK : IsLipschitzParamODE Ω_x S_x Ω_θ T f h x K L_θ L_h L_hθ := by
    refine ⟨hsys.1, hsys.2.1, hsys.2.2.1, hsys.2.2.2.1, hsys.2.2.2.2.1, hsys.2.2.2.2.2.1,
      hsys.2.2.2.2.2.2.1, hK_pos.le, hsys.2.2.2.2.2.2.2.2.1, hsys.2.2.2.2.2.2.2.2.2.1,
      hsys.2.2.2.2.2.2.2.2.2.2.1, fun x₁ hx₁ x₂ hx₂ θ hθ ↦ ?_,
      hsys.2.2.2.2.2.2.2.2.2.2.2.2.1, hsys.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hsys.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
    exact (hsys.2.2.2.2.2.2.2.2.2.2.2.1 x₁ hx₁ x₂ hx₂ θ hθ).trans
      (mul_le_mul_of_nonneg_right (le_max_left L_x 1) (norm_nonneg _))
  have htraj := hsysK.norm_traj_sub_le hK_pos hΘ₁.1 hΘ₂.1 hΘ₁.2 hΘ₂.2 ht
  have hfst : ‖Θ₁.fst - Θ₂.fst‖ ≤ ‖Θ₁ - Θ₂‖ := norm_fst_le_paramInitLp hp (Θ₁ - Θ₂)
  have hsnd : ‖Θ₁.snd - Θ₂.snd‖ ≤ ‖Θ₁ - Θ₂‖ := norm_snd_le_paramInitLp hp (Θ₁ - Θ₂)
  have hLθ := hsys.2.2.2.2.2.2.2.2.1
  have hLh := hsys.2.2.2.2.2.2.2.2.2.1
  have hexp_mono : Real.exp (K * t) - 1 ≤ Real.exp (K * T) - 1 :=
    sub_le_sub_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hK_pos.le)) 1
  have hexp_nn : 0 ≤ Real.exp (K * t) - 1 :=
    sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hK_pos.le ht.1))
  have hnum : (K * ‖Θ₁.fst - Θ₂.fst‖ + L_θ * ‖Θ₁.snd - Θ₂.snd‖) / K ≤
      ((K + L_θ) / K) * ‖Θ₁ - Θ₂‖ := by
    rw [div_mul_eq_mul_div]; refine div_le_div_of_nonneg_right ?_ hK_pos.le; nlinarith
  have htraj' : ‖x Θ₁.fst Θ₁.snd t - x Θ₂.fst Θ₂.snd t‖ ≤
      (((K + L_θ) / K) * (Real.exp (K * T) - 1) + 1) * ‖Θ₁ - Θ₂‖ := by
    have h1 := mul_le_mul hnum hexp_mono hexp_nn (by positivity); linarith
  have hx₁S := (hsys.2.2.2.2.2.2.1 Θ₁.fst hΘ₁.1 Θ₁.snd hΘ₁.2).2.1 t ht
  have hx₂S := (hsys.2.2.2.2.2.2.1 Θ₂.fst hΘ₂.1 Θ₂.snd hΘ₂.2).2.1 t ht
  have hh1 := hsys.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (x Θ₁.fst Θ₁.snd t) hx₁S (x Θ₂.fst Θ₂.snd t) hx₂S Θ₁.snd hΘ₁.2
  have hh2 := hsys.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    (x Θ₂.fst Θ₂.snd t) hx₂S Θ₁.snd hΘ₁.2 Θ₂.snd hΘ₂.2
  calc
    ‖paramODEReadout p h x Θ₁ t - paramODEReadout p h x Θ₂ t‖
      ≤ ‖h (x Θ₁.fst Θ₁.snd t) Θ₁.snd - h (x Θ₂.fst Θ₂.snd t) Θ₁.snd‖ +
          ‖h (x Θ₂.fst Θ₂.snd t) Θ₁.snd - h (x Θ₂.fst Θ₂.snd t) Θ₂.snd‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ L_h * ‖x Θ₁.fst Θ₁.snd t - x Θ₂.fst Θ₂.snd t‖ + L_hθ * ‖Θ₁.snd - Θ₂.snd‖ :=
        add_le_add hh1 hh2
    _ ≤ L_h * ((((K + L_θ) / K) * (Real.exp (K * T) - 1) + 1) * ‖Θ₁ - Θ₂‖) +
          L_hθ * ‖Θ₁ - Θ₂‖ :=
        add_le_add (mul_le_mul_of_nonneg_left htraj' hLh)
          (mul_le_mul_of_nonneg_left hsnd hsys.2.2.2.2.2.2.2.2.2.2.1)
    _ = (L_h * (((K + L_θ) / K) * (Real.exp (K * T) - 1) + 1) + L_hθ) * ‖Θ₁ - Θ₂‖ := by ring

end ParamODESystem

end Papers.arxiv_2312_06857
