module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aniket Banerjee, Urvashi Verma, Satyam
   Narayan Srivastava, Rana D. Parshad, "An \"adaptive\" approach to control explosive aphid
   populations", arXiv:2310.03058 (v2), https://arxiv.org/abs/2310.03058v2. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_03058.Defs
public import Papers.arxiv_2310_03058.AppendixODE
public import Papers.arxiv_2310_03058.AppendixPositivity

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# VNLM Well-Posedness, Positivity, and Large-Data Blow-Up (`lem:l1`, `thm:t1t`)

This module formalizes well-posedness, positivity invariance, auxiliary threshold persistence,
and large-data finite-time blow-up for the variable carrying capacity logistic model
(VCM, `eq:1`–`eq:22a`) in `arXiv:2310.03058v2` under standard Lean axioms.

## Main declarations

* `vnlmRhs_contDiff`: $C^1$ regularity of the non-autonomous VNLM vector field.
* `isVNLMSol_iff_isODESolOn`, `isMaximalVNLMSol_iff_isMaximalODESolOn`,
  `isGlobalVNLMSol_iff_isGlobalODESolOn`: equivalence with Banach-space ODE solutions.
* `vnlm_local_existence_unique`, `vnlm_exists_maximal_or_global`: local existence, uniqueness,
  and maximal-continuation dichotomy.
* `vnlm_nonneg_of_nonneg_init`, `vnlm_nonneg_of_pos_init`, `vnlm_pos_of_pos_init`:
  non-negativity (`sn-article.tex:307-315`) and strict positivity of solutions.
* `vnlm_aux_threshold_persistence`: Lemma `lem:l1` (`sn-article.tex:316-329`).
* `vnlm_blowup_h_of_maximal`: finite-time blow-up of $h$ on any maximal finite interval.
* `vnlm_large_data_blowup`: Theorem `thm:t1t` (`sn-article.tex:332-340, 1015-1051`) together
  with large-data blow-up of $h$.
* `vnlm_cubic_discriminant_nonneg`: positivity of the cubic equilibrium discriminant (`eq:c3`).
* `vnlm_blowup_standing_nonvacuity`: concrete joint non-vacuity witness for
  `vnlm_large_data_blowup`.

## Source correspondence

* `sn-article.tex` (`arXiv:2310.03058v2`): `L307-340`, `L384-394`,
  `L1015-1051` (Lemmas `lemma:VNLM_1`, `lem:l1`, Theorem `thm:t1t`, and `eq:c3`).
-/

public section

open Filter Set Metric
open scoped Topology

namespace Papers.arxiv_2310_03058

/-! ### Vector Field Regularity and ODE Equivalence -/

private lemma carryingCapacity_contDiff (kmax kmin d : ℝ) :
    ContDiff ℝ 1 (carryingCapacity kmax kmin d) := by
  have heq : carryingCapacity kmax kmin d = fun t : ℝ ↦
      (kmax - kmin) * ((Real.cos (d * Real.pi * t) + 1) / 2) + kmin := by
    ext t
    exact carryingCapacity_def kmax kmin d t
  rw [heq]
  have hlin : ContDiff ℝ 1 (fun t : ℝ ↦ d * Real.pi * t) :=
    contDiff_const.mul contDiff_id
  have hcos : ContDiff ℝ 1 (fun t : ℝ ↦ Real.cos (d * Real.pi * t)) :=
    hlin.cos
  exact (contDiff_const.mul ((hcos.add contDiff_const).div_const 2)).add contDiff_const

/-- $C^1$ regularity of the non-autonomous VNLM vector field when $0 < k_{\min} \le k_{\max}$. -/
theorem vnlmRhs_contDiff {a r kmax kmin d : ℝ} (hkmin : 0 < kmin) (hk : kmin ≤ kmax) :
    ContDiff ℝ 1 (Function.uncurry (vnlmRhs a r kmax kmin d)) := by
  have heq : Function.uncurry (vnlmRhs a r kmax kmin d) = fun p : ℝ × (ℝ × ℝ) ↦
      (a * p.2.2, (r - p.2.1) * p.2.2 * (1 - p.2.2 / carryingCapacity kmax kmin d p.1)) := by
    ext p
    · simp [Function.uncurry, vnlmRhs_def]
    · simp [Function.uncurry, vnlmRhs_def]
  rw [heq]
  have hp1 : ContDiff ℝ 1 (fun p : ℝ × (ℝ × ℝ) ↦ p.1) := contDiff_fst
  have hp21 : ContDiff ℝ 1 (fun p : ℝ × (ℝ × ℝ) ↦ p.2.1) := contDiff_fst.comp contDiff_snd
  have hp22 : ContDiff ℝ 1 (fun p : ℝ × (ℝ × ℝ) ↦ p.2.2) := contDiff_snd.comp contDiff_snd
  have hk_cd : ContDiff ℝ 1 (fun p : ℝ × (ℝ × ℝ) ↦ carryingCapacity kmax kmin d p.1) :=
    (carryingCapacity_contDiff kmax kmin d).comp hp1
  have hk_ne : ∀ p : ℝ × (ℝ × ℝ), carryingCapacity kmax kmin d p.1 ≠ 0 :=
    fun p ↦ (carryingCapacity_pos hkmin hk).ne'
  have h1 : ContDiff ℝ 1 (fun p : ℝ × (ℝ × ℝ) ↦ a * p.2.2) :=
    contDiff_const.mul hp22
  have hdiv : ContDiff ℝ 1
      (fun p : ℝ × (ℝ × ℝ) ↦ p.2.2 / carryingCapacity kmax kmin d p.1) :=
    hp22.div hk_cd hk_ne
  have h2 : ContDiff ℝ 1
      (fun p : ℝ × (ℝ × ℝ) ↦ (r - p.2.1) * p.2.2 *
        (1 - p.2.2 / carryingCapacity kmax kmin d p.1)) :=
    ((contDiff_const.sub hp21).mul hp22).mul (contDiff_const.sub hdiv)
  exact h1.prodMk h2

/-- Equivalence between `IsVNLMSol` and `IsODESolOn` for `vnlmRhs`. -/
theorem isVNLMSol_iff_isODESolOn (a r kmax kmin d x0 : ℝ) (h x : ℝ → ℝ) (T : ℝ) :
    IsVNLMSol a r kmax kmin d x0 h x T ↔
      IsODESolOn (vnlmRhs a r kmax kmin d) 0 (0, x0) (fun t ↦ (h t, x t)) T := by
  rw [isVNLMSol_def, isODESolOn_def]
  constructor
  · rintro ⟨hT, hh0, hx0, hch, hcx, hderiv⟩
    refine ⟨hT, Prod.ext hh0 hx0, hch.prodMk hcx, fun t ht ↦ ?_⟩
    obtain ⟨dh, dx⟩ := hderiv t ht
    simpa [vnlmRhs_def] using dh.prodMk dx
  · rintro ⟨hT, h0, hc, hderiv⟩
    have h0' := Prod.ext_iff.mp h0
    refine ⟨hT, h0'.1, h0'.2, continuous_fst.comp_continuousOn hc,
      continuous_snd.comp_continuousOn hc, fun t ht ↦ ?_⟩
    have hd := hderiv t ht
    rw [vnlmRhs_def] at hd
    have dh : HasDerivWithinAt h (a * x t) (Ici 0) t :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t hd
    have dx : HasDerivWithinAt x
        ((r - h t) * x t * (1 - x t / carryingCapacity kmax kmin d t)) (Ici 0) t :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t hd
    exact ⟨dh, dx⟩

/-- Equivalence between `IsMaximalVNLMSol` and `IsMaximalODESolOn` for `vnlmRhs`. -/
theorem isMaximalVNLMSol_iff_isMaximalODESolOn (a r kmax kmin d x0 : ℝ)
    (h x : ℝ → ℝ) (T : ℝ) :
    IsMaximalVNLMSol a r kmax kmin d x0 h x T ↔
      IsMaximalODESolOn (vnlmRhs a r kmax kmin d) 0 (0, x0) (fun t ↦ (h t, x t)) T := by
  rw [isMaximalVNLMSol_def, isMaximalODESolOn_def, isVNLMSol_iff_isODESolOn]
  constructor
  · rintro ⟨hsol, hmax⟩
    refine ⟨hsol, fun T' X' hX' ↦ ?_⟩
    have hX'_eq : (fun t ↦ ((X' t).1, (X' t).2)) = X' := funext fun t ↦ Prod.eta (X' t)
    rw [← hX'_eq] at hX'
    exact hmax T' (fun t ↦ (X' t).1) (fun t ↦ (X' t).2)
      ((isVNLMSol_iff_isODESolOn a r kmax kmin d x0 _ _ T').mpr hX')
  · rintro ⟨hsol, hmax⟩
    refine ⟨hsol, fun T' h' x' hX' ↦ ?_⟩
    exact hmax T' (fun t ↦ (h' t, x' t))
      ((isVNLMSol_iff_isODESolOn a r kmax kmin d x0 h' x' T').mp hX')

/-- Equivalence between `IsGlobalVNLMSol` and `IsGlobalODESolOn` for `vnlmRhs`. -/
theorem isGlobalVNLMSol_iff_isGlobalODESolOn (a r kmax kmin d x0 : ℝ)
    (h x : ℝ → ℝ) :
    IsGlobalVNLMSol a r kmax kmin d x0 h x ↔
      IsGlobalODESolOn (vnlmRhs a r kmax kmin d) 0 (0, x0) (fun t ↦ (h t, x t)) := by
  rw [isGlobalVNLMSol_def, isGlobalODESolOn_def]
  constructor
  · rintro ⟨hh0, hx0, hch, hcx, hderiv⟩
    refine ⟨Prod.ext hh0 hx0, hch.prodMk hcx, fun t ht ↦ ?_⟩
    obtain ⟨dh, dx⟩ := hderiv t ht
    simpa [vnlmRhs_def] using dh.prodMk dx
  · rintro ⟨h0, hc, hderiv⟩
    have h0' := Prod.ext_iff.mp h0
    refine ⟨h0'.1, h0'.2, continuous_fst.comp_continuousOn hc,
      continuous_snd.comp_continuousOn hc, fun t ht ↦ ?_⟩
    have hd := hderiv t ht
    rw [vnlmRhs_def] at hd
    have dh : HasDerivWithinAt h (a * x t) (Ici 0) t :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t hd
    have dx : HasDerivWithinAt x
        ((r - h t) * x t * (1 - x t / carryingCapacity kmax kmin d t)) (Ici 0) t :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t hd
    exact ⟨dh, dx⟩

/-- Local existence and uniqueness for the VNLM system when $0 < k_{\min} \le k_{\max}$. -/
theorem vnlm_local_existence_unique (a r kmax kmin d x0 : ℝ)
    (hkmin : 0 < kmin) (hk : kmin ≤ kmax) :
    (∃ T > 0, ∃ h x : ℝ → ℝ, IsVNLMSol a r kmax kmin d x0 h x T) ∧
      (∀ T h₁ x₁ h₂ x₂,
        IsVNLMSol a r kmax kmin d x0 h₁ x₁ T →
        IsVNLMSol a r kmax kmin d x0 h₂ x₂ T →
        EqOn h₁ h₂ (Ico 0 T) ∧ EqOn x₁ x₂ (Ico 0 T)) := by
  obtain ⟨⟨T, hT, X, hX⟩, huniq⟩ :=
    ode_local_existence_unique (vnlmRhs_contDiff (a := a) (r := r) (d := d) hkmin hk) 0 (0, x0)
  refine ⟨?_, ?_⟩
  · have hX_eq : (fun t ↦ ((X t).1, (X t).2)) = X := funext fun t ↦ Prod.eta (X t)
    rw [← hX_eq] at hX
    exact ⟨T, hT, fun t ↦ (X t).1, fun t ↦ (X t).2,
      (isVNLMSol_iff_isODESolOn a r kmax kmin d x0 _ _ T).mpr hX⟩
  · intro T h₁ x₁ h₂ x₂ hs₁ hs₂
    have heq := huniq T (fun t ↦ (h₁ t, x₁ t)) (fun t ↦ (h₂ t, x₂ t))
      ((isVNLMSol_iff_isODESolOn a r kmax kmin d x0 h₁ x₁ T).mp hs₁)
      ((isVNLMSol_iff_isODESolOn a r kmax kmin d x0 h₂ x₂ T).mp hs₂)
    exact ⟨fun t ht ↦ (Prod.ext_iff.mp (heq ht)).1, fun t ht ↦ (Prod.ext_iff.mp (heq ht)).2⟩

/-- Maximal-interval continuation dichotomy for the VNLM system when
$0 < k_{\min} \le k_{\max}$. -/
theorem vnlm_exists_maximal_or_global (a r kmax kmin d x0 : ℝ)
    (hkmin : 0 < kmin) (hk : kmin ≤ kmax) :
    (∃ h x : ℝ → ℝ, IsGlobalVNLMSol a r kmax kmin d x0 h x) ∨
      ∃ Tstar > 0, ∃ h x : ℝ → ℝ, IsMaximalVNLMSol a r kmax kmin d x0 h x Tstar ∧
        ¬ BddAbove (Set.range fun t : Ico 0 Tstar ↦ ‖(h t, x t)‖) := by
  rcases exists_maximal_ode_or_unbounded
      (vnlmRhs_contDiff (a := a) (r := r) (d := d) hkmin hk) 0 (0, x0) with
    ⟨X, hX⟩ | ⟨Tstar, hTstar, X, hmax, hunb⟩
  · left
    have hX_eq : (fun t ↦ ((X t).1, (X t).2)) = X := funext fun t ↦ Prod.eta (X t)
    rw [← hX_eq] at hX
    exact ⟨fun t ↦ (X t).1, fun t ↦ (X t).2,
      (isGlobalVNLMSol_iff_isGlobalODESolOn a r kmax kmin d x0 _ _).mpr hX⟩
  · right
    have hX_eq : (fun t ↦ ((X t).1, (X t).2)) = X := funext fun t ↦ Prod.eta (X t)
    rw [← hX_eq] at hmax hunb
    exact ⟨Tstar, hTstar, fun t ↦ (X t).1, fun t ↦ (X t).2,
      (isMaximalVNLMSol_iff_isMaximalODESolOn a r kmax kmin d x0 _ _ Tstar).mpr hmax, hunb⟩

private lemma vnlm_maximal_unbounded {a r kmax kmin d x0 Tstar : ℝ} {h x : ℝ → ℝ}
    (hkmin : 0 < kmin) (hk : kmin ≤ kmax)
    (hmax : IsMaximalVNLMSol a r kmax kmin d x0 h x Tstar) :
    ¬ BddAbove (Set.range fun t : Ico 0 Tstar ↦ ‖(h t, x t)‖) :=
  maximal_ode_unbounded (vnlmRhs_contDiff (a := a) (r := r) (d := d) hkmin hk)
    ((isMaximalVNLMSol_iff_isMaximalODESolOn a r kmax kmin d x0 h x Tstar).mp hmax)

/-! ### Non-Negativity, Strict Positivity, and Threshold Persistence (`lem:qp`, `lem:l1`) -/

/-- Non-negativity invariance (`sn-article.tex:307-315`) for VNLM solutions from $x_0 \ge 0$ when
$a \ge 0$ and $0 < k_{\min} \le k_{\max}$, proved via `appendix_quasi_positivity` on the
3D autonomous system $(h, x, s)$ with $s' = 1$. -/
theorem vnlm_nonneg_of_nonneg_init {a r kmax kmin d x0 T : ℝ} {h x : ℝ → ℝ}
    (ha : 0 ≤ a) (hkmin : 0 < kmin) (hk : kmin ≤ kmax) (hx0 : 0 ≤ x0)
    (hsol : IsVNLMSol a r kmax kmin d x0 h x T) :
    ∀ t ∈ Ico 0 T, 0 ≤ h t ∧ 0 ≤ x t := by
  let f : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun z ↦
    ![a * z 1, (r - z 0) * z 1 * (1 - z 1 / carryingCapacity kmax kmin d (z 2)), 1]
  have hf : ContDiff ℝ 1 f := by
    rw [contDiff_pi]
    intro i
    fin_cases i
    · dsimp [f]
      exact contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 1)
    · dsimp [f]
      have hz0 : ContDiff ℝ 1 (fun z : Fin 3 → ℝ ↦ z 0) :=
        contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 0
      have hz1 : ContDiff ℝ 1 (fun z : Fin 3 → ℝ ↦ z 1) :=
        contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 1
      have hz2 : ContDiff ℝ 1 (fun z : Fin 3 → ℝ ↦ z 2) :=
        contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 2
      have hk_cd : ContDiff ℝ 1 (fun z : Fin 3 → ℝ ↦ carryingCapacity kmax kmin d (z 2)) :=
        (carryingCapacity_contDiff kmax kmin d).comp hz2
      have hk_ne : ∀ z : Fin 3 → ℝ, carryingCapacity kmax kmin d (z 2) ≠ 0 :=
        fun z ↦ (carryingCapacity_pos hkmin hk).ne'
      exact ((contDiff_const.sub hz0).mul hz1).mul (contDiff_const.sub (hz1.div hk_cd hk_ne))
    · dsimp [f]
      exact contDiff_const
  have hqp : IsQuasiPositive f := by
    rw [isQuasiPositive_def]
    intro i z hz hzi
    fin_cases i
    · simp only [f]
      exact mul_nonneg ha (hz 1)
    · have hzi' : z 1 = 0 := hzi
      simp [f, hzi']
    · simp [f]
  let X0 : Fin 3 → ℝ := ![0, x0, 0]
  have hX0 : ∀ i : Fin 3, 0 ≤ X0 i := by
    intro i
    fin_cases i <;> simp [X0, hx0]
  let X : ℝ → Fin 3 → ℝ := fun t ↦ ![h t, x t, t]
  obtain ⟨hT, hh0, hx0_eq, hch, hcx, hderiv⟩ := (isVNLMSol_def a r kmax kmin d x0 h x T).mp hsol
  have hsys : IsSystemSol f X0 X T := by
    rw [isSystemSol_def]
    refine ⟨hT, ?_, ?_, ?_⟩
    · ext i
      fin_cases i <;> simp [X, X0, hh0, hx0_eq]
    · rw [continuousOn_pi]
      intro i
      fin_cases i
      · dsimp [X]; exact hch
      · dsimp [X]; exact hcx
      · dsimp [X]; exact continuous_id.continuousOn
    · intro t ht
      rw [hasDerivWithinAt_pi]
      intro i
      obtain ⟨dh, dx⟩ := hderiv t ht
      fin_cases i
      · dsimp [X, f]; exact dh
      · dsimp [X, f]; exact dx
      · dsimp [X, f]; exact hasDerivWithinAt_id t (Ici 0)
  have hnonneg := appendix_quasi_positivity hf hqp hX0 hsys
  intro t ht
  exact ⟨hnonneg t ht 0, hnonneg t ht 1⟩

/-- Non-negativity invariance (`sn-article.tex:307-315`) for VNLM solutions from $x_0 > 0$. -/
theorem vnlm_nonneg_of_pos_init {a r kmax kmin d x0 T : ℝ} {h x : ℝ → ℝ}
    (ha : 0 ≤ a) (hkmin : 0 < kmin) (hk : kmin ≤ kmax) (hx0 : 0 < x0)
    (hsol : IsVNLMSol a r kmax kmin d x0 h x T) :
    ∀ t ∈ Ico 0 T, 0 ≤ h t ∧ 0 ≤ x t :=
  vnlm_nonneg_of_nonneg_init ha hkmin hk (le_of_lt hx0) hsol

/-- Strict positivity of $x(t)$ and monotonicity (resp. strict monotonicity and positivity
of $h(t)$ when $a > 0$) for VNLM solutions from $x_0 > 0$. -/
theorem vnlm_pos_of_pos_init {a r kmax kmin d x0 T : ℝ} {h x : ℝ → ℝ}
    (ha : 0 ≤ a) (hkmin : 0 < kmin) (hk : kmin ≤ kmax) (hx0 : 0 < x0)
    (hsol : IsVNLMSol a r kmax kmin d x0 h x T) :
    (∀ t ∈ Ico 0 T, 0 < x t) ∧ MonotoneOn h (Ico 0 T) ∧
      (0 < a → StrictMonoOn h (Ico 0 T) ∧ ∀ t ∈ Ioo 0 T, 0 < h t) := by
  have hnonneg := vnlm_nonneg_of_pos_init ha hkmin hk hx0 hsol
  obtain ⟨hT, hh0, hx0_eq, hch, hcx, hderiv⟩ := (isVNLMSol_def a r kmax kmin d x0 h x T).mp hsol
  have hx_pos : ∀ t ∈ Ico 0 T, 0 < x t := by
    intro t₁ ht₁
    rcases eq_or_lt_of_le ht₁.1 with rfl | ht₁_pos
    · rw [hx0_eq]; exact hx0
    · let φ : ℝ → ℝ := fun s ↦ (r - h s) * (1 - x s / carryingCapacity kmax kmin d s)
      have hsub : Icc 0 t₁ ⊆ Ico 0 T := Icc_subset_Ico_right ht₁.2
      have hck : ContinuousOn (carryingCapacity kmax kmin d) (Icc 0 t₁) :=
        (carryingCapacity_contDiff kmax kmin d).continuous.continuousOn
      have hφ_cont : ContinuousOn (fun s ↦ |φ s|) (Icc 0 t₁) := by
        refine ContinuousOn.abs ?_
        refine (continuousOn_const.sub (hch.mono hsub)).mul ?_
        refine continuousOn_const.sub ((hcx.mono hsub).div hck fun s _ ↦ ?_)
        exact (carryingCapacity_pos hkmin hk).ne'
      obtain ⟨M₀, _, hM₀⟩ :=
        isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr (le_of_lt ht₁_pos)⟩ hφ_cont
      let M : ℝ := |φ M₀|
      have hM_bound : ∀ s ∈ Icc 0 t₁, -M ≤ φ s := by
        intro s hs
        have hle : |φ s| ≤ M := hM₀ hs
        exact neg_le_of_abs_le hle
      let ψ : ℝ → ℝ := fun s ↦ x s * Real.exp (M * s)
      have hψ_cont : ContinuousOn ψ (Icc 0 t₁) :=
        (hcx.mono hsub).mul ((continuous_const.mul continuous_id).rexp.continuousOn)
      have hψ_mono : MonotoneOn ψ (Icc 0 t₁) := by
        refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t₁)
          (f' := fun s ↦ (φ s + M) * x s * Real.exp (M * s)) hψ_cont
          (fun s hs ↦ ?_) (fun s hs ↦ ?_)
        · rw [interior_Icc] at hs
          have hs_mem : s ∈ Ioo 0 T := ⟨hs.1, lt_trans hs.2 ht₁.2⟩
          have dx := (hsol.hasDerivAt_of_mem_Ioo hs_mem).2
          have dexp : HasDerivAt (fun u ↦ Real.exp (M * u)) (M * Real.exp (M * s)) s := by
            have h1 : HasDerivAt (fun u : ℝ ↦ M * u) M s := by
              simpa using (hasDerivAt_id s).const_mul M
            exact (h1.exp).congr_deriv (mul_comm _ _)
          have hprod := dx.mul dexp
          have heq : (r - h s) * x s * (1 - x s / carryingCapacity kmax kmin d s) *
                Real.exp (M * s) + x s * (M * Real.exp (M * s)) =
              (φ s + M) * x s * Real.exp (M * s) := by
            dsimp [φ]
            ring
          rw [heq] at hprod
          exact hprod.hasDerivWithinAt
        · rw [interior_Icc] at hs
          have hs_mem : s ∈ Ico 0 T := ⟨le_of_lt hs.1, lt_trans hs.2 ht₁.2⟩
          have hφM : 0 ≤ φ s + M := by linarith [hM_bound s (Ioo_subset_Icc_self hs)]
          exact mul_nonneg (mul_nonneg hφM (hnonneg s hs_mem).2) (le_of_lt (Real.exp_pos _))
      have hle := hψ_mono (left_mem_Icc.mpr (le_of_lt ht₁_pos))
        (right_mem_Icc.mpr (le_of_lt ht₁_pos)) (le_of_lt ht₁_pos)
      dsimp only [ψ] at hle
      rw [hx0_eq, mul_zero, Real.exp_zero, mul_one] at hle
      have hexp_pos : 0 < Real.exp (M * t₁) := Real.exp_pos _
      by_contra hnot
      push Not at hnot
      have hprod_nonpos : x t₁ * Real.exp (M * t₁) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hnot (le_of_lt hexp_pos)
      linarith
  have hh_mono : MonotoneOn h (Ico 0 T) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico 0 T)
      (f' := fun t ↦ a * x t) hch (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · rw [interior_Ico] at ht
      exact (hsol.hasDerivAt_of_mem_Ioo ht).1.hasDerivWithinAt
    · rw [interior_Ico] at ht
      exact mul_nonneg ha (hnonneg t (Ioo_subset_Ico_self ht)).2
  refine ⟨hx_pos, hh_mono, fun ha_pos ↦ ?_⟩
  have hh_smono : StrictMonoOn h (Ico 0 T) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ico 0 T)
      (f' := fun t ↦ a * x t) hch (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · rw [interior_Ico] at ht
      exact (hsol.hasDerivAt_of_mem_Ioo ht).1.hasDerivWithinAt
    · rw [interior_Ico] at ht
      exact mul_pos ha_pos (hx_pos t (Ioo_subset_Ico_self ht))
  refine ⟨hh_smono, fun t ht ↦ ?_⟩
  rw [← hh0]
  exact hh_smono ⟨le_rfl, hT⟩ (Ioo_subset_Ico_self ht) ht.1

/-- **Lemma `lem:l1`** (`sn-article.tex:316-329`): for any $\varepsilon > 0$, there exist
$\delta > 0$ and $x_0^* > 0$ (namely $x_0^* > k_{\max}(r/(a k_{\min}) + 1) + \varepsilon$)
for which a local VNLM solution extends beyond $\delta$ and every VNLM solution starting from
$x_0^*$ stays strictly above $k_{\max}(r/(a k_{\min}) + 1) +
  \varepsilon$ on $[0, \min(T, \delta]]$. -/
theorem vnlm_aux_threshold_persistence (a r kmax kmin d : ℝ)
    (ha : 0 < a) (hkmin : 0 < kmin) (hk : kmin ≤ kmax) :
    ∀ ε > 0, ∃ δ > 0, ∃ x0star > 0,
      (∃ T > δ, ∃ h x : ℝ → ℝ, IsVNLMSol a r kmax kmin d x0star h x T) ∧
      ∀ T h x, IsVNLMSol a r kmax kmin d x0star h x T →
        ∀ t ∈ Ico 0 T, t ≤ δ → vnlmThreshold a r kmax kmin + ε < x t := by
  let _ := ha
  intro ε hε
  let x0star : ℝ := max (vnlmThreshold a r kmax kmin) 0 + ε + 1
  have hx0star_pos : 0 < x0star := by
    have hmax_nonneg : 0 ≤ max (vnlmThreshold a r kmax kmin) 0 := le_max_right _ _
    linarith
  have hx0star_gt : vnlmThreshold a r kmax kmin + ε < x0star := by
    have hle : vnlmThreshold a r kmax kmin ≤ max (vnlmThreshold a r kmax kmin) 0 := le_max_left _ _
    linarith
  obtain ⟨⟨T₀, hT₀, h₀, x₀, hsol₀⟩, huniq⟩ :=
    vnlm_local_existence_unique a r kmax kmin d x0star hkmin hk
  obtain ⟨_, _, hx₀_0, _, hcx₀, _⟩ := (isVNLMSol_def a r kmax kmin d x0star h₀ x₀ T₀).mp hsol₀
  have hx₀_cont : ContinuousWithinAt x₀ (Ico 0 T₀) 0 :=
    hcx₀ 0 ⟨le_rfl, hT₀⟩
  have hev : ∀ᶠ t in nhdsWithin 0 (Ico 0 T₀), vnlmThreshold a r kmax kmin + ε < x₀ t := by
    have hlt : vnlmThreshold a r kmax kmin + ε < x₀ 0 := by rwa [hx₀_0]
    exact (tendsto_order.mp hx₀_cont.tendsto).1 _ hlt
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ₁, hδ₁, hball⟩ := hev
  let δ : ℝ := min (T₀ / 2) (δ₁ / 2)
  have hδ : 0 < δ := lt_min (half_pos hT₀) (half_pos hδ₁)
  have hδ_lt_T₀ : δ < T₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hT₀)
  refine ⟨δ, hδ, x0star, hx0star_pos, ⟨T₀, hδ_lt_T₀, h₀, x₀, hsol₀⟩, ?_⟩
  intro T h x hsol t ht htδ
  have ht_T₀ : t < T₀ := lt_of_le_of_lt htδ hδ_lt_T₀
  let Tmin : ℝ := min T T₀
  have hTmin_pos : 0 < Tmin := lt_min (lt_of_le_of_lt ht.1 ht.2) hT₀
  have h_eq := (huniq Tmin h x h₀ x₀ (hsol.mono hTmin_pos (min_le_left _ _))
    (hsol₀.mono hTmin_pos (min_le_right _ _))).2 ⟨ht.1, lt_min ht.2 ht_T₀⟩
  rw [h_eq]
  refine hball ?_ ⟨ht.1, ht_T₀⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
  exact lt_of_le_of_lt htδ (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ₁))

/-! ### Blow-Up of $h$ on Any Finite Maximal Interval -/

/-- For $a > 0$, $0 < k_{\min} \le k_{\max}$, and $x_0 > 0$, any maximal finite VNLM solution on
$[0, T^*)$ satisfies $\sup_{t \in [0, T^*)} h(t) = +\infty$,
$\lim_{t \nearrow T^*} h(t) = +\infty$, and `LimsupBlowsUpAt h Tstar`. -/
theorem vnlm_blowup_h_of_maximal {a r kmax kmin d x0 Tstar : ℝ} {h x : ℝ → ℝ}
    (ha : 0 < a) (hkmin : 0 < kmin) (hk : kmin ≤ kmax) (hx0 : 0 < x0)
    (hmax : IsMaximalVNLMSol a r kmax kmin d x0 h x Tstar) :
    ¬ BddAbove (h '' Ico 0 Tstar) ∧
      Tendsto h (nhdsWithin Tstar (Iio Tstar)) atTop ∧
      LimsupBlowsUpAt h Tstar := by
  obtain ⟨hsol, _⟩ := (isMaximalVNLMSol_def a r kmax kmin d x0 h x Tstar).mp hmax
  have hnonneg := vnlm_nonneg_of_pos_init (le_of_lt ha) hkmin hk hx0 hsol
  obtain ⟨hx_pos, hh_mono, _⟩ := vnlm_pos_of_pos_init (le_of_lt ha) hkmin hk hx0 hsol
  obtain ⟨hTstar, hh0, hx0_eq, hch, hcx, _⟩ := (isVNLMSol_def a r kmax kmin d x0 h x Tstar).mp hsol
  have hunb_h : ¬ BddAbove (h '' Ico 0 Tstar) := by
    intro hbdd
    obtain ⟨H, hH⟩ := hbdd
    have hh_le : ∀ t ∈ Ico 0 Tstar, h t ≤ H := fun t ht ↦ hH ⟨t, ht, rfl⟩
    have hH_nonneg : 0 ≤ H := by
      have h0 : h 0 ≤ H := hh_le 0 ⟨le_rfl, hTstar⟩
      rwa [hh0] at h0
    let C₁ : ℝ := |r| + H
    let C₂ : ℝ := C₁ / (a * kmin)
    have hC₁_nonneg : 0 ≤ C₁ := by positivity
    have hC₂_nonneg : 0 ≤ C₂ := by positivity
    let φ : ℝ → ℝ := fun t ↦ Real.log (x t) - C₁ * t - C₂ * h t
    have hφ_cont : ContinuousOn φ (Ico 0 Tstar) := by
      refine ((hcx.log fun t ht ↦ (hx_pos t ht).ne').sub
        (continuousOn_const.mul continuousOn_id)).sub (continuousOn_const.mul hch)
    have hφ_ant : AntitoneOn φ (Ico 0 Tstar) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ico 0 Tstar)
        (f' := fun t ↦ (r - h t) - (r - h t) * (x t / carryingCapacity kmax kmin d t) -
          C₁ - C₂ * (a * x t)) hφ_cont (fun t ht ↦ ?_) (fun t ht ↦ ?_)
      · rw [interior_Ico] at ht
        obtain ⟨dh, dx⟩ := hsol.hasDerivAt_of_mem_Ioo ht
        have hx_ne : x t ≠ 0 := (hx_pos t (Ioo_subset_Ico_self ht)).ne'
        have dlog : HasDerivAt (fun s ↦ Real.log (x s))
            ((r - h t) - (r - h t) * (x t / carryingCapacity kmax kmin d t)) t := by
          have d1 := dx.log hx_ne
          refine d1.congr_deriv ?_
          field_simp [hx_ne]
        have dsub := ((dlog.sub ((hasDerivAt_id t).const_mul C₁)).sub (dh.const_mul C₂))
        exact (dsub.congr_deriv (by ring)).hasDerivWithinAt
      · rw [interior_Ico] at ht
        have ht_mem : t ∈ Ico 0 Tstar := Ioo_subset_Ico_self ht
        have hx_t_pos : 0 < x t := hx_pos t ht_mem
        have hk_t_ge : kmin ≤ carryingCapacity kmax kmin d t := kmin_le_carryingCapacity hk
        have h1 : (r - h t) - C₁ ≤ 0 := by
          have := (hnonneg t ht_mem).1
          have := le_abs_self r
          dsimp [C₁]
          linarith
        have h2 : -(r - h t) ≤ C₁ := by
          have := hh_le t ht_mem
          have := neg_le_abs r
          dsimp [C₁]
          linarith
        have hx_div_nonneg : 0 ≤ x t / carryingCapacity kmax kmin d t :=
          div_nonneg (le_of_lt hx_t_pos) (le_of_lt (carryingCapacity_pos hkmin hk))
        have h3 : -(r - h t) * (x t / carryingCapacity kmax kmin d t) ≤
            C₁ * (x t / carryingCapacity kmax kmin d t) :=
          mul_le_mul_of_nonneg_right h2 hx_div_nonneg
        have h4 : C₁ * (x t / carryingCapacity kmax kmin d t) ≤ C₁ * (x t / kmin) := by
          refine mul_le_mul_of_nonneg_left ?_ hC₁_nonneg
          exact div_le_div_of_nonneg_left (le_of_lt hx_t_pos) hkmin hk_t_ge
        have h5 : C₁ * (x t / kmin) = C₂ * (a * x t) := by
          dsimp [C₂]
          field_simp [ne_of_gt ha, ne_of_gt hkmin]
        linarith
    let M_x : ℝ := Real.exp (Real.log x0 + C₁ * Tstar + C₂ * H)
    have hx_bdd : ∀ t ∈ Ico 0 Tstar, x t ≤ M_x := by
      intro t ht
      have hle := hφ_ant ⟨le_rfl, hTstar⟩ ht ht.1
      dsimp only [φ] at hle
      rw [hx0_eq, mul_zero, hh0, mul_zero, sub_zero, sub_zero] at hle
      have hlog_le : Real.log (x t) ≤ Real.log x0 + C₁ * Tstar + C₂ * H := by
        have ht_le : C₁ * t ≤ C₁ * Tstar := mul_le_mul_of_nonneg_left (le_of_lt ht.2) hC₁_nonneg
        have hh_mul_le : C₂ * h t ≤ C₂ * H := mul_le_mul_of_nonneg_left (hh_le t ht) hC₂_nonneg
        linarith
      calc x t = Real.exp (Real.log (x t)) := (Real.exp_log (hx_pos t ht)).symm
        _ ≤ M_x := Real.exp_le_exp.mpr hlog_le
    refine vnlm_maximal_unbounded hkmin hk hmax ⟨max H M_x, ?_⟩
    rintro _ ⟨⟨t, ht⟩, rfl⟩
    dsimp only
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (hnonneg t ht).1, abs_of_nonneg (hnonneg t ht).2]
    exact max_le_max (hh_le t ht) (hx_bdd t ht)
  have htend : Tendsto h (nhdsWithin Tstar (Iio Tstar)) atTop := by
    rw [Filter.tendsto_atTop]
    intro B
    rw [not_bddAbove_iff] at hunb_h
    obtain ⟨y, ⟨t₀, ht₀, rfl⟩, hy⟩ := hunb_h B
    filter_upwards [Ioo_mem_nhdsLT ht₀.2] with t ht
    exact le_trans (le_of_lt hy)
      (hh_mono ht₀ ⟨le_trans ht₀.1 (le_of_lt ht.1), ht.2⟩ (le_of_lt ht.1))
  exact ⟨hunb_h, htend, limsupBlowsUpAt_of_tendsto_atTop htend⟩

/-! ### Large-Data Finite-Time Blow-Up (`thm:t1t`) and Non-Vacuity -/

private lemma vnlm_persist_ge_two_kmax {a r kmax kmin d x0 T t₀ : ℝ} {h x : ℝ → ℝ}
    (ha : 0 ≤ a) (hkmin : 0 < kmin) (hk : kmin ≤ kmax) (hx0 : 0 < x0)
    (hsol : IsVNLMSol a r kmax kmin d x0 h x T)
    (ht₀ : t₀ ∈ Ico 0 T) (hht₀ : r ≤ h t₀) (hxt₀ : 2 * kmax ≤ x t₀) :
    (∀ t ∈ Ico t₀ T, 2 * kmax ≤ x t) ∧ MonotoneOn x (Ico t₀ T) := by
  have hkmax_pos : 0 < kmax := lt_of_lt_of_le hkmin hk
  obtain ⟨hx_pos, hh_mono, _⟩ := vnlm_pos_of_pos_init ha hkmin hk hx0 hsol
  obtain ⟨_, _, _, _, hcx, _⟩ := (isVNLMSol_def a r kmax kmin d x0 h x T).mp hsol
  have hpersist : ∀ t ∈ Ico t₀ T, 2 * kmax ≤ x t := by
    by_contra! hex
    obtain ⟨s₁, hs₁_mem, hs₁_lt⟩ := hex
    have hs₁_T : s₁ < T := hs₁_mem.2
    have hsub : Icc t₀ s₁ ⊆ Ico 0 T := fun u hu ↦ ⟨le_trans ht₀.1 hu.1, lt_of_le_of_lt hu.2 hs₁_T⟩
    let S : Set ℝ := {s ∈ Icc t₀ s₁ | 2 * kmax ≤ x s}
    have hS_ne : S.Nonempty := ⟨t₀, ⟨⟨le_rfl, hs₁_mem.1⟩, hxt₀⟩⟩
    have hS_bdd : BddAbove S := ⟨s₁, fun s hs ↦ hs.1.2⟩
    have hS_closed : IsClosed S :=
      (hcx.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    let s₀ : ℝ := sSup S
    have hs₀_mem : s₀ ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
    have hs₀_lt : s₀ < s₁ := by
      rcases eq_or_lt_of_le hs₀_mem.1.2 with heq | hlt
      · rw [heq] at hs₀_mem
        linarith [hs₀_mem.2]
      · exact hlt
    have hnot_after : ∀ u ∈ Ioc s₀ s₁, x u < 2 * kmax := by
      intro u hu
      by_contra hle
      push Not at hle
      have hu_S : u ∈ S := ⟨⟨le_trans hs₀_mem.1.1 (le_of_lt hu.1), hu.2⟩, hle⟩
      exact not_lt_of_ge (le_csSup hS_bdd hu_S) hu.1
    have hcont_s₀ : ContinuousWithinAt x (Icc s₀ s₁) s₀ :=
      (hcx.mono hsub s₀ hs₀_mem.1).mono (Icc_subset_Icc_left hs₀_mem.1.1)
    have hev_gt : ∀ᶠ u in nhdsWithin s₀ (Icc s₀ s₁), kmax < x u := by
      have hlt : kmax < x s₀ := by linarith [hs₀_mem.2]
      exact (tendsto_order.mp hcont_s₀.tendsto).1 kmax hlt
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_gt
    obtain ⟨η, hη, hball⟩ := hev_gt
    let s₂ : ℝ := min s₁ (s₀ + η / 2)
    have hs₀_lt_s₂ : s₀ < s₂ := lt_min hs₀_lt (by linarith)
    have hs₂_le_s₁ : s₂ ≤ s₁ := min_le_left _ _
    have hk_lt_on : ∀ u ∈ Icc s₀ s₂, kmax < x u := by
      intro u hu
      refine hball ?_ ⟨hu.1, le_trans hu.2 hs₂_le_s₁⟩
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hu.1)]
      have hu_le : u ≤ s₀ + η / 2 := le_trans hu.2 (min_le_right _ _)
      linarith
    have hx_mono_sub : MonotoneOn x (Icc s₀ s₂) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc s₀ s₂)
        (f' := fun u ↦ (r - h u) * x u * (1 - x u / carryingCapacity kmax kmin d u))
        ((hcx.mono hsub).mono (Icc_subset_Icc hs₀_mem.1.1 hs₂_le_s₁))
        (fun u hu ↦ ?_) (fun u hu ↦ ?_)
      · rw [interior_Icc] at hu
        have hu_mem : u ∈ Ioo 0 T :=
          ⟨lt_of_le_of_lt (le_trans ht₀.1 hs₀_mem.1.1) hu.1,
           lt_trans (lt_of_lt_of_le hu.2 hs₂_le_s₁) hs₁_T⟩
        exact (hsol.hasDerivAt_of_mem_Ioo hu_mem).2.hasDerivWithinAt
      · rw [interior_Icc] at hu
        have hu_Ico : u ∈ Ico 0 T :=
          ⟨le_trans ht₀.1 (le_trans hs₀_mem.1.1 (le_of_lt hu.1)),
           lt_trans (lt_of_lt_of_le hu.2 hs₂_le_s₁) hs₁_T⟩
        have hhu : r ≤ h u :=
          le_trans hht₀ (hh_mono ht₀ hu_Ico (le_trans hs₀_mem.1.1 (le_of_lt hu.1)))
        have hku_pos : 0 < carryingCapacity kmax kmin d u := carryingCapacity_pos hkmin hk
        have hku_le : carryingCapacity kmax kmin d u ≤ kmax := carryingCapacity_le_kmax hk
        have hxu_gt : kmax < x u := hk_lt_on u (Ioo_subset_Icc_self hu)
        have hratio_gt : 1 < x u / carryingCapacity kmax kmin d u :=
          (one_lt_div hku_pos).mpr (lt_of_le_of_lt hku_le hxu_gt)
        have hfac1 : r - h u ≤ 0 := sub_nonpos.mpr hhu
        have hfac2 : 1 - x u / carryingCapacity kmax kmin d u ≤ 0 :=
          sub_nonpos.mpr (le_of_lt hratio_gt)
        have hprod1 : (r - h u) * x u ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hfac1 (le_of_lt (hx_pos u hu_Ico))
        exact mul_nonneg_of_nonpos_of_nonpos hprod1 hfac2
    have hs₂_ge : 2 * kmax ≤ x s₂ :=
      le_trans hs₀_mem.2 (hx_mono_sub (left_mem_Icc.mpr (le_of_lt hs₀_lt_s₂))
        (right_mem_Icc.mpr (le_of_lt hs₀_lt_s₂)) (le_of_lt hs₀_lt_s₂))
    have hs₂_lt : x s₂ < 2 * kmax := hnot_after s₂ ⟨hs₀_lt_s₂, hs₂_le_s₁⟩
    linarith
  refine ⟨hpersist, ?_⟩
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico t₀ T)
    (f' := fun u ↦ (r - h u) * x u * (1 - x u / carryingCapacity kmax kmin d u))
    (hcx.mono (Ico_subset_Ico_left ht₀.1)) (fun u hu ↦ ?_) (fun u hu ↦ ?_)
  · rw [interior_Ico] at hu
    exact (hsol.hasDerivAt_of_mem_Ioo ⟨lt_of_le_of_lt ht₀.1 hu.1, hu.2⟩).2.hasDerivWithinAt
  · rw [interior_Ico] at hu
    have hu_Ico : u ∈ Ico 0 T := ⟨le_trans ht₀.1 (le_of_lt hu.1), hu.2⟩
    have hhu : r ≤ h u := le_trans hht₀ (hh_mono ht₀ hu_Ico (le_of_lt hu.1))
    have hku_pos : 0 < carryingCapacity kmax kmin d u := carryingCapacity_pos hkmin hk
    have hku_le : carryingCapacity kmax kmin d u ≤ kmax := carryingCapacity_le_kmax hk
    have hxu_ge : 2 * kmax ≤ x u := hpersist u (Ioo_subset_Ico_self hu)
    have hratio_gt : 1 < x u / carryingCapacity kmax kmin d u :=
      (one_lt_div hku_pos).mpr (by linarith)
    have hfac1 : r - h u ≤ 0 := sub_nonpos.mpr hhu
    have hfac2 : 1 - x u / carryingCapacity kmax kmin d u ≤ 0 :=
      sub_nonpos.mpr (le_of_lt hratio_gt)
    exact mul_nonneg_of_nonpos_of_nonpos
      (mul_nonpos_of_nonpos_of_nonneg hfac1 (le_of_lt (hx_pos u hu_Ico))) hfac2

private lemma vnlm_no_global_from_threshold {a r kmax kmin d x0 t₀ : ℝ} {h x : ℝ → ℝ}
    (ha : 0 < a) (hkmin : 0 < kmin) (hk : kmin ≤ kmax) (hx0 : 0 < x0)
    (hglob : IsGlobalVNLMSol a r kmax kmin d x0 h x)
    (ht₀ : 0 ≤ t₀) (hht₀ : r ≤ h t₀) (hxt₀ : 2 * kmax ≤ x t₀) :
    False := by
  have hkmax_pos : 0 < kmax := lt_of_lt_of_le hkmin hk
  have hsol_1 := hglob.toIsVNLMSol (by linarith : 0 < t₀ + 2)
  have hx_pos_1 := (vnlm_pos_of_pos_init (le_of_lt ha) hkmin hk hx0 hsol_1).1
  have hxt₁_pos : 0 < x (t₀ + 1) := hx_pos_1 (t₀ + 1) ⟨by linarith, by linarith⟩
  let t₁ : ℝ := t₀ + 1 + 1 / (a * x (t₀ + 1))
  have ht₁_gt : t₀ + 1 < t₁ := by
    have : 0 < 1 / (a * x (t₀ + 1)) := by positivity
    linarith
  have hsol := hglob.toIsVNLMSol (by linarith : 0 < t₁ + 1)
  obtain ⟨hx_pos, hh_mono, _⟩ := vnlm_pos_of_pos_init (le_of_lt ha) hkmin hk hx0 hsol
  obtain ⟨hpersist, _⟩ := vnlm_persist_ge_two_kmax (le_of_lt ha) hkmin hk hx0 hsol
    ⟨ht₀, by linarith⟩ hht₀ hxt₀
  obtain ⟨_, _, _, hch, hcx, _⟩ := (isVNLMSol_def a r kmax kmin d x0 h x (t₁ + 1)).mp hsol
  have hh_sub : h (t₀ + 1) - h t₀ ≥ 2 * a * kmax := by
    let φ : ℝ → ℝ := fun s ↦ h s - (2 * a * kmax) * s
    have hφ_cont : ContinuousOn φ (Icc t₀ (t₀ + 1)) :=
      (hch.mono fun s (hs : s ∈ Icc t₀ (t₀ + 1)) ↦ ⟨le_trans ht₀ hs.1, by linarith [hs.2]⟩).sub
        (continuousOn_const.mul continuousOn_id)
    have hφ_mono : MonotoneOn φ (Icc t₀ (t₀ + 1)) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc t₀ (t₀ + 1))
        (f' := fun s ↦ a * x s - 2 * a * kmax) hφ_cont (fun s hs ↦ ?_) (fun s hs ↦ ?_)
      · rw [interior_Icc] at hs
        have hs_Ioo : s ∈ Ioo 0 (t₁ + 1) := ⟨lt_of_le_of_lt ht₀ hs.1, by linarith [hs.2]⟩
        have d1 := ((hsol.hasDerivAt_of_mem_Ioo hs_Ioo).1.sub
          ((hasDerivAt_id s).const_mul (2 * a * kmax)))
        exact (d1.congr_deriv (by ring)).hasDerivWithinAt
      · rw [interior_Icc] at hs
        have hs_Ico : s ∈ Ico t₀ (t₁ + 1) := ⟨le_of_lt hs.1, by linarith [hs.2]⟩
        have hxs : 2 * kmax ≤ x s := hpersist s hs_Ico
        have : 2 * a * kmax ≤ a * x s := by nlinarith
        linarith
    have hle := hφ_mono (left_mem_Icc.mpr (by linarith))
      (right_mem_Icc.mpr (by linarith)) (by linarith)
    dsimp only [φ] at hle
    linarith
  let ψ : ℝ → ℝ := fun s ↦ (x s)⁻¹ + a * s
  have hψ_cont : ContinuousOn ψ (Icc (t₀ + 1) t₁) :=
    ((hcx.mono fun s (hs : s ∈ Icc (t₀ + 1) t₁) ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩).inv₀
      fun s hs ↦ (hx_pos s ⟨by linarith [hs.1], by linarith [hs.2]⟩).ne').add
      (continuousOn_const.mul continuousOn_id)
  have hψ_ant : AntitoneOn ψ (Icc (t₀ + 1) t₁) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc (t₀ + 1) t₁)
      (f' := fun s ↦
        -((r - h s) * x s * (1 - x s / carryingCapacity kmax kmin d s)) / (x s) ^ 2 + a)
      hψ_cont (fun s hs ↦ ?_) (fun s hs ↦ ?_)
    · rw [interior_Icc] at hs
      have hs_Ioo : s ∈ Ioo 0 (t₁ + 1) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hxs_ne : x s ≠ 0 := (hx_pos s (Ioo_subset_Ico_self hs_Ioo)).ne'
      have d1 := ((hsol.hasDerivAt_of_mem_Ioo hs_Ioo).2.inv hxs_ne).add
        ((hasDerivAt_id s).const_mul a)
      exact (d1.congr_deriv (by ring)).hasDerivWithinAt
    · rw [interior_Icc] at hs
      have hs_Ico0 : s ∈ Ico 0 (t₁ + 1) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hs_Ico : s ∈ Ico t₀ (t₁ + 1) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hxs_pos : 0 < x s := hx_pos s hs_Ico0
      have hxs_ge : 2 * kmax ≤ x s := hpersist s hs_Ico
      have hks_pos : 0 < carryingCapacity kmax kmin d s := carryingCapacity_pos hkmin hk
      have hks_le : carryingCapacity kmax kmin d s ≤ kmax := carryingCapacity_le_kmax hk
      have hhs_ge : h (t₀ + 1) ≤ h s :=
        hh_mono ⟨by linarith, by linarith⟩ hs_Ico0 (le_of_lt hs.1)
      have h_diff_ge : 2 * a * kmax ≤ h s - r := by linarith
      have hx_div_ge : x s / kmax ≤ x s / carryingCapacity kmax kmin d s :=
        div_le_div_of_nonneg_left (le_of_lt hxs_pos) hks_pos hks_le
      have hratio_ge : x s / (2 * kmax) ≤ x s / carryingCapacity kmax kmin d s - 1 := by
        have h1 : 1 ≤ x s / (2 * kmax) := (one_le_div (by positivity)).mpr hxs_ge
        have h2 : x s / kmax - x s / (2 * kmax) = x s / (2 * kmax) := by
          field_simp [ne_of_gt hkmax_pos]
          ring
        linarith
      have hderiv_ge : a * (x s) ^ 2 ≤
          (h s - r) * x s * (x s / carryingCapacity kmax kmin d s - 1) := by
        have hmul1 : (2 * a * kmax) * x s ≤ (h s - r) * x s :=
          mul_le_mul_of_nonneg_right h_diff_ge (le_of_lt hxs_pos)
        have h_diff_nonneg : 0 ≤ h s - r := by
          have : 0 ≤ 2 * a * kmax := by positivity
          linarith
        have hmul2 : ((2 * a * kmax) * x s) * (x s / (2 * kmax)) ≤
            ((h s - r) * x s) * (x s / carryingCapacity kmax kmin d s - 1) :=
          mul_le_mul hmul1 hratio_ge (by positivity) (mul_nonneg h_diff_nonneg hxs_pos.le)
        have heq : ((2 * a * kmax) * x s) * (x s / (2 * kmax)) = a * (x s) ^ 2 := by
          field_simp [ne_of_gt hkmax_pos]
        linarith
      have hdiv_ge : a ≤
          (h s - r) * x s * (x s / carryingCapacity kmax kmin d s - 1) / (x s) ^ 2 := by
        rw [le_div_iff₀ (pow_pos hxs_pos 2)]
        exact hderiv_ge
      have heq_neg : -((r - h s) * x s * (1 - x s / carryingCapacity kmax kmin d s)) /
            (x s) ^ 2 =
          -((h s - r) * x s * (x s / carryingCapacity kmax kmin d s - 1) / (x s) ^ 2) := by
        ring
      linarith
  have hle := hψ_ant (left_mem_Icc.mpr (le_of_lt ht₁_gt))
    (right_mem_Icc.mpr (le_of_lt ht₁_gt)) (le_of_lt ht₁_gt)
  dsimp only [ψ, t₁] at hle
  have hcancel : a * (t₀ + 1 + 1 / (a * x (t₀ + 1))) = a * (t₀ + 1) + (x (t₀ + 1))⁻¹ := by
    field_simp [ne_of_gt ha, ne_of_gt hxt₁_pos]
  rw [hcancel] at hle
  have hinv_pos : 0 < (x t₁)⁻¹ := inv_pos.mpr (hx_pos t₁ ⟨by linarith, by linarith⟩)
  linarith

private lemma vnlm_x_tendsto_atTop_from_threshold {a r kmax kmin d x0 Tstar t₀ : ℝ}
    {h x : ℝ → ℝ}
    (ha : 0 < a) (hkmin : 0 < kmin) (hk : kmin ≤ kmax) (hx0 : 0 < x0)
    (hmax : IsMaximalVNLMSol a r kmax kmin d x0 h x Tstar)
    (ht₀ : t₀ ∈ Ico 0 Tstar) (hht₀ : r ≤ h t₀) (hxt₀ : 2 * kmax ≤ x t₀) :
    Tendsto x (nhdsWithin Tstar (Iio Tstar)) atTop := by
  obtain ⟨hsol, _⟩ := (isMaximalVNLMSol_def a r kmax kmin d x0 h x Tstar).mp hmax
  have hnonneg := vnlm_nonneg_of_pos_init (le_of_lt ha) hkmin hk hx0 hsol
  obtain ⟨_, hh_mono, _⟩ := vnlm_pos_of_pos_init (le_of_lt ha) hkmin hk hx0 hsol
  obtain ⟨_, hx_mono⟩ := vnlm_persist_ge_two_kmax (le_of_lt ha) hkmin hk hx0 hsol ht₀ hht₀ hxt₀
  obtain ⟨hTstar, hh0, _, hch, hcx, _⟩ := (isVNLMSol_def a r kmax kmin d x0 h x Tstar).mp hsol
  have hunb_x : ¬ BddAbove (x '' Ico t₀ Tstar) := by
    intro hbdd
    obtain ⟨M₂, hM₂⟩ := hbdd
    have hx_le_2 : ∀ t ∈ Ico t₀ Tstar, x t ≤ M₂ := fun t ht ↦ hM₂ ⟨t, ht, rfl⟩
    obtain ⟨M₁, _, hM₁⟩ := isCompact_Icc.exists_isMaxOn
      ⟨0, left_mem_Icc.mpr ht₀.1⟩ (hcx.mono (Icc_subset_Ico_right ht₀.2))
    let M : ℝ := max (x M₁) M₂
    have hM_nonneg : 0 ≤ M := le_trans (hnonneg 0 ⟨le_rfl, hTstar⟩).2
      (le_trans (hM₁ ⟨le_rfl, ht₀.1⟩) (le_max_left _ _))
    have hx_le : ∀ t ∈ Ico 0 Tstar, x t ≤ M := by
      intro t ht
      rcases le_or_gt t t₀ with hle | hgt
      · exact le_trans (hM₁ ⟨ht.1, hle⟩) (le_max_left _ _)
      · exact le_trans (hx_le_2 t ⟨le_of_lt hgt, ht.2⟩) (le_max_right _ _)
    let φ : ℝ → ℝ := fun t ↦ h t - (a * M) * t
    have hφ_cont : ContinuousOn φ (Ico 0 Tstar) :=
      hch.sub (continuousOn_const.mul continuousOn_id)
    have hφ_ant : AntitoneOn φ (Ico 0 Tstar) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ico 0 Tstar)
        (f' := fun t ↦ a * x t - a * M) hφ_cont (fun t ht ↦ ?_) (fun t ht ↦ ?_)
      · rw [interior_Ico] at ht
        have d1 := (hsol.hasDerivAt_of_mem_Ioo ht).1.sub
          ((hasDerivAt_id t).const_mul (a * M))
        exact (d1.congr_deriv (by ring)).hasDerivWithinAt
      · rw [interior_Ico] at ht
        have hx_t : x t ≤ M := hx_le t (Ioo_subset_Ico_self ht)
        nlinarith [ha]
    have hh_le : ∀ t ∈ Ico 0 Tstar, h t ≤ a * M * Tstar := by
      intro t ht
      have hle := hφ_ant ⟨le_rfl, hTstar⟩ ht ht.1
      dsimp only [φ] at hle
      rw [hh0, mul_zero, sub_zero] at hle
      have hmt : (a * M) * t ≤ a * M * Tstar :=
        mul_le_mul_of_nonneg_left (le_of_lt ht.2) (mul_nonneg (le_of_lt ha) hM_nonneg)
      linarith
    refine vnlm_maximal_unbounded hkmin hk hmax ⟨max (a * M * Tstar) M, ?_⟩
    rintro _ ⟨⟨t, ht⟩, rfl⟩
    dsimp only
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (hnonneg t ht).1, abs_of_nonneg (hnonneg t ht).2]
    exact max_le_max (hh_le t ht) (hx_le t ht)
  rw [Filter.tendsto_atTop]
  intro B
  rw [not_bddAbove_iff] at hunb_x
  obtain ⟨y, ⟨t₁, ht₁, rfl⟩, hy⟩ := hunb_x B
  filter_upwards [Ioo_mem_nhdsLT ht₁.2] with t ht
  exact le_trans (le_of_lt hy)
    (hx_mono ht₁ ⟨le_trans ht₁.1 (le_of_lt ht.1), ht.2⟩ (le_of_lt ht.1))

private lemma vnlm_le_max_x0_kmax_while_h_le {a r kmax kmin d x0 T : ℝ} {h x : ℝ → ℝ}
    (ha : 0 ≤ a) (hkmin : 0 < kmin) (hk : kmin ≤ kmax) (hx0 : 0 < x0)
    (hsol : IsVNLMSol a r kmax kmin d x0 h x T)
    (hh_le : ∀ t ∈ Ico 0 T, h t ≤ r) :
    ∀ t ∈ Ico 0 T, x t ≤ max x0 kmax := by
  have hx_pos := (vnlm_pos_of_pos_init ha hkmin hk hx0 hsol).1
  obtain ⟨_, _, hx0_eq, _, hcx, _⟩ := (isVNLMSol_def a r kmax kmin d x0 h x T).mp hsol
  by_contra! hex
  obtain ⟨t₁, ht₁_mem, ht₁_gt⟩ := hex
  have hsub : Icc 0 t₁ ⊆ Ico 0 T := Icc_subset_Ico_right ht₁_mem.2
  let S : Set ℝ := {s ∈ Icc 0 t₁ | x s ≤ max x0 kmax}
  have hS_ne : S.Nonempty := ⟨0, ⟨⟨le_rfl, ht₁_mem.1⟩, by rw [hx0_eq]; exact le_max_left _ _⟩⟩
  have hS_bdd : BddAbove S := ⟨t₁, fun s hs ↦ hs.1.2⟩
  have hS_closed : IsClosed S :=
    (hcx.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  let s₀ : ℝ := sSup S
  have hs₀_mem : s₀ ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  have hs₀_lt : s₀ < t₁ := by
    rcases eq_or_lt_of_le hs₀_mem.1.2 with heq | hlt
    · rw [heq] at hs₀_mem
      linarith [hs₀_mem.2]
    · exact hlt
  have hgt_on : ∀ u ∈ Ioo s₀ t₁, kmax < x u := by
    intro u hu
    have hu_not : u ∉ S := fun hu_S ↦ not_lt_of_ge (le_csSup hS_bdd hu_S) hu.1
    have hu_Icc : u ∈ Icc 0 t₁ := ⟨le_trans hs₀_mem.1.1 (le_of_lt hu.1), le_of_lt hu.2⟩
    have hu_gt : max x0 kmax < x u := by
      by_contra hle
      push Not at hle
      exact hu_not ⟨hu_Icc, hle⟩
    exact lt_of_le_of_lt (le_max_right x0 kmax) hu_gt
  have hx_ant : AntitoneOn x (Icc s₀ t₁) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc s₀ t₁)
      (f' := fun u ↦ (r - h u) * x u * (1 - x u / carryingCapacity kmax kmin d u))
      ((hcx.mono hsub).mono (Icc_subset_Icc_left hs₀_mem.1.1))
      (fun u hu ↦ ?_) (fun u hu ↦ ?_)
    · rw [interior_Icc] at hu
      have hu_Ioo : u ∈ Ioo 0 T := ⟨lt_of_le_of_lt hs₀_mem.1.1 hu.1, lt_trans hu.2 ht₁_mem.2⟩
      exact (hsol.hasDerivAt_of_mem_Ioo hu_Ioo).2.hasDerivWithinAt
    · rw [interior_Icc] at hu
      have hu_Ico : u ∈ Ico 0 T := ⟨le_trans hs₀_mem.1.1 (le_of_lt hu.1), lt_trans hu.2 ht₁_mem.2⟩
      have hku_pos : 0 < carryingCapacity kmax kmin d u := carryingCapacity_pos hkmin hk
      have hku_le : carryingCapacity kmax kmin d u ≤ kmax := carryingCapacity_le_kmax hk
      have hxu_gt : kmax < x u := hgt_on u hu
      have hratio_gt : 1 < x u / carryingCapacity kmax kmin d u :=
        (one_lt_div hku_pos).mpr (lt_of_le_of_lt hku_le hxu_gt)
      have hfac1 : 0 ≤ r - h u := sub_nonneg.mpr (hh_le u hu_Ico)
      have hfac2 : 1 - x u / carryingCapacity kmax kmin d u ≤ 0 :=
        sub_nonpos.mpr (le_of_lt hratio_gt)
      exact mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg hfac1 (le_of_lt (hx_pos u hu_Ico))) hfac2
  have hle := hx_ant (left_mem_Icc.mpr (le_of_lt hs₀_lt))
    (right_mem_Icc.mpr (le_of_lt hs₀_lt)) (le_of_lt hs₀_lt)
  linarith [hs₀_mem.2]

private lemma vnlm_x_lower_bound_while_h_le {a r kmax kmin d x0 T : ℝ} {h x : ℝ → ℝ}
    (ha : 0 ≤ a) (hr : 0 < r) (hkmin : 0 < kmin) (hk : kmin ≤ kmax) (hx0 : 0 < x0)
    (hsol : IsVNLMSol a r kmax kmin d x0 h x T)
    (hh_le : ∀ t ∈ Ico 0 T, h t ≤ r) :
    ∀ t ∈ Ico 0 T, x0 / (1 + (r * x0 / kmin) * t) ≤ x t := by
  have hnonneg := vnlm_nonneg_of_pos_init ha hkmin hk hx0 hsol
  have hx_pos := (vnlm_pos_of_pos_init ha hkmin hk hx0 hsol).1
  obtain ⟨hT, _, hx0_eq, _, hcx, _⟩ := (isVNLMSol_def a r kmax kmin d x0 h x T).mp hsol
  let ψ : ℝ → ℝ := fun t ↦ (x t)⁻¹ - (r / kmin) * t
  have hψ_cont : ContinuousOn ψ (Ico 0 T) :=
    (hcx.inv₀ fun t ht ↦ (hx_pos t ht).ne').sub (continuousOn_const.mul continuousOn_id)
  have hψ_ant : AntitoneOn ψ (Ico 0 T) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ico 0 T)
      (f' := fun t ↦
        -((r - h t) * x t * (1 - x t / carryingCapacity kmax kmin d t)) / (x t) ^ 2 - r / kmin)
      hψ_cont (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · rw [interior_Ico] at ht
      have hxt_ne : x t ≠ 0 := (hx_pos t (Ioo_subset_Ico_self ht)).ne'
      have d1 := ((hsol.hasDerivAt_of_mem_Ioo ht).2.inv hxt_ne).sub
        ((hasDerivAt_id t).const_mul (r / kmin))
      exact (d1.congr_deriv (by ring)).hasDerivWithinAt
    · rw [interior_Ico] at ht
      have ht_mem : t ∈ Ico 0 T := Ioo_subset_Ico_self ht
      have hxt_pos : 0 < x t := hx_pos t ht_mem
      have hkt_pos : 0 < carryingCapacity kmax kmin d t := carryingCapacity_pos hkmin hk
      have hkt_ge : kmin ≤ carryingCapacity kmax kmin d t := kmin_le_carryingCapacity hk
      have hht_nonneg : 0 ≤ h t := (hnonneg t ht_mem).1
      have hht_le : h t ≤ r := hh_le t ht_mem
      have hr_diff_nonneg : 0 ≤ r - h t := sub_nonneg.mpr hht_le
      have hr_diff_le : r - h t ≤ r := by linarith
      have heq : -((r - h t) * x t * (1 - x t / carryingCapacity kmax kmin d t)) / (x t) ^ 2 -
            r / kmin =
          -(r - h t) / x t + ((r - h t) / carryingCapacity kmax kmin d t - r / kmin) := by
        field_simp [hxt_pos.ne', hkt_pos.ne']
        ring
      rw [heq]
      have hterm1 : -(r - h t) / x t ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hxt_pos)
      have hterm2 : (r - h t) / carryingCapacity kmax kmin d t ≤ r / kmin := by
        calc (r - h t) / carryingCapacity kmax kmin d t ≤ r / carryingCapacity kmax kmin d t :=
              div_le_div_of_nonneg_right hr_diff_le (le_of_lt hkt_pos)
          _ ≤ r / kmin := div_le_div_of_nonneg_left (le_of_lt hr) hkmin hkt_ge
      linarith
  intro t ht
  have hle := hψ_ant ⟨le_rfl, hT⟩ ht ht.1
  dsimp only [ψ] at hle
  rw [hx0_eq, mul_zero, sub_zero] at hle
  have hden_pos : 0 < 1 + (r * x0 / kmin) * t := by positivity [ht.1]
  have hinv_le : (x t)⁻¹ ≤ (1 + (r * x0 / kmin) * t) / x0 := by
    have heq : x0⁻¹ + (r / kmin) * t = (1 + (r * x0 / kmin) * t) / x0 := by
      field_simp [hx0.ne']
    linarith
  have hxt_pos : 0 < x t := hx_pos t ht
  rw [div_le_iff₀ hden_pos]
  have h1 : x0 ≤ (1 + (r * x0 / kmin) * t) * x t := by
    have hmul := mul_le_mul_of_nonneg_left hinv_le (le_of_lt (mul_pos hx0 hxt_pos))
    have hl : x0 * x t * (x t)⁻¹ = x0 := by field_simp [hxt_pos.ne']
    have hr' : x0 * x t * ((1 + (r * x0 / kmin) * t) / x0) =
        (1 + (r * x0 / kmin) * t) * x t := by
      field_simp [hx0.ne']
    linarith
  linarith

private lemma vnlm_h_lower_bound_while_h_le {a r kmax kmin d x0 T : ℝ} {h x : ℝ → ℝ}
    (ha : 0 < a) (hr : 0 < r) (hkmin : 0 < kmin) (hk : kmin ≤ kmax) (hx0 : 0 < x0)
    (hsol : IsVNLMSol a r kmax kmin d x0 h x T)
    (hh_le : ∀ t ∈ Ico 0 T, h t ≤ r) :
    ∀ t ∈ Ico 0 T, (a * kmin / r) * Real.log (1 + (r * x0 / kmin) * t) ≤ h t := by
  have hx_lb := vnlm_x_lower_bound_while_h_le (le_of_lt ha) hr hkmin hk hx0 hsol hh_le
  obtain ⟨hT, hh0, _, hch, _, _⟩ := (isVNLMSol_def a r kmax kmin d x0 h x T).mp hsol
  let φ : ℝ → ℝ := fun t ↦ h t - (a * kmin / r) * Real.log (1 + (r * x0 / kmin) * t)
  have hden_pos : ∀ t ∈ Ico 0 T, 0 < 1 + (r * x0 / kmin) * t := fun t ht ↦ by positivity [ht.1]
  have hφ_cont : ContinuousOn φ (Ico 0 T) := by
    refine hch.sub (continuousOn_const.mul ?_)
    refine ContinuousOn.log (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
      fun t ht ↦ (hden_pos t ht).ne'
  have hφ_mono : MonotoneOn φ (Ico 0 T) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico 0 T)
      (f' := fun t ↦ a * x t - (a * kmin / r) * ((r * x0 / kmin) / (1 + (r * x0 / kmin) * t)))
      hφ_cont (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · rw [interior_Ico] at ht
      have harg_pos : 0 < 1 + (r * x0 / kmin) * t := hden_pos t (Ioo_subset_Ico_self ht)
      have dlin : HasDerivAt (fun s : ℝ ↦ 1 + (r * x0 / kmin) * s) (r * x0 / kmin) t := by
        simpa using ((hasDerivAt_id t).const_mul (r * x0 / kmin)).const_add 1
      have dlog : HasDerivAt (fun s ↦ (a * kmin / r) * Real.log (1 + (r * x0 / kmin) * s))
          ((a * kmin / r) * ((r * x0 / kmin) / (1 + (r * x0 / kmin) * t))) t :=
        (dlin.log harg_pos.ne').const_mul (a * kmin / r)
      exact ((hsol.hasDerivAt_of_mem_Ioo ht).1.sub dlog).hasDerivWithinAt
    · rw [interior_Ico] at ht
      have ht_mem : t ∈ Ico 0 T := Ioo_subset_Ico_self ht
      have heq : (a * kmin / r) * ((r * x0 / kmin) / (1 + (r * x0 / kmin) * t)) =
          a * (x0 / (1 + (r * x0 / kmin) * t)) := by
        field_simp [hr.ne', hkmin.ne']
      rw [heq]
      have hmul : a * (x0 / (1 + (r * x0 / kmin) * t)) ≤ a * x t :=
        mul_le_mul_of_nonneg_left (hx_lb t ht_mem) (le_of_lt ha)
      linarith
  intro t ht
  have hle := hφ_mono ⟨le_rfl, hT⟩ ht ht.1
  dsimp only [φ] at hle
  rw [hh0, mul_zero, add_zero, Real.log_one, mul_zero, sub_zero] at hle
  linarith

private lemma vnlm_hit_r_of_gt_t_crit {a r kmax kmin d x0 T : ℝ} {h x : ℝ → ℝ}
    (ha : 0 < a) (hr : 0 < r) (hkmin : 0 < kmin) (hk : kmin ≤ kmax) (hx0 : 0 < x0)
    (hsol : IsVNLMSol a r kmax kmin d x0 h x T)
    (htcrit_lt : (kmin / (r * x0)) * (Real.exp (r * (r + 1) / (a * kmin)) - 1) < T) :
    ∃ t_hit ∈ Ico 0 ((kmin / (r * x0)) * (Real.exp (r * (r + 1) / (a * kmin)) - 1)),
      r < h t_hit := by
  let C : ℝ := Real.exp (r * (r + 1) / (a * kmin))
  let t_crit : ℝ := (kmin / (r * x0)) * (C - 1)
  have hC_gt : 1 < C := by
    dsimp [C]
    rw [Real.one_lt_exp_iff]
    positivity
  have ht_crit_pos : 0 < t_crit := by dsimp [t_crit]; positivity [sub_pos.mpr hC_gt]
  by_contra! hh_le
  have hh_lb := vnlm_h_lower_bound_while_h_le ha hr hkmin hk hx0
    (hsol.mono ht_crit_pos (le_of_lt htcrit_lt)) hh_le
  obtain ⟨_, _, _, hch, _, _⟩ := (isVNLMSol_def a r kmax kmin d x0 h x T).mp hsol
  have hch_at : ContinuousWithinAt h (Ico 0 t_crit) t_crit :=
    (hch t_crit ⟨le_of_lt ht_crit_pos, htcrit_lt⟩).mono (Ico_subset_Ico_right (le_of_lt htcrit_lt))
  have hlhs_cont : ContinuousAt
      (fun t ↦ (a * kmin / r) * Real.log (1 + (r * x0 / kmin) * t)) t_crit := by
    refine continuousAt_const.mul (ContinuousAt.log ?_ ?_)
    · exact continuousAt_const.add (continuousAt_const.mul continuousAt_id)
    · have heq : 1 + (r * x0 / kmin) * t_crit = C := by
        dsimp [t_crit]
        field_simp [hr.ne', hkmin.ne', hx0.ne']
        ring
      rw [heq]
      exact (lt_trans zero_lt_one hC_gt).ne'
  have : (nhdsWithin t_crit (Ico 0 t_crit)).NeBot := right_nhdsWithin_Ico_neBot ht_crit_pos
  have hlim_lb : (a * kmin / r) * Real.log (1 + (r * x0 / kmin) * t_crit) ≤ h t_crit :=
    le_of_tendsto_of_tendsto hlhs_cont.continuousWithinAt hch_at
      (eventually_nhdsWithin_of_forall fun t ht ↦ hh_lb t ht)
  have hlim_ub : h t_crit ≤ r :=
    le_of_tendsto hch_at (eventually_nhdsWithin_of_forall fun t ht ↦ hh_le t ht)
  have heq : 1 + (r * x0 / kmin) * t_crit = C := by
    dsimp [t_crit]
    field_simp [hr.ne', hkmin.ne', hx0.ne']
    ring
  rw [heq, show C = Real.exp (r * (r + 1) / (a * kmin)) from rfl, Real.log_exp] at hlim_lb
  have heq2 : (a * kmin / r) * (r * (r + 1) / (a * kmin)) = r + 1 := by
    field_simp [ha.ne', hr.ne', hkmin.ne']
  rw [heq2] at hlim_lb
  linarith

private lemma vnlm_find_tr_from_hit {a r kmax kmin d x0 T t_hit : ℝ} {h x : ℝ → ℝ}
    (ha : 0 < a) (hr : 0 < r) (hkmin : 0 < kmin) (hk : kmin ≤ kmax)
    (hx0_gt : 2 * kmax * Real.exp (r * (r + 1) / (a * kmin)) < x0)
    (hsol : IsVNLMSol a r kmax kmin d x0 h x T)
    (ht_hit : t_hit ∈
      Ico 0 (min T ((kmin / (r * x0)) * (Real.exp (r * (r + 1) / (a * kmin)) - 1))))
    (hht_hit : r < h t_hit) :
    ∃ tr ∈ Ico 0 T, r ≤ h tr ∧ 2 * kmax ≤ x tr := by
  let C : ℝ := Real.exp (r * (r + 1) / (a * kmin))
  let t_crit : ℝ := (kmin / (r * x0)) * (C - 1)
  have hx0 : 0 < x0 := by
    have hkmax_pos : 0 < kmax := lt_of_lt_of_le hkmin hk
    have hC_pos : 0 < C := Real.exp_pos _
    linarith [mul_pos (by positivity : 0 < 2 * kmax) hC_pos]
  have ht_hit_T : t_hit < T := lt_of_lt_of_le ht_hit.2 (min_le_left _ _)
  have ht_hit_crit : t_hit < t_crit := lt_of_lt_of_le ht_hit.2 (min_le_right _ _)
  obtain ⟨_, hh0, _, hch, hcx, _⟩ := (isVNLMSol_def a r kmax kmin d x0 h x T).mp hsol
  have hsub : Icc 0 t_hit ⊆ Ico 0 T := Icc_subset_Ico_right ht_hit_T
  let S : Set ℝ := {t ∈ Icc 0 t_hit | r ≤ h t}
  have hS_ne : S.Nonempty := ⟨t_hit, ⟨⟨ht_hit.1, le_rfl⟩, le_of_lt hht_hit⟩⟩
  have hS_bdd : BddBelow S := ⟨0, fun t ht ↦ ht.1.1⟩
  have hS_closed : IsClosed S :=
    (hch.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  let tr : ℝ := sInf S
  have htr_mem : tr ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have htr_ne0 : tr ≠ 0 := by
    intro h0
    have hr0 : r ≤ h 0 := h0 ▸ htr_mem.2
    rw [hh0] at hr0
    linarith
  have htr_pos : 0 < tr := lt_of_le_of_ne htr_mem.1.1 (Ne.symm htr_ne0)
  have htr_lt_T : tr < T := lt_of_le_of_lt htr_mem.1.2 ht_hit_T
  have htr_lt_crit : tr < t_crit := lt_of_le_of_lt htr_mem.1.2 ht_hit_crit
  have hh_before : ∀ s ∈ Ico 0 tr, h s ≤ r := by
    intro s hs
    by_contra! hgt
    have hs_S : s ∈ S := ⟨⟨hs.1, le_trans (le_of_lt hs.2) htr_mem.1.2⟩, le_of_lt hgt⟩
    exact not_lt_of_ge (csInf_le hS_bdd hs_S) hs.2
  have hx_lb := vnlm_x_lower_bound_while_h_le (le_of_lt ha) hr hkmin hk hx0
    (hsol.mono htr_pos (le_of_lt htr_lt_T)) hh_before
  have hcx_at : ContinuousWithinAt x (Ico 0 tr) tr :=
    (hcx tr ⟨le_of_lt htr_pos, htr_lt_T⟩).mono (Ico_subset_Ico_right (le_of_lt htr_lt_T))
  have hrhs_cont : ContinuousAt (fun s ↦ x0 / (1 + (r * x0 / kmin) * s)) tr := by
    refine continuousAt_const.div
      (continuousAt_const.add (continuousAt_const.mul continuousAt_id)) ?_
    have : 0 < 1 + (r * x0 / kmin) * tr := by positivity [htr_pos]
    exact this.ne'
  have : (nhdsWithin tr (Ico 0 tr)).NeBot := right_nhdsWithin_Ico_neBot htr_pos
  have hlim_x : x0 / (1 + (r * x0 / kmin) * tr) ≤ x tr :=
    le_of_tendsto_of_tendsto hrhs_cont.continuousWithinAt hcx_at
      (eventually_nhdsWithin_of_forall fun s hs ↦ hx_lb s hs)
  have hden_le : 1 + (r * x0 / kmin) * tr ≤ C := by
    have hmul : (r * x0 / kmin) * tr ≤ (r * x0 / kmin) * t_crit :=
      mul_le_mul_of_nonneg_left (le_of_lt htr_lt_crit) (by positivity)
    have heq : 1 + (r * x0 / kmin) * t_crit = C := by
      dsimp [t_crit]
      field_simp [hr.ne', hkmin.ne', hx0.ne']
      ring
    linarith
  have hden_pos : 0 < 1 + (r * x0 / kmin) * tr := by positivity [htr_pos]
  have hx_tr_ge : 2 * kmax ≤ x tr := by
    calc 2 * kmax ≤ x0 / C := by
          rw [le_div_iff₀ (Real.exp_pos _)]
          exact le_of_lt hx0_gt
      _ ≤ x0 / (1 + (r * x0 / kmin) * tr) :=
          div_le_div_of_nonneg_left (le_of_lt hx0) hden_pos hden_le
      _ ≤ x tr := hlim_x
  exact ⟨tr, ⟨le_of_lt htr_pos, htr_lt_T⟩, htr_mem.2, hx_tr_ge⟩

/-- **Theorem `thm:t1t`** (`sn-article.tex:332-340, 1015-1051`) together with large-data blow-up
of $h$: for $a > 0$, $0 < k_{\min} \le k_{\max}$, and arbitrary $r, d \in \mathbb{R}$, there exists
$X_{0,\min} > 0$ such that every solution starting from $x_0 \ge X_{0,\min}$ blows up in finite
time in both $x$ and $h$ (in both $\lim_{t \nearrow T^*}$ and `LimsupBlowsUpAt`). -/
theorem vnlm_large_data_blowup (a r kmax kmin d : ℝ)
    (ha : 0 < a) (hkmin : 0 < kmin) (hk : kmin ≤ kmax) :
    ∃ X0_min > 0, ∀ x0 ≥ X0_min,
      ¬ (∃ h x : ℝ → ℝ, IsGlobalVNLMSol a r kmax kmin d x0 h x) ∧
        (∃ Tstar > 0, ∃ h x : ℝ → ℝ, IsMaximalVNLMSol a r kmax kmin d x0 h x Tstar) ∧
        ∀ Tstar h x, IsMaximalVNLMSol a r kmax kmin d x0 h x Tstar →
          Tendsto x (nhdsWithin Tstar (Iio Tstar)) atTop ∧
          Tendsto h (nhdsWithin Tstar (Iio Tstar)) atTop ∧
          LimsupBlowsUpAt x Tstar ∧ LimsupBlowsUpAt h Tstar := by
  have hkmax_pos : 0 < kmax := lt_of_lt_of_le hkmin hk
  let C_max : ℝ := Real.exp ((max r 0 * (max r 0 + 1)) / (a * kmin))
  let X0_min : ℝ := 2 * kmax * C_max + 1
  have hC_max_ge : 1 ≤ C_max := by
    dsimp [C_max]
    rw [Real.one_le_exp_iff]
    positivity [le_max_right r 0]
  have hX0_min_pos : 0 < X0_min := by dsimp [X0_min]; positivity
  refine ⟨X0_min, hX0_min_pos, fun x0 hx0_ge ↦ ?_⟩
  have hx0_pos : 0 < x0 := lt_of_lt_of_le hX0_min_pos hx0_ge
  have hx0_gt_2kmax : 2 * kmax < x0 := by
    have : 2 * kmax ≤ 2 * kmax * C_max := le_mul_of_one_le_right (by positivity) hC_max_ge
    dsimp [X0_min] at hx0_ge
    linarith
  have h_no_glob : ¬ (∃ h x : ℝ → ℝ, IsGlobalVNLMSol a r kmax kmin d x0 h x) := by
    rintro ⟨h, x, hglob⟩
    rcases le_or_gt r 0 with hr_le | hr_gt
    · obtain ⟨hh0, hx0_eq, _, _, _⟩ := (isGlobalVNLMSol_def a r kmax kmin d x0 h x).mp hglob
      exact vnlm_no_global_from_threshold ha hkmin hk hx0_pos hglob le_rfl
        (by rw [hh0]; exact hr_le) (by rw [hx0_eq]; exact le_of_lt hx0_gt_2kmax)
    · have hC_eq : C_max = Real.exp (r * (r + 1) / (a * kmin)) := by
        simp [C_max, max_eq_left (le_of_lt hr_gt)]
      let t_crit : ℝ := (kmin / (r * x0)) * (Real.exp (r * (r + 1) / (a * kmin)) - 1)
      have hC_gt : 1 < Real.exp (r * (r + 1) / (a * kmin)) := by
        rw [Real.one_lt_exp_iff]
        positivity
      have ht_crit_pos : 0 < t_crit := by dsimp [t_crit]; positivity [sub_pos.mpr hC_gt]
      have hsol := hglob.toIsVNLMSol (by linarith : 0 < t_crit + 1)
      obtain ⟨t_hit, ht_hit, hht_hit⟩ :=
        vnlm_hit_r_of_gt_t_crit ha hr_gt hkmin hk hx0_pos hsol (by linarith : t_crit < t_crit + 1)
      have hx0_gt_C : 2 * kmax * Real.exp (r * (r + 1) / (a * kmin)) < x0 := by
        dsimp [X0_min] at hx0_ge
        rw [← hC_eq]
        linarith
      obtain ⟨tr, htr, hhtr, hxtr⟩ := vnlm_find_tr_from_hit ha hr_gt hkmin hk hx0_gt_C hsol
        ⟨ht_hit.1, lt_min (lt_trans ht_hit.2 (by linarith)) ht_hit.2⟩ hht_hit
      exact vnlm_no_global_from_threshold ha hkmin hk hx0_pos hglob htr.1 hhtr hxtr
  have h_ex_max : ∃ Tstar > 0, ∃ h x : ℝ → ℝ, IsMaximalVNLMSol a r kmax kmin d x0 h x Tstar := by
    rcases vnlm_exists_maximal_or_global a r kmax kmin d x0 hkmin hk with hglob | hmax
    · exact False.elim (h_no_glob hglob)
    · obtain ⟨Tstar, hTstar, h, x, hmax_sol, _⟩ := hmax
      exact ⟨Tstar, hTstar, h, x, hmax_sol⟩
  refine ⟨h_no_glob, h_ex_max, fun Tstar h x hmax ↦ ?_⟩
  obtain ⟨hblow_h, htend_h, hlimsup_h⟩ := vnlm_blowup_h_of_maximal ha hkmin hk hx0_pos hmax
  obtain ⟨hsol, _⟩ := (isMaximalVNLMSol_def a r kmax kmin d x0 h x Tstar).mp hmax
  obtain ⟨hTstar, hh0, hx0_eq, _, _, _⟩ := (isVNLMSol_def a r kmax kmin d x0 h x Tstar).mp hsol
  have htend_x : Tendsto x (nhdsWithin Tstar (Iio Tstar)) atTop := by
    rcases le_or_gt r 0 with hr_le | hr_gt
    · exact vnlm_x_tendsto_atTop_from_threshold ha hkmin hk hx0_pos hmax ⟨le_rfl, hTstar⟩
        (by rw [hh0]; exact hr_le) (by rw [hx0_eq]; exact le_of_lt hx0_gt_2kmax)
    · have hC_eq : C_max = Real.exp (r * (r + 1) / (a * kmin)) := by
        simp [C_max, max_eq_left (le_of_lt hr_gt)]
      let t_crit : ℝ := (kmin / (r * x0)) * (Real.exp (r * (r + 1) / (a * kmin)) - 1)
      have hhit : ∃ t_hit ∈ Ico 0 (min Tstar t_crit), r < h t_hit := by
        rcases le_or_gt Tstar t_crit with hT_le | hT_gt
        · rw [min_eq_left hT_le]
          by_contra! hh_le
          have hnonneg := vnlm_nonneg_of_pos_init (le_of_lt ha) hkmin hk hx0_pos hsol
          have hx_le := vnlm_le_max_x0_kmax_while_h_le (le_of_lt ha) hkmin hk hx0_pos hsol hh_le
          refine vnlm_maximal_unbounded hkmin hk hmax ⟨max r (max x0 kmax), ?_⟩
          rintro _ ⟨⟨t, ht⟩, rfl⟩
          dsimp only
          rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg (hnonneg t ht).1, abs_of_nonneg (hnonneg t ht).2]
          exact max_le_max (hh_le t ht) (hx_le t ht)
        · rw [min_eq_right (le_of_lt hT_gt)]
          exact vnlm_hit_r_of_gt_t_crit ha hr_gt hkmin hk hx0_pos hsol hT_gt
      obtain ⟨t_hit, ht_hit, hht_hit⟩ := hhit
      have hx0_gt_C : 2 * kmax * Real.exp (r * (r + 1) / (a * kmin)) < x0 := by
        dsimp [X0_min] at hx0_ge
        rw [← hC_eq]
        linarith
      obtain ⟨tr, htr, hhtr, hxtr⟩ :=
        vnlm_find_tr_from_hit ha hr_gt hkmin hk hx0_gt_C hsol ht_hit hht_hit
      exact vnlm_x_tendsto_atTop_from_threshold ha hkmin hk hx0_pos hmax htr hhtr hxtr
  exact ⟨htend_x, htend_h, limsupBlowsUpAt_of_tendsto_atTop htend_x, hlimsup_h⟩

/-- Positivity of the discriminant $(r/k_{\min} + a)^2 - 4(a/k_{\max})r > 0$ (`eq:c3`,
`sn-article.tex:384-394`) for $a > 0$, $r > 0$, and $0 < k_{\min} < k_{\max}$. -/
theorem vnlm_cubic_discriminant_nonneg {a r kmax kmin : ℝ}
    (ha : 0 < a) (hr : 0 < r) (hkmin : 0 < kmin) (hk : kmin < kmax) :
    0 < (r / kmin + a) ^ 2 - 4 * (a / kmax) * r := by
  have hkmax_pos : 0 < kmax := lt_trans hkmin hk
  have hid : (r / kmin + a) ^ 2 - 4 * (a / kmax) * r =
      (r / kmin - a) ^ 2 + 4 * a * r * (1 / kmin - 1 / kmax) := by
    ring
  rw [hid]
  have hsq : 0 ≤ (r / kmin - a) ^ 2 := sq_nonneg _
  have hdiff : 0 < 1 / kmin - 1 / kmax := by
    rw [sub_pos]
    exact one_div_lt_one_div_of_lt hkmin hk
  have hpos : 0 < 4 * a * r * (1 / kmin - 1 / kmax) := by positivity
  linarith

/-- Concrete joint non-vacuity witness for `vnlm_large_data_blowup`. -/
theorem vnlm_blowup_standing_nonvacuity :
    ∃ a r kmax kmin d x0 : ℝ,
      0 < a ∧ 0 < kmin ∧ kmin ≤ kmax ∧ 0 < x0 ∧
        (∃ Tstar > 0, ∃ h x : ℝ → ℝ, IsMaximalVNLMSol a r kmax kmin d x0 h x Tstar ∧
          Tendsto x (nhdsWithin Tstar (Iio Tstar)) atTop ∧
          Tendsto h (nhdsWithin Tstar (Iio Tstar)) atTop ∧
          LimsupBlowsUpAt x Tstar ∧ LimsupBlowsUpAt h Tstar) := by
  obtain ⟨X0_min, hX0_pos, hblow⟩ :=
    vnlm_large_data_blowup 1 1 2 1 1 zero_lt_one zero_lt_one (by norm_num)
  obtain ⟨_, ⟨Tstar, hTstar, h, x, hmax⟩, hlim⟩ := hblow X0_min le_rfl
  obtain ⟨htx, hth, hlx, hlh⟩ := hlim Tstar h x hmax
  exact ⟨1, 1, 2, 1, 1, X0_min, zero_lt_one, zero_lt_one, by norm_num, hX0_pos,
    Tstar, hTstar, h, x, hmax, htx, hth, hlx, hlh⟩

end Papers.arxiv_2310_03058
