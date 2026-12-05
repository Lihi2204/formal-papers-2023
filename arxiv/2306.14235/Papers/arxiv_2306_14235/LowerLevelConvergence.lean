module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akshit Goyal, Andrew Lamperski, "An
   algorithm for bilevel optimization with traffic equilibrium constraints: convergence rate
   analysis", arXiv:2306.14235v1, https://arxiv.org/abs/2306.14235v1. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_14235.EntropyAndMirrorDescent
public import Papers.arxiv_2306_14235.MatrixFactorizations

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Analysis.Calculus.Gradient

/-!
# Lower-Level Convergence and Jacobian Fixed-Point Analysis for `arXiv:2306.14235`

Formalizes the lower-level convergence and Jacobian dynamics results of `arXiv:2306.14235` under
standard Lean axioms:
1. Uniqueness of the closed-form PMD step (`eq_pmdStep_of_isMinOn`), global invariance of `ℋ̃`
   along Algorithm 1 (`algoH0_mem_interiorSimplexProd`, `algoH_mem_interiorSimplexProd`), and
   Lemma 1 (`errH_zero_le_klMaxBound`).
2. Descent inequality for `g^η` on `ℋ̃` (`gEta_sub_le_inner_add_half_LgEta`) and Lemma 3 linear
   convergence of `innerH` and `algoH` (`klDivProd_hStar_pmdStep_le`, `klDivProd_hStar_innerH_le`,
   `errH_le`).
3. Fréchet differentiability of `gradH` and `pmdStep`, and Lemma 15 exact Jacobian recurrence
   (`hasFDerivAt_gradH`, `hasFDerivAt_pmdStep`, `innerH_mem_posSimplexProd`,
   `hasFDerivAt_innerH`, `fderiv_innerH_eq_innerR`).
4. `C¹` implicit-function smoothness of `h*(y)` on `P.Uy` (`contDiffAt_hStar`, `hasFDerivAt_hStar`)
   and Lemma 16 / Remark 5(a) / Lemma 19 equilibrium Jacobian characterization (`RStar`,
   `RStar_eq_jacStep`, `RStar_eq_inv_one_sub_MStar_mul_UStar`).
-/

public section

namespace Papers.arxiv_2306_14235

open Filter Set Topology
open scoped InnerProductSpace Matrix Topology ContDiff

section LowerLevelInvariance

variable {ι : Type*} {β : ι → Type*} {α : Type*}
  [Fintype ι] [Nonempty ι] [DecidableEq ι]
  [∀ i, Fintype (β i)] [∀ i, Nonempty (β i)] [∀ i, DecidableEq (β i)]
  [Fintype α] [Nonempty α] [DecidableEq α]

/-- Uniqueness of the minimizer of the linearized KL subproblem defining the PMD step
(Lemma 12). -/
theorem eq_pmdStep_of_isMinOn (P : ProblemData ι β α) {αk : ℝ} (hα : 0 < αk)
    (y : UpperSpace α) {h' h : LowerSpace ι β} (hh' : h' ∈ posSimplexProd ι β)
    (hh : h ∈ simplexProd ι β)
    (hmin : IsMinOn (fun q ↦ gEta P h' y + ⟪gradGEta P h' y, q - h'⟫_ℝ +
      (1 / αk) * klDivProd q h') (simplexProd ι β) h) :
    h = pmdStep P αk y h' := by
  set hp := pmdStep P αk y h'
  have hnext : hp ∈ posSimplexProd ι β := pmdStep_mem_posSimplexProd P αk y hh'
  have hmin_le : gEta P h' y + ⟪gradGEta P h' y, h - h'⟫_ℝ + (1 / αk) * klDivProd h h' ≤
      gEta P h' y + ⟪gradGEta P h' y, hp - h'⟫_ℝ + (1 / αk) * klDivProd hp h' :=
    hmin (mem_posSimplexProd_iff.mp hnext).1
  have h3pt := klDivProd_three_point hh hnext hh'
  have hvar : 0 ≤ ⟪gradLog hp - gradLog h', h - hp⟫_ℝ +
      αk * ⟪gradGEta P h' y, h - hp⟫_ℝ := by
    simpa only [inner_add_left, inner_smul_left, conj_trivial] using
      pmdStep_variational P hα y hh' hh
  have hmul : 0 ≤ (1 / αk) * ⟪gradLog hp - gradLog h', h - hp⟫_ℝ +
      ⟪gradGEta P h' y, h - hp⟫_ℝ := by
    simpa [mul_add, ← mul_assoc, hα.ne'] using mul_nonneg (one_div_pos.mpr hα).le hvar
  have hinner : ⟪gradGEta P h' y, h - h'⟫_ℝ - ⟪gradGEta P h' y, hp - h'⟫_ℝ =
      ⟪gradGEta P h' y, h - hp⟫_ℝ := by
    rw [← inner_sub_right]; congr 1; abel
  have hdiff : (1 / αk) * klDivProd h h' - (1 / αk) * klDivProd hp h' =
      (1 / αk) * klDivProd h hp + (1 / αk) * ⟪gradLog hp - gradLog h', h - hp⟫_ℝ := by
    rw [← mul_sub, ← mul_add]; congr 1; linarith [h3pt]
  have hkl_le : (1 / αk) * klDivProd h hp ≤ 0 := by linarith
  have hkl_eq : klDivProd h hp = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right hkl_le (one_div_pos.mpr hα))
      (klDivProd_nonneg hh hnext)
  exact (klDivProd_eq_zero_iff hh hnext).mp hkl_eq

/-- Every outer-loop warm-start iterate `h^{k,0}` remains in `ℋ̃` (Lemma 14(a)). -/
theorem algoH0_mem_interiorSimplexProd (P : ProblemData ι β α) (D : ℕ) (αstep βstep : ℕ → ℝ)
    {h0 : LowerSpace ι β} {y0 : UpperSpace α} (hy0 : y0 ∈ P.C)
    (hh0 : h0 ∈ interiorSimplexProd ι β P.Ωg P.η) (hα0 : ∀ k, 0 ≤ αstep k)
    (hα1 : ∀ k, P.η * αstep k ≤ 1) (k : ℕ) :
    algoH0 P D αstep βstep h0 y0 k ∈ interiorSimplexProd ι β P.Ωg P.η := by
  induction k with
  | zero => rw [algoH0_zero]; exact hh0
  | succ k ih =>
      rw [algoH0_succ, algoH_def]
      exact innerH_mem_interiorSimplexProd P (hα0 k) (hα1 k)
        (algoY_mem_C P D αstep βstep h0 hy0 k) ih D

/-- Every Algorithm 1 lower-level iterate `h^{k,t}` remains in `ℋ̃` (Lemma 14(a)). -/
theorem algoH_mem_interiorSimplexProd (P : ProblemData ι β α) (D : ℕ) (αstep βstep : ℕ → ℝ)
    {h0 : LowerSpace ι β} {y0 : UpperSpace α} (hy0 : y0 ∈ P.C)
    (hh0 : h0 ∈ interiorSimplexProd ι β P.Ωg P.η) (hα0 : ∀ k, 0 ≤ αstep k)
    (hα1 : ∀ k, P.η * αstep k ≤ 1) (k t : ℕ) :
    algoH P D αstep βstep h0 y0 k t ∈ interiorSimplexProd ι β P.Ωg P.η := by
  rw [algoH_def]
  exact innerH_mem_interiorSimplexProd P (hα0 k) (hα1 k) (algoY_mem_C P D αstep βstep h0 hy0 k)
    (algoH0_mem_interiorSimplexProd P D αstep βstep hy0 hh0 hα0 hα1 k) t

/-- Global upper bound `ε_h^{k,0} ≤ D̄_KL^{max}` for all outer iterations `k` (Lemma 1). -/
theorem errH_zero_le_klMaxBound (P : ProblemData ι β α) (D : ℕ) (αstep βstep : ℕ → ℝ)
    {h0 : LowerSpace ι β} {y0 : UpperSpace α} (hy0 : y0 ∈ P.C)
    (hh0 : h0 ∈ interiorSimplexProd ι β P.Ωg P.η) (hα0 : ∀ k, 0 ≤ αstep k)
    (hα1 : ∀ k, P.η * αstep k ≤ 1) (k : ℕ) :
    errH P D αstep βstep h0 y0 k 0 ≤ klMaxBound ι β P.Ωg P.η := by
  rw [errH_def, algoH_zero]
  exact klDivProd_le_klMaxBound
    (hStar_mem_interiorSimplexProd P (algoY_mem_C P D αstep βstep h0 hy0 k))
    (algoH0_mem_interiorSimplexProd P D αstep βstep hy0 hh0 hα0 hα1 k)

end LowerLevelInvariance

section LowerLevelConvergenceRate

variable {ι : Type*} {β : ι → Type*} {α : Type*}
  [Fintype ι] [Nonempty ι] [DecidableEq ι]
  [∀ i, Fintype (β i)] [∀ i, Nonempty (β i)] [∀ i, DecidableEq (β i)]
  [Fintype α] [Nonempty α] [DecidableEq α]

/-- Quadratic smoothness upper bound (descent lemma) for `g^η(·, y)` on `ℋ̃`. -/
theorem gEta_sub_le_inner_add_half_LgEta (P : ProblemData ι β α) {y : UpperSpace α}
    (hy : y ∈ P.C) {h₁ h₂ : LowerSpace ι β}
    (hh₁ : h₁ ∈ interiorSimplexProd ι β P.Ωg P.η)
    (hh₂ : h₂ ∈ interiorSimplexProd ι β P.Ωg P.η) :
    gEta P h₁ y ≤ gEta P h₂ y + ⟪gradGEta P h₂ y, h₁ - h₂⟫_ℝ +
      (P.LgEta / 2) * ‖h₁ - h₂‖ ^ 2 := by
  let γ : ℝ → LowerSpace ι β := fun t ↦ h₂ + t • (h₁ - h₂)
  have hγ_mem (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      γ t ∈ interiorSimplexProd ι β P.Ωg P.η := by
    rw [show γ t = (1 - t) • h₂ + t • h₁ by
      dsimp [γ]; rw [sub_smul, one_smul, smul_sub]; abel]
    rw [interiorSimplexProd_def] at hh₁ hh₂ ⊢
    exact convex_nuMinSimplexProd (nuMin ι β P.Ωg P.η) hh₂ hh₁
      (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hγ_deriv (t : ℝ) : HasDerivAt γ (h₁ - h₂) t := by
    simpa [γ] using ((hasDerivAt_id t).smul_const (h₁ - h₂)).const_add h₂
  let φ : ℝ → ℝ := fun t ↦ gEta P (γ t) y
  have hφ_deriv (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      HasDerivAt φ ⟪gradGEta P (γ t) y, h₁ - h₂⟫_ℝ t := by
    have hγ := hγ_mem t ht
    rw [interiorSimplexProd_def] at hγ
    have hpos : γ t ∈ posSimplexProd ι β :=
      nuMinSimplexProd_subset_posSimplexProd (nuMin_pos ι β) hγ
    have hm := mem_posSimplexProd_iff.mp hpos
    have hg := hasGradientAt_gEta P (P.hUh_cov hm.1) hm.2 (P.hUy_cov hy)
    have hg' := (hasGradientAt_iff_hasFDerivAt.mp hg).comp_hasDerivAt t (hγ_deriv t)
    simpa only [φ, Function.comp_def, InnerProductSpace.toDual_apply_apply] using hg'
  let ψ : ℝ → ℝ := fun t ↦
    φ t - φ 0 - ⟪gradGEta P h₂ y, h₁ - h₂⟫_ℝ * t - (P.LgEta / 2) * ‖h₁ - h₂‖ ^ 2 * t ^ 2
  let ψ' : ℝ → ℝ := fun t ↦
    ⟪gradGEta P (γ t) y - gradGEta P h₂ y, h₁ - h₂⟫_ℝ - P.LgEta * ‖h₁ - h₂‖ ^ 2 * t
  have hψ_deriv (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : HasDerivAt ψ (ψ' t) t := by
    have h1 := ((hφ_deriv t ht).sub_const (φ 0)).sub
      ((hasDerivAt_id t).const_mul ⟪gradGEta P h₂ y, h₁ - h₂⟫_ℝ)
    have h2 := ((hasDerivAt_pow 2 t).const_mul ((P.LgEta / 2) * ‖h₁ - h₂‖ ^ 2))
    refine (h1.sub h2).congr_deriv ?_
    simp only [ψ', mul_one, inner_sub_left]
    ring
  have hψ_cont : ContinuousOn ψ (Set.Icc (0 : ℝ) 1) := fun t ht ↦
    (hψ_deriv t ht).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope ψ ψ' zero_lt_one hψ_cont
    fun t ht ↦ hψ_deriv t (Ioo_subset_Icc_self ht)
  have hψ'_nonpos : ψ' c ≤ 0 := by
    have hcI : c ∈ Set.Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hc
    have hlip := gradGEta_lipschitzOn_interiorSimplexProd P hy (hγ_mem c hcI) hh₂
    have hsub : γ c - h₂ = c • (h₁ - h₂) := by dsimp [γ]; abel
    have hnorm : ‖γ c - h₂‖ = c * ‖h₁ - h₂‖ := by
      rw [hsub, norm_smul, Real.norm_of_nonneg hc.1.le]
    have hcs := (real_inner_le_norm (gradGEta P (γ c) y - gradGEta P h₂ y) (h₁ - h₂)).trans
      (mul_le_mul_of_nonneg_right (hlip.trans_eq (by rw [hnorm])) (norm_nonneg _))
    dsimp [ψ']
    linarith [show P.LgEta * (c * ‖h₁ - h₂‖) * ‖h₁ - h₂‖ = P.LgEta * ‖h₁ - h₂‖ ^ 2 * c by ring]
  have hψ1_le : ψ 1 ≤ ψ 0 := by rw [sub_zero, div_one] at hslope; linarith
  have hψ0 : ψ 0 = 0 := by simp [ψ]
  have hγ0 : γ 0 = h₂ := by simp [γ]
  have hγ1 : γ 1 = h₁ := by simp [γ]
  rw [hψ0] at hψ1_le
  dsimp [ψ, φ] at hψ1_le
  rw [hγ0, hγ1] at hψ1_le
  linarith [show (P.LgEta / 2) * ‖h₁ - h₂‖ ^ 2 * 1 ^ 2 = (P.LgEta / 2) * ‖h₁ - h₂‖ ^ 2 by ring,
    show ⟪gradGEta P h₂ y, h₁ - h₂⟫_ℝ * 1 = ⟪gradGEta P h₂ y, h₁ - h₂⟫_ℝ by ring]

/-- One-step KL contraction of `pmdStep` toward `h*(y)` for `0 < α_k ≤ α̃` (Lemma 3). -/
theorem klDivProd_hStar_pmdStep_le (P : ProblemData ι β α) {y : UpperSpace α} (hy : y ∈ P.C)
    {h : LowerSpace ι β} (hh : h ∈ interiorSimplexProd ι β P.Ωg P.η)
    {αk : ℝ} (hα_pos : 0 < αk) (hα_le : αk ≤ P.tildeAlpha) :
    klDivProd (hStar P y) (pmdStep P αk y h) ≤ (1 - P.η * αk) * klDivProd (hStar P y) h := by
  set hstar := hStar P y
  set hnext := pmdStep P αk y h
  have hy_uy : y ∈ P.Uy := P.hUy_cov hy
  have hh_pos : h ∈ posSimplexProd ι β := by
    rw [interiorSimplexProd_def] at hh
    exact nuMinSimplexProd_subset_posSimplexProd (nuMin_pos ι β) hh
  have hstar_int : hstar ∈ interiorSimplexProd ι β P.Ωg P.η := hStar_mem_interiorSimplexProd P hy
  have hstar_pos : hstar ∈ posSimplexProd ι β := by
    rw [interiorSimplexProd_def] at hstar_int
    exact nuMinSimplexProd_subset_posSimplexProd (nuMin_pos ι β) hstar_int
  have hstar_simp : hstar ∈ simplexProd ι β := (mem_posSimplexProd_iff.mp hstar_pos).1
  have hα_lt : αk < 1 / P.η := lt_of_le_of_lt hα_le P.tildeAlpha_lt_inv_eta
  have hα1 : P.η * αk ≤ 1 := ((lt_div_iff₀' P.hη_pos).mp hα_lt).le
  have hnext_int : hnext ∈ interiorSimplexProd ι β P.Ωg P.η :=
    pmdStep_mem_interiorSimplexProd P hα_pos.le hα1 hy hh
  have hnext_pos : hnext ∈ posSimplexProd ι β := by
    rw [interiorSimplexProd_def] at hnext_int
    exact nuMinSimplexProd_subset_posSimplexProd (nuMin_pos ι β) hnext_int
  have hnext_simp : hnext ∈ simplexProd ι β := (mem_posSimplexProd_iff.mp hnext_pos).1
  have h3pt := klDivProd_three_point hstar_simp hnext_pos hh_pos
  have hvar : 0 ≤ ⟪gradLog hnext - gradLog h, hstar - hnext⟫_ℝ +
      αk * ⟪gradGEta P h y, hstar - hnext⟫_ℝ := by
    simpa only [inner_add_left, inner_smul_left, conj_trivial] using
      pmdStep_variational P hα_pos y hh_pos hstar_simp
  have hbreg := gEta_klBregman_lower P hy_uy hstar_simp hh_pos
  have hdesc := gEta_sub_le_inner_add_half_LgEta P hy hnext_int hh
  have hpinsker := half_norm_sq_le_klDivProd hnext_simp hh_pos
  have hLgEta_nonneg : 0 ≤ P.LgEta := by
    rw [ProblemData.LgEta_def]
    exact add_nonneg P.hLg_nonneg (div_pos P.hη_pos (nuMin_pos ι β)).le
  have hquad : (P.LgEta / 2) * ‖hnext - h‖ ^ 2 ≤ P.LgEta * klDivProd hnext h := by
    have := mul_le_mul_of_nonneg_left hpinsker hLgEta_nonneg
    linarith [show P.LgEta * ((1 / 2 : ℝ) * ‖hnext - h‖ ^ 2) =
      (P.LgEta / 2) * ‖hnext - h‖ ^ 2 by ring]
  have hsplit : ⟪gradGEta P h y, hstar - hnext⟫_ℝ =
      ⟪gradGEta P h y, hstar - h⟫_ℝ - ⟪gradGEta P h y, hnext - h⟫_ℝ := by
    rw [← inner_sub_right]; congr 1; abel
  have hstep1 : klDivProd hstar hnext ≤
      klDivProd hstar h - klDivProd hnext h + αk * ⟪gradGEta P h y, hstar - hnext⟫_ℝ := by
    linarith [h3pt, hvar]
  have hstep2 : αk * ⟪gradGEta P h y, hstar - h⟫_ℝ ≤
      αk * (gEta P hstar y - gEta P h y) - P.η * αk * klDivProd hstar h := by
    have := mul_le_mul_of_nonneg_left hbreg hα_pos.le
    linarith
  have hstep3 : αk * (-⟪gradGEta P h y, hnext - h⟫_ℝ) ≤
      αk * (gEta P h y - gEta P hnext y) + αk * P.LgEta * klDivProd hnext h := by
    have := mul_le_mul_of_nonneg_left (by linarith [hdesc, hquad] :
      -⟪gradGEta P h y, hnext - h⟫_ℝ ≤ gEta P h y - gEta P hnext y + P.LgEta * klDivProd hnext h)
      hα_pos.le
    linarith
  have hcomb : klDivProd hstar hnext ≤
      (1 - P.η * αk) * klDivProd hstar h + αk * (gEta P hstar y - gEta P hnext y) +
        (αk * P.LgEta - 1) * klDivProd hnext h := by
    have hmul_split : αk * ⟪gradGEta P h y, hstar - hnext⟫_ℝ =
        αk * ⟪gradGEta P h y, hstar - h⟫_ℝ + αk * (-⟪gradGEta P h y, hnext - h⟫_ℝ) := by
      rw [hsplit]; ring
    linarith [hstep1, hstep2, hstep3, hmul_split,
      show (1 - P.η * αk) * klDivProd hstar h =
        klDivProd hstar h - P.η * αk * klDivProd hstar h by ring,
      show (αk * P.LgEta - 1) * klDivProd hnext h =
        αk * P.LgEta * klDivProd hnext h - klDivProd hnext h by ring,
      show αk * (gEta P hstar y - gEta P h y) + αk * (gEta P h y - gEta P hnext y) =
        αk * (gEta P hstar y - gEta P hnext y) by ring]
  have hopt : αk * (gEta P hstar y - gEta P hnext y) ≤ 0 := by
    have hmin := ((isLowerOpt_def P y hstar).mp (hStar_isMin P hy_uy)).2 hnext hnext_simp
    exact mul_nonpos_of_nonneg_of_nonpos hα_pos.le (sub_nonpos.mpr hmin)
  have hstep_le : αk * P.LgEta - 1 ≤ 0 := by
    have hLgEta_pos : 0 < P.LgEta := by
      rw [ProblemData.LgEta_def]
      exact add_pos_of_nonneg_of_pos P.hLg_nonneg (div_pos P.hη_pos (nuMin_pos ι β))
    have h1 := (le_div_iff₀ hLgEta_pos).mp (hα_le.trans_eq P.tildeAlpha_def)
    linarith
  have hkl_nn := mul_nonpos_of_nonpos_of_nonneg hstep_le (klDivProd_nonneg hnext_simp hh_pos)
  linarith

/-- Geometric convergence of `innerH` to `h*(y)` in KL divergence and squared Euclidean norm
for `0 < α_k ≤ α̃` (Lemma 3). -/
theorem klDivProd_hStar_innerH_le (P : ProblemData ι β α) {y : UpperSpace α} (hy : y ∈ P.C)
    {hk0 : LowerSpace ι β} (hhk0 : hk0 ∈ interiorSimplexProd ι β P.Ωg P.η)
    {αk : ℝ} (hα_pos : 0 < αk) (hα_le : αk ≤ P.tildeAlpha) (t : ℕ) :
    (1 / 2 : ℝ) * ‖hStar P y - innerH P αk y hk0 t‖ ^ 2 ≤
        klDivProd (hStar P y) (innerH P αk y hk0 t) ∧
      klDivProd (hStar P y) (innerH P αk y hk0 t) ≤
        klDivProd (hStar P y) hk0 * (1 - P.η * αk) ^ t := by
  have hα_lt : αk < 1 / P.η := lt_of_le_of_lt hα_le P.tildeAlpha_lt_inv_eta
  have hα1 : P.η * αk ≤ 1 := ((lt_div_iff₀' P.hη_pos).mp hα_lt).le
  have hmem (s : ℕ) : innerH P αk y hk0 s ∈ interiorSimplexProd ι β P.Ωg P.η :=
    innerH_mem_interiorSimplexProd P hα_pos.le hα1 hy hhk0 s
  have hpos (s : ℕ) : innerH P αk y hk0 s ∈ posSimplexProd ι β := by
    have hs := hmem s
    rw [interiorSimplexProd_def] at hs
    exact nuMinSimplexProd_subset_posSimplexProd (nuMin_pos ι β) hs
  refine ⟨half_norm_sq_le_klDivProd (hStar_mem_simplexProd P y) (hpos t), ?_⟩
  induction t with
  | zero => simp [innerH_zero]
  | succ t ih =>
      rw [innerH_succ]
      have h1 := klDivProd_hStar_pmdStep_le P hy (hmem t) hα_pos hα_le
      have h2 := mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hα1)
      calc klDivProd (hStar P y) (pmdStep P αk y (innerH P αk y hk0 t))
          ≤ (1 - P.η * αk) * klDivProd (hStar P y) (innerH P αk y hk0 t) := h1
        _ ≤ (1 - P.η * αk) * (klDivProd (hStar P y) hk0 * (1 - P.η * αk) ^ t) := h2
        _ = klDivProd (hStar P y) hk0 * (1 - P.η * αk) ^ (t + 1) := by rw [pow_succ']; ring

/-- Lemma 3 specialized to Algorithm 1: geometric decay of `errH` and squared solution error. -/
theorem errH_le (P : ProblemData ι β α) (D : ℕ) (αstep βstep : ℕ → ℝ)
    {h0 : LowerSpace ι β} {y0 : UpperSpace α} (hy0 : y0 ∈ P.C)
    (hh0 : h0 ∈ interiorSimplexProd ι β P.Ωg P.η) (hα0 : ∀ j, 0 ≤ αstep j)
    (hα1 : ∀ j, P.η * αstep j ≤ 1) {k : ℕ} (hk_pos : 0 < αstep k)
    (hk_le : αstep k ≤ P.tildeAlpha) (t : ℕ) :
    (1 / 2 : ℝ) * ‖hStar P (algoY P D αstep βstep h0 y0 k) -
        algoH P D αstep βstep h0 y0 k t‖ ^ 2 ≤
        errH P D αstep βstep h0 y0 k t ∧
      errH P D αstep βstep h0 y0 k t ≤
        errH P D αstep βstep h0 y0 k 0 * (1 - P.η * αstep k) ^ t := by
  have h1 := klDivProd_hStar_innerH_le P (algoY_mem_C P D αstep βstep h0 hy0 k)
    (algoH0_mem_interiorSimplexProd P D αstep βstep hy0 hh0 hα0 hα1 k) hk_pos hk_le t
  rw [errH_def, errH_def, algoH_zero, algoH_def]
  exact h1

end LowerLevelConvergenceRate

section JacobianDynamics

private noncomputable def coordCLM {κ : Type*} (p : κ) :
    EuclideanSpace ℝ κ →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj p).comp
    (EuclideanSpace.equiv κ ℝ : EuclideanSpace ℝ κ →L[ℝ] (κ → ℝ))

private lemma coordCLM_apply {κ : Type*} (p : κ) (x : EuclideanSpace ℝ κ) :
    coordCLM p x = x.ofLp p := (rfl)

private noncomputable def joinUpperLowerCLM {ι : Type*} {β : ι → Type*} {α : Type*}
    [Fintype ι] [∀ i, Fintype (β i)] [Fintype α] :
    UpperSpace α × LowerSpace ι β →L[ℝ] JointSpace ι β α :=
  joinZYLeftCLM.comp (ContinuousLinearMap.snd ℝ (UpperSpace α) (LowerSpace ι β)) +
    joinZYRightCLM.comp (ContinuousLinearMap.fst ℝ (UpperSpace α) (LowerSpace ι β))

private lemma joinUpperLowerCLM_apply {ι : Type*} {β : ι → Type*} {α : Type*}
    [Fintype ι] [∀ i, Fintype (β i)] [Fintype α] (p : UpperSpace α × LowerSpace ι β) :
    joinUpperLowerCLM p = joinZY p.2 p.1 :=
  (joinZY_eq_add_clm p.2 p.1).symm

variable {ι : Type*} {β : ι → Type*} {α : Type*}
  [Fintype ι] [Nonempty ι] [DecidableEq ι]
  [∀ i, Fintype (β i)] [∀ i, Nonempty (β i)] [∀ i, DecidableEq (β i)]
  [Fintype α] [Nonempty α] [DecidableEq α]

private lemma contDiffAt_gradH (P : ProblemData ι β α) {y₀ : UpperSpace α} (hy₀ : y₀ ∈ P.Uy)
    {h₀ : LowerSpace ι β} (hh₀ : h₀ ∈ P.Uh) :
    ContDiffAt ℝ 1 (fun p : UpperSpace α × LowerSpace ι β ↦ gradH P.g p.2 p.1) (y₀, h₀) := by
  have hg_at : ContDiffAt ℝ 2 P.g (joinUpperLowerCLM (y₀, h₀)) := by
    rw [joinUpperLowerCLM_apply]
    exact P.hg_contDiff.contDiffAt (P.domain_isOpen.mem_nhds (P.joinZY_mem_domain hh₀ hy₀))
  have hgrad : ContDiffAt ℝ 1 (gradient P.g) (joinUpperLowerCLM (y₀, h₀)) :=
    hg_at.gradient_right (m := 1) le_rfl
  have hcomp : ContDiffAt ℝ 1
      (⇑fstLowerCLM ∘ (gradient P.g ∘ ⇑(joinUpperLowerCLM (ι := ι) (β := β) (α := α))))
      (y₀, h₀) :=
    (fstLowerCLM (ι := ι) (β := β) (α := α)).contDiff.contDiffAt.comp (y₀, h₀)
      (hgrad.comp (y₀, h₀) (joinUpperLowerCLM (ι := ι) (β := β) (α := α)).contDiff.contDiffAt)
  exact hcomp.congr_of_eventuallyEq (Eventually.of_forall fun p ↦ by
    change gradH P.g p.2 p.1 = fstLowerCLM (gradient P.g (joinUpperLowerCLM p))
    rw [gradH_def, fstLowerCLM_apply, joinUpperLowerCLM_apply])

/-- Joint Fréchet derivative of `(y, h) ↦ ∇_h g(h, y)` on `P.Uy ×ˢ P.Uh`. -/
theorem hasFDerivAt_gradH (P : ProblemData ι β α) {y₀ : UpperSpace α} (hy₀ : y₀ ∈ P.Uy)
    {h₀ : LowerSpace ι β} (hh₀ : h₀ ∈ P.Uh) :
    HasFDerivAt (fun p : UpperSpace α × LowerSpace ι β ↦ gradH P.g p.2 p.1)
      ((crossHessianYH P.g h₀ y₀).toEuclideanLin.toContinuousLinearMap.comp
          (ContinuousLinearMap.fst ℝ (UpperSpace α) (LowerSpace ι β)) +
        (hessianH P.g h₀ y₀).toEuclideanLin.toContinuousLinearMap.comp
          (ContinuousLinearMap.snd ℝ (UpperSpace α) (LowerSpace ι β)))
      (y₀, h₀) := by
  let G : UpperSpace α × LowerSpace ι β → LowerSpace ι β := fun p ↦ gradH P.g p.2 p.1
  have hG_diff : DifferentiableAt ℝ G (y₀, h₀) :=
    (contDiffAt_gradH P hy₀ hh₀).differentiableAt one_ne_zero
  let D := fderiv ℝ G (y₀, h₀)
  have h_inl : HasFDerivAt (fun y ↦ gradH P.g h₀ y)
      (D.comp (ContinuousLinearMap.inl ℝ (UpperSpace α) (LowerSpace ι β))) y₀ := by
    have hin : HasFDerivAt (fun y : UpperSpace α ↦ (y, h₀))
        (ContinuousLinearMap.inl ℝ (UpperSpace α) (LowerSpace ι β)) y₀ :=
      ((hasFDerivAt_id y₀).prodMk (hasFDerivAt_const h₀ y₀)).congr_fderiv (by ext v <;> simp)
    exact hG_diff.hasFDerivAt.comp y₀ hin
  have h_inr : HasFDerivAt (fun h ↦ gradH P.g h y₀)
      (D.comp (ContinuousLinearMap.inr ℝ (UpperSpace α) (LowerSpace ι β))) h₀ := by
    have hin : HasFDerivAt (fun h : LowerSpace ι β ↦ (y₀, h))
        (ContinuousLinearMap.inr ℝ (UpperSpace α) (LowerSpace ι β)) h₀ :=
      ((hasFDerivAt_const y₀ h₀).prodMk (hasFDerivAt_id h₀)).congr_fderiv (by ext v <;> simp)
    exact hG_diff.hasFDerivAt.comp h₀ hin
  have h_cross : D.comp (ContinuousLinearMap.inl ℝ (UpperSpace α) (LowerSpace ι β)) =
      (crossHessianYH P.g h₀ y₀).toEuclideanLin.toContinuousLinearMap := by
    ext dy p
    have h1 := LinearMap.congr_fun (crossHessianYH_toEuclideanLin P.g h₀ y₀) dy
    rw [h_inl.fderiv] at h1
    simpa [LinearMap.coe_toContinuousLinearMap'] using
      congrArg (fun v : LowerSpace ι β ↦ v.ofLp p) h1.symm
  have h_hess : D.comp (ContinuousLinearMap.inr ℝ (UpperSpace α) (LowerSpace ι β)) =
      (hessianH P.g h₀ y₀).toEuclideanLin.toContinuousLinearMap := by
    ext dh p
    have h1 := LinearMap.congr_fun (hessianH_toEuclideanLin P.g h₀ y₀) dh
    rw [h_inr.fderiv] at h1
    simpa [LinearMap.coe_toContinuousLinearMap'] using
      congrArg (fun v : LowerSpace ι β ↦ v.ofLp p) h1.symm
  refine hG_diff.hasFDerivAt.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun ⟨dy, dh⟩ ↦ PiLp.ext fun p ↦ ?_
  have hsplit : (dy, dh) =
      ContinuousLinearMap.inl ℝ (UpperSpace α) (LowerSpace ι β) dy +
        ContinuousLinearMap.inr ℝ (UpperSpace α) (LowerSpace ι β) dh := by
    ext <;> simp
  conv_lhs => rw [hsplit, map_add]
  change (D.comp (ContinuousLinearMap.inl ℝ _ _) dy +
    D.comp (ContinuousLinearMap.inr ℝ _ _) dh).ofLp p = _
  rw [h_cross, h_hess]
  simp

/-- Joint Fréchet derivative of the closed-form PMD step `(y, h) ↦ pmdStep P αk y h`
on `P.Uy ×ˢ (P.Uh ∩ {h > 0})`. -/
theorem hasFDerivAt_pmdStep (P : ProblemData ι β α) (αk : ℝ) {y₀ : UpperSpace α}
    (hy₀ : y₀ ∈ P.Uy) {h₀ : LowerSpace ι β} (hh₀ : h₀ ∈ P.Uh)
    (hh₀_pos : ∀ p, 0 < h₀.ofLp p) :
    let h₁ := pmdStep P αk y₀ h₀
    HasFDerivAt (fun p : UpperSpace α × LowerSpace ι β ↦ pmdStep P αk p.1 p.2)
      ((UMat P αk h₀ h₁ y₀).toEuclideanLin.toContinuousLinearMap.comp
          (ContinuousLinearMap.fst ℝ (UpperSpace α) (LowerSpace ι β)) +
        (MMat P αk h₀ h₁ y₀).toEuclideanLin.toContinuousLinearMap.comp
          (ContinuousLinearMap.snd ℝ (UpperSpace α) (LowerSpace ι β)))
      (y₀, h₀) := by
  dsimp only
  set h₁ := pmdStep P αk y₀ h₀
  have hgrad := hasFDerivAt_gradH P hy₀ hh₀
  let L_h (q : Σ i, β i) : UpperSpace α × LowerSpace ι β →L[ℝ] ℝ :=
    (coordCLM q).comp (ContinuousLinearMap.snd ℝ (UpperSpace α) (LowerSpace ι β))
  let Dgrad (q : Σ i, β i) : UpperSpace α × LowerSpace ι β →L[ℝ] ℝ :=
    (coordCLM q).comp
      ((crossHessianYH P.g h₀ y₀).toEuclideanLin.toContinuousLinearMap.comp
          (ContinuousLinearMap.fst ℝ (UpperSpace α) (LowerSpace ι β)) +
        (hessianH P.g h₀ y₀).toEuclideanLin.toContinuousLinearMap.comp
          (ContinuousLinearMap.snd ℝ (UpperSpace α) (LowerSpace ι β)))
  let DgEta (q : Σ i, β i) : UpperSpace α × LowerSpace ι β →L[ℝ] ℝ :=
    Dgrad q + (P.η * (h₀.ofLp q)⁻¹) • L_h q
  let w : (Σ i, β i) → (UpperSpace α × LowerSpace ι β → ℝ) := fun q p ↦
    p.2.ofLp q * Real.exp (-αk * (gradGEta P p.2 p.1).ofLp q)
  let w₀ : (Σ i, β i) → ℝ := fun q ↦ w q (y₀, h₀)
  have hw₀_pos (q : Σ i, β i) : 0 < w₀ q :=
    mul_pos (hh₀_pos q) (Real.exp_pos _)
  let Ulin : UpperSpace α × LowerSpace ι β →L[ℝ] LowerSpace ι β :=
    (((1 - P.η * αk) • diagInv h₀ -
          αk • hessianH P.g h₀ y₀).toEuclideanLin.toContinuousLinearMap.comp
        (ContinuousLinearMap.snd ℝ (UpperSpace α) (LowerSpace ι β))) +
      ((-αk) • crossHessianYH P.g h₀ y₀).toEuclideanLin.toContinuousLinearMap.comp
        (ContinuousLinearMap.fst ℝ (UpperSpace α) (LowerSpace ι β))
  let dw (q : Σ i, β i) : UpperSpace α × LowerSpace ι β →L[ℝ] ℝ :=
    w₀ q • ((coordCLM q).comp Ulin)
  have hderiv_w (q : Σ i, β i) : HasFDerivAt (w q) (dw q) (y₀, h₀) := by
    have hq_h : HasFDerivAt (fun p : UpperSpace α × LowerSpace ι β ↦ p.2.ofLp q)
        (L_h q) (y₀, h₀) := (L_h q).hasFDerivAt
    have hq_log : HasFDerivAt (fun p : UpperSpace α × LowerSpace ι β ↦ Real.log (p.2.ofLp q))
        ((h₀.ofLp q)⁻¹ • L_h q) (y₀, h₀) := by
      simpa only [Function.comp_def] using
        (Real.hasDerivAt_log (hh₀_pos q).ne').comp_hasFDerivAt (y₀, h₀) hq_h
    have hq_gH : HasFDerivAt (fun p : UpperSpace α × LowerSpace ι β ↦ (gradH P.g p.2 p.1).ofLp q)
        (Dgrad q) (y₀, h₀) :=
      (coordCLM q).hasFDerivAt.comp (y₀, h₀) hgrad
    have hq_gEta : HasFDerivAt
        (fun p : UpperSpace α × LowerSpace ι β ↦ (gradGEta P p.2 p.1).ofLp q)
        (DgEta q) (y₀, h₀) := by
      refine ((hq_gH.add (hq_log.const_smul P.η)).congr_fderiv ?_).congr_of_eventuallyEq
        (Eventually.of_forall fun p ↦ gradGEta_apply P p.2 p.1 q)
      exact ContinuousLinearMap.ext fun v ↦ by simp [DgEta, smul_smul]
    have hq_exp : HasFDerivAt
        (fun p : UpperSpace α × LowerSpace ι β ↦ Real.exp (-αk * (gradGEta P p.2 p.1).ofLp q))
        ((-αk * Real.exp (-αk * (gradGEta P h₀ y₀).ofLp q)) • DgEta q) (y₀, h₀) := by
      have hexp := (Real.hasDerivAt_exp (-αk * (gradGEta P h₀ y₀).ofLp q)).comp_hasFDerivAt
        (y₀, h₀) (hq_gEta.const_mul (-αk))
      simpa only [Function.comp_def, smul_smul, mul_comm (Real.exp _) (-αk)] using hexp
    refine (hq_h.mul hq_exp).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun ⟨dy, dh⟩ ↦ ?_
    simp only [dw, Ulin, L_h, DgEta, Dgrad, coordCLM_apply, add_apply,
      smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul,
      LinearMap.coe_toContinuousLinearMap', w₀, w]
    have hu : (((1 - P.η * αk) • diagInv h₀ - αk • hessianH P.g h₀ y₀).toEuclideanLin dh +
        ((-αk) • crossHessianYH P.g h₀ y₀).toEuclideanLin dy).ofLp q =
        (1 - P.η * αk) * (h₀.ofLp q)⁻¹ * dh.ofLp q -
          αk * ((crossHessianYH P.g h₀ y₀).toEuclideanLin dy +
            (hessianH P.g h₀ y₀).toEuclideanLin dh).ofLp q := by
      simp only [PiLp.add_apply, Matrix.toLpLin_apply, Matrix.sub_mulVec,
        Matrix.smul_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, diagInv_def,
        Matrix.mulVec_diagonal]
      ring
    rw [hu]
    field_simp [(hh₀_pos q).ne']
    ring
  let Z (i : ι) (p : UpperSpace α × LowerSpace ι β) : ℝ := ∑ j' : β i, w ⟨i, j'⟩ p
  have hZ_pos (i : ι) : 0 < Z i (y₀, h₀) :=
    Finset.sum_pos (fun j' _ ↦ hw₀_pos ⟨i, j'⟩) Finset.univ_nonempty
  have hderiv_Z (i : ι) : HasFDerivAt (Z i) (∑ j' : β i, dw ⟨i, j'⟩) (y₀, h₀) :=
    HasFDerivAt.fun_sum (u := Finset.univ) fun j' _ ↦ hderiv_w ⟨i, j'⟩
  let dcoord (q : Σ i, β i) : UpperSpace α × LowerSpace ι β →L[ℝ] ℝ :=
    (Z q.1 (y₀, h₀))⁻¹ • dw q + (w₀ q * -(Z q.1 (y₀, h₀) ^ 2)⁻¹) • ∑ j' : β q.1, dw ⟨q.1, j'⟩
  have hderiv_coord (q : Σ i, β i) : HasFDerivAt
      (fun p : UpperSpace α × LowerSpace ι β ↦ (pmdStep P αk p.1 p.2).ofLp q)
      (dcoord q) (y₀, h₀) := by
    have hinv : HasFDerivAt (fun p ↦ (Z q.1 p)⁻¹)
        ((-(Z q.1 (y₀, h₀) ^ 2)⁻¹) • ∑ j' : β q.1, dw ⟨q.1, j'⟩) (y₀, h₀) := by
      simpa only [Function.comp_def] using
        (hasDerivAt_inv (hZ_pos q.1).ne').comp_hasFDerivAt (y₀, h₀) (hderiv_Z q.1)
    have hmul := (hderiv_w q).mul hinv
    refine (hmul.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun p ↦ ?_)
    · exact ContinuousLinearMap.ext fun v ↦ by simp [dcoord, smul_smul, w₀]; ring
    · change (pmdStep P αk p.1 p.2).ofLp q = w q p * (Z q.1 p)⁻¹
      rw [pmdStep_def]; rfl
  let L_toLp : ((Σ i, β i) → ℝ) →L[ℝ] LowerSpace ι β :=
    ((EuclideanSpace.equiv (Σ i, β i) ℝ).symm : ((Σ i, β i) → ℝ) →L[ℝ] LowerSpace ι β)
  have hpi := hasFDerivAt_pi.mpr hderiv_coord
  refine (L_toLp.hasFDerivAt.comp (y₀, h₀) hpi).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun ⟨dy, dh⟩ ↦ PiLp.ext fun ⟨i, j⟩ ↦ ?_
  have hL_toLp (f : (Σ i, β i) → ℝ) (q : Σ i, β i) : (L_toLp f).ofLp q = f q := rfl
  rw [ContinuousLinearMap.comp_apply, hL_toLp]
  simp only [ContinuousLinearMap.pi_apply, add_apply, smul_apply, sum_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    LinearMap.coe_toContinuousLinearMap', dcoord, dw, smul_eq_mul, coordCLM_apply]
  have hB : ((BMat h₁).toEuclideanLin (Ulin (dy, dh))).ofLp ⟨i, j⟩ =
      h₁.ofLp ⟨i, j⟩ * (Ulin (dy, dh)).ofLp ⟨i, j⟩ -
        h₁.ofLp ⟨i, j⟩ * ∑ j' : β i, h₁.ofLp ⟨i, j'⟩ * (Ulin (dy, dh)).ofLp ⟨i, j'⟩ := by
    rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, Fintype.sum_sigma,
      Fintype.sum_eq_single i fun i' hi' ↦ Finset.sum_eq_zero fun j' _ ↦ by
        simp [BMat_apply, hi'.symm]]
    simp only [BMat_apply, ↓reduceDIte, BBlock_apply, blockVec_apply, sub_mul, ite_mul, zero_mul,
      Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, mul_assoc,
      ← Finset.mul_sum]
  have hh₁_eq (j' : β i) : h₁.ofLp ⟨i, j'⟩ = w₀ ⟨i, j'⟩ / Z i (y₀, h₀) := by
    simp [h₁, pmdStep_apply, w₀, w, Z]
  have hlhs : (Z i (y₀, h₀))⁻¹ * (w₀ ⟨i, j⟩ * (Ulin (dy, dh)).ofLp ⟨i, j⟩) +
      w₀ ⟨i, j⟩ * -(Z i (y₀, h₀) ^ 2)⁻¹ *
        ∑ j' : β i, w₀ ⟨i, j'⟩ * (Ulin (dy, dh)).ofLp ⟨i, j'⟩ =
      ((BMat h₁).toEuclideanLin (Ulin (dy, dh))).ofLp ⟨i, j⟩ := by
    rw [hB]
    simp_rw [hh₁_eq, div_mul_eq_mul_div, ← Finset.sum_div]
    field_simp [(hZ_pos i).ne']
    ring
  rw [hlhs]
  have hrhs : (UMat P αk h₀ h₁ y₀).toEuclideanLin dy + (MMat P αk h₀ h₁ y₀).toEuclideanLin dh =
      (BMat h₁).toEuclideanLin (Ulin (dy, dh)) := by
    rw [UMat_def, MMat_def]
    simp only [Ulin, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst',
      LinearMap.coe_toContinuousLinearMap']
    ext q
    simp only [PiLp.add_apply, Matrix.toLpLin_apply, WithLp.ofLp_add, WithLp.ofLp_toLp,
      Matrix.mulVec_add, Matrix.smul_mulVec, Matrix.mulVec_smul, ← Matrix.mulVec_mulVec,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [add_comm]
  rw [hrhs]

/-- All inner PMD iterates remain in `posSimplexProd ι β` when initialized in
`posSimplexProd ι β`. -/
theorem innerH_mem_posSimplexProd (P : ProblemData ι β α) (αk : ℝ) (y : UpperSpace α)
    {hk0 : LowerSpace ι β} (hhk0 : hk0 ∈ posSimplexProd ι β) (t : ℕ) :
    innerH P αk y hk0 t ∈ posSimplexProd ι β := by
  induction t with
  | zero => rw [innerH_zero]; exact hhk0
  | succ t ih => rw [innerH_succ]; exact pmdStep_mem_posSimplexProd P αk y ih

/-- Exact Jacobian recurrence `∂h^{k,t}/∂y = R_{k,t}` for inner PMD iterates (Lemma 15). -/
theorem hasFDerivAt_innerH (P : ProblemData ι β α) (αk : ℝ) {hk0 : LowerSpace ι β}
    (hhk0 : hk0 ∈ posSimplexProd ι β) {y : UpperSpace α} (hy : y ∈ P.Uy) (t : ℕ) :
    HasFDerivAt (fun y' ↦ innerH P αk y' hk0 t)
      (innerR P αk y hk0 t).toEuclideanLin.toContinuousLinearMap y := by
  induction t with
  | zero =>
      refine ((hasFDerivAt_const hk0 y).congr_fderiv ?_).congr_of_eventuallyEq
        (Eventually.of_forall fun y' ↦ innerH_zero P αk y' hk0)
      ext v p; simp [innerR_zero]
  | succ t ih =>
      have ht_pos : innerH P αk y hk0 t ∈ posSimplexProd ι β :=
        innerH_mem_posSimplexProd P αk y hhk0 t
      have hm := mem_posSimplexProd_iff.mp ht_pos
      have hpmd := hasFDerivAt_pmdStep P αk hy (P.hUh_cov hm.1) hm.2
      have hcomp := hpmd.comp y ((hasFDerivAt_id y).prodMk ih)
      refine (hcomp.congr_fderiv ?_).congr_of_eventuallyEq
        (Eventually.of_forall fun y' ↦ innerH_succ P αk y' hk0 t)
      refine ContinuousLinearMap.ext fun dy ↦ PiLp.ext fun p ↦ ?_
      simp only [ContinuousLinearMap.comp_apply, add_apply,
        ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        LinearMap.coe_toContinuousLinearMap', innerR_succ, jacStep_def, ← innerH_succ,
        PiLp.add_apply, Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.add_mulVec,
        Matrix.mulVec_mulVec, Pi.add_apply]
      ring

/-- Equates `fderiv ℝ (fun y' ↦ innerH P αk y' hk0 t) y` to `innerR P αk y hk0 t` (Lemma 15). -/
theorem fderiv_innerH_eq_innerR (P : ProblemData ι β α) (αk : ℝ) {hk0 : LowerSpace ι β}
    (hhk0 : hk0 ∈ posSimplexProd ι β) {y : UpperSpace α} (hy : y ∈ P.Uy) (t : ℕ) :
    fderiv ℝ (fun y' ↦ innerH P αk y' hk0 t) y =
      (innerR P αk y hk0 t).toEuclideanLin.toContinuousLinearMap :=
  (hasFDerivAt_innerH P αk hhk0 hy t).fderiv

end JacobianDynamics

section SmoothnessOfHStar

variable {ι : Type*} {β : ι → Type*} {α : Type*}
  [Fintype ι] [Nonempty ι] [DecidableEq ι]
  [∀ i, Fintype (β i)] [∀ i, Nonempty (β i)] [∀ i, DecidableEq (β i)]
  [Fintype α] [Nonempty α] [DecidableEq α]

/-- Invertibility of `1 - M(α, h, h, y)` for `0 < α`, `h ∈ posSimplexProd`, `y ∈ P.Uy`. -/
theorem isUnit_one_sub_MMat_of_pos_of_mem_Uy (P : ProblemData ι β α) {αk : ℝ} (hα : 0 < αk)
    {h : LowerSpace ι β} {y : UpperSpace α} (hh : h ∈ posSimplexProd ι β) (hy : y ∈ P.Uy) :
    IsUnit (1 - MMat P αk h h y) := by
  have h' := mem_posSimplexProd_iff.mp hh
  obtain ⟨V, hV, _, _, hB⟩ := exists_factor_BMat h'.1
  rw [(1 - MMat P αk h h y).isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hMv : v = MMat P αk h h y *ᵥ v := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hv0
    exact hv0
  let Λ := diagSqrt h * V
  let K := (1 - P.η * αk) • diagInv h - αk • hessianH P.g h y
  let u : EuclideanSpace ℝ (Σ i, Fin (Fintype.card (β i) - 1)) :=
    WithLp.toLp 2 ((Λᵀ * K) *ᵥ v)
  have hvu : v = Λ *ᵥ u.ofLp := by
    change v = Λ *ᵥ ((Λᵀ * K) *ᵥ v)
    rw [Matrix.mulVec_mulVec, ← MMat_eq_factor P αk y hB]
    exact hMv
  have h_fix : (MHat P αk h y V) *ᵥ u.ofLp = u.ofLp := by
    rw [MHat_eq_factor_mul P αk h'.2 y hV, ← Matrix.mulVec_mulVec, ← hvu]
  have hpsd : ((1 - P.η * αk) • 1 - MHat P αk h y V).PosSemidef := by
    rw [show (1 - P.η * αk) • 1 - MHat P αk h y V =
        αk • (Λᵀ * hessianH P.g h y * Λ) by rw [MHat_def]; abel]
    have hhess := (hessianH_posSemidef P (P.hUh_cov h'.1) h'.2
      hy).conjTranspose_mul_mul_same Λ
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hhess
    exact hhess.smul hα.le
  have hnn : 0 ≤ u.ofLp ⬝ᵥ (((1 - P.η * αk) • 1 - MHat P αk h y V) *ᵥ u.ofLp) :=
    hpsd.dotProduct_mulVec_nonneg u.ofLp
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, h_fix, dotProduct_sub,
    dotProduct_smul, smul_eq_mul] at hnn
  have hu_dot : u.ofLp ⬝ᵥ u.ofLp = ‖u‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, dotProduct]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs, sq]
  rw [hu_dot] at hnn
  have hpos_mul : 0 < P.η * αk := mul_pos P.hη_pos hα
  have hu_sq : ‖u‖ ^ 2 ≤ 0 := by nlinarith [sq_nonneg ‖u‖]
  have hu0 : u = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hu_sq (sq_nonneg _)))
  apply hv
  rw [hvu, hu0, WithLp.ofLp_zero, Matrix.mulVec_zero]

/-- Equilibrium Jacobian matrix `R_*(y) = ∂h*(y)/∂y ∈ ℝ^{d_ℓ × d_u}`. -/
noncomputable def RStar (P : ProblemData ι β α) (y : UpperSpace α) :
    Matrix (Σ i, β i) α ℝ :=
  Matrix.of fun p a ↦ (fderiv ℝ (hStar P) y (EuclideanSpace.single a 1)).ofLp p

/-- Definitional unfolding of `RStar`. -/
theorem RStar_def (P : ProblemData ι β α) (y : UpperSpace α) :
    RStar P y = Matrix.of fun p a ↦ (fderiv ℝ (hStar P) y (EuclideanSpace.single a 1)).ofLp p :=
  (rfl)

/-- Entrywise evaluation of `RStar`. -/
@[simp] theorem RStar_apply (P : ProblemData ι β α) (y : UpperSpace α) (p : Σ i, β i) (a : α) :
    RStar P y p a = (fderiv ℝ (hStar P) y (EuclideanSpace.single a 1)).ofLp p := (rfl)

/-- Equates `(RStar P y).toEuclideanLin` to the linear map underlying `fderiv ℝ (hStar P) y`. -/
theorem RStar_toEuclideanLin (P : ProblemData ι β α) (y : UpperSpace α) :
    (RStar P y).toEuclideanLin = (fderiv ℝ (hStar P) y).toLinearMap := by
  ext v p
  have hv : v = ∑ a : α, v.ofLp a • EuclideanSpace.single a (1 : ℝ) := by
    ext b; simp [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hv]
  simp only [ContinuousLinearMap.coe_coe, map_sum, map_smul, WithLp.ofLp_sum,
    WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [RStar_apply, mul_comm]

private lemma contDiffAt_pmdStep_one (P : ProblemData ι β α) {y₀ : UpperSpace α}
    (hy₀ : y₀ ∈ P.Uy) {h₀ : LowerSpace ι β} (hh₀ : h₀ ∈ P.Uh)
    (hh₀_pos : ∀ q, 0 < h₀.ofLp q) :
    ContDiffAt ℝ 1 (fun p : UpperSpace α × LowerSpace ι β ↦ pmdStep P 1 p.1 p.2) (y₀, h₀) := by
  have hgrad := contDiffAt_gradH P hy₀ hh₀
  let w : (Σ i, β i) → (UpperSpace α × LowerSpace ι β → ℝ) := fun q p ↦
    p.2.ofLp q * Real.exp (-(1 : ℝ) * (gradGEta P p.2 p.1).ofLp q)
  have hw_c1 (q : Σ i, β i) : ContDiffAt ℝ 1 (w q) (y₀, h₀) := by
    have hq_h : ContDiffAt ℝ 1 (fun p : UpperSpace α × LowerSpace ι β ↦ p.2.ofLp q) (y₀, h₀) :=
      ((coordCLM q).comp (ContinuousLinearMap.snd ℝ (UpperSpace α)
        (LowerSpace ι β))).contDiff.contDiffAt
    have hq_log : ContDiffAt ℝ 1
        (fun p : UpperSpace α × LowerSpace ι β ↦ Real.log (p.2.ofLp q)) (y₀, h₀) :=
      hq_h.log (hh₀_pos q).ne'
    have hq_gH : ContDiffAt ℝ 1
        (fun p : UpperSpace α × LowerSpace ι β ↦ (gradH P.g p.2 p.1).ofLp q) (y₀, h₀) :=
      (coordCLM q).contDiff.contDiffAt.comp (y₀, h₀) hgrad
    have hq_gEta : ContDiffAt ℝ 1
        (fun p : UpperSpace α × LowerSpace ι β ↦ (gradGEta P p.2 p.1).ofLp q) (y₀, h₀) := by
      simpa only [gradGEta_apply] using hq_gH.add (contDiffAt_const.mul hq_log)
    have hq_exp : ContDiffAt ℝ 1
        (fun p : UpperSpace α × LowerSpace ι β ↦
          Real.exp (-(1 : ℝ) * (gradGEta P p.2 p.1).ofLp q)) (y₀, h₀) :=
      Real.contDiff_exp.contDiffAt.comp (y₀, h₀) (contDiffAt_const.mul hq_gEta)
    exact hq_h.mul hq_exp
  have hcoord (q : Σ i, β i) : ContDiffAt ℝ 1
      (fun p : UpperSpace α × LowerSpace ι β ↦ (pmdStep P 1 p.1 p.2).ofLp q) (y₀, h₀) := by
    rcases q with ⟨i, j⟩
    have hden_c1 : ContDiffAt ℝ 1 (fun p ↦ ∑ j' : β i, w ⟨i, j'⟩ p) (y₀, h₀) :=
      ContDiffAt.sum fun j' _ ↦ hw_c1 ⟨i, j'⟩
    have hden_pos : 0 < ∑ j' : β i, w ⟨i, j'⟩ (y₀, h₀) :=
      Finset.sum_pos (fun j' _ ↦ mul_pos (hh₀_pos ⟨i, j'⟩) (Real.exp_pos _))
        Finset.univ_nonempty
    exact ((hw_c1 ⟨i, j⟩).div hden_c1 hden_pos.ne').congr_of_eventuallyEq
      (Eventually.of_forall fun p ↦ by dsimp only [w]; rw [pmdStep_apply]; rfl)
  let L_toLp : ((Σ i, β i) → ℝ) →L[ℝ] LowerSpace ι β :=
    ((EuclideanSpace.equiv (Σ i, β i) ℝ).symm : ((Σ i, β i) → ℝ) →L[ℝ] LowerSpace ι β)
  exact L_toLp.contDiff.contDiffAt.comp (y₀, h₀) (contDiffAt_pi.mpr hcoord)

/-- `C¹` smoothness of the lower-level equilibrium map `h*(y)` on `P.Uy` via the implicit
function theorem (Lemma 16). -/
theorem contDiffAt_hStar (P : ProblemData ι β α) {y₀ : UpperSpace α} (hy₀ : y₀ ∈ P.Uy) :
    ContDiffAt ℝ 1 (hStar P) y₀ := by
  set h₀ := hStar P y₀
  have h₀_pos : h₀ ∈ posSimplexProd ι β := hStar_mem_posSimplexProd P hy₀
  have hm := mem_posSimplexProd_iff.mp h₀_pos
  have hh₀_uh : h₀ ∈ P.Uh := P.hUh_cov hm.1
  let G : UpperSpace α × LowerSpace ι β → LowerSpace ι β := fun p ↦ p.2 - pmdStep P 1 p.1 p.2
  have hG_c1 : ContDiffAt ℝ (1 : ℕ∞ω) G (y₀, h₀) :=
    contDiffAt_snd.sub (contDiffAt_pmdStep_one P hy₀ hh₀_uh hm.2)
  have hfp₀ : pmdStep P 1 y₀ h₀ = h₀ := hStar_isFixedPoint_pmdStep_of_mem_Uy P 1 hy₀
  have hG_deriv : HasFDerivAt G
      (ContinuousLinearMap.snd ℝ (UpperSpace α) (LowerSpace ι β) -
        ((UMat P 1 h₀ h₀ y₀).toEuclideanLin.toContinuousLinearMap.comp
            (ContinuousLinearMap.fst ℝ (UpperSpace α) (LowerSpace ι β)) +
          (MMat P 1 h₀ h₀ y₀).toEuclideanLin.toContinuousLinearMap.comp
            (ContinuousLinearMap.snd ℝ (UpperSpace α) (LowerSpace ι β))))
      (y₀, h₀) := by
    have hpmd := hasFDerivAt_pmdStep P 1 hy₀ hh₀_uh hm.2
    dsimp only at hpmd
    rw [hfp₀] at hpmd
    exact (ContinuousLinearMap.snd ℝ (UpperSpace α) (LowerSpace ι β)).hasFDerivAt.sub hpmd
  have hunit : IsUnit (1 - MStar P 1 y₀) := by
    rw [MStar_def]
    exact isUnit_one_sub_MMat_of_pos_of_mem_Uy P one_pos h₀_pos hy₀
  have hdet : IsUnit (1 - MStar P 1 y₀).det := (1 - MStar P 1 y₀).isUnit_iff_isUnit_det.mp hunit
  let A : Matrix (Σ i, β i) (Σ i, β i) ℝ := 1 - MStar P 1 y₀
  let B : Matrix (Σ i, β i) (Σ i, β i) ℝ := A⁻¹
  let e : LowerSpace ι β ≃L[ℝ] LowerSpace ι β :=
    { A.toEuclideanLin.toContinuousLinearMap with
      invFun := B.toEuclideanLin.toContinuousLinearMap
      left_inv := fun v ↦ by
        simp only [LinearMap.coe_toContinuousLinearMap', AddHom.toFun_eq_coe,
          LinearMap.coe_toAddHom, B]
        have hmul := congrArg (fun M : Matrix _ _ ℝ ↦ M.toEuclideanLin v)
          (Matrix.nonsing_inv_mul A hdet)
        simpa [Matrix.toLpLin_mul_same] using hmul
      right_inv := fun v ↦ by
        simp only [LinearMap.coe_toContinuousLinearMap', AddHom.toFun_eq_coe,
          LinearMap.coe_toAddHom, B]
        have hmul := congrArg (fun M : Matrix _ _ ℝ ↦ M.toEuclideanLin v)
          (Matrix.mul_nonsing_inv A hdet)
        simpa [Matrix.toLpLin_mul_same] using hmul
      continuous_toFun := A.toEuclideanLin.toContinuousLinearMap.continuous
      continuous_invFun := B.toEuclideanLin.toContinuousLinearMap.continuous }
  have hinv : (fderiv ℝ G (y₀, h₀) ∘L ContinuousLinearMap.inr ℝ (UpperSpace α)
      (LowerSpace ι β)).IsInvertible := by
    refine ⟨e, ?_⟩
    refine ContinuousLinearMap.ext fun v ↦ PiLp.ext fun q ↦ ?_
    rw [hG_deriv.fderiv]
    change (A.toEuclideanLin v).ofLp q = _
    simp only [ContinuousLinearMap.comp_apply, sub_apply, add_apply,
      ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst', ContinuousLinearMap.inr_apply,
      LinearMap.coe_toContinuousLinearMap', PiLp.sub_apply, PiLp.add_apply, Matrix.toLpLin_apply,
      WithLp.ofLp_zero, Matrix.mulVec_zero, Pi.zero_apply, zero_add, A, MStar_def,
      Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]
    rfl
  let φ := hG_c1.implicitFunction one_ne_zero hinv
  have hφ_c1 : ContDiffAt ℝ 1 φ y₀ := hG_c1.contDiffAt_implicitFunction one_ne_zero hinv
  have hφ_self : φ y₀ = h₀ := hG_c1.implicitFunction_apply_self one_ne_zero hinv
  have hφ_eq := hG_c1.eventually_apply_implicitFunction one_ne_zero hinv
  have hφ_pos : ∀ᶠ y in 𝓝 y₀, ∀ q : Σ i, β i, 0 < (φ y).ofLp q := by
    refine eventually_all.mpr fun q ↦ ?_
    have hcont : ContinuousAt (fun y ↦ (φ y).ofLp q) y₀ :=
      (coordCLM q).continuous.continuousAt.comp hφ_c1.continuousAt
    exact hcont.eventually (Ioi_mem_nhds (by dsimp only; rw [hφ_self]; exact hm.2 q))
  have hy_uy : ∀ᶠ y in 𝓝 y₀, y ∈ P.Uy := P.hUy_open.mem_nhds hy₀
  have hG0 : h₀ - pmdStep P 1 y₀ h₀ = 0 := by rw [hfp₀, sub_self]
  have heq : φ =ᶠ[𝓝 y₀] hStar P := by
    filter_upwards [hφ_eq, hφ_pos, hy_uy] with y hyG hypos hyuy
    have hfp : pmdStep P 1 y (φ y) = φ y := by
      change φ y - pmdStep P 1 y (φ y) = h₀ - pmdStep P 1 y₀ h₀ at hyG
      rw [hG0, sub_eq_zero] at hyG
      exact hyG.symm
    have hmem : φ y ∈ posSimplexProd ι β := by
      refine mem_posSimplexProd_iff.mpr ⟨mem_simplexProd_iff.mpr fun i ↦ ?_, hypos⟩
      refine ⟨fun j ↦ (hypos ⟨i, j⟩).le, ?_⟩
      have hden_pos : 0 < ∑ j' : β i,
          (φ y).ofLp ⟨i, j'⟩ * Real.exp (-(1 : ℝ) * (gradGEta P (φ y) y).ofLp ⟨i, j'⟩) :=
        Finset.sum_pos (fun j' _ ↦ mul_pos (hypos ⟨i, j'⟩) (Real.exp_pos _))
          Finset.univ_nonempty
      have hsum : ∑ j : β i, (φ y).ofLp ⟨i, j⟩ =
          ∑ j : β i, (pmdStep P 1 y (φ y)).ofLp ⟨i, j⟩ :=
        Finset.sum_congr rfl fun j _ ↦ by rw [hfp]
      rw [hsum]
      simp only [pmdStep_apply, ← Finset.sum_div]
      exact div_self hden_pos.ne'
    exact eq_hStar_of_fixedPoint_posSimplexProd P one_ne_zero hyuy hmem hfp
  exact hφ_c1.congr_of_eventuallyEq heq.symm

/-- Fréchet differentiability of `h*(y)` on `P.Uy` with derivative `RStar P y`. -/
theorem hasFDerivAt_hStar (P : ProblemData ι β α) {y : UpperSpace α} (hy : y ∈ P.Uy) :
    HasFDerivAt (hStar P) (RStar P y).toEuclideanLin.toContinuousLinearMap y := by
  have hd : HasFDerivAt (hStar P) (fderiv ℝ (hStar P) y) y :=
    ((contDiffAt_hStar P hy).differentiableAt one_ne_zero).hasFDerivAt
  refine hd.congr_fderiv ?_
  ext v p
  have h1 := LinearMap.congr_fun (RStar_toEuclideanLin P y) v
  simpa [LinearMap.coe_toContinuousLinearMap'] using
    congrArg (fun u : LowerSpace ι β ↦ u.ofLp p) h1.symm

/-- Equilibrium Jacobian fixed-point identity `R_*(y) = Φ(R_*(y), h*(y), h*(y), y)` on `P.Uy`
(Lemma 16). -/
theorem RStar_eq_jacStep (P : ProblemData ι β α) (αk : ℝ) {y : UpperSpace α} (hy : y ∈ P.Uy) :
    RStar P y = jacStep P αk (hStar P y) (hStar P y) y (RStar P y) := by
  have h_ev : hStar P =ᶠ[𝓝 y] fun y' ↦ pmdStep P αk y' (hStar P y') := by
    filter_upwards [P.hUy_open.mem_nhds hy] with y' hy'
    exact (hStar_isFixedPoint_pmdStep_of_mem_Uy P αk hy').symm
  have hpos := hStar_mem_posSimplexProd P hy
  have hm := mem_posSimplexProd_iff.mp hpos
  have hpmd := hasFDerivAt_pmdStep P αk hy (P.hUh_cov hm.1) hm.2
  dsimp only at hpmd
  rw [hStar_isFixedPoint_pmdStep_of_mem_Uy P αk hy] at hpmd
  have hcomp := hpmd.comp y ((hasFDerivAt_id y).prodMk (hasFDerivAt_hStar P hy))
  have hderiv : HasFDerivAt (hStar P)
      (jacStep P αk (hStar P y) (hStar P y) y (RStar P y)).toEuclideanLin.toContinuousLinearMap
      y := by
    refine (hcomp.congr_of_eventuallyEq h_ev).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun dy ↦ PiLp.ext fun p ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, add_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      LinearMap.coe_toContinuousLinearMap', jacStep_def, PiLp.add_apply, Matrix.toLpLin_apply,
      WithLp.ofLp_toLp, Matrix.add_mulVec, Matrix.mulVec_mulVec, Pi.add_apply]
    ring
  have heq := (hasFDerivAt_hStar P hy).unique hderiv
  ext p a
  have hfun := congrArg (fun u : LowerSpace ι β ↦ u.ofLp p)
    (DFunLike.congr_fun heq (EuclideanSpace.single a (1 : ℝ)))
  simpa [Matrix.toLpLin_apply, Matrix.mulVec_single_one] using hfun

/-- Closed-form inversion `R_*(y) = (1 - M_*(y))⁻¹ * U_*(y)` for `0 < α_k` and `y ∈ P.Uy`
(Remark 5(a) and Lemma 19). -/
theorem RStar_eq_inv_one_sub_MStar_mul_UStar (P : ProblemData ι β α) {αk : ℝ} (hα : 0 < αk)
    {y : UpperSpace α} (hy : y ∈ P.Uy) :
    RStar P y = (1 - MStar P αk y)⁻¹ * UStar P αk y := by
  have hfp := RStar_eq_jacStep P αk hy
  rw [jacStep_def, ← MStar_def, ← UStar_def] at hfp
  have hu : IsUnit (1 - MStar P αk y).det :=
    (1 - MStar P αk y).isUnit_iff_isUnit_det.mp
      (by
        rw [MStar_def]
        exact isUnit_one_sub_MMat_of_pos_of_mem_Uy P hα (hStar_mem_posSimplexProd P hy) hy)
  have hd : (1 - MStar P αk y) * RStar P y = UStar P αk y := by
    rw [Matrix.sub_mul, Matrix.one_mul]
    exact sub_eq_iff_eq_add.mpr (by rw [add_comm]; exact hfp)
  rw [← hd, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]

end SmoothnessOfHStar

end Papers.arxiv_2306_14235
