module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihailo Stojnic, "Generic proving of
   replica symmetry breaking", arXiv:2311.18106 (v1), https://arxiv.org/abs/2311.18106. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_18106.FullyLiftedDerivatives
public import Papers.arxiv_2311_18106.LiftedMVarChain

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Partial `m`-Derivative and Full Joint `(p, q, m, t)` Chain Rule for `flPsi`

Establishes the interior Parisi exponent partial derivative `flPsiMDeriv`
(`hasDerivAt_flPsi_m_coord`), the joint master derivative `hasDerivAt_flPsi_m_master`, and the full
`hasDerivAt_flPsi_comp` along boundary-pinned trajectories (`p₀ = q₀ = m₀ = 1`,
`p_{r+1} = q_{r+1} = m_{r+1} = 0`) with strictly positive or locally zero step increments, all
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2311_18106.flPsiMDeriv`, `Papers.arxiv_2311_18106.hasDerivAt_flPsi_m_coord`:
  partial derivative of `flPsi` with respect to $\mathbf{m}_{k_1 + 1}$.
- `Papers.arxiv_2311_18106.hasDerivAt_flPsi_m_master`: joint Gaussian integration-by-parts
  derivative of `flPsi` along differentiable `(p_u, q_u, m_u, t_u)` curves.
- `Papers.arxiv_2311_18106.hasDerivAt_flPsi_comp`: full total $t$-derivative of
  `flPsi x y r (p_t t) (q_t t) (m_t t) β s t`.

## Source correspondence

Supports Section 3, stationarity system, and Theorem 3 of `genprovrsb.tex` (`arXiv:2311.18106v1`).

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped NNReal Topology

namespace Papers.arxiv_2311_18106

/-! ### 1. Partial `m`-Derivative and Joint Master Derivative for `flPsi` -/

private lemma abs_le_of_hasDerivAt_ball_fl {f f' : ℝ → ℝ} {t₀ η C : ℝ} (hη : 0 < η)
    (hf : ∀ t ∈ Metric.ball t₀ η, HasDerivAt f (f' t) t)
    (hf' : ∀ t ∈ Metric.ball t₀ η, |f' t| ≤ C) :
    ∀ t ∈ Metric.ball t₀ η, |f t| ≤ |f t₀| + η * C := by
  intro t ht
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hf' t₀ (Metric.mem_ball_self hη))
  have hMV := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs ↦ (hf s hs).hasDerivWithinAt)
    (fun s hs ↦ by simpa [Real.norm_eq_abs] using hf' s hs)
    (convex_ball t₀ η) (Metric.mem_ball_self hη) ht
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hMV
  rw [Metric.mem_ball, Real.dist_eq] at ht
  have hle : |f t - f t₀| ≤ η * C :=
    hMV.trans ((mul_le_mul_of_nonneg_left ht.le hC0).trans_eq (mul_comm C η))
  linarith [abs_sub_abs_le_abs_sub (f t) (f t₀)]

/-- Partial derivative of `flPsi` with respect to the interior Parisi exponent parameter
$\mathbf{m}_{k_1 + 1}$ (`k₁ : Fin r`). -/
noncomputable def flPsiMDeriv {mDim n l : ℕ} (x : Fin l → Fin n → ℝ)
    (y : Fin l → Fin mDim → ℝ) (r : ℕ) (p q m : Fin (r + 2) → ℝ) (β s t : ℝ)
    (k₁ : Fin r) : ℝ :=
  (β * |s| * √(n : ℝ))⁻¹ * ∫ z : Fin (flGaussDim mDim n) → ℝ,
    liftedMDerivTerm (flGaussDim mDim n) l β s (flBasisTable x y) r (flCascadeM r m)
      (flInnerSigma mDim n r p q t)
      (fun q_idx ↦ cascadeShift (flBasisTable x y) (flOuterWeight mDim n r p q t) z q_idx)
      ⟨r - 1 - k₁.val, by omega⟩
    ∂gaussVecCascade (flGaussDim mDim n)

lemma flPsiMDeriv_def {mDim n l : ℕ} (x : Fin l → Fin n → ℝ)
    (y : Fin l → Fin mDim → ℝ) (r : ℕ) (p q m : Fin (r + 2) → ℝ) (β s t : ℝ)
    (k₁ : Fin r) :
    flPsiMDeriv x y r p q m β s t k₁ =
      (β * |s| * √(n : ℝ))⁻¹ * ∫ z : Fin (flGaussDim mDim n) → ℝ,
        liftedMDerivTerm (flGaussDim mDim n) l β s (flBasisTable x y) r (flCascadeM r m)
          (flInnerSigma mDim n r p q t)
          (fun q_idx ↦ cascadeShift (flBasisTable x y) (flOuterWeight mDim n r p q t) z q_idx)
          ⟨r - 1 - k₁.val, by omega⟩
        ∂gaussVecCascade (flGaussDim mDim n) := by rfl

private lemma flCascadeM_update {r : ℕ} (m : Fin (r + 2) → ℝ) (k₁ : Fin r) (u : ℝ) :
    flCascadeM r (Function.update m k₁.succ.castSucc u) =
      Function.update (flCascadeM r m) ⟨r - 1 - k₁.val, by omega⟩ u := by
  ext i
  rw [flCascadeM_def]
  by_cases hi : i = ⟨r - 1 - k₁.val, by omega⟩
  · subst hi
    rw [Function.update_self,
      show (⟨r - (r - 1 - k₁.val), by omega⟩ : Fin (r + 2)) = k₁.succ.castSucc from
        Fin.ext (by simp; omega),
      Function.update_self]
  · rw [Function.update_of_ne hi, flCascadeM_def]
    have hne : (⟨r - i.val, by omega⟩ : Fin (r + 2)) ≠ k₁.succ.castSucc := by
      intro h
      apply hi
      have hv : r - i.val = k₁.val + 1 := by simpa [Fin.ext_iff] using h
      exact Fin.ext (by simp; omega)
    rw [Function.update_of_ne hne]

/-- Exact partial derivative of `flPsi` with respect to $\mathbf{m}_{k_1 + 1}$ (`k₁ : Fin r`)
whenever `∀ i : Fin r, 0 < m i.succ.castSucc`. -/
theorem hasDerivAt_flPsi_m_coord {mDim n l : ℕ} [NeZero l]
    (x : Fin l → Fin n → ℝ) (y : Fin l → Fin mDim → ℝ)
    (r : ℕ) (p q m : Fin (r + 2) → ℝ) (β s t : ℝ)
    (hm : ∀ i : Fin r, 0 < m i.succ.castSucc) (k₁ : Fin r) :
    HasDerivAt (fun u ↦ flPsi x y r p q (Function.update m k₁.succ.castSucc u) β s t)
      (flPsiMDeriv x y r p q m β s t k₁) (m k₁.succ.castSucc) := by
  have hmc : ∀ i : Fin r, 0 < flCascadeM r m i := flCascadeM_pos hm
  let idx : Fin r := ⟨r - 1 - k₁.val, by omega⟩
  have hne : (Finset.univ : Finset (Fin r)).Nonempty := ⟨idx, Finset.mem_univ idx⟩
  set m_min : ℝ := (Finset.univ : Finset (Fin r)).inf' hne (flCascadeM r m)
  have hm_min_pos : 0 < m_min := (Finset.lt_inf'_iff hne).mpr fun i _ ↦ hmc i
  set η : ℝ := m_min / 2
  have hη : 0 < η := half_pos hm_min_pos
  set M_m : ℝ := (Finset.univ : Finset (Fin r)).sup' hne (flCascadeM r m) + η
  have hm_val : flCascadeM r m idx = m k₁.succ.castSucc := by
    rw [flCascadeM_def]
    congr 1; exact Fin.ext (by simp [idx]; omega)
  have hibp := hasDerivAt_integral_liftedCascade_m_ibp β s (flBasisTable x y)
    (t₀ := m k₁.succ.castSucc) (η := η) (m_lo := η) (M_m := M_m) hη hη
    (m := fun u ↦ Function.update (flCascadeM r m) idx u)
    (m' := fun _ i ↦ if i = idx then 1 else 0)
    (a := fun _ ↦ flOuterWeight mDim n r p q t) (a' := fun _ _ ↦ 0)
    (σ := fun _ ↦ flInnerSigma mDim n r p q t) (σ' := fun _ _ _ ↦ 0)
    (D := fun _ _ ↦ 0) (D' := fun _ _ ↦ 0)
    (fun u hu i ↦ by
      rw [Metric.mem_ball, Real.dist_eq, ← hm_val] at hu
      have hm_le : m_min ≤ flCascadeM r m i := Finset.inf'_le _ (Finset.mem_univ i)
      by_cases hi : i = idx
      · rw [hi, Function.update_self]; rw [hi] at hm_le
        have h1 : flCascadeM r m idx - u ≤ |u - flCascadeM r m idx| :=
          (neg_sub u _) ▸ neg_le_abs _
        linarith [show η = m_min / 2 from rfl]
      · rw [Function.update_of_ne hi]; linarith [show η = m_min / 2 from rfl])
    (fun u hu i ↦ by
      rw [Metric.mem_ball, Real.dist_eq, ← hm_val] at hu
      have hm_hi : flCascadeM r m i ≤
          (Finset.univ : Finset (Fin r)).sup' hne (flCascadeM r m) :=
        Finset.le_sup' _ (Finset.mem_univ i)
      by_cases hi : i = idx
      · rw [hi, Function.update_self]; rw [hi] at hm_hi
        have h1 : u - flCascadeM r m idx ≤ |u - flCascadeM r m idx| := le_abs_self _
        dsimp only [M_m]; linarith
      · rw [Function.update_of_ne hi]; dsimp only [M_m]; linarith)
    (fun i u _ ↦ by
      by_cases hi : i = idx
      · rw [hi]; simp only [↓reduceIte, Function.update_self]; exact hasDerivAt_id u
      · simp only [hi, ↓reduceIte, Function.update_of_ne hi]; exact hasDerivAt_const u _)
    (fun _ u _ ↦ hasDerivAt_const u _)
    (fun _ _ u _ ↦ hasDerivAt_const u _)
    (fun _ u _ ↦ hasDerivAt_const u _)
    ⟨1, fun _ _ _ ↦ by split_ifs <;> norm_num⟩
    ⟨0, fun _ _ _ ↦ by simp⟩
    ⟨0, fun _ _ _ _ ↦ by simp⟩
    ⟨0, fun _ _ _ ↦ by simp⟩
  have hmul := hibp.const_mul (β * |s| * √(n : ℝ))⁻¹
  have hfn_eq : (fun u ↦ (β * |s| * √(n : ℝ))⁻¹ * ∫ z : Fin (flGaussDim mDim n) → ℝ,
      liftedCascade (flGaussDim mDim n) l β s (flBasisTable x y) r
        (Function.update (flCascadeM r m) idx u) (flInnerSigma mDim n r p q t)
        (fun q_idx ↦ (0 : ℝ) + cascadeShift (flBasisTable x y)
          (flOuterWeight mDim n r p q t) z q_idx)
      ∂gaussVecCascade (flGaussDim mDim n)) =
      fun u ↦ flPsi x y r p q (Function.update m k₁.succ.castSucc u) β s t := by
    ext u
    simp only [flPsi_def, flCascadeM_update, zero_add, idx]
  rw [hfn_eq] at hmul
  refine hmul.congr_deriv ?_
  have hupd_self : Function.update (flCascadeM r m) idx (m k₁.succ.castSucc) = flCascadeM r m := by
    rw [← hm_val, Function.update_eq_self]
  rw [hupd_self]
  simp [liftedExpect_const β s (flBasisTable x y) hmc, flPsiMDeriv_def, idx]

/-- Unified Gaussian integration-by-parts derivative formula for `flPsi` along differentiable
parameter curves `u ↦ (p_u u, q_u u, m_u u, t_u u)`. -/
theorem hasDerivAt_flPsi_m_master {mDim n l : ℕ} [NeZero l]
    (x : Fin l → Fin n → ℝ) (y : Fin l → Fin mDim → ℝ)
    (r : ℕ) (p q m : Fin (r + 2) → ℝ) (β s t : ℝ)
    (hm0 : m 0 = 1) (hm_last : m (Fin.last (r + 1)) = 0)
    {p_u q_u m_u : ℝ → Fin (r + 2) → ℝ} {m'_u : ℝ → Fin r → ℝ} {t_u : ℝ → ℝ}
    {dG : ℝ → ℝ} {dA dB dC : ℝ → Fin (r + 1) → ℝ}
    {u₀ η m_lo M_m C_bnd wG : ℝ} {wA wB wC : Fin (r + 1) → ℝ}
    (hη : 0 < η) (hm_lo : 0 < m_lo)
    (hp0 : p_u u₀ = p) (hq0 : q_u u₀ = q) (hm_at : m_u u₀ = m) (ht0 : t_u u₀ = t)
    (hm_lo_le : ∀ u ∈ Metric.ball u₀ η, ∀ k₁ : Fin r, m_lo ≤ m_u u k₁.succ.castSucc)
    (hm_le_M : ∀ u ∈ Metric.ball u₀ η, ∀ k₁ : Fin r, m_u u k₁.succ.castSucc ≤ M_m)
    (hm_deriv : ∀ k₁ : Fin r, ∀ u ∈ Metric.ball u₀ η,
      HasDerivAt (fun v ↦ m_u v k₁.succ.castSucc) (m'_u u k₁) u)
    (hm'_bnd : ∃ Cm, ∀ u ∈ Metric.ball u₀ η, ∀ k₁ : Fin r, |m'_u u k₁| ≤ Cm)
    (hdG : ∀ u ∈ Metric.ball u₀ η, HasDerivAt (fun v ↦ √(t_u v)) (dG u) u)
    (hdA : ∀ k u, u ∈ Metric.ball u₀ η →
      HasDerivAt (fun v ↦ √(t_u v) * flStepA r (p_u v) (q_u v) k) (dA u k) u)
    (hdB : ∀ k u, u ∈ Metric.ball u₀ η →
      HasDerivAt (fun v ↦ √(1 - t_u v) * flStepB r (p_u v) k) (dB u k) u)
    (hdC : ∀ k u, u ∈ Metric.ball u₀ η →
      HasDerivAt (fun v ↦ √(1 - t_u v) * flStepC r (q_u v) k) (dC u k) u)
    (hBnd : ∀ u ∈ Metric.ball u₀ η, |dG u| ≤ C_bnd ∧
      ∀ k, |dA u k| ≤ C_bnd ∧ |dB u k| ≤ C_bnd ∧ |dC u k| ≤ C_bnd)
    (hwG : dG u₀ * √t = wG)
    (hwA : ∀ k, dA u₀ k * (√t * flStepA r p q k) = wA k)
    (hwB : ∀ k, dB u₀ k * (√(1 - t) * flStepB r p k) = wB k)
    (hwC : ∀ k, dC u₀ k * (√(1 - t) * flStepC r q k) = wC k) :
    HasDerivAt (fun u ↦ flPsi x y r (p_u u) (q_u u) (m_u u) β s (t_u u))
      ((β * |s| * √(n : ℝ))⁻¹ * (s * β ^ 2 * (
        (wG + ∑ k : Fin (r + 1), (wA k + wB k + wC k)) *
          flGamma01Expect x y r p q m β s t
            (fun q_idx ↦ vecNorm (x q_idx.1) ^ 2 * vecNorm (y q_idx.2) ^ 2) +
        (s - 1) * flGamma02Expect x y r p q m β s t
          (flK02 x y (∑ k : Fin (r + 1), (wA k + wC k)) (wG + ∑ k : Fin (r + 1), wB k)) -
        s * ∑ lvl : Fin (r + 1), (m lvl.castSucc - m lvl.succ) *
          flGammaLevelExpect x y r p q m β s t lvl
            (flK2 x y wG (∑ k : Fin (r + 1), if lvl ≤ k then wA k else 0)
              (∑ k : Fin (r + 1), if lvl ≤ k then wB k else 0)
              (∑ k : Fin (r + 1), if lvl ≤ k then wC k else 0)))) +
        ∑ k₁ : Fin r, m'_u u₀ k₁ * flPsiMDeriv x y r p q m β s t k₁) u₀ := by
  have hm_pos : ∀ i : Fin r, 0 < m i.succ.castSucc := fun i ↦
    hm_lo.trans_le (hm_at ▸ hm_lo_le u₀ (Metric.mem_ball_self hη) i)
  have hmc := flCascadeM_pos hm_pos
  set a' : ℝ → Fin (flGaussDim mDim n) → ℝ := fun u α ↦
    match (flGaussEquiv mDim n).symm α with
    | Sum.inl _ => dG u | Sum.inr (Sum.inl ()) => dA u (Fin.last r)
    | Sum.inr (Sum.inr (Sum.inl _)) => dB u (Fin.last r)
    | Sum.inr (Sum.inr (Sum.inr _)) => dC u (Fin.last r)
  set σ' : ℝ → Fin r → Fin (flGaussDim mDim n) → ℝ := fun u i α ↦
    let k : Fin (r + 1) := ⟨r - 1 - i.val, by omega⟩
    match (flGaussEquiv mDim n).symm α with
    | Sum.inl _ => 0 | Sum.inr (Sum.inl ()) => dA u k
    | Sum.inr (Sum.inr (Sum.inl _)) => dB u k | Sum.inr (Sum.inr (Sum.inr _)) => dC u k
  set m'_c : ℝ → Fin r → ℝ := fun u i ↦ m'_u u ⟨r - 1 - i.val, by omega⟩
  have hC0 : 0 ≤ max C_bnd 0 := le_max_right _ _
  have ha_d : ∀ α, ∀ u ∈ Metric.ball u₀ η,
      HasDerivAt (fun v ↦ flOuterWeight mDim n r (p_u v) (q_u v) (t_u v) α) (a' u α) u := by
    intro α u hu; simp only [flOuterWeight_def, a']
    rcases (flGaussEquiv mDim n).symm α with _ | (_ | (_ | _))
    exacts [hdG u hu, hdA _ u hu, hdB _ u hu, hdC _ u hu]
  have hσ_d : ∀ i α, ∀ u ∈ Metric.ball u₀ η,
      HasDerivAt (fun v ↦ flInnerSigma mDim n r (p_u v) (q_u v) (t_u v) i α) (σ' u i α) u := by
    intro i α u hu; simp only [flInnerSigma_def, σ']
    rcases (flGaussEquiv mDim n).symm α with _ | (_ | (_ | _))
    exacts [hasDerivAt_const u 0, hdA _ u hu, hdB _ u hu, hdC _ u hu]
  have ha'_b : ∃ C, ∀ u ∈ Metric.ball u₀ η, ∀ α, |a' u α| ≤ C :=
    ⟨max C_bnd 0, fun u hu α ↦ by
      dsimp only [a']; rcases (flGaussEquiv mDim n).symm α with _ | (_ | (_ | _))
      · exact (hBnd u hu).1.trans (le_max_left _ _)
      · exact ((hBnd u hu).2 _).1.trans (le_max_left _ _)
      · exact ((hBnd u hu).2 _).2.1.trans (le_max_left _ _)
      · exact ((hBnd u hu).2 _).2.2.trans (le_max_left _ _)⟩
  have hσ'_b : ∃ C, ∀ u ∈ Metric.ball u₀ η, ∀ i α, |σ' u i α| ≤ C :=
    ⟨max C_bnd 0, fun u hu i α ↦ by
      dsimp only [σ']; rcases (flGaussEquiv mDim n).symm α with _ | (_ | (_ | _))
      · rw [abs_zero]; exact hC0
      · exact ((hBnd u hu).2 _).1.trans (le_max_left _ _)
      · exact ((hBnd u hu).2 _).2.1.trans (le_max_left _ _)
      · exact ((hBnd u hu).2 _).2.2.trans (le_max_left _ _)⟩
  obtain ⟨Cm, hCm⟩ := hm'_bnd
  have hm_c_eq : ∀ v (i : Fin r),
      flCascadeM r (m_u v) i = m_u v (⟨r - 1 - i.val, by omega⟩ : Fin r).succ.castSucc := by
    intro v i; rw [flCascadeM_def]; congr 1; exact Fin.ext (by simp; omega)
  have hibp_m := hasDerivAt_integral_liftedCascade_m_ibp β s (flBasisTable x y) hη hm_lo
    (m := fun u ↦ flCascadeM r (m_u u)) (m' := m'_c)
    (a := fun u ↦ flOuterWeight mDim n r (p_u u) (q_u u) (t_u u)) (a' := a')
    (σ := fun u ↦ flInnerSigma mDim n r (p_u u) (q_u u) (t_u u)) (σ' := σ')
    (D := fun _ _ ↦ 0) (D' := fun _ _ ↦ 0)
    (fun u hu i ↦ by rw [hm_c_eq]; exact hm_lo_le u hu _)
    (fun u hu i ↦ by rw [hm_c_eq]; exact hm_le_M u hu _)
    (fun i u hu ↦ by simp_rw [hm_c_eq]; exact hm_deriv _ u hu)
    ha_d hσ_d (fun _ u _ ↦ hasDerivAt_const u 0)
    ⟨Cm, fun u hu i ↦ hCm u hu _⟩ ha'_b hσ'_b ⟨0, fun _ _ _ ↦ by simp⟩
  have hibp_fix := hasDerivAt_integral_liftedCascade_ibp β s (flBasisTable x y) hmc hη
    ha_d hσ_d (fun _ u _ ↦ hasDerivAt_const u (0 : ℝ))
    ha'_b hσ'_b ⟨0, fun _ _ _ ↦ by simp⟩
  have hmas_fix := hasDerivAt_flCascade_master x y r p q m β s t hm0 hm_last hm_pos hη
    hp0 hq0 ht0 hdG hdA hdB hdC hBnd hwG hwA hwB hwC
  have hfn_fix : (fun u ↦ ∫ z : Fin (flGaussDim mDim n) → ℝ,
      liftedCascade (flGaussDim mDim n) l β s (flBasisTable x y) r (flCascadeM r m)
        (flInnerSigma mDim n r (p_u u) (q_u u) (t_u u))
        (fun q_idx ↦ (0 : ℝ) + cascadeShift (flBasisTable x y)
          (flOuterWeight mDim n r (p_u u) (q_u u) (t_u u)) z q_idx)
      ∂gaussVecCascade (flGaussDim mDim n)) =
      fun u ↦ ∫ z : Fin (flGaussDim mDim n) → ℝ,
        liftedCascade (flGaussDim mDim n) l β s (flBasisTable x y) r (flCascadeM r m)
          (flInnerSigma mDim n r (p_u u) (q_u u) (t_u u))
          (fun q_idx ↦ cascadeShift (flBasisTable x y)
            (flOuterWeight mDim n r (p_u u) (q_u u) (t_u u)) z q_idx)
        ∂gaussVecCascade (flGaussDim mDim n) := by
    ext u; exact integral_congr_ae (ae_of_all _ fun _ ↦ by simp only [zero_add])
  rw [hfn_fix] at hibp_fix
  have h_eq_fix := hibp_fix.unique hmas_fix
  have hfn_m : (fun u ↦ (β * |s| * √(n : ℝ))⁻¹ * ∫ z : Fin (flGaussDim mDim n) → ℝ,
      liftedCascade (flGaussDim mDim n) l β s (flBasisTable x y) r (flCascadeM r (m_u u))
        (flInnerSigma mDim n r (p_u u) (q_u u) (t_u u))
        (fun q_idx ↦ (0 : ℝ) + cascadeShift (flBasisTable x y)
          (flOuterWeight mDim n r (p_u u) (q_u u) (t_u u)) z q_idx)
      ∂gaussVecCascade (flGaussDim mDim n)) =
      fun u ↦ flPsi x y r (p_u u) (q_u u) (m_u u) β s (t_u u) := by
    ext u; simp only [flPsi_def, zero_add]
  have hmul := hibp_m.const_mul (β * |s| * √(n : ℝ))⁻¹
  rw [hfn_m] at hmul
  refine hmul.congr_deriv ?_
  simp only [hm_at] at h_eq_fix ⊢
  rw [h_eq_fix, mul_add]
  congr 1
  simp only [hp0, hq0, ht0, zero_add, Finset.mul_sum]
  let e : Fin r ≃ Fin r :=
    { toFun := fun i ↦ ⟨r - 1 - i.val, by omega⟩
      invFun := fun k₁ ↦ ⟨r - 1 - k₁.val, by omega⟩
      left_inv := fun _ ↦ Fin.ext (by simp; omega)
      right_inv := fun _ ↦ Fin.ext (by simp; omega) }
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [e, Equiv.coe_fn_mk, m'_c, flPsiMDeriv_def]
  have hrev : (⟨r - 1 - (⟨r - 1 - i.val, by omega⟩ : Fin r).val, by omega⟩ : Fin r) = i :=
    Fin.ext (by simp; omega)
  rw [hrev]; ring

/-! ### 2. Full Joint `(p, q, m, t)` Chain Rule for `flPsi` -/

private lemma prod_sqrt_channel_data {c g c' g' : ℝ → ℝ} {t₀ η₀ ε_c C_c C_g : ℝ}
    (hη₀ : 0 < η₀) (hε_c : 0 < ε_c) (hCc : 0 ≤ C_c) (hCg : 0 ≤ C_g)
    (hc_lo : ∀ u ∈ Metric.ball t₀ η₀, ε_c ≤ c u)
    (hc_hi : ∀ u ∈ Metric.ball t₀ η₀, c u ≤ 1)
    (hc_d : ∀ u ∈ Metric.ball t₀ η₀, HasDerivAt c (c' u) u)
    (hc'_le : ∀ u ∈ Metric.ball t₀ η₀, |c' u| ≤ C_c)
    (hg_d : ∀ u ∈ Metric.ball t₀ η₀, HasDerivAt g (g' u) u)
    (hg'_le : ∀ u ∈ Metric.ball t₀ η₀, |g' u| ≤ C_g)
    (h_step : 0 < g t₀ ∨ ∀ u ∈ Metric.ball t₀ η₀, g u = 0) :
    ∃ η C : ℝ, 0 < η ∧ η ≤ η₀ ∧ 0 ≤ C ∧
      ∃ d : ℝ → ℝ,
        (∀ u ∈ Metric.ball t₀ η,
          HasDerivAt (fun v ↦ √(c v) * √(g v)) (d u) u ∧ |d u| ≤ C) ∧
        d t₀ * (√(c t₀) * √(g t₀)) = (c' t₀ * g t₀ + c t₀ * g' t₀) / 2 := by
  rcases h_step with hpos | hzero
  · set ε_g : ℝ := g t₀ / 2
    have hε_g : 0 < ε_g := half_pos hpos
    set η : ℝ := min η₀ (ε_g / (C_g + 1))
    have hη : 0 < η := lt_min hη₀ (div_pos hε_g (by positivity))
    have hη_le : η ≤ η₀ := min_le_left _ _
    have hg_ball : ∀ u ∈ Metric.ball t₀ η, ε_g ≤ g u ∧ g u ≤ g t₀ + ε_g := by
      intro u hu
      have hMV := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun s hs ↦ (hg_d s (Metric.ball_subset_ball hη_le hs)).hasDerivWithinAt)
        (fun s hs ↦ by simpa [Real.norm_eq_abs] using hg'_le s (Metric.ball_subset_ball hη_le hs))
        (convex_ball t₀ η) (Metric.mem_ball_self hη) hu
      rw [Real.norm_eq_abs, Real.norm_eq_abs] at hMV
      rw [Metric.mem_ball, Real.dist_eq] at hu
      have hdiff : |g u - g t₀| < ε_g := by
        calc |g u - g t₀| ≤ C_g * |u - t₀| := hMV
          _ ≤ (C_g + 1) * |u - t₀| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
          _ < (C_g + 1) * η := mul_lt_mul_of_pos_left hu (by positivity)
          _ ≤ (C_g + 1) * (ε_g / (C_g + 1)) :=
              mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
          _ = ε_g := mul_div_cancel₀ ε_g (by positivity)
      exact ⟨by linarith [show ε_g = g t₀ / 2 from rfl, neg_lt_of_abs_lt hdiff],
        by linarith [lt_of_abs_lt hdiff]⟩
    set C : ℝ := (C_c / (2 * √ε_c)) * √(g t₀ + ε_g) + C_g / (2 * √ε_g)
    have hC : 0 ≤ C := by positivity
    set d : ℝ → ℝ := fun u ↦
      (c' u / (2 * √(c u))) * √(g u) + √(c u) * (g' u / (2 * √(g u)))
    refine ⟨η, C, hη, hη_le, hC, d, fun u hu ↦ ⟨?_, ?_⟩, ?_⟩
    · have hu₀ : u ∈ Metric.ball t₀ η₀ := Metric.ball_subset_ball hη_le hu
      have hcu : 0 < c u := hε_c.trans_le (hc_lo u hu₀)
      have hgu : 0 < g u := hε_g.trans_le (hg_ball u hu).1
      exact ((hc_d u hu₀).sqrt hcu.ne').fun_mul ((hg_d u hu₀).sqrt hgu.ne')
    · have hu₀ : u ∈ Metric.ball t₀ η₀ := Metric.ball_subset_ball hη_le hu
      have hcu := hc_lo u hu₀
      have hgu := hg_ball u hu
      have hden_c : 0 < 2 * √(c u) := mul_pos two_pos (Real.sqrt_pos.mpr (hε_c.trans_le hcu))
      have hden_g : 0 < 2 * √(g u) := mul_pos two_pos (Real.sqrt_pos.mpr (hε_g.trans_le hgu.1))
      have h1 : |(c' u / (2 * √(c u))) * √(g u)| ≤ (C_c / (2 * √ε_c)) * √(g t₀ + ε_g) := by
        rw [abs_mul, abs_div, abs_of_pos hden_c, abs_of_nonneg (Real.sqrt_nonneg _)]
        refine mul_le_mul ?_ (Real.sqrt_le_sqrt hgu.2) (Real.sqrt_nonneg _) (by positivity)
        exact (div_le_div_of_nonneg_left (abs_nonneg _)
          (mul_pos two_pos (Real.sqrt_pos.mpr hε_c))
          (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hcu) zero_le_two)).trans
          (div_le_div_of_nonneg_right (hc'_le u hu₀) (by positivity))
      have h2 : |√(c u) * (g' u / (2 * √(g u)))| ≤ C_g / (2 * √ε_g) := by
        rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_div, abs_of_pos hden_g]
        have hsc : √(c u) ≤ 1 := by simpa using Real.sqrt_le_sqrt (hc_hi u hu₀)
        refine (mul_le_of_le_one_left (by positivity) hsc).trans ?_
        exact (div_le_div_of_nonneg_left (abs_nonneg _)
          (mul_pos two_pos (Real.sqrt_pos.mpr hε_g))
          (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hgu.1) zero_le_two)).trans
          (div_le_div_of_nonneg_right (hg'_le u hu₀) (by positivity))
      exact (abs_add_le _ _).trans (add_le_add h1 h2)
    · have hct₀ : 0 < c t₀ := hε_c.trans_le (hc_lo t₀ (Metric.mem_ball_self hη₀))
      have hsc_ne : √(c t₀) ≠ 0 := (Real.sqrt_pos.mpr hct₀).ne'
      have hsg_ne : √(g t₀) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      dsimp only [d]
      calc (c' t₀ / (2 * √(c t₀)) * √(g t₀) + √(c t₀) * (g' t₀ / (2 * √(g t₀)))) *
            (√(c t₀) * √(g t₀))
          = (c' t₀ * (√(g t₀) * √(g t₀)) * (√(c t₀) / √(c t₀)) +
              (√(c t₀) * √(c t₀)) * g' t₀ * (√(g t₀) / √(g t₀))) / 2 := by ring
        _ = (c' t₀ * g t₀ + c t₀ * g' t₀) / 2 := by
            rw [Real.mul_self_sqrt hpos.le, Real.mul_self_sqrt hct₀.le,
              div_self hsc_ne, div_self hsg_ne]
            ring
  · have hg0 : g t₀ = 0 := hzero t₀ (Metric.mem_ball_self hη₀)
    have hg'0 : g' t₀ = 0 := by
      have hd0 : HasDerivAt g 0 t₀ := (hasDerivAt_const t₀ (0 : ℝ)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hη₀)) hzero)
      exact (hg_d t₀ (Metric.mem_ball_self hη₀)).unique hd0
    refine ⟨η₀, 0, hη₀, le_rfl, le_rfl, fun _ ↦ 0, fun u hu ↦ ⟨?_, by simp⟩, ?_⟩
    · refine (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Metric.isOpen_ball.mem_nhds hu] with v hv
      simp [hzero v hv]
    · simp [hg0, hg'0]

private lemma sum_sub_telescope_fl {r : ℕ} (f : Fin (r + 2) → ℝ) :
    (∑ k : Fin (r + 1), (f k.castSucc - f k.succ)) = f 0 - f (Fin.last (r + 1)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Fin.sum_univ_castSucc]
    have hprev := ih (fun i ↦ f i.castSucc)
    change (∑ k : Fin (r + 1), (f k.castSucc.castSucc - f k.succ.castSucc)) +
      (f (Fin.last (r + 1)).castSucc - f (Fin.last (r + 1)).succ) = _
    rw [hprev]
    have h0 : (0 : Fin (r + 2)).castSucc = (0 : Fin (r + 3)) := rfl
    have h2 : (Fin.last (r + 1)).succ = Fin.last (r + 2) := Fin.ext (by simp)
    rw [h0, h2]; ring

private lemma sum_if_le_sub_fl {r : ℕ} (f : Fin (r + 2) → ℝ) (hf : f (Fin.last (r + 1)) = 0)
    (lvl : Fin (r + 1)) :
    (∑ k : Fin (r + 1), if lvl ≤ k then f k.castSucc - f k.succ else 0) = f lvl.castSucc := by
  let G : Fin (r + 2) → ℝ := fun j ↦ if lvl.val ≤ j.val then f j else f lvl.castSucc
  have hterm : ∀ k : Fin (r + 1),
      (if lvl ≤ k then f k.castSucc - f k.succ else 0) = G k.castSucc - G k.succ := by
    intro k; dsimp only [G]
    by_cases hle : lvl.val ≤ k.val
    · have hle' : lvl ≤ k := hle
      have h1 : lvl.val ≤ k.castSucc.val := hle
      have h2 : lvl.val ≤ k.succ.val := by simp only [Fin.val_succ]; omega
      simp only [hle', h1, h2, ↓reduceIte]
    · have hle' : ¬ lvl ≤ k := hle
      have h1 : ¬ lvl.val ≤ k.castSucc.val := hle
      simp only [hle', h1, ↓reduceIte]
      by_cases h2 : lvl.val ≤ k.succ.val
      · have heq : k.succ = lvl.castSucc :=
          Fin.ext (by simp only [Fin.val_succ, Fin.val_castSucc] at h2 ⊢; omega)
        simp only [heq, ite_self, sub_self]
      · simp only [h2, ↓reduceIte, sub_self]
  simp_rw [hterm, sum_sub_telescope_fl]
  have hG0 : G 0 = f lvl.castSucc := by
    dsimp only [G]
    by_cases h0 : lvl.val ≤ (0 : Fin (r + 2)).val
    · have h0' : lvl.castSucc = 0 := Fin.ext (by simp at h0 ⊢; omega)
      simp only [h0, ↓reduceIte, h0']
    · simp only [h0, ↓reduceIte]
  have hGlast : G (Fin.last (r + 1)) = 0 := by
    dsimp only [G]
    have hle : lvl.val ≤ (Fin.last (r + 1)).val := Nat.le_of_lt lvl.isLt
    simp only [hle, ↓reduceIte, hf]
  rw [hG0, hGlast, sub_zero]

private lemma flGamma02Expect_zero_fl {mDim n l : ℕ} (x : Fin l → Fin n → ℝ)
    (y : Fin l → Fin mDim → ℝ) (r : ℕ) (p q m : Fin (r + 2) → ℝ) (β s t : ℝ) :
    flGamma02Expect x y r p q m β s t (fun _ _ _ ↦ 0) = 0 := by
  rw [flGamma02Expect_def]
  have hz : ∀ D, liftedExpectSameRow (flGaussDim mDim n) l β s (flBasisTable x y) r
      (flCascadeM r m) (flInnerSigma mDim n r p q t) D (fun _ _ _ ↦ 0) = 0 := fun D ↦ by
    simpa using liftedExpectSameRow_smul β s (flBasisTable x y) (flCascadeM r m)
      (flInnerSigma mDim n r p q t) D (fun _ _ _ ↦ 0) 0
  simp_rw [hz, integral_zero]

private lemma flGammaLevelExpect_smul_fl {mDim n l : ℕ} (x : Fin l → Fin n → ℝ)
    (y : Fin l → Fin mDim → ℝ) (r : ℕ) (p q m : Fin (r + 2) → ℝ) (β s t : ℝ)
    (lvl : Fin (r + 1)) (c : ℝ) (Φ₂ : (Fin l × Fin l) → (Fin l × Fin l) → ℝ) :
    flGammaLevelExpect x y r p q m β s t lvl (fun q₁ q₂ ↦ c * Φ₂ q₁ q₂) =
      c * flGammaLevelExpect x y r p q m β s t lvl Φ₂ := by
  simp_rw [flGammaLevelExpect_def, liftedExpect2_smul_right, integral_const_mul]

private lemma liftedReweight_add_fl {N l r : ℕ} [NeZero l] (β s : ℝ)
    (V : Fin N → Fin l × Fin l → ℝ) {m : Fin (r + 1) → ℝ} (hm : ∀ i, 0 < m i)
    (σ : Fin (r + 1) → Fin N → ℝ) (D : Fin l × Fin l → ℝ)
    {G₁ G₂ : (Fin l × Fin l → ℝ) → ℝ}
    (hG₁ : Continuous G₁) {B₁ : ℝ} (hB₁ : ∀ D', |G₁ D'| ≤ B₁)
    (hG₂ : Continuous G₂) {B₂ : ℝ} (hB₂ : ∀ D', |G₂ D'| ≤ B₂) :
    liftedReweight N l β s V r m σ D (fun D' ↦ G₁ D' + G₂ D') =
      liftedReweight N l β s V r m σ D G₁ + liftedReweight N l β s V r m σ D G₂ := by
  rw [liftedReweight_def, liftedReweight_def, liftedReweight_def]
  have h1 := integrable_exp_liftedCascade_mul_bdd β s V hm σ D
    (continuous_z_shift V (σ 0) D hG₁) fun _ ↦ hB₁ _
  have h2 := integrable_exp_liftedCascade_mul_bdd β s V hm σ D
    (continuous_z_shift V (σ 0) D hG₂) fun _ ↦ hB₂ _
  simp_rw [mul_add]
  rw [integral_add h1 h2, add_div]

private lemma liftedExpect2_add_fl {N l r c : ℕ} [NeZero l] (β s : ℝ)
    (V : Fin N → Fin l × Fin l → ℝ) {m : Fin r → ℝ} (hm : ∀ i, 0 < m i)
    (σ : Fin r → Fin N → ℝ) (D : Fin l × Fin l → ℝ)
    (Φ₂ Ψ₂ : (Fin l × Fin l) → (Fin l × Fin l) → ℝ) :
    liftedExpect2 N l β s V r c m σ D (fun q₁ q₂ ↦ Φ₂ q₁ q₂ + Ψ₂ q₁ q₂) =
      liftedExpect2 N l β s V r c m σ D Φ₂ + liftedExpect2 N l β s V r c m σ D Ψ₂ := by
  induction r generalizing c D with
  | zero =>
    cases c with
    | zero => simp_rw [liftedExpect2_zero, liftedExpectPair_def, liftedExpect_add β s V hm]
    | succ c => simp_rw [liftedExpect2_zero_succ, mul_add, Finset.sum_add_distrib]
  | succ r ih =>
    cases c with
    | zero => simp_rw [liftedExpect2_zero, liftedExpectPair_def, liftedExpect_add β s V hm]
    | succ c =>
      simp_rw [liftedExpect2_succ_succ, ih (fun i ↦ hm i.succ)]
      exact liftedReweight_add_fl β s V hm σ D
        ((continuous_liftedExpect2 β s V (fun i ↦ hm i.succ) Φ₂).comp
          (continuous_const.prodMk continuous_id))
        (fun _ ↦ abs_liftedExpect2_le β s V (fun i ↦ hm i.succ) _ _ Φ₂)
        ((continuous_liftedExpect2 β s V (fun i ↦ hm i.succ) Ψ₂).comp
          (continuous_const.prodMk continuous_id))
        (fun _ ↦ abs_liftedExpect2_le β s V (fun i ↦ hm i.succ) _ _ Ψ₂)

private lemma flGammaLevelExpect_add_fl {mDim n l : ℕ} [NeZero l] (x : Fin l → Fin n → ℝ)
    (y : Fin l → Fin mDim → ℝ) (r : ℕ) (p q m : Fin (r + 2) → ℝ) (β s t : ℝ)
    (lvl : Fin (r + 1)) (hm : ∀ i : Fin r, 0 < m i.succ.castSucc)
    (Φ₂ Ψ₂ : (Fin l × Fin l) → (Fin l × Fin l) → ℝ) :
    flGammaLevelExpect x y r p q m β s t lvl (fun q₁ q₂ ↦ Φ₂ q₁ q₂ + Ψ₂ q₁ q₂) =
      flGammaLevelExpect x y r p q m β s t lvl Φ₂ +
        flGammaLevelExpect x y r p q m β s t lvl Ψ₂ := by
  have hmc := flCascadeM_pos hm
  have hint (Ξ : (Fin l × Fin l) → (Fin l × Fin l) → ℝ) :
      Integrable (fun z : Fin (flGaussDim mDim n) → ℝ ↦
        liftedExpect2 (flGaussDim mDim n) l β s (flBasisTable x y) r (r - lvl.val)
          (flCascadeM r m) (flInnerSigma mDim n r p q t)
          (fun q_idx ↦ cascadeShift (flBasisTable x y) (flOuterWeight mDim n r p q t) z q_idx) Ξ)
        (gaussVecCascade (flGaussDim mDim n)) := by
    refine ((integrable_prodExpAbs 0).const_mul ‖Ξ‖).mono'
      (by
        simpa [zero_add] using (continuous_z_shift (flBasisTable x y)
          (flOuterWeight mDim n r p q t) 0 ((continuous_liftedExpect2 (c := r - lvl.val) β s
            (flBasisTable x y) hmc Ξ).comp
            (continuous_const.prodMk continuous_id))).aestronglyMeasurable)
      (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs, prodExpAbs_eq_exp, zero_mul, Real.exp_zero, mul_one]
    exact abs_liftedExpect2_le β s (flBasisTable x y) hmc _ _ Ξ
  simp_rw [flGammaLevelExpect_def, liftedExpect2_add_fl β s (flBasisTable x y) hmc]
  exact integral_add (hint Φ₂) (hint Ψ₂)

private lemma sign_mul_abs_fl (s : ℝ) : Real.sign s * |s| = s := by
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · rw [Real.sign_of_neg hs, abs_of_neg hs]; ring
  · simp
  · rw [Real.sign_of_pos hs, abs_of_pos hs]; ring

private lemma flPsi_prefactor_t_fl (β s : ℝ) (n : ℕ) :
    (β * |s| * √(n : ℝ))⁻¹ * (s * β ^ 2 * (1 / 2)) =
      Real.sign s * β / (2 * √(n : ℝ)) := by
  by_cases hβ : β = 0
  · subst hβ; simp
  by_cases hs : s = 0
  · subst hs; simp
  by_cases hn : √(n : ℝ) = 0
  · simp [hn]
  rw [show s * β ^ 2 * (1 / 2) = (Real.sign s * |s|) * (β ^ 2 / 2) by
    rw [sign_mul_abs_fl]; ring]
  field_simp [hβ, abs_ne_zero.mpr hs, hn]

private lemma flPsi_prefactor_pq_fl (β s : ℝ) (n : ℕ) :
    (β * |s| * √(n : ℝ))⁻¹ * (s * β ^ 2 * (s / 2)) =
      Real.sign s * s * β / (2 * √(n : ℝ)) := by
  by_cases hβ : β = 0
  · subst hβ; simp
  by_cases hs : s = 0
  · subst hs; simp
  by_cases hn : √(n : ℝ) = 0
  · simp [hn]
  rw [show s * β ^ 2 * (s / 2) = (Real.sign s * |s|) * (s * β ^ 2 / 2) by
    rw [sign_mul_abs_fl]; ring]
  field_simp [hβ, abs_ne_zero.mpr hs, hn]

/-- Full joint `(p, q, m, t)` chain rule for `t ↦ flPsi x y r (p_t t) (q_t t) (m_t t) β s t` at
`t₀ ∈ Ioo 0 1` along boundary-pinned trajectories (`p₀ = q₀ = m₀ = 1`,
`p_{r+1} = q_{r+1} = m_{r+1} = 0`) whose step increments are either strictly positive at `t₀` or
locally zero on `Metric.ball t₀ η₀`. -/
theorem hasDerivAt_flPsi_comp {mDim n l : ℕ} [NeZero l]
    (x : Fin l → Fin n → ℝ) (y : Fin l → Fin mDim → ℝ)
    (r : ℕ) {p_t q_t m_t : ℝ → Fin (r + 2) → ℝ} {p' q' m' : ℝ → Fin r → ℝ}
    (β s : ℝ) {t₀ η₀ m_lo M_m : ℝ}
    (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1) (hη₀ : 0 < η₀) (hm_lo : 0 < m_lo)
    (hp0 : ∀ u ∈ Metric.ball t₀ η₀, p_t u 0 = 1)
    (hq0 : ∀ u ∈ Metric.ball t₀ η₀, q_t u 0 = 1)
    (hm0 : ∀ u ∈ Metric.ball t₀ η₀, m_t u 0 = 1)
    (hp_last : ∀ u ∈ Metric.ball t₀ η₀, p_t u (Fin.last (r + 1)) = 0)
    (hq_last : ∀ u ∈ Metric.ball t₀ η₀, q_t u (Fin.last (r + 1)) = 0)
    (hm_last : ∀ u ∈ Metric.ball t₀ η₀, m_t u (Fin.last (r + 1)) = 0)
    (hm_lo_le : ∀ u ∈ Metric.ball t₀ η₀, ∀ k₁ : Fin r, m_lo ≤ m_t u k₁.succ.castSucc)
    (hm_le_M : ∀ u ∈ Metric.ball t₀ η₀, ∀ k₁ : Fin r, m_t u k₁.succ.castSucc ≤ M_m)
    (hp_d : ∀ k₁ : Fin r, ∀ u ∈ Metric.ball t₀ η₀,
      HasDerivAt (fun v ↦ p_t v k₁.succ.castSucc) (p' u k₁) u)
    (hq_d : ∀ k₁ : Fin r, ∀ u ∈ Metric.ball t₀ η₀,
      HasDerivAt (fun v ↦ q_t v k₁.succ.castSucc) (q' u k₁) u)
    (hm_d : ∀ k₁ : Fin r, ∀ u ∈ Metric.ball t₀ η₀,
      HasDerivAt (fun v ↦ m_t v k₁.succ.castSucc) (m' u k₁) u)
    (hp'_bnd : ∃ C, ∀ u ∈ Metric.ball t₀ η₀, ∀ k₁ : Fin r, |p' u k₁| ≤ C)
    (hq'_bnd : ∃ C, ∀ u ∈ Metric.ball t₀ η₀, ∀ k₁ : Fin r, |q' u k₁| ≤ C)
    (hm'_bnd : ∃ C, ∀ u ∈ Metric.ball t₀ η₀, ∀ k₁ : Fin r, |m' u k₁| ≤ C)
    (hstepA : ∀ k : Fin (r + 1),
      0 < p_t t₀ k.castSucc * q_t t₀ k.castSucc - p_t t₀ k.succ * q_t t₀ k.succ ∨
        ∀ u ∈ Metric.ball t₀ η₀,
          p_t u k.castSucc * q_t u k.castSucc - p_t u k.succ * q_t u k.succ = 0)
    (hstepB : ∀ k : Fin (r + 1),
      0 < p_t t₀ k.castSucc - p_t t₀ k.succ ∨
        ∀ u ∈ Metric.ball t₀ η₀, p_t u k.castSucc - p_t u k.succ = 0)
    (hstepC : ∀ k : Fin (r + 1),
      0 < q_t t₀ k.castSucc - q_t t₀ k.succ ∨
        ∀ u ∈ Metric.ball t₀ η₀, q_t u k.castSucc - q_t u k.succ = 0) :
    HasDerivAt (fun t ↦ flPsi x y r (p_t t) (q_t t) (m_t t) β s t)
      ((Real.sign s * β / (2 * √(n : ℝ))) *
          (∑ k₁ : Fin (r + 1), flPhiLevel x y r (p_t t₀) (q_t t₀) (m_t t₀) β s t₀ k₁) +
        (∑ k₁ : Fin r, p' t₀ k₁ *
          ((Real.sign s * s * β / (2 * √(n : ℝ))) *
            flPhiP x y r (p_t t₀) (q_t t₀) (m_t t₀) β s t₀ k₁)) +
        (∑ k₁ : Fin r, q' t₀ k₁ *
          ((Real.sign s * s * β / (2 * √(n : ℝ))) *
            flPhiQ x y r (p_t t₀) (q_t t₀) (m_t t₀) β s t₀ k₁)) +
        (∑ k₁ : Fin r, m' t₀ k₁ *
          flPsiMDeriv x y r (p_t t₀) (q_t t₀) (m_t t₀) β s t₀ k₁)) t₀ := by
  set η₁ : ℝ := min η₀ (min t₀ (1 - t₀) / 2)
  have hη₁ : 0 < η₁ := lt_min hη₀ (half_pos (lt_min ht₀.1 (sub_pos.mpr ht₀.2)))
  have hsub₁ : Metric.ball t₀ η₁ ⊆ Metric.ball t₀ η₀ := Metric.ball_subset_ball (min_le_left _ _)
  have ht_ball : ∀ u ∈ Metric.ball t₀ η₁,
      t₀ / 2 ≤ u ∧ u ≤ 1 ∧ (1 - t₀) / 2 ≤ 1 - u ∧ 1 - u ≤ 1 := by
    intro u hu
    rw [Metric.mem_ball, Real.dist_eq] at hu
    have hη_t : η₁ ≤ min t₀ (1 - t₀) / 2 := min_le_right _ _
    have h1 : t₀ - u ≤ |u - t₀| := (neg_sub u t₀) ▸ neg_le_abs (u - t₀)
    have h2 : u - t₀ ≤ |u - t₀| := le_abs_self (u - t₀)
    have h3 : min t₀ (1 - t₀) ≤ t₀ := min_le_left _ _
    have h4 : min t₀ (1 - t₀) ≤ 1 - t₀ := min_le_right _ _
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  set p'_full : ℝ → Fin (r + 2) → ℝ := fun u j ↦
    if hj0 : j.val = 0 then 0
    else if hjl : j.val ≤ r then p' u ⟨j.val - 1, by omega⟩
    else 0
  set q'_full : ℝ → Fin (r + 2) → ℝ := fun u j ↦
    if hj0 : j.val = 0 then 0
    else if hjl : j.val ≤ r then q' u ⟨j.val - 1, by omega⟩
    else 0
  have hp_full_d : ∀ j : Fin (r + 2), ∀ u ∈ Metric.ball t₀ η₁,
      HasDerivAt (fun v ↦ p_t v j) (p'_full u j) u := by
    intro j u hu; dsimp only [p'_full]
    by_cases hj0 : j.val = 0
    · have hjeq : j = 0 := Fin.ext hj0; subst hjeq; simp only [Fin.val_zero, ↓reduceDIte]
      exact (hasDerivAt_const u 1).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hu) fun v hv ↦ hp0 v (hsub₁ hv))
    · simp only [hj0, ↓reduceDIte]
      by_cases hjl : j.val ≤ r
      · simp only [hjl, ↓reduceDIte]
        have hjeq : j = (⟨j.val - 1, by omega⟩ : Fin r).succ.castSucc :=
          Fin.ext (by simp; omega)
        exact (hp_d ⟨j.val - 1, by omega⟩ u (hsub₁ hu)).congr_of_eventuallyEq
          (Eventually.of_forall fun v ↦ by rw [← hjeq])
      · simp only [hjl, ↓reduceDIte]
        have hjeq : j = Fin.last (r + 1) := Fin.ext (by simp; omega)
        exact (hasDerivAt_const u 0).congr_of_eventuallyEq
          (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hu)
            fun v hv ↦ by rw [hjeq]; exact hp_last v (hsub₁ hv))
  have hq_full_d : ∀ j : Fin (r + 2), ∀ u ∈ Metric.ball t₀ η₁,
      HasDerivAt (fun v ↦ q_t v j) (q'_full u j) u := by
    intro j u hu; dsimp only [q'_full]
    by_cases hj0 : j.val = 0
    · have hjeq : j = 0 := Fin.ext hj0; subst hjeq; simp only [Fin.val_zero, ↓reduceDIte]
      exact (hasDerivAt_const u 1).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hu) fun v hv ↦ hq0 v (hsub₁ hv))
    · simp only [hj0, ↓reduceDIte]
      by_cases hjl : j.val ≤ r
      · simp only [hjl, ↓reduceDIte]
        have hjeq : j = (⟨j.val - 1, by omega⟩ : Fin r).succ.castSucc :=
          Fin.ext (by simp; omega)
        exact (hq_d ⟨j.val - 1, by omega⟩ u (hsub₁ hu)).congr_of_eventuallyEq
          (Eventually.of_forall fun v ↦ by rw [← hjeq])
      · simp only [hjl, ↓reduceDIte]
        have hjeq : j = Fin.last (r + 1) := Fin.ext (by simp; omega)
        exact (hasDerivAt_const u 0).congr_of_eventuallyEq
          (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hu)
            fun v hv ↦ by rw [hjeq]; exact hq_last v (hsub₁ hv))
  obtain ⟨Cp', hCp'⟩ := hp'_bnd
  obtain ⟨Cq', hCq'⟩ := hq'_bnd
  set Cp : ℝ := max Cp' 0
  set Cq : ℝ := max Cq' 0
  have hCp0 : 0 ≤ Cp := le_max_right _ _
  have hCq0 : 0 ≤ Cq := le_max_right _ _
  have hp'_full_le : ∀ u ∈ Metric.ball t₀ η₁, ∀ j, |p'_full u j| ≤ Cp := by
    intro u hu j; dsimp only [p'_full]; split_ifs
    · rw [abs_zero]; exact hCp0
    · exact (hCp' u (hsub₁ hu) _).trans (le_max_left _ _)
    · rw [abs_zero]; exact hCp0
  have hq'_full_le : ∀ u ∈ Metric.ball t₀ η₁, ∀ j, |q'_full u j| ≤ Cq := by
    intro u hu j; dsimp only [q'_full]; split_ifs
    · rw [abs_zero]; exact hCq0
    · exact (hCq' u (hsub₁ hu) _).trans (le_max_left _ _)
    · rw [abs_zero]; exact hCq0
  set Mp : ℝ := ‖p_t t₀‖ + η₁ * Cp
  set Mq : ℝ := ‖q_t t₀‖ + η₁ * Cq
  have hp_val_le : ∀ u ∈ Metric.ball t₀ η₁, ∀ j, |p_t u j| ≤ Mp := fun u hu j ↦
    (abs_le_of_hasDerivAt_ball_fl hη₁ (hp_full_d j) (fun v hv ↦ hp'_full_le v hv j) u hu).trans
      (add_le_add ((Real.norm_eq_abs _) ▸ norm_le_pi_norm (p_t t₀) j) le_rfl)
  have hq_val_le : ∀ u ∈ Metric.ball t₀ η₁, ∀ j, |q_t u j| ≤ Mq := fun u hu j ↦
    (abs_le_of_hasDerivAt_ball_fl hη₁ (hq_full_d j) (fun v hv ↦ hq'_full_le v hv j) u hu).trans
      (add_le_add ((Real.norm_eq_abs _) ▸ norm_le_pi_norm (q_t t₀) j) le_rfl)
  have hA_data : ∀ k : Fin (r + 1), ∃ ηk Ck : ℝ, 0 < ηk ∧ ηk ≤ η₁ ∧ 0 ≤ Ck ∧
      ∃ dk : ℝ → ℝ, (∀ u ∈ Metric.ball t₀ ηk,
        HasDerivAt (fun v ↦ √v * flStepA r (p_t v) (q_t v) k) (dk u) u ∧ |dk u| ≤ Ck) ∧
      dk t₀ * (√t₀ * flStepA r (p_t t₀) (q_t t₀) k) =
        ((p_t t₀ k.castSucc * q_t t₀ k.castSucc - p_t t₀ k.succ * q_t t₀ k.succ) +
          t₀ * ((p'_full t₀ k.castSucc * q_t t₀ k.castSucc +
              p_t t₀ k.castSucc * q'_full t₀ k.castSucc) -
            (p'_full t₀ k.succ * q_t t₀ k.succ + p_t t₀ k.succ * q'_full t₀ k.succ))) / 2 := by
    intro k
    have hd_pq : ∀ u ∈ Metric.ball t₀ η₁, HasDerivAt
        (fun v ↦ p_t v k.castSucc * q_t v k.castSucc - p_t v k.succ * q_t v k.succ)
        ((p'_full u k.castSucc * q_t u k.castSucc + p_t u k.castSucc * q'_full u k.castSucc) -
          (p'_full u k.succ * q_t u k.succ + p_t u k.succ * q'_full u k.succ)) u :=
      fun u hu ↦ ((hp_full_d k.castSucc u hu).fun_mul (hq_full_d k.castSucc u hu)).sub
        ((hp_full_d k.succ u hu).fun_mul (hq_full_d k.succ u hu))
    obtain ⟨ηk, Ck, hηk, hηk_le, hCk, dk, hdk, hw⟩ := prod_sqrt_channel_data
      (c := id) (c' := fun _ ↦ 1)
      (g := fun v ↦ p_t v k.castSucc * q_t v k.castSucc - p_t v k.succ * q_t v k.succ)
      (hη₀ := hη₁) (hε_c := half_pos ht₀.1) (C_c := 1) (hCc := zero_le_one)
      (C_g := 2 * (Cp * Mq + Mp * Cq)) (hCg := by positivity)
      (fun u hu ↦ (ht_ball u hu).1) (fun u hu ↦ (ht_ball u hu).2.1)
      (fun u _ ↦ hasDerivAt_id u) (fun _ _ ↦ by norm_num) hd_pq
      (fun u hu ↦ by
        have h1 : |p'_full u k.castSucc * q_t u k.castSucc| ≤ Cp * Mq := by
          rw [abs_mul]
          exact mul_le_mul (hp'_full_le u hu _) (hq_val_le u hu _) (abs_nonneg _) hCp0
        have h2 : |p_t u k.castSucc * q'_full u k.castSucc| ≤ Mp * Cq := by
          rw [abs_mul]
          exact mul_le_mul (hp_val_le u hu _) (hq'_full_le u hu _) (abs_nonneg _) (by positivity)
        have h3 : |p'_full u k.succ * q_t u k.succ| ≤ Cp * Mq := by
          rw [abs_mul]
          exact mul_le_mul (hp'_full_le u hu _) (hq_val_le u hu _) (abs_nonneg _) hCp0
        have h4 : |p_t u k.succ * q'_full u k.succ| ≤ Mp * Cq := by
          rw [abs_mul]
          exact mul_le_mul (hp_val_le u hu _) (hq'_full_le u hu _) (abs_nonneg _) (by positivity)
        have h12 := (abs_add_le _ _).trans (add_le_add h1 h2)
        have h34 := (abs_add_le _ _).trans (add_le_add h3 h4)
        exact ((abs_sub _ _).trans (add_le_add h12 h34)).trans_eq (by ring))
      ((hstepA k).imp id fun h0 u hu ↦ h0 u (hsub₁ hu))
    simp_rw [← flStepA_def, id_eq] at hdk hw
    exact ⟨ηk, Ck, hηk, hηk_le, hCk, dk, hdk, by simpa only [one_mul] using hw⟩
  have hB_data : ∀ k : Fin (r + 1), ∃ ηk Ck : ℝ, 0 < ηk ∧ ηk ≤ η₁ ∧ 0 ≤ Ck ∧
      ∃ dk : ℝ → ℝ, (∀ u ∈ Metric.ball t₀ ηk,
        HasDerivAt (fun v ↦ √(1 - v) * flStepB r (p_t v) k) (dk u) u ∧ |dk u| ≤ Ck) ∧
      dk t₀ * (√(1 - t₀) * flStepB r (p_t t₀) k) =
        (-(p_t t₀ k.castSucc - p_t t₀ k.succ) +
          (1 - t₀) * (p'_full t₀ k.castSucc - p'_full t₀ k.succ)) / 2 := by
    intro k
    obtain ⟨ηk, Ck, hηk, hηk_le, hCk, dk, hdk, hw⟩ := prod_sqrt_channel_data
      (c := fun v ↦ 1 - v) (c' := fun _ ↦ -1)
      (g := fun v ↦ p_t v k.castSucc - p_t v k.succ)
      (hη₀ := hη₁) (hε_c := half_pos (sub_pos.mpr ht₀.2)) (C_c := 1) (hCc := zero_le_one)
      (C_g := 2 * Cp) (hCg := by positivity)
      (fun u hu ↦ (ht_ball u hu).2.2.1) (fun u hu ↦ (ht_ball u hu).2.2.2)
      (fun u _ ↦ by simpa [id_eq] using (hasDerivAt_id' u).const_sub 1)
      (fun _ _ ↦ by norm_num)
      (fun u hu ↦ (hp_full_d k.castSucc u hu).sub (hp_full_d k.succ u hu))
      (fun u hu ↦ ((abs_sub _ _).trans
        (add_le_add (hp'_full_le u hu _) (hp'_full_le u hu _))).trans_eq (by ring))
      ((hstepB k).imp id fun h0 u hu ↦ h0 u (hsub₁ hu))
    simp_rw [← flStepB_def] at hdk hw
    exact ⟨ηk, Ck, hηk, hηk_le, hCk, dk, hdk, by simpa only [neg_one_mul] using hw⟩
  have hC_data : ∀ k : Fin (r + 1), ∃ ηk Ck : ℝ, 0 < ηk ∧ ηk ≤ η₁ ∧ 0 ≤ Ck ∧
      ∃ dk : ℝ → ℝ, (∀ u ∈ Metric.ball t₀ ηk,
        HasDerivAt (fun v ↦ √(1 - v) * flStepC r (q_t v) k) (dk u) u ∧ |dk u| ≤ Ck) ∧
      dk t₀ * (√(1 - t₀) * flStepC r (q_t t₀) k) =
        (-(q_t t₀ k.castSucc - q_t t₀ k.succ) +
          (1 - t₀) * (q'_full t₀ k.castSucc - q'_full t₀ k.succ)) / 2 := by
    intro k
    obtain ⟨ηk, Ck, hηk, hηk_le, hCk, dk, hdk, hw⟩ := prod_sqrt_channel_data
      (c := fun v ↦ 1 - v) (c' := fun _ ↦ -1)
      (g := fun v ↦ q_t v k.castSucc - q_t v k.succ)
      (hη₀ := hη₁) (hε_c := half_pos (sub_pos.mpr ht₀.2)) (C_c := 1) (hCc := zero_le_one)
      (C_g := 2 * Cq) (hCg := by positivity)
      (fun u hu ↦ (ht_ball u hu).2.2.1) (fun u hu ↦ (ht_ball u hu).2.2.2)
      (fun u _ ↦ by simpa [id_eq] using (hasDerivAt_id' u).const_sub 1)
      (fun _ _ ↦ by norm_num)
      (fun u hu ↦ (hq_full_d k.castSucc u hu).sub (hq_full_d k.succ u hu))
      (fun u hu ↦ ((abs_sub _ _).trans
        (add_le_add (hq'_full_le u hu _) (hq'_full_le u hu _))).trans_eq (by ring))
      ((hstepC k).imp id fun h0 u hu ↦ h0 u (hsub₁ hu))
    simp_rw [← flStepC_def] at hdk hw
    exact ⟨ηk, Ck, hηk, hηk_le, hCk, dk, hdk, by simpa only [neg_one_mul] using hw⟩
  choose ηA CA hηA _ _ dA hdA hwA using hA_data
  choose ηB CB hηB _ _ dB hdB hwB using hB_data
  choose ηC CC hηC _ _ dC hdC hwC using hC_data
  have hne_r1 : (Finset.univ : Finset (Fin (r + 1))).Nonempty := Finset.univ_nonempty
  set η : ℝ := min η₁ (Finset.univ.inf' hne_r1 fun k ↦ min (ηA k) (min (ηB k) (ηC k)))
  have hη : 0 < η := lt_min hη₁
    ((Finset.lt_inf'_iff hne_r1).mpr fun k _ ↦ lt_min (hηA k) (lt_min (hηB k) (hηC k)))
  have hη_sub₁ : Metric.ball t₀ η ⊆ Metric.ball t₀ η₁ := Metric.ball_subset_ball (min_le_left _ _)
  have hη_sub₀ : Metric.ball t₀ η ⊆ Metric.ball t₀ η₀ := fun _ hu ↦ hsub₁ (hη_sub₁ hu)
  have hη_subA (k : Fin (r + 1)) : Metric.ball t₀ η ⊆ Metric.ball t₀ (ηA k) :=
    Metric.ball_subset_ball ((min_le_right _ _).trans
      ((Finset.inf'_le _ (Finset.mem_univ k)).trans (min_le_left _ _)))
  have hη_subB (k : Fin (r + 1)) : Metric.ball t₀ η ⊆ Metric.ball t₀ (ηB k) :=
    Metric.ball_subset_ball ((min_le_right _ _).trans
      ((Finset.inf'_le _ (Finset.mem_univ k)).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hη_subC (k : Fin (r + 1)) : Metric.ball t₀ η ⊆ Metric.ball t₀ (ηC k) :=
    Metric.ball_subset_ball ((min_le_right _ _).trans
      ((Finset.inf'_le _ (Finset.mem_univ k)).trans ((min_le_right _ _).trans (min_le_right _ _))))
  set C_G : ℝ := 1 / (2 * √(t₀ / 2))
  set C_bnd : ℝ := C_G + ∑ k : Fin (r + 1), (|CA k| + |CB k| + |CC k|)
  have hdG : ∀ u ∈ Metric.ball t₀ η, HasDerivAt (fun v ↦ √v) (1 / (2 * √u)) u := fun u hu ↦
    Real.hasDerivAt_sqrt ((half_pos ht₀.1).trans_le (ht_ball u (hη_sub₁ hu)).1).ne'
  have hBnd : ∀ u ∈ Metric.ball t₀ η, |1 / (2 * √u)| ≤ C_bnd ∧
      ∀ k, |dA k u| ≤ C_bnd ∧ |dB k u| ≤ C_bnd ∧ |dC k u| ≤ C_bnd := by
    intro u hu
    have hu_lo := (ht_ball u (hη_sub₁ hu)).1
    have hsum_nn : 0 ≤ ∑ k : Fin (r + 1), (|CA k| + |CB k| + |CC k|) :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    have hG_le : |1 / (2 * √u)| ≤ C_G := by
      rw [abs_of_nonneg (by positivity)]
      exact div_le_div_of_nonneg_left zero_le_one
        (mul_pos two_pos (Real.sqrt_pos.mpr (half_pos ht₀.1)))
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hu_lo) zero_le_two)
    refine ⟨hG_le.trans (by dsimp only [C_bnd]; linarith), fun k ↦ ?_⟩
    have hk_sum : |CA k| + |CB k| + |CC k| ≤ ∑ j : Fin (r + 1), (|CA j| + |CB j| + |CC j|) :=
      Finset.single_le_sum (f := fun j : Fin (r + 1) ↦ |CA j| + |CB j| + |CC j|)
        (fun _ _ ↦ by positivity) (Finset.mem_univ k)
    have hCG_nn : 0 ≤ C_G := by positivity
    have hAk := ((hdA k u (hη_subA k hu)).2).trans (le_abs_self _)
    have hBk := ((hdB k u (hη_subB k hu)).2).trans (le_abs_self _)
    have hCk := ((hdC k u (hη_subC k hu)).2).trans (le_abs_self _)
    have hCA0 := abs_nonneg (CA k); have hCB0 := abs_nonneg (CB k); have hCC0 := abs_nonneg (CC k)
    exact ⟨by dsimp only [C_bnd]; linarith, by dsimp only [C_bnd]; linarith,
      by dsimp only [C_bnd]; linarith⟩
  obtain ⟨Cm, hCm⟩ := hm'_bnd
  have ht0_mem₀ : t₀ ∈ Metric.ball t₀ η₀ := Metric.mem_ball_self hη₀
  have hwG_val : (1 / (2 * √t₀)) * √t₀ = (1 / 2 : ℝ) := by
    have hne : √t₀ ≠ 0 := (Real.sqrt_pos.mpr ht₀.1).ne'
    field_simp [hne]
  have hmas := hasDerivAt_flPsi_m_master x y r (p_t t₀) (q_t t₀) (m_t t₀) β s t₀
    (hm0 t₀ ht0_mem₀) (hm_last t₀ ht0_mem₀) (wG := 1 / 2) hη hm_lo rfl rfl rfl rfl
    (fun u hu ↦ hm_lo_le u (hη_sub₀ hu)) (fun u hu ↦ hm_le_M u (hη_sub₀ hu))
    (fun k₁ u hu ↦ hm_d k₁ u (hη_sub₀ hu)) ⟨Cm, fun u hu k₁ ↦ hCm u (hη_sub₀ hu) k₁⟩
    hdG (fun k u hu ↦ (hdA k u (hη_subA k hu)).1)
    (fun k u hu ↦ (hdB k u (hη_subB k hu)).1)
    (fun k u hu ↦ (hdC k u (hη_subC k hu)).1) hBnd
    hwG_val hwA hwB hwC
  refine hmas.congr_deriv ?_
  congr 1
  set p₀ := p_t t₀
  set q₀ := q_t t₀
  set m₀ := m_t t₀
  have hm₀_pos : ∀ i : Fin r, 0 < m₀ i.succ.castSucc :=
    fun i ↦ hm_lo.trans_le (hm_lo_le t₀ ht0_mem₀ i)
  have hp₀0 : p₀ 0 = 1 := hp0 t₀ ht0_mem₀
  have hq₀0 : q₀ 0 = 1 := hq0 t₀ ht0_mem₀
  have hp₀l : p₀ (Fin.last (r + 1)) = 0 := hp_last t₀ ht0_mem₀
  have hq₀l : q₀ (Fin.last (r + 1)) = 0 := hq_last t₀ ht0_mem₀
  have hp'0 : p'_full t₀ 0 = 0 := by simp [p'_full]
  have hq'0 : q'_full t₀ 0 = 0 := by simp [q'_full]
  have hp'l : p'_full t₀ (Fin.last (r + 1)) = 0 := by simp [p'_full]
  have hq'l : q'_full t₀ (Fin.last (r + 1)) = 0 := by simp [q'_full]
  set fA : Fin (r + 2) → ℝ := fun j ↦
    (p₀ j * q₀ j + t₀ * (p'_full t₀ j * q₀ j + p₀ j * q'_full t₀ j)) / 2
  set fB : Fin (r + 2) → ℝ := fun j ↦ (-p₀ j + (1 - t₀) * p'_full t₀ j) / 2
  set fC : Fin (r + 2) → ℝ := fun j ↦ (-q₀ j + (1 - t₀) * q'_full t₀ j) / 2
  have hwA_f (k : Fin (r + 1)) :
      ((p₀ k.castSucc * q₀ k.castSucc - p₀ k.succ * q₀ k.succ) +
        t₀ * ((p'_full t₀ k.castSucc * q₀ k.castSucc + p₀ k.castSucc * q'_full t₀ k.castSucc) -
          (p'_full t₀ k.succ * q₀ k.succ + p₀ k.succ * q'_full t₀ k.succ))) / 2 =
      fA k.castSucc - fA k.succ := by dsimp only [fA]; ring
  have hwB_f (k : Fin (r + 1)) :
      (-(p₀ k.castSucc - p₀ k.succ) +
        (1 - t₀) * (p'_full t₀ k.castSucc - p'_full t₀ k.succ)) / 2 =
      fB k.castSucc - fB k.succ := by dsimp only [fB]; ring
  have hwC_f (k : Fin (r + 1)) :
      (-(q₀ k.castSucc - q₀ k.succ) +
        (1 - t₀) * (q'_full t₀ k.castSucc - q'_full t₀ k.succ)) / 2 =
      fC k.castSucc - fC k.succ := by dsimp only [fC]; ring
  have hfA0 : fA 0 = 1 / 2 := by simp [fA, hp₀0, hq₀0, hp'0, hq'0]
  have hfAl : fA (Fin.last (r + 1)) = 0 := by simp [fA, hp₀l, hq₀l, hp'l, hq'l]
  have hfB0 : fB 0 = -(1 / 2) := by simp [fB, hp₀0, hp'0]; ring
  have hfBl : fB (Fin.last (r + 1)) = 0 := by simp [fB, hp₀l, hp'l]
  have hfC0 : fC 0 = -(1 / 2) := by simp [fC, hq₀0, hq'0]; ring
  have hfCl : fC (Fin.last (r + 1)) = 0 := by simp [fC, hq₀l, hq'l]
  simp_rw [hwA_f, hwB_f, hwC_f]
  have hsumA : ∑ k : Fin (r + 1), (fA k.castSucc - fA k.succ) = 1 / 2 := by
    rw [sum_sub_telescope_fl fA, hfA0, hfAl, sub_zero]
  have hsumB : ∑ k : Fin (r + 1), (fB k.castSucc - fB k.succ) = -(1 / 2) := by
    rw [sum_sub_telescope_fl fB, hfB0, hfBl, sub_zero]
  have hsumC : ∑ k : Fin (r + 1), (fC k.castSucc - fC k.succ) = -(1 / 2) := by
    rw [sum_sub_telescope_fl fC, hfC0, hfCl, sub_zero]
  have h01 : (1 / 2 : ℝ) + ∑ k : Fin (r + 1),
      ((fA k.castSucc - fA k.succ) + (fB k.castSucc - fB k.succ) +
        (fC k.castSucc - fC k.succ)) = 0 := by
    simp_rw [Finset.sum_add_distrib, hsumA, hsumB, hsumC]; ring
  have h02 : flGamma02Expect x y r p₀ q₀ m₀ β s t₀
      (flK02 x y (∑ k : Fin (r + 1), ((fA k.castSucc - fA k.succ) + (fC k.castSucc - fC k.succ)))
        (1 / 2 + ∑ k : Fin (r + 1), (fB k.castSucc - fB k.succ))) = 0 := by
    rw [Finset.sum_add_distrib, hsumA, hsumC, hsumB]
    have hk0 : flK02 x y ((1 / 2 : ℝ) + -(1 / 2)) ((1 / 2 : ℝ) + -(1 / 2)) =
        fun _ _ _ ↦ 0 := by ext _ _ _; simp [flK02_def]
    rw [hk0, flGamma02Expect_zero_fl]
  simp_rw [sum_if_le_sub_fl fA hfAl, sum_if_le_sub_fl fB hfBl, sum_if_le_sub_fl fC hfCl]
  rw [h01, zero_mul, zero_add, h02, mul_zero, zero_sub]
  have hlvl_0 :
      -s * ((m₀ (0 : Fin (r + 1)).castSucc - m₀ (0 : Fin (r + 1)).succ) *
        flGammaLevelExpect x y r p₀ q₀ m₀ β s t₀ 0
          (flK2 x y (1 / 2) (fA (0 : Fin (r + 1)).castSucc)
            (fB (0 : Fin (r + 1)).castSucc) (fC (0 : Fin (r + 1)).castSucc))) =
      (1 / 2 : ℝ) * flPhiLevel x y r p₀ q₀ m₀ β s t₀ 0 := by
    have hK2_0 : flK2 x y (1 / 2) (fA 0) (fB 0) (fC 0) =
        fun q₁ q₂ ↦ (1 / 2 : ℝ) *
          ((p₀ (0 : Fin (r + 1)).castSucc * vecNorm (x q₁.1) * vecNorm (x q₂.1) -
              vecDot (x q₂.1) (x q₁.1)) *
            (q₀ (0 : Fin (r + 1)).castSucc * vecNorm (y q₁.2) * vecNorm (y q₂.2) -
              vecDot (y q₂.2) (y q₁.2))) := by
      ext q₁ q₂; rw [hfA0, hfB0, hfC0]
      change _ = (1 / 2 : ℝ) * ((p₀ 0 * _ * _ - _) * (q₀ 0 * _ * _ - _))
      simp only [flK2_def, hp₀0, hq₀0]; ring
    change -s * ((m₀ (0 : Fin (r + 1)).castSucc - m₀ (0 : Fin (r + 1)).succ) *
      flGammaLevelExpect x y r p₀ q₀ m₀ β s t₀ 0 (flK2 x y (1 / 2) (fA 0) (fB 0) (fC 0))) = _
    rw [hK2_0, flGammaLevelExpect_smul_fl, flPhiLevel_def]; ring
  have hlvl_succ (k₁ : Fin r) :
      -s * ((m₀ k₁.succ.castSucc - m₀ k₁.succ.succ) *
        flGammaLevelExpect x y r p₀ q₀ m₀ β s t₀ k₁.succ
          (flK2 x y (1 / 2) (fA k₁.succ.castSucc) (fB k₁.succ.castSucc) (fC k₁.succ.castSucc))) =
      (1 / 2 : ℝ) * flPhiLevel x y r p₀ q₀ m₀ β s t₀ k₁.succ +
        p' t₀ k₁ * ((s / 2) * flPhiP x y r p₀ q₀ m₀ β s t₀ k₁) +
        q' t₀ k₁ * ((s / 2) * flPhiQ x y r p₀ q₀ m₀ β s t₀ k₁) := by
    have hp'_eq : p'_full t₀ k₁.succ.castSucc = p' t₀ k₁ := by
      dsimp only [p'_full]
      have hne0 : k₁.succ.castSucc.val ≠ 0 := by simp
      have hle : k₁.succ.castSucc.val ≤ r := by simp
      simp only [hne0, hle, ↓reduceDIte]
      congr 1
    have hq'_eq : q'_full t₀ k₁.succ.castSucc = q' t₀ k₁ := by
      dsimp only [q'_full]
      have hne0 : k₁.succ.castSucc.val ≠ 0 := by simp
      have hle : k₁.succ.castSucc.val ≤ r := by simp
      simp only [hne0, hle, ↓reduceDIte]
      congr 1
    have hK2_s : flK2 x y (1 / 2) (fA k₁.succ.castSucc)
        (fB k₁.succ.castSucc) (fC k₁.succ.castSucc) =
        fun q₁ q₂ ↦
          ((1 / 2 : ℝ) * ((p₀ k₁.succ.castSucc * vecNorm (x q₁.1) * vecNorm (x q₂.1) -
              vecDot (x q₂.1) (x q₁.1)) *
            (q₀ k₁.succ.castSucc * vecNorm (y q₁.2) * vecNorm (y q₂.2) -
              vecDot (y q₂.2) (y q₁.2))) +
          (p' t₀ k₁ / 2) * ((1 - t₀) * (vecNorm (x q₁.1) * vecNorm (x q₂.1) *
              vecDot (y q₂.2) (y q₁.2)) +
            t₀ * q₀ k₁.succ.castSucc * (vecNorm (x q₁.1) * vecNorm (x q₂.1) *
              vecNorm (y q₁.2) * vecNorm (y q₂.2)))) +
          (q' t₀ k₁ / 2) * ((1 - t₀) * (vecNorm (y q₁.2) * vecNorm (y q₂.2) *
              vecDot (x q₁.1) (x q₂.1)) +
            t₀ * p₀ k₁.succ.castSucc * (vecNorm (x q₁.1) * vecNorm (x q₂.1) *
              vecNorm (y q₁.2) * vecNorm (y q₂.2))) := by
      ext q₁ q₂
      dsimp only [fA, fB, fC]
      rw [hp'_eq, hq'_eq, flK2_def, vecDot_comm (x q₂.1) (x q₁.1)]
      ring
    rw [hK2_s, flGammaLevelExpect_add_fl x y r p₀ q₀ m₀ β s t₀ k₁.succ hm₀_pos,
      flGammaLevelExpect_add_fl x y r p₀ q₀ m₀ β s t₀ k₁.succ hm₀_pos,
      flGammaLevelExpect_smul_fl, flGammaLevelExpect_smul_fl, flGammaLevelExpect_smul_fl,
      flGammaLevelExpect_add_fl x y r p₀ q₀ m₀ β s t₀ k₁.succ hm₀_pos,
      flGammaLevelExpect_smul_fl, flGammaLevelExpect_smul_fl,
      flGammaLevelExpect_add_fl x y r p₀ q₀ m₀ β s t₀ k₁.succ hm₀_pos,
      flGammaLevelExpect_smul_fl, flGammaLevelExpect_smul_fl,
      flPhiLevel_def, flPhiP_def, flPhiQ_def]
    ring
  rw [show -(s * ∑ lvl : Fin (r + 1), (m₀ lvl.castSucc - m₀ lvl.succ) *
      flGammaLevelExpect x y r p₀ q₀ m₀ β s t₀ lvl
        (flK2 x y (1 / 2) (fA lvl.castSucc) (fB lvl.castSucc) (fC lvl.castSucc))) =
      ∑ lvl : Fin (r + 1), (-s * ((m₀ lvl.castSucc - m₀ lvl.succ) *
        flGammaLevelExpect x y r p₀ q₀ m₀ β s t₀ lvl
          (flK2 x y (1 / 2) (fA lvl.castSucc) (fB lvl.castSucc) (fC lvl.castSucc)))) by
    rw [← Finset.mul_sum]; ring,
    Fin.sum_univ_succ, hlvl_0]
  simp_rw [hlvl_succ, Finset.sum_add_distrib]
  rw [show (1 / 2 : ℝ) * flPhiLevel x y r p₀ q₀ m₀ β s t₀ 0 +
      ((∑ x_1 : Fin r, (1 / 2 : ℝ) * flPhiLevel x y r p₀ q₀ m₀ β s t₀ x_1.succ) +
        (∑ x_1 : Fin r, p' t₀ x_1 * (s / 2 * flPhiP x y r p₀ q₀ m₀ β s t₀ x_1)) +
        ∑ x_1 : Fin r, q' t₀ x_1 * (s / 2 * flPhiQ x y r p₀ q₀ m₀ β s t₀ x_1)) =
      (1 / 2 : ℝ) * (flPhiLevel x y r p₀ q₀ m₀ β s t₀ 0 +
        ∑ k₁ : Fin r, flPhiLevel x y r p₀ q₀ m₀ β s t₀ k₁.succ) +
      (s / 2) * (∑ k₁ : Fin r, p' t₀ k₁ * flPhiP x y r p₀ q₀ m₀ β s t₀ k₁) +
      (s / 2) * (∑ k₁ : Fin r, q' t₀ k₁ * flPhiQ x y r p₀ q₀ m₀ β s t₀ k₁) by
    simp_rw [mul_add, Finset.mul_sum]
    have hcommP : (∑ x_1 : Fin r, p' t₀ x_1 * (s / 2 * flPhiP x y r p₀ q₀ m₀ β s t₀ x_1)) =
        ∑ k₁ : Fin r, s / 2 * (p' t₀ k₁ * flPhiP x y r p₀ q₀ m₀ β s t₀ k₁) :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    have hcommQ : (∑ x_1 : Fin r, q' t₀ x_1 * (s / 2 * flPhiQ x y r p₀ q₀ m₀ β s t₀ x_1)) =
        ∑ k₁ : Fin r, s / 2 * (q' t₀ k₁ * flPhiQ x y r p₀ q₀ m₀ β s t₀ k₁) :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hcommP, hcommQ]; ring,
    ← Fin.sum_univ_succ (f := fun lvl : Fin (r + 1) ↦ flPhiLevel x y r p₀ q₀ m₀ β s t₀ lvl)]
  rw [mul_add, mul_add, mul_add, mul_add,
    ← mul_assoc (s * β ^ 2) (1 / 2), ← mul_assoc (β * |s| * √(n : ℝ))⁻¹, flPsi_prefactor_t_fl,
    ← mul_assoc (s * β ^ 2) (s / 2), ← mul_assoc (β * |s| * √(n : ℝ))⁻¹, flPsi_prefactor_pq_fl,
    ← mul_assoc (s * β ^ 2) (s / 2), ← mul_assoc (β * |s| * √(n : ℝ))⁻¹, flPsi_prefactor_pq_fl]
  simp_rw [Finset.mul_sum]
  congr 1
  · congr 1
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · exact Finset.sum_congr rfl fun _ _ ↦ by ring

end Papers.arxiv_2311_18106
