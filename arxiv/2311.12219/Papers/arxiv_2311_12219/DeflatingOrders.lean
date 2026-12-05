/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Papers.arxiv_2311_12219.ScaledPencilDeriv

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Three-Block Deflating Decoupling, Entrywise Order Bounds, and Scaled Basis `\wt X`

Formalizes the three-block deflating subspace decoupling for `(A, D, \Xi, \Xi_c, \rho)`, exact
entrywise `O(z^N)` bounds for `X_1(z)` and `X_2(z)`, and the scaled basis
`\wt X = R(z) \Pi_R G [X_1; I; X_2]` (`jordanWtX`), leading block `\wt G` (`jordanWtG`), and
middle term `\wt X_\rho` (`jordanWtXRho`) for Hongguo Xu's
*Invariant subspace perturbation of a matrix with Jordan blocks*
(`main.tex`, `arXiv:2311.12219`, Section 3).

## Main declarations

* `Papers.arxiv_2311_12219.hatPencilU_mul_fromRows_eq_hatPencilV_mul_fromRows`,
  `Papers.arxiv_2311_12219.exists_analyticAt_jordan_threeBlock_deflating`,
  `Papers.arxiv_2311_12219.isBigO_deflatingX1_entry`,
  `Papers.arxiv_2311_12219.deflatingX2Order`, `Papers.arxiv_2311_12219.deflatingX2Order_def`,
  `Papers.arxiv_2311_12219.deflatingX2Order_zero`,
  `Papers.arxiv_2311_12219.isBigO_deflatingX2_top_entry`,
  `Papers.arxiv_2311_12219.isBigO_deflatingX2_bot_entry`.
* `Papers.arxiv_2311_12219.jordanWtX`, `Papers.arxiv_2311_12219.jordanWtX_def`,
  `Papers.arxiv_2311_12219.jordanWtX_apply`, `Papers.arxiv_2311_12219.jordanWtX_apply_lt`,
  `Papers.arxiv_2311_12219.jordanWtX_apply_eq`,
  `Papers.arxiv_2311_12219.jordanWtX_apply_gt_zero`,
  `Papers.arxiv_2311_12219.jordanWtX_apply_gt_pos`,
  `Papers.arxiv_2311_12219.analyticAt_jordanWtX`, `Papers.arxiv_2311_12219.jordanWtX_zero`,
  `Papers.arxiv_2311_12219.jordanWtG`, `Papers.arxiv_2311_12219.jordanWtG_def`,
  `Papers.arxiv_2311_12219.jordanWtG_apply`, `Papers.arxiv_2311_12219.jordanWtXRho`,
  `Papers.arxiv_2311_12219.jordanWtXRho_def`, `Papers.arxiv_2311_12219.jordanWtXRho_apply`,
  `Papers.arxiv_2311_12219.jordanWtXRho_zero`,
  `Papers.arxiv_2311_12219.analyticAt_jordanWtXRho`,
  `Papers.arxiv_2311_12219.jordanWtX_mul_eq`, `Papers.arxiv_2311_12219.rank_jordanWtX`,
  `Papers.arxiv_2311_12219.jordanWtX_apply_eq_on_rho`,
  `Papers.arxiv_2311_12219.isBigO_jordanWtX_sub_lt`,
  `Papers.arxiv_2311_12219.isBigO_jordanWtX_sub_gt`,
  `Papers.arxiv_2311_12219.exists_analyticAt_jordanWtX_deflating`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2311.12219`, Section 3):
`(\ref{hatt})`–`(\ref{eqt})` (`lines 1172-1240`), order bounds (`lines 1242-1350`), and
`(\ref{finaleq})`–`(\ref{invab0})` (`lines 1351-1403`, `1425-1429`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_12219

open Matrix Filter
open scoped Matrix Matrix.Norms.Elementwise Topology

/-! ### 1. Three-block deflating decoupling and `z = 0` derivatives -/

section ThreeBlockDecoupling

variable {n mc : Type*} [Fintype n] [DecidableEq n] [Fintype mc] [DecidableEq mc]
  {k : ℕ} {s : Fin k → ℕ}

private lemma hatMatrix_mul_fromRows {ρ : Fin k} (A : Matrix (HatIdx s ρ) (HatIdx s ρ) ℂ)
    (X₁ : Matrix (HatIdx1 s ρ) (HatIdx2 s ρ) ℂ) (X₂ : Matrix (HatIdx3 s ρ) (HatIdx2 s ρ) ℂ) :
    A * fromRows X₁ (fromRows (1 : Matrix (HatIdx2 s ρ) (HatIdx2 s ρ) ℂ) X₂) =
      fromRows (hatBlock11 A * X₁ + hatBlock12 A + hatBlock13 A * X₂)
        (fromRows (hatBlock21 A * X₁ + hatBlock22 A + hatBlock23 A * X₂)
          (hatBlock31 A * X₁ + hatBlock32 A + hatBlock33 A * X₂)) := by
  ext (i | i | i) j <;> simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, add_assoc]

/-- Block-wise three-block deflating equations imply the full matrix pencil relation. -/
theorem hatPencilU_mul_fromRows_eq_hatPencilV_mul_fromRows
    (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ) (D : Matrix n n ℂ) (ρ : Fin k)
    (M : ℂ → Matrix (JordanIdx s) (JordanIdx s) ℂ) (z : ℂ)
    {X₁ : Matrix (HatIdx1 s ρ) (HatIdx2 s ρ) ℂ} {X₂ : Matrix (HatIdx3 s ρ) (HatIdx2 s ρ) ℂ}
    {Θhat : Matrix (HatIdx2 s ρ) (HatIdx2 s ρ) ℂ}
    (h2 : Θhat = hatBlock22 (hatPencilV Ξ Ξc D ρ M z) + hatBlock21 (hatPencilV Ξ Ξc D ρ M z) * X₁
      + hatBlock23 (hatPencilV Ξ Ξc D ρ M z) * X₂)
    (h1 : X₁ * Θhat = hatBlock11 (hatPencilV Ξ Ξc D ρ M z) * X₁ +
      hatBlock12 (hatPencilV Ξ Ξc D ρ M z) + hatBlock13 (hatPencilV Ξ Ξc D ρ M z) * X₂)
    (h3 : (hatBlock31 (hatPencilU Ξ Ξc D ρ z) * X₁ + hatBlock32 (hatPencilU Ξ Ξc D ρ z) +
      hatBlock33 (hatPencilU Ξ Ξc D ρ z) * X₂) * Θhat = hatBlock31 (hatPencilV Ξ Ξc D ρ M z) * X₁
      + hatBlock32 (hatPencilV Ξ Ξc D ρ M z) + hatBlock33 (hatPencilV Ξ Ξc D ρ M z) * X₂) :
    hatPencilU Ξ Ξc D ρ z *
        fromRows X₁ (fromRows (1 : Matrix (HatIdx2 s ρ) (HatIdx2 s ρ) ℂ) X₂) * Θhat =
      hatPencilV Ξ Ξc D ρ M z *
        fromRows X₁ (fromRows (1 : Matrix (HatIdx2 s ρ) (HatIdx2 s ρ) ℂ) X₂) := by
  rw [hatMatrix_mul_fromRows, hatMatrix_mul_fromRows, fromRows_mul, fromRows_mul,
    hatBlock11_hatPencilU, hatBlock12_hatPencilU, hatBlock13_hatPencilU, hatBlock21_hatPencilU,
    hatBlock22_hatPencilU, hatBlock23_hatPencilU]
  simp only [Matrix.one_mul, Matrix.zero_mul, add_zero, zero_add]
  rw [h1, h3]; congr 2; rw [h2]; abel

private lemma hasDerivAt_entry_zero {l m : Type*} [Fintype l] [Fintype m]
    {F : ℂ → Matrix l m ℂ} (hF : AnalyticAt ℂ F 0) (i : l) (j : m) :
    HasDerivAt (fun z ↦ F z i j) (deriv F 0 i j) 0 := by
  rw [matrix_deriv_of_hasDerivAt (hasDerivAt_matrix_of_entrywise fun a b ↦
    (analyticAt_iff.mp hF a b).differentiableAt.hasDerivAt)]
  exact (analyticAt_iff.mp hF i j).differentiableAt.hasDerivAt

private lemma deriv_comp_pow_succ_zero {l m : Type*} [Fintype l] [Fintype m]
    {M : ℂ → Matrix l m ℂ} (hM : AnalyticAt ℂ M 0) (r : ℕ) :
    deriv (fun z : ℂ ↦ M (z ^ (r + 1))) 0 = if r = 0 then deriv M 0 else 0 := by
  by_cases hr : r = 0
  · subst hr; simp
  · simp only [hr, ↓reduceIte]
    have hp : HasDerivAt (fun z : ℂ ↦ z ^ (r + 1)) 0 0 := by
      simpa [hr] using (hasDerivAt_id (0 : ℂ)).fun_pow (r + 1)
    have hc := hM.differentiableAt.hasDerivAt.scomp_of_eq (0 : ℂ) hp
      (zero_pow (Nat.succ_ne_zero r)).symm
    rw [zero_smul] at hc; exact matrix_deriv_of_hasDerivAt hc

/-- **Combined Riccati and three-block deflating decoupling** (`(\ref{hatt})`–`(\ref{eqt})`). -/
theorem exists_analyticAt_jordan_threeBlock_deflating {A D : Matrix n n ℂ}
    {Ξ : Matrix n (JordanIdx s) ℂ} {Ξc : Matrix n mc ℂ} {A₂₂ : Matrix mc mc ℂ} {lam₀ : ℂ}
    (ρ : Fin k) (hBij : Function.Bijective (fromCols Ξ Ξc).toLin')
    (hA : A * fromCols Ξ Ξc = fromCols Ξ Ξc * fromBlocks (lam₀ • 1 + jordanNilp s) 0 0 A₂₂)
    (hSpec : lam₀ ∉ spectrum ℂ A₂₂)
    (hW : IsUnit (jordanW Ξ Ξc D ρ)) (hWSucc : IsUnit (jordanWSucc Ξ Ξc D ρ)) :
    ∃ (P : ℂ → Matrix mc (JordanIdx s) ℂ) (X₁ : ℂ → Matrix (HatIdx1 s ρ) (HatIdx2 s ρ) ℂ)
      (X₂ : ℂ → Matrix (HatIdx3 s ρ) (HatIdx2 s ρ) ℂ)
      (Θhat : ℂ → Matrix (HatIdx2 s ρ) (HatIdx2 s ρ) ℂ),
      let M := fun t ↦ jordanD11 Ξ Ξc D + jordanD12 Ξ Ξc D * P t
      let Mz := fun z ↦ M (z ^ (ρ.1 + 1))
      AnalyticAt ℂ P 0 ∧ AnalyticAt ℂ Mz 0 ∧ AnalyticAt ℂ X₁ 0 ∧ AnalyticAt ℂ X₂ 0 ∧
        AnalyticAt ℂ Θhat 0 ∧ P 0 = 0 ∧ Mz 0 = jordanD11 Ξ Ξc D ∧ X₁ 0 = 0 ∧ X₂ 0 = 0 ∧
        Θhat 0 = hatV22 Ξ Ξc D ρ ∧
        deriv Mz 0 = (if ρ.1 = 0 then jordanD12 Ξ Ξc D * deriv P 0 else 0) ∧
        (A₂₂ * deriv P 0 - deriv P 0 * (lam₀ • 1 + jordanNilp s) + jordanD21 Ξ Ξc D = 0) ∧
        (∀ᶠ t in 𝓝 (0 : ℂ), (A₂₂ + t • jordanD22 Ξ Ξc D) * P t -
            P t * (lam₀ • 1 + jordanNilp s + t • jordanD11 Ξ Ξc D) -
            t • (P t * jordanD12 Ξ Ξc D * P t) + t • jordanD21 Ξ Ξc D = 0 ∧
          (A + t • D) * (Ξ + Ξc * P t) = (Ξ + Ξc * P t) * (lam₀ • 1 + jordanNilp s + t • M t) ∧
          Function.Bijective (fromCols (Ξ + Ξc * P t) Ξc).toLin' ∧
          (Ξ + Ξc * P t).rank = Fintype.card (JordanIdx s)) ∧
        (∀ᶠ z in 𝓝 (0 : ℂ), Θhat z = hatBlock22 (hatPencilV Ξ Ξc D ρ Mz z) +
            hatBlock21 (hatPencilV Ξ Ξc D ρ Mz z) * X₁ z +
            hatBlock23 (hatPencilV Ξ Ξc D ρ Mz z) * X₂ z ∧
          X₁ z * Θhat z = hatBlock11 (hatPencilV Ξ Ξc D ρ Mz z) * X₁ z +
            hatBlock12 (hatPencilV Ξ Ξc D ρ Mz z) + hatBlock13 (hatPencilV Ξ Ξc D ρ Mz z) * X₂ z ∧
          (hatBlock31 (hatPencilU Ξ Ξc D ρ z) * X₁ z + hatBlock32 (hatPencilU Ξ Ξc D ρ z) +
            hatBlock33 (hatPencilU Ξ Ξc D ρ z) * X₂ z) * Θhat z =
            hatBlock31 (hatPencilV Ξ Ξc D ρ Mz z) * X₁ z +
            hatBlock32 (hatPencilV Ξ Ξc D ρ Mz z) + hatBlock33 (hatPencilV Ξ Ξc D ρ Mz z) * X₂ z ∧
          hatPencilU Ξ Ξc D ρ z *
              fromRows (X₁ z) (fromRows (1 : Matrix (HatIdx2 s ρ) (HatIdx2 s ρ) ℂ) (X₂ z)) *
              Θhat z = hatPencilV Ξ Ξc D ρ Mz z *
              fromRows (X₁ z) (fromRows (1 : Matrix (HatIdx2 s ρ) (HatIdx2 s ρ) ℂ) (X₂ z))) ∧
        (hatV11 s ρ * deriv X₁ 0 - deriv X₁ 0 * hatV22 Ξ Ξc D ρ + hatEV12 Ξ Ξc D ρ = 0 ∧
        hatV33 Ξ Ξc D ρ * deriv X₂ 0 - hatU33 s ρ * deriv X₂ 0 * hatV22 Ξ Ξc D ρ +
          (hatEV32 Ξ Ξc D (deriv Mz 0) ρ - hatEU32 Ξ Ξc D ρ * hatV22 Ξ Ξc D ρ) = 0 ∧
        deriv Θhat 0 = hatEV22 Ξ Ξc D (deriv Mz 0) ρ +
          hatV21 Ξ Ξc D ρ * deriv X₁ 0 + hatV23 Ξ Ξc D ρ * deriv X₂ 0) := by
  obtain ⟨P, hP_an, hP0, hP_ev, hP_deriv⟩ :=
    exists_analyticAt_jordan_riccati_decoupling (D := D) hBij hA hSpec
  let M := fun t ↦ jordanD11 Ξ Ξc D + jordanD12 Ξ Ξc D * P t; let Mz := fun z ↦ M (z ^ (ρ.1 + 1))
  have hM_an : AnalyticAt ℂ M 0 := analyticAt_const.add (analyticAt_fun_mul analyticAt_const hP_an)
  have hMz_an : AnalyticAt ℂ Mz 0 :=
    hM_an.fun_comp_of_eq (analyticAt_id.pow (ρ.1 + 1)) (zero_pow (Nat.succ_ne_zero _))
  have hMz0 : Mz 0 = jordanD11 Ξ Ξc D := by simp [Mz, M, hP0, zero_pow (Nat.succ_ne_zero _)]
  have hdM : deriv M 0 = jordanD12 Ξ Ξc D * deriv P 0 := by
    refine matrix_deriv_of_hasDerivAt (hasDerivAt_matrix_of_entrywise fun i j ↦ ?_)
    simpa [M, Matrix.mul_apply] using (HasDerivAt.fun_sum (u := Finset.univ) fun r _hr ↦
      (hasDerivAt_entry_zero hP_an r j).const_mul (jordanD12 Ξ Ξc D i r)).const_add
      (jordanD11 Ξ Ξc D i j)
  obtain ⟨_, _, _, _, _, _, hU31, hU32, hU33⟩ :=
    analyticAt_hatBlocks (analyticAt_hatPencilU Ξ Ξc D ρ 0)
  obtain ⟨hV11, hV12, hV13, hV21, hV22, hV23, hV31, hV32, hV33⟩ :=
    analyticAt_hatBlocks (analyticAt_hatPencilV Ξ Ξc D ρ hMz_an)
  let U := hatPencilU Ξ Ξc D ρ; let V := hatPencilV Ξ Ξc D ρ Mz
  obtain ⟨X₁, X₂, Θhat, hX₁_an, hX₂_an, hΘ_an, hX₁0, hX₂0, hΘ0, hev, hd1, hd2, hd3⟩ :=
    exists_analyticAt_threeBlock_deflating_decoupling (hatV11 s ρ) (hatV21 Ξ Ξc D ρ)
      (hatV22 Ξ Ξc D ρ) (hatV23 Ξ Ξc D ρ) (hatU33 s ρ) (hatV33 Ξ Ξc D ρ) (isNilpotent_hatV11 s ρ)
      ((isUnit_hatV22_iff Ξ Ξc D ρ).mpr (isUnit_jordanTheta_of_isUnit_W hW hWSucc))
      (isUnit_hatV33 hWSucc) (isNilpotent_hatV33_inv_mul_hatU33 hWSucc)
      (EU₃₁ := fun z ↦ hatBlock31 (U z)) (EU₃₂ := fun z ↦ hatBlock32 (U z))
      (EU₃₃ := fun z ↦ hatBlock33 (U z) - hatU33 s ρ)
      (EV₁₁ := fun z ↦ hatBlock11 (V z) - hatV11 s ρ) (EV₁₂ := fun z ↦ hatBlock12 (V z))
      (EV₁₃ := fun z ↦ hatBlock13 (V z)) (EV₂₁ := fun z ↦ hatBlock21 (V z) - hatV21 Ξ Ξc D ρ)
      (EV₂₂ := fun z ↦ hatBlock22 (V z) - hatV22 Ξ Ξc D ρ)
      (EV₂₃ := fun z ↦ hatBlock23 (V z) - hatV23 Ξ Ξc D ρ) (EV₃₁ := fun z ↦ hatBlock31 (V z))
      (EV₃₂ := fun z ↦ hatBlock32 (V z)) (EV₃₃ := fun z ↦ hatBlock33 (V z) - hatV33 Ξ Ξc D ρ)
      hU31 hU32 (hU33.sub analyticAt_const) (hV11.sub analyticAt_const) hV12 hV13
      (hV21.sub analyticAt_const) (hV22.sub analyticAt_const) (hV23.sub analyticAt_const)
      hV31 hV32 (hV33.sub analyticAt_const) (hatBlock31_hatPencilU_zero Ξ Ξc D ρ)
      (hatBlock32_hatPencilU_zero Ξ Ξc D ρ) (by simp [U])
      (by simp [V, hatBlock11_hatPencilV_zero]) (hatBlock12_hatPencilV_zero Ξ Ξc D ρ Mz)
      (hatBlock13_hatPencilV_zero Ξ Ξc D ρ Mz) (by simp [V, hatBlock21_hatPencilV_zero hMz0])
      (by simp [V, hatBlock22_hatPencilV_zero hMz0])
      (by simp [V, hatBlock23_hatPencilV_zero hMz0]) (hatBlock31_hatPencilV_zero hMz0 hWSucc)
      (hatBlock32_hatPencilV_zero hMz0 hWSucc) (by simp [V, hatBlock33_hatPencilV_zero hMz0])
  refine ⟨P, X₁, X₂, Θhat, hP_an, hMz_an, hX₁_an, hX₂_an, hΘ_an, hP0, hMz0, hX₁0, hX₂0, hΘ0,
    by simpa [hdM] using deriv_comp_pow_succ_zero hM_an ρ.1, hP_deriv,
    hP_ev.mono fun _t ⟨hR, _, hC, hU, hk⟩ ↦ ⟨hR, hC, hU, hk⟩, ?_, ?_⟩
  · filter_upwards [hev] with z ⟨hΘz, hXz1, hXz2⟩
    simp only [add_sub_cancel] at hΘz hXz1 hXz2
    exact ⟨hΘz, hXz1, hXz2,
      hatPencilU_mul_fromRows_eq_hatPencilV_mul_fromRows Ξ Ξc D ρ Mz z hΘz hXz1 hXz2⟩
  · rw [deriv_hatBlock12_hatPencilV_zero hMz_an hMz0] at hd1
    rw [deriv_hatBlock32_hatPencilV_zero hMz_an hMz0, deriv_hatBlock32_hatPencilU_zero] at hd2
    rw [show deriv (fun z ↦ hatBlock22 (V z) - hatV22 Ξ Ξc D ρ) 0 =
        deriv (fun z ↦ hatBlock22 (V z)) 0 from matrix_deriv_of_hasDerivAt
      (hasDerivAt_matrix_of_entrywise fun i j ↦ (hasDerivAt_entry_zero hV22 i j).sub_const _),
      deriv_hatBlock22_hatPencilV_zero hMz_an hMz0] at hd3
    exact ⟨hd1, hd2, hd3⟩

end ThreeBlockDecoupling

/-! ### 2. Entrywise `O(z^N)` bounds for `X₁(z)` and `X₂(z)` -/

section DeflatingOrderBounds

variable {n mc : Type*} [Fintype n] [DecidableEq n] [Fintype mc] [DecidableEq mc]
  {k : ℕ} {s : Fin k → ℕ}

private lemma isBigO_pow_of_le {a b : ℕ} (hab : a ≤ b) :
    (fun z : ℂ ↦ z ^ b) =O[𝓝 (0 : ℂ)] fun z ↦ z ^ a := by
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with z hz
  simpa using pow_le_pow_of_le_one (norm_nonneg z) (mem_ball_zero_iff.mp hz).le hab

private lemma isBigO_one_of_analyticAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℂ → E} (hf : AnalyticAt ℂ f 0) : f =O[𝓝 (0 : ℂ)] fun _z : ℂ ↦ (1 : ℂ) := by
  obtain ⟨δ, hδ, hbd⟩ := Metric.continuousAt_iff.mp hf.continuousAt 1 one_pos
  refine Asymptotics.IsBigO.of_bound (‖f 0‖ + 1) ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hδ] with z hz
  have hlt : ‖f z - f 0‖ < 1 := by simpa [dist_eq_norm] using hbd hz
  simpa using (show ‖f z‖ ≤ ‖f 0‖ + 1 by linarith [norm_sub_norm_le (f z) (f 0)])

private lemma isBigO_entry_zero {l m : Type*} [Fintype l] [Fintype m]
    {F : ℂ → Matrix l m ℂ} (hF : AnalyticAt ℂ F 0) (hF0 : F 0 = 0) (i : l) (j : m) :
    (fun z ↦ F z i j) =O[𝓝 (0 : ℂ)] fun z ↦ z := by
  simpa [hF0] using (analyticAt_iff.mp hF i j).differentiableAt.hasFDerivAt.isBigO_sub

private lemma isBigO_finset_sum {ι α E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {l : Filter α} {t : Finset ι} {f : ι → α → E} {g : α → F} (hf : ∀ i ∈ t, f i =O[l] g) :
    (fun x ↦ ∑ i ∈ t, f i x) =O[l] g := by
  convert Asymptotics.IsBigO.sum hf using 1; ext x; exact (Finset.sum_apply x t f).symm

private lemma isBigO_mul_entry_zero {l m p : Type*} [Fintype m] [Fintype p]
    (A : ℂ → Matrix l m ℂ) {B : ℂ → Matrix m p ℂ} (hB : AnalyticAt ℂ B 0) (hB0 : B 0 = 0)
    {a : ℕ} (i : l) (c : p) (hA : ∀ x, (fun z ↦ A z i x) =O[𝓝 (0 : ℂ)] fun z ↦ z ^ a) :
    (fun z ↦ (A z * B z) i c) =O[𝓝 (0 : ℂ)] fun z ↦ z ^ a := by
  simp_rw [Matrix.mul_apply]
  refine isBigO_finset_sum fun x _ ↦ ?_
  have hmul : (fun z ↦ A z i x * B z x c) =O[𝓝 (0 : ℂ)] fun z ↦ z ^ (a + 1) := by
    simpa [pow_succ] using (hA x).mul (isBigO_entry_zero hB hB0 x c)
  exact hmul.trans (isBigO_pow_of_le (Nat.le_succ a))

private lemma hatV11_mul_apply {ρ : Fin k} (X₁ : Matrix (HatIdx1 s ρ) (HatIdx2 s ρ) ℂ)
    (p : HatIdx1 s ρ) (q : HatIdx2 s ρ) :
    (hatV11 s ρ * X₁) p q = if h : p.sub.1 < p.blk.1.1 then
      X₁ ⟨p.blk, ⟨p.sub.1 + 1, Nat.succ_lt_succ h⟩, p.rep⟩ q else 0 := by
  rw [Matrix.mul_apply]; split_ifs with h
  · rw [Finset.sum_eq_single ⟨p.blk, ⟨p.sub.1 + 1, Nat.succ_lt_succ h⟩, p.rep⟩]
    · simp [hatV11_apply]
    · intro ⟨⟨jr, _⟩, lr, ur⟩ _ hne; rw [hatV11_apply]; split_ifs with hc
      · exfalso; apply hne; rcases p with ⟨⟨jp, _⟩, lp, up⟩; dsimp only at hc
        obtain ⟨h1, h2, h3⟩ := hc; subst h1
        have hl : lr = ⟨lp.1 + 1, Nat.succ_lt_succ h⟩ := Fin.ext h2.symm
        have hu : ur = up := Fin.ext h3.symm; subst hl hu; rfl
      · exact zero_mul _
    · exact fun hm ↦ absurd (Finset.mem_univ _) hm
  · refine Finset.sum_eq_zero fun r _ ↦ ?_; rw [hatV11_apply]; split_ifs with hc
    · have := congrArg Fin.val hc.1; have := r.sub.isLt; omega
    · exact zero_mul _

/-- Exact entrywise `O(z ^ (ρ.1 - p.blk.1.1))` bound for `X₁(z)` as `z → 0`. -/
theorem isBigO_deflatingX1_entry {Ξ : Matrix n (JordanIdx s) ℂ} {Ξc : Matrix n mc ℂ}
    {D : Matrix n n ℂ} {ρ : Fin k} {Mz : ℂ → Matrix (JordanIdx s) (JordanIdx s) ℂ}
    {X₁ : ℂ → Matrix (HatIdx1 s ρ) (HatIdx2 s ρ) ℂ}
    {X₂ : ℂ → Matrix (HatIdx3 s ρ) (HatIdx2 s ρ) ℂ}
    {Θhat : ℂ → Matrix (HatIdx2 s ρ) (HatIdx2 s ρ) ℂ} (hX₁ : AnalyticAt ℂ X₁ 0)
    (hX₂ : AnalyticAt ℂ X₂ 0) (hΘ : AnalyticAt ℂ Θhat 0) (hX₁0 : X₁ 0 = 0) (hX₂0 : X₂ 0 = 0)
    (hΘ0 : Θhat 0 = hatV22 Ξ Ξc D ρ) (hW : IsUnit (jordanW Ξ Ξc D ρ))
    (hWSucc : IsUnit (jordanWSucc Ξ Ξc D ρ)) (hMz : AnalyticAt ℂ Mz 0)
    (heq : ∀ᶠ z in 𝓝 (0 : ℂ), X₁ z * Θhat z = hatBlock11 (hatPencilV Ξ Ξc D ρ Mz z) * X₁ z +
      hatBlock12 (hatPencilV Ξ Ξc D ρ Mz z) + hatBlock13 (hatPencilV Ξ Ξc D ρ Mz z) * X₂ z)
    (p : HatIdx1 s ρ) (q : HatIdx2 s ρ) :
    (fun z ↦ X₁ z p q) =O[𝓝 (0 : ℂ)] fun z ↦ z ^ (ρ.1 - p.blk.1.1) := by
  let V := hatPencilV Ξ Ξc D ρ Mz
  have hΘ_unit : IsUnit (Θhat 0) :=
    hΘ0 ▸ (isUnit_hatV22_iff Ξ Ξc D ρ).mpr (isUnit_jordanTheta_of_isUnit_W hW hWSucc)
  have hdet_ne : ∀ᶠ z in 𝓝 (0 : ℂ), IsUnit (Θhat z).det :=
    ((analyticAt_fun_det hΘ).continuousAt.eventually_ne (isUnit_iff_ne_zero.mp
      ((isUnit_iff_isUnit_det _).mp hΘ_unit))).mono fun _ hz ↦ isUnit_iff_ne_zero.mpr hz
  have hX₁_eq : ∀ᶠ z in 𝓝 (0 : ℂ), X₁ z = (hatV11 s ρ * X₁ z +
      (hatBlock11 (V z) - hatBlock11 (V 0)) * X₁ z + (hatBlock12 (V z) - hatBlock12 (V 0)) +
      (hatBlock13 (V z) - hatBlock13 (V 0)) * X₂ z) * (Θhat z)⁻¹ := by
    filter_upwards [heq, hdet_ne] with z hz hd
    rw [← show hatBlock11 (V z) * X₁ z + hatBlock12 (V z) + hatBlock13 (V z) * X₂ z =
        hatV11 s ρ * X₁ z + (hatBlock11 (V z) - hatBlock11 (V 0)) * X₁ z +
        (hatBlock12 (V z) - hatBlock12 (V 0)) + (hatBlock13 (V z) - hatBlock13 (V 0)) * X₂ z by
      dsimp only [V]; rw [Matrix.sub_mul, Matrix.sub_mul, hatBlock11_hatPencilV_zero,
        hatBlock12_hatPencilV_zero, hatBlock13_hatPencilV_zero, Matrix.zero_mul, sub_zero,
        sub_zero]; abel, ← hz, Matrix.mul_assoc, mul_nonsing_inv _ hd, Matrix.mul_one]
  have hV_row : ∀ (r : HatIdx1 s ρ) (col : HatIdx s ρ),
      (fun z ↦ V z (.inl r) col - V 0 (.inl r) col) =O[𝓝 0] fun z ↦ z ^ (ρ.1 - r.blk.1.1) :=
    fun r col ↦ (isBigO_hatPencilV_sub_zero_inl Ξ Ξc D ρ hMz r col).trans
      (isBigO_pow_of_le (by have : r.sub.1 ≤ r.blk.1.1 := Nat.lt_succ_iff.mp r.sub.isLt; omega))
  have hstep : ∀ (r : HatIdx1 s ρ) (c : HatIdx2 s ρ),
      (∀ c', (fun z ↦ (hatV11 s ρ * X₁ z) r c') =O[𝓝 0] fun z ↦ z ^ (ρ.1 - r.blk.1.1)) →
      (fun z ↦ X₁ z r c) =O[𝓝 0] fun z ↦ z ^ (ρ.1 - r.blk.1.1) := by
    intro r c hV11_bd
    refine Asymptotics.IsBigO.congr' (isBigO_finset_sum (t := Finset.univ) fun c' _ ↦ ?_)
      (hX₁_eq.mono fun z hz ↦ by dsimp only; rw [hz, Matrix.mul_apply])
      (Eventually.of_forall fun _ ↦ rfl)
    refine (((((hV11_bd c').add (isBigO_mul_entry_zero (fun z ↦ hatBlock11 (V z) -
        hatBlock11 (V 0)) hX₁ hX₁0 r c' fun x ↦ by
          simpa only [Matrix.sub_apply, hatBlock11_apply] using hV_row r (.inl x))).add (by
          simpa only [Matrix.sub_apply, hatBlock12_apply] using hV_row r (.inr (.inl c')))).add
        (isBigO_mul_entry_zero (fun z ↦ hatBlock13 (V z) - hatBlock13 (V 0)) hX₂ hX₂0 r c'
          fun x ↦ by
            simpa only [Matrix.sub_apply, hatBlock13_apply] using hV_row r (.inr (.inr x)))).mul
      (isBigO_one_of_analyticAt (analyticAt_iff.mp
        (Matrix.analyticAt_nonsing_inv hΘ hΘ_unit) c' c))).congr'
      (Eventually.of_forall fun _ ↦ by
        dsimp only; simp only [Matrix.add_apply, Matrix.sub_apply, hatBlock12_apply])
      (Eventually.of_forall fun _ ↦ by simp)
  suffices ∀ (d : ℕ) (r : HatIdx1 s ρ) (c : HatIdx2 s ρ), r.blk.1.1 - r.sub.1 ≤ d →
      (fun z ↦ X₁ z r c) =O[𝓝 0] fun z ↦ z ^ (ρ.1 - r.blk.1.1) from
    this (p.blk.1.1 - p.sub.1) p q le_rfl
  intro d; induction d with
  | zero => intro r c hdr; refine hstep r c fun _ ↦ ?_; simp only [hatV11_mul_apply,
      show ¬ r.sub.1 < r.blk.1.1 by omega, ↓reduceDIte]; exact Asymptotics.isBigO_zero _ _
  | succ d ih =>
    intro r c hdr; refine hstep r c fun c' ↦ ?_; simp_rw [hatV11_mul_apply]; split_ifs with hlt
    · exact ih ⟨r.blk, ⟨r.sub.1 + 1, Nat.succ_lt_succ hlt⟩, r.rep⟩ c' (by dsimp; omega)
    · exact Asymptotics.isBigO_zero _ _

/-- Exact order exponent `min (min (l + 1) (i.1 - ρ.1)) (min (i.1 - l) (ρ.1 + 1))`. -/
def deflatingX2Order {k : ℕ} (ρ i : Fin k) (l : ℕ) : ℕ :=
  min (min (l + 1) (i.1 - ρ.1)) (min (i.1 - l) (ρ.1 + 1))

/-- Definitional unfolding of `deflatingX2Order`. -/
theorem deflatingX2Order_def {k : ℕ} (ρ i : Fin k) (l : ℕ) :
    deflatingX2Order ρ i l = min (min (l + 1) (i.1 - ρ.1)) (min (i.1 - l) (ρ.1 + 1)) := by rfl

/-- At `l = 0` with `ρ < i`, `deflatingX2Order ρ i 0 = 1`. -/
theorem deflatingX2Order_zero {k : ℕ} {ρ i : Fin k} (h : ρ < i) : deflatingX2Order ρ i 0 = 1 := by
  rw [deflatingX2Order_def]; have : ρ.1 < i.1 := h; omega

/-- Every top block-3 entry `X₂ z (.inl p) q` is `O(z)` as `z → 0` (`line 1342`). -/
theorem isBigO_deflatingX2_top_entry {ρ : Fin k} {X₂ : ℂ → Matrix (HatIdx3 s ρ) (HatIdx2 s ρ) ℂ}
    (hX₂ : AnalyticAt ℂ X₂ 0) (hX₂0 : X₂ 0 = 0) (p : TailSuccTopIdx s ρ) (q : HatIdx2 s ρ) :
    (fun z ↦ X₂ z (.inl p) q) =O[𝓝 (0 : ℂ)] fun z ↦ z := isBigO_entry_zero hX₂ hX₂0 (.inl p) q

private lemma deflatingX2Order_mono {k : ℕ} {ρ i j : Fin k} {l m : ℕ}
    (hi : ρ.1 < i.1) (hij : i.1 = j.1) (hl : l = m + 1) :
    deflatingX2Order ρ i l - 1 ≤ deflatingX2Order ρ j m ∧
      (i.1 - ρ.1 ≤ l → deflatingX2Order ρ i l ≤ deflatingX2Order ρ j m) := by
  rw [deflatingX2Order_def, deflatingX2Order_def]; constructor <;> omega

private lemma hatV33_mul_inr_apply {Ξ : Matrix n (JordanIdx s) ℂ} {Ξc : Matrix n mc ℂ}
    {D : Matrix n n ℂ} {ρ : Fin k} (X₂ : Matrix (HatIdx3 s ρ) (HatIdx2 s ρ) ℂ)
    (p : HatIdx3Bot s ρ) (q : HatIdx2 s ρ) :
    (hatV33 Ξ Ξc D ρ * X₂) (.inr p) q = X₂ (.inr p) q := by
  rw [hatV33_def, Matrix.mul_apply, Fintype.sum_sum_type,
    Finset.sum_eq_zero (fun _ _ ↦ by simp), zero_add, Finset.sum_eq_single p]
  · simp
  · exact fun x _ hxp ↦ by simp [hxp.symm]
  · exact fun hm ↦ absurd (Finset.mem_univ _) hm

/-- Exact entrywise `O(z ^ deflatingX2Order ρ p.blk.1 p.sub.1)` bound for bottom block-3 rows. -/
theorem isBigO_deflatingX2_bot_entry {Ξ : Matrix n (JordanIdx s) ℂ} {Ξc : Matrix n mc ℂ}
    {D : Matrix n n ℂ} {ρ : Fin k} {Mz : ℂ → Matrix (JordanIdx s) (JordanIdx s) ℂ}
    {X₁ : ℂ → Matrix (HatIdx1 s ρ) (HatIdx2 s ρ) ℂ}
    {X₂ : ℂ → Matrix (HatIdx3 s ρ) (HatIdx2 s ρ) ℂ}
    {Θhat : ℂ → Matrix (HatIdx2 s ρ) (HatIdx2 s ρ) ℂ} (hX₁ : AnalyticAt ℂ X₁ 0)
    (hX₂ : AnalyticAt ℂ X₂ 0) (hΘ : AnalyticAt ℂ Θhat 0) (hX₁0 : X₁ 0 = 0) (hX₂0 : X₂ 0 = 0)
    (hWSucc : IsUnit (jordanWSucc Ξ Ξc D ρ)) (hMz : AnalyticAt ℂ Mz 0)
    (hMz0 : Mz 0 = jordanD11 Ξ Ξc D)
    (heq : ∀ᶠ z in 𝓝 (0 : ℂ), (hatBlock31 (hatPencilU Ξ Ξc D ρ z) * X₁ z +
        hatBlock32 (hatPencilU Ξ Ξc D ρ z) + hatBlock33 (hatPencilU Ξ Ξc D ρ z) * X₂ z) * Θhat z =
      hatBlock31 (hatPencilV Ξ Ξc D ρ Mz z) * X₁ z + hatBlock32 (hatPencilV Ξ Ξc D ρ Mz z) +
      hatBlock33 (hatPencilV Ξ Ξc D ρ Mz z) * X₂ z) (p : HatIdx3Bot s ρ) (q : HatIdx2 s ρ) :
    (fun z ↦ X₂ z (.inr p) q) =O[𝓝 (0 : ℂ)] fun z ↦ z ^ deflatingX2Order ρ p.blk.1 p.sub.1 := by
  let V := hatPencilV Ξ Ξc D ρ Mz
  refine Nat.strongRecOn (motive := fun l ↦ ∀ (r : HatIdx3Bot s ρ) (c : HatIdx2 s ρ),
    r.sub.1 = l → (fun z ↦ X₂ z (.inr r) c) =O[𝓝 (0 : ℂ)]
      fun z ↦ z ^ deflatingX2Order ρ r.blk.1 r.sub.1) p.sub.1 ?_ p q rfl
  intro l ih r c hrl; rcases r with ⟨⟨ir, hir⟩, ⟨lr, hlr⟩, ur⟩; dsimp only at hrl hlr; subst hrl
  let p₀ : HatIdx3Bot s ρ := ⟨⟨ir, hir⟩, ⟨lr, hlr⟩, ur⟩
  have h1le : 1 ≤ deflatingX2Order ρ ir lr := by
    rw [deflatingX2Order_def]; have : ρ.1 < ir.1 := hir; omega
  have hV_row : ∀ col : HatIdx s ρ, (fun z ↦ V z (.inr (.inr (.inr p₀))) col -
      V 0 (.inr (.inr (.inr p₀))) col) =O[𝓝 0] fun z ↦ z ^ deflatingX2Order ρ ir lr := fun col ↦
    (isBigO_hatPencilV_sub_zero_inr_bot Ξ Ξc D ρ hMz p₀ col).trans (isBigO_pow_of_le (by
      dsimp only [p₀]; rw [deflatingX2Order_def, expScaleL_def]; simp only [Fin.val_castSucc]
      have : ρ.1 < ir.1 := hir; split_ifs <;> omega))
  have hterm1 : (fun z ↦ ∑ c' : HatIdx2 s ρ, ((z • (hatEU31 Ξ Ξc D ρ * X₁ z +
      hatEU32 Ξ Ξc D ρ)) (.inr p₀) c' + (hatU33 s ρ * X₂ z + z • (hatEU33 s ρ * X₂ z))
      (.inr p₀) c') * Θhat z c' c) =O[𝓝 0] fun z ↦ z ^ deflatingX2Order ρ ir lr := by
    refine isBigO_finset_sum (t := Finset.univ) fun c' _ ↦ ?_
    have hlhs : (fun z ↦ (z • (hatEU31 Ξ Ξc D ρ * X₁ z + hatEU32 Ξ Ξc D ρ)) (.inr p₀) c' +
          (hatU33 s ρ * X₂ z + z • (hatEU33 s ρ * X₂ z)) (.inr p₀) c') =O[𝓝 0]
        fun z ↦ z ^ deflatingX2Order ρ ir lr := by
      refine Asymptotics.IsBigO.add ?_ ?_
      · by_cases hl0 : lr = 0
        · subst hl0; rw [deflatingX2Order_zero hir]
          simpa only [Matrix.smul_apply, Matrix.add_apply, Matrix.mul_apply, smul_eq_mul,
            pow_one, mul_one] using
            (Asymptotics.isBigO_refl (fun z : ℂ ↦ z) (𝓝 0)).mul
              ((isBigO_finset_sum (t := Finset.univ) fun x _ ↦
                (isBigO_one_of_analyticAt (analyticAt_iff.mp hX₁ x c')).const_mul_left _).add
                  (isBigO_one_of_analyticAt analyticAt_const))
        · simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.mul_apply, hatEU31_apply,
            hatEU32_apply, p₀, hl0, false_and, ↓reduceIte, zero_mul, Finset.sum_const_zero,
            add_zero, smul_zero]; exact Asymptotics.isBigO_zero _ _
      · simp_rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
          Fintype.sum_sum_type]
        refine Asymptotics.IsBigO.add (Asymptotics.IsBigO.add (by
          simp only [hatU33_apply, p₀, zero_mul, Finset.sum_const_zero]
          exact Asymptotics.isBigO_zero _ _)
          (isBigO_finset_sum (t := Finset.univ) fun ⟨⟨jm, hjm⟩, m, um⟩ _ ↦ ?_)) ?_
        · simp only [hatU33_apply, p₀]; split_ifs with hcond
          · have hle := (deflatingX2Order_mono hir
              (congrArg Fin.val hcond.1) hcond.2.2.1).2 hcond.2.1
            simpa only [one_mul] using
              (ih m.1 (by omega) ⟨⟨jm, hjm⟩, m, um⟩ c' rfl).trans (isBigO_pow_of_le hle)
          · simp only [zero_mul]; exact Asymptotics.isBigO_zero _ _
        · have hs_top : (fun z ↦ ∑ x : TailSuccTopIdx s ρ,
              hatEU33 s ρ (.inr p₀) (.inl x) * X₂ z (.inl x) c') =O[𝓝 0]
              fun z ↦ z ^ (deflatingX2Order ρ ir lr - 1) :=
            isBigO_finset_sum (t := Finset.univ) fun x _ ↦ by
              simp only [hatEU33_apply, p₀]; split_ifs with hcond
              · rw [show deflatingX2Order ρ ir lr = 1 from hcond.2.1 ▸ deflatingX2Order_zero hir]
                simpa only [one_mul, Nat.sub_self, pow_zero] using
                  ((isBigO_deflatingX2_top_entry hX₂ hX₂0 x c').congr_right
                    fun z ↦ (pow_one z).symm).trans (isBigO_pow_of_le (Nat.zero_le 1))
              · simp only [zero_mul]; exact Asymptotics.isBigO_zero _ _
          have hs_bot : (fun z ↦ ∑ x : HatIdx3Bot s ρ,
              hatEU33 s ρ (.inr p₀) (.inr x) * X₂ z (.inr x) c') =O[𝓝 0]
              fun z ↦ z ^ (deflatingX2Order ρ ir lr - 1) :=
            isBigO_finset_sum (t := Finset.univ) fun ⟨⟨jm, hjm⟩, m, um⟩ _ ↦ by
              simp only [hatEU33_apply, p₀]; split_ifs with hcond
              · have hle := (deflatingX2Order_mono hir (congrArg Fin.val hcond.1) hcond.2.2.1).1
                simpa only [one_mul] using
                  (ih m.1 (by omega) ⟨⟨jm, hjm⟩, m, um⟩ c' rfl).trans (isBigO_pow_of_le hle)
              · simp only [zero_mul]; exact Asymptotics.isBigO_zero _ _
          exact ((Asymptotics.isBigO_refl (fun z : ℂ ↦ z) (𝓝 0)).mul (hs_top.add hs_bot)).congr'
            (Eventually.of_forall fun _ ↦ rfl)
            (Eventually.of_forall fun z ↦ by dsimp only; rw [← pow_succ', Nat.sub_add_cancel h1le])
    simpa using hlhs.mul (isBigO_one_of_analyticAt (analyticAt_iff.mp hΘ c' c))
  have hterm2 : (fun z ↦ ((hatBlock31 (V z) - hatBlock31 (V 0)) * X₁ z) (.inr p₀) c) =O[𝓝 0]
      fun z ↦ z ^ deflatingX2Order ρ ir lr :=
    isBigO_mul_entry_zero (fun z ↦ hatBlock31 (V z) - hatBlock31 (V 0)) hX₁ hX₁0
      (.inr p₀) c fun x ↦ by simpa only [Matrix.sub_apply, hatBlock31_apply] using hV_row (.inl x)
  have hterm3 : (fun z ↦ (hatBlock32 (V z) - hatBlock32 (V 0)) (.inr p₀) c) =O[𝓝 0]
      fun z ↦ z ^ deflatingX2Order ρ ir lr := by
    simpa only [Matrix.sub_apply, hatBlock32_apply] using hV_row (.inr (.inl c))
  have hterm4 : (fun z ↦ ((hatBlock33 (V z) - hatBlock33 (V 0)) * X₂ z) (.inr p₀) c) =O[𝓝 0]
      fun z ↦ z ^ deflatingX2Order ρ ir lr :=
    isBigO_mul_entry_zero (fun z ↦ hatBlock33 (V z) - hatBlock33 (V 0)) hX₂ hX₂0
      (.inr p₀) c fun x ↦ by
        simpa only [Matrix.sub_apply, hatBlock33_apply] using hV_row (.inr (.inr x))
  refine Asymptotics.IsBigO.congr' (((hterm1.sub hterm2).sub hterm3).sub hterm4) ?_
    (Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [heq] with z hz
  have hmat : hatV33 Ξ Ξc D ρ * X₂ z = (z • (hatEU31 Ξ Ξc D ρ * X₁ z + hatEU32 Ξ Ξc D ρ) +
        (hatU33 s ρ * X₂ z + z • (hatEU33 s ρ * X₂ z))) * Θhat z -
      (hatBlock31 (V z) - hatBlock31 (V 0)) * X₁ z - (hatBlock32 (V z) - hatBlock32 (V 0)) -
      (hatBlock33 (V z) - hatBlock33 (V 0)) * X₂ z := by
    dsimp only [V]; rw [hatBlock31_hatPencilV_zero hMz0 hWSucc,
      hatBlock32_hatPencilV_zero hMz0 hWSucc, hatBlock33_hatPencilV_zero hMz0, sub_zero,
      sub_zero, Matrix.sub_mul]
    have hz' := hz; rw [hatBlock31_hatPencilU, hatBlock32_hatPencilU, hatBlock33_hatPencilU,
      Matrix.smul_mul z (hatEU31 Ξ Ξc D ρ), Matrix.add_mul (hatU33 s ρ),
      Matrix.smul_mul z (hatEU33 s ρ), ← smul_add] at hz'
    rw [hz']; abel
  have he := congrFun (congrFun hmat (.inr p₀)) c
  rw [hatV33_mul_inr_apply, Matrix.sub_apply, Matrix.sub_apply, Matrix.sub_apply,
    Matrix.mul_apply] at he
  simpa only [Matrix.add_apply] using he.symm

end DeflatingOrderBounds

/-! ### 3. Scaled basis `\wt X`, leading term `\wt G`, middle term `\wt X_\rho`, and orders -/

section ScaledBasis

variable {n mc : Type*} [Fintype n] [DecidableEq n] [Fintype mc] [DecidableEq mc]
  {k : ℕ} {s : Fin k → ℕ} (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ)
  (D : Matrix n n ℂ)

/-- Scaled invariant basis factor `\wt X = R(z) \Pi_R G [X_1; I; X_2]` (`line 1364`). -/
noncomputable def jordanWtX (ρ : Fin k) (X₁ : Matrix (HatIdx1 s ρ) (HatIdx2 s ρ) ℂ)
    (X₂ : Matrix (HatIdx3 s ρ) (HatIdx2 s ρ) ℂ) (z : ℂ) : Matrix (JordanIdx s) (HatIdx2 s ρ) ℂ :=
  jordanScaleR s ρ z * (hatG Ξ Ξc D ρ *
    fromRows X₁ (fromRows (1 : Matrix (HatIdx2 s ρ) (HatIdx2 s ρ) ℂ) X₂)).submatrix
      (hatPermR s ρ).symm id

/-- Definitional unfolding of `jordanWtX`. -/
theorem jordanWtX_def (ρ : Fin k) (X₁ : Matrix (HatIdx1 s ρ) (HatIdx2 s ρ) ℂ)
    (X₂ : Matrix (HatIdx3 s ρ) (HatIdx2 s ρ) ℂ) (z : ℂ) :
    jordanWtX Ξ Ξc D ρ X₁ X₂ z = jordanScaleR s ρ z * (hatG Ξ Ξc D ρ *
      fromRows X₁ (fromRows (1 : Matrix (HatIdx2 s ρ) (HatIdx2 s ρ) ℂ) X₂)).submatrix
        (hatPermR s ρ).symm id := by rfl

/-- Entrywise formula for `jordanWtX`. -/
@[simp, grind =]
theorem jordanWtX_apply (ρ : Fin k) (X₁ : Matrix (HatIdx1 s ρ) (HatIdx2 s ρ) ℂ)
    (X₂ : Matrix (HatIdx3 s ρ) (HatIdx2 s ρ) ℂ) (z : ℂ) (p : JordanIdx s) (q : HatIdx2 s ρ) :
    jordanWtX Ξ Ξc D ρ X₁ X₂ z p q = z ^ expScaleR ρ p.1 p.2.1 *
      (hatG Ξ Ξc D ρ * fromRows X₁ (fromRows (1 : Matrix (HatIdx2 s ρ) (HatIdx2 s ρ) ℂ) X₂))
        ((hatPermR s ρ).symm p) q := by
  rw [jordanWtX_def, jordanScaleR_def, Matrix.diagonal_mul]; rfl

private lemma hatG_mul_diag_row {ρ : Fin k} (W : Matrix (HatIdx s ρ) (HatIdx2 s ρ) ℂ)
    {p : HatIdx s ρ} (hp : ∀ p', p ≠ .inr (.inr (.inl p'))) (q : HatIdx2 s ρ) :
    (hatG Ξ Ξc D ρ * W) p q = W p q := by
  rw [Matrix.mul_apply, Finset.sum_eq_single p]
  · simp [hatG_apply]
  · intro x _hx hne; rcases p with p | p | p | p
    exacts [by simp [hatG_apply, hne.symm], by simp [hatG_apply, hne.symm],
      absurd rfl (hp p), by simp [hatG_apply, hne.symm]]
  · exact fun hm ↦ absurd (Finset.mem_univ _) hm

private lemma hatG_mul_fromRows_inr_inr_inl (ρ : Fin k)
    (X₁ : Matrix (HatIdx1 s ρ) (HatIdx2 s ρ) ℂ) (X₂ : Matrix (HatIdx3 s ρ) (HatIdx2 s ρ) ℂ)
    (p : TailSuccTopIdx s ρ) (q : HatIdx2 s ρ) :
    (hatG Ξ Ξc D ρ * fromRows X₁ (fromRows (1 : Matrix (HatIdx2 s ρ) (HatIdx2 s ρ) ℂ) X₂))
        (.inr (.inr (.inl p))) q = (∑ i : { i : Fin k // i < ρ }, ∑ v : Fin (s i.1),
        jordanG Ξ Ξc D ρ i.1 p v * X₁ ⟨i, 0, v⟩ q) +
      (if q.sub.1 = 0 then jordanGBlock Ξ Ξc D ρ p.1 ρ p.2 q.rep else 0) + X₂ (.inl p) q := by
  let W := fromRows X₁ (fromRows (1 : Matrix (HatIdx2 s ρ) (HatIdx2 s ρ) ℂ) X₂)
  have hs1 : ∑ x : HatIdx1 s ρ, hatG Ξ Ξc D ρ (.inr (.inr (.inl p))) (.inl x) * W (.inl x) q =
      ∑ i : { i : Fin k // i < ρ }, ∑ v : Fin (s i.1),
        jordanG Ξ Ξc D ρ i.1 p v * X₁ ⟨i, 0, v⟩ q := by
    refine (Fintype.sum_equiv (hatIdx1Equiv s ρ) _ (fun x ↦
      hatG Ξ Ξc D ρ (.inr (.inr (.inl p))) (.inl ⟨x.1, x.2.1, x.2.2⟩) *
        W (.inl ⟨x.1, x.2.1, x.2.2⟩) q) (fun _ ↦ rfl)).trans ?_
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fintype.sum_prod_type, Finset.sum_eq_single (0 : Fin (i.1.1 + 1))]
    · simp [W, hatG_apply]
    · exact fun l _ hl0 ↦ Finset.sum_eq_zero fun v _ ↦ by
        simp [hatG_apply, Fin.val_eq_zero_iff.not.mpr hl0]
    · exact fun hm ↦ absurd (Finset.mem_univ _) hm
  have hs2 : ∑ x : HatIdx2 s ρ,
      hatG Ξ Ξc D ρ (.inr (.inr (.inl p))) (.inr (.inl x)) * W (.inr (.inl x)) q =
      if q.sub.1 = 0 then jordanGBlock Ξ Ξc D ρ p.1 ρ p.2 q.rep else 0 := by
    rw [Finset.sum_eq_single q (fun x _ hxq ↦ by simp [W, hatG_apply, hxq])
      (fun hm ↦ absurd (Finset.mem_univ _) hm)]
    simp [W, hatG_apply]
  have hs3a : ∑ x : TailSuccTopIdx s ρ,
      hatG Ξ Ξc D ρ (.inr (.inr (.inl p))) (.inr (.inr (.inl x))) * W (.inr (.inr (.inl x))) q =
      X₂ (.inl p) q := by
    rw [Finset.sum_eq_single p (fun x _ hxp ↦ by simp [hatG_apply, hxp.symm])
      (fun hm ↦ absurd (Finset.mem_univ _) hm)]
    simp [W, hatG_apply]
  have hs3b : ∑ x : HatIdx3Bot s ρ,
      hatG Ξ Ξc D ρ (.inr (.inr (.inl p))) (.inr (.inr (.inr x))) * W (.inr (.inr (.inr x))) q =
      0 := Finset.sum_eq_zero fun x _ ↦ by simp [hatG_apply]
  change (hatG Ξ Ξc D ρ * W) (.inr (.inr (.inl p))) q = _
  rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
    hs1, hs2, hs3a, hs3b, add_zero, add_assoc]

/-- Entrywise evaluation of `jordanWtX` on Jordan blocks `j < ρ`. -/
theorem jordanWtX_apply_lt (ρ : Fin k) (X₁ : Matrix (HatIdx1 s ρ) (HatIdx2 s ρ) ℂ)
    (X₂ : Matrix (HatIdx3 s ρ) (HatIdx2 s ρ) ℂ) (z : ℂ) {j : Fin k} (hj : j < ρ)
    (l : Fin (j.1 + 1)) (u : Fin (s j)) (q : HatIdx2 s ρ) :
    jordanWtX Ξ Ξc D ρ X₁ X₂ z ⟨j, l, u⟩ q = z ^ l.1 * X₁ ⟨⟨j, hj⟩, l, u⟩ q := by
  have hsymm : (hatPermR s ρ).symm ⟨j, l, u⟩ = .inl ⟨⟨j, hj⟩, l, u⟩ := by
    rw [Equiv.symm_apply_eq, hatPermR_apply_inl]
  have hsub : j.1 - ρ.1 = 0 := by have : j.1 < ρ.1 := hj; omega
  rw [jordanWtX_apply, hsymm, expScaleR_def, hatG_mul_diag_row _ _ _ _ (fun _ h ↦ by simp at h)]
  simp [hsub]

/-- Entrywise evaluation of `jordanWtX` on the critical Jordan block `j = ρ`. -/
theorem jordanWtX_apply_eq (ρ : Fin k) (X₁ : Matrix (HatIdx1 s ρ) (HatIdx2 s ρ) ℂ)
    (X₂ : Matrix (HatIdx3 s ρ) (HatIdx2 s ρ) ℂ) (z : ℂ) (l : Fin (ρ.1 + 1)) (u : Fin (s ρ))
    (q : HatIdx2 s ρ) :
    jordanWtX Ξ Ξc D ρ X₁ X₂ z ⟨ρ, l, u⟩ q = if l = q.sub ∧ u = q.rep then z ^ l.1 else 0 := by
  have hsymm : (hatPermR s ρ).symm ⟨ρ, l, u⟩ = .inr (.inl ⟨l, u⟩) := by
    rw [Equiv.symm_apply_eq, hatPermR_apply_inr_inl]
  rw [jordanWtX_apply, hsymm, expScaleR_def,
    hatG_mul_diag_row _ _ _ _ (fun _ h ↦ by simp at h)]
  by_cases hcond : l = q.sub ∧ u = q.rep <;>
    simp [hcond, HatIdx2.ext_iff, fromRows_apply_inr, fromRows_apply_inl]

/-- Entrywise evaluation of `jordanWtX` on trailing top rows `ρ < j` with `l.1 = 0`. -/
theorem jordanWtX_apply_gt_zero (ρ : Fin k) (X₁ : Matrix (HatIdx1 s ρ) (HatIdx2 s ρ) ℂ)
    (X₂ : Matrix (HatIdx3 s ρ) (HatIdx2 s ρ) ℂ) (z : ℂ) {j : Fin k} (hj : ρ < j)
    {l : Fin (j.1 + 1)} (hl0 : l.1 = 0) (u : Fin (s j)) (q : HatIdx2 s ρ) :
    jordanWtX Ξ Ξc D ρ X₁ X₂ z ⟨j, l, u⟩ q = (∑ i : { i : Fin k // i < ρ }, ∑ v : Fin (s i.1),
        jordanG Ξ Ξc D ρ i.1 ⟨⟨j, hj⟩, u⟩ v * X₁ ⟨i, 0, v⟩ q) +
      (if q.sub.1 = 0 then jordanGBlock Ξ Ξc D ρ ⟨j, hj⟩ ρ u q.rep else 0) +
      X₂ (.inl ⟨⟨j, hj⟩, u⟩) q := by
  have hsymm : (hatPermR s ρ).symm ⟨j, l, u⟩ = .inr (.inr (.inl ⟨⟨j, hj⟩, u⟩)) := by
    rw [Equiv.symm_apply_eq, hatPermR_apply_inr_inr_inl]
    exact Sigma.ext rfl (heq_of_eq (Prod.ext (Fin.ext hl0) rfl))
  rw [jordanWtX_apply, hsymm, expScaleR_def, hatG_mul_fromRows_inr_inr_inl]
  simp [hl0]

/-- Entrywise evaluation of `jordanWtX` on trailing lower rows `ρ < j` with `l.1 ≠ 0`. -/
theorem jordanWtX_apply_gt_pos (ρ : Fin k) (X₁ : Matrix (HatIdx1 s ρ) (HatIdx2 s ρ) ℂ)
    (X₂ : Matrix (HatIdx3 s ρ) (HatIdx2 s ρ) ℂ) (z : ℂ) {j : Fin k} (hj : ρ < j)
    {l : Fin (j.1 + 1)} (hl0 : l.1 ≠ 0) (u : Fin (s j)) (q : HatIdx2 s ρ) :
    jordanWtX Ξ Ξc D ρ X₁ X₂ z ⟨j, l, u⟩ q = z ^ (l.1 - (j.1 - ρ.1)) *
      X₂ (.inr ⟨⟨j, hj⟩, ⟨l.1 - 1, by
        change l.1 - 1 < j.1; have := l.isLt; have := Nat.pos_of_ne_zero hl0; omega⟩, u⟩) q := by
  have hsymm : (hatPermR s ρ).symm ⟨j, l, u⟩ = .inr (.inr (.inr ⟨⟨j, hj⟩,
      ⟨l.1 - 1, by change l.1 - 1 < j.1; have := l.isLt; have := Nat.pos_of_ne_zero hl0; omega⟩,
      u⟩)) := by
    rw [Equiv.symm_apply_eq, hatPermR_apply_inr_inr_inr]
    exact Sigma.ext rfl (heq_of_eq (Prod.ext (Fin.ext (by
      have := Nat.pos_of_ne_zero hl0; simp; omega)) rfl))
  rw [jordanWtX_apply, hsymm, expScaleR_def,
    hatG_mul_diag_row _ _ _ _ (fun _ h ↦ by simp at h)]; rfl

/-- `z ↦ jordanWtX Ξ Ξc D ρ (X₁ z) (X₂ z) z` is analytic at `z₀`. -/
theorem analyticAt_jordanWtX (ρ : Fin k) {X₁ : ℂ → Matrix (HatIdx1 s ρ) (HatIdx2 s ρ) ℂ}
    {X₂ : ℂ → Matrix (HatIdx3 s ρ) (HatIdx2 s ρ) ℂ} {z₀ : ℂ}
    (hX₁ : AnalyticAt ℂ X₁ z₀) (hX₂ : AnalyticAt ℂ X₂ z₀) :
    AnalyticAt ℂ (fun z ↦ jordanWtX Ξ Ξc D ρ (X₁ z) (X₂ z) z) z₀ := by
  refine analyticAt_fun_mul (analyticAt_jordanScaleR s ρ z₀) (analyticAt_iff.mpr fun p q ↦
    analyticAt_iff.mp (analyticAt_fun_mul analyticAt_const (analyticAt_iff.mpr ?_))
      ((hatPermR s ρ).symm p) q)
  rintro (r | r | r) c
  · simpa using analyticAt_iff.mp hX₁ r c
  · simp only [fromRows_apply_inr, fromRows_apply_inl]; exact analyticAt_const
  · simpa using analyticAt_iff.mp hX₂ r c

/-- Constant leading term `\wt G` of `\wt X` (`lines 1377-1381`). -/
noncomputable def jordanWtG (ρ : Fin k) : Matrix (JordanIdx s) (HatIdx2 s ρ) ℂ :=
  Matrix.of fun p q ↦ if p.2.1.1 = 0 ∧ q.sub.1 = 0 then
    if p.1 = ρ then if (p.2.2 : ℕ) = (q.rep : ℕ) then 1 else 0
    else if h : ρ < p.1 then jordanGBlock Ξ Ξc D ρ ⟨p.1, h⟩ ρ p.2.2 q.rep else 0 else 0

/-- Definitional unfolding of `jordanWtG`. -/
theorem jordanWtG_def (ρ : Fin k) :
    jordanWtG Ξ Ξc D ρ = Matrix.of fun p q ↦ if p.2.1.1 = 0 ∧ q.sub.1 = 0 then
      if p.1 = ρ then if (p.2.2 : ℕ) = (q.rep : ℕ) then 1 else 0
      else if h : ρ < p.1 then jordanGBlock Ξ Ξc D ρ ⟨p.1, h⟩ ρ p.2.2 q.rep else 0
      else 0 := by rfl

/-- Entrywise formula for `jordanWtG`. -/
@[simp, grind =]
theorem jordanWtG_apply (ρ : Fin k) (p : JordanIdx s) (q : HatIdx2 s ρ) :
    jordanWtG Ξ Ξc D ρ p q = if p.2.1.1 = 0 ∧ q.sub.1 = 0 then
      if p.1 = ρ then if (p.2.2 : ℕ) = (q.rep : ℕ) then 1 else 0
      else if h : ρ < p.1 then jordanGBlock Ξ Ξc D ρ ⟨p.1, h⟩ ρ p.2.2 q.rep else 0
      else 0 := by rfl

/-- Evaluating `jordanWtX` at `z = 0` with `X₁ = 0, X₂ = 0` yields `jordanWtG`. -/
theorem jordanWtX_zero (ρ : Fin k) : jordanWtX Ξ Ξc D ρ 0 0 0 = jordanWtG Ξ Ξc D ρ := by
  ext ⟨j, l, u⟩ ⟨m, v⟩; rcases lt_trichotomy j ρ with hj | rfl | hj
  · rw [jordanWtX_apply_lt Ξ Ξc D ρ 0 0 0 hj]; simp [hj.ne, hj.not_gt]
  · rw [jordanWtX_apply_eq, jordanWtG_apply]; by_cases hu : u = v
    · subst hu; by_cases hl0 : l.1 = 0
      · have hl : l = 0 := Fin.ext hl0; subst hl; by_cases hm0 : m.1 = 0
        · have hm : m = 0 := Fin.ext hm0; subst hm; simp
        · simp [hm0, show (0 : Fin (j.1 + 1)) ≠ m from fun h ↦ hm0 (congrArg Fin.val h).symm]
      · simp [hl0, zero_pow hl0]
    · simp [hu, show (u : ℕ) ≠ (v : ℕ) from fun h ↦ hu (Fin.ext h)]
  · by_cases hl0 : l.1 = 0
    · rw [jordanWtX_apply_gt_zero Ξ Ξc D ρ 0 0 0 hj hl0]; simp [hl0, hj.ne', hj]
    · rw [jordanWtX_apply_gt_pos Ξ Ξc D ρ 0 0 0 hj hl0]; simp [hl0]

private lemma rank_mul_isUnit_left {l r : Type*} [Fintype l] [DecidableEq l]
    [Fintype r] {U : Matrix l l ℂ} (hU : IsUnit U) (A : Matrix l r ℂ) :
    (U * A).rank = A.rank := by
  refine le_antisymm (rank_mul_le_right U A) ?_
  conv_lhs => rw [← show U⁻¹ * (U * A) = A by
    rw [← Matrix.mul_assoc, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hU), Matrix.one_mul]]
  exact rank_mul_le_right U⁻¹ (U * A)

/-- `jordanWtX Ξ Ξc D ρ X₁ X₂ z` has full column rank `Fintype.card (HatIdx2 s ρ)` whenever
`z ≠ 0`. -/
theorem rank_jordanWtX (ρ : Fin k) (X₁ : Matrix (HatIdx1 s ρ) (HatIdx2 s ρ) ℂ)
    (X₂ : Matrix (HatIdx3 s ρ) (HatIdx2 s ρ) ℂ) {z : ℂ} (hz : z ≠ 0) :
    (jordanWtX Ξ Ξc D ρ X₁ X₂ z).rank = Fintype.card (HatIdx2 s ρ) := by
  let W := fromRows X₁ (fromRows (1 : Matrix (HatIdx2 s ρ) (HatIdx2 s ρ) ℂ) X₂)
  rw [jordanWtX_def]
  change (jordanScaleR s ρ z * (hatG Ξ Ξc D ρ * W).submatrix (hatPermR s ρ).symm id).rank = _
  rw [rank_mul_isUnit_left (isUnit_jordanScaleR s ρ hz),
    show ((hatG Ξ Ξc D ρ * W).submatrix (hatPermR s ρ).symm id).rank =
      (hatG Ξ Ξc D ρ * W).rank from le_antisymm
      ((show (hatG Ξ Ξc D ρ * W).submatrix (hatPermR s ρ).symm id =
        (1 : Matrix (HatIdx s ρ) (HatIdx s ρ) ℂ).submatrix (hatPermR s ρ).symm id *
          (hatG Ξ Ξc D ρ * W) by ext i j; simp [Matrix.mul_apply, Matrix.one_apply]) ▸
        rank_mul_le_right _ _)
      (by conv_lhs => rw [show hatG Ξ Ξc D ρ * W =
              (1 : Matrix (JordanIdx s) (JordanIdx s) ℂ).submatrix (hatPermR s ρ) id *
                (hatG Ξ Ξc D ρ * W).submatrix (hatPermR s ρ).symm id by
            ext i j; symm; rw [Matrix.mul_apply, Finset.sum_eq_single (hatPermR s ρ i)]
            · simp [Matrix.one_apply]
            · exact fun x _ hne ↦ by simp [hne.symm]
            · exact fun hm ↦ absurd (Finset.mem_univ _) hm]
          exact rank_mul_le_right _ _),
    rank_mul_isUnit_left (isUnit_hatG Ξ Ξc D ρ)]
  refine le_antisymm W.rank_le_card_width ?_
  have hSW : (fromCols (0 : Matrix (HatIdx2 s ρ) (HatIdx1 s ρ) ℂ)
      (fromCols (1 : Matrix (HatIdx2 s ρ) (HatIdx2 s ρ) ℂ)
        (0 : Matrix (HatIdx2 s ρ) (HatIdx3 s ρ) ℂ))) * W = 1 := by
    simp [W, fromCols_mul_fromRows]
  rw [← rank_one (R := ℂ) (n := HatIdx2 s ρ), ← hSW]; exact rank_mul_le_right _ W

end ScaledBasis

section ScaledBasisOrders

variable {n mc : Type*} [Fintype n] [DecidableEq n] [Fintype mc] [DecidableEq mc]
  {k : ℕ} {s : Fin k → ℕ} (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ)
  (D : Matrix n n ℂ)

/-- Exact middle diagonal term `\wt X_\rho = \diag(0, z I, ..., z^\rho I)` (`line 1382`). -/
def jordanWtXRho {k : ℕ} (s : Fin k → ℕ) (ρ : Fin k) (z : ℂ) :
    Matrix (JordanIdx s) (HatIdx2 s ρ) ℂ := Matrix.of fun p q ↦
  if p.1 = ρ ∧ 0 < p.2.1.1 ∧ p.2.1.1 = q.sub.1 ∧ (p.2.2 : ℕ) = (q.rep : ℕ) then z ^ p.2.1.1 else 0

/-- Definitional unfolding of `jordanWtXRho`. -/
theorem jordanWtXRho_def {k : ℕ} (s : Fin k → ℕ) (ρ : Fin k) (z : ℂ) :
    jordanWtXRho s ρ z = Matrix.of fun p q ↦
      if p.1 = ρ ∧ 0 < p.2.1.1 ∧ p.2.1.1 = q.sub.1 ∧ (p.2.2 : ℕ) = (q.rep : ℕ) then
        z ^ p.2.1.1 else 0 := by rfl

/-- Entrywise formula for `jordanWtXRho`. -/
@[simp, grind =]
theorem jordanWtXRho_apply {k : ℕ} (s : Fin k → ℕ) (ρ : Fin k) (z : ℂ) (p : JordanIdx s)
    (q : HatIdx2 s ρ) : jordanWtXRho s ρ z p q =
      if p.1 = ρ ∧ 0 < p.2.1.1 ∧ p.2.1.1 = q.sub.1 ∧ (p.2.2 : ℕ) = (q.rep : ℕ) then
        z ^ p.2.1.1 else 0 := by rfl

/-- `jordanWtXRho s ρ 0 = 0`. -/
@[simp]
theorem jordanWtXRho_zero {k : ℕ} (s : Fin k → ℕ) (ρ : Fin k) : jordanWtXRho s ρ 0 = 0 := by
  ext p q; rw [jordanWtXRho_apply, Matrix.zero_apply]
  split_ifs with h; exacts [zero_pow h.2.1.ne', rfl]

/-- `jordanWtXRho s ρ` is analytic at every `z₀ : ℂ`. -/
theorem analyticAt_jordanWtXRho {k : ℕ} (s : Fin k → ℕ) (ρ : Fin k) (z₀ : ℂ) :
    AnalyticAt ℂ (jordanWtXRho s ρ) z₀ := by
  rw [analyticAt_iff]; intro p q; simp only [jordanWtXRho_apply]; split_ifs <;> fun_prop

/-- On the critical block `j = ρ`, `jordanWtX` equals `jordanWtG + jordanWtXRho` identically. -/
theorem jordanWtX_apply_eq_on_rho (ρ : Fin k) (X₁ : Matrix (HatIdx1 s ρ) (HatIdx2 s ρ) ℂ)
    (X₂ : Matrix (HatIdx3 s ρ) (HatIdx2 s ρ) ℂ) (z : ℂ) (l : Fin (ρ.1 + 1)) (u : Fin (s ρ))
    (q : HatIdx2 s ρ) : jordanWtX Ξ Ξc D ρ X₁ X₂ z ⟨ρ, l, u⟩ q =
      jordanWtG Ξ Ξc D ρ ⟨ρ, l, u⟩ q + jordanWtXRho s ρ z ⟨ρ, l, u⟩ q := by
  rw [jordanWtX_apply_eq, jordanWtG_apply, jordanWtXRho_apply]
  by_cases hu : u = q.rep
  · subst hu; by_cases hlq : l = q.sub
    · subst hlq; by_cases hl0 : q.sub.1 = 0 <;> simp [hl0, Nat.pos_iff_ne_zero]
    · have hne : l.1 ≠ q.sub.1 := fun h ↦ hlq (Fin.ext h)
      by_cases hl0 : l.1 = 0
      · simp [hl0, hlq, show q.sub.1 ≠ 0 by omega]
      · simp [hl0, hlq, hne]
  · simp [hu, show (u : ℕ) ≠ (q.rep : ℕ) from fun h ↦ hu (Fin.ext h)]

/-- On blocks `j < ρ`, `(jordanWtX - jordanWtG - jordanWtXRho)` on row `(j, l)` is
`O(z ^ (ρ.1 - j.1 + l.1))` as `z → 0` (`line 1385`). -/
theorem isBigO_jordanWtX_sub_lt (ρ : Fin k) {X₁ : ℂ → Matrix (HatIdx1 s ρ) (HatIdx2 s ρ) ℂ}
    (X₂ : ℂ → Matrix (HatIdx3 s ρ) (HatIdx2 s ρ) ℂ)
    (hX₁ : ∀ p q, (fun z ↦ X₁ z p q) =O[𝓝 (0 : ℂ)] fun z ↦ z ^ (ρ.1 - p.blk.1.1))
    {j : Fin k} (hj : j < ρ) (l : Fin (j.1 + 1)) (u : Fin (s j)) (q : HatIdx2 s ρ) :
    (fun z ↦ (jordanWtX Ξ Ξc D ρ (X₁ z) (X₂ z) z - jordanWtG Ξ Ξc D ρ -
        jordanWtXRho s ρ z) ⟨j, l, u⟩ q) =O[𝓝 (0 : ℂ)] fun z ↦ z ^ (ρ.1 - j.1 + l.1) := by
  simpa only [Matrix.sub_apply, jordanWtX_apply_lt Ξ Ξc D ρ _ _ _ hj, jordanWtG_apply,
    jordanWtXRho_apply, hj.ne, hj.not_gt, false_and, ↓reduceIte, ↓reduceDIte, ite_self,
    sub_zero, pow_add, mul_comm] using
    (Asymptotics.isBigO_refl (fun z : ℂ ↦ z ^ l.1) (𝓝 0)).mul (hX₁ ⟨⟨j, hj⟩, l, u⟩ q)

/-- On blocks `ρ < j`, `(jordanWtX - jordanWtG - jordanWtXRho)` on row `(j, l)` is
`O(z ^ (if l.1 = 0 then 1 else min l.1 (ρ.1 + 1)))` as `z → 0` (`line 1386`). -/
theorem isBigO_jordanWtX_sub_gt (ρ : Fin k) {X₁ : ℂ → Matrix (HatIdx1 s ρ) (HatIdx2 s ρ) ℂ}
    {X₂ : ℂ → Matrix (HatIdx3 s ρ) (HatIdx2 s ρ) ℂ}
    (hX₁ : ∀ p q, (fun z ↦ X₁ z p q) =O[𝓝 (0 : ℂ)] fun z ↦ z ^ (ρ.1 - p.blk.1.1))
    (hX₂_top : ∀ p q, (fun z ↦ X₂ z (.inl p) q) =O[𝓝 (0 : ℂ)] fun z ↦ z)
    (hX₂_bot : ∀ p q, (fun z ↦ X₂ z (.inr p) q) =O[𝓝 (0 : ℂ)]
      fun z ↦ z ^ deflatingX2Order ρ p.blk.1 p.sub.1)
    {j : Fin k} (hj : ρ < j) (l : Fin (j.1 + 1)) (u : Fin (s j)) (q : HatIdx2 s ρ) :
    (fun z ↦ (jordanWtX Ξ Ξc D ρ (X₁ z) (X₂ z) z - jordanWtG Ξ Ξc D ρ -
        jordanWtXRho s ρ z) ⟨j, l, u⟩ q) =O[𝓝 (0 : ℂ)]
      fun z ↦ z ^ (if l.1 = 0 then 1 else min l.1 (ρ.1 + 1)) := by
  by_cases hl0 : l.1 = 0
  · simp only [hl0, ↓reduceIte, pow_one]
    have hsum : (fun z ↦ ∑ i : { i : Fin k // i < ρ }, ∑ v : Fin (s i.1),
        jordanG Ξ Ξc D ρ i.1 ⟨⟨j, hj⟩, u⟩ v * X₁ z ⟨i, 0, v⟩ q) =O[𝓝 (0 : ℂ)] fun z ↦ z :=
      isBigO_finset_sum (t := Finset.univ) fun i _ ↦
        isBigO_finset_sum (t := Finset.univ) fun v _ ↦ by
          have hpos : 1 ≤ ρ.1 - i.1.1 := by have : i.1.1 < ρ.1 := i.2; omega
          simpa using ((hX₁ ⟨i, 0, v⟩ q).trans (isBigO_pow_of_le hpos)).const_mul_left _
    refine Asymptotics.IsBigO.congr' (hsum.add (hX₂_top ⟨⟨j, hj⟩, u⟩ q))
      (Eventually.of_forall fun z ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
    dsimp only; simp only [Matrix.sub_apply, jordanWtX_apply_gt_zero Ξ Ξc D ρ _ _ _ hj hl0,
      jordanWtG_apply, jordanWtXRho_apply, hl0, hj.ne', hj, false_and, true_and, ↓reduceIte,
      ↓reduceDIte, lt_self_iff_false, sub_zero]
    split_ifs <;> ring
  · simp only [hl0, ↓reduceIte]
    have hl_lt : l.1 - 1 < (⟨j, hj⟩ : { i : Fin k // ρ < i }).1.1 := by
      change l.1 - 1 < j.1; have := l.isLt; have := Nat.pos_of_ne_zero hl0; omega
    have hexp : min l.1 (ρ.1 + 1) ≤ (l.1 - (j.1 - ρ.1)) + deflatingX2Order ρ j (l.1 - 1) := by
      rw [deflatingX2Order_def]; have := l.isLt; have : ρ.1 < j.1 := hj; omega
    have hprod : (fun z ↦ z ^ (l.1 - (j.1 - ρ.1)) *
        X₂ z (.inr ⟨⟨j, hj⟩, ⟨l.1 - 1, hl_lt⟩, u⟩) q) =O[𝓝 (0 : ℂ)]
        fun z ↦ z ^ min l.1 (ρ.1 + 1) := by
      have hm := (Asymptotics.isBigO_refl (fun z : ℂ ↦ z ^ (l.1 - (j.1 - ρ.1))) (𝓝 0)).mul
        (hX₂_bot ⟨⟨j, hj⟩, ⟨l.1 - 1, hl_lt⟩, u⟩ q)
      rw [show (fun x : ℂ ↦ x ^ (l.1 - (j.1 - ρ.1)) * x ^ deflatingX2Order ρ j (l.1 - 1)) =
        fun x ↦ x ^ ((l.1 - (j.1 - ρ.1)) + deflatingX2Order ρ j (l.1 - 1)) from
        funext fun _ ↦ (pow_add _ _ _).symm] at hm
      exact hm.trans (isBigO_pow_of_le hexp)
    refine Asymptotics.IsBigO.congr' hprod (Eventually.of_forall fun z ↦ ?_)
      (Eventually.of_forall fun _ ↦ rfl)
    dsimp only; simp only [Matrix.sub_apply, jordanWtX_apply_gt_pos Ξ Ξc D ρ _ _ _ hj hl0,
      jordanWtG_apply, jordanWtXRho_apply, hl0, hj.ne', false_and, ↓reduceIte, sub_zero]

/-- Invariant relation `(N + z^{ρ+1} M(z)) \wt X = \wt X (z \wh\Theta_\rho)` for `z ≠ 0`. -/
theorem jordanWtX_mul_eq {ρ : Fin k} {M : ℂ → Matrix (JordanIdx s) (JordanIdx s) ℂ}
    {X₁ : Matrix (HatIdx1 s ρ) (HatIdx2 s ρ) ℂ} {X₂ : Matrix (HatIdx3 s ρ) (HatIdx2 s ρ) ℂ}
    {Θhat : Matrix (HatIdx2 s ρ) (HatIdx2 s ρ) ℂ} {z : ℂ} (hz : z ≠ 0)
    (heq : hatPencilU Ξ Ξc D ρ z *
        fromRows X₁ (fromRows (1 : Matrix (HatIdx2 s ρ) (HatIdx2 s ρ) ℂ) X₂) * Θhat =
      hatPencilV Ξ Ξc D ρ M z *
        fromRows X₁ (fromRows (1 : Matrix (HatIdx2 s ρ) (HatIdx2 s ρ) ℂ) X₂)) :
    (jordanNilp s + z ^ (ρ.1 + 1) • M z) * jordanWtX Ξ Ξc D ρ X₁ X₂ z =
      jordanWtX Ξ Ξc D ρ X₁ X₂ z * (z • Θhat) := by
  let W := fromRows X₁ (fromRows (1 : Matrix (HatIdx2 s ρ) (HatIdx2 s ρ) ℂ) X₂)
  let Y := (hatG Ξ Ξc D ρ * W).submatrix (hatPermR s ρ).symm id
  have hsub_mul : ∀ A : Matrix (JordanIdx s) (JordanIdx s) ℂ,
      (A.submatrix (hatPermL s ρ) (hatPermR s ρ) * hatG Ξ Ξc D ρ) * W =
        (A * Y).submatrix (hatPermL s ρ) id := fun A ↦ by
    ext p q
    rw [Matrix.mul_assoc, Matrix.mul_apply, Matrix.submatrix_apply, id_eq, Matrix.mul_apply]
    exact Fintype.sum_equiv (hatPermR s ρ) _ _ fun _ ↦ by simp [Y]
  have h0 := jordanScaleL_mul_pencil_mul_jordanScaleR s ρ M hz 0
  have h1 := jordanScaleL_mul_pencil_mul_jordanScaleR s ρ M hz 1
  simp only [zero_smul, smul_zero, zero_sub, Matrix.mul_neg, Matrix.neg_mul, neg_inj,
    one_smul] at h0 h1
  have hUV' : jordanScaleL s ρ z * (z • (1 : Matrix (JordanIdx s) (JordanIdx s) ℂ)) *
      jordanScaleR s ρ z * Y * Θhat =
    jordanScaleL s ρ z * (jordanNilp s + z ^ (ρ.1 + 1) • M z) * jordanScaleR s ρ z * Y := by
    rw [← show scaledU s ρ z = jordanScaleL s ρ z *
        (z • (1 : Matrix (JordanIdx s) (JordanIdx s) ℂ)) * jordanScaleR s ρ z by
      have hadd := congrArg (· + scaledV s ρ M z) h1; rw [sub_add_cancel] at hadd
      rw [← hadd, ← h0, ← Matrix.add_mul, ← Matrix.mul_add, sub_add_cancel], h0]
    ext i j
    have hUV : ((scaledU s ρ z * Y) * Θhat).submatrix (hatPermL s ρ) id =
        (scaledV s ρ M z * Y).submatrix (hatPermL s ρ) id := by
      rw [← show (hatPencilU Ξ Ξc D ρ z * W) * Θhat =
          ((scaledU s ρ z * Y) * Θhat).submatrix (hatPermL s ρ) id by
        rw [hatPencilU_def, hsub_mul]; ext p q; simp [Matrix.mul_apply],
        ← show hatPencilV Ξ Ξc D ρ M z * W =
          (scaledV s ρ M z * Y).submatrix (hatPermL s ρ) id by rw [hatPencilV_def, hsub_mul]]
      exact heq
    simpa using congrFun (congrFun hUV ((hatPermL s ρ).symm i)) j
  have hcancel := congrArg ((jordanScaleL s ρ z)⁻¹ * ·) (show jordanScaleL s ρ z *
      ((z • (1 : Matrix (JordanIdx s) (JordanIdx s) ℂ)) * (jordanScaleR s ρ z * Y) * Θhat) =
    jordanScaleL s ρ z * ((jordanNilp s + z ^ (ρ.1 + 1) • M z) * (jordanScaleR s ρ z * Y)) by
    simpa only [Matrix.mul_assoc] using hUV')
  simp only [← Matrix.mul_assoc,
    nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp (isUnit_jordanScaleL s ρ hz)),
    Matrix.one_mul] at hcancel
  rw [Matrix.mul_assoc (z • (1 : Matrix _ _ ℂ)), Matrix.mul_assoc _ _ Θhat,
    Matrix.mul_assoc (jordanNilp s + _), ← jordanWtX_def Ξ Ξc D ρ X₁ X₂ z,
    Matrix.smul_mul, Matrix.one_mul, ← Matrix.mul_smul] at hcancel; exact hcancel.symm

end ScaledBasisOrders

section MainDecoupling

variable {n mc : Type*} [Fintype n] [DecidableEq n] [Fintype mc] [DecidableEq mc]
  {k : ℕ} {s : Fin k → ℕ}

/-- **End-to-end scaled deflating basis decoupling** (`(\ref{uvdef})`–`(\ref{wtx})`). -/
theorem exists_analyticAt_jordanWtX_deflating {A D : Matrix n n ℂ}
    {Ξ : Matrix n (JordanIdx s) ℂ} {Ξc : Matrix n mc ℂ} {A₂₂ : Matrix mc mc ℂ} {lam₀ : ℂ}
    (ρ : Fin k) (hBij : Function.Bijective (fromCols Ξ Ξc).toLin')
    (hA : A * fromCols Ξ Ξc = fromCols Ξ Ξc * fromBlocks (lam₀ • 1 + jordanNilp s) 0 0 A₂₂)
    (hSpec : lam₀ ∉ spectrum ℂ A₂₂)
    (hW : IsUnit (jordanW Ξ Ξc D ρ)) (hWSucc : IsUnit (jordanWSucc Ξ Ξc D ρ)) :
    ∃ (P : ℂ → Matrix mc (JordanIdx s) ℂ) (X₁ : ℂ → Matrix (HatIdx1 s ρ) (HatIdx2 s ρ) ℂ)
      (X₂ : ℂ → Matrix (HatIdx3 s ρ) (HatIdx2 s ρ) ℂ)
      (Θhat : ℂ → Matrix (HatIdx2 s ρ) (HatIdx2 s ρ) ℂ),
      let M := fun t ↦ jordanD11 Ξ Ξc D + jordanD12 Ξ Ξc D * P t
      let Mz := fun z ↦ M (z ^ (ρ.1 + 1))
      let wtX := fun z ↦ jordanWtX Ξ Ξc D ρ (X₁ z) (X₂ z) z
      AnalyticAt ℂ P 0 ∧ AnalyticAt ℂ Mz 0 ∧ AnalyticAt ℂ X₁ 0 ∧ AnalyticAt ℂ X₂ 0 ∧
        AnalyticAt ℂ Θhat 0 ∧ AnalyticAt ℂ wtX 0 ∧ P 0 = 0 ∧ Mz 0 = jordanD11 Ξ Ξc D ∧
        Θhat 0 = hatV22 Ξ Ξc D ρ ∧ wtX 0 = jordanWtG Ξ Ξc D ρ ∧
        (∀ z : ℂ, wtX z = jordanWtG Ξ Ξc D ρ + jordanWtXRho s ρ z +
          (wtX z - jordanWtG Ξ Ξc D ρ - jordanWtXRho s ρ z)) ∧ (∀ᶠ z in 𝓝 (0 : ℂ), z ≠ 0 →
          (jordanNilp s + z ^ (ρ.1 + 1) • Mz z) * wtX z = wtX z * (z • Θhat z) ∧
          (wtX z).rank = Fintype.card (HatIdx2 s ρ)) ∧ (∀ᶠ t in 𝓝 (0 : ℂ),
          (A + t • D) * (Ξ + Ξc * P t) = (Ξ + Ξc * P t) * (lam₀ • 1 + jordanNilp s + t • M t) ∧
          Function.Bijective (fromCols (Ξ + Ξc * P t) Ξc).toLin' ∧
          (Ξ + Ξc * P t).rank = Fintype.card (JordanIdx s)) ∧
        (∀ (j : Fin k), j < ρ → ∀ (l : Fin (j.1 + 1)) (u : Fin (s j)) (q : HatIdx2 s ρ),
          (fun z ↦ (wtX z - jordanWtG Ξ Ξc D ρ - jordanWtXRho s ρ z) ⟨j, l, u⟩ q) =O[𝓝 0]
            fun z ↦ z ^ (ρ.1 - j.1 + l.1)) ∧
        (∀ (z : ℂ) (l : Fin (ρ.1 + 1)) (u : Fin (s ρ)) (q : HatIdx2 s ρ),
          wtX z ⟨ρ, l, u⟩ q = jordanWtG Ξ Ξc D ρ ⟨ρ, l, u⟩ q + jordanWtXRho s ρ z ⟨ρ, l, u⟩ q) ∧
        (∀ (j : Fin k), ρ < j → ∀ (l : Fin (j.1 + 1)) (u : Fin (s j)) (q : HatIdx2 s ρ),
          (fun z ↦ (wtX z - jordanWtG Ξ Ξc D ρ - jordanWtXRho s ρ z) ⟨j, l, u⟩ q) =O[𝓝 0]
            fun z ↦ z ^ (if l.1 = 0 then 1 else min l.1 (ρ.1 + 1))) := by
  obtain ⟨P, X₁, X₂, Θhat, hP_an, hMz_an, hX₁_an, hX₂_an, hΘ_an, hP0, hMz0, hX₁0, hX₂0, hΘ0,
    _hdMz, _hPd, hP_ev, hZ_ev, _hZd⟩ :=
    exists_analyticAt_jordan_threeBlock_deflating ρ hBij hA hSpec hW hWSucc
  have hX₁_ord : ∀ p q, (fun z ↦ X₁ z p q) =O[𝓝 (0 : ℂ)] fun z ↦ z ^ (ρ.1 - p.blk.1.1) :=
    fun p q ↦ isBigO_deflatingX1_entry hX₁_an hX₂_an hΘ_an hX₁0 hX₂0 hΘ0 hW hWSucc
      hMz_an (hZ_ev.mono fun _z hz ↦ hz.2.1) p q
  refine ⟨P, X₁, X₂, Θhat, hP_an, hMz_an, hX₁_an, hX₂_an, hΘ_an,
    analyticAt_jordanWtX Ξ Ξc D ρ hX₁_an hX₂_an, hP0, hMz0, hΘ0,
    by simp only [hX₁0, hX₂0, jordanWtX_zero], fun _ ↦ by abel,
    hZ_ev.mono fun z ⟨_, _, _, hfull⟩ hz ↦
      ⟨jordanWtX_mul_eq Ξ Ξc D hz hfull, rank_jordanWtX Ξ Ξc D ρ (X₁ z) (X₂ z) hz⟩,
    hP_ev.mono fun _t ⟨_, hCol, hBijt, hrk⟩ ↦ ⟨hCol, hBijt, hrk⟩,
    fun j hj l u q ↦ isBigO_jordanWtX_sub_lt Ξ Ξc D ρ X₂ hX₁_ord hj l u q,
    fun z l u q ↦ jordanWtX_apply_eq_on_rho Ξ Ξc D ρ (X₁ z) (X₂ z) z l u q,
    fun j hj l u q ↦ isBigO_jordanWtX_sub_gt Ξ Ξc D ρ hX₁_ord
      (fun p c ↦ isBigO_deflatingX2_top_entry hX₂_an hX₂0 p c)
      (fun p c ↦ isBigO_deflatingX2_bot_entry hX₁_an hX₂_an hΘ_an hX₁0 hX₂0 hWSucc
        hMz_an hMz0 (hZ_ev.mono fun _z hz ↦ hz.2.2.1) p c) hj l u q⟩

end MainDecoupling

end Papers.arxiv_2311_12219
