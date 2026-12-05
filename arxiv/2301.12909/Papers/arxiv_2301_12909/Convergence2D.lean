module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soura Sana, Bankim C. Mandal,
   "Dirichlet-Neumann Waveform Relaxation Algorithm for Time Fractional Diffusion Equation in
   Heterogeneous Media", arXiv:2301.12909, https://arxiv.org/abs/2301.12909. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_12909.LaplaceSine2D

import Mathlib.Data.Fin.VecNotation
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Repaired 2D Sub-Diffusion DNWR Convergence (`0 < ν ≤ 1 / 2`)

Formalizes the multi-factor 2D shifted hyperbolic transfer operators, the space-time 2D DNWR
boundary operators `SplitParams.dnwrStep2D` and `SplitParams.dnwrIter2D` realizing
`\eqref{proof10}`, and the repaired superlinear convergence theorem for the 2D sub-diffusion DNWR
algorithm (`0 < ν ≤ 1 / 2`) from Sana and Mandal (`arXiv:2301.12909v1`), under standard Lean
axioms.

## Main declarations

* `SplitParams.dnwrStep2D`, `SplitParams.dnwrIter2D`: space-time 2D DNWR artificial-interface
  error recurrence and iterate sequence.
* `SplitParams.ofReal_realLaplace_sineCoeff_dnwrStep2D`: joint Laplace--sine equivalence with the
  transformed recurrence `\eqref{proof10}` (`Proof_DNWR2D.tex:3-6`).
* `SplitParams.dnwr_sub_convergence_2d_of_shift`, `SplitParams.dnwr_sub_convergence_2d`,
  `sym_dnwr_sub_convergence_2d`, `even_dnwr_sub_convergence_2d`: repaired 2D sub-diffusion
  superlinear convergence theorems (`Proof_DNWR2D.tex:58-86`).
* `sub_convergence_2d_three_subdomain_witness`: concrete 3-subdomain 2D non-vacuity witness.

## Source correspondence

* `Proof_DNWR2D.tex`:
  - `Proof_DNWR2D.tex:3-6` (`\eqref{proof10}`):
    `SplitParams.ofReal_realLaplace_sineCoeff_dnwrStep2D`.
  - `Proof_DNWR2D.tex:58-86`: `SplitParams.dnwr_sub_convergence_2d_of_shift`,
    `SplitParams.dnwr_sub_convergence_2d`, `sym_dnwr_sub_convergence_2d`,
    `even_dnwr_sub_convergence_2d`.

## Formalization Notes

Repairs the printed rate constant `A` at `Proof_DNWR2D.tex:63` (`2h / T` replaced by
`2h / T ^ ν`, refuted in `ErrataSub2D.erratum5_2d_A_Tnu_counterexample`), the shift parameter
`h = min_j h_j / 2` (`∀ r, 2 * h < p.h r`, canonically `h = (min_j p.h j) / 4`), and the matrix
entry `d_{i, m + 1}` in `SplitParams.waveInfNorm`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal Matrix Topology

namespace Papers.arxiv_2301_12909

section Strip2DMultiGeom

private def multiGeomOp2D (ν lam : ℝ) :
    ∀ m : ℕ, (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ) → (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ
  | 0, _, _, _, _, _, _ => 0
  | 1, a, b, σ, g, t, y => heatGKernelOp ν lam (a 0) (2 * b 0) (σ 0) g t y
  | k + 2, a, b, σ, g, t, y =>
      heatGKernelOp ν lam (a 0) (2 * b 0) (σ 0)
        (multiGeomOp2D ν lam (k + 1) (Fin.tail a) (Fin.tail b) (Fin.tail σ) g) t y

private lemma multiGeomOp2D_const_spec {ν lam S : ℝ} {m : ℕ} (hν₀ : 0 < ν) (hν₁ : ν ≤ 1 / 2)
    (hlam : 0 < lam) (hm : 1 ≤ m) (hS : 0 < S) (b σ : Fin m → ℝ)
    (hb : ∀ k, 0 < b k) (hσ : ∀ k, |σ k| ≤ 1) :
    IsStrip2DOp ν lam (multiGeomOp2D ν lam m (fun _ ↦ S / (m : ℝ)) b σ)
      (multiGeomKernel (1 / 2) m (fun _ ↦ S / (m : ℝ)) b σ)
      (fun T ↦ (∏ k : Fin m, (1 + fracLT ν T / (2 * b k))) *
        Real.exp (-(m : ℝ) * fracLambda ν * (S / ((m : ℝ) * T ^ ν)) ^ (1 / (1 - ν)))) := by
  have hgen : ∀ (k : ℕ) (a b' σ' : Fin (k + 1) → ℝ),
      (∀ i, 0 < a i) → (∀ i, 0 < b' i) → (∀ i, |σ' i| ≤ 1) →
      IsStrip2DOp ν lam (multiGeomOp2D ν lam (k + 1) a b' σ')
        (multiGeomKernel (1 / 2) (k + 1) a b' σ')
        (fun T ↦ ∏ i : Fin (k + 1), ((1 + fracLT ν T / (2 * b' i)) *
          Real.exp (-fracLambda ν * (a i / T ^ ν) ^ (1 / (1 - ν))))) := by
    intro k
    induction k with
    | zero =>
      intro a b' σ' ha hb' hσ'
      have h0 := isStrip2DOp_stretchedExpGeom hν₀ hν₁ hlam (ha 0) (hb' 0) (hσ' 0)
      refine h0.mono_bound fun {T} _ ↦ ?_
      rw [Fin.prod_univ_one]
    | succ k ih =>
      intro a b' σ' ha hb' hσ'
      have hhead := isStrip2DOp_stretchedExpGeom hν₀ hν₁ hlam (ha 0) (hb' 0) (hσ' 0)
      have htail := ih (Fin.tail a) (Fin.tail b') (Fin.tail σ')
        (fun i ↦ ha i.succ) (fun i ↦ hb' i.succ) (fun i ↦ hσ' i.succ)
      refine (hhead.comp hlam htail).mono_bound fun {T} _ ↦ ?_
      conv_rhs => rw [Fin.prod_univ_succ]
      exact le_rfl
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hm_pos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
  refine (hgen k (fun _ ↦ S / ((k + 1 : ℕ) : ℝ)) b σ (fun _ ↦ div_pos hS hm_pos) hb hσ).mono_bound
    fun {T} _ ↦ ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_nat_mul]
  refine le_of_eq (congrArg _ ?_)
  congr 1; rw [div_div]; ring

private def lemma_1_iOp2D (ν lam l l₁ l₂ : ℝ) (g : ℝ → ℝ → ℝ) (t y : ℝ) : ℝ :=
  2 * multiGeomOp2D ν lam 2 (fun _ ↦ l₁ - l) ![l₁, l₂] ![-1, -1] g t y +
    2 * multiGeomOp2D ν lam 2 (fun _ ↦ l₂ - l) ![l₁, l₂] ![-1, -1] g t y

private def lemma_1_i_sinhOp2D (ν lam l l₁ l₂ : ℝ) (g : ℝ → ℝ → ℝ) (t y : ℝ) : ℝ :=
  2 * multiGeomOp2D ν lam 2 (fun _ ↦ l₁ - l) ![l₁, l₂] ![-1, 1] g t y -
    2 * multiGeomOp2D ν lam 2 (fun _ ↦ l₂ - l) ![l₁, l₂] ![-1, 1] g t y

private def lemma_1_iiOp2D (ν lam l l₁ : ℝ) (g : ℝ → ℝ → ℝ) (t y : ℝ) : ℝ :=
  2 * heatGKernelOp ν lam (l₁ - 2 * l) (2 * l₁) (-1) g t y

private def midCoshProdOp2D (ν lam : ℝ) (m : ℕ) (b : Fin m → ℝ) (l : ℝ)
    (g : ℝ → ℝ → ℝ) (t y : ℝ) : ℝ :=
  (2 : ℝ) ^ m * multiGeomOp2D ν lam m
    (fun _ ↦ ((∑ k : Fin m, b k) - 2 * l) / (m : ℝ)) b (fun _ ↦ -1) g t y

private def lemma_1_iiiOp2D (ν lam : ℝ) (n : ℕ) (lVec : Fin n → ℝ) (l : ℝ)
    (g : ℝ → ℝ → ℝ) (t y : ℝ) : ℝ :=
  if _hn : 3 ≤ n then
    let M := midCoshProdOp2D ν lam (n - 2) (fun k ↦ lVec ⟨k.1 + 1, by omega⟩) l
    M g t y - M (lemma_1_iOp2D ν lam 0 (lVec ⟨0, by omega⟩) (lVec ⟨n - 1, by omega⟩) g) t y
  else 0

private def lemma_1_ivOp2D (ν lam : ℝ) (n : ℕ) (lVec : Fin n → ℝ) (l : ℝ)
    (g : ℝ → ℝ → ℝ) (t y : ℝ) : ℝ :=
  if _hn : 3 ≤ n then
    let M := midCoshProdOp2D ν lam (n - 2) (fun k ↦ lVec ⟨k.1 + 1, by omega⟩) l
    M g t y - M (lemma_1_i_sinhOp2D ν lam 0 (lVec ⟨0, by omega⟩) (lVec ⟨n - 1, by omega⟩) g) t y
  else 0

private def lemma_1_vOp2D (ν lam : ℝ) (n : ℕ) (lVec : Fin n → ℝ) (l : ℝ)
    (g : ℝ → ℝ → ℝ) (t y : ℝ) : ℝ :=
  if _hn : 2 ≤ n then
    let S : ℝ := (∑ k : Fin (n - 1), lVec ⟨k.1 + 1, by omega⟩) - 2 * l
    let σ : Fin n → ℝ := fun k ↦ if k.1 < n - 1 then -1 else 1
    (2 : ℝ) ^ (n - 1) * multiGeomOp2D ν lam n (fun _ ↦ S / (n : ℝ)) lVec σ g t y -
      (2 : ℝ) ^ (n - 1) *
        multiGeomOp2D ν lam n (fun _ ↦ (S + 2 * lVec ⟨0, by omega⟩) / (n : ℝ)) lVec σ g t y
  else 0

private lemma twoFactor_op2D_spec {ν lam l l₁ l₂ sgn : ℝ} (hν₀ : 0 < ν) (hν₁ : ν ≤ 1 / 2)
    (hlam : 0 < lam) (hl₁_pos : 0 < l₁) (hl₂_pos : 0 < l₂) (hl₁ : l < l₁) (hl₂ : l < l₂)
    (hsgn : |sgn| ≤ 1) :
    IsStrip2DOp ν lam
      (fun g t y ↦ 2 * multiGeomOp2D ν lam 2 (fun _ ↦ l₁ - l) ![l₁, l₂] ![-1, sgn] g t y)
      (fun τ ↦ 2 * multiGeomKernel (1 / 2) 2 (fun _ ↦ l₁ - l) ![l₁, l₂] ![-1, sgn] τ)
      (fun T ↦ 2 * (1 + fracLT ν T / (2 * l₁)) * (1 + fracLT ν T / (2 * l₂)) *
        Real.exp (-2 * fracLambda ν * ((l₁ - l) / T ^ ν) ^ (1 / (1 - ν)))) ∧
    IsStrip2DOp ν lam
      (fun g t y ↦ 2 * multiGeomOp2D ν lam 2 (fun _ ↦ l₂ - l) ![l₁, l₂] ![-1, sgn] g t y)
      (fun τ ↦ 2 * multiGeomKernel (1 / 2) 2 (fun _ ↦ l₂ - l) ![l₁, l₂] ![-1, sgn] τ)
      (fun T ↦ 2 * (1 + fracLT ν T / (2 * l₁)) * (1 + fracLT ν T / (2 * l₂)) *
        Real.exp (-2 * fracLambda ν * ((l₂ - l) / T ^ ν) ^ (1 / (1 - ν)))) := by
  have hb : ∀ k : Fin 2, 0 < (![l₁, l₂] k) := fun k ↦ by fin_cases k <;> assumption
  have hσ : ∀ k : Fin 2, |(![-1, sgn] k : ℝ)| ≤ 1 := fun k ↦ by fin_cases k <;> simp [hsgn]
  have hA := (multiGeomOp2D_const_spec (S := 2 * (l₁ - l)) (m := 2) hν₀ hν₁ hlam (by decide)
    (by linarith) ![l₁, l₂] ![-1, sgn] hb hσ).const_mul 2
  have hB := (multiGeomOp2D_const_spec (S := 2 * (l₂ - l)) (m := 2) hν₀ hν₁ hlam (by decide)
    (by linarith) ![l₁, l₂] ![-1, sgn] hb hσ).const_mul 2
  rw [Nat.cast_ofNat, show (fun _ : Fin 2 ↦ 2 * (l₁ - l) / (2 : ℝ)) = fun _ ↦ l₁ - l by
    ext; ring] at hA
  rw [Nat.cast_ofNat, show (fun _ : Fin 2 ↦ 2 * (l₂ - l) / (2 : ℝ)) = fun _ ↦ l₂ - l by
    ext; ring] at hB
  refine ⟨hA.mono_bound fun {T} _ ↦ ?_, hB.mono_bound fun {T} _ ↦ ?_⟩
  · rw [abs_of_pos two_pos]
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [mul_div_mul_left (l₁ - l) (T ^ ν) two_ne_zero]
    exact le_of_eq (by ring)
  · rw [abs_of_pos two_pos]
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [mul_div_mul_left (l₂ - l) (T ^ ν) two_ne_zero]
    exact le_of_eq (by ring)

private lemma lemma_1_iOp2D_spec {ν lam l l₁ l₂ : ℝ} (hν₀ : 0 < ν) (hν₁ : ν ≤ 1 / 2)
    (hlam : 0 < lam) (hl₁_pos : 0 < l₁) (hl₂_pos : 0 < l₂) (hl₁ : l < l₁) (hl₂ : l < l₂) :
    IsStrip2DOp ν lam (lemma_1_iOp2D ν lam l l₁ l₂) (lemma_1_iKernel (1 / 2) l l₁ l₂)
      (fun T ↦ 2 * (1 + fracLT ν T / (2 * l₁)) * (1 + fracLT ν T / (2 * l₂)) *
        (Real.exp (-2 * fracLambda ν * ((l₁ - l) / T ^ ν) ^ (1 / (1 - ν))) +
          Real.exp (-2 * fracLambda ν * ((l₂ - l) / T ^ ν) ^ (1 / (1 - ν))))) := by
  obtain ⟨hA, hB⟩ := twoFactor_op2D_spec hν₀ hν₁ hlam hl₁_pos hl₂_pos hl₁ hl₂
    (sgn := -1) (by norm_num)
  exact (hA.add hlam hB).mono_bound fun {T} _ ↦ le_of_eq (by ring)

private lemma lemma_1_i_sinhOp2D_spec {ν lam l l₁ l₂ : ℝ} (hν₀ : 0 < ν) (hν₁ : ν ≤ 1 / 2)
    (hlam : 0 < lam) (hl₁_pos : 0 < l₁) (hl₂_pos : 0 < l₂) (hl₁ : l < l₁) (hl₂ : l < l₂) :
    IsStrip2DOp ν lam (lemma_1_i_sinhOp2D ν lam l l₁ l₂) (lemma_1_i_sinhKernel (1 / 2) l l₁ l₂)
      (fun T ↦ 2 * (1 + fracLT ν T / (2 * l₁)) * (1 + fracLT ν T / (2 * l₂)) *
        (Real.exp (-2 * fracLambda ν * ((l₁ - l) / T ^ ν) ^ (1 / (1 - ν))) +
          Real.exp (-2 * fracLambda ν * ((l₂ - l) / T ^ ν) ^ (1 / (1 - ν))))) := by
  obtain ⟨hA, hB⟩ := twoFactor_op2D_spec hν₀ hν₁ hlam hl₁_pos hl₂_pos hl₁ hl₂
    (sgn := 1) (by norm_num)
  exact (hA.sub hlam hB).mono_bound fun {T} _ ↦ le_of_eq (by ring)

private lemma lemma_1_iiOp2D_spec {ν lam l l₁ : ℝ} (hν₀ : 0 < ν) (hν₁ : ν ≤ 1 / 2)
    (hlam : 0 < lam) (hl₁_pos : 0 < l₁) (hl₁ : 2 * l < l₁) :
    IsStrip2DOp ν lam (lemma_1_iiOp2D ν lam l l₁) (lemma_1_iiKernel (1 / 2) l l₁)
      (fun T ↦ 2 * (1 + fracLT ν T / (2 * l₁)) *
        Real.exp (-fracLambda ν * ((l₁ - 2 * l) / T ^ ν) ^ (1 / (1 - ν)))) := by
  refine ((isStrip2DOp_stretchedExpGeom hν₀ hν₁ hlam (by linarith) hl₁_pos
    (by norm_num)).const_mul 2).mono_bound fun {T} _ ↦ ?_
  rw [abs_of_pos two_pos, mul_assoc]

private lemma exp_neg_rpow_le_2d {ν c a₁ a₂ t : ℝ} (hν₁ : ν < 1) (hc : 0 ≤ c)
    (ht : 0 < t) (ha₁ : 0 ≤ a₁) (ha : a₁ ≤ a₂) :
    Real.exp (-c * (a₂ / t ^ ν) ^ (1 / (1 - ν))) ≤
      Real.exp (-c * (a₁ / t ^ ν) ^ (1 / (1 - ν))) := by
  have ht_pos : 0 < t ^ ν := Real.rpow_pos_of_pos ht ν
  have hrpow := Real.rpow_le_rpow (div_nonneg ha₁ ht_pos.le)
    ((div_le_div_iff_of_pos_right ht_pos).mpr ha) (div_nonneg zero_le_one (sub_pos.mpr hν₁).le)
  exact Real.exp_le_exp.mpr (by nlinarith)

private lemma midSubConv_op2D_spec {ν lam l : ℝ} {n : ℕ} (hν₀ : 0 < ν) (hν₁ : ν ≤ 1 / 2)
    (hlam : 0 < lam) (hn : 3 ≤ n) (lVec : Fin n → ℝ) (hl₀ : 0 ≤ l)
    (hl_pos : ∀ k, 0 < lVec k) (hlVec : ∀ k, 2 * l < lVec k)
    {OpR : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ} {R : ℝ → ℝ}
    (hR : IsStrip2DOp ν lam OpR R (fun T ↦
      2 * (1 + fracLT ν T / (2 * lVec ⟨0, by omega⟩)) *
        (1 + fracLT ν T / (2 * lVec ⟨n - 1, by omega⟩)) *
        (Real.exp (-2 * fracLambda ν * ((lVec ⟨0, by omega⟩ - 0) / T ^ ν) ^ (1 / (1 - ν))) +
          Real.exp (-2 * fracLambda ν *
            ((lVec ⟨n - 1, by omega⟩ - 0) / T ^ ν) ^ (1 / (1 - ν)))))) :
    let MOp := midCoshProdOp2D ν lam (n - 2) (fun k ↦ lVec ⟨k.1 + 1, by omega⟩) l
    let MK := midCoshProdKernel (1 / 2) (n - 2) (fun k ↦ lVec ⟨k.1 + 1, by omega⟩) l
    IsStrip2DOp ν lam (fun g t y ↦ MOp g t y - MOp (OpR g) t y)
      (fun τ ↦ MK τ - TauCeti.causalConv MK R τ)
      (fun T ↦ (2 : ℝ) ^ (n - 2) *
        (∏ k : Fin (n - 2), (1 + fracLT ν T / (2 * lVec ⟨k.1 + 1, by omega⟩))) *
        Real.exp (-((n : ℝ) - 2) * fracLambda ν *
          (((∑ k : Fin (n - 2), lVec ⟨k.1 + 1, by omega⟩) - 2 * l) /
            (((n : ℝ) - 2) * T ^ ν)) ^ (1 / (1 - ν))) *
        (1 + 2 * (1 + fracLT ν T / (2 * lVec ⟨0, by omega⟩)) *
          (1 + fracLT ν T / (2 * lVec ⟨n - 1, by omega⟩)) *
          (Real.exp (-2 * fracLambda ν * ((lVec ⟨0, by omega⟩ - l) / T ^ ν) ^ (1 / (1 - ν))) +
            Real.exp (-2 * fracLambda ν *
              ((lVec ⟨n - 1, by omega⟩ - l) / T ^ ν) ^ (1 / (1 - ν)))))) := by
  let b : Fin (n - 2) → ℝ := fun k ↦ lVec ⟨k.1 + 1, by omega⟩
  let S : ℝ := (∑ k : Fin (n - 2), b k) - 2 * l
  have hS : 0 < S := by
    let k0 : Fin (n - 2) := ⟨0, by omega⟩
    have hrest : 0 ≤ ∑ k ∈ Finset.univ.erase k0, b k := Finset.sum_nonneg fun _ _ ↦ (hl_pos _).le
    have hsum := Finset.add_sum_erase Finset.univ b (Finset.mem_univ k0)
    dsimp [S, b] at hsum ⊢; linarith [hlVec ⟨1, by omega⟩, hl₀]
  have hsub_cast : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_ofNat]
  have hM := (multiGeomOp2D_const_spec (S := S) hν₀ hν₁ hlam (by omega : 1 ≤ n - 2) hS b
    (fun _ ↦ -1) (fun _ ↦ hl_pos _) (fun _ ↦ by norm_num)).const_mul ((2 : ℝ) ^ (n - 2))
  refine (hM.sub hlam (hM.comp hlam hR)).mono_bound fun {T} hT ↦ ?_
  rw [abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (n - 2)), hsub_cast]
  have hM_nn : 0 ≤ (2 : ℝ) ^ (n - 2) *
      ((∏ k : Fin (n - 2), (1 + fracLT ν T / (2 * b k))) *
        Real.exp (-((n : ℝ) - 2) * fracLambda ν *
          (S / (((n : ℝ) - 2) * T ^ ν)) ^ (1 / (1 - ν)))) :=
    mul_nonneg (by positivity) (mul_nonneg (Finset.prod_nonneg fun k _ ↦ add_nonneg zero_le_one
      (div_nonneg (fracLT_nonneg hν₀ (by linarith) hT.le)
        (by linarith [hl_pos ⟨k.1 + 1, by omega⟩])))
      (Real.exp_pos _).le)
  have hR_le : 2 * (1 + fracLT ν T / (2 * lVec ⟨0, by omega⟩)) *
        (1 + fracLT ν T / (2 * lVec ⟨n - 1, by omega⟩)) *
        (Real.exp (-2 * fracLambda ν * ((lVec ⟨0, by omega⟩ - 0) / T ^ ν) ^ (1 / (1 - ν))) +
          Real.exp (-2 * fracLambda ν *
            ((lVec ⟨n - 1, by omega⟩ - 0) / T ^ ν) ^ (1 / (1 - ν)))) ≤
      2 * (1 + fracLT ν T / (2 * lVec ⟨0, by omega⟩)) *
        (1 + fracLT ν T / (2 * lVec ⟨n - 1, by omega⟩)) *
        (Real.exp (-2 * fracLambda ν * ((lVec ⟨0, by omega⟩ - l) / T ^ ν) ^ (1 / (1 - ν))) +
          Real.exp (-2 * fracLambda ν *
            ((lVec ⟨n - 1, by omega⟩ - l) / T ^ ν) ^ (1 / (1 - ν)))) := by
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) ?_
    · simpa only [sub_zero, neg_mul] using exp_neg_rpow_le_2d (by linarith)
        (mul_nonneg zero_le_two (fracLambda_pos hν₀ (by linarith)).le) hT
        (by linarith [hlVec ⟨0, by omega⟩]) (sub_le_self _ hl₀)
    · simpa only [sub_zero, neg_mul] using exp_neg_rpow_le_2d (by linarith)
        (mul_nonneg zero_le_two (fracLambda_pos hν₀ (by linarith)).le) hT
        (by linarith [hlVec ⟨n - 1, by omega⟩]) (sub_le_self _ hl₀)
    · exact mul_nonneg (mul_nonneg zero_le_two (add_nonneg zero_le_one
        (div_nonneg (fracLT_nonneg hν₀ (by linarith) hT.le) (by linarith [hl_pos ⟨0, by omega⟩]))))
        (add_nonneg zero_le_one (div_nonneg (fracLT_nonneg hν₀ (by linarith) hT.le)
          (by linarith [hl_pos ⟨n - 1, by omega⟩])))
  calc _ = ((2 : ℝ) ^ (n - 2) * ((∏ k : Fin (n - 2), (1 + fracLT ν T / (2 * b k))) *
          Real.exp (-((n : ℝ) - 2) * fracLambda ν *
            (S / (((n : ℝ) - 2) * T ^ ν)) ^ (1 / (1 - ν))))) *
        (1 + 2 * (1 + fracLT ν T / (2 * lVec ⟨0, by omega⟩)) *
          (1 + fracLT ν T / (2 * lVec ⟨n - 1, by omega⟩)) *
          (Real.exp (-2 * fracLambda ν * ((lVec ⟨0, by omega⟩ - 0) / T ^ ν) ^ (1 / (1 - ν))) +
            Real.exp (-2 * fracLambda ν *
              ((lVec ⟨n - 1, by omega⟩ - 0) / T ^ ν) ^ (1 / (1 - ν))))) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (add_le_add le_rfl hR_le) hM_nn).trans_eq (by ring)

private lemma lemma_1_iiiOp2D_spec {ν lam l : ℝ} {n : ℕ} (hν₀ : 0 < ν) (hν₁ : ν ≤ 1 / 2)
    (hlam : 0 < lam) (hn : 3 ≤ n) (lVec : Fin n → ℝ) (hl₀ : 0 ≤ l)
    (hl_pos : ∀ k, 0 < lVec k) (hlVec : ∀ k, 2 * l < lVec k) :
    IsStrip2DOp ν lam (lemma_1_iiiOp2D ν lam n lVec l) (lemma_1_iiiKernel (1 / 2) n lVec l)
      (fun T ↦ (2 : ℝ) ^ (n - 2) *
        (∏ k : Fin (n - 2), (1 + fracLT ν T / (2 * lVec ⟨k.1 + 1, by omega⟩))) *
        Real.exp (-((n : ℝ) - 2) * fracLambda ν *
          (((∑ k : Fin (n - 2), lVec ⟨k.1 + 1, by omega⟩) - 2 * l) /
            (((n : ℝ) - 2) * T ^ ν)) ^ (1 / (1 - ν))) *
        (1 + 2 * (1 + fracLT ν T / (2 * lVec ⟨0, by omega⟩)) *
          (1 + fracLT ν T / (2 * lVec ⟨n - 1, by omega⟩)) *
          (Real.exp (-2 * fracLambda ν * ((lVec ⟨0, by omega⟩ - l) / T ^ ν) ^ (1 / (1 - ν))) +
            Real.exp (-2 * fracLambda ν *
              ((lVec ⟨n - 1, by omega⟩ - l) / T ^ ν) ^ (1 / (1 - ν)))))) := by
  have hop : lemma_1_iiiOp2D ν lam n lVec l = fun g t y ↦
      midCoshProdOp2D ν lam (n - 2) (fun k ↦ lVec ⟨k.1 + 1, by omega⟩) l g t y -
        midCoshProdOp2D ν lam (n - 2) (fun k ↦ lVec ⟨k.1 + 1, by omega⟩) l
          (lemma_1_iOp2D ν lam 0 (lVec ⟨0, by omega⟩) (lVec ⟨n - 1, by omega⟩) g) t y :=
    funext fun g ↦ funext₂ fun t y ↦ by rw [lemma_1_iiiOp2D, dite_eq_left hn]
  rw [hop, funext (lemma_1_iiiKernel_of_three_le (1 / 2) hn lVec l)]
  exact midSubConv_op2D_spec hν₀ hν₁ hlam hn lVec hl₀ hl_pos hlVec
    (lemma_1_iOp2D_spec hν₀ hν₁ hlam (hl_pos _) (hl_pos _) (hl_pos _) (hl_pos _))

private lemma lemma_1_ivOp2D_spec {ν lam l : ℝ} {n : ℕ} (hν₀ : 0 < ν) (hν₁ : ν ≤ 1 / 2)
    (hlam : 0 < lam) (hn : 3 ≤ n) (lVec : Fin n → ℝ) (hl₀ : 0 ≤ l)
    (hl_pos : ∀ k, 0 < lVec k) (hlVec : ∀ k, 2 * l < lVec k) :
    IsStrip2DOp ν lam (lemma_1_ivOp2D ν lam n lVec l) (lemma_1_ivKernel (1 / 2) n lVec l)
      (fun T ↦ (2 : ℝ) ^ (n - 2) *
        (∏ k : Fin (n - 2), (1 + fracLT ν T / (2 * lVec ⟨k.1 + 1, by omega⟩))) *
        Real.exp (-((n : ℝ) - 2) * fracLambda ν *
          (((∑ k : Fin (n - 2), lVec ⟨k.1 + 1, by omega⟩) - 2 * l) /
            (((n : ℝ) - 2) * T ^ ν)) ^ (1 / (1 - ν))) *
        (1 + 2 * (1 + fracLT ν T / (2 * lVec ⟨0, by omega⟩)) *
          (1 + fracLT ν T / (2 * lVec ⟨n - 1, by omega⟩)) *
          (Real.exp (-2 * fracLambda ν * ((lVec ⟨0, by omega⟩ - l) / T ^ ν) ^ (1 / (1 - ν))) +
            Real.exp (-2 * fracLambda ν *
              ((lVec ⟨n - 1, by omega⟩ - l) / T ^ ν) ^ (1 / (1 - ν)))))) := by
  have hop : lemma_1_ivOp2D ν lam n lVec l = fun g t y ↦
      midCoshProdOp2D ν lam (n - 2) (fun k ↦ lVec ⟨k.1 + 1, by omega⟩) l g t y -
        midCoshProdOp2D ν lam (n - 2) (fun k ↦ lVec ⟨k.1 + 1, by omega⟩) l
          (lemma_1_i_sinhOp2D ν lam 0 (lVec ⟨0, by omega⟩) (lVec ⟨n - 1, by omega⟩) g) t y :=
    funext fun g ↦ funext₂ fun t y ↦ by rw [lemma_1_ivOp2D, dite_eq_left hn]
  rw [hop, funext (lemma_1_ivKernel_of_three_le (1 / 2) hn lVec l)]
  exact midSubConv_op2D_spec hν₀ hν₁ hlam hn lVec hl₀ hl_pos hlVec
    (lemma_1_i_sinhOp2D_spec hν₀ hν₁ hlam (hl_pos _) (hl_pos _) (hl_pos _) (hl_pos _))

private lemma lemma_1_vOp2D_spec {ν lam l : ℝ} {n : ℕ} (hν₀ : 0 < ν) (hν₁ : ν ≤ 1 / 2)
    (hlam : 0 < lam) (hn : 2 ≤ n) (lVec : Fin n → ℝ) (_hl₀ : 0 ≤ l)
    (hl_pos : ∀ k, 0 < lVec k) (hlVec : ∀ k, 2 * l < lVec k) :
    IsStrip2DOp ν lam (lemma_1_vOp2D ν lam n lVec l) (lemma_1_vKernel (1 / 2) n lVec l)
      (fun T ↦ (2 : ℝ) ^ n * (∏ k : Fin n, (1 + fracLT ν T / (2 * lVec k))) *
        Real.exp (-(n : ℝ) * fracLambda ν *
          (((∑ k : Fin (n - 1), lVec ⟨k.1 + 1, by omega⟩) - 2 * l) /
            ((n : ℝ) * T ^ ν)) ^ (1 / (1 - ν)))) := by
  let S : ℝ := (∑ k : Fin (n - 1), lVec ⟨k.1 + 1, by omega⟩) - 2 * l
  let σ : Fin n → ℝ := fun k ↦ if k.1 < n - 1 then -1 else 1
  have hS : 0 < S := by
    let k0 : Fin (n - 1) := ⟨0, by omega⟩
    have hrest : 0 ≤ ∑ k ∈ Finset.univ.erase k0, lVec ⟨k.1 + 1, by omega⟩ :=
      Finset.sum_nonneg fun _ _ ↦ (hl_pos _).le
    have hsum := Finset.add_sum_erase Finset.univ
      (fun k : Fin (n - 1) ↦ lVec ⟨k.1 + 1, by omega⟩) (Finset.mem_univ k0)
    dsimp [S]; linarith [hlVec ⟨1, by omega⟩]
  have hS' : 0 < S + 2 * lVec ⟨0, by omega⟩ := by linarith [hl_pos ⟨0, by omega⟩]
  have hσ : ∀ k : Fin n, |σ k| ≤ 1 := fun k ↦ by dsimp [σ]; split_ifs <;> norm_num
  have h₁ := (multiGeomOp2D_const_spec (S := S) hν₀ hν₁ hlam (by omega) hS lVec σ
    hl_pos hσ).const_mul ((2 : ℝ) ^ (n - 1))
  have h₂ := (multiGeomOp2D_const_spec (S := S + 2 * lVec ⟨0, by omega⟩) hν₀ hν₁ hlam
    (by omega) hS' lVec σ hl_pos hσ).const_mul ((2 : ℝ) ^ (n - 1))
  have hop : lemma_1_vOp2D ν lam n lVec l = fun g t y ↦
      (2 : ℝ) ^ (n - 1) * multiGeomOp2D ν lam n (fun _ ↦ S / (n : ℝ)) lVec σ g t y -
        (2 : ℝ) ^ (n - 1) *
          multiGeomOp2D ν lam n (fun _ ↦ (S + 2 * lVec ⟨0, by omega⟩) / (n : ℝ)) lVec σ g t y :=
    funext fun g ↦ funext₂ fun t y ↦ by rw [lemma_1_vOp2D, dite_eq_left hn]
  rw [hop, funext (lemma_1_vKernel_of_two_le (1 / 2) hn lVec l)]
  refine (h₁.sub hlam h₂).mono_bound fun {T} hT ↦ ?_
  rw [abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (n - 1))]
  have hn_pos : (0 : ℝ) < n := by positivity
  have hexp_le : Real.exp (-(n : ℝ) * fracLambda ν *
        ((S + 2 * lVec ⟨0, by omega⟩) / ((n : ℝ) * T ^ ν)) ^ (1 / (1 - ν))) ≤
      Real.exp (-(n : ℝ) * fracLambda ν * (S / ((n : ℝ) * T ^ ν)) ^ (1 / (1 - ν))) := by
    simpa only [div_div, mul_comm (T ^ ν) (n : ℝ), neg_mul] using
      exp_neg_rpow_le_2d (by linarith)
        (mul_nonneg hn_pos.le (fracLambda_pos hν₀ (by linarith)).le) hT
        (div_nonneg hS.le hn_pos.le)
        ((div_le_div_iff_of_pos_right hn_pos).mpr (by linarith [hl_pos ⟨0, by omega⟩]))
  have hP_nn : 0 ≤ (2 : ℝ) ^ (n - 1) * ∏ k : Fin n, (1 + fracLT ν T / (2 * lVec k)) :=
    mul_nonneg (by positivity) (Finset.prod_nonneg fun k _ ↦ add_nonneg zero_le_one
      (div_nonneg (fracLT_nonneg hν₀ (by linarith) hT.le) (by linarith [hl_pos k])))
  have hpow2 : (2 : ℝ) ^ (n - 1) + (2 : ℝ) ^ (n - 1) = (2 : ℝ) ^ n := by
    conv_rhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
    ring
  calc _ = ((2 : ℝ) ^ (n - 1) * ∏ k : Fin n, (1 + fracLT ν T / (2 * lVec k))) *
          (Real.exp (-(n : ℝ) * fracLambda ν * (S / ((n : ℝ) * T ^ ν)) ^ (1 / (1 - ν))) +
            Real.exp (-(n : ℝ) * fracLambda ν *
              ((S + 2 * lVec ⟨0, by omega⟩) / ((n : ℝ) * T ^ ν)) ^ (1 / (1 - ν)))) := by ring
    _ ≤ ((2 : ℝ) ^ (n - 1) * ∏ k : Fin n, (1 + fracLT ν T / (2 * lVec k))) *
          (2 * Real.exp (-(n : ℝ) * fracLambda ν * (S / ((n : ℝ) * T ^ ν)) ^ (1 / (1 - ν)))) :=
        mul_le_mul_of_nonneg_left (by linarith) hP_nn
    _ = _ := by
        rw [show ((2 : ℝ) ^ (n - 1) * ∏ k : Fin n, (1 + fracLT ν T / (2 * lVec k))) *
          (2 * Real.exp (-(n : ℝ) * fracLambda ν * (S / ((n : ℝ) * T ^ ν)) ^ (1 / (1 - ν)))) =
          ((2 : ℝ) ^ (n - 1) + (2 : ℝ) ^ (n - 1)) *
            (∏ k : Fin n, (1 + fracLT ν T / (2 * lVec k))) *
            Real.exp (-(n : ℝ) * fracLambda ν * (S / ((n : ℝ) * T ^ ν)) ^ (1 / (1 - ν))) by ring,
          hpow2]

end Strip2DMultiGeom

/-! ### 4. 2D DNWR Iterates `dnwrStep2D`, `dnwrIter2D`, and Repaired 2D Convergence -/

namespace SplitParams

section SubConvergence2D

variable {mL mR : ℕ}

private def ρOptLeftRowShiftOp2D (p : SplitParams mL mR) (ν lam l : ℝ)
    (i : Fin mL) (j : Fin (mL + mR)) (g : ℝ → ℝ → ℝ) (t y : ℝ) : ℝ :=
  let iI := ifaceL mL mR i
  if j.1 = i.1 then
    if i.1 + 1 < mL then
      p.θStar iI * Real.sqrt (p.κ ⟨i.1 + 1, by omega⟩ / p.κ ⟨i.1, by omega⟩) *
        lemma_1_iOp2D ν lam l (p.h ⟨i.1, by omega⟩) (p.h ⟨i.1 + 1, by omega⟩) g t y
    else
      p.θStar iI * Real.sqrt (p.κ (subMid mL mR) / p.κ ⟨i.1, by omega⟩) *
        lemma_1_i_sinhOp2D ν lam l (p.h ⟨i.1, by omega⟩) (p.h (subMid mL mR)) g t y
  else if i.1 = j.1 + 1 then
    p.θStar iI * lemma_1_iiOp2D ν lam l (p.h ⟨i.1, by omega⟩) g t y
  else if _ : i.1 < j.1 ∧ j.1 + 1 < mL then
    -(p.θStar iI * Real.sqrt (p.κ ⟨j.1 + 1, by omega⟩ / p.κ ⟨i.1, by omega⟩)) *
      lemma_1_iiiOp2D ν lam (j.1 + 2 - i.1) (fun k ↦ p.h ⟨i.1 + k.1, by omega⟩) l g t y
  else if _ : i.1 < j.1 ∧ j.1 = mL - 1 then
    -(p.θStar iI * Real.sqrt (p.κ (subMid mL mR) / p.κ ⟨i.1, by omega⟩)) *
      lemma_1_ivOp2D ν lam (mL + 1 - i.1) (fun k ↦ p.h ⟨i.1 + k.1, by omega⟩) l g t y
  else if j.1 = mL then
    p.θStar iI * Real.sqrt (p.κ (subMid mL mR) / p.κ ⟨i.1, by omega⟩) *
      lemma_1_vOp2D ν lam (mL + 1 - i.1) (fun k ↦ p.h ⟨i.1 + k.1, by omega⟩) l g t y
  else 0

/-- Exponentially shifted 2D DNWR artificial-interface transfer operator for shift `l ≥ 0`
(`Proof_DNWR2D.tex:68-71`). -/
def ρOptShiftOp2D (p : SplitParams mL mR) (ν lam l : ℝ)
    (i j : Fin (mL + mR)) (g : ℝ → ℝ → ℝ) (t y : ℝ) : ℝ :=
  if hi : i.1 < mL then p.ρOptLeftRowShiftOp2D ν lam l ⟨i.1, hi⟩ j g t y
  else p.reflect.ρOptLeftRowShiftOp2D ν lam l
    ⟨mL + mR - 1 - i.1, by omega⟩ ⟨mL + mR - 1 - j.1, by omega⟩ g t y

/-- Unshifted 2D DNWR artificial-interface transfer operator (`l = 0`). -/
def ρOptOp2D (p : SplitParams mL mR) (ν lam : ℝ)
    (i j : Fin (mL + mR)) (g : ℝ → ℝ → ℝ) (t y : ℝ) : ℝ :=
  p.ρOptShiftOp2D ν lam 0 i j g t y

theorem ρOptOp2D_def (p : SplitParams mL mR) (ν lam : ℝ)
    (i j : Fin (mL + mR)) (g : ℝ → ℝ → ℝ) (t y : ℝ) :
    p.ρOptOp2D ν lam i j g t y = p.ρOptShiftOp2D ν lam 0 i j g t y := by rfl

private lemma isStrip2DOp_ρOptLeftRowShiftOp2D (p : SplitParams mL mR) {ν lam l : ℝ}
    (hν₀ : 0 < ν) (hν₁ : ν ≤ 1 / 2) (hlam : 0 < lam) (hl₀ : 0 ≤ l) (hlh : ∀ r, 2 * l < p.h r)
    (i : Fin mL) (j : Fin (mL + mR)) :
    IsStrip2DOp ν lam (p.ρOptLeftRowShiftOp2D ν lam l i j)
      (p.ρOptShiftKernel (1 / 2) l (ifaceL mL mR i) j)
      (fun T ↦ p.waveEntryBoundLeft ν T l i j) := by
  have hl_lt : ∀ r, l < p.h r := fun r ↦ by linarith [hlh r]
  have hθ_nn : 0 ≤ p.θStar (ifaceL mL mR i) := (p.θStar_pos _).le
  by_cases hji : j.1 = i.1
  · by_cases hi1 : i.1 + 1 < mL
    · have hc := (lemma_1_iOp2D_spec hν₀ hν₁ hlam (p.h_pos ⟨i.1, by omega⟩)
        (p.h_pos ⟨i.1 + 1, by omega⟩) (hl_lt ⟨i.1, by omega⟩)
        (hl_lt ⟨i.1 + 1, by omega⟩)).const_mul
        (p.θStar (ifaceL mL mR i) * Real.sqrt (p.κ ⟨i.1 + 1, by omega⟩ / p.κ ⟨i.1, by omega⟩))
      have hop : p.ρOptLeftRowShiftOp2D ν lam l i j = fun g t y ↦
          p.θStar (ifaceL mL mR i) * Real.sqrt (p.κ ⟨i.1 + 1, by omega⟩ / p.κ ⟨i.1, by omega⟩) *
            lemma_1_iOp2D ν lam l (p.h ⟨i.1, by omega⟩) (p.h ⟨i.1 + 1, by omega⟩) g t y :=
        funext fun _ ↦ funext₂ fun _ _ ↦ by
          change ite _ _ _ = _; rw [ite_eq_left hji, ite_eq_left hi1]
      have hk : p.ρOptShiftKernel (1 / 2) l (ifaceL mL mR i) j = fun τ ↦
          p.θStar (ifaceL mL mR i) * Real.sqrt (p.κ ⟨i.1 + 1, by omega⟩ / p.κ ⟨i.1, by omega⟩) *
            lemma_1_iKernel (1 / 2) l (p.h ⟨i.1, by omega⟩) (p.h ⟨i.1 + 1, by omega⟩) τ :=
        funext fun _ ↦ by
          rw [p.ρOptShiftKernel_left_apply]; dsimp only; rw [ite_eq_left hji, ite_eq_left hi1]
      rw [hop, hk]
      refine hc.mono_bound fun {T} _ ↦ ?_
      rw [waveEntryBoundLeft_def, ite_eq_left hji, dite_eq_left hi1,
        abs_of_nonneg (mul_nonneg hθ_nn (Real.sqrt_nonneg _))]
    · have hc := (lemma_1_i_sinhOp2D_spec hν₀ hν₁ hlam (p.h_pos ⟨i.1, by omega⟩)
        (p.h_pos (subMid mL mR)) (hl_lt ⟨i.1, by omega⟩) (hl_lt (subMid mL mR))).const_mul
        (p.θStar (ifaceL mL mR i) * Real.sqrt (p.κ (subMid mL mR) / p.κ ⟨i.1, by omega⟩))
      have hop : p.ρOptLeftRowShiftOp2D ν lam l i j = fun g t y ↦
          p.θStar (ifaceL mL mR i) * Real.sqrt (p.κ (subMid mL mR) / p.κ ⟨i.1, by omega⟩) *
            lemma_1_i_sinhOp2D ν lam l (p.h ⟨i.1, by omega⟩) (p.h (subMid mL mR)) g t y :=
        funext fun _ ↦ funext₂ fun _ _ ↦ by
          change ite _ _ _ = _; rw [ite_eq_left hji, ite_eq_right hi1]
      have hk : p.ρOptShiftKernel (1 / 2) l (ifaceL mL mR i) j = fun τ ↦
          p.θStar (ifaceL mL mR i) * Real.sqrt (p.κ (subMid mL mR) / p.κ ⟨i.1, by omega⟩) *
            lemma_1_i_sinhKernel (1 / 2) l (p.h ⟨i.1, by omega⟩) (p.h (subMid mL mR)) τ :=
        funext fun _ ↦ by
          rw [p.ρOptShiftKernel_left_apply]; dsimp only; rw [ite_eq_left hji, ite_eq_right hi1]
      rw [hop, hk]
      refine hc.mono_bound fun {T} _ ↦ ?_
      rw [waveEntryBoundLeft_def, ite_eq_left hji, dite_eq_right hi1,
        abs_of_nonneg (mul_nonneg hθ_nn (Real.sqrt_nonneg _))]
  · by_cases hstep : i.1 = j.1 + 1
    · have hc := (lemma_1_iiOp2D_spec hν₀ hν₁ hlam (p.h_pos ⟨i.1, by omega⟩)
        (hlh ⟨i.1, by omega⟩)).const_mul (p.θStar (ifaceL mL mR i))
      have hop : p.ρOptLeftRowShiftOp2D ν lam l i j = fun g t y ↦
          p.θStar (ifaceL mL mR i) * lemma_1_iiOp2D ν lam l (p.h ⟨i.1, by omega⟩) g t y :=
        funext fun _ ↦ funext₂ fun _ _ ↦ by
          change ite _ _ _ = _; rw [ite_eq_right hji, ite_eq_left hstep]
      have hk : p.ρOptShiftKernel (1 / 2) l (ifaceL mL mR i) j = fun τ ↦
          p.θStar (ifaceL mL mR i) * lemma_1_iiKernel (1 / 2) l (p.h ⟨i.1, by omega⟩) τ :=
        funext fun _ ↦ by
          rw [p.ρOptShiftKernel_left_apply]; dsimp only; rw [ite_eq_right hji, ite_eq_left hstep]
      rw [hop, hk]
      refine hc.mono_bound fun {T} _ ↦ ?_
      rw [waveEntryBoundLeft_def, ite_eq_right hji, ite_eq_left hstep, abs_of_nonneg hθ_nn]
    · by_cases h3 : i.1 < j.1 ∧ j.1 + 1 < mL
      · have hn : 3 ≤ j.1 + 2 - i.1 := by omega
        have hc := (lemma_1_iiiOp2D_spec hν₀ hν₁ hlam hn (fun k ↦ p.h ⟨i.1 + k.1, by omega⟩)
          hl₀ (fun _ ↦ p.h_pos _) (fun _ ↦ hlh _)).const_mul
          (-(p.θStar (ifaceL mL mR i) *
            Real.sqrt (p.κ ⟨j.1 + 1, by omega⟩ / p.κ ⟨i.1, by omega⟩)))
        have hop : p.ρOptLeftRowShiftOp2D ν lam l i j = fun g t y ↦
            -(p.θStar (ifaceL mL mR i) *
              Real.sqrt (p.κ ⟨j.1 + 1, by omega⟩ / p.κ ⟨i.1, by omega⟩)) *
              lemma_1_iiiOp2D ν lam (j.1 + 2 - i.1)
                (fun k ↦ p.h ⟨i.1 + k.1, by omega⟩) l g t y :=
          funext fun _ ↦ funext₂ fun _ _ ↦ by
            change ite _ _ _ = _; rw [ite_eq_right hji, ite_eq_right hstep, dite_eq_left h3]
        have hk : p.ρOptShiftKernel (1 / 2) l (ifaceL mL mR i) j = fun τ ↦
            -(p.θStar (ifaceL mL mR i) *
              Real.sqrt (p.κ ⟨j.1 + 1, by omega⟩ / p.κ ⟨i.1, by omega⟩)) *
              lemma_1_iiiKernel (1 / 2) (j.1 + 2 - i.1)
                (fun k ↦ p.h ⟨i.1 + k.1, by omega⟩) l τ :=
          funext fun _ ↦ by
            rw [p.ρOptShiftKernel_left_apply]; dsimp only
            rw [ite_eq_right hji, ite_eq_right hstep, dite_eq_left h3]
        rw [hop, hk]
        refine hc.mono_bound fun {T} _ ↦ ?_
        rw [waveEntryBoundLeft_def, ite_eq_right hji, ite_eq_right hstep, dite_eq_left h3,
          abs_neg, abs_of_nonneg (mul_nonneg hθ_nn (Real.sqrt_nonneg _))]
        refine mul_le_mul_of_nonneg_left (le_of_eq ?_) (mul_nonneg hθ_nn (Real.sqrt_nonneg _))
        have hd : j.1 + 2 - i.1 - 2 = j.1 - i.1 := by omega
        have hcast : ((j.1 + 2 - i.1 : ℕ) : ℝ) - 2 = ((j.1 - i.1 : ℕ) : ℝ) := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
            ← Nat.cast_sub (by omega : 2 ≤ j.1 + 2 - i.1), hd]
        have h0 : (⟨i.1 + (⟨0, by omega⟩ : Fin (j.1 + 2 - i.1)).1, by omega⟩ :
            Fin (mL + 1 + mR)) = ⟨i.1, by omega⟩ := Fin.ext rfl
        have hlast : (⟨i.1 + (⟨j.1 + 2 - i.1 - 1, by omega⟩ : Fin (j.1 + 2 - i.1)).1,
            by omega⟩ : Fin (mL + 1 + mR)) = ⟨j.1 + 1, by omega⟩ := by ext; dsimp; omega
        have hprod_eq : (∏ k : Fin (j.1 + 2 - i.1 - 2),
            (1 + fracLT ν T / (2 * p.h ⟨i.1 + (⟨k.1 + 1, by omega⟩ : Fin (j.1 + 2 - i.1)).1,
              by omega⟩))) =
            ∏ k : Fin (j.1 - i.1), (1 + fracLT ν T / (2 * p.h ⟨i.1 + k.1 + 1, by omega⟩)) :=
          Fintype.prod_equiv (finCongr hd) _ _ fun _ ↦
            congrArg (fun r ↦ 1 + fracLT ν T / (2 * p.h r)) (Fin.ext (by dsimp; omega))
        have hsum_eq : (∑ k : Fin (j.1 + 2 - i.1 - 2),
            p.h ⟨i.1 + (⟨k.1 + 1, by omega⟩ : Fin (j.1 + 2 - i.1)).1, by omega⟩) =
            ∑ k : Fin (j.1 - i.1), p.h ⟨i.1 + k.1 + 1, by omega⟩ :=
          Fintype.sum_equiv (finCongr hd) _ _ fun _ ↦ congrArg p.h (Fin.ext (by dsimp; omega))
        have hpow : (2 : ℝ) ^ (j.1 + 2 - i.1 - 2) = 2 ^ (j.1 - i.1) := by rw [hd]
        rw [hpow, hcast, h0, hlast, hprod_eq, hsum_eq]
      · by_cases h4 : i.1 < j.1 ∧ j.1 = mL - 1
        · have hn : 3 ≤ mL + 1 - i.1 := by omega
          have hc := (lemma_1_ivOp2D_spec hν₀ hν₁ hlam hn (fun k ↦ p.h ⟨i.1 + k.1, by omega⟩)
            hl₀ (fun _ ↦ p.h_pos _) (fun _ ↦ hlh _)).const_mul
            (-(p.θStar (ifaceL mL mR i) *
              Real.sqrt (p.κ (subMid mL mR) / p.κ ⟨i.1, by omega⟩)))
          have hop : p.ρOptLeftRowShiftOp2D ν lam l i j = fun g t y ↦
              -(p.θStar (ifaceL mL mR i) *
                Real.sqrt (p.κ (subMid mL mR) / p.κ ⟨i.1, by omega⟩)) *
                lemma_1_ivOp2D ν lam (mL + 1 - i.1)
                  (fun k ↦ p.h ⟨i.1 + k.1, by omega⟩) l g t y :=
            funext fun _ ↦ funext₂ fun _ _ ↦ by
              change ite _ _ _ = _
              rw [ite_eq_right hji, ite_eq_right hstep, dite_eq_right h3, dite_eq_left h4]
          have hk : p.ρOptShiftKernel (1 / 2) l (ifaceL mL mR i) j = fun τ ↦
              -(p.θStar (ifaceL mL mR i) *
                Real.sqrt (p.κ (subMid mL mR) / p.κ ⟨i.1, by omega⟩)) *
                lemma_1_ivKernel (1 / 2) (mL + 1 - i.1)
                  (fun k ↦ p.h ⟨i.1 + k.1, by omega⟩) l τ :=
            funext fun _ ↦ by
              rw [p.ρOptShiftKernel_left_apply]; dsimp only
              rw [ite_eq_right hji, ite_eq_right hstep, dite_eq_right h3, dite_eq_left h4]
          rw [hop, hk]
          refine hc.mono_bound fun {T} _ ↦ ?_
          rw [waveEntryBoundLeft_def, ite_eq_right hji, ite_eq_right hstep, dite_eq_right h3,
            dite_eq_left h4, abs_neg, abs_of_nonneg (mul_nonneg hθ_nn (Real.sqrt_nonneg _))]
          refine mul_le_mul_of_nonneg_left (le_of_eq ?_) (mul_nonneg hθ_nn (Real.sqrt_nonneg _))
          have hd : mL + 1 - i.1 - 2 = mL - 1 - i.1 := by omega
          have hcast : ((mL + 1 - i.1 : ℕ) : ℝ) - 2 = ((mL - 1 - i.1 : ℕ) : ℝ) := by
            rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
              ← Nat.cast_sub (by omega : 2 ≤ mL + 1 - i.1), hd]
          have h0 : (⟨i.1 + (⟨0, by omega⟩ : Fin (mL + 1 - i.1)).1, by omega⟩ :
              Fin (mL + 1 + mR)) = ⟨i.1, by omega⟩ := Fin.ext rfl
          have hlast : (⟨i.1 + (⟨mL + 1 - i.1 - 1, by omega⟩ : Fin (mL + 1 - i.1)).1,
              by omega⟩ : Fin (mL + 1 + mR)) = subMid mL mR := by
            ext; change i.1 + (mL + 1 - i.1 - 1) = mL; omega
          have hprod_eq : (∏ k : Fin (mL + 1 - i.1 - 2),
              (1 + fracLT ν T / (2 * p.h ⟨i.1 + (⟨k.1 + 1, by omega⟩ : Fin (mL + 1 - i.1)).1,
                by omega⟩))) =
              ∏ k : Fin (mL - 1 - i.1), (1 + fracLT ν T / (2 * p.h ⟨i.1 + k.1 + 1, by omega⟩)) :=
            Fintype.prod_equiv (finCongr hd) _ _ fun _ ↦
              congrArg (fun r ↦ 1 + fracLT ν T / (2 * p.h r)) (Fin.ext (by dsimp; omega))
          have hsum_eq : (∑ k : Fin (mL + 1 - i.1 - 2),
              p.h ⟨i.1 + (⟨k.1 + 1, by omega⟩ : Fin (mL + 1 - i.1)).1, by omega⟩) =
              ∑ k : Fin (mL - 1 - i.1), p.h ⟨i.1 + k.1 + 1, by omega⟩ :=
            Fintype.sum_equiv (finCongr hd) _ _ fun _ ↦ congrArg p.h (Fin.ext (by dsimp; omega))
          have hpow : (2 : ℝ) ^ (mL + 1 - i.1 - 2) = 2 ^ (mL - 1 - i.1) := by rw [hd]
          rw [hpow, hcast, h0, hlast, hprod_eq, hsum_eq]
        · by_cases h5 : j.1 = mL
          · have hm : 2 ≤ mL + 1 - i.1 := by omega
            have hc := (lemma_1_vOp2D_spec hν₀ hν₁ hlam hm (fun k ↦ p.h ⟨i.1 + k.1, by omega⟩)
              hl₀ (fun _ ↦ p.h_pos _) (fun _ ↦ hlh _)).const_mul
              (p.θStar (ifaceL mL mR i) * Real.sqrt (p.κ (subMid mL mR) / p.κ ⟨i.1, by omega⟩))
            have hop : p.ρOptLeftRowShiftOp2D ν lam l i j = fun g t y ↦
                p.θStar (ifaceL mL mR i) * Real.sqrt (p.κ (subMid mL mR) / p.κ ⟨i.1, by omega⟩) *
                  lemma_1_vOp2D ν lam (mL + 1 - i.1)
                    (fun k ↦ p.h ⟨i.1 + k.1, by omega⟩) l g t y :=
              funext fun _ ↦ funext₂ fun _ _ ↦ by
                change ite _ _ _ = _
                rw [ite_eq_right hji, ite_eq_right hstep, dite_eq_right h3, dite_eq_right h4,
                  ite_eq_left h5]
            have hk : p.ρOptShiftKernel (1 / 2) l (ifaceL mL mR i) j = fun τ ↦
                p.θStar (ifaceL mL mR i) * Real.sqrt (p.κ (subMid mL mR) / p.κ ⟨i.1, by omega⟩) *
                  lemma_1_vKernel (1 / 2) (mL + 1 - i.1)
                    (fun k ↦ p.h ⟨i.1 + k.1, by omega⟩) l τ :=
              funext fun _ ↦ by
                rw [p.ρOptShiftKernel_left_apply]; dsimp only
                rw [ite_eq_right hji, ite_eq_right hstep, dite_eq_right h3, dite_eq_right h4,
                  ite_eq_left h5]
            rw [hop, hk]
            refine hc.mono_bound fun {T} _ ↦ ?_
            rw [waveEntryBoundLeft_def, ite_eq_right hji, ite_eq_right hstep, dite_eq_right h3,
              dite_eq_right h4, ite_eq_left h5,
              abs_of_nonneg (mul_nonneg hθ_nn (Real.sqrt_nonneg _))]
            refine mul_le_mul_of_nonneg_left (le_of_eq ?_) (mul_nonneg hθ_nn (Real.sqrt_nonneg _))
            have hd : mL + 1 - i.1 - 1 = mL - i.1 := by omega
            have hsum_eq : (∑ k : Fin (mL + 1 - i.1 - 1),
                p.h ⟨i.1 + (⟨k.1 + 1, by omega⟩ : Fin (mL + 1 - i.1)).1, by omega⟩) =
                ∑ k : Fin (mL - i.1), p.h ⟨i.1 + k.1 + 1, by omega⟩ :=
              Fintype.sum_equiv (finCongr hd) _ _ fun _ ↦ congrArg p.h (Fin.ext (by dsimp; omega))
            rw [hsum_eq]
          · have hop : p.ρOptLeftRowShiftOp2D ν lam l i j = fun _ _ _ ↦ 0 :=
              funext fun _ ↦ funext₂ fun _ _ ↦ by
                change ite _ _ _ = _
                rw [ite_eq_right hji, ite_eq_right hstep, dite_eq_right h3, dite_eq_right h4,
                  ite_eq_right h5]
            have hk : p.ρOptShiftKernel (1 / 2) l (ifaceL mL mR i) j = fun _ ↦ 0 :=
              funext fun _ ↦ by
                rw [p.ρOptShiftKernel_left_apply]; dsimp only
                rw [ite_eq_right hji, ite_eq_right hstep, dite_eq_right h3, dite_eq_right h4,
                  ite_eq_right h5]
            rw [hop, hk]
            refine (isStrip2DOp_zero ν lam).mono_bound fun {T} _ ↦ ?_
            rw [waveEntryBoundLeft_def, ite_eq_right hji, ite_eq_right hstep, dite_eq_right h3,
              dite_eq_right h4, ite_eq_right h5]

private lemma isStrip2DOp_ρOptShiftOp2D (p : SplitParams mL mR) {ν lam l : ℝ}
    (hν₀ : 0 < ν) (hν₁ : ν ≤ 1 / 2) (hlam : 0 < lam) (hl₀ : 0 ≤ l) (hlh : ∀ r, 2 * l < p.h r)
    (i j : Fin (mL + mR)) :
    IsStrip2DOp ν lam (p.ρOptShiftOp2D ν lam l i j)
      (p.ρOptShiftKernel (1 / 2) l i j) (fun T ↦ p.waveEntryBound ν T l i j) := by
  by_cases hi : i.1 < mL
  · have hop : p.ρOptShiftOp2D ν lam l i j = p.ρOptLeftRowShiftOp2D ν lam l ⟨i.1, hi⟩ j :=
      funext fun _ ↦ funext₂ fun _ _ ↦ by rw [ρOptShiftOp2D, dite_eq_left hi]
    have hieq : ifaceL mL mR ⟨i.1, hi⟩ = i := Fin.ext rfl
    have hspec := p.isStrip2DOp_ρOptLeftRowShiftOp2D hν₀ hν₁ hlam hl₀ hlh ⟨i.1, hi⟩ j
    rw [hieq] at hspec
    rw [hop]
    refine hspec.mono_bound fun {T} _ ↦ ?_
    rw [waveEntryBound_def, dite_eq_left hi]
  · have hop : p.ρOptShiftOp2D ν lam l i j = p.reflect.ρOptLeftRowShiftOp2D ν lam l
        ⟨mL + mR - 1 - i.1, by omega⟩ ⟨mL + mR - 1 - j.1, by omega⟩ :=
      funext fun _ ↦ funext₂ fun _ _ ↦ by rw [ρOptShiftOp2D, dite_eq_right hi]
    have hieq : ifaceL mR mL ⟨mL + mR - 1 - i.1, by omega⟩ = ⟨mL + mR - 1 - i.1, by omega⟩ :=
      Fin.ext rfl
    have hspec := p.reflect.isStrip2DOp_ρOptLeftRowShiftOp2D hν₀ hν₁ hlam hl₀
      (fun r ↦ by rw [p.reflect_h]; exact hlh _)
      ⟨mL + mR - 1 - i.1, by omega⟩ ⟨mL + mR - 1 - j.1, by omega⟩
    rw [hieq] at hspec
    rw [hop, p.ρOptShiftKernel_reflect_symm]
    refine hspec.mono_bound fun {T} _ ↦ ?_
    rw [waveEntryBound_def, dite_eq_right hi]

/-- One step of the exponentially shifted 2D DNWR recurrence (`Proof_DNWR2D.tex:69-71`). -/
def dnwrShiftStep2D (p : SplitParams mL mR) (ν lam l : ℝ)
    (vPrev : Fin (mL + mR) → ℝ → ℝ → ℝ) (i : Fin (mL + mR)) (t y : ℝ) : ℝ :=
  ∑ j : Fin (mL + mR), p.ρOptShiftOp2D ν lam l i j (vPrev j) t y

theorem dnwrShiftStep2D_def (p : SplitParams mL mR) (ν lam l : ℝ)
    (vPrev : Fin (mL + mR) → ℝ → ℝ → ℝ) (i : Fin (mL + mR)) (t y : ℝ) :
    p.dnwrShiftStep2D ν lam l vPrev i t y =
      ∑ j : Fin (mL + mR), p.ρOptShiftOp2D ν lam l i j (vPrev j) t y := by rfl

/-- Shifted 2D DNWR artificial-interface iterate sequence `v^{(k)}`. -/
def dnwrShiftIter2D (p : SplitParams mL mR) (ν lam l : ℝ)
    (v₀ : Fin (mL + mR) → ℝ → ℝ → ℝ) : ℕ → Fin (mL + mR) → ℝ → ℝ → ℝ
  | 0 => v₀
  | k + 1 => p.dnwrShiftStep2D ν lam l (p.dnwrShiftIter2D ν lam l v₀ k)

@[simp]
theorem dnwrShiftIter2D_zero (p : SplitParams mL mR) (ν lam l : ℝ)
    (v₀ : Fin (mL + mR) → ℝ → ℝ → ℝ) : p.dnwrShiftIter2D ν lam l v₀ 0 = v₀ := by rfl

@[simp]
theorem dnwrShiftIter2D_succ (p : SplitParams mL mR) (ν lam l : ℝ)
    (v₀ : Fin (mL + mR) → ℝ → ℝ → ℝ) (k : ℕ) :
    p.dnwrShiftIter2D ν lam l v₀ (k + 1) =
      p.dnwrShiftStep2D ν lam l (p.dnwrShiftIter2D ν lam l v₀ k) := by rfl

/-- One step of the unshifted space-time 2D DNWR recurrence realizing `\eqref{proof10}`
(`Proof_DNWR2D.tex:3-6`). -/
def dnwrStep2D (p : SplitParams mL mR) (ν lam : ℝ)
    (wPrev : Fin (mL + mR) → ℝ → ℝ → ℝ) (i : Fin (mL + mR)) (t y : ℝ) : ℝ :=
  p.dnwrShiftStep2D ν lam 0 wPrev i t y

theorem dnwrStep2D_def (p : SplitParams mL mR) (ν lam : ℝ)
    (wPrev : Fin (mL + mR) → ℝ → ℝ → ℝ) (i : Fin (mL + mR)) (t y : ℝ) :
    p.dnwrStep2D ν lam wPrev i t y =
      ∑ j : Fin (mL + mR), p.ρOptOp2D ν lam i j (wPrev j) t y := by rfl

/-- Space-time 2D DNWR artificial-interface error iterate sequence `w^{(k)}` starting from `w₀`. -/
def dnwrIter2D (p : SplitParams mL mR) (ν lam : ℝ)
    (w₀ : Fin (mL + mR) → ℝ → ℝ → ℝ) : ℕ → Fin (mL + mR) → ℝ → ℝ → ℝ :=
  p.dnwrShiftIter2D ν lam 0 w₀

@[simp]
theorem dnwrIter2D_zero (p : SplitParams mL mR) (ν lam : ℝ)
    (w₀ : Fin (mL + mR) → ℝ → ℝ → ℝ) : p.dnwrIter2D ν lam w₀ 0 = w₀ := by rfl

@[simp]
theorem dnwrIter2D_succ (p : SplitParams mL mR) (ν lam : ℝ)
    (w₀ : Fin (mL + mR) → ℝ → ℝ → ℝ) (k : ℕ) :
    p.dnwrIter2D ν lam w₀ (k + 1) = p.dnwrStep2D ν lam (p.dnwrIter2D ν lam w₀ k) := by rfl

private lemma memLp_and_bound_dnwrShiftStep2D (p : SplitParams mL mR) {ν lam T l : ℝ}
    (hν₀ : 0 < ν) (hν₁ : ν ≤ 1 / 2) (hlam : 0 < lam) (hT : 0 < T)
    (hl₀ : 0 ≤ l) (hlh : ∀ r, 2 * l < p.h r)
    {vPrev : Fin (mL + mR) → ℝ → ℝ → ℝ}
    (hvPrev : ∀ j, MemLp (Function.uncurry (vPrev j)) ⊤ (volume.restrict (Ioc 0 T ×ˢ Ioc 0 π)))
    (i : Fin (mL + mR)) :
    MemLp (Function.uncurry (p.dnwrShiftStep2D ν lam l vPrev i)) ⊤
      (volume.restrict (Ioc 0 T ×ˢ Ioc 0 π)) ∧
    linftyStripNorm T (p.dnwrShiftStep2D ν lam l vPrev i) ≤
      (∑ j : Fin (mL + mR), p.waveEntryBound ν T l i j) *
        Finset.univ.sup' p.ifaceNonempty (fun j ↦ linftyStripNorm T (vPrev j)) := by
  let M := Finset.univ.sup' p.ifaceNonempty (fun j ↦ linftyStripNorm T (vPrev j))
  have hterm := fun j ↦ (p.isStrip2DOp_ρOptShiftOp2D hν₀ hν₁ hlam hl₀ hlh i j).memLp_bound
    hT (hvPrev j)
  have hsum : ∀ S : Finset (Fin (mL + mR)),
      MemLp (Function.uncurry (fun t y ↦ ∑ j ∈ S, p.ρOptShiftOp2D ν lam l i j (vPrev j) t y)) ⊤
        (volume.restrict (Ioc 0 T ×ˢ Ioc 0 π)) ∧
      linftyStripNorm T (fun t y ↦ ∑ j ∈ S, p.ρOptShiftOp2D ν lam l i j (vPrev j) t y) ≤
        (∑ j ∈ S, p.waveEntryBound ν T l i j) * M := fun S ↦ by
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, zero_mul]
      exact ⟨MemLp.zero, linftyStripNorm_le_of_ae_le le_rfl (ae_of_all _ fun _ ↦ by simp)⟩
    | insert a S ha ih =>
      have hfn : (fun t y ↦ ∑ j ∈ insert a S, p.ρOptShiftOp2D ν lam l i j (vPrev j) t y) =
          fun t y ↦ p.ρOptShiftOp2D ν lam l i a (vPrev a) t y +
            ∑ j ∈ S, p.ρOptShiftOp2D ν lam l i j (vPrev j) t y :=
        funext₂ fun _ _ ↦ Finset.sum_insert ha
      have hfn_u : Function.uncurry
          (fun t y ↦ ∑ j ∈ insert a S, p.ρOptShiftOp2D ν lam l i j (vPrev j) t y) =
          Function.uncurry (p.ρOptShiftOp2D ν lam l i a (vPrev a)) +
            Function.uncurry (fun t y ↦ ∑ j ∈ S, p.ρOptShiftOp2D ν lam l i j (vPrev j) t y) :=
        funext fun ⟨_, _⟩ ↦ Finset.sum_insert ha
      refine ⟨hfn_u ▸ (hterm a).1.add ih.1, ?_⟩
      rw [hfn, Finset.sum_insert ha]
      have ha_le : linftyStripNorm T (p.ρOptShiftOp2D ν lam l i a (vPrev a)) ≤
          p.waveEntryBound ν T l i a * M :=
        (hterm a).2.trans (mul_le_mul_of_nonneg_left
          (Finset.le_sup' (fun j ↦ linftyStripNorm T (vPrev j)) (Finset.mem_univ a))
          ((p.isStrip2DOp_ρOptShiftOp2D hν₀ hν₁ hlam hl₀ hlh i a).bound_nonneg hT))
      exact (linftyStripNorm_add_le (hterm a).1 ih.1).trans
        ((add_le_add ha_le ih.2).trans_eq (add_mul _ _ _).symm)
  exact hsum Finset.univ

/-- Strip $L^\infty$ invariance of `dnwrIter2D` on `(0, T] × (0, π]`. -/
theorem memLp_dnwrIter2D (p : SplitParams mL mR) {ν lam T : ℝ}
    (hν₀ : 0 < ν) (hν₁ : ν ≤ 1 / 2) (hlam : 0 < lam) (hT : 0 < T)
    {w₀ : Fin (mL + mR) → ℝ → ℝ → ℝ}
    (hw₀ : ∀ j, MemLp (Function.uncurry (w₀ j)) ⊤ (volume.restrict (Ioc 0 T ×ˢ Ioc 0 π))) :
    ∀ k i, MemLp (Function.uncurry (p.dnwrIter2D ν lam w₀ k i)) ⊤
      (volume.restrict (Ioc 0 T ×ˢ Ioc 0 π)) := by
  intro k
  induction k with
  | zero => exact hw₀
  | succ k ih =>
    intro i; rw [dnwrIter2D_succ, show p.dnwrStep2D ν lam = p.dnwrShiftStep2D ν lam 0 from rfl]
    exact (p.memLp_and_bound_dnwrShiftStep2D hν₀ hν₁ hlam hT le_rfl
      (fun r ↦ by linarith [p.h_pos r]) ih i).1

private lemma linftyStripNorm_dnwrShiftIter2D_le (p : SplitParams mL mR) {ν lam T h : ℝ}
    (hν₀ : 0 < ν) (hν₁ : ν ≤ 1 / 2) (hlam : 0 < lam) (hT : 0 < T)
    (hh₀ : 0 < h) (hh : ∀ r, 2 * h < p.h r)
    {v₀ : Fin (mL + mR) → ℝ → ℝ → ℝ}
    (hv₀ : ∀ j, MemLp (Function.uncurry (v₀ j)) ⊤ (volume.restrict (Ioc 0 T ×ˢ Ioc 0 π)))
    (k : ℕ) :
    (∀ i, MemLp (Function.uncurry (p.dnwrShiftIter2D ν lam h v₀ k i)) ⊤
      (volume.restrict (Ioc 0 T ×ˢ Ioc 0 π))) ∧
    Finset.univ.sup' p.ifaceNonempty
      (fun i ↦ linftyStripNorm T (p.dnwrShiftIter2D ν lam h v₀ k i)) ≤
      (p.waveInfNorm ν T h) ^ k *
        Finset.univ.sup' p.ifaceNonempty (fun j ↦ linftyStripNorm T (v₀ j)) := by
  induction k with
  | zero => exact ⟨hv₀, by simp [dnwrShiftIter2D_zero]⟩
  | succ k ih =>
    have hstep := fun i ↦ p.memLp_and_bound_dnwrShiftStep2D hν₀ hν₁ hlam hT hh₀.le hh ih.1 i
    refine ⟨fun i ↦ (hstep i).1, Finset.sup'_le p.ifaceNonempty _ fun i _ ↦ ?_⟩
    rw [dnwrShiftIter2D_succ]
    have hrow : (∑ j : Fin (mL + mR), p.waveEntryBound ν T h i j) ≤ p.waveInfNorm ν T h := by
      rw [p.waveInfNorm_def]
      exact (Finset.sum_le_sum fun j _ ↦
        p.waveEntryBound_le_upper hν₀ (by linarith) hT hh₀ hh i j).trans
        (Finset.le_sup' (fun r ↦ ∑ j : Fin (mL + mR), p.waveEntryUpper ν T h r j)
          (Finset.mem_univ i))
    have hsup_nn : 0 ≤ Finset.univ.sup' p.ifaceNonempty
        (fun j ↦ linftyStripNorm T (p.dnwrShiftIter2D ν lam h v₀ k j)) :=
      (linftyStripNorm_nonneg T _).trans
        (Finset.le_sup' (fun j ↦ linftyStripNorm T (p.dnwrShiftIter2D ν lam h v₀ k j))
          (Finset.mem_univ i))
    calc linftyStripNorm T (p.dnwrShiftStep2D ν lam h (p.dnwrShiftIter2D ν lam h v₀ k) i)
        ≤ p.waveInfNorm ν T h * Finset.univ.sup' p.ifaceNonempty
            (fun j ↦ linftyStripNorm T (p.dnwrShiftIter2D ν lam h v₀ k j)) :=
          (hstep i).2.trans (mul_le_mul_of_nonneg_right hrow hsup_nn)
      _ ≤ p.waveInfNorm ν T h * ((p.waveInfNorm ν T h) ^ k *
            Finset.univ.sup' p.ifaceNonempty (fun j ↦ linftyStripNorm T (v₀ j))) :=
          mul_le_mul_of_nonneg_left ih.2 (p.waveInfNorm_nonneg hν₀ (by linarith) hT hh₀)
      _ = (p.waveInfNorm ν T h) ^ (k + 1) *
            Finset.univ.sup' p.ifaceNonempty (fun j ↦ linftyStripNorm T (v₀ j)) := by
          rw [pow_succ']; ring

private lemma isSubexpStrip_finsetSum {ι : Type*} (S : Finset ι) {F : ι → ℝ → ℝ → ℝ}
    (hF : ∀ j ∈ S, IsSubexpStrip (F j)) :
    IsSubexpStrip (fun t y ↦ ∑ j ∈ S, F j t y) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact isSubexpStrip_zero
  | insert a S ha ih =>
    have heq : (fun t y ↦ ∑ j ∈ insert a S, F j t y) =
        fun t y ↦ F a t y + ∑ j ∈ S, F j t y := funext₂ fun _ _ ↦ Finset.sum_insert ha
    rw [heq]
    exact (hF a (Finset.mem_insert_self a S)).add
      (ih fun j hj ↦ hF j (Finset.mem_insert_of_mem hj))

private lemma realLaplace_sineCoeff_finsetSum {ι : Type*} (S : Finset ι) {F : ι → ℝ → ℝ → ℝ}
    (hF : ∀ j ∈ S, IsSubexpStrip (F j)) {s : ℝ} (hs : 0 < s) (n : ℕ) :
    realLaplace (sineCoeff (fun t y ↦ ∑ j ∈ S, F j t y) n) s =
      ∑ j ∈ S, realLaplace (sineCoeff (F j) n) s := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have hz : sineCoeff (fun _ _ : ℝ ↦ ∑ _j ∈ (∅ : Finset ι), (0 : ℝ)) n = fun _ ↦ 0 :=
      funext fun _ ↦ by simp [sineCoeff_def]
    simp [sineCoeff_def, realLaplace_def]
  | insert a S ha ih =>
    have ha_sub := hF a (Finset.mem_insert_self a S)
    have hS_sub := isSubexpStrip_finsetSum S fun j hj ↦ hF j (Finset.mem_insert_of_mem hj)
    have hsc : sineCoeff (fun t y ↦ ∑ j ∈ insert a S, F j t y) n =
        fun t ↦ sineCoeff (F a) n t + sineCoeff (fun t y ↦ ∑ j ∈ S, F j t y) n t :=
      funext fun t ↦ by
        have hsin_m : AEStronglyMeasurable (fun y : ℝ ↦ Real.sin (((n + 1 : ℕ) : ℝ) * y))
            (volume.restrict (Ioc 0 π)) :=
          Continuous.aestronglyMeasurable (by fun_prop)
        have hi₁ : IntegrableOn (fun y ↦ F a t y * Real.sin (((n + 1 : ℕ) : ℝ) * y))
            (Ioc 0 π) volume :=
          (ha_sub.integrableOn_slice t).norm.mono'
            ((ha_sub.integrableOn_slice t).aestronglyMeasurable.mul hsin_m)
            (ae_restrict_of_forall_mem measurableSet_Ioc fun y _ ↦ by
              change |F a t y * Real.sin (((n + 1 : ℕ) : ℝ) * y)| ≤ |F a t y|
              rw [abs_mul]
              exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _))
        have hi₂ : IntegrableOn (fun y ↦ (∑ j ∈ S, F j t y) * Real.sin (((n + 1 : ℕ) : ℝ) * y))
            (Ioc 0 π) volume :=
          (hS_sub.integrableOn_slice t).norm.mono'
            ((hS_sub.integrableOn_slice t).aestronglyMeasurable.mul hsin_m)
            (ae_restrict_of_forall_mem measurableSet_Ioc fun y _ ↦ by
              change |(∑ j ∈ S, F j t y) * Real.sin (((n + 1 : ℕ) : ℝ) * y)| ≤ |∑ j ∈ S, F j t y|
              rw [abs_mul]
              exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _))
        rw [sineCoeff_def, sineCoeff_def, sineCoeff_def, ← mul_add, ← integral_add hi₁ hi₂]
        congr 1; exact setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by
          rw [Finset.sum_insert ha, add_mul]
    have hl₁ : IntegrableOn (fun t ↦ Real.exp (-s * t) * sineCoeff (F a) n t) (Ioi 0) volume :=
      (ha_sub.integrableOn_exp_neg_mul_sineCoeff hs n).congr_fun
        (fun _ _ ↦ by dsimp only; rw [← neg_mul]) measurableSet_Ioi
    have hl₂ : IntegrableOn
        (fun t ↦ Real.exp (-s * t) * sineCoeff (fun t y ↦ ∑ j ∈ S, F j t y) n t) (Ioi 0) volume :=
      (hS_sub.integrableOn_exp_neg_mul_sineCoeff hs n).congr_fun
        (fun _ _ ↦ by dsimp only; rw [← neg_mul]) measurableSet_Ioi
    rw [hsc, realLaplace_def, show (fun t ↦ Real.exp (-s * t) *
        (sineCoeff (F a) n t + sineCoeff (fun t y ↦ ∑ j ∈ S, F j t y) n t)) =
        fun t ↦ Real.exp (-s * t) * sineCoeff (F a) n t +
          Real.exp (-s * t) * sineCoeff (fun t y ↦ ∑ j ∈ S, F j t y) n t from
        funext fun _ ↦ mul_add _ _ _, integral_add hl₁ hl₂, ← realLaplace_def, ← realLaplace_def,
      Finset.sum_insert ha, ih (fun j hj ↦ hF j (Finset.mem_insert_of_mem hj))]

private lemma subexp_and_laplace_dnwrShiftStep2D (p : SplitParams mL mR) {ν lam l : ℝ}
    (hν₀ : 0 < ν) (hν₁ : ν ≤ 1 / 2) (hlam : 0 < lam) (hl₀ : 0 ≤ l) (hlh : ∀ r, 2 * l < p.h r)
    {vPrev : Fin (mL + mR) → ℝ → ℝ → ℝ} (hvPrev : ∀ j, IsSubexpStrip (vPrev j))
    (i : Fin (mL + mR)) :
    IsSubexpStrip (p.dnwrShiftStep2D ν lam l vPrev i) ∧
    ∀ {s : ℝ}, 0 < s → ∀ n : ℕ,
      let ω := Real.sqrt (s ^ (2 * ν) + lam * ((n + 1 : ℕ) : ℝ) ^ 2)
      ((realLaplace (sineCoeff (p.dnwrShiftStep2D ν lam l vPrev i) n) s : ℝ) : ℂ) =
        Complex.exp ((2 * l * ω : ℝ) : ℂ) *
          (p.ρHatOpt (ω : ℂ)).mulVec
            (fun j ↦ (realLaplace (sineCoeff (vPrev j) n) s : ℂ)) i := by
  have hterm := fun j ↦ (p.isStrip2DOp_ρOptShiftOp2D hν₀ hν₁ hlam hl₀ hlh i j)
  have hsub : IsSubexpStrip (p.dnwrShiftStep2D ν lam l vPrev i) :=
    isSubexpStrip_finsetSum Finset.univ fun j _ ↦ (hterm j).subexp (hvPrev j)
  refine ⟨hsub, fun {s} hs n ↦ ?_⟩
  dsimp only
  let u := s ^ (2 * ν) + lam * ((n + 1 : ℕ) : ℝ) ^ 2
  have hu : 0 < u := by positivity
  have hsqrt : u ^ (1 / 2 : ℝ) = Real.sqrt u := (Real.sqrt_eq_rpow u).symm
  have hcpow : (u : ℂ) ^ ((1 / 2 : ℝ) : ℂ) = ((Real.sqrt u : ℝ) : ℂ) := by
    rw [← Complex.ofReal_cpow hu.le (1 / 2 : ℝ), hsqrt]
  rw [show p.dnwrShiftStep2D ν lam l vPrev i =
      fun t y ↦ ∑ j : Fin (mL + mR), p.ρOptShiftOp2D ν lam l i j (vPrev j) t y from rfl,
    realLaplace_sineCoeff_finsetSum Finset.univ (fun j _ ↦ (hterm j).subexp (hvPrev j)) hs n,
    Complex.ofReal_sum, Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [(hterm j).laplace_eq (hvPrev j) hs n, Complex.ofReal_mul,
    p.ofReal_realLaplace_ρOptShiftKernel (by norm_num) (by norm_num) hl₀ hlh i j hu]
  dsimp only [u] at hsqrt hcpow ⊢
  rw [hsqrt, hcpow, mul_assoc]

/-- **Joint Laplace--Fourier sine recurrence `\eqref{proof10}`** (`Proof_DNWR2D.tex:3-6`):
for any `wPrev` in `L^∞((0, T] × (0, π])` clamped outside `(0, T] × (0, π]`, one step of
`dnwrStep2D` multiplies the transformed interface vector by `p.ρHatOpt (√(s^{2ν} + lam (n+1)²))`. -/
theorem ofReal_realLaplace_sineCoeff_dnwrStep2D (p : SplitParams mL mR) {ν lam T s : ℝ}
    (hν₀ : 0 < ν) (hν₁ : ν ≤ 1 / 2) (hlam : 0 < lam) (hs : 0 < s)
    {wPrev : Fin (mL + mR) → ℝ → ℝ → ℝ}
    (hw_meas : ∀ j, Measurable (Function.uncurry (wPrev j)))
    (hw_zero : ∀ j t y, (t, y) ∉ Ioc 0 T ×ˢ Ioc 0 π → wPrev j t y = 0)
    (hw_bd : ∀ j, ∃ M ≥ 0, ∀ t y, |wPrev j t y| ≤ M)
    (i : Fin (mL + mR)) (n : ℕ) :
    let ω := Real.sqrt (s ^ (2 * ν) + lam * ((n + 1 : ℕ) : ℝ) ^ 2)
    ((realLaplace (sineCoeff (p.dnwrStep2D ν lam wPrev i) n) s : ℝ) : ℂ) =
      (p.ρHatOpt (ω : ℂ)).mulVec
        (fun j ↦ (realLaplace (sineCoeff (wPrev j) n) s : ℂ)) i := by
  have hw_sub : ∀ j, IsSubexpStrip (wPrev j) := fun j ↦ by
    obtain ⟨M, hM_nn, hM⟩ := hw_bd j
    exact ⟨hw_meas j,
      fun t ht y ↦ hw_zero j t y fun h ↦ absurd (h.1.1.trans_le ht) (lt_irrefl 0),
      fun ε hε ↦ ⟨M, hM_nn, fun t ht y _ ↦
        (hM t y).trans (le_mul_of_one_le_right hM_nn (Real.one_le_exp (by positivity)))⟩⟩
  have h := (p.subexp_and_laplace_dnwrShiftStep2D hν₀ hν₁ hlam le_rfl
    (fun r ↦ by linarith [p.h_pos r]) hw_sub i).2 hs n
  dsimp only at h ⊢
  rw [mul_zero, zero_mul, Complex.ofReal_zero, Complex.exp_zero, one_mul] at h
  exact h

private lemma subexp_and_laplace_dnwrShiftIter2D (p : SplitParams mL mR) {ν lam l : ℝ}
    (hν₀ : 0 < ν) (hν₁ : ν ≤ 1 / 2) (hlam : 0 < lam) (hl₀ : 0 ≤ l) (hlh : ∀ r, 2 * l < p.h r)
    {v₀ : Fin (mL + mR) → ℝ → ℝ → ℝ} (hv₀ : ∀ j, IsSubexpStrip (v₀ j)) (k : ℕ) :
    (∀ i, IsSubexpStrip (p.dnwrShiftIter2D ν lam l v₀ k i)) ∧
    ∀ i, ∀ {s : ℝ}, 0 < s → ∀ n : ℕ,
      let ω := Real.sqrt (s ^ (2 * ν) + lam * ((n + 1 : ℕ) : ℝ) ^ 2)
      ((realLaplace (sineCoeff (p.dnwrShiftIter2D ν lam l v₀ k i) n) s : ℝ) : ℂ) =
        Complex.exp ((2 * (k : ℝ) * l * ω : ℝ) : ℂ) *
          (((p.ρHatOpt (ω : ℂ)) ^ k).mulVec
            (fun j ↦ (realLaplace (sineCoeff (v₀ j) n) s : ℂ)) i) := by
  induction k with
  | zero =>
    refine ⟨hv₀, fun i {s} _ n ↦ ?_⟩
    dsimp only
    rw [p.dnwrShiftIter2D_zero, Nat.cast_zero, mul_zero, zero_mul, zero_mul,
      Complex.ofReal_zero, Complex.exp_zero, one_mul, pow_zero, Matrix.one_mulVec]
  | succ k ih =>
    have hstep := fun i ↦ p.subexp_and_laplace_dnwrShiftStep2D hν₀ hν₁ hlam hl₀ hlh ih.1 i
    refine ⟨fun i ↦ (hstep i).1, fun i {s} hs n ↦ ?_⟩
    dsimp only
    let ω := Real.sqrt (s ^ (2 * ν) + lam * ((n + 1 : ℕ) : ℝ) ^ 2)
    let wHat₀ : Fin (mL + mR) → ℂ := fun j ↦ (realLaplace (sineCoeff (v₀ j) n) s : ℂ)
    rw [p.dnwrShiftIter2D_succ, (hstep i).2 hs n]
    have hvec : (fun j ↦ (realLaplace (sineCoeff (p.dnwrShiftIter2D ν lam l v₀ k j) n) s : ℂ)) =
        Complex.exp ((2 * (k : ℝ) * l * ω : ℝ) : ℂ) • (((p.ρHatOpt (ω : ℂ)) ^ k).mulVec wHat₀) :=
      funext fun j ↦ ih.2 j hs n
    rw [hvec, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← Complex.exp_add,
      Matrix.mulVec_mulVec, ← pow_succ']
    congr 2; dsimp only [ω]; push_cast; ring

private lemma dnwrIter2D_congr_ae (p : SplitParams mL mR) {ν lam T : ℝ}
    (hν₀ : 0 < ν) (hν₁ : ν ≤ 1 / 2) (hlam : 0 < lam) (hT : 0 < T)
    {w₀ w₀' : Fin (mL + mR) → ℝ → ℝ → ℝ}
    (hw₀ : ∀ j, MemLp (Function.uncurry (w₀ j)) ⊤ (volume.restrict (Ioc 0 T ×ˢ Ioc 0 π)))
    (hw₀' : ∀ j, MemLp (Function.uncurry (w₀' j)) ⊤ (volume.restrict (Ioc 0 T ×ˢ Ioc 0 π)))
    (hae : ∀ j, Function.uncurry (w₀ j) =ᵐ[volume.restrict (Ioc 0 T ×ˢ Ioc 0 π)]
      Function.uncurry (w₀' j)) :
    ∀ k i, Function.uncurry (p.dnwrIter2D ν lam w₀ k i) =ᵐ[volume.restrict (Ioc 0 T ×ˢ Ioc 0 π)]
      Function.uncurry (p.dnwrIter2D ν lam w₀' k i) := by
  have hlh0 : ∀ r, 2 * (0 : ℝ) < p.h r := fun r ↦ by linarith [p.h_pos r]
  intro k
  induction k with
  | zero => exact hae
  | succ k ih =>
    intro i
    have hm₁ := p.memLp_dnwrIter2D hν₀ hν₁ hlam hT hw₀ k
    have hm₂ := p.memLp_dnwrIter2D hν₀ hν₁ hlam hT hw₀' k
    have hterm : ∀ j : Fin (mL + mR),
        Function.uncurry (p.ρOptShiftOp2D ν lam 0 i j (p.dnwrIter2D ν lam w₀ k j)) =ᵐ[
          volume.restrict (Ioc 0 T ×ˢ Ioc 0 π)]
        Function.uncurry (p.ρOptShiftOp2D ν lam 0 i j (p.dnwrIter2D ν lam w₀' k j)) :=
      fun j ↦ (p.isStrip2DOp_ρOptShiftOp2D hν₀ hν₁ hlam le_rfl hlh0 i j).congr_ae
        hT (hm₁ j) (hm₂ j) (ih j)
    have hall := eventually_all.mpr hterm
    filter_upwards [hall] with q hq
    change ∑ j : Fin (mL + mR), p.ρOptShiftOp2D ν lam 0 i j (p.dnwrIter2D ν lam w₀ k j) q.1 q.2 =
      ∑ j : Fin (mL + mR), p.ρOptShiftOp2D ν lam 0 i j (p.dnwrIter2D ν lam w₀' k j) q.1 q.2
    exact Finset.sum_congr rfl fun j _ ↦ hq j

/-- **Repaired 2D Sub-Diffusion DNWR Convergence Theorem (`0 < ν ≤ 1 / 2`)** for any shift
`0 < h` satisfying `∀ r, 2 * h < p.h r` (`Proof_DNWR2D.tex:58-86`). -/
theorem dnwr_sub_convergence_2d_of_shift (p : SplitParams mL mR) {ν lam T h : ℝ}
    (hν₀ : 0 < ν) (hν₁ : ν ≤ 1 / 2) (hlam : 0 < lam) (hT : 0 < T)
    (hh₀ : 0 < h) (hh : ∀ r, 2 * h < p.h r)
    {w₀ : Fin (mL + mR) → ℝ → ℝ → ℝ}
    (hw₀ : ∀ j, MemLp (Function.uncurry (w₀ j)) ⊤ (volume.restrict (Ioc 0 T ×ˢ Ioc 0 π)))
    (k : ℕ) :
    let A := fracLambda ν * (2 * h / T ^ ν) ^ (1 / (1 - ν))
    let d := p.waveInfNorm ν T h
    Finset.univ.sup' p.ifaceNonempty (fun i ↦ linftyStripNorm T (p.dnwrIter2D ν lam w₀ k i)) ≤
      d ^ k * Real.exp (-A * (k : ℝ) ^ (1 / (1 - ν))) *
        Finset.univ.sup' p.ifaceNonempty (fun j ↦ linftyStripNorm T (w₀ j)) := by
  dsimp only
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hpos : (0 : ℝ) < (1 - ν)⁻¹ := inv_pos.mpr (sub_pos.mpr (by linarith))
    simp only [Nat.cast_zero, one_div, Real.zero_rpow hpos.ne', mul_zero, Real.exp_zero,
      pow_zero, one_mul, dnwrIter2D_zero]
    exact le_rfl
  · let w₀' : Fin (mL + mR) → ℝ → ℝ → ℝ := fun j t y ↦
      if (t, y) ∈ Ioc 0 T ×ˢ Ioc 0 π then (exists_clampStrip (hw₀ j)).choose t y else 0
    have hw₀'_ae : ∀ j, Function.uncurry (w₀ j) =ᵐ[volume.restrict (Ioc 0 T ×ˢ Ioc 0 π)]
        Function.uncurry (w₀' j) := fun j ↦ by
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc),
        (exists_clampStrip (hw₀ j)).choose_spec.2.1] with q hq hcl
      change Function.uncurry (w₀ j) q =
        if q ∈ Ioc 0 T ×ˢ Ioc 0 π then (exists_clampStrip (hw₀ j)).choose q.1 q.2 else 0
      rw [ite_eq_left hq]; exact hcl
    have hw₀'_mem : ∀ j, MemLp (Function.uncurry (w₀' j)) ⊤
        (volume.restrict (Ioc 0 T ×ˢ Ioc 0 π)) := fun j ↦ (hw₀ j).ae_eq (hw₀'_ae j)
    have hw₀'_sub : ∀ j, IsSubexpStrip (w₀' j) := fun j ↦
      ⟨Measurable.ite (measurableSet_Ioc.prod measurableSet_Ioc)
          (exists_clampStrip (hw₀ j)).choose_spec.1 measurable_const,
        fun t ht y ↦ ite_eq_right fun h ↦ absurd (h.1.1.trans_le ht) (lt_irrefl 0),
        fun ε hε ↦ ⟨linftyStripNorm T (w₀ j), linftyStripNorm_nonneg T (w₀ j), fun t ht y _ ↦ by
          dsimp only [w₀']; split_ifs with h
          · exact ((exists_clampStrip (hw₀ j)).choose_spec.2.2 t y).trans
              (le_mul_of_one_le_right (linftyStripNorm_nonneg T (w₀ j))
                (Real.one_le_exp (by positivity)))
          · rw [abs_zero]
            exact mul_nonneg (linftyStripNorm_nonneg T (w₀ j)) (Real.exp_pos _).le⟩⟩
    have hnorm_w₀ : ∀ j, linftyStripNorm T (w₀' j) = linftyStripNorm T (w₀ j) := fun j ↦ by
      rw [linftyStripNorm_def, linftyStripNorm_def, eLpNorm_congr_ae (hw₀'_ae j).symm]
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
    have h2kh : 0 < 2 * (k : ℝ) * h := by positivity
    have h0_iter := p.subexp_and_laplace_dnwrShiftIter2D hν₀ hν₁ hlam le_rfl
      (fun r ↦ by linarith [p.h_pos r]) hw₀'_sub k
    have hh_iter := p.subexp_and_laplace_dnwrShiftIter2D hν₀ hν₁ hlam hh₀.le hh hw₀'_sub k
    have hexp_op := isStrip2DOp_heatExpOp hν₀ hν₁ hlam h2kh
    refine Finset.sup'_le p.ifaceNonempty _ fun i _ ↦ ?_
    have hae_intertwine : Function.uncurry (p.dnwrIter2D ν lam w₀' k i) =ᵐ[
        volume.restrict (Ioc 0 T ×ˢ Ioc 0 π)]
        Function.uncurry (heatExpOp ν lam (2 * (k : ℝ) * h)
          (p.dnwrShiftIter2D ν lam h w₀' k i)) := by
      refine eq_ae_strip_of_realLaplace_sineCoeff_eq hT (h0_iter.1 i)
        (hexp_op.subexp (hh_iter.1 i)) fun s hs n ↦ ?_
      let u := s ^ (2 * ν) + lam * ((n + 1 : ℕ) : ℝ) ^ 2
      have hu : 0 < u := by positivity
      let ω := Real.sqrt u
      have hsd_lap : realLaplace (stableSubDensity 1 (2 * (k : ℝ) * h)) u =
          Real.exp (-(2 * (k : ℝ) * h * ω)) := by
        rw [realLaplace_def, show (∫ τ in Ioi (0 : ℝ), Real.exp (-u * τ) *
          stableSubDensity 1 (2 * (k : ℝ) * h) τ) =
          ∫ τ in Ioi (0 : ℝ), Real.exp (-(u * τ)) * stableSubDensity 1 (2 * (k : ℝ) * h) τ from
          setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by rw [neg_mul],
          laplace_stableSubDensity one_pos (by norm_num) h2kh hu.le, ← Real.sqrt_eq_rpow]
      apply Complex.ofReal_injective
      rw [show p.dnwrIter2D ν lam w₀' k i = p.dnwrShiftIter2D ν lam 0 w₀' k i from rfl,
        h0_iter.2 i hs n, hexp_op.laplace_eq (hh_iter.1 i) hs n]
      conv_rhs =>
        rw [Complex.ofReal_mul, hh_iter.2 i hs n,
          show s ^ (2 * ν) + lam * ((n + 1 : ℕ) : ℝ) ^ 2 = u from rfl,
          hsd_lap, Complex.ofReal_exp, ← mul_assoc, ← Complex.exp_add]
      dsimp only [ω, u]
      have hz0 : ((2 * (k : ℝ) * 0 * Real.sqrt (s ^ (2 * ν) + lam * ((n + 1 : ℕ) : ℝ) ^ 2) :
          ℝ) : ℂ) = 0 := by push_cast; ring
      have hzh : ((-(2 * (k : ℝ) * h *
          Real.sqrt (s ^ (2 * ν) + lam * ((n + 1 : ℕ) : ℝ) ^ 2)) : ℝ) : ℂ) +
          ((2 * (k : ℝ) * h *
            Real.sqrt (s ^ (2 * ν) + lam * ((n + 1 : ℕ) : ℝ) ^ 2) : ℝ) : ℂ) = 0 := by
        push_cast; ring
      rw [hz0, hzh]
    have hae_total := (p.dnwrIter2D_congr_ae hν₀ hν₁ hlam hT hw₀ hw₀'_mem hw₀'_ae k i).trans
      hae_intertwine
    have hnorm_eq : linftyStripNorm T (p.dnwrIter2D ν lam w₀ k i) =
        linftyStripNorm T (heatExpOp ν lam (2 * (k : ℝ) * h)
          (p.dnwrShiftIter2D ν lam h w₀' k i)) := by
      rw [linftyStripNorm_def, linftyStripNorm_def, eLpNorm_congr_ae hae_total]
    rw [hnorm_eq]
    have hshift := p.linftyStripNorm_dnwrShiftIter2D_le hν₀ hν₁ hlam hT hh₀ hh hw₀'_mem k
    have hexp_bd := heatExpOp_le hν₀ hν₁ hlam h2kh hT (hshift.1 i)
    have hexp_eq : -fracLambda ν * ((2 * (k : ℝ) * h) / T ^ ν) ^ (1 / (1 - ν)) =
        -(fracLambda ν * (2 * h / T ^ ν) ^ (1 / (1 - ν))) * (k : ℝ) ^ (1 / (1 - ν)) := by
      rw [show (2 * (k : ℝ) * h) / T ^ ν = (2 * h / T ^ ν) * (k : ℝ) by ring,
        Real.mul_rpow (by positivity) hk_pos.le]
      ring
    rw [hexp_eq] at hexp_bd
    have hv_le : linftyStripNorm T (p.dnwrShiftIter2D ν lam h w₀' k i) ≤
        (p.waveInfNorm ν T h) ^ k *
          Finset.univ.sup' p.ifaceNonempty (fun j ↦ linftyStripNorm T (w₀ j)) := by
      have h1 := (Finset.le_sup' (fun r ↦ linftyStripNorm T (p.dnwrShiftIter2D ν lam h w₀' k r))
        (Finset.mem_univ i)).trans hshift.2
      simpa only [hnorm_w₀] using h1
    calc linftyStripNorm T (heatExpOp ν lam (2 * (k : ℝ) * h)
            (p.dnwrShiftIter2D ν lam h w₀' k i))
        ≤ Real.exp (-(fracLambda ν * (2 * h / T ^ ν) ^ (1 / (1 - ν))) *
            (k : ℝ) ^ (1 / (1 - ν))) *
            linftyStripNorm T (p.dnwrShiftIter2D ν lam h w₀' k i) := hexp_bd
      _ ≤ Real.exp (-(fracLambda ν * (2 * h / T ^ ν) ^ (1 / (1 - ν))) *
            (k : ℝ) ^ (1 / (1 - ν))) *
            ((p.waveInfNorm ν T h) ^ k *
              Finset.univ.sup' p.ifaceNonempty (fun j ↦ linftyStripNorm T (w₀ j))) :=
          mul_le_mul_of_nonneg_left hv_le (Real.exp_pos _).le
      _ = (p.waveInfNorm ν T h) ^ k *
            Real.exp (-(fracLambda ν * (2 * h / T ^ ν) ^ (1 / (1 - ν))) *
              (k : ℝ) ^ (1 / (1 - ν))) *
            Finset.univ.sup' p.ifaceNonempty (fun j ↦ linftyStripNorm T (w₀ j)) := by ring

/-- **Repaired Theorem: Convergence of DNWR for Sub-Diffusion in 2D (`0 < ν ≤ 1 / 2`)**
(`Proof_DNWR2D.tex:58-64`), with canonical shift `h = (min_j h_j) / 4`. -/
theorem dnwr_sub_convergence_2d (p : SplitParams mL mR) {ν lam T : ℝ}
    (hν₀ : 0 < ν) (hν₁ : ν ≤ 1 / 2) (hlam : 0 < lam) (hT : 0 < T)
    {w₀ : Fin (mL + mR) → ℝ → ℝ → ℝ}
    (hw₀ : ∀ j, MemLp (Function.uncurry (w₀ j)) ⊤ (volume.restrict (Ioc 0 T ×ˢ Ioc 0 π)))
    (k : ℕ) :
    let h := (Finset.univ.inf' Finset.univ_nonempty p.h) / 4
    let A := fracLambda ν * (2 * h / T ^ ν) ^ (1 / (1 - ν))
    let d := p.waveInfNorm ν T h
    Finset.univ.sup' p.ifaceNonempty (fun i ↦ linftyStripNorm T (p.dnwrIter2D ν lam w₀ k i)) ≤
      d ^ k * Real.exp (-A * (k : ℝ) ^ (1 / (1 - ν))) *
        Finset.univ.sup' p.ifaceNonempty (fun j ↦ linftyStripNorm T (w₀ j)) := by
  have hmin_pos : 0 < Finset.univ.inf' Finset.univ_nonempty p.h :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun r _ ↦ p.h_pos r
  have hh : ∀ r, 2 * ((Finset.univ.inf' Finset.univ_nonempty p.h) / 4) < p.h r := fun r ↦ by
    have hr := Finset.inf'_le p.h (Finset.mem_univ r)
    linarith
  exact p.dnwr_sub_convergence_2d_of_shift hν₀ hν₁ hlam hT (by positivity) hh hw₀ k

end SubConvergence2D

end SplitParams

/-- Odd-subdomain (`2m + 1` strips) specialization of the repaired 2D sub-diffusion DNWR
convergence theorem (`Proof_DNWR2D.tex:58-64`). -/
theorem sym_dnwr_sub_convergence_2d {m : ℕ} (p : SymParams m) {ν lam T h : ℝ}
    (hν₀ : 0 < ν) (hν₁ : ν ≤ 1 / 2) (hlam : 0 < lam) (hT : 0 < T)
    (hh₀ : 0 < h) (hh : ∀ r, 2 * h < p.h r)
    {w₀ : Fin (m + m) → ℝ → ℝ → ℝ}
    (hw₀ : ∀ j, MemLp (Function.uncurry (w₀ j)) ⊤ (volume.restrict (Ioc 0 T ×ˢ Ioc 0 π)))
    (k : ℕ) :
    let A := fracLambda ν * (2 * h / T ^ ν) ^ (1 / (1 - ν))
    let d := p.waveInfNorm ν T h
    Finset.univ.sup' p.ifaceNonempty (fun i ↦ linftyStripNorm T (p.dnwrIter2D ν lam w₀ k i)) ≤
      d ^ k * Real.exp (-A * (k : ℝ) ^ (1 / (1 - ν))) *
        Finset.univ.sup' p.ifaceNonempty (fun j ↦ linftyStripNorm T (w₀ j)) :=
  p.dnwr_sub_convergence_2d_of_shift hν₀ hν₁ hlam hT hh₀ hh hw₀ k

/-- Even-subdomain (`2m` strips, `2 ≤ m`) specialization of the repaired 2D sub-diffusion DNWR
convergence theorem. -/
theorem even_dnwr_sub_convergence_2d {m : ℕ} (p : EvenParams m) {ν lam T h : ℝ}
    (hν₀ : 0 < ν) (hν₁ : ν ≤ 1 / 2) (hlam : 0 < lam) (hT : 0 < T)
    (hh₀ : 0 < h) (hh : ∀ r, 2 * h < p.h r)
    {w₀ : Fin ((m - 1) + m) → ℝ → ℝ → ℝ}
    (hw₀ : ∀ j, MemLp (Function.uncurry (w₀ j)) ⊤ (volume.restrict (Ioc 0 T ×ˢ Ioc 0 π)))
    (k : ℕ) :
    let A := fracLambda ν * (2 * h / T ^ ν) ^ (1 / (1 - ν))
    let d := p.waveInfNorm ν T h
    2 ≤ m ∧
    Finset.univ.sup' p.ifaceNonempty (fun i ↦ linftyStripNorm T (p.dnwrIter2D ν lam w₀ k i)) ≤
      d ^ k * Real.exp (-A * (k : ℝ) ^ (1 / (1 - ν))) *
        Finset.univ.sup' p.ifaceNonempty (fun j ↦ linftyStripNorm T (w₀ j)) :=
  ⟨p.two_le, p.dnwr_sub_convergence_2d_of_shift hν₀ hν₁ hlam hT hh₀ hh hw₀ k⟩

/-- Concrete 3-subdomain non-vacuity witness for 2D sub-diffusion DNWR convergence on
`SymParams 1` (`a = ![1, 1, 1]`, `κ = ![1, 1, 1]`, `lam = 1`, `ν = 1 / 4`, `T = 1`, `h = 1 / 4`),
verifying that all hypotheses hold jointly with nontrivial initial strip norm and positive `d`. -/
theorem sub_convergence_2d_three_subdomain_witness :
    ∃ (p : SymParams 1) (w₀ : Fin 2 → ℝ → ℝ → ℝ),
      p.a = ![1, 1, 1] ∧
      p.κ = ![1, 1, 1] ∧
      (∀ r : Fin 3, 2 * (1 / 4 : ℝ) < p.h r) ∧
      0 < p.waveInfNorm (1 / 4) 1 (1 / 4) ∧
      Finset.univ.sup' Finset.univ_nonempty (fun j ↦ linftyStripNorm 1 (w₀ j)) = 1 ∧
      ∀ k : ℕ,
        Finset.univ.sup' Finset.univ_nonempty
            (fun i ↦ linftyStripNorm 1 (p.dnwrIter2D (1 / 4) 1 w₀ k i)) ≤
          (p.waveInfNorm (1 / 4) 1 (1 / 4)) ^ k *
            Real.exp (-(fracLambda (1 / 4) * ((2 * (1 / 4) / (1 : ℝ) ^ (1 / 4 : ℝ)) ^
              (1 / (1 - 1 / 4 : ℝ)))) * (k : ℝ) ^ (1 / (1 - 1 / 4 : ℝ))) *
            Finset.univ.sup' Finset.univ_nonempty (fun j ↦ linftyStripNorm 1 (w₀ j)) := by
  let p : SymParams 1 :=
    { hmL := Nat.one_pos, hmR := Nat.one_pos, a := ![1, 1, 1], κ := ![1, 1, 1],
      ha_pos := fun j ↦ by fin_cases j <;> norm_num,
      hκ_pos := fun j ↦ by fin_cases j <;> norm_num,
      x := ![0, 1, 2, 3], hx_step := fun j ↦ by fin_cases j <;> norm_num }
  have hp_h : ∀ r : Fin 3, p.h r = 1 := fun r ↦ by
    change p.a r / Real.sqrt (p.κ r) = 1
    fin_cases r <;> dsimp only [p] <;> simp
  have hh : ∀ r : Fin 3, 2 * (1 / 4 : ℝ) < p.h r := fun r ↦ by rw [hp_h r]; norm_num
  let uStrip : ℝ → ℝ → ℝ := fun t y ↦ if (t, y) ∈ Ioc 0 1 ×ˢ Ioc 0 π then 1 else 0
  have hu_mem : MemLp (Function.uncurry uStrip) ⊤ (volume.restrict (Ioc 0 1 ×ˢ Ioc 0 π)) :=
    memLp_top_of_bound (Measurable.aestronglyMeasurable
      (Measurable.ite (measurableSet_Ioc.prod measurableSet_Ioc) measurable_const
        measurable_const)) 1 (by
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with q hq
      change ‖if q ∈ Ioc 0 1 ×ˢ Ioc 0 π then (1 : ℝ) else 0‖ ≤ 1
      rw [ite_eq_left hq, Real.norm_eq_abs, abs_one])
  let w₀ : Fin 2 → ℝ → ℝ → ℝ := ![fun _ _ ↦ 0, uStrip]
  have hw₀ : ∀ j : Fin 2, MemLp (Function.uncurry (w₀ j)) ⊤
      (volume.restrict (Ioc 0 1 ×ˢ Ioc 0 π)) := fun j ↦ by
    fin_cases j
    · exact MemLp.zero
    · exact hu_mem
  have hw₀_sup : Finset.univ.sup' Finset.univ_nonempty (fun j ↦ linftyStripNorm 1 (w₀ j)) = 1 := by
    have h0 : linftyStripNorm 1 (w₀ 0) = 0 :=
      (linftyStripNorm_le_of_ae_le le_rfl (ae_of_all _ fun _ ↦ by
        simp [w₀])).antisymm (linftyStripNorm_nonneg _ _)
    have h1 : linftyStripNorm 1 (w₀ 1) = 1 := by
      have hle : linftyStripNorm 1 uStrip ≤ 1 := linftyStripNorm_le_of_ae_le zero_le_one (by
        filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with q hq
        change |if q ∈ Ioc 0 1 ×ˢ Ioc 0 π then (1 : ℝ) else 0| ≤ 1
        rw [ite_eq_left hq, abs_one])
      have hge : 1 ≤ linftyStripNorm 1 uStrip := by
        have hpos : (volume.restrict (Ioc (0 : ℝ) 1 ×ˢ Ioc 0 π)) (Ioc 0 1 ×ˢ Ioc 0 π) ≠ 0 := by
          rw [Measure.restrict_apply (measurableSet_Ioc.prod measurableSet_Ioc), inter_self,
            Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioc,
            sub_zero, sub_zero, ← ENNReal.ofReal_mul zero_le_one]
          exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
        by_contra hlt; push Not at hlt
        exact hpos (measure_mono_null (fun q hq ↦ by
          change ¬(|if q ∈ Ioc 0 1 ×ˢ Ioc 0 π then (1 : ℝ) else 0| ≤ linftyStripNorm 1 uStrip)
          rw [ite_eq_left hq, abs_one]; exact not_le.mpr hlt) (ae_abs_le_linftyStripNorm hu_mem))
      exact le_antisymm hle hge
    refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ by
      fin_cases j
      · exact h0.le.trans zero_le_one
      · exact h1.le)
      (h1.symm.trans_le
        (Finset.le_sup' (fun j ↦ linftyStripNorm 1 (w₀ j)) (Finset.mem_univ (1 : Fin 2))))
  have hd_pos : 0 < p.waveInfNorm (1 / 4) 1 (1 / 4) := by
    have hle : p.waveEntryUpper (1 / 4) 1 (1 / 4) 0 0 ≤
        ∑ j : Fin 2, p.waveEntryUpper (1 / 4) 1 (1 / 4) 0 j :=
      Finset.single_le_sum (fun j _ ↦
        p.waveEntryUpper_nonneg (by norm_num) (by norm_num) one_pos (by norm_num) 0 j)
        (Finset.mem_univ (0 : Fin 2))
    have hrow : ∑ j : Fin 2, p.waveEntryUpper (1 / 4) 1 (1 / 4) 0 j ≤
        p.waveInfNorm (1 / 4) 1 (1 / 4) := by
      rw [SplitParams.waveInfNorm_def]
      exact Finset.le_sup' (fun r ↦ ∑ j : Fin 2, p.waveEntryUpper (1 / 4) 1 (1 / 4) r j)
        (Finset.mem_univ (0 : Fin 2))
    have h00 : 0 < p.waveEntryUpper (1 / 4) 1 (1 / 4) 0 0 := by
      rw [SplitParams.waveEntryUpper_def, dite_eq_left (by decide : (0 : Fin 2).1 < 1),
        show (⟨(0 : Fin 2).1, _⟩ : Fin 1) = 0 from rfl,
        SplitParams.waveEntryUpperLeft_diag_last p (1 / 4) 1 (1 / 4) 0 (j := 0)
          (rfl : (0 : Fin 2).1 = (0 : Fin 1).1) (by decide : ¬((0 : Fin 1).1 + 1 < 1))]
      have hθ := p.θStar_pos (SplitParams.ifaceL 1 1 0)
      have hLT := fracLT_nonneg (α := 1 / 4) (t := 1) (by norm_num) (by norm_num) zero_le_one
      have hκ := Real.sqrt_pos.mpr (div_pos (p.hκ_pos (SplitParams.subMid 1 1))
        (p.hκ_pos ⟨(0 : Fin 1).1, by omega⟩))
      exact mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) hθ) hκ)
        (pow_pos (by linarith) 2)) (Real.exp_pos _)
    exact h00.trans_le (hle.trans hrow)
  refine ⟨p, w₀, rfl, rfl, hh, hd_pos, hw₀_sup, fun k ↦ ?_⟩
  have hres := p.dnwr_sub_convergence_2d_of_shift (ν := 1 / 4) (lam := 1) (T := 1) (h := 1 / 4)
    (by norm_num) (by norm_num) one_pos one_pos (by norm_num) hh hw₀ k
  dsimp only at hres
  exact hres

end Papers.arxiv_2301_12909

end
