module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Banert, Manu Upadhyaya, Pontus
   Giselsson, "The Chambolle--Pock method converges weakly with $\theta>1/2$ and
   $\tau\sigma\|L\|^2<4/(1+2\theta)$", arXiv:2309.03998, https://arxiv.org/abs/2309.03998, DOI:
   https://doi.org/10.1007/s11590-025-02250-0. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import TauCeti.Topology.Algebra.Module.WeakSpace
public import «Papers».arxiv_2309_03998.Lyapunov

import PaperLib.Optimization.MonotoneOperator.MaximalMonotone
import PaperLib.Optimization.MonotoneOperator.Perturbation
import PaperLib.Optimization.MonotoneOperator.ResolventCalculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Topology.Algebra.InfiniteSum.Real
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact

/-!
# Chambolle–Pock Primal–Dual Method: Ergodic Rate and Weak Sequence Convergence

This module formalizes Section 4 (`\label{sec:thm_proofs}`) of Banert, Upadhyaya, and Giselsson
(`arXiv:2309.03998`), establishing:

* `Papers.«arxiv-2309.03998».lyapunovResidualCoeff_nonneg`,
  `Papers.«arxiv-2309.03998».lyapunovResidualCoeff_pos`, and
  `Papers.«arxiv-2309.03998».lyapunovResidualCoeff_eq_zero`: sign and boundary-vanishing
  characterization of the Lyapunov residual coefficient (Lemma 5).
* `Papers.«arxiv-2309.03998».ergodic_primalDualGap_bound`: summability of `F_k + G_k` and the
  `𝒪(1/K)` ergodic primal–dual gap rate under `θ ≥ 1/2` and `τσ‖L‖² ≤ 4/(1+2θ)` with at least
  one strict inequality (Theorem 1).
* `Papers.«arxiv-2309.03998».chambollePockIter_tendsto_toWeakSpace`: weak convergence of
  `(x_k, y_k)` to a KKT saddle point in infinite-dimensional Hilbert spaces when `θ > 1/2` and
  `τσ‖L‖² < 4/(1+2θ)` (Theorem 2).
* `Papers.«arxiv-2309.03998».exists_chambollePock_nondegenerate_convergence`: non-vacuity
  instantiation witness on a concrete quadratic saddle-point problem.

## Source correspondence

Read against `main.tex` (`arXiv:2309.03998`):

* `\label{lem:coeff_nonneg}` (lines 407–417):
  `Papers.«arxiv-2309.03998».lyapunovResidualCoeff_nonneg`,
  `Papers.«arxiv-2309.03998».lyapunovResidualCoeff_pos`,
  `Papers.«arxiv-2309.03998».lyapunovResidualCoeff_eq_zero`.
* `\label{thm:pd}` (lines 159–162 & 419–430):
  `Papers.«arxiv-2309.03998».ergodic_primalDualGap_bound`.
* `\label{thm:sequence}` (lines 166–169 & 432–488):
  `Papers.«arxiv-2309.03998».chambollePockIter_tendsto_toWeakSpace`.
-/

namespace Papers.arxiv_2309_03998

public section

section ResidualCoefficient

/-- Lemma 5 (`\label{lem:coeff_nonneg}`): nonnegativity of the Lyapunov residual coefficient
`(4θ² - 1)(4 - τσ‖L‖²(2θ + 1))(4 - τσ‖L‖²(2θ - 1)) / (16τ(8θ - τσ‖L‖²(4θ² + 1)))` under
`θ ≥ 1/2`, `τ, σ > 0`, `0 < τσ‖L‖² ≤ 4 / (1 + 2θ)`, with at least one strict inequality. -/
theorem lyapunovResidualCoeff_nonneg {H G : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (L : H →L[ℝ] G) {τ σ θ : ℝ} (hθ : 1 / 2 ≤ θ) (hτ : 0 < τ) (hσ : 0 < σ)
    (hpos : 0 < τ * σ * ‖L‖ ^ 2) (hstep : τ * σ * ‖L‖ ^ 2 ≤ 4 / (1 + 2 * θ))
    (hstrict : 1 / 2 < θ ∨ τ * σ * ‖L‖ ^ 2 < 4 / (1 + 2 * θ)) :
    0 ≤ (4 * θ ^ 2 - 1) * (4 - τ * σ * ‖L‖ ^ 2 * (2 * θ + 1)) *
      (4 - τ * σ * ‖L‖ ^ 2 * (2 * θ - 1)) /
      (16 * τ * (8 * θ - τ * σ * ‖L‖ ^ 2 * (4 * θ ^ 2 + 1))) := by
  have hden1 : 0 < 1 + 2 * θ := by linarith
  have hcoeff1 : 0 < 8 * θ - τ * σ * ‖L‖ ^ 2 * (4 * θ ^ 2 + 1) :=
    lyapunovCoeff_pos L hθ hstep hstrict
  have hden : 0 < 16 * τ * (8 * θ - τ * σ * ‖L‖ ^ 2 * (4 * θ ^ 2 + 1)) := by positivity
  have hf1 : 0 ≤ 4 * θ ^ 2 - 1 := by
    have : 4 * θ ^ 2 - 1 = (2 * θ - 1) * (2 * θ + 1) := by ring
    rw [this]
    exact mul_nonneg (by linarith) (by linarith)
  have hf2 : 0 ≤ 4 - τ * σ * ‖L‖ ^ 2 * (2 * θ + 1) := by
    have hmul : τ * σ * ‖L‖ ^ 2 * (1 + 2 * θ) ≤ 4 := (le_div_iff₀ hden1).mp hstep
    linarith
  have hf3 : 0 < 4 - τ * σ * ‖L‖ ^ 2 * (2 * θ - 1) := by
    have : 0 < τ * σ * ‖L‖ ^ 2 + (τ * σ * ‖L‖ ^ 2) := add_pos hpos hpos
    have hτσ : 0 < τ * σ := mul_pos hτ hσ
    linarith
  exact div_nonneg (mul_nonneg (mul_nonneg hf1 hf2) hf3.le) hden.le

/-- Strict positivity part of Lemma 5 (`\label{lem:coeff_nonneg}`): when `1 / 2 < θ` and
`τσ‖L‖² < 4 / (1 + 2θ)`, the Lyapunov residual coefficient is strictly positive. -/
theorem lyapunovResidualCoeff_pos {H G : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (L : H →L[ℝ] G) {τ σ θ : ℝ} (hθ : 1 / 2 < θ) (hτ : 0 < τ) (hσ : 0 < σ)
    (hpos : 0 < τ * σ * ‖L‖ ^ 2) (hstep : τ * σ * ‖L‖ ^ 2 < 4 / (1 + 2 * θ)) :
    0 < (4 * θ ^ 2 - 1) * (4 - τ * σ * ‖L‖ ^ 2 * (2 * θ + 1)) *
      (4 - τ * σ * ‖L‖ ^ 2 * (2 * θ - 1)) /
      (16 * τ * (8 * θ - τ * σ * ‖L‖ ^ 2 * (4 * θ ^ 2 + 1))) := by
  have hden1 : 0 < 1 + 2 * θ := by linarith
  have hcoeff1 : 0 < 8 * θ - τ * σ * ‖L‖ ^ 2 * (4 * θ ^ 2 + 1) :=
    lyapunovCoeff_pos L hθ.le hstep.le (Or.inl hθ)
  have hden : 0 < 16 * τ * (8 * θ - τ * σ * ‖L‖ ^ 2 * (4 * θ ^ 2 + 1)) := by positivity
  have hf1 : 0 < 4 * θ ^ 2 - 1 := by
    have : 4 * θ ^ 2 - 1 = (2 * θ - 1) * (2 * θ + 1) := by ring
    rw [this]
    exact mul_pos (by linarith) (by linarith)
  have hf2 : 0 < 4 - τ * σ * ‖L‖ ^ 2 * (2 * θ + 1) := by
    have hmul : τ * σ * ‖L‖ ^ 2 * (1 + 2 * θ) < 4 := (lt_div_iff₀ hden1).mp hstep
    linarith
  have hf3 : 0 < 4 - τ * σ * ‖L‖ ^ 2 * (2 * θ - 1) := by
    have : 0 < τ * σ * ‖L‖ ^ 2 + (τ * σ * ‖L‖ ^ 2) := add_pos hpos hpos
    have hτσ : 0 < τ * σ := mul_pos hτ hσ
    linarith
  exact div_pos (mul_pos (mul_pos hf1 hf2) hf3) hden

/-- Boundary-vanishing part of Lemma 5 (`\label{lem:coeff_nonneg}`): when `1 / 2 = θ` or
`τσ‖L‖² = 4 / (1 + 2θ)`, the Lyapunov residual coefficient equals `0`. -/
theorem lyapunovResidualCoeff_eq_zero {H G : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (L : H →L[ℝ] G) {τ σ θ : ℝ} (hθ : 1 / 2 ≤ θ)
    (hbdry : 1 / 2 = θ ∨ τ * σ * ‖L‖ ^ 2 = 4 / (1 + 2 * θ)) :
    (4 * θ ^ 2 - 1) * (4 - τ * σ * ‖L‖ ^ 2 * (2 * θ + 1)) *
      (4 - τ * σ * ‖L‖ ^ 2 * (2 * θ - 1)) /
      (16 * τ * (8 * θ - τ * σ * ‖L‖ ^ 2 * (4 * θ ^ 2 + 1))) = 0 := by
  rcases hbdry with rfl | heq
  · norm_num
  · have hden1 : 1 + 2 * θ ≠ 0 := by linarith
    have hf2 : 4 - τ * σ * ‖L‖ ^ 2 * (2 * θ + 1) = 0 := by
      rw [heq]
      field_simp [hden1]
      ring
    simp [hf2]

end ResidualCoefficient

section PrivateHelpers

/-- Finite-average Jensen inequality on `Finset.range K` (`1 ≤ K`) for a function `φ : E → EReal`
avoiding `⊥` with convex real epigraph. -/
private theorem jensen_finset_avg_ereal {E : Type*} [AddCommGroup E] [Module ℝ E]
    {φ : E → EReal} (hbot : ∀ z, φ z ≠ ⊥)
    (hconv : Convex ℝ {p : E × ℝ | φ p.1 ≤ p.2}) {K : ℕ} (hK : 1 ≤ K)
    {u : ℕ → E} (hu_top : ∀ k ∈ Finset.range K, φ (u k) ≠ ⊤) :
    let uBar : E := (K : ℝ)⁻¹ • ∑ k ∈ Finset.range K, u k
    φ uBar ≠ ⊤ ∧
      (φ uBar).toReal ≤ (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, (φ (u k)).toReal := by
  dsimp only
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hK)
  have hw_nonneg : ∀ k ∈ Finset.range K, (0 : ℝ) ≤ (K : ℝ)⁻¹ := fun _ _ ↦ by positivity
  have hw_sum : ∑ _k ∈ Finset.range K, (K : ℝ)⁻¹ = 1 := by
    simp [hK_pos.ne']
  have hp_mem : ∀ k ∈ Finset.range K,
      (u k, (φ (u k)).toReal) ∈ {p : E × ℝ | φ p.1 ≤ p.2} := by
    intro k hk
    change φ (u k) ≤ (((φ (u k)).toReal : ℝ) : EReal)
    rw [EReal.coe_toReal (hu_top k hk) (hbot (u k))]
  have hsum_mem := hconv.sum_mem hw_nonneg hw_sum hp_mem
  have hfst :
      (∑ k ∈ Finset.range K, (K : ℝ)⁻¹ • (u k, (φ (u k)).toReal)).1 =
        (K : ℝ)⁻¹ • ∑ k ∈ Finset.range K, u k := by
    rw [Prod.fst_sum]
    exact (Finset.smul_sum).symm
  have hsnd :
      (∑ k ∈ Finset.range K, (K : ℝ)⁻¹ • (u k, (φ (u k)).toReal)).2 =
        (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, (φ (u k)).toReal := by
    rw [Prod.snd_sum]
    exact (Finset.smul_sum).symm
  have hle :
      φ ((K : ℝ)⁻¹ • ∑ k ∈ Finset.range K, u k) ≤
        (((K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, (φ (u k)).toReal : ℝ) : EReal) := by
    simpa only [Set.mem_ofPred_eq, hfst, hsnd] using hsum_mem
  have hbar_top : φ ((K : ℝ)⁻¹ • ∑ k ∈ Finset.range K, u k) ≠ ⊤ :=
    ne_top_of_le_ne_top (EReal.coe_ne_top _) hle
  refine ⟨hbar_top, ?_⟩
  rw [← EReal.coe_toReal hbar_top (hbot _), EReal.coe_le_coe_iff] at hle
  exact hle

/-- Telescoping partial-sum bound `∑_{k < N} (F_k + G_k) ≤ V_0` and `V_k` monotonicity. -/
private theorem lyapunov_step_drop_and_partial_sum {H G : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [NormedAddCommGroup G]
    [InnerProductSpace ℝ G] [CompleteSpace G]
    {f : H → EReal} {g : G → EReal} {L : H →L[ℝ] G}
    (hf : TauCeti.IsProper f) (hf_conv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2})
    (hf_lsc : LowerSemicontinuous f) (hg : TauCeti.IsProper g)
    (hg_conv : Convex ℝ {p : G × ℝ | g p.1 ≤ p.2}) (hg_lsc : LowerSemicontinuous g)
    (hL : L ≠ 0) {xStar : H} {yStar : G} (hkkt : IsKKTPoint f g L xStar yStar)
    {τ σ θ : ℝ} (hθ : 1 / 2 ≤ θ) (hτ : 0 < τ) (hσ : 0 < σ)
    (hstep : τ * σ * ‖L‖ ^ 2 ≤ 4 / (1 + 2 * θ))
    (hstrict : 1 / 2 < θ ∨ τ * σ * ‖L‖ ^ 2 < 4 / (1 + 2 * θ))
    (x₀ : H) (y₀ : G) :
    let x := fun n ↦ (chambollePockIter f g L τ σ θ x₀ y₀ n).1
    let y := fun n ↦ (chambollePockIter f g L τ σ θ x₀ y₀ n).2
    (∀ k : ℕ,
      lyapunovEnergy f L τ σ θ xStar yStar x y (k + 1) +
        (primalGapSeq f L xStar yStar x k + dualGapSeq g L xStar yStar y k) ≤
        lyapunovEnergy f L τ σ θ xStar yStar x y k) ∧
    (∀ N : ℕ,
      ∑ k ∈ Finset.range N,
        (primalGapSeq f L xStar yStar x k + dualGapSeq g L xStar yStar y k) ≤
          lyapunovEnergy f L τ σ θ xStar yStar x y 0) := by
  dsimp only
  have hL_pos : 0 < ‖L‖ := norm_pos_iff.mpr hL
  have hpos : 0 < τ * σ * ‖L‖ ^ 2 := by positivity
  have hcoeff1 : 0 < 8 * θ - τ * σ * ‖L‖ ^ 2 * (4 * θ ^ 2 + 1) :=
    lyapunovCoeff_pos L hθ hstep hstrict
  have hcoeff2 :
      0 ≤ (4 * θ ^ 2 - 1) * (4 - τ * σ * ‖L‖ ^ 2 * (2 * θ + 1)) *
        (4 - τ * σ * ‖L‖ ^ 2 * (2 * θ - 1)) /
        (16 * τ * (8 * θ - τ * σ * ‖L‖ ^ 2 * (4 * θ ^ 2 + 1))) :=
    lyapunovResidualCoeff_nonneg L hθ hτ hσ hpos hstep hstrict
  have hdrop : ∀ k : ℕ,
      lyapunovEnergy f L τ σ θ xStar yStar
          (fun n ↦ (chambollePockIter f g L τ σ θ x₀ y₀ n).1)
          (fun n ↦ (chambollePockIter f g L τ σ θ x₀ y₀ n).2) (k + 1) +
        (primalGapSeq f L xStar yStar
            (fun n ↦ (chambollePockIter f g L τ σ θ x₀ y₀ n).1) k +
          dualGapSeq g L xStar yStar
            (fun n ↦ (chambollePockIter f g L τ σ θ x₀ y₀ n).2) k) ≤
      lyapunovEnergy f L τ σ θ xStar yStar
        (fun n ↦ (chambollePockIter f g L τ σ θ x₀ y₀ n).1)
        (fun n ↦ (chambollePockIter f g L τ σ θ x₀ y₀ n).2) k := by
    intro k
    have hlyap := lyapunov_inequality hf hf_conv hf_lsc hg hg_conv hg_lsc hkkt
      hθ hτ hσ hstep hstrict x₀ y₀ k
    dsimp only at hlyap
    have ht1 : 0 ≤ (1 / (2 * σ)) *
        ‖(chambollePockIter f g L τ σ θ x₀ y₀ (k + 1)).2 -
          (chambollePockIter f g L τ σ θ x₀ y₀ k).2 -
          σ • ((1 / 2 : ℝ) •
            (L (chambollePockIter f g L τ σ θ x₀ y₀ (k + 1)).1 -
              L (chambollePockIter f g L τ σ θ x₀ y₀ (k + 2)).1) -
            θ • (L (chambollePockIter f g L τ σ θ x₀ y₀ k).1 -
              L (chambollePockIter f g L τ σ θ x₀ y₀ (k + 1)).1))‖ ^ 2 := by
      positivity
    have ht2 : 0 ≤ ((8 * θ - τ * σ * ‖L‖ ^ 2 * (4 * θ ^ 2 + 1)) / (16 * τ)) *
        ‖(chambollePockIter f g L τ σ θ x₀ y₀ (k + 2)).1 -
          (chambollePockIter f g L τ σ θ x₀ y₀ (k + 1)).1 -
          (4 * (1 - τ * σ * θ * ‖L‖ ^ 2) /
            (8 * θ - τ * σ * ‖L‖ ^ 2 * (4 * θ ^ 2 + 1))) •
            ((chambollePockIter f g L τ σ θ x₀ y₀ (k + 1)).1 -
              (chambollePockIter f g L τ σ θ x₀ y₀ k).1)‖ ^ 2 := by
      positivity
    have ht3 : 0 ≤ ((4 * θ ^ 2 - 1) * (4 - τ * σ * ‖L‖ ^ 2 * (2 * θ + 1)) *
        (4 - τ * σ * ‖L‖ ^ 2 * (2 * θ - 1)) /
        (16 * τ * (8 * θ - τ * σ * ‖L‖ ^ 2 * (4 * θ ^ 2 + 1)))) *
        ‖(chambollePockIter f g L τ σ θ x₀ y₀ (k + 1)).1 -
          (chambollePockIter f g L τ σ θ x₀ y₀ k).1‖ ^ 2 := by
      positivity
    linarith
  refine ⟨hdrop, fun N ↦ ?_⟩
  set V := fun k ↦ lyapunovEnergy f L τ σ θ xStar yStar
    (fun n ↦ (chambollePockIter f g L τ σ θ x₀ y₀ n).1)
    (fun n ↦ (chambollePockIter f g L τ σ θ x₀ y₀ n).2) k
  set S := fun k ↦
    primalGapSeq f L xStar yStar (fun n ↦ (chambollePockIter f g L τ σ θ x₀ y₀ n).1) k +
      dualGapSeq g L xStar yStar (fun n ↦ (chambollePockIter f g L τ σ θ x₀ y₀ n).2) k
  have hsum_le : ∑ k ∈ Finset.range N, S k ≤ ∑ k ∈ Finset.range N, (V k - V (k + 1)) :=
    Finset.sum_le_sum fun k _ ↦ by linarith [hdrop k]
  have htel : ∑ k ∈ Finset.range N, (V k - V (k + 1)) = V 0 - V N :=
    Finset.sum_range_sub' V N
  have hVN_nn : 0 ≤ V N :=
    lyapunovEnergy_nonneg hf hf_conv hf_lsc hkkt hθ hτ hσ hstep x₀ y₀ N
  linarith

/-- Lower bounds on `V_k` isolating `(1 / (2 * τ)) * ‖x_{k+1} - x_*‖^2` and
`(1 / (2 * σ)) * ‖y_k - y_* + σθ(L x_{k+1} - L x_k)‖^2`. -/
private theorem lyapunovEnergy_term_bounds {H G : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [NormedAddCommGroup G]
    [InnerProductSpace ℝ G] [CompleteSpace G]
    {f : H → EReal} {g : G → EReal} {L : H →L[ℝ] G}
    (hf : TauCeti.IsProper f) (hf_conv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2})
    (hf_lsc : LowerSemicontinuous f) {xStar : H} {yStar : G}
    (hkkt : IsKKTPoint f g L xStar yStar) {τ σ θ : ℝ}
    (hθ : 1 / 2 ≤ θ) (hτ : 0 < τ) (hσ : 0 < σ)
    (hstep : τ * σ * ‖L‖ ^ 2 ≤ 4 / (1 + 2 * θ)) (x₀ : H) (y₀ : G) (k : ℕ) :
    let x := fun n ↦ (chambollePockIter f g L τ σ θ x₀ y₀ n).1
    let y := fun n ↦ (chambollePockIter f g L τ σ θ x₀ y₀ n).2
    (1 / (2 * τ)) * ‖x (k + 1) - xStar‖ ^ 2 ≤
      lyapunovEnergy f L τ σ θ xStar yStar x y k ∧
    (1 / (2 * σ)) * ‖y k - yStar + (σ * θ) • (L (x (k + 1)) - L (x k))‖ ^ 2 ≤
      lyapunovEnergy f L τ σ θ xStar yStar x y k := by
  dsimp only
  set x := fun n ↦ (chambollePockIter f g L τ σ θ x₀ y₀ n).1
  set y := fun n ↦ (chambollePockIter f g L τ σ θ x₀ y₀ n).2
  have hFk : 0 ≤ primalGapSeq f L xStar yStar x k :=
    primalGapSeq_nonneg hf hf_conv hf_lsc hkkt hτ x₀ y₀ k
  have hθ_nn : 0 ≤ θ := by linarith
  have h1 : 0 ≤ θ * primalGapSeq f L xStar yStar x k := mul_nonneg hθ_nn hFk
  have h2 : 0 ≤ (1 / (2 * τ)) * ‖x (k + 1) - xStar‖ ^ 2 := by positivity
  have h3 :
      0 ≤ (1 / (2 * σ)) * ‖y k - yStar + (σ * θ) • (L (x (k + 1)) - L (x k))‖ ^ 2 := by
    positivity
  have hLip : ‖L (x (k + 1)) - L (x k)‖ ^ 2 ≤ ‖L‖ ^ 2 * ‖x (k + 1) - x k‖ ^ 2 := by
    rw [← map_sub]
    calc
      ‖L (x (k + 1) - x k)‖ ^ 2 ≤ (‖L‖ * ‖x (k + 1) - x k‖) ^ 2 := by
        have := L.le_opNorm (x (k + 1) - x k)
        gcongr
      _ = ‖L‖ ^ 2 * ‖x (k + 1) - x k‖ ^ 2 := by ring
  have hquad_nn : 0 ≤ σ * (4 * θ ^ 2 + 1) / 16 := by positivity
  have hcoeff := lyapunovCoeff_nonneg L hθ hstep
  have h45 :
      0 ≤ (θ / (2 * τ)) * ‖x (k + 1) - x k‖ ^ 2 -
        (σ * (4 * θ ^ 2 + 1) / 16) * ‖L (x (k + 1)) - L (x k)‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hLip hquad_nn
    have hlow :
        0 ≤ (1 / τ) * ((8 * θ - τ * σ * ‖L‖ ^ 2 * (4 * θ ^ 2 + 1)) / 16) *
          ‖x (k + 1) - x k‖ ^ 2 := by
      positivity
    have hid :
        (θ / (2 * τ)) * ‖x (k + 1) - x k‖ ^ 2 -
          (σ * (4 * θ ^ 2 + 1) / 16) * (‖L‖ ^ 2 * ‖x (k + 1) - x k‖ ^ 2) =
        (1 / τ) * ((8 * θ - τ * σ * ‖L‖ ^ 2 * (4 * θ ^ 2 + 1)) / 16) *
          ‖x (k + 1) - x k‖ ^ 2 := by
      field_simp [hτ.ne']
      ring
    linarith
  rw [lyapunovEnergy_def]
  exact ⟨by linarith, by linarith⟩

/-- Any weak cluster point `(xBar, yBar)` of `(x_{k+1}, y_{k+1})` when consecutive iterate
differences tend to zero is a KKT saddle point of `(f, g, L)`. -/
private theorem isKKTPoint_of_tendsto_subseq_toWeakSpace {H G : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [NormedAddCommGroup G]
    [InnerProductSpace ℝ G] [CompleteSpace G]
    {f : H → EReal} {g : G → EReal} {L : H →L[ℝ] G}
    (hf : TauCeti.IsProper f) (hf_conv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2})
    (hf_lsc : LowerSemicontinuous f) (hg : TauCeti.IsProper g)
    (hg_conv : Convex ℝ {p : G × ℝ | g p.1 ≤ p.2}) (hg_lsc : LowerSemicontinuous g)
    {τ σ θ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ) (x₀ : H) (y₀ : G)
    (hdx : Filter.Tendsto
      (fun k ↦ (chambollePockIter f g L τ σ θ x₀ y₀ (k + 1)).1 -
        (chambollePockIter f g L τ σ θ x₀ y₀ k).1)
      Filter.atTop (nhds 0))
    (hdy : Filter.Tendsto
      (fun k ↦ (chambollePockIter f g L τ σ θ x₀ y₀ (k + 1)).2 -
        (chambollePockIter f g L τ σ θ x₀ y₀ k).2)
      Filter.atTop (nhds 0))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {xBar : H} {yBar : G}
    (hx_sub : Filter.Tendsto
      (fun n ↦ toWeakSpace ℝ H (chambollePockIter f g L τ σ θ x₀ y₀ (φ n + 1)).1)
      Filter.atTop (nhds (toWeakSpace ℝ H xBar)))
    (hy_sub : Filter.Tendsto
      (fun n ↦ toWeakSpace ℝ G (chambollePockIter f g L τ σ θ x₀ y₀ (φ n + 1)).2)
      Filter.atTop (nhds (toWeakSpace ℝ G yBar))) :
    IsKKTPoint f g L xBar yBar := by
  let W := WithLp 2 (H × G)
  have hf_pot : VariationalAnalysis.IsProperPotential f := ⟨hf.ne_bot, hf.exists_ne_top⟩
  have hgstar := TauCeti.isProper_fenchelConjugate_innerₗ hg hg_conv hg_lsc
  have hgstar_pot : VariationalAnalysis.IsProperPotential
      (TauCeti.fenchelConjugate (innerₗ G) g) :=
    ⟨hgstar.ne_bot, hgstar.exists_ne_top⟩
  have hA₀ : MonotoneOperator.IsMaximalMonotone
      (MonotoneOperator.prodPairOp
        (TauCeti.subdifferential (innerₗ H) f)
        (TauCeti.subdifferential (innerₗ G) (TauCeti.fenchelConjugate (innerₗ G) g))) :=
    (MonotoneOperator.isMaximalMonotone_subdifferential hf_pot hf_conv hf_lsc).prodPairOp
      (MonotoneOperator.isMaximalMonotone_subdifferential hgstar_pot
        (TauCeti.convex_epigraph_fenchelConjugate (innerₗ G) g)
        (TauCeti.lowerSemicontinuous_fenchelConjugate_innerₗ g))
  let S : W → W := fun z ↦ WithLp.toLp 2 (L.adjoint z.ofLp.2, -L z.ofLp.1)
  have hS_mono : IsMonotoneOperator S := by
    intro z₁ z₂
    rw [WithLp.prod_inner_apply]
    simp only [S]
    change 0 ≤ inner ℝ (L.adjoint z₁.ofLp.2 - L.adjoint z₂.ofLp.2) (z₁.ofLp.1 - z₂.ofLp.1) +
      inner ℝ ((-L z₁.ofLp.1) - (-L z₂.ofLp.1)) (z₁.ofLp.2 - z₂.ofLp.2)
    rw [← L.adjoint.map_sub, neg_sub_neg, ← L.map_sub,
      ContinuousLinearMap.adjoint_inner_left, real_inner_comm (z₁.ofLp.2 - z₂.ofLp.2),
      ← inner_add_right, ← L.map_add, sub_add_sub_cancel', sub_self, map_zero, inner_zero_right]
  have hS_lip : LipschitzWith ‖L‖₊ S := by
    refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, coe_nnNorm]
    have hsq : ‖S z₁ - S z₂‖ ^ 2 ≤ (‖L‖ * ‖z₁ - z₂‖) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq (S z₁ - S z₂), WithLp.prod_inner_apply,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, mul_pow,
        ← real_inner_self_eq_norm_sq (z₁ - z₂), WithLp.prod_inner_apply,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
      simp only [S]
      change ‖L.adjoint z₁.ofLp.2 - L.adjoint z₂.ofLp.2‖ ^ 2 +
        ‖(-L z₁.ofLp.1) - (-L z₂.ofLp.1)‖ ^ 2 ≤
        ‖L‖ ^ 2 * (‖z₁.ofLp.1 - z₂.ofLp.1‖ ^ 2 + ‖z₁.ofLp.2 - z₂.ofLp.2‖ ^ 2)
      rw [← L.adjoint.map_sub, neg_sub_neg, ← L.map_sub]
      have h1 : ‖L.adjoint (z₁.ofLp.2 - z₂.ofLp.2)‖ ^ 2 ≤
          ‖L‖ ^ 2 * ‖z₁.ofLp.2 - z₂.ofLp.2‖ ^ 2 := by
        have hle := L.adjoint.le_opNorm (z₁.ofLp.2 - z₂.ofLp.2)
        rw [LinearIsometryEquiv.norm_map] at hle
        calc
          ‖L.adjoint (z₁.ofLp.2 - z₂.ofLp.2)‖ ^ 2 ≤
              (‖L‖ * ‖z₁.ofLp.2 - z₂.ofLp.2‖) ^ 2 := by gcongr
          _ = ‖L‖ ^ 2 * ‖z₁.ofLp.2 - z₂.ofLp.2‖ ^ 2 := by ring
      have h2 : ‖L (z₂.ofLp.1 - z₁.ofLp.1)‖ ^ 2 ≤
          ‖L‖ ^ 2 * ‖z₁.ofLp.1 - z₂.ofLp.1‖ ^ 2 := by
        have hle := L.le_opNorm (z₂.ofLp.1 - z₁.ofLp.1)
        rw [norm_sub_rev z₂.ofLp.1 z₁.ofLp.1] at hle
        calc
          ‖L (z₂.ofLp.1 - z₁.ofLp.1)‖ ^ 2 ≤
              (‖L‖ * ‖z₁.ofLp.1 - z₂.ofLp.1‖) ^ 2 := by gcongr
          _ = ‖L‖ ^ 2 * ‖z₁.ofLp.1 - z₂.ofLp.1‖ ^ 2 := by ring
      nlinarith [sq_nonneg ‖L‖]
    have hnonneg : 0 ≤ ‖L‖ * ‖z₁ - z₂‖ := mul_nonneg (norm_nonneg L) (norm_nonneg _)
    have habs := sq_le_sq.mp hsq
    rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hnonneg] at habs
  have hA : MonotoneOperator.IsMaximalMonotone
      (MonotoneOperator.opAdd
        (MonotoneOperator.prodPairOp
          (TauCeti.subdifferential (innerₗ H) f)
          (TauCeti.subdifferential (innerₗ G) (TauCeti.fenchelConjugate (innerₗ G) g)))
        (MonotoneOperator.ofFun S)) :=
    hA₀.add_ofFun_of_lipschitzWith hS_mono hS_lip
  set x := fun n ↦ (chambollePockIter f g L τ σ θ x₀ y₀ n).1
  set y := fun n ↦ (chambollePockIter f g L τ σ θ x₀ y₀ n).2
  let z : ℕ → W := fun n ↦ WithLp.toLp 2 (x (φ n + 1), y (φ n + 1))
  let u : ℕ → W := fun n ↦ WithLp.toLp 2
    (τ⁻¹ • (x (φ n) - x (φ n + 1)) + L.adjoint (y (φ n + 1) - y (φ n)),
      σ⁻¹ • (y (φ n) - y (φ n + 1)) + θ • L (x (φ n + 1) - x (φ n)))
  have hz_weak : Filter.Tendsto (fun n ↦ toWeakSpace ℝ W (z n)) Filter.atTop
      (nhds (toWeakSpace ℝ W (WithLp.toLp 2 (xBar, yBar)))) := by
    rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
    intro Φ
    let e := (InnerProductSpace.toDual ℝ W).toContinuousLinearEquiv
    let w : W := e.symm Φ
    have hΦ_eq : ∀ q : W, Φ q = inner ℝ w.ofLp.1 q.ofLp.1 + inner ℝ w.ofLp.2 q.ofLp.2 := by
      intro q
      have h1 : Φ q = (InnerProductSpace.toDual ℝ W w) q :=
        DFunLike.congr_fun (e.apply_symm_apply Φ).symm q
      rw [h1, InnerProductSpace.toDual_apply_apply, WithLp.prod_inner_apply]
    simp_rw [hΦ_eq]
    have h1 := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hx_sub)
      (InnerProductSpace.toDual ℝ H w.ofLp.1)
    have h2 := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hy_sub)
      (InnerProductSpace.toDual ℝ G w.ofLp.2)
    simp only [InnerProductSpace.toDual_apply_apply] at h1 h2
    exact h1.add h2
  have hu_lim : Filter.Tendsto u Filter.atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hdx_sub : Filter.Tendsto (fun n ↦ x (φ n + 1) - x (φ n)) Filter.atTop (nhds 0) :=
      hdx.comp hφ.tendsto_atTop
    have hdy_sub : Filter.Tendsto (fun n ↦ y (φ n + 1) - y (φ n)) Filter.atTop (nhds 0) :=
      hdy.comp hφ.tendsto_atTop
    have hu1 : Filter.Tendsto
        (fun n ↦ τ⁻¹ • (x (φ n) - x (φ n + 1)) + L.adjoint (y (φ n + 1) - y (φ n)))
        Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun n ↦ -(τ⁻¹ • (x (φ n + 1) - x (φ n))))
          Filter.atTop (nhds (-(τ⁻¹ • (0 : H)))) :=
        (hdx_sub.const_smul τ⁻¹).neg
      have h2 : Filter.Tendsto (fun n ↦ L.adjoint (y (φ n + 1) - y (φ n)))
          Filter.atTop (nhds (L.adjoint 0)) :=
        L.adjoint.continuous.continuousAt.tendsto.comp hdy_sub
      have hrew : ∀ n, τ⁻¹ • (x (φ n) - x (φ n + 1)) =
          -(τ⁻¹ • (x (φ n + 1) - x (φ n))) := fun n ↦ by
        rw [← smul_neg, neg_sub]
      simp_rw [hrew]
      simpa using h1.add h2
    have hu2 : Filter.Tendsto
        (fun n ↦ σ⁻¹ • (y (φ n) - y (φ n + 1)) + θ • L (x (φ n + 1) - x (φ n)))
        Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun n ↦ -(σ⁻¹ • (y (φ n + 1) - y (φ n))))
          Filter.atTop (nhds (-(σ⁻¹ • (0 : G)))) :=
        (hdy_sub.const_smul σ⁻¹).neg
      have h2 : Filter.Tendsto (fun n ↦ θ • L (x (φ n + 1) - x (φ n)))
          Filter.atTop (nhds (θ • L 0)) :=
        (L.continuous.continuousAt.tendsto.comp hdx_sub).const_smul θ
      have hrew : ∀ n, σ⁻¹ • (y (φ n) - y (φ n + 1)) =
          -(σ⁻¹ • (y (φ n + 1) - y (φ n))) := fun n ↦ by
        rw [← smul_neg, neg_sub]
      simp_rw [hrew]
      simpa using h1.add h2
    have hsq : Filter.Tendsto (fun n ↦ ‖u n‖ ^ 2) Filter.atTop (nhds 0) := by
      have hrew : ∀ n, ‖u n‖ ^ 2 =
          ‖τ⁻¹ • (x (φ n) - x (φ n + 1)) + L.adjoint (y (φ n + 1) - y (φ n))‖ ^ 2 +
            ‖σ⁻¹ • (y (φ n) - y (φ n + 1)) + θ • L (x (φ n + 1) - x (φ n))‖ ^ 2 := by
        intro n
        rw [← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply,
          real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
      simp_rw [hrew]
      simpa using (hu1.norm.pow 2).add (hu2.norm.pow 2)
    simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
      (Real.continuous_sqrt.tendsto 0).comp hsq
  have hmem : ∀ n : ℕ, u n ∈
      MonotoneOperator.opAdd
        (MonotoneOperator.prodPairOp
          (TauCeti.subdifferential (innerₗ H) f)
          (TauCeti.subdifferential (innerₗ G) (TauCeti.fenchelConjugate (innerₗ G) g)))
        (MonotoneOperator.ofFun S) (z n) := by
    intro n
    have hp1 := chambollePockIter_primal_mem_subdifferential (g := g) (L := L) (σ := σ) (θ := θ)
      hf hf_conv hf_lsc hτ x₀ y₀ (φ n)
    have hp2 := chambollePockIter_dual_mem_subdifferential (f := f) (L := L) (τ := τ) (θ := θ)
      hg hg_conv hg_lsc hσ x₀ y₀ (φ n)
    dsimp only at hp1 hp2
    refine ⟨WithLp.toLp 2
        (τ⁻¹ • (x (φ n) - x (φ n + 1)) - L.adjoint (y (φ n)),
          σ⁻¹ • (y (φ n) - y (φ n + 1)) + L (x (φ n + 1) + θ • (x (φ n + 1) - x (φ n)))),
      ⟨hp1, hp2⟩, S (z n), rfl, ?_⟩
    refine congrArg (WithLp.toLp 2) (Prod.ext ?_ ?_)
    · change τ⁻¹ • (x (φ n) - x (φ n + 1)) - L.adjoint (y (φ n)) + L.adjoint (y (φ n + 1)) =
        τ⁻¹ • (x (φ n) - x (φ n + 1)) + L.adjoint (y (φ n + 1) - y (φ n))
      rw [map_sub]; abel
    · change σ⁻¹ • (y (φ n) - y (φ n + 1)) + L (x (φ n + 1) + θ • (x (φ n + 1) - x (φ n))) +
        (-L (x (φ n + 1))) =
        σ⁻¹ • (y (φ n) - y (φ n + 1)) + θ • L (x (φ n + 1) - x (φ n))
      rw [map_add, map_smul]; abel
  have h0_mem := hA.mem_of_tendsto_toWeakSpace_of_tendsto hz_weak hu_lim hmem
  rcases h0_mem with ⟨v, ⟨hv1, hv2⟩, w, hw, hvw⟩
  rw [MonotoneOperator.mem_ofFun_iff] at hw
  subst hw
  have hfst : v.ofLp.1 + L.adjoint yBar = 0 := by
    have := congrArg (fun q : W ↦ q.ofLp.1) hvw
    simpa [S] using this
  have hsnd : v.ofLp.2 - L xBar = 0 := by
    have := congrArg (fun q : W ↦ q.ofLp.2) hvw
    simpa [S, sub_eq_add_neg] using this
  exact ⟨(eq_neg_of_add_eq_zero_left hfst) ▸ hv1, (sub_eq_zero.mp hsnd) ▸ hv2⟩

/-- Reflexivity of real Hilbert spaces via Riesz representation. -/
private theorem surjective_inclusionInDoubleDual_hilbert {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E) := by
  intro Φ
  let e : E ≃L[ℝ] StrongDual ℝ E := (InnerProductSpace.toDual ℝ E).toContinuousLinearEquiv
  let x : E := e.symm (Φ.comp e.toContinuousLinearMap)
  refine ⟨x, ContinuousLinearMap.ext fun f ↦ ?_⟩
  have hfe : f = e (e.symm f) := (e.apply_symm_apply f).symm
  conv_lhs => rw [hfe]
  conv_rhs => rw [hfe]
  change (InnerProductSpace.toDual ℝ E (e.symm f)) x =
    (Φ.comp e.toContinuousLinearMap) (e.symm f)
  simp only [InnerProductSpace.toDual_apply_apply]
  rw [real_inner_comm]
  exact DFunLike.congr_fun (e.apply_symm_apply (Φ.comp e.toContinuousLinearMap)) (e.symm f)

/-- Weak sequential compactness of bounded sequences in a real Hilbert space. -/
private theorem exists_tendsto_subseq_toWeakSpace_hilbert {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {u : ℕ → E} {C : ℝ} (hC : ∀ n : ℕ, ‖u n‖ ≤ C) :
    ∃ (xBar : E) (φ : ℕ → ℕ), StrictMono φ ∧
      Filter.Tendsto (fun n ↦ toWeakSpace ℝ E (u (φ n))) Filter.atTop
        (nhds (toWeakSpace ℝ E xBar)) := by
  let M : ℝ := max C 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have huM : ∀ n : ℕ, ‖u n‖ ≤ M := fun n ↦ (hC n).trans (le_max_left C 1)
  let I := Set.Icc (-(M ^ 2)) (M ^ 2)
  have : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  let f : ℕ → (ℕ → I) := fun n m ↦ ⟨inner ℝ (u m) (u n), by
    refine abs_le.mp ?_
    calc
      |inner ℝ (u m) (u n)| ≤ ‖u m‖ * ‖u n‖ := abs_real_inner_le_norm (u m) (u n)
      _ ≤ M * M := mul_le_mul (huM m) (huM n) (norm_nonneg _) hM_pos.le
      _ = M ^ 2 := by ring⟩
  obtain ⟨a, -, φ, hφ, ha⟩ :=
    (isCompact_univ : IsCompact (Set.univ : Set (ℕ → I))).isSeqCompact (x := f)
      (fun _ ↦ Set.mem_univ _)
  have hcoord : ∀ m : ℕ,
      Filter.Tendsto (fun n ↦ inner ℝ (u m) (u (φ n))) Filter.atTop (nhds ((a m : I) : ℝ)) := by
    intro m
    have hcont : Continuous (fun g : ℕ → I ↦ ((g m : I) : ℝ)) :=
      continuous_subtype_val.comp (continuous_apply m)
    exact (hcont.tendsto a).comp ha
  let K : Submodule ℝ E := (Submodule.span ℝ (Set.range u)).topologicalClosure
  have hK_closed : IsClosed (K : Set E) := isClosed_closure
  have : CompleteSpace K := hK_closed.completeSpace_coe
  have hspan_cauchy : ∀ p ∈ Submodule.span ℝ (Set.range u),
      CauchySeq (fun n ↦ inner ℝ p (u (φ n))) := by
    intro p hp
    induction hp using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨m, rfl⟩ := hx
      exact (hcoord m).cauchySeq
    | zero =>
      simp only [inner_zero_left]
      exact cauchySeq_const 0
    | add x y _ _ ihx ihy =>
      simp only [inner_add_left]
      exact ihx.add ihy
    | smul c x _ ihx =>
      simp only [inner_smul_left, conj_trivial]
      have h := (c • ContinuousLinearMap.id ℝ ℝ).uniformContinuous.comp_cauchySeq ihx
      have heq : (⇑(c • ContinuousLinearMap.id ℝ ℝ) ∘ fun n ↦ inner ℝ x (u (φ n))) =
          fun n ↦ c * inner ℝ x (u (φ n)) := by
        ext n
        simp [smul_eq_mul]
      rwa [heq] at h
  have hK_cauchy : ∀ y ∈ K, CauchySeq (fun n ↦ inner ℝ y (u (φ n))) := by
    intro y hy
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hy_cl : y ∈ closure (Submodule.span ℝ (Set.range u) : Set E) := hy
    rw [Metric.mem_closure_iff] at hy_cl
    obtain ⟨p, hp, hyp⟩ := hy_cl (ε / (3 * M)) (by positivity)
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp (hspan_cauchy p hp) (ε / 3) (by positivity)
    refine ⟨N, fun n₁ hn₁ n₂ hn₂ ↦ ?_⟩
    have h1 : |inner ℝ (y - p) (u (φ n₁))| < ε / 3 := by
      calc
        |inner ℝ (y - p) (u (φ n₁))| ≤ ‖y - p‖ * ‖u (φ n₁)‖ :=
          abs_real_inner_le_norm _ _
        _ ≤ ‖y - p‖ * M := mul_le_mul_of_nonneg_left (huM (φ n₁)) (norm_nonneg _)
        _ < (ε / (3 * M)) * M := by
          rw [dist_eq_norm] at hyp
          exact mul_lt_mul_of_pos_right hyp hM_pos
        _ = ε / 3 := by field_simp [hM_pos.ne']
    have h2 : |inner ℝ (y - p) (u (φ n₂))| < ε / 3 := by
      calc
        |inner ℝ (y - p) (u (φ n₂))| ≤ ‖y - p‖ * ‖u (φ n₂)‖ :=
          abs_real_inner_le_norm _ _
        _ ≤ ‖y - p‖ * M := mul_le_mul_of_nonneg_left (huM (φ n₂)) (norm_nonneg _)
        _ < (ε / (3 * M)) * M := by
          rw [dist_eq_norm] at hyp
          exact mul_lt_mul_of_pos_right hyp hM_pos
        _ = ε / 3 := by field_simp [hM_pos.ne']
    have h12 := hN n₁ hn₁ n₂ hn₂
    rw [Real.dist_eq] at h12 ⊢
    have hid : inner ℝ y (u (φ n₁)) - inner ℝ y (u (φ n₂)) =
        inner ℝ (y - p) (u (φ n₁)) + (inner ℝ p (u (φ n₁)) - inner ℝ p (u (φ n₂))) -
          inner ℝ (y - p) (u (φ n₂)) := by
      rw [inner_sub_left, inner_sub_left]; ring
    rw [hid]
    calc
      |inner ℝ (y - p) (u (φ n₁)) + (inner ℝ p (u (φ n₁)) - inner ℝ p (u (φ n₂))) -
          inner ℝ (y - p) (u (φ n₂))|
        ≤ |inner ℝ (y - p) (u (φ n₁)) + (inner ℝ p (u (φ n₁)) - inner ℝ p (u (φ n₂)))| +
            |inner ℝ (y - p) (u (φ n₂))| := by
          simpa [← Real.norm_eq_abs] using
            norm_sub_le (inner ℝ (y - p) (u (φ n₁)) + (inner ℝ p (u (φ n₁)) - inner ℝ p (u (φ n₂))))
              (inner ℝ (y - p) (u (φ n₂)))
      _ ≤ |inner ℝ (y - p) (u (φ n₁))| + |inner ℝ p (u (φ n₁)) - inner ℝ p (u (φ n₂))| +
            |inner ℝ (y - p) (u (φ n₂))| := by
          gcongr
          simpa [← Real.norm_eq_abs] using
            norm_add_le (inner ℝ (y - p) (u (φ n₁))) (inner ℝ p (u (φ n₁)) - inner ℝ p (u (φ n₂)))
      _ < ε / 3 + ε / 3 + ε / 3 := by linarith
      _ = ε := by ring
  have hE_lim : ∀ z : E, ∃ l : ℝ,
      Filter.Tendsto (fun n ↦ inner ℝ z (u (φ n))) Filter.atTop (nhds l) := by
    intro z
    let φ_K : StrongDual ℝ K := (InnerProductSpace.toDual ℝ E z).comp K.subtypeL
    let y : K := (InnerProductSpace.toDual ℝ K).symm φ_K
    have heq : ∀ n, inner ℝ z (u (φ n)) = inner ℝ (y : E) (u (φ n)) := by
      intro n
      have huK : u (φ n) ∈ K :=
        Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_range_self _))
      have h1 : inner ℝ (⟨u (φ n), huK⟩ : K) y = φ_K ⟨u (φ n), huK⟩ := by
        have h2 : φ_K ⟨u (φ n), huK⟩ = (InnerProductSpace.toDual ℝ K y) ⟨u (φ n), huK⟩ :=
          DFunLike.congr_fun ((InnerProductSpace.toDual ℝ K).apply_symm_apply φ_K).symm
            ⟨u (φ n), huK⟩
        rw [h2, InnerProductSpace.toDual_apply_apply, real_inner_comm]
      have hlhs : inner ℝ (⟨u (φ n), huK⟩ : K) y = inner ℝ (y : E) (u (φ n)) := by
        rw [real_inner_comm]; rfl
      have hrhs : φ_K ⟨u (φ n), huK⟩ = inner ℝ z (u (φ n)) := by
        simp [φ_K, InnerProductSpace.toDual_apply_apply]
      linarith
    simp_rw [heq]
    exact cauchySeq_tendsto_of_complete (hK_cauchy (y : E) y.2)
  let Lfun : E → ℝ := fun z ↦ Classical.choose (hE_lim z)
  have hLfun : ∀ z : E,
      Filter.Tendsto (fun n ↦ inner ℝ z (u (φ n))) Filter.atTop (nhds (Lfun z)) :=
    fun z ↦ Classical.choose_spec (hE_lim z)
  let L : StrongDual ℝ E := LinearMap.mkContinuous
    { toFun := Lfun
      map_add' := fun z₁ z₂ ↦ by
        refine tendsto_nhds_unique (hLfun (z₁ + z₂)) ?_
        simpa only [inner_add_left] using (hLfun z₁).add (hLfun z₂)
      map_smul' := fun c z ↦ by
        refine tendsto_nhds_unique (hLfun (c • z)) ?_
        simpa only [inner_smul_left, conj_trivial, RingHom.id_apply, smul_eq_mul] using
          (hLfun z).const_mul c }
    M
    (fun z ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs]
      refine le_of_tendsto (hLfun z).abs (Filter.Eventually.of_forall fun n ↦ ?_)
      calc
        |inner ℝ z (u (φ n))| ≤ ‖z‖ * ‖u (φ n)‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖z‖ * M := mul_le_mul_of_nonneg_left (huM (φ n)) (norm_nonneg _)
        _ = M * ‖z‖ := mul_comm _ _)
  let xBar : E := (InnerProductSpace.toDual ℝ E).symm L
  refine ⟨xBar, φ, hφ, ?_⟩
  rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
  intro Φ
  let z : E := (InnerProductSpace.toDual ℝ E).symm Φ
  have hΦ_eq : ∀ w : E, Φ w = inner ℝ z w := fun w ↦ by
    have h1 : Φ w = (InnerProductSpace.toDual ℝ E z) w :=
      DFunLike.congr_fun ((InnerProductSpace.toDual ℝ E).apply_symm_apply Φ).symm w
    simpa [InnerProductSpace.toDual_apply_apply] using h1
  simp_rw [hΦ_eq]
  have hxBar_eq : inner ℝ z xBar = Lfun z := by
    have h1 : L z = (InnerProductSpace.toDual ℝ E xBar) z :=
      DFunLike.congr_fun ((InnerProductSpace.toDual ℝ E).apply_symm_apply L).symm z
    rw [real_inner_comm]
    simpa [InnerProductSpace.toDual_apply_apply, L] using h1.symm
  rw [hxBar_eq]
  exact hLfun z

end PrivateHelpers

section MainTheorems

variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]

/-- Theorem 1 (`\label{thm:pd}`): under `IsChambollePockProblem f g L`, `θ ≥ 1/2`, `τ, σ > 0`,
`τσ‖L‖² ≤ 4 / (1 + 2θ)`, and at least one strict inequality, `F_k + G_k` is summable with partial
sums bounded by `V_0`, and the ergodic primal–dual gap `𝒟_{x_*, y_*}(x̄_K, ȳ_K)` is bounded by
`V_0 / K` for every `K ≥ 1`. -/
theorem ergodic_primalDualGap_bound {f : H → EReal} {g : G → EReal} {L : H →L[ℝ] G}
    (hprob : IsChambollePockProblem f g L) {xStar : H} {yStar : G}
    (hkkt : IsKKTPoint f g L xStar yStar) {τ σ θ : ℝ}
    (hθ : 1 / 2 ≤ θ) (hτ : 0 < τ) (hσ : 0 < σ)
    (hstep : τ * σ * ‖L‖ ^ 2 ≤ 4 / (1 + 2 * θ))
    (hstrict : 1 / 2 < θ ∨ τ * σ * ‖L‖ ^ 2 < 4 / (1 + 2 * θ))
    (x₀ : H) (y₀ : G) {K : ℕ} (hK : 1 ≤ K) :
    let x := fun n ↦ (chambollePockIter f g L τ σ θ x₀ y₀ n).1
    let y := fun n ↦ (chambollePockIter f g L τ σ θ x₀ y₀ n).2
    Summable (fun k ↦ primalGapSeq f L xStar yStar x k + dualGapSeq g L xStar yStar y k) ∧
      (∑ k ∈ Finset.range K,
        (primalGapSeq f L xStar yStar x k + dualGapSeq g L xStar yStar y k) ≤
          lyapunovEnergy f L τ σ θ xStar yStar x y 0) ∧
      primalDualGap f g L xStar yStar (ergodicPrimal x K) (ergodicDual y K) ≤
        ((lyapunovEnergy f L τ σ θ xStar yStar x y 0 / (K : ℝ) : ℝ) : EReal) := by
  dsimp only
  obtain ⟨hf, hf_conv, hf_lsc, hg, hg_conv, hg_lsc, hL, -⟩ := hprob
  set x := fun n ↦ (chambollePockIter f g L τ σ θ x₀ y₀ n).1
  set y := fun n ↦ (chambollePockIter f g L τ σ θ x₀ y₀ n).2
  obtain ⟨-, hpart⟩ := lyapunov_step_drop_and_partial_sum hf hf_conv hf_lsc hg hg_conv hg_lsc
    hL hkkt hθ hτ hσ hstep hstrict x₀ y₀
  have hS_nn : ∀ k : ℕ,
      0 ≤ primalGapSeq f L xStar yStar x k + dualGapSeq g L xStar yStar y k := fun k ↦
    add_nonneg (primalGapSeq_nonneg hf hf_conv hf_lsc hkkt hτ x₀ y₀ k)
      (dualGapSeq_nonneg hg hg_conv hg_lsc hkkt hσ x₀ y₀ k)
  have hsumm : Summable
      (fun k ↦ primalGapSeq f L xStar yStar x k + dualGapSeq g L xStar yStar y k) :=
    summable_of_sum_range_le hS_nn hpart
  refine ⟨hsumm, hpart K, ?_⟩
  have hfx_top : ∀ k ∈ Finset.range K, f (x (k + 1)) ≠ ⊤ := fun k _ ↦ by
    change f (chambollePockIter f g L τ σ θ x₀ y₀ (k + 1)).1 ≠ ⊤
    rw [chambollePockIter_succ, chambollePockStep_fst]
    exact apply_proximalMap_ne_top_real hf hf_conv hf_lsc hτ _
  have hgstar_prop := TauCeti.isProper_fenchelConjugate_innerₗ hg hg_conv hg_lsc
  have hgstar_conv := TauCeti.convex_epigraph_fenchelConjugate (innerₗ G) g
  have hgstar_lsc := TauCeti.lowerSemicontinuous_fenchelConjugate_innerₗ g
  have hgy_top : ∀ k ∈ Finset.range K,
      TauCeti.fenchelConjugate (innerₗ G) g (y (k + 1)) ≠ ⊤ := fun k _ ↦ by
    change TauCeti.fenchelConjugate (innerₗ G) g
      (chambollePockIter f g L τ σ θ x₀ y₀ (k + 1)).2 ≠ ⊤
    rw [chambollePockIter_succ, chambollePockStep_snd]
    exact apply_proximalMap_ne_top_real hgstar_prop hgstar_conv hgstar_lsc hσ _
  obtain ⟨hxBar_top, hjen_f⟩ := jensen_finset_avg_ereal hf.ne_bot hf_conv hK hfx_top
  obtain ⟨hyBar_top, hjen_g⟩ :=
    jensen_finset_avg_ereal hgstar_prop.ne_bot hgstar_conv hK hgy_top
  rw [← ergodicPrimal_eq_sum_range x K] at hxBar_top hjen_f
  rw [← ergodicDual_eq_sum_range y K] at hyBar_top hjen_g
  rw [primalDualGap_eq_coe_of_ne_top hf.ne_bot hgstar_prop.ne_bot hkkt hxBar_top hyBar_top,
    EReal.coe_le_coe_iff]
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hK)
  have hlin_x :
      inner ℝ (L.adjoint yStar) (ergodicPrimal x K - xStar) =
        (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, inner ℝ (L.adjoint yStar) (x (k + 1) - xStar) := by
    rw [ergodicPrimal_eq_sum_range, inner_sub_right, inner_smul_right, inner_sum]
    have hconst : inner ℝ (L.adjoint yStar) xStar =
        (K : ℝ)⁻¹ * ∑ _k ∈ Finset.range K, inner ℝ (L.adjoint yStar) xStar := by
      simp [hK_pos.ne']
    rw [hconst, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [inner_sub_right]
  have hlin_y :
      inner ℝ (L xStar) (ergodicDual y K - yStar) =
        (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, inner ℝ (L xStar) (y (k + 1) - yStar) := by
    rw [ergodicDual_eq_sum_range, inner_sub_right, inner_smul_right, inner_sum]
    have hconst : inner ℝ (L xStar) yStar =
        (K : ℝ)⁻¹ * ∑ _k ∈ Finset.range K, inner ℝ (L xStar) yStar := by
      simp [hK_pos.ne']
    rw [hconst, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [inner_sub_right]
  have hsum_f : (K : ℝ)⁻¹ * ∑ _k ∈ Finset.range K, (f xStar).toReal = (f xStar).toReal := by
    simp [hK_pos.ne']
  have hsum_g :
      (K : ℝ)⁻¹ * ∑ _k ∈ Finset.range K,
        (TauCeti.fenchelConjugate (innerₗ G) g yStar).toReal =
      (TauCeti.fenchelConjugate (innerₗ G) g yStar).toReal := by
    simp [hK_pos.ne']
  have havg_sum :
      (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K,
        (primalGapSeq f L xStar yStar x k + dualGapSeq g L xStar yStar y k) =
      ((K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, (f (x (k + 1))).toReal - (f xStar).toReal +
          inner ℝ (L.adjoint yStar) (ergodicPrimal x K - xStar)) +
        ((K : ℝ)⁻¹ * ∑ k ∈ Finset.range K,
            (TauCeti.fenchelConjugate (innerₗ G) g (y (k + 1))).toReal -
          (TauCeti.fenchelConjugate (innerₗ G) g yStar).toReal -
          inner ℝ (L xStar) (ergodicDual y K - yStar)) := by
    simp only [primalGapSeq_def, dualGapSeq_def, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      mul_add, mul_sub]
    rw [hsum_f, hsum_g, hlin_x, hlin_y]
  calc
    (f (ergodicPrimal x K)).toReal - (f xStar).toReal +
        inner ℝ (L.adjoint yStar) (ergodicPrimal x K - xStar) +
      ((TauCeti.fenchelConjugate (innerₗ G) g (ergodicDual y K)).toReal -
        (TauCeti.fenchelConjugate (innerₗ G) g yStar).toReal -
        inner ℝ (L xStar) (ergodicDual y K - yStar))
      ≤ (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K,
          (primalGapSeq f L xStar yStar x k + dualGapSeq g L xStar yStar y k) := by
        linarith [hjen_f, hjen_g, havg_sum]
    _ ≤ (K : ℝ)⁻¹ * lyapunovEnergy f L τ σ θ xStar yStar x y 0 :=
        mul_le_mul_of_nonneg_left (hpart K) (by positivity)
    _ = lyapunovEnergy f L τ σ θ xStar yStar x y 0 / (K : ℝ) := by ring

/-- Theorem 2 (`\label{thm:sequence}`): under `IsChambollePockProblem f g L`, strict extrapolation
`θ > 1/2`, and strict step-size bound `τσ‖L‖² < 4 / (1 + 2θ)`, the Chambolle–Pock iterates
`(x_k, y_k)` converge weakly in `H × G` to a KKT saddle point `(x̄, ȳ)`. -/
theorem chambollePockIter_tendsto_toWeakSpace {f : H → EReal} {g : G → EReal} {L : H →L[ℝ] G}
    (hprob : IsChambollePockProblem f g L) {τ σ θ : ℝ}
    (hθ : 1 / 2 < θ) (hτ : 0 < τ) (hσ : 0 < σ)
    (hstep : τ * σ * ‖L‖ ^ 2 < 4 / (1 + 2 * θ)) (x₀ : H) (y₀ : G) :
    let x := fun n ↦ (chambollePockIter f g L τ σ θ x₀ y₀ n).1
    let y := fun n ↦ (chambollePockIter f g L τ σ θ x₀ y₀ n).2
    ∃ xBar : H, ∃ yBar : G, IsKKTPoint f g L xBar yBar ∧
      Filter.Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) Filter.atTop
        (nhds (toWeakSpace ℝ H xBar)) ∧
      Filter.Tendsto (fun k ↦ toWeakSpace ℝ G (y k)) Filter.atTop
        (nhds (toWeakSpace ℝ G yBar)) := by
  dsimp only
  obtain ⟨hf, hf_conv, hf_lsc, hg, hg_conv, hg_lsc, hL, x₀Star, y₀Star, hkkt₀⟩ := hprob
  set x := fun n ↦ (chambollePockIter f g L τ σ θ x₀ y₀ n).1
  set y := fun n ↦ (chambollePockIter f g L τ σ θ x₀ y₀ n).2
  have hL_pos : 0 < ‖L‖ := norm_pos_iff.mpr hL
  have hpos : 0 < τ * σ * ‖L‖ ^ 2 := by positivity
  have hcoeff1 : 0 < 8 * θ - τ * σ * ‖L‖ ^ 2 * (4 * θ ^ 2 + 1) :=
    lyapunovCoeff_pos L hθ.le hstep.le (Or.inl hθ)
  have hcoeff2 :
      0 < (4 * θ ^ 2 - 1) * (4 - τ * σ * ‖L‖ ^ 2 * (2 * θ + 1)) *
        (4 - τ * σ * ‖L‖ ^ 2 * (2 * θ - 1)) /
        (16 * τ * (8 * θ - τ * σ * ‖L‖ ^ 2 * (4 * θ ^ 2 + 1))) :=
    lyapunovResidualCoeff_pos L hθ hτ hσ hpos hstep
  have hV_conv : ∀ {xStar : H} {yStar : G}, IsKKTPoint f g L xStar yStar →
      ∃ lV : ℝ, Filter.Tendsto (lyapunovEnergy f L τ σ θ xStar yStar x y)
        Filter.atTop (nhds lV) := by
    intro xStar yStar hkkt
    obtain ⟨hdrop, _⟩ := lyapunov_step_drop_and_partial_sum hf hf_conv hf_lsc hg hg_conv hg_lsc
      hL hkkt hθ.le hτ hσ hstep.le (Or.inl hθ) x₀ y₀
    have hant : Antitone (lyapunovEnergy f L τ σ θ xStar yStar x y) :=
      antitone_nat_of_succ_le fun k ↦ by
        have hS : 0 ≤ primalGapSeq f L xStar yStar x k + dualGapSeq g L xStar yStar y k :=
          add_nonneg (primalGapSeq_nonneg hf hf_conv hf_lsc hkkt hτ x₀ y₀ k)
            (dualGapSeq_nonneg hg hg_conv hg_lsc hkkt hσ x₀ y₀ k)
        linarith [hdrop k]
    have hbdd : BddBelow (Set.range (lyapunovEnergy f L τ σ θ xStar yStar x y)) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨k, rfl⟩
      exact lyapunovEnergy_nonneg hf hf_conv hf_lsc hkkt hθ.le hτ hσ hstep.le x₀ y₀ k
    exact ⟨⨅ k, lyapunovEnergy f L τ σ θ xStar yStar x y k, tendsto_atTop_ciInf hant hbdd⟩
  have hdiff₀ : Filter.Tendsto
      (fun k ↦ lyapunovEnergy f L τ σ θ x₀Star y₀Star x y k -
        lyapunovEnergy f L τ σ θ x₀Star y₀Star x y (k + 1)) Filter.atTop (nhds 0) := by
    obtain ⟨lV₀, hlV₀⟩ := hV_conv hkkt₀
    simpa using hlV₀.sub ((Filter.tendsto_add_atTop_iff_nat 1).mpr hlV₀)
  have hF₀_lim : Filter.Tendsto (primalGapSeq f L x₀Star y₀Star x) Filter.atTop (nhds 0) := by
    obtain ⟨hdrop, _⟩ := lyapunov_step_drop_and_partial_sum hf hf_conv hf_lsc hg hg_conv hg_lsc
      hL hkkt₀ hθ.le hτ hσ hstep.le (Or.inl hθ) x₀ y₀
    refine squeeze_zero
      (fun k ↦ primalGapSeq_nonneg hf hf_conv hf_lsc hkkt₀ (σ := σ) (θ := θ) hτ x₀ y₀ k)
      (fun k ↦ ?_) hdiff₀
    have hGk := dualGapSeq_nonneg hg hg_conv hg_lsc hkkt₀ (τ := τ) (θ := θ) hσ x₀ y₀ k
    linarith [hdrop k]
  have hdx_lim : Filter.Tendsto (fun k ↦ ‖x (k + 1) - x k‖) Filter.atTop (nhds 0) := by
    have hsq_c : Filter.Tendsto
        (fun k ↦ ((4 * θ ^ 2 - 1) * (4 - τ * σ * ‖L‖ ^ 2 * (2 * θ + 1)) *
          (4 - τ * σ * ‖L‖ ^ 2 * (2 * θ - 1)) /
          (16 * τ * (8 * θ - τ * σ * ‖L‖ ^ 2 * (4 * θ ^ 2 + 1)))) *
          ‖x (k + 1) - x k‖ ^ 2) Filter.atTop (nhds 0) := by
      refine squeeze_zero (fun _ ↦ by positivity) (fun k ↦ ?_) hdiff₀
      have hlyap := lyapunov_inequality hf hf_conv hf_lsc hg hg_conv hg_lsc hkkt₀
        hθ.le hτ hσ hstep.le (Or.inl hθ) x₀ y₀ k
      dsimp only at hlyap
      have hFk := primalGapSeq_nonneg hf hf_conv hf_lsc hkkt₀ (σ := σ) (θ := θ) hτ x₀ y₀ k
      have hGk := dualGapSeq_nonneg hg hg_conv hg_lsc hkkt₀ (τ := τ) (θ := θ) hσ x₀ y₀ k
      have ht1 : 0 ≤ (1 / (2 * σ)) *
          ‖y (k + 1) - y k - σ • ((1 / 2 : ℝ) • (L (x (k + 1)) - L (x (k + 2))) -
            θ • (L (x k) - L (x (k + 1))))‖ ^ 2 := by positivity
      have ht2 : 0 ≤ ((8 * θ - τ * σ * ‖L‖ ^ 2 * (4 * θ ^ 2 + 1)) / (16 * τ)) *
          ‖x (k + 2) - x (k + 1) -
            (4 * (1 - τ * σ * θ * ‖L‖ ^ 2) /
              (8 * θ - τ * σ * ‖L‖ ^ 2 * (4 * θ ^ 2 + 1))) • (x (k + 1) - x k)‖ ^ 2 := by
        positivity
      linarith
    set c₂ := (4 * θ ^ 2 - 1) * (4 - τ * σ * ‖L‖ ^ 2 * (2 * θ + 1)) *
      (4 - τ * σ * ‖L‖ ^ 2 * (2 * θ - 1)) /
      (16 * τ * (8 * θ - τ * σ * ‖L‖ ^ 2 * (4 * θ ^ 2 + 1)))
    have hsq : Filter.Tendsto (fun k ↦ ‖x (k + 1) - x k‖ ^ 2) Filter.atTop (nhds 0) := by
      have hmul := hsq_c.const_mul c₂⁻¹
      have hrew : ∀ k, c₂⁻¹ * (c₂ * ‖x (k + 1) - x k‖ ^ 2) = ‖x (k + 1) - x k‖ ^ 2 := by
        intro k
        rw [← mul_assoc, inv_mul_cancel₀ hcoeff2.ne', one_mul]
      simp_rw [hrew] at hmul
      simpa using hmul
    simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
      (Real.continuous_sqrt.tendsto 0).comp hsq
  have hdx_vec : Filter.Tendsto (fun k ↦ x (k + 1) - x k) Filter.atTop (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hdx_lim
  have hdy_lim : Filter.Tendsto (fun k ↦ ‖y (k + 1) - y k‖) Filter.atTop (nhds 0) := by
    have hr_sq : Filter.Tendsto
        (fun k ↦ ‖y (k + 1) - y k -
          σ • ((1 / 2 : ℝ) • (L (x (k + 1)) - L (x (k + 2))) -
            θ • (L (x k) - L (x (k + 1))))‖ ^ 2) Filter.atTop (nhds 0) := by
      have hr_c : Filter.Tendsto
          (fun k ↦ (1 / (2 * σ)) *
            ‖y (k + 1) - y k -
              σ • ((1 / 2 : ℝ) • (L (x (k + 1)) - L (x (k + 2))) -
                θ • (L (x k) - L (x (k + 1))))‖ ^ 2) Filter.atTop (nhds 0) := by
        refine squeeze_zero (fun _ ↦ by positivity) (fun k ↦ ?_) hdiff₀
        have hlyap := lyapunov_inequality hf hf_conv hf_lsc hg hg_conv hg_lsc hkkt₀
          hθ.le hτ hσ hstep.le (Or.inl hθ) x₀ y₀ k
        dsimp only at hlyap
        have hFk := primalGapSeq_nonneg hf hf_conv hf_lsc hkkt₀ (σ := σ) (θ := θ) hτ x₀ y₀ k
        have hGk := dualGapSeq_nonneg hg hg_conv hg_lsc hkkt₀ (τ := τ) (θ := θ) hσ x₀ y₀ k
        have ht2 : 0 ≤ ((8 * θ - τ * σ * ‖L‖ ^ 2 * (4 * θ ^ 2 + 1)) / (16 * τ)) *
            ‖x (k + 2) - x (k + 1) -
              (4 * (1 - τ * σ * θ * ‖L‖ ^ 2) /
                (8 * θ - τ * σ * ‖L‖ ^ 2 * (4 * θ ^ 2 + 1))) • (x (k + 1) - x k)‖ ^ 2 := by
          positivity
        have ht3 : 0 ≤ ((4 * θ ^ 2 - 1) * (4 - τ * σ * ‖L‖ ^ 2 * (2 * θ + 1)) *
            (4 - τ * σ * ‖L‖ ^ 2 * (2 * θ - 1)) /
            (16 * τ * (8 * θ - τ * σ * ‖L‖ ^ 2 * (4 * θ ^ 2 + 1)))) *
            ‖x (k + 1) - x k‖ ^ 2 := by positivity
        linarith
      have hmul := hr_c.const_mul (2 * σ)
      have hrew : ∀ k, 2 * σ * ((1 / (2 * σ)) *
          ‖y (k + 1) - y k -
            σ • ((1 / 2 : ℝ) • (L (x (k + 1)) - L (x (k + 2))) -
              θ • (L (x k) - L (x (k + 1))))‖ ^ 2) =
          ‖y (k + 1) - y k -
            σ • ((1 / 2 : ℝ) • (L (x (k + 1)) - L (x (k + 2))) -
              θ • (L (x k) - L (x (k + 1))))‖ ^ 2 := by
        intro k; field_simp [hσ.ne']
      simp_rw [hrew] at hmul
      simpa using hmul
    have hr_norm : Filter.Tendsto
        (fun k ↦ ‖y (k + 1) - y k -
          σ • ((1 / 2 : ℝ) • (L (x (k + 1)) - L (x (k + 2))) -
            θ • (L (x k) - L (x (k + 1))))‖) Filter.atTop (nhds 0) := by
      simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
        (Real.continuous_sqrt.tendsto 0).comp hr_sq
    have hLdx : Filter.Tendsto (fun k ↦ L (x (k + 1)) - L (x k)) Filter.atTop (nhds 0) := by
      have := L.continuous.continuousAt.tendsto.comp hdx_vec
      simpa [Function.comp_def] using this
    have hrem : Filter.Tendsto
        (fun k ↦ σ • ((1 / 2 : ℝ) • (L (x (k + 1)) - L (x (k + 2))) -
          θ • (L (x k) - L (x (k + 1))))) Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun k ↦ (1 / 2 : ℝ) • (-(L (x (k + 2)) - L (x (k + 1)))))
          Filter.atTop (nhds 0) := by
        simpa using (((Filter.tendsto_add_atTop_iff_nat 1).mpr hLdx).neg).const_smul (1 / 2 : ℝ)
      have h2 : Filter.Tendsto (fun k ↦ θ • (-(L (x (k + 1)) - L (x k))))
          Filter.atTop (nhds 0) := by
        simpa using (hLdx.neg).const_smul θ
      have hsub : Filter.Tendsto
          (fun k ↦ (1 / 2 : ℝ) • (L (x (k + 1)) - L (x (k + 2))) -
            θ • (L (x k) - L (x (k + 1)))) Filter.atTop (nhds 0) := by
        have hrew : ∀ k,
            (1 / 2 : ℝ) • (L (x (k + 1)) - L (x (k + 2))) -
              θ • (L (x k) - L (x (k + 1))) =
            (1 / 2 : ℝ) • (-(L (x (k + 2)) - L (x (k + 1)))) -
              θ • (-(L (x (k + 1)) - L (x k))) := fun k ↦ by
          rw [neg_sub, neg_sub]
        simp_rw [hrew]
        simpa using h1.sub h2
      simpa using hsub.const_smul σ
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (by simpa using hr_norm.add hrem.norm)
    calc
      ‖y (k + 1) - y k‖ =
          ‖(y (k + 1) - y k -
            σ • ((1 / 2 : ℝ) • (L (x (k + 1)) - L (x (k + 2))) -
              θ • (L (x k) - L (x (k + 1))))) +
            σ • ((1 / 2 : ℝ) • (L (x (k + 1)) - L (x (k + 2))) -
              θ • (L (x k) - L (x (k + 1))))‖ := by
        congr 1; abel
      _ ≤ _ := by convert norm_add_le _ _ using 2 <;> norm_num
  have hdy_vec : Filter.Tendsto (fun k ↦ y (k + 1) - y k) Filter.atTop (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hdy_lim
  obtain ⟨hdrop₀, _⟩ := lyapunov_step_drop_and_partial_sum hf hf_conv hf_lsc hg hg_conv hg_lsc
    hL hkkt₀ hθ.le hτ hσ hstep.le (Or.inl hθ) x₀ y₀
  have hV₀_le : ∀ k : ℕ,
      lyapunovEnergy f L τ σ θ x₀Star y₀Star x y k ≤
        lyapunovEnergy f L τ σ θ x₀Star y₀Star x y 0 := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      have hS := add_nonneg
        (primalGapSeq_nonneg hf hf_conv hf_lsc hkkt₀ (σ := σ) (θ := θ) hτ x₀ y₀ k)
        (dualGapSeq_nonneg hg hg_conv hg_lsc hkkt₀ (τ := τ) (θ := θ) hσ x₀ y₀ k)
      linarith [hdrop₀ k]
  set V₀0 := lyapunovEnergy f L τ σ θ x₀Star y₀Star x y 0
  have hV₀0_nn : 0 ≤ V₀0 :=
    lyapunovEnergy_nonneg hf hf_conv hf_lsc hkkt₀ hθ.le hτ hσ hstep.le x₀ y₀ 0
  have hx_bdd_succ : ∃ Bx : ℝ, 0 ≤ Bx ∧ ∀ k : ℕ, ‖x (k + 1)‖ ≤ Bx := by
    refine ⟨Real.sqrt (2 * τ * V₀0) + ‖x₀Star‖, by positivity, fun k ↦ ?_⟩
    have hb := (lyapunovEnergy_term_bounds hf hf_conv hf_lsc hkkt₀ hθ.le hτ hσ hstep.le x₀ y₀ k).1
    have hsq : ‖x (k + 1) - x₀Star‖ ^ 2 ≤ 2 * τ * V₀0 := by
      have : (1 / (2 * τ)) * ‖x (k + 1) - x₀Star‖ ^ 2 ≤ V₀0 := hb.trans (hV₀_le k)
      have hmul := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 2 * τ)
      have hid : 2 * τ * ((1 / (2 * τ)) * ‖x (k + 1) - x₀Star‖ ^ 2) =
          ‖x (k + 1) - x₀Star‖ ^ 2 := by field_simp [hτ.ne']
      linarith
    have hnorm : ‖x (k + 1) - x₀Star‖ ≤ Real.sqrt (2 * τ * V₀0) :=
      (Real.le_sqrt_of_sq_le hsq)
    calc
      ‖x (k + 1)‖ = ‖(x (k + 1) - x₀Star) + x₀Star‖ := by congr 1; abel
      _ ≤ ‖x (k + 1) - x₀Star‖ + ‖x₀Star‖ := norm_add_le _ _
      _ ≤ Real.sqrt (2 * τ * V₀0) + ‖x₀Star‖ := by linarith [hnorm]
  obtain ⟨Bx, hBx_nn, hBx⟩ := hx_bdd_succ
  have hx_bdd : Bornology.IsBounded (Set.range x) := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨max ‖x₀‖ Bx, ?_⟩
    rintro _ ⟨n, rfl⟩
    cases n with
    | zero => exact le_max_left _ _
    | succ k => exact (hBx k).trans (le_max_right _ _)
  have hy_bdd_succ : ∃ By : ℝ, 0 ≤ By ∧ ∀ k : ℕ, ‖y (k + 1)‖ ≤ By := by
    let Cx : ℝ := max ‖x₀‖ Bx
    have hCx : ∀ n : ℕ, ‖x n‖ ≤ Cx := fun n ↦ match n with
      | 0 => le_max_left _ _
      | k + 1 => (hBx k).trans (le_max_right _ _)
    refine ⟨Real.sqrt (2 * σ * V₀0) + ‖y₀Star‖ + (σ * θ) * ‖L‖ * (2 * Cx),
      by positivity, fun k ↦ ?_⟩
    let m := k + 1
    have hb := (lyapunovEnergy_term_bounds hf hf_conv hf_lsc hkkt₀ hθ.le hτ hσ hstep.le x₀ y₀ m).2
    have hsq : ‖y m - y₀Star + (σ * θ) • (L (x (m + 1)) - L (x m))‖ ^ 2 ≤ 2 * σ * V₀0 := by
      have : (1 / (2 * σ)) *
          ‖y m - y₀Star + (σ * θ) • (L (x (m + 1)) - L (x m))‖ ^ 2 ≤ V₀0 := hb.trans (hV₀_le m)
      have hmul := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 2 * σ)
      have hid : 2 * σ * ((1 / (2 * σ)) *
          ‖y m - y₀Star + (σ * θ) • (L (x (m + 1)) - L (x m))‖ ^ 2) =
          ‖y m - y₀Star + (σ * θ) • (L (x (m + 1)) - L (x m))‖ ^ 2 := by field_simp [hσ.ne']
      linarith
    have hnorm := Real.le_sqrt_of_sq_le hsq
    have hshift : ‖(σ * θ) • (L (x (m + 1)) - L (x m))‖ ≤ (σ * θ) * ‖L‖ * (2 * Cx) := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), ← map_sub]
      calc
        σ * θ * ‖L (x (m + 1) - x m)‖ ≤ σ * θ * (‖L‖ * ‖x (m + 1) - x m‖) :=
          mul_le_mul_of_nonneg_left (L.le_opNorm _) (by positivity)
        _ ≤ σ * θ * (‖L‖ * (‖x (m + 1)‖ + ‖x m‖)) := by
          gcongr
          exact norm_sub_le _ _
        _ ≤ σ * θ * (‖L‖ * (Cx + Cx)) := by
          gcongr
          · exact hCx (m + 1)
          · exact hCx m
        _ = (σ * θ) * ‖L‖ * (2 * Cx) := by ring
    calc
      ‖y (k + 1)‖ = ‖(y m - y₀Star + (σ * θ) • (L (x (m + 1)) - L (x m))) + y₀Star -
          (σ * θ) • (L (x (m + 1)) - L (x m))‖ := by dsimp only [m]; congr 1; abel
      _ ≤ ‖(y m - y₀Star + (σ * θ) • (L (x (m + 1)) - L (x m))) + y₀Star‖ +
          ‖(σ * θ) • (L (x (m + 1)) - L (x m))‖ := norm_sub_le _ _
      _ ≤ ‖y m - y₀Star + (σ * θ) • (L (x (m + 1)) - L (x m))‖ + ‖y₀Star‖ +
          ‖(σ * θ) • (L (x (m + 1)) - L (x m))‖ := by gcongr; exact norm_add_le _ _
      _ ≤ Real.sqrt (2 * σ * V₀0) + ‖y₀Star‖ + (σ * θ) * ‖L‖ * (2 * Cx) := by linarith
  obtain ⟨By, hBy_nn, hBy⟩ := hy_bdd_succ
  have hy_bdd : Bornology.IsBounded (Set.range y) := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨max ‖y₀‖ By, ?_⟩
    rintro _ ⟨n, rfl⟩
    cases n with
    | zero => exact le_max_left _ _
    | succ k => exact (hBy k).trans (le_max_right _ _)
  have hdist_conv : ∀ {xStar : H} {yStar : G}, IsKKTPoint f g L xStar yStar →
      ∃ lD : ℝ, Filter.Tendsto
        (fun k ↦ (1 / (2 * τ)) * ‖x (k + 1) - xStar‖ ^ 2 +
          (1 / (2 * σ)) * ‖y (k + 1) - yStar‖ ^ 2) Filter.atTop (nhds lD) := by
    intro xStar yStar hkkt
    obtain ⟨lV, hlV⟩ := hV_conv hkkt
    have hFk_lim : Filter.Tendsto (primalGapSeq f L xStar yStar x) Filter.atTop (nhds 0) := by
      obtain ⟨hdrop, _⟩ := lyapunov_step_drop_and_partial_sum hf hf_conv hf_lsc hg hg_conv hg_lsc
        hL hkkt hθ.le hτ hσ hstep.le (Or.inl hθ) x₀ y₀
      have hdiff : Filter.Tendsto
          (fun k ↦ lyapunovEnergy f L τ σ θ xStar yStar x y k -
            lyapunovEnergy f L τ σ θ xStar yStar x y (k + 1)) Filter.atTop (nhds 0) := by
        simpa using hlV.sub ((Filter.tendsto_add_atTop_iff_nat 1).mpr hlV)
      refine squeeze_zero
        (fun k ↦ primalGapSeq_nonneg hf hf_conv hf_lsc hkkt (σ := σ) (θ := θ) hτ x₀ y₀ k)
        (fun k ↦ ?_) hdiff
      have hGk := dualGapSeq_nonneg hg hg_conv hg_lsc hkkt (τ := τ) (θ := θ) hσ x₀ y₀ k
      linarith [hdrop k]
    have hLdx_norm : Filter.Tendsto (fun k ↦ ‖L (x (k + 1)) - L (x k)‖) Filter.atTop (nhds 0) := by
      have := (L.continuous.continuousAt.tendsto.comp hdx_vec).norm
      simpa [map_sub] using this
    have htail : Filter.Tendsto
        (fun k ↦ θ * primalGapSeq f L xStar yStar x k +
          (θ / (2 * τ)) * ‖x (k + 1) - x k‖ ^ 2 -
          (σ * (4 * θ ^ 2 + 1) / 16) * ‖L (x (k + 1)) - L (x k)‖ ^ 2)
        Filter.atTop (nhds 0) := by
      simpa using ((hFk_lim.const_mul θ).add ((hdx_lim.pow 2).const_mul (θ / (2 * τ)))).sub
        ((hLdx_norm.pow 2).const_mul (σ * (4 * θ ^ 2 + 1) / 16))
    have hmid : Filter.Tendsto
        (fun k ↦ (1 / (2 * τ)) * ‖x (k + 1) - xStar‖ ^ 2 +
          (1 / (2 * σ)) * ‖y k - yStar + (σ * θ) • (L (x (k + 1)) - L (x k))‖ ^ 2)
        Filter.atTop (nhds lV) := by
      have hrew : ∀ k,
          (1 / (2 * τ)) * ‖x (k + 1) - xStar‖ ^ 2 +
            (1 / (2 * σ)) * ‖y k - yStar + (σ * θ) • (L (x (k + 1)) - L (x k))‖ ^ 2 =
          lyapunovEnergy f L τ σ θ xStar yStar x y k -
            (θ * primalGapSeq f L xStar yStar x k +
              (θ / (2 * τ)) * ‖x (k + 1) - x k‖ ^ 2 -
              (σ * (4 * θ ^ 2 + 1) / 16) * ‖L (x (k + 1)) - L (x k)‖ ^ 2) := by
        intro k; rw [lyapunovEnergy_def]; ring
      simp_rw [hrew]
      simpa using hlV.sub htail
    let d : ℕ → G := fun k ↦ (σ * θ) • (L (x (k + 1)) - L (x k)) - (y (k + 1) - y k)
    have hd_lim : Filter.Tendsto (fun k ↦ ‖d k‖) Filter.atTop (nhds 0) := by
      have hLdx : Filter.Tendsto (fun k ↦ L (x (k + 1)) - L (x k)) Filter.atTop (nhds 0) := by
        have := L.continuous.continuousAt.tendsto.comp hdx_vec
        simpa [Function.comp_def] using this
      have hd_vec : Filter.Tendsto d Filter.atTop (nhds 0) := by
        simpa [d] using (hLdx.const_smul (σ * θ)).sub hdy_vec
      exact tendsto_zero_iff_norm_tendsto_zero.mp hd_vec
    have hy_diff : Filter.Tendsto
        (fun k ↦ ‖y k - yStar + (σ * θ) • (L (x (k + 1)) - L (x k))‖ ^ 2 -
          ‖y (k + 1) - yStar‖ ^ 2) Filter.atTop (nhds 0) := by
      have hid : ∀ k,
          ‖y k - yStar + (σ * θ) • (L (x (k + 1)) - L (x k))‖ ^ 2 -
            ‖y (k + 1) - yStar‖ ^ 2 =
          2 * inner ℝ (y (k + 1) - yStar) (d k) + ‖d k‖ ^ 2 := by
        intro k
        have hvec : y k - yStar + (σ * θ) • (L (x (k + 1)) - L (x k)) =
            (y (k + 1) - yStar) + d k := by dsimp only [d]; abel
        rw [hvec, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
          ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
          real_inner_comm (d k) (y (k + 1) - yStar)]
        ring
      simp_rw [hid]
      have hcross : Filter.Tendsto (fun k ↦ inner ℝ (y (k + 1) - yStar) (d k))
          Filter.atTop (nhds 0) := by
        refine squeeze_zero_norm (a := fun k ↦ (By + ‖yStar‖) * ‖d k‖) (fun k ↦ ?_) ?_
        · rw [Real.norm_eq_abs]
          calc
            |inner ℝ (y (k + 1) - yStar) (d k)| ≤ ‖y (k + 1) - yStar‖ * ‖d k‖ :=
              abs_real_inner_le_norm _ _
            _ ≤ (‖y (k + 1)‖ + ‖yStar‖) * ‖d k‖ := by gcongr; exact norm_sub_le _ _
            _ ≤ (By + ‖yStar‖) * ‖d k‖ := by gcongr; exact hBy k
        · simpa using hd_lim.const_mul (By + ‖yStar‖)
      simpa using (hcross.const_mul 2).add (hd_lim.pow 2)
    refine ⟨lV, ?_⟩
    have hrew2 : ∀ k,
        (1 / (2 * τ)) * ‖x (k + 1) - xStar‖ ^ 2 +
          (1 / (2 * σ)) * ‖y (k + 1) - yStar‖ ^ 2 =
        ((1 / (2 * τ)) * ‖x (k + 1) - xStar‖ ^ 2 +
          (1 / (2 * σ)) * ‖y k - yStar + (σ * θ) • (L (x (k + 1)) - L (x k))‖ ^ 2) -
          (1 / (2 * σ)) *
            (‖y k - yStar + (σ * θ) • (L (x (k + 1)) - L (x k))‖ ^ 2 -
              ‖y (k + 1) - yStar‖ ^ 2) := by
      intro k; ring
    simp_rw [hrew2]
    simpa using hmid.sub (hy_diff.const_mul (1 / (2 * σ)))
  have huniq_cl : ∀ {φ ψ : ℕ → ℕ}, StrictMono φ → StrictMono ψ →
      ∀ {x₁ x₂ : H} {y₁ y₂ : G},
      Filter.Tendsto (fun n ↦ toWeakSpace ℝ H (x (φ n + 1))) Filter.atTop
        (nhds (toWeakSpace ℝ H x₁)) →
      Filter.Tendsto (fun n ↦ toWeakSpace ℝ G (y (φ n + 1))) Filter.atTop
        (nhds (toWeakSpace ℝ G y₁)) →
      Filter.Tendsto (fun n ↦ toWeakSpace ℝ H (x (ψ n + 1))) Filter.atTop
        (nhds (toWeakSpace ℝ H x₂)) →
      Filter.Tendsto (fun n ↦ toWeakSpace ℝ G (y (ψ n + 1))) Filter.atTop
        (nhds (toWeakSpace ℝ G y₂)) →
      x₁ = x₂ ∧ y₁ = y₂ := by
    intro φ ψ hφ hψ x₁ x₂ y₁ y₂ hx₁ hy₁ hx₂ hy₂
    have hkkt₁ := isKKTPoint_of_tendsto_subseq_toWeakSpace hf hf_conv hf_lsc hg hg_conv hg_lsc
      hτ hσ x₀ y₀ hdx_vec hdy_vec hφ hx₁ hy₁
    have hkkt₂ := isKKTPoint_of_tendsto_subseq_toWeakSpace hf hf_conv hf_lsc hg hg_conv hg_lsc
      hτ hσ x₀ y₀ hdx_vec hdy_vec hψ hx₂ hy₂
    obtain ⟨l₁, hl₁⟩ := hdist_conv hkkt₁
    obtain ⟨l₂, hl₂⟩ := hdist_conv hkkt₂
    have hdiff_lim : Filter.Tendsto
        (fun k ↦ ((1 / (2 * τ)) * ‖x (k + 1) - x₁‖ ^ 2 +
            (1 / (2 * σ)) * ‖y (k + 1) - y₁‖ ^ 2) -
          ((1 / (2 * τ)) * ‖x (k + 1) - x₂‖ ^ 2 +
            (1 / (2 * σ)) * ‖y (k + 1) - y₂‖ ^ 2))
        Filter.atTop (nhds (l₁ - l₂)) := hl₁.sub hl₂
    have hpol_x : ∀ w : H, ‖w - x₁‖ ^ 2 - ‖w - x₂‖ ^ 2 =
        ‖x₁‖ ^ 2 - ‖x₂‖ ^ 2 - 2 * inner ℝ (x₁ - x₂) w := by
      intro w
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        inner_sub_left, inner_sub_right, inner_sub_right,
        inner_sub_left, inner_sub_right, inner_sub_right,
        inner_sub_left, real_inner_comm w x₁, real_inner_comm w x₂]
      ring
    have hpol_y : ∀ w : G, ‖w - y₁‖ ^ 2 - ‖w - y₂‖ ^ 2 =
        ‖y₁‖ ^ 2 - ‖y₂‖ ^ 2 - 2 * inner ℝ (y₁ - y₂) w := by
      intro w
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        inner_sub_left, inner_sub_right, inner_sub_right,
        inner_sub_left, inner_sub_right, inner_sub_right,
        inner_sub_left, real_inner_comm w y₁, real_inner_comm w y₂]
      ring
    have hx_in₁ := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hx₁)
      (InnerProductSpace.toDual ℝ H (x₁ - x₂))
    have hy_in₁ := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hy₁)
      (InnerProductSpace.toDual ℝ G (y₁ - y₂))
    have hx_in₂ := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hx₂)
      (InnerProductSpace.toDual ℝ H (x₁ - x₂))
    have hy_in₂ := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hy₂)
      (InnerProductSpace.toDual ℝ G (y₁ - y₂))
    simp only [InnerProductSpace.toDual_apply_apply] at hx_in₁ hy_in₁ hx_in₂ hy_in₂
    have heq₁ : l₁ - l₂ =
        (1 / (2 * τ)) * (‖x₁‖ ^ 2 - ‖x₂‖ ^ 2 - 2 * inner ℝ (x₁ - x₂) x₁) +
          (1 / (2 * σ)) * (‖y₁‖ ^ 2 - ‖y₂‖ ^ 2 - 2 * inner ℝ (y₁ - y₂) y₁) := by
      refine tendsto_nhds_unique (hdiff_lim.comp hφ.tendsto_atTop) ?_
      have hlim :=
        (((tendsto_const_nhds (x := ‖x₁‖ ^ 2 - ‖x₂‖ ^ 2)).sub (hx_in₁.const_mul 2)).const_mul
          (1 / (2 * τ))).add
        (((tendsto_const_nhds (x := ‖y₁‖ ^ 2 - ‖y₂‖ ^ 2)).sub (hy_in₁.const_mul 2)).const_mul
          (1 / (2 * σ)))
      refine hlim.congr fun n ↦ ?_
      dsimp only [Function.comp_def]
      rw [← hpol_x, ← hpol_y]
      ring
    have heq₂ : l₁ - l₂ =
        (1 / (2 * τ)) * (‖x₁‖ ^ 2 - ‖x₂‖ ^ 2 - 2 * inner ℝ (x₁ - x₂) x₂) +
          (1 / (2 * σ)) * (‖y₁‖ ^ 2 - ‖y₂‖ ^ 2 - 2 * inner ℝ (y₁ - y₂) y₂) := by
      refine tendsto_nhds_unique (hdiff_lim.comp hψ.tendsto_atTop) ?_
      have hlim :=
        (((tendsto_const_nhds (x := ‖x₁‖ ^ 2 - ‖x₂‖ ^ 2)).sub (hx_in₂.const_mul 2)).const_mul
          (1 / (2 * τ))).add
        (((tendsto_const_nhds (x := ‖y₁‖ ^ 2 - ‖y₂‖ ^ 2)).sub (hy_in₂.const_mul 2)).const_mul
          (1 / (2 * σ)))
      refine hlim.congr fun n ↦ ?_
      dsimp only [Function.comp_def]
      rw [← hpol_x, ← hpol_y]
      ring
    have hsum0 :
        (1 / τ) * ‖x₁ - x₂‖ ^ 2 + (1 / σ) * ‖y₁ - y₂‖ ^ 2 = 0 := by
      have hid :
          ((1 / (2 * τ)) * (‖x₁‖ ^ 2 - ‖x₂‖ ^ 2 - 2 * inner ℝ (x₁ - x₂) x₂) +
              (1 / (2 * σ)) * (‖y₁‖ ^ 2 - ‖y₂‖ ^ 2 - 2 * inner ℝ (y₁ - y₂) y₂)) -
            ((1 / (2 * τ)) * (‖x₁‖ ^ 2 - ‖x₂‖ ^ 2 - 2 * inner ℝ (x₁ - x₂) x₁) +
              (1 / (2 * σ)) * (‖y₁‖ ^ 2 - ‖y₂‖ ^ 2 - 2 * inner ℝ (y₁ - y₂) y₁)) =
          (1 / τ) * ‖x₁ - x₂‖ ^ 2 + (1 / σ) * ‖y₁ - y₂‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq (x₁ - x₂), ← real_inner_self_eq_norm_sq (y₁ - y₂),
          inner_sub_right, inner_sub_right]
        field_simp [hτ.ne', hσ.ne']
        ring
      linarith
    have hx_eq : x₁ = x₂ := by
      have h0 : ‖x₁ - x₂‖ ^ 2 ≤ 0 := by
        nlinarith [sq_nonneg ‖y₁ - y₂‖, show 0 < 1 / τ by positivity,
          show 0 < 1 / σ by positivity]
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
        (le_antisymm h0 (sq_nonneg _))))
    have hy_eq : y₁ = y₂ := by
      have h0 : ‖y₁ - y₂‖ ^ 2 ≤ 0 := by
        nlinarith [sq_nonneg ‖x₁ - x₂‖, show 0 < 1 / τ by positivity,
          show 0 < 1 / σ by positivity]
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
        (le_antisymm h0 (sq_nonneg _))))
    exact ⟨hx_eq, hy_eq⟩
  obtain ⟨Cx, hCx⟩ := isBounded_iff_forall_norm_le.mp hx_bdd
  obtain ⟨Cy, hCy⟩ := isBounded_iff_forall_norm_le.mp hy_bdd
  have hx_norm : ∀ n : ℕ, ‖x n‖ ≤ Cx := fun n ↦ hCx (x n) (Set.mem_range_self n)
  have hy_norm : ∀ n : ℕ, ‖y n‖ ≤ Cy := fun n ↦ hCy (y n) (Set.mem_range_self n)
  obtain ⟨xBar, φ₁, hφ₁, hx_lim₁⟩ :=
    exists_tendsto_subseq_toWeakSpace_hilbert (fun k ↦ hx_norm (k + 1))
  obtain ⟨yBar, φ₂, hφ₂, hy_lim₂⟩ :=
    exists_tendsto_subseq_toWeakSpace_hilbert (fun k ↦ hy_norm (φ₁ k + 1))
  let φ₀ : ℕ → ℕ := fun n ↦ φ₁ (φ₂ n)
  have hφ₀ : StrictMono φ₀ := hφ₁.comp hφ₂
  have hx_lim₀ : Filter.Tendsto (fun n ↦ toWeakSpace ℝ H (x (φ₀ n + 1))) Filter.atTop
      (nhds (toWeakSpace ℝ H xBar)) := hx_lim₁.comp hφ₂.tendsto_atTop
  have hy_lim₀ : Filter.Tendsto (fun n ↦ toWeakSpace ℝ G (y (φ₀ n + 1))) Filter.atTop
      (nhds (toWeakSpace ℝ G yBar)) := hy_lim₂
  have hkkt_bar : IsKKTPoint f g L xBar yBar :=
    isKKTPoint_of_tendsto_subseq_toWeakSpace hf hf_conv hf_lsc hg hg_conv hg_lsc
      hτ hσ x₀ y₀ hdx_vec hdy_vec hφ₀ hx_lim₀ hy_lim₀
  have hx_succ_lim : Filter.Tendsto (fun k ↦ toWeakSpace ℝ H (x (k + 1))) Filter.atTop
      (nhds (toWeakSpace ℝ H xBar)) := by
    refine Filter.tendsto_of_subseq_tendsto fun ν hν ↦ ?_
    obtain ⟨σ₁, -, hνσ₁⟩ := Filter.strictMono_subseq_of_tendsto_atTop hν
    obtain ⟨x', τ₁, hτ₁, hx'⟩ :=
      exists_tendsto_subseq_toWeakSpace_hilbert (fun n ↦ hx_norm (ν (σ₁ n) + 1))
    obtain ⟨y', τ₂, hτ₂, hy'⟩ :=
      exists_tendsto_subseq_toWeakSpace_hilbert (fun n ↦ hy_norm (ν (σ₁ (τ₁ n)) + 1))
    let ψ : ℕ → ℕ := fun n ↦ ν (σ₁ (τ₁ (τ₂ n)))
    have hψ : StrictMono ψ := (hνσ₁.comp hτ₁).comp hτ₂
    have hx_eq := (huniq_cl hψ hφ₀ (hx'.comp hτ₂.tendsto_atTop) hy' hx_lim₀ hy_lim₀).1
    exact ⟨fun n ↦ σ₁ (τ₁ (τ₂ n)), hx_eq ▸ hx'.comp hτ₂.tendsto_atTop⟩
  have hy_succ_lim : Filter.Tendsto (fun k ↦ toWeakSpace ℝ G (y (k + 1))) Filter.atTop
      (nhds (toWeakSpace ℝ G yBar)) := by
    refine Filter.tendsto_of_subseq_tendsto fun ν hν ↦ ?_
    obtain ⟨σ₁, -, hνσ₁⟩ := Filter.strictMono_subseq_of_tendsto_atTop hν
    obtain ⟨y', τ₁, hτ₁, hy'⟩ :=
      exists_tendsto_subseq_toWeakSpace_hilbert (fun n ↦ hy_norm (ν (σ₁ n) + 1))
    obtain ⟨x', τ₂, hτ₂, hx'⟩ :=
      exists_tendsto_subseq_toWeakSpace_hilbert (fun n ↦ hx_norm (ν (σ₁ (τ₁ n)) + 1))
    let ψ : ℕ → ℕ := fun n ↦ ν (σ₁ (τ₁ (τ₂ n)))
    have hψ : StrictMono ψ := (hνσ₁.comp hτ₁).comp hτ₂
    have hy_eq := (huniq_cl hψ hφ₀ hx' (hy'.comp hτ₂.tendsto_atTop) hx_lim₀ hy_lim₀).2
    exact ⟨fun n ↦ σ₁ (τ₁ (τ₂ n)), hy_eq ▸ hy'.comp hτ₂.tendsto_atTop⟩
  exact ⟨xBar, yBar, hkkt_bar,
    (Filter.tendsto_add_atTop_iff_nat 1).mp hx_succ_lim,
    (Filter.tendsto_add_atTop_iff_nat 1).mp hy_succ_lim⟩

end MainTheorems

section NonVacuityWitness

/-- Non-vacuity instantiation witness: on `H = G = ℝ` with `f(x) = (1/2)x²`, `g(y) = (1/2)y²`,
`L = id`, and `θ = τ = σ = 1`, all standing problem hypotheses (`IsChambollePockProblem`),
strict step-size bounds, `IsKKTPoint f g L 0 0`, and weak sequence convergence hold jointly. -/
theorem exists_chambollePock_nondegenerate_convergence :
    let f : ℝ → EReal := fun x ↦ (((1 / 2 : ℝ) * x ^ 2 : ℝ) : EReal)
    let g : ℝ → EReal := fun y ↦ (((1 / 2 : ℝ) * y ^ 2 : ℝ) : EReal)
    let L : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
    let θ : ℝ := 1
    let τ : ℝ := 1
    let σ : ℝ := 1
    IsChambollePockProblem f g L ∧
      IsKKTPoint f g L 0 0 ∧
      1 / 2 < θ ∧ 0 < τ ∧ 0 < σ ∧
      0 < τ * σ * ‖L‖ ^ 2 ∧
      τ * σ * ‖L‖ ^ 2 < 4 / (1 + 2 * θ) ∧
      ∀ x₀ y₀ : ℝ,
        let x := fun n ↦ (chambollePockIter f g L τ σ θ x₀ y₀ n).1
        let y := fun n ↦ (chambollePockIter f g L τ σ θ x₀ y₀ n).2
        ∃ xBar : ℝ, ∃ yBar : ℝ, IsKKTPoint f g L xBar yBar ∧
          Filter.Tendsto (fun k ↦ toWeakSpace ℝ ℝ (x k)) Filter.atTop
            (nhds (toWeakSpace ℝ ℝ xBar)) ∧
          Filter.Tendsto (fun k ↦ toWeakSpace ℝ ℝ (y k)) Filter.atTop
            (nhds (toWeakSpace ℝ ℝ yBar)) := by
  dsimp only
  let q : ℝ → EReal := fun x ↦ (((1 / 2 : ℝ) * x ^ 2 : ℝ) : EReal)
  have hq_eq : q = fun x : ℝ ↦ ((‖x‖ ^ 2 / 2 : ℝ) : EReal) := by
    funext x
    rw [Real.norm_eq_abs, sq_abs]
    dsimp only [q]
    congr 1
    ring
  have hq_prop : TauCeti.IsProper q := hq_eq ▸ TauCeti.isProper_half_norm_sq
  have hq_conv : Convex ℝ {p : ℝ × ℝ | q p.1 ≤ p.2} :=
    hq_eq ▸ TauCeti.convex_epigraph_half_norm_sq
  have hq_lsc : LowerSemicontinuous q := hq_eq ▸ TauCeti.lowerSemicontinuous_half_norm_sq
  have h0_sub_q : (0 : ℝ) ∈ TauCeti.subdifferential (innerₗ ℝ) q 0 := by
    rw [TauCeti.zero_mem_subdifferential_iff_forall_le (innerₗ ℝ) hq_prop 0]
    intro z
    change (((1 / 2 : ℝ) * 0 ^ 2 : ℝ) : EReal) ≤ (((1 / 2 : ℝ) * z ^ 2 : ℝ) : EReal)
    rw [EReal.coe_le_coe_iff]
    nlinarith [sq_nonneg z]
  have h0_sub_qstar :
      (0 : ℝ) ∈ TauCeti.subdifferential (innerₗ ℝ) (TauCeti.fenchelConjugate (innerₗ ℝ) q) 0 := by
    have hqstar_prop := TauCeti.isProper_fenchelConjugate_innerₗ hq_prop hq_conv hq_lsc
    have h0_eq : TauCeti.fenchelConjugate (innerₗ ℝ) q 0 = 0 := by
      have hadd := (TauCeti.mem_subdifferential_iff_add_fenchelConjugate_eq (innerₗ ℝ)).mp h0_sub_q
      have hq0 : q 0 = 0 := by simp [q]
      simpa [hq0] using hadd
    rw [TauCeti.zero_mem_subdifferential_iff_forall_le (innerₗ ℝ) hqstar_prop 0]
    intro u
    rw [h0_eq]
    have hle := TauCeti.sub_le_fenchelConjugate (innerₗ ℝ) q 0 u
    simpa [q] using hle
  have hkkt0 : IsKKTPoint q q (ContinuousLinearMap.id ℝ ℝ) 0 0 := by
    refine ⟨?_, ?_⟩
    · simpa using h0_sub_q
    · simpa using h0_sub_qstar
  have hL_ne : (ContinuousLinearMap.id ℝ ℝ) ≠ 0 := by
    intro h
    have := DFunLike.congr_fun h 1
    simp at this
  have hprob : IsChambollePockProblem q q (ContinuousLinearMap.id ℝ ℝ) :=
    ⟨hq_prop, hq_conv, hq_lsc, hq_prop, hq_conv, hq_lsc, hL_ne, 0, 0, hkkt0⟩
  have hnormL : ‖ContinuousLinearMap.id ℝ ℝ‖ = 1 := ContinuousLinearMap.norm_id
  refine ⟨hprob, hkkt0, by norm_num, by norm_num, by norm_num, ?_, ?_, fun x₀ y₀ ↦ ?_⟩
  · rw [hnormL]; norm_num
  · rw [hnormL]; norm_num
  · exact chambollePockIter_tendsto_toWeakSpace hprob (by norm_num) (by norm_num) (by norm_num)
      (by rw [hnormL]; norm_num) x₀ y₀

end NonVacuityWitness

end

end Papers.arxiv_2309_03998
