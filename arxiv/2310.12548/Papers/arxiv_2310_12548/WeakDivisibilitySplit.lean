module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George A. Elliott, Qingzhai Fan, Xiaochun
   Fang, "Non unital generalized tracially approximated C*-algebras", arXiv:2310.12548,
   https://arxiv.org/abs/2310.12548. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorAlgebraClassification.CuntzComparison.CutDown
public import Papers.arxiv_2310_12548.CuntzCalculus
public import Papers.arxiv_2310_12548.Defs
public import Papers.arxiv_2310_12548.MatrixStabilization
public import Papers.arxiv_2310_12548.SimpleCuntzStructure
public import Papers.arxiv_2310_12548.WeakDivisibilityHelpers

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Data.Finset.Insert

/-!
# Two-Stage $\mathrm{gTA}\Omega$ Splitting Lemmas for Theorem 3.4

Provides the two-stage $\mathrm{gTA}\Omega$ approximate orthogonal decomposition lemmas used in the
proof of **Theorem 3.4** from Section 3 of George A. Elliott, Qingzhai Fan,
and Xiaochun Fang, *Non unital generalized tracially approximated $C^*$-algebras*
(`arXiv:2310.12548`):

- `exists_gta_first_split`: splits $a_0 \in \mathrm{M}_n(A)_+$ into $a'_+ \in B_+$ and
  $a'' \approx q^2$ via $A \in \mathrm{gTA}\Omega$.
- `exists_gta_second_split`: splits $a''$ further into $a'''_+ \in D_+$ and $r_F \succsim c_F$ via
  $\mathrm{M}_{N n}(A) \in \mathrm{gTA}\Omega$.

## Source correspondence

- `main.tex` (`arXiv:2310.12548`):
  - Proof of `\label{thm:3.4}`, steps `(1)`–`(7)` and `(1)'`–`(9)'`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open WithCStarModule
open scoped CStarAlgebra ComplexOrder Matrix NNReal

namespace Papers.arxiv_2310_12548

universe u

section GTASplitting

private def sqrtNonnegFun (t : ℝ) : ℝ := Real.sqrt (max t 0)
private def oneSubSqrtFun (t : ℝ) : ℝ := Real.sqrt (max (1 - t) 0)
private def oneSubFourthFun (t : ℝ) : ℝ := Real.sqrt (Real.sqrt (max (1 - t) 0))
private def oneSubSqrtSubOneFun (t : ℝ) : ℝ := Real.sqrt (max (1 - t) 0) - 1
private def oneSubFourthSubOneFun (t : ℝ) : ℝ := Real.sqrt (Real.sqrt (max (1 - t) 0)) - 1

private lemma continuous_sqrtNonnegFun : Continuous sqrtNonnegFun :=
  Real.continuous_sqrt.comp (continuous_id.max continuous_const)

private lemma continuous_oneSubSqrtFun : Continuous oneSubSqrtFun :=
  Real.continuous_sqrt.comp ((continuous_const.sub continuous_id).max continuous_const)

private lemma continuous_oneSubFourthFun : Continuous oneSubFourthFun :=
  Real.continuous_sqrt.comp continuous_oneSubSqrtFun

private lemma continuous_oneSubSqrtSubOneFun : Continuous oneSubSqrtSubOneFun :=
  continuous_oneSubSqrtFun.sub continuous_const

private lemma continuous_oneSubFourthSubOneFun : Continuous oneSubFourthSubOneFun :=
  continuous_oneSubFourthFun.sub continuous_const

private lemma sqrtNonnegFun_zero : sqrtNonnegFun 0 = 0 := by simp [sqrtNonnegFun]
private lemma oneSubSqrtSubOneFun_zero : oneSubSqrtSubOneFun 0 = 0 := by simp [oneSubSqrtSubOneFun]
private lemma oneSubFourthSubOneFun_zero : oneSubFourthSubOneFun 0 = 0 := by
  simp [oneSubFourthSubOneFun]

private lemma cfc_sqrtNonnegFun_le_one {E : Type*} [NonUnitalCStarAlgebra E] [PartialOrder E]
    [StarOrderedRing E] {g : E} (hg_nn : 0 ≤ g) (hg_norm : ‖g‖ ≤ 1) :
    ‖cfc sqrtNonnegFun (g : Unitization ℂ E)‖ ≤ 1 := by
  rw [← Unitization.real_cfcₙ_eq_cfc_inr g sqrtNonnegFun sqrtNonnegFun_zero, Unitization.norm_inr]
  refine norm_cfcₙ_le fun t ht ↦ ?_
  have ht0 : 0 ≤ t := quasispectrum_nonneg_of_nonneg g hg_nn t ht
  have htn :=
    NonUnitalIsometricContinuousFunctionalCalculus.norm_quasispectrum_le g ht hg_nn.isSelfAdjoint
  rw [Real.norm_eq_abs, abs_of_nonneg ht0] at htn
  dsimp [sqrtNonnegFun]
  rw [max_eq_left ht0, abs_of_nonneg (Real.sqrt_nonneg t)]
  exact Real.sqrt_le_one.mpr (htn.trans hg_norm)

private lemma cfc_oneSubSqrtFun_le_one {U : Type*} [CStarAlgebra U] [PartialOrder U]
    [StarOrderedRing U] {g : U} (hg_nn : 0 ≤ g) :
    ‖cfc oneSubSqrtFun g‖ ≤ 1 := by
  refine norm_cfc_le zero_le_one fun t ht ↦ ?_
  have ht0 : 0 ≤ t := spectrum_nonneg_of_nonneg hg_nn ht
  dsimp [oneSubSqrtFun]
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_one.mpr (max_le (by linarith) zero_le_one)

private lemma cfc_oneSubFourthFun_le_one {U : Type*} [CStarAlgebra U] [PartialOrder U]
    [StarOrderedRing U] {g : U} (hg_nn : 0 ≤ g) :
    ‖cfc oneSubFourthFun g‖ ≤ 1 := by
  refine norm_cfc_le zero_le_one fun t ht ↦ ?_
  have ht0 : 0 ≤ t := spectrum_nonneg_of_nonneg hg_nn ht
  dsimp [oneSubFourthFun]
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_one.mpr (Real.sqrt_le_one.mpr (max_le (by linarith) zero_le_one))

/-- First $\mathrm{gTA}\Omega$ splitting step for Theorem 3.4: decomposes $a_0 \in E_+$ up to
$\varepsilon_0$ as $a'_+ + a''$ with $a'_+ \in B_+$, $B \in \Omega$, and $a'' \approx q^2$. -/
lemma exists_gta_first_split {E : Type u} [NonUnitalCStarAlgebra E] [PartialOrder E]
    [StarOrderedRing E] (Ω : NonUnitalCStarClass.{u}) (hE : InGTA Ω E)
    {a₀ : E} (ha₀ : 0 ≤ a₀) (ha₀_ne : a₀ ≠ 0) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ (B : NonUnitalStarSubalgebra ℂ E) (_ : IsClosed (B : Set E))
      (a'_pos a'' q : E),
      Ω B ∧ a'_pos ∈ B ∧ 0 ≤ a'_pos ∧ 0 ≤ a'' ∧ IsSelfAdjoint q ∧
      ‖a'' - q * q‖ < ε₀ / 3 ∧
      ‖a₀ - (a'_pos + a'')‖ < ε₀ ∧
      CStarAlgebra.CuntzSubequiv (CStarAlgebra.cutDown ε₀ a'_pos) a₀ ∧
      ‖a₀‖ - ε₀ ≤ ‖a'_pos‖ := by
  classical
  let M : ℝ := ‖a₀‖ + 1
  have hM : 0 < M := by positivity
  let s₀ : E := CFC.sqrt a₀
  have hs₀_nn : 0 ≤ s₀ := CFC.sqrt_nonneg a₀
  have hs₀_sq : s₀ * s₀ = a₀ := (CFC.sqrt_eq_iff a₀ s₀ ha₀ hs₀_nn).mp rfl
  have hs₀_norm : ‖s₀‖ ≤ M := by
    have hsq : ‖s₀‖ ^ 2 = ‖a₀‖ := by
      rw [sq, ← CStarRing.norm_star_mul_self, hs₀_nn.isSelfAdjoint.star_eq, hs₀_sq]
    dsimp [M]; nlinarith [norm_nonneg s₀, norm_nonneg a₀]
  obtain ⟨δ_sq, hδ_sq, hcomm_sq⟩ :=
    exists_delta_norm_cfcₙ_comm_lt (M := M) hM continuous_sqrtNonnegFun.continuousOn
      sqrtNonnegFun_zero (ε := ε₀ / 12) (by positivity)
  obtain ⟨δ_1s, hδ_1s, hcomm_1s⟩ :=
    exists_delta_norm_cfc_comm_lt (M := M) hM continuous_oneSubSqrtFun.continuousOn
      (ε := ε₀ / 12) (by positivity)
  obtain ⟨δ_1f, hδ_1f, hcomm_1f⟩ :=
    exists_delta_norm_cfc_comm_lt (M := M) hM continuous_oneSubFourthFun.continuousOn
      (ε := ε₀ / (6 * M)) (by positivity)
  let δ₁ : ℝ := min (ε₀ / 12) (min δ_sq (min δ_1s δ_1f))
  have hδ₁ : 0 < δ₁ := by positivity
  obtain ⟨B, hB_closed, g, hB_Ω, hgB, hg_nn, hg_norm, hcomm_g, hmem_g, _, hnorm_gag⟩ :=
    hE.2 δ₁ hδ₁ ({a₀, s₀} : Finset E) a₀ a₀ ha₀ ha₀_ne ha₀
  have ha₀_mem : a₀ ∈ ({a₀, s₀} : Finset E) := by simp
  have hs₀_mem : s₀ ∈ ({a₀, s₀} : Finset E) := by simp
  obtain ⟨w, hwB, hgw⟩ := (hmem_g a₀ ha₀_mem).1
  let e₁ : E := cfcₙ sqrtNonnegFun g
  have he₁_sa : IsSelfAdjoint e₁ := IsSelfAdjoint.cfcₙ
  have he₁_sq : e₁ * e₁ = g := by
    dsimp [e₁]
    rw [← cfcₙ_mul sqrtNonnegFun sqrtNonnegFun g continuous_sqrtNonnegFun.continuousOn
      sqrtNonnegFun_zero continuous_sqrtNonnegFun.continuousOn sqrtNonnegFun_zero]
    have hcongr :
        cfcₙ (fun t ↦ sqrtNonnegFun t * sqrtNonnegFun t) g = cfcₙ (fun t : ℝ ↦ t) g := by
      refine cfcₙ_congr fun t ht ↦ ?_
      have ht0 : 0 ≤ t := quasispectrum_nonneg_of_nonneg g hg_nn t ht
      dsimp [sqrtNonnegFun]; rw [max_eq_left ht0, Real.mul_self_sqrt ht0]
    rw [hcongr, cfcₙ_id' ℝ g hg_nn.isSelfAdjoint]
  have he₁_norm : ‖e₁‖ ≤ 1 := by
    rw [← Unitization.norm_inr (𝕜 := ℂ), Unitization.real_cfcₙ_eq_cfc_inr g sqrtNonnegFun
      sqrtNonnegFun_zero]
    exact cfc_sqrtNonnegFun_le_one hg_nn hg_norm
  let x : E := e₁ * a₀ * e₁
  have hx_nn : 0 ≤ x := by
    have h1 : x = star (s₀ * e₁) * (s₀ * e₁) := by
      rw [star_mul, he₁_sa.star_eq, hs₀_nn.isSelfAdjoint.star_eq]
      calc e₁ * a₀ * e₁ = e₁ * (s₀ * s₀) * e₁ := by rw [hs₀_sq]
        _ = (e₁ * s₀) * (s₀ * e₁) := by simp only [mul_assoc]
    rw [h1]; exact star_mul_self_nonneg _
  have hgx_norm : ‖g * a₀ - x‖ < ε₀ / 12 := by
    have hc : ‖e₁ * a₀ - a₀ * e₁‖ < ε₀ / 12 := by
      have ha₀g : ‖g * a₀ - a₀ * g‖ < δ_sq := by
        rw [norm_sub_rev]
        exact lt_of_lt_of_le (hcomm_g a₀ ha₀_mem)
          ((min_le_right _ _).trans (min_le_left _ _))
      exact hcomm_sq hg_nn.isSelfAdjoint
        (hg_norm.trans (by dsimp [M]; linarith [norm_nonneg a₀]))
        (by dsimp [M]; linarith [norm_nonneg a₀]) ha₀g
    have hsplit : g * a₀ - x = e₁ * (e₁ * a₀ - a₀ * e₁) := by
      dsimp [x]; nth_rw 1 [← he₁_sq]; noncomm_ring
    rw [hsplit]
    calc ‖e₁ * (e₁ * a₀ - a₀ * e₁)‖ ≤ ‖e₁‖ * ‖e₁ * a₀ - a₀ * e₁‖ := norm_mul_le _ _
      _ < 1 * (ε₀ / 12) := by nlinarith [norm_nonneg e₁, norm_nonneg (e₁ * a₀ - a₀ * e₁)]
      _ = ε₀ / 12 := one_mul _
  have hxw_norm : ‖x - w‖ < ε₀ / 6 := by
    calc ‖x - w‖ ≤ ‖x - g * a₀‖ + ‖g * a₀ - w‖ := norm_sub_le_norm_sub_add_norm_sub x (g * a₀) w
      _ < ε₀ / 12 + ε₀ / 12 := by
          rw [norm_sub_rev x (g * a₀)]
          exact add_lt_add hgx_norm (lt_of_lt_of_le hgw (min_le_left _ _))
      _ = ε₀ / 6 := by ring
  obtain ⟨a'_pos, ha'_pos_mem, ha'_pos_nn, hxa'_pos⟩ :=
    exists_positive_approx_of_near_positive B hx_nn hwB (by positivity) hxw_norm
  let h_sub : E := cfcₙ oneSubSqrtSubOneFun g
  let q_sub : E := cfcₙ oneSubFourthSubOneFun g
  let a'' : E := a₀ + h_sub * a₀ + a₀ * h_sub + h_sub * a₀ * h_sub
  let q : E := s₀ + q_sub * s₀ + s₀ * q_sub + q_sub * s₀ * q_sub
  let e₂_U : Unitization ℂ E := cfc oneSubSqrtFun (g : Unitization ℂ E)
  let e₄_U : Unitization ℂ E := cfc oneSubFourthFun (g : Unitization ℂ E)
  have he₂_U_sa : IsSelfAdjoint e₂_U := IsSelfAdjoint.cfc
  have he₄_U_sa : IsSelfAdjoint e₄_U := IsSelfAdjoint.cfc
  have he₂_U_eq : e₂_U = (1 : Unitization ℂ E) + (h_sub : Unitization ℂ E) := by
    dsimp [e₂_U, h_sub]
    rw [Unitization.real_cfcₙ_eq_cfc_inr g oneSubSqrtSubOneFun oneSubSqrtSubOneFun_zero]
    have hfun : oneSubSqrtSubOneFun = fun t : ℝ ↦ oneSubSqrtFun t - (1 : ℝ → ℝ) t := rfl
    rw [hfun, cfc_sub oneSubSqrtFun (1 : ℝ → ℝ) (g : Unitization ℂ E)
      continuous_oneSubSqrtFun.continuousOn continuousOn_const,
      cfc_one (ha := hg_nn.isSelfAdjoint.inr ℂ) ℝ (g : Unitization ℂ E)]
    abel
  have he₄_U_eq : e₄_U = (1 : Unitization ℂ E) + (q_sub : Unitization ℂ E) := by
    dsimp [e₄_U, q_sub]
    rw [Unitization.real_cfcₙ_eq_cfc_inr g oneSubFourthSubOneFun oneSubFourthSubOneFun_zero]
    have hfun : oneSubFourthSubOneFun = fun t : ℝ ↦ oneSubFourthFun t - (1 : ℝ → ℝ) t := rfl
    rw [hfun, cfc_sub oneSubFourthFun (1 : ℝ → ℝ) (g : Unitization ℂ E)
      continuous_oneSubFourthFun.continuousOn continuousOn_const,
      cfc_one (ha := hg_nn.isSelfAdjoint.inr ℂ) ℝ (g : Unitization ℂ E)]
    abel
  have ha''_U : (a'' : Unitization ℂ E) = e₂_U * (a₀ : Unitization ℂ E) * e₂_U := by
    dsimp [a'']; rw [he₂_U_eq]
    simp only [Unitization.inr_add, Unitization.inr_mul, one_mul, mul_one, add_mul, mul_add]
    abel
  have hq_U : (q : Unitization ℂ E) = e₄_U * (s₀ : Unitization ℂ E) * e₄_U := by
    dsimp [q]; rw [he₄_U_eq]
    simp only [Unitization.inr_add, Unitization.inr_mul, one_mul, mul_one, add_mul, mul_add]
    abel
  have ha''_nn : 0 ≤ a'' := by
    rw [← Unitization.inr_le_inr_iff, Unitization.inr_zero, ha''_U]
    exact he₂_U_sa.conjugate_nonneg (Unitization.inr_nonneg a₀ ha₀)
  have hq_sa : IsSelfAdjoint q := by
    apply Unitization.inr_injective (R := ℂ) (A := E)
    rw [Unitization.inr_star, hq_U, star_mul, star_mul, he₄_U_sa.star_eq,
      (hs₀_nn.isSelfAdjoint.inr ℂ).star_eq, mul_assoc]
  have he₂_sq : e₂_U * e₂_U = (1 : Unitization ℂ E) - (g : Unitization ℂ E) := by
    dsimp [e₂_U]
    rw [← cfc_mul oneSubSqrtFun oneSubSqrtFun (g : Unitization ℂ E)
      continuous_oneSubSqrtFun.continuousOn continuous_oneSubSqrtFun.continuousOn]
    have hcongr : cfc (fun t ↦ oneSubSqrtFun t * oneSubSqrtFun t) (g : Unitization ℂ E) =
        cfc (fun t : ℝ ↦ (1 : ℝ → ℝ) t - t) (g : Unitization ℂ E) := by
      refine cfc_congr fun t ht ↦ ?_
      have ht0 : 0 ≤ t := spectrum_nonneg_of_nonneg (Unitization.inr_nonneg g hg_nn) ht
      have htn := spectrum.norm_le_norm_of_mem ht
      rw [Unitization.norm_inr, Real.norm_eq_abs, abs_of_nonneg ht0] at htn
      dsimp [oneSubSqrtFun]
      rw [max_eq_left (by linarith), Real.mul_self_sqrt (by linarith)]
    rw [hcongr, cfc_sub (1 : ℝ → ℝ) (fun t : ℝ ↦ t) (g : Unitization ℂ E)
      continuousOn_const continuousOn_id,
      cfc_one (ha := hg_nn.isSelfAdjoint.inr ℂ) ℝ (g : Unitization ℂ E),
      cfc_id' ℝ (g : Unitization ℂ E) (hg_nn.isSelfAdjoint.inr ℂ)]
  have he₄_sq : e₄_U * e₄_U = e₂_U := by
    dsimp [e₄_U, e₂_U]
    rw [← cfc_mul oneSubFourthFun oneSubFourthFun (g : Unitization ℂ E)
      continuous_oneSubFourthFun.continuousOn continuous_oneSubFourthFun.continuousOn]
    refine cfc_congr fun t _ ↦ ?_
    dsimp [oneSubFourthFun, oneSubSqrtFun]
    exact Real.mul_self_sqrt (Real.sqrt_nonneg _)
  have ha''_qq : ‖a'' - q * q‖ < ε₀ / 3 := by
    rw [← Unitization.norm_inr (𝕜 := ℂ), Unitization.inr_sub, Unitization.inr_mul,
      ha''_U, hq_U]
    have hcomm_e₄ : ‖e₄_U * (s₀ : Unitization ℂ E) - (s₀ : Unitization ℂ E) * e₄_U‖ <
        ε₀ / (6 * M) := by
      have hs₀g : ‖(g : Unitization ℂ E) * (s₀ : Unitization ℂ E) -
          (s₀ : Unitization ℂ E) * (g : Unitization ℂ E)‖ < δ_1f := by
        rw [← Unitization.inr_mul, ← Unitization.inr_mul, ← Unitization.inr_sub,
          Unitization.norm_inr, norm_sub_rev]
        exact lt_of_lt_of_le (hcomm_g s₀ hs₀_mem)
          ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
      exact hcomm_1f (hg_nn.isSelfAdjoint.inr ℂ)
        (by
          rw [Unitization.norm_inr]
          exact hg_norm.trans (by dsimp [M]; linarith [norm_nonneg a₀]))
        (by rw [Unitization.norm_inr]; exact hs₀_norm) hs₀g
    have hsplit : e₂_U * (a₀ : Unitization ℂ E) * e₂_U -
        (e₄_U * (s₀ : Unitization ℂ E) * e₄_U) * (e₄_U * (s₀ : Unitization ℂ E) * e₄_U) =
        e₄_U * (e₄_U * (s₀ : Unitization ℂ E) - (s₀ : Unitization ℂ E) * e₄_U) *
          ((s₀ : Unitization ℂ E) * (e₄_U * e₄_U)) +
        (e₄_U * (s₀ : Unitization ℂ E) * e₄_U) *
          ((s₀ : Unitization ℂ E) * e₄_U - e₄_U * (s₀ : Unitization ℂ E)) * e₄_U := by
      have ha₀_U : (a₀ : Unitization ℂ E) = (s₀ : Unitization ℂ E) * (s₀ : Unitization ℂ E) := by
        rw [← Unitization.inr_mul, hs₀_sq]
      rw [ha₀_U, ← he₄_sq]; noncomm_ring
    have he₄_norm : ‖e₄_U‖ ≤ 1 := cfc_oneSubFourthFun_le_one (Unitization.inr_nonneg g hg_nn)
    have hs₀_U_norm : ‖(s₀ : Unitization ℂ E)‖ ≤ M := by rwa [Unitization.norm_inr]
    have hse₄₂_norm : ‖(s₀ : Unitization ℂ E) * (e₄_U * e₄_U)‖ ≤ M := by
      calc ‖(s₀ : Unitization ℂ E) * (e₄_U * e₄_U)‖
          ≤ ‖(s₀ : Unitization ℂ E)‖ * ‖e₄_U * e₄_U‖ := norm_mul_le _ _
        _ ≤ ‖(s₀ : Unitization ℂ E)‖ * (‖e₄_U‖ * ‖e₄_U‖) := by gcongr; exact norm_mul_le _ _
        _ ≤ M * (1 * 1) := by gcongr
        _ = M := by ring
    have he₄se₄_norm : ‖e₄_U * (s₀ : Unitization ℂ E) * e₄_U‖ ≤ M := by
      calc ‖e₄_U * (s₀ : Unitization ℂ E) * e₄_U‖
          ≤ ‖e₄_U‖ * ‖(s₀ : Unitization ℂ E)‖ * ‖e₄_U‖ := norm_mul₃_le
        _ ≤ 1 * M * 1 := by gcongr
        _ = M := by ring
    rw [hsplit]
    calc ‖e₄_U * (e₄_U * (s₀ : Unitization ℂ E) - (s₀ : Unitization ℂ E) * e₄_U) *
            ((s₀ : Unitization ℂ E) * (e₄_U * e₄_U)) +
          (e₄_U * (s₀ : Unitization ℂ E) * e₄_U) *
            ((s₀ : Unitization ℂ E) * e₄_U - e₄_U * (s₀ : Unitization ℂ E)) * e₄_U‖
        ≤ ‖e₄_U * (e₄_U * (s₀ : Unitization ℂ E) - (s₀ : Unitization ℂ E) * e₄_U) *
            ((s₀ : Unitization ℂ E) * (e₄_U * e₄_U))‖ +
          ‖(e₄_U * (s₀ : Unitization ℂ E) * e₄_U) *
            ((s₀ : Unitization ℂ E) * e₄_U - e₄_U * (s₀ : Unitization ℂ E)) * e₄_U‖ :=
          norm_add_le _ _
      _ ≤ ‖e₄_U‖ * ‖e₄_U * (s₀ : Unitization ℂ E) - (s₀ : Unitization ℂ E) * e₄_U‖ *
            ‖(s₀ : Unitization ℂ E) * (e₄_U * e₄_U)‖ +
          ‖e₄_U * (s₀ : Unitization ℂ E) * e₄_U‖ *
            ‖(s₀ : Unitization ℂ E) * e₄_U - e₄_U * (s₀ : Unitization ℂ E)‖ * ‖e₄_U‖ :=
          add_le_add norm_mul₃_le norm_mul₃_le
      _ ≤ 1 * ‖e₄_U * (s₀ : Unitization ℂ E) - (s₀ : Unitization ℂ E) * e₄_U‖ * M +
          M * ‖e₄_U * (s₀ : Unitization ℂ E) - (s₀ : Unitization ℂ E) * e₄_U‖ * 1 := by
          rw [norm_sub_rev ((s₀ : Unitization ℂ E) * e₄_U) (e₄_U * (s₀ : Unitization ℂ E))]
          gcongr
      _ < 1 * (ε₀ / (6 * M)) * M + M * (ε₀ / (6 * M)) * 1 := by
          gcongr
      _ = ε₀ / 3 := by field_simp; ring
  have ha₀_split : ‖a₀ - (a'_pos + a'')‖ < ε₀ := by
    have h1 : ‖a₀ - (x + a'')‖ < ε₀ / 6 := by
      rw [← Unitization.norm_inr (𝕜 := ℂ), Unitization.inr_sub, Unitization.inr_add, ha''_U]
      have hcomm_e₂ : ‖e₂_U * (a₀ : Unitization ℂ E) - (a₀ : Unitization ℂ E) * e₂_U‖ <
          ε₀ / 12 := by
        have ha₀g : ‖(g : Unitization ℂ E) * (a₀ : Unitization ℂ E) -
            (a₀ : Unitization ℂ E) * (g : Unitization ℂ E)‖ < δ_1s := by
          rw [← Unitization.inr_mul, ← Unitization.inr_mul, ← Unitization.inr_sub,
            Unitization.norm_inr, norm_sub_rev]
          exact lt_of_lt_of_le (hcomm_g a₀ ha₀_mem)
            ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
        exact hcomm_1s (hg_nn.isSelfAdjoint.inr ℂ)
          (by
            rw [Unitization.norm_inr]
            exact hg_norm.trans (by dsimp [M]; linarith [norm_nonneg a₀]))
          (by rw [Unitization.norm_inr]; linarith [norm_nonneg a₀]) ha₀g
      have hx_U : (x : Unitization ℂ E) =
          (e₁ : Unitization ℂ E) * (a₀ : Unitization ℂ E) * (e₁ : Unitization ℂ E) := by
        dsimp [x]; simp only [Unitization.inr_mul]
      have hdecomp : (a₀ : Unitization ℂ E) - ((x : Unitization ℂ E) +
          e₂_U * (a₀ : Unitization ℂ E) * e₂_U) =
          (e₁ : Unitization ℂ E) *
            ((e₁ : Unitization ℂ E) * (a₀ : Unitization ℂ E) -
              (a₀ : Unitization ℂ E) * (e₁ : Unitization ℂ E)) +
          e₂_U * (e₂_U * (a₀ : Unitization ℂ E) - (a₀ : Unitization ℂ E) * e₂_U) := by
        have hg_split : (a₀ : Unitization ℂ E) =
            (g : Unitization ℂ E) * (a₀ : Unitization ℂ E) +
            ((1 : Unitization ℂ E) - (g : Unitization ℂ E)) * (a₀ : Unitization ℂ E) := by
          noncomm_ring
        have he₁_U_sq :
            (e₁ : Unitization ℂ E) * (e₁ : Unitization ℂ E) = (g : Unitization ℂ E) := by
          rw [← Unitization.inr_mul, he₁_sq]
        rw [hx_U]
        nth_rw 1 [hg_split]
        rw [← he₂_sq, ← he₁_U_sq]
        noncomm_ring
      have he₂_norm : ‖e₂_U‖ ≤ 1 := cfc_oneSubSqrtFun_le_one (Unitization.inr_nonneg g hg_nn)
      have he₁_U_norm : ‖(e₁ : Unitization ℂ E)‖ ≤ 1 := by rwa [Unitization.norm_inr]
      have hcomm_e₁ : ‖(e₁ : Unitization ℂ E) * (a₀ : Unitization ℂ E) -
          (a₀ : Unitization ℂ E) * (e₁ : Unitization ℂ E)‖ < ε₀ / 12 := by
        rw [← Unitization.inr_mul, ← Unitization.inr_mul, ← Unitization.inr_sub,
          Unitization.norm_inr]
        have ha₀g : ‖g * a₀ - a₀ * g‖ < δ_sq := by
          rw [norm_sub_rev]
          exact lt_of_lt_of_le (hcomm_g a₀ ha₀_mem)
            ((min_le_right _ _).trans (min_le_left _ _))
        exact hcomm_sq hg_nn.isSelfAdjoint
          (hg_norm.trans (by dsimp [M]; linarith [norm_nonneg a₀]))
          (by dsimp [M]; linarith [norm_nonneg a₀]) ha₀g
      rw [hdecomp]
      calc ‖(e₁ : Unitization ℂ E) *
              ((e₁ : Unitization ℂ E) * (a₀ : Unitization ℂ E) -
                (a₀ : Unitization ℂ E) * (e₁ : Unitization ℂ E)) +
            e₂_U * (e₂_U * (a₀ : Unitization ℂ E) - (a₀ : Unitization ℂ E) * e₂_U)‖
          ≤ ‖(e₁ : Unitization ℂ E)‖ *
              ‖(e₁ : Unitization ℂ E) * (a₀ : Unitization ℂ E) -
                (a₀ : Unitization ℂ E) * (e₁ : Unitization ℂ E)‖ +
            ‖e₂_U‖ * ‖e₂_U * (a₀ : Unitization ℂ E) - (a₀ : Unitization ℂ E) * e₂_U‖ :=
            (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
        _ < 1 * (ε₀ / 12) + 1 * (ε₀ / 12) := by
            nlinarith [norm_nonneg (e₁ : Unitization ℂ E), norm_nonneg e₂_U,
              norm_nonneg ((e₁ : Unitization ℂ E) * (a₀ : Unitization ℂ E) -
                (a₀ : Unitization ℂ E) * (e₁ : Unitization ℂ E)),
              norm_nonneg (e₂_U * (a₀ : Unitization ℂ E) - (a₀ : Unitization ℂ E) * e₂_U)]
        _ = ε₀ / 6 := by ring
    have hdiff : a₀ - (a'_pos + a'') = (a₀ - (x + a'')) + (x - a'_pos) := by abel
    rw [hdiff]
    calc ‖(a₀ - (x + a'')) + (x - a'_pos)‖ ≤ ‖a₀ - (x + a'')‖ + ‖x - a'_pos‖ := norm_add_le _ _
      _ < ε₀ / 6 + 2 * (ε₀ / 6) := add_lt_add h1 hxa'_pos
      _ < ε₀ := by linarith
  have hcut_sub : CStarAlgebra.CuntzSubequiv (CStarAlgebra.cutDown ε₀ a'_pos) a₀ := by
    have hle : a'_pos ≤ a'_pos + a'' := le_add_of_nonneg_right ha''_nn
    exact (cutDown_cuntzSubequiv_of_le ha'_pos_nn hle hε₀.le).trans
      (cutDown_cuntzSubequiv_of_norm_lt (add_nonneg ha'_pos_nn ha''_nn) ha₀
        (by rwa [norm_sub_rev] at ha₀_split))
  have ha'_norm_ge : ‖a₀‖ - ε₀ ≤ ‖a'_pos‖ := by
    have hgag_eq : g * a₀ * g = e₁ * x * e₁ := by
      dsimp [x]; nth_rw 1 [← he₁_sq]; nth_rw 1 [← he₁_sq]; simp only [mul_assoc]
    have hgag_le : ‖g * a₀ * g‖ ≤ ‖x‖ := by
      rw [hgag_eq]
      calc ‖e₁ * x * e₁‖ ≤ ‖e₁‖ * ‖x‖ * ‖e₁‖ := norm_mul₃_le
        _ ≤ 1 * ‖x‖ * 1 := by gcongr
        _ = ‖x‖ := by ring
    have htri : ‖x‖ ≤ ‖x - a'_pos‖ + ‖a'_pos‖ := by
      simpa only [sub_zero] using norm_sub_le_norm_sub_add_norm_sub x a'_pos 0
    have hδ₁_le : δ₁ ≤ ε₀ / 12 := min_le_left _ _
    linarith
  exact ⟨B, hB_closed, a'_pos, a'', q, hB_Ω, ha'_pos_mem, ha'_pos_nn, ha''_nn, hq_sa,
    ha''_qq, ha₀_split, hcut_sub, ha'_norm_ge⟩

private lemma exists_gta_second_split_aux {E : Type u} [NonUnitalCStarAlgebra E] [PartialOrder E]
    [StarOrderedRing E] (Ω : NonUnitalCStarClass.{u}) (hE : InGTA Ω E)
    {a₀_F a'_F a''_F q_F c_F : E}
    (ha₀_F_nn : 0 ≤ a₀_F) (ha'_F_nn : 0 ≤ a'_F) (ha''_F_nn : 0 ≤ a''_F)
    (hq_F_sa : IsSelfAdjoint q_F) {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (ha₀_split_F : ‖a₀_F - (a'_F + a''_F)‖ < ε₀)
    (ha''_qq_F : ‖a''_F - q_F * q_F‖ < ε₀ / 3)
    (hc_F : 0 ≤ c_F) (hc_F_ne : c_F ≠ 0) :
    ∃ (D : NonUnitalStarSubalgebra ℂ E) (_ : IsClosed (D : Set E)) (a'''_pos r_F : E),
      Ω D ∧ a'''_pos ∈ D ∧ 0 ≤ a'''_pos ∧ 0 ≤ r_F ∧
      ‖a₀_F - (a'_F + a'''_pos + r_F)‖ < 3 * ε₀ ∧
      CStarAlgebra.CuntzSubequiv (CStarAlgebra.cutDown (3 * ε₀) a'''_pos) a₀_F ∧
      CStarAlgebra.CuntzSubequiv (CStarAlgebra.cutDown ε₀ r_F) c_F := by
  classical
  have hq_sq_nn : 0 ≤ q_F * q_F := by
    have h1 : q_F * q_F = star q_F * q_F := by rw [hq_F_sa.star_eq]
    rw [h1]; exact star_mul_self_nonneg q_F
  let absQ_F : E := CFC.sqrt (q_F * q_F)
  have habsQ_nn : 0 ≤ absQ_F := CFC.sqrt_nonneg (q_F * q_F)
  have habsQ_sq : absQ_F * absQ_F = q_F * q_F := CFC.sqrt_mul_sqrt_self (q_F * q_F) hq_sq_nn
  have habsQ_norm : ‖absQ_F‖ ≤ ‖q_F‖ := by
    have hsq : ‖absQ_F‖ ^ 2 ≤ ‖q_F‖ ^ 2 := by
      rw [sq, ← CStarRing.norm_star_mul_self, habsQ_nn.isSelfAdjoint.star_eq, habsQ_sq, sq]
      exact norm_mul_le q_F q_F
    nlinarith [norm_nonneg absQ_F, norm_nonneg q_F]
  let M : ℝ := ‖a''_F‖ + ‖q_F‖ + 1
  have hM : 0 < M := by positivity
  obtain ⟨δ_sq, hδ_sq, hcomm_sq⟩ :=
    exists_delta_norm_cfcₙ_comm_lt (M := M) hM continuous_sqrtNonnegFun.continuousOn
      sqrtNonnegFun_zero (ε := ε₀ / 12) (by positivity)
  obtain ⟨δ_1s, hδ_1s, hcomm_1s⟩ :=
    exists_delta_norm_cfc_comm_lt (M := M) hM continuous_oneSubSqrtFun.continuousOn
      (ε := min (ε₀ / 12) (ε₀ / (6 * M))) (by positivity)
  let δ₂ : ℝ := min (min (ε₀ / 12) (min (ε₀ / 4) (ε₀ / (4 * M)))) (min δ_sq δ_1s)
  have hδ₂ : 0 < δ₂ := by positivity
  obtain ⟨D, hD_closed, g₁, hD_Ω, hg₁D, hg₁_nn, hg₁_norm, hcomm_g₁, hmem_g₁, hcut_c, _⟩ :=
    hE.2 δ₂ hδ₂ ({a''_F, q_F, absQ_F} : Finset E) c_F absQ_F hc_F hc_F_ne habsQ_nn
  have ha''_mem : a''_F ∈ ({a''_F, q_F, absQ_F} : Finset E) := by simp
  have hq_mem : q_F ∈ ({a''_F, q_F, absQ_F} : Finset E) := by simp
  have habsQ_mem : absQ_F ∈ ({a''_F, q_F, absQ_F} : Finset E) := by simp
  obtain ⟨w, hwD, hg₁w⟩ := (hmem_g₁ a''_F ha''_mem).1
  let e₁ : E := cfcₙ sqrtNonnegFun g₁
  have he₁_sa : IsSelfAdjoint e₁ := IsSelfAdjoint.cfcₙ
  have he₁_sq : e₁ * e₁ = g₁ := by
    dsimp [e₁]
    rw [← cfcₙ_mul sqrtNonnegFun sqrtNonnegFun g₁ continuous_sqrtNonnegFun.continuousOn
      sqrtNonnegFun_zero continuous_sqrtNonnegFun.continuousOn sqrtNonnegFun_zero]
    have hcongr :
        cfcₙ (fun t ↦ sqrtNonnegFun t * sqrtNonnegFun t) g₁ = cfcₙ (fun t : ℝ ↦ t) g₁ := by
      refine cfcₙ_congr fun t ht ↦ ?_
      have ht0 : 0 ≤ t := quasispectrum_nonneg_of_nonneg g₁ hg₁_nn t ht
      dsimp [sqrtNonnegFun]; rw [max_eq_left ht0, Real.mul_self_sqrt ht0]
    rw [hcongr, cfcₙ_id' ℝ g₁ hg₁_nn.isSelfAdjoint]
  have he₁_norm : ‖e₁‖ ≤ 1 := by
    rw [← Unitization.norm_inr (𝕜 := ℂ), Unitization.real_cfcₙ_eq_cfc_inr g₁ sqrtNonnegFun
      sqrtNonnegFun_zero]
    exact cfc_sqrtNonnegFun_le_one hg₁_nn hg₁_norm
  let x : E := e₁ * a''_F * e₁
  have hx_nn : 0 ≤ x := by
    have h1 : x = star (CFC.sqrt a''_F * e₁) * (CFC.sqrt a''_F * e₁) := by
      rw [star_mul, he₁_sa.star_eq, (CFC.sqrt_nonneg a''_F).isSelfAdjoint.star_eq]
      calc e₁ * a''_F * e₁ = e₁ * (CFC.sqrt a''_F * CFC.sqrt a''_F) * e₁ := by
            rw [CFC.sqrt_mul_sqrt_self a''_F ha''_F_nn]
        _ = (e₁ * CFC.sqrt a''_F) * (CFC.sqrt a''_F * e₁) := by simp only [mul_assoc]
    rw [h1]; exact star_mul_self_nonneg _
  have hgx_norm : ‖g₁ * a''_F - x‖ < ε₀ / 12 := by
    have ha''g : ‖g₁ * a''_F - a''_F * g₁‖ < δ_sq := by
      rw [norm_sub_rev]
      exact lt_of_lt_of_le (hcomm_g₁ a''_F ha''_mem)
        ((min_le_right _ _).trans (min_le_left _ _))
    have hc := hcomm_sq hg₁_nn.isSelfAdjoint
      (hg₁_norm.trans (by dsimp [M]; linarith [norm_nonneg a''_F, norm_nonneg q_F]))
      (by dsimp [M]; linarith [norm_nonneg a''_F, norm_nonneg q_F]) ha''g
    change ‖e₁ * a''_F - a''_F * e₁‖ < ε₀ / 12 at hc
    have hsplit : g₁ * a''_F - x = e₁ * (e₁ * a''_F - a''_F * e₁) := by
      dsimp [x]; nth_rw 1 [← he₁_sq]; noncomm_ring
    rw [hsplit]
    calc ‖e₁ * (e₁ * a''_F - a''_F * e₁)‖ ≤ ‖e₁‖ * ‖e₁ * a''_F - a''_F * e₁‖ := norm_mul_le _ _
      _ < 1 * (ε₀ / 12) := by nlinarith [norm_nonneg e₁, norm_nonneg (e₁ * a''_F - a''_F * e₁)]
      _ = ε₀ / 12 := one_mul _
  have hxw_norm : ‖x - w‖ < ε₀ / 6 := by
    calc ‖x - w‖ ≤ ‖x - g₁ * a''_F‖ + ‖g₁ * a''_F - w‖ :=
          norm_sub_le_norm_sub_add_norm_sub x (g₁ * a''_F) w
      _ < ε₀ / 12 + ε₀ / 12 := by
          rw [norm_sub_rev x (g₁ * a''_F)]
          exact add_lt_add hgx_norm
            (lt_of_lt_of_le hg₁w ((min_le_left _ _).trans (min_le_left _ _)))
      _ = ε₀ / 6 := by ring
  obtain ⟨a'''_pos, ha'''_pos_mem, ha'''_pos_nn, hxa'''_pos⟩ :=
    exists_positive_approx_of_near_positive D hx_nn hwD (by positivity) hxw_norm
  let r_F : E := q_F * q_F - q_F * g₁ * q_F
  have h1g : (0 : Unitization ℂ E) ≤ (1 : Unitization ℂ E) - (g₁ : Unitization ℂ E) := by
    rw [sub_nonneg]
    have hle1 := (hg₁_nn.isSelfAdjoint.inr ℂ).le_algebraMap_norm_self
    rw [Algebra.algebraMap_eq_smul_one, Unitization.norm_inr] at hle1
    exact hle1.trans ((smul_le_smul_of_nonneg_right hg₁_norm zero_le_one).trans_eq (one_smul ℝ _))
  have hr_F_nn : 0 ≤ r_F := by
    rw [← Unitization.inr_le_inr_iff, Unitization.inr_zero]
    have hr_U : (r_F : Unitization ℂ E) =
        (q_F : Unitization ℂ E) * ((1 : Unitization ℂ E) - (g₁ : Unitization ℂ E)) *
          (q_F : Unitization ℂ E) := by
      dsimp [r_F]; simp only [Unitization.inr_sub, Unitization.inr_mul, sub_mul, mul_sub, mul_one]
    rw [hr_U]
    exact (hq_F_sa.inr ℂ).conjugate_nonneg h1g
  let e₂_U : Unitization ℂ E := cfc oneSubSqrtFun (g₁ : Unitization ℂ E)
  have he₂_sq : e₂_U * e₂_U = (1 : Unitization ℂ E) - (g₁ : Unitization ℂ E) := by
    dsimp [e₂_U]
    rw [← cfc_mul oneSubSqrtFun oneSubSqrtFun (g₁ : Unitization ℂ E)
      continuous_oneSubSqrtFun.continuousOn continuous_oneSubSqrtFun.continuousOn]
    have hcongr : cfc (fun t ↦ oneSubSqrtFun t * oneSubSqrtFun t) (g₁ : Unitization ℂ E) =
        cfc (fun t : ℝ ↦ (1 : ℝ → ℝ) t - t) (g₁ : Unitization ℂ E) := by
      refine cfc_congr fun t ht ↦ ?_
      have ht0 : 0 ≤ t := spectrum_nonneg_of_nonneg (Unitization.inr_nonneg g₁ hg₁_nn) ht
      have htn := spectrum.norm_le_norm_of_mem ht
      rw [Unitization.norm_inr, Real.norm_eq_abs, abs_of_nonneg ht0] at htn
      dsimp [oneSubSqrtFun]
      rw [max_eq_left (by linarith), Real.mul_self_sqrt (by linarith)]
    rw [hcongr, cfc_sub (1 : ℝ → ℝ) (fun t : ℝ ↦ t) (g₁ : Unitization ℂ E)
      continuousOn_const continuousOn_id,
      cfc_one (ha := hg₁_nn.isSelfAdjoint.inr ℂ) ℝ (g₁ : Unitization ℂ E),
      cfc_id' ℝ (g₁ : Unitization ℂ E) (hg₁_nn.isSelfAdjoint.inr ℂ)]
  have ha''_approx : ‖a''_F - (a'''_pos + r_F)‖ < 2 * ε₀ := by
    rw [← Unitization.norm_inr (𝕜 := ℂ), Unitization.inr_sub, Unitization.inr_add]
    have he₂_norm : ‖e₂_U‖ ≤ 1 := cfc_oneSubSqrtFun_le_one (Unitization.inr_nonneg g₁ hg₁_nn)
    have hcomm_a'' :
        ‖e₂_U * (a''_F : Unitization ℂ E) - (a''_F : Unitization ℂ E) * e₂_U‖ < ε₀ / 12 := by
      have hg := lt_of_lt_of_le (hcomm_g₁ a''_F ha''_mem)
        ((min_le_right _ _).trans (min_le_right _ _))
      rw [norm_sub_rev] at hg
      have hg_U : ‖(g₁ : Unitization ℂ E) * (a''_F : Unitization ℂ E) -
          (a''_F : Unitization ℂ E) * (g₁ : Unitization ℂ E)‖ < δ_1s := by
        rw [← Unitization.inr_mul, ← Unitization.inr_mul, ← Unitization.inr_sub,
          Unitization.norm_inr]; exact hg
      have hc := hcomm_1s (hg₁_nn.isSelfAdjoint.inr ℂ)
        (by
          rw [Unitization.norm_inr]
          exact hg₁_norm.trans (by dsimp [M]; linarith [norm_nonneg a''_F, norm_nonneg q_F]))
        (by rw [Unitization.norm_inr]; dsimp [M]; linarith [norm_nonneg a''_F, norm_nonneg q_F])
        hg_U
      exact hc.trans_le (min_le_left _ _)
    have hcomm_q :
        ‖e₂_U * (q_F : Unitization ℂ E) - (q_F : Unitization ℂ E) * e₂_U‖ < ε₀ / (6 * M) := by
      have hg := lt_of_lt_of_le (hcomm_g₁ q_F hq_mem)
        ((min_le_right _ _).trans (min_le_right _ _))
      rw [norm_sub_rev] at hg
      have hg_U : ‖(g₁ : Unitization ℂ E) * (q_F : Unitization ℂ E) -
          (q_F : Unitization ℂ E) * (g₁ : Unitization ℂ E)‖ < δ_1s := by
        rw [← Unitization.inr_mul, ← Unitization.inr_mul, ← Unitization.inr_sub,
          Unitization.norm_inr]; exact hg
      have hc := hcomm_1s (hg₁_nn.isSelfAdjoint.inr ℂ)
        (by
          rw [Unitization.norm_inr]
          exact hg₁_norm.trans (by dsimp [M]; linarith [norm_nonneg a''_F, norm_nonneg q_F]))
        (by rw [Unitization.norm_inr]; dsimp [M]; linarith [norm_nonneg a''_F, norm_nonneg q_F])
        hg_U
      exact hc.trans_le (min_le_right _ _)
    have hcomm_e₁ : ‖(e₁ : Unitization ℂ E) * (a''_F : Unitization ℂ E) -
        (a''_F : Unitization ℂ E) * (e₁ : Unitization ℂ E)‖ < ε₀ / 12 := by
      rw [← Unitization.inr_mul, ← Unitization.inr_mul, ← Unitization.inr_sub, Unitization.norm_inr]
      have ha''g : ‖g₁ * a''_F - a''_F * g₁‖ < δ_sq := by
        rw [norm_sub_rev]
        exact lt_of_lt_of_le (hcomm_g₁ a''_F ha''_mem)
          ((min_le_right _ _).trans (min_le_left _ _))
      exact hcomm_sq hg₁_nn.isSelfAdjoint
        (hg₁_norm.trans (by dsimp [M]; linarith [norm_nonneg a''_F, norm_nonneg q_F]))
        (by dsimp [M]; linarith [norm_nonneg a''_F, norm_nonneg q_F]) ha''g
    have h1 : ‖(a''_F : Unitization ℂ E) -
        ((x : Unitization ℂ E) + e₂_U * (a''_F : Unitization ℂ E) * e₂_U)‖ < ε₀ / 6 := by
      have hx_U : (x : Unitization ℂ E) =
          (e₁ : Unitization ℂ E) * (a''_F : Unitization ℂ E) * (e₁ : Unitization ℂ E) := by
        dsimp [x]; simp only [Unitization.inr_mul]
      have he₁_U_sq :
          (e₁ : Unitization ℂ E) * (e₁ : Unitization ℂ E) = (g₁ : Unitization ℂ E) := by
        rw [← Unitization.inr_mul, he₁_sq]
      have hdecomp : (a''_F : Unitization ℂ E) -
          ((x : Unitization ℂ E) + e₂_U * (a''_F : Unitization ℂ E) * e₂_U) =
          (e₁ : Unitization ℂ E) * ((e₁ : Unitization ℂ E) * (a''_F : Unitization ℂ E) -
            (a''_F : Unitization ℂ E) * (e₁ : Unitization ℂ E)) +
          e₂_U * (e₂_U * (a''_F : Unitization ℂ E) - (a''_F : Unitization ℂ E) * e₂_U) := by
        have hg_split : (a''_F : Unitization ℂ E) =
            (g₁ : Unitization ℂ E) * (a''_F : Unitization ℂ E) +
            ((1 : Unitization ℂ E) - (g₁ : Unitization ℂ E)) * (a''_F : Unitization ℂ E) := by
          noncomm_ring
        rw [hx_U]
        nth_rw 1 [hg_split]
        rw [← he₂_sq, ← he₁_U_sq]
        noncomm_ring
      have he₁_U_norm : ‖(e₁ : Unitization ℂ E)‖ ≤ 1 := by rwa [Unitization.norm_inr]
      rw [hdecomp]
      calc ‖(e₁ : Unitization ℂ E) * ((e₁ : Unitization ℂ E) * (a''_F : Unitization ℂ E) -
              (a''_F : Unitization ℂ E) * (e₁ : Unitization ℂ E)) +
            e₂_U * (e₂_U * (a''_F : Unitization ℂ E) - (a''_F : Unitization ℂ E) * e₂_U)‖
          ≤ ‖(e₁ : Unitization ℂ E)‖ * ‖(e₁ : Unitization ℂ E) * (a''_F : Unitization ℂ E) -
              (a''_F : Unitization ℂ E) * (e₁ : Unitization ℂ E)‖ +
            ‖e₂_U‖ * ‖e₂_U * (a''_F : Unitization ℂ E) - (a''_F : Unitization ℂ E) * e₂_U‖ :=
            (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
        _ < 1 * (ε₀ / 12) + 1 * (ε₀ / 12) := by
            nlinarith [norm_nonneg (e₁ : Unitization ℂ E), norm_nonneg e₂_U,
              norm_nonneg ((e₁ : Unitization ℂ E) * (a''_F : Unitization ℂ E) -
                (a''_F : Unitization ℂ E) * (e₁ : Unitization ℂ E)),
              norm_nonneg (e₂_U * (a''_F : Unitization ℂ E) - (a''_F : Unitization ℂ E) * e₂_U)]
        _ = ε₀ / 6 := by ring
    have h2 : ‖e₂_U * (a''_F : Unitization ℂ E) * e₂_U - (r_F : Unitization ℂ E)‖ <
        2 * ε₀ / 3 := by
      have hr_U : (r_F : Unitization ℂ E) =
          (q_F : Unitization ℂ E) * (e₂_U * e₂_U) * (q_F : Unitization ℂ E) := by
        rw [he₂_sq]; dsimp [r_F]
        simp only [Unitization.inr_sub, Unitization.inr_mul, sub_mul, mul_sub, mul_one]
      rw [hr_U]
      have hdecomp : e₂_U * (a''_F : Unitization ℂ E) * e₂_U -
          (q_F : Unitization ℂ E) * (e₂_U * e₂_U) * (q_F : Unitization ℂ E) =
          e₂_U * ((a''_F : Unitization ℂ E) - (q_F : Unitization ℂ E) * (q_F : Unitization ℂ E)) *
            e₂_U +
          (e₂_U * (q_F : Unitization ℂ E) - (q_F : Unitization ℂ E) * e₂_U) *
            ((q_F : Unitization ℂ E) * e₂_U) +
          ((q_F : Unitization ℂ E) * e₂_U) *
            ((q_F : Unitization ℂ E) * e₂_U - e₂_U * (q_F : Unitization ℂ E)) := by
        noncomm_ring
      have hq_U_norm : ‖(q_F : Unitization ℂ E)‖ ≤ M := by
        rw [Unitization.norm_inr]; dsimp [M]; linarith [norm_nonneg a''_F, norm_nonneg q_F]
      have hqe₂_norm : ‖(q_F : Unitization ℂ E) * e₂_U‖ ≤ M :=
        (norm_mul_le _ _).trans
          (by nlinarith [norm_nonneg (q_F : Unitization ℂ E), norm_nonneg e₂_U])
      have ha''qq_U :
          ‖(a''_F : Unitization ℂ E) - (q_F : Unitization ℂ E) * (q_F : Unitization ℂ E)‖ <
            ε₀ / 3 := by
        rw [← Unitization.inr_mul, ← Unitization.inr_sub, Unitization.norm_inr]; exact ha''_qq_F
      rw [hdecomp]
      calc ‖e₂_U * ((a''_F : Unitization ℂ E) - (q_F : Unitization ℂ E) * (q_F : Unitization ℂ E)) *
              e₂_U +
            (e₂_U * (q_F : Unitization ℂ E) - (q_F : Unitization ℂ E) * e₂_U) *
              ((q_F : Unitization ℂ E) * e₂_U) +
            ((q_F : Unitization ℂ E) * e₂_U) *
              ((q_F : Unitization ℂ E) * e₂_U - e₂_U * (q_F : Unitization ℂ E))‖
          ≤ ‖e₂_U * ((a''_F : Unitization ℂ E) -
                (q_F : Unitization ℂ E) * (q_F : Unitization ℂ E)) * e₂_U‖ +
            ‖(e₂_U * (q_F : Unitization ℂ E) - (q_F : Unitization ℂ E) * e₂_U) *
              ((q_F : Unitization ℂ E) * e₂_U)‖ +
            ‖((q_F : Unitization ℂ E) * e₂_U) *
              ((q_F : Unitization ℂ E) * e₂_U - e₂_U * (q_F : Unitization ℂ E))‖ :=
            (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        _ ≤ ‖e₂_U‖ *
              ‖(a''_F : Unitization ℂ E) - (q_F : Unitization ℂ E) * (q_F : Unitization ℂ E)‖ *
              ‖e₂_U‖ +
            ‖e₂_U * (q_F : Unitization ℂ E) - (q_F : Unitization ℂ E) * e₂_U‖ *
              ‖(q_F : Unitization ℂ E) * e₂_U‖ +
            ‖(q_F : Unitization ℂ E) * e₂_U‖ *
              ‖(q_F : Unitization ℂ E) * e₂_U - e₂_U * (q_F : Unitization ℂ E)‖ := by
            gcongr <;> first | exact norm_mul₃_le | exact norm_mul_le _ _
        _ < 1 * (ε₀ / 3) * 1 + (ε₀ / (6 * M)) * M + M * (ε₀ / (6 * M)) := by
            rw [norm_sub_rev ((q_F : Unitization ℂ E) * e₂_U) (e₂_U * (q_F : Unitization ℂ E))]
            have hterm1 : ‖e₂_U‖ *
                ‖(a''_F : Unitization ℂ E) - (q_F : Unitization ℂ E) * (q_F : Unitization ℂ E)‖ *
                ‖e₂_U‖ < ε₀ / 3 := by
              have h1a : ‖e₂_U‖ * ‖(a''_F : Unitization ℂ E) -
                    (q_F : Unitization ℂ E) * (q_F : Unitization ℂ E)‖ ≤
                  1 * ‖(a''_F : Unitization ℂ E) -
                    (q_F : Unitization ℂ E) * (q_F : Unitization ℂ E)‖ :=
                mul_le_mul_of_nonneg_right he₂_norm (norm_nonneg _)
              have h1b : ‖e₂_U‖ * ‖(a''_F : Unitization ℂ E) -
                    (q_F : Unitization ℂ E) * (q_F : Unitization ℂ E)‖ * ‖e₂_U‖ ≤
                  ‖(a''_F : Unitization ℂ E) -
                    (q_F : Unitization ℂ E) * (q_F : Unitization ℂ E)‖ * 1 :=
                mul_le_mul (by linarith) he₂_norm (norm_nonneg _) (norm_nonneg _)
              linarith
            have hterm2 :
                ‖e₂_U * (q_F : Unitization ℂ E) - (q_F : Unitization ℂ E) * e₂_U‖ *
                  ‖(q_F : Unitization ℂ E) * e₂_U‖ < (ε₀ / (6 * M)) * M := by
              nlinarith [norm_nonneg (e₂_U * (q_F : Unitization ℂ E) -
                  (q_F : Unitization ℂ E) * e₂_U),
                norm_nonneg ((q_F : Unitization ℂ E) * e₂_U)]
            have hterm3 :
                ‖(q_F : Unitization ℂ E) * e₂_U‖ *
                  ‖e₂_U * (q_F : Unitization ℂ E) - (q_F : Unitization ℂ E) * e₂_U‖ <
                    M * (ε₀ / (6 * M)) := by
              nlinarith [norm_nonneg (e₂_U * (q_F : Unitization ℂ E) -
                  (q_F : Unitization ℂ E) * e₂_U),
                norm_nonneg ((q_F : Unitization ℂ E) * e₂_U)]
            linarith
        _ = 2 * ε₀ / 3 := by field_simp; ring
    have hx_a'''_U : ‖(x : Unitization ℂ E) - (a'''_pos : Unitization ℂ E)‖ < ε₀ / 3 := by
      rw [← Unitization.inr_sub, Unitization.norm_inr]; linarith
    have hsplit_all : (a''_F : Unitization ℂ E) -
        ((a'''_pos : Unitization ℂ E) + (r_F : Unitization ℂ E)) =
        ((a''_F : Unitization ℂ E) - ((x : Unitization ℂ E) +
          e₂_U * (a''_F : Unitization ℂ E) * e₂_U)) +
        ((x : Unitization ℂ E) - (a'''_pos : Unitization ℂ E)) +
        (e₂_U * (a''_F : Unitization ℂ E) * e₂_U - (r_F : Unitization ℂ E)) := by abel
    rw [hsplit_all]
    calc ‖((a''_F : Unitization ℂ E) - ((x : Unitization ℂ E) +
            e₂_U * (a''_F : Unitization ℂ E) * e₂_U)) +
          ((x : Unitization ℂ E) - (a'''_pos : Unitization ℂ E)) +
          (e₂_U * (a''_F : Unitization ℂ E) * e₂_U - (r_F : Unitization ℂ E))‖
        ≤ ‖(a''_F : Unitization ℂ E) - ((x : Unitization ℂ E) +
            e₂_U * (a''_F : Unitization ℂ E) * e₂_U)‖ +
          ‖(x : Unitization ℂ E) - (a'''_pos : Unitization ℂ E)‖ +
          ‖e₂_U * (a''_F : Unitization ℂ E) * e₂_U - (r_F : Unitization ℂ E)‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ < ε₀ / 6 + ε₀ / 3 + 2 * ε₀ / 3 := add_lt_add (add_lt_add h1 hx_a'''_U) h2
      _ < 2 * ε₀ := by linarith
  have ha₀_tot : ‖a₀_F - (a'_F + a'''_pos + r_F)‖ < 3 * ε₀ := by
    have hsplit : a₀_F - (a'_F + a'''_pos + r_F) =
        (a₀_F - (a'_F + a''_F)) + (a''_F - (a'''_pos + r_F)) := by abel
    rw [hsplit]
    calc ‖(a₀_F - (a'_F + a''_F)) + (a''_F - (a'''_pos + r_F))‖
        ≤ ‖a₀_F - (a'_F + a''_F)‖ + ‖a''_F - (a'''_pos + r_F)‖ := norm_add_le _ _
      _ < ε₀ + 2 * ε₀ := add_lt_add ha₀_split_F ha''_approx
      _ = 3 * ε₀ := by ring
  have ha'''_sub : CStarAlgebra.CuntzSubequiv (CStarAlgebra.cutDown (3 * ε₀) a'''_pos) a₀_F := by
    have hle : a'''_pos ≤ a'_F + a'''_pos + r_F := by
      calc a'''_pos ≤ a'_F + a'''_pos := le_add_of_nonneg_left ha'_F_nn
        _ ≤ a'_F + a'''_pos + r_F := le_add_of_nonneg_right hr_F_nn
    exact (cutDown_cuntzSubequiv_of_le ha'''_pos_nn hle (by positivity)).trans
      (cutDown_cuntzSubequiv_of_norm_lt
        (add_nonneg (add_nonneg ha'_F_nn ha'''_pos_nn) hr_F_nn) ha₀_F_nn
        (by rwa [norm_sub_rev] at ha₀_tot))
  have hr_sub : CStarAlgebra.CuntzSubequiv (CStarAlgebra.cutDown ε₀ r_F) c_F := by
    let y_diff := absQ_F * absQ_F - absQ_F * g₁ * absQ_F
    have hy_diff_nn : 0 ≤ y_diff := by
      rw [← Unitization.inr_le_inr_iff, Unitization.inr_zero]
      have hy_U : (y_diff : Unitization ℂ E) =
          (absQ_F : Unitization ℂ E) * ((1 : Unitization ℂ E) - (g₁ : Unitization ℂ E)) *
            (absQ_F : Unitization ℂ E) := by
        dsimp [y_diff]
        simp only [Unitization.inr_sub, Unitization.inr_mul, sub_mul, mul_sub, mul_one]
      rw [hy_U]
      exact (habsQ_nn.isSelfAdjoint.inr ℂ).conjugate_nonneg h1g
    have hcomm_q_small : ‖g₁ * q_F - q_F * g₁‖ < ε₀ / (4 * M) := by
      rw [norm_sub_rev]
      exact lt_of_lt_of_le (hcomm_g₁ q_F hq_mem)
        ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have hcomm_absQ_small : ‖g₁ * absQ_F - absQ_F * g₁‖ < ε₀ / (4 * M) := by
      rw [norm_sub_rev]
      exact lt_of_lt_of_le (hcomm_g₁ absQ_F habsQ_mem)
        ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have hr_y_norm : ‖r_F - y_diff‖ < ε₀ / 2 := by
      have hsplit : r_F - y_diff =
          absQ_F * (g₁ * absQ_F - absQ_F * g₁) - q_F * (g₁ * q_F - q_F * g₁) := by
        dsimp [r_F, y_diff]
        calc (q_F * q_F - q_F * g₁ * q_F) - (absQ_F * absQ_F - absQ_F * g₁ * absQ_F)
            = absQ_F * g₁ * absQ_F - q_F * g₁ * q_F + (q_F * q_F - absQ_F * absQ_F) := by abel
          _ = absQ_F * (g₁ * absQ_F - absQ_F * g₁) - q_F * (g₁ * q_F - q_F * g₁) +
                ((absQ_F * absQ_F) * g₁ - (q_F * q_F) * g₁) +
                (q_F * q_F - absQ_F * absQ_F) := by noncomm_ring
          _ = absQ_F * (g₁ * absQ_F - absQ_F * g₁) - q_F * (g₁ * q_F - q_F * g₁) := by
                rw [habsQ_sq]; abel
      have hq_le_M : ‖q_F‖ ≤ M := by dsimp [M]; linarith [norm_nonneg a''_F, norm_nonneg q_F]
      have habsQ_le_M : ‖absQ_F‖ ≤ M := habsQ_norm.trans hq_le_M
      rw [hsplit]
      calc ‖absQ_F * (g₁ * absQ_F - absQ_F * g₁) - q_F * (g₁ * q_F - q_F * g₁)‖
          ≤ ‖absQ_F * (g₁ * absQ_F - absQ_F * g₁)‖ + ‖q_F * (g₁ * q_F - q_F * g₁)‖ :=
            norm_sub_le _ _
        _ ≤ ‖absQ_F‖ * ‖g₁ * absQ_F - absQ_F * g₁‖ + ‖q_F‖ * ‖g₁ * q_F - q_F * g₁‖ :=
            add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
        _ < M * (ε₀ / (4 * M)) + M * (ε₀ / (4 * M)) := by
            nlinarith [norm_nonneg (g₁ * absQ_F - absQ_F * g₁), norm_nonneg absQ_F,
              norm_nonneg (g₁ * q_F - q_F * g₁), norm_nonneg q_F]
        _ = ε₀ / 2 := by field_simp; ring
    have hδ₂_le : δ₂ ≤ ε₀ / 4 :=
      (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hcut_le : CStarAlgebra.cutDown (ε₀ / 4) y_diff ≤ CStarAlgebra.cutDown δ₂ y_diff := by
      rw [CStarAlgebra.cutDown_def, CStarAlgebra.cutDown_def]
      refine cfcₙ_mono (fun t _ ↦ ?_)
        (CStarAlgebra.continuous_cutFun (ε₀ / 4)).continuousOn
        (CStarAlgebra.continuous_cutFun δ₂).continuousOn
        (CStarAlgebra.cutFun_zero_of_nonneg (by positivity))
        (CStarAlgebra.cutFun_zero_of_nonneg hδ₂.le)
      rw [CStarAlgebra.cutFun_apply, CStarAlgebra.cutFun_apply]
      exact max_le_max_right 0 (sub_le_sub_left hδ₂_le t)
    have hcut_shift :
        CStarAlgebra.CuntzSubequiv (CStarAlgebra.cutDown ε₀ r_F)
          (CStarAlgebra.cutDown (ε₀ / 4) y_diff) := by
      have h0 : CStarAlgebra.cutDown 0 (0 : E) = 0 :=
        CStarAlgebra.cutDown_zero_eps (le_refl (0 : E))
      have hsub := cuntzSubequiv_cutDown_add_of_norm_sub_lt hr_F_nn hy_diff_nn (le_refl (0 : E))
        (ε₁ := ε₀ / 4) (ε₂ := 0) (δ := ε₀ / 2) (ε := ε₀)
        (by positivity) le_rfl (by positivity) (by simpa only [add_zero] using hr_y_norm)
        (by linarith)
      simpa only [h0, add_zero] using hsub
    exact hcut_shift.trans
      ((CStarAlgebra.CuntzSubequiv.of_le
        (CStarAlgebra.cutDown_nonneg (ε₀ / 4) y_diff) hcut_le).trans hcut_c)
  exact ⟨D, hD_closed, a'''_pos, r_F, hD_Ω, ha'''_pos_mem, ha'''_pos_nn, hr_F_nn,
    ha₀_tot, ha'''_sub, hr_sub⟩

/-- Second $\mathrm{gTA}\Omega$ splitting step for Theorem 3.4: decomposes the padded remainder
$a''$ in $\mathrm{M}_{N n}(A)$ up to $2 \varepsilon_0$ as $a'''_+ + r_F$ with $a'''_+ \in D_+$,
$D \in \Omega$, $(a'''_+ - 3\varepsilon_0)_+ \precsim a_0$, and
$(r_F - \varepsilon_0)_+ \precsim c_F$. -/
lemma exists_gta_second_split {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (Ω : NonUnitalCStarClass.{u}) {n N : ℕ}
    (hF : InGTA Ω (CStarMatrix (Fin (N * n)) (Fin (N * n)) A))
    {a₀ a'_pos a'' q : CStarMatrix (Fin n) (Fin n) A}
    (ha₀ : 0 ≤ a₀) (ha'_pos : 0 ≤ a'_pos) (ha'' : 0 ≤ a'') (hq_sa : IsSelfAdjoint q)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (ha₀_split : ‖a₀ - (a'_pos + a'')‖ < ε₀)
    (ha''_qq : ‖a'' - q * q‖ < ε₀ / 3)
    {c_F : CStarMatrix (Fin (N * n)) (Fin (N * n)) A} (hc_F : 0 ≤ c_F) (hc_F_ne : c_F ≠ 0) :
    ∃ (D : NonUnitalStarSubalgebra ℂ (CStarMatrix (Fin (N * n)) (Fin (N * n)) A))
      (_ : IsClosed (D : Set (CStarMatrix (Fin (N * n)) (Fin (N * n)) A)))
      (a'''_pos r_F : CStarMatrix (Fin (N * n)) (Fin (N * n)) A),
      Ω D ∧ a'''_pos ∈ D ∧ 0 ≤ a'''_pos ∧ 0 ≤ r_F ∧
      ‖padToMatrix (N * n) a₀ - (padToMatrix (N * n) a'_pos + a'''_pos + r_F)‖ < 3 * ε₀ ∧
      CStarAlgebra.CuntzSubequiv (CStarAlgebra.cutDown (3 * ε₀) a'''_pos)
        (padToMatrix (N * n) a₀) ∧
      CStarAlgebra.CuntzSubequiv (CStarAlgebra.cutDown ε₀ r_F) c_F := by
  have hn_le : n ≤ N * n := by
    by_cases hN0 : N = 0
    · subst hN0; exfalso; apply hc_F_ne; ext i; exact absurd i.2 (by simp)
    · exact Nat.le_mul_of_pos_left n (Nat.pos_of_ne_zero hN0)
  have hq_F_sa : IsSelfAdjoint (padToMatrix (N * n) q) := by
    rw [IsSelfAdjoint, ← padToMatrix_star, hq_sa.star_eq]
  have ha₀_split_F :
      ‖padToMatrix (N * n) a₀ - (padToMatrix (N * n) a'_pos + padToMatrix (N * n) a'')‖ < ε₀ := by
    have hsub : padToMatrix (N * n) a₀ - (padToMatrix (N * n) a'_pos + padToMatrix (N * n) a'') =
        padToMatrix (N * n) (a₀ - (a'_pos + a'')) := by
      ext i j; simp only [CStarMatrix.sub_apply, CStarMatrix.add_apply, padToMatrix_apply]
      split_ifs <;> simp
    rw [hsub]
    exact (padToMatrix_norm_le hn_le _).trans_lt ha₀_split
  have ha''_qq_F :
      ‖padToMatrix (N * n) a'' - padToMatrix (N * n) q * padToMatrix (N * n) q‖ < ε₀ / 3 := by
    have hsub : padToMatrix (N * n) a'' - padToMatrix (N * n) q * padToMatrix (N * n) q =
        padToMatrix (N * n) (a'' - q * q) := by
      rw [← padToMatrix_mul hn_le]
      ext i j; simp only [CStarMatrix.sub_apply, padToMatrix_apply]; split_ifs <;> simp
    rw [hsub]
    exact (padToMatrix_norm_le hn_le _).trans_lt ha''_qq
  exact exists_gta_second_split_aux Ω hF
    (padToMatrix_nonneg hn_le ha₀) (padToMatrix_nonneg hn_le ha'_pos)
    (padToMatrix_nonneg hn_le ha'') hq_F_sa hε₀ ha₀_split_F ha''_qq_F hc_F hc_F_ne

end GTASplitting

end Papers.arxiv_2310_12548
