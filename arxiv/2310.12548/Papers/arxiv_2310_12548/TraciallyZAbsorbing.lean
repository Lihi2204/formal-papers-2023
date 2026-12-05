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

public import PaperLib.Analysis.OperatorAlgebraClassification.NuclearDimension
public import Papers.arxiv_2310_12548.Defs
public import TauCeti.Analysis.CStarAlgebra.CStarMatrix

import PaperLib.Analysis.OperatorAlgebraClassification.CuntzComparison.CutDown
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Papers.arxiv_2310_12548.CuntzCalculus
import Papers.arxiv_2310_12548.OrderZeroMatrixUnits
import Papers.arxiv_2310_12548.OrderZeroPerturb
import Papers.arxiv_2310_12548.SimpleCuntzStructure
import Papers.arxiv_2310_12548.UnitalEquiv

/-!
# Permanence of Tracial $\mathcal{Z}$-Absorption under $\mathrm{gTA}\Omega$ and $\mathrm{WTA}\Omega$

Formalizes the Section 2 equivalence remark following Definition 2.6,
**Theorem 3.1**, and **Corollary 3.2** from George A.
Elliott, Qingzhai Fan, and Xiaochun Fang, *Non unital generalized tracially approximated
$C^*$-algebras* (`arXiv:2310.12548`):

- `isUnitalTraciallyZAbsorbing_iff_isTraciallyZAbsorbing` (Remark after `\label{def:2.6}`,
  lines 259–260): for any simple unital $C^*$-algebra $A$, unital tracial
  $\mathcal{Z}$-absorption is equivalent to non-unital tracial
  $\mathcal{Z}$-absorption.
- `isTraciallyZAbsorbing_of_inGTA`: if $\Omega$ is a class of tracially
  $\mathcal{Z}$-absorbing $C^*$-algebras, then every non-elementary simple $C^*$-algebra
  $A \in \mathrm{gTA}\Omega$ is tracially $\mathcal{Z}$-absorbing.
- `isUnitalTraciallyZAbsorbing_of_inWTA`: if $\Omega$ is a class of simple
  unital tracially $\mathcal{Z}$-absorbing $C^*$-algebras, then every non-elementary simple unital
  $C^*$-algebra $A \in \mathrm{WTA}\Omega$ is tracially $\mathcal{Z}$-absorbing.

## Main declarations

In `namespace Papers.arxiv_2310_12548`:
- `isUnitalTraciallyZAbsorbing_iff_isTraciallyZAbsorbing`
- `isTraciallyZAbsorbing_of_inGTA`
- `isUnitalTraciallyZAbsorbing_of_inWTA`

## Source correspondence

- `main.tex` (`arXiv:2310.12548`):
  - Remark following `\label{def:2.6}` (line 259):
    `isUnitalTraciallyZAbsorbing_iff_isTraciallyZAbsorbing`
  - `\label{thm:3.1}` (lines 680–854): `isTraciallyZAbsorbing_of_inGTA`
  - `\label{cor:3.2}` (lines 856–859): `isUnitalTraciallyZAbsorbing_of_inWTA`

## Formalization Notes

None (uses the repaired order-zero perturbation theorem `exists_orderZero_cpc_perturb` from
`Papers/arxiv_2310_12548/OrderZeroPerturb.lean` at lines 758–761 of `main.tex`).
-/

public section
noncomputable section

open scoped CStarAlgebra ComplexOrder Matrix NNReal

namespace Papers.arxiv_2310_12548

universe u

/-! ### Private Helpers -/

section Helpers

private lemma norm_one_le_one_tz (U : Type*) [CStarAlgebra U] : ‖(1 : U)‖ ≤ 1 := by
  have hsq : ‖(1 : U)‖ * ‖(1 : U)‖ = ‖(1 : U)‖ := by
    rw [← CStarRing.norm_star_mul_self, star_one, mul_one]
  have h0 : 0 ≤ ‖(1 : U)‖ := norm_nonneg (1 : U)
  nlinarith only [hsq, h0]

private lemma cstarMatrix_norm_one_tz (n : ℕ) (hn : 1 ≤ n) :
    ‖(1 : CStarMatrix (Fin n) (Fin n) ℂ)‖ = 1 := by
  have : NeZero n := ⟨Nat.pos_iff_ne_zero.mp hn⟩
  have hsq : ‖(1 : CStarMatrix (Fin n) (Fin n) ℂ)‖ *
      ‖(1 : CStarMatrix (Fin n) (Fin n) ℂ)‖ =
      ‖(1 : CStarMatrix (Fin n) (Fin n) ℂ)‖ := by
    rw [← CStarRing.norm_star_mul_self, star_one, mul_one]
  have hne : (1 : CStarMatrix (Fin n) (Fin n) ℂ) ≠ 0 := fun h0 ↦ by
    have h00 := congrArg (fun M : CStarMatrix (Fin n) (Fin n) ℂ ↦ M 0 0) h0
    change (1 : ℂ) = 0 at h00
    exact one_ne_zero h00
  have hpos : 0 < ‖(1 : CStarMatrix (Fin n) (Fin n) ℂ)‖ := norm_pos_iff.mpr hne
  nlinarith only [hsq, hpos]

private lemma le_one_of_nonneg_norm_le_one {U : Type*} [CStarAlgebra U] [PartialOrder U]
    [StarOrderedRing U] {x : U} (hx : 0 ≤ x) (hnorm : ‖x‖ ≤ 1) : x ≤ 1 := by
  have h1 := hx.isSelfAdjoint.le_algebraMap_norm_self
  rw [Algebra.algebraMap_eq_smul_one] at h1
  exact h1.trans ((smul_le_smul_of_nonneg_right hnorm zero_le_one).trans_eq (one_smul ℝ 1))

private lemma cuntzSubequiv_of_le_smul_pos {A : Type*} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] {a b : A} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {c : ℝ} (hc : 0 < c) (hab : a ≤ c • b) :
    CStarAlgebra.CuntzSubequiv a b := by
  let z : ℂ := ((Real.sqrt c : ℝ) : ℂ)
  have hz : z ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hc)
  have hnorm_sq : ‖z‖ ^ 2 = c := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg c), Real.sq_sqrt hc.le]
  have hle : a ≤ (‖z‖ ^ 2 : ℝ) • b := hnorm_sq ▸ hab
  exact (CStarAlgebra.CuntzSubequiv.of_le ha hle).trans
    (CStarAlgebra.cuntzEquiv_norm_sq_smul hb hz).subequiv_right

private def invSqrtMaxFun (δ t : ℝ) : ℝ :=
  (Real.sqrt (max t (1 - δ)))⁻¹

private lemma continuous_invSqrtMaxFun {δ : ℝ} (hδ : δ < 1) :
    Continuous (invSqrtMaxFun δ) := by
  refine Continuous.inv₀
    (Real.continuous_sqrt.comp (continuous_id.max continuous_const)) fun t ↦ ?_
  exact ne_of_gt (Real.sqrt_pos.mpr (lt_of_lt_of_le (sub_pos.mpr hδ) (le_max_right t (1 - δ))))

private lemma invSqrtMaxFun_sq_mul_eq_plateau {δ t : ℝ} (hδ : δ < 1) (ht0 : 0 ≤ t) :
    invSqrtMaxFun δ t * t * invSqrtMaxFun δ t = CStarAlgebra.plateauFun (1 - δ) t := by
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ
  have hmax_pos : 0 < max t (1 - δ) := lt_of_lt_of_le h1δ (le_max_right t (1 - δ))
  have hsq : invSqrtMaxFun δ t * t * invSqrtMaxFun δ t = t / max t (1 - δ) := by
    dsimp [invSqrtMaxFun]
    calc (Real.sqrt (max t (1 - δ)))⁻¹ * t * (Real.sqrt (max t (1 - δ)))⁻¹
        = t * ((Real.sqrt (max t (1 - δ)))⁻¹ * (Real.sqrt (max t (1 - δ)))⁻¹) := by ring
      _ = t * (Real.sqrt (max t (1 - δ)) * Real.sqrt (max t (1 - δ)))⁻¹ := by rw [mul_inv]
      _ = t / max t (1 - δ) := by rw [Real.mul_self_sqrt hmax_pos.le, div_eq_mul_inv]
  rw [hsq, CStarAlgebra.plateauFun_apply]
  by_cases hle : t ≤ 1 - δ
  · have hdiv0 : 0 ≤ t / (1 - δ) := div_nonneg ht0 h1δ.le
    have hdiv1 : t / (1 - δ) ≤ 1 := (div_le_one h1δ).mpr hle
    rw [max_eq_right hle, max_eq_left hdiv0, min_eq_left hdiv1]
  · push Not at hle
    have hdiv1 : 1 ≤ t / (1 - δ) := (one_le_div h1δ).mpr hle.le
    rw [max_eq_left hle.le, div_self (lt_of_lt_of_le h1δ hle.le).ne',
      max_eq_left (zero_le_one.trans hdiv1), min_eq_right hdiv1]

private lemma exists_inr_eq_one_sub_sqrt_conj_tz {A : Type*} [NonUnitalCStarAlgebra A]
    (g a : A) :
    ∃ z : A, (z : Unitization ℂ A) =
      CFC.sqrt (1 - (g : Unitization ℂ A)) * (a : Unitization ℂ A) *
        CFC.sqrt (1 - (g : Unitization ℂ A)) := by
  let _ : PartialOrder (Unitization ℂ A) := CStarAlgebra.spectralOrder _
  let _ : StarOrderedRing (Unitization ℂ A) := CStarAlgebra.spectralOrderedRing _
  let w : Unitization ℂ A :=
    CFC.sqrt (1 - (g : Unitization ℂ A)) * (a : Unitization ℂ A) *
      CFC.sqrt (1 - (g : Unitization ℂ A))
  refine ⟨w.toProd.2, ?_⟩
  apply Unitization.ext
  · simp [w]
  · rw [Unitization.snd_inr]

private lemma norm_one_sub_sqrt_le_one_tz {A : Type*} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] {g : A} (hg : 0 ≤ g) (hg1 : ‖g‖ ≤ 1) :
    let _ : PartialOrder (Unitization ℂ A) := CStarAlgebra.spectralOrder _
    let _ : StarOrderedRing (Unitization ℂ A) := CStarAlgebra.spectralOrderedRing _
    0 ≤ (1 : Unitization ℂ A) - (g : Unitization ℂ A) ∧
      ‖(1 : Unitization ℂ A) - (g : Unitization ℂ A)‖ ≤ 1 ∧
      ‖CFC.sqrt ((1 : Unitization ℂ A) - (g : Unitization ℂ A))‖ ≤ 1 := by
  let _ : PartialOrder (Unitization ℂ A) := CStarAlgebra.spectralOrder _
  let _ : StarOrderedRing (Unitization ℂ A) := CStarAlgebra.spectralOrderedRing _
  have hg_le : (g : Unitization ℂ A) ≤ 1 :=
    le_one_of_nonneg_norm_le_one (Unitization.inr_nonneg_iff.mpr hg)
      ((Unitization.norm_inr g).le.trans hg1)
  have h1g_nn : 0 ≤ (1 : Unitization ℂ A) - (g : Unitization ℂ A) := sub_nonneg.mpr hg_le
  have h1g_le : (1 : Unitization ℂ A) - (g : Unitization ℂ A) ≤ 1 :=
    sub_le_self 1 (Unitization.inr_nonneg_iff.mpr hg)
  have h1g_norm : ‖(1 : Unitization ℂ A) - (g : Unitization ℂ A)‖ ≤ 1 :=
    (CStarAlgebra.norm_le_norm_of_le_of_nonneg h1g_le h1g_nn).trans (norm_one_le_one_tz _)
  have hsqrt_norm : ‖CFC.sqrt ((1 : Unitization ℂ A) - (g : Unitization ℂ A))‖ ≤ 1 := by
    have hsq : ‖CFC.sqrt ((1 : Unitization ℂ A) - (g : Unitization ℂ A))‖ ^ 2 ≤ 1 := by
      rw [sq, ← CStarRing.norm_star_mul_self,
        (CFC.sqrt_nonneg _).isSelfAdjoint.star_eq, CFC.sqrt_mul_sqrt_self _ h1g_nn]
      exact h1g_norm
    have h0 := norm_nonneg (CFC.sqrt ((1 : Unitization ℂ A) - (g : Unitization ℂ A)))
    nlinarith only [hsq, h0]
  exact ⟨h1g_nn, h1g_norm, hsqrt_norm⟩

private lemma conj_sub_conj_nonneg_tz {A : Type*} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] {x g : A} (hx : IsSelfAdjoint x)
    (hg : 0 ≤ g) (hg1 : ‖g‖ ≤ 1) :
    0 ≤ x * x - x * g * x := by
  let _ : PartialOrder (Unitization ℂ A) := CStarAlgebra.spectralOrder _
  let _ : StarOrderedRing (Unitization ℂ A) := CStarAlgebra.spectralOrderedRing _
  obtain ⟨h1g_nn, _, _⟩ := norm_one_sub_sqrt_le_one_tz hg hg1
  rw [← Unitization.inr_nonneg_iff]
  have heq : ((x * x - x * g * x : A) : Unitization ℂ A) =
      (x : Unitization ℂ A) * ((1 : Unitization ℂ A) - (g : Unitization ℂ A)) *
        (x : Unitization ℂ A) := by
    rw [Unitization.inr_sub, Unitization.inr_mul, Unitization.inr_mul, Unitization.inr_mul,
      mul_sub, sub_mul, mul_one]
  rw [heq]
  exact (hx.inr ℂ).conjugate_nonneg h1g_nn

private lemma norm_sqrt_le_one_tz {A : Type*} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] {g : A} (hg : 0 ≤ g) (hg1 : ‖g‖ ≤ 1) :
    ‖CFC.sqrt g‖ ≤ 1 := by
  have hsq : ‖CFC.sqrt g‖ ^ 2 ≤ 1 := by
    rw [sq, ← CStarRing.norm_star_mul_self, (CFC.sqrt_nonneg g).isSelfAdjoint.star_eq,
      CFC.sqrt_mul_sqrt_self g hg]
    exact hg1
  have h0 := norm_nonneg (CFC.sqrt g)
  nlinarith only [hsq, h0]

private lemma norm_sqrt_conj_ge_tz {A : Type*} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] {g b : A} (hg : 0 ≤ g) (hg1 : ‖g‖ ≤ 1) :
    ‖g * b * g‖ ≤ ‖CFC.sqrt g * b * CFC.sqrt g‖ := by
  have hsq : g = CFC.sqrt g * CFC.sqrt g := (CFC.sqrt_mul_sqrt_self g hg).symm
  have hsg : ‖CFC.sqrt g‖ ≤ 1 := norm_sqrt_le_one_tz hg hg1
  calc ‖g * b * g‖
      = ‖CFC.sqrt g * (CFC.sqrt g * b * CFC.sqrt g) * CFC.sqrt g‖ := by
        conv_lhs => rw [hsq]
        congr 1; simp only [mul_assoc]
    _ ≤ ‖CFC.sqrt g‖ * ‖CFC.sqrt g * b * CFC.sqrt g‖ * ‖CFC.sqrt g‖ := norm_mul₃_le
    _ ≤ 1 * ‖CFC.sqrt g * b * CFC.sqrt g‖ * 1 := by gcongr
    _ = ‖CFC.sqrt g * b * CFC.sqrt g‖ := by ring

private lemma norm_cutDown_ge_tz {A : Type*} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] {x : A} (hx : 0 ≤ x) {δ : ℝ} (hδ : 0 ≤ δ) :
    ‖x‖ - δ ≤ ‖CStarAlgebra.cutDown δ x‖ := by
  have htri : ‖x‖ ≤ ‖CStarAlgebra.cutDown δ x‖ + ‖CStarAlgebra.cutDown δ x - x‖ := by
    calc ‖x‖ = ‖CStarAlgebra.cutDown δ x - (CStarAlgebra.cutDown δ x - x)‖ := by abel_nf
      _ ≤ ‖CStarAlgebra.cutDown δ x‖ + ‖CStarAlgebra.cutDown δ x - x‖ := norm_sub_le _ _
  have hcd := CStarAlgebra.norm_cutDown_sub_self_le hx hδ
  linarith only [htri, hcd]

private lemma exists_pos_approx_in_subalgebra_tz {A : Type*} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] (B : NonUnitalStarSubalgebra ℂ A) [IsClosed (B : Set A)]
    {x : A} (hx : 0 ≤ x) {δ : ℝ} (happrox : ApproxMemSubalgebra x δ (B : Set A)) :
    ∃ b : B, 0 ≤ b ∧ ‖x - (b : A)‖ < 2 * δ := by
  rw [approxMemSubalgebra_iff] at happrox
  obtain ⟨w, hwB, hxw⟩ := happrox
  let s : A := (1 / 2 : ℝ) • (w + star w)
  have hsB : s ∈ B := by
    change (1 / 2 : ℝ) • (w + star w) ∈ B
    rw [← Complex.coe_smul]; exact B.smul_mem _ (B.add_mem hwB (B.star_mem' hwB))
  have hs_sa : IsSelfAdjoint s := by
    rw [IsSelfAdjoint, star_smul, star_trivial, star_add, star_star, add_comm]
  have hxs : ‖x - s‖ < δ := by
    have heq : x - s = (1 / 2 : ℝ) • (x - w) + (1 / 2 : ℝ) • star (x - w) := by
      dsimp [s]; rw [star_sub, hx.isSelfAdjoint.star_eq, ← smul_add, sub_add_sub_comm, smul_sub]
      rw [show (1 / 2 : ℝ) • (x + x) = x by rw [← two_smul ℝ x, smul_smul]; norm_num]
    rw [heq]
    calc ‖(1 / 2 : ℝ) • (x - w) + (1 / 2 : ℝ) • star (x - w)‖
        ≤ ‖(1 / 2 : ℝ) • (x - w)‖ + ‖(1 / 2 : ℝ) • star (x - w)‖ := norm_add_le _ _
      _ = (1 / 2 : ℝ) * ‖x - w‖ + (1 / 2 : ℝ) * ‖x - w‖ := by
          simp only [norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2), norm_star]
      _ < δ := by linarith only [hxw]
  let bA : A := cfcₙ (fun t : ℝ ↦ max t 0) s
  have hbA_mem : bA ∈ B := cfcₙ_mem (fun t : ℝ ↦ max t 0) hsB
  have hbA_nn : 0 ≤ bA := cfcₙ_nonneg fun _ _ ↦ le_max_right _ _
  have hsbA : ‖s - bA‖ ≤ ‖x - s‖ := by
    have hdiff : s - bA = cfcₙ (fun t : ℝ ↦ t - max t 0) s := by
      dsimp [bA]
      rw [cfcₙ_sub (fun t : ℝ ↦ t) (fun t : ℝ ↦ max t 0) s continuousOn_id rfl
        (continuous_id.max continuous_const).continuousOn (max_self 0), cfcₙ_id' ℝ s hs_sa]
    rw [hdiff]
    refine norm_cfcₙ_le fun t ht ↦ ?_
    by_cases ht0 : 0 ≤ t
    · rw [max_eq_left ht0, sub_self, norm_zero]; exact norm_nonneg _
    · push Not at ht0
      rw [max_eq_right ht0.le, sub_zero, Real.norm_eq_abs, abs_of_neg ht0]
      let _ : PartialOrder (Unitization ℂ A) := CStarAlgebra.spectralOrder _
      let _ : StarOrderedRing (Unitization ℂ A) := CStarAlgebra.spectralOrderedRing _
      have hspec_le : -‖x - s‖ ≤ t := by
        have h1 := ((hx.isSelfAdjoint.sub hs_sa).inr ℂ).le_algebraMap_norm_self
        rw [Algebra.algebraMap_eq_smul_one, Unitization.norm_inr, Unitization.inr_sub] at h1
        have hle_s : -(‖x - s‖ • (1 : Unitization ℂ A)) ≤ (s : Unitization ℂ A) := by
          have hx0 : (0 : Unitization ℂ A) ≤ (x : Unitization ℂ A) :=
            Unitization.inr_nonneg_iff.mpr hx
          have h3 : (x : Unitization ℂ A) - ‖x - s‖ • (1 : Unitization ℂ A) ≤
              (s : Unitization ℂ A) :=
            sub_le_iff_le_add.mpr ((sub_le_iff_le_add.mp h1).trans_eq (add_comm _ _))
          calc -(‖x - s‖ • (1 : Unitization ℂ A))
              = 0 - ‖x - s‖ • (1 : Unitization ℂ A) := (zero_sub _).symm
            _ ≤ (x : Unitization ℂ A) - ‖x - s‖ • (1 : Unitization ℂ A) := sub_le_sub_right hx0 _
            _ ≤ (s : Unitization ℂ A) := h3
        have hspec_s : t ∈ spectrum ℝ (s : Unitization ℂ A) := by
          rwa [← Unitization.quasispectrum_eq_spectrum_inr' ℝ ℂ s]
        have hle_cfc : cfc (fun _ : ℝ ↦ -‖x - s‖) (s : Unitization ℂ A) ≤
            cfc (fun r : ℝ ↦ r) (s : Unitization ℂ A) := by
          rw [cfc_const (-‖x - s‖) _ (hs_sa.inr ℂ), cfc_id' ℝ _ (hs_sa.inr ℂ),
            Algebra.algebraMap_eq_smul_one, neg_smul]
          exact hle_s
        exact (cfc_le_iff (fun _ : ℝ ↦ -‖x - s‖) (fun r : ℝ ↦ r) (s : Unitization ℂ A)
          continuousOn_const continuousOn_id (hs_sa.inr ℂ)).mp hle_cfc t hspec_s
      linarith only [hspec_le]
  refine ⟨⟨bA, hbA_mem⟩, hbA_nn, ?_⟩
  calc ‖x - bA‖ = ‖(x - s) + (s - bA)‖ := by abel_nf
    _ ≤ ‖x - s‖ + ‖s - bA‖ := norm_add_le _ _
    _ ≤ ‖x - s‖ + ‖x - s‖ := add_le_add le_rfl hsbA
    _ < 2 * δ := by linarith only [hxs]

private lemma isEmpty_equiv_complex_of_isNonElementarySimple {A : Type*}
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (hne : IsNonElementarySimple A) : IsEmpty (A ≃⋆ₐ[ℂ] ℂ) := by
  refine ⟨fun e ↦ ?_⟩
  let a : A := e.symm 1
  have ha_nn : 0 ≤ a := by
    have h1 : a = star (e.symm 1) * e.symm 1 := by
      rw [← map_star, ← map_mul, star_one, one_mul]
    rw [h1]
    exact star_mul_self_nonneg _
  have ha_ne : a ≠ 0 := fun h0 ↦ by
    have h1 : (1 : ℂ) = 0 := by simpa [a, h0] using (e.apply_symm_apply 1).symm
    exact one_ne_zero h1
  obtain ⟨b, _, hnot⟩ := hne.2 a ha_nn ha_ne
  apply hnot (e b)
  calc b = e.symm (e b) := (e.symm_apply_apply b).symm
    _ = e.symm (e b • (1 : ℂ)) := by rw [smul_eq_mul, mul_one]
    _ = e b • a := map_smul e.symm (e b) 1

end Helpers

/-! ### Equivalence of Definitions 2.5 and 2.6 on Simple Unital $C^*$-Algebras -/

section UnitalRemark

private lemma unital_to_nonunital_tz {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (hsimp : CStarAlgebra.IsSimpleCStarAlgebra A)
    (hU : IsUnitalTraciallyZAbsorbing A) : IsTraciallyZAbsorbing A := by
  refine ⟨hsimp, hU.1, fun F ε hε a b ha ha_ne hb _ n hn ↦ ?_⟩
  obtain ⟨ψ, hψ_contr, hψ_oz, hsub, hcomm⟩ := hU.2 F ε hε a ha ha_ne n hn
  have h1_nn : (0 : CStarMatrix (Fin n) (Fin n) ℂ) ≤ 1 := by
    have hsq : star (1 : CStarMatrix (Fin n) (Fin n) ℂ) * 1 = 1 := by rw [star_one, mul_one]
    exact hsq ▸ star_mul_self_nonneg 1
  have hψ1_nn : 0 ≤ ψ 1 := map_nonneg ψ h1_nn
  have hψ1_norm : ‖ψ 1‖ ≤ 1 := (hψ_contr 1).trans (norm_one_le_one_tz _)
  have h1_sub_nn : 0 ≤ 1 - ψ 1 := sub_nonneg.mpr (le_one_of_nonneg_norm_le_one hψ1_nn hψ1_norm)
  have hconj_eq : b * b - b * ψ 1 * b = b * (1 - ψ 1) * star b := by
    rw [hb.isSelfAdjoint.star_eq, mul_sub, sub_mul, mul_one]
  have hconj_nn : 0 ≤ b * (1 - ψ 1) * star b := by
    rw [hb.isSelfAdjoint.star_eq]
    exact hb.isSelfAdjoint.conjugate_nonneg h1_sub_nn
  have hcut_sub : CStarAlgebra.CuntzSubequiv
      (CStarAlgebra.cutDown ε (b * b - b * ψ 1 * b)) a := by
    rw [hconj_eq]
    have h1 : CStarAlgebra.CuntzSubequiv
        (CStarAlgebra.cutDown ε (b * (1 - ψ 1) * star b)) (b * (1 - ψ 1) * star b) :=
      CStarAlgebra.CuntzSubequiv.of_le (CStarAlgebra.cutDown_nonneg _ _)
        (CStarAlgebra.cutDown_le_self hconj_nn hε.le)
    have h2 : CStarAlgebra.CuntzSubequiv (b * (1 - ψ 1) * star b) (1 - ψ 1) := by
      simpa only [star_star] using CStarAlgebra.cuntzSubequiv_star_mul_mul (1 - ψ 1) (star b)
    exact (h1.trans h2).trans hsub
  exact ⟨ψ, hψ_contr, hψ_oz, hcut_sub, hcomm⟩

private lemma invSqrtMax_conj_step {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [Nontrivial A] {n : ℕ} {δ : ℝ} (hδ_pos : 0 < δ) (hδ_half : δ ≤ 1 / 2)
    {a : A} (ψ₀ : CStarMatrix (Fin n) (Fin n) ℂ →CP A) (hψ₀_contr : ψ₀.IsContractive)
    (hψ₀_oz : ψ₀.IsOrderZero)
    (hcut₀' : CStarAlgebra.CuntzSubequiv (CStarAlgebra.cutDown δ (1 - ψ₀ 1)) a) :
    ∃ ψ : CStarMatrix (Fin n) (Fin n) ℂ →CP A,
      ψ.IsContractive ∧ ψ.IsOrderZero ∧
        CStarAlgebra.CuntzSubequiv (1 - ψ 1) a ∧
        ∀ x : CStarMatrix (Fin n) (Fin n) ℂ, ‖x‖ = 1 → ‖ψ x - ψ₀ x‖ ≤ 6 * δ := by
  have hδ_lt_one : δ < 1 := lt_of_le_of_lt hδ_half (by norm_num)
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ_lt_one
  let h : A := ψ₀ 1
  have hh_nn : 0 ≤ h := by
    have h1_nn : (0 : CStarMatrix (Fin n) (Fin n) ℂ) ≤ 1 := by
      have hsq : star (1 : CStarMatrix (Fin n) (Fin n) ℂ) * 1 = 1 := by rw [star_one, mul_one]
      exact hsq ▸ star_mul_self_nonneg 1
    exact map_nonneg ψ₀ h1_nn
  have hh_norm : ‖h‖ ≤ 1 := (hψ₀_contr 1).trans (norm_one_le_one_tz _)
  have hfS_cont : Continuous (invSqrtMaxFun δ) := continuous_invSqrtMaxFun hδ_lt_one
  obtain ⟨s, hs_def⟩ : ∃ s : A, s = cfc (invSqrtMaxFun δ) h := ⟨_, rfl⟩
  have hs_nn : 0 ≤ s := by
    rw [hs_def]
    exact cfc_nonneg fun t _ ↦ by dsimp [invSqrtMaxFun]; positivity
  have hs_sa : IsSelfAdjoint s := hs_nn.isSelfAdjoint
  have hs_norm : ‖s‖ ≤ 2 := by
    rw [hs_def]
    refine norm_cfc_le zero_le_two fun t _ ↦ ?_
    dsimp [invSqrtMaxFun]
    have hhalf_le : 1 / 2 ≤ 1 - δ := by linarith only [hδ_half]
    have hmax : 1 / 2 ≤ max t (1 - δ) := hhalf_le.trans (le_max_right _ _)
    have hrt : Real.sqrt (1 / 2) ≤ Real.sqrt (max t (1 - δ)) := Real.sqrt_le_sqrt hmax
    rw [abs_of_nonneg (by positivity)]
    refine (inv_anti₀ (Real.sqrt_pos.mpr (by norm_num)) hrt).trans ?_
    rw [inv_le_comm₀ (Real.sqrt_pos.mpr (by norm_num)) zero_lt_two]
    exact Real.le_sqrt_of_sq_le (by norm_num)
  have hs_sub_one : ‖s - 1‖ ≤ 2 * δ := by
    have h1_cfc : (1 : A) = cfc (fun _ : ℝ ↦ (1 : ℝ)) h := (cfc_one ℝ h).symm
    have hdiff : s - 1 = cfc (fun t : ℝ ↦ invSqrtMaxFun δ t - 1) h := by
      rw [hs_def]
      conv_lhs => rw [h1_cfc]
      exact (cfc_sub (invSqrtMaxFun δ) (fun _ : ℝ ↦ (1 : ℝ)) h
        hfS_cont.continuousOn continuousOn_const).symm
    rw [hdiff]
    refine norm_cfc_le (mul_nonneg zero_le_two hδ_pos.le) fun t ht ↦ ?_
    have ht0 : 0 ≤ t := spectrum_nonneg_of_nonneg hh_nn ht
    have ht1 : t ≤ 1 := by
      have htn := spectrum.norm_le_norm_of_mem ht
      rw [Real.norm_of_nonneg ht0] at htn
      exact htn.trans hh_norm
    have hmax_ge : 1 - δ ≤ max t (1 - δ) := le_max_right t (1 - δ)
    have hmax_le : max t (1 - δ) ≤ 1 := max_le ht1 (by linarith only [hδ_pos])
    have hfS_ge : 1 ≤ invSqrtMaxFun δ t := by
      dsimp [invSqrtMaxFun]
      exact (one_le_inv₀ (Real.sqrt_pos.mpr (lt_of_lt_of_le h1δ hmax_ge))).mpr
        (Real.sqrt_le_one.mpr hmax_le)
    have hfS_le : invSqrtMaxFun δ t ≤ (1 - δ)⁻¹ := by
      dsimp [invSqrtMaxFun]
      refine inv_anti₀ h1δ (Real.le_sqrt_of_sq_le ?_)
      have hsq : (1 - δ) ^ 2 ≤ 1 - δ := by nlinarith only [hδ_pos, hδ_lt_one]
      exact hsq.trans hmax_ge
    rw [Real.norm_of_nonneg (sub_nonneg.mpr hfS_ge)]
    have hinv_le : (1 - δ)⁻¹ - 1 ≤ 2 * δ := by
      rw [sub_le_iff_le_add, inv_le_iff_one_le_mul₀ h1δ]
      nlinarith only [hδ_pos, hδ_half]
    linarith only [hfS_le, hinv_le]
  obtain ⟨ψ, hψ_def⟩ : ∃ ψ : CStarMatrix (Fin n) (Fin n) ℂ →CP A,
      ψ = (CompletelyPositiveMap.conj s).comp ψ₀ := ⟨_, rfl⟩
  have hψ_apply (z : CStarMatrix (Fin n) (Fin n) ℂ) : ψ z = s * ψ₀ z * s := by
    rw [hψ_def]
    change CompletelyPositiveMap.conj s (ψ₀ z) = s * ψ₀ z * s
    rw [CompletelyPositiveMap.conj_apply, hs_sa.star_eq]
  have hs_comm (z : CStarMatrix (Fin n) (Fin n) ℂ) : Commute s (ψ₀ z) := by
    rw [hs_def]
    have hc : Commute h (ψ₀ z) := orderZero_comm_map_one hψ₀_oz z
    exact hc.cfc_real (invSqrtMaxFun δ)
  have hψ1_eq : ψ 1 = cfc (CStarAlgebra.plateauFun (1 - δ)) h := by
    rw [hψ_apply 1]
    change s * h * s = _
    rw [hs_def]
    have hid : h = cfc (fun t : ℝ ↦ t) h := (cfc_id' ℝ h hh_nn.isSelfAdjoint).symm
    have h1 : cfc (invSqrtMaxFun δ) h * h =
        cfc (fun t : ℝ ↦ invSqrtMaxFun δ t * t) h := by
      conv_lhs => enter [2]; rw [hid]
      exact (cfc_mul (invSqrtMaxFun δ) (fun t : ℝ ↦ t) h
        hfS_cont.continuousOn continuousOn_id).symm
    have h2 : cfc (invSqrtMaxFun δ) h * h * cfc (invSqrtMaxFun δ) h =
        cfc (fun t : ℝ ↦ invSqrtMaxFun δ t * t * invSqrtMaxFun δ t) h := by
      rw [h1]
      exact (cfc_mul (fun t : ℝ ↦ invSqrtMaxFun δ t * t) (invSqrtMaxFun δ) h
        (hfS_cont.mul continuous_id).continuousOn hfS_cont.continuousOn).symm
    rw [h2]
    exact cfc_congr fun t ht ↦
      invSqrtMaxFun_sq_mul_eq_plateau hδ_lt_one (spectrum_nonneg_of_nonneg hh_nn ht)
  have hψ1_le_one : ψ 1 ≤ 1 := by
    rw [hψ1_eq]
    have h1_cfc : (1 : A) = cfc (fun _ : ℝ ↦ (1 : ℝ)) h := (cfc_one ℝ h).symm
    conv_rhs => rw [h1_cfc]
    exact cfc_mono (fun t _ ↦ CStarAlgebra.plateauFun_le_one (1 - δ) t)
      (CStarAlgebra.continuous_plateauFun (1 - δ)).continuousOn continuousOn_const
  have hψ_contr : ψ.IsContractive :=
    (CompletelyPositiveMap.isContractive_iff_map_one_le_one ψ).mpr hψ1_le_one
  have hψ_oz : ψ.IsOrderZero := fun e f he hf hef ↦ by
    rw [hψ_apply e, hψ_apply f]
    calc (s * ψ₀ e * s) * (s * ψ₀ f * s)
        = s * ((ψ₀ e * s) * s) * ψ₀ f * s := by noncomm_ring
      _ = s * ((s * ψ₀ e) * s) * ψ₀ f * s := by rw [(hs_comm e).symm.eq]
      _ = s * (s * (ψ₀ e * s)) * ψ₀ f * s := by simp only [mul_assoc]
      _ = s * (s * (s * ψ₀ e)) * ψ₀ f * s := by rw [(hs_comm e).symm.eq]
      _ = (s * s * s) * (ψ₀ e * ψ₀ f) * s := by noncomm_ring
      _ = 0 := by rw [hψ₀_oz e f he hf hef, mul_zero, zero_mul]
  have h1_sub_ψ1 : CStarAlgebra.CuntzSubequiv (1 - ψ 1) a := by
    have h1_cfc : (1 : A) = cfc (fun _ : ℝ ↦ (1 : ℝ)) h := (cfc_one ℝ h).symm
    have h1_sub_eq : 1 - ψ 1 = (1 / (1 - δ)) • CStarAlgebra.cutDown δ (1 - h) := by
      have h1h_cfc : 1 - h = cfc (fun t : ℝ ↦ 1 - t) h := by
        have hsub := cfc_sub (fun _ : ℝ ↦ (1 : ℝ)) (fun t : ℝ ↦ t) h
          continuousOn_const continuousOn_id
        rw [← h1_cfc, cfc_id' ℝ h hh_nn.isSelfAdjoint] at hsub
        exact hsub.symm
      have hcut_eq : CStarAlgebra.cutDown δ (1 - h) =
          cfc (fun t : ℝ ↦ CStarAlgebra.cutFun δ (1 - t)) h := by
        rw [CStarAlgebra.cutDown_def,
          cfcₙ_eq_cfc (f := CStarAlgebra.cutFun δ) (a := 1 - h)
            (CStarAlgebra.continuous_cutFun δ).continuousOn
            (CStarAlgebra.cutFun_zero_of_nonneg hδ_pos.le),
          h1h_cfc]
        exact (cfc_comp (CStarAlgebra.cutFun δ) (fun t : ℝ ↦ 1 - t) h
          (hg := (CStarAlgebra.continuous_cutFun δ).continuousOn)
          (hf := (by fun_prop : ContinuousOn (fun t : ℝ ↦ 1 - t) (spectrum ℝ h)))
          (ha := hh_nn.isSelfAdjoint)).symm
      have hcont_comp : ContinuousOn (fun t : ℝ ↦ CStarAlgebra.cutFun δ (1 - t))
          (spectrum ℝ h) :=
        ((CStarAlgebra.continuous_cutFun δ).comp
          (continuous_const.sub continuous_id)).continuousOn
      rw [hcut_eq, ← cfc_const_mul (1 / (1 - δ)) _ h hcont_comp, hψ1_eq, h1_cfc,
        ← cfc_sub (fun _ : ℝ ↦ (1 : ℝ)) (CStarAlgebra.plateauFun (1 - δ)) h
          continuousOn_const (CStarAlgebra.continuous_plateauFun (1 - δ)).continuousOn]
      refine cfc_congr fun t ht ↦ ?_
      have ht0 : 0 ≤ t := spectrum_nonneg_of_nonneg hh_nn ht
      rw [CStarAlgebra.plateauFun_apply, CStarAlgebra.cutFun_apply]
      by_cases hle : t ≤ 1 - δ
      · have hdiv0 : 0 ≤ t / (1 - δ) := div_nonneg ht0 h1δ.le
        have hdiv1 : t / (1 - δ) ≤ 1 := (div_le_one h1δ).mpr hle
        rw [max_eq_left hdiv0, min_eq_left hdiv1, max_eq_left (by linarith only [hle])]
        field_simp; ring
      · push Not at hle
        have hdiv1 : 1 ≤ t / (1 - δ) := (one_le_div h1δ).mpr hle.le
        rw [max_eq_left (zero_le_one.trans hdiv1), min_eq_right hdiv1,
          max_eq_right (by linarith only [hle])]
        ring
    have h1ψ_nn : 0 ≤ 1 - ψ 1 := sub_nonneg.mpr hψ1_le_one
    have hcut_nn : 0 ≤ CStarAlgebra.cutDown δ (1 - h) := CStarAlgebra.cutDown_nonneg δ (1 - h)
    have hle_smul : 1 - ψ 1 ≤ (1 / (1 - δ) + 1) • CStarAlgebra.cutDown δ (1 - h) := by
      rw [h1_sub_eq, add_smul, one_smul]
      exact le_add_of_nonneg_right hcut_nn
    exact (cuntzSubequiv_of_le_smul_pos h1ψ_nn hcut_nn (by positivity) hle_smul).trans hcut₀'
  refine ⟨ψ, hψ_contr, hψ_oz, h1_sub_ψ1, fun x hx_norm ↦ ?_⟩
  have hψ0x_norm : ‖ψ₀ x‖ ≤ 1 := (hψ₀_contr x).trans hx_norm.le
  rw [hψ_apply x,
    show s * ψ₀ x * s - ψ₀ x = (s - 1) * ψ₀ x * s + ψ₀ x * (s - 1) by noncomm_ring]
  calc ‖(s - 1) * ψ₀ x * s + ψ₀ x * (s - 1)‖
      ≤ ‖(s - 1) * ψ₀ x * s‖ + ‖ψ₀ x * (s - 1)‖ := norm_add_le _ _
    _ ≤ ‖s - 1‖ * ‖ψ₀ x‖ * ‖s‖ + ‖ψ₀ x‖ * ‖s - 1‖ :=
        add_le_add norm_mul₃_le (norm_mul_le _ _)
    _ ≤ (2 * δ) * 1 * 2 + 1 * (2 * δ) := by gcongr
    _ = 6 * δ := by ring

private lemma nonunital_to_unital_tz {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (hsimp : CStarAlgebra.IsSimpleCStarAlgebra A)
    (hT : IsTraciallyZAbsorbing A) : IsUnitalTraciallyZAbsorbing A := by
  have _ : Nontrivial A := hsimp.1
  refine ⟨hT.2.1, fun F ε hε a ha ha_ne n hn ↦ ?_⟩
  obtain ⟨M, hM_def⟩ : ∃ M : ℝ, M = (∑ y ∈ F, ‖y‖) + 1 := ⟨_, rfl⟩
  have hM_ge_one : 1 ≤ M := by
    rw [hM_def]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_ge_one
  have hy_le_M : ∀ y ∈ F, ‖y‖ ≤ M := fun y hy ↦ by
    rw [hM_def]
    exact (Finset.single_le_sum (fun z _ ↦ norm_nonneg z) hy).trans
      (le_add_of_nonneg_right zero_le_one)
  obtain ⟨δ, hδ_def⟩ : ∃ δ : ℝ, δ = min (1 / 2) (ε / (16 * M)) := ⟨_, rfl⟩
  have hδ_pos : 0 < δ := by rw [hδ_def]; exact lt_min (by norm_num) (div_pos hε (by positivity))
  have hδ_half : δ ≤ 1 / 2 := by rw [hδ_def]; exact min_le_left _ _
  have hδ_bound : 16 * M * δ ≤ ε := by
    rw [hδ_def]
    exact (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans_eq
      (mul_div_cancel₀ ε (by positivity))
  obtain ⟨ψ₀, hψ₀_contr, hψ₀_oz, hcut₀, hcomm₀⟩ :=
    hT.2.2 F δ hδ_pos a 1 ha ha_ne zero_le_one one_ne_zero n hn
  have hcut₀' : CStarAlgebra.CuntzSubequiv (CStarAlgebra.cutDown δ (1 - ψ₀ 1)) a := by
    simpa only [one_mul, mul_one] using hcut₀
  obtain ⟨ψ, hψ_contr, hψ_oz, h1_sub_ψ1, hψ_diff_all⟩ :=
    invSqrtMax_conj_step hδ_pos hδ_half ψ₀ hψ₀_contr hψ₀_oz hcut₀'
  refine ⟨ψ, hψ_contr, hψ_oz, h1_sub_ψ1, fun x hx_norm y hy ↦ ?_⟩
  have hψ_diff : ‖ψ x - ψ₀ x‖ ≤ 6 * δ := hψ_diff_all x hx_norm
  have hyM : ‖y‖ ≤ M := hy_le_M y hy
  have hc0 : ‖ψ₀ x * y - y * ψ₀ x‖ < δ := hcomm₀ x hx_norm y hy
  rw [show ψ x * y - y * ψ x =
      (ψ x - ψ₀ x) * y + (ψ₀ x * y - y * ψ₀ x) + y * (ψ₀ x - ψ x) by noncomm_ring]
  calc ‖(ψ x - ψ₀ x) * y + (ψ₀ x * y - y * ψ₀ x) + y * (ψ₀ x - ψ x)‖
      ≤ ‖(ψ x - ψ₀ x) * y‖ + ‖ψ₀ x * y - y * ψ₀ x‖ + ‖y * (ψ₀ x - ψ x)‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ ‖ψ x - ψ₀ x‖ * ‖y‖ + ‖ψ₀ x * y - y * ψ₀ x‖ + ‖y‖ * ‖ψ₀ x - ψ x‖ :=
        add_le_add (add_le_add (norm_mul_le _ _) le_rfl) (norm_mul_le _ _)
    _ < (6 * δ) * M + δ + M * (6 * δ) := by
        rw [norm_sub_rev (ψ₀ x) (ψ x)]
        have h6δ : 0 ≤ 6 * δ := mul_nonneg (by norm_num) hδ_pos.le
        have h1 : ‖ψ x - ψ₀ x‖ * ‖y‖ ≤ (6 * δ) * M :=
          mul_le_mul hψ_diff hyM (norm_nonneg _) h6δ
        have h2 : ‖y‖ * ‖ψ x - ψ₀ x‖ ≤ M * (6 * δ) :=
          mul_le_mul hyM hψ_diff (norm_nonneg _) hM_pos.le
        linarith only [h1, h2, hc0]
    _ ≤ 16 * M * δ := by nlinarith only [hδ_pos, hM_ge_one]
    _ ≤ ε := hδ_bound

/-- **Remark after Definition 2.6 (`\label{def:2.6}`, line 259)**: if $A$ is a simple unital
$C^*$-algebra, then unital tracial $\mathcal{Z}$-absorption is equivalent to
tracial $\mathcal{Z}$-absorption. -/
theorem isUnitalTraciallyZAbsorbing_iff_isTraciallyZAbsorbing (A : Type*)
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (hsimp : CStarAlgebra.IsSimpleCStarAlgebra A) :
    IsUnitalTraciallyZAbsorbing A ↔ IsTraciallyZAbsorbing A :=
  ⟨unital_to_nonunital_tz hsimp, nonunital_to_unital_tz hsimp⟩

end UnitalRemark

/-! ### Private Steps for Theorem 3.1 -/

section MainSteps

private lemma tz_cutDown_cuntzSubequiv_step {A : Type u} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] (B : NonUnitalStarSubalgebra ℂ A) [IsClosed (B : Set A)]
    {n : ℕ} (hn : 1 ≤ n) {ε ε₀ ε' δ_B : ℝ} (hε : 0 < ε) (hε₀ : 0 < ε₀) (hε' : 0 < ε')
    (hδ_B : 0 < δ_B) (hε₀_le_quarter : ε₀ ≤ ε / 4) (hε'_le_ε₀ : ε' ≤ ε₀ / 4)
    {a b_target b' b'' g sg : A} (ha : 0 ≤ a) (ha_ne : a ≠ 0)
    (hb'_nn : 0 ≤ b') (hb''_nn : 0 ≤ b'') (hb'_orth : b' * b'' = 0)
    (hb'_add_sub : CStarAlgebra.CuntzSubequiv (b' + b'') b_target)
    (hg_nn : 0 ≤ g) (hg_norm : ‖g‖ ≤ 1)
    (hsg_mem : sg ∈ B) (hsg_nn : 0 ≤ sg) (hsg_sq : sg * sg = g)
    (hδ_B_le_a : δ_B ≤ ε₀ / (2 * (‖a‖ ^ 2 + 1)))
    (hcut_a_b' : CStarAlgebra.CuntzSubequiv (CStarAlgebra.cutDown ε' (a * a - a * g * a)) b')
    (b''' : B) (hb'''_nn : 0 ≤ b''') (hb'''_dist : ‖sg * b'' * sg - (b''' : A)‖ < ε₀ / 2)
    (ψ₀ : CStarMatrix (Fin n) (Fin n) ℂ →CP B) (hψ₀_contr : ψ₀.IsContractive)
    (hψ₀_cut : CStarAlgebra.CuntzSubequiv
      (CStarAlgebra.cutDown δ_B (⟨sg, hsg_mem⟩ * ⟨sg, hsg_mem⟩ -
        ⟨sg, hsg_mem⟩ * ψ₀ 1 * ⟨sg, hsg_mem⟩))
      (CStarAlgebra.cutDown ε₀ b'''))
    (ψ : CStarMatrix (Fin n) (Fin n) ℂ →CP A) (hψ_contr : ψ.IsContractive)
    (hψ1_close : ‖ψ 1 - sg * (ψ₀ 1 : A) * sg‖ < ε₀ / (‖a‖ ^ 2 + 1)) :
    CStarAlgebra.CuntzSubequiv (CStarAlgebra.cutDown ε (a * a - a * ψ 1 * a)) b_target := by
  let valHom : B →⋆ₙₐ[ℂ] A :=
    { toFun := Subtype.val
      map_mul' _ _ := rfl
      map_zero' := rfl
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      map_star' _ := rfl }
  have h1_norm_Mn : ‖(1 : CStarMatrix (Fin n) (Fin n) ℂ)‖ = 1 := cstarMatrix_norm_one_tz n hn
  have h1_nn : (0 : CStarMatrix (Fin n) (Fin n) ℂ) ≤ 1 := by
    have hsq : star (1 : CStarMatrix (Fin n) (Fin n) ℂ) * 1 = 1 := by rw [star_one, mul_one]
    exact hsq ▸ star_mul_self_nonneg 1
  have ha_sq_pos : 0 < ‖a‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr ha_ne)
  let u₁ : A := a * a - a * g * a
  let d_mid : A := g - sg * (ψ₀ 1 : A) * sg
  let u₂ : A := a * g * a - a * (sg * (ψ₀ 1 : A) * sg) * a
  have hu₁_nn : 0 ≤ u₁ := conj_sub_conj_nonneg_tz ha.isSelfAdjoint hg_nn hg_norm
  have hd_mid_nn : 0 ≤ d_mid := by
    change 0 ≤ g - sg * (ψ₀ 1 : A) * sg
    rw [← hsg_sq]
    exact conj_sub_conj_nonneg_tz hsg_nn.isSelfAdjoint (map_nonneg ψ₀ h1_nn)
      ((hψ₀_contr 1).trans h1_norm_Mn.le)
  have hu₂_eq : u₂ = a * d_mid * star a := by
    dsimp [u₂, d_mid]; rw [ha.isSelfAdjoint.star_eq, mul_sub, sub_mul]
  have hu₂_nn : 0 ≤ u₂ := by
    rw [hu₂_eq, ha.isSelfAdjoint.star_eq]
    exact ha.isSelfAdjoint.conjugate_nonneg hd_mid_nn
  have hx_nn : 0 ≤ a * a - a * ψ 1 * a :=
    conj_sub_conj_nonneg_tz ha.isSelfAdjoint (map_nonneg ψ h1_nn)
      ((hψ_contr 1).trans h1_norm_Mn.le)
  have hnorm_split : ‖(a * a - a * ψ 1 * a) - (u₁ + u₂)‖ < ε₀ := by
    have hd : (a * a - a * ψ 1 * a) - (u₁ + u₂) =
        a * (sg * (ψ₀ 1 : A) * sg - ψ 1) * a := by
      dsimp [u₁, u₂]; noncomm_ring
    rw [hd]
    calc ‖a * (sg * (ψ₀ 1 : A) * sg - ψ 1) * a‖
        ≤ ‖a‖ * ‖sg * (ψ₀ 1 : A) * sg - ψ 1‖ * ‖a‖ := norm_mul₃_le
      _ = ‖a‖ ^ 2 * ‖ψ 1 - sg * (ψ₀ 1 : A) * sg‖ := by rw [norm_sub_rev]; ring
      _ < ‖a‖ ^ 2 * (ε₀ / (‖a‖ ^ 2 + 1)) := mul_lt_mul_of_pos_left hψ1_close ha_sq_pos
      _ = (‖a‖ ^ 2 / (‖a‖ ^ 2 + 1)) * ε₀ := by ring
      _ < 1 * ε₀ := mul_lt_mul_of_pos_right
          ((div_lt_one (by positivity)).mpr (lt_add_of_pos_right (‖a‖ ^ 2) zero_lt_one)) hε₀
      _ = ε₀ := one_mul ε₀
  have hstep_sum : CStarAlgebra.CuntzSubequiv
      (CStarAlgebra.cutDown ε (a * a - a * ψ 1 * a))
      (CStarAlgebra.cutDown ε₀ u₁ + CStarAlgebra.cutDown ε₀ u₂) :=
    cuntzSubequiv_cutDown_add_of_norm_sub_lt hx_nn hu₁_nn hu₂_nn hε₀.le hε₀.le hε₀
      hnorm_split (by linarith only [hε₀_le_quarter, hε])
  have hu₁_sub : CStarAlgebra.CuntzSubequiv (CStarAlgebra.cutDown ε₀ u₁) b' := by
    refine (CStarAlgebra.CuntzSubequiv.of_le (CStarAlgebra.cutDown_nonneg _ _) ?_).trans hcut_a_b'
    rw [CStarAlgebra.cutDown_def, CStarAlgebra.cutDown_def]
    refine cfcₙ_mono (fun t _ ↦ ?_)
      (CStarAlgebra.continuous_cutFun ε₀).continuousOn
      (CStarAlgebra.continuous_cutFun ε').continuousOn
      (CStarAlgebra.cutFun_zero_of_nonneg hε₀.le)
      (CStarAlgebra.cutFun_zero_of_nonneg hε'.le)
    rw [CStarAlgebra.cutFun_apply, CStarAlgebra.cutFun_apply]
    exact max_le_max_right 0 (by linarith only [hε'_le_ε₀, hε₀])
  have hu₂_sub : CStarAlgebra.CuntzSubequiv (CStarAlgebra.cutDown ε₀ u₂) b'' := by
    rw [hu₂_eq]
    have hconj := cutDown_conj_cuntzSubequiv ha_ne hd_mid_nn hε₀
    have hcut_le : CStarAlgebra.cutDown (ε₀ / ‖a‖ ^ 2) d_mid ≤
        CStarAlgebra.cutDown δ_B d_mid := by
      have hle_thr : δ_B ≤ ε₀ / ‖a‖ ^ 2 :=
        hδ_B_le_a.trans
          (div_le_div_of_nonneg_left hε₀.le ha_sq_pos (by linarith only [ha_sq_pos]))
      rw [CStarAlgebra.cutDown_def, CStarAlgebra.cutDown_def]
      refine cfcₙ_mono (fun t _ ↦ ?_)
        (CStarAlgebra.continuous_cutFun (ε₀ / ‖a‖ ^ 2)).continuousOn
        (CStarAlgebra.continuous_cutFun δ_B).continuousOn
        (CStarAlgebra.cutFun_zero_of_nonneg (by positivity))
        (CStarAlgebra.cutFun_zero_of_nonneg hδ_B.le)
      rw [CStarAlgebra.cutFun_apply, CStarAlgebra.cutFun_apply]
      exact max_le_max_right 0 (by linarith only [hle_thr])
    let sgB : B := ⟨sg, hsg_mem⟩
    let b'''Cut : B := CStarAlgebra.cutDown ε₀ b'''
    have hB_map : CStarAlgebra.CuntzSubequiv (CStarAlgebra.cutDown δ_B d_mid) (b'''Cut : A) := by
      have hd_coe : valHom (CStarAlgebra.cutDown δ_B (sgB * sgB - sgB * ψ₀ 1 * sgB)) =
          CStarAlgebra.cutDown δ_B d_mid := by
        have hval_eq : valHom (sgB * sgB - sgB * ψ₀ 1 * sgB) = d_mid := by
          change sg * sg - sg * (ψ₀ 1 : A) * sg = d_mid
          rw [hsg_sq]
        have hsa_val : IsSelfAdjoint (valHom (sgB * sgB - sgB * ψ₀ 1 * sgB)) :=
          hval_eq.symm ▸ hd_mid_nn.isSelfAdjoint
        have hsa_B : IsSelfAdjoint (sgB * sgB - sgB * ψ₀ 1 * sgB) := by
          apply Subtype.ext
          exact hsa_val.star_eq
        rw [CStarAlgebra.cutDown_def, CStarAlgebra.cutDown_def]
        exact (NonUnitalStarAlgHom.map_cfcₙ (R := ℝ) valHom (CStarAlgebra.cutFun δ_B)
          (sgB * sgB - sgB * ψ₀ 1 * sgB)
          (CStarAlgebra.continuous_cutFun _).continuousOn
          (CStarAlgebra.cutFun_zero_of_nonneg hδ_B.le)
          continuous_subtype_val hsa_B hsa_val).trans (by rw [hval_eq])
      rw [← hd_coe]
      exact hψ₀_cut.map valHom
    have hb'''Cut_coe : (b'''Cut : A) = CStarAlgebra.cutDown ε₀ (b''' : A) := by
      dsimp [b'''Cut]
      rw [CStarAlgebra.cutDown_def, CStarAlgebra.cutDown_def]
      exact NonUnitalStarAlgHom.map_cfcₙ (R := ℝ) valHom (CStarAlgebra.cutFun ε₀) b'''
        (CStarAlgebra.continuous_cutFun _).continuousOn
        (CStarAlgebra.cutFun_zero_of_nonneg hε₀.le)
        continuous_subtype_val hb'''_nn.isSelfAdjoint
        (show IsSelfAdjoint (valHom b''') from congrArg Subtype.val hb'''_nn.isSelfAdjoint.star_eq)
    have hb'''_sub_b'' : CStarAlgebra.CuntzSubequiv (b'''Cut : A) b'' := by
      rw [hb'''Cut_coe]
      have hc1 : CStarAlgebra.CuntzSubequiv (CStarAlgebra.cutDown ε₀ (b''' : A))
          (sg * b'' * sg) :=
        cutDown_cuntzSubequiv_of_norm_lt (show (0 : A) ≤ (b''' : A) from hb'''_nn)
          (hsg_nn.isSelfAdjoint.conjugate_nonneg hb''_nn)
          (by rw [norm_sub_rev]; linarith only [hb'''_dist, hε₀])
      have hc2 : CStarAlgebra.CuntzSubequiv (sg * b'' * sg) b'' := by
        simpa only [hsg_nn.isSelfAdjoint.star_eq] using
          CStarAlgebra.cuntzSubequiv_star_mul_mul b'' sg
      exact hc1.trans hc2
    exact (hconj.1.trans hconj.2).trans
      (((CStarAlgebra.CuntzSubequiv.of_le (CStarAlgebra.cutDown_nonneg _ _) hcut_le).trans
        hB_map).trans hb'''_sub_b'')
  exact (hstep_sum.trans
    (cuntzSubequiv_add_of_mul_eq_zero hb'_nn hb''_nn hb'_orth hu₁_sub hu₂_sub)).trans
    hb'_add_sub

private lemma tz_comm_y'_step {A : Type u} [NonUnitalCStarAlgebra A]
    {g sg y y' w w₀ : A} {M ε₀ ε' δ_B τ : ℝ}
    (hM_pos : 0 < M) (hε₀ : 0 < ε₀) (hε₀_le_one : ε₀ ≤ 1) (hδ_B : 0 < δ_B) (hτ : 0 < τ)
    (hε'_le_ε₀ : ε' ≤ ε₀ / 4) (hτ_le_ε₀ : τ ≤ ε₀) (hδ_B_le_ε₀ : δ_B ≤ ε₀)
    (hg_norm : ‖g‖ ≤ 1) (hsg_norm : ‖sg‖ ≤ 1) (hsg_sq : sg * sg = g)
    (hyM : ‖y‖ ≤ M) (hw₀_norm : ‖w₀‖ ≤ 1)
    (hy'_sg : ‖sg * y * sg - y'‖ < ε₀ / 2) (hcomm_gy : ‖y * g - g * y‖ < ε')
    (hψ_right : ‖w₀ * g - w‖ < τ) (hψ0_comm_g : ‖w₀ * g - g * w₀‖ < δ_B)
    (hψ0_comm_y' : ‖w₀ * y' - y' * w₀‖ < δ_B) :
    ‖w * y' - y' * w‖ < 8 * (M + 1) * ε₀ := by
  have hM1_pos : 0 ≤ M + 1 := by linarith only [hM_pos]
  have hy'_norm : ‖y'‖ ≤ M + 1 := by
    have hsg_y : ‖sg * y * sg‖ ≤ M := by
      calc ‖sg * y * sg‖ ≤ ‖sg‖ * ‖y‖ * ‖sg‖ := norm_mul₃_le
        _ ≤ 1 * M * 1 := by gcongr
        _ = M := by ring
    have htri : ‖y'‖ ≤ ‖sg * y * sg‖ + ‖sg * y * sg - y'‖ := by
      calc ‖y'‖ = ‖sg * y * sg - (sg * y * sg - y')‖ := by abel_nf
        _ ≤ ‖sg * y * sg‖ + ‖sg * y * sg - y'‖ := norm_sub_le _ _
    linarith only [hsg_y, htri, hy'_sg, hε₀_le_one]
  have hψ_left : ‖g * w₀ - w‖ < δ_B + τ := by
    calc ‖g * w₀ - w‖ = ‖(g * w₀ - w₀ * g) + (w₀ * g - w)‖ := by abel_nf
      _ ≤ ‖g * w₀ - w₀ * g‖ + ‖w₀ * g - w‖ := norm_add_le _ _
      _ < δ_B + τ := by rw [norm_sub_rev (g * w₀)]; exact add_lt_add hψ0_comm_g hψ_right
  have hgy'_comm : ‖g * y' - y' * g‖ < 2 * ε₀ := by
    have hsplit : g * y' - y' * g =
        g * (y' - sg * y * sg) + sg * (g * y - y * g) * sg + (sg * y * sg - y') * g := by
      have hgsg : g * (sg * y * sg) = sg * (g * y) * sg := by
        rw [← hsg_sq]; simp only [mul_assoc]
      have hsgg : (sg * y * sg) * g = sg * (y * g) * sg := by
        rw [← hsg_sq]; simp only [mul_assoc]
      rw [mul_sub, sub_mul, hgsg, hsgg, mul_sub, sub_mul]
      abel
    rw [hsplit]
    have hd1 : ‖y' - sg * y * sg‖ < ε₀ / 2 := by rw [norm_sub_rev]; exact hy'_sg
    have t1 : ‖g * (y' - sg * y * sg)‖ < ε₀ / 2 :=
      (norm_mul_le _ _).trans_lt
        ((mul_le_mul_of_nonneg_right hg_norm (norm_nonneg _)).trans_lt (by linarith only [hd1]))
    have t2 : ‖sg * (g * y - y * g) * sg‖ < ε' := by
      have hc : ‖g * y - y * g‖ < ε' := by rw [norm_sub_rev]; exact hcomm_gy
      have hm1 : ‖sg‖ * ‖g * y - y * g‖ ≤ 1 * ‖g * y - y * g‖ :=
        mul_le_mul_of_nonneg_right hsg_norm (norm_nonneg _)
      have hm2 : ‖sg‖ * ‖g * y - y * g‖ * ‖sg‖ ≤ (1 * ‖g * y - y * g‖) * 1 :=
        mul_le_mul hm1 hsg_norm (norm_nonneg _) (mul_nonneg zero_le_one (norm_nonneg _))
      exact norm_mul₃_le.trans_lt (hm2.trans_lt (by linarith only [hc]))
    have t3 : ‖(sg * y * sg - y') * g‖ < ε₀ / 2 :=
      (norm_mul_le _ _).trans_lt
        ((mul_le_mul_of_nonneg_left hg_norm (norm_nonneg _)).trans_lt (by linarith only [hy'_sg]))
    have htri3 := (norm_add_le (g * (y' - sg * y * sg) + sg * (g * y - y * g) * sg)
      ((sg * y * sg - y') * g)).trans (add_le_add (norm_add_le _ _) le_rfl)
    linarith only [htri3, t1, t2, t3, hε'_le_ε₀, hε₀]
  have hsplit : w * y' - y' * w =
      (w - w₀ * g) * y' + (w₀ * g - g * w₀) * y' + g * (w₀ * y' - y' * w₀) +
      (g * y' - y' * g) * w₀ + y' * (g * w₀ - w) := by noncomm_ring
  rw [hsplit]
  have s1 : ‖(w - w₀ * g) * y'‖ ≤ ε₀ * (M + 1) := by
    have hw : ‖w - w₀ * g‖ < τ := by rw [norm_sub_rev]; exact hψ_right
    exact ((norm_mul_le _ _).trans (mul_le_mul hw.le hy'_norm (norm_nonneg _) hτ.le)).trans
      (mul_le_mul_of_nonneg_right hτ_le_ε₀ hM1_pos)
  have s2 : ‖(w₀ * g - g * w₀) * y'‖ ≤ ε₀ * (M + 1) :=
    ((norm_mul_le _ _).trans (mul_le_mul hψ0_comm_g.le hy'_norm (norm_nonneg _) hδ_B.le)).trans
      (mul_le_mul_of_nonneg_right hδ_B_le_ε₀ hM1_pos)
  have s3 : ‖g * (w₀ * y' - y' * w₀)‖ ≤ ε₀ :=
    ((norm_mul_le _ _).trans
      ((mul_le_mul hg_norm hψ0_comm_y'.le (norm_nonneg _) zero_le_one).trans_eq (one_mul _))).trans
      hδ_B_le_ε₀
  have s4 : ‖(g * y' - y' * g) * w₀‖ ≤ 2 * ε₀ :=
    (norm_mul_le _ _).trans
      ((mul_le_mul hgy'_comm.le hw₀_norm (norm_nonneg _) (by positivity)).trans_eq (mul_one _))
  have s5 : ‖y' * (g * w₀ - w)‖ ≤ (M + 1) * (2 * ε₀) :=
    ((norm_mul_le _ _).trans
      (mul_le_mul hy'_norm hψ_left.le (norm_nonneg _) hM1_pos)).trans
      (mul_le_mul_of_nonneg_left (by linarith only [hδ_B_le_ε₀, hτ_le_ε₀]) hM1_pos)
  let S₁ := (w - w₀ * g) * y'
  let S₂ := (w₀ * g - g * w₀) * y'
  let S₃ := g * (w₀ * y' - y' * w₀)
  let S₄ := (g * y' - y' * g) * w₀
  let S₅ := y' * (g * w₀ - w)
  have htri : ‖S₁ + S₂ + S₃ + S₄ + S₅‖ ≤ ‖S₁‖ + ‖S₂‖ + ‖S₃‖ + ‖S₄‖ + ‖S₅‖ :=
    (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)) le_rfl)
  change ‖S₁ + S₂ + S₃ + S₄ + S₅‖ < 8 * (M + 1) * ε₀
  change ‖S₁‖ ≤ _ at s1; change ‖S₂‖ ≤ _ at s2; change ‖S₃‖ ≤ _ at s3
  change ‖S₄‖ ≤ _ at s4; change ‖S₅‖ ≤ _ at s5
  have hMε₀ : 0 < M * ε₀ := mul_pos hM_pos hε₀
  have heq1 : ε₀ * (M + 1) = M * ε₀ + ε₀ := by ring
  have heq2 : (M + 1) * (2 * ε₀) = 2 * (M * ε₀) + 2 * ε₀ := by ring
  have heq3 : 8 * (M + 1) * ε₀ = 8 * (M * ε₀) + 8 * ε₀ := by ring
  linarith only [htri, s1, s2, s3, s4, s5, hMε₀, hε₀, heq1, heq2, heq3]

private lemma tz_s1g_decomp_and_comm_step {A : Type u} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] {g sg y y' w w₀ : A} {M ε₀ η δ₂ δ_B τ : ℝ}
    (hM_pos : 0 < M) (hM_ge_one : 1 ≤ M) (hε₀ : 0 < ε₀) (hη : 0 < η)
    (hδ_B : 0 < δ_B) (hτ : 0 < τ)
    (hη_le_ε₀ : η ≤ ε₀ / 8) (hτ_le_ε₀ : τ ≤ ε₀) (hδ_B_le_ε₀ : δ_B ≤ ε₀)
    (hcomm_1sub : ∀ {U : Type u} [CStarAlgebra U] [PartialOrder U] [StarOrderedRing U] {g x : U},
      IsSelfAdjoint g → ‖g‖ ≤ M → ‖x‖ ≤ M → ‖g * x - x * g‖ < δ₂ →
      ‖cfc (fun t : ℝ ↦ Real.sqrt (1 - t)) g * x - x * cfc (fun t : ℝ ↦ Real.sqrt (1 - t)) g‖ < η)
    (hg_nn : 0 ≤ g) (hg_norm : ‖g‖ ≤ 1) (hsg_norm : ‖sg‖ ≤ 1) (hsg_sq : sg * sg = g)
    (hyM : ‖y‖ ≤ M) (hw_norm : ‖w‖ ≤ 1) (hw₀_norm : ‖w₀‖ ≤ 1)
    (hgy_δ₂ : ‖y * g - g * y‖ < δ₂) (hcomm_sg_y : ‖sg * y - y * sg‖ < η)
    (hy'_sg : ‖sg * y * sg - y'‖ < ε₀ / 2)
    (hy'_gx : ‖g * y - y'‖ < ε₀) (hy'_xg : ‖y * g - y'‖ < ε₀)
    (hψ_right : ‖w₀ * g - w‖ < τ) (hψ0_comm_g : ‖w₀ * g - g * w₀‖ < δ_B)
    (hψ0_comm_y' : ‖w₀ * y' - y' * w₀‖ < δ_B) :
    ∃ y_rem : A, ‖y - (y' + y_rem)‖ < ε₀ ∧ ‖w * y_rem - y_rem * w‖ < 12 * (M + 1) * ε₀ := by
  let _ : PartialOrder (Unitization ℂ A) := CStarAlgebra.spectralOrder _
  let _ : StarOrderedRing (Unitization ℂ A) := CStarAlgebra.spectralOrderedRing _
  obtain ⟨h1g_nn, h1g_norm, h1g_sqrt_norm⟩ := norm_one_sub_sqrt_le_one_tz hg_nn hg_norm
  let s1g : Unitization ℂ A := CFC.sqrt ((1 : Unitization ℂ A) - (g : Unitization ℂ A))
  have hs1g_sq : s1g * s1g = 1 - (g : Unitization ℂ A) := CFC.sqrt_mul_sqrt_self _ h1g_nn
  have hs1g_cfc : s1g = cfc (fun t : ℝ ↦ Real.sqrt (1 - t)) (g : Unitization ℂ A) := by
    have h1 : (1 : Unitization ℂ A) - (g : Unitization ℂ A) =
        cfc (fun t : ℝ ↦ (1 : ℝ) - t) (g : Unitization ℂ A) := by
      rw [cfc_sub (fun _ : ℝ ↦ (1 : ℝ)) (fun t : ℝ ↦ t) (g : Unitization ℂ A)
        continuousOn_const continuousOn_id, cfc_const (1 : ℝ) _ (hg_nn.isSelfAdjoint.inr ℂ),
        cfc_id' ℝ _ (hg_nn.isSelfAdjoint.inr ℂ), map_one]
    dsimp [s1g]
    rw [CFC.sqrt_eq_real_sqrt _ h1g_nn,
      cfcₙ_eq_cfc (hf := Real.continuous_sqrt.continuousOn) (hf0 := Real.sqrt_zero), h1]
    exact (cfc_comp Real.sqrt (fun t : ℝ ↦ (1 : ℝ) - t) (g : Unitization ℂ A)
      (hg_nn.isSelfAdjoint.inr ℂ) Real.continuous_sqrt.continuousOn
      (continuous_const.sub continuous_id).continuousOn).symm
  have hcomm_s1g : ‖s1g * (y : Unitization ℂ A) - (y : Unitization ℂ A) * s1g‖ < η := by
    rw [hs1g_cfc]
    have hgy : ‖(g : Unitization ℂ A) * (y : Unitization ℂ A) -
        (y : Unitization ℂ A) * (g : Unitization ℂ A)‖ < δ₂ := by
      rw [← Unitization.inr_mul, ← Unitization.inr_mul, ← Unitization.inr_sub,
        Unitization.norm_inr, norm_sub_rev]
      exact hgy_δ₂
    exact hcomm_1sub (hg_nn.isSelfAdjoint.inr ℂ)
      ((Unitization.norm_inr g).le.trans (hg_norm.trans hM_ge_one))
      ((Unitization.norm_inr y).le.trans hyM) hgy
  obtain ⟨y_rem, hy_rem_eq⟩ := exists_inr_eq_one_sub_sqrt_conj_tz g y
  refine ⟨y_rem, ?_, ?_⟩
  · have h1 : ‖y - sg * y * sg - y_rem‖ < 2 * η := by
      rw [← Unitization.norm_inr (𝕜 := ℂ), Unitization.inr_sub, Unitization.inr_sub,
        Unitization.inr_mul, Unitization.inr_mul, hy_rem_eq]
      have halg : (y : Unitization ℂ A) -
          (sg : Unitization ℂ A) * (y : Unitization ℂ A) * (sg : Unitization ℂ A) -
          s1g * (y : Unitization ℂ A) * s1g =
          (sg : Unitization ℂ A) *
            ((sg : Unitization ℂ A) * (y : Unitization ℂ A) -
              (y : Unitization ℂ A) * (sg : Unitization ℂ A)) +
          s1g * (s1g * (y : Unitization ℂ A) - (y : Unitization ℂ A) * s1g) := by
        have hsum1 : (sg : Unitization ℂ A) * (sg : Unitization ℂ A) + s1g * s1g = 1 := by
          rw [← Unitization.inr_mul, hsg_sq, hs1g_sq, add_sub_cancel]
        calc (y : Unitization ℂ A) -
              (sg : Unitization ℂ A) * (y : Unitization ℂ A) * (sg : Unitization ℂ A) -
              s1g * (y : Unitization ℂ A) * s1g
            = ((sg : Unitization ℂ A) * (sg : Unitization ℂ A) + s1g * s1g) *
                (y : Unitization ℂ A) -
              (sg : Unitization ℂ A) * (y : Unitization ℂ A) * (sg : Unitization ℂ A) -
              s1g * (y : Unitization ℂ A) * s1g := by rw [hsum1, one_mul]
          _ = _ := by noncomm_ring
      rw [halg]
      have hc1 : ‖(sg : Unitization ℂ A) * (y : Unitization ℂ A) -
          (y : Unitization ℂ A) * (sg : Unitization ℂ A)‖ < η := by
        rw [← Unitization.inr_mul, ← Unitization.inr_mul, ← Unitization.inr_sub,
          Unitization.norm_inr]
        exact hcomm_sg_y
      calc ‖(sg : Unitization ℂ A) *
              ((sg : Unitization ℂ A) * (y : Unitization ℂ A) -
                (y : Unitization ℂ A) * (sg : Unitization ℂ A)) +
            s1g * (s1g * (y : Unitization ℂ A) - (y : Unitization ℂ A) * s1g)‖
          ≤ ‖(sg : Unitization ℂ A)‖ *
              ‖(sg : Unitization ℂ A) * (y : Unitization ℂ A) -
                (y : Unitization ℂ A) * (sg : Unitization ℂ A)‖ +
            ‖s1g‖ * ‖s1g * (y : Unitization ℂ A) - (y : Unitization ℂ A) * s1g‖ :=
            (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
        _ < 1 * η + 1 * η := add_lt_add
            ((mul_le_mul_of_nonneg_right ((Unitization.norm_inr sg).le.trans hsg_norm)
              (norm_nonneg _)).trans_lt (by linarith only [hc1]))
            ((mul_le_mul_of_nonneg_right h1g_sqrt_norm (norm_nonneg _)).trans_lt
              (by linarith only [hcomm_s1g]))
        _ = 2 * η := by ring
    rw [show y - (y' + y_rem) = (y - sg * y * sg - y_rem) + (sg * y * sg - y') by abel]
    calc ‖(y - sg * y * sg - y_rem) + (sg * y * sg - y')‖
        ≤ ‖y - sg * y * sg - y_rem‖ + ‖sg * y * sg - y'‖ := norm_add_le _ _
      _ < 2 * η + ε₀ / 2 := add_lt_add h1 hy'_sg
      _ < ε₀ := by linarith only [hη_le_ε₀, hε₀]
  · have hψ_left : ‖g * w₀ - w‖ < δ_B + τ := by
      calc ‖g * w₀ - w‖ = ‖(g * w₀ - w₀ * g) + (w₀ * g - w)‖ := by abel_nf
        _ ≤ ‖g * w₀ - w₀ * g‖ + ‖w₀ * g - w‖ := norm_add_le _ _
        _ < δ_B + τ := by rw [norm_sub_rev (g * w₀)]; exact add_lt_add hψ0_comm_g hψ_right
    rw [← Unitization.norm_inr (𝕜 := ℂ), Unitization.inr_sub, Unitization.inr_mul,
      Unitization.inr_mul, hy_rem_eq]
    let wU : Unitization ℂ A := (w : Unitization ℂ A)
    let w₀U : Unitization ℂ A := (w₀ : Unitization ℂ A)
    let gU : Unitization ℂ A := (g : Unitization ℂ A)
    let yU : Unitization ℂ A := (y : Unitization ℂ A)
    let y'U : Unitization ℂ A := (y' : Unitization ℂ A)
    have hwU_norm : ‖wU‖ ≤ 1 := (Unitization.norm_inr _).le.trans hw_norm
    have hw₀U_norm : ‖w₀U‖ ≤ 1 := (Unitization.norm_inr _).le.trans hw₀_norm
    have hgU_norm : ‖gU‖ ≤ 1 := (Unitization.norm_inr _).le.trans hg_norm
    have hyU_norm : ‖yU‖ ≤ M := (Unitization.norm_inr _).le.trans hyM
    have hrem_norm : ‖s1g * yU * s1g‖ ≤ M := by
      calc ‖s1g * yU * s1g‖ ≤ ‖s1g‖ * ‖yU‖ * ‖s1g‖ := norm_mul₃_le
        _ ≤ 1 * M * 1 := by gcongr
        _ = M := by ring
    have hs1g_right : ‖s1g * yU * s1g - (1 - gU) * yU‖ < η := by
      have hd : s1g * yU * s1g - (1 - gU) * yU = s1g * (yU * s1g - s1g * yU) := by
        rw [← hs1g_sq, mul_sub]; simp only [mul_assoc]
      rw [hd]
      have hc : ‖yU * s1g - s1g * yU‖ < η := by rw [norm_sub_rev]; exact hcomm_s1g
      exact (norm_mul_le _ _).trans_lt
        ((mul_le_mul_of_nonneg_right h1g_sqrt_norm (norm_nonneg _)).trans_lt
          (by linarith only [hc]))
    have hsplit : wU * (s1g * yU * s1g) - (s1g * yU * s1g) * wU =
        (wU - w₀U * gU) * (s1g * yU * s1g) +
        (w₀U * gU) * (s1g * yU * s1g - (1 - gU) * yU) +
        (gU * w₀U - w₀U * gU) * (gU * yU) +
        (1 - gU) * w₀U * (gU * yU - y'U) +
        (1 - gU) * (w₀U * y'U - y'U * w₀U) +
        (1 - gU) * (y'U - yU * gU) * w₀U +
        (1 - gU) * yU * (gU * w₀U - wU) +
        ((1 - gU) * yU - s1g * yU * s1g) * wU := by noncomm_ring
    change ‖wU * (s1g * yU * s1g) - (s1g * yU * s1g) * wU‖ < _
    rw [hsplit]
    have r1 : ‖(wU - w₀U * gU) * (s1g * yU * s1g)‖ ≤ ε₀ * M := by
      have hd : ‖wU - w₀U * gU‖ < τ := by
        change ‖(w : Unitization ℂ A) -
          (w₀ : Unitization ℂ A) * (g : Unitization ℂ A)‖ < τ
        rw [← Unitization.inr_mul, ← Unitization.inr_sub, Unitization.norm_inr, norm_sub_rev]
        exact hψ_right
      exact ((norm_mul_le _ _).trans (mul_le_mul hd.le hrem_norm (norm_nonneg _) hτ.le)).trans
        (mul_le_mul_of_nonneg_right hτ_le_ε₀ hM_pos.le)
    have r2 : ‖(w₀U * gU) * (s1g * yU * s1g - (1 - gU) * yU)‖ ≤ η := by
      have hw₀g : ‖w₀U * gU‖ ≤ 1 :=
        (norm_mul_le _ _).trans ((mul_le_mul hw₀U_norm hgU_norm (norm_nonneg _)
          zero_le_one).trans_eq (one_mul _))
      exact (norm_mul_le _ _).trans
        ((mul_le_mul hw₀g hs1g_right.le (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
    have r3 : ‖(gU * w₀U - w₀U * gU) * (gU * yU)‖ ≤ ε₀ * M := by
      have hc : ‖gU * w₀U - w₀U * gU‖ < δ_B := by
        change ‖(g : Unitization ℂ A) * (w₀ : Unitization ℂ A) -
          (w₀ : Unitization ℂ A) * (g : Unitization ℂ A)‖ < δ_B
        rw [← Unitization.inr_mul, ← Unitization.inr_mul, ← Unitization.inr_sub,
          Unitization.norm_inr, norm_sub_rev]
        exact hψ0_comm_g
      have hgy : ‖gU * yU‖ ≤ M :=
        (norm_mul_le _ _).trans
          ((mul_le_mul hgU_norm hyU_norm (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
      exact ((norm_mul_le _ _).trans (mul_le_mul hc.le hgy (norm_nonneg _) hδ_B.le)).trans
        (mul_le_mul_of_nonneg_right hδ_B_le_ε₀ hM_pos.le)
    have r4 : ‖(1 - gU) * w₀U * (gU * yU - y'U)‖ ≤ ε₀ := by
      have h1w : ‖(1 - gU) * w₀U‖ ≤ 1 :=
        (norm_mul_le _ _).trans ((mul_le_mul h1g_norm hw₀U_norm (norm_nonneg _)
          zero_le_one).trans_eq (one_mul _))
      have hd : ‖gU * yU - y'U‖ < ε₀ := by
        change ‖(g : Unitization ℂ A) * (y : Unitization ℂ A) - (y' : Unitization ℂ A)‖ < ε₀
        rw [← Unitization.inr_mul, ← Unitization.inr_sub, Unitization.norm_inr]
        exact hy'_gx
      exact (norm_mul_le _ _).trans
        ((mul_le_mul h1w hd.le (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
    have r5 : ‖(1 - gU) * (w₀U * y'U - y'U * w₀U)‖ ≤ ε₀ := by
      have hc : ‖w₀U * y'U - y'U * w₀U‖ < δ_B := by
        change ‖(w₀ : Unitization ℂ A) * (y' : Unitization ℂ A) -
          (y' : Unitization ℂ A) * (w₀ : Unitization ℂ A)‖ < δ_B
        rw [← Unitization.inr_mul, ← Unitization.inr_mul, ← Unitization.inr_sub,
          Unitization.norm_inr]
        exact hψ0_comm_y'
      exact ((norm_mul_le _ _).trans
        ((mul_le_mul h1g_norm hc.le (norm_nonneg _) zero_le_one).trans_eq (one_mul _))).trans
        hδ_B_le_ε₀
    have r6 : ‖(1 - gU) * (y'U - yU * gU) * w₀U‖ ≤ ε₀ := by
      have hd : ‖y'U - yU * gU‖ < ε₀ := by
        change ‖(y' : Unitization ℂ A) - (y : Unitization ℂ A) * (g : Unitization ℂ A)‖ < ε₀
        rw [← Unitization.inr_mul, ← Unitization.inr_sub, Unitization.norm_inr, norm_sub_rev]
        exact hy'_xg
      calc ‖(1 - gU) * (y'U - yU * gU) * w₀U‖
          ≤ ‖1 - gU‖ * ‖y'U - yU * gU‖ * ‖w₀U‖ := norm_mul₃_le
        _ ≤ 1 * ε₀ * 1 := by gcongr
        _ = ε₀ := by ring
    have r7 : ‖(1 - gU) * yU * (gU * w₀U - wU)‖ ≤ M * (2 * ε₀) := by
      have h1y : ‖(1 - gU) * yU‖ ≤ M :=
        (norm_mul_le _ _).trans
          ((mul_le_mul h1g_norm hyU_norm (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
      have hd : ‖gU * w₀U - wU‖ < δ_B + τ := by
        change ‖(g : Unitization ℂ A) * (w₀ : Unitization ℂ A) -
          (w : Unitization ℂ A)‖ < δ_B + τ
        rw [← Unitization.inr_mul, ← Unitization.inr_sub, Unitization.norm_inr]
        exact hψ_left
      exact ((norm_mul_le _ _).trans (mul_le_mul h1y hd.le (norm_nonneg _) hM_pos.le)).trans
        (mul_le_mul_of_nonneg_left (by linarith only [hδ_B_le_ε₀, hτ_le_ε₀]) hM_pos.le)
    have r8 : ‖((1 - gU) * yU - s1g * yU * s1g) * wU‖ ≤ η := by
      have hd : ‖(1 - gU) * yU - s1g * yU * s1g‖ < η := by rw [norm_sub_rev]; exact hs1g_right
      exact (norm_mul_le _ _).trans
        ((mul_le_mul hd.le hwU_norm (norm_nonneg _) hη.le).trans_eq (mul_one _))
    let R₁ := (wU - w₀U * gU) * (s1g * yU * s1g)
    let R₂ := (w₀U * gU) * (s1g * yU * s1g - (1 - gU) * yU)
    let R₃ := (gU * w₀U - w₀U * gU) * (gU * yU)
    let R₄ := (1 - gU) * w₀U * (gU * yU - y'U)
    let R₅ := (1 - gU) * (w₀U * y'U - y'U * w₀U)
    let R₆ := (1 - gU) * (y'U - yU * gU) * w₀U
    let R₇ := (1 - gU) * yU * (gU * w₀U - wU)
    let R₈ := ((1 - gU) * yU - s1g * yU * s1g) * wU
    have htri : ‖R₁ + R₂ + R₃ + R₄ + R₅ + R₆ + R₇ + R₈‖ ≤
        ‖R₁‖ + ‖R₂‖ + ‖R₃‖ + ‖R₄‖ + ‖R₅‖ + ‖R₆‖ + ‖R₇‖ + ‖R₈‖ := by
      have t2 := norm_add_le R₁ R₂
      have t3 := (norm_add_le _ R₃).trans (add_le_add t2 le_rfl)
      have t4 := (norm_add_le _ R₄).trans (add_le_add t3 le_rfl)
      have t5 := (norm_add_le _ R₅).trans (add_le_add t4 le_rfl)
      have t6 := (norm_add_le _ R₆).trans (add_le_add t5 le_rfl)
      have t7 := (norm_add_le _ R₇).trans (add_le_add t6 le_rfl)
      exact (norm_add_le _ R₈).trans (add_le_add t7 le_rfl)
    change ‖R₁ + R₂ + R₃ + R₄ + R₅ + R₆ + R₇ + R₈‖ < 12 * (M + 1) * ε₀
    change ‖R₁‖ ≤ _ at r1; change ‖R₂‖ ≤ _ at r2; change ‖R₃‖ ≤ _ at r3; change ‖R₄‖ ≤ _ at r4
    change ‖R₅‖ ≤ _ at r5; change ‖R₆‖ ≤ _ at r6; change ‖R₇‖ ≤ _ at r7; change ‖R₈‖ ≤ _ at r8
    have hMε₀ : 0 < M * ε₀ := mul_pos hM_pos hε₀
    have heq1 : ε₀ * M = M * ε₀ := by ring
    have heq2 : M * (2 * ε₀) = 2 * (M * ε₀) := by ring
    have heq3 : 12 * (M + 1) * ε₀ = 12 * (M * ε₀) + 12 * ε₀ := by ring
    linarith only [htri, r1, r2, r3, r4, r5, r6, r7, r8, hη_le_ε₀, hMε₀, hε₀, heq1, heq2, heq3]

end MainSteps

/-! ### Theorem 3.1 and Corollary 3.2 -/

section MainTheorems

/-- **Theorem 3.1 (`\label{thm:3.1}`, Elliott–Fan–Fang)**: let $\Omega$ be a class of
$C^*$-algebras which are tracially $\mathcal{Z}$-absorbing. Then $A$ is
tracially $\mathcal{Z}$-absorbing for every non-elementary simple $C^*$-algebra
$A \in \mathrm{gTA}\Omega$. -/
theorem isTraciallyZAbsorbing_of_inGTA (Ω : NonUnitalCStarClass.{u})
    (hΩ : ∀ (B : Type u) [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B],
      Ω B → IsTraciallyZAbsorbing B)
    (A : Type u) [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (hne : IsNonElementarySimple A) (hA : InGTA Ω A) :
    IsTraciallyZAbsorbing A := by
  classical
  refine ⟨hA.1, isEmpty_equiv_complex_of_isNonElementarySimple hne,
    fun F ε hε b_target a hb hb_ne ha ha_ne n hn ↦ ?_⟩
  obtain ⟨b', b'', hb'_nn, _, hb''_nn, hb''_norm, hb'_orth, hb'_eq_b'', hb'_add_sub⟩ :=
    exists_orth_cuntzEquiv_of_isNonElementarySimple hne hb hb_ne
  have hb''_ne : b'' ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hb''_norm; norm_num at hb''_norm
  obtain ⟨M, hM_def⟩ : ∃ M : ℝ, M = 1 + ‖b''‖ + ‖a‖ + ∑ x ∈ F, ‖x‖ := ⟨_, rfl⟩
  have hM_ge_one : 1 ≤ M := by
    rw [hM_def]
    have hsum : 0 ≤ ∑ x ∈ F, ‖x‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have hb0 := norm_nonneg b''; have ha0 := norm_nonneg a
    linarith only [hsum, hb0, ha0]
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_ge_one
  obtain ⟨ε₀, hε₀_def⟩ : ∃ ε₀ : ℝ,
      ε₀ = min (1 / 12) (min (ε / 4) (ε / (64 * (M + 1)))) := ⟨_, rfl⟩
  have hε₀ : 0 < ε₀ := by rw [hε₀_def]; positivity
  have hε₀_le_twelfth : ε₀ ≤ 1 / 12 := by rw [hε₀_def]; exact min_le_left _ _
  have hε₀_le_quarter : ε₀ ≤ ε / 4 := by
    rw [hε₀_def]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hε₀_le_comm : ε₀ ≤ ε / (64 * (M + 1)) := by
    rw [hε₀_def]; exact (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨η, hη_def⟩ : ∃ η : ℝ, η = ε₀ / (8 * M) := ⟨_, rfl⟩
  have hη : 0 < η := by rw [hη_def]; positivity
  have hη_le_ε₀ : η ≤ ε₀ / 8 := by
    rw [hη_def]
    exact div_le_div_of_nonneg_left hε₀.le (by positivity) (by linarith only [hM_ge_one])
  obtain ⟨δ₁, hδ₁, hcomm_sqrt⟩ := exists_delta_norm_cfcₙ_comm_lt hM_pos
    (f := Real.sqrt) Real.continuous_sqrt.continuousOn Real.sqrt_zero hη
  obtain ⟨δ₂, hδ₂, hcomm_1sub⟩ := exists_delta_norm_cfc_comm_lt hM_pos
    (f := fun t : ℝ ↦ Real.sqrt (1 - t))
    (Real.continuous_sqrt.comp (continuous_const.sub continuous_id)).continuousOn hη
  obtain ⟨ε', hε'_def⟩ : ∃ ε' : ℝ, ε' = min (min (ε₀ / 4) η) (min δ₁ δ₂) := ⟨_, rfl⟩
  have hε' : 0 < ε' := by rw [hε'_def]; positivity
  have hε'_le_ε₀ : ε' ≤ ε₀ / 4 := by rw [hε'_def]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hε'_le_η : ε' ≤ η := by rw [hε'_def]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hε'_le_δ₁ : ε' ≤ δ₁ := by rw [hε'_def]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hε'_le_δ₂ : ε' ≤ δ₂ := by rw [hε'_def]; exact (min_le_right _ _).trans (min_le_right _ _)
  let G : Finset A := insert b'' F
  obtain ⟨B, hB_closed, g, hB_Ω, hgB, hg_nn, hg_norm, hcomm_g, happrox_g, hcut_a_b'', hgb''g⟩ :=
    hA.2 ε' hε' G b'' a hb''_nn hb''_ne ha
  have hcut_a_b' : CStarAlgebra.CuntzSubequiv (CStarAlgebra.cutDown ε' (a * a - a * g * a)) b' :=
    hcut_a_b''.trans hb'_eq_b''.2
  let _ : IsClosed (B : Set A) := hB_closed
  have hB_tz : IsTraciallyZAbsorbing B := hΩ B hB_Ω
  obtain ⟨sg, hsg_def⟩ : ∃ sg : A, sg = CFC.sqrt g := ⟨_, rfl⟩
  have hsg_nn : 0 ≤ sg := hsg_def ▸ CFC.sqrt_nonneg g
  have hsg_sq : sg * sg = g := by rw [hsg_def]; exact CFC.sqrt_mul_sqrt_self g hg_nn
  have hsg_norm : ‖sg‖ ≤ 1 := hsg_def ▸ norm_sqrt_le_one_tz hg_nn hg_norm
  have hsg_mem : sg ∈ B := hsg_def ▸ cfcₙ_nnreal_mem NNReal.sqrt hgB
  have hnorm_in_G (x : A) (hx : x ∈ G) : ‖x‖ ≤ M := by
    rw [hM_def]
    rcases (by simpa [G] using hx : x = b'' ∨ x ∈ F) with rfl | hxF
    · have hsum : 0 ≤ ∑ z ∈ F, ‖z‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      have ha0 := norm_nonneg a
      linarith only [hsum, ha0]
    · have hle : ‖x‖ ≤ ∑ z ∈ F, ‖z‖ :=
        Finset.single_le_sum (f := fun z : A ↦ ‖z‖) (fun z _ ↦ norm_nonneg z) hxF
      have hb0 := norm_nonneg b''; have ha0 := norm_nonneg a
      linarith only [hle, hb0, ha0]
  have hcomm_sg (x : A) (hx : x ∈ G) : ‖sg * x - x * sg‖ < η := by
    rw [hsg_def, CFC.sqrt_eq_real_sqrt g hg_nn]
    exact hcomm_sqrt hg_nn.isSelfAdjoint (hg_norm.trans hM_ge_one) (hnorm_in_G x hx)
      (by rw [norm_sub_rev]; exact (hcomm_g x hx).trans_le hε'_le_δ₁)
  have hb''_mem_G : b'' ∈ G := Finset.mem_insert_self b'' F
  obtain ⟨b''', hb'''_nn, hb'''_dist⟩ :
      ∃ b''' : B, 0 ≤ b''' ∧ ‖sg * b'' * sg - (b''' : A)‖ < ε₀ / 2 := by
    obtain ⟨w, hwB, hgb_w⟩ := approxMemSubalgebra_iff.mp (happrox_g b'' hb''_mem_G).1
    have hclose : ‖sg * b'' * sg - w‖ < ε₀ / 4 := by
      have hdiff : sg * b'' * sg - w = sg * (b'' * sg - sg * b'') + (g * b'' - w) := by
        rw [mul_sub, ← mul_assoc sg sg b'', hsg_sq, mul_assoc]; abel
      rw [hdiff]
      have hcr : ‖b'' * sg - sg * b''‖ < η := by rw [norm_sub_rev]; exact hcomm_sg b'' hb''_mem_G
      have h1 : ‖sg * (b'' * sg - sg * b'')‖ ≤ η :=
        (norm_mul_le _ _).trans ((mul_le_mul hsg_norm hcr.le (norm_nonneg _)
          zero_le_one).trans_eq (one_mul η))
      calc ‖sg * (b'' * sg - sg * b'') + (g * b'' - w)‖
          ≤ ‖sg * (b'' * sg - sg * b'')‖ + ‖g * b'' - w‖ := norm_add_le _ _
        _ < η + ε' := add_lt_add_of_le_of_lt h1 hgb_w
        _ ≤ ε₀ / 8 + ε₀ / 8 := add_le_add hη_le_ε₀ (hε'_le_η.trans hη_le_ε₀)
        _ = ε₀ / 4 := by ring
    obtain ⟨b''', hb'''_nn, hb'''_dist⟩ := exists_pos_approx_in_subalgebra_tz B
      (hsg_nn.isSelfAdjoint.conjugate_nonneg hb''_nn)
      (approxMemSubalgebra_iff.mpr ⟨w, hwB, hclose⟩)
    exact ⟨b''', hb'''_nn, hb'''_dist.trans_eq (by ring)⟩
  have happrox_F (x : A) :
      ∃ x' : B, (x ∈ F → ‖sg * x * sg - (x' : A)‖ < ε₀ / 2 ∧
        ‖g * x - (x' : A)‖ < ε₀ ∧ ‖x * g - (x' : A)‖ < ε₀) := by
    by_cases hx : x ∈ F
    · have hxG : x ∈ G := Finset.mem_insert_of_mem hx
      obtain ⟨w, hwB, hgx_w⟩ := approxMemSubalgebra_iff.mp (happrox_g x hxG).1
      have hcr : ‖x * sg - sg * x‖ < η := by rw [norm_sub_rev]; exact hcomm_sg x hxG
      have hsg_gx : ‖sg * x * sg - g * x‖ ≤ η := by
        have hd : sg * x * sg - g * x = sg * (x * sg - sg * x) := by
          rw [mul_sub, ← mul_assoc sg sg x, hsg_sq, mul_assoc]
        rw [hd]
        exact (norm_mul_le _ _).trans
          ((mul_le_mul hsg_norm hcr.le (norm_nonneg _) zero_le_one).trans_eq (one_mul η))
      have h1 : ‖sg * x * sg - w‖ < ε₀ / 2 := by
        calc ‖sg * x * sg - w‖
            = ‖(sg * x * sg - g * x) + (g * x - w)‖ := by abel_nf
          _ ≤ ‖sg * x * sg - g * x‖ + ‖g * x - w‖ := norm_add_le _ _
          _ < η + ε' := add_lt_add_of_le_of_lt hsg_gx hgx_w
          _ ≤ ε₀ / 8 + ε₀ / 4 := add_le_add hη_le_ε₀ hε'_le_ε₀
          _ < ε₀ / 2 := by linarith only [hε₀]
      have h2 : ‖g * x - w‖ < ε₀ := hgx_w.trans (by linarith only [hε'_le_ε₀, hε₀])
      have h3 : ‖x * g - w‖ < ε₀ := by
        calc ‖x * g - w‖ = ‖(x * g - g * x) + (g * x - w)‖ := by abel_nf
          _ ≤ ‖x * g - g * x‖ + ‖g * x - w‖ := norm_add_le _ _
          _ < ε' + ε' := add_lt_add (hcomm_g x hxG) hgx_w
          _ < ε₀ := by linarith only [hε'_le_ε₀, hε₀]
      exact ⟨⟨w, hwB⟩, fun _ ↦ ⟨h1, h2, h3⟩⟩
    · exact ⟨0, fun h ↦ absurd h hx⟩
  choose yApprox hyApprox using happrox_F
  have hsg_b''_ge : 1 - ε₀ / 4 ≤ ‖sg * b'' * sg‖ := by
    have h1 : ‖b''‖ - ε' ≤ ‖g * b'' * g‖ := hgb''g
    rw [hb''_norm] at h1
    have h2 := norm_sqrt_conj_ge_tz (b := b'') hg_nn hg_norm
    rw [← hsg_def] at h2
    linarith only [h1, h2, hε'_le_ε₀]
  have hb'''Cut_ne : CStarAlgebra.cutDown ε₀ b''' ≠ 0 := by
    have hb'''_ge : 1 - 3 * ε₀ / 4 ≤ ‖(b''' : A)‖ := by
      have htri : ‖sg * b'' * sg‖ ≤ ‖(b''' : A)‖ + ‖sg * b'' * sg - (b''' : A)‖ := by
        calc ‖sg * b'' * sg‖ = ‖(b''' : A) + (sg * b'' * sg - (b''' : A))‖ := by abel_nf
          _ ≤ ‖(b''' : A)‖ + ‖sg * b'' * sg - (b''' : A)‖ := norm_add_le _ _
      linarith only [hsg_b''_ge, htri, hb'''_dist]
    have hcut_norm : 1 - 7 * ε₀ / 4 ≤ ‖CStarAlgebra.cutDown ε₀ b'''‖ := by
      have h1 := norm_cutDown_ge_tz (x := b''') hb'''_nn hε₀.le
      have h2 : ‖b'''‖ = ‖(b''' : A)‖ := rfl
      linarith only [hb'''_ge, h1, h2]
    intro h0
    rw [h0, norm_zero] at hcut_norm
    linarith only [hcut_norm, hε₀_le_twelfth]
  let sgB : B := ⟨sg, hsg_mem⟩
  have hsgB_ne : sgB ≠ 0 := fun h0 ↦ by
    have hsg0 : sg = 0 := congrArg Subtype.val h0
    rw [hsg0, zero_mul, zero_mul, norm_zero] at hsg_b''_ge
    linarith only [hsg_b''_ge, hε₀_le_twelfth]
  let gB : B := ⟨g, hgB⟩
  obtain ⟨τ, hτ_def⟩ : ∃ τ : ℝ, τ = min (ε₀ / (2 * (‖a‖ ^ 2 + 1))) ε₀ := ⟨_, rfl⟩
  have hτ : 0 < τ := by rw [hτ_def]; positivity
  have hτ_le_ε₀ : τ ≤ ε₀ := by rw [hτ_def]; exact min_le_right _ _
  have hτ_le_a : τ ≤ ε₀ / (2 * (‖a‖ ^ 2 + 1)) := by rw [hτ_def]; exact min_le_left _ _
  obtain ⟨δ_oz, hδ_oz, hoz_perturb⟩ := exists_orderZero_cpc_perturb n hn hτ
  obtain ⟨δ_B, hδ_B_def⟩ : ∃ δ_B : ℝ,
      δ_B = min τ (min δ_oz (ε₀ / (2 * (‖a‖ ^ 2 + 1)))) := ⟨_, rfl⟩
  have hδ_B : 0 < δ_B := by rw [hδ_B_def]; positivity
  have hδ_B_le_τ : δ_B ≤ τ := by rw [hδ_B_def]; exact min_le_left _ _
  have hδ_B_le_oz : δ_B ≤ δ_oz := by rw [hδ_B_def]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hδ_B_le_a : δ_B ≤ ε₀ / (2 * (‖a‖ ^ 2 + 1)) := by
    rw [hδ_B_def]; exact (min_le_right _ _).trans (min_le_right _ _)
  let H : Finset B := insert gB (insert sgB (F.image yApprox))
  obtain ⟨ψ₀, hψ₀_contr, hψ₀_oz, hψ₀_cut, hψ₀_comm⟩ :=
    hB_tz.2.2 H δ_B hδ_B (CStarAlgebra.cutDown ε₀ b''') sgB
      (CStarAlgebra.cutDown_nonneg _ _) hb'''Cut_ne hsg_nn hsgB_ne n hn
  have htop_closed : IsClosed ((⊤ : NonUnitalStarSubalgebra ℂ B) : Set B) := isClosed_univ
  have hstd_comm_B (j k : Fin n) :
      ‖ψ₀ (CStarMatrix.stdBasis j k) * gB - gB * ψ₀ (CStarMatrix.stdBasis j k)‖ < δ_oz := by
    have : NeZero n := ⟨Nat.pos_iff_ne_zero.mp hn⟩
    exact (hψ₀_comm (CStarMatrix.stdBasis j k) (CStarMatrix.norm_stdBasis j k)
      gB (Finset.mem_insert_self gB _)).trans_le hδ_B_le_oz
  have hstd_mem_B (j k : Fin n) :
      ApproxMemSubalgebra (ψ₀ (CStarMatrix.stdBasis j k) * gB) δ_oz
        ((⊤ : NonUnitalStarSubalgebra ℂ B) : Set B) :=
    ApproxMemSubalgebra.of_mem trivial hδ_oz
  obtain ⟨ψ_top, hψ_top_contr, hψ_top_oz, hψ_top_approx⟩ :=
    hoz_perturb (⊤ : NonUnitalStarSubalgebra ℂ B) ψ₀ hψ₀_contr hψ₀_oz
      (x := gB) trivial hg_nn hg_norm hstd_comm_B hstd_mem_B
  let topHom : (⊤ : NonUnitalStarSubalgebra ℂ B) →⋆ₙₐ[ℂ] A :=
    { toFun x := x.1.1
      map_mul' _ _ := rfl
      map_zero' := rfl
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      map_star' _ := rfl }
  obtain ⟨ψ, hψ_def⟩ : ∃ ψ : CStarMatrix (Fin n) (Fin n) ℂ →CP A,
      ψ = (CompletelyPositiveMap.ofNonUnitalStarAlgHom topHom).comp ψ_top := ⟨_, rfl⟩
  have hψ_contr : ψ.IsContractive := hψ_def ▸
    (CompletelyPositiveMap.isContractive_ofNonUnitalStarAlgHom topHom).comp hψ_top_contr
  have hψ_oz : ψ.IsOrderZero := hψ_def ▸ hψ_top_oz.ofNonUnitalStarAlgHom_comp topHom
  have hψ_approx_right (z : CStarMatrix (Fin n) (Fin n) ℂ) (hz : ‖z‖ ≤ 1) :
      ‖(ψ₀ z : A) * g - ψ z‖ < τ := by
    rw [hψ_def]
    exact hψ_top_approx z hz
  have h1_norm_Mn : ‖(1 : CStarMatrix (Fin n) (Fin n) ℂ)‖ = 1 := cstarMatrix_norm_one_tz n hn
  have hψ1_close : ‖ψ 1 - sg * (ψ₀ 1 : A) * sg‖ < ε₀ / (‖a‖ ^ 2 + 1) := by
    have h1 : ‖(ψ₀ 1 : A) * g - ψ 1‖ < τ := hψ_approx_right 1 h1_norm_Mn.le
    have h2 : ‖(ψ₀ 1 : A) * sg - sg * (ψ₀ 1 : A)‖ < δ_B :=
      hψ₀_comm 1 h1_norm_Mn sgB (Finset.mem_insert_of_mem (Finset.mem_insert_self sgB _))
    have h3 : ‖(ψ₀ 1 : A) * g - sg * (ψ₀ 1 : A) * sg‖ < δ_B := by
      have hd : (ψ₀ 1 : A) * g - sg * (ψ₀ 1 : A) * sg =
          ((ψ₀ 1 : A) * sg - sg * (ψ₀ 1 : A)) * sg := by
        rw [sub_mul, mul_assoc (ψ₀ 1 : A) sg sg, hsg_sq]
      rw [hd]
      exact (norm_mul_le _ _).trans_lt
        ((mul_le_mul_of_nonneg_left hsg_norm (norm_nonneg _)).trans_lt (by linarith only [h2]))
    have htri : ‖ψ 1 - sg * (ψ₀ 1 : A) * sg‖ ≤
        ‖(ψ₀ 1 : A) * g - ψ 1‖ + ‖(ψ₀ 1 : A) * g - sg * (ψ₀ 1 : A) * sg‖ := by
      rw [norm_sub_rev (ψ 1)]
      calc ‖sg * (ψ₀ 1 : A) * sg - ψ 1‖
          = ‖((ψ₀ 1 : A) * g - ψ 1) - ((ψ₀ 1 : A) * g - sg * (ψ₀ 1 : A) * sg)‖ := by abel_nf
        _ ≤ ‖(ψ₀ 1 : A) * g - ψ 1‖ + ‖(ψ₀ 1 : A) * g - sg * (ψ₀ 1 : A) * sg‖ := norm_sub_le _ _
    have hhalf_sum : ε₀ / (2 * (‖a‖ ^ 2 + 1)) + ε₀ / (2 * (‖a‖ ^ 2 + 1)) =
        ε₀ / (‖a‖ ^ 2 + 1) := by
      rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv]; ring
    linarith only [htri, h1, h3, hτ_le_a, hδ_B_le_a, hhalf_sum]
  have hcut_main : CStarAlgebra.CuntzSubequiv
      (CStarAlgebra.cutDown ε (a * a - a * ψ 1 * a)) b_target :=
    tz_cutDown_cuntzSubequiv_step B hn hε hε₀ hε' hδ_B hε₀_le_quarter hε'_le_ε₀
      ha ha_ne hb'_nn hb''_nn hb'_orth hb'_add_sub hg_nn hg_norm
      hsg_mem hsg_nn hsg_sq hδ_B_le_a hcut_a_b' b''' hb'''_nn hb'''_dist
      ψ₀ hψ₀_contr hψ₀_cut ψ hψ_contr hψ1_close
  refine ⟨ψ, hψ_contr, hψ_oz, hcut_main, fun z hz_norm y hyF ↦ ?_⟩
  have hyG : y ∈ G := Finset.mem_insert_of_mem hyF
  have hyM : ‖y‖ ≤ M := hnorm_in_G y hyG
  obtain ⟨hy'_sg, hy'_gx, hy'_xg⟩ := hyApprox y hyF
  let y' : B := yApprox y
  have hy'_mem_H : y' ∈ H :=
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem yApprox hyF))
  have hψz_norm : ‖ψ z‖ ≤ 1 := (hψ_contr z).trans hz_norm.le
  have hψ0z_norm : ‖(ψ₀ z : A)‖ ≤ 1 := (hψ₀_contr z).trans hz_norm.le
  have hψ_right : ‖(ψ₀ z : A) * g - ψ z‖ < τ := hψ_approx_right z hz_norm.le
  have hψ0_comm_g : ‖(ψ₀ z : A) * g - g * (ψ₀ z : A)‖ < δ_B :=
    hψ₀_comm z hz_norm gB (Finset.mem_insert_self gB _)
  have hψ0_comm_y' : ‖(ψ₀ z : A) * (y' : A) - (y' : A) * (ψ₀ z : A)‖ < δ_B :=
    hψ₀_comm z hz_norm y' hy'_mem_H
  have hδ_B_le_ε₀ : δ_B ≤ ε₀ := hδ_B_le_τ.trans hτ_le_ε₀
  have hε₀_le_one : ε₀ ≤ 1 := hε₀_le_twelfth.trans (by norm_num)
  have hcomm_y' : ‖ψ z * (y' : A) - (y' : A) * ψ z‖ < 8 * (M + 1) * ε₀ :=
    tz_comm_y'_step hM_pos hε₀ hε₀_le_one hδ_B hτ hε'_le_ε₀ hτ_le_ε₀ hδ_B_le_ε₀
      hg_norm hsg_norm hsg_sq hyM hψ0z_norm hy'_sg (hcomm_g y hyG)
      hψ_right hψ0_comm_g hψ0_comm_y'
  obtain ⟨y_rem, hy_decomp, hcomm_rem⟩ :=
    tz_s1g_decomp_and_comm_step hM_pos hM_ge_one hε₀ hη hδ_B hτ
      hη_le_ε₀ hτ_le_ε₀ hδ_B_le_ε₀ hcomm_1sub hg_nn hg_norm hsg_norm hsg_sq
      hyM hψz_norm hψ0z_norm ((hcomm_g y hyG).trans_le hε'_le_δ₂) (hcomm_sg y hyG)
      hy'_sg hy'_gx hy'_xg hψ_right hψ0_comm_g hψ0_comm_y'
  have htotal : ψ z * y - y * ψ z =
      ψ z * (y - ((y' : A) + y_rem)) +
      (ψ z * (y' : A) - (y' : A) * ψ z) +
      (ψ z * y_rem - y_rem * ψ z) +
      (((y' : A) + y_rem) - y) * ψ z := by noncomm_ring
  rw [htotal]
  have q1 : ‖ψ z * (y - ((y' : A) + y_rem))‖ ≤ ε₀ :=
    (norm_mul_le _ _).trans
      ((mul_le_mul hψz_norm hy_decomp.le (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  have q4 : ‖(((y' : A) + y_rem) - y) * ψ z‖ ≤ ε₀ := by
    have hd : ‖((y' : A) + y_rem) - y‖ < ε₀ := by rw [norm_sub_rev]; exact hy_decomp
    exact (norm_mul_le _ _).trans
      ((mul_le_mul hd.le hψz_norm (norm_nonneg _) hε₀.le).trans_eq (mul_one _))
  have htri_tot : ‖ψ z * (y - ((y' : A) + y_rem)) +
        (ψ z * (y' : A) - (y' : A) * ψ z) +
        (ψ z * y_rem - y_rem * ψ z) +
        (((y' : A) + y_rem) - y) * ψ z‖ ≤
      ‖ψ z * (y - ((y' : A) + y_rem))‖ +
      ‖ψ z * (y' : A) - (y' : A) * ψ z‖ +
      ‖ψ z * y_rem - y_rem * ψ z‖ +
      ‖(((y' : A) + y_rem) - y) * ψ z‖ :=
    (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
  calc ‖ψ z * (y - ((y' : A) + y_rem)) +
          (ψ z * (y' : A) - (y' : A) * ψ z) +
          (ψ z * y_rem - y_rem * ψ z) +
          (((y' : A) + y_rem) - y) * ψ z‖
      < 64 * (M + 1) * ε₀ := by
        have hMε₀ : 0 < M * ε₀ := mul_pos hM_pos hε₀
        have heq1 : 8 * (M + 1) * ε₀ = 8 * (M * ε₀) + 8 * ε₀ := by ring
        have heq2 : 12 * (M + 1) * ε₀ = 12 * (M * ε₀) + 12 * ε₀ := by ring
        have heq3 : 64 * (M + 1) * ε₀ = 64 * (M * ε₀) + 64 * ε₀ := by ring
        linarith only [htri_tot, q1, hcomm_y', hcomm_rem, q4, hMε₀, hε₀, heq1, heq2, heq3]
    _ ≤ 64 * (M + 1) * (ε / (64 * (M + 1))) :=
        mul_le_mul_of_nonneg_left hε₀_le_comm (by positivity)
    _ = ε := mul_div_cancel₀ ε (by positivity)

/-- **Corollary 3.2 (`\label{cor:3.2}`, Elliott–Fan–Fang)**: let $\Omega$ be a class of simple
unital $C^*$-algebras which are tracially $\mathcal{Z}$-absorbing. Then $A$ is
tracially $\mathcal{Z}$-absorbing for every non-elementary simple unital $C^*$-algebra
$A \in \mathrm{WTA}\Omega$. -/
theorem isUnitalTraciallyZAbsorbing_of_inWTA (Ω : UnitalCStarClass.{u})
    (hΩ : ∀ (B : Type u) [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B],
      Ω B → CStarAlgebra.IsSimpleCStarAlgebra B ∧ IsUnitalTraciallyZAbsorbing B)
    (A : Type u) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (hne : IsNonElementarySimple A) (hA : InWTA Ω A) :
    IsUnitalTraciallyZAbsorbing A := by
  refine (isUnitalTraciallyZAbsorbing_iff_isTraciallyZAbsorbing A hne.1).mpr ?_
  refine isTraciallyZAbsorbing_of_inGTA Ω.toNonUnital ?_ A hne
    ((inGTA_iff_inWTA Ω A).mpr hA)
  rintro B _ _ _ ⟨hC, hSO, rfl, hΩB⟩
  obtain ⟨hsimpB, hUB⟩ := @hΩ B hC _ hSO hΩB
  exact (@isUnitalTraciallyZAbsorbing_iff_isTraciallyZAbsorbing B hC _ hSO hsimpB).mp hUB

end MainTheorems

end Papers.arxiv_2310_12548
