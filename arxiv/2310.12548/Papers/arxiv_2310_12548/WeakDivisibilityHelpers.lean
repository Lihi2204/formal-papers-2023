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

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# Functional-Calculus and Matrix-Block Helpers for Theorem 3.4

Provides functional-calculus and matrix-block helper lemmas used in the proof of
**Theorem 3.4** from Section 3 of George A. Elliott, Qingzhai Fan, and
Xiaochun Fang, *Non unital generalized tracially approximated $C^*$-algebras*
(`arXiv:2310.12548`):

- `tentCutFun`: continuous tent function supported on $(0, \delta)$ for purely positive spectral
  splitting.
- `exists_positive_approx_of_near_positive`: approximates a positive ambient element close to a
  closed $C^*$-subalgebra $B$ by a positive element of $B$.
- `padToMatrix_repeatBlockMatrix_le`: order monotonicity of repeated diagonal blocks under
  upper-left zero-padding.
- `blockDiagMatrix_cuntzSubequiv_padToMatrix_add_of_mul_eq_zero`: Cuntz subequivalence
  $u \oplus v \precsim u + v$ for orthogonal positive matrix elements ($u v = 0$).

## Source correspondence

- `main.tex` (`arXiv:2310.12548`):
  - Functional-calculus and orthogonal-sum tools supporting the proof of `\label{thm:3.4}`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open WithCStarModule
open scoped CStarAlgebra ComplexOrder Matrix NNReal

namespace Papers.arxiv_2310_12548

section Helpers

/-- Continuous tent function supported on $(0, \delta)$ used in purely positive spectral
splitting. -/
def tentCutFun (δ t : ℝ) : ℝ :=
  max (min (t / (δ / 2)) ((δ - t) / (δ / 2))) 0

/-- Evaluation formula for `tentCutFun`. -/
lemma tentCutFun_apply (δ t : ℝ) :
    tentCutFun δ t = max (min (t / (δ / 2)) ((δ - t) / (δ / 2))) 0 := rfl

/-- Continuity of `tentCutFun δ`. -/
lemma continuous_tentCutFun (δ : ℝ) : Continuous (tentCutFun δ) :=
  ((continuous_id.div_const _).min ((continuous_const.sub continuous_id).div_const _)).max
    continuous_const

/-- Vanishing of `tentCutFun δ` at $0$. -/
lemma tentCutFun_zero (δ : ℝ) : tentCutFun δ 0 = 0 := by
  rw [tentCutFun_apply, zero_div, max_eq_right]
  exact min_le_of_left_le le_rfl

/-- Non-negativity of `tentCutFun δ`. -/
lemma tentCutFun_nonneg (δ t : ℝ) : 0 ≤ tentCutFun δ t := le_max_right _ _

/-- Strict positivity of `tentCutFun δ` on $(0, \delta)$. -/
lemma tentCutFun_pos {δ : ℝ} (hδ : 0 < δ) {t : ℝ} (ht0 : 0 < t) (htδ : t < δ) :
    0 < tentCutFun δ t := by
  rw [tentCutFun_apply]
  exact lt_max_of_lt_left
    (lt_min (div_pos ht0 (half_pos hδ)) (div_pos (sub_pos.mpr htδ) (half_pos hδ)))

section UnitalSpectrumLowerBound

variable {U : Type*} [CStarAlgebra U] [PartialOrder U] [StarOrderedRing U]

private lemma neg_le_of_mem_spectrum_of_sub_le_smul_one {x a : U} (hx : 0 ≤ x)
    {η : ℝ} (hdiff : x - a ≤ η • (1 : U)) {t : ℝ} (ht : t ∈ spectrum ℝ a) :
    -η ≤ t := by
  have h1 : (-η) • (1 : U) ≤ a := by
    have h2 : x - η • (1 : U) ≤ a := sub_le_iff_le_add'.mpr (sub_le_iff_le_add.mp hdiff)
    have h3 : (-η) • (1 : U) ≤ x - η • (1 : U) := by
      rw [neg_smul, ← zero_sub (η • (1 : U))]
      exact sub_le_sub_right hx _
    exact h3.trans h2
  have hge_neg : (0 : U) ≤ a + η • (1 : U) := by
    have h3 : (-η) • (1 : U) + η • (1 : U) ≤ a + η • (1 : U) := add_le_add h1 le_rfl
    rwa [neg_smul, neg_add_cancel] at h3
  have hspec_shift : t + η ∈ spectrum ℝ (a + η • (1 : U)) := by
    rw [spectrum.mem_iff, map_add, ← Algebra.algebraMap_eq_smul_one, add_sub_add_right_eq_sub]
    exact spectrum.mem_iff.mp ht
  have hnn_val : 0 ≤ t + η := spectrum_nonneg_of_nonneg hge_neg hspec_shift
  linarith

end UnitalSpectrumLowerBound

/-- Approximates a positive ambient element $x$ close to a closed $C^*$-subalgebra $B$ by a
positive element $a' \in B_+$. -/
lemma exists_positive_approx_of_near_positive {E : Type*} [NonUnitalCStarAlgebra E]
    [PartialOrder E] [StarOrderedRing E]
    (B : NonUnitalStarSubalgebra ℂ E) [IsClosed (B : Set E)]
    {x w : E} (hx_nn : 0 ≤ x) (hwB : w ∈ B) {η : ℝ} (hη : 0 < η) (hxw : ‖x - w‖ < η) :
    ∃ a' ∈ B, 0 ≤ a' ∧ ‖x - a'‖ < 2 * η := by
  let a_sa : E := (1 / 2 : ℝ) • (w + star w)
  have ha_sa_mem : a_sa ∈ B := by
    have hsmul : ((1 / 2 : ℝ) : ℂ) • (w + star w) = a_sa := algebraMap_smul ℂ (1 / 2 : ℝ) _
    exact hsmul ▸ B.smul_mem ((1 / 2 : ℝ) : ℂ) (B.add_mem hwB (star_mem (s := B) hwB))
  have ha_sa_sa : IsSelfAdjoint a_sa := by
    rw [IsSelfAdjoint, star_smul, star_add, star_star, add_comm]
    rfl
  have hxa_sa : ‖x - a_sa‖ < η := by
    have hsplit : x - a_sa = (1 / 2 : ℝ) • (x - w) + (1 / 2 : ℝ) • star (x - w) := by
      have h1 : x = (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • x := by
        rw [← add_smul]; norm_num
      dsimp [a_sa]
      rw [star_sub, hx_nn.isSelfAdjoint.star_eq, smul_add, smul_sub, smul_sub]
      nth_rw 1 [h1]
      abel
    rw [hsplit]
    calc ‖(1 / 2 : ℝ) • (x - w) + (1 / 2 : ℝ) • star (x - w)‖
        ≤ ‖(1 / 2 : ℝ) • (x - w)‖ + ‖(1 / 2 : ℝ) • star (x - w)‖ := norm_add_le _ _
      _ = (1 / 2 : ℝ) * ‖x - w‖ + (1 / 2 : ℝ) * ‖x - w‖ := by
          rw [norm_smul, norm_smul, norm_star, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      _ = ‖x - w‖ := by ring
      _ < η := hxw
  let posPart : ℝ → ℝ := fun t ↦ max t 0
  have hpos_cont : Continuous posPart := continuous_id.max continuous_const
  have hpos0 : posPart 0 = 0 := by simp [posPart]
  let a' : E := cfcₙ posPart a_sa
  have ha'B : a' ∈ B := cfcₙ_mem posPart ha_sa_mem
  have ha'_nn : 0 ≤ a' := cfcₙ_nonneg fun t _ ↦ le_max_right _ _
  have ha'_sa : ‖a' - a_sa‖ ≤ η := by
    have hsub_eq : a' - a_sa = cfcₙ (fun t : ℝ ↦ posPart t - t) a_sa := by
      rw [cfcₙ_sub posPart (fun t : ℝ ↦ t) a_sa hpos_cont.continuousOn hpos0 continuousOn_id rfl,
        cfcₙ_id' ℝ a_sa ha_sa_sa]
    rw [hsub_eq]
    refine norm_cfcₙ_le fun t ht ↦ ?_
    have hlow : -η ≤ t := by
      have h0 := ((hx_nn.isSelfAdjoint.sub ha_sa_sa).inr ℂ).le_algebraMap_norm_self
      rw [Algebra.algebraMap_eq_smul_one, Unitization.norm_inr, Unitization.inr_sub] at h0
      have hdiff :
          (x : Unitization ℂ E) - (a_sa : Unitization ℂ E) ≤ η • (1 : Unitization ℂ E) :=
        h0.trans (smul_le_smul_of_nonneg_right hxa_sa.le zero_le_one)
      have ht_U : t ∈ spectrum ℝ (a_sa : Unitization ℂ E) := by
        have hqC : (t : ℂ) ∈ quasispectrum ℂ a_sa := quasispectrum.algebraMap_mem ℂ ht
        rw [Unitization.quasispectrum_eq_spectrum_inr (R := ℂ) a_sa] at hqC
        exact (spectrum.algebraMap_mem_iff ℂ (R := ℝ) (A := Unitization ℂ E)).mp hqC
      exact neg_le_of_mem_spectrum_of_sub_le_smul_one (Unitization.inr_nonneg x hx_nn) hdiff ht_U
    dsimp [posPart]
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · by_cases ht0 : 0 ≤ t
      · rw [max_eq_left ht0]; linarith
      · push Not at ht0; rw [max_eq_right ht0.le]; linarith
    · by_cases ht0 : 0 ≤ t
      · rw [max_eq_left ht0]; linarith
      · push Not at ht0; rw [max_eq_right ht0.le]; linarith
  refine ⟨a', ha'B, ha'_nn, ?_⟩
  calc ‖x - a'‖ ≤ ‖x - a_sa‖ + ‖a_sa - a'‖ := norm_sub_le_norm_sub_add_norm_sub x a_sa a'
    _ < η + η := by rw [norm_sub_rev a_sa a']; exact add_lt_add_of_lt_of_le hxa_sa ha'_sa
    _ = 2 * η := by ring

/-- Upper-left zero-padding of `L` diagonal copies of `X ≥ 0` is bounded above in the $C^*$-order by
`R` diagonal copies of `X`. -/
lemma padToMatrix_repeatBlockMatrix_le {E : Type*} [NonUnitalCStarAlgebra E] [PartialOrder E]
    [StarOrderedRing E] {L R M : ℕ}
    {X : CStarMatrix (Fin M) (Fin M) E} (hX : 0 ≤ X) :
    padToMatrix (R * M) (repeatBlockMatrix L X) ≤ repeatBlockMatrix R X := by
  rw [← sub_nonneg, CStarMatrix.nonneg_iff_forall_sum_nonneg]
  intro v
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  have hsum_eq :
      (∑ i : Fin (R * M), ∑ j : Fin (R * M),
        star (v i) * (repeatBlockMatrix R X -
          padToMatrix (R * M) (repeatBlockMatrix L X)) i j * v j) =
      ∑ q : Fin R,
        if q.1 < L then 0 else
          ∑ a : Fin M, ∑ b : Fin M,
            star (v (finProdFinEquiv (q, a))) * X a b * v (finProdFinEquiv (q, b)) := by
    let D := repeatBlockMatrix R X - padToMatrix (R * M) (repeatBlockMatrix L X)
    change (∑ i : Fin (R * M), ∑ j : Fin (R * M), star (v i) * D i j * v j) = _
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hdiag (a : Fin M) :
        (∑ j : Fin (R * M), star (v (finProdFinEquiv (q, a))) *
            D (finProdFinEquiv (q, a)) j * v j) =
        ∑ b : Fin M,
          star (v (finProdFinEquiv (q, a))) *
            D (finProdFinEquiv (q, a)) (finProdFinEquiv (q, b)) *
            v (finProdFinEquiv (q, b)) := by
      rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
      refine Finset.sum_eq_single q (fun q₁ _ hne ↦ Finset.sum_eq_zero fun q₂ _ ↦ ?_)
        (fun hmem ↦ absurd (Finset.mem_univ _) hmem)
      have hrb : repeatBlockMatrix R X (finProdFinEquiv (q, a)) (finProdFinEquiv (q₁, q₂)) = 0 := by
        simp [repeatBlockMatrix_apply, Ne.symm hne]
      have hpad : padToMatrix (R * M) (repeatBlockMatrix L X)
          (finProdFinEquiv (q, a)) (finProdFinEquiv (q₁, q₂)) = 0 := by
        rw [padToMatrix_apply]
        split_ifs with hp1 hq1
        · have hdiv1 : (finProdFinEquiv (q, a)).1 / M = q.1 := by
            have hval : (finProdFinEquiv (q, a)).1 = a.1 + M * q.1 := by simp
            rw [hval, Nat.add_mul_div_left _ _ hM, Nat.div_eq_of_lt a.2, zero_add]
          have hdiv2 : (finProdFinEquiv (q₁, q₂)).1 / M = q₁.1 := by
            have hval : (finProdFinEquiv (q₁, q₂)).1 = q₂.1 + M * q₁.1 := by simp
            rw [hval, Nat.add_mul_div_left _ _ hM, Nat.div_eq_of_lt q₂.2, zero_add]
          rw [repeatBlockMatrix_apply]
          have hne_fin :
              (finProdFinEquiv.symm (⟨(finProdFinEquiv (q, a)).1, hp1⟩ : Fin (L * M))).1 ≠
                (finProdFinEquiv.symm (⟨(finProdFinEquiv (q₁, q₂)).1, hq1⟩ : Fin (L * M))).1 := by
            intro heq
            have hv := congrArg Fin.val heq
            simp only [finProdFinEquiv_symm_apply, Fin.divNat, hdiv1, hdiv2] at hv
            exact hne (Fin.ext hv.symm)
          simp only [hne_fin, ↓reduceIte]
        · rfl
        · rfl
      have hD0 : D (finProdFinEquiv (q, a)) (finProdFinEquiv (q₁, q₂)) = 0 := by
        dsimp only [D]; rw [CStarMatrix.sub_apply, hrb, hpad, sub_self]
      rw [hD0, mul_zero, zero_mul]
    simp_rw [hdiag]
    by_cases hq_lt : q.1 < L
    · simp only [hq_lt, ↓reduceIte]
      refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
      have hval1 : (finProdFinEquiv (q, a)).1 = a.1 + M * q.1 := by simp
      have hval2 : (finProdFinEquiv (q, b)).1 = b.1 + M * q.1 := by simp
      have hlt1 : (finProdFinEquiv (q, a)).1 < L * M := by
        rw [hval1]; nlinarith [a.2]
      have hlt2 : (finProdFinEquiv (q, b)).1 < L * M := by
        rw [hval2]; nlinarith [b.2]
      have hrb :
          repeatBlockMatrix R X (finProdFinEquiv (q, a)) (finProdFinEquiv (q, b)) = X a b := by
        simp [repeatBlockMatrix_apply]
      have hdiv1 : (finProdFinEquiv (q, a)).1 / M = q.1 := by
        rw [hval1, Nat.add_mul_div_left _ _ hM, Nat.div_eq_of_lt a.2, zero_add]
      have hdiv2 : (finProdFinEquiv (q, b)).1 / M = q.1 := by
        rw [hval2, Nat.add_mul_div_left _ _ hM, Nat.div_eq_of_lt b.2, zero_add]
      have hmod1 : (finProdFinEquiv (q, a)).1 % M = a.1 := by
        rw [hval1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a.2]
      have hmod2 : (finProdFinEquiv (q, b)).1 % M = b.1 := by
        rw [hval2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b.2]
      have hpad : padToMatrix (R * M) (repeatBlockMatrix L X)
          (finProdFinEquiv (q, a)) (finProdFinEquiv (q, b)) = X a b := by
        simp only [padToMatrix_apply, hlt1, hlt2, ↓reduceDIte, repeatBlockMatrix_apply,
          finProdFinEquiv_symm_apply, Fin.divNat, Fin.modNat, hdiv1, hdiv2, hmod1, hmod2,
          ↓reduceIte, Fin.eta]
      have hD0 : D (finProdFinEquiv (q, a)) (finProdFinEquiv (q, b)) = 0 := by
        dsimp only [D]; rw [CStarMatrix.sub_apply, hrb, hpad, sub_self]
      rw [hD0, mul_zero, zero_mul]
    · simp only [hq_lt, ↓reduceIte]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      have hval1 : (finProdFinEquiv (q, a)).1 = a.1 + M * q.1 := by simp
      have hge1 : ¬ (finProdFinEquiv (q, a)).1 < L * M := by
        rw [hval1, not_lt]; nlinarith [a.2]
      have hrb :
          repeatBlockMatrix R X (finProdFinEquiv (q, a)) (finProdFinEquiv (q, b)) = X a b := by
        simp [repeatBlockMatrix_apply]
      have hpad : padToMatrix (R * M) (repeatBlockMatrix L X)
          (finProdFinEquiv (q, a)) (finProdFinEquiv (q, b)) = 0 := by
        simp only [padToMatrix_apply, hge1, ↓reduceDIte]
      have hDX : D (finProdFinEquiv (q, a)) (finProdFinEquiv (q, b)) = X a b := by
        dsimp only [D]; rw [CStarMatrix.sub_apply, hrb, hpad, sub_zero]
      rw [hDX]
  rw [hsum_eq]
  rw [CStarMatrix.nonneg_iff_forall_sum_nonneg] at hX
  refine Finset.sum_nonneg fun q _ ↦ ?_
  split_ifs
  · exact le_rfl
  · exact hX (fun a ↦ v (finProdFinEquiv (q, a)))

private def npowSuccH {R : Type*} [NonUnitalRing R] (x : R) : ℕ → R
  | 0 => x
  | k + 1 => x * npowSuccH x k

private lemma cfcₙ_pow_succH {E : Type*} [NonUnitalCStarAlgebra E] (x : E) (hx : IsSelfAdjoint x) :
    ∀ k : ℕ, cfcₙ (fun t : ℝ ↦ t ^ (k + 1)) x = npowSuccH x k
  | 0 => by
    have hfun : (fun t : ℝ ↦ t ^ 1) = fun t : ℝ ↦ t := funext fun t ↦ pow_one t
    rw [hfun, cfcₙ_id' ℝ x hx, npowSuccH]
  | k + 1 => by
    have hfun : (fun t : ℝ ↦ t ^ (k + 2)) = fun t : ℝ ↦ id t * t ^ (k + 1) :=
      funext fun t ↦ pow_succ' t (k + 1)
    rw [hfun, cfcₙ_mul id (fun t : ℝ ↦ t ^ (k + 1)) x continuousOn_id rfl
      (continuous_pow (k + 1)).continuousOn (by simp),
      cfcₙ_id ℝ x hx, cfcₙ_pow_succH x hx k, npowSuccH]

/-- Orthogonal block diagonal `u ⊕ v` is Cuntz subequivalent to the padded sum `u + v` whenever
`u, v ≥ 0` and `u * v = 0`. -/
lemma blockDiagMatrix_cuntzSubequiv_padToMatrix_add_of_mul_eq_zero {E : Type*}
    [NonUnitalCStarAlgebra E] [PartialOrder E] [StarOrderedRing E] {M : ℕ}
    {u v : CStarMatrix (Fin M) (Fin M) E} (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u * v = 0) :
    CStarAlgebra.CuntzSubequiv (blockDiagMatrix u v) (padToMatrix (M + M) (u + v)) := by
  intro ε hε
  have h_approx (w : CStarMatrix (Fin M) (Fin M) E) (hw : 0 ≤ w) :
      ∃ δ : ℝ, 0 < δ ∧
        ‖cfcₙ (CStarAlgebra.ratSatFun δ) w * w * cfcₙ (CStarAlgebra.ratSatFun δ) w - w‖ <
          ε / 3 := by
    refine ⟨min 1 (ε / 12), by positivity, ?_⟩
    set δ := min 1 (ε / 12)
    have hδ_pos : 0 < δ := by positivity
    let f := CStarAlgebra.ratSatFun δ
    have hf_c : Continuous f := CStarAlgebra.continuous_ratSatFun hδ_pos
    have hconj : cfcₙ f w * w * cfcₙ f w - w = cfcₙ (fun t : ℝ ↦ f t * t * f t - t) w := by
      have hc1 := cfcₙ_mul f id w hf_c.continuousOn (CStarAlgebra.ratSatFun_zero δ)
        continuousOn_id rfl
      have hc2 := cfcₙ_mul (fun t ↦ f t * id t) f w
        (hf_c.mul continuous_id).continuousOn (by simp)
        hf_c.continuousOn (CStarAlgebra.ratSatFun_zero δ)
      have hid_w : cfcₙ (id : ℝ → ℝ) w = w := cfcₙ_id' ℝ w hw.isSelfAdjoint
      calc cfcₙ f w * w * cfcₙ f w - w
          = cfcₙ f w * cfcₙ id w * cfcₙ f w - cfcₙ id w := by rw [hid_w]
        _ = cfcₙ (fun t ↦ f t * id t * f t) w - cfcₙ id w := by rw [← hc1, ← hc2]
        _ = cfcₙ (fun t : ℝ ↦ f t * t * f t - t) w :=
            (cfcₙ_sub (fun t ↦ f t * id t * f t) id w
              ((hf_c.mul continuous_id).mul hf_c).continuousOn (by simp)
              continuousOn_id rfl).symm
    rw [hconj]
    refine (norm_cfcₙ_le (c := 2 * δ) fun t ht ↦ ?_).trans_lt ?_
    · have ht0 : 0 ≤ t := quasispectrum_nonneg_of_nonneg w hw t ht
      have hden : 0 < t + δ := add_pos_of_nonneg_of_pos ht0 hδ_pos
      have hval : f t * t * f t - t = -(δ * t * (2 * t + δ) / (t + δ) ^ 2) := by
        dsimp [f]; rw [CStarAlgebra.ratSatFun_apply, max_eq_left ht0]; field_simp; ring
      rw [hval, norm_neg, Real.norm_of_nonneg (by positivity), div_le_iff₀ (sq_pos_of_pos hden)]
      nlinarith [sq_nonneg t, sq_nonneg δ, mul_nonneg hδ_pos.le ht0]
    · calc 2 * δ ≤ 2 * (ε / 12) := mul_le_mul_of_nonneg_left (min_le_right _ _) zero_le_two
        _ < ε / 3 := by linarith
  have hcfc_orth {x y : CStarMatrix (Fin M) (Fin M) E} (hx : IsSelfAdjoint x) (hxy : x * y = 0)
      {f : ℝ → ℝ} (hf : Continuous f) (hf0 : f 0 = 0) :
      cfcₙ f x * y = 0 := by
    by_cases hy0 : y = 0
    · simp [hy0]
    have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    let B : ℝ := ‖x‖ + 1
    refine sub_eq_zero.mp (norm_eq_zero.mp
      (le_antisymm (le_of_forall_pos_lt_add fun η hη ↦ ?_) (norm_nonneg _)))
    rw [zero_add]
    obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-B) B f
      hf.continuousOn (η / (4 * ‖y‖)) (div_pos hη (by positivity))
    let g : ℝ → ℝ := fun t ↦ p.eval t - p.eval 0
    have hg_c : Continuous g := p.continuous.sub continuous_const
    have hg0 : g 0 = 0 := sub_self _
    have hpow_y : ∀ m : ℕ, npowSuccH x m * y = 0 := by
      intro m
      induction m with
      | zero => simpa [npowSuccH] using hxy
      | succ m ih =>
        calc npowSuccH x (m + 1) * y = (x * npowSuccH x m) * y := by simp [npowSuccH]
          _ = x * (npowSuccH x m * y) := mul_assoc _ _ _
          _ = 0 := by rw [ih, mul_zero]
    have hpoly : cfcₙ g x * y = 0 := by
      have hp_ind : ∀ q : Polynomial ℝ, cfcₙ (fun t : ℝ ↦ q.eval t - q.eval 0) x * y = 0 := by
        intro q
        induction q using Polynomial.induction_on' with
        | add q₁ q₂ ih₁ ih₂ =>
          have hfun : (fun t : ℝ ↦ (q₁ + q₂).eval t - (q₁ + q₂).eval 0) =
              fun t : ℝ ↦ (q₁.eval t - q₁.eval 0) + (q₂.eval t - q₂.eval 0) := by
            ext t; simp only [Polynomial.eval_add]; ring
          rw [hfun,
            cfcₙ_add (fun t : ℝ ↦ q₁.eval t - q₁.eval 0) (fun t : ℝ ↦ q₂.eval t - q₂.eval 0)
              x (q₁.continuous.sub continuous_const).continuousOn (sub_self _)
              (q₂.continuous.sub continuous_const).continuousOn (sub_self _),
            add_mul, ih₁, ih₂, add_zero]
        | monomial k a =>
          cases k with
          | zero =>
            have hfun : (fun t : ℝ ↦ (Polynomial.monomial 0 a).eval t -
                (Polynomial.monomial 0 a).eval 0) = (0 : ℝ → ℝ) := by ext t; simp
            rw [hfun, cfcₙ_zero, zero_mul]
          | succ m =>
            have hfun : (fun t : ℝ ↦ (Polynomial.monomial (m + 1) a).eval t -
                (Polynomial.monomial (m + 1) a).eval 0) = fun t : ℝ ↦ a * t ^ (m + 1) := by
              ext t; simp [zero_pow (Nat.succ_ne_zero m)]
            have hpow_m : cfcₙ (fun t : ℝ ↦ t ^ (m + 1)) x = npowSuccH x m :=
              cfcₙ_pow_succH x hx m
            rw [hfun,
              cfcₙ_const_mul a (fun t : ℝ ↦ t ^ (m + 1)) x
                (continuous_pow (m + 1)).continuousOn (by simp),
              hpow_m, smul_mul_assoc, hpow_y m, smul_zero]
      exact hp_ind p
    have hg_approx : ‖cfcₙ f x - cfcₙ g x‖ ≤ η / (2 * ‖y‖) := by
      rw [← cfcₙ_sub f g x hf.continuousOn hf0 hg_c.continuousOn hg0]
      refine norm_cfcₙ_le fun t ht ↦ ?_
      have ht_norm := NonUnitalIsometricContinuousFunctionalCalculus.norm_quasispectrum_le x ht hx
      rw [Real.norm_eq_abs, abs_le] at ht_norm
      have ht_mem : t ∈ Set.Icc (-B) B := ⟨by dsimp [B]; linarith, by dsimp [B]; linarith⟩
      have h0_mem : (0 : ℝ) ∈ Set.Icc (-B) B :=
        ⟨by dsimp [B]; linarith [norm_nonneg x], by dsimp [B]; linarith [norm_nonneg x]⟩
      have hpt := hp t ht_mem
      have hp0 := hp 0 h0_mem
      rw [abs_sub_comm] at hpt
      have hdiff : f t - g t = (f t - p.eval t) + (p.eval 0 - f 0) := by
        dsimp [g]; rw [hf0]; ring
      rw [Real.norm_eq_abs, hdiff]
      exact ((abs_add_le _ _).trans (add_le_add hpt.le hp0.le)).trans_eq (by ring)
    have hsplit : cfcₙ f x * y - 0 = (cfcₙ f x - cfcₙ g x) * y := by
      rw [sub_zero, sub_mul, hpoly, sub_zero]
    rw [hsplit]
    calc ‖(cfcₙ f x - cfcₙ g x) * y‖ ≤ ‖cfcₙ f x - cfcₙ g x‖ * ‖y‖ := norm_mul_le _ _
      _ ≤ (η / (2 * ‖y‖)) * ‖y‖ := mul_le_mul_of_nonneg_right hg_approx hy_pos.le
      _ = η / 2 := by field_simp
      _ < η := half_lt_self hη
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := h_approx u hu
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := h_approx v hv
  let eu := cfcₙ (CStarAlgebra.ratSatFun δ₁) u
  let ev := cfcₙ (CStarAlgebra.ratSatFun δ₂) v
  have heu_sa : IsSelfAdjoint eu := IsSelfAdjoint.cfcₙ
  have hev_sa : IsSelfAdjoint ev := IsSelfAdjoint.cfcₙ
  have hvu : v * u = 0 := by
    simpa [star_mul, hu.isSelfAdjoint.star_eq, hv.isSelfAdjoint.star_eq] using congrArg star huv
  have heu_v : eu * v = 0 := hcfc_orth hu.isSelfAdjoint huv
    (CStarAlgebra.continuous_ratSatFun hδ₁_pos) (CStarAlgebra.ratSatFun_zero δ₁)
  have hev_u : ev * u = 0 := hcfc_orth hv.isSelfAdjoint hvu
    (CStarAlgebra.continuous_ratSatFun hδ₂_pos) (CStarAlgebra.ratSatFun_zero δ₂)
  have hv_eu : v * eu = 0 := by
    simpa [star_mul, heu_sa.star_eq, hv.isSelfAdjoint.star_eq] using congrArg star heu_v
  have hu_ev : u * ev = 0 := by
    simpa [star_mul, hev_sa.star_eq, hu.isSelfAdjoint.star_eq] using congrArg star hev_u
  let W₀ : CStarMatrix (Fin (M + M)) (Fin (M + M)) E :=
    CStarMatrix.ofMatrix <| Matrix.of fun i j ↦
      if hi : i.1 < M then
        if hj : j.1 < M then eu ⟨i.1, hi⟩ ⟨j.1, hj⟩
        else ev ⟨i.1, hi⟩ ⟨j.1 - M, by omega⟩
      else 0
  have hW₀_cast_cast (i j : Fin M) : W₀ (Fin.castAdd M i) (Fin.castAdd M j) = eu i j := by
    simp [W₀, Fin.castAdd, i.2, j.2]
  have hW₀_cast_nat (i j : Fin M) : W₀ (Fin.castAdd M i) (Fin.natAdd M j) = ev i j := by
    have hge : ¬ (M + j.1) < M := by omega
    simp [W₀, Fin.castAdd, Fin.natAdd, i.2, hge]
  have hW₀_nat (i : Fin M) (j : Fin (M + M)) : W₀ (Fin.natAdd M i) j = 0 := by
    have hge : ¬ (M + i.1) < M := by omega
    simp [W₀, Fin.natAdd, hge]
  have hpad_cast_cast (i j : Fin M) :
      padToMatrix (M + M) (u + v) (Fin.castAdd M i) (Fin.castAdd M j) = (u + v) i j := by
    simp [padToMatrix_apply, Fin.castAdd, i.2, j.2]
  have hpad_nat_right (i : Fin (M + M)) (j : Fin M) :
      padToMatrix (M + M) (u + v) i (Fin.natAdd M j) = 0 := by
    have hge : ¬ (M + j.1) < M := by omega
    simp [padToMatrix_apply, Fin.natAdd, hge]
  have hprod_cast (i : Fin M) (x : Fin (M + M)) :
      (star W₀ * padToMatrix (M + M) (u + v)) (Fin.castAdd M i) x =
        if hx : x.1 < M then (star eu * (u + v)) i ⟨x.1, hx⟩ else 0 := by
    simp only [CStarMatrix.mul_apply, CStarMatrix.star_apply]
    rw [Fin.sum_univ_add, add_eq_left.mpr (Finset.sum_eq_zero fun y _ ↦ by
      rw [hW₀_nat, star_zero, zero_mul])]
    simp_rw [hW₀_cast_cast]
    by_cases hx : x.1 < M
    · simp only [hx, dite_true]
      have hx_eq : x = Fin.castAdd M ⟨x.1, hx⟩ := Fin.ext rfl
      conv_lhs => rw [hx_eq]
      simp_rw [hpad_cast_cast]
    · simp only [hx, dite_false]
      have hx_eq : x = Fin.natAdd M ⟨x.1 - M, by omega⟩ :=
        Fin.ext (by simp [Fin.natAdd]; omega)
      rw [hx_eq]
      refine Finset.sum_eq_zero fun y _ ↦ ?_
      rw [hpad_nat_right, mul_zero]
  have hprod_nat (i : Fin M) (x : Fin (M + M)) :
      (star W₀ * padToMatrix (M + M) (u + v)) (Fin.natAdd M i) x =
        if hx : x.1 < M then (star ev * (u + v)) i ⟨x.1, hx⟩ else 0 := by
    simp only [CStarMatrix.mul_apply, CStarMatrix.star_apply]
    rw [Fin.sum_univ_add, add_eq_left.mpr (Finset.sum_eq_zero fun y _ ↦ by
      rw [hW₀_nat, star_zero, zero_mul])]
    simp_rw [hW₀_cast_nat]
    by_cases hx : x.1 < M
    · simp only [hx, dite_true]
      have hx_eq : x = Fin.castAdd M ⟨x.1, hx⟩ := Fin.ext rfl
      conv_lhs => rw [hx_eq]
      simp_rw [hpad_cast_cast]
    · simp only [hx, dite_false]
      have hx_eq : x = Fin.natAdd M ⟨x.1 - M, by omega⟩ :=
        Fin.ext (by simp [Fin.natAdd]; omega)
      rw [hx_eq]
      refine Finset.sum_eq_zero fun y _ ↦ ?_
      rw [hpad_nat_right, mul_zero]
  refine ⟨W₀, ?_⟩
  have hmul_eq :
      star W₀ * padToMatrix (M + M) (u + v) * W₀ - blockDiagMatrix u v =
        blockDiagMatrix (eu * u * eu - u) (ev * v * ev - v) := by
    ext i j
    simp only [CStarMatrix.sub_apply]
    refine Fin.addCases (fun i₁ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j)
      (fun i₂ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j) i
    · have h1 :
          (star W₀ * padToMatrix (M + M) (u + v) * W₀) (Fin.castAdd M i₁) (Fin.castAdd M j₁) =
            (star eu * (u + v) * eu) i₁ j₁ := by
        rw [CStarMatrix.mul_apply (M := star W₀ * padToMatrix (M + M) (u + v)) (N := W₀),
          Fin.sum_univ_add, add_eq_left.mpr (Finset.sum_eq_zero fun x _ ↦
            mul_eq_zero_of_right _ (hW₀_nat x _))]
        simp only [hprod_cast, hW₀_cast_cast, Fin.val_castAdd, Fin.is_lt, ↓reduceDIte, Fin.eta]
        rw [← CStarMatrix.mul_apply]
      rw [h1, heu_sa.star_eq, mul_add, add_mul, heu_v, zero_mul, add_zero]
      simp [blockDiagMatrix_apply, Fin.castAdd, i₁.2, j₁.2]
    · have h1 :
          (star W₀ * padToMatrix (M + M) (u + v) * W₀) (Fin.castAdd M i₁) (Fin.natAdd M j₂) =
            (star eu * (u + v) * ev) i₁ j₂ := by
        rw [CStarMatrix.mul_apply (M := star W₀ * padToMatrix (M + M) (u + v)) (N := W₀),
          Fin.sum_univ_add, add_eq_left.mpr (Finset.sum_eq_zero fun x _ ↦
            mul_eq_zero_of_right _ (hW₀_nat x _))]
        simp only [hprod_cast, hW₀_cast_nat, Fin.val_castAdd, Fin.is_lt, ↓reduceDIte, Fin.eta]
        rw [← CStarMatrix.mul_apply]
      have hge : ¬ (M + j₂.1) < M := by omega
      rw [h1, heu_sa.star_eq, mul_add, add_mul, heu_v, zero_mul, add_zero,
        mul_assoc, hu_ev, mul_zero]
      simp [blockDiagMatrix_apply, Fin.castAdd, Fin.natAdd, i₁.2, hge]
    · have h1 :
          (star W₀ * padToMatrix (M + M) (u + v) * W₀) (Fin.natAdd M i₂) (Fin.castAdd M j₁) =
            (star ev * (u + v) * eu) i₂ j₁ := by
        rw [CStarMatrix.mul_apply (M := star W₀ * padToMatrix (M + M) (u + v)) (N := W₀),
          Fin.sum_univ_add, add_eq_left.mpr (Finset.sum_eq_zero fun x _ ↦
            mul_eq_zero_of_right _ (hW₀_nat x _))]
        simp only [hprod_nat, hW₀_cast_cast, Fin.val_castAdd, Fin.is_lt, ↓reduceDIte, Fin.eta]
        rw [← CStarMatrix.mul_apply]
      have hge : ¬ (M + i₂.1) < M := by omega
      rw [h1, hev_sa.star_eq, mul_add, add_mul, hev_u, zero_mul, zero_add,
        mul_assoc, hv_eu, mul_zero]
      simp [blockDiagMatrix_apply, Fin.castAdd, Fin.natAdd, j₁.2, hge]
    · have h1 :
          (star W₀ * padToMatrix (M + M) (u + v) * W₀) (Fin.natAdd M i₂) (Fin.natAdd M j₂) =
            (star ev * (u + v) * ev) i₂ j₂ := by
        rw [CStarMatrix.mul_apply (M := star W₀ * padToMatrix (M + M) (u + v)) (N := W₀),
          Fin.sum_univ_add, add_eq_left.mpr (Finset.sum_eq_zero fun x _ ↦
            mul_eq_zero_of_right _ (hW₀_nat x _))]
        simp only [hprod_nat, hW₀_cast_nat, Fin.val_castAdd, Fin.is_lt, ↓reduceDIte, Fin.eta]
        rw [← CStarMatrix.mul_apply]
      have hge1 : ¬ (M + i₂.1) < M := by omega
      have hge2 : ¬ (M + j₂.1) < M := by omega
      rw [h1, hev_sa.star_eq, mul_add, add_mul, hev_u, zero_mul, zero_add]
      simp [blockDiagMatrix_apply, Fin.natAdd, hge1, hge2]
  rw [hmul_eq, CStarMatrix.norm_def]
  have hop_le :
      ‖CStarMatrix.toCLM (blockDiagMatrix (eu * u * eu - u) (ev * v * ev - v))‖ ≤ ε / 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
    have hsq_le :
        ‖CStarMatrix.toCLM (blockDiagMatrix (eu * u * eu - u) (ev * v * ev - v)) w‖ ^ 2 ≤
          ((ε / 2) * ‖w‖) ^ 2 := by
      rw [WithCStarModule.pi_norm_sq
        (x := CStarMatrix.toCLM (blockDiagMatrix (eu * u * eu - u) (ev * v * ev - v)) w),
        mul_pow]
      let w₁ : C⋆ᵐᵒᵈ(E, Fin M → E) :=
        (WithCStarModule.equiv E (Fin M → E)).symm fun i : Fin M ↦ w (Fin.castAdd M i)
      let w₂ : C⋆ᵐᵒᵈ(E, Fin M → E) :=
        (WithCStarModule.equiv E (Fin M → E)).symm fun i : Fin M ↦ w (Fin.natAdd M i)
      have hw_split :
          (∑ i : Fin (M + M), inner E (w i) (w i)) =
            (∑ i : Fin M, inner E (w₁ i) (w₁ i)) + (∑ i : Fin M, inner E (w₂ i) (w₂ i)) := by
        rw [Fin.sum_univ_add]
        rfl
      have hw₁_le : ‖w₁‖ ^ 2 ≤ ‖w‖ ^ 2 := by
        rw [WithCStarModule.pi_norm_sq, WithCStarModule.pi_norm_sq, hw_split]
        exact CStarAlgebra.norm_le_norm_of_le_of_nonneg
          (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ CStarModule.inner_self_nonneg))
          (Finset.sum_nonneg fun _ _ ↦ CStarModule.inner_self_nonneg)
      have hw₂_le : ‖w₂‖ ^ 2 ≤ ‖w‖ ^ 2 := by
        rw [WithCStarModule.pi_norm_sq, WithCStarModule.pi_norm_sq, hw_split]
        exact CStarAlgebra.norm_le_norm_of_le_of_nonneg
          (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ CStarModule.inner_self_nonneg))
          (Finset.sum_nonneg fun _ _ ↦ CStarModule.inner_self_nonneg)
      have hblock1 : ∀ i : Fin M,
          CStarMatrix.toCLM (blockDiagMatrix (eu * u * eu - u) (ev * v * ev - v)) w
            (Fin.castAdd M i) = CStarMatrix.toCLM (eu * u * eu - u) w₁ i := by
        intro i
        simp only [CStarMatrix.toCLM_apply_eq_sum, WithCStarModule.equiv_symm_pi_apply]
        rw [Fin.sum_univ_add]
        have hsum2 : (∑ j : Fin M,
            w (Fin.natAdd M j) *
              blockDiagMatrix (eu * u * eu - u) (ev * v * ev - v)
                (Fin.natAdd M j) (Fin.castAdd M i)) = 0 :=
          Finset.sum_eq_zero fun j _ ↦ by simp [blockDiagMatrix_apply, Fin.natAdd]
        rw [hsum2, add_zero]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [blockDiagMatrix_apply, Fin.castAdd, w₁, WithCStarModule.equiv_symm_pi_apply]
      have hblock2 : ∀ i : Fin M,
          CStarMatrix.toCLM (blockDiagMatrix (eu * u * eu - u) (ev * v * ev - v)) w
            (Fin.natAdd M i) = CStarMatrix.toCLM (ev * v * ev - v) w₂ i := by
        intro i
        simp only [CStarMatrix.toCLM_apply_eq_sum, WithCStarModule.equiv_symm_pi_apply]
        rw [Fin.sum_univ_add]
        have hsum1 : (∑ j : Fin M,
            w (Fin.castAdd M j) *
              blockDiagMatrix (eu * u * eu - u) (ev * v * ev - v)
                (Fin.castAdd M j) (Fin.natAdd M i)) = 0 :=
          Finset.sum_eq_zero fun j _ ↦ by simp [blockDiagMatrix_apply, Fin.natAdd]
        rw [hsum1, zero_add]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [blockDiagMatrix_apply, Fin.natAdd, Fin.eta, w₂, WithCStarModule.equiv_symm_pi_apply]
      rw [Fin.sum_univ_add]
      simp_rw [hblock1, hblock2]
      refine (norm_add_le _ _).trans ?_
      rw [← WithCStarModule.pi_norm_sq, ← WithCStarModule.pi_norm_sq]
      have hle1 :
          ‖CStarMatrix.toCLM (eu * u * eu - u) w₁‖ ^ 2 ≤ (ε / 3) ^ 2 * ‖w₁‖ ^ 2 := by
        have h : ‖CStarMatrix.toCLM (eu * u * eu - u) w₁‖ ≤ (ε / 3) * ‖w₁‖ :=
          (ContinuousLinearMap.le_opNorm (CStarMatrix.toCLM (eu * u * eu - u)) w₁).trans
            (mul_le_mul_of_nonneg_right (by rw [← CStarMatrix.norm_def]; exact hδ₁.le)
              (norm_nonneg w₁))
        calc ‖CStarMatrix.toCLM (eu * u * eu - u) w₁‖ ^ 2
            ≤ ((ε / 3) * ‖w₁‖) ^ 2 := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr h
          _ = (ε / 3) ^ 2 * ‖w₁‖ ^ 2 := by ring
      have hle2 :
          ‖CStarMatrix.toCLM (ev * v * ev - v) w₂‖ ^ 2 ≤ (ε / 3) ^ 2 * ‖w₂‖ ^ 2 := by
        have h : ‖CStarMatrix.toCLM (ev * v * ev - v) w₂‖ ≤ (ε / 3) * ‖w₂‖ :=
          (ContinuousLinearMap.le_opNorm (CStarMatrix.toCLM (ev * v * ev - v)) w₂).trans
            (mul_le_mul_of_nonneg_right (by rw [← CStarMatrix.norm_def]; exact hδ₂.le)
              (norm_nonneg w₂))
        calc ‖CStarMatrix.toCLM (ev * v * ev - v) w₂‖ ^ 2
            ≤ ((ε / 3) * ‖w₂‖) ^ 2 := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr h
          _ = (ε / 3) ^ 2 * ‖w₂‖ ^ 2 := by ring
      calc ‖CStarMatrix.toCLM (eu * u * eu - u) w₁‖ ^ 2 +
              ‖CStarMatrix.toCLM (ev * v * ev - v) w₂‖ ^ 2
          ≤ (ε / 3) ^ 2 * ‖w₁‖ ^ 2 + (ε / 3) ^ 2 * ‖w₂‖ ^ 2 := add_le_add hle1 hle2
        _ ≤ (ε / 3) ^ 2 * ‖w‖ ^ 2 + (ε / 3) ^ 2 * ‖w‖ ^ 2 :=
            add_le_add (mul_le_mul_of_nonneg_left hw₁_le (sq_nonneg _))
              (mul_le_mul_of_nonneg_left hw₂_le (sq_nonneg _))
        _ ≤ (ε / 2) ^ 2 * ‖w‖ ^ 2 := by nlinarith [sq_nonneg ‖w‖, sq_nonneg ε]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq_le
  exact hop_le.trans_lt (half_lt_self hε)

end Helpers

end Papers.arxiv_2310_12548
