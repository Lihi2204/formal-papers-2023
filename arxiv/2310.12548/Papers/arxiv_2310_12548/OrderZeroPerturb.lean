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
public import PaperLib.Analysis.OperatorAlgebraClassification.NuclearIntertwining.Nuclear
public import Papers.arxiv_2310_12548.Defs
public import TauCeti.Analysis.CStarAlgebra.CStarMatrix

import PaperLib.Analysis.OperatorAlgebraClassification.CuntzComparison.CutDown
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import Papers.arxiv_2310_12548.CuntzCalculus
import Papers.arxiv_2310_12548.OrderZeroMatrixUnits
import Papers.arxiv_2310_12548.OrderZeroPerturbHelpers
import Papers.arxiv_2310_12548.RordamContraction

/-!
# Order-Zero Matrix-Unit Perturbation into $C^*$-Subalgebras (Theorem 2.15)

Formalizes **Theorem 2.15** (`\label{thm:2.15}`, Archey–Buck–Phillips `[AJN]` Lemma 1.7) from
Section 2 of George A. Elliott, Qingzhai Fan, and Xiaochun Fang, *Non unital generalized tracially
approximated $C^*$-algebras* (`arXiv:2310.12548`), under standard Lean axioms:

- `exists_orderZero_cpc_perturb`: given $n \ge 1$ and $\varepsilon > 0$,
  there exists $\delta > 0$ such that for every $C^*$-algebra $A$, every closed $C^*$-subalgebra
  $B \subseteq A$, every order-zero completely positive contraction
  $\varphi_0 : \mathrm{M}_n(\mathbb{C}) \to A$, and every positive contraction $x \in B_+$
  ($\|x\| \le 1$) satisfying $\|\varphi_0(e_{j,k}) x - x \varphi_0(e_{j,k})\| < \delta$ and
  $\varphi_0(e_{j,k}) x \in_\delta B$ for all $j, k$, there exists an order-zero completely positive
  contraction $\varphi : \mathrm{M}_n(\mathbb{C}) \to B$ such that
  $\|\varphi_0(z) x - \varphi(z)\| < \varepsilon$ for all $z \in \mathrm{M}_n(\mathbb{C})$ with
  $\|z\| \le 1$.

The finite-dimensional counterexample refuting the literal `< \varepsilon` / `\in_\varepsilon B`
slip in `main.tex` (lines 660–672), using
$A = \mathrm{M}_2(\mathrm{M}_n(\mathbb{C}))$, $B = \mathrm{M}_n(\mathbb{C}) \oplus
\mathrm{M}_n(\mathbb{C})$, $x = 1_A$, and $\varphi_0(z) = U \mathrm{diag}(z, 0) U^*$, is
formalized separately in `Papers/arxiv_2310_12548/OrderZeroPerturbCounterexample.lean`.

## Main declarations

- `Papers.arxiv_2310_12548.exists_orderZero_cpc_perturb`

## Source correspondence

- `main.tex` (`arXiv:2310.12548`):
  - `\label{thm:2.15}` (Archey–Buck–Phillips `[AJN]` Lemma 1.7): `exists_orderZero_cpc_perturb`.

## Formalization Notes

- In `main.tex` (lines 660–672), conditions `(2)`
  and `(3)` print `\|\varphi_0(e_{j,k})x - x\varphi_0(e_{j,k})\| < \varepsilon` and
  `\varphi_0(e_{j,k})x \in_\varepsilon B` instead of `< \delta` and `\in_\delta B`. See
  `Papers/arxiv_2310_12548/OrderZeroPerturbCounterexample.lean` for the explicit counterexample
  refuting both the literal `< \varepsilon` statement and any uniform $\delta$ independent of $n$.
-/

public section
noncomputable section

open Filter Topology WithCStarModule
open scoped CStarAlgebra ComplexOrder Matrix NNReal

namespace Papers.arxiv_2310_12548

/-! ### Main Theorem 2.15: Order-Zero Perturbation into Subalgebras -/

section MainTheorem

private lemma oz_wx_mul_star_sub_le {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {n : ℕ} {φ₀ : CStarMatrix (Fin n) (Fin n) ℂ →CP A}
    (hoz : φ₀.IsOrderZero) (hcontr : φ₀.IsContractive) {x : A} (hx_sa : IsSelfAdjoint x)
    (hx1 : ‖x‖ ≤ 1) {δ : ℝ}
    (hx_comm : ∀ j k : Fin n, ‖ozW φ₀ j k * x - x * ozW φ₀ j k‖ < δ)
    (j k : Fin n) :
    ‖(ozW φ₀ j k * x) * star (ozW φ₀ j k * x) - (ozW φ₀ j j * x) * (ozW φ₀ j j * x)‖ ≤ 3 * δ ∧
      ‖star (ozW φ₀ j k * x) * (ozW φ₀ j k * x) - (ozW φ₀ k k * x) * (ozW φ₀ k k * x)‖ ≤
        4 * δ := by
  have hw := ozW_norm hcontr
  have hδ : 0 ≤ δ := (norm_nonneg _).trans (hx_comm j k).le
  refine ⟨?_, ?_⟩
  · have hcomm2 : ‖x * x * ozW φ₀ k j - ozW φ₀ k j * (x * x)‖ ≤ 2 * δ := by
      have he : x * x * ozW φ₀ k j - ozW φ₀ k j * (x * x) =
          x * (x * ozW φ₀ k j - ozW φ₀ k j * x) + (x * ozW φ₀ k j - ozW φ₀ k j * x) * x := by
        noncomm_ring
      have hc : ‖x * ozW φ₀ k j - ozW φ₀ k j * x‖ ≤ δ := by
        rw [norm_sub_rev]; exact (hx_comm k j).le
      rw [he]
      have s1 := oz_norm_mul_le_left (b := x * ozW φ₀ k j - ozW φ₀ k j * x) hx1
      have s2 := oz_norm_mul_le_right (a := x * ozW φ₀ k j - ozW φ₀ k j * x) hx1
      exact (norm_add_le _ _).trans (by linarith)
    have h1 : (ozW φ₀ j k * x) * star (ozW φ₀ j k * x) - (ozW φ₀ j j * x) * (ozW φ₀ j j * x) =
        ozW φ₀ j k * (x * x * ozW φ₀ k j - ozW φ₀ k j * (x * x)) +
          ozW φ₀ j j * (ozW φ₀ j j * x - x * ozW φ₀ j j) * x := by
      rw [star_mul, ozW_star φ₀ j k, hx_sa.star_eq]
      have h0 : ozW φ₀ j k * ozW φ₀ k j * (x * x) - ozW φ₀ j j * ozW φ₀ j j * (x * x) = 0 := by
        simp only [ozW_apply, orderZero_offDiag_mul_star hoz j k, sub_self]
      calc ozW φ₀ j k * x * (x * ozW φ₀ k j) - ozW φ₀ j j * x * (ozW φ₀ j j * x)
          = (ozW φ₀ j k * x * (x * ozW φ₀ k j) - ozW φ₀ j j * x * (ozW φ₀ j j * x)) -
              (ozW φ₀ j k * ozW φ₀ k j * (x * x) - ozW φ₀ j j * ozW φ₀ j j * (x * x)) := by
            rw [h0, sub_zero]
        _ = _ := by noncomm_ring
    rw [h1]
    have t1 := (oz_norm_mul_le_left (hw j k)).trans hcomm2
    have t2 := (oz_norm_mul3_one (hw j j) hx1).trans (hx_comm j j).le
    exact (norm_add_le _ _).trans (by linarith)
  · have h2 : star (ozW φ₀ j k * x) * (ozW φ₀ j k * x) - (ozW φ₀ k k * x) * (ozW φ₀ k k * x) =
        (x * ozW φ₀ k k - ozW φ₀ k k * x) * (ozW φ₀ k k * x) := by
      rw [star_mul, ozW_star φ₀ j k, hx_sa.star_eq]
      have h0 : x * (ozW φ₀ k j * ozW φ₀ j k) * x - x * (ozW φ₀ k k * ozW φ₀ k k) * x = 0 := by
        simp only [ozW_apply, orderZero_offDiag_mul_star hoz k j, sub_self]
      calc (x * ozW φ₀ k j) * (ozW φ₀ j k * x) - (ozW φ₀ k k * x) * (ozW φ₀ k k * x)
          = x * (ozW φ₀ k j * ozW φ₀ j k) * x - (ozW φ₀ k k * x) * (ozW φ₀ k k * x) := by
            noncomm_ring
        _ = (x * (ozW φ₀ k j * ozW φ₀ j k) * x - (ozW φ₀ k k * x) * (ozW φ₀ k k * x)) -
              (x * (ozW φ₀ k j * ozW φ₀ j k) * x - x * (ozW φ₀ k k * ozW φ₀ k k) * x) := by
            rw [h0, sub_zero]
        _ = _ := by noncomm_ring
    rw [h2]
    have hc : ‖x * ozW φ₀ k k - ozW φ₀ k k * x‖ ≤ δ := by
      rw [norm_sub_rev]; exact (hx_comm k k).le
    exact (oz_norm_mul_le_right (ozWx_norm hcontr hx1 k k)).trans (hc.trans (by linarith))

private lemma oz_step1_orth_diag {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {n : ℕ} (B : NonUnitalStarSubalgebra ℂ A) [IsClosed (B : Set A)]
    (φ₀ : CStarMatrix (Fin n) (Fin n) ℂ →CP A) (hoz : φ₀.IsOrderZero)
    (hcontr : φ₀.IsContractive) {x : A} (hx_nn : 0 ≤ x) (hx_norm : ‖x‖ ≤ 1)
    {δ δ_approx δ_orth θ_d0 θ_a : ℝ}
    (hδ_ap : δ ≤ δ_approx / 2) (hδ_or : δ ≤ δ_orth / 8)
    (hx_comm : ∀ j k : Fin n, ‖ozW φ₀ j k * x - x * ozW φ₀ j k‖ < δ)
    (hx_B : ∀ j k : Fin n, ApproxMemSubalgebra (ozW φ₀ j k * x) δ (B : Set A))
    (hs_ap : ∀ j : Fin n, ‖ozS φ₀ x j - ozW φ₀ j j * x‖ < min (δ_approx / 2) (δ_orth / 16))
    (hApprox : ∀ {c : A}, 0 ≤ c → ‖c‖ ≤ 1 → ApproxMemSubalgebra c δ_approx (B : Set A) →
      ∃ b : B, 0 ≤ (b : A) ∧ ‖(b : A)‖ ≤ 1 ∧ ‖(b : A) - c‖ < θ_d0)
    (hθ_d0 : θ_d0 ≤ min (θ_a / 4) (δ_orth / 8))
    (hOrth : ∀ d : Fin n → B, (∀ i, 0 ≤ (d i : A)) → (∀ i, ‖(d i : A)‖ ≤ 1) →
      (∀ i j, i ≠ j → ‖d i * d j‖ < δ_orth) →
      ∃ a : Fin n → B, (∀ i, 0 ≤ (a i : A)) ∧ (∀ i, ‖(a i : A)‖ ≤ 1) ∧
        (∀ i j, i ≠ j → a i * a j = 0) ∧ ∀ i, ‖a i - d i‖ < θ_a / 2) :
    ∃ aB : Fin n → B, (∀ j, 0 ≤ (aB j : A)) ∧ (∀ j, ‖(aB j : A)‖ ≤ 1) ∧
      (∀ j k, j ≠ k → aB j * aB k = 0) ∧ ∀ j, ‖(aB j : A) - ozS φ₀ x j‖ < θ_a := by
  have hs_B (j : Fin n) : ApproxMemSubalgebra (ozS φ₀ x j) δ_approx (B : Set A) := by
    obtain ⟨b, hbB, hwb⟩ := hx_B j j
    have h1 := (hs_ap j).trans_le (min_le_left _ _)
    exact ⟨b, hbB, (oz_norm_sub_tri (ozS φ₀ x j) (ozW φ₀ j j * x) b).trans_lt (by linarith)⟩
  choose d hd_nn hd_norm hd_close using
    fun j ↦ hApprox (ozS_nonneg φ₀ hx_nn j) (ozS_norm hcontr hx_norm j) (hs_B j)
  have hd_B_orth (j k : Fin n) (hjk : j ≠ k) : ‖d j * d k‖ < δ_orth := by
    change ‖(d j : A) * (d k : A)‖ < δ_orth
    have hss_eq : ozS φ₀ x j * ozS φ₀ x k =
        (ozS φ₀ x j - ozW φ₀ j j * x) * ozS φ₀ x k +
        (ozW φ₀ j j * x) * (ozS φ₀ x k - ozW φ₀ k k * x) +
        ozW φ₀ j j * (x * ozW φ₀ k k - ozW φ₀ k k * x) * x := by
      have h : ozW φ₀ j j * ozW φ₀ k k * (x * x) = 0 := by
        simp only [ozW_apply, orderZero_diag_mul_diag hoz hjk, zero_mul]
      calc ozS φ₀ x j * ozS φ₀ x k
          = (ozS φ₀ x j - ozW φ₀ j j * x) * ozS φ₀ x k +
              (ozW φ₀ j j * x) * (ozS φ₀ x k - ozW φ₀ k k * x) +
              (ozW φ₀ j j * x) * (ozW φ₀ k k * x) - ozW φ₀ j j * ozW φ₀ k k * (x * x) := by
            rw [h, sub_zero]; noncomm_ring
        _ = _ := by noncomm_ring
    have hss : ‖ozS φ₀ x j * ozS φ₀ x k‖ < δ_orth / 4 := by
      rw [hss_eq]
      have t1 : ‖(ozS φ₀ x j - ozW φ₀ j j * x) * ozS φ₀ x k‖ < δ_orth / 16 :=
        (oz_norm_mul_le_right (ozS_norm hcontr hx_norm k)).trans_lt
          ((hs_ap j).trans_le (min_le_right _ _))
      have t2 : ‖(ozW φ₀ j j * x) * (ozS φ₀ x k - ozW φ₀ k k * x)‖ < δ_orth / 16 :=
        (oz_norm_mul_le_left (ozWx_norm hcontr hx_norm j j)).trans_lt
          ((hs_ap k).trans_le (min_le_right _ _))
      have t3 : ‖ozW φ₀ j j * (x * ozW φ₀ k k - ozW φ₀ k k * x) * x‖ < δ := by
        have h' := oz_norm_mul3_one (b := x * ozW φ₀ k k - ozW φ₀ k k * x)
          (ozW_norm hcontr j j) hx_norm
        rw [norm_sub_rev] at h'
        exact h'.trans_lt (hx_comm k k)
      exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans_lt (by linarith)
    have hsplit : (d j : A) * (d k : A) = ((d j : A) - ozS φ₀ x j) * (d k : A) +
        ozS φ₀ x j * ((d k : A) - ozS φ₀ x k) + ozS φ₀ x j * ozS φ₀ x k := by noncomm_ring
    rw [hsplit]
    have hd1 := (oz_norm_mul_le_right (hd_norm k)).trans_lt
      ((hd_close j).trans_le (hθ_d0.trans (min_le_right _ _)))
    have hd2 := (oz_norm_mul_le_left (ozS_norm hcontr hx_norm j)).trans_lt
      ((hd_close k).trans_le (hθ_d0.trans (min_le_right _ _)))
    have hsum : ‖((d j : A) - ozS φ₀ x j) * (d k : A) +
          ozS φ₀ x j * ((d k : A) - ozS φ₀ x k) + ozS φ₀ x j * ozS φ₀ x k‖ ≤
        ‖((d j : A) - ozS φ₀ x j) * (d k : A)‖ + ‖ozS φ₀ x j * ((d k : A) - ozS φ₀ x k)‖ +
          ‖ozS φ₀ x j * ozS φ₀ x k‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    have hss_nn : 0 ≤ ‖ozS φ₀ x j * ozS φ₀ x k‖ := norm_nonneg _
    linarith only [hd1, hd2, hss, hsum, hss_nn]
  obtain ⟨aB, haB_nn, haB_norm, haB_orth, haB_close⟩ := hOrth d hd_nn hd_norm hd_B_orth
  refine ⟨aB, haB_nn, haB_norm, haB_orth, fun j ↦ ?_⟩
  have h1 : ‖(aB j : A) - (d j : A)‖ < θ_a / 2 := haB_close j
  have h2 : ‖(d j : A) - ozS φ₀ x j‖ < θ_a / 4 :=
    (hd_close j).trans_le (hθ_d0.trans (min_le_left _ _))
  have htri := oz_norm_sub_tri (aB j : A) (d j : A) (ozS φ₀ x j)
  have hθ_pos : 0 < θ_a := by linarith only [norm_nonneg ((d j : A) - ozS φ₀ x j), h2]
  linarith only [htri, h1, h2, hθ_pos]

private lemma oz_step2_offdiag_lift {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {n : ℕ} [NeZero n] (B : NonUnitalStarSubalgebra ℂ A)
    [IsClosed (B : Set A)] (φ₀ : CStarMatrix (Fin n) (Fin n) ℂ →CP A) (hoz : φ₀.IsOrderZero)
    (hcontr : φ₀.IsContractive) {x : A} (hx_nn : 0 ≤ x) (hx_norm : ‖x‖ ≤ 1)
    {δ η₃ η₄ τ₂ τ_abs θ_a γ_u : ℝ} (hη₃ : 0 < η₃) (hη₄ : 0 < η₄) (hτ₂ : 0 < τ₂)
    (hτ_abs : τ_abs = (τ₂ / 16) ^ 2)
    (hη₃_τ₂ : η₃ ≤ τ₂ / 8) (hτ₂_14 : τ₂ ≤ 1 / 4) (hτ₂_γu : τ₂ ≤ γ_u / 32)
    (hδ_τabs : δ ≤ τ_abs / 32) (hδ_γu : δ ≤ γ_u / 128) (hθa_τ : θ_a ≤ τ_abs / 16)
    (hθa_γu : θ_a ≤ γ_u / 32) (hτabs_γu : τ_abs ≤ γ_u / 32)
    (hx_comm : ∀ j k : Fin n, ‖ozW φ₀ j k * x - x * ozW φ₀ j k‖ < δ)
    (hx_B : ∀ j k : Fin n, ApproxMemSubalgebra (ozW φ₀ j k * x) δ (B : Set A))
    (hs_τabs : ∀ j : Fin n, ‖ozS φ₀ x j - ozW φ₀ j j * x‖ < τ_abs / 32)
    (aB : Fin n → B) (ha_nn : ∀ j, 0 ≤ (aB j : A)) (ha_norm : ∀ j, ‖(aB j : A)‖ ≤ 1)
    (ha_orth : ∀ j k, j ≠ k → (aB j : A) * (aB k : A) = 0)
    (ha_close_s : ∀ j, ‖(aB j : A) - ozS φ₀ x j‖ < θ_a) :
    ∃ yB : Fin n → B,
      (∀ j k, j ≠ k → star (yB j : A) * (yB k : A) = 0) ∧
      (∀ j, ‖(yB j : A) - ozW φ₀ j 0 * x‖ < τ₂) ∧
      (∀ j, ‖(yB j : A)‖ ≤ 5 / 4) ∧
      (∀ j, ‖star (yB j : A) * (yB j : A)‖ ≤ 2) ∧
      (∀ j, j ≠ 0 → star (yB j : A) * CFC.sqrt (CStarAlgebra.cutDown η₄ (aB 0 : A)) = 0) ∧
      (∀ j, ‖star (yB j : A) * (yB j : A) - (aB 0 : A) * (aB 0 : A)‖ < γ_u / 4) := by
  let rB (j : Fin n) : B := ⟨cfcₙ (CStarAlgebra.plateauFun η₃) (aB j : A),
    cfcₙ_mem (CStarAlgebra.plateauFun η₃) (aB j).2⟩
  have hr_nn (j : Fin n) : 0 ≤ (rB j : A) :=
    cfcₙ_nonneg fun t _ ↦ CStarAlgebra.plateauFun_nonneg η₃ t
  have hr_norm (j : Fin n) : ‖(rB j : A)‖ ≤ 1 := norm_cfcₙ_le fun t _ ↦ by
    rw [Real.norm_of_nonneg (CStarAlgebra.plateauFun_nonneg η₃ t)]
    exact CStarAlgebra.plateauFun_le_one η₃ t
  have hr_orth (j k : Fin n) (hjk : j ≠ k) : (rB j : A) * (rB k : A) = 0 := by
    have h1 : (aB j : A) * (rB k : A) = 0 :=
      mul_cfcₙ_eq_zero_of_mul_eq_zero (ha_nn k).isSelfAdjoint (ha_orth j k hjk)
        (CStarAlgebra.continuous_plateauFun η₃) (CStarAlgebra.plateauFun_zero η₃)
    have h2 : (rB k : A) * (aB j : A) = 0 := by
      simpa only [star_mul, (ha_nn j).isSelfAdjoint.star_eq, (hr_nn k).isSelfAdjoint.star_eq,
        star_zero] using congrArg star h1
    have h3 : (rB k : A) * (rB j : A) = 0 :=
      mul_cfcₙ_eq_zero_of_mul_eq_zero (ha_nn j).isSelfAdjoint h2
        (CStarAlgebra.continuous_plateauFun η₃) (CStarAlgebra.plateauFun_zero η₃)
    simpa only [star_mul, (hr_nn j).isSelfAdjoint.star_eq, (hr_nn k).isSelfAdjoint.star_eq,
      star_zero] using congrArg star h3
  have hu_ex : ∀ j : Fin n, ∃ uVal : B, ‖(uVal : A) - ozW φ₀ j 0 * x‖ < δ := fun j ↦ by
    obtain ⟨uVal, huB, hwu⟩ := hx_B j 0
    exact ⟨⟨uVal, huB⟩, by rwa [norm_sub_rev]⟩
  choose uB hu_close using hu_ex
  let yB (j : Fin n) : B := rB j * uB j * rB 0
  have hτabs_nn : 0 ≤ τ_abs := by rw [hτ_abs]; positivity
  have ha_sq_close (j : Fin n) :
      ‖(aB j : A) * (aB j : A) - (ozW φ₀ j j * x) * (ozW φ₀ j j * x)‖ <
        2 * (θ_a + τ_abs / 32) := by
    have hclose : ‖(aB j : A) - ozW φ₀ j j * x‖ < θ_a + τ_abs / 32 :=
      (oz_norm_sub_tri _ (ozS φ₀ x j) _).trans_lt (add_lt_add (ha_close_s j) (hs_τabs j))
    have heq : (aB j : A) * (aB j : A) - (ozW φ₀ j j * x) * (ozW φ₀ j j * x) =
        ((aB j : A) - ozW φ₀ j j * x) * (aB j : A) +
        (ozW φ₀ j j * x) * ((aB j : A) - ozW φ₀ j j * x) := by noncomm_ring
    rw [heq]
    have t1 := (oz_norm_mul_le_right (ha_norm j)).trans_lt hclose
    have t2 := (oz_norm_mul_le_left (ozWx_norm hcontr hx_norm j j)).trans_lt hclose
    exact (norm_add_le _ _).trans_lt (by linarith)
  have hτ_sq_le : η₃ ^ 2 + τ_abs / 2 ≤ (τ₂ / 4) ^ 2 := by
    have h1 : η₃ ^ 2 ≤ (τ₂ / 8) ^ 2 := pow_le_pow_left₀ hη₃.le hη₃_τ₂ 2
    have h3 : (τ₂ / 8) ^ 2 + τ_abs / 2 ≤ (τ₂ / 4) ^ 2 := by
      rw [hτ_abs]; nlinarith [sq_nonneg τ₂]
    linarith
  have hr_range : ∀ t : ℝ, 0 ≤ CStarAlgebra.plateauFun η₃ t ∧ CStarAlgebra.plateauFun η₃ t ≤ 1 :=
    fun t ↦ ⟨CStarAlgebra.plateauFun_nonneg η₃ t, CStarAlgebra.plateauFun_le_one η₃ t⟩
  have hδ_le_τ₂ : δ ≤ τ₂ / 16 := by
    have hτ_le_τ₂ : τ_abs ≤ τ₂ := by
      rw [hτ_abs]; nlinarith [sq_nonneg τ₂, hτ₂.le, hτ₂_14]
    linarith
  have hr_left (j : Fin n) : ‖ozW φ₀ j 0 * x - (rB j : A) * (ozW φ₀ j 0 * x)‖ ≤ τ₂ / 4 := by
    have h1 := (oz_wx_mul_star_sub_le hoz hcontr hx_nn.isSelfAdjoint hx_norm hx_comm j 0).1
    have h2 : ‖(ozW φ₀ j j * x) * (ozW φ₀ j j * x) - (aB j : A) * (aB j : A)‖ <
        2 * (θ_a + τ_abs / 32) := by rw [norm_sub_rev]; exact ha_sq_close j
    have htri := oz_norm_sub_tri ((ozW φ₀ j 0 * x) * star (ozW φ₀ j 0 * x))
      ((ozW φ₀ j j * x) * (ozW φ₀ j j * x)) ((aB j : A) * (aB j : A))
    have hdiff : ‖(ozW φ₀ j 0 * x) * star (ozW φ₀ j 0 * x) - (aB j : A) * (aB j : A)‖ <
        τ_abs / 2 := by linarith only [htri, h1, h2, hδ_τabs, hθa_τ, hτabs_nn]
    exact (norm_one_sub_cfc_mul_le (ha_nn j) (CStarAlgebra.continuous_plateauFun η₃)
      (CStarAlgebra.plateauFun_zero η₃) hr_range hη₃ (fun _ ↦ oz_one_sub_plateau_mul_le hη₃)
      hdiff).trans (Real.sqrt_le_iff.mpr ⟨by positivity, hτ_sq_le⟩)
  have hr_right (j : Fin n) : ‖ozW φ₀ j 0 * x - (ozW φ₀ j 0 * x) * (rB 0 : A)‖ ≤ τ₂ / 4 := by
    have h1 := (oz_wx_mul_star_sub_le hoz hcontr hx_nn.isSelfAdjoint hx_norm hx_comm j 0).2
    have h2 : ‖(ozW φ₀ 0 0 * x) * (ozW φ₀ 0 0 * x) - (aB 0 : A) * (aB 0 : A)‖ <
        2 * (θ_a + τ_abs / 32) := by rw [norm_sub_rev]; exact ha_sq_close 0
    have htri := oz_norm_sub_tri (star (ozW φ₀ j 0 * x) * (ozW φ₀ j 0 * x))
      ((ozW φ₀ 0 0 * x) * (ozW φ₀ 0 0 * x)) ((aB 0 : A) * (aB 0 : A))
    have hdiff : ‖star (ozW φ₀ j 0 * x) * (ozW φ₀ j 0 * x) - (aB 0 : A) * (aB 0 : A)‖ <
        τ_abs / 2 := by linarith only [htri, h1, h2, hδ_τabs, hθa_τ, hτabs_nn]
    exact (norm_mul_one_sub_cfc_le (ha_nn 0) (CStarAlgebra.continuous_plateauFun η₃)
      (CStarAlgebra.plateauFun_zero η₃) hr_range hη₃ (fun _ ↦ oz_one_sub_plateau_mul_le hη₃)
      hdiff).trans (Real.sqrt_le_iff.mpr ⟨by positivity, hτ_sq_le⟩)
  have hy_close (j : Fin n) : ‖(yB j : A) - ozW φ₀ j 0 * x‖ < τ₂ := by
    have hsplit : (yB j : A) - ozW φ₀ j 0 * x =
        (rB j : A) * ((uB j : A) - ozW φ₀ j 0 * x) * (rB 0 : A) +
        (rB j : A) * ((ozW φ₀ j 0 * x) * (rB 0 : A) - ozW φ₀ j 0 * x) +
        ((rB j : A) * (ozW φ₀ j 0 * x) - ozW φ₀ j 0 * x) := by
      dsimp [yB]; noncomm_ring
    rw [hsplit]
    have t1 : ‖(rB j : A) * ((uB j : A) - ozW φ₀ j 0 * x) * (rB 0 : A)‖ < δ :=
      (oz_norm_mul3_one (hr_norm j) (hr_norm 0)).trans_lt (hu_close j)
    have t2 : ‖(rB j : A) * ((ozW φ₀ j 0 * x) * (rB 0 : A) - ozW φ₀ j 0 * x)‖ ≤ τ₂ / 4 := by
      have h' := hr_right j
      rw [norm_sub_rev] at h'
      exact (oz_norm_mul_le_left (hr_norm j)).trans h'
    have t3 : ‖(rB j : A) * (ozW φ₀ j 0 * x) - ozW φ₀ j 0 * x‖ ≤ τ₂ / 4 := by
      rw [norm_sub_rev]; exact hr_left j
    exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans_lt (by linarith)
  have hy_norm (j : Fin n) : ‖(yB j : A)‖ ≤ 5 / 4 := by
    have htri : ‖(yB j : A)‖ ≤ ‖ozW φ₀ j 0 * x‖ + ‖(yB j : A) - ozW φ₀ j 0 * x‖ := by
      simpa [add_sub_cancel] using norm_add_le (ozW φ₀ j 0 * x) ((yB j : A) - ozW φ₀ j 0 * x)
    linarith [ozWx_norm hcontr hx_norm j 0, hy_close j]
  have hy_sy_norm (j : Fin n) : ‖star (yB j : A) * (yB j : A)‖ ≤ 2 :=
    (norm_mul_le _ _).trans (by rw [norm_star]; exact (mul_le_mul (hy_norm j) (hy_norm j)
      (norm_nonneg _) (by positivity)).trans (by norm_num))
  refine ⟨yB, fun j k hjk ↦ ?_, hy_close, hy_norm, hy_sy_norm, fun j hj ↦ ?_, fun j ↦ ?_⟩
  · change star ((rB j : A) * (uB j : A) * (rB 0 : A)) *
        ((rB k : A) * (uB k : A) * (rB 0 : A)) = 0
    rw [star_mul, star_mul, (hr_nn j).isSelfAdjoint.star_eq, (hr_nn 0).isSelfAdjoint.star_eq]
    calc (rB 0 : A) * (star (uB j : A) * (rB j : A)) * ((rB k : A) * (uB k : A) * (rB 0 : A))
        = (rB 0 : A) * star (uB j : A) * ((rB j : A) * (rB k : A)) *
            (uB k : A) * (rB 0 : A) := by noncomm_ring
      _ = 0 := by rw [hr_orth j k hjk, mul_zero, zero_mul, zero_mul]
  · have hja0 : (rB j : A) * (aB 0 : A) = 0 := by
      have h1 : (aB 0 : A) * (rB j : A) = 0 :=
        mul_cfcₙ_eq_zero_of_mul_eq_zero (ha_nn j).isSelfAdjoint (ha_orth 0 j (Ne.symm hj))
          (CStarAlgebra.continuous_plateauFun η₃) (CStarAlgebra.plateauFun_zero η₃)
      simpa only [star_mul, (ha_nn 0).isSelfAdjoint.star_eq, (hr_nn j).isSelfAdjoint.star_eq,
        star_zero] using congrArg star h1
    have hjc0 : (rB j : A) * CFC.sqrt (CStarAlgebra.cutDown η₄ (aB 0 : A)) = 0 := by
      rw [oz_sqrt_cutDown_eq (ha_nn 0) hη₄]
      exact mul_cfcₙ_eq_zero_of_mul_eq_zero (ha_nn 0).isSelfAdjoint hja0
        (Real.continuous_sqrt.comp (CStarAlgebra.continuous_cutFun η₄))
        (by simp [CStarAlgebra.cutFun_zero_of_nonneg hη₄.le])
    have hsy : star (yB j : A) = (rB 0 : A) * star (uB j : A) * (rB j : A) := by
      change star ((rB j : A) * (uB j : A) * (rB 0 : A)) = _
      rw [star_mul, star_mul, (hr_nn j).isSelfAdjoint.star_eq, (hr_nn 0).isSelfAdjoint.star_eq]
      noncomm_ring
    rw [hsy, mul_assoc, mul_assoc, hjc0, mul_zero, mul_zero]
  · have hsplit : star (yB j : A) * (yB j : A) - (aB 0 : A) * (aB 0 : A) =
        star ((yB j : A) - ozW φ₀ j 0 * x) * (yB j : A) +
        star (ozW φ₀ j 0 * x) * ((yB j : A) - ozW φ₀ j 0 * x) +
        (star (ozW φ₀ j 0 * x) * (ozW φ₀ j 0 * x) - (ozW φ₀ 0 0 * x) * (ozW φ₀ 0 0 * x)) -
        ((aB 0 : A) * (aB 0 : A) - (ozW φ₀ 0 0 * x) * (ozW φ₀ 0 0 * x)) := by
      rw [star_sub]; noncomm_ring
    rw [hsplit]
    have t1 : ‖star ((yB j : A) - ozW φ₀ j 0 * x) * (yB j : A)‖ < 2 * τ₂ := by
      have h1 : ‖star ((yB j : A) - ozW φ₀ j 0 * x)‖ < τ₂ := by rw [norm_star]; exact hy_close j
      have h2 := mul_le_mul h1.le (hy_norm j) (norm_nonneg _) hτ₂.le
      exact (norm_mul_le _ _).trans_lt (h2.trans_lt (by linarith))
    have t2 : ‖star (ozW φ₀ j 0 * x) * ((yB j : A) - ozW φ₀ j 0 * x)‖ < τ₂ := by
      have h1 : ‖star (ozW φ₀ j 0 * x)‖ ≤ 1 := by rw [norm_star]; exact ozWx_norm hcontr hx_norm j 0
      exact (oz_norm_mul_le_left h1).trans_lt (hy_close j)
    have t3 := (oz_wx_mul_star_sub_le hoz hcontr hx_nn.isSelfAdjoint hx_norm hx_comm j 0).2
    let u₁ := star ((yB j : A) - ozW φ₀ j 0 * x) * (yB j : A)
    let u₂ := star (ozW φ₀ j 0 * x) * ((yB j : A) - ozW φ₀ j 0 * x)
    let u₃ := star (ozW φ₀ j 0 * x) * (ozW φ₀ j 0 * x) - (ozW φ₀ 0 0 * x) * (ozW φ₀ 0 0 * x)
    let u₄ := (aB 0 : A) * (aB 0 : A) - (ozW φ₀ 0 0 * x) * (ozW φ₀ 0 0 * x)
    have htri : ‖u₁ + u₂ + u₃ - u₄‖ ≤ ‖u₁‖ + ‖u₂‖ + ‖u₃‖ + ‖u₄‖ :=
      (norm_sub_le _ _).trans
        (add_le_add ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
    change ‖u₁ + u₂ + u₃ - u₄‖ < γ_u / 4
    change ‖u₁‖ < 2 * τ₂ at t1
    change ‖u₂‖ < τ₂ at t2
    change ‖u₃‖ ≤ 4 * δ at t3
    have t4 : ‖u₄‖ < 2 * (θ_a + τ_abs / 32) := ha_sq_close 0
    have hγ_pos : 0 < γ_u := by linarith
    linarith only [htri, t1, t2, t3, t4, hτ₂_γu, hδ_γu, hθa_γu, hτabs_γu, hγ_pos]

private lemma oz_step3_z_close_Z0 {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {n : ℕ} [NeZero n]
    {φ₀ : CStarMatrix (Fin n) (Fin n) ℂ →CP A}
    {x : A} (hx_nn : 0 ≤ x)
    {ε₁ η₄ η₅ η₆ τ₂ : ℝ} (hη₄ : 0 < η₄) (hη₅ : 0 < η₅) (hη₆ : 0 < η₆)
    (hη₅_le_η₄ : η₅ ≤ η₄) (hη₆_le_η₄ : η₆ ≤ η₄)
    (hτ_le : τ₂ ≤ min (ε₁ / 128) (1 / 24) * Real.sqrt η₅ * Real.sqrt η₆)
    (j : Fin n) {y h : A} (hh_norm : ‖CFC.sqrt h‖ ≤ 1)
    (hy_close : ‖y - ozW φ₀ j 0 * x‖ < τ₂) (hy_norm : ‖y‖ ≤ 5 / 4)
    (hG_b : ‖cfcₙ (ozG1Fun η₆) (star (y * cfcₙ (ozLiftFun η₅) (star y * y)) *
        (y * cfcₙ (ozLiftFun η₅) (star y * y))) - cfcₙ (ozG1Fun η₆) (ozS φ₀ x 0)‖ <
      min (ε₁ / 64) (1 / 24))
    (hL_y : ‖cfcₙ (ozLiftFun η₅) (star y * y) -
        cfcₙ (ozLiftFun η₅) (ozS φ₀ x 0 * ozS φ₀ x 0)‖ <
      min (ε₁ / 128) (1 / 24) * Real.sqrt η₆)
    (hH_a0 : ‖CFC.sqrt h - CFC.sqrt (CStarAlgebra.cutDown η₄ (ozS φ₀ x 0))‖ <
      min (ε₁ / 256) (1 / 24))
    (hyTilde_norm : ‖y * cfcₙ (ozLiftFun η₅) (star y * y)‖ ≤ 3 / 2) :
    let yTilde := y * cfcₙ (ozLiftFun η₅) (star y * y)
    let b := star yTilde * yTilde
    ‖yTilde * cfcₙ (ozG1Fun η₆) b * CFC.sqrt h -
        (ozW φ₀ j 0 * x) * cfcₙ (ozKFun η₄) (ozS φ₀ x 0)‖ < min (ε₁ / 16) (1 / 4) := by
  intro yTilde b
  let pL := cfcₙ (ozLiftFun η₅) (ozS φ₀ x 0 * ozS φ₀ x 0)
  let pG := cfcₙ (ozG1Fun η₆) (ozS φ₀ x 0)
  let pH := CFC.sqrt (CStarAlgebra.cutDown η₄ (ozS φ₀ x 0))
  have hs0_nn : 0 ≤ ozS φ₀ x 0 := ozS_nonneg φ₀ hx_nn 0
  have hs0_sq_nn : 0 ≤ ozS φ₀ x 0 * ozS φ₀ x 0 := by
    simpa only [hs0_nn.isSelfAdjoint.star_eq] using star_mul_self_nonneg (ozS φ₀ x 0)
  have hpL_norm : ‖pL‖ ≤ 1 / Real.sqrt η₅ := norm_cfcₙ_ozLiftFun_le hs0_sq_nn hη₅
  have hpG_norm : ‖pG‖ ≤ 1 / Real.sqrt η₆ := norm_cfcₙ_ozG1Fun_le hs0_nn hη₆
  have hcomp_s0 : pL * pG * pH = cfcₙ (ozKFun η₄) (ozS φ₀ x 0) :=
    cfcₙ_ozLiftFun_mul_ozG1Fun_mul_sqrt_cutDown hs0_nn hη₄ hη₅ hη₆ hη₅_le_η₄ hη₆_le_η₄
  have ht1 : ‖yTilde * cfcₙ (ozG1Fun η₆) b - yTilde * pG‖ < 3 / 2 * min (ε₁ / 64) (1 / 24) := by
    rw [← mul_sub]
    calc ‖yTilde * _‖ ≤ ‖yTilde‖ * ‖_‖ := norm_mul_le _ _
      _ < 3 / 2 * min (ε₁ / 64) (1 / 24) := by
          nlinarith [norm_nonneg (cfcₙ (ozG1Fun η₆) b - pG)]
  have hyTilde_pG : ‖yTilde * pG‖ ≤ 9 / 8 := by
    have h1 := norm_yTilde_mul_ozG1_le_one yTilde hη₆
    have htri := oz_norm_sub_tri (yTilde * pG) (yTilde * cfcₙ (ozG1Fun η₆) b) 0
    simp only [sub_zero, norm_sub_rev (yTilde * pG)] at htri
    linarith only [h1, htri, ht1, min_le_right (ε₁ / 64) (1 / 24)]
  have ht2 : ‖yTilde * pG - y * pL * pG‖ < 5 / 4 * min (ε₁ / 128) (1 / 24) := by
    have hsplit : yTilde * pG - y * pL * pG =
        y * (cfcₙ (ozLiftFun η₅) (star y * y) - pL) * pG := by
      dsimp [yTilde]; noncomm_ring
    rw [hsplit]
    have hstrict : ‖cfcₙ (ozLiftFun η₅) (star y * y) - pL‖ * ‖pG‖ <
        min (ε₁ / 128) (1 / 24) := by
      have hlt := mul_lt_mul_of_pos_right hL_y (by positivity : 0 < 1 / Real.sqrt η₆)
      have hle := mul_le_mul_of_nonneg_left hpG_norm
        (norm_nonneg (cfcₙ (ozLiftFun η₅) (star y * y) - pL))
      exact (hle.trans_lt hlt).trans_eq (by
        rw [mul_assoc, mul_one_div_cancel (Real.sqrt_pos.mpr hη₆).ne', mul_one])
    rw [mul_assoc]
    have hprod : ‖y * ((cfcₙ (ozLiftFun η₅) (star y * y) - pL) * pG)‖ ≤
        ‖y‖ * (‖cfcₙ (ozLiftFun η₅) (star y * y) - pL‖ * ‖pG‖) :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _))
    exact hprod.trans_lt ((mul_le_mul_of_nonneg_right hy_norm (by positivity)).trans_lt
      (mul_lt_mul_of_pos_left hstrict (by norm_num)))
  have ht3 : ‖y * pL * pG - (ozW φ₀ j 0 * x) * pL * pG‖ < min (ε₁ / 128) (1 / 24) := by
    have hsplit : y * pL * pG - (ozW φ₀ j 0 * x) * pL * pG =
        (y - ozW φ₀ j 0 * x) * (pL * pG) := by noncomm_ring
    rw [hsplit]
    calc ‖(y - ozW φ₀ j 0 * x) * (pL * pG)‖
        ≤ ‖y - ozW φ₀ j 0 * x‖ * (‖pL‖ * ‖pG‖) :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ ‖y - ozW φ₀ j 0 * x‖ * ((1 / Real.sqrt η₅) * (1 / Real.sqrt η₆)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hpL_norm hpG_norm (norm_nonneg _)
            (by positivity)) (norm_nonneg _)
      _ < τ₂ * ((1 / Real.sqrt η₅) * (1 / Real.sqrt η₆)) :=
          mul_lt_mul_of_pos_right hy_close (by positivity)
      _ ≤ (min (ε₁ / 128) (1 / 24) * Real.sqrt η₅ * Real.sqrt η₆) *
            ((1 / Real.sqrt η₅) * (1 / Real.sqrt η₆)) := by gcongr
      _ = min (ε₁ / 128) (1 / 24) := by
          field_simp [(Real.sqrt_pos.mpr hη₅).ne', (Real.sqrt_pos.mpr hη₆).ne']
  have hwpLG_norm : ‖(ozW φ₀ j 0 * x) * pL * pG‖ ≤ 2 := by
    have htri1 := oz_norm_sub_tri (y * pL * pG) (yTilde * pG) 0
    have htri2 := oz_norm_sub_tri ((ozW φ₀ j 0 * x) * pL * pG) (y * pL * pG) 0
    have hmin : min (ε₁ / 128) (1 / 24) ≤ 1 / 24 := min_le_right _ _
    simp only [sub_zero, norm_sub_rev (y * pL * pG)] at htri1
    simp only [sub_zero, norm_sub_rev ((ozW φ₀ j 0 * x) * pL * pG)] at htri2
    linarith only [hyTilde_pG, htri1, htri2, ht2, ht3, hmin]
  have hz_split : yTilde * cfcₙ (ozG1Fun η₆) b * CFC.sqrt h -
        (ozW φ₀ j 0 * x) * cfcₙ (ozKFun η₄) (ozS φ₀ x 0) =
      ((yTilde * cfcₙ (ozG1Fun η₆) b - yTilde * pG) + (yTilde * pG - y * pL * pG) +
        (y * pL * pG - (ozW φ₀ j 0 * x) * pL * pG)) * CFC.sqrt h +
      ((ozW φ₀ j 0 * x) * pL * pG) * (CFC.sqrt h - pH) := by
    rw [← hcomp_s0]; noncomm_ring
  rw [hz_split]
  have hA1 : ‖((yTilde * cfcₙ (ozG1Fun η₆) b - yTilde * pG) + (yTilde * pG - y * pL * pG) +
        (y * pL * pG - (ozW φ₀ j 0 * x) * pL * pG)) * CFC.sqrt h‖ <
      3 / 2 * min (ε₁ / 64) (1 / 24) + 5 / 4 * min (ε₁ / 128) (1 / 24) +
        min (ε₁ / 128) (1 / 24) :=
    (oz_norm_mul_le_right hh_norm).trans_lt (((norm_add_le _ _).trans
      (add_le_add (norm_add_le _ _) le_rfl)).trans_lt (add_lt_add (add_lt_add ht1 ht2) ht3))
  have hA2 : ‖((ozW φ₀ j 0 * x) * pL * pG) * (CFC.sqrt h - pH)‖ < 2 * min (ε₁ / 256) (1 / 24) :=
    (norm_mul_le _ _).trans_lt ((mul_le_mul_of_nonneg_right hwpLG_norm (norm_nonneg _)).trans_lt
      (by linarith only [hH_a0]))
  have hsum_bd := (norm_add_le _ _).trans_lt (add_lt_add hA1 hA2)
  have hε₁_nn : 0 ≤ ε₁ := by
    have h0 := (norm_nonneg _).trans_lt hH_a0
    linarith [min_le_left (ε₁ / 256) (1 / 24)]
  refine hsum_bd.trans_le (le_min ?_ ?_)
  · have h1 := min_le_left (ε₁ / 64) (1 / 24)
    have h2 := min_le_left (ε₁ / 128) (1 / 24)
    have h3 := min_le_left (ε₁ / 256) (1 / 24)
    linarith only [h1, h2, h3, hε₁_nn]
  · have h1 := min_le_right (ε₁ / 64) (1 / 24)
    have h2 := min_le_right (ε₁ / 128) (1 / 24)
    have h3 := min_le_right (ε₁ / 256) (1 / 24)
    linarith only [h1, h2, h3]

private lemma oz_step4_entry_close {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {n : ℕ} [NeZero n]
    {φ₀ : CStarMatrix (Fin n) (Fin n) ℂ →CP A}
    (hφ₀_oz : φ₀.IsOrderZero) (hφ₀_contr : φ₀.IsContractive)
    {x : A} (hx_nn : 0 ≤ x) (hx_norm : ‖x‖ ≤ 1)
    {ε₁ η₄ δ θ_prod : ℝ} (hε₁ : 0 < ε₁) (hη₄ : 0 < η₄) (hη₄_le : η₄ ≤ ε₁ / 8)
    (hθ_prod_def : θ_prod = (ε₁ / 16) ^ 2 / 16)
    (hδ_θp : δ ≤ θ_prod) (hδ_η₄ : δ ≤ (ε₁ / 32) * η₄)
    (hx_comm : ∀ j k : Fin n, ‖ozW φ₀ j k * x - x * ozW φ₀ j k‖ < δ)
    (hs_θp : ∀ k : Fin n, ‖ozS φ₀ x k - ozW φ₀ k k * x‖ < θ_prod)
    (htrK2 : ∀ j k : Fin n,
      ‖(ozW φ₀ j 0 * x) * cfcₙ (fun t : ℝ ↦ (ozKFun η₄ t) ^ 2) (ozS φ₀ x 0) * (ozW φ₀ 0 k * x) -
        (ozW φ₀ j k * x) * cfcₙ (fun t : ℝ ↦ t * (ozKFun η₄ t) ^ 2) (ozS φ₀ x k)‖ < ε₁ / 16)
    (cA : Fin n → A) (hc_norm : ∀ j, ‖cA j‖ ≤ 1)
    (hc_close_Z₀ : ∀ j, ‖cA j - (ozW φ₀ j 0 * x) * cfcₙ (ozKFun η₄) (ozS φ₀ x 0)‖ < 3 * ε₁ / 16)
    (hZ₀_norm : ∀ j, ‖(ozW φ₀ j 0 * x) * cfcₙ (ozKFun η₄) (ozS φ₀ x 0)‖ ≤ 5 / 4)
    (j k : Fin n) :
    ‖ozW φ₀ j k * x - cA j * star (cA k)‖ < ε₁ := by
  let fK : ℝ → ℝ := ozKFun η₄
  let Z₀ (a : Fin n) : A := (ozW φ₀ a 0 * x) * cfcₙ fK (ozS φ₀ x 0)
  have hc_prod : ‖cA j * star (cA k) - Z₀ j * star (Z₀ k)‖ < 27 / 64 * ε₁ := by
    have hsplit : cA j * star (cA k) - Z₀ j * star (Z₀ k) =
        cA j * star (cA k - Z₀ k) + (cA j - Z₀ j) * star (Z₀ k) := by
      rw [star_sub]; noncomm_ring
    rw [hsplit]
    have t1 : ‖cA j * star (cA k - Z₀ k)‖ < 3 * ε₁ / 16 :=
      (oz_norm_mul_le_left (hc_norm j)).trans_lt (by rw [norm_star]; exact hc_close_Z₀ k)
    have t2 : ‖(cA j - Z₀ j) * star (Z₀ k)‖ < (3 * ε₁ / 16) * (5 / 4) := by
      have h' : ‖star (Z₀ k)‖ ≤ 5 / 4 := by rw [norm_star]; exact hZ₀_norm k
      exact ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left h' (norm_nonneg _))).trans_lt
        (mul_lt_mul_of_pos_right (hc_close_Z₀ j) (by norm_num))
    exact (norm_add_le _ _).trans_lt (by linarith)
  have hsq_K : cfcₙ fK (ozS φ₀ x 0) * cfcₙ fK (ozS φ₀ x 0) =
      cfcₙ (fun t : ℝ ↦ (fK t) ^ 2) (ozS φ₀ x 0) := by
    rw [← cfcₙ_mul fK fK (ozS φ₀ x 0) (continuous_ozKFun hη₄).continuousOn (ozKFun_zero hη₄)
      (continuous_ozKFun hη₄).continuousOn (ozKFun_zero hη₄)]
    exact cfcₙ_congr fun t _ ↦ (sq (fK t)).symm
  have hZ₀_prod_eq : Z₀ j * star (Z₀ k) =
      (ozW φ₀ j 0 * x) * cfcₙ (fun t : ℝ ↦ (fK t) ^ 2) (ozS φ₀ x 0) * (x * ozW φ₀ 0 k) := by
    have hstar_Z₀ : star (Z₀ k) = cfcₙ fK (ozS φ₀ x 0) * (x * ozW φ₀ 0 k) := by
      dsimp [Z₀]
      rw [star_mul, star_mul, ozW_star φ₀ k 0, hx_nn.isSelfAdjoint.star_eq,
        (IsSelfAdjoint.cfcₙ : IsSelfAdjoint (cfcₙ fK (ozS φ₀ x 0))).star_eq]
    dsimp [Z₀]; rw [hstar_Z₀]
    calc (ozW φ₀ j 0 * x) * cfcₙ fK (ozS φ₀ x 0) * (cfcₙ fK (ozS φ₀ x 0) * (x * ozW φ₀ 0 k))
        = (ozW φ₀ j 0 * x) * (cfcₙ fK (ozS φ₀ x 0) * cfcₙ fK (ozS φ₀ x 0)) *
            (x * ozW φ₀ 0 k) := by noncomm_ring
      _ = _ := by rw [hsq_K]
  have hZ₀_comm :
      ‖Z₀ j * star (Z₀ k) - (ozW φ₀ j 0 * x) * cfcₙ (fun t : ℝ ↦ (fK t) ^ 2) (ozS φ₀ x 0) *
        (ozW φ₀ 0 k * x)‖ < ε₁ / 32 := by
    rw [hZ₀_prod_eq, ← mul_sub]
    have hK2_norm : ‖cfcₙ (fun t : ℝ ↦ (fK t) ^ 2) (ozS φ₀ x 0)‖ ≤ 1 / η₄ := by
      have hfK := norm_cfcₙ_ozKFun_le (ozS_nonneg φ₀ hx_nn 0) hη₄
      rw [← hsq_K]
      calc ‖cfcₙ fK (ozS φ₀ x 0) * cfcₙ fK (ozS φ₀ x 0)‖
          ≤ ‖cfcₙ fK (ozS φ₀ x 0)‖ * ‖cfcₙ fK (ozS φ₀ x 0)‖ := norm_mul_le _ _
        _ ≤ (1 / Real.sqrt η₄) * (1 / Real.sqrt η₄) :=
            mul_le_mul hfK hfK (norm_nonneg _) (by positivity)
        _ = 1 / η₄ := by rw [one_div_mul_one_div, Real.mul_self_sqrt hη₄.le]
    have hleft_norm : ‖(ozW φ₀ j 0 * x) * cfcₙ (fun t : ℝ ↦ (fK t) ^ 2) (ozS φ₀ x 0)‖ ≤ 1 / η₄ :=
      (oz_norm_mul_le_left (ozWx_norm hφ₀_contr hx_norm j 0)).trans hK2_norm
    have hcomm_lt : ‖x * ozW φ₀ 0 k - ozW φ₀ 0 k * x‖ < δ := by
      rw [norm_sub_rev]; exact hx_comm 0 k
    calc ‖(ozW φ₀ j 0 * x) * cfcₙ (fun t : ℝ ↦ (fK t) ^ 2) (ozS φ₀ x 0) *
            (x * ozW φ₀ 0 k - ozW φ₀ 0 k * x)‖
        ≤ (1 / η₄) * ‖x * ozW φ₀ 0 k - ozW φ₀ 0 k * x‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hleft_norm (norm_nonneg _))
      _ < (1 / η₄) * δ := mul_lt_mul_of_pos_left hcomm_lt (by positivity)
      _ ≤ (1 / η₄) * ((ε₁ / 32) * η₄) := mul_le_mul_of_nonneg_left hδ_η₄ (by positivity)
      _ = ε₁ / 32 := by field_simp [hη₄.ne']
  have htrK2' : ‖Z₀ j * star (Z₀ k) - (ozW φ₀ j k * x) * cfcₙ (ozPFun η₄) (ozS φ₀ x k)‖ <
      3 * ε₁ / 32 := by
    have hcfP : cfcₙ (ozPFun η₄) (ozS φ₀ x k) =
        cfcₙ (fun t : ℝ ↦ t * (fK t) ^ 2) (ozS φ₀ x k) :=
      cfcₙ_congr fun t _ ↦ (t_mul_ozKFun_sq hη₄).symm
    rw [hcfP]
    have htri := oz_norm_sub_tri (Z₀ j * star (Z₀ k))
      ((ozW φ₀ j 0 * x) * cfcₙ (fun t : ℝ ↦ (fK t) ^ 2) (ozS φ₀ x 0) * (ozW φ₀ 0 k * x))
      ((ozW φ₀ j k * x) * cfcₙ (fun t : ℝ ↦ t * (fK t) ^ 2) (ozS φ₀ x k))
    linarith only [htri, hZ₀_comm, htrK2 j k]
  have hPFun_right : ‖ozW φ₀ j k * x - (ozW φ₀ j k * x) * cfcₙ (ozPFun η₄) (ozS φ₀ x k)‖ <
      ε₁ / 4 := by
    have hsw := (oz_wx_mul_star_sub_le hφ₀_oz hφ₀_contr hx_nn.isSelfAdjoint hx_norm hx_comm j k).2
    have hsk_diff : ‖ozS φ₀ x k * ozS φ₀ x k - (ozW φ₀ k k * x) * (ozW φ₀ k k * x)‖ <
        2 * θ_prod := by
      have hsk_eq : ozS φ₀ x k * ozS φ₀ x k - (ozW φ₀ k k * x) * (ozW φ₀ k k * x) =
          (ozS φ₀ x k - ozW φ₀ k k * x) * ozS φ₀ x k +
          (ozW φ₀ k k * x) * (ozS φ₀ x k - ozW φ₀ k k * x) := by noncomm_ring
      rw [hsk_eq]
      have h1 := (oz_norm_mul_le_right (ozS_norm hφ₀_contr hx_norm k)).trans_lt (hs_θp k)
      have h2 := (oz_norm_mul_le_left (ozWx_norm hφ₀_contr hx_norm k k)).trans_lt (hs_θp k)
      exact (norm_add_le _ _).trans_lt ((add_lt_add h1 h2).trans_eq (two_mul _).symm)
    have hdiff : ‖star (ozW φ₀ j k * x) * (ozW φ₀ j k * x) - ozS φ₀ x k * ozS φ₀ x k‖ <
        (ε₁ / 16) ^ 2 := by
      have hpos : 0 < (ε₁ / 16) ^ 2 := by positivity
      have h1 : 4 * δ + 2 * θ_prod < (ε₁ / 16) ^ 2 := by
        rw [hθ_prod_def] at hδ_θp ⊢; linarith only [hδ_θp, hpos]
      have htri := oz_norm_sub_tri (star (ozW φ₀ j k * x) * (ozW φ₀ j k * x))
        ((ozW φ₀ k k * x) * (ozW φ₀ k k * x)) (ozS φ₀ x k * ozS φ₀ x k)
      rw [norm_sub_rev ((ozW φ₀ k k * x) * (ozW φ₀ k k * x))] at htri
      linarith only [htri, hsw, hsk_diff, h1]
    have hP_bd := norm_mul_one_sub_cfc_le (ozS_nonneg φ₀ hx_nn k) (continuous_ozPFun hη₄)
      (ozPFun_zero hη₄) (ozPFun_range hη₄) hη₄ (fun _ _ ↦ oz_one_sub_ozPFun_mul_le hη₄) hdiff
    have hsq_lt : η₄ ^ 2 + (ε₁ / 16) ^ 2 < (ε₁ / 4) ^ 2 := by
      have h1 : η₄ ^ 2 ≤ (ε₁ / 8) ^ 2 := pow_le_pow_left₀ hη₄.le hη₄_le 2
      calc η₄ ^ 2 + (ε₁ / 16) ^ 2 ≤ (ε₁ / 8) ^ 2 + (ε₁ / 16) ^ 2 := by linarith
        _ < (ε₁ / 4) ^ 2 := by nlinarith [sq_pos_of_pos hε₁]
    exact hP_bd.trans_lt ((Real.sqrt_lt' (by positivity)).mpr hsq_lt)
  have htri := oz_norm_sub_tri3 (ozW φ₀ j k * x)
    ((ozW φ₀ j k * x) * cfcₙ (ozPFun η₄) (ozS φ₀ x k)) (Z₀ j * star (Z₀ k))
    (cA j * star (cA k))
  rw [norm_sub_rev ((ozW φ₀ j k * x) * cfcₙ (ozPFun η₄) (ozS φ₀ x k)) (Z₀ j * star (Z₀ k)),
    norm_sub_rev (Z₀ j * star (Z₀ k)) (cA j * star (cA k))] at htri
  linarith only [htri, hc_prod, htrK2', hPFun_right, hε₁]

private lemma oz_step5_matrix_sum {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {n : ℕ} (B : NonUnitalStarSubalgebra ℂ A) [IsClosed (B : Set A)]
    [StarOrderedRing B]
    (φ₀ : CStarMatrix (Fin n) (Fin n) ℂ →CP A) (φ : CStarMatrix (Fin n) (Fin n) ℂ →CP B)
    (cB : Fin n → B) (x : A) {ε : ℝ} (hε : 0 < ε)
    (hφ_apply : ∀ z : CStarMatrix (Fin n) (Fin n) ℂ,
      φ z = ∑ j : Fin n, ∑ k : Fin n, z j k • (cB j * star (cB k)))
    (hEntry_close : ∀ j k : Fin n,
      ‖ozW φ₀ j k * x - (cB j : A) * star (cB k : A)‖ < ε / (2 * ((n : ℝ) ^ 2 + 1)))
    (z : CStarMatrix (Fin n) (Fin n) ℂ) (hz : ‖z‖ ≤ 1) :
    ‖φ₀ z * x - (φ z : A)‖ < ε := by
  let ε₁ : ℝ := ε / (2 * ((n : ℝ) ^ 2 + 1))
  have hdiff_eq : φ₀ z * x - (φ z : A) =
      ∑ j : Fin n, ∑ k : Fin n, z j k • (ozW φ₀ j k * x - (cB j : A) * star (cB k : A)) := by
    have h1 : φ₀ z * x = ∑ j : Fin n, ∑ k : Fin n, z j k • (ozW φ₀ j k * x) := by
      conv_lhs => rw [CStarMatrix.matrix_eq_sum_stdBasis z]
      simp only [map_sum, map_smul, Finset.sum_mul, smul_mul_assoc, ← ozW_apply]
    have h2 : (φ z : A) = ∑ j : Fin n, ∑ k : Fin n, z j k • ((cB j : A) * star (cB k : A)) := by
      let ι : B →⋆ₙₐ[ℂ] A :=
        { toFun := Subtype.val, map_zero' := rfl, map_add' := fun _ _ ↦ rfl,
          map_mul' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl, map_star' := fun _ ↦ rfl }
      change ι (φ z) = _
      rw [hφ_apply z]
      simp only [map_sum, map_smul, map_mul, map_star]
      rfl
    rw [h1, h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ (smul_sub _ _ _).symm
  rw [hdiff_eq]
  calc ‖∑ j : Fin n, ∑ k : Fin n, z j k • (ozW φ₀ j k * x - (cB j : A) * star (cB k : A))‖
      ≤ ∑ j : Fin n, ∑ k : Fin n, ‖z j k • (ozW φ₀ j k * x - (cB j : A) * star (cB k : A))‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _)
    _ ≤ ∑ _j : Fin n, ∑ _k : Fin n, ε₁ := by
        refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
        rw [norm_smul]
        exact (mul_le_mul ((CStarMatrix.norm_entry_le_norm (M := z) (i := j) (j := k)).trans hz)
          (hEntry_close j k).le (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    _ = ((n : ℝ) ^ 2) * ε₁ := by simp [sq]; ring
    _ < ε := by
        dsimp [ε₁]
        have hnum : (n : ℝ) ^ 2 < 2 * ((n : ℝ) ^ 2 + 1) := by nlinarith
        calc (n : ℝ) ^ 2 * (ε / (2 * ((n : ℝ) ^ 2 + 1)))
            = ((n : ℝ) ^ 2 / (2 * ((n : ℝ) ^ 2 + 1))) * ε := by ring
          _ < 1 * ε := mul_lt_mul_of_pos_right ((div_lt_one (by positivity)).mpr hnum) hε
          _ = ε := one_mul ε

/-- **Theorem 2.15 (`\label{thm:2.15}`, Archey–Buck–Phillips `[AJN]` Lemma 1.7)**:
for any nonzero integer $n \ge 1$ and $\varepsilon > 0$, there exists $\delta > 0$ (uniform across
all $C^*$-algebras $A$, closed $C^*$-subalgebras $B \subseteq A$, order-zero c.p.c. maps
$\varphi_0 : \mathrm{M}_n(\mathbb{C}) \to A$, and positive contractions $x \in B_+$) such that
if $\|\varphi_0(e_{j,k}) x - x \varphi_0(e_{j,k})\| < \delta$ and
$\varphi_0(e_{j,k}) x \in_\delta B$ for all $j, k \in \mathrm{Fin}\, n$, then there exists an
order-zero completely positive contraction $\varphi : \mathrm{M}_n(\mathbb{C}) \to B$ such that
$\|\varphi_0(z) x - \varphi(z)\| < \varepsilon$ for all $z \in \mathrm{M}_n(\mathbb{C})$ with
$\|z\| \le 1$.

Here the quantifier order and $\delta$-vs.-$\varepsilon$ hypotheses reflect the standard
Archey–Buck–Phillips statement (correcting the `< \varepsilon` / `\in_\varepsilon B` slip in
`main.tex` lines 660–672; see
`Papers/arxiv_2310_12548/OrderZeroPerturbCounterexample.lean`). -/
theorem exists_orderZero_cpc_perturb (n : ℕ) (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
      [StarOrderedRing A] (B : NonUnitalStarSubalgebra ℂ A) [IsClosed (B : Set A)]
      (φ₀ : CStarMatrix (Fin n) (Fin n) ℂ →CP A), φ₀.IsContractive →
      φ₀.IsOrderZero → ∀ {x : A}, x ∈ B → 0 ≤ x → ‖x‖ ≤ 1 →
      (∀ j k : Fin n, ‖φ₀ (CStarMatrix.stdBasis j k) * x -
        x * φ₀ (CStarMatrix.stdBasis j k)‖ < δ) →
      (∀ j k : Fin n, ApproxMemSubalgebra (φ₀ (CStarMatrix.stdBasis j k) * x) δ (B : Set A)) →
      ∃ φ : CStarMatrix (Fin n) (Fin n) ℂ →CP B,
        φ.IsContractive ∧ φ.IsOrderZero ∧
        ∀ z : CStarMatrix (Fin n) (Fin n) ℂ, ‖z‖ ≤ 1 →
          ‖φ₀ z * x - (φ z : A)‖ < ε := by
  have : NeZero n := ⟨Nat.pos_iff_ne_zero.mp hn⟩
  let ε₁ : ℝ := ε / (2 * ((n : ℝ) ^ 2 + 1))
  have hε₁ : 0 < ε₁ := by positivity
  let η₄ : ℝ := min (ε₁ / 8) (1 / 16)
  have hη₄ : 0 < η₄ := by positivity
  let θ_d : ℝ := ε₁ / 32
  have hθ_d : 0 < θ_d := by positivity
  obtain ⟨γ_R, hγ_R, hRordam⟩ := exists_delta_rordam_contraction_approx hη₄ hθ_d
  let η₆ : ℝ := min (η₄ / 2) ((ε₁ / 64) ^ 2)
  have hη₆ : 0 < η₆ := by positivity
  have hsqrt_η₆_ε : Real.sqrt η₆ ≤ ε₁ / 64 :=
    (Real.sqrt_sq (by positivity : 0 ≤ ε₁ / 64)) ▸ Real.sqrt_le_sqrt (min_le_right _ _)
  obtain ⟨γ_G1, hγ_G1, hcfc_G1⟩ := exists_delta_norm_cfcₙ_sub_lt (M := 2) zero_lt_two
    (continuous_ozG1Fun hη₆).continuousOn (ozG1Fun_zero η₆)
    (θ := min (ε₁ / 64) (1 / 24)) (by positivity)
  let η₅ : ℝ := min (η₄ / 2) (min (γ_R / 4) (min (γ_G1 / 4) ((ε₁ / 64) ^ 2)))
  have hη₅ : 0 < η₅ := by positivity
  obtain ⟨γ_L, hγ_L, hcfc_L⟩ := exists_delta_norm_cfcₙ_sub_lt (M := 2) zero_lt_two
    (continuous_ozLiftFun hη₅).continuousOn (ozLiftFun_zero η₅)
    (θ := min (ε₁ / 128) (1 / 24) * Real.sqrt η₆) (by positivity)
  obtain ⟨γ_sq, hγ_sq, hcfc_sq⟩ := exists_delta_norm_cfcₙ_sub_lt (M := 2) zero_lt_two
    (f := fun t : ℝ ↦ Real.sqrt (max t 0))
    (Real.continuous_sqrt.comp (continuous_id.max continuous_const)).continuousOn (by simp)
    (θ := min (min (γ_R / 4) (γ_G1 / 4)) (ε₁ / 64)) (by positivity)
  obtain ⟨γ_sc, hγ_sc, hcfc_sc⟩ := exists_delta_norm_cfcₙ_sub_lt (M := 2) zero_lt_two
    (f := fun t : ℝ ↦ Real.sqrt (CStarAlgebra.cutFun η₄ t))
    (Real.continuous_sqrt.comp (CStarAlgebra.continuous_cutFun η₄)).continuousOn
    (by simp [CStarAlgebra.cutFun_zero_of_nonneg hη₄.le])
    (θ := min (ε₁ / 256) (1 / 24)) (by positivity)
  let γ_u : ℝ := min (min γ_L γ_G1) (min γ_sq γ_sc)
  have hγ_u : 0 < γ_u := by positivity
  let τ₂ : ℝ := min (min (ε₁ / 32) (γ_R / 16))
    (min (min (γ_u / 32) (min (ε₁ / 128) (1 / 24) * Real.sqrt η₅ * Real.sqrt η₆)) (1 / 4))
  have hτ₂ : 0 < τ₂ := by positivity
  let η₃ : ℝ := min (η₄ / 2) (τ₂ / 8)
  have hη₃ : 0 < η₃ := by positivity
  let τ_abs : ℝ := (τ₂ / 16) ^ 2
  let θ_prod : ℝ := (ε₁ / 16) ^ 2 / 16
  obtain ⟨δ_trK2, hδ_trK2, htrK2⟩ := exists_delta_oz_cfc_transfer
    ((continuous_ozKFun hη₄).pow 2).continuousOn (by simp [ozKFun_zero hη₄])
    (θ := ε₁ / 16) (by positivity)
  let θ_a : ℝ := min (min (τ_abs / 16) (γ_u / 32)) (min γ_sc γ_sq)
  have hθ_a : 0 < θ_a := by positivity
  obtain ⟨δ_orth, hδ_orth, hOrth⟩ := exists_delta_orthogonalize_pos n (θ := θ_a / 2) (by positivity)
  let θ_d0 : ℝ := min (θ_a / 4) (δ_orth / 8)
  have hθ_d0 : 0 < θ_d0 := by positivity
  obtain ⟨δ_approx, hδ_approx, hApprox⟩ := exists_delta_approx_pos_contraction_in_subalgebra hθ_d0
  obtain ⟨δ_sq_comm, hδ_sq_comm, hcfc_sq_comm⟩ := exists_delta_norm_cfcₙ_comm_lt (M := 2)
    zero_lt_two (f := fun t : ℝ ↦ Real.sqrt (max t 0))
    (Real.continuous_sqrt.comp (continuous_id.max continuous_const)).continuousOn (by simp)
    (ε := min (min (τ_abs / 32) (δ_approx / 2))
      (min (δ_orth / 16) (min (γ_u / 64) (min ((ε₁ / 32) * Real.sqrt η₄) θ_prod)))) (by positivity)
  let δ : ℝ := min (min (min (δ_approx / 2) (δ_orth / 8)) δ_trK2)
    (min δ_sq_comm (min (min ((ε₁ / 32) * η₄) (τ_abs / 32))
      (min (θ_d0 / 8) (min (τ₂ / 16) θ_prod))))
  refine ⟨δ, by positivity,
    fun {A} _ _ _ B _ φ₀ hφ₀_contr hφ₀_oz {x} _ hx_nn hx_norm hx_comm_raw hx_B_raw ↦ ?_⟩
  let _ : StarOrderedRing B :=
    @instStarOrderedRingNonUnitalStarSubalgebra A _ _ _ B inferInstance
  have hx_comm : ∀ j k : Fin n, ‖ozW φ₀ j k * x - x * ozW φ₀ j k‖ < δ := fun j k ↦ by
    rw [ozW_apply]; exact hx_comm_raw j k
  have hx_B : ∀ j k : Fin n, ApproxMemSubalgebra (ozW φ₀ j k * x) δ (B : Set A) := fun j k ↦ by
    rw [ozW_apply]; exact hx_B_raw j k
  have hδ_trK2 : δ ≤ δ_trK2 := (min_le_left _ _).trans (min_le_right _ _)
  have hδ_η₄ : δ ≤ (ε₁ / 32) * η₄ :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hδ_τabs : δ ≤ τ_abs / 32 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hδ_θp : δ ≤ θ_prod :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _))))
  have hτ₂_14 : τ₂ ≤ 1 / 4 := (min_le_right _ _).trans (min_le_right _ _)
  have hτ₂_γu : τ₂ ≤ γ_u / 32 :=
    (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hτabs_le_τ₂ : τ_abs ≤ τ₂ := by
    dsimp [τ_abs]
    have h1 : τ₂ / 16 ≤ 1 := by linarith
    calc (τ₂ / 16) ^ 2 = (τ₂ / 16) * (τ₂ / 16) := sq _
      _ ≤ 1 * (τ₂ / 16) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ ≤ τ₂ := by linarith
  have hs_close (j : Fin n) :
      ‖ozS φ₀ x j - ozW φ₀ j j * x‖ < min (min (τ_abs / 32) (δ_approx / 2))
        (min (δ_orth / 16) (min (γ_u / 64) (min ((ε₁ / 32) * Real.sqrt η₄) θ_prod))) := by
    refine (ozS_sub_norm_le hφ₀_contr x j).trans_lt ?_
    rw [cfcₙ_sqrt_eq_cfcₙ_real (ozW_diag_nonneg φ₀ j)]
    exact hcfc_sq_comm (ozW_diag_nonneg φ₀ j).isSelfAdjoint
      ((ozW_norm hφ₀_contr j j).trans one_le_two) (hx_norm.trans one_le_two)
      ((hx_comm j j).trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  obtain ⟨aB, haB_nn, haB_norm, haB_orth, ha_close_s⟩ := oz_step1_orth_diag B φ₀ hφ₀_oz hφ₀_contr
    hx_nn hx_norm ((min_le_left _ _).trans (min_le_left _ _) |>.trans (min_le_left _ _))
    ((min_le_left _ _).trans (min_le_left _ _) |>.trans (min_le_right _ _)) hx_comm hx_B
    (fun j ↦ (hs_close j).trans_le (le_min ((min_le_left _ _).trans (min_le_right _ _))
      ((min_le_right _ _).trans (min_le_left _ _))))
    (hApprox B) le_rfl hOrth
  have hη₅_le_η₄ : η₅ ≤ η₄ := (min_le_left _ _).trans (half_le_self hη₄.le)
  have hη₆_le_η₄ : η₆ ≤ η₄ := (min_le_left _ _).trans (half_le_self hη₄.le)
  have ha_orthA (j k : Fin n) (hjk : j ≠ k) : (aB j : A) * (aB k : A) = 0 :=
    congrArg Subtype.val (haB_orth j k hjk)
  obtain ⟨yB, hy_star_orth, hy_close, hy_norm, hy_sy_norm, hy_star_c0, hy_star_y_close⟩ :=
    oz_step2_offdiag_lift B φ₀ hφ₀_oz hφ₀_contr hx_nn hx_norm hη₃ hη₄ hτ₂ rfl (min_le_right _ _)
      hτ₂_14 hτ₂_γu hδ_τabs (show δ ≤ γ_u / 128 by linarith [hδ_τabs, hτabs_le_τ₂, hτ₂_γu])
      ((min_le_left _ _).trans (min_le_left _ _)) ((min_le_left _ _).trans (min_le_right _ _))
      (hτabs_le_τ₂.trans hτ₂_γu) hx_comm hx_B
      (fun j ↦ (hs_close j).trans_le ((min_le_left _ _).trans (min_le_left _ _)))
      aB haB_nn haB_norm ha_orthA ha_close_s
  let yTildeB (j : Fin n) : B :=
    yB j * ⟨cfcₙ (ozLiftFun η₅) (star (yB j : A) * (yB j : A)),
      cfcₙ_mem (ozLiftFun η₅) (B.mul_mem (B.star_mem' (yB j).2) (yB j).2)⟩
  let bB (j : Fin n) : B := star (yTildeB j) * yTildeB j
  have hbB_nnA (j : Fin n) : 0 ≤ (bB j : A) := star_mul_self_nonneg (yTildeB j : A)
  have hbB_nn (j : Fin n) : 0 ≤ bB j := hbB_nnA j
  have hyTilde_star_orth (j k : Fin n) (hjk : j ≠ k) :
      star (yTildeB j : A) * (yTildeB k : A) = 0 := by
    change star ((yB j : A) * cfcₙ (ozLiftFun η₅) (star (yB j : A) * (yB j : A))) *
      ((yB k : A) * cfcₙ (ozLiftFun η₅) (star (yB k : A) * (yB k : A))) = 0
    rw [star_mul, (IsSelfAdjoint.cfcₙ (f := ozLiftFun η₅)).star_eq]
    calc cfcₙ (ozLiftFun η₅) (star (yB j : A) * (yB j : A)) * star (yB j : A) *
            ((yB k : A) * cfcₙ (ozLiftFun η₅) (star (yB k : A) * (yB k : A)))
        = cfcₙ (ozLiftFun η₅) (star (yB j : A) * (yB j : A)) *
            (star (yB j : A) * (yB k : A)) *
            cfcₙ (ozLiftFun η₅) (star (yB k : A) * (yB k : A)) := by noncomm_ring
      _ = 0 := by rw [hy_star_orth j k hjk, mul_zero, zero_mul]
  have ha0_sq_s0_sq : ‖(aB 0 : A) * (aB 0 : A) - ozS φ₀ x 0 * ozS φ₀ x 0‖ < 2 * θ_a := by
    have heq : (aB 0 : A) * (aB 0 : A) - ozS φ₀ x 0 * ozS φ₀ x 0 =
        ((aB 0 : A) - ozS φ₀ x 0) * (aB 0 : A) + ozS φ₀ x 0 * ((aB 0 : A) - ozS φ₀ x 0) := by
      noncomm_ring
    rw [heq]
    have t1 := (oz_norm_mul_le_right (haB_norm 0)).trans_lt (ha_close_s 0)
    have t2 := (oz_norm_mul_le_left (ozS_norm hφ₀_contr hx_norm 0)).trans_lt (ha_close_s 0)
    exact (norm_add_le _ _).trans_lt (by linarith)
  have hy_sy_s0 (j : Fin n) : ‖star (yB j : A) * (yB j : A) - ozS φ₀ x 0 * ozS φ₀ x 0‖ <
      γ_u / 2 := by
    have hθ_γ : θ_a ≤ γ_u / 32 := (min_le_left _ _).trans (min_le_right _ _)
    have htri := oz_norm_sub_tri (star (yB j : A) * (yB j : A)) ((aB 0 : A) * (aB 0 : A))
      (ozS φ₀ x 0 * ozS φ₀ x 0)
    have h1 := hy_star_y_close j
    linarith [ha0_sq_s0_sq]
  have hb_sqrt_close_a0 (j : Fin n) :
      ‖(aB 0 : A) - CFC.sqrt (star (yB j : A) * (yB j : A))‖ <
        min (min (γ_R / 4) (γ_G1 / 4)) (ε₁ / 64) := by
    have ha0_sq_nn : 0 ≤ (aB 0 : A) * (aB 0 : A) := by
      simpa [(haB_nn 0).isSelfAdjoint.star_eq] using star_mul_self_nonneg (aB 0 : A)
    have hsqrt_a0 : CFC.sqrt ((aB 0 : A) * (aB 0 : A)) = (aB 0 : A) :=
      CFC.sqrt_unique (a := (aB 0 : A) * (aB 0 : A)) (b := (aB 0 : A)) rfl (haB_nn 0)
    rw [← hsqrt_a0, cfcₙ_sqrt_eq_cfcₙ_real ha0_sq_nn,
      cfcₙ_sqrt_eq_cfcₙ_real (star_mul_self_nonneg (yB j : A))]
    have h1 : ‖(aB 0 : A) * (aB 0 : A)‖ ≤ 2 :=
      ((oz_norm_mul_le_left (haB_norm 0)).trans (haB_norm 0)).trans one_le_two
    have h_close : ‖(aB 0 : A) * (aB 0 : A) - star (yB j : A) * (yB j : A)‖ < γ_sq := by
      rw [norm_sub_rev]
      have hγ : γ_u ≤ γ_sq := (min_le_right _ _).trans (min_le_left _ _)
      exact (hy_star_y_close j).trans_le (by linarith)
    exact hcfc_sq ha0_sq_nn.isSelfAdjoint (star_mul_self_nonneg (yB j : A)).isSelfAdjoint
      h1 (hy_sy_norm j) h_close
  have hb_close_a0 (j : Fin n) : ‖(aB 0 : A) - (bB j : A)‖ < min γ_R (γ_G1 / 2) := by
    have hb_diff : ‖CFC.sqrt (star (yB j : A) * (yB j : A)) - (bB j : A)‖ ≤ η₅ :=
      norm_sqrt_sub_b_le hη₅
    have h1 : ‖(aB 0 : A) - CFC.sqrt (star (yB j : A) * (yB j : A))‖ < γ_R / 4 :=
      (hb_sqrt_close_a0 j).trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have h2 : ‖(aB 0 : A) - CFC.sqrt (star (yB j : A) * (yB j : A))‖ < γ_G1 / 4 :=
      (hb_sqrt_close_a0 j).trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have hη₅_R : η₅ ≤ γ_R / 4 := (min_le_right _ _).trans (min_le_left _ _)
    have hη₅_G1 : η₅ ≤ γ_G1 / 4 := (min_le_right _ _).trans ((min_le_right _ _).trans
      (min_le_left _ _))
    have htri := oz_norm_sub_tri (aB 0 : A) (CFC.sqrt (star (yB j : A) * (yB j : A))) (bB j : A)
    exact lt_min (by linarith) (by linarith)
  have hB_cutDown_coe (t : ℝ) (ht : 0 ≤ t) (zB : B) (hz : 0 ≤ (zB : A)) :
      ((CStarAlgebra.cutDown t zB : B) : A) = CStarAlgebra.cutDown t (zB : A) := by
    let ι : B →⋆ₙₐ[ℂ] A :=
      { toFun := Subtype.val, map_zero' := rfl, map_add' := fun _ _ ↦ rfl,
        map_mul' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl, map_star' := fun _ ↦ rfl }
    have hzB : 0 ≤ zB := hz
    have hza : IsSelfAdjoint (zB : A) := hz.isSelfAdjoint
    rw [CStarAlgebra.cutDown_def, CStarAlgebra.cutDown_def]
    exact ι.map_cfcₙ (CStarAlgebra.cutFun t) zB (CStarAlgebra.continuous_cutFun t).continuousOn
      (CStarAlgebra.cutFun_zero_of_nonneg ht) continuous_subtype_val hzB.isSelfAdjoint hza
  have hB_sqrt_coe (zB : B) (hz : 0 ≤ zB) : ((CFC.sqrt zB : B) : A) = CFC.sqrt (zB : A) :=
    (CFC.sqrt_unique (congrArg Subtype.val (CFC.sqrt_mul_sqrt_self zB hz))
      (CFC.sqrt_nonneg zB)).symm
  have haB0_nnB : 0 ≤ aB 0 := haB_nn 0
  choose dB_val hdB_norm hdB_eq hdB_polar using
    fun j : Fin n ↦ hRordam (A := B) haB0_nnB (hbB_nn j) (haB_norm 0)
      ((hb_close_a0 j).trans_le (min_le_left _ _))
  let hB : B := CStarAlgebra.cutDown η₄ (aB 0)
  let h : A := (hB : A)
  have hh_eq : h = CStarAlgebra.cutDown η₄ (aB 0 : A) := hB_cutDown_coe η₄ hη₄.le (aB 0) (haB_nn 0)
  have hh_nn : 0 ≤ h := hh_eq ▸ CStarAlgebra.cutDown_nonneg η₄ (aB 0 : A)
  have hh_norm : ‖h‖ ≤ 1 := by
    rw [hh_eq]
    exact (CStarAlgebra.norm_le_norm_of_le_of_nonneg
      (CStarAlgebra.cutDown_le_self (haB_nn 0) hη₄.le)
      (CStarAlgebra.cutDown_nonneg η₄ (aB 0 : A))).trans (haB_norm 0)
  have hsqrt_h_norm : ‖CFC.sqrt h‖ ≤ 1 := oz_sqrt_contraction_le_one hh_nn hh_norm
  have hd_polar (j : Fin n) : ‖(dB_val j : A) * CFC.sqrt (bB j : A) - CFC.sqrt h‖ < θ_d := by
    have hsub : ‖((dB_val j * CFC.sqrt (bB j) - CFC.sqrt hB : B) : A)‖ < θ_d := hdB_polar j
    rwa [AddSubgroupClass.coe_sub, NonUnitalStarSubalgebra.coe_mul,
      hB_sqrt_coe _ (hbB_nn j), hB_sqrt_coe _ (CStarAlgebra.cutDown_nonneg η₄ (aB 0))] at hsub
  let cB (j : Fin n) : B := if j = 0 then CFC.sqrt hB else yTildeB j * star (dB_val j)
  have hc_0 : (cB 0 : A) = CFC.sqrt h := by
    change ((if (0 : Fin n) = 0 then CFC.sqrt hB else yTildeB 0 * star (dB_val 0) : B) : A) = _
    simp only [↓reduceIte]
    exact hB_sqrt_coe hB (CStarAlgebra.cutDown_nonneg η₄ (aB 0))
  have hc_ne (j : Fin n) (hj : j ≠ 0) :
      (cB j : A) = (yTildeB j : A) * star (dB_val j : A) := by
    change ((if j = 0 then CFC.sqrt hB else yTildeB j * star (dB_val j) : B) : A) = _
    rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hj)]
    rfl
  have hyTilde_star_c0 (j : Fin n) (hj : j ≠ 0) : star (yTildeB j : A) * (cB 0 : A) = 0 := by
    have hsy : star (yTildeB j : A) =
        cfcₙ (ozLiftFun η₅) (star (yB j : A) * (yB j : A)) * star (yB j : A) := by
      change star ((yB j : A) * cfcₙ (ozLiftFun η₅) (star (yB j : A) * (yB j : A))) = _
      rw [star_mul, (IsSelfAdjoint.cfcₙ (f := ozLiftFun η₅)).star_eq]
    rw [hsy, hc_0, hh_eq, mul_assoc, hy_star_c0 j hj, mul_zero]
  have hc_orth : ∀ j k : Fin n, star (cB j) * cB k = if j = k then hB else 0 := by
    intro j k
    apply Subtype.ext
    rw [NonUnitalStarSubalgebra.coe_mul, StarMemClass.coe_star]
    by_cases hjk : j = k
    · subst hjk; simp only [↓reduceIte]
      by_cases hj0 : j = 0
      · subst hj0
        rw [hc_0, (CFC.sqrt_nonneg h).isSelfAdjoint.star_eq, CFC.sqrt_mul_sqrt_self h hh_nn]
      · rw [hc_ne j hj0, star_mul, star_star]
        calc (dB_val j : A) * star (yTildeB j : A) * ((yTildeB j : A) * star (dB_val j : A))
            = (dB_val j : A) * (bB j : A) * star (dB_val j : A) := by dsimp [bB]; noncomm_ring
          _ = h := (congrArg Subtype.val (hdB_eq j)).symm
    · rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hjk)]
      change star (cB j : A) * (cB k : A) = (0 : A)
      by_cases hj0 : j = 0
      · subst hj0
        have hk0 : k ≠ 0 := fun hk ↦ hjk hk.symm
        rw [hc_ne k hk0, ← mul_assoc]
        have h0 : star (cB 0 : A) * (yTildeB k : A) = 0 := by
          simpa only [star_mul, star_star, star_zero] using congrArg star (hyTilde_star_c0 k hk0)
        rw [h0, zero_mul]
      · by_cases hk0 : k = 0
        · subst hk0
          rw [hc_ne j hj0, star_mul, star_star, mul_assoc, hyTilde_star_c0 j hj0, mul_zero]
        · rw [hc_ne j hj0, hc_ne k hk0, star_mul, star_star]
          calc (dB_val j : A) * star (yTildeB j : A) * ((yTildeB k : A) * star (dB_val k : A))
              = (dB_val j : A) * (star (yTildeB j : A) * (yTildeB k : A)) *
                  star (dB_val k : A) := by noncomm_ring
            _ = 0 := by rw [hyTilde_star_orth j k hjk, mul_zero, zero_mul]
  obtain ⟨φ, hφ_contr, hφ_oz, hφ_apply⟩ :=
    exists_orderZero_cpc_of_coneMatrixUnits cB hB hh_nn hh_norm hc_orth
  have hb_norm (j : Fin n) : ‖(bB j : A)‖ ≤ 2 := by
    have hsq : ‖CFC.sqrt (star (yB j : A) * (yB j : A))‖ *
        ‖CFC.sqrt (star (yB j : A) * (yB j : A))‖ ≤ 2 := by
      rw [← CStarRing.norm_star_mul_self, (CFC.sqrt_nonneg _).isSelfAdjoint.star_eq,
        CFC.sqrt_mul_sqrt_self _ (star_mul_self_nonneg (yB j : A))]
      exact hy_sy_norm j
    have h1 : ‖CFC.sqrt (star (yB j : A) * (yB j : A))‖ ≤ 3 / 2 := by
      nlinarith [norm_nonneg (CFC.sqrt (star (yB j : A) * (yB j : A)))]
    have hsub : ‖CFC.sqrt (star (yB j : A) * (yB j : A)) - (bB j : A)‖ ≤ η₅ :=
      norm_sqrt_sub_b_le hη₅
    have hη₅_16 : η₅ ≤ 1 / 16 :=
      (min_le_left _ _).trans (by linarith [min_le_right (ε₁ / 8) (1 / 16 : ℝ)])
    have htri := oz_norm_sub_tri (bB j : A) (CFC.sqrt (star (yB j : A) * (yB j : A))) 0
    simp only [sub_zero] at htri
    rw [norm_sub_rev (bB j : A)] at htri
    linarith
  let z (j : Fin n) : A := (yTildeB j : A) * cfcₙ (ozG1Fun η₆) (bB j : A) * CFC.sqrt h
  have hz_norm (j : Fin n) : ‖z j‖ ≤ 1 :=
    (norm_mul_le _ _).trans ((mul_le_mul (norm_yTilde_mul_ozG1_le_one (yTildeB j : A) hη₆)
      hsqrt_h_norm (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
  have hb_s0 (j : Fin n) : ‖(bB j : A) - ozS φ₀ x 0‖ < γ_G1 := by
    have h1 : ‖(bB j : A) - CFC.sqrt (star (yB j : A) * (yB j : A))‖ ≤ η₅ := by
      rw [norm_sub_rev]; exact norm_sqrt_sub_b_le hη₅
    have h2 : ‖CFC.sqrt (star (yB j : A) * (yB j : A)) - (aB 0 : A)‖ < γ_G1 / 4 := by
      rw [norm_sub_rev]
      exact (hb_sqrt_close_a0 j).trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have hθ_γu : θ_a ≤ γ_u / 32 := (min_le_left _ _).trans (min_le_right _ _)
    have hγ_G : γ_u ≤ γ_G1 := (min_le_left _ _).trans (min_le_right _ _)
    have h3 : ‖(aB 0 : A) - ozS φ₀ x 0‖ < γ_G1 / 4 := by
      have ha0 := ha_close_s 0
      linarith
    have hη₅_G1 : η₅ ≤ γ_G1 / 4 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have htri := oz_norm_sub_tri3 (bB j : A) (CFC.sqrt (star (yB j : A) * (yB j : A))) (aB 0 : A)
      (ozS φ₀ x 0)
    linarith
  let fK : ℝ → ℝ := ozKFun η₄
  let Z₀ (j : Fin n) : A := (ozW φ₀ j 0 * x) * cfcₙ fK (ozS φ₀ x 0)
  have hfK_norm : ‖cfcₙ fK (ozS φ₀ x 0)‖ ≤ 1 / Real.sqrt η₄ :=
    norm_cfcₙ_ozKFun_le (ozS_nonneg φ₀ hx_nn 0) hη₄
  have hpH_s0 := oz_sqrt_cutDown_eq (ozS_nonneg φ₀ hx_nn 0) hη₄
  have hyTilde_norm (j : Fin n) : ‖(yTildeB j : A)‖ ≤ 3 / 2 := by
    have hsq : ‖(yTildeB j : A)‖ * ‖(yTildeB j : A)‖ ≤ 2 := by
      rw [← CStarRing.norm_star_mul_self]; exact hb_norm j
    nlinarith only [hsq, norm_nonneg (yTildeB j : A)]
  have hs0_sq_nn : 0 ≤ ozS φ₀ x 0 * ozS φ₀ x 0 := by
    simpa only [(ozS_nonneg φ₀ hx_nn 0).isSelfAdjoint.star_eq] using
      star_mul_self_nonneg (ozS φ₀ x 0)
  have hs0_sq : ‖ozS φ₀ x 0 * ozS φ₀ x 0‖ ≤ 2 :=
    ((oz_norm_mul_le_left (ozS_norm hφ₀_contr hx_norm 0)).trans
      (ozS_norm hφ₀_contr hx_norm 0)).trans one_le_two
  have hH_a0 : ‖CFC.sqrt h - CFC.sqrt (CStarAlgebra.cutDown η₄ (ozS φ₀ x 0))‖ <
      min (ε₁ / 256) (1 / 24) := by
    rw [hh_eq, oz_sqrt_cutDown_eq (haB_nn 0) hη₄, hpH_s0]
    exact hcfc_sc (haB_nn 0).isSelfAdjoint (ozS_nonneg φ₀ hx_nn 0).isSelfAdjoint
      ((haB_norm 0).trans one_le_two) ((ozS_norm hφ₀_contr hx_norm 0).trans one_le_two)
      ((ha_close_s 0).trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have hz_close_Z₀ (j : Fin n) : ‖z j - Z₀ j‖ < min (ε₁ / 16) (1 / 4) := by
    have hG_b := hcfc_G1 (hbB_nnA j).isSelfAdjoint (ozS_nonneg φ₀ hx_nn 0).isSelfAdjoint
      (hb_norm j) ((ozS_norm hφ₀_contr hx_norm 0).trans one_le_two) (hb_s0 j)
    have hL_y := hcfc_L (star_mul_self_nonneg (yB j : A)).isSelfAdjoint hs0_sq_nn.isSelfAdjoint
      (hy_sy_norm j) hs0_sq
      ((hy_sy_s0 j).trans_le
        (by have : γ_u ≤ γ_L := (min_le_left _ _).trans (min_le_left _ _)
            linarith only [this, hγ_u]))
    exact oz_step3_z_close_Z0 hx_nn hη₄ hη₅ hη₆ hη₅_le_η₄ hη₆_le_η₄
      ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
      j hsqrt_h_norm (hy_close j) (hy_norm j) hG_b hL_y hH_a0 (hyTilde_norm j)
  have hc_close_z (j : Fin n) : ‖(cB j : A) - z j‖ < ε₁ / 8 := by
    by_cases hj0 : j = 0
    · subst hj0
      have h1 : ‖CFC.sqrt h - CFC.sqrt (CStarAlgebra.cutDown η₄ (ozS φ₀ x 0))‖ < ε₁ / 256 :=
        hH_a0.trans_le (min_le_left _ _)
      have hsqrt_s0_eq : CFC.sqrt (CStarAlgebra.cutDown η₄ (ozS φ₀ x 0)) =
          ozS φ₀ x 0 * cfcₙ fK (ozS φ₀ x 0) := by
        rw [hpH_s0]
        have hid : ozS φ₀ x 0 = cfcₙ (fun t : ℝ ↦ t) (ozS φ₀ x 0) :=
          (cfcₙ_id' ℝ (ozS φ₀ x 0) (ozS_nonneg φ₀ hx_nn 0).isSelfAdjoint).symm
        conv_rhs => enter [1]; rw [hid]
        rw [← cfcₙ_mul (fun t : ℝ ↦ t) fK (ozS φ₀ x 0) continuousOn_id rfl
          (continuous_ozKFun hη₄).continuousOn (ozKFun_zero hη₄)]
        exact cfcₙ_congr fun t _ ↦ (t_mul_ozKFun_eq_sqrt_cutFun hη₄).symm
      have h2 : ‖ozS φ₀ x 0 * cfcₙ fK (ozS φ₀ x 0) - Z₀ 0‖ < ε₁ / 32 := by
        rw [show ozS φ₀ x 0 * cfcₙ fK (ozS φ₀ x 0) - Z₀ 0 =
            (ozS φ₀ x 0 - ozW φ₀ 0 0 * x) * cfcₙ fK (ozS φ₀ x 0) by dsimp [Z₀]; noncomm_ring]
        have hs0_k : ‖ozS φ₀ x 0 - ozW φ₀ 0 0 * x‖ < (ε₁ / 32) * Real.sqrt η₄ :=
          (hs_close 0).trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
            ((min_le_right _ _).trans (min_le_left _ _))))
        have hlt := mul_lt_mul_of_pos_right hs0_k (by positivity : 0 < 1 / Real.sqrt η₄)
        have hle := mul_le_mul_of_nonneg_left hfK_norm (norm_nonneg (ozS φ₀ x 0 - ozW φ₀ 0 0 * x))
        have hmul_eq : ((ε₁ / 32) * Real.sqrt η₄) * (1 / Real.sqrt η₄) = ε₁ / 32 := by
          rw [mul_assoc, mul_one_div_cancel (Real.sqrt_pos.mpr hη₄).ne', mul_one]
        exact ((norm_mul_le _ _).trans_lt (hle.trans_lt hlt)).trans_eq hmul_eq
      rw [← hsqrt_s0_eq] at h2
      have htri : ‖(cB 0 : A) - z 0‖ ≤
          ‖CFC.sqrt h - CFC.sqrt (CStarAlgebra.cutDown η₄ (ozS φ₀ x 0))‖ +
          ‖CFC.sqrt (CStarAlgebra.cutDown η₄ (ozS φ₀ x 0)) - Z₀ 0‖ + ‖z 0 - Z₀ 0‖ := by
        rw [hc_0, norm_sub_rev (z 0)]
        exact oz_norm_sub_tri3 _ _ _ _
      linarith only [htri, h1, h2, (hz_close_Z₀ 0).trans_le (min_le_left _ _), hε₁]
    · let mid : A := ((yTildeB j : A) * cfcₙ (ozG1Fun η₆) (bB j : A) * CFC.sqrt (bB j : A)) *
        star (dB_val j : A)
      have hsub1 : ‖(cB j : A) - mid‖ ≤ Real.sqrt η₆ := by
        rw [hc_ne j hj0]
        have heq : (yTildeB j : A) * star (dB_val j : A) - mid =
            ((yTildeB j : A) - (yTildeB j : A) * (cfcₙ (ozG1Fun η₆) (bB j : A) *
              CFC.sqrt (bB j : A))) * star (dB_val j : A) := by dsimp [mid]; noncomm_ring
        rw [heq]
        exact (oz_norm_mul_le_right (by rw [norm_star]; exact hdB_norm j)).trans
          (norm_yTilde_sub_mul_sqrt_ozG1_le (yTildeB j : A) hη₆)
      have hsub2 : ‖mid - z j‖ < θ_d := by
        have heq : mid - z j =
            ((yTildeB j : A) * cfcₙ (ozG1Fun η₆) (bB j : A)) *
              star ((dB_val j : A) * CFC.sqrt (bB j : A) - CFC.sqrt h) := by
          dsimp [mid, z]
          rw [star_sub, star_mul, (CFC.sqrt_nonneg (bB j : A)).isSelfAdjoint.star_eq,
            (CFC.sqrt_nonneg h).isSelfAdjoint.star_eq]
          noncomm_ring
        rw [heq]
        exact (oz_norm_mul_le_left (norm_yTilde_mul_ozG1_le_one (yTildeB j : A) hη₆)).trans_lt
          (by rw [norm_star]; exact hd_polar j)
      have htri := oz_norm_sub_tri (cB j : A) mid (z j)
      have hθd_eq : θ_d = ε₁ / 32 := rfl
      linarith only [htri, hsub1, hsub2, hsqrt_η₆_ε, hθd_eq, hε₁]
  have hc_close_Z₀ (j : Fin n) : ‖(cB j : A) - Z₀ j‖ < 3 * ε₁ / 16 := by
    have htri := oz_norm_sub_tri (cB j : A) (z j) (Z₀ j)
    linarith only [htri, hc_close_z j, (hz_close_Z₀ j).trans_le (min_le_left _ _)]
  have hc_norm (j : Fin n) : ‖(cB j : A)‖ ≤ 1 := by
    have hsq : ‖(cB j : A)‖ * ‖(cB j : A)‖ ≤ 1 := by
      rw [← CStarRing.norm_star_mul_self]
      have hcc : star (cB j : A) * (cB j : A) = h := by
        change ((star (cB j) * cB j : B) : A) = (hB : A)
        simp only [hc_orth j j, ↓reduceIte]
      rw [hcc]; exact hh_norm
    nlinarith only [hsq, norm_nonneg (cB j : A)]
  have hZ₀_norm (j : Fin n) : ‖Z₀ j‖ ≤ 5 / 4 := by
    have htri := oz_norm_sub_tri (Z₀ j) (z j) 0
    simp only [sub_zero, norm_sub_rev (Z₀ j)] at htri
    linarith [hz_norm j, (hz_close_Z₀ j).trans_le (min_le_right _ _)]
  have hEntry_close (j k : Fin n) : ‖ozW φ₀ j k * x - (cB j : A) * star (cB k : A)‖ < ε₁ :=
    oz_step4_entry_close hφ₀_oz hφ₀_contr hx_nn hx_norm hε₁ hη₄ (min_le_left _ _) rfl hδ_θp
      hδ_η₄ hx_comm
      (fun a ↦ (hs_close a).trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_right _ _)))))
      (fun a b ↦ htrK2 hφ₀_oz hφ₀_contr hx_nn hx_norm
        (fun u v ↦ (hx_comm u v).trans_le hδ_trK2) a b)
      (fun a ↦ (cB a : A)) hc_norm hc_close_Z₀ hZ₀_norm j k
  exact ⟨φ, hφ_contr, hφ_oz,
    oz_step5_matrix_sum B φ₀ φ cB x hε hφ_apply hEntry_close⟩

end MainTheorem

end Papers.arxiv_2310_12548
