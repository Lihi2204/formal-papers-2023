module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zehra İşbilir, Bahar Doğan Yazıcı, Mehmet
   Güner, "Hyperbolic Spinor Representations of Non-Null Framed Curves", arXiv:2311.17418 (v1),
   https://arxiv.org/abs/2311.17418. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_17418.HyperbolicSpinor
public import Papers.arxiv_2311_17418.AdaptedFrames

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Hyperbolic Spinor Representations of Timelike Framed Curves

Formalization of Subsection 4.2 of Zehra İşbilir, Bahar Doğan Yazıcı, and Mehmet Güner,
*Hyperbolic Spinor Representations of Non-Null Framed Curves* (`arXiv:2311.17418v1`), under standard
Lean axioms.

## Main declarations

- **Printed-convention disproofs**: `printedTimelikeSpinorRHS`,
  `printed_timelike_spinor_def_inconsistent`, `not_exists_printed_def5_minkowski3Pauli`,
  `printed_timelike_spinor_ode_third_leg_mismatch`.
- **Repaired timelike spinor representation**: `RepresentsTimelikeFrameAt`,
  `RepresentsTimelikeFrameOn`, `representsTimelikeFrameAt_iff_spinorVec`,
  `timelike_spinor_eq_or_eq_neg_of_representsTimelikeFrameAt`, `timelike_frame_of_unit_spinor`,
  `exists_unit_spinor_representing_timelike_triad`, `exists_spinor_representing_timelike_frame_at`,
  `representsTimelikeFrameOn_spinorVec`.
- **Single spinor equation & converse**: `timelikeSpinorRHS`, `timelike_spinor_deriv_eq`,
  `hasTimelikeFrenetOn_of_timelike_spinor_deriv`,
  `spinorVec_mem_delta2_and_diff_of_timelike_spinor_deriv`.
- **Vector & component formulas**: `timelike_frame_spinor_reps`,
  `timelike_frame_components_of_spinor`, `timelike_frame_real_components_of_spinor`,
  `printed_timelike_frame_spinor_reps`, `printed_timelike_frame_components_of_spinor`.
- **Adapted timelike spinors**: `timelike_adapted_spinor_relation`,
  `representsTimelikeFrameAt_of_timelike_adapted_spinor`, `timelike_bishop_spinor_deriv_eq`,
  `timelike_adapted_frenet_spinor_deriv_eq`, `timelike_spinor_deriv_bishop_curvatures`,
  `timelike_spinor_deriv_frenet_curvatures`, `timelike_bishop_spinor_deriv_general_curvatures`,
  `timelike_adapted_frenet_spinor_deriv_general_curvatures`, algebraic substitution identities
  `printedTimelikeSpinorRHS_*`, and `timelike_spinor_nonvacuous_witness`.

## Source correspondence

- `sn-article.tex` (`arXiv:2311.17418v1`), Subsection 4.2
  (lines 1033–1138): Definitions 5–6, Theorems 14–19, Corollary 7, Eqs. (46)–(47), and Items 1–2.

## Mathematical notes

1. Subsection 4.2, Definition 5 (lines 1041–1049): writing `μ + j ν₁ = ψᵗ σ ψ` and
   `ν₂ = -ψ̂ᵗ σ ψ` swaps the timelike leg `μ ∈ H₀²` and the first spacelike leg `ν₁ ∈ S₁²`.
   Under `minkowski3Pauli` (`ℝ₁³`), every unit spinor satisfies `spinorVecA ψ ∈ deSitter2` and
   `spinorVecB ψ ∈ hyperbolic2`, so `(spinorVecB ψ, spinorVecC ψ) ∉ delta2`; even under
   `printedPauli`, no unit spinor satisfies `(printedSpinorVecB ψ, printedSpinorVecC ψ) ∈ delta2`
   and `printedSpinorVecA ψ = minkowski3Cross (printedSpinorVecB ψ) (printedSpinorVecC ψ)`
   (`printed_timelike_spinor_def_inconsistent`). Placing `ν₁` in the real slot and `μ` in the
   `j`-slot (`ν₁ + j μ = ψᵗ σ ψ`, `ν₂ = -ψ̂ᵗ σ ψ`) resolves this (`timelike_frame_of_unit_spinor`,
   `exists_unit_spinor_representing_timelike_triad`).
2. Subsection 4.2, Theorem 14 (lines 1051–1056): states `Δ₁` in place of `Δ₂`, and with
   `μ + j ν₁` the printed equation `ψ' = (1/2) [j l₂ ψ - (l₃ + j l₁) ψ̂]` yields
   `ν₂' = -l₃ μ + l₁ ν₁` instead of Eq. (12)'s `l₃ μ - l₁ ν₁`
   (`printed_timelike_spinor_ode_third_leg_mismatch`). Under the repaired convention `ν₁ + j μ`,
   the sharp spinor equation is `ψ' = (1/2) [j l₂ ψ - (l₁ + j l₃) ψ̂]` (`timelike_spinor_deriv_eq`,
   `hasTimelikeFrenetOn_of_timelike_spinor_deriv`).
3. Subsection 4.2, Definition 6 (line 1059) uses `Υ` in prose for `η`; Items 1–2 (lines
   1070–1080, Eqs. (46)–(47)), Theorem 15 (lines 1085–1091), Corollary 7 (lines 1094–1103), and
   Theorems 16–19 (lines 1108–1137) propagate the `μ ↔ ν₁` and `l₁ ↔ l₃` transposition (plus
   lowercase `\theta` on line 1111). Both the sharp repaired geometric theorems and the printed
   algebraic identities are proved below.
-/

@[expose] public section

open PseudoEuclidean

namespace Papers.arxiv_2311_17418

/-! ### Private Algebraic and Differential Helpers -/

section Helpers

private lemma hyp_two_cancel {x y : HypNum} (h : 2 * x = 2 * y) : x = y := by
  have h2 : algebraMap ℝ HypNum (2⁻¹ : ℝ) * 2 = 1 := by
    rw [show (2 : HypNum) = algebraMap ℝ HypNum 2 from rfl, ← map_mul]; norm_num
  calc
    x = algebraMap ℝ HypNum 2⁻¹ * (2 * x) := by rw [← mul_assoc, h2, one_mul]
    _ = y := by rw [h, ← mul_assoc, h2, one_mul]

private lemma star_algebraMap_real (c : ℝ) :
    star (algebraMap ℝ HypNum c) = algebraMap ℝ HypNum c := by
  ext <;> simp

private lemma re_one_hyp : (1 : HypNum).re = 1 := rfl
private lemma im_one_hyp : (1 : HypNum).im = 0 := rfl
private lemma re_two_hyp : (2 : HypNum).re = 2 := rfl
private lemma im_two_hyp : (2 : HypNum).im = 0 := rfl

private lemma spinorBilin_spinorMate_self_eq {σ : Fin 3 → Matrix (Fin 2) (Fin 2) HypNum}
    (hstar : ∀ η φ i,
      star (spinorBilin σ η φ i) = -spinorBilin σ (spinorMate η) (spinorMate φ) i)
    {a b : Fin 3 → ℝ} {η : HypSpinor}
    (hab : ofRealVec3 a + hypJ • ofRealVec3 b = spinorBilin σ η η) :
    spinorBilin σ (spinorMate η) (spinorMate η) = -ofRealVec3 a + hypJ • ofRealVec3 b := by
  funext i
  have hh := congrArg Neg.neg (hstar η η i)
  rw [neg_neg] at hh
  rw [← hh, ← congrFun hab i]
  ext <;> simp [hypJ_def]

private lemma spinorBilin_ode_aux {σ : Fin 3 → Matrix (Fin 2) (Fin 2) HypNum}
    (hσ : ∀ i : Fin 3, (σ i).IsSymm)
    (hstar : ∀ η φ i,
      star (spinorBilin σ η φ i) = -spinorBilin σ (spinorMate η) (spinorMate φ) i)
    {a b c : Fin 3 → ℝ} {η ψ' : HypSpinor} {p q r : ℝ}
    (hab : ofRealVec3 a + hypJ • ofRealVec3 b = spinorBilin σ η η)
    (hc : ofRealVec3 c = -spinorBilin σ (spinorMate η) η)
    (hψ' : ψ' = (2⁻¹ : ℝ) • ((hypJ * algebraMap ℝ HypNum q) • η -
      (algebraMap ℝ HypNum p + hypJ * algebraMap ℝ HypNum r) • spinorMate η)) :
    (2 : ℝ) • spinorBilin σ η ψ' = ofRealVec3 (q • b + p • c) + hypJ • ofRealVec3 (q • a + r • c) ∧
      -(spinorBilin σ (spinorMate ψ') η + spinorBilin σ (spinorMate η) ψ') =
        ofRealVec3 (r • b - p • a) := by
  have hmate_self := spinorBilin_spinorMate_self_eq hstar hab
  have hη_mate : spinorBilin σ η (spinorMate η) = -ofRealVec3 c := by
    rw [spinorBilin_comm hσ, ← neg_neg (spinorBilin σ (spinorMate η) η), ← hc]
  have hmate_η : spinorBilin σ (spinorMate η) η = -ofRealVec3 c := by
    rw [← neg_neg (spinorBilin σ (spinorMate η) η), ← hc]
  have hmate' : spinorMate ψ' = (2⁻¹ : ℝ) • ((-hypJ * algebraMap ℝ HypNum q) • spinorMate η +
      (algebraMap ℝ HypNum p - hypJ * algebraMap ℝ HypNum r) • η) := by
    rw [hψ', spinorMate_smul_real, sub_eq_add_neg, spinorMate_add, spinorMate_smul,
      spinorMate_neg, spinorMate_smul, spinorMate_spinorMate]
    funext k; dsimp; ext <;> simp [hypJ_def]
  have half_two : ∀ w : Fin 3 → HypNum, (2 : ℝ) • ((2⁻¹ : ℝ) • w) = w := fun w ↦ by
    rw [smul_smul]; norm_num
  have h1 : (2 : ℝ) • spinorBilin σ η ψ' =
      ofRealVec3 (q • b + p • c) + hypJ • ofRealVec3 (q • a + r • c) := by
    rw [hψ', spinorBilin_smul_real_right, half_two, sub_eq_add_neg, spinorBilin_add_right,
      spinorBilin_neg_right, spinorBilin_smul_right, spinorBilin_smul_right, ← hab, hη_mate]
    funext i; dsimp; ext <;> simp [hypJ_def]
  have h2 : -(spinorBilin σ (spinorMate ψ') η + spinorBilin σ (spinorMate η) ψ') =
      ofRealVec3 (r • b - p • a) := by
    rw [hmate', hψ', spinorBilin_smul_real_left, spinorBilin_smul_real_right,
      spinorBilin_add_left, spinorBilin_smul_left, spinorBilin_smul_left,
      sub_eq_add_neg ((hypJ * algebraMap ℝ HypNum q) • η), spinorBilin_add_right,
      spinorBilin_neg_right, spinorBilin_smul_right, spinorBilin_smul_right,
      spinorBilin_comm hσ η η, hmate_η, hmate_self, ← hab]
    funext i; dsimp; ext <;> simp [hypJ_def] <;> ring
  exact ⟨h1, h2⟩

private lemma hasDerivAt_reVec3_of_hasHypDerivAt {f : ℝ → Fin 3 → HypNum} {f' : Fin 3 → HypNum}
    {s : ℝ} (hf : ∀ i : Fin 3, HasHypDerivAt (fun t ↦ f t i) (f' i) s) :
    HasDerivAt (fun t ↦ reVec3 (f t)) (reVec3 f') s :=
  hasDerivAt_pi.mpr fun i ↦ (hf i).1

private lemma hasDerivAt_imVec3_of_hasHypDerivAt {f : ℝ → Fin 3 → HypNum} {f' : Fin 3 → HypNum}
    {s : ℝ} (hf : ∀ i : Fin 3, HasHypDerivAt (fun t ↦ f t i) (f' i) s) :
    HasDerivAt (fun t ↦ imVec3 (f t)) (imVec3 f') s :=
  hasDerivAt_pi.mpr fun i ↦ (hf i).2

private lemma hasDerivAt_spinorTriad_of_hasSpinorDerivAt
    {σ : Fin 3 → Matrix (Fin 2) (Fin 2) HypNum}
    (hσ : ∀ i : Fin 3, (σ i).IsSymm)
    (hstar : ∀ η φ i,
      star (spinorBilin σ η φ i) = -spinorBilin σ (spinorMate η) (spinorMate φ) i)
    {I : Set ℝ} {a b c : ℝ → Fin 3 → ℝ} {ψ : ℝ → HypSpinor} {p q r s : ℝ}
    (hI : I ∈ nhds s)
    (hrep : ∀ t ∈ I, ofRealVec3 (a t) + hypJ • ofRealVec3 (b t) = spinorBilin σ (ψ t) (ψ t) ∧
      ofRealVec3 (c t) = -spinorBilin σ (spinorMate (ψ t)) (ψ t))
    (hψ : HasSpinorDerivAt ψ ((2⁻¹ : ℝ) • ((hypJ * algebraMap ℝ HypNum q) • ψ s -
      (algebraMap ℝ HypNum p + hypJ * algebraMap ℝ HypNum r) • spinorMate (ψ s))) s) :
    HasDerivAt a (q • b s + p • c s) s ∧ HasDerivAt b (q • a s + r • c s) s ∧
      HasDerivAt c (r • b s - p • a s) s := by
  have hs := mem_of_mem_nhds hI
  obtain ⟨h1, h2⟩ := spinorBilin_ode_aux hσ hstar (hrep s hs).1 (hrep s hs).2 rfl
  have hd_self := hasDerivAt_reVec3_of_hasHypDerivAt
    (fun i ↦ hasSpinorDerivAt_spinorBilin_self hσ hψ i)
  have hd_self_im := hasDerivAt_imVec3_of_hasHypDerivAt
    (fun i ↦ hasSpinorDerivAt_spinorBilin_self hσ hψ i)
  have hd_mate := hasDerivAt_reVec3_of_hasHypDerivAt
    (fun i ↦ (hasSpinorDerivAt_spinorBilin σ (hasSpinorDerivAt_spinorMate hψ) hψ i).neg)
  have hev_a : a =ᶠ[nhds s] fun t ↦ reVec3 (spinorBilin σ (ψ t) (ψ t)) := by
    filter_upwards [hI] with t ht
    have hre := congrArg reVec3 (hrep t ht).1
    simpa [reVec3_add, reVec3_ofRealVec3, reVec3_hypJ_smul_ofRealVec3] using hre
  have hev_b : b =ᶠ[nhds s] fun t ↦ imVec3 (spinorBilin σ (ψ t) (ψ t)) := by
    filter_upwards [hI] with t ht
    have him := congrArg imVec3 (hrep t ht).1
    simpa [imVec3_add, imVec3_ofRealVec3, imVec3_hypJ_smul_ofRealVec3] using him
  have hev_c : c =ᶠ[nhds s] fun t ↦ reVec3 (-spinorBilin σ (spinorMate (ψ t)) (ψ t)) := by
    filter_upwards [hI] with t ht
    have hre := congrArg reVec3 (hrep t ht).2
    simpa [reVec3_ofRealVec3] using hre
  have h1re : reVec3 ((2 : ℝ) • spinorBilin σ (ψ s)
      ((2⁻¹ : ℝ) • ((hypJ * algebraMap ℝ HypNum q) • ψ s -
        (algebraMap ℝ HypNum p + hypJ * algebraMap ℝ HypNum r) • spinorMate (ψ s)))) =
      q • b s + p • c s := by
    rw [h1, reVec3_add, reVec3_ofRealVec3, reVec3_hypJ_smul_ofRealVec3, add_zero]
  have h1im : imVec3 ((2 : ℝ) • spinorBilin σ (ψ s)
      ((2⁻¹ : ℝ) • ((hypJ * algebraMap ℝ HypNum q) • ψ s -
        (algebraMap ℝ HypNum p + hypJ * algebraMap ℝ HypNum r) • spinorMate (ψ s)))) =
      q • a s + r • c s := by
    rw [h1, imVec3_add, imVec3_ofRealVec3, imVec3_hypJ_smul_ofRealVec3, zero_add]
  have h2re : reVec3 (-(spinorBilin σ (spinorMate
      ((2⁻¹ : ℝ) • ((hypJ * algebraMap ℝ HypNum q) • ψ s -
        (algebraMap ℝ HypNum p + hypJ * algebraMap ℝ HypNum r) • spinorMate (ψ s)))) (ψ s) +
      spinorBilin σ (spinorMate (ψ s))
        ((2⁻¹ : ℝ) • ((hypJ * algebraMap ℝ HypNum q) • ψ s -
          (algebraMap ℝ HypNum p + hypJ * algebraMap ℝ HypNum r) • spinorMate (ψ s))))) =
      r • b s - p • a s := by
    rw [h2, reVec3_ofRealVec3]
  exact ⟨(hd_self.congr_of_eventuallyEq hev_a).congr_deriv h1re,
    (hd_self_im.congr_of_eventuallyEq hev_b).congr_deriv h1im,
    (hd_mate.congr_of_eventuallyEq hev_c).congr_deriv h2re⟩

private lemma timelike_hyp_frame_coeff_eq_zero {u₁ u₂ m : Fin 3 → ℝ}
    (h11 : signedInner (singleTimelikeSign 0) u₁ u₁ = 1)
    (h22 : signedInner (singleTimelikeSign 0) u₂ u₂ = 1)
    (hmm : signedInner (singleTimelikeSign 0) m m = -1)
    (h12 : signedInner (singleTimelikeSign 0) u₁ u₂ = 0)
    (hm1 : signedInner (singleTimelikeSign 0) m u₁ = 0)
    (hm2 : signedInner (singleTimelikeSign 0) m u₂ = 0)
    {α β : HypNum}
    (h : α • (ofRealVec3 u₁ + hypJ • ofRealVec3 m) + β • ofRealVec3 u₂ = 0) :
    α = 0 ∧ β = 0 := by
  have hre : α.re • u₁ + α.im • m + β.re • u₂ = 0 := by
    ext i
    have hi := congrArg (fun f : Fin 3 → HypNum ↦ (f i).re) h
    simp [ofRealVec3_apply, hypJ_def] at hi
    dsimp; linarith
  have him : α.im • u₁ + α.re • m + β.im • u₂ = 0 := by
    ext i
    have hi := congrArg (fun f : Fin 3 → HypNum ↦ (f i).im) h
    simp [ofRealVec3_apply, hypJ_def] at hi
    dsimp; linarith
  have hα_re : α.re = 0 := by
    have hdot := congrArg (fun v ↦ signedInner (singleTimelikeSign 0) v u₁) hre
    rw [signedInner_zero_left, signedInner_add_left, signedInner_add_left,
      signedInner_smul_left, signedInner_smul_left, signedInner_smul_left,
      h11, hm1, signedInner_comm, h12] at hdot
    linarith
  have hα_im : α.im = 0 := by
    have hdot := congrArg (fun v ↦ signedInner (singleTimelikeSign 0) v m) hre
    rw [signedInner_zero_left, signedInner_add_left, signedInner_add_left,
      signedInner_smul_left, signedInner_smul_left, signedInner_smul_left,
      signedInner_comm, hm1, hmm, signedInner_comm, hm2] at hdot
    linarith
  have hβ_re : β.re = 0 := by
    have hdot := congrArg (fun v ↦ signedInner (singleTimelikeSign 0) v u₂) hre
    rw [signedInner_zero_left, signedInner_add_left, signedInner_add_left,
      signedInner_smul_left, signedInner_smul_left, signedInner_smul_left,
      h12, hm2, h22] at hdot
    linarith
  have hβ_im : β.im = 0 := by
    have hdot := congrArg (fun v ↦ signedInner (singleTimelikeSign 0) v u₂) him
    rw [signedInner_zero_left, signedInner_add_left, signedInner_add_left,
      signedInner_smul_left, signedInner_smul_left, signedInner_smul_left,
      h12, hm2, h22] at hdot
    linarith
  exact ⟨QuadraticAlgebra.ext hα_re hα_im, QuadraticAlgebra.ext hβ_re hβ_im⟩

end Helpers

/-! ### 1. Printed Timelike Convention Inconsistency and Third-Leg Sign Mismatch -/

section PrintedTimelike

/-- Right-hand side of the printed timelike spinor differential equation
`(1/2) [j l₂ ψ - (l₃ + j l₁) ψ̂]`. -/
noncomputable def printedTimelikeSpinorRHS
    (l₁ l₂ l₃ : ℝ → ℝ) (ψ : ℝ → HypSpinor) (s : ℝ) : HypSpinor :=
  (2⁻¹ : ℝ) • ((hypJ * algebraMap ℝ HypNum (l₂ s)) • ψ s -
    (algebraMap ℝ HypNum (l₃ s) + hypJ * algebraMap ℝ HypNum (l₁ s)) • spinorMate (ψ s))

/-- Definitional unfolding lemma for `printedTimelikeSpinorRHS`. -/
lemma printedTimelikeSpinorRHS_def (l₁ l₂ l₃ : ℝ → ℝ) (ψ : ℝ → HypSpinor) (s : ℝ) :
    printedTimelikeSpinorRHS l₁ l₂ l₃ ψ s =
      (2⁻¹ : ℝ) • ((hypJ * algebraMap ℝ HypNum (l₂ s)) • ψ s -
        (algebraMap ℝ HypNum (l₃ s) + hypJ * algebraMap ℝ HypNum (l₁ s)) • spinorMate (ψ s)) :=
  rfl

/-- Pointwise evaluation lemma for `printedTimelikeSpinorRHS`. -/
@[simp, grind =]
lemma printedTimelikeSpinorRHS_apply (l₁ l₂ l₃ : ℝ → ℝ) (ψ : ℝ → HypSpinor) (s : ℝ) :
    printedTimelikeSpinorRHS l₁ l₂ l₃ ψ s =
      (2⁻¹ : ℝ) • ((hypJ * algebraMap ℝ HypNum (l₂ s)) • ψ s -
        (algebraMap ℝ HypNum (l₃ s) + hypJ * algebraMap ℝ HypNum (l₁ s)) • spinorMate (ψ s)) :=
  rfl

/-- Minkowski self-inner product identity for `printedSpinorVecA ψ`. -/
theorem minkowski3Inner_printedSpinorVecA_self (ψ : HypSpinor) :
    minkowski3Inner (printedSpinorVecA ψ) (printedSpinorVecA ψ) =
      2 * (printedSpinorVecA ψ 2) ^ 2 - spinorNormSq ψ ^ 2 := by
  rw [spinorNormSq_eq_re_im, printedSpinorVecA_eq, minkowski3Inner_apply]
  dsimp; ring

/-- **Impossibility of the printed timelike spinor representation**:
(a) Under `minkowski3Pauli` (`ℝ₁³`), every unit spinor `ψ` has `spinorVecA ψ ∈ deSitter2`
(hence `∉ hyperbolic2`) and `spinorVecB ψ ∈ hyperbolic2` (hence `(spinorVecB ψ, spinorVecC ψ) ∉
delta2`).
(b) Even under `printedPauli`, there is no unit spinor `ψ` with
`(printedSpinorVecB ψ, printedSpinorVecC ψ) ∈ delta2` and
`printedSpinorVecA ψ = minkowski3Cross (printedSpinorVecB ψ) (printedSpinorVecC ψ)`. -/
theorem printed_timelike_spinor_def_inconsistent :
    (∀ ψ : HypSpinor, spinorNormSq ψ = 1 →
      spinorVecA ψ ∈ deSitter2 ∧ spinorVecA ψ ∉ hyperbolic2 ∧
      spinorVecB ψ ∈ hyperbolic2 ∧ (spinorVecB ψ, spinorVecC ψ) ∉ delta2) ∧
    (¬ ∃ ψ : HypSpinor, spinorNormSq ψ = 1 ∧
      (printedSpinorVecB ψ, printedSpinorVecC ψ) ∈ delta2 ∧
      printedSpinorVecA ψ = minkowski3Cross (printedSpinorVecB ψ) (printedSpinorVecC ψ)) := by
  refine ⟨fun ψ hψ ↦ ?_, ?_⟩
  · have htriad := spinorVec_mem_delta1_of_normSq_eq_one hψ
    refine ⟨htriad.1, fun hhyp ↦ ?_, htriad.2.1, fun hδ ↦ ?_⟩
    · rw [mem_deSitter2_iff] at htriad
      rw [mem_hyperbolic2_iff] at hhyp
      linarith [htriad.1]
    · rw [mem_delta2_iff, mem_deSitter2_iff] at hδ
      rw [mem_hyperbolic2_iff] at htriad
      linarith [htriad.2.1]
  · rintro ⟨ψ, hnorm, hδ, hcross⟩
    have hB_in : printedSpinorVecB ψ ∈ deSitter2 := (mem_delta2_iff.mp hδ).1
    have hB_sq : printedSpinorVecB ψ 2 = 0 := by
      rw [mem_deSitter2_iff, minkowski3Inner_printedSpinorVecB_self, hnorm] at hB_in
      nlinarith [sq_nonneg (printedSpinorVecB ψ 2)]
    have hA_hyp : printedSpinorVecA ψ ∈ hyperbolic2 := by
      rw [hcross]
      exact minkowski3Cross_mem_hyperbolic2_of_mem_delta2 hδ
    have hA_sq : printedSpinorVecA ψ 2 = 0 := by
      rw [mem_hyperbolic2_iff, minkowski3Inner_printedSpinorVecA_self, hnorm] at hA_hyp
      nlinarith [sq_nonneg (printedSpinorVecA ψ 2)]
    have h2zero : spinorBilin printedPauli ψ ψ 2 = 0 := by
      apply QuadraticAlgebra.ext
      · change printedSpinorVecA ψ 2 = 0; exact hA_sq
      · change printedSpinorVecB ψ 2 = 0; exact hB_sq
    have hmul0 : ψ 0 * ψ 1 = 0 := by
      have hcomp := congrFun (spinorBilin_printedPauli_self ψ) 2
      rw [h2zero] at hcomp
      exact hyp_two_cancel (by
        simp only [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hcomp
        linear_combination hcomp)
    let e := (SplitComplex.toNullCoordsAlgEquiv : HypNum ≃ₐ[ℝ] ℝ × ℝ)
    have heprod : e (ψ 0) * e (ψ 1) = 0 := by rw [← map_mul, hmul0, map_zero]
    have hx01 : (e (ψ 0)).1 * (e (ψ 1)).1 = 0 := congrArg Prod.fst heprod
    have hy01 : (e (ψ 0)).2 * (e (ψ 1)).2 = 0 := congrArg Prod.snd heprod
    have hsum : (e (ψ 0)).1 * (e (ψ 0)).2 + (e (ψ 1)).1 * (e (ψ 1)).2 = 1 := by
      have hn0 := SplitComplex.norm_eq_mul_toNullCoordsAlgEquiv (ψ 0)
      have hn1 := SplitComplex.norm_eq_mul_toNullCoordsAlgEquiv (ψ 1)
      rw [spinorNormSq_apply] at hnorm
      change QuadraticAlgebra.norm (ψ 0) + QuadraticAlgebra.norm (ψ 1) = 1 at hnorm
      linarith
    have hzero_case : ψ 0 = 0 ∨ ψ 1 = 0 := by
      rcases mul_eq_zero.mp hx01 with hx0 | hx1 <;> rcases mul_eq_zero.mp hy01 with hy0 | hy1
      · left; exact e.injective (by rw [map_zero]; exact Prod.ext hx0 hy0)
      · exfalso; rw [hx0, hy1, zero_mul, mul_zero, add_zero] at hsum; norm_num at hsum
      · exfalso; rw [hx1, hy0, mul_zero, zero_mul, add_zero] at hsum; norm_num at hsum
      · right; exact e.injective (by rw [map_zero]; exact Prod.ext hx1 hy1)
    have hopp : minkowski3Cross (printedSpinorVecB ψ) (printedSpinorVecC ψ) =
        -printedSpinorVecA ψ := by
      rcases hzero_case with hz0 | hz1
      · have hn1 : (ψ 1).re ^ 2 - (ψ 1).im ^ 2 = 1 := by
          have hn := hnorm
          rw [spinorNormSq_eq_re_im, hz0] at hn
          simpa using hn
        ext i; fin_cases i <;>
          simp [printedSpinorVecA_eq, printedSpinorVecB_eq, printedSpinorVecC_eq, hz0]
        · linear_combination ((ψ 1).re ^ 2 + (ψ 1).im ^ 2) * hn1
        · linear_combination -(2 * (ψ 1).re * (ψ 1).im) * hn1
      · have hn0 : (ψ 0).re ^ 2 - (ψ 0).im ^ 2 = 1 := by
          have hn := hnorm
          rw [spinorNormSq_eq_re_im, hz1] at hn
          simpa using hn
        ext i; fin_cases i <;>
          simp [printedSpinorVecA_eq, printedSpinorVecB_eq, printedSpinorVecC_eq, hz1]
        · linear_combination -((ψ 0).re ^ 2 + (ψ 0).im ^ 2) * hn0
        · linear_combination (2 * (ψ 0).re * (ψ 0).im) * hn0
    rw [hopp] at hcross
    have hA0 : printedSpinorVecA ψ = 0 := by
      ext i; have hi := congrFun hcross i; simp only [Pi.neg_apply, Pi.zero_apply] at hi ⊢
      linarith
    rw [mem_hyperbolic2_iff, hA0, minkowski3Inner_zero_left] at hA_hyp
    norm_num at hA_hyp

/-- Direct refutation of printed `μ + j ν₁ = ψᵗ σ ψ, ν₂ = -ψ̂ᵗ σ ψ` under `minkowski3Pauli`
for any pair `(ν₁, ν₂) ∈ delta2` with `μ = minkowski3Cross ν₁ ν₂`. -/
theorem not_exists_printed_def5_minkowski3Pauli :
    ¬ ∃ (ν₁ ν₂ : Fin 3 → ℝ) (ψ : HypSpinor), (ν₁, ν₂) ∈ delta2 ∧
      ofRealVec3 (minkowski3Cross ν₁ ν₂) + hypJ • ofRealVec3 ν₁ =
        spinorBilin minkowski3Pauli ψ ψ ∧
      ofRealVec3 ν₂ = -spinorBilin minkowski3Pauli (spinorMate ψ) ψ ∧
      spinorHermInner ψ ψ = 1 := by
  rintro ⟨ν₁, ν₂, ψ, hδ, h1, -, hnorm⟩
  rw [spinorHermInner_self, ← map_one (algebraMap ℝ HypNum)] at hnorm
  have hn1 := QuadraticAlgebra.algebraMap_inj.mp hnorm
  have hB : spinorVecB ψ = ν₁ := by
    have him := congrArg imVec3 h1
    simpa [imVec3_add, imVec3_ofRealVec3, imVec3_hypJ_smul_ofRealVec3, spinorVecB_def] using
      him.symm
  have hA : spinorVecA ψ = minkowski3Cross ν₁ ν₂ := by
    have hre := congrArg reVec3 h1
    simpa [reVec3_add, reVec3_ofRealVec3, reVec3_hypJ_smul_ofRealVec3, spinorVecA_def] using
      hre.symm
  have hm := minkowski3Cross_mem_hyperbolic2_of_mem_delta2 hδ
  rw [← hA] at hm
  exact (printed_timelike_spinor_def_inconsistent.1 ψ hn1).2.1 hm

/-- **Third-leg ODE mismatch of the printed timelike spinor equation**:
Even under `printedPauli` (or dropping `(ν₁, ν₂) ∈ delta2`), evolving a spinor by
`printedTimelikeSpinorRHS` with `μ + j ν₁ = ψᵗ σ ψ` and `ν₂ = -ψ̂ᵗ σ ψ` yields
`ν₂' = -l₃ μ + l₁ ν₁` (the opposite sign of `l₃ μ - l₁ ν₁`), refuted by a constant-curvature
solution with `l₁ = 1, l₂ = 0, l₃ = 0`. -/
theorem printed_timelike_spinor_ode_third_leg_mismatch :
    (∀ {I : Set ℝ} {μ ν₁ ν₂ : ℝ → Fin 3 → ℝ} {l₁ l₂ l₃ : ℝ → ℝ} {ψ : ℝ → HypSpinor} {s : ℝ},
      I ∈ nhds s →
      (∀ t ∈ I, ofRealVec3 (μ t) + hypJ • ofRealVec3 (ν₁ t) =
          spinorBilin printedPauli (ψ t) (ψ t) ∧
        ofRealVec3 (ν₂ t) = -spinorBilin printedPauli (spinorMate (ψ t)) (ψ t)) →
      HasSpinorDerivAt ψ (printedTimelikeSpinorRHS l₁ l₂ l₃ ψ s) s →
      HasDerivAt μ (l₂ s • ν₁ s + l₃ s • ν₂ s) s ∧
        HasDerivAt ν₁ (l₂ s • μ s + l₁ s • ν₂ s) s ∧
        HasDerivAt ν₂ (-(l₃ s) • μ s + l₁ s • ν₁ s) s) ∧
    (∃ (μ ν₁ ν₂ : ℝ → Fin 3 → ℝ) (l₁ l₂ l₃ : ℝ → ℝ) (ψ : ℝ → HypSpinor),
      (∀ s, spinorNormSq (ψ s) = 1 ∧
        ofRealVec3 (μ s) + hypJ • ofRealVec3 (ν₁ s) =
          spinorBilin printedPauli (ψ s) (ψ s) ∧
        ofRealVec3 (ν₂ s) = -spinorBilin printedPauli (spinorMate (ψ s)) (ψ s) ∧
        HasSpinorDerivAt ψ (printedTimelikeSpinorRHS l₁ l₂ l₃ ψ s) s ∧
        HasDerivAt μ (l₂ s • ν₁ s + l₃ s • ν₂ s) s ∧
        HasDerivAt ν₁ (l₂ s • μ s + l₁ s • ν₂ s) s) ∧
      (ν₁ 0, ν₂ 0) ∈ delta2 ∧ μ 0 ∈ hyperbolic2 ∧
      deriv ν₂ 0 ≠ l₃ 0 • μ 0 - l₁ 0 • ν₁ 0) := by
  constructor
  · intro I μ ν₁ ν₂ l₁ l₂ l₃ ψ s hI hrep hψ
    obtain ⟨h1, h2, h3⟩ := hasDerivAt_spinorTriad_of_hasSpinorDerivAt
      isSymm_printedPauli star_spinorBilin_printedPauli hI hrep hψ
    exact ⟨h1, h2, h3.congr_deriv (by module)⟩
  · let ψ : ℝ → HypSpinor := fun s ↦ ![⟨Real.cosh (s / 2), 0⟩, ⟨0, -Real.sinh (s / 2)⟩]
    let μ : ℝ → Fin 3 → ℝ := fun _ ↦ ![1, 0, 0]
    let ν₁ : ℝ → Fin 3 → ℝ := fun s ↦ ![0, Real.cosh s, Real.sinh s]
    let ν₂ : ℝ → Fin 3 → ℝ := fun s ↦ ![0, Real.sinh s, Real.cosh s]
    let l₁ : ℝ → ℝ := fun _ ↦ 1
    let l₂ : ℝ → ℝ := fun _ ↦ 0
    let l₃ : ℝ → ℝ := fun _ ↦ 0
    have hrep : ∀ s, ofRealVec3 (μ s) + hypJ • ofRealVec3 (ν₁ s) =
          spinorBilin printedPauli (ψ s) (ψ s) ∧
        ofRealVec3 (ν₂ s) = -spinorBilin printedPauli (spinorMate (ψ s)) (ψ s) := by
      intro s
      have hcosh : Real.cosh s = Real.cosh (s / 2) ^ 2 + Real.sinh (s / 2) ^ 2 := by
        have h := Real.cosh_add (s / 2) (s / 2)
        rw [add_halves] at h; rw [h, sq, sq]
      have hsinh : Real.sinh s = 2 * (Real.cosh (s / 2) * Real.sinh (s / 2)) := by
        have h := Real.sinh_add (s / 2) (s / 2)
        rw [add_halves] at h; rw [h]; ring
      constructor
      · rw [spinorBilin_printedPauli_self]
        funext i; fin_cases i
        · dsimp [μ, ν₁, ψ]; ext <;> simp [hypJ_def, re_one_hyp, im_one_hyp, sq]
          linear_combination -Real.cosh_sq_sub_sinh_sq (s / 2)
        · dsimp [μ, ν₁, ψ]; ext <;> simp [hypJ_def, sq]
          linarith [hcosh]
        · dsimp [μ, ν₁, ψ]; ext <;> simp [hypJ_def, re_two_hyp, im_two_hyp]
          linear_combination hsinh
      · rw [neg_spinorBilin_printedPauli_spinorMate_self]
        funext i; fin_cases i
        · dsimp [ν₂, ψ]; ext <;> simp
        · dsimp [ν₂, ψ]; ext <;> simp [hypJ_def]
          linarith [hsinh]
        · dsimp [ν₂, ψ]
          congr 1
          simp [SplitComplex.norm_eq_re_sq_sub_im_sq]
          linear_combination hcosh
    have hode : ∀ s, HasSpinorDerivAt ψ (printedTimelikeSpinorRHS l₁ l₂ l₃ ψ s) s := by
      intro s
      have hhalf : HasDerivAt (fun t ↦ t / 2) (2⁻¹ : ℝ) s := by
        simpa [div_eq_mul_inv] using (hasDerivAt_id s).mul_const (2⁻¹ : ℝ)
      have hc : HasDerivAt (fun t ↦ (ψ t 0).re) (2⁻¹ * Real.sinh (s / 2)) s := by
        have hc0 := (Real.hasDerivAt_cosh (s / 2)).comp s hhalf
        rw [Function.comp_def] at hc0
        exact hc0.congr_deriv (by ring)
      have hs' : HasDerivAt (fun t ↦ (ψ t 1).im) (-(2⁻¹ * Real.cosh (s / 2))) s := by
        have hs0 := ((Real.hasDerivAt_sinh (s / 2)).comp s hhalf).fun_neg
        rw [Function.comp_def] at hs0
        exact hs0.congr_deriv (by ring)
      intro k; fin_cases k <;> refine ⟨?_, ?_⟩
      · exact hc.congr_deriv
          (by simp [printedTimelikeSpinorRHS_apply, ψ, l₁, l₂, l₃, hypJ_def])
      · exact (hasDerivAt_const s (0 : ℝ)).congr_deriv
          (by simp [printedTimelikeSpinorRHS_apply, ψ, l₁, l₂, l₃, hypJ_def])
      · exact (hasDerivAt_const s (0 : ℝ)).congr_deriv
          (by simp [printedTimelikeSpinorRHS_apply, ψ, l₁, l₂, l₃, hypJ_def])
      · exact hs'.congr_deriv
          (by simp [printedTimelikeSpinorRHS_apply, ψ, l₁, l₂, l₃, hypJ_def])
    have hder : ∀ s, HasDerivAt μ (l₂ s • ν₁ s + l₃ s • ν₂ s) s ∧
        HasDerivAt ν₁ (l₂ s • μ s + l₁ s • ν₂ s) s ∧
        HasDerivAt ν₂ (-(l₃ s) • μ s + l₁ s • ν₁ s) s := fun s ↦ by
      obtain ⟨h1, h2, h3⟩ := hasDerivAt_spinorTriad_of_hasSpinorDerivAt
        isSymm_printedPauli star_spinorBilin_printedPauli Filter.univ_mem
        (fun t _ ↦ hrep t) (hode s)
      exact ⟨h1, h2, h3.congr_deriv (by module)⟩
    refine ⟨μ, ν₁, ν₂, l₁, l₂, l₃, ψ, fun s ↦ ⟨?_, (hrep s).1, (hrep s).2, hode s,
        (hder s).1, (hder s).2.1⟩, ?_, ?_, ?_⟩
    · rw [spinorNormSq_eq_re_im]
      simp only [ψ, Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination Real.cosh_sq_sub_sinh_sq (s / 2)
    · simp [mem_delta2_iff, mem_deSitter2_iff, ν₁, ν₂]
    · simp [mem_hyperbolic2_iff, μ]
    · rw [(hder 0).2.2.deriv]
      intro h
      have h1 := congrFun h 1
      simp [μ, ν₁, l₁, l₃] at h1
      norm_num at h1

end PrintedTimelike

/-! ### 2. Repaired Timelike Spinor Representations on `ℝ₁³` -/

section TimelikeRepresentation

/-- Pointwise repaired hyperbolic spinor representation of a timelike moving frame
`{ν₁(s), μ(s), ν₂(s)}` at `s ∈ ℝ`, encoding `ν₁(s) + j μ(s) = ψ(s)ᵗ σ ψ(s)`,
`ν₂(s) = -ψ̂(s)ᵗ σ ψ(s)`, and `ψ̄(s)ᵗ ψ(s) = 1` using `minkowski3Pauli`. -/
def RepresentsTimelikeFrameAt (ν₁ ν₂ : ℝ → Fin 3 → ℝ) (ψ : ℝ → HypSpinor) (s : ℝ) : Prop :=
  ofRealVec3 (ν₁ s) + hypJ • ofRealVec3 (timelikeMu ν₁ ν₂ s) =
      spinorBilin minkowski3Pauli (ψ s) (ψ s) ∧
    ofRealVec3 (ν₂ s) = -spinorBilin minkowski3Pauli (spinorMate (ψ s)) (ψ s) ∧
    spinorHermInner (ψ s) (ψ s) = 1

/-- Definitional equality lemma for `RepresentsTimelikeFrameAt`. -/
lemma representsTimelikeFrameAt_def (ν₁ ν₂ : ℝ → Fin 3 → ℝ) (ψ : ℝ → HypSpinor) (s : ℝ) :
    RepresentsTimelikeFrameAt ν₁ ν₂ ψ s =
      (ofRealVec3 (ν₁ s) + hypJ • ofRealVec3 (timelikeMu ν₁ ν₂ s) =
          spinorBilin minkowski3Pauli (ψ s) (ψ s) ∧
        ofRealVec3 (ν₂ s) = -spinorBilin minkowski3Pauli (spinorMate (ψ s)) (ψ s) ∧
        spinorHermInner (ψ s) (ψ s) = 1) :=
  rfl

/-- Logical equivalence unfolding `RepresentsTimelikeFrameAt`. -/
@[simp, grind =]
lemma representsTimelikeFrameAt_iff (ν₁ ν₂ : ℝ → Fin 3 → ℝ) (ψ : ℝ → HypSpinor) (s : ℝ) :
    RepresentsTimelikeFrameAt ν₁ ν₂ ψ s ↔
      ofRealVec3 (ν₁ s) + hypJ • ofRealVec3 (timelikeMu ν₁ ν₂ s) =
          spinorBilin minkowski3Pauli (ψ s) (ψ s) ∧
        ofRealVec3 (ν₂ s) = -spinorBilin minkowski3Pauli (spinorMate (ψ s)) (ψ s) ∧
        spinorHermInner (ψ s) (ψ s) = 1 :=
  Iff.rfl

/-- Repaired hyperbolic spinor representation of a timelike moving frame `{ν₁, μ, ν₂}` along
`I ⊆ ℝ`. -/
def RepresentsTimelikeFrameOn (I : Set ℝ) (ν₁ ν₂ : ℝ → Fin 3 → ℝ) (ψ : ℝ → HypSpinor) : Prop :=
  ∀ s ∈ I, RepresentsTimelikeFrameAt ν₁ ν₂ ψ s

/-- Definitional equality lemma for `RepresentsTimelikeFrameOn`. -/
lemma representsTimelikeFrameOn_def (I : Set ℝ) (ν₁ ν₂ : ℝ → Fin 3 → ℝ) (ψ : ℝ → HypSpinor) :
    RepresentsTimelikeFrameOn I ν₁ ν₂ ψ = ∀ s ∈ I, RepresentsTimelikeFrameAt ν₁ ν₂ ψ s :=
  rfl

/-- Logical equivalence unfolding `RepresentsTimelikeFrameOn`. -/
@[simp, grind =]
lemma representsTimelikeFrameOn_iff (I : Set ℝ) (ν₁ ν₂ : ℝ → Fin 3 → ℝ) (ψ : ℝ → HypSpinor) :
    RepresentsTimelikeFrameOn I ν₁ ν₂ ψ ↔ ∀ s ∈ I, RepresentsTimelikeFrameAt ν₁ ν₂ ψ s :=
  Iff.rfl

/-- Component characterization of `RepresentsTimelikeFrameAt` in terms of `spinorVecA`,
`spinorVecB`, `spinorVecC`, and `spinorNormSq`. -/
theorem representsTimelikeFrameAt_iff_spinorVec (ν₁ ν₂ : ℝ → Fin 3 → ℝ) (ψ : ℝ → HypSpinor)
    (s : ℝ) :
    RepresentsTimelikeFrameAt ν₁ ν₂ ψ s ↔
      spinorVecA (ψ s) = ν₁ s ∧ spinorVecB (ψ s) = timelikeMu ν₁ ν₂ s ∧
        spinorVecC (ψ s) = ν₂ s ∧ spinorNormSq (ψ s) = 1 := by
  rw [representsTimelikeFrameAt_iff]
  constructor
  · rintro ⟨h1, h2, hnorm⟩
    rw [spinorHermInner_self, ← map_one (algebraMap ℝ HypNum)] at hnorm
    refine ⟨?_, ?_, ?_, QuadraticAlgebra.algebraMap_inj.mp hnorm⟩
    · have hre := congrArg reVec3 h1
      simpa [reVec3_add, reVec3_ofRealVec3, reVec3_hypJ_smul_ofRealVec3, spinorVecA_def] using
        hre.symm
    · have him := congrArg imVec3 h1
      simpa [imVec3_add, imVec3_ofRealVec3, imVec3_hypJ_smul_ofRealVec3, spinorVecB_def] using
        him.symm
    · have hre := congrArg reVec3 h2
      simpa [reVec3_ofRealVec3, spinorVecC_def] using hre.symm
  · rintro ⟨hA, hB, hC, hnorm⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [← hA, ← hB, ofRealVec3_spinorVecA_add_hypJ_smul_spinorVecB]
    · rw [← hC, ofRealVec3_spinorVecC]
    · rw [spinorHermInner_self, hnorm, map_one]

/-- First spacelike leg projection `spinorVecA (ψ s) = ν₁ s`. -/
theorem RepresentsTimelikeFrameAt.spinorVecA_eq {ν₁ ν₂ : ℝ → Fin 3 → ℝ} {ψ : ℝ → HypSpinor}
    {s : ℝ} (h : RepresentsTimelikeFrameAt ν₁ ν₂ ψ s) : spinorVecA (ψ s) = ν₁ s :=
  ((representsTimelikeFrameAt_iff_spinorVec ν₁ ν₂ ψ s).mp h).1

/-- Generalized timelike tangent projection `spinorVecB (ψ s) = timelikeMu ν₁ ν₂ s`. -/
theorem RepresentsTimelikeFrameAt.spinorVecB_eq {ν₁ ν₂ : ℝ → Fin 3 → ℝ} {ψ : ℝ → HypSpinor}
    {s : ℝ} (h : RepresentsTimelikeFrameAt ν₁ ν₂ ψ s) :
    spinorVecB (ψ s) = timelikeMu ν₁ ν₂ s :=
  ((representsTimelikeFrameAt_iff_spinorVec ν₁ ν₂ ψ s).mp h).2.1

/-- Second spacelike leg projection `spinorVecC (ψ s) = ν₂ s`. -/
theorem RepresentsTimelikeFrameAt.spinorVecC_eq {ν₁ ν₂ : ℝ → Fin 3 → ℝ} {ψ : ℝ → HypSpinor}
    {s : ℝ} (h : RepresentsTimelikeFrameAt ν₁ ν₂ ψ s) : spinorVecC (ψ s) = ν₂ s :=
  ((representsTimelikeFrameAt_iff_spinorVec ν₁ ν₂ ψ s).mp h).2.2.1

/-- Unit spinor norm identity `spinorNormSq (ψ s) = 1`. -/
theorem RepresentsTimelikeFrameAt.spinorNormSq_eq_one {ν₁ ν₂ : ℝ → Fin 3 → ℝ} {ψ : ℝ → HypSpinor}
    {s : ℝ} (h : RepresentsTimelikeFrameAt ν₁ ν₂ ψ s) : spinorNormSq (ψ s) = 1 :=
  ((representsTimelikeFrameAt_iff_spinorVec ν₁ ν₂ ψ s).mp h).2.2.2

/-- Negating a representing spinor preserves `RepresentsTimelikeFrameAt`. -/
theorem RepresentsTimelikeFrameAt.neg {ν₁ ν₂ : ℝ → Fin 3 → ℝ} {ψ : ℝ → HypSpinor} {s : ℝ}
    (h : RepresentsTimelikeFrameAt ν₁ ν₂ ψ s) : RepresentsTimelikeFrameAt ν₁ ν₂ (-ψ) s := by
  rw [representsTimelikeFrameAt_iff_spinorVec] at h ⊢
  simpa only [Pi.neg_apply, spinorVecA_neg, spinorVecB_neg, spinorVecC_neg, spinorNormSq_neg]
    using h

/-- Negating a representing spinor preserves `RepresentsTimelikeFrameOn`. -/
theorem RepresentsTimelikeFrameOn.neg {I : Set ℝ} {ν₁ ν₂ : ℝ → Fin 3 → ℝ} {ψ : ℝ → HypSpinor}
    (h : RepresentsTimelikeFrameOn I ν₁ ν₂ ψ) : RepresentsTimelikeFrameOn I ν₁ ν₂ (-ψ) :=
  fun s hs ↦ (h s hs).neg

/-- **Two-to-one uniqueness**: any two hyperbolic spinors representing the same timelike moving
frame at `s` agree up to an overall sign. -/
theorem timelike_spinor_eq_or_eq_neg_of_representsTimelikeFrameAt {ν₁ ν₂ : ℝ → Fin 3 → ℝ}
    {ψ φ : ℝ → HypSpinor} {s : ℝ}
    (hψ : RepresentsTimelikeFrameAt ν₁ ν₂ ψ s) (hφ : RepresentsTimelikeFrameAt ν₁ ν₂ φ s) :
    ψ s = φ s ∨ ψ s = -φ s := by
  rw [spinor_eq_or_eq_neg_iff_same_triad]
  exact ⟨hψ.spinorVecA_eq.trans hφ.spinorVecA_eq.symm,
    hψ.spinorVecB_eq.trans hφ.spinorVecB_eq.symm,
    hψ.spinorVecC_eq.trans hφ.spinorVecC_eq.symm⟩

/-- **Consistency of the repaired representation**: every unit hyperbolic spinor `ψ` produces a
genuine pair `(spinorVecA ψ, spinorVecC ψ) ∈ delta2` with future-pointing timelike cross product
`minkowski3Cross (spinorVecA ψ) (spinorVecC ψ) = spinorVecB ψ` and satisfies
`RepresentsTimelikeFrameAt`. -/
theorem timelike_frame_of_unit_spinor {ψ : HypSpinor} (hψ : spinorNormSq ψ = 1) (s : ℝ) :
    spinorVecA ψ ∈ deSitter2 ∧ spinorVecC ψ ∈ deSitter2 ∧
      (spinorVecA ψ, spinorVecC ψ) ∈ delta2 ∧
      minkowski3Cross (spinorVecA ψ) (spinorVecC ψ) = spinorVecB ψ ∧
      spinorVecB ψ ∈ hyperbolic2 ∧ 0 < spinorVecB ψ 0 ∧
      RepresentsTimelikeFrameAt (fun _ ↦ spinorVecA ψ) (fun _ ↦ spinorVecC ψ) (fun _ ↦ ψ) s := by
  have h1 := spinorVec_mem_delta1_of_normSq_eq_one hψ
  have hca : spinorVecC ψ ∈ deSitter2 := h1.2.2.2.1
  have hδ2 : (spinorVecA ψ, spinorVecC ψ) ∈ delta2 :=
    ⟨h1.1, hca, minkowski3Inner_spinorVecA_spinorVecC ψ⟩
  have hac : minkowski3Cross (spinorVecA ψ) (spinorVecC ψ) = spinorVecB ψ := by
    rw [← h1.2.2.2.2, minkowski3Cross_minkowski3Cross_right,
      minkowski3Inner_spinorVecA_spinorVecB, zero_smul, sub_zero,
      mem_deSitter2_iff.mp h1.1, one_smul]
  have hmu : timelikeMu (fun _ ↦ spinorVecA ψ) (fun _ ↦ spinorVecC ψ) s = spinorVecB ψ := by
    rw [timelikeMu_apply]; exact hac
  refine ⟨h1.1, hca, hδ2, hac, h1.2.1, spinorVecB_zero_pos_of_normSq_eq_one hψ, ?_⟩
  rw [representsTimelikeFrameAt_iff_spinorVec, hmu]
  exact ⟨rfl, rfl, rfl, hψ⟩

/-- **Surjectivity on future-pointing timelike triads**: every pair `(ν₁, ν₂) ∈ delta2` whose
timelike tangent `μ = minkowski3Cross ν₁ ν₂` is future-pointing (`0 < μ 0`) is represented by a
unit hyperbolic spinor `ψ`. -/
theorem exists_unit_spinor_representing_timelike_triad {ν₁ ν₂ : Fin 3 → ℝ}
    (hδ : (ν₁, ν₂) ∈ delta2) (hpos : 0 < minkowski3Cross ν₁ ν₂ 0) (s : ℝ) :
    ∃ ψ : HypSpinor, spinorNormSq ψ = 1 ∧
      RepresentsTimelikeFrameAt (fun _ ↦ ν₁) (fun _ ↦ ν₂) (fun _ ↦ ψ) s := by
  have h1 : ν₁ ∈ deSitter2 := (mem_delta2_iff.mp hδ).1
  have h2 : ν₂ ∈ deSitter2 := (mem_delta2_iff.mp hδ).2.1
  have h12 : minkowski3Inner ν₁ ν₂ = 0 := (mem_delta2_iff.mp hδ).2.2
  have hm : minkowski3Cross ν₁ ν₂ ∈ hyperbolic2 := minkowski3Cross_mem_hyperbolic2_of_mem_delta2 hδ
  have h1m : minkowski3Inner ν₁ (minkowski3Cross ν₁ ν₂) = 0 := by
    rw [minkowski3Inner_comm]; exact minkowski3Inner_minkowski3Cross_left ν₁ ν₂
  obtain ⟨ψ, hnorm, hA, hB, hC⟩ := exists_unit_spinor_of_mem_delta1 h1 hm h1m hpos
  have hC' : spinorVecC ψ = ν₂ := by
    rw [hC, minkowski3Cross_minkowski3Cross_right, mem_deSitter2_iff.mp h1, one_smul,
      h12, zero_smul, sub_zero]
  refine ⟨ψ, hnorm, ?_⟩
  rw [representsTimelikeFrameAt_iff_spinorVec]
  exact ⟨hA, hB, hC', hnorm⟩

/-- Existence of a pointwise representing unit spinor at any future-pointing point `s ∈ I` along
a timelike framed curve. -/
theorem exists_spinor_representing_timelike_frame_at {I : Set ℝ} {γ ν₁ ν₂ : ℝ → Fin 3 → ℝ}
    {s : ℝ} (hγ : IsTimelikeFramedCurveOn I γ ν₁ ν₂) (hs : s ∈ I)
    (hpos : 0 < timelikeMu ν₁ ν₂ s 0) :
    ∃ ψ : HypSpinor, RepresentsTimelikeFrameAt ν₁ ν₂ (fun _ ↦ ψ) s := by
  have hδ : (ν₁ s, ν₂ s) ∈ delta2 := ⟨hγ.signedInner_nu1_self hs,
    hγ.signedInner_nu2_self hs, hγ.signedInner_nu1_nu2 hs⟩
  obtain ⟨ψ, -, hrep⟩ := exists_unit_spinor_representing_timelike_triad hδ hpos s
  refine ⟨ψ, ?_⟩
  rw [representsTimelikeFrameAt_iff_spinorVec] at hrep ⊢
  simpa only [timelikeMu_apply] using hrep

/-- Every unit-norm spinor curve `ψ` on `I` represents the induced timelike moving frame
`(spinorVecA ∘ ψ, spinorVecC ∘ ψ)` on `I`. -/
theorem representsTimelikeFrameOn_spinorVec {I : Set ℝ} {ψ : ℝ → HypSpinor}
    (hnorm : ∀ s ∈ I, spinorNormSq (ψ s) = 1) :
    RepresentsTimelikeFrameOn I (fun s ↦ spinorVecA (ψ s)) (fun s ↦ spinorVecC (ψ s)) ψ := by
  intro s hs
  have ht := (timelike_frame_of_unit_spinor (hnorm s hs) s).2.2.2.2.2.2
  rw [representsTimelikeFrameAt_iff_spinorVec] at ht ⊢
  simpa only [timelikeMu_apply] using ht

end TimelikeRepresentation

/-! ### 3. Single Spinor Differential Equation and Two-Way Equivalence -/

section TimelikeSpinorEquation

/-- Right-hand side of the repaired timelike single spinor differential equation
`(1/2) [j l₂ ψ - (l₁ + j l₃) ψ̂]`. -/
noncomputable def timelikeSpinorRHS
    (l₁ l₂ l₃ : ℝ → ℝ) (ψ : ℝ → HypSpinor) (s : ℝ) : HypSpinor :=
  (2⁻¹ : ℝ) • ((hypJ * algebraMap ℝ HypNum (l₂ s)) • ψ s -
    (algebraMap ℝ HypNum (l₁ s) + hypJ * algebraMap ℝ HypNum (l₃ s)) • spinorMate (ψ s))

/-- Definitional unfolding lemma for `timelikeSpinorRHS`. -/
lemma timelikeSpinorRHS_def (l₁ l₂ l₃ : ℝ → ℝ) (ψ : ℝ → HypSpinor) (s : ℝ) :
    timelikeSpinorRHS l₁ l₂ l₃ ψ s =
      (2⁻¹ : ℝ) • ((hypJ * algebraMap ℝ HypNum (l₂ s)) • ψ s -
        (algebraMap ℝ HypNum (l₁ s) + hypJ * algebraMap ℝ HypNum (l₃ s)) • spinorMate (ψ s)) :=
  rfl

/-- Pointwise evaluation lemma for `timelikeSpinorRHS`. -/
@[simp, grind =]
lemma timelikeSpinorRHS_apply (l₁ l₂ l₃ : ℝ → ℝ) (ψ : ℝ → HypSpinor) (s : ℝ) :
    timelikeSpinorRHS l₁ l₂ l₃ ψ s =
      (2⁻¹ : ℝ) • ((hypJ * algebraMap ℝ HypNum (l₂ s)) • ψ s -
        (algebraMap ℝ HypNum (l₁ s) + hypJ * algebraMap ℝ HypNum (l₃ s)) • spinorMate (ψ s)) :=
  rfl

/-- **Single spinor differential equation for timelike framed curves**:
under `RepresentsTimelikeFrameOn I ν₁ ν₂ ψ` and `HasTimelikeFrenetOn I ν₁ ν₂ l₁ l₂ l₃`, the
derivative of `ψ` at `s ∈ I` satisfies
`ψ' = (1/2) [j l₂ ψ - (l₁ + j l₃) ψ̂]`. -/
theorem timelike_spinor_deriv_eq {I : Set ℝ} (hI : UniqueDiffOn ℝ I)
    {γ ν₁ ν₂ : ℝ → Fin 3 → ℝ} {l₁ l₂ l₃ : ℝ → ℝ} {ψ : ℝ → HypSpinor} {ψ' : HypSpinor} {s : ℝ}
    (hγ : IsTimelikeFramedCurveOn I γ ν₁ ν₂) (hf : HasTimelikeFrenetOn I ν₁ ν₂ l₁ l₂ l₃)
    (hψ : RepresentsTimelikeFrameOn I ν₁ ν₂ ψ) (hs : s ∈ I)
    (hderiv : HasSpinorDerivAt ψ ψ' s) :
    ψ' = (2⁻¹ : ℝ) • ((hypJ * algebraMap ℝ HypNum (l₂ s)) • ψ s -
      (algebraMap ℝ HypNum (l₁ s) + hypJ * algebraMap ℝ HypNum (l₃ s)) • spinorMate (ψ s)) := by
  obtain ⟨hμ, h1, h2⟩ := hf s hs
  have h1_c := hasDerivAt_pi.mp h1
  have hμ_c := hasDerivAt_pi.mp hμ
  have hbilin_eq : (2 : ℝ) • spinorBilin minkowski3Pauli (ψ s) ψ' =
      ofRealVec3 (l₂ s • timelikeMu ν₁ ν₂ s + l₁ s • ν₂ s) +
        hypJ • ofRealVec3 (l₂ s • ν₁ s + l₃ s • ν₂ s) := by
    funext i
    have hL := hasSpinorDerivAt_spinorBilin_self isSymm_minkowski3Pauli hderiv i
    have hR : HasHypDerivAt (fun t ↦ ofRealVec3 (ν₁ t) i +
        hypJ * ofRealVec3 (timelikeMu ν₁ ν₂ t) i)
        (ofRealVec3 (l₂ s • timelikeMu ν₁ ν₂ s + l₁ s • ν₂ s) i +
          hypJ * ofRealVec3 (l₂ s • ν₁ s + l₃ s • ν₂ s) i) s := by
      have hr1 := HasHypDerivAt.ofReal (h1_c i)
      have hr2 := (HasHypDerivAt.const hypJ s).mul (HasHypDerivAt.ofReal (hμ_c i))
      refine (hr1.add hr2).congr_deriv ?_
      ext <;> simp [hypJ_def]
    have heq_on : ∀ t ∈ I, spinorBilin minkowski3Pauli (ψ t) (ψ t) i =
        ofRealVec3 (ν₁ t) i + hypJ * ofRealVec3 (timelikeMu ν₁ ν₂ t) i := fun t ht ↦ by
      have ht' := congrFun (hψ t ht).1 i
      simpa [Algebra.smul_def] using ht'.symm
    have hre_eq := (hI s hs).eq_deriv I hL.1.hasDerivWithinAt
      (hR.1.hasDerivWithinAt.congr (fun t ht ↦ congrArg QuadraticAlgebra.re (heq_on t ht))
        (congrArg QuadraticAlgebra.re (heq_on s hs)))
    have him_eq := (hI s hs).eq_deriv I hL.2.hasDerivWithinAt
      (hR.2.hasDerivWithinAt.congr (fun t ht ↦ congrArg QuadraticAlgebra.im (heq_on t ht))
        (congrArg QuadraticAlgebra.im (heq_on s hs)))
    exact QuadraticAlgebra.ext hre_eq him_eq
  have hunit : IsUnit (spinorHermInner (ψ s) (ψ s)) := by
    rw [isUnit_spinorHermInner_self_iff, (hψ s hs).spinorNormSq_eq_one]
    exact one_ne_zero
  obtain ⟨⟨ξ, χ⟩, hbasis, -⟩ := existsUnique_spinor_basis_expansion hunit ψ'
  dsimp only at hbasis
  have hbilin_exp : (2 : ℝ) • spinorBilin minkowski3Pauli (ψ s) ψ' =
      (2 * ξ) • (ofRealVec3 (ν₁ s) + hypJ • ofRealVec3 (timelikeMu ν₁ ν₂ s)) -
        (2 * χ) • ofRealVec3 (ν₂ s) := by
    rw [hbasis, spinorBilin_add_right, spinorBilin_smul_right, spinorBilin_smul_right,
      spinorBilin_comm isSymm_minkowski3Pauli (ψ s) (spinorMate (ψ s)), ← (hψ s hs).1,
      show spinorBilin minkowski3Pauli (spinorMate (ψ s)) (ψ s) = -ofRealVec3 (ν₂ s) by
        rw [(hψ s hs).2.1, neg_neg]]
    funext i; dsimp; ext <;> simp [hypJ_def, re_two_hyp, im_two_hyp] <;> ring
  have hcomb : (2 * ξ - hypJ * algebraMap ℝ HypNum (l₂ s)) •
        (ofRealVec3 (ν₁ s) + hypJ • ofRealVec3 (timelikeMu ν₁ ν₂ s)) +
      (-(2 * χ) - (algebraMap ℝ HypNum (l₁ s) + hypJ * algebraMap ℝ HypNum (l₃ s))) •
        ofRealVec3 (ν₂ s) = 0 := by
    have hdiff : (2 * ξ) • (ofRealVec3 (ν₁ s) + hypJ • ofRealVec3 (timelikeMu ν₁ ν₂ s)) -
          (2 * χ) • ofRealVec3 (ν₂ s) -
        (ofRealVec3 (l₂ s • timelikeMu ν₁ ν₂ s + l₁ s • ν₂ s) +
          hypJ • ofRealVec3 (l₂ s • ν₁ s + l₃ s • ν₂ s)) = 0 := by
      rw [← hbilin_exp, hbilin_eq, sub_self]
    rw [← hdiff]
    funext i; dsimp; ext <;> simp [hypJ_def, re_two_hyp, im_two_hyp] <;> ring
  have hmm : signedInner (singleTimelikeSign 0) (timelikeMu ν₁ ν₂ s) (timelikeMu ν₁ ν₂ s) = -1 :=
    hγ.signedInner_mu_self hs
  have hm1 : signedInner (singleTimelikeSign 0) (timelikeMu ν₁ ν₂ s) (ν₁ s) = 0 :=
    signedInner_timelikeMu_nu1 ν₁ ν₂ s
  have hm2 : signedInner (singleTimelikeSign 0) (timelikeMu ν₁ ν₂ s) (ν₂ s) = 0 :=
    signedInner_timelikeMu_nu2 ν₁ ν₂ s
  obtain ⟨hξ, hχ⟩ := timelike_hyp_frame_coeff_eq_zero (hγ.signedInner_nu1_self hs)
    (hγ.signedInner_nu2_self hs) hmm (hγ.signedInner_nu1_nu2 hs) hm1 hm2 hcomb
  have hξ_eq : ξ = (2⁻¹ : ℝ) • (hypJ * algebraMap ℝ HypNum (l₂ s)) := by
    rw [Algebra.smul_def]
    exact hyp_two_cancel (by
      have h2 := congrArg (fun x ↦ x + hypJ * algebraMap ℝ HypNum (l₂ s)) hξ
      simp only [sub_add_cancel, zero_add] at h2
      rw [h2]; rw [show (2 : HypNum) = algebraMap ℝ HypNum 2 from rfl, ← mul_assoc, ← map_mul]
      norm_num)
  have hχ_eq : χ = -(2⁻¹ : ℝ) • (algebraMap ℝ HypNum (l₁ s) +
      hypJ * algebraMap ℝ HypNum (l₃ s)) := by
    rw [neg_smul, Algebra.smul_def]
    exact hyp_two_cancel (by
      have h2 := congrArg (fun x ↦ -x) hχ
      simp only [neg_sub, neg_zero] at h2
      rw [sub_neg_eq_add] at h2
      have h3 := eq_neg_of_add_eq_zero_left h2
      rw [h3]
      ext <;> simp [re_two_hyp, im_two_hyp])
  rw [hbasis, hξ_eq, hχ_eq]
  ext k <;> simp [hypJ_def] <;> ring

/-- **Converse of the timelike spinor equation**: if `ψ` has `spinorNormSq (ψ s) = 1` on `I` and
satisfies `HasSpinorDerivAt ψ (timelikeSpinorRHS l₁ l₂ l₃ ψ s) s` at every `s ∈ I`, then
`(spinorVecA ∘ ψ, spinorVecC ∘ ψ)` satisfies all three Frenet-type equations
`HasTimelikeFrenetOn I (spinorVecA ∘ ψ) (spinorVecC ∘ ψ) l₁ l₂ l₃`. -/
theorem hasTimelikeFrenetOn_of_timelike_spinor_deriv {I : Set ℝ}
    {l₁ l₂ l₃ : ℝ → ℝ} {ψ : ℝ → HypSpinor}
    (hnorm : ∀ s ∈ I, spinorNormSq (ψ s) = 1)
    (hode : ∀ s ∈ I, HasSpinorDerivAt ψ (timelikeSpinorRHS l₁ l₂ l₃ ψ s) s) :
    HasTimelikeFrenetOn I (fun s ↦ spinorVecA (ψ s)) (fun s ↦ spinorVecC (ψ s)) l₁ l₂ l₃ := by
  intro s hs
  have hrep : ∀ t, ofRealVec3 (spinorVecA (ψ t)) + hypJ • ofRealVec3 (spinorVecB (ψ t)) =
        spinorBilin minkowski3Pauli (ψ t) (ψ t) ∧
      ofRealVec3 (spinorVecC (ψ t)) = -spinorBilin minkowski3Pauli (spinorMate (ψ t)) (ψ t) :=
    fun t ↦ ⟨ofRealVec3_spinorVecA_add_hypJ_smul_spinorVecB (ψ t), ofRealVec3_spinorVecC (ψ t)⟩
  obtain ⟨hA, -, hC⟩ := hasDerivAt_spinorTriad_of_hasSpinorDerivAt
    isSymm_minkowski3Pauli star_spinorBilin_minkowski3Pauli Filter.univ_mem
    (fun t _ ↦ hrep t) (hode s hs)
  have ht := timelike_frame_of_unit_spinor (hnorm s hs) s
  have hmu_eq : timelikeMu (fun t ↦ spinorVecA (ψ t)) (fun t ↦ spinorVecC (ψ t)) s =
      spinorVecB (ψ s) := by
    rw [timelikeMu_apply]; exact ht.2.2.2.1
  have hcross_d := hasDerivAt_minkowski3Cross hA hC
  have hba : minkowski3Cross (spinorVecB (ψ s)) (spinorVecC (ψ s)) = spinorVecA (ψ s) := by
    rw [← ht.2.2.2.1, minkowski3Cross_minkowski3Cross_left, minkowski3Inner_spinorVecC_self,
      minkowski3Inner_spinorVecA_spinorVecC, hnorm s hs, one_pow, one_smul, zero_smul, sub_zero]
  have hab : minkowski3Cross (spinorVecA (ψ s)) (spinorVecB (ψ s)) = spinorVecC (ψ s) := by
    rw [minkowski3Cross_spinorVecA_spinorVecB, hnorm s hs, one_smul]
  have hmu_d : HasDerivAt (timelikeMu (fun t ↦ spinorVecA (ψ t)) (fun t ↦ spinorVecC (ψ t)))
      (l₂ s • spinorVecA (ψ s) + l₃ s • spinorVecC (ψ s)) s := by
    refine hcross_d.congr_deriv ?_
    rw [minkowski3Cross_add_left, minkowski3Cross_smul_left, minkowski3Cross_smul_left,
      minkowski3Cross_self, smul_zero, add_zero, hba,
      minkowski3Cross_sub_right, minkowski3Cross_smul_right, minkowski3Cross_smul_right,
      minkowski3Cross_self, smul_zero, sub_zero, hab]
  refine ⟨hmu_d, ?_, ?_⟩
  · rw [hmu_eq]; exact hA
  · rw [hmu_eq]; exact hC

/-- Under the hypotheses of `hasTimelikeFrenetOn_of_timelike_spinor_deriv`, the induced frame legs
`(spinorVecA ∘ ψ, spinorVecC ∘ ψ)` are differentiable on `I` and lie in `delta2`. -/
theorem spinorVec_mem_delta2_and_diff_of_timelike_spinor_deriv {I : Set ℝ}
    {l₁ l₂ l₃ : ℝ → ℝ} {ψ : ℝ → HypSpinor}
    (hnorm : ∀ s ∈ I, spinorNormSq (ψ s) = 1)
    (hode : ∀ s ∈ I, HasSpinorDerivAt ψ (timelikeSpinorRHS l₁ l₂ l₃ ψ s) s) :
    ∀ s ∈ I, DifferentiableAt ℝ (fun t ↦ spinorVecA (ψ t)) s ∧
      DifferentiableAt ℝ (fun t ↦ spinorVecC (ψ t)) s ∧
      (spinorVecA (ψ s), spinorVecC (ψ s)) ∈ delta2 := by
  have hf := hasTimelikeFrenetOn_of_timelike_spinor_deriv hnorm hode
  intro s hs
  exact ⟨(hf s hs).2.1.differentiableAt, (hf s hs).2.2.differentiableAt,
    (timelike_frame_of_unit_spinor (hnorm s hs) s).2.2.1⟩

end TimelikeSpinorEquation

/-! ### 4. Timelike Vector Spinor Formulas and Explicit Component Expansions -/

section VectorRepresentations

/-- **Vector spinor representations** for a timelike framed curve under
`RepresentsTimelikeFrameAt ν₁ ν₂ ψ s`: expresses `ν₁(s)`, `μ(s)`, and `ν₂(s)` symmetrically via
`ψᵗ σ ψ`, `ψ̂ᵗ σ ψ̂`, and `ψ̂ᵗ σ ψ`. -/
theorem timelike_frame_spinor_reps {ν₁ ν₂ : ℝ → Fin 3 → ℝ} {ψ : ℝ → HypSpinor} {s : ℝ}
    (h : RepresentsTimelikeFrameAt ν₁ ν₂ ψ s) :
    ofRealVec3 (ν₁ s) = (2⁻¹ : ℝ) • (spinorBilin minkowski3Pauli (ψ s) (ψ s) -
        spinorBilin minkowski3Pauli (spinorMate (ψ s)) (spinorMate (ψ s))) ∧
      ofRealVec3 (timelikeMu ν₁ ν₂ s) = (2⁻¹ : ℝ) • (hypJ •
        (spinorBilin minkowski3Pauli (ψ s) (ψ s) +
          spinorBilin minkowski3Pauli (spinorMate (ψ s)) (spinorMate (ψ s)))) ∧
      ofRealVec3 (ν₂ s) = -spinorBilin minkowski3Pauli (spinorMate (ψ s)) (ψ s) := by
  refine ⟨?_, ?_, h.2.1⟩
  · rw [← h.spinorVecA_eq, ofRealVec3_spinorVecA_eq]
  · rw [← h.spinorVecB_eq, ofRealVec3_spinorVecB_eq]

/-- **Explicit hyperbolic component formulas** for `(ν₁(s), μ(s), ν₂(s))` under
`RepresentsTimelikeFrameAt ν₁ ν₂ ψ s`. -/
theorem timelike_frame_components_of_spinor {ν₁ ν₂ : ℝ → Fin 3 → ℝ} {ψ : ℝ → HypSpinor} {s : ℝ}
    (h : RepresentsTimelikeFrameAt ν₁ ν₂ ψ s) :
    let ψ₀ := ψ s 0
    let ψ₁ := ψ s 1
    ofRealVec3 (ν₁ s) = (2⁻¹ : ℝ) • ![
        hypJ * (ψ₀ ^ 2 + ψ₁ ^ 2 - star ψ₀ ^ 2 - star ψ₁ ^ 2),
        ψ₀ ^ 2 - ψ₁ ^ 2 + star ψ₀ ^ 2 - star ψ₁ ^ 2,
        2 * (ψ₀ * ψ₁ + star ψ₀ * star ψ₁)] ∧
      ofRealVec3 (timelikeMu ν₁ ν₂ s) = (2⁻¹ : ℝ) • (hypJ • ![
        hypJ * (ψ₀ ^ 2 + ψ₁ ^ 2 + star ψ₀ ^ 2 + star ψ₁ ^ 2),
        ψ₀ ^ 2 - ψ₁ ^ 2 - star ψ₀ ^ 2 + star ψ₁ ^ 2,
        2 * (ψ₀ * ψ₁ - star ψ₀ * star ψ₁)]) ∧
      ofRealVec3 (ν₂ s) = ![
        hypJ * (ψ₀ * star ψ₁ - star ψ₀ * ψ₁),
        ψ₀ * star ψ₁ + star ψ₀ * ψ₁,
        algebraMap ℝ HypNum (QuadraticAlgebra.norm ψ₁ - QuadraticAlgebra.norm ψ₀)] := by
  obtain ⟨hν₁, hμ, hν₂⟩ := timelike_frame_spinor_reps h
  refine ⟨?_, ?_, ?_⟩
  · rw [hν₁, spinorBilin_minkowski3Pauli_self, spinorBilin_minkowski3Pauli_self]
    congr 1; funext i; fin_cases i <;> simp [spinorMate_zero, spinorMate_one] <;> ring
  · rw [hμ, spinorBilin_minkowski3Pauli_self, spinorBilin_minkowski3Pauli_self]
    congr 1; congr 1; funext i; fin_cases i <;> simp [spinorMate_zero, spinorMate_one] <;> ring
  · rw [hν₂, neg_spinorBilin_minkowski3Pauli_spinorMate_self]

/-- Explicit real coordinate formulas for `(ν₁(s), μ(s), ν₂(s))` in `ℝ₁³` under
`RepresentsTimelikeFrameAt ν₁ ν₂ ψ s`. -/
theorem timelike_frame_real_components_of_spinor {ν₁ ν₂ : ℝ → Fin 3 → ℝ} {ψ : ℝ → HypSpinor}
    {s : ℝ} (h : RepresentsTimelikeFrameAt ν₁ ν₂ ψ s) :
    let ψ₀ := ψ s 0
    let ψ₁ := ψ s 1
    ν₁ s = ![2 * (ψ₀.re * ψ₀.im + ψ₁.re * ψ₁.im),
        ψ₀.re ^ 2 + ψ₀.im ^ 2 - ψ₁.re ^ 2 - ψ₁.im ^ 2,
        2 * (ψ₀.re * ψ₁.re + ψ₀.im * ψ₁.im)] ∧
      timelikeMu ν₁ ν₂ s = ![ψ₀.re ^ 2 + ψ₀.im ^ 2 + ψ₁.re ^ 2 + ψ₁.im ^ 2,
        2 * (ψ₀.re * ψ₀.im - ψ₁.re * ψ₁.im),
        2 * (ψ₀.re * ψ₁.im + ψ₀.im * ψ₁.re)] ∧
      ν₂ s = ![2 * (ψ₀.im * ψ₁.re - ψ₀.re * ψ₁.im),
        2 * (ψ₀.re * ψ₁.re - ψ₀.im * ψ₁.im),
        (ψ₁.re ^ 2 - ψ₁.im ^ 2) - (ψ₀.re ^ 2 - ψ₀.im ^ 2)] :=
  ⟨h.spinorVecA_eq.symm.trans (spinorVecA_eq (ψ s)),
    h.spinorVecB_eq.symm.trans (spinorVecB_eq (ψ s)),
    h.spinorVecC_eq.symm.trans (spinorVecC_eq (ψ s))⟩

/-- Pure algebraic vector expansion for `printedPauli` whenever `μ + j ν₁ = ψᵗ σ ψ` and
`ν₂ = -ψ̂ᵗ σ ψ`. -/
theorem printed_timelike_frame_spinor_reps {μ ν₁ ν₂ : ℝ → Fin 3 → ℝ} {ψ : ℝ → HypSpinor}
    {s : ℝ}
    (h1 : ofRealVec3 (μ s) + hypJ • ofRealVec3 (ν₁ s) = spinorBilin printedPauli (ψ s) (ψ s))
    (h2 : ofRealVec3 (ν₂ s) = -spinorBilin printedPauli (spinorMate (ψ s)) (ψ s)) :
    ofRealVec3 (μ s) = (2⁻¹ : ℝ) • (spinorBilin printedPauli (ψ s) (ψ s) -
        spinorBilin printedPauli (spinorMate (ψ s)) (spinorMate (ψ s))) ∧
      ofRealVec3 (ν₁ s) = (2⁻¹ : ℝ) • (hypJ •
        (spinorBilin printedPauli (ψ s) (ψ s) +
          spinorBilin printedPauli (spinorMate (ψ s)) (spinorMate (ψ s)))) ∧
      ofRealVec3 (ν₂ s) = -spinorBilin printedPauli (spinorMate (ψ s)) (ψ s) := by
  have hm := spinorBilin_spinorMate_self_eq star_spinorBilin_printedPauli h1
  refine ⟨?_, ?_, h2⟩
  · rw [← h1, hm]; funext i; dsimp; ext <;> simp [hypJ_def]; ring
  · rw [← h1, hm]; funext i; dsimp; ext <;> simp [hypJ_def]; ring

/-- Pure algebraic coordinate expansion for `printedPauli` whenever `μ + j ν₁ = ψᵗ σ ψ` and
`ν₂ = -ψ̂ᵗ σ ψ`. -/
theorem printed_timelike_frame_components_of_spinor {μ ν₁ ν₂ : ℝ → Fin 3 → ℝ}
    {ψ : ℝ → HypSpinor} {s : ℝ}
    (h1 : ofRealVec3 (μ s) + hypJ • ofRealVec3 (ν₁ s) = spinorBilin printedPauli (ψ s) (ψ s))
    (h2 : ofRealVec3 (ν₂ s) = -spinorBilin printedPauli (spinorMate (ψ s)) (ψ s)) :
    let ψ₀ := ψ s 0
    let ψ₁ := ψ s 1
    ofRealVec3 (μ s) = (2⁻¹ : ℝ) • ![
        ψ₀ ^ 2 - ψ₁ ^ 2 + star ψ₀ ^ 2 - star ψ₁ ^ 2,
        hypJ * (ψ₀ ^ 2 + ψ₁ ^ 2 - star ψ₀ ^ 2 - star ψ₁ ^ 2),
        -(2 * (ψ₀ * ψ₁ + star ψ₀ * star ψ₁))] ∧
      ofRealVec3 (ν₁ s) = (2⁻¹ : ℝ) • (hypJ • ![
        ψ₀ ^ 2 - ψ₁ ^ 2 - star ψ₀ ^ 2 + star ψ₁ ^ 2,
        hypJ * (ψ₀ ^ 2 + ψ₁ ^ 2 + star ψ₀ ^ 2 + star ψ₁ ^ 2),
        2 * (star ψ₀ * star ψ₁ - ψ₀ * ψ₁)]) ∧
      ofRealVec3 (ν₂ s) = ![
        ψ₀ * star ψ₁ + star ψ₀ * ψ₁,
        hypJ * (ψ₀ * star ψ₁ - star ψ₀ * ψ₁),
        algebraMap ℝ HypNum (QuadraticAlgebra.norm ψ₀ - QuadraticAlgebra.norm ψ₁)] := by
  obtain ⟨hμ, hν₁, hν₂⟩ := printed_timelike_frame_spinor_reps h1 h2
  refine ⟨?_, ?_, ?_⟩
  · rw [hμ, spinorBilin_printedPauli_self, spinorBilin_printedPauli_self]
    congr 1; funext i; fin_cases i <;> simp [spinorMate_zero, spinorMate_one] <;> ring
  · rw [hν₁, spinorBilin_printedPauli_self, spinorBilin_printedPauli_self]
    congr 1; congr 1; funext i; fin_cases i <;> simp [spinorMate_zero, spinorMate_one] <;> ring
  · rw [hν₂, neg_spinorBilin_printedPauli_spinorMate_self]

end VectorRepresentations

/-! ### 5. Elliptic Adapted Spinor Relations and Adapted Spinor Equations -/

section TimelikeAdaptedSpinor

private lemma spinor_elliptic_rot_triad {ν₁ ν₂ : ℝ → Fin 3 → ℝ} {Θ : ℝ → ℝ}
    {η : ℝ → HypSpinor} {s : ℝ}
    (hη : RepresentsTimelikeFrameAt (timelikeAdaptedNu1 ν₁ ν₂ Θ)
      (timelikeAdaptedNu2 ν₁ ν₂ Θ) η s) :
    let φ := Real.cos (Θ s / 2) • η s - Real.sin (Θ s / 2) • spinorMate (η s)
    spinorVecA φ = ν₁ s ∧ spinorVecB φ = timelikeMu ν₁ ν₂ s ∧
      spinorVecC φ = ν₂ s ∧ spinorNormSq φ = 1 := by
  intro φ
  set c := Real.cos (Θ s / 2)
  set t := Real.sin (Θ s / 2)
  have hcos : c ^ 2 - t ^ 2 = Real.cos (Θ s) := by
    have h := Real.cos_add (Θ s / 2) (Θ s / 2)
    rw [add_halves, ← sq, ← sq] at h
    exact h.symm
  have hsin : 2 * c * t = Real.sin (Θ s) := by
    have h := Real.sin_add (Θ s / 2) (Θ s / 2)
    rw [add_halves] at h
    linarith [h]
  have hcs : c ^ 2 + t ^ 2 = 1 := Real.cos_sq_add_sin_sq (Θ s / 2)
  have hnorm : spinorNormSq φ = 1 := by
    have hη_norm : spinorNormSq (η s) = 1 := hη.spinorNormSq_eq_one
    have hφ : φ = c • η s + (-t) • spinorMate (η s) := by dsimp [φ]; module
    have hherm : spinorHermInner φ φ = 1 := by
      rw [hφ]
      simp only [spinorHermInner_add_left, spinorHermInner_add_right,
        spinorHermInner_smul_real_left, spinorHermInner_smul_real_right,
        spinorHermInner_self_spinorMate, spinorHermInner_spinorMate_self,
        spinorHermInner_spinorMate_spinorMate]
      rw [spinorHermInner_self, hη_norm]
      ext
      · simp [re_one_hyp]; linear_combination hcs
      · simp [im_one_hyp]
    rw [spinorHermInner_self, ← map_one (algebraMap ℝ HypNum)] at hherm
    exact QuadraticAlgebra.algebraMap_inj.mp hherm
  have hη_bilin : spinorBilin minkowski3Pauli (η s) (η s) =
      ofRealVec3 (timelikeAdaptedNu1 ν₁ ν₂ Θ s) +
        hypJ • ofRealVec3 (timelikeMu ν₁ ν₂ s) := by
    rw [← hη.1, timelikeMu_timelikeAdapted]
  have hη_mate : spinorBilin minkowski3Pauli (spinorMate (η s)) (spinorMate (η s)) =
      -ofRealVec3 (timelikeAdaptedNu1 ν₁ ν₂ Θ s) +
        hypJ • ofRealVec3 (timelikeMu ν₁ ν₂ s) :=
    spinorBilin_spinorMate_self_eq star_spinorBilin_minkowski3Pauli hη_bilin.symm
  have hη_cross : spinorBilin minkowski3Pauli (η s) (spinorMate (η s)) =
      -ofRealVec3 (timelikeAdaptedNu2 ν₁ ν₂ Θ s) := by
    rw [spinorBilin_comm isSymm_minkowski3Pauli, ← neg_neg (spinorBilin _ _ _), ← hη.2.1]
  have hbilin_φ : spinorBilin minkowski3Pauli φ φ =
      ofRealVec3 (ν₁ s) + hypJ • ofRealVec3 (timelikeMu ν₁ ν₂ s) := by
    rw [show φ = c • η s + (-t) • spinorMate (η s) by dsimp [φ]; module]
    simp only [spinorBilin_add_left, spinorBilin_add_right, spinorBilin_smul_real_left,
      spinorBilin_smul_real_right,
      spinorBilin_comm isSymm_minkowski3Pauli (spinorMate (η s)) (η s),
      hη_bilin, hη_mate, hη_cross, ← timelikeAdapted_nu1_inv ν₁ ν₂ Θ s]
    funext i; dsimp; ext
    · simp only [map_sub, map_mul, Fin.isValue, map_neg, mul_neg, smul_add, smul_neg,
        map_add, neg_add_rev, neg_smul, neg_neg, neg_sub, QuadraticAlgebra.re_add,
        QuadraticAlgebra.re_smul, QuadraticAlgebra.re_sub, QuadraticAlgebra.re_mul,
        QuadraticAlgebra.algebraMap_re, QuadraticAlgebra.algebraMap_im, mul_zero, add_zero,
        smul_eq_mul, QuadraticAlgebra.re_neg, re_hypJ, zero_mul, im_hypJ, mul_one, neg_zero]
      rw [← hcos, ← hsin]; ring
    · simp [hypJ_def]
      linear_combination -(signedCross3 (singleTimelikeSign 0) (ν₁ s) (ν₂ s) i) * hcs
  have hmate_φ : spinorMate φ = t • η s + c • spinorMate (η s) := by
    rw [show φ = c • η s - t • spinorMate (η s) by rfl, spinorMate_sub,
      spinorMate_smul_real, spinorMate_smul_real, spinorMate_spinorMate, smul_neg, sub_neg_eq_add]
    module
  have hmate_bilin_φ : -spinorBilin minkowski3Pauli (spinorMate φ) φ = ofRealVec3 (ν₂ s) := by
    rw [hmate_φ, show φ = c • η s + (-t) • spinorMate (η s) by dsimp [φ]; module]
    simp only [spinorBilin_add_left, spinorBilin_add_right, spinorBilin_smul_real_left,
      spinorBilin_smul_real_right,
      spinorBilin_comm isSymm_minkowski3Pauli (spinorMate (η s)) (η s),
      hη_bilin, hη_mate, hη_cross, ← timelikeAdapted_nu2_inv ν₁ ν₂ Θ s]
    funext i; dsimp; ext
    · simp only [map_sub, map_mul, Fin.isValue, map_neg, mul_neg, smul_add, smul_neg,
        map_add, neg_add_rev, neg_sub, neg_smul, neg_neg, QuadraticAlgebra.re_add,
        QuadraticAlgebra.re_neg, QuadraticAlgebra.re_smul, QuadraticAlgebra.re_mul, re_hypJ,
        QuadraticAlgebra.algebraMap_re, zero_mul, im_hypJ, mul_one,
        QuadraticAlgebra.algebraMap_im, mul_zero, add_zero, smul_eq_mul, neg_zero,
        QuadraticAlgebra.re_sub, zero_add, neg_mul]
      rw [← hcos, ← hsin]; ring
    · simp [hypJ_def]; ring
  refine ⟨?_, ?_, ?_, hnorm⟩
  · have hre := congrArg reVec3 hbilin_φ
    simpa [reVec3_add, reVec3_ofRealVec3, reVec3_hypJ_smul_ofRealVec3, spinorVecA_def] using hre
  · have him := congrArg imVec3 hbilin_φ
    simpa [imVec3_add, imVec3_ofRealVec3, imVec3_hypJ_smul_ofRealVec3, spinorVecB_def] using him
  · have hre := congrArg reVec3 hmate_bilin_φ
    simpa [reVec3_ofRealVec3, spinorVecC_def] using hre

/-- **Elliptic adapted-frame spinor relation**: if `ψ` represents `(ν₁, μ, ν₂)` and `η`
represents the elliptically rotated adapted frame `(ν̆₁, μ, ν̆₂)` with angle `Θ`, then
`ψ(s) = ± (cos(Θ(s)/2) η(s) - sin(Θ(s)/2) η̂(s))`. -/
theorem timelike_adapted_spinor_relation {ν₁ ν₂ : ℝ → Fin 3 → ℝ} {Θ : ℝ → ℝ}
    {ψ η : ℝ → HypSpinor} {s : ℝ}
    (hψ : RepresentsTimelikeFrameAt ν₁ ν₂ ψ s)
    (hη : RepresentsTimelikeFrameAt (timelikeAdaptedNu1 ν₁ ν₂ Θ)
      (timelikeAdaptedNu2 ν₁ ν₂ Θ) η s) :
    ψ s = Real.cos (Θ s / 2) • η s - Real.sin (Θ s / 2) • spinorMate (η s) ∨
      ψ s = -(Real.cos (Θ s / 2) • η s - Real.sin (Θ s / 2) • spinorMate (η s)) := by
  let φ := Real.cos (Θ s / 2) • η s - Real.sin (Θ s / 2) • spinorMate (η s)
  obtain ⟨hA, hB, hC, -⟩ := spinor_elliptic_rot_triad hη
  rw [spinor_eq_or_eq_neg_iff_same_triad (ψ s) φ]
  exact ⟨hψ.spinorVecA_eq.trans hA.symm, hψ.spinorVecB_eq.trans hB.symm,
    hψ.spinorVecC_eq.trans hC.symm⟩

/-- Conversely, if `η` represents the adapted frame `(ν̆₁, μ, ν̆₂)` and `ψ(s)` agrees with
`cos(Θ(s)/2) η(s) - sin(Θ(s)/2) η̂(s)` up to sign, then `ψ` represents `(ν₁, μ, ν₂)` at `s`. -/
theorem representsTimelikeFrameAt_of_timelike_adapted_spinor {ν₁ ν₂ : ℝ → Fin 3 → ℝ}
    {Θ : ℝ → ℝ} {ψ η : ℝ → HypSpinor} {s : ℝ}
    (hη : RepresentsTimelikeFrameAt (timelikeAdaptedNu1 ν₁ ν₂ Θ)
      (timelikeAdaptedNu2 ν₁ ν₂ Θ) η s)
    (hrel : ψ s = Real.cos (Θ s / 2) • η s - Real.sin (Θ s / 2) • spinorMate (η s) ∨
      ψ s = -(Real.cos (Θ s / 2) • η s - Real.sin (Θ s / 2) • spinorMate (η s))) :
    RepresentsTimelikeFrameAt ν₁ ν₂ ψ s := by
  let φ := Real.cos (Θ s / 2) • η s - Real.sin (Θ s / 2) • spinorMate (η s)
  obtain ⟨hA, hB, hC, hnorm⟩ := spinor_elliptic_rot_triad hη
  have hφ : RepresentsTimelikeFrameAt ν₁ ν₂ (fun _ ↦ φ) s := by
    rw [representsTimelikeFrameAt_iff_spinorVec]; exact ⟨hA, hB, hC, hnorm⟩
  rcases hrel with hpos | hneg
  · rw [representsTimelikeFrameAt_iff, hpos]; exact hφ
  · have hφn := hφ.neg; rw [representsTimelikeFrameAt_iff] at hφn ⊢; rw [hneg]; exact hφn

/-- **Bishop-type adapted spinor equation**: when `Θ'(r) = l₁(r)` on `I`, the spinor `η`
representing the Bishop-type timelike adapted frame satisfies
`η' = (1/2) j (l̆₂ η - l̆₃ η̂)`. -/
theorem timelike_bishop_spinor_deriv_eq {I : Set ℝ} (hI : UniqueDiffOn ℝ I)
    {γ ν₁ ν₂ : ℝ → Fin 3 → ℝ} {l₁ l₂ l₃ Θ : ℝ → ℝ} {η : ℝ → HypSpinor} {η' : HypSpinor}
    {s : ℝ} (hγ : IsTimelikeFramedCurveOn I γ ν₁ ν₂)
    (hf : HasTimelikeFrenetOn I ν₁ ν₂ l₁ l₂ l₃)
    (hΘ : ∀ r ∈ I, HasDerivAt Θ (l₁ r) r)
    (hη : RepresentsTimelikeFrameOn I (timelikeAdaptedNu1 ν₁ ν₂ Θ)
      (timelikeAdaptedNu2 ν₁ ν₂ Θ) η)
    (hs : s ∈ I) (hderiv : HasSpinorDerivAt η η' s) :
    η' = (2⁻¹ : ℝ) • (hypJ • (algebraMap ℝ HypNum (timelikeBishopL2 l₂ l₃ Θ s) • η s -
      algebraMap ℝ HypNum (timelikeBishopL3 l₂ l₃ Θ s) • spinorMate (η s))) := by
  have hγa := isTimelikeFramedCurveOn_timelikeAdapted hγ (fun r hr ↦ (hΘ r hr).differentiableAt)
  have hfa := hasTimelikeFrenetOn_timelikeBishop hf hΘ
  have heq := timelike_spinor_deriv_eq hI hγa hfa hη hs hderiv
  rw [heq]
  simp only [Pi.zero_apply, map_zero, zero_add]
  congr 1
  ext k <;> simp [hypJ_def]

/-- **Frenet--Serret-type adapted spinor equation**: when `(ν₁, ν₂)` satisfies the Frenet--Serret
adapted equations with curvatures `(q, p, 0)`, the spinor `η` satisfies
`η' = (1/2) (j p η - q η̂)`. -/
theorem timelike_adapted_frenet_spinor_deriv_eq {I : Set ℝ} (hI : UniqueDiffOn ℝ I)
    {γ ν₁ ν₂ : ℝ → Fin 3 → ℝ} {p q : ℝ → ℝ} {η : ℝ → HypSpinor} {η' : HypSpinor}
    {s : ℝ} (hγ : IsTimelikeFramedCurveOn I γ ν₁ ν₂)
    (hf : HasTimelikeFrenetOn I ν₁ ν₂ q p 0)
    (hη : RepresentsTimelikeFrameOn I ν₁ ν₂ η)
    (hs : s ∈ I) (hderiv : HasSpinorDerivAt η η' s) :
    η' = (2⁻¹ : ℝ) • ((hypJ * algebraMap ℝ HypNum (p s)) • η s -
      algebraMap ℝ HypNum (q s) • spinorMate (η s)) := by
  have heq := timelike_spinor_deriv_eq hI hγ hf hη hs hderiv
  simpa only [Pi.zero_apply, map_zero, mul_zero, add_zero] using heq

/-- **Bishop-curvature form of the general timelike spinor equation**: when `Θ'(s) = l₁(s)`,
expresses `ψ'` in terms of the Bishop-type adapted curvatures `(l̆₂, l̆₃)` and `Θ'`. -/
theorem timelike_spinor_deriv_bishop_curvatures {I : Set ℝ} (hI : UniqueDiffOn ℝ I)
    {γ ν₁ ν₂ : ℝ → Fin 3 → ℝ} {l₁ l₂ l₃ Θ : ℝ → ℝ} {ψ : ℝ → HypSpinor} {ψ' : HypSpinor}
    {s : ℝ} (hγ : IsTimelikeFramedCurveOn I γ ν₁ ν₂)
    (hf : HasTimelikeFrenetOn I ν₁ ν₂ l₁ l₂ l₃) (hΘ : HasDerivAt Θ (l₁ s) s)
    (hψ : RepresentsTimelikeFrameOn I ν₁ ν₂ ψ) (hs : s ∈ I)
    (hderiv : HasSpinorDerivAt ψ ψ' s) :
    ψ' = (2⁻¹ : ℝ) • ((hypJ * algebraMap ℝ HypNum
        (Real.cos (Θ s) * timelikeBishopL2 l₂ l₃ Θ s +
          Real.sin (Θ s) * timelikeBishopL3 l₂ l₃ Θ s)) • ψ s -
      (algebraMap ℝ HypNum (deriv Θ s) + hypJ * algebraMap ℝ HypNum
        (-Real.sin (Θ s) * timelikeBishopL2 l₂ l₃ Θ s +
          Real.cos (Θ s) * timelikeBishopL3 l₂ l₃ Θ s)) • spinorMate (ψ s)) := by
  rw [timelike_spinor_deriv_eq hI hγ hf hψ hs hderiv,
    timelikeBishopL2_inv l₂ l₃ Θ s, timelikeBishopL3_inv l₂ l₃ Θ s, hΘ.deriv]

/-- **Frenet--Serret-curvature form of the general timelike spinor equation**: expresses `ψ'`
in terms of `(p, q, Θ)` when `l₂ = p cos Θ`, `l₃ = -p sin Θ`, and `q = -Θ' + l₁`. -/
theorem timelike_spinor_deriv_frenet_curvatures {I : Set ℝ} (hI : UniqueDiffOn ℝ I)
    {γ ν₁ ν₂ : ℝ → Fin 3 → ℝ} {l₁ l₂ l₃ Θ p q : ℝ → ℝ} {ψ : ℝ → HypSpinor}
    {ψ' : HypSpinor} {s : ℝ} (hγ : IsTimelikeFramedCurveOn I γ ν₁ ν₂)
    (hf : HasTimelikeFrenetOn I ν₁ ν₂ l₁ l₂ l₃)
    (hl2 : l₂ s = p s * Real.cos (Θ s)) (hl3 : l₃ s = -(p s * Real.sin (Θ s)))
    (hq : q s = -deriv Θ s + l₁ s) (hψ : RepresentsTimelikeFrameOn I ν₁ ν₂ ψ)
    (hs : s ∈ I) (hderiv : HasSpinorDerivAt ψ ψ' s) :
    ψ' = (2⁻¹ : ℝ) • ((hypJ * algebraMap ℝ HypNum (p s * Real.cos (Θ s))) • ψ s -
      (algebraMap ℝ HypNum (q s + deriv Θ s) -
        hypJ * algebraMap ℝ HypNum (p s * Real.sin (Θ s))) • spinorMate (ψ s)) := by
  have hl1 : l₁ s = q s + deriv Θ s := by linarith
  rw [timelike_spinor_deriv_eq hI hγ hf hψ hs hderiv, hl1, hl2, hl3,
    map_neg, mul_neg, ← sub_eq_add_neg]

/-- **General-curvature form of the Bishop adapted spinor equation**: expresses `η'` in terms of
`(l₂, l₃, Θ)` when `Θ' = l₁` on `I`. -/
theorem timelike_bishop_spinor_deriv_general_curvatures {I : Set ℝ} (hI : UniqueDiffOn ℝ I)
    {γ ν₁ ν₂ : ℝ → Fin 3 → ℝ} {l₁ l₂ l₃ Θ : ℝ → ℝ} {η : ℝ → HypSpinor} {η' : HypSpinor}
    {s : ℝ} (hγ : IsTimelikeFramedCurveOn I γ ν₁ ν₂)
    (hf : HasTimelikeFrenetOn I ν₁ ν₂ l₁ l₂ l₃)
    (hΘ : ∀ r ∈ I, HasDerivAt Θ (l₁ r) r)
    (hη : RepresentsTimelikeFrameOn I (timelikeAdaptedNu1 ν₁ ν₂ Θ)
      (timelikeAdaptedNu2 ν₁ ν₂ Θ) η)
    (hs : s ∈ I) (hderiv : HasSpinorDerivAt η η' s) :
    η' = (2⁻¹ : ℝ) • (hypJ •
      (algebraMap ℝ HypNum (l₂ s * Real.cos (Θ s) - l₃ s * Real.sin (Θ s)) • η s -
        algebraMap ℝ HypNum (l₂ s * Real.sin (Θ s) + l₃ s * Real.cos (Θ s)) •
          spinorMate (η s))) := by
  rw [timelike_bishop_spinor_deriv_eq hI hγ hf hΘ hη hs hderiv,
    timelikeBishopL2_apply, timelikeBishopL3_apply,
    mul_comm (Real.cos (Θ s)) (l₂ s), mul_comm (Real.sin (Θ s)) (l₃ s),
    mul_comm (Real.sin (Θ s)) (l₂ s), mul_comm (Real.cos (Θ s)) (l₃ s)]

/-- **General-curvature form of the Frenet--Serret adapted spinor equation**: expresses `η'` in
terms of `(‖μ'‖, Θ', l₁)` when `0 ≤ p(s)`. -/
theorem timelike_adapted_frenet_spinor_deriv_general_curvatures {I : Set ℝ}
    (hI : UniqueDiffOn ℝ I) {γ ν₁ ν₂ : ℝ → Fin 3 → ℝ} {l₁ l₂ l₃ Θ p q : ℝ → ℝ}
    {η : ℝ → HypSpinor} {η' : HypSpinor} {s : ℝ}
    (hγ : IsTimelikeFramedCurveOn I γ ν₁ ν₂) (hf : HasTimelikeFrenetOn I ν₁ ν₂ l₁ l₂ l₃)
    (hΘ : ∀ r ∈ I, DifferentiableAt ℝ Θ r)
    (hl2 : ∀ r ∈ I, l₂ r = p r * Real.cos (Θ r))
    (hl3 : ∀ r ∈ I, l₃ r = -(p r * Real.sin (Θ r)))
    (hq : ∀ r ∈ I, q r = -deriv Θ r + l₁ r) (hp : 0 ≤ p s)
    (hη : RepresentsTimelikeFrameOn I (timelikeAdaptedNu1 ν₁ ν₂ Θ)
      (timelikeAdaptedNu2 ν₁ ν₂ Θ) η)
    (hs : s ∈ I) (hderiv : HasSpinorDerivAt η η' s) :
    η' = (2⁻¹ : ℝ) • ((hypJ * algebraMap ℝ HypNum
        (minkowski3Norm (deriv (timelikeMu ν₁ ν₂) s))) • η s -
      algebraMap ℝ HypNum (-deriv Θ s + l₁ s) • spinorMate (η s)) := by
  have hγa := isTimelikeFramedCurveOn_timelikeAdapted hγ hΘ
  have hfa := hasTimelikeFrenetOn_timelikeAdapted_frenet hf hΘ hl2 hl3 hq
  have hpnorm := timelikeP_eq_signedNorm_deriv_timelikeMu hγa hfa hs hp
  rw [show timelikeMu (timelikeAdaptedNu1 ν₁ ν₂ Θ) (timelikeAdaptedNu2 ν₁ ν₂ Θ) =
      timelikeMu ν₁ ν₂ from funext (timelikeMu_timelikeAdapted ν₁ ν₂ Θ)] at hpnorm
  change p s = minkowski3Norm (deriv (timelikeMu ν₁ ν₂) s) at hpnorm
  rw [timelike_adapted_frenet_spinor_deriv_eq hI hγa hfa hη hs hderiv, hpnorm, hq s hs]

/-- Algebraic specialization of `printedTimelikeSpinorRHS` to Bishop-type adapted curvatures
`(0, l̆₂, l̆₃)`. -/
theorem printedTimelikeSpinorRHS_bishop (l₂ l₃ Θ : ℝ → ℝ) (η : ℝ → HypSpinor) (s : ℝ) :
    printedTimelikeSpinorRHS (fun _ ↦ 0) (timelikeBishopL2 l₂ l₃ Θ)
        (timelikeBishopL3 l₂ l₃ Θ) η s =
      (2⁻¹ : ℝ) • ((hypJ * algebraMap ℝ HypNum (timelikeBishopL2 l₂ l₃ Θ s)) • η s -
        algebraMap ℝ HypNum (timelikeBishopL3 l₂ l₃ Θ s) • spinorMate (η s)) := by
  simp [printedTimelikeSpinorRHS_apply]

/-- Algebraic specialization of `printedTimelikeSpinorRHS` to Frenet--Serret-type adapted
curvatures `(q, p, 0)`. -/
theorem printedTimelikeSpinorRHS_frenet (p q : ℝ → ℝ) (η : ℝ → HypSpinor) (s : ℝ) :
    printedTimelikeSpinorRHS q p (fun _ ↦ 0) η s =
      (2⁻¹ : ℝ) • (hypJ • (algebraMap ℝ HypNum (p s) • η s -
        algebraMap ℝ HypNum (q s) • spinorMate (η s))) := by
  simp only [printedTimelikeSpinorRHS_apply, map_zero, zero_add]
  congr 1
  ext k <;> simp [hypJ_def]

/-- Algebraic rewrite of `printedTimelikeSpinorRHS` in terms of Bishop adapted curvatures when
`Θ'(s) = l₁(s)`. -/
theorem printedTimelikeSpinorRHS_bishop_inv {l₁ l₂ l₃ Θ : ℝ → ℝ} {s : ℝ}
    (hΘ : HasDerivAt Θ (l₁ s) s) (ψ : ℝ → HypSpinor) :
    printedTimelikeSpinorRHS l₁ l₂ l₃ ψ s =
      (2⁻¹ : ℝ) • ((hypJ * algebraMap ℝ HypNum
          (Real.cos (Θ s) * timelikeBishopL2 l₂ l₃ Θ s +
            Real.sin (Θ s) * timelikeBishopL3 l₂ l₃ Θ s)) • ψ s -
        (algebraMap ℝ HypNum
          (-Real.sin (Θ s) * timelikeBishopL2 l₂ l₃ Θ s +
            Real.cos (Θ s) * timelikeBishopL3 l₂ l₃ Θ s) +
          hypJ * algebraMap ℝ HypNum (deriv Θ s)) • spinorMate (ψ s)) := by
  rw [printedTimelikeSpinorRHS_apply, timelikeBishopL2_inv l₂ l₃ Θ s,
    timelikeBishopL3_inv l₂ l₃ Θ s, hΘ.deriv]

/-- Algebraic rewrite of `printedTimelikeSpinorRHS` in terms of Frenet--Serret adapted
curvatures `(p, q, Θ)`. -/
theorem printedTimelikeSpinorRHS_frenet_inv {l₁ l₂ l₃ Θ p q : ℝ → ℝ} {s : ℝ}
    (hl2 : l₂ s = p s * Real.cos (Θ s)) (hl3 : l₃ s = -(p s * Real.sin (Θ s)))
    (hq : q s = -deriv Θ s + l₁ s) (ψ : ℝ → HypSpinor) :
    printedTimelikeSpinorRHS l₁ l₂ l₃ ψ s =
      (2⁻¹ : ℝ) • ((hypJ * algebraMap ℝ HypNum (p s * Real.cos (Θ s))) • ψ s -
        (algebraMap ℝ HypNum (-(p s * Real.sin (Θ s))) +
          hypJ * algebraMap ℝ HypNum (q s + deriv Θ s)) • spinorMate (ψ s)) := by
  have hl1 : l₁ s = q s + deriv Θ s := by linarith
  rw [printedTimelikeSpinorRHS_apply, hl1, hl2, hl3]

/-- Algebraic rewrite of the Bishop specialization of `printedTimelikeSpinorRHS` in terms of
general curvatures `(l₂, l₃, Θ)`. -/
theorem printedTimelikeSpinorRHS_bishop_general (l₂ l₃ Θ : ℝ → ℝ) (η : ℝ → HypSpinor) (s : ℝ) :
    printedTimelikeSpinorRHS (fun _ ↦ 0) (timelikeBishopL2 l₂ l₃ Θ)
        (timelikeBishopL3 l₂ l₃ Θ) η s =
      (2⁻¹ : ℝ) • ((hypJ * algebraMap ℝ HypNum
          (l₂ s * Real.cos (Θ s) - l₃ s * Real.sin (Θ s))) • η s -
        algebraMap ℝ HypNum
          (l₂ s * Real.sin (Θ s) + l₃ s * Real.cos (Θ s)) • spinorMate (η s)) := by
  rw [printedTimelikeSpinorRHS_bishop, timelikeBishopL2_apply, timelikeBishopL3_apply,
    mul_comm (Real.cos (Θ s)) (l₂ s), mul_comm (Real.sin (Θ s)) (l₃ s),
    mul_comm (Real.sin (Θ s)) (l₂ s), mul_comm (Real.cos (Θ s)) (l₃ s)]

/-- Algebraic rewrite of the Frenet--Serret specialization of `printedTimelikeSpinorRHS` in
terms of `(‖μ'‖, Θ', l₁)`. -/
theorem printedTimelikeSpinorRHS_frenet_general {ν₁ ν₂ : ℝ → Fin 3 → ℝ}
    {l₁ Θ p q : ℝ → ℝ} {s : ℝ}
    (hp : p s = minkowski3Norm (deriv (timelikeMu ν₁ ν₂) s))
    (hq : q s = -deriv Θ s + l₁ s) (η : ℝ → HypSpinor) :
    printedTimelikeSpinorRHS q p (fun _ ↦ 0) η s =
      (2⁻¹ : ℝ) • (hypJ • (algebraMap ℝ HypNum
          (minkowski3Norm (deriv (timelikeMu ν₁ ν₂) s)) • η s -
        algebraMap ℝ HypNum (-deriv Θ s + l₁ s) • spinorMate (η s))) := by
  rw [printedTimelikeSpinorRHS_frenet, hp, hq]

/-- **Non-vacuity witness**: an explicit non-degenerate unit-speed hyperbolic timelike curve on
`Set.univ` with `l₂ = 1 ≠ 0` and global smooth unit spinor lift `ψ(s) = ![e^{j s / 2}, 0]`,
jointly satisfying `IsTimelikeFramedCurveOn`, `HasTimelikeFrenetOn`, `RepresentsTimelikeFrameOn`,
and the repaired spinor equation `timelike_spinor_deriv_eq`. -/
theorem timelike_spinor_nonvacuous_witness :
    ∃ (γ ν₁ ν₂ : ℝ → Fin 3 → ℝ) (l₁ l₂ l₃ : ℝ → ℝ) (ψ : ℝ → HypSpinor),
      IsTimelikeFramedCurveOn Set.univ γ ν₁ ν₂ ∧
      HasTimelikeFrenetOn Set.univ ν₁ ν₂ l₁ l₂ l₃ ∧
      RepresentsTimelikeFrameOn Set.univ ν₁ ν₂ ψ ∧
      l₂ 0 ≠ 0 ∧
      ∀ s : ℝ, HasSpinorDerivAt ψ (timelikeSpinorRHS l₁ l₂ l₃ ψ s) s := by
  let γ : ℝ → Fin 3 → ℝ := fun s ↦ ![Real.sinh s, Real.cosh s, 0]
  let ν₁ : ℝ → Fin 3 → ℝ := fun s ↦ ![Real.sinh s, Real.cosh s, 0]
  let ν₂ : ℝ → Fin 3 → ℝ := fun _ ↦ ![0, 0, -1]
  let l₁ : ℝ → ℝ := fun _ ↦ 0
  let l₂ : ℝ → ℝ := fun _ ↦ 1
  let l₃ : ℝ → ℝ := fun _ ↦ 0
  let ψ : ℝ → HypSpinor := fun s ↦ ![hypExp (s / 2), 0]
  have hdγ : ∀ s, HasDerivAt γ ![Real.cosh s, Real.sinh s, 0] s := fun s ↦
    hasDerivAt_vec3 (Real.hasDerivAt_sinh s) (Real.hasDerivAt_cosh s) (hasDerivAt_const s 0)
  have hmu : ∀ s, timelikeMu ν₁ ν₂ s = ![Real.cosh s, Real.sinh s, 0] := fun s ↦ by
    rw [timelikeMu_apply, lorentzCross_vec3]; ext i; fin_cases i <;> simp
  have hframed : IsTimelikeFramedCurveOn Set.univ γ ν₁ ν₂ := fun s _ ↦ by
    refine ⟨(hdγ s).differentiableAt, (hdγ s).differentiableAt,
      (hasDerivAt_const s (ν₂ s)).differentiableAt, ?_, ?_, ?_, ?_, ?_⟩
    · rw [lorentzInner_vec3]; linear_combination Real.cosh_sq_sub_sinh_sq s
    · rw [lorentzInner_vec3]; norm_num
    · rw [lorentzInner_vec3]; ring
    · rw [(hdγ s).deriv, lorentzInner_vec3]; ring
    · rw [(hdγ s).deriv, lorentzInner_vec3]; ring
  have hfrenet : HasTimelikeFrenetOn Set.univ ν₁ ν₂ l₁ l₂ l₃ := fun s _ ↦ by
    have hm : HasDerivAt (timelikeMu ν₁ ν₂) (ν₁ s) s := by
      rw [show timelikeMu ν₁ ν₂ = fun t ↦ ![Real.cosh t, Real.sinh t, 0] from funext hmu]
      exact hasDerivAt_vec3 (Real.hasDerivAt_cosh s) (Real.hasDerivAt_sinh s)
        (hasDerivAt_const s 0)
    refine ⟨?_, ?_, ?_⟩
    · simpa [l₂, l₃] using hm
    · rw [hmu s]; exact (hdγ s).congr_deriv (by simp [l₁, l₂])
    · simpa [l₁, l₃] using hasDerivAt_const s (ν₂ s)
  have hrep : RepresentsTimelikeFrameOn Set.univ ν₁ ν₂ ψ := fun s _ ↦ by
    have hcosh : Real.cosh s = Real.cosh (s / 2) ^ 2 + Real.sinh (s / 2) ^ 2 := by
      have h := Real.cosh_add (s / 2) (s / 2); rw [add_halves] at h; rw [h, sq, sq]
    have hsinh : Real.sinh s = 2 * (Real.cosh (s / 2) * Real.sinh (s / 2)) := by
      have h := Real.sinh_add (s / 2) (s / 2); rw [add_halves] at h; rw [h]; ring
    rw [representsTimelikeFrameAt_iff_spinorVec, hmu s]
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext i; fin_cases i <;>
        simp [ψ, ν₁, spinorVecA_eq, hcosh, hsinh]
    · ext i; fin_cases i <;>
        simp [ψ, spinorVecB_eq, hcosh, hsinh]
    · ext i; fin_cases i <;>
        simp [ψ, ν₂, spinorVecC_eq, Real.cosh_sq_sub_sinh_sq]
    · rw [spinorNormSq_eq_re_im]; simp [ψ, Real.cosh_sq_sub_sinh_sq]
  have hode : ∀ s, HasSpinorDerivAt ψ (timelikeSpinorRHS l₁ l₂ l₃ ψ s) s := fun s ↦ by
    have hhalf : HasDerivAt (fun t ↦ t / 2) (2⁻¹ : ℝ) s := by
      simpa [div_eq_mul_inv] using (hasDerivAt_id s).mul_const (2⁻¹ : ℝ)
    have hexp := hasHypDerivAt_hypExp hhalf
    intro k; fin_cases k
    · refine hexp.congr_deriv ?_
      simp [timelikeSpinorRHS_apply, ψ, l₁, l₂, l₃, Algebra.smul_def, hypJ_def]
      ring
    · simpa [timelikeSpinorRHS_apply, ψ, l₁, l₂, l₃, Algebra.smul_def] using
        HasHypDerivAt.const (0 : HypNum) s
  exact ⟨γ, ν₁, ν₂, l₁, l₂, l₃, ψ, hframed, hfrenet, hrep, one_ne_zero, hode⟩

end TimelikeAdaptedSpinor

end Papers.arxiv_2311_17418
