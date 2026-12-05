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
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Hyperbolic Spinor Representations of Spacelike Framed Curves

Formalization of Section 4.1 (`Hyperbolic spinor representations of spacelike framed curves`) of
Zehra İşbilir, Bahar Doğan Yazıcı, and Mehmet Güner, *Hyperbolic Spinor Representations of Non-Null
Framed Curves* (`arXiv:2311.17418v1`), under standard Lean axioms.

## Main declarations

- **Spinor representation predicates**: `RepresentsSpacelikeFrameAt`, `RepresentsSpacelikeFrameOn`,
  component equivalences (`representsSpacelikeFrameAt_iff_spinorVec`), causal membership
  properties, two-to-one uniqueness (`representsSpacelikeFrameAt_eq_or_eq_neg`), and pointwise
  existence (`exists_unit_spinor_representsSpacelikeFrameAt`).
- **Single spinor ODE and converse**: `spacelike_spinor_deriv_eq`,
  `spacelike_spinor_deriv_eq_of_isSpacelikeFramedCurveOn`,
  `spinorNormSq_eq_one_on_of_spinorDeriv`, and `hasSpacelikeFrenetOn_of_spacelike_spinor_deriv`.
- **Vector reconstruction and components**: `spacelike_frame_vectors_of_spinor`,
  `printed_frame_vectors_of_spinor`, `spacelike_frame_components_of_spinor`, and
  `printed_frame_components_of_spinor`.
- **Adapted frame spinor equations and relations**: `spacelike_adapted_spinor_deriv_eq`,
  `spacelike_adapted_bishop_spinor_deriv_eq`, `spacelike_adapted_bishop_spinor_deriv_expanded`,
  `spacelike_adapted_frenet_spinor_deriv_eq`, `spacelike_adapted_frenet_spinor_deriv_norm`,
  `spacelike_spinorBilin_eq_hypExp_smul`, `spacelike_spinor_eq_or_eq_neg_hypExp_smul`,
  `spacelike_spinor_hypExp_rotation_sign`, `spacelike_spinorMate_eq_or_eq_neg_hypExp_smul`,
  `spacelike_spinor_and_spinorMate_rotation_sign`, `spacelike_spinor_deriv_bishop_adapted`,
  `spacelike_spinor_deriv_bishop_in_adapted`, `spacelike_spinor_deriv_frenet_adapted`,
  `spacelike_spinor_deriv_frenet_in_adapted`,
  `spacelike_frenet_adapted_printed_sign_counterexample`,
  `spacelike_bishop_cor4_cor5_angle_counterexample`, and
  `spacelike_frenet_cor6_angle_counterexample`.

## Source correspondence

- `sn-article.tex` (`arXiv:2311.17418v1`), Section 4.1
  (lines 642–1031):
  - Definition 3 (lines 650–658, Eqs. (24)–(25)): `RepresentsSpacelikeFrameAt`,
    `RepresentsSpacelikeFrameOn`.
  - Theorem 3 (lines 660–692, Eqs. (26)–(29)): `spacelike_spinor_deriv_eq` and converse.
  - Theorem 4 (lines 699–723, Eqs. (30)–(32)): `spacelike_frame_vectors_of_spinor`,
    `printed_frame_vectors_of_spinor`.
  - Corollary 1 (lines 724–840, Eqs. (33)–(35)): `spacelike_frame_components_of_spinor`,
    `printed_frame_components_of_spinor`.
  - Definition 4 & Items 1–2 (lines 843–860, Eqs. (36)–(39)): `RepresentsSpacelikeFrameOn` for
    adapted frames, `spacelike_adapted_bishop_spinor_deriv_eq`,
    `spacelike_adapted_frenet_spinor_deriv_eq`.
  - Theorems 5–9 & Corollaries 2–5 (lines 865–955, Eqs. (40)–(44)):
    `spacelike_spinorBilin_eq_hypExp_smul`, `spacelike_spinor_eq_or_eq_neg_hypExp_smul`,
    `spacelike_spinor_hypExp_rotation_sign`, `spacelike_spinorMate_eq_or_eq_neg_hypExp_smul`,
    `spacelike_spinor_and_spinorMate_rotation_sign`, `spacelike_spinor_deriv_bishop_adapted`,
    `spacelike_spinor_deriv_bishop_adapted_of_deriv_eq_zero`,
    `spacelike_spinor_deriv_bishop_adapted_of_deriv_eq_zero_of_bishopL3_eq_zero`,
    `spacelike_spinor_deriv_bishop_in_adapted`,
    `spacelike_spinor_deriv_bishop_in_adapted_of_deriv_eq_zero`,
    `spacelike_spinor_deriv_bishop_in_adapted_of_deriv_eq_zero_of_bishopL3_eq_zero`.
  - Theorem 10 & Corollary 6 (lines 958–1005, Eq. (45)): `spacelike_spinor_deriv_frenet_adapted`,
    `spacelike_spinor_deriv_frenet_adapted_mate_proj`,
    `spacelike_spinor_deriv_frenet_adapted_of_add_deriv_eq_zero`,
    `spacelike_spinor_deriv_frenet_adapted_of_deriv_eq_zero`.
  - Theorems 11–13 (lines 1007–1030): `spacelike_adapted_bishop_spinor_deriv_expanded`,
    `spacelike_adapted_frenet_spinor_deriv_norm`, `spacelike_spinor_deriv_frenet_in_adapted`.

## Mathematical notes

1. Section 4.1, Corollaries 4 & 5 (lines 934–935, 953–955): under `Θ' = 0` alone,
   `φ' = -(1/2)(l̆₂ + j l̆₃) e^{j Θ} φ̂ = ∓(1/2) e^{j Θ/2} (l̆₂ + j l̆₃) Υ̂` retains the hyperbolic
   factor `l̆₂ + j l̆₃`, which shifts the hyperbolic angle or causal type whenever `l̆₃(s) ≠ 0`;
   refuted by `spacelike_bishop_cor4_cor5_angle_counterexample` and repaired under `l̆₃(s) = 0` in
   `spacelike_spinor_deriv_bishop_adapted_of_deriv_eq_zero_of_bishopL3_eq_zero` and
   `spacelike_spinor_deriv_bishop_in_adapted_of_deriv_eq_zero_of_bishopL3_eq_zero`.
2. Section 4.1, Theorem 10, Eq. (45) (line 961): prints `+ p e^{j Θ} φ̂` instead of
   `- p e^{j Θ} φ̂`, contradicting its own proof (line 970) and Theorem 13 (line 1025);
   refuted on a regular unit-speed spacelike framed circle with `p = ‖μ'‖ = 1 > 0` by
   `spacelike_frenet_adapted_printed_sign_counterexample` and repaired in
   `spacelike_spinor_deriv_frenet_adapted`.
3. Section 4.1, Corollary 6 (lines 1004–1005): under `Θ' = 0` alone,
   `φ' = (1/2)(j q φ - p e^{j Θ} φ̂)` retains a nonzero `φ`-component whenever `q(s) ≠ 0`; refuted
   by `spacelike_frenet_cor6_angle_counterexample` and repaired under `q(s) + Θ'(s) = 0` (hence
   `q(s) = 0` when `Θ'(s) = 0`) in `spacelike_spinor_deriv_frenet_adapted_of_add_deriv_eq_zero` and
   `spacelike_spinor_deriv_frenet_adapted_of_deriv_eq_zero`.
-/

@[expose] public section

open PseudoEuclidean

namespace Papers.arxiv_2311_17418

/-! ### 1. Private Hyperbolic-Vector Pairing and Calculus Helpers -/

section Helpers

private def hypMinkowski3Inner (u v : Fin 3 → HypNum) : HypNum :=
  -u 0 * v 0 + u 1 * v 1 + u 2 * v 2

private lemma hypMinkowski3Inner_ofRealVec3 (u v : Fin 3 → ℝ) :
    hypMinkowski3Inner (ofRealVec3 u) (ofRealVec3 v) =
      algebraMap ℝ HypNum (minkowski3Inner u v) := by
  simp only [hypMinkowski3Inner, ofRealVec3_apply, minkowski3Inner_apply,
    map_add, map_mul, map_neg]

private lemma hypMinkowski3Inner_add_left (u₁ u₂ v : Fin 3 → HypNum) :
    hypMinkowski3Inner (u₁ + u₂) v = hypMinkowski3Inner u₁ v + hypMinkowski3Inner u₂ v := by
  simp only [hypMinkowski3Inner, Pi.add_apply]; ring

private lemma hypMinkowski3Inner_smul_left (c : HypNum) (u v : Fin 3 → HypNum) :
    hypMinkowski3Inner (c • u) v = c * hypMinkowski3Inner u v := by
  simp only [hypMinkowski3Inner, Pi.smul_apply, smul_eq_mul]; ring

private lemma hypMinkowski3Inner_smul_real_left (c : ℝ) (u v : Fin 3 → HypNum) :
    hypMinkowski3Inner (c • u) v = algebraMap ℝ HypNum c * hypMinkowski3Inner u v := by
  simp only [hypMinkowski3Inner, Pi.smul_apply]; simp only [Algebra.smul_def]; ring

private lemma hyp_two_cancel_local {x y : HypNum} (h : (2 : ℝ) • x = (2 : ℝ) • y) : x = y := by
  have h1 := congrArg ((2⁻¹ : ℝ) • ·) h
  rwa [smul_smul, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul, one_smul] at h1

private lemma hasDerivAt_eq_of_eqOn {I : Set ℝ} (hI : UniqueDiffOn ℝ I) {s : ℝ} (hs : s ∈ I)
    {f g : ℝ → ℝ} {f' g' : ℝ} (hf : HasDerivAt f f' s) (hg : HasDerivAt g g' s)
    (heq : ∀ r ∈ I, f r = g r) : f' = g' :=
  (hI s hs).eq_deriv I hf.hasDerivWithinAt
    (hg.hasDerivWithinAt.congr heq (heq s hs))

private lemma hasHypDerivAt_eq_of_eqOn {I : Set ℝ} (hI : UniqueDiffOn ℝ I) {s : ℝ} (hs : s ∈ I)
    {f g : ℝ → HypNum} {f' g' : HypNum} (hf : HasHypDerivAt f f' s)
    (hg : HasHypDerivAt g g' s) (heq : ∀ r ∈ I, f r = g r) : f' = g' :=
  QuadraticAlgebra.ext
    (hasDerivAt_eq_of_eqOn hI hs hf.1 hg.1 fun r hr ↦ congrArg QuadraticAlgebra.re (heq r hr))
    (hasDerivAt_eq_of_eqOn hI hs hf.2 hg.2 fun r hr ↦ congrArg QuadraticAlgebra.im (heq r hr))

private lemma hasHypDerivAt_ofRealVec3_add_hypJ_smul {u v : ℝ → Fin 3 → ℝ} {u' v' : Fin 3 → ℝ}
    {s : ℝ} (hu : HasDerivAt u u' s) (hv : HasDerivAt v v' s) (i : Fin 3) :
    HasHypDerivAt (fun r ↦ (ofRealVec3 (u r) + hypJ • ofRealVec3 (v r)) i)
      (algebraMap ℝ HypNum (u' i) + hypJ * algebraMap ℝ HypNum (v' i)) s := by
  refine ⟨?_, ?_⟩
  · have hre : (fun r ↦ ((ofRealVec3 (u r) + hypJ • ofRealVec3 (v r)) i).re) =
        fun r ↦ u r i := by
      funext r; simp [hypJ_def]
    rw [hre]
    simpa [hypJ_def] using hasDerivAt_pi.mp hu i
  · have him : (fun r ↦ ((ofRealVec3 (u r) + hypJ • ofRealVec3 (v r)) i).im) =
        fun r ↦ v r i := by
      funext r; simp [hypJ_def]
    rw [him]
    simpa [hypJ_def] using hasDerivAt_pi.mp hv i

private lemma isConst_of_hasDerivAt_zero_on {I : Set ℝ} (hI : IsPreconnected I) {f : ℝ → ℝ}
    (hf : ∀ r ∈ I, HasDerivAt f 0 r) {r₀ r : ℝ} (hr₀ : r₀ ∈ I) (hr : r ∈ I) : f r = f r₀ := by
  have hle : ‖f r - f r₀‖ ≤ 0 * ‖r - r₀‖ :=
    hI.convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x hx ↦ (hf x hx).hasDerivWithinAt) (fun _ _ ↦ by simp) hr₀ hr
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hle
  exact hle

private lemma linear_extract_from_triad {u₁ u₂ u₃ : Fin 3 → ℝ}
    (h11 : minkowski3Inner u₁ u₁ = 1) (h12 : minkowski3Inner u₁ u₂ = 0)
    (h13 : minkowski3Inner u₁ u₃ = 0) (h23 : minkowski3Inner u₂ u₃ = 0)
    (h33 : minkowski3Inner u₃ u₃ = 1) {α β : HypNum}
    (heq : α • (ofRealVec3 u₁ + hypJ • ofRealVec3 u₂) = β • ofRealVec3 u₃) :
    α = 0 ∧ β = 0 := by
  have hpair3 := congrArg (fun w ↦ hypMinkowski3Inner w (ofRealVec3 u₃)) heq
  rw [hypMinkowski3Inner_smul_left, hypMinkowski3Inner_smul_left, hypMinkowski3Inner_add_left,
    hypMinkowski3Inner_smul_left, hypMinkowski3Inner_ofRealVec3, hypMinkowski3Inner_ofRealVec3,
    hypMinkowski3Inner_ofRealVec3, h13, h23, h33, map_zero, map_one, mul_zero, add_zero,
    mul_zero, mul_one] at hpair3
  have hpair1 := congrArg (fun w ↦ hypMinkowski3Inner w (ofRealVec3 u₁)) heq
  rw [hypMinkowski3Inner_smul_left, hypMinkowski3Inner_smul_left, hypMinkowski3Inner_add_left,
    hypMinkowski3Inner_smul_left, hypMinkowski3Inner_ofRealVec3, hypMinkowski3Inner_ofRealVec3,
    hypMinkowski3Inner_ofRealVec3, h11, minkowski3Inner_comm u₂ u₁, h12,
    minkowski3Inner_comm u₃ u₁, h13, map_one, map_zero, mul_zero, add_zero, mul_one,
    mul_zero] at hpair1
  exact ⟨hpair1, hpair3.symm⟩

end Helpers

/-! ### 2. Hyperbolic Spinor Representation of Spacelike Framed Curves -/

section Representation

/-- A hyperbolic spinor curve `φ : ℝ → HypSpinor` represents the spacelike moving frame
`(ν₁, ν₂, μ)` at parameter `s` if it has unit inner product `spinorHermInner (φ s) (φ s) = 1`
and satisfies `ν₁ s + j ν₂ s = (φ s)ᵗ σ (φ s)` and `μ s = -(φ̂ s)ᵗ σ (φ s)` with respect to
`minkowski3Pauli`. -/
def RepresentsSpacelikeFrameAt (ν₁ ν₂ : ℝ → Fin 3 → ℝ) (φ : ℝ → HypSpinor) (s : ℝ) : Prop :=
  ofRealVec3 (ν₁ s) + hypJ • ofRealVec3 (ν₂ s) = spinorBilin minkowski3Pauli (φ s) (φ s) ∧
    ofRealVec3 (spacelikeMu ν₁ ν₂ s) = -spinorBilin minkowski3Pauli (spinorMate (φ s)) (φ s) ∧
    spinorHermInner (φ s) (φ s) = 1

lemma representsSpacelikeFrameAt_def (ν₁ ν₂ : ℝ → Fin 3 → ℝ) (φ : ℝ → HypSpinor) (s : ℝ) :
    RepresentsSpacelikeFrameAt ν₁ ν₂ φ s =
      (ofRealVec3 (ν₁ s) + hypJ • ofRealVec3 (ν₂ s) = spinorBilin minkowski3Pauli (φ s) (φ s) ∧
        ofRealVec3 (spacelikeMu ν₁ ν₂ s) = -spinorBilin minkowski3Pauli (spinorMate (φ s)) (φ s) ∧
        spinorHermInner (φ s) (φ s) = 1) := rfl
@[simp, grind =]
lemma representsSpacelikeFrameAt_iff (ν₁ ν₂ : ℝ → Fin 3 → ℝ) (φ : ℝ → HypSpinor) (s : ℝ) :
    RepresentsSpacelikeFrameAt ν₁ ν₂ φ s ↔
      ofRealVec3 (ν₁ s) + hypJ • ofRealVec3 (ν₂ s) = spinorBilin minkowski3Pauli (φ s) (φ s) ∧
        ofRealVec3 (spacelikeMu ν₁ ν₂ s) = -spinorBilin minkowski3Pauli (spinorMate (φ s)) (φ s) ∧
        spinorHermInner (φ s) (φ s) = 1 := Iff.rfl

/-- A hyperbolic spinor curve `φ : ℝ → HypSpinor` represents the spacelike moving frame
`(ν₁, ν₂, μ)` on `I ⊆ ℝ` if `RepresentsSpacelikeFrameAt ν₁ ν₂ φ s` holds at every `s ∈ I`. -/
def RepresentsSpacelikeFrameOn (I : Set ℝ) (ν₁ ν₂ : ℝ → Fin 3 → ℝ) (φ : ℝ → HypSpinor) : Prop :=
  ∀ s ∈ I, RepresentsSpacelikeFrameAt ν₁ ν₂ φ s
lemma representsSpacelikeFrameOn_def (I : Set ℝ) (ν₁ ν₂ : ℝ → Fin 3 → ℝ) (φ : ℝ → HypSpinor) :
    RepresentsSpacelikeFrameOn I ν₁ ν₂ φ = ∀ s ∈ I, RepresentsSpacelikeFrameAt ν₁ ν₂ φ s := rfl
@[simp, grind =]
lemma representsSpacelikeFrameOn_iff (I : Set ℝ) (ν₁ ν₂ : ℝ → Fin 3 → ℝ) (φ : ℝ → HypSpinor) :
    RepresentsSpacelikeFrameOn I ν₁ ν₂ φ ↔ ∀ s ∈ I, RepresentsSpacelikeFrameAt ν₁ ν₂ φ s := Iff.rfl

/-- Componentwise characterization of `RepresentsSpacelikeFrameAt` via `spinorVecA`,
`spinorVecB`, `spinorVecC`, and `spinorNormSq`. -/
theorem representsSpacelikeFrameAt_iff_spinorVec (ν₁ ν₂ : ℝ → Fin 3 → ℝ) (φ : ℝ → HypSpinor)
    (s : ℝ) :
    RepresentsSpacelikeFrameAt ν₁ ν₂ φ s ↔
      spinorVecA (φ s) = ν₁ s ∧ spinorVecB (φ s) = ν₂ s ∧
        spinorVecC (φ s) = spacelikeMu ν₁ ν₂ s ∧ spinorNormSq (φ s) = 1 := by
  constructor
  · rintro ⟨h12, hmu, hn⟩
    refine ⟨by rw [spinorVecA_def, ← h12, reVec3_add, reVec3_ofRealVec3,
        reVec3_hypJ_smul_ofRealVec3, add_zero],
      by rw [spinorVecB_def, ← h12, imVec3_add, imVec3_ofRealVec3,
        imVec3_hypJ_smul_ofRealVec3, zero_add],
      by rw [spinorVecC_def, ← hmu, reVec3_ofRealVec3], ?_⟩
    rw [spinorHermInner_self] at hn
    exact QuadraticAlgebra.algebraMap_inj.mp (hn.trans (map_one (algebraMap ℝ HypNum)).symm)
  · rintro ⟨hA, hB, hC, hn⟩
    exact ⟨by rw [← ofRealVec3_spinorVecA_add_hypJ_smul_spinorVecB (φ s), hA, hB],
      by rw [← hC, ofRealVec3_spinorVecC], by rw [spinorHermInner_self, hn, map_one]⟩

/-- Reduced componentwise characterization of `RepresentsSpacelikeFrameAt`: equality of `ν₁`, `ν₂`,
and unit norm² already determines `spacelikeMu ν₁ ν₂ s`. -/
theorem representsSpacelikeFrameAt_iff_spinorVec_ab (ν₁ ν₂ : ℝ → Fin 3 → ℝ) (φ : ℝ → HypSpinor)
    (s : ℝ) :
    RepresentsSpacelikeFrameAt ν₁ ν₂ φ s ↔
      spinorVecA (φ s) = ν₁ s ∧ spinorVecB (φ s) = ν₂ s ∧ spinorNormSq (φ s) = 1 := by
  rw [representsSpacelikeFrameAt_iff_spinorVec]
  refine ⟨fun ⟨hA, hB, _, hn⟩ ↦ ⟨hA, hB, hn⟩, fun ⟨hA, hB, hn⟩ ↦ ⟨hA, hB, ?_, hn⟩⟩
  have hcr := minkowski3Cross_spinorVecA_spinorVecB (φ s)
  rw [hn, one_smul, hA, hB] at hcr; exact hcr.symm

/-- Negation invariance of `RepresentsSpacelikeFrameAt`. -/
theorem representsSpacelikeFrameAt_neg {ν₁ ν₂ : ℝ → Fin 3 → ℝ} {φ : ℝ → HypSpinor} {s : ℝ}
    (hφ : RepresentsSpacelikeFrameAt ν₁ ν₂ φ s) :
    RepresentsSpacelikeFrameAt ν₁ ν₂ (fun r ↦ -φ r) s := by
  rw [representsSpacelikeFrameAt_iff_spinorVec_ab] at hφ ⊢
  simpa only [spinorVecA_neg, spinorVecB_neg, spinorNormSq_neg] using hφ

/-- Negation invariance of `RepresentsSpacelikeFrameOn`. -/
theorem representsSpacelikeFrameOn_neg {I : Set ℝ} {ν₁ ν₂ : ℝ → Fin 3 → ℝ} {φ : ℝ → HypSpinor}
    (hφ : RepresentsSpacelikeFrameOn I ν₁ ν₂ φ) :
    RepresentsSpacelikeFrameOn I ν₁ ν₂ (fun r ↦ -φ r) :=
  fun s hs ↦ representsSpacelikeFrameAt_neg (hφ s hs)

namespace RepresentsSpacelikeFrameAt

variable {ν₁ ν₂ : ℝ → Fin 3 → ℝ} {φ : ℝ → HypSpinor} {s : ℝ}

/-- Extracted `spinorVecA (φ s) = ν₁ s` identity. -/
theorem spinorVecA_eq (hφ : RepresentsSpacelikeFrameAt ν₁ ν₂ φ s) : spinorVecA (φ s) = ν₁ s :=
  ((representsSpacelikeFrameAt_iff_spinorVec ν₁ ν₂ φ s).mp hφ).1
/-- Extracted `spinorVecB (φ s) = ν₂ s` identity. -/
theorem spinorVecB_eq (hφ : RepresentsSpacelikeFrameAt ν₁ ν₂ φ s) : spinorVecB (φ s) = ν₂ s :=
  ((representsSpacelikeFrameAt_iff_spinorVec ν₁ ν₂ φ s).mp hφ).2.1
/-- Extracted `spinorVecC (φ s) = spacelikeMu ν₁ ν₂ s` identity. -/
theorem spinorVecC_eq (hφ : RepresentsSpacelikeFrameAt ν₁ ν₂ φ s) :
    spinorVecC (φ s) = spacelikeMu ν₁ ν₂ s :=
  ((representsSpacelikeFrameAt_iff_spinorVec ν₁ ν₂ φ s).mp hφ).2.2.1
/-- Extracted unit norm² `spinorNormSq (φ s) = 1`. -/
theorem spinorNormSq_eq_one (hφ : RepresentsSpacelikeFrameAt ν₁ ν₂ φ s) :
    spinorNormSq (φ s) = 1 :=
  ((representsSpacelikeFrameAt_iff_spinorVec ν₁ ν₂ φ s).mp hφ).2.2.2
/-- Unit invertibility of `spinorHermInner (φ s) (φ s)`. -/
theorem isUnit_spinorHermInner (hφ : RepresentsSpacelikeFrameAt ν₁ ν₂ φ s) :
    IsUnit (spinorHermInner (φ s) (φ s)) := hφ.2.2 ▸ isUnit_one
/-- `ν₁ s` lies in de Sitter 2-space `S₁²`. -/
theorem nu1_mem_deSitter2 (hφ : RepresentsSpacelikeFrameAt ν₁ ν₂ φ s) : ν₁ s ∈ deSitter2 := by
  rw [← hφ.spinorVecA_eq]; exact (spinorVec_mem_delta1_of_normSq_eq_one hφ.spinorNormSq_eq_one).1
/-- `ν₂ s` lies in hyperbolic 2-space `H₀²`. -/
theorem nu2_mem_hyperbolic2 (hφ : RepresentsSpacelikeFrameAt ν₁ ν₂ φ s) :
    ν₂ s ∈ hyperbolic2 := by
  rw [← hφ.spinorVecB_eq]; exact (spinorVec_mem_delta1_of_normSq_eq_one hφ.spinorNormSq_eq_one).2.1
/-- The pair `(ν₁ s, ν₂ s)` lies in `delta1`. -/
theorem mem_delta1 (hφ : RepresentsSpacelikeFrameAt ν₁ ν₂ φ s) : (ν₁ s, ν₂ s) ∈ delta1 := by
  rw [← hφ.spinorVecA_eq, ← hφ.spinorVecB_eq]
  exact (spinorVec_mem_delta1_of_normSq_eq_one hφ.spinorNormSq_eq_one).2.2.1
/-- Orthogonality `minkowski3Inner (ν₁ s) (ν₂ s) = 0`. -/
theorem minkowski3Inner_nu1_nu2 (hφ : RepresentsSpacelikeFrameAt ν₁ ν₂ φ s) :
    minkowski3Inner (ν₁ s) (ν₂ s) = 0 := (mem_delta1_iff.mp hφ.mem_delta1).2
/-- Causal sign `spacelikeDelta ν₁ s = 1`. -/
theorem spacelikeDelta_eq_one (hφ : RepresentsSpacelikeFrameAt ν₁ ν₂ φ s) :
    spacelikeDelta ν₁ s = 1 := mem_deSitter2_iff.mp hφ.nu1_mem_deSitter2
/-- `spacelikeMu ν₁ ν₂ s` lies in de Sitter 2-space `S₁²`. -/
theorem mu_mem_deSitter2 (hφ : RepresentsSpacelikeFrameAt ν₁ ν₂ φ s) :
    spacelikeMu ν₁ ν₂ s ∈ deSitter2 := by
  rw [← hφ.spinorVecC_eq]
  exact (spinorVec_mem_delta1_of_normSq_eq_one hφ.spinorNormSq_eq_one).2.2.2.1
/-- Future-sheet timelike orientation `0 < ν₂ s 0`. -/
theorem nu2_zero_pos (hφ : RepresentsSpacelikeFrameAt ν₁ ν₂ φ s) : 0 < ν₂ s 0 := by
  rw [← hφ.spinorVecB_eq]; exact spinorVecB_zero_pos_of_normSq_eq_one hφ.spinorNormSq_eq_one

end RepresentsSpacelikeFrameAt

/-- Two-to-one uniqueness: two spinors representing the same spacelike frame at `s` agree up to
sign. -/
theorem representsSpacelikeFrameAt_eq_or_eq_neg {ν₁ ν₂ : ℝ → Fin 3 → ℝ} {φ ψ : ℝ → HypSpinor}
    {s : ℝ} (hφ : RepresentsSpacelikeFrameAt ν₁ ν₂ φ s)
    (hψ : RepresentsSpacelikeFrameAt ν₁ ν₂ ψ s) :
    φ s = ψ s ∨ φ s = -ψ s :=
  (spinor_eq_or_eq_neg_iff_same_triad (φ s) (ψ s)).mpr
    ⟨hφ.spinorVecA_eq.trans hψ.spinorVecA_eq.symm,
     hφ.spinorVecB_eq.trans hψ.spinorVecB_eq.symm,
     hφ.spinorVecC_eq.trans hψ.spinorVecC_eq.symm⟩

/-- Pointwise spinor reconstruction: every frame pair `(ν₁ s, ν₂ s) ∈ Δ₁` with `ν₁ s ∈ S₁²`,
`ν₂ s ∈ H₀²`, and future-directed `0 < ν₂ s 0` admits a unit representing spinor. -/
theorem exists_unit_spinor_representsSpacelikeFrameAt {ν₁ ν₂ : ℝ → Fin 3 → ℝ} {s : ℝ}
    (h1 : ν₁ s ∈ deSitter2) (h2 : ν₂ s ∈ hyperbolic2) (h12 : minkowski3Inner (ν₁ s) (ν₂ s) = 0)
    (hpos : 0 < ν₂ s 0) :
    ∃ η : HypSpinor, RepresentsSpacelikeFrameAt ν₁ ν₂ (fun _ ↦ η) s := by
  obtain ⟨η, hn, hA, hB, _⟩ := exists_unit_spinor_of_mem_delta1 h1 h2 h12 hpos
  exact ⟨η, (representsSpacelikeFrameAt_iff_spinorVec_ab ν₁ ν₂ _ s).mpr ⟨hA, hB, hn⟩⟩

/-- Every unit spinor curve `φ` represents its own induced frame
`(spinorVecA ∘ φ, spinorVecB ∘ φ)`. -/
theorem representsSpacelikeFrameAt_spinorVec {φ : ℝ → HypSpinor} {s : ℝ}
    (hn : spinorNormSq (φ s) = 1) :
    RepresentsSpacelikeFrameAt (fun r ↦ spinorVecA (φ r)) (fun r ↦ spinorVecB (φ r)) φ s :=
  (representsSpacelikeFrameAt_iff_spinorVec_ab _ _ φ s).mpr ⟨rfl, rfl, hn⟩

/-- Hyperbolic half-angle lift: if `Υ` represents the adapted frame `(ν̆₁, ν̆₂)` at `s`, then
`fun r ↦ hypExp (Θ r / 2) • Υ r` represents the original frame `(ν₁, ν₂)` at `s`. -/
theorem representsSpacelikeFrameAt_hypExp_half_smul {ν₁ ν₂ : ℝ → Fin 3 → ℝ} {Θ : ℝ → ℝ}
    {Υ : ℝ → HypSpinor} {s : ℝ}
    (hΥ : RepresentsSpacelikeFrameAt (spacelikeAdaptedNu1 ν₁ ν₂ Θ)
      (spacelikeAdaptedNu2 ν₁ ν₂ Θ) Υ s) :
    RepresentsSpacelikeFrameAt ν₁ ν₂ (fun r ↦ hypExp (Θ r / 2) • Υ r) s := by
  rw [representsSpacelikeFrameAt_iff_spinorVec_ab]
  exact ⟨by rw [spinorVecA_hypExp_smul, hΥ.spinorVecA_eq, hΥ.spinorVecB_eq,
      spacelikeAdapted_nu1_inv],
    by rw [spinorVecB_hypExp_smul, hΥ.spinorVecA_eq, hΥ.spinorVecB_eq, spacelikeAdapted_nu2_inv],
    by rw [spinorNormSq_smul, norm_hypExp, one_mul, hΥ.spinorNormSq_eq_one]⟩

end Representation

/-! ### 3. Single Spinor Equation for Spacelike Framed Curves and Converse -/

section SingleSpinorODE

private theorem spacelike_spinor_deriv_of_nu_deriv {I : Set ℝ} (hI : UniqueDiffOn ℝ I)
    {u₁ u₂ : ℝ → Fin 3 → ℝ} {φ : ℝ → HypSpinor} {φ' : HypSpinor} {a₁ a₂ a₃ s : ℝ}
    (hφ : RepresentsSpacelikeFrameOn I u₁ u₂ φ)
    (h1 : HasDerivAt u₁ (a₂ • spacelikeMu u₁ u₂ s + a₁ • u₂ s) s)
    (h2 : HasDerivAt u₂ (a₃ • spacelikeMu u₁ u₂ s + a₁ • u₁ s) s)
    (hφ' : HasSpinorDerivAt φ φ' s) (hs : s ∈ I) :
    φ' = (2⁻¹ : ℝ) • ((hypJ * algebraMap ℝ HypNum a₁) • φ s -
      (algebraMap ℝ HypNum a₂ + hypJ * algebraMap ℝ HypNum a₃) • spinorMate (φ s)) := by
  have hsφ := hφ s hs
  have hunit : IsUnit (spinorHermInner (φ s) (φ s)) := hsφ.isUnit_spinorHermInner
  obtain ⟨⟨ξ, χ⟩, hdec, _⟩ := existsUnique_spinor_basis_expansion hunit φ'
  have heq_vec : ((2 : ℝ) • ξ - hypJ * algebraMap ℝ HypNum a₁) •
      (ofRealVec3 (u₁ s) + hypJ • ofRealVec3 (u₂ s)) =
      ((2 : ℝ) • χ + (algebraMap ℝ HypNum a₂ + hypJ * algebraMap ℝ HypNum a₃)) •
        ofRealVec3 (spacelikeMu u₁ u₂ s) := by
    funext i
    have hdL := hasHypDerivAt_ofRealVec3_add_hypJ_smul h1 h2 i
    have hdR := hasSpinorDerivAt_spinorBilin_self isSymm_minkowski3Pauli hφ' i
    have hd_eq := hasHypDerivAt_eq_of_eqOn hI hs hdL hdR fun r hr ↦
      congrFun (hφ r hr).1 i
    have hdR_exp : (2 : ℝ) • spinorBilin minkowski3Pauli (φ s) φ' i =
        ((2 : ℝ) • ξ) * (ofRealVec3 (u₁ s) + hypJ • ofRealVec3 (u₂ s)) i -
          ((2 : ℝ) • χ) * ofRealVec3 (spacelikeMu u₁ u₂ s) i := by
      rw [hdec, spinorBilin_add_right, spinorBilin_smul_right, spinorBilin_smul_right,
        spinorBilin_minkowski3Pauli_comm (φ s) (spinorMate (φ s)),
        ← hsφ.1, hsφ.2.1]
      simp only [Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul]
      simp only [Algebra.smul_def]
      ring
    have hdL_exp : algebraMap ℝ HypNum ((a₂ • spacelikeMu u₁ u₂ s + a₁ • u₂ s) i) +
        hypJ * algebraMap ℝ HypNum ((a₃ • spacelikeMu u₁ u₂ s + a₁ • u₁ s) i) =
        (hypJ * algebraMap ℝ HypNum a₁) * (ofRealVec3 (u₁ s) + hypJ • ofRealVec3 (u₂ s)) i +
          (algebraMap ℝ HypNum a₂ + hypJ * algebraMap ℝ HypNum a₃) *
            ofRealVec3 (spacelikeMu u₁ u₂ s) i := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul, ofRealVec3_apply]
      have hj : hypJ * hypJ = 1 := hypJ_mul_hypJ
      linear_combination (-(algebraMap ℝ HypNum a₁ * algebraMap ℝ HypNum (u₂ s i))) * hj
    rw [hd_eq, hdR_exp] at hdL_exp
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hdL_exp ⊢
    simp only [Algebra.smul_def] at hdL_exp ⊢
    linear_combination hdL_exp
  have h11 : minkowski3Inner (u₁ s) (u₁ s) = 1 := mem_deSitter2_iff.mp hsφ.nu1_mem_deSitter2
  have h12 : minkowski3Inner (u₁ s) (u₂ s) = 0 := hsφ.minkowski3Inner_nu1_nu2
  have h13 : minkowski3Inner (u₁ s) (spacelikeMu u₁ u₂ s) = 0 := by
    rw [minkowski3Inner_comm]; exact signedInner_spacelikeMu_nu1 u₁ u₂ s
  have h23 : minkowski3Inner (u₂ s) (spacelikeMu u₁ u₂ s) = 0 := by
    rw [minkowski3Inner_comm]; exact signedInner_spacelikeMu_nu2 u₁ u₂ s
  have h33 : minkowski3Inner (spacelikeMu u₁ u₂ s) (spacelikeMu u₁ u₂ s) = 1 :=
    mem_deSitter2_iff.mp hsφ.mu_mem_deSitter2
  obtain ⟨hα0, hβ0⟩ := linear_extract_from_triad h11 h12 h13 h23 h33 heq_vec
  have hξ : ξ = (2⁻¹ : ℝ) • (hypJ * algebraMap ℝ HypNum a₁) := by
    apply hyp_two_cancel_local
    rw [smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul]
    exact sub_eq_zero.mp hα0
  have hχ : χ = -(2⁻¹ : ℝ) • (algebraMap ℝ HypNum a₂ + hypJ * algebraMap ℝ HypNum a₃) := by
    apply hyp_two_cancel_local
    rw [smul_smul, mul_neg, mul_inv_cancel₀ two_ne_zero, neg_one_smul]
    exact eq_neg_of_add_eq_zero_left hβ0
  dsimp only at hdec
  rw [hdec, hξ, hχ, smul_assoc, smul_assoc, neg_smul, ← sub_eq_add_neg, ← smul_sub]

/-- Single spinor differential equation for a spacelike framed curve represented by `φ`:
`φ'(s) = (1/2) (j l₁(s) φ(s) - (l₂(s) + j l₃(s)) φ̂(s))`. -/
theorem spacelike_spinor_deriv_eq {I : Set ℝ} (hI : UniqueDiffOn ℝ I)
    {ν₁ ν₂ : ℝ → Fin 3 → ℝ} {l₁ l₂ l₃ : ℝ → ℝ} {φ : ℝ → HypSpinor} {φ' : HypSpinor} {s : ℝ}
    (hf : HasSpacelikeFrenetOn I ν₁ ν₂ l₁ l₂ l₃)
    (hφ : RepresentsSpacelikeFrameOn I ν₁ ν₂ φ)
    (hφ' : HasSpinorDerivAt φ φ' s) (hs : s ∈ I) :
    φ' = (2⁻¹ : ℝ) • ((hypJ * algebraMap ℝ HypNum (l₁ s)) • φ s -
      (algebraMap ℝ HypNum (l₂ s) + hypJ * algebraMap ℝ HypNum (l₃ s)) • spinorMate (φ s)) :=
  spacelike_spinor_deriv_of_nu_deriv hI hφ (hf s hs).2.1 (hf s hs).2.2 hφ' hs

/-- Single spinor differential equation stated directly from `IsSpacelikeFramedCurveOn` using the
canonical Frenet curvatures (`δ = 1`). -/
theorem spacelike_spinor_deriv_eq_of_isSpacelikeFramedCurveOn {I : Set ℝ} (hI : UniqueDiffOn ℝ I)
    {γ ν₁ ν₂ : ℝ → Fin 3 → ℝ} {φ : ℝ → HypSpinor} {φ' : HypSpinor} {s : ℝ}
    (hγ : IsSpacelikeFramedCurveOn I γ ν₁ ν₂) (hφ : RepresentsSpacelikeFrameOn I ν₁ ν₂ φ)
    (hφ' : HasSpinorDerivAt φ φ' s) (hs : s ∈ I) :
    φ' = (2⁻¹ : ℝ) • ((hypJ * algebraMap ℝ HypNum (-minkowski3Inner (deriv ν₁ s) (ν₂ s))) •
        φ s -
      (algebraMap ℝ HypNum (minkowski3Inner (deriv ν₁ s) (spacelikeMu ν₁ ν₂ s)) +
        hypJ * algebraMap ℝ HypNum (minkowski3Inner (deriv ν₂ s) (spacelikeMu ν₁ ν₂ s))) •
          spinorMate (φ s)) := by
  have hf := hasSpacelikeFrenetOn_of_isSpacelikeFramedCurveOn hI hγ
  have heq := spacelike_spinor_deriv_eq hI hf hφ hφ' hs
  rwa [(hφ s hs).spacelikeDelta_eq_one, neg_one_mul] at heq

/-- Along any solution of the spinor differential equation, the derivative of `spinorNormSq (φ s)`
is `0`. -/
theorem hasDerivAt_spinorNormSq_of_spinorDeriv {φ : ℝ → HypSpinor} {φ' : HypSpinor} {a : ℝ}
    {c : HypNum} {s : ℝ} (hφ' : HasSpinorDerivAt φ φ' s)
    (hode : φ' = (2⁻¹ : ℝ) • ((hypJ * algebraMap ℝ HypNum a) • φ s - c • spinorMate (φ s))) :
    HasDerivAt (fun r ↦ spinorNormSq (φ r)) 0 s := by
  have hd := (hasSpinorDerivAt_spinorHermInner hφ' hφ').1
  have hfn : (fun r ↦ (spinorHermInner (φ r) (φ r)).re) = fun r ↦ spinorNormSq (φ r) := by
    funext r; rw [spinorHermInner_self, QuadraticAlgebra.algebraMap_re]
  rw [hfn] at hd
  refine hd.congr_deriv ?_
  have hsubL : ∀ η₁ η₂ ψ : HypSpinor,
      spinorHermInner (η₁ - η₂) ψ = spinorHermInner η₁ ψ - spinorHermInner η₂ ψ := by
    intro η₁ η₂ ψ
    rw [sub_eq_add_neg, spinorHermInner_add_left, ← neg_one_smul ℝ η₂,
      spinorHermInner_smul_real_left, neg_one_smul, sub_eq_add_neg]
  have hsubR : ∀ η ψ₁ ψ₂ : HypSpinor,
      spinorHermInner η (ψ₁ - ψ₂) = spinorHermInner η ψ₁ - spinorHermInner η ψ₂ := by
    intro η ψ₁ ψ₂
    rw [sub_eq_add_neg, spinorHermInner_add_right, ← neg_one_smul ℝ ψ₂,
      spinorHermInner_smul_real_right, neg_one_smul, sub_eq_add_neg]
  have hstar : star (algebraMap ℝ HypNum a) = algebraMap ℝ HypNum a := by ext <;> simp
  have hsum : spinorHermInner φ' (φ s) + spinorHermInner (φ s) φ' = 0 := by
    rw [hode, spinorHermInner_smul_real_left, spinorHermInner_smul_real_right, hsubL, hsubR,
      spinorHermInner_smul_left, spinorHermInner_smul_left, spinorHermInner_smul_right,
      spinorHermInner_smul_right, spinorHermInner_spinorMate_self, spinorHermInner_self_spinorMate,
      mul_zero, mul_zero, sub_zero, sub_zero, star_mul, star_hypJ, hstar]
    simp only [Algebra.smul_def]; ring
  rw [hsum, QuadraticAlgebra.re_zero]

/-- On a preconnected set `I`, a spinor curve solving the spinor ODE with `spinorNormSq (φ s₀) = 1`
at one point `s₀ ∈ I` has constant unit norm² everywhere on `I`. -/
theorem spinorNormSq_eq_one_on_of_spinorDeriv {I : Set ℝ} (hI : IsPreconnected I)
    {φ : ℝ → HypSpinor} {l₁ l₂ l₃ : ℝ → ℝ} {s₀ : ℝ} (hs₀ : s₀ ∈ I)
    (h0 : spinorNormSq (φ s₀) = 1)
    (hode : ∀ s ∈ I, HasSpinorDerivAt φ
      ((2⁻¹ : ℝ) • ((hypJ * algebraMap ℝ HypNum (l₁ s)) • φ s -
        (algebraMap ℝ HypNum (l₂ s) + hypJ * algebraMap ℝ HypNum (l₃ s)) •
          spinorMate (φ s))) s) :
    ∀ s ∈ I, spinorNormSq (φ s) = 1 := fun s hs ↦ by
  rw [← h0]
  exact isConst_of_hasDerivAt_zero_on hI
    (fun r hr ↦ hasDerivAt_spinorNormSq_of_spinorDeriv (hode r hr) rfl) hs₀ hs

/-- Converse of the single spinor differential equation: a unit spinor curve satisfying the ODE
generates a spacelike moving frame `(spinorVecA ∘ φ, spinorVecB ∘ φ)` satisfying
`HasSpacelikeFrenetOn I _ _ l₁ l₂ l₃`. -/
theorem hasSpacelikeFrenetOn_of_spacelike_spinor_deriv {I : Set ℝ} {φ : ℝ → HypSpinor}
    {l₁ l₂ l₃ : ℝ → ℝ} (hn : ∀ s ∈ I, spinorNormSq (φ s) = 1)
    (hode : ∀ s ∈ I, HasSpinorDerivAt φ
      ((2⁻¹ : ℝ) • ((hypJ * algebraMap ℝ HypNum (l₁ s)) • φ s -
        (algebraMap ℝ HypNum (l₂ s) + hypJ * algebraMap ℝ HypNum (l₃ s)) •
          spinorMate (φ s))) s) :
    RepresentsSpacelikeFrameOn I (fun s ↦ spinorVecA (φ s)) (fun s ↦ spinorVecB (φ s)) φ ∧
      HasSpacelikeFrenetOn I (fun s ↦ spinorVecA (φ s)) (fun s ↦ spinorVecB (φ s)) l₁ l₂ l₃ := by
  let ν₁ : ℝ → Fin 3 → ℝ := fun s ↦ spinorVecA (φ s)
  let ν₂ : ℝ → Fin 3 → ℝ := fun s ↦ spinorVecB (φ s)
  have hrep : RepresentsSpacelikeFrameOn I ν₁ ν₂ φ :=
    fun s hs ↦ representsSpacelikeFrameAt_spinorVec (hn s hs)
  refine ⟨hrep, fun s hs ↦ ?_⟩
  have hφ' := hode s hs
  have hsφ := hrep s hs
  have hd_bilin : ∀ i : Fin 3,
      HasHypDerivAt (fun r ↦ spinorBilin minkowski3Pauli (φ r) (φ r) i)
        (algebraMap ℝ HypNum ((l₂ s • spacelikeMu ν₁ ν₂ s + l₁ s • ν₂ s) i) +
          hypJ * algebraMap ℝ HypNum ((l₃ s • spacelikeMu ν₁ ν₂ s + l₁ s • ν₁ s) i)) s :=
    fun i ↦ (hasSpinorDerivAt_spinorBilin_self isSymm_minkowski3Pauli hφ' i).congr_deriv <| by
      have hmu_bilin : spinorBilin minkowski3Pauli (spinorMate (φ s)) (φ s) =
          -ofRealVec3 (spacelikeMu ν₁ ν₂ s) := by rw [hsφ.2.1, neg_neg]
      rw [spinorBilin_smul_real_right, Pi.smul_apply, smul_smul, mul_inv_cancel₀ two_ne_zero,
        one_smul, sub_eq_add_neg, spinorBilin_add_right, spinorBilin_neg_right,
        spinorBilin_smul_right, spinorBilin_smul_right,
        spinorBilin_minkowski3Pauli_comm (φ s) (spinorMate (φ s)), ← hsφ.1, hmu_bilin]
      simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, ofRealVec3_apply, smul_eq_mul,
        map_add, map_mul]
      have hj : hypJ ^ 2 = 1 := hypJ_sq
      linear_combination (algebraMap ℝ HypNum (l₁ s) * algebraMap ℝ HypNum (ν₂ s i)) * hj
  have h1 : HasDerivAt ν₁ (l₂ s • spacelikeMu ν₁ ν₂ s + l₁ s • ν₂ s) s :=
    hasDerivAt_pi.mpr fun i ↦ by
      have hre := (hd_bilin i).1
      simpa [ν₁, spinorVecA_def, reVec3_apply, hypJ_def] using hre
  have h2 : HasDerivAt ν₂ (l₃ s • spacelikeMu ν₁ ν₂ s + l₁ s • ν₁ s) s :=
    hasDerivAt_pi.mpr fun i ↦ by
      have him := (hd_bilin i).2
      simpa [ν₂, spinorVecB_def, imVec3_apply, hypJ_def] using him
  have hm : HasDerivAt (spacelikeMu ν₁ ν₂)
      (-(spacelikeDelta ν₁ s * l₂ s) • ν₁ s + (spacelikeDelta ν₁ s * l₃ s) • ν₂ s) s := by
    refine (hasDerivAt_minkowski3Cross h1 h2).congr_deriv ?_
    have hδ : minkowski3Inner (ν₁ s) (ν₁ s) = 1 := mem_deSitter2_iff.mp hsφ.nu1_mem_deSitter2
    have h22 : minkowski3Inner (ν₂ s) (ν₂ s) = -1 := mem_hyperbolic2_iff.mp hsφ.nu2_mem_hyperbolic2
    have h12 : minkowski3Inner (ν₁ s) (ν₂ s) = 0 := hsφ.minkowski3Inner_nu1_nu2
    have hδ' : spacelikeDelta ν₁ s = 1 := hsφ.spacelikeDelta_eq_one
    have hmu_def : spacelikeMu ν₁ ν₂ s = minkowski3Cross (ν₁ s) (ν₂ s) := rfl
    change minkowski3Cross (l₂ s • spacelikeMu ν₁ ν₂ s + l₁ s • ν₂ s) (ν₂ s) +
        minkowski3Cross (ν₁ s) (l₃ s • spacelikeMu ν₁ ν₂ s + l₁ s • ν₁ s) = _
    rw [minkowski3Cross_add_left, minkowski3Cross_add_right, minkowski3Cross_smul_left,
      minkowski3Cross_smul_left, minkowski3Cross_smul_right, minkowski3Cross_smul_right,
      minkowski3Cross_self, minkowski3Cross_self, smul_zero, add_zero, add_zero, hmu_def,
      minkowski3Cross_minkowski3Cross_left, minkowski3Cross_minkowski3Cross_right, h22, h12,
      hδ, hδ']
    module
  exact ⟨hm, h1, h2⟩

/-- Preconnected converse of the single spinor ODE: assuming `spinorNormSq (φ s₀) = 1` at a single
basepoint `s₀ ∈ I` on a preconnected set `I` gives unit norm², spinor representation, and
`HasSpacelikeFrenetOn` everywhere on `I`. -/
theorem hasSpacelikeFrenetOn_of_spacelike_spinor_deriv_preconnected {I : Set ℝ}
    (hI : IsPreconnected I) {φ : ℝ → HypSpinor} {l₁ l₂ l₃ : ℝ → ℝ} {s₀ : ℝ} (hs₀ : s₀ ∈ I)
    (h0 : spinorNormSq (φ s₀) = 1)
    (hode : ∀ s ∈ I, HasSpinorDerivAt φ
      ((2⁻¹ : ℝ) • ((hypJ * algebraMap ℝ HypNum (l₁ s)) • φ s -
        (algebraMap ℝ HypNum (l₂ s) + hypJ * algebraMap ℝ HypNum (l₃ s)) •
          spinorMate (φ s))) s) :
    RepresentsSpacelikeFrameOn I (fun s ↦ spinorVecA (φ s)) (fun s ↦ spinorVecB (φ s)) φ ∧
      HasSpacelikeFrenetOn I (fun s ↦ spinorVecA (φ s)) (fun s ↦ spinorVecB (φ s)) l₁ l₂ l₃ :=
  hasSpacelikeFrenetOn_of_spacelike_spinor_deriv
    (spinorNormSq_eq_one_on_of_spinorDeriv hI hs₀ h0 hode) hode

end SingleSpinorODE

/-! ### 4. Vector Formulas and Explicit Spinor Components -/

section VectorFormulas

private theorem frame_vectors_of_spinorBilin_star {σ : Fin 3 → Matrix (Fin 2) (Fin 2) HypNum}
    (hstar : ∀ η : HypSpinor, ∀ i : Fin 3,
      star (spinorBilin σ η η i) = -spinorBilin σ (spinorMate η) (spinorMate η) i)
    {u v w : Fin 3 → ℝ} {η : HypSpinor}
    (h12 : ofRealVec3 u + hypJ • ofRealVec3 v = spinorBilin σ η η)
    (hw : ofRealVec3 w = -spinorBilin σ (spinorMate η) η) :
    ofRealVec3 w = -spinorBilin σ (spinorMate η) η ∧
      ofRealVec3 u = (2⁻¹ : ℝ) • (spinorBilin σ η η -
        spinorBilin σ (spinorMate η) (spinorMate η)) ∧
      ofRealVec3 v = (2⁻¹ : ℝ) • (hypJ • (spinorBilin σ η η +
        spinorBilin σ (spinorMate η) (spinorMate η))) := by
  refine ⟨hw, ?_, ?_⟩ <;> funext i
  · have hi := congrArg QuadraticAlgebra.re (congrFun h12 i)
    simp only [Pi.add_apply, Pi.smul_apply, ofRealVec3_apply, smul_eq_mul,
      QuadraticAlgebra.re_add, QuadraticAlgebra.algebraMap_re, QuadraticAlgebra.re_mul,
      re_hypJ, im_hypJ, QuadraticAlgebra.algebraMap_im, zero_mul, mul_zero, add_zero] at hi
    rw [ofRealVec3_apply, hi, algebraMap_re_eq_half_add_star, Pi.smul_apply, Pi.sub_apply,
      show spinorBilin σ (spinorMate η) (spinorMate η) i = -star (spinorBilin σ η η i) by
        rw [hstar η i, neg_neg], sub_neg_eq_add]
  · have hi := congrArg QuadraticAlgebra.im (congrFun h12 i)
    simp only [Pi.add_apply, Pi.smul_apply, ofRealVec3_apply, smul_eq_mul,
      QuadraticAlgebra.im_add, QuadraticAlgebra.algebraMap_im, QuadraticAlgebra.im_mul,
      re_hypJ, im_hypJ, QuadraticAlgebra.algebraMap_re, zero_mul, add_zero, one_mul,
      zero_add] at hi
    rw [ofRealVec3_apply, hi, algebraMap_im_eq_half_hypJ_mul_sub_star, Pi.smul_apply,
      Pi.smul_apply, Pi.add_apply, smul_eq_mul,
      show spinorBilin σ (spinorMate η) (spinorMate η) i = -star (spinorBilin σ η η i) by
        rw [hstar η i, neg_neg], ← sub_eq_add_neg]

/-- Spinor bilinear reconstruction formulas for `(μ, ν₁, ν₂)` under `minkowski3Pauli`. -/
theorem spacelike_frame_vectors_of_spinor {ν₁ ν₂ : ℝ → Fin 3 → ℝ} {φ : ℝ → HypSpinor} {s : ℝ}
    (hφ : RepresentsSpacelikeFrameAt ν₁ ν₂ φ s) :
    ofRealVec3 (spacelikeMu ν₁ ν₂ s) = -spinorBilin minkowski3Pauli (spinorMate (φ s)) (φ s) ∧
      ofRealVec3 (ν₁ s) = (2⁻¹ : ℝ) • (spinorBilin minkowski3Pauli (φ s) (φ s) -
        spinorBilin minkowski3Pauli (spinorMate (φ s)) (spinorMate (φ s))) ∧
      ofRealVec3 (ν₂ s) = (2⁻¹ : ℝ) • (hypJ • (spinorBilin minkowski3Pauli (φ s) (φ s) +
        spinorBilin minkowski3Pauli (spinorMate (φ s)) (spinorMate (φ s)))) :=
  frame_vectors_of_spinorBilin_star (fun η ↦ star_spinorBilin_minkowski3Pauli η η) hφ.1 hφ.2.1

/-- Spinor bilinear reconstruction formulas for `printedPauli`. -/
theorem printed_frame_vectors_of_spinor {u v w : Fin 3 → ℝ} {η : HypSpinor}
    (h12 : ofRealVec3 u + hypJ • ofRealVec3 v = spinorBilin printedPauli η η)
    (hw : ofRealVec3 w = -spinorBilin printedPauli (spinorMate η) η) :
    ofRealVec3 w = -spinorBilin printedPauli (spinorMate η) η ∧
      ofRealVec3 u = (2⁻¹ : ℝ) • (spinorBilin printedPauli η η -
        spinorBilin printedPauli (spinorMate η) (spinorMate η)) ∧
      ofRealVec3 v = (2⁻¹ : ℝ) • (hypJ • (spinorBilin printedPauli η η +
        spinorBilin printedPauli (spinorMate η) (spinorMate η))) :=
  frame_vectors_of_spinorBilin_star (fun η ↦ star_spinorBilin_printedPauli η η) h12 hw

/-- Explicit hyperbolic-component formulas for `(ν₁ s, ν₂ s, spacelikeMu ν₁ ν₂ s)` in terms of
`φ s 0`, `φ s 1`, and their conjugates under `minkowski3Pauli`. -/
theorem spacelike_frame_components_of_spinor {ν₁ ν₂ : ℝ → Fin 3 → ℝ} {φ : ℝ → HypSpinor} {s : ℝ}
    (hφ : RepresentsSpacelikeFrameAt ν₁ ν₂ φ s) :
    let a := φ s 0; let b := φ s 1
    ofRealVec3 (ν₁ s) = (2⁻¹ : ℝ) •
        ![hypJ * (a ^ 2 + b ^ 2 - star a ^ 2 - star b ^ 2),
          a ^ 2 - b ^ 2 + star a ^ 2 - star b ^ 2, 2 * (a * b + star a * star b)] ∧
      ofRealVec3 (ν₂ s) = (2⁻¹ : ℝ) • (hypJ •
        ![hypJ * (a ^ 2 + b ^ 2 + star a ^ 2 + star b ^ 2),
          a ^ 2 - b ^ 2 - star a ^ 2 + star b ^ 2, 2 * (a * b - star a * star b)]) ∧
      ofRealVec3 (spacelikeMu ν₁ ν₂ s) =
        ![hypJ * (a * star b - star a * b), a * star b + star a * b,
          algebraMap ℝ HypNum (QuadraticAlgebra.norm b - QuadraticAlgebra.norm a)] := by
  intro a b; obtain ⟨hmu, hnu1, hnu2⟩ := spacelike_frame_vectors_of_spinor hφ
  refine ⟨?_, ?_, by rw [hmu, neg_spinorBilin_minkowski3Pauli_spinorMate_self]⟩
  · rw [hnu1, spinorBilin_minkowski3Pauli_self, spinorBilin_minkowski3Pauli_self]
    congr 1; funext i; fin_cases i <;> (dsimp [a, b]; simp; ring)
  · rw [hnu2, spinorBilin_minkowski3Pauli_self, spinorBilin_minkowski3Pauli_self]
    congr 2; funext i; fin_cases i <;> (dsimp [a, b]; simp; ring)

/-- Explicit hyperbolic-component formulas for `printedPauli`. -/
theorem printed_frame_components_of_spinor {u v w : Fin 3 → ℝ} {η : HypSpinor}
    (h12 : ofRealVec3 u + hypJ • ofRealVec3 v = spinorBilin printedPauli η η)
    (hw : ofRealVec3 w = -spinorBilin printedPauli (spinorMate η) η) :
    let a := η 0; let b := η 1
    ofRealVec3 u = (2⁻¹ : ℝ) •
        ![a ^ 2 - b ^ 2 + star a ^ 2 - star b ^ 2,
          hypJ * (a ^ 2 + b ^ 2 - star a ^ 2 - star b ^ 2), -(2 * (a * b + star a * star b))] ∧
      ofRealVec3 v = (2⁻¹ : ℝ) • (hypJ •
        ![a ^ 2 - b ^ 2 - star a ^ 2 + star b ^ 2,
          hypJ * (a ^ 2 + b ^ 2 + star a ^ 2 + star b ^ 2), 2 * (star a * star b - a * b)]) ∧
      ofRealVec3 w =
        ![a * star b + star a * b, hypJ * (a * star b - star a * b),
          algebraMap ℝ HypNum (QuadraticAlgebra.norm a - QuadraticAlgebra.norm b)] := by
  intro a b; obtain ⟨hw', hu', hv'⟩ := printed_frame_vectors_of_spinor h12 hw
  refine ⟨?_, ?_, by rw [hw', neg_spinorBilin_printedPauli_spinorMate_self]⟩
  · rw [hu', spinorBilin_printedPauli_self, spinorBilin_printedPauli_self]
    congr 1; funext i; fin_cases i <;> (dsimp [a, b]; simp; ring)
  · rw [hv', spinorBilin_printedPauli_self, spinorBilin_printedPauli_self]
    congr 2; funext i; fin_cases i <;> (dsimp [a, b]; simp; ring)

end VectorFormulas

/-! ### 5. Adapted Frame Spinor Equations and Spinor Relations -/

section AdaptedSpinor

/-- General spinor differential equation for `Υ` representing the hyperbolically rotated frame
`(spacelikeAdaptedNu1 ν₁ ν₂ Θ, spacelikeAdaptedNu2 ν₁ ν₂ Θ)` in terms of original curvatures
`(l₁, l₂, l₃)` and `Θ`. -/
theorem spacelike_adapted_spinor_deriv_eq {I : Set ℝ} (hI : UniqueDiffOn ℝ I)
    {ν₁ ν₂ : ℝ → Fin 3 → ℝ} {l₁ l₂ l₃ Θ : ℝ → ℝ} {Υ : ℝ → HypSpinor} {Υ' : HypSpinor}
    {s : ℝ} (hf : HasSpacelikeFrenetOn I ν₁ ν₂ l₁ l₂ l₃) (hΘ : DifferentiableAt ℝ Θ s)
    (hΥ : RepresentsSpacelikeFrameOn I (spacelikeAdaptedNu1 ν₁ ν₂ Θ)
      (spacelikeAdaptedNu2 ν₁ ν₂ Θ) Υ)
    (hΥ' : HasSpinorDerivAt Υ Υ' s) (hs : s ∈ I) :
    Υ' = (2⁻¹ : ℝ) • ((hypJ * algebraMap ℝ HypNum (-deriv Θ s + l₁ s)) • Υ s -
      (algebraMap ℝ HypNum (spacelikeBishopL2 l₂ l₃ Θ s) +
        hypJ * algebraMap ℝ HypNum (spacelikeBishopL3 l₂ l₃ Θ s)) • spinorMate (Υ s)) := by
  have hmu := spacelikeMu_spacelikeAdapted ν₁ ν₂ Θ s
  exact spacelike_spinor_deriv_of_nu_deriv hI hΥ
    ((hasDerivAt_spacelikeAdaptedNu1 hΘ.hasDerivAt (hf s hs).2.1 (hf s hs).2.2).congr_deriv
      (by rw [hmu, spacelikeAdaptedNu2_apply]; module))
    ((hasDerivAt_spacelikeAdaptedNu2 hΘ.hasDerivAt (hf s hs).2.1 (hf s hs).2.2).congr_deriv
      (by rw [hmu, spacelikeAdaptedNu1_apply]; module)) hΥ' hs

/-- Bishop-type adapted spinor equation: when `HasDerivAt Θ (l₁ s) s`,
`Υ' = -(1/2) (l̆₂ + j l̆₃) Υ̂`. -/
theorem spacelike_adapted_bishop_spinor_deriv_eq {I : Set ℝ} (hI : UniqueDiffOn ℝ I)
    {ν₁ ν₂ : ℝ → Fin 3 → ℝ} {l₁ l₂ l₃ Θ : ℝ → ℝ} {Υ : ℝ → HypSpinor} {Υ' : HypSpinor}
    {s : ℝ} (hf : HasSpacelikeFrenetOn I ν₁ ν₂ l₁ l₂ l₃) (hΘ : HasDerivAt Θ (l₁ s) s)
    (hΥ : RepresentsSpacelikeFrameOn I (spacelikeAdaptedNu1 ν₁ ν₂ Θ)
      (spacelikeAdaptedNu2 ν₁ ν₂ Θ) Υ)
    (hΥ' : HasSpinorDerivAt Υ Υ' s) (hs : s ∈ I) :
    Υ' = -(2⁻¹ : ℝ) • ((algebraMap ℝ HypNum (spacelikeBishopL2 l₂ l₃ Θ s) +
      hypJ * algebraMap ℝ HypNum (spacelikeBishopL3 l₂ l₃ Θ s)) • spinorMate (Υ s)) := by
  have heq := spacelike_adapted_spinor_deriv_eq hI hf hΘ.differentiableAt hΥ hΥ' hs
  rw [hΘ.deriv, neg_add_cancel, map_zero, mul_zero, zero_smul, zero_sub, smul_neg] at heq
  simpa only [neg_smul] using heq

/-- Explicit hyperbolic-function expansion of the Bishop-type adapted spinor equation. -/
theorem spacelike_adapted_bishop_spinor_deriv_expanded {I : Set ℝ} (hI : UniqueDiffOn ℝ I)
    {ν₁ ν₂ : ℝ → Fin 3 → ℝ} {l₁ l₂ l₃ Θ : ℝ → ℝ} {Υ : ℝ → HypSpinor} {Υ' : HypSpinor}
    {s : ℝ} (hf : HasSpacelikeFrenetOn I ν₁ ν₂ l₁ l₂ l₃) (hΘ : HasDerivAt Θ (l₁ s) s)
    (hΥ : RepresentsSpacelikeFrameOn I (spacelikeAdaptedNu1 ν₁ ν₂ Θ)
      (spacelikeAdaptedNu2 ν₁ ν₂ Θ) Υ)
    (hΥ' : HasSpinorDerivAt Υ Υ' s) (hs : s ∈ I) :
    Υ' = -(2⁻¹ : ℝ) • ((algebraMap ℝ HypNum (l₂ s * Real.cosh (Θ s) - l₃ s * Real.sinh (Θ s)) +
      hypJ * algebraMap ℝ HypNum (-l₂ s * Real.sinh (Θ s) + l₃ s * Real.cosh (Θ s))) •
        spinorMate (Υ s)) := by
  have heq := spacelike_adapted_bishop_spinor_deriv_eq hI hf hΘ hΥ hΥ' hs
  rw [spacelikeBishopL2_apply, spacelikeBishopL3_apply, mul_comm (Real.cosh (Θ s)) (l₂ s),
    mul_comm (Real.sinh (Θ s)) (l₃ s),
    show -Real.sinh (Θ s) * l₂ s + Real.cosh (Θ s) * l₃ s =
      -l₂ s * Real.sinh (Θ s) + l₃ s * Real.cosh (Θ s) by ring] at heq; exact heq

/-- Frenet--Serret-type adapted spinor equation directly from `HasSpacelikeFrenetOn` with
curvatures `(q, p, 0)`. -/
theorem spacelike_adapted_frenet_spinor_deriv_eq_of_frenet {I : Set ℝ} (hI : UniqueDiffOn ℝ I)
    {ν₁ ν₂ : ℝ → Fin 3 → ℝ} {q p : ℝ → ℝ} {Υ : ℝ → HypSpinor} {Υ' : HypSpinor} {s : ℝ}
    (hf : HasSpacelikeFrenetOn I ν₁ ν₂ q p 0) (hΥ : RepresentsSpacelikeFrameOn I ν₁ ν₂ Υ)
    (hΥ' : HasSpinorDerivAt Υ Υ' s) (hs : s ∈ I) :
    Υ' = (2⁻¹ : ℝ) • ((hypJ * algebraMap ℝ HypNum (q s)) • Υ s -
      algebraMap ℝ HypNum (p s) • spinorMate (Υ s)) := by
  simpa only [Pi.zero_apply, map_zero, mul_zero, add_zero] using
    spacelike_spinor_deriv_eq hI hf hΥ hΥ' hs

/-- Frenet--Serret-type adapted spinor equation from general curvatures `(l₁, l₂, l₃)` satisfying
`l₂ s = p s * cosh (Θ s)`, `l₃ s = p s * sinh (Θ s)`, and `q s = -deriv Θ s + l₁ s`. -/
theorem spacelike_adapted_frenet_spinor_deriv_eq {I : Set ℝ} (hI : UniqueDiffOn ℝ I)
    {ν₁ ν₂ : ℝ → Fin 3 → ℝ} {l₁ l₂ l₃ Θ p q : ℝ → ℝ} {Υ : ℝ → HypSpinor} {Υ' : HypSpinor}
    {s : ℝ} (hf : HasSpacelikeFrenetOn I ν₁ ν₂ l₁ l₂ l₃) (hΘ : DifferentiableAt ℝ Θ s)
    (hl2 : l₂ s = p s * Real.cosh (Θ s)) (hl3 : l₃ s = p s * Real.sinh (Θ s))
    (hq : q s = -deriv Θ s + l₁ s)
    (hΥ : RepresentsSpacelikeFrameOn I (spacelikeAdaptedNu1 ν₁ ν₂ Θ)
      (spacelikeAdaptedNu2 ν₁ ν₂ Θ) Υ)
    (hΥ' : HasSpinorDerivAt Υ Υ' s) (hs : s ∈ I) :
    Υ' = (2⁻¹ : ℝ) • ((hypJ * algebraMap ℝ HypNum (q s)) • Υ s -
      algebraMap ℝ HypNum (p s) • spinorMate (Υ s)) := by
  have hbl2 : spacelikeBishopL2 l₂ l₃ Θ s = p s := by
    rw [spacelikeBishopL2_apply, hl2, hl3]; linear_combination p s * Real.cosh_sq_sub_sinh_sq (Θ s)
  have hbl3 : spacelikeBishopL3 l₂ l₃ Θ s = 0 := by rw [spacelikeBishopL3_apply, hl2, hl3]; ring
  have heq := spacelike_adapted_spinor_deriv_eq hI hf hΘ hΥ hΥ' hs
  rwa [← hq, hbl2, hbl3, map_zero, mul_zero, add_zero] at heq

/-- Norm-curvature form of the Frenet--Serret-type adapted spinor equation under `0 ≤ p s`:
`Υ' = (1/2) (j (-Θ' + l₁) Υ - ‖μ'‖ Υ̂)`. -/
theorem spacelike_adapted_frenet_spinor_deriv_norm {I : Set ℝ} (hI : UniqueDiffOn ℝ I)
    {ν₁ ν₂ : ℝ → Fin 3 → ℝ} {l₁ l₂ l₃ Θ p : ℝ → ℝ} {Υ : ℝ → HypSpinor} {Υ' : HypSpinor}
    {s : ℝ} (hf : HasSpacelikeFrenetOn I ν₁ ν₂ l₁ l₂ l₃) (hΘ : DifferentiableAt ℝ Θ s)
    (hl2 : l₂ s = p s * Real.cosh (Θ s)) (hl3 : l₃ s = p s * Real.sinh (Θ s)) (hp : 0 ≤ p s)
    (hΥ : RepresentsSpacelikeFrameOn I (spacelikeAdaptedNu1 ν₁ ν₂ Θ)
      (spacelikeAdaptedNu2 ν₁ ν₂ Θ) Υ)
    (hΥ' : HasSpinorDerivAt Υ Υ' s) (hs : s ∈ I) :
    Υ' = (2⁻¹ : ℝ) • ((hypJ * algebraMap ℝ HypNum (-deriv Θ s + l₁ s)) • Υ s -
      algebraMap ℝ HypNum (minkowski3Norm (deriv (spacelikeMu ν₁ ν₂) s)) • spinorMate (Υ s)) := by
  have hsΥ := hΥ s hs
  have had1 : signedInner (singleTimelikeSign 0) (spacelikeAdaptedNu1 ν₁ ν₂ Θ s)
      (spacelikeAdaptedNu1 ν₁ ν₂ Θ s) = 1 := by
    rw [← minkowski3Sign_def, ← minkowski3Inner_def]
    exact mem_deSitter2_iff.mp hsΥ.nu1_mem_deSitter2
  have had2 : signedInner (singleTimelikeSign 0) (spacelikeAdaptedNu2 ν₁ ν₂ Θ s)
      (spacelikeAdaptedNu2 ν₁ ν₂ Θ s) = -1 := by
    rw [← minkowski3Sign_def, ← minkowski3Inner_def]
    exact mem_hyperbolic2_iff.mp hsΥ.nu2_mem_hyperbolic2
  have had12 : signedInner (singleTimelikeSign 0) (spacelikeAdaptedNu1 ν₁ ν₂ Θ s)
      (spacelikeAdaptedNu2 ν₁ ν₂ Θ s) = 0 := by
    rw [← minkowski3Sign_def, ← minkowski3Inner_def]; exact hsΥ.minkowski3Inner_nu1_nu2
  have hδ1 : spacelikeDelta ν₁ s = 1 := by
    rw [spacelikeDelta_apply, ← spacelikeAdapted_nu1_inv ν₁ ν₂ Θ s,
      signedInner_linComb2 _ _ had12, had1, had2, mul_one, mul_neg_one, ← sq, ← sq,
      ← sub_eq_add_neg, Real.cosh_sq_sub_sinh_sq]
  have hmu_deriv : deriv (spacelikeMu ν₁ ν₂) s = -p s • spacelikeAdaptedNu1 ν₁ ν₂ Θ s := by
    rw [(hf s hs).1.deriv, hδ1, one_mul, one_mul, hl2, hl3, spacelikeAdaptedNu1_apply]; module
  have had_norm : minkowski3Norm (spacelikeAdaptedNu1 ν₁ ν₂ Θ s) = 1 := by
    rw [minkowski3Norm_apply, show -(spacelikeAdaptedNu1 ν₁ ν₂ Θ s 0) *
        spacelikeAdaptedNu1 ν₁ ν₂ Θ s 0 + spacelikeAdaptedNu1 ν₁ ν₂ Θ s 1 *
        spacelikeAdaptedNu1 ν₁ ν₂ Θ s 1 + spacelikeAdaptedNu1 ν₁ ν₂ Θ s 2 *
        spacelikeAdaptedNu1 ν₁ ν₂ Θ s 2 = 1 by
      rw [← minkowski3Inner_apply]; exact mem_deSitter2_iff.mp hsΥ.nu1_mem_deSitter2,
      abs_one, Real.sqrt_one]
  rw [hmu_deriv, minkowski3Norm_smul, had_norm, mul_one, abs_neg, abs_of_nonneg hp]
  exact spacelike_adapted_frenet_spinor_deriv_eq (q := fun r ↦ -deriv Θ r + l₁ r)
    hI hf hΘ hl2 hl3 rfl hΥ hΥ' hs

/-- Spinor bilinear relation between the general frame spinor `φ` and the adapted frame spinor
`Υ`: `φᵗ σ φ = e^{j Θ} (Υᵗ σ Υ)` and `μ̆ = μ`. -/
theorem spacelike_spinorBilin_eq_hypExp_smul {ν₁ ν₂ : ℝ → Fin 3 → ℝ} {Θ : ℝ → ℝ}
    {φ Υ : ℝ → HypSpinor} {s : ℝ} (hφ : RepresentsSpacelikeFrameAt ν₁ ν₂ φ s)
    (hΥ : RepresentsSpacelikeFrameAt (spacelikeAdaptedNu1 ν₁ ν₂ Θ)
      (spacelikeAdaptedNu2 ν₁ ν₂ Θ) Υ s) :
    spinorBilin minkowski3Pauli (φ s) (φ s) =
        hypExp (Θ s) • spinorBilin minkowski3Pauli (Υ s) (Υ s) ∧
      spacelikeMu (spacelikeAdaptedNu1 ν₁ ν₂ Θ) (spacelikeAdaptedNu2 ν₁ ν₂ Θ) s =
        spacelikeMu ν₁ ν₂ s := by
  refine ⟨?_, spacelikeMu_spacelikeAdapted ν₁ ν₂ Θ s⟩
  rw [← hφ.1, ← hΥ.1, ← spacelikeAdapted_nu1_inv ν₁ ν₂ Θ s, ← spacelikeAdapted_nu2_inv ν₁ ν₂ Θ s]
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, ofRealVec3_apply, hypExp_eq_add,
    map_add, map_mul, smul_eq_mul]
  have hj : hypJ ^ 2 = 1 := hypJ_sq
  linear_combination -(algebraMap ℝ HypNum (Real.sinh (Θ s)) *
    algebraMap ℝ HypNum (spacelikeAdaptedNu2 ν₁ ν₂ Θ s i)) * hj

/-- Half-angle hyperbolic spinor relation `φ(s) = ± e^{j Θ(s)/2} Υ(s)`. -/
theorem spacelike_spinor_eq_or_eq_neg_hypExp_smul {ν₁ ν₂ : ℝ → Fin 3 → ℝ} {Θ : ℝ → ℝ}
    {φ Υ : ℝ → HypSpinor} {s : ℝ} (hφ : RepresentsSpacelikeFrameAt ν₁ ν₂ φ s)
    (hΥ : RepresentsSpacelikeFrameAt (spacelikeAdaptedNu1 ν₁ ν₂ Θ)
      (spacelikeAdaptedNu2 ν₁ ν₂ Θ) Υ s) :
    φ s = hypExp (Θ s / 2) • Υ s ∨ φ s = -(hypExp (Θ s / 2) • Υ s) := by
  have hrep := representsSpacelikeFrameAt_hypExp_half_smul hΥ
  exact representsSpacelikeFrameAt_eq_or_eq_neg hφ hrep

/-- Signed hyperbolic rotation relation between `φ` and `Υ` with half-angle `Θ s / 2`. -/
theorem spacelike_spinor_hypExp_rotation_sign {ν₁ ν₂ : ℝ → Fin 3 → ℝ} {Θ : ℝ → ℝ}
    {φ Υ : ℝ → HypSpinor} {s : ℝ} (hφ : RepresentsSpacelikeFrameAt ν₁ ν₂ φ s)
    (hΥ : RepresentsSpacelikeFrameAt (spacelikeAdaptedNu1 ν₁ ν₂ Θ)
      (spacelikeAdaptedNu2 ν₁ ν₂ Θ) Υ s) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ φ s = ε • (hypExp (Θ s / 2) • Υ s) := by
  rcases spacelike_spinor_eq_or_eq_neg_hypExp_smul hφ hΥ with hpos | hneg
  · exact ⟨1, Or.inl rfl, by simpa only [one_smul] using hpos⟩
  · exact ⟨-1, Or.inr rfl, by simpa only [neg_one_smul] using hneg⟩

/-- Hermitian inner product characterization of the half-angle hyperbolic rotation between `Υ`
and `φ`. -/
theorem spacelike_spinorHermInner_adapted {ν₁ ν₂ : ℝ → Fin 3 → ℝ} {Θ : ℝ → ℝ}
    {φ Υ : ℝ → HypSpinor} {s : ℝ} (hφ : RepresentsSpacelikeFrameAt ν₁ ν₂ φ s)
    (hΥ : RepresentsSpacelikeFrameAt (spacelikeAdaptedNu1 ν₁ ν₂ Θ)
      (spacelikeAdaptedNu2 ν₁ ν₂ Θ) Υ s) :
    spinorHermInner (Υ s) (φ s) = hypExp (Θ s / 2) ∨
      spinorHermInner (Υ s) (φ s) = -hypExp (Θ s / 2) := by
  rcases spacelike_spinor_eq_or_eq_neg_hypExp_smul hφ hΥ with h | h
  · left; rw [h, spinorHermInner_smul_right, hΥ.2.2, mul_one]
  · right; rw [h, ← neg_smul, spinorHermInner_smul_right, hΥ.2.2, mul_one]

/-- Opposite half-angle relation for the spinor mates:
`φ̂(s) = ± e^{-j Θ(s)/2} Υ̂(s)`. -/
theorem spacelike_spinorMate_eq_or_eq_neg_hypExp_smul {ν₁ ν₂ : ℝ → Fin 3 → ℝ} {Θ : ℝ → ℝ}
    {φ Υ : ℝ → HypSpinor} {s : ℝ} (hφ : RepresentsSpacelikeFrameAt ν₁ ν₂ φ s)
    (hΥ : RepresentsSpacelikeFrameAt (spacelikeAdaptedNu1 ν₁ ν₂ Θ)
      (spacelikeAdaptedNu2 ν₁ ν₂ Θ) Υ s) :
    spinorMate (φ s) = hypExp (-(Θ s / 2)) • spinorMate (Υ s) ∨
      spinorMate (φ s) = -(hypExp (-(Θ s / 2)) • spinorMate (Υ s)) := by
  rcases spacelike_spinor_eq_or_eq_neg_hypExp_smul hφ hΥ with hpos | hneg
  · left; rw [hpos, spinorMate_smul, ← hypExp_neg_eq_star]
  · right; rw [hneg, spinorMate_neg, spinorMate_smul, ← hypExp_neg_eq_star]

/-- Coordinated half-angle hyperbolic rotation for both `(φ, Υ)` and `(φ̂, Υ̂)` with a common sign
`ε ∈ {1, -1}`. -/
theorem spacelike_spinor_and_spinorMate_rotation_sign {ν₁ ν₂ : ℝ → Fin 3 → ℝ} {Θ : ℝ → ℝ}
    {φ Υ : ℝ → HypSpinor} {s : ℝ} (hφ : RepresentsSpacelikeFrameAt ν₁ ν₂ φ s)
    (hΥ : RepresentsSpacelikeFrameAt (spacelikeAdaptedNu1 ν₁ ν₂ Θ)
      (spacelikeAdaptedNu2 ν₁ ν₂ Θ) Υ s) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      φ s = ε • (hypExp (Θ s / 2) • Υ s) ∧
      spinorMate (φ s) = ε • (hypExp (-(Θ s / 2)) • spinorMate (Υ s)) := by
  obtain ⟨ε, hε, hφeq⟩ := spacelike_spinor_hypExp_rotation_sign hφ hΥ
  refine ⟨ε, hε, hφeq, ?_⟩
  rw [hφeq, spinorMate_smul_real, spinorMate_smul, ← hypExp_neg_eq_star]

/-- Hermitian inner product characterization for the spinor mates `Υ̂` and `φ̂`. -/
theorem spacelike_spinorHermInner_spinorMate_adapted {ν₁ ν₂ : ℝ → Fin 3 → ℝ} {Θ : ℝ → ℝ}
    {φ Υ : ℝ → HypSpinor} {s : ℝ} (hφ : RepresentsSpacelikeFrameAt ν₁ ν₂ φ s)
    (hΥ : RepresentsSpacelikeFrameAt (spacelikeAdaptedNu1 ν₁ ν₂ Θ)
      (spacelikeAdaptedNu2 ν₁ ν₂ Θ) Υ s) :
    spinorHermInner (spinorMate (Υ s)) (spinorMate (φ s)) = hypExp (-(Θ s / 2)) ∨
      spinorHermInner (spinorMate (Υ s)) (spinorMate (φ s)) = -hypExp (-(Θ s / 2)) := by
  have hnorm : spinorHermInner (spinorMate (Υ s)) (spinorMate (Υ s)) = 1 := by
    rw [spinorHermInner_spinorMate_spinorMate, hΥ.2.2]
  rcases spacelike_spinorMate_eq_or_eq_neg_hypExp_smul hφ hΥ with h | h
  · left; rw [h, spinorHermInner_smul_right, hnorm, mul_one]
  · right; rw [h, ← neg_smul, spinorHermInner_smul_right, hnorm, mul_one]

/-- Derivative of `φ` expressed in terms of the Bishop-type adapted curvatures when
`HasDerivAt Θ (l₁ s) s`: `φ' = (1/2) (j Θ' φ - (l̆₂ + j l̆₃) e^{j Θ} φ̂)`. -/
theorem spacelike_spinor_deriv_bishop_adapted {I : Set ℝ} (hI : UniqueDiffOn ℝ I)
    {ν₁ ν₂ : ℝ → Fin 3 → ℝ} {l₁ l₂ l₃ Θ : ℝ → ℝ} {φ : ℝ → HypSpinor} {φ' : HypSpinor} {s : ℝ}
    (hf : HasSpacelikeFrenetOn I ν₁ ν₂ l₁ l₂ l₃) (hΘ : HasDerivAt Θ (l₁ s) s)
    (hφ : RepresentsSpacelikeFrameOn I ν₁ ν₂ φ)
    (hφ' : HasSpinorDerivAt φ φ' s) (hs : s ∈ I) :
    φ' = (2⁻¹ : ℝ) • ((hypJ * algebraMap ℝ HypNum (deriv Θ s)) • φ s -
      ((algebraMap ℝ HypNum (spacelikeBishopL2 l₂ l₃ Θ s) +
          hypJ * algebraMap ℝ HypNum (spacelikeBishopL3 l₂ l₃ Θ s)) * hypExp (Θ s)) •
        spinorMate (φ s)) := by
  have heq := spacelike_spinor_deriv_eq hI hf hφ hφ' hs
  have hcurv : (algebraMap ℝ HypNum (spacelikeBishopL2 l₂ l₃ Θ s) +
        hypJ * algebraMap ℝ HypNum (spacelikeBishopL3 l₂ l₃ Θ s)) * hypExp (Θ s) =
      algebraMap ℝ HypNum (l₂ s) + hypJ * algebraMap ℝ HypNum (l₃ s) := by
    rw [hypExp_eq_add]
    have hinv2 := congrArg (algebraMap ℝ HypNum) (spacelikeBishopL2_inv l₂ l₃ Θ s)
    have hinv3 := congrArg (algebraMap ℝ HypNum) (spacelikeBishopL3_inv l₂ l₃ Θ s)
    simp only [map_add, map_mul] at hinv2 hinv3
    have hj : hypJ * hypJ = 1 := hypJ_mul_hypJ
    linear_combination hinv2 + hypJ * hinv3 +
      (algebraMap ℝ HypNum (spacelikeBishopL3 l₂ l₃ Θ s) *
        algebraMap ℝ HypNum (Real.sinh (Θ s))) * hj
  rw [heq, hΘ.deriv, hcurv]

/-- Specialization of the Bishop-type spinor equation when `deriv Θ s = 0`. -/
theorem spacelike_spinor_deriv_bishop_adapted_of_deriv_eq_zero {I : Set ℝ} (hI : UniqueDiffOn ℝ I)
    {ν₁ ν₂ : ℝ → Fin 3 → ℝ} {l₁ l₂ l₃ Θ : ℝ → ℝ} {φ : ℝ → HypSpinor} {φ' : HypSpinor} {s : ℝ}
    (hf : HasSpacelikeFrenetOn I ν₁ ν₂ l₁ l₂ l₃) (hΘ : HasDerivAt Θ (l₁ s) s)
    (hΘ0 : deriv Θ s = 0) (hφ : RepresentsSpacelikeFrameOn I ν₁ ν₂ φ)
    (hφ' : HasSpinorDerivAt φ φ' s) (hs : s ∈ I) :
    φ' = -(2⁻¹ : ℝ) • (((algebraMap ℝ HypNum (spacelikeBishopL2 l₂ l₃ Θ s) +
      hypJ * algebraMap ℝ HypNum (spacelikeBishopL3 l₂ l₃ Θ s)) * hypExp (Θ s)) •
        spinorMate (φ s)) := by
  have heq := spacelike_spinor_deriv_bishop_adapted hI hf hΘ hφ hφ' hs
  rw [hΘ0, map_zero, mul_zero, zero_smul, zero_sub, smul_neg] at heq
  simpa only [neg_smul] using heq

/-- Sharp Bishop-adapted angle/proportionality law when `deriv Θ s = 0` and
`spacelikeBishopL3 l₂ l₃ Θ s = 0`: `φ'` is the real multiple `-(l̆₂ / 2)` of `e^{j Θ} φ̂`. -/
theorem spacelike_spinor_deriv_bishop_adapted_of_deriv_eq_zero_of_bishopL3_eq_zero {I : Set ℝ}
    (hI : UniqueDiffOn ℝ I) {ν₁ ν₂ : ℝ → Fin 3 → ℝ} {l₁ l₂ l₃ Θ : ℝ → ℝ} {φ : ℝ → HypSpinor}
    {φ' : HypSpinor} {s : ℝ} (hf : HasSpacelikeFrenetOn I ν₁ ν₂ l₁ l₂ l₃)
    (hΘ : HasDerivAt Θ (l₁ s) s) (hΘ0 : deriv Θ s = 0)
    (hl30 : spacelikeBishopL3 l₂ l₃ Θ s = 0) (hφ : RepresentsSpacelikeFrameOn I ν₁ ν₂ φ)
    (hφ' : HasSpinorDerivAt φ φ' s) (hs : s ∈ I) :
    φ' = -(spacelikeBishopL2 l₂ l₃ Θ s / 2 : ℝ) • (hypExp (Θ s) • spinorMate (φ s)) ∧
      spinorHermInner (spinorMate (φ s)) φ' =
        -(spacelikeBishopL2 l₂ l₃ Θ s / 2 : ℝ) • hypExp (Θ s) := by
  have h1 : φ' = -(spacelikeBishopL2 l₂ l₃ Θ s / 2 : ℝ) • (hypExp (Θ s) • spinorMate (φ s)) := by
    rw [spacelike_spinor_deriv_bishop_adapted_of_deriv_eq_zero hI hf hΘ hΘ0 hφ hφ' hs, hl30,
      map_zero, mul_zero, add_zero]; funext k
    simp only [Pi.smul_apply, smul_eq_mul]
    simp only [Algebra.smul_def, div_eq_mul_inv, map_neg, map_mul]; ring
  refine ⟨h1, ?_⟩
  have hnorm : spinorHermInner (spinorMate (φ s)) (spinorMate (φ s)) = 1 := by
    rw [spinorHermInner_spinorMate_spinorMate, (hφ s hs).2.2]
  rw [h1, spinorHermInner_smul_real_right, spinorHermInner_smul_right, hnorm, mul_one]

/-- Spinor derivative `φ'` expressed in terms of the Bishop-type adapted frame `(Υ, Υ̂)` with
coordinated sign `ε ∈ {1, -1}` matching `φ s = ε • (hypExp (Θ s / 2) • Υ s)`. -/
theorem spacelike_spinor_deriv_bishop_in_adapted {I : Set ℝ} (hI : UniqueDiffOn ℝ I)
    {ν₁ ν₂ : ℝ → Fin 3 → ℝ} {l₁ l₂ l₃ Θ : ℝ → ℝ} {φ Υ : ℝ → HypSpinor} {φ' : HypSpinor}
    {s : ℝ} (hf : HasSpacelikeFrenetOn I ν₁ ν₂ l₁ l₂ l₃) (hΘ : HasDerivAt Θ (l₁ s) s)
    (hφ : RepresentsSpacelikeFrameOn I ν₁ ν₂ φ)
    (hΥ : RepresentsSpacelikeFrameAt (spacelikeAdaptedNu1 ν₁ ν₂ Θ)
      (spacelikeAdaptedNu2 ν₁ ν₂ Θ) Υ s)
    (hφ' : HasSpinorDerivAt φ φ' s) (hs : s ∈ I) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      φ s = ε • (hypExp (Θ s / 2) • Υ s) ∧
      φ' = (ε * 2⁻¹ : ℝ) • (hypExp (Θ s / 2) •
        ((hypJ * algebraMap ℝ HypNum (deriv Θ s)) • Υ s -
          (algebraMap ℝ HypNum (spacelikeBishopL2 l₂ l₃ Θ s) +
            hypJ * algebraMap ℝ HypNum (spacelikeBishopL3 l₂ l₃ Θ s)) • spinorMate (Υ s))) := by
  obtain ⟨ε, hε, hφeq, hmateeq⟩ := spacelike_spinor_and_spinorMate_rotation_sign (hφ s hs) hΥ
  have hd := spacelike_spinor_deriv_bishop_adapted hI hf hΘ hφ hφ' hs
  refine ⟨ε, hε, hφeq, ?_⟩
  have hexp_sub : hypExp (Θ s) * hypExp (-(Θ s / 2)) = hypExp (Θ s / 2) := by
    rw [← hypExp_add]; congr 1; ring
  rw [hd, hmateeq, hφeq]; funext k
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; simp only [Algebra.smul_def, map_mul]
  calc algebraMap ℝ HypNum 2⁻¹ *
        ((hypJ * algebraMap ℝ HypNum (deriv Θ s)) *
            (algebraMap ℝ HypNum ε * (hypExp (Θ s / 2) * Υ s k)) -
          ((algebraMap ℝ HypNum (spacelikeBishopL2 l₂ l₃ Θ s) +
              hypJ * algebraMap ℝ HypNum (spacelikeBishopL3 l₂ l₃ Θ s)) * hypExp (Θ s)) *
            (algebraMap ℝ HypNum ε * (hypExp (-(Θ s / 2)) * spinorMate (Υ s) k)))
      = (algebraMap ℝ HypNum ε * algebraMap ℝ HypNum 2⁻¹) *
          (hypExp (Θ s / 2) * ((hypJ * algebraMap ℝ HypNum (deriv Θ s)) * Υ s k) -
            (hypExp (Θ s) * hypExp (-(Θ s / 2))) *
              ((algebraMap ℝ HypNum (spacelikeBishopL2 l₂ l₃ Θ s) +
                hypJ * algebraMap ℝ HypNum (spacelikeBishopL3 l₂ l₃ Θ s)) *
                  spinorMate (Υ s) k)) := by ring
    _ = (algebraMap ℝ HypNum ε * algebraMap ℝ HypNum 2⁻¹) *
          (hypExp (Θ s / 2) * ((hypJ * algebraMap ℝ HypNum (deriv Θ s)) * Υ s k -
            (algebraMap ℝ HypNum (spacelikeBishopL2 l₂ l₃ Θ s) +
              hypJ * algebraMap ℝ HypNum (spacelikeBishopL3 l₂ l₃ Θ s)) *
                spinorMate (Υ s) k)) := by rw [hexp_sub]; ring

/-- Disjunction form of `spacelike_spinor_deriv_bishop_in_adapted`:
`φ' = ± (1/2) e^{j Θ/2} [j Θ' Υ - (l̆₂ + j l̆₃) Υ̂]`. -/
theorem spacelike_spinor_deriv_bishop_in_adapted_or {I : Set ℝ} (hI : UniqueDiffOn ℝ I)
    {ν₁ ν₂ : ℝ → Fin 3 → ℝ} {l₁ l₂ l₃ Θ : ℝ → ℝ} {φ Υ : ℝ → HypSpinor} {φ' : HypSpinor}
    {s : ℝ} (hf : HasSpacelikeFrenetOn I ν₁ ν₂ l₁ l₂ l₃) (hΘ : HasDerivAt Θ (l₁ s) s)
    (hφ : RepresentsSpacelikeFrameOn I ν₁ ν₂ φ)
    (hΥ : RepresentsSpacelikeFrameAt (spacelikeAdaptedNu1 ν₁ ν₂ Θ)
      (spacelikeAdaptedNu2 ν₁ ν₂ Θ) Υ s)
    (hφ' : HasSpinorDerivAt φ φ' s) (hs : s ∈ I) :
    φ' = (2⁻¹ : ℝ) • (hypExp (Θ s / 2) •
        ((hypJ * algebraMap ℝ HypNum (deriv Θ s)) • Υ s -
          (algebraMap ℝ HypNum (spacelikeBishopL2 l₂ l₃ Θ s) +
            hypJ * algebraMap ℝ HypNum (spacelikeBishopL3 l₂ l₃ Θ s)) • spinorMate (Υ s))) ∨
      φ' = -((2⁻¹ : ℝ) • (hypExp (Θ s / 2) •
        ((hypJ * algebraMap ℝ HypNum (deriv Θ s)) • Υ s -
          (algebraMap ℝ HypNum (spacelikeBishopL2 l₂ l₃ Θ s) +
            hypJ * algebraMap ℝ HypNum (spacelikeBishopL3 l₂ l₃ Θ s)) • spinorMate (Υ s)))) := by
  obtain ⟨ε, hε, _, hdeq⟩ := spacelike_spinor_deriv_bishop_in_adapted hI hf hΘ hφ hΥ hφ' hs
  rcases hε with rfl | rfl
  · left; simpa only [one_mul] using hdeq
  · right; rw [hdeq, neg_one_mul, neg_smul]

/-- Specialization of `spacelike_spinor_deriv_bishop_in_adapted` when `deriv Θ s = 0`. -/
theorem spacelike_spinor_deriv_bishop_in_adapted_of_deriv_eq_zero {I : Set ℝ}
    (hI : UniqueDiffOn ℝ I) {ν₁ ν₂ : ℝ → Fin 3 → ℝ} {l₁ l₂ l₃ Θ : ℝ → ℝ} {φ Υ : ℝ → HypSpinor}
    {φ' : HypSpinor} {s : ℝ} (hf : HasSpacelikeFrenetOn I ν₁ ν₂ l₁ l₂ l₃)
    (hΘ : HasDerivAt Θ (l₁ s) s) (hΘ0 : deriv Θ s = 0)
    (hφ : RepresentsSpacelikeFrameOn I ν₁ ν₂ φ)
    (hΥ : RepresentsSpacelikeFrameAt (spacelikeAdaptedNu1 ν₁ ν₂ Θ)
      (spacelikeAdaptedNu2 ν₁ ν₂ Θ) Υ s)
    (hφ' : HasSpinorDerivAt φ φ' s) (hs : s ∈ I) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      φ s = ε • (hypExp (Θ s / 2) • Υ s) ∧
      φ' = -(ε * 2⁻¹ : ℝ) • (hypExp (Θ s / 2) •
        ((algebraMap ℝ HypNum (spacelikeBishopL2 l₂ l₃ Θ s) +
          hypJ * algebraMap ℝ HypNum (spacelikeBishopL3 l₂ l₃ Θ s)) • spinorMate (Υ s))) := by
  obtain ⟨ε, hε, hφeq, hdeq⟩ := spacelike_spinor_deriv_bishop_in_adapted hI hf hΘ hφ hΥ hφ' hs
  refine ⟨ε, hε, hφeq, ?_⟩
  rw [hdeq, hΘ0, map_zero, mul_zero, zero_smul, zero_sub, smul_neg, smul_neg, neg_smul]

/-- Sharp Bishop-adapted angle/proportionality law with `Υ̂` when `deriv Θ s = 0` and
`spacelikeBishopL3 l₂ l₃ Θ s = 0`: `φ'` is `-(ε * l̆₂ / 2)` times `e^{j Θ/2} Υ̂`. -/
theorem spacelike_spinor_deriv_bishop_in_adapted_of_deriv_eq_zero_of_bishopL3_eq_zero {I : Set ℝ}
    (hI : UniqueDiffOn ℝ I) {ν₁ ν₂ : ℝ → Fin 3 → ℝ} {l₁ l₂ l₃ Θ : ℝ → ℝ} {φ Υ : ℝ → HypSpinor}
    {φ' : HypSpinor} {s : ℝ} (hf : HasSpacelikeFrenetOn I ν₁ ν₂ l₁ l₂ l₃)
    (hΘ : HasDerivAt Θ (l₁ s) s) (hΘ0 : deriv Θ s = 0)
    (hl30 : spacelikeBishopL3 l₂ l₃ Θ s = 0) (hφ : RepresentsSpacelikeFrameOn I ν₁ ν₂ φ)
    (hΥ : RepresentsSpacelikeFrameAt (spacelikeAdaptedNu1 ν₁ ν₂ Θ)
      (spacelikeAdaptedNu2 ν₁ ν₂ Θ) Υ s)
    (hφ' : HasSpinorDerivAt φ φ' s) (hs : s ∈ I) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      φ s = ε • (hypExp (Θ s / 2) • Υ s) ∧
      φ' = -(ε * spacelikeBishopL2 l₂ l₃ Θ s / 2 : ℝ) • (hypExp (Θ s / 2) • spinorMate (Υ s)) ∧
      spinorHermInner (spinorMate (Υ s)) φ' =
        -(ε * spacelikeBishopL2 l₂ l₃ Θ s / 2 : ℝ) • hypExp (Θ s / 2) := by
  obtain ⟨ε, hε, hφeq, hdeq⟩ :=
    spacelike_spinor_deriv_bishop_in_adapted_of_deriv_eq_zero hI hf hΘ hΘ0 hφ hΥ hφ' hs
  have h1 : φ' =
      -(ε * spacelikeBishopL2 l₂ l₃ Θ s / 2 : ℝ) • (hypExp (Θ s / 2) • spinorMate (Υ s)) := by
    rw [hdeq, hl30, map_zero, mul_zero, add_zero]; funext k
    simp only [Pi.smul_apply, smul_eq_mul]
    simp only [Algebra.smul_def, div_eq_mul_inv, map_neg, map_mul]; ring
  have hnorm : spinorHermInner (spinorMate (Υ s)) (spinorMate (Υ s)) = 1 := by
    rw [spinorHermInner_spinorMate_spinorMate, hΥ.2.2]
  refine ⟨ε, hε, hφeq, h1, ?_⟩
  rw [h1, spinorHermInner_smul_real_right, spinorHermInner_smul_right, hnorm, mul_one]

/-- Sharp Frenet--Serret adapted spinor equation for `φ`:
`φ'(s) = (1/2) (j (q(s) + Θ'(s)) φ(s) - p(s) e^{j Θ(s)} φ̂(s))`. -/
theorem spacelike_spinor_deriv_frenet_adapted {I : Set ℝ} (hI : UniqueDiffOn ℝ I)
    {ν₁ ν₂ : ℝ → Fin 3 → ℝ} {l₁ l₂ l₃ Θ p q : ℝ → ℝ} {φ : ℝ → HypSpinor} {φ' : HypSpinor}
    {s : ℝ} (hf : HasSpacelikeFrenetOn I ν₁ ν₂ l₁ l₂ l₃)
    (hl2 : l₂ s = p s * Real.cosh (Θ s)) (hl3 : l₃ s = p s * Real.sinh (Θ s))
    (hq : q s = -deriv Θ s + l₁ s) (hφ : RepresentsSpacelikeFrameOn I ν₁ ν₂ φ)
    (hφ' : HasSpinorDerivAt φ φ' s) (hs : s ∈ I) :
    φ' = (2⁻¹ : ℝ) • ((hypJ * algebraMap ℝ HypNum (q s + deriv Θ s)) • φ s -
      (algebraMap ℝ HypNum (p s) * hypExp (Θ s)) • spinorMate (φ s)) := by
  have heq := spacelike_spinor_deriv_eq hI hf hφ hφ' hs
  have hl1 : l₁ s = q s + deriv Θ s := by linarith
  have hcurv : algebraMap ℝ HypNum (l₂ s) + hypJ * algebraMap ℝ HypNum (l₃ s) =
      algebraMap ℝ HypNum (p s) * hypExp (Θ s) := by
    rw [hl2, hl3, hypExp_eq_add, map_mul, map_mul]; ring
  rw [heq, hl1, hcurv]

/-- Exact projection of `φ'` onto `spinorMate (φ s)` in the Frenet--Serret adapted frame:
`spinorHermInner (spinorMate (φ s)) φ' = -(p s / 2) • hypExp (Θ s)`. -/
theorem spacelike_spinor_deriv_frenet_adapted_mate_inner {I : Set ℝ} (hI : UniqueDiffOn ℝ I)
    {ν₁ ν₂ : ℝ → Fin 3 → ℝ} {l₁ l₂ l₃ Θ p q : ℝ → ℝ} {φ : ℝ → HypSpinor} {φ' : HypSpinor}
    {s : ℝ} (hf : HasSpacelikeFrenetOn I ν₁ ν₂ l₁ l₂ l₃)
    (hl2 : l₂ s = p s * Real.cosh (Θ s)) (hl3 : l₃ s = p s * Real.sinh (Θ s))
    (hq : q s = -deriv Θ s + l₁ s) (hφ : RepresentsSpacelikeFrameOn I ν₁ ν₂ φ)
    (hφ' : HasSpinorDerivAt φ φ' s) (hs : s ∈ I) :
    spinorHermInner (spinorMate (φ s)) φ' = -(p s / 2 : ℝ) • hypExp (Θ s) := by
  have hd := spacelike_spinor_deriv_frenet_adapted hI hf hl2 hl3 hq hφ hφ' hs
  have hnorm : spinorHermInner (spinorMate (φ s)) (spinorMate (φ s)) = 1 := by
    rw [spinorHermInner_spinorMate_spinorMate, (hφ s hs).2.2]
  have hsub : ∀ η ψ₁ ψ₂ : HypSpinor,
      spinorHermInner η (ψ₁ - ψ₂) = spinorHermInner η ψ₁ - spinorHermInner η ψ₂ := fun η ψ₁ ψ₂ ↦ by
    rw [sub_eq_add_neg, spinorHermInner_add_right, ← neg_one_smul ℝ ψ₂,
      spinorHermInner_smul_real_right, neg_one_smul, sub_eq_add_neg]
  rw [hd, spinorHermInner_smul_real_right, hsub, spinorHermInner_smul_right,
    spinorHermInner_smul_right, spinorHermInner_spinorMate_self, mul_zero, zero_sub, hnorm,
    mul_one, smul_neg]
  simp only [Algebra.smul_def, div_eq_mul_inv, map_neg, map_mul, neg_mul]; ring

/-- Projection of `φ'` onto `spinorMate (φ s)` in the Bishop-type adapted frame:
`spinorHermInner (spinorMate (φ s)) φ' = -(1/2) (l̆₂ + j l̆₃) e^{j Θ}`. -/
theorem spacelike_spinor_deriv_bishop_adapted_mate_inner {I : Set ℝ} (hI : UniqueDiffOn ℝ I)
    {ν₁ ν₂ : ℝ → Fin 3 → ℝ} {l₁ l₂ l₃ Θ : ℝ → ℝ} {φ : ℝ → HypSpinor} {φ' : HypSpinor} {s : ℝ}
    (hf : HasSpacelikeFrenetOn I ν₁ ν₂ l₁ l₂ l₃) (hΘ : HasDerivAt Θ (l₁ s) s)
    (hφ : RepresentsSpacelikeFrameOn I ν₁ ν₂ φ)
    (hφ' : HasSpinorDerivAt φ φ' s) (hs : s ∈ I) :
    spinorHermInner (spinorMate (φ s)) φ' =
      -(2⁻¹ : ℝ) • ((algebraMap ℝ HypNum (spacelikeBishopL2 l₂ l₃ Θ s) +
        hypJ * algebraMap ℝ HypNum (spacelikeBishopL3 l₂ l₃ Θ s)) * hypExp (Θ s)) := by
  have hd := spacelike_spinor_deriv_bishop_adapted hI hf hΘ hφ hφ' hs
  have hnorm : spinorHermInner (spinorMate (φ s)) (spinorMate (φ s)) = 1 := by
    rw [spinorHermInner_spinorMate_spinorMate, (hφ s hs).2.2]
  have hsub : ∀ η ψ₁ ψ₂ : HypSpinor,
      spinorHermInner η (ψ₁ - ψ₂) = spinorHermInner η ψ₁ - spinorHermInner η ψ₂ := fun η ψ₁ ψ₂ ↦ by
    rw [sub_eq_add_neg, spinorHermInner_add_right, ← neg_one_smul ℝ ψ₂,
      spinorHermInner_smul_real_right, neg_one_smul, sub_eq_add_neg]
  rw [hd, spinorHermInner_smul_real_right, hsub, spinorHermInner_smul_right,
    spinorHermInner_smul_right, spinorHermInner_spinorMate_self, mul_zero, zero_sub, hnorm,
    mul_one, smul_neg, neg_smul]

/-- Remainder after subtracting the `φ`-term when `deriv Θ s = 0` in the Frenet--Serret adapted
frame: `φ' - (1/2) j q φ = -(p/2) e^{j Θ} φ̂`. -/
theorem spacelike_spinor_deriv_frenet_adapted_mate_proj {I : Set ℝ} (hI : UniqueDiffOn ℝ I)
    {ν₁ ν₂ : ℝ → Fin 3 → ℝ} {l₁ l₂ l₃ Θ p q : ℝ → ℝ} {φ : ℝ → HypSpinor} {φ' : HypSpinor}
    {s : ℝ} (hf : HasSpacelikeFrenetOn I ν₁ ν₂ l₁ l₂ l₃)
    (hl2 : l₂ s = p s * Real.cosh (Θ s)) (hl3 : l₃ s = p s * Real.sinh (Θ s))
    (hq : q s = -deriv Θ s + l₁ s) (hΘ0 : deriv Θ s = 0)
    (hφ : RepresentsSpacelikeFrameOn I ν₁ ν₂ φ)
    (hφ' : HasSpinorDerivAt φ φ' s) (hs : s ∈ I) :
    φ' - (2⁻¹ : ℝ) • ((hypJ * algebraMap ℝ HypNum (q s)) • φ s) =
      -(p s / 2 : ℝ) • (hypExp (Θ s) • spinorMate (φ s)) := by
  have hd := spacelike_spinor_deriv_frenet_adapted hI hf hl2 hl3 hq hφ hφ' hs
  rw [hΘ0, add_zero] at hd; rw [hd, smul_sub, sub_sub_cancel_left, ← smul_assoc, neg_smul]
  funext k; simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
  simp only [Algebra.smul_def, div_eq_mul_inv, map_mul]; ring

/-- Sharp Frenet--Serret adapted `φ̂`-proportionality when `q s + deriv Θ s = 0` (`l₁ s = 0`):
`φ' = -(p s / 2) e^{j Θ} φ̂`. -/
theorem spacelike_spinor_deriv_frenet_adapted_of_add_deriv_eq_zero {I : Set ℝ}
    (hI : UniqueDiffOn ℝ I) {ν₁ ν₂ : ℝ → Fin 3 → ℝ} {l₁ l₂ l₃ Θ p q : ℝ → ℝ}
    {φ : ℝ → HypSpinor} {φ' : HypSpinor} {s : ℝ} (hf : HasSpacelikeFrenetOn I ν₁ ν₂ l₁ l₂ l₃)
    (hl2 : l₂ s = p s * Real.cosh (Θ s)) (hl3 : l₃ s = p s * Real.sinh (Θ s))
    (hq : q s = -deriv Θ s + l₁ s) (hqΘ : q s + deriv Θ s = 0)
    (hφ : RepresentsSpacelikeFrameOn I ν₁ ν₂ φ)
    (hφ' : HasSpinorDerivAt φ φ' s) (hs : s ∈ I) :
    φ' = -(p s / 2 : ℝ) • (hypExp (Θ s) • spinorMate (φ s)) := by
  rw [spacelike_spinor_deriv_frenet_adapted hI hf hl2 hl3 hq hφ hφ' hs, hqΘ, map_zero, mul_zero,
    zero_smul, zero_sub, smul_neg]; funext k
  simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
  simp only [Algebra.smul_def, div_eq_mul_inv, map_neg, map_mul]; ring

/-- Pure `φ̂`-proportionality when `deriv Θ s = 0` and `q s = 0` in the Frenet--Serret adapted
frame: `φ' = -(p s / 2) e^{j Θ} φ̂`. -/
theorem spacelike_spinor_deriv_frenet_adapted_of_deriv_eq_zero {I : Set ℝ}
    (hI : UniqueDiffOn ℝ I) {ν₁ ν₂ : ℝ → Fin 3 → ℝ} {l₁ l₂ l₃ Θ p q : ℝ → ℝ}
    {φ : ℝ → HypSpinor} {φ' : HypSpinor} {s : ℝ} (hf : HasSpacelikeFrenetOn I ν₁ ν₂ l₁ l₂ l₃)
    (hl2 : l₂ s = p s * Real.cosh (Θ s)) (hl3 : l₃ s = p s * Real.sinh (Θ s))
    (hq : q s = -deriv Θ s + l₁ s) (hΘ0 : deriv Θ s = 0) (hq0 : q s = 0)
    (hφ : RepresentsSpacelikeFrameOn I ν₁ ν₂ φ)
    (hφ' : HasSpinorDerivAt φ φ' s) (hs : s ∈ I) :
    φ' = -(p s / 2 : ℝ) • (hypExp (Θ s) • spinorMate (φ s)) :=
  spacelike_spinor_deriv_frenet_adapted_of_add_deriv_eq_zero hI hf hl2 hl3 hq
    (by rw [hq0, hΘ0, add_zero]) hφ hφ' hs

/-- Spinor derivative `φ'` expressed in terms of the Frenet--Serret adapted frame `(Υ, Υ̂)` with
coordinated sign `ε ∈ {1, -1}` matching `φ s = ε • (hypExp (Θ s / 2) • Υ s)`. -/
theorem spacelike_spinor_deriv_frenet_in_adapted {I : Set ℝ} (hI : UniqueDiffOn ℝ I)
    {ν₁ ν₂ : ℝ → Fin 3 → ℝ} {l₁ l₂ l₃ Θ p q : ℝ → ℝ} {φ Υ : ℝ → HypSpinor} {φ' : HypSpinor}
    {s : ℝ} (hf : HasSpacelikeFrenetOn I ν₁ ν₂ l₁ l₂ l₃)
    (hl2 : l₂ s = p s * Real.cosh (Θ s)) (hl3 : l₃ s = p s * Real.sinh (Θ s))
    (hq : q s = -deriv Θ s + l₁ s) (hφ : RepresentsSpacelikeFrameOn I ν₁ ν₂ φ)
    (hΥ : RepresentsSpacelikeFrameAt (spacelikeAdaptedNu1 ν₁ ν₂ Θ)
      (spacelikeAdaptedNu2 ν₁ ν₂ Θ) Υ s)
    (hφ' : HasSpinorDerivAt φ φ' s) (hs : s ∈ I) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      φ s = ε • (hypExp (Θ s / 2) • Υ s) ∧
      φ' = (ε * 2⁻¹ : ℝ) • (hypExp (Θ s / 2) •
        ((hypJ * algebraMap ℝ HypNum (q s + deriv Θ s)) • Υ s -
          algebraMap ℝ HypNum (p s) • spinorMate (Υ s))) := by
  obtain ⟨ε, hε, hφeq, hmateeq⟩ := spacelike_spinor_and_spinorMate_rotation_sign (hφ s hs) hΥ
  have hd := spacelike_spinor_deriv_frenet_adapted hI hf hl2 hl3 hq hφ hφ' hs
  refine ⟨ε, hε, hφeq, ?_⟩
  have hexp_sub : hypExp (Θ s) * hypExp (-(Θ s / 2)) = hypExp (Θ s / 2) := by
    rw [← hypExp_add]; congr 1; ring
  rw [hd, hmateeq, hφeq]; funext k
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; simp only [Algebra.smul_def, map_mul]
  calc algebraMap ℝ HypNum 2⁻¹ *
        ((hypJ * algebraMap ℝ HypNum (q s + deriv Θ s)) *
            (algebraMap ℝ HypNum ε * (hypExp (Θ s / 2) * Υ s k)) -
          (algebraMap ℝ HypNum (p s) * hypExp (Θ s)) *
            (algebraMap ℝ HypNum ε * (hypExp (-(Θ s / 2)) * spinorMate (Υ s) k)))
      = (algebraMap ℝ HypNum ε * algebraMap ℝ HypNum 2⁻¹) *
          (hypExp (Θ s / 2) * ((hypJ * algebraMap ℝ HypNum (q s + deriv Θ s)) * Υ s k) -
            (hypExp (Θ s) * hypExp (-(Θ s / 2))) *
              (algebraMap ℝ HypNum (p s) * spinorMate (Υ s) k)) := by ring
    _ = (algebraMap ℝ HypNum ε * algebraMap ℝ HypNum 2⁻¹) *
          (hypExp (Θ s / 2) * ((hypJ * algebraMap ℝ HypNum (q s + deriv Θ s)) * Υ s k -
            algebraMap ℝ HypNum (p s) * spinorMate (Υ s) k)) := by rw [hexp_sub]; ring

/-- Disjunction form of `spacelike_spinor_deriv_frenet_in_adapted`:
`φ' = ± (1/2) e^{j Θ/2} [j (q + Θ') Υ - p Υ̂]`. -/
theorem spacelike_spinor_deriv_frenet_in_adapted_or {I : Set ℝ} (hI : UniqueDiffOn ℝ I)
    {ν₁ ν₂ : ℝ → Fin 3 → ℝ} {l₁ l₂ l₃ Θ p q : ℝ → ℝ} {φ Υ : ℝ → HypSpinor} {φ' : HypSpinor}
    {s : ℝ} (hf : HasSpacelikeFrenetOn I ν₁ ν₂ l₁ l₂ l₃)
    (hl2 : l₂ s = p s * Real.cosh (Θ s)) (hl3 : l₃ s = p s * Real.sinh (Θ s))
    (hq : q s = -deriv Θ s + l₁ s) (hφ : RepresentsSpacelikeFrameOn I ν₁ ν₂ φ)
    (hΥ : RepresentsSpacelikeFrameAt (spacelikeAdaptedNu1 ν₁ ν₂ Θ)
      (spacelikeAdaptedNu2 ν₁ ν₂ Θ) Υ s)
    (hφ' : HasSpinorDerivAt φ φ' s) (hs : s ∈ I) :
    φ' = (2⁻¹ : ℝ) • (hypExp (Θ s / 2) •
        ((hypJ * algebraMap ℝ HypNum (q s + deriv Θ s)) • Υ s -
          algebraMap ℝ HypNum (p s) • spinorMate (Υ s))) ∨
      φ' = -((2⁻¹ : ℝ) • (hypExp (Θ s / 2) •
        ((hypJ * algebraMap ℝ HypNum (q s + deriv Θ s)) • Υ s -
          algebraMap ℝ HypNum (p s) • spinorMate (Υ s)))) := by
  obtain ⟨ε, hε, _, hdeq⟩ :=
    spacelike_spinor_deriv_frenet_in_adapted hI hf hl2 hl3 hq hφ hΥ hφ' hs
  rcases hε with rfl | rfl
  · left; simpa only [one_mul] using hdeq
  · right; rw [hdeq, neg_one_mul, neg_smul]

/-- Counterexample refuting the `+ p e^{j Θ} φ̂` sign in the printed Frenet--Serret adapted spinor
equation on a smooth unit-speed spacelike framed circle with `p = ‖μ'‖ = 1 > 0`. -/
theorem spacelike_frenet_adapted_printed_sign_counterexample :
    ∃ (γ ν₁ ν₂ : ℝ → Fin 3 → ℝ) (l₁ l₂ l₃ Θ p q : ℝ → ℝ) (φ : ℝ → HypSpinor)
      (φ' : HypSpinor),
      IsSpacelikeFramedCurveOn Set.univ γ ν₁ ν₂ ∧
      HasSpacelikeFrenetOn Set.univ ν₁ ν₂ l₁ l₂ l₃ ∧
      RepresentsSpacelikeFrameOn Set.univ ν₁ ν₂ φ ∧
      (∀ s, l₂ s = p s * Real.cosh (Θ s)) ∧
      (∀ s, l₃ s = p s * Real.sinh (Θ s)) ∧
      (∀ s, q s = -deriv Θ s + l₁ s) ∧
      (∀ s, p s = minkowski3Norm (deriv (spacelikeMu ν₁ ν₂) s)) ∧
      0 < p 0 ∧ spacelikeAlpha γ ν₁ ν₂ 0 ≠ 0 ∧ HasSpinorDerivAt φ φ' 0 ∧
      φ' ≠ (2⁻¹ : ℝ) • ((hypJ * algebraMap ℝ HypNum (q 0 + deriv Θ 0)) • φ 0 +
        (algebraMap ℝ HypNum (p 0) * hypExp (Θ 0)) • spinorMate (φ 0)) := by
  let γ : ℝ → Fin 3 → ℝ := fun s ↦ ![0, Real.cos s, -Real.sin s]
  let ν₁ : ℝ → Fin 3 → ℝ := fun s ↦ ![0, Real.cos s, -Real.sin s]
  let ν₂ : ℝ → Fin 3 → ℝ := fun _ ↦ ![1, 0, 0]
  let l₁ : ℝ → ℝ := fun _ ↦ 0; let l₂ : ℝ → ℝ := fun _ ↦ 1; let l₃ : ℝ → ℝ := fun _ ↦ 0
  let Θ : ℝ → ℝ := fun _ ↦ 0; let p : ℝ → ℝ := fun _ ↦ 1; let q : ℝ → ℝ := fun _ ↦ 0
  let φ : ℝ → HypSpinor :=
    fun s ↦ ![algebraMap ℝ HypNum (Real.cos (s / 2)), algebraMap ℝ HypNum (-Real.sin (s / 2))]
  let φ' : HypSpinor := ![0, algebraMap ℝ HypNum (-2⁻¹)]
  have hdγ : ∀ s, HasDerivAt γ ![0, -Real.sin s, -Real.cos s] s := fun s ↦
    hasDerivAt_pi.mpr fun i ↦ by
      fin_cases i
      · exact hasDerivAt_const s 0
      · exact Real.hasDerivAt_cos s
      · exact (Real.hasDerivAt_sin s).fun_neg
  have hmu : ∀ s, spacelikeMu ν₁ ν₂ s = ![0, -Real.sin s, -Real.cos s] := fun s ↦ by
    rw [spacelikeMu_apply]; ext i; fin_cases i <;>
      simp [signedCross3_apply_zero, signedCross3_apply_one, signedCross3_apply_two,
        singleTimelikeSign_apply, ν₁, ν₂]
  have hdmu : ∀ s, HasDerivAt (spacelikeMu ν₁ ν₂) (-ν₁ s) s := fun s ↦ by
    rw [show spacelikeMu ν₁ ν₂ = fun r ↦ ![0, -Real.sin r, -Real.cos r] from funext hmu]
    have h : HasDerivAt (fun r : ℝ ↦ ![0, -Real.sin r, -Real.cos r])
        ![0, -Real.cos s, Real.sin s] s :=
      hasDerivAt_pi.mpr fun i ↦ by
        fin_cases i
        · exact hasDerivAt_const s 0
        · exact (Real.hasDerivAt_sin s).fun_neg
        · simpa using (Real.hasDerivAt_cos s).fun_neg
    exact h.congr_deriv (by ext i; fin_cases i <;> simp [ν₁])
  have hframed : IsSpacelikeFramedCurveOn Set.univ γ ν₁ ν₂ := fun s _ ↦ by
    refine ⟨(hdγ s).differentiableAt, (hdγ s).differentiableAt,
      (hasDerivAt_const s (![(1 : ℝ), 0, 0])).differentiableAt, Or.inl ⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · rw [signedInner_apply, Fin.sum_univ_three]; dsimp [singleTimelikeSign_apply, ν₁]
      linear_combination Real.cos_sq_add_sin_sq s
    · rw [signedInner_apply, Fin.sum_univ_three]; simp [singleTimelikeSign_apply, ν₂]
    · rw [signedInner_apply, Fin.sum_univ_three]; simp [singleTimelikeSign_apply, ν₁, ν₂]
    · rw [(hdγ s).deriv, signedInner_apply, Fin.sum_univ_three]
      dsimp [singleTimelikeSign_apply, ν₁]; ring
    · rw [(hdγ s).deriv, signedInner_apply, Fin.sum_univ_three]; simp [singleTimelikeSign_apply, ν₂]
  have hfrenet : HasSpacelikeFrenetOn Set.univ ν₁ ν₂ l₁ l₂ l₃ := fun s _ ↦ by
    have hδ : spacelikeDelta ν₁ s = 1 := by
      rw [spacelikeDelta_apply, signedInner_apply, Fin.sum_univ_three]
      dsimp [singleTimelikeSign_apply, ν₁]; linear_combination Real.cos_sq_add_sin_sq s
    refine ⟨(hdmu s).congr_deriv (by rw [hδ]; simp [l₂, l₃]),
      (hdγ s).congr_deriv (by rw [hmu s]; simp [l₁, l₂]),
      by simpa [l₁, l₃] using hasDerivAt_const s (![(1 : ℝ), 0, 0])⟩
  have hrep : RepresentsSpacelikeFrameOn Set.univ ν₁ ν₂ φ := fun s _ ↦ by
    rw [representsSpacelikeFrameAt_iff_spinorVec_ab]; refine ⟨?_, ?_, ?_⟩
    · have hc : Real.cos s = Real.cos (s / 2) ^ 2 - Real.sin (s / 2) ^ 2 := by
        have h := Real.cos_two_mul (s / 2); rw [show 2 * (s / 2) = s by ring] at h
        linarith [h, Real.cos_sq_add_sin_sq (s / 2)]
      have hs' : Real.sin s = 2 * (Real.sin (s / 2) * Real.cos (s / 2)) := by
        have h := Real.sin_two_mul (s / 2); rw [show 2 * (s / 2) = s by ring] at h; linarith [h]
      ext i; fin_cases i <;> (dsimp [φ, ν₁]; simp [spinorVecA_eq, hc, hs', mul_comm])
    · ext i; fin_cases i <;> (dsimp [φ, ν₂]; simp [spinorVecB_eq])
    · rw [spinorNormSq_eq_re_im]; simp [φ]
  have hhalf : HasDerivAt (fun r : ℝ ↦ r / 2) (2⁻¹ : ℝ) 0 := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id (0 : ℝ)).mul_const (2⁻¹ : ℝ)
  have hdφ : HasSpinorDerivAt φ φ' 0 := fun k ↦ by
    fin_cases k
    · exact (HasHypDerivAt.ofReal (by simpa [Function.comp_def] using
        (Real.hasDerivAt_cos (0 / 2)).comp 0 hhalf)).congr_deriv (map_zero _)
    · exact HasHypDerivAt.ofReal (by simpa [Function.comp_def] using
        ((Real.hasDerivAt_sin (0 / 2)).comp 0 hhalf).fun_neg)
  have hpnorm : ∀ s, p s = minkowski3Norm (deriv (spacelikeMu ν₁ ν₂) s) := fun s ↦ by
    rw [(hdmu s).deriv, minkowski3Norm_def, signedNorm_neg, ← minkowski3Norm_def,
      minkowski3Norm_apply]
    have h1 : -ν₁ s 0 * ν₁ s 0 + ν₁ s 1 * ν₁ s 1 + ν₁ s 2 * ν₁ s 2 = 1 := by
      dsimp [ν₁]; linear_combination Real.cos_sq_add_sin_sq s
    simp only [h1, abs_one, Real.sqrt_one]; rfl
  have hα0 : spacelikeAlpha γ ν₁ ν₂ 0 ≠ 0 := by
    rw [spacelikeAlpha_apply, (hdγ 0).deriv, hmu 0, signedInner_apply, Fin.sum_univ_three]
    simp [singleTimelikeSign_apply]
  refine ⟨γ, ν₁, ν₂, l₁, l₂, l₃, Θ, p, q, φ, φ', hframed, hfrenet, hrep,
    fun s ↦ by simp [l₂, p, Θ], fun s ↦ by simp [l₃, p, Θ], fun s ↦ by simp [q, Θ, l₁],
    hpnorm, by norm_num [p], hα0, hdφ, fun hbad ↦ ?_⟩
  have h1 := congrArg (fun v : HypSpinor ↦ (v 1).re) hbad
  simp [φ', φ, Θ, p, q, QuadraticAlgebra.re_one] at h1; norm_num at h1

/-- Counterexample refuting the printed Bishop-adapted angle claims under `Θ' = 0` alone when
`spacelikeBishopL3 l₂ l₃ Θ 0 ≠ 0` on a smooth regular spacelike framed hyperbola: `φ'(0)` is
neither a real multiple of `e^{j Θ(0)} φ̂(0)` nor a real multiple of `e^{j Θ(0)/2} Υ̂(0)`. -/
theorem spacelike_bishop_cor4_cor5_angle_counterexample :
    ∃ (γ ν₁ ν₂ : ℝ → Fin 3 → ℝ) (l₁ l₂ l₃ Θ : ℝ → ℝ) (φ Υ : ℝ → HypSpinor) (φ' : HypSpinor),
      IsSpacelikeFramedCurveOn Set.univ γ ν₁ ν₂ ∧
      HasSpacelikeFrenetOn Set.univ ν₁ ν₂ l₁ l₂ l₃ ∧
      (∀ s, HasDerivAt Θ (l₁ s) s) ∧
      deriv Θ 0 = 0 ∧
      spacelikeBishopL3 l₂ l₃ Θ 0 ≠ 0 ∧
      spacelikeAlpha γ ν₁ ν₂ 0 ≠ 0 ∧
      RepresentsSpacelikeFrameOn Set.univ ν₁ ν₂ φ ∧
      RepresentsSpacelikeFrameOn Set.univ (spacelikeAdaptedNu1 ν₁ ν₂ Θ)
        (spacelikeAdaptedNu2 ν₁ ν₂ Θ) Υ ∧
      HasSpinorDerivAt φ φ' 0 ∧
      (¬ ∃ r : ℝ, φ' = r • (hypExp (Θ 0) • spinorMate (φ 0))) ∧
      (¬ ∃ r : ℝ, φ' = r • (hypExp (Θ 0 / 2) • spinorMate (Υ 0))) := by
  let φ : ℝ → HypSpinor := fun s ↦ ![⟨Real.cosh (s / 2), 0⟩, ⟨0, -Real.sinh (s / 2)⟩]
  let ν₁ : ℝ → Fin 3 → ℝ := fun s ↦ spinorVecA (φ s)
  let ν₂ : ℝ → Fin 3 → ℝ := fun s ↦ spinorVecB (φ s)
  let γ : ℝ → Fin 3 → ℝ := fun s ↦ ![Real.cosh s, 0, -Real.sinh s]
  let l₁ : ℝ → ℝ := fun _ ↦ 0; let l₂ : ℝ → ℝ := fun _ ↦ 0; let l₃ : ℝ → ℝ := fun _ ↦ 1
  let Θ : ℝ → ℝ := fun _ ↦ 0; let φ' : HypSpinor := ![0, ⟨0, -2⁻¹⟩]
  have hnorm : ∀ s, spinorNormSq (φ s) = 1 := fun s ↦ by
    rw [spinorNormSq_eq_re_im]; dsimp [φ]; linear_combination Real.cosh_sq_sub_sinh_sq (s / 2)
  have hhalf : ∀ s, HasDerivAt (fun r : ℝ ↦ r / 2) (2⁻¹ : ℝ) s := fun s ↦ by
    simpa [div_eq_mul_inv] using (hasDerivAt_id s).mul_const (2⁻¹ : ℝ)
  have hode : ∀ s ∈ (Set.univ : Set ℝ), HasSpinorDerivAt φ
      ((2⁻¹ : ℝ) • ((hypJ * algebraMap ℝ HypNum (l₁ s)) • φ s -
        (algebraMap ℝ HypNum (l₂ s) + hypJ * algebraMap ℝ HypNum (l₃ s)) •
          spinorMate (φ s))) s := fun s _ k ↦ by
    fin_cases k
    · refine ⟨?_, ?_⟩
      · simpa [φ, l₁, l₂, l₃, hypJ_def, Algebra.smul_def, Function.comp_def, mul_comm] using
          (Real.hasDerivAt_cosh (s / 2)).comp s (hhalf s)
      · simpa [φ, l₁, l₂, l₃, hypJ_def, Algebra.smul_def] using hasDerivAt_const s (0 : ℝ)
    · refine ⟨?_, ?_⟩
      · simpa [φ, l₁, l₂, l₃, hypJ_def, Algebra.smul_def] using hasDerivAt_const s (0 : ℝ)
      · simpa [φ, l₁, l₂, l₃, hypJ_def, Algebra.smul_def, Function.comp_def, mul_comm] using
          ((Real.hasDerivAt_sinh (s / 2)).comp s (hhalf s)).fun_neg
  obtain ⟨hrep, hfrenet⟩ := hasSpacelikeFrenetOn_of_spacelike_spinor_deriv
    (I := Set.univ) (fun s _ ↦ hnorm s) hode
  have hmu : ∀ s, spacelikeMu ν₁ ν₂ s = ![Real.sinh s, 0, -Real.cosh s] := fun s ↦ by
    rw [← (hrep s trivial).spinorVecC_eq]
    have hsh : Real.sinh s = 2 * (Real.sinh (s / 2) * Real.cosh (s / 2)) := by
      have h := Real.sinh_two_mul (s / 2); rw [show 2 * (s / 2) = s by ring] at h; linarith [h]
    have hch : Real.cosh s = Real.cosh (s / 2) ^ 2 + Real.sinh (s / 2) ^ 2 := by
      have h := Real.cosh_two_mul (s / 2); rw [show 2 * (s / 2) = s by ring] at h; linarith [h]
    ext i; fin_cases i
    · dsimp [φ]; simp [spinorVecC_eq, hsh]; ring
    · dsimp [φ]; simp [spinorVecC_eq]
    · dsimp [φ]; simp [spinorVecC_eq, hch]; ring
  have hdγ : ∀ s, HasDerivAt γ (spacelikeMu ν₁ ν₂ s) s := fun s ↦ by
    have h : HasDerivAt γ ![Real.sinh s, 0, -Real.cosh s] s :=
      hasDerivAt_pi.mpr fun i ↦ by
        fin_cases i
        · exact Real.hasDerivAt_cosh s
        · exact hasDerivAt_const s 0
        · exact (Real.hasDerivAt_sinh s).fun_neg
    exact h.congr_deriv (hmu s).symm
  have hframed : IsSpacelikeFramedCurveOn Set.univ γ ν₁ ν₂ := fun s _ ↦ by
    have hsφ := hrep s trivial; have hf := hfrenet s trivial
    refine ⟨(hdγ s).differentiableAt, hf.2.1.differentiableAt, hf.2.2.differentiableAt,
      hsφ.mem_delta1.1, hsφ.mem_delta1.2, ?_, ?_⟩
    · rw [(hdγ s).deriv]; exact signedInner_spacelikeMu_nu1 ν₁ ν₂ s
    · rw [(hdγ s).deriv]; exact signedInner_spacelikeMu_nu2 ν₁ ν₂ s
  have had1 : spacelikeAdaptedNu1 ν₁ ν₂ Θ = ν₁ := by ext s i; simp [Θ]
  have had2 : spacelikeAdaptedNu2 ν₁ ν₂ Θ = ν₂ := by ext s i; simp [Θ]
  have hdφ0 : HasSpinorDerivAt φ φ' 0 :=
    (hode 0 trivial).congr_deriv (by
      funext k; fin_cases k <;> (ext <;> simp [φ, φ', l₁, l₂, l₃, hypJ_def, Algebra.smul_def]))
  have hα0 : spacelikeAlpha γ ν₁ ν₂ 0 ≠ 0 := by
    rw [spacelikeAlpha_apply, (hdγ 0).deriv, hmu 0, signedInner_apply, Fin.sum_univ_three]
    simp [singleTimelikeSign_apply]
  have hno : ¬ ∃ r : ℝ, φ' = r • (hypExp 0 • spinorMate (φ 0)) := by
    rintro ⟨r, hr⟩
    have him := congrArg (fun v : HypSpinor ↦ (v 1).im) hr
    simp [φ', φ, Algebra.smul_def] at him
  refine ⟨γ, ν₁, ν₂, l₁, l₂, l₃, Θ, φ, φ, φ', hframed, hfrenet,
    fun s ↦ hasDerivAt_const s 0, by simp [Θ],
    by simp [l₂, l₃, Θ], hα0, hrep,
    by rwa [had1, had2], hdφ0, ?_, ?_⟩
  · simpa [Θ] using hno
  · simpa [Θ] using hno

/-- Counterexample refuting the printed Frenet--Serret angle claim under `Θ' = 0` alone when
`q 0 ≠ 0` on a smooth regular polynomial spacelike framed curve (`p = 1 > 0`, `q = 1`, `Θ = 0`):
`φ'(0)` is not even a hyperbolic-scalar multiple of `φ̂(0)`. -/
theorem spacelike_frenet_cor6_angle_counterexample :
    ∃ (γ ν₁ ν₂ : ℝ → Fin 3 → ℝ) (l₁ l₂ l₃ Θ p q : ℝ → ℝ) (φ : ℝ → HypSpinor) (φ' : HypSpinor),
      IsSpacelikeFramedCurveOn Set.univ γ ν₁ ν₂ ∧
      HasSpacelikeFrenetOn Set.univ ν₁ ν₂ l₁ l₂ l₃ ∧
      RepresentsSpacelikeFrameOn Set.univ ν₁ ν₂ φ ∧
      (∀ s, DifferentiableAt ℝ Θ s) ∧
      (∀ s, l₂ s = p s * Real.cosh (Θ s)) ∧
      (∀ s, l₃ s = p s * Real.sinh (Θ s)) ∧
      (∀ s, q s = -deriv Θ s + l₁ s) ∧
      (∀ s, p s = minkowski3Norm (deriv (spacelikeMu ν₁ ν₂) s)) ∧
      deriv Θ 0 = 0 ∧ q 0 ≠ 0 ∧ 0 < p 0 ∧ spacelikeAlpha γ ν₁ ν₂ 0 ≠ 0 ∧
      HasSpinorDerivAt φ φ' 0 ∧
      (¬ ∃ c : HypNum, φ' = c • spinorMate (φ 0)) ∧
      (¬ ∃ r : ℝ, φ' = r • (hypExp (Θ 0) • spinorMate (φ 0))) := by
  let φ : ℝ → HypSpinor := fun s ↦ ![⟨1, s / 2⟩, ⟨-(s / 2), 0⟩]
  let ν₁ : ℝ → Fin 3 → ℝ := fun s ↦ spinorVecA (φ s)
  let ν₂ : ℝ → Fin 3 → ℝ := fun s ↦ spinorVecB (φ s)
  let γ : ℝ → Fin 3 → ℝ := fun s ↦ ![-(s ^ 3 / 6), -(s ^ 2 / 2), s ^ 3 / 6 - s]
  let l₁ : ℝ → ℝ := fun _ ↦ 1; let l₂ : ℝ → ℝ := fun _ ↦ 1; let l₃ : ℝ → ℝ := fun _ ↦ 0
  let Θ : ℝ → ℝ := fun _ ↦ 0; let p : ℝ → ℝ := fun _ ↦ 1; let q : ℝ → ℝ := fun _ ↦ 1
  let φ' : HypSpinor := ![⟨0, 2⁻¹⟩, ⟨-2⁻¹, 0⟩]
  have hnorm : ∀ s, spinorNormSq (φ s) = 1 := fun s ↦ by
    rw [spinorNormSq_eq_re_im]; dsimp [φ]; ring
  have hhalf : ∀ s, HasDerivAt (fun r : ℝ ↦ r / 2) (2⁻¹ : ℝ) s := fun s ↦ by
    simpa [div_eq_mul_inv] using (hasDerivAt_id s).mul_const (2⁻¹ : ℝ)
  have hode : ∀ s ∈ (Set.univ : Set ℝ), HasSpinorDerivAt φ
      ((2⁻¹ : ℝ) • ((hypJ * algebraMap ℝ HypNum (l₁ s)) • φ s -
        (algebraMap ℝ HypNum (l₂ s) + hypJ * algebraMap ℝ HypNum (l₃ s)) •
          spinorMate (φ s))) s := fun s _ k ↦ by
    fin_cases k
    · refine ⟨(hasDerivAt_const s (1 : ℝ)).congr_deriv ?_, (hhalf s).congr_deriv ?_⟩ <;>
        (dsimp [φ, l₁, l₂, l₃, hypJ_def, Algebra.smul_def]; ring)
    · refine ⟨(hhalf s).fun_neg.congr_deriv ?_, (hasDerivAt_const s (0 : ℝ)).congr_deriv ?_⟩ <;>
        (dsimp [φ, l₁, l₂, l₃, hypJ_def, Algebra.smul_def]; ring)
  obtain ⟨hrep, hfrenet⟩ := hasSpacelikeFrenetOn_of_spacelike_spinor_deriv
    (I := Set.univ) (fun s _ ↦ hnorm s) hode
  have hmu : ∀ s, spacelikeMu ν₁ ν₂ s = ![-(s ^ 2 / 2), -s, s ^ 2 / 2 - 1] := fun s ↦ by
    rw [← (hrep s trivial).spinorVecC_eq]
    ext i; fin_cases i <;> (dsimp [φ]; simp [spinorVecC_eq]; ring)
  have hdγ : ∀ s, HasDerivAt γ (spacelikeMu ν₁ ν₂ s) s := fun s ↦ by
    rw [hmu s]; refine hasDerivAt_pi.mpr fun i ↦ ?_
    fin_cases i <;> dsimp [γ]
    · exact (((hasDerivAt_pow 3 s).div_const 6).fun_neg).congr_deriv (by ring)
    · exact (((hasDerivAt_pow 2 s).div_const 2).fun_neg).congr_deriv (by ring)
    · exact (((hasDerivAt_pow 3 s).div_const 6).sub (hasDerivAt_id' s)).congr_deriv (by ring)
  have hframed : IsSpacelikeFramedCurveOn Set.univ γ ν₁ ν₂ := fun s _ ↦ by
    have hsφ := hrep s trivial; have hf := hfrenet s trivial
    refine ⟨(hdγ s).differentiableAt, hf.2.1.differentiableAt, hf.2.2.differentiableAt,
      hsφ.mem_delta1.1, hsφ.mem_delta1.2, ?_, ?_⟩
    · rw [(hdγ s).deriv]; exact signedInner_spacelikeMu_nu1 ν₁ ν₂ s
    · rw [(hdγ s).deriv]; exact signedInner_spacelikeMu_nu2 ν₁ ν₂ s
  have hpnorm : ∀ s, p s = minkowski3Norm (deriv (spacelikeMu ν₁ ν₂) s) := fun s ↦ by
    have hsφ := hrep s trivial; have hδ : spacelikeDelta ν₁ s = 1 := hsφ.spacelikeDelta_eq_one
    rw [((hfrenet s trivial).1).deriv, hδ]
    simp only [l₂, l₃, one_mul, mul_zero, zero_smul, add_zero, neg_one_smul]
    rw [minkowski3Norm_def, signedNorm_neg, ← minkowski3Norm_def, minkowski3Norm_apply,
      ← minkowski3Inner_apply, mem_deSitter2_iff.mp hsφ.nu1_mem_deSitter2, abs_one, Real.sqrt_one]
  have hdφ0 : HasSpinorDerivAt φ φ' 0 :=
    (hode 0 trivial).congr_deriv (by
      funext k; fin_cases k <;> (ext <;> simp [φ, φ', l₁, l₂, l₃, hypJ_def, Algebra.smul_def]))
  have hα0 : spacelikeAlpha γ ν₁ ν₂ 0 ≠ 0 := by
    rw [spacelikeAlpha_apply, (hdγ 0).deriv, hmu 0, signedInner_apply, Fin.sum_univ_three]
    simp [singleTimelikeSign_apply]
  have hnoc : ¬ ∃ c : HypNum, φ' = c • spinorMate (φ 0) := by
    rintro ⟨c, hc⟩
    have him := congrArg (fun v : HypSpinor ↦ (v 0).im) hc
    simp [φ', φ] at him
  refine ⟨γ, ν₁, ν₂, l₁, l₂, l₃, Θ, p, q, φ, φ', hframed, hfrenet, hrep,
    fun s ↦ differentiableAt_const 0, fun s ↦ by simp [l₂, p, Θ], fun s ↦ by simp [l₃, p, Θ],
    fun s ↦ by simp [q, Θ, l₁], hpnorm, by simp [Θ], by norm_num [q], by norm_num [p], hα0, hdφ0,
    hnoc, fun ⟨r, hr⟩ ↦ hnoc ⟨algebraMap ℝ HypNum r * hypExp (Θ 0), ?_⟩⟩
  rw [hr]; funext k; simp only [Pi.smul_apply, smul_eq_mul]; simp only [Algebra.smul_def]; ring

end AdaptedSpinor

end Papers.arxiv_2311_17418
