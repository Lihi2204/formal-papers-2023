module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmed Zahari, "Classification,
   $\alpha^k$-Derivations and Centroids of $4$-dimensional Complex Hom-associative Dialgebras",
   arXiv:2305.04041, https://arxiv.org/abs/2305.04041. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Dialgebra.HomDialgebra
public import PaperLib.Algebra.Dialgebra.Derivations
public import PaperLib.Algebra.Dialgebra.Centroids
public import Papers.arxiv_2305_04041.Derivations
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-!
# Centroids of Complex Hom-Associative Dialgebras (`arXiv:2305.04041v1`, Section 5)

Formalizes Section 5 (`\section{Centroids of Complex Hom-associative dialgebras}`, lines
2208–2874) of `main.tex` by Ahmed Zahari under standard Lean axioms
only: linear and literal quadratic $\alpha$-centroids (`HomDialgebra.IsAlphaCentroid`,
`HomDialgebra.IsQuadraticAlphaCentroid`), centralizers (`HomDialgebra.homCentralizer`), the
twisted center (`HomDialgebra.homCenter`), central derivations (`HomDialgebra.IsCentralDerivation`),
the exact associative dialgebra ($\alpha = \mathrm{id}$) and twisted-grading forms of
Propositions 5.4–5.7 together with concrete refutations under general $\alpha \ne \mathrm{id}$, both
the literal quadratic (`\label{Ceq2}`–`\label{Ceq4}`) and repaired linear basis matrix equations
alongside concrete separation witnesses, exact centroid dimensions for the
`singleSquareHomDialgebra` family, standing-hypothesis non-vacuity witnesses, and Case-2
refutations of Theorem 5.8, Theorem 5.9, and Corollary
5.11.

Theorem 5.10 (`\label{Cthieo3}`, the 4-dimensional centroids table, lines 2615–2865) depends
strictly on the refuted 4-dimensional classification and is therefore omitted
(documented in `Papers/arxiv_2305_04041/README.md`).

## Main declarations

- **Section 5.1 sound repairs ($\alpha = \mathrm{id}$ and twisted grading)**:
  `comp_alphaPowDerivation_of_isAlphaCentroid`, `comp_derivation_of_isAlphaCentroid_of_id`,
  `commutator_derivation_of_isAlphaCentroid_of_id`,
  `commutator_centroid_mem_centralDerivation_of_id`,
  `isCentralDerivation_iff_centroid_and_derivation_of_id`,
  `isAlphaCentroid_comp_iff_isCentralDerivation_of_id`,
  `isAlphaPowDerivation_comp_iff_commutator_central_of_id`.
- **Concrete counterexample dialgebras & Section 5.1 refutations**:
  `scaleThreeHomDialgebra`, `twoGenNilpHomDialgebra`, `commCentCounterHomDialgebra`,
  `centerCounterHomDialgebra`, `compCentCounterHomDialgebra`,
  `exists_nontrivial_bijective_mult_homDialgebra_fin3`,
  `refute_prop54_i_centroid_comp_derivation`,
  `refute_prop54_ii_centroid_commutator_derivation`,
  `refute_prop54_iii_commutator_centroid_central`,
  `refute_prop55_centroid_comp_derivation`, `refute_prop56_centralDerivation_eq_inter`,
  `refute_prop57_i_comp_iff_central`, `refute_prop57_ii_comp_iff_commutator_central`.
- **Matrix equations & Section 5.2 centroid refutations**:
  `centroid_iff_matrix_eqs`, `quadraticCentroid_iff_matrix_eqs`,
  `not_isQuadraticAlphaCentroid_two_smul_id_singleSquare`,
  `not_literalCeq34_two_smul_id_singleSquare`, `singleSquareCentroidEquiv`,
  `finrank_alphaCentroidSubmodule_singleSquare`, `refute_thm58_cthieo1_2d_centroid`,
  `refute_thm59_cthieo2_3d_centroid`, `refute_cor511_centroid_dim_bounds`.

## Source correspondence

- `main.tex` (Section 5, lines 2208–2874):
  - Definitions 5.1–5.3 (lines 2211–2234): `HomDialgebra.IsAlphaCentroid`,
    `HomDialgebra.IsQuadraticAlphaCentroid`, `HomDialgebra.alphaCentroidSubmodule`,
    `HomDialgebra.homCentralizer`, `HomDialgebra.homCenter`,
    `HomDialgebra.coe_homCenter_eq_homCentralizer_univ`, `HomDialgebra.IsCentralDerivation`,
    `HomDialgebra.centralDerivationSubmodule`,
    `not_isQuadraticAlphaCentroid_two_smul_id_singleSquare`.
  - Proposition 5.4 (lines 2236–2247): `comp_alphaPowDerivation_of_isAlphaCentroid`,
    `comp_derivation_of_isAlphaCentroid_of_id`, `commutator_derivation_of_isAlphaCentroid_of_id`,
    `commutator_centroid_mem_centralDerivation_of_id`,
    `refute_prop54_i_centroid_comp_derivation`,
    `refute_prop54_ii_centroid_commutator_derivation`,
    `refute_prop54_iii_commutator_centroid_central`.
  - Proposition 5.5 (lines 2252–2264): `comp_alphaPowDerivation_of_isAlphaCentroid`,
    `comp_derivation_of_isAlphaCentroid_of_id`, `refute_prop55_centroid_comp_derivation`.
  - Proposition 5.6 (lines 2266–2276):
    `isCentralDerivation_iff_centroid_and_derivation_of_id`,
    `refute_prop56_centralDerivation_eq_inter`.
  - Proposition 5.7 (lines 2278–2314):
    `isAlphaCentroid_comp_iff_isCentralDerivation_of_id`,
    `isAlphaPowDerivation_comp_iff_commutator_central_of_id`,
    `refute_prop57_i_comp_iff_central`, `refute_prop57_ii_comp_iff_commutator_central`.
  - Matrix equations (`\label{Ceq2}`–`\label{Ceq4}`, lines 2323–2327):
    `centroid_iff_matrix_eqs` (repaired linear form), `quadraticCentroid_iff_matrix_eqs`
    (literal printed quadratic form), `not_literalCeq34_two_smul_id_singleSquare`.
  - Theorem 5.8 (`\label{Cthieo1}`, lines 2329–2437): `refute_thm58_cthieo1_2d_centroid`.
  - Theorem 5.9 (`\label{Cthieo2}`, lines 2440–2613): `refute_thm59_cthieo2_3d_centroid`.
  - Theorem 5.10 (`\label{Cthieo3}`, lines 2615–2865): omitted (depends strictly on refuted
    4-dimensional classification `\label{td3}`).
  - Corollary 5.11 (lines 2867–2873): `refute_cor511_centroid_dim_bounds`.
-/

public section

namespace Papers.arxiv_2305_04041

/-! ### 1. Sound centroid and central-derivation properties ($\alpha = \mathrm{id}$ and graded) -/

section SoundCentroidTheory

variable {A : Type*} [AddCommGroup A] [Module ℂ A]

/-- Graded repair of Propositions 5.4(i) and 5.5: for any Hom-associative dialgebra, composing an
$\alpha$-centroid $\varphi$ with an $\alpha^k$-derivation $d$ yields an $\alpha^{k+1}$-derivation
$\varphi \circ d$. -/
theorem comp_alphaPowDerivation_of_isAlphaCentroid {H : HomDialgebra ℂ A}
    {φ d : A →ₗ[ℂ] A} {k : ℕ} (hφ : H.IsAlphaCentroid φ) (hd : H.IsAlphaPowDerivation k d) :
    H.IsAlphaPowDerivation (k + 1) (φ.comp d) :=
  hφ.comp_alphaPowDerivation hd

/-- Associative-dialgebra specialization ($\alpha = \mathrm{id}$) of Propositions 5.4(i) and 5.5:
if $\alpha = \mathrm{id}$, $\varphi \in \mathrm{Cent}(H)$, and $d \in \mathrm{Der}(H)$, then
$\varphi \circ d \in \mathrm{Der}(H)$. -/
theorem comp_derivation_of_isAlphaCentroid_of_id {H : HomDialgebra ℂ A}
    (hα : H.homMap = LinearMap.id) {φ d : A →ₗ[ℂ] A}
    (hφ : H.IsAlphaCentroid φ) (hd : H.IsAlphaPowDerivation 1 d) :
    H.IsAlphaPowDerivation 1 (φ.comp d) :=
  hφ.comp_derivation_of_homMap_eq_id hα hd

/-- Associative-dialgebra specialization ($\alpha = \mathrm{id}$) of Proposition 5.4(ii): if
$\alpha = \mathrm{id}$, $\varphi \in \mathrm{Cent}(H)$, and $d \in \mathrm{Der}(H)$, then the
commutator $[\varphi, d] = \varphi \circ d - d \circ \varphi$ lies in $\mathrm{Cent}(H)$. -/
theorem commutator_derivation_of_isAlphaCentroid_of_id {H : HomDialgebra ℂ A}
    (hα : H.homMap = LinearMap.id) {φ d : A →ₗ[ℂ] A}
    (hφ : H.IsAlphaCentroid φ) (hd : H.IsAlphaPowDerivation 1 d) :
    H.IsAlphaCentroid (φ.comp d - d.comp φ) :=
  hφ.commutator_derivation_of_homMap_eq_id hα hd

/-- Associative-dialgebra specialization ($\alpha = \mathrm{id}$) of Proposition 5.4(iii): if
$\alpha = \mathrm{id}$ and $\varphi, \psi \in \mathrm{Cent}(H)$, then $[\varphi, \psi]$ is a
central derivation (so its image lies in $Z(H)$ and it vanishes on all products). -/
theorem commutator_centroid_mem_centralDerivation_of_id {H : HomDialgebra ℂ A}
    (hα : H.homMap = LinearMap.id) {φ ψ : A →ₗ[ℂ] A}
    (hφ : H.IsAlphaCentroid φ) (hψ : H.IsAlphaCentroid ψ) :
    H.IsCentralDerivation (φ.comp ψ - ψ.comp φ) :=
  hφ.commutator_mem_centralDerivation_of_homMap_eq_id hα hψ

/-- Associative-dialgebra specialization ($\alpha = \mathrm{id}$) of Proposition 5.6: when
$\alpha = \mathrm{id}$, the central derivations coincide with $\mathrm{Cent}(H) \cap
\mathrm{Der}(H)$. -/
theorem isCentralDerivation_iff_centroid_and_derivation_of_id {H : HomDialgebra ℂ A}
    (hα : H.homMap = LinearMap.id) {ψ : A →ₗ[ℂ] A} :
    H.IsCentralDerivation ψ ↔ H.IsAlphaCentroid ψ ∧ H.IsAlphaPowDerivation 1 ψ :=
  H.isCentralDerivation_iff_centroid_and_derivation_of_homMap_eq_id hα

/-- Associative-dialgebra specialization ($\alpha = \mathrm{id}$) of Proposition 5.7(i): when
$\alpha = \mathrm{id}$, $d \circ \varphi \in \mathrm{Cent}(H)$ iff $\varphi \circ d$ is a central
derivation. -/
theorem isAlphaCentroid_comp_iff_isCentralDerivation_of_id {H : HomDialgebra ℂ A}
    (hα : H.homMap = LinearMap.id) {φ d : A →ₗ[ℂ] A}
    (hφ : H.IsAlphaCentroid φ) (hd : H.IsAlphaPowDerivation 1 d) :
    H.IsAlphaCentroid (d.comp φ) ↔ H.IsCentralDerivation (φ.comp d) :=
  H.isAlphaCentroid_comp_iff_isCentralDerivation_of_homMap_eq_id hα hφ hd

/-- Associative-dialgebra specialization ($\alpha = \mathrm{id}$) of Proposition 5.7(ii): when
$\alpha = \mathrm{id}$, $d \circ \varphi \in \mathrm{Der}(H)$ iff $[d, \varphi]$ is a central
derivation. -/
theorem isAlphaPowDerivation_comp_iff_commutator_central_of_id {H : HomDialgebra ℂ A}
    (hα : H.homMap = LinearMap.id) {φ d : A →ₗ[ℂ] A}
    (hφ : H.IsAlphaCentroid φ) (hd : H.IsAlphaPowDerivation 1 d) :
    H.IsAlphaPowDerivation 1 (d.comp φ) ↔ H.IsCentralDerivation (d.comp φ - φ.comp d) :=
  H.isAlphaPowDerivation_comp_iff_commutator_central_of_homMap_eq_id hα hφ hd

end SoundCentroidTheory

/-! ### 2. Concrete counterexample Hom-dialgebras and Section 5.1 refutations -/

section Section51Refutations

/-- Bilinear product on $\mathbb{C}^3$ given by $(x \bullet y)_1 = x_0 y_0$ and zero in
coordinates $0$ and $2$. -/
@[expose] def scaleThreeMul : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) :=
  LinearMap.mk₂ ℂ
    (fun x y ↦ Pi.single (1 : Fin 3) (x 0 * y 0))
    (fun x₁ x₂ y ↦ by simp [add_mul, Pi.single_add])
    (fun c x y ↦ by ext i; simp [Pi.single_apply, mul_assoc])
    (fun x y₁ y₂ ↦ by simp [mul_add, Pi.single_add])
    (fun c x y ↦ by ext i; simp [Pi.single_apply, mul_left_comm])

theorem scaleThreeMul_apply (x y : Fin 3 → ℂ) :
    scaleThreeMul x y = Pi.single (1 : Fin 3) (x 0 * y 0) := rfl

/-- Twisting map $\alpha(x_0, x_1, x_2) = (2 x_0, 4 x_1, 2 x_2)$ on $\mathbb{C}^3$. -/
@[expose] def scaleThreeAlpha : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) where
  toFun x := ![2 * x 0, 4 * x 1, 2 * x 2]
  map_add' x y := by ext i; fin_cases i <;> simp [mul_add]
  map_smul' c x := by ext i; fin_cases i <;> simp <;> ring

theorem scaleThreeAlpha_apply_zero (x : Fin 3 → ℂ) : scaleThreeAlpha x 0 = 2 * x 0 := rfl
theorem scaleThreeAlpha_apply_one (x : Fin 3 → ℂ) : scaleThreeAlpha x 1 = 4 * x 1 := rfl
theorem scaleThreeAlpha_apply_two (x : Fin 3 → ℂ) : scaleThreeAlpha x 2 = 2 * x 2 := rfl

/-- A 3-dimensional multiplicative complex Hom-associative dialgebra with bijective twisting map
$\alpha = \mathrm{diag}(2, 4, 2)$ and $e_0 \dashv e_0 = e_0 \vdash e_0 = e_1$. -/
@[expose] def scaleThreeHomDialgebra : HomDialgebra ℂ (Fin 3 → ℂ) where
  leftMul := scaleThreeMul
  rightMul := scaleThreeMul
  homMap := scaleThreeAlpha
  left_left_homAssoc' x y z := by
    ext i; fin_cases i <;> simp [scaleThreeMul_apply]
  left_right_homAssoc' x y z := by
    ext i; fin_cases i <;> simp [scaleThreeMul_apply]
  right_left_homAssoc' x y z := by
    ext i; fin_cases i <;> simp [scaleThreeMul_apply]
  left_right_right_homAssoc' x y z := by
    ext i; fin_cases i <;> simp [scaleThreeMul_apply]
  right_right_homAssoc' x y z := by
    ext i; fin_cases i <;> simp [scaleThreeMul_apply]

theorem scaleThreeHomDialgebra_leftMul : scaleThreeHomDialgebra.leftMul = scaleThreeMul := rfl
theorem scaleThreeHomDialgebra_rightMul : scaleThreeHomDialgebra.rightMul = scaleThreeMul := rfl
theorem scaleThreeHomDialgebra_homMap : scaleThreeHomDialgebra.homMap = scaleThreeAlpha := rfl

theorem isMultiplicative_scaleThreeHomDialgebra : scaleThreeHomDialgebra.IsMultiplicative := by
  refine ⟨fun x y ↦ ?_, fun x y ↦ ?_⟩ <;>
  · ext i; fin_cases i <;>
      simp [scaleThreeHomDialgebra_leftMul, scaleThreeHomDialgebra_rightMul,
        scaleThreeHomDialgebra_homMap, scaleThreeMul_apply, scaleThreeAlpha_apply_zero,
        scaleThreeAlpha_apply_one, scaleThreeAlpha_apply_two];
      ring

theorem scaleThreeHomDialgebra_leftMul_ne_zero : scaleThreeHomDialgebra.leftMul ≠ 0 := by
  intro h
  have h0 :=
    congr_fun (LinearMap.congr_fun (LinearMap.congr_fun h (Pi.single 0 1)) (Pi.single 0 1)) 1
  simp [scaleThreeHomDialgebra_leftMul, scaleThreeMul_apply] at h0

theorem scaleThreeHomDialgebra_rightMul_ne_zero : scaleThreeHomDialgebra.rightMul ≠ 0 :=
  scaleThreeHomDialgebra_leftMul_ne_zero

theorem bijective_scaleThreeHomDialgebra_homMap :
    Function.Bijective scaleThreeHomDialgebra.homMap := by
  refine ⟨fun x y hxy ↦ ?_, fun y ↦ ?_⟩
  · ext i; fin_cases i
    · have h0 := congr_fun hxy 0
      simp only [scaleThreeHomDialgebra_homMap, scaleThreeAlpha_apply_zero] at h0
      exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) h0
    · have h1 := congr_fun hxy 1
      simp only [scaleThreeHomDialgebra_homMap, scaleThreeAlpha_apply_one] at h1
      exact mul_left_cancel₀ (by norm_num : (4 : ℂ) ≠ 0) h1
    · have h2 := congr_fun hxy 2
      simp only [scaleThreeHomDialgebra_homMap, scaleThreeAlpha_apply_two] at h2
      exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) h2
  · refine ⟨![y 0 / 2, y 1 / 4, y 2 / 2], ?_⟩
    ext i; fin_cases i <;>
      (simp [scaleThreeHomDialgebra_homMap, scaleThreeAlpha_apply_zero,
        scaleThreeAlpha_apply_one, scaleThreeAlpha_apply_two]; ring)

/-- Standing-hypothesis non-vacuity witness: there exists a 3-dimensional multiplicative complex
Hom-associative dialgebra with nonzero products and bijective twisting map. -/
theorem exists_nontrivial_bijective_mult_homDialgebra_fin3 :
    ∃ H : HomDialgebra ℂ (Fin 3 → ℂ),
      H.IsMultiplicative ∧ H.leftMul ≠ 0 ∧ H.rightMul ≠ 0 ∧ Function.Bijective H.homMap :=
  ⟨scaleThreeHomDialgebra, isMultiplicative_scaleThreeHomDialgebra,
    scaleThreeHomDialgebra_leftMul_ne_zero, scaleThreeHomDialgebra_rightMul_ne_zero,
    bijective_scaleThreeHomDialgebra_homMap⟩

/-- Half-twisting map $\varphi_0(x_0, x_1, x_2) = (x_0, 2 x_1, x_2)$ on `scaleThreeHomDialgebra`. -/
def scaleThreeHalfAlpha : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) where
  toFun x := ![x 0, 2 * x 1, x 2]
  map_add' x y := by ext i; fin_cases i <;> simp [mul_add]
  map_smul' c x := by ext i; fin_cases i <;> simp; ring

/-- Scaling derivation $d_0(x_0, x_1, x_2) = (x_0, 4 x_1, x_2)$ on `scaleThreeHomDialgebra`. -/
def scaleThreeScaleDeriv : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) where
  toFun x := ![x 0, 4 * x 1, x 2]
  map_add' x y := by ext i; fin_cases i <;> simp [mul_add]
  map_smul' c x := by ext i; fin_cases i <;> simp; ring

private theorem scaleThreeHalfAlpha_isAlphaCentroid :
    scaleThreeHomDialgebra.IsAlphaCentroid scaleThreeHalfAlpha := by
  rw [HomDialgebra.isAlphaCentroid_iff]
  refine ⟨?_, fun x y ↦ ⟨?_, ?_⟩, fun x y ↦ ⟨?_, ?_⟩⟩
  · ext x i; fin_cases i <;>
      simp [scaleThreeHomDialgebra_homMap, scaleThreeHalfAlpha, scaleThreeAlpha_apply_zero,
        scaleThreeAlpha_apply_one, scaleThreeAlpha_apply_two];
      ring
  · ext i; fin_cases i <;>
      simp [scaleThreeHomDialgebra_leftMul, scaleThreeHomDialgebra_homMap,
        scaleThreeHalfAlpha, scaleThreeMul_apply, scaleThreeAlpha_apply_zero];
      ring
  · ext i; fin_cases i <;>
      simp [scaleThreeHomDialgebra_leftMul, scaleThreeHomDialgebra_homMap,
        scaleThreeHalfAlpha, scaleThreeMul_apply, scaleThreeAlpha_apply_zero];
      ring
  · ext i; fin_cases i <;>
      simp [scaleThreeHomDialgebra_rightMul, scaleThreeHomDialgebra_homMap,
        scaleThreeHalfAlpha, scaleThreeMul_apply, scaleThreeAlpha_apply_zero];
      ring
  · ext i; fin_cases i <;>
      simp [scaleThreeHomDialgebra_rightMul, scaleThreeHomDialgebra_homMap,
        scaleThreeHalfAlpha, scaleThreeMul_apply, scaleThreeAlpha_apply_zero];
      ring

private theorem scaleThreeScaleDeriv_isAlphaDerivation :
    scaleThreeHomDialgebra.IsAlphaPowDerivation 1 scaleThreeScaleDeriv := by
  rw [HomDialgebra.isAlphaPowDerivation_one_iff]
  refine ⟨?_, fun x y ↦ ?_, fun x y ↦ ?_⟩
  · ext x i; fin_cases i <;>
      simp [scaleThreeHomDialgebra_homMap, scaleThreeScaleDeriv, scaleThreeAlpha_apply_zero,
        scaleThreeAlpha_apply_one, scaleThreeAlpha_apply_two]
  · ext i; fin_cases i <;>
      simp [scaleThreeHomDialgebra_leftMul, scaleThreeHomDialgebra_homMap,
        scaleThreeScaleDeriv, scaleThreeMul_apply, scaleThreeAlpha_apply_zero];
      ring
  · ext i; fin_cases i <;>
      simp [scaleThreeHomDialgebra_rightMul, scaleThreeHomDialgebra_homMap,
        scaleThreeScaleDeriv, scaleThreeMul_apply, scaleThreeAlpha_apply_zero];
      ring

/-- Refutation of Proposition 5.4(i) under general $\alpha$: on `scaleThreeHomDialgebra`,
`scaleThreeHalfAlpha` is an $\alpha$-centroid and `scaleThreeScaleDeriv` is an
$\alpha$-derivation, yet their composition is not an $\alpha$-derivation. -/
theorem refute_prop54_i_centroid_comp_derivation :
    ¬ (∀ (B : Type) [AddCommGroup B] [Module ℂ B] (H : HomDialgebra ℂ B),
        H.IsMultiplicative → H.leftMul ≠ 0 → H.rightMul ≠ 0 →
        ∀ (φ d : B →ₗ[ℂ] B),
          H.IsAlphaCentroid φ → H.IsAlphaPowDerivation 1 d →
          H.IsAlphaPowDerivation 1 (φ.comp d)) := by
  intro h
  have h1 := h (Fin 3 → ℂ) scaleThreeHomDialgebra isMultiplicative_scaleThreeHomDialgebra
    scaleThreeHomDialgebra_leftMul_ne_zero scaleThreeHomDialgebra_rightMul_ne_zero
    scaleThreeHalfAlpha scaleThreeScaleDeriv
    scaleThreeHalfAlpha_isAlphaCentroid scaleThreeScaleDeriv_isAlphaDerivation
  rw [HomDialgebra.isAlphaPowDerivation_one_iff] at h1
  have h2 := congr_fun (h1.2.1 (Pi.single 0 1) (Pi.single 0 1)) 1
  simp [scaleThreeHomDialgebra_leftMul, scaleThreeHomDialgebra_homMap, scaleThreeMul_apply,
    scaleThreeHalfAlpha, scaleThreeScaleDeriv, scaleThreeAlpha_apply_zero] at h2
  norm_num at h2

/-- Refutation of Proposition 5.5 under general $\alpha$: composing an $\alpha$-centroid with an
$\alpha$-derivation produces an $\alpha^2$-derivation rather than an $\alpha$-derivation. -/
theorem refute_prop55_centroid_comp_derivation :
    ¬ (∀ (B : Type) [AddCommGroup B] [Module ℂ B] (H : HomDialgebra ℂ B),
        H.IsMultiplicative → H.leftMul ≠ 0 → H.rightMul ≠ 0 →
        ∀ (φ d : B →ₗ[ℂ] B),
          H.IsAlphaCentroid φ → H.IsAlphaPowDerivation 1 d →
          H.IsAlphaPowDerivation 1 (φ.comp d)) :=
  refute_prop54_i_centroid_comp_derivation

/-- Bilinear product on $\mathbb{C}^3$ given by $(x \bullet y)_0 = x_0 y_0$ and zero in
coordinates $1$ and $2$. -/
@[expose] def centerCounterMul : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) :=
  LinearMap.mk₂ ℂ
    (fun x y ↦ Pi.single (0 : Fin 3) (x 0 * y 0))
    (fun x₁ x₂ y ↦ by simp [add_mul, Pi.single_add])
    (fun c x y ↦ by ext i; simp [Pi.single_apply, mul_assoc])
    (fun x y₁ y₂ ↦ by simp [mul_add, Pi.single_add])
    (fun c x y ↦ by ext i; simp [Pi.single_apply, mul_left_comm])

theorem centerCounterMul_apply (x y : Fin 3 → ℂ) :
    centerCounterMul x y = Pi.single (0 : Fin 3) (x 0 * y 0) := rfl

/-- Twisting map $\alpha(x_0, x_1, x_2) = (x_0, 0, 2 x_2)$ on $\mathbb{C}^3$. -/
@[expose] def centerCounterAlpha : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) where
  toFun x := ![x 0, 0, 2 * x 2]
  map_add' x y := by ext i; fin_cases i <;> simp [mul_add]
  map_smul' c x := by ext i; fin_cases i <;> simp; ring

/-- A 3-dimensional multiplicative complex Hom-associative dialgebra with
$e_0 \dashv e_0 = e_0 \vdash e_0 = e_0$ and $\alpha = \mathrm{diag}(1, 0, 2)$, used to refute
Proposition 5.6 ($\mathcal{C}(H) = \mathrm{Cent}_{(\alpha)}(H) \cap \mathrm{Der}_\alpha(H)$). -/
@[expose] def centerCounterHomDialgebra : HomDialgebra ℂ (Fin 3 → ℂ) where
  leftMul := centerCounterMul
  rightMul := centerCounterMul
  homMap := centerCounterAlpha
  left_left_homAssoc' x y z := by
    ext i; fin_cases i <;> simp [centerCounterMul_apply, centerCounterAlpha]; ring
  left_right_homAssoc' x y z := by
    ext i; fin_cases i <;> simp [centerCounterMul_apply, centerCounterAlpha]; ring
  right_left_homAssoc' x y z := by
    ext i; fin_cases i <;> simp [centerCounterMul_apply, centerCounterAlpha]; ring
  left_right_right_homAssoc' x y z := by
    ext i; fin_cases i <;> simp [centerCounterMul_apply, centerCounterAlpha]; ring
  right_right_homAssoc' x y z := by
    ext i; fin_cases i <;> simp [centerCounterMul_apply, centerCounterAlpha]; ring

theorem centerCounterHomDialgebra_leftMul :
    centerCounterHomDialgebra.leftMul = centerCounterMul := rfl
theorem centerCounterHomDialgebra_rightMul :
    centerCounterHomDialgebra.rightMul = centerCounterMul := rfl
theorem centerCounterHomDialgebra_homMap :
    centerCounterHomDialgebra.homMap = centerCounterAlpha := rfl

theorem isMultiplicative_centerCounterHomDialgebra :
    centerCounterHomDialgebra.IsMultiplicative := by
  refine ⟨fun x y ↦ ?_, fun x y ↦ ?_⟩ <;>
  · ext i; fin_cases i <;>
      simp [centerCounterHomDialgebra_leftMul, centerCounterHomDialgebra_rightMul,
        centerCounterHomDialgebra_homMap, centerCounterMul_apply, centerCounterAlpha]

theorem centerCounterHomDialgebra_leftMul_ne_zero : centerCounterHomDialgebra.leftMul ≠ 0 := by
  intro h
  have h0 :=
    congr_fun (LinearMap.congr_fun (LinearMap.congr_fun h (Pi.single 0 1)) (Pi.single 0 1)) 0
  simp [centerCounterHomDialgebra_leftMul, centerCounterMul_apply] at h0

theorem centerCounterHomDialgebra_rightMul_ne_zero : centerCounterHomDialgebra.rightMul ≠ 0 :=
  centerCounterHomDialgebra_leftMul_ne_zero

/-- Linear endomorphism $(x_0, x_1, x_2) \mapsto (0, x_2, 0)$ on $\mathbb{C}^3$: a central
derivation of `centerCounterHomDialgebra` that does not commute with $\alpha$. -/
def centerCounterShift : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) where
  toFun x := ![0, x 2, 0]
  map_add' x y := by ext i; fin_cases i <;> simp
  map_smul' c x := by ext i; fin_cases i <;> simp

/-- Refutation of Proposition 5.6 under general $\alpha$: on `centerCounterHomDialgebra`,
`centerCounterShift` is a central derivation ($\mathcal{C}(H)$) yet is neither an
$\alpha$-centroid nor an $\alpha$-derivation. -/
theorem refute_prop56_centralDerivation_eq_inter :
    ¬ (∀ (B : Type) [AddCommGroup B] [Module ℂ B] (H : HomDialgebra ℂ B),
        H.IsMultiplicative → H.leftMul ≠ 0 → H.rightMul ≠ 0 →
        ∀ (ψ : B →ₗ[ℂ] B),
          H.IsCentralDerivation ψ ↔ H.IsAlphaCentroid ψ ∧ H.IsAlphaPowDerivation 1 ψ) := by
  intro h
  have h1 := h (Fin 3 → ℂ) centerCounterHomDialgebra isMultiplicative_centerCounterHomDialgebra
    centerCounterHomDialgebra_leftMul_ne_zero centerCounterHomDialgebra_rightMul_ne_zero
    centerCounterShift
  have hcd : centerCounterHomDialgebra.IsCentralDerivation centerCounterShift := by
    rw [HomDialgebra.isCentralDerivation_iff]
    refine ⟨fun x ↦ ?_, fun x y ↦ ⟨?_, ?_⟩⟩
    · rw [HomDialgebra.mem_homCenter_iff]
      intro y
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
      · ext i; fin_cases i <;>
          simp [centerCounterHomDialgebra_leftMul, centerCounterHomDialgebra_rightMul,
            centerCounterHomDialgebra_homMap, centerCounterMul_apply, centerCounterAlpha,
            centerCounterShift]
    · ext i; fin_cases i <;>
        simp [centerCounterHomDialgebra_leftMul, centerCounterMul_apply, centerCounterShift]
    · ext i; fin_cases i <;>
        simp [centerCounterHomDialgebra_rightMul, centerCounterMul_apply, centerCounterShift]
  have hcent := (h1.mp hcd).1
  have hcomm := congr_fun (hcent.comm_homMap_apply (Pi.single 2 1)) 1
  simp [centerCounterHomDialgebra_homMap, centerCounterAlpha, centerCounterShift] at hcomm

/-- Refutation of Proposition 5.7(ii) under general $\alpha$: on `scaleThreeHomDialgebra`,
`scaleThreeScaleDeriv` and `scaleThreeHalfAlpha` commute (so their commutator is $0$, a central
$\alpha$-derivation), yet `scaleThreeScaleDeriv ∘ scaleThreeHalfAlpha` is not an
$\alpha$-derivation. -/
theorem refute_prop57_ii_comp_iff_commutator_central :
    ¬ (∀ (B : Type) [AddCommGroup B] [Module ℂ B] (H : HomDialgebra ℂ B),
        H.IsMultiplicative → H.leftMul ≠ 0 → H.rightMul ≠ 0 →
        ∀ (φ d : B →ₗ[ℂ] B),
          H.IsAlphaCentroid φ → H.IsAlphaPowDerivation 1 d →
          (H.IsAlphaPowDerivation 1 (d.comp φ) ↔
            H.IsCentralDerivation (d.comp φ - φ.comp d) ∧
              H.IsAlphaPowDerivation 1 (d.comp φ - φ.comp d))) := by
  intro h
  have h1 := h (Fin 3 → ℂ) scaleThreeHomDialgebra isMultiplicative_scaleThreeHomDialgebra
    scaleThreeHomDialgebra_leftMul_ne_zero scaleThreeHomDialgebra_rightMul_ne_zero
    scaleThreeHalfAlpha scaleThreeScaleDeriv
    scaleThreeHalfAlpha_isAlphaCentroid scaleThreeScaleDeriv_isAlphaDerivation
  have hcomm_zero :
      scaleThreeScaleDeriv.comp scaleThreeHalfAlpha -
        scaleThreeHalfAlpha.comp scaleThreeScaleDeriv = 0 := by
    ext x i; fin_cases i <;> simp [scaleThreeScaleDeriv, scaleThreeHalfAlpha]; ring
  have hrhs :
      scaleThreeHomDialgebra.IsCentralDerivation
        (scaleThreeScaleDeriv.comp scaleThreeHalfAlpha -
          scaleThreeHalfAlpha.comp scaleThreeScaleDeriv) ∧
      scaleThreeHomDialgebra.IsAlphaPowDerivation 1
        (scaleThreeScaleDeriv.comp scaleThreeHalfAlpha -
          scaleThreeHalfAlpha.comp scaleThreeScaleDeriv) := by
    rw [hcomm_zero]
    exact ⟨scaleThreeHomDialgebra.isCentralDerivation_zero,
      scaleThreeHomDialgebra.isAlphaPowDerivation_zero 1⟩
  have hlhs := h1.mpr hrhs
  rw [HomDialgebra.isAlphaPowDerivation_one_iff] at hlhs
  have h2 := congr_fun (hlhs.2.1 (Pi.single 0 1) (Pi.single 0 1)) 1
  simp [scaleThreeHomDialgebra_leftMul, scaleThreeHomDialgebra_homMap, scaleThreeMul_apply,
    scaleThreeHalfAlpha, scaleThreeScaleDeriv, scaleThreeAlpha_apply_zero] at h2
  norm_num at h2

/-- Bilinear product on $\mathbb{C}^4$ with $e_0 \bullet e_0 = e_2$,
$e_0 \bullet e_1 = e_1 \bullet e_0 = e_3$, and all other basis products zero. -/
@[expose] def twoGenNilpMul : (Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ) :=
  LinearMap.mk₂ ℂ
    (fun x y ↦ ![0, 0, x 0 * y 0, x 0 * y 1 + x 1 * y 0])
    (fun x₁ x₂ y ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun c x y ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun x y₁ y₂ ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun c x y ↦ by ext i; fin_cases i <;> simp <;> ring)

theorem twoGenNilpMul_apply (x y : Fin 4 → ℂ) :
    twoGenNilpMul x y = ![0, 0, x 0 * y 0, x 0 * y 1 + x 1 * y 0] := rfl

/-- Twisting map $\alpha = \mathrm{diag}(2, 2, 4, 4)$ on $\mathbb{C}^4$. -/
@[expose] def twoGenNilpAlpha : (Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ) where
  toFun x := ![2 * x 0, 2 * x 1, 4 * x 2, 4 * x 3]
  map_add' x y := by ext i; fin_cases i <;> simp [mul_add]
  map_smul' c x := by ext i; fin_cases i <;> simp <;> ring

theorem twoGenNilpAlpha_apply (x : Fin 4 → ℂ) :
    twoGenNilpAlpha x = ![2 * x 0, 2 * x 1, 4 * x 2, 4 * x 3] := rfl

/-- A 4-dimensional multiplicative complex Hom-associative dialgebra with bijective
twisting map $\alpha = \mathrm{diag}(2, 2, 4, 4)$, used to refute Proposition 5.4(ii). -/
@[expose] def twoGenNilpHomDialgebra : HomDialgebra ℂ (Fin 4 → ℂ) where
  leftMul := twoGenNilpMul
  rightMul := twoGenNilpMul
  homMap := twoGenNilpAlpha
  left_left_homAssoc' x y z := by
    ext i; fin_cases i <;> simp [twoGenNilpMul_apply, twoGenNilpAlpha_apply]
  left_right_homAssoc' x y z := by
    ext i; fin_cases i <;> simp [twoGenNilpMul_apply, twoGenNilpAlpha_apply]
  right_left_homAssoc' x y z := by
    ext i; fin_cases i <;> simp [twoGenNilpMul_apply, twoGenNilpAlpha_apply]
  left_right_right_homAssoc' x y z := by
    ext i; fin_cases i <;> simp [twoGenNilpMul_apply, twoGenNilpAlpha_apply]
  right_right_homAssoc' x y z := by
    ext i; fin_cases i <;> simp [twoGenNilpMul_apply, twoGenNilpAlpha_apply]

theorem twoGenNilpHomDialgebra_leftMul : twoGenNilpHomDialgebra.leftMul = twoGenNilpMul := rfl
theorem twoGenNilpHomDialgebra_rightMul : twoGenNilpHomDialgebra.rightMul = twoGenNilpMul := rfl
theorem twoGenNilpHomDialgebra_homMap : twoGenNilpHomDialgebra.homMap = twoGenNilpAlpha := rfl

theorem isMultiplicative_twoGenNilpHomDialgebra : twoGenNilpHomDialgebra.IsMultiplicative := by
  refine ⟨fun x y ↦ ?_, fun x y ↦ ?_⟩ <;>
  · ext i; fin_cases i <;>
      simp [twoGenNilpHomDialgebra_leftMul, twoGenNilpHomDialgebra_rightMul,
        twoGenNilpHomDialgebra_homMap, twoGenNilpMul_apply, twoGenNilpAlpha_apply] <;>
      ring

theorem twoGenNilpHomDialgebra_leftMul_ne_zero : twoGenNilpHomDialgebra.leftMul ≠ 0 := by
  intro h
  have h0 := congr_fun
    (LinearMap.congr_fun (LinearMap.congr_fun h (Pi.single 0 1)) (Pi.single 0 1)) 2
  simp [twoGenNilpHomDialgebra_leftMul, twoGenNilpMul_apply] at h0

theorem twoGenNilpHomDialgebra_rightMul_ne_zero : twoGenNilpHomDialgebra.rightMul ≠ 0 :=
  twoGenNilpHomDialgebra_leftMul_ne_zero

theorem bijective_twoGenNilpHomDialgebra_homMap :
    Function.Bijective twoGenNilpHomDialgebra.homMap := by
  refine ⟨fun x y hxy ↦ ?_, fun y ↦ ?_⟩
  · ext i; fin_cases i
    · have h0 := congr_fun hxy 0
      simp only [twoGenNilpHomDialgebra_homMap, twoGenNilpAlpha_apply] at h0
      exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) h0
    · have h1 := congr_fun hxy 1
      simp only [twoGenNilpHomDialgebra_homMap, twoGenNilpAlpha_apply] at h1
      exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) h1
    · have h2 := congr_fun hxy 2
      simp only [twoGenNilpHomDialgebra_homMap, twoGenNilpAlpha_apply] at h2
      exact mul_left_cancel₀ (by norm_num : (4 : ℂ) ≠ 0) h2
    · have h3 := congr_fun hxy 3
      simp only [twoGenNilpHomDialgebra_homMap, twoGenNilpAlpha_apply] at h3
      exact mul_left_cancel₀ (by norm_num : (4 : ℂ) ≠ 0) h3
  · refine ⟨![y 0 / 2, y 1 / 2, y 2 / 4, y 3 / 4], ?_⟩
    ext i; fin_cases i <;>
      (simp [twoGenNilpHomDialgebra_homMap, twoGenNilpAlpha_apply]; ring)

/-- Nilpotent $\alpha$-centroid $\varphi(x_0, x_1, x_2, x_3) = (0, x_0, 0, 2 x_2)$ on
`twoGenNilpHomDialgebra`. -/
def twoGenNilpCentroid : (Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ) where
  toFun x := ![0, x 0, 0, 2 * x 2]
  map_add' x y := by ext i; fin_cases i <;> simp [mul_add]
  map_smul' c x := by ext i; fin_cases i <;> simp [mul_left_comm]

/-- Diagonal $\alpha$-derivation $d = \mathrm{diag}(1, 2, 4, 6)$ on `twoGenNilpHomDialgebra`. -/
def twoGenNilpDeriv : (Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ) where
  toFun x := ![x 0, 2 * x 1, 4 * x 2, 6 * x 3]
  map_add' x y := by ext i; fin_cases i <;> simp [mul_add]
  map_smul' c x := by ext i; fin_cases i <;> simp <;> ring

private theorem twoGenNilpCentroid_isAlphaCentroid :
    twoGenNilpHomDialgebra.IsAlphaCentroid twoGenNilpCentroid := by
  rw [HomDialgebra.isAlphaCentroid_iff]
  refine ⟨?_, fun x y ↦ ⟨?_, ?_⟩, fun x y ↦ ⟨?_, ?_⟩⟩
  · ext x i; fin_cases i <;>
      simp [twoGenNilpHomDialgebra_homMap, twoGenNilpCentroid, twoGenNilpAlpha_apply]; ring
  · ext i; fin_cases i <;>
      simp [twoGenNilpHomDialgebra_leftMul, twoGenNilpHomDialgebra_homMap,
        twoGenNilpCentroid, twoGenNilpMul_apply, twoGenNilpAlpha_apply]; ring
  · ext i; fin_cases i <;>
      simp [twoGenNilpHomDialgebra_leftMul, twoGenNilpHomDialgebra_homMap,
        twoGenNilpCentroid, twoGenNilpMul_apply, twoGenNilpAlpha_apply]; ring
  · ext i; fin_cases i <;>
      simp [twoGenNilpHomDialgebra_rightMul, twoGenNilpHomDialgebra_homMap,
        twoGenNilpCentroid, twoGenNilpMul_apply, twoGenNilpAlpha_apply]; ring
  · ext i; fin_cases i <;>
      simp [twoGenNilpHomDialgebra_rightMul, twoGenNilpHomDialgebra_homMap,
        twoGenNilpCentroid, twoGenNilpMul_apply, twoGenNilpAlpha_apply]; ring

private theorem twoGenNilpDeriv_isAlphaDerivation :
    twoGenNilpHomDialgebra.IsAlphaPowDerivation 1 twoGenNilpDeriv := by
  rw [HomDialgebra.isAlphaPowDerivation_one_iff]
  refine ⟨?_, fun x y ↦ ?_, fun x y ↦ ?_⟩
  · ext x i; fin_cases i <;>
      simp [twoGenNilpHomDialgebra_homMap, twoGenNilpDeriv, twoGenNilpAlpha_apply]; ring
  · ext i; fin_cases i <;>
      simp [twoGenNilpHomDialgebra_leftMul, twoGenNilpHomDialgebra_homMap,
        twoGenNilpDeriv, twoGenNilpMul_apply, twoGenNilpAlpha_apply] <;> ring
  · ext i; fin_cases i <;>
      simp [twoGenNilpHomDialgebra_rightMul, twoGenNilpHomDialgebra_homMap,
        twoGenNilpDeriv, twoGenNilpMul_apply, twoGenNilpAlpha_apply] <;> ring

/-- Refutation of Proposition 5.4(ii) under general $\alpha$ (even for bijective $\alpha$):
on `twoGenNilpHomDialgebra`, `twoGenNilpCentroid` is an $\alpha$-centroid and
`twoGenNilpDeriv` is an $\alpha$-derivation, yet their commutator $[\varphi, d]$ is not an
$\alpha$-centroid. -/
theorem refute_prop54_ii_centroid_commutator_derivation :
    ¬ (∀ (B : Type) [AddCommGroup B] [Module ℂ B] (H : HomDialgebra ℂ B),
        H.IsMultiplicative → H.leftMul ≠ 0 → H.rightMul ≠ 0 → Function.Bijective H.homMap →
        ∀ (φ d : B →ₗ[ℂ] B),
          H.IsAlphaCentroid φ → H.IsAlphaPowDerivation 1 d →
          H.IsAlphaCentroid (φ.comp d - d.comp φ)) := by
  intro h
  have h1 := h (Fin 4 → ℂ) twoGenNilpHomDialgebra isMultiplicative_twoGenNilpHomDialgebra
    twoGenNilpHomDialgebra_leftMul_ne_zero twoGenNilpHomDialgebra_rightMul_ne_zero
    bijective_twoGenNilpHomDialgebra_homMap
    twoGenNilpCentroid twoGenNilpDeriv
    twoGenNilpCentroid_isAlphaCentroid twoGenNilpDeriv_isAlphaDerivation
  have h2 := congr_fun (h1.map_leftMul_left (Pi.single 0 1) (Pi.single 0 1)) 3
  simp [twoGenNilpHomDialgebra_leftMul, twoGenNilpHomDialgebra_homMap, twoGenNilpMul_apply,
    twoGenNilpCentroid, twoGenNilpDeriv, twoGenNilpAlpha_apply] at h2
  norm_num at h2

/-- Bilinear product on $\mathbb{C}^4$ with $e_0 \bullet e_1 = e_2$ and all other basis
products zero. -/
@[expose] def commCentCounterMul : (Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ) :=
  LinearMap.mk₂ ℂ
    (fun x y ↦ Pi.single (2 : Fin 4) (x 0 * y 1))
    (fun x₁ x₂ y ↦ by simp [add_mul, Pi.single_add])
    (fun c x y ↦ by ext i; simp [Pi.single_apply, mul_assoc])
    (fun x y₁ y₂ ↦ by simp [mul_add, Pi.single_add])
    (fun c x y ↦ by ext i; simp [Pi.single_apply, mul_left_comm])

theorem commCentCounterMul_apply (x y : Fin 4 → ℂ) :
    commCentCounterMul x y = Pi.single (2 : Fin 4) (x 0 * y 1) := rfl

/-- Twisting map $\alpha = \mathrm{diag}(1, 0, 0, 1)$ on $\mathbb{C}^4$. -/
@[expose] def commCentCounterAlpha : (Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ) where
  toFun x := ![x 0, 0, 0, x 3]
  map_add' x y := by ext i; fin_cases i <;> simp
  map_smul' c x := by ext i; fin_cases i <;> simp

theorem commCentCounterAlpha_apply (x : Fin 4 → ℂ) :
    commCentCounterAlpha x = ![x 0, 0, 0, x 3] := rfl

/-- A 4-dimensional multiplicative complex Hom-associative dialgebra with $e_0 \bullet e_1 = e_2$
and $\alpha = \mathrm{diag}(1, 0, 0, 1)$, used to refute Proposition 5.4(iii) under general
$\alpha$. -/
@[expose] def commCentCounterHomDialgebra : HomDialgebra ℂ (Fin 4 → ℂ) where
  leftMul := commCentCounterMul
  rightMul := commCentCounterMul
  homMap := commCentCounterAlpha
  left_left_homAssoc' x y z := by
    ext i; fin_cases i <;> simp [commCentCounterMul_apply, commCentCounterAlpha_apply]
  left_right_homAssoc' x y z := by
    ext i; fin_cases i <;> simp [commCentCounterMul_apply, commCentCounterAlpha_apply]
  right_left_homAssoc' x y z := by
    ext i; fin_cases i <;> simp [commCentCounterMul_apply, commCentCounterAlpha_apply]
  left_right_right_homAssoc' x y z := by
    ext i; fin_cases i <;> simp [commCentCounterMul_apply, commCentCounterAlpha_apply]
  right_right_homAssoc' x y z := by
    ext i; fin_cases i <;> simp [commCentCounterMul_apply, commCentCounterAlpha_apply]

theorem commCentCounterHomDialgebra_leftMul :
    commCentCounterHomDialgebra.leftMul = commCentCounterMul := rfl
theorem commCentCounterHomDialgebra_rightMul :
    commCentCounterHomDialgebra.rightMul = commCentCounterMul := rfl
theorem commCentCounterHomDialgebra_homMap :
    commCentCounterHomDialgebra.homMap = commCentCounterAlpha := rfl

theorem isMultiplicative_commCentCounterHomDialgebra :
    commCentCounterHomDialgebra.IsMultiplicative := by
  refine ⟨fun x y ↦ ?_, fun x y ↦ ?_⟩ <;>
  · ext i; fin_cases i <;>
      simp [commCentCounterHomDialgebra_leftMul, commCentCounterHomDialgebra_rightMul,
        commCentCounterHomDialgebra_homMap, commCentCounterMul_apply, commCentCounterAlpha_apply]

theorem commCentCounterHomDialgebra_leftMul_ne_zero :
    commCentCounterHomDialgebra.leftMul ≠ 0 := by
  intro h
  have h0 := congr_fun
    (LinearMap.congr_fun (LinearMap.congr_fun h (Pi.single 0 1)) (Pi.single 1 1)) 2
  simp [commCentCounterHomDialgebra_leftMul, commCentCounterMul_apply] at h0

theorem commCentCounterHomDialgebra_rightMul_ne_zero :
    commCentCounterHomDialgebra.rightMul ≠ 0 :=
  commCentCounterHomDialgebra_leftMul_ne_zero

/-- Shift $\alpha$-centroid $\varphi(x_0, x_1, x_2, x_3) = (0, 0, 0, x_0)$ on
`commCentCounterHomDialgebra`. -/
def commCentCounterPhi : (Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ) where
  toFun x := ![0, 0, 0, x 0]
  map_add' x y := by ext i; fin_cases i <;> simp
  map_smul' c x := by ext i; fin_cases i <;> simp

/-- Reverse shift $\alpha$-centroid $\psi(x_0, x_1, x_2, x_3) = (x_3, 0, 0, 0)$ on
`commCentCounterHomDialgebra`. -/
def commCentCounterPsi : (Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ) where
  toFun x := ![x 3, 0, 0, 0]
  map_add' x y := by ext i; fin_cases i <;> simp
  map_smul' c x := by ext i; fin_cases i <;> simp

private theorem commCentCounterPhi_isAlphaCentroid :
    commCentCounterHomDialgebra.IsAlphaCentroid commCentCounterPhi := by
  rw [HomDialgebra.isAlphaCentroid_iff]
  refine ⟨?_, fun x y ↦ ⟨?_, ?_⟩, fun x y ↦ ⟨?_, ?_⟩⟩
  · ext x i; fin_cases i <;>
      simp [commCentCounterHomDialgebra_homMap, commCentCounterPhi, commCentCounterAlpha_apply]
  · ext i; fin_cases i <;>
      simp [commCentCounterHomDialgebra_leftMul, commCentCounterHomDialgebra_homMap,
        commCentCounterPhi, commCentCounterMul_apply, commCentCounterAlpha_apply]
  · ext i; fin_cases i <;>
      simp [commCentCounterHomDialgebra_leftMul, commCentCounterHomDialgebra_homMap,
        commCentCounterPhi, commCentCounterMul_apply, commCentCounterAlpha_apply]
  · ext i; fin_cases i <;>
      simp [commCentCounterHomDialgebra_rightMul, commCentCounterHomDialgebra_homMap,
        commCentCounterPhi, commCentCounterMul_apply, commCentCounterAlpha_apply]
  · ext i; fin_cases i <;>
      simp [commCentCounterHomDialgebra_rightMul, commCentCounterHomDialgebra_homMap,
        commCentCounterPhi, commCentCounterMul_apply, commCentCounterAlpha_apply]

private theorem commCentCounterPsi_isAlphaCentroid :
    commCentCounterHomDialgebra.IsAlphaCentroid commCentCounterPsi := by
  rw [HomDialgebra.isAlphaCentroid_iff]
  refine ⟨?_, fun x y ↦ ⟨?_, ?_⟩, fun x y ↦ ⟨?_, ?_⟩⟩
  · ext x i; fin_cases i <;>
      simp [commCentCounterHomDialgebra_homMap, commCentCounterPsi, commCentCounterAlpha_apply]
  · ext i; fin_cases i <;>
      simp [commCentCounterHomDialgebra_leftMul, commCentCounterHomDialgebra_homMap,
        commCentCounterPsi, commCentCounterMul_apply, commCentCounterAlpha_apply]
  · ext i; fin_cases i <;>
      simp [commCentCounterHomDialgebra_leftMul, commCentCounterHomDialgebra_homMap,
        commCentCounterPsi, commCentCounterMul_apply, commCentCounterAlpha_apply]
  · ext i; fin_cases i <;>
      simp [commCentCounterHomDialgebra_rightMul, commCentCounterHomDialgebra_homMap,
        commCentCounterPsi, commCentCounterMul_apply, commCentCounterAlpha_apply]
  · ext i; fin_cases i <;>
      simp [commCentCounterHomDialgebra_rightMul, commCentCounterHomDialgebra_homMap,
        commCentCounterPsi, commCentCounterMul_apply, commCentCounterAlpha_apply]

/-- Refutation of Proposition 5.4(iii) under general $\alpha$: on `commCentCounterHomDialgebra`,
`commCentCounterPhi` and `commCentCounterPsi` are $\alpha$-centroids, yet the image of their
commutator $[\varphi, \psi]$ does not lie in the twisted center $Z_\alpha(H)$ (so $[\varphi, \psi]$
is not a central derivation). -/
theorem refute_prop54_iii_commutator_centroid_central :
    ¬ (∀ (B : Type) [AddCommGroup B] [Module ℂ B] (H : HomDialgebra ℂ B),
        H.IsMultiplicative → H.leftMul ≠ 0 → H.rightMul ≠ 0 →
        ∀ (φ ψ : B →ₗ[ℂ] B),
          H.IsAlphaCentroid φ → H.IsAlphaCentroid ψ →
          H.IsCentralDerivation (φ.comp ψ - ψ.comp φ)) := by
  intro h
  have h1 := h (Fin 4 → ℂ) commCentCounterHomDialgebra
    isMultiplicative_commCentCounterHomDialgebra
    commCentCounterHomDialgebra_leftMul_ne_zero commCentCounterHomDialgebra_rightMul_ne_zero
    commCentCounterPhi commCentCounterPsi
    commCentCounterPhi_isAlphaCentroid commCentCounterPsi_isAlphaCentroid
  rw [HomDialgebra.isCentralDerivation_iff] at h1
  have hmem := (HomDialgebra.mem_homCenter_iff.mp (h1.1 (Pi.single 0 1))) (Pi.single 1 1)
  have h2 := congr_fun hmem.1 2
  simp [commCentCounterHomDialgebra_leftMul, commCentCounterHomDialgebra_homMap,
    commCentCounterMul_apply, commCentCounterPhi, commCentCounterPsi,
    commCentCounterAlpha_apply] at h2

/-- Bilinear product on $\mathbb{C}^3$ with $e_0 \bullet e_1 = e_2$ and all other basis
products zero. -/
@[expose] def compCentCounterMul : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) :=
  LinearMap.mk₂ ℂ
    (fun x y ↦ Pi.single (2 : Fin 3) (x 0 * y 1))
    (fun x₁ x₂ y ↦ by simp [add_mul, Pi.single_add])
    (fun c x y ↦ by ext i; simp [Pi.single_apply, mul_assoc])
    (fun x y₁ y₂ ↦ by simp [mul_add, Pi.single_add])
    (fun c x y ↦ by ext i; simp [Pi.single_apply, mul_left_comm])

theorem compCentCounterMul_apply (x y : Fin 3 → ℂ) :
    compCentCounterMul x y = Pi.single (2 : Fin 3) (x 0 * y 1) := rfl

/-- Twisting map $\alpha = \mathrm{diag}(2, 0, 0)$ on $\mathbb{C}^3$. -/
@[expose] def compCentCounterAlpha : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) where
  toFun x := ![2 * x 0, 0, 0]
  map_add' x y := by ext i; fin_cases i <;> simp [mul_add]
  map_smul' c x := by ext i; fin_cases i <;> simp; ring

theorem compCentCounterAlpha_apply (x : Fin 3 → ℂ) :
    compCentCounterAlpha x = ![2 * x 0, 0, 0] := rfl

/-- A 3-dimensional multiplicative complex Hom-associative dialgebra with $e_0 \bullet e_1 = e_2$
and $\alpha = \mathrm{diag}(2, 0, 0)$, used to refute Proposition 5.7(i) under general $\alpha$. -/
@[expose] def compCentCounterHomDialgebra : HomDialgebra ℂ (Fin 3 → ℂ) where
  leftMul := compCentCounterMul
  rightMul := compCentCounterMul
  homMap := compCentCounterAlpha
  left_left_homAssoc' x y z := by
    ext i; fin_cases i <;> simp [compCentCounterMul_apply, compCentCounterAlpha_apply]
  left_right_homAssoc' x y z := by
    ext i; fin_cases i <;> simp [compCentCounterMul_apply, compCentCounterAlpha_apply]
  right_left_homAssoc' x y z := by
    ext i; fin_cases i <;> simp [compCentCounterMul_apply, compCentCounterAlpha_apply]
  left_right_right_homAssoc' x y z := by
    ext i; fin_cases i <;> simp [compCentCounterMul_apply, compCentCounterAlpha_apply]
  right_right_homAssoc' x y z := by
    ext i; fin_cases i <;> simp [compCentCounterMul_apply, compCentCounterAlpha_apply]

theorem compCentCounterHomDialgebra_leftMul :
    compCentCounterHomDialgebra.leftMul = compCentCounterMul := rfl
theorem compCentCounterHomDialgebra_rightMul :
    compCentCounterHomDialgebra.rightMul = compCentCounterMul := rfl
theorem compCentCounterHomDialgebra_homMap :
    compCentCounterHomDialgebra.homMap = compCentCounterAlpha := rfl

theorem isMultiplicative_compCentCounterHomDialgebra :
    compCentCounterHomDialgebra.IsMultiplicative := by
  refine ⟨fun x y ↦ ?_, fun x y ↦ ?_⟩ <;>
  · ext i; fin_cases i <;>
      simp [compCentCounterHomDialgebra_leftMul, compCentCounterHomDialgebra_rightMul,
        compCentCounterHomDialgebra_homMap, compCentCounterMul_apply, compCentCounterAlpha_apply]

theorem compCentCounterHomDialgebra_leftMul_ne_zero :
    compCentCounterHomDialgebra.leftMul ≠ 0 := by
  intro h
  have h0 := congr_fun
    (LinearMap.congr_fun (LinearMap.congr_fun h (Pi.single 0 1)) (Pi.single 1 1)) 2
  simp [compCentCounterHomDialgebra_leftMul, compCentCounterMul_apply] at h0

theorem compCentCounterHomDialgebra_rightMul_ne_zero :
    compCentCounterHomDialgebra.rightMul ≠ 0 :=
  compCentCounterHomDialgebra_leftMul_ne_zero

/-- First-coordinate projection $P(x_0, x_1, x_2) = (x_0, 0, 0)$ on `compCentCounterHomDialgebra`,
which is simultaneously an $\alpha$-centroid and an $\alpha$-derivation. -/
def compCentCounterProj : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) where
  toFun x := ![x 0, 0, 0]
  map_add' x y := by ext i; fin_cases i <;> simp
  map_smul' c x := by ext i; fin_cases i <;> simp

private theorem compCentCounterProj_isAlphaCentroid :
    compCentCounterHomDialgebra.IsAlphaCentroid compCentCounterProj := by
  rw [HomDialgebra.isAlphaCentroid_iff]
  refine ⟨?_, fun x y ↦ ⟨?_, ?_⟩, fun x y ↦ ⟨?_, ?_⟩⟩
  · ext x i; fin_cases i <;>
      simp [compCentCounterHomDialgebra_homMap, compCentCounterProj, compCentCounterAlpha_apply]
  · ext i; fin_cases i <;>
      simp [compCentCounterHomDialgebra_leftMul, compCentCounterHomDialgebra_homMap,
        compCentCounterProj, compCentCounterMul_apply, compCentCounterAlpha_apply]
  · ext i; fin_cases i <;>
      simp [compCentCounterHomDialgebra_leftMul, compCentCounterHomDialgebra_homMap,
        compCentCounterProj, compCentCounterMul_apply, compCentCounterAlpha_apply]
  · ext i; fin_cases i <;>
      simp [compCentCounterHomDialgebra_rightMul, compCentCounterHomDialgebra_homMap,
        compCentCounterProj, compCentCounterMul_apply, compCentCounterAlpha_apply]
  · ext i; fin_cases i <;>
      simp [compCentCounterHomDialgebra_rightMul, compCentCounterHomDialgebra_homMap,
        compCentCounterProj, compCentCounterMul_apply, compCentCounterAlpha_apply]

private theorem compCentCounterProj_isAlphaDerivation :
    compCentCounterHomDialgebra.IsAlphaPowDerivation 1 compCentCounterProj := by
  rw [HomDialgebra.isAlphaPowDerivation_one_iff]
  refine ⟨?_, fun x y ↦ ?_, fun x y ↦ ?_⟩
  · ext x i; fin_cases i <;>
      simp [compCentCounterHomDialgebra_homMap, compCentCounterProj, compCentCounterAlpha_apply]
  · ext i; fin_cases i <;>
      simp [compCentCounterHomDialgebra_leftMul, compCentCounterHomDialgebra_homMap,
        compCentCounterProj, compCentCounterMul_apply, compCentCounterAlpha_apply]
  · ext i; fin_cases i <;>
      simp [compCentCounterHomDialgebra_rightMul, compCentCounterHomDialgebra_homMap,
        compCentCounterProj, compCentCounterMul_apply, compCentCounterAlpha_apply]

/-- Refutation of Proposition 5.7(i) under general $\alpha$: on `compCentCounterHomDialgebra`,
`compCentCounterProj` is both an $\alpha$-centroid and an $\alpha$-derivation and equals its own
square ($P \circ P = P \in \mathrm{Cent}_{(\alpha)}(H)$), yet $P \circ P$ does not map into the
twisted center $Z_\alpha(H)$ and hence is not a central derivation. -/
theorem refute_prop57_i_comp_iff_central :
    ¬ (∀ (B : Type) [AddCommGroup B] [Module ℂ B] (H : HomDialgebra ℂ B),
        H.IsMultiplicative → H.leftMul ≠ 0 → H.rightMul ≠ 0 →
        ∀ (φ d : B →ₗ[ℂ] B),
          H.IsAlphaCentroid φ → H.IsAlphaPowDerivation 1 d →
          (H.IsAlphaCentroid (d.comp φ) ↔ H.IsCentralDerivation (φ.comp d))) := by
  intro h
  have h1 := h (Fin 3 → ℂ) compCentCounterHomDialgebra
    isMultiplicative_compCentCounterHomDialgebra
    compCentCounterHomDialgebra_leftMul_ne_zero compCentCounterHomDialgebra_rightMul_ne_zero
    compCentCounterProj compCentCounterProj
    compCentCounterProj_isAlphaCentroid compCentCounterProj_isAlphaDerivation
  have hidem : compCentCounterProj.comp compCentCounterProj = compCentCounterProj := by
    ext x i; fin_cases i <;> simp [compCentCounterProj]
  have hcder : compCentCounterHomDialgebra.IsCentralDerivation
      (compCentCounterProj.comp compCentCounterProj) := by
    rw [← h1, hidem]
    exact compCentCounterProj_isAlphaCentroid
  rw [HomDialgebra.isCentralDerivation_iff] at hcder
  have hmem := (HomDialgebra.mem_homCenter_iff.mp (hcder.1 (Pi.single 0 1))) (Pi.single 1 1)
  have h2 := congr_fun hmem.1 2
  simp [compCentCounterHomDialgebra_leftMul, compCentCounterHomDialgebra_homMap,
    compCentCounterMul_apply, compCentCounterProj, compCentCounterAlpha_apply] at h2

end Section51Refutations

/-! ### 3. Basis matrix equations and low-dimensional centroid refutations (Section 5.2) -/

section CentroidMatricesAndRefutations

/-- Repaired linear basis matrix characterization (`\label{Ceq2}` together with the linear
replacement for `\label{Ceq3}`–`\label{Ceq4}`, lines 2323–2327) of linear $\alpha$-centroids of a
finite-dimensional complex Hom-associative dialgebra with respect to a basis
`b : Module.Basis (Fin n) ℂ A`. -/
theorem centroid_iff_matrix_eqs {A : Type*} [AddCommGroup A] [Module ℂ A]
    (H : HomDialgebra ℂ A) {n : ℕ} (b : Module.Basis (Fin n) ℂ A) (ψ : A →ₗ[ℂ] A) :
    H.IsAlphaCentroid ψ ↔
      LinearMap.toMatrix b b ψ * LinearMap.toMatrix b b H.homMap =
        LinearMap.toMatrix b b H.homMap * LinearMap.toMatrix b b ψ ∧
      (∀ i j k : Fin n,
        (∑ t : Fin n,
          LinearMap.toMatrix b b ψ k t * b.repr (H.leftMul (b i) (b j)) t) =
        (∑ t : Fin n, ∑ s : Fin n,
          LinearMap.toMatrix b b ψ t i * LinearMap.toMatrix b b H.homMap s j *
            b.repr (H.leftMul (b t) (b s)) k) ∧
        (∑ t : Fin n,
          LinearMap.toMatrix b b ψ k t * b.repr (H.leftMul (b i) (b j)) t) =
        (∑ t : Fin n, ∑ s : Fin n,
          LinearMap.toMatrix b b H.homMap t i * LinearMap.toMatrix b b ψ s j *
            b.repr (H.leftMul (b t) (b s)) k)) ∧
      (∀ i j k : Fin n,
        (∑ t : Fin n,
          LinearMap.toMatrix b b ψ k t * b.repr (H.rightMul (b i) (b j)) t) =
        (∑ t : Fin n, ∑ s : Fin n,
          LinearMap.toMatrix b b ψ t i * LinearMap.toMatrix b b H.homMap s j *
            b.repr (H.rightMul (b t) (b s)) k) ∧
        (∑ t : Fin n,
          LinearMap.toMatrix b b ψ k t * b.repr (H.rightMul (b i) (b j)) t) =
        (∑ t : Fin n, ∑ s : Fin n,
          LinearMap.toMatrix b b H.homMap t i * LinearMap.toMatrix b b ψ s j *
            b.repr (H.rightMul (b t) (b s)) k)) :=
  H.isAlphaCentroid_iff_basis_matrix b ψ

/-- Literal quadratic basis matrix characterization printed in `\label{Ceq2}`–`\label{Ceq4}`
(`main.tex:2324–2326`), matching Definition 5.1 (`main.tex:2216–2217`) verbatim. -/
theorem quadraticCentroid_iff_matrix_eqs {A : Type*} [AddCommGroup A] [Module ℂ A]
    (H : HomDialgebra ℂ A) {n : ℕ} (b : Module.Basis (Fin n) ℂ A) (ψ : A →ₗ[ℂ] A) :
    H.IsQuadraticAlphaCentroid ψ ↔
      LinearMap.toMatrix b b ψ * LinearMap.toMatrix b b H.homMap =
        LinearMap.toMatrix b b H.homMap * LinearMap.toMatrix b b ψ ∧
      (∀ i j k : Fin n,
        (∑ t : Fin n, ∑ s : Fin n,
          LinearMap.toMatrix b b ψ t i * LinearMap.toMatrix b b H.homMap s j *
            b.repr (H.leftMul (b t) (b s)) k) =
        (∑ t : Fin n, ∑ s : Fin n,
          LinearMap.toMatrix b b ψ t i * LinearMap.toMatrix b b ψ s j *
            b.repr (H.leftMul (b t) (b s)) k) ∧
        (∑ t : Fin n, ∑ s : Fin n,
          LinearMap.toMatrix b b ψ t i * LinearMap.toMatrix b b ψ s j *
            b.repr (H.leftMul (b t) (b s)) k) =
        (∑ t : Fin n, ∑ s : Fin n,
          LinearMap.toMatrix b b H.homMap t i * LinearMap.toMatrix b b ψ s j *
            b.repr (H.leftMul (b t) (b s)) k)) ∧
      (∀ i j k : Fin n,
        (∑ t : Fin n, ∑ s : Fin n,
          LinearMap.toMatrix b b ψ t i * LinearMap.toMatrix b b H.homMap s j *
            b.repr (H.rightMul (b t) (b s)) k) =
        (∑ t : Fin n, ∑ s : Fin n,
          LinearMap.toMatrix b b ψ t i * LinearMap.toMatrix b b ψ s j *
            b.repr (H.rightMul (b t) (b s)) k) ∧
        (∑ t : Fin n, ∑ s : Fin n,
          LinearMap.toMatrix b b ψ t i * LinearMap.toMatrix b b ψ s j *
            b.repr (H.rightMul (b t) (b s)) k) =
        (∑ t : Fin n, ∑ s : Fin n,
          LinearMap.toMatrix b b H.homMap t i * LinearMap.toMatrix b b ψ s j *
            b.repr (H.rightMul (b t) (b s)) k)) :=
  H.isQuadraticAlphaCentroid_iff_basis_matrix b ψ

/-- Separation witness for Definition 5.1 (`main.tex:2216–2217`): on the nontrivial
multiplicative 2-dimensional dialgebra `singleSquareHomDialgebra 0` (where `α = id`), the
linear map `2 • id` is a linear $\alpha$-centroid (hence `id` is closed under scalar
multiplication in `alphaCentroidSubmodule`) yet fails the literal quadratic condition
`IsQuadraticAlphaCentroid`. -/
theorem not_isQuadraticAlphaCentroid_two_smul_id_singleSquare :
    let H := singleSquareHomDialgebra 0
    let ψ : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) := (2 : ℂ) • LinearMap.id
    H.IsAlphaCentroid ψ ∧ ¬ H.IsQuadraticAlphaCentroid ψ := by
  intro H ψ
  have hlin : H.IsAlphaCentroid ψ :=
    (HomDialgebra.isAlphaCentroid_id_of_homMap_eq_id (singleSquareHomDialgebra_homMap 0)).smul 2
  refine ⟨hlin, fun hq ↦ ?_⟩
  rw [HomDialgebra.isQuadraticAlphaCentroid_iff] at hq
  have heq := congrFun (hq.2.1 (Pi.single 0 1) (Pi.single 0 1)).1 1
  simp only [H, ψ, singleSquareHomDialgebra_leftMul, singleSquareHomDialgebra_homMap,
    LinearMap.id_apply, LinearMap.smul_apply, singleSquareMul_apply, Pi.smul_apply, smul_eq_mul,
    Pi.single_eq_same, mul_one] at heq
  norm_num at heq

/-- Separation witness for matrix equations `\label{Ceq3}`–`\label{Ceq4}` (`main.tex:2325–2326`):
relative to the standard basis of `Fin 2 → ℂ`, `2 • id` satisfies the repaired linear matrix
equations (`centroid_iff_matrix_eqs`) on `singleSquareHomDialgebra 0` yet violates the literal
printed quadratic matrix equations (`quadraticCentroid_iff_matrix_eqs`). -/
theorem not_literalCeq34_two_smul_id_singleSquare :
    let H := singleSquareHomDialgebra 0
    let b := Pi.basisFun ℂ (Fin 2)
    let ψ : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) := (2 : ℂ) • LinearMap.id
    (LinearMap.toMatrix b b ψ * LinearMap.toMatrix b b H.homMap =
        LinearMap.toMatrix b b H.homMap * LinearMap.toMatrix b b ψ ∧
      (∀ i j k : Fin 2,
        (∑ t : Fin 2,
          LinearMap.toMatrix b b ψ k t * b.repr (H.leftMul (b i) (b j)) t) =
        (∑ t : Fin 2, ∑ s : Fin 2,
          LinearMap.toMatrix b b ψ t i * LinearMap.toMatrix b b H.homMap s j *
            b.repr (H.leftMul (b t) (b s)) k) ∧
        (∑ t : Fin 2,
          LinearMap.toMatrix b b ψ k t * b.repr (H.leftMul (b i) (b j)) t) =
        (∑ t : Fin 2, ∑ s : Fin 2,
          LinearMap.toMatrix b b H.homMap t i * LinearMap.toMatrix b b ψ s j *
            b.repr (H.leftMul (b t) (b s)) k)) ∧
      (∀ i j k : Fin 2,
        (∑ t : Fin 2,
          LinearMap.toMatrix b b ψ k t * b.repr (H.rightMul (b i) (b j)) t) =
        (∑ t : Fin 2, ∑ s : Fin 2,
          LinearMap.toMatrix b b ψ t i * LinearMap.toMatrix b b H.homMap s j *
            b.repr (H.rightMul (b t) (b s)) k) ∧
        (∑ t : Fin 2,
          LinearMap.toMatrix b b ψ k t * b.repr (H.rightMul (b i) (b j)) t) =
        (∑ t : Fin 2, ∑ s : Fin 2,
          LinearMap.toMatrix b b H.homMap t i * LinearMap.toMatrix b b ψ s j *
            b.repr (H.rightMul (b t) (b s)) k))) ∧
    (¬ H.IsQuadraticAlphaCentroid ψ) ∧
    (¬ ∀ i j k : Fin 2,
      (∑ t : Fin 2, ∑ s : Fin 2,
        LinearMap.toMatrix b b ψ t i * LinearMap.toMatrix b b H.homMap s j *
          b.repr (H.leftMul (b t) (b s)) k) =
      (∑ t : Fin 2, ∑ s : Fin 2,
        LinearMap.toMatrix b b ψ t i * LinearMap.toMatrix b b ψ s j *
          b.repr (H.leftMul (b t) (b s)) k)) := by
  intro H b ψ
  refine ⟨(centroid_iff_matrix_eqs H b ψ).mp
      not_isQuadraticAlphaCentroid_two_smul_id_singleSquare.1,
    not_isQuadraticAlphaCentroid_two_smul_id_singleSquare.2, fun hmat ↦ ?_⟩
  have h0 := hmat 0 0 1
  simp only [H, b, ψ, singleSquareHomDialgebra_leftMul, singleSquareHomDialgebra_homMap,
    Fin.sum_univ_two, LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply,
    LinearMap.smul_apply, LinearMap.id_apply, Pi.smul_apply, smul_eq_mul,
    singleSquareMul_apply] at h0
  simp at h0

private lemma singleSquare_centroid_col_zero {n : ℕ}
    {ψ : (Fin (n + 2) → ℂ) →ₗ[ℂ] (Fin (n + 2) → ℂ)}
    (hψ : (singleSquareHomDialgebra n).IsAlphaCentroid ψ) {r : Fin (n + 2)}
    (hr : r ≠ 0) : ψ (Pi.single r 1) 0 = 0 := by
  have hm := congrFun (hψ.map_leftMul_left (Pi.single r 1) (Pi.single 0 1)) 1
  simp only [singleSquareHomDialgebra_leftMul, singleSquareHomDialgebra_homMap,
    LinearMap.id_apply, singleSquareMul_apply, Pi.single_eq_same, Pi.single_eq_of_ne hr.symm,
    Pi.single_zero, map_zero, Pi.zero_apply, mul_one] at hm
  exact hm.symm

private lemma singleSquare_centroid_e1 {n : ℕ}
    {ψ : (Fin (n + 2) → ℂ) →ₗ[ℂ] (Fin (n + 2) → ℂ)}
    (hψ : (singleSquareHomDialgebra n).IsAlphaCentroid ψ) :
    ψ (Pi.single (1 : Fin (n + 2)) 1) =
      Pi.single (1 : Fin (n + 2)) (ψ (Pi.single 0 1) 0) := by
  have hm := hψ.map_leftMul_left (Pi.single 0 1) (Pi.single 0 1)
  simp only [singleSquareHomDialgebra_leftMul, singleSquareHomDialgebra_homMap,
    LinearMap.id_apply, singleSquareMul_apply, Pi.single_eq_same, mul_one] at hm
  exact hm

private def singleSquareCentroidFromParam (n : ℕ)
    (p : ℂ × (Fin (n + 1) → Fin (n + 1) → ℂ)) :
    (Fin (n + 2) → ℂ) →ₗ[ℂ] (Fin (n + 2) → ℂ) where
  toFun x i :=
    Fin.cases (p.1 * x 0)
      (fun i' ↦ (if i' = 0 then p.1 * x 1 else 0) +
        ∑ j : Fin (n + 1), p.2 i' j * x ((1 : Fin (n + 2)).succAbove j)) i
  map_add' x y := by
    ext i
    refine Fin.cases ?_ ?_ i
    · simp [mul_add]
    · intro i'
      simp only [Fin.cases_succ, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      split_ifs <;> ring
  map_smul' c x := by
    ext i
    refine Fin.cases ?_ ?_ i
    · simp [mul_left_comm]
    · intro i'
      simp only [Fin.cases_succ, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      have hsum : ∑ j : Fin (n + 1), p.2 i' j * (c * x ((1 : Fin (n + 2)).succAbove j)) =
          c * ∑ j : Fin (n + 1), p.2 i' j * x ((1 : Fin (n + 2)).succAbove j) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hsum]
      split_ifs <;> ring

private lemma singleSquareCentroidFromParam_isCentroid (n : ℕ)
    (p : ℂ × (Fin (n + 1) → Fin (n + 1) → ℂ)) :
    (singleSquareHomDialgebra n).IsAlphaCentroid (singleSquareCentroidFromParam n p) := by
  rw [HomDialgebra.isAlphaCentroid_of_homMap_eq_id_iff (singleSquareHomDialgebra_homMap n)]
  have hmul : ∀ x y : Fin (n + 2) → ℂ,
      singleSquareCentroidFromParam n p (singleSquareMul n x y) =
        singleSquareMul n (singleSquareCentroidFromParam n p x) y ∧
      singleSquareCentroidFromParam n p (singleSquareMul n x y) =
        singleSquareMul n x (singleSquareCentroidFromParam n p y) := by
    intro x y
    refine ⟨?_, ?_⟩ <;>
    · ext i
      refine Fin.cases ?_ ?_ i
      · simp [singleSquareCentroidFromParam, singleSquareMul_apply]
      · intro i'
        have hsucc : i'.succ = (1 : Fin (n + 2)) ↔ i' = 0 := by
          constructor
          · intro h
            ext
            have hv := congrArg Fin.val h
            simp at hv
            omega
          · intro h; subst h; rfl
        have hzero : ∀ j : Fin (n + 1),
            (Pi.single (1 : Fin (n + 2)) (x 0 * y 0) : Fin (n + 2) → ℂ)
              ((1 : Fin (n + 2)).succAbove j) = 0 :=
          fun j ↦ Pi.single_eq_of_ne (Fin.succAbove_ne (1 : Fin (n + 2)) j) _
        simp only [singleSquareCentroidFromParam, singleSquareMul_apply, LinearMap.coe_mk,
          AddHom.coe_mk, Fin.cases_succ, Pi.single_eq_same, hzero, mul_zero, Finset.sum_const_zero,
          add_zero, Fin.cases_zero]
        by_cases hi : i' = 0
        · subst hi
          have hs1 : (0 : Fin (n + 1)).succ = (1 : Fin (n + 2)) := hsucc.mpr rfl
          rw [hs1]
          simp only [↓reduceIte, Pi.single_eq_same]
          ring
        · have hsne : i'.succ ≠ (1 : Fin (n + 2)) := fun h ↦ hi (hsucc.mp h)
          simp [hi, Pi.single_eq_of_ne hsne]
  simp only [singleSquareHomDialgebra_leftMul, singleSquareHomDialgebra_rightMul, and_self]
  exact hmul

/-- Explicit $\mathbb{C}$-linear isomorphism identifying the $\alpha$-centroid space of
`singleSquareHomDialgebra n` on $\mathbb{C}^{n+2}$ with
$\mathbb{C} \times \mathbb{C}^{(n+1)\times(n+1)}$ of dimension $1 + (n + 1)^2$. -/
def singleSquareCentroidEquiv (n : ℕ) :
    (singleSquareHomDialgebra n).alphaCentroidSubmodule ≃ₗ[ℂ]
      ℂ × (Fin (n + 1) → Fin (n + 1) → ℂ) where
  toFun ψ :=
    (ψ.1 (Pi.single 0 1) 0,
      fun i j ↦ ψ.1 (Pi.single ((1 : Fin (n + 2)).succAbove j) 1) i.succ)
  map_add' ψ₁ ψ₂ := by ext <;> simp
  map_smul' c ψ := by ext <;> simp
  invFun p := ⟨singleSquareCentroidFromParam n p,
    (HomDialgebra.mem_alphaCentroidSubmodule_iff).mpr
      (singleSquareCentroidFromParam_isCentroid n p)⟩
  left_inv ψ := by
    have hψ : (singleSquareHomDialgebra n).IsAlphaCentroid ψ.1 :=
      (HomDialgebra.mem_alphaCentroidSubmodule_iff).mp ψ.2
    ext r i
    simp only [LinearMap.comp_apply, LinearMap.single_apply]
    refine Fin.cases ?_ ?_ i
    · simp only [singleSquareCentroidFromParam, LinearMap.coe_mk, AddHom.coe_mk, Fin.cases_zero]
      by_cases hr : r = 0
      · subst hr; simp
      · simp [Pi.single_eq_of_ne (Ne.symm hr), singleSquare_centroid_col_zero hψ hr]
    · intro i'
      simp only [singleSquareCentroidFromParam, LinearMap.coe_mk, AddHom.coe_mk, Fin.cases_succ]
      refine Fin.succAboveCases (1 : Fin (n + 2)) ?_ ?_ r
      · have hzero : ∀ j : Fin (n + 1),
            (Pi.single (1 : Fin (n + 2)) (1 : ℂ) : Fin (n + 2) → ℂ)
              ((1 : Fin (n + 2)).succAbove j) = 0 :=
          fun j ↦ Pi.single_eq_of_ne (Fin.succAbove_ne (1 : Fin (n + 2)) j) _
        simp only [Pi.single_eq_same, mul_one, hzero, mul_zero, Finset.sum_const_zero, add_zero]
        rw [singleSquare_centroid_e1 hψ]
        by_cases hi : i' = 0
        · subst hi
          have hs1 : (0 : Fin (n + 1)).succ = (1 : Fin (n + 2)) := by
            ext; simp
          rw [hs1]
          simp
        · have hsne : i'.succ ≠ (1 : Fin (n + 2)) := by
            intro h
            apply hi
            ext
            have hv := congrArg Fin.val h
            simp at hv
            omega
          simp [hi, Pi.single_eq_of_ne hsne]
      · intro j
        have hsum : ∑ k : Fin (n + 1),
            ψ.1 (Pi.single ((1 : Fin (n + 2)).succAbove k) 1) i'.succ *
              (Pi.single ((1 : Fin (n + 2)).succAbove j) (1 : ℂ) : Fin (n + 2) → ℂ)
                ((1 : Fin (n + 2)).succAbove k) =
            ψ.1 (Pi.single ((1 : Fin (n + 2)).succAbove j) 1) i'.succ := by
          rw [Finset.sum_eq_single j]
          · simp
          · intro k _ hkj
            have hne : (1 : Fin (n + 2)).succAbove k ≠ (1 : Fin (n + 2)).succAbove j :=
              fun h ↦ hkj (Fin.succAbove_right_injective h)
            simp [Pi.single_eq_of_ne hne]
          · intro hj; exact absurd (Finset.mem_univ j) hj
        simp [hsum]
  right_inv p := by
    ext
    · simp [singleSquareCentroidFromParam]
    · rename_i i j
      have hsum : ∑ k : Fin (n + 1),
          p.2 i k * (Pi.single ((1 : Fin (n + 2)).succAbove j) (1 : ℂ) : Fin (n + 2) → ℂ)
            ((1 : Fin (n + 2)).succAbove k) = p.2 i j := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hkj
          have hne : (1 : Fin (n + 2)).succAbove k ≠ (1 : Fin (n + 2)).succAbove j :=
            fun h ↦ hkj (Fin.succAbove_right_injective h)
          simp [Pi.single_eq_of_ne hne]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      simp [singleSquareCentroidFromParam, hsum]

/-- Exact dimension of the $\alpha$-centroid space of `singleSquareHomDialgebra n` on
$\mathbb{C}^{n+2}$: $\dim \mathrm{Cent}_{(\alpha)}(H) = 1 + (n + 1)^2$. -/
theorem finrank_alphaCentroidSubmodule_singleSquare (n : ℕ) :
    Module.finrank ℂ ((singleSquareHomDialgebra n).alphaCentroidSubmodule) =
      1 + (n + 1) * (n + 1) := by
  rw [(singleSquareCentroidEquiv n).finrank_eq, Module.finrank_prod, Module.finrank_self,
    Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  simp [smul_eq_mul]

/-- Nonzero nilpotent $\alpha$-centroid $(x_0, x_1) \mapsto (0, x_0)$ on the 2-dimensional
multiplicative Hom-associative dialgebra `singleSquareHomDialgebra 0`. -/
def singleSquareZeroNilpotentCentroid : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) where
  toFun x := ![0, x 0]
  map_add' x y := by ext i; fin_cases i <;> simp
  map_smul' c x := by ext i; fin_cases i <;> simp

theorem isAlphaCentroid_singleSquareZeroNilpotentCentroid :
    (singleSquareHomDialgebra 0).IsAlphaCentroid singleSquareZeroNilpotentCentroid := by
  rw [HomDialgebra.isAlphaCentroid_of_homMap_eq_id_iff (singleSquareHomDialgebra_homMap 0)]
  refine ⟨fun x y ↦ ⟨?_, ?_⟩, fun x y ↦ ⟨?_, ?_⟩⟩ <;>
  · ext i; fin_cases i <;>
      simp [singleSquareHomDialgebra_leftMul, singleSquareHomDialgebra_rightMul,
        singleSquareMul_apply, singleSquareZeroNilpotentCentroid]

theorem singleSquareZeroNilpotentCentroid_ne_zero :
    singleSquareZeroNilpotentCentroid ≠ 0 := by
  intro h
  have h0 := congr_fun (LinearMap.congr_fun h (Pi.single 0 1)) 1
  simp [singleSquareZeroNilpotentCentroid] at h0

theorem singleSquareZeroNilpotentCentroid_comp_self :
    singleSquareZeroNilpotentCentroid.comp singleSquareZeroNilpotentCentroid = 0 := by
  ext x i; fin_cases i <;> simp [singleSquareZeroNilpotentCentroid]

/-- Refutation of Theorem 5.8: the 2-dimensional multiplicative complex
Hom-associative dialgebra `singleSquareHomDialgebra 0` has a 2-dimensional centroid space
containing a nonzero nilpotent centroid ($\psi^2 = 0$), whereas the only 2-dimensional centroid
spaces listed in Theorem 5.8 ($\mathcal{TH}_2^1, \mathcal{TH}_2^6, \mathcal{TH}_2^7$) consist
solely of diagonal matrices (where $\psi^2 = 0 \implies \psi = 0$). -/
theorem refute_thm58_cthieo1_2d_centroid :
    ¬ (∀ (H : HomDialgebra ℂ (Fin 2 → ℂ)),
        H.IsMultiplicative → H.leftMul ≠ 0 → H.rightMul ≠ 0 →
        Module.finrank ℂ (H.alphaCentroidSubmodule) = 2 →
        ∀ ψ : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ),
          H.IsAlphaCentroid ψ → ψ.comp ψ = 0 → ψ = 0) := by
  intro h
  have hdim : Module.finrank ℂ ((singleSquareHomDialgebra 0).alphaCentroidSubmodule) = 2 := by
    rw [finrank_alphaCentroidSubmodule_singleSquare 0]
  exact singleSquareZeroNilpotentCentroid_ne_zero
    (h (singleSquareHomDialgebra 0) (isMultiplicative_singleSquareHomDialgebra 0)
      (singleSquareHomDialgebra_leftMul_ne_zero 0) (singleSquareHomDialgebra_rightMul_ne_zero 0)
      hdim singleSquareZeroNilpotentCentroid isAlphaCentroid_singleSquareZeroNilpotentCentroid
      singleSquareZeroNilpotentCentroid_comp_self)

/-- Refutation of Theorem 5.9: the 3-dimensional multiplicative complex
Hom-associative dialgebra `singleSquareHomDialgebra 1` has a 5-dimensional $\alpha$-centroid
space, exceeding the maximum dimension $4$ claimed across all 14 cases of Theorem 5.9. -/
theorem refute_thm59_cthieo2_3d_centroid :
    ¬ (∀ (H : HomDialgebra ℂ (Fin 3 → ℂ)),
        H.IsMultiplicative → H.leftMul ≠ 0 → H.rightMul ≠ 0 →
        Module.finrank ℂ (H.alphaCentroidSubmodule) ≤ 4) := by
  intro h
  have h1 := h (singleSquareHomDialgebra 1) (isMultiplicative_singleSquareHomDialgebra 1)
    (singleSquareHomDialgebra_leftMul_ne_zero 1) (singleSquareHomDialgebra_rightMul_ne_zero 1)
  rw [finrank_alphaCentroidSubmodule_singleSquare 1] at h1
  norm_num at h1

/-- Exact centroid dimension of the zero-product dialgebra `zeroIdHomDialgebra n` on
$\mathbb{C}^n$: $\dim \mathrm{Cent}_{(\alpha)}(H) = n^2$. -/
theorem finrank_alphaCentroidSubmodule_zeroId (n : ℕ) :
    Module.finrank ℂ ((zeroIdHomDialgebra n).alphaCentroidSubmodule) = n * n := by
  have htop : (zeroIdHomDialgebra n).alphaCentroidSubmodule = ⊤ := by
    ext ψ
    simp only [Submodule.mem_top, iff_true, HomDialgebra.mem_alphaCentroidSubmodule_iff]
    rw [HomDialgebra.isAlphaCentroid_of_homMap_eq_id_iff (zeroIdHomDialgebra_homMap n)]
    refine ⟨fun x y ↦ ⟨?_, ?_⟩, fun x y ↦ ⟨?_, ?_⟩⟩ <;>
      simp [zeroIdHomDialgebra_leftMul, zeroIdHomDialgebra_rightMul]
  rw [htop, finrank_top,
    (LinearMap.toMatrixAlgEquiv' (R := ℂ) (n := Fin n)).toLinearEquiv.finrank_eq,
    Module.finrank_matrix]
  simp

/-- Refutation of the centroid-dimension upper bounds in Corollary 5.11: in dimension 2,
`zeroIdHomDialgebra 2` has centroid dimension $4 > 3$; in dimension 3, `zeroIdHomDialgebra 3`
has centroid dimension $9 > 5$; and in dimension 4, the nontrivial dialgebra
`singleSquareHomDialgebra 2` has centroid dimension $10 > 6$. -/
theorem refute_cor511_centroid_dim_bounds :
    (¬ ∀ (H : HomDialgebra ℂ (Fin 2 → ℂ)), H.IsMultiplicative →
        Module.finrank ℂ (H.alphaCentroidSubmodule) ≤ 3) ∧
    (¬ ∀ (H : HomDialgebra ℂ (Fin 3 → ℂ)), H.IsMultiplicative →
        Module.finrank ℂ (H.alphaCentroidSubmodule) ≤ 5) ∧
    (¬ ∀ (H : HomDialgebra ℂ (Fin 4 → ℂ)),
        H.IsMultiplicative → H.leftMul ≠ 0 → H.rightMul ≠ 0 →
        Module.finrank ℂ (H.alphaCentroidSubmodule) ≤ 6) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have h1 := h (zeroIdHomDialgebra 2) (isMultiplicative_zeroIdHomDialgebra 2)
    rw [finrank_alphaCentroidSubmodule_zeroId 2] at h1
    norm_num at h1
  · intro h
    have h1 := h (zeroIdHomDialgebra 3) (isMultiplicative_zeroIdHomDialgebra 3)
    rw [finrank_alphaCentroidSubmodule_zeroId 3] at h1
    norm_num at h1
  · intro h
    have h1 := h (singleSquareHomDialgebra 2) (isMultiplicative_singleSquareHomDialgebra 2)
      (singleSquareHomDialgebra_leftMul_ne_zero 2) (singleSquareHomDialgebra_rightMul_ne_zero 2)
    rw [finrank_alphaCentroidSubmodule_singleSquare 2] at h1
    norm_num at h1

end CentroidMatricesAndRefutations

end Papers.arxiv_2305_04041
