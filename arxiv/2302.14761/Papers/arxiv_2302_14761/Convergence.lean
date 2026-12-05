module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyu Zhang, "On the convergence of
   certain indefinite theta series", arXiv:2302.14761, https://arxiv.org/abs/2302.14761v1, DOI:
   https://doi.org/10.4064/aa230418-10-3. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.LinearAlgebra.BilinearForm.DualLattice
public import Papers.arxiv_2302_14761.Defs

import Papers.arxiv_2302_14761.Boundary
import Papers.arxiv_2302_14761.Winding
import TauCeti.Algebra.Module.ZLattice.Summable

/-!
# Convergence of Indefinite Theta Series and Signature `(1, 2)` Verification

Termwise absolute convergence of the `(n, 2)` indefinite theta series in the Funke–Kudla
strict-negativity regime (and unconditionally in negative-definite signature `(0, 2)`), absolute
convergence of Zwegers' `(n, 1)` indefinite theta series, and intended-domain non-vacuity and
statement-discrepancy checks on an even integral lattice in signature `(1, 2)` for *On the
convergence of certain indefinite theta series* by Xiaoyu Zhang (`arXiv:2302.14761v1`,
`main.tex`).

## Main declarations

- Repaired `(n, 2)` convergence: `summable_norm_indefThetaTerm`, `summable_indefThetaTerm`,
  `bilin_self_lt_zero_of_sigPos_eq_zero`, `summable_norm_indefThetaTerm_of_sigPos_eq_zero`,
  `summable_indefThetaTerm_of_sigPos_eq_zero`.
- Zwegers `(n, 1)` convergence: `summable_norm_zwegersThetaTerm`, `summable_zwegersThetaTerm`.
- Signature `(1, 2)` Lorentzian form & even lattice (`Fin 3 → ℝ`): `lorentzOneTwoForm`,
  `isSymm_lorentzOneTwoForm`, `nondegenerate_lorentzOneTwoForm`, `sigPos_lorentzOneTwoForm`,
  `sigNeg_lorentzOneTwoForm`, `doubleScaleEquivFinThree`, `lorentzOneTwoEvenLattice`,
  `exists_even_lorentzOneTwoEvenLattice`, `lorentzOneTwoEvenLattice_le_dualSubmodule`,
  `zero_mem_dualSubmodule_lorentzOneTwoEvenLattice`.
- Intended-domain `N = 3` strictly-negative polygon & discrepancy witnesses:
  `lorentzStrictNegTriangle`, `lorentzStrictNegBaseVec`, `lorentzStrictNegTriangle_properties`,
  `windingSum_lorentzStrictNegTriangle_eq_neg_one`,
  `crossingCount_lorentzStrictNegTriangle_discrepancy`,
  `not_summable_inverted_nome_lorentzStrictNegTriangle`.

## Source correspondence

- `main.tex` §1: Zwegers `(n, 1)` absolute convergence (lines
  126–135: `summable_norm_zwegersThetaTerm`, `summable_zwegersThetaTerm`), `\label{main theorem}`(1)
  in the Funke–Kudla strict-negativity regime and signature `(0, 2)` (lines 198–199, 224:
  `summable_norm_indefThetaTerm`, `summable_indefThetaTerm`,
  `summable_norm_indefThetaTerm_of_sigPos_eq_zero`, `summable_indefThetaTerm_of_sigPos_eq_zero`),
  `N = 3` non-vanishing winding constant (line 224:
  `windingSum_lorentzStrictNegTriangle_eq_neg_one`).
- `main.tex` §2: proof of `\label{main theorem}`(1) Gaussian
  majorization (lines 409–577: `summable_norm_indefThetaTerm`).

## Formalization Notes

- **Strict-negativity requirement in `\label{main theorem}`(1) (line 199)**: When `n \ge 1` and
  null vectors `(C_j, C_j) = 0` are allowed in `\mathcal{C}`, termwise absolute convergence fails
  (explicit counterexamples in `Papers/arxiv_2302_14761/NullCounterexamples.lean`); convergence
  holds under strict negativity `(C_j, C_j) < 0` (`summable_norm_indefThetaTerm`) and in signature
  `(0, 2)` (`summable_norm_indefThetaTerm_of_sigPos_eq_zero`).
- **Modular nome sign convention (line 120) and hyperplane-crossing formulas (lines 212–219)**:
  `not_summable_inverted_nome_lorentzStrictNegTriangle` and
  `crossingCount_lorentzStrictNegTriangle_discrepancy` verify on `lorentzStrictNegTriangle` that
  `q = e^{-2 \pi i \tau}` diverges on the upper half-plane and that lines 212, 217, and 219 require
  `≤ 0`, `> 0`, and `N - 2r`.
-/

public section

namespace Papers.arxiv_2302_14761

open LinearMap (BilinForm)

/-! ### 1. Repaired `(n, 2)` and Zwegers `(n, 1)` indefinite theta series convergence -/

section Convergence

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

private theorem summable_abs_mul_exp_of_closure_pos {B : BilinForm ℝ V} {Φ : V → ℝ} {M : ℝ}
    (hM_nn : 0 ≤ M) (hΦ_le : ∀ x : V, |Φ x| ≤ M)
    (hΦ_homog : ∀ c : ℝ, 0 < c → ∀ x : V, Φ x ≠ 0 → Φ (c • x) ≠ 0)
    (hΦ_pos : ∀ x₀ ∈ closure {x : V | Φ x ≠ 0}, x₀ ≠ 0 → 0 < B x₀ x₀)
    (L : Submodule ℤ V) [DiscreteTopology L] (μ : V) (τ : UpperHalfPlane) :
    Summable fun l : L ↦ |Φ (μ + (l : V))| * Real.exp (-Real.pi * τ.im * B (μ + (l : V))
      (μ + (l : V))) := by
  have hS_homog : ∀ {c : ℝ}, 0 < c → ∀ {x : V}, x ∈ {y : V | Φ y ≠ 0} →
      c • x ∈ {y : V | Φ y ≠ 0} := fun {c} hc {x} hx ↦ hΦ_homog c hc x hx
  have hK_homog : ∀ {c : ℝ}, 0 < c → ∀ {x : V}, x ∈ closure {y : V | Φ y ≠ 0} →
      c • x ∈ closure {y : V | Φ y ≠ 0} :=
    fun {_} hc {_} hx ↦ smul_mem_closure_of_pos hS_homog hc hx
  obtain ⟨r, hr, hbound⟩ :=
    exists_pos_mul_norm_sq_le_of_forall_pos isClosed_closure hK_homog hΦ_pos
  have hpi_im : 0 < Real.pi * τ.im := mul_pos Real.pi_pos τ.im_pos
  let c : ℝ := Real.pi * τ.im * r
  have hmaj : Summable fun l : L ↦ M * Real.exp (-c * ‖μ + (l : V)‖ ^ 2) :=
    (ZLattice.summable_exp_neg_mul_norm_add_sq L (mul_pos hpi_im hr) μ).mul_left M
  refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (abs_nonneg _) (Real.exp_nonneg _))
    (fun l ↦ ?_) hmaj
  let x : V := μ + (l : V)
  by_cases hx0 : Φ x = 0
  · change |Φ x| * Real.exp (-Real.pi * τ.im * B x x) ≤ M * Real.exp (-c * ‖x‖ ^ 2)
    rw [hx0, abs_zero, zero_mul]
    exact mul_nonneg hM_nn (Real.exp_nonneg _)
  · have hrx : r * ‖x‖ ^ 2 ≤ B x x := hbound x (subset_closure hx0)
    have hexp : Real.exp (-Real.pi * τ.im * B x x) ≤ Real.exp (-c * ‖x‖ ^ 2) := by
      refine Real.exp_le_exp.mpr ?_
      have hmul := mul_le_mul_of_nonneg_left hrx hpi_im.le
      dsimp only [c]; linarith
    exact mul_le_mul (hΦ_le x) hexp (Real.exp_nonneg _) hM_nn

/-- On a finite-dimensional real normed space, for a symmetric non-degenerate bilinear form `B`
with `sigNeg B.toQuadraticMap = 2`, strictly negative vectors `C : ZMod N → V` satisfying
`IncidenceTwo B C` and `IncidenceThree B C`, `v ∈ negCone B`, a discrete `ℤ`-submodule `L` of `V`,
`μ : V`, and `τ : UpperHalfPlane`, the norms of `indefThetaTerm B C v (μ + l) τ` are summable. -/
theorem summable_norm_indefThetaTerm {B : BilinForm ℝ V} (hBs : B.IsSymm) (hB : B.Nondegenerate)
    (hsigNeg : sigNeg B.toQuadraticMap = 2) {N : ℕ} [NeZero N] {C : ZMod N → V}
    (hC_neg : ∀ j : ZMod N, B (C j) (C j) < 0) (hI2 : IncidenceTwo B C)
    (hI3 : IncidenceThree B C) {v : V} (hv : v ∈ negCone B)
    (L : Submodule ℤ V) [DiscreteTopology L] (μ : V) (τ : UpperHalfPlane) :
    Summable fun l : L ↦ ‖indefThetaTerm B C v (μ + (l : V)) τ‖ := by
  have hC : ∀ j : ZMod N, C j ≠ 0 :=
    fun j ↦ ne_zero_of_mem_negCone (mem_negCone_iff.mpr (hC_neg j))
  have hI1 : IncidenceOne B C := incidenceOne_iff.mpr fun j ↦ (hC_neg j).le
  have hsum := summable_abs_mul_exp_of_closure_pos (B := B) (Φ := indefThetaKernel B C v)
    (M := 2 * (N : ℝ)) (by positivity) (abs_indefThetaKernel_le B C v)
    (fun c hc x hx ↦ by rwa [indefThetaKernel_smul_of_ne_zero B C v x hc.ne'])
    (fun x₀ hx₀_cl hx₀_ne ↦ by
      by_contra! hx₀_le
      obtain ⟨W, hW_open, hx₀W, v', ⟨hv'_neg, -⟩, hW_eq⟩ :=
        exists_open_nhds_windingSum_eq_of_mem_closure_negCone hBs hB hsigNeg hC_neg hI2 hI3
          hx₀_ne hx₀_le
      have hv'_eq : windingSum B C v' = windingSum B C v :=
        windingSum_eq_of_mem_negCone hBs hB hsigNeg hC hI1 hI2 hI3 hv'_neg hv
      obtain ⟨y, hyW, hyS⟩ := mem_closure_iff.mp hx₀_cl W hW_open hx₀W
      apply hyS
      rw [indefThetaKernel_def, hW_eq y hyW, hv'_eq, sub_self])
    L μ τ
  exact hsum.congr fun l ↦ (norm_indefThetaTerm B C v (μ + (l : V)) τ).symm

/-- Under the hypotheses of `summable_norm_indefThetaTerm`, the `(n, 2)` indefinite theta summands
`indefThetaTerm B C v (μ + l) τ` are summable over `l : L`. -/
theorem summable_indefThetaTerm {B : BilinForm ℝ V} (hBs : B.IsSymm) (hB : B.Nondegenerate)
    (hsigNeg : sigNeg B.toQuadraticMap = 2) {N : ℕ} [NeZero N] {C : ZMod N → V}
    (hC_neg : ∀ j : ZMod N, B (C j) (C j) < 0) (hI2 : IncidenceTwo B C)
    (hI3 : IncidenceThree B C) {v : V} (hv : v ∈ negCone B)
    (L : Submodule ℤ V) [DiscreteTopology L] (μ : V) (τ : UpperHalfPlane) :
    Summable fun l : L ↦ indefThetaTerm B C v (μ + (l : V)) τ :=
  (summable_norm_indefThetaTerm hBs hB hsigNeg hC_neg hI2 hI3 hv L μ τ).of_norm

/-- For a symmetric non-degenerate bilinear form `B` on a finite-dimensional real normed space
with `sigPos B.toQuadraticMap = 0`, every nonzero vector `x : V` satisfies `B x x < 0`. -/
theorem bilin_self_lt_zero_of_sigPos_eq_zero {B : BilinForm ℝ V} (hBs : B.IsSymm)
    (hB : B.Nondegenerate) (hsigPos : sigPos B.toQuadraticMap = 0) {x : V} (hx : x ≠ 0) :
    B x x < 0 := by
  have hnonpos : ∀ y : V, B.toQuadraticMap y ≤ 0 :=
    (QuadraticForm.forall_nonpos_iff_sigPos_eq_zero B.toQuadraticMap).mpr hsigPos
  have hxx_le : B x x ≤ 0 := hnonpos x
  refine hxx_le.lt_of_ne fun hxx0 ↦ hx (hB.1 x fun y ↦ ?_)
  by_contra hxy
  have hquad (t : ℝ) : 2 * t * B x y + t ^ 2 * B y y ≤ 0 := by
    have h : B (x + t • y) (x + t • y) ≤ 0 := hnonpos (x + t • y)
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hBs.eq y x, hxx0] at h
    linarith
  let t : ℝ := B x y / (|B y y| + 1)
  have hden : 0 < |B y y| + 1 := by positivity
  have ht_pos : 0 < t ^ 2 := sq_pos_of_ne_zero (div_ne_zero hxy hden.ne')
  have h1 : -(t ^ 2 * |B y y|) ≤ t ^ 2 * B y y := by
    linarith [mul_le_mul_of_nonneg_left (neg_abs_le (B y y)) ht_pos.le]
  have h2 : 2 * t * B x y = 2 * (t ^ 2 * |B y y|) + 2 * t ^ 2 := by
    dsimp only [t]; field_simp [hden.ne']
  linarith [hquad t, mul_nonneg ht_pos.le (abs_nonneg (B y y))]

/-- In negative-definite signature `(0, 2)` (`sigPos B.toQuadraticMap = 0` and
`sigNeg B.toQuadraticMap = 2`), any cyclic tuple `C : ZMod N → V` of nonzero vectors
satisfying `IncidenceTwo B C` and `IncidenceThree B C` yields norm-summable `indefThetaTerm`s. -/
theorem summable_norm_indefThetaTerm_of_sigPos_eq_zero {B : BilinForm ℝ V} (hBs : B.IsSymm)
    (hB : B.Nondegenerate) (hsigPos : sigPos B.toQuadraticMap = 0)
    (hsigNeg : sigNeg B.toQuadraticMap = 2) {N : ℕ} [NeZero N] {C : ZMod N → V}
    (hC : ∀ j : ZMod N, C j ≠ 0) (hI2 : IncidenceTwo B C) (hI3 : IncidenceThree B C)
    {v : V} (hv : v ∈ negCone B) (L : Submodule ℤ V) [DiscreteTopology L] (μ : V)
    (τ : UpperHalfPlane) :
    Summable fun l : L ↦ ‖indefThetaTerm B C v (μ + (l : V)) τ‖ :=
  summable_norm_indefThetaTerm hBs hB hsigNeg
    (fun j ↦ bilin_self_lt_zero_of_sigPos_eq_zero hBs hB hsigPos (hC j)) hI2 hI3 hv L μ τ

/-- Complex-summability counterpart of `summable_norm_indefThetaTerm_of_sigPos_eq_zero`. -/
theorem summable_indefThetaTerm_of_sigPos_eq_zero {B : BilinForm ℝ V} (hBs : B.IsSymm)
    (hB : B.Nondegenerate) (hsigPos : sigPos B.toQuadraticMap = 0)
    (hsigNeg : sigNeg B.toQuadraticMap = 2) {N : ℕ} [NeZero N] {C : ZMod N → V}
    (hC : ∀ j : ZMod N, C j ≠ 0) (hI2 : IncidenceTwo B C) (hI3 : IncidenceThree B C)
    {v : V} (hv : v ∈ negCone B) (L : Submodule ℤ V) [DiscreteTopology L] (μ : V)
    (τ : UpperHalfPlane) :
    Summable fun l : L ↦ indefThetaTerm B C v (μ + (l : V)) τ :=
  (summable_norm_indefThetaTerm_of_sigPos_eq_zero hBs hB hsigPos hsigNeg hC hI2 hI3 hv L μ
    τ).of_norm

/-- On a finite-dimensional real normed space, for a symmetric non-degenerate bilinear form `B`
with `sigNeg B.toQuadraticMap = 1`, strictly negative vectors `c₁, c₂ : V` satisfying
`B c₁ c₂ < 0`, a discrete `ℤ`-submodule `L` of `V`, `μ : V`, and `τ : UpperHalfPlane`, the norms
of Zwegers' `(n, 1)` indefinite theta summands over `μ + L` are summable. -/
theorem summable_norm_zwegersThetaTerm {B : BilinForm ℝ V} (hBs : B.IsSymm) (hB : B.Nondegenerate)
    (hsigNeg : sigNeg B.toQuadraticMap = 1) {c₁ c₂ : V} (hc₁ : B c₁ c₁ < 0)
    (hc₂ : B c₂ c₂ < 0) (hc₁₂ : B c₁ c₂ < 0) (L : Submodule ℤ V) [DiscreteTopology L] (μ : V)
    (τ : UpperHalfPlane) :
    Summable fun l : L ↦ ‖zwegersThetaTerm B c₁ c₂ (μ + (l : V)) τ‖ := by
  have hsum := summable_abs_mul_exp_of_closure_pos (B := B) (Φ := zwegersKernel B c₁ c₂)
    (M := 2) (by positivity) (abs_zwegersKernel_le B c₁ c₂)
    (fun t ht x hx ↦ by rwa [zwegersKernel_smul_of_pos B c₁ c₂ x ht])
    (fun x₀ hx₀_cl hx₀_ne ↦ by
      by_contra! hx₀_le
      obtain ⟨W, hW_open, hx₀W, hW_zero⟩ :=
        exists_open_nhds_zwegersKernel_eq_zero_of_nonpos hBs hB hsigNeg hc₁ hc₂ hc₁₂ hx₀_ne
          hx₀_le
      obtain ⟨y, hyW, hyS⟩ := mem_closure_iff.mp hx₀_cl W hW_open hx₀W
      exact hyS (hW_zero y hyW))
    L μ τ
  exact hsum.congr fun l ↦ (norm_zwegersThetaTerm B c₁ c₂ (μ + (l : V)) τ).symm

/-- Under the hypotheses of `summable_norm_zwegersThetaTerm`, Zwegers' `(n, 1)` indefinite theta
summands `zwegersThetaTerm B c₁ c₂ (μ + l) τ` are summable over `l : L`. -/
theorem summable_zwegersThetaTerm {B : BilinForm ℝ V} (hBs : B.IsSymm) (hB : B.Nondegenerate)
    (hsigNeg : sigNeg B.toQuadraticMap = 1) {c₁ c₂ : V} (hc₁ : B c₁ c₁ < 0)
    (hc₂ : B c₂ c₂ < 0) (hc₁₂ : B c₁ c₂ < 0) (L : Submodule ℤ V) [DiscreteTopology L] (μ : V)
    (τ : UpperHalfPlane) :
    Summable fun l : L ↦ zwegersThetaTerm B c₁ c₂ (μ + (l : V)) τ :=
  (summable_norm_zwegersThetaTerm hBs hB hsigNeg hc₁ hc₂ hc₁₂ L μ τ).of_norm

end Convergence

/-! ### 2. Signature `(1, 2)` Lorentzian form and even lattice `(2ℤ)^3` on `Fin 3 → ℝ` -/

section LorentzOneTwoLattice

/-- Lorentzian symmetric bilinear form `x_0 y_0 - x_1 y_1 - x_2 y_2` of signature `(1, 2)` on
`Fin 3 → ℝ`. -/
def lorentzOneTwoForm : BilinForm ℝ (Fin 3 → ℝ) :=
  (LinearMap.mul ℝ ℝ).compl₁₂ (LinearMap.proj 0) (LinearMap.proj 0) -
    (LinearMap.mul ℝ ℝ).compl₁₂ (LinearMap.proj 1) (LinearMap.proj 1) -
    (LinearMap.mul ℝ ℝ).compl₁₂ (LinearMap.proj 2) (LinearMap.proj 2)

theorem lorentzOneTwoForm_def :
    lorentzOneTwoForm =
      (LinearMap.mul ℝ ℝ).compl₁₂ (LinearMap.proj 0) (LinearMap.proj 0) -
        (LinearMap.mul ℝ ℝ).compl₁₂ (LinearMap.proj 1) (LinearMap.proj 1) -
        (LinearMap.mul ℝ ℝ).compl₁₂ (LinearMap.proj 2) (LinearMap.proj 2) := by rfl

@[simp, grind =]
theorem lorentzOneTwoForm_apply (x y : Fin 3 → ℝ) :
    lorentzOneTwoForm x y = x 0 * y 0 - x 1 * y 1 - x 2 * y 2 := by
  simp only [lorentzOneTwoForm_def, LinearMap.sub_apply, LinearMap.compl₁₂_apply,
    LinearMap.mul_apply', LinearMap.proj_apply]

/-- `lorentzOneTwoForm` is symmetric. -/
theorem isSymm_lorentzOneTwoForm : lorentzOneTwoForm.IsSymm :=
  ⟨fun x y ↦ by simp only [lorentzOneTwoForm_apply]; ring⟩

/-- `lorentzOneTwoForm` is non-degenerate. -/
theorem nondegenerate_lorentzOneTwoForm : lorentzOneTwoForm.Nondegenerate := by
  have hleft : ∀ x : Fin 3 → ℝ, (∀ y, lorentzOneTwoForm x y = 0) → x = 0 := fun x hx ↦ by
    have h0 := hx ![1, 0, 0]; have h1 := hx ![0, 1, 0]; have h2 := hx ![0, 0, 1]
    simp only [lorentzOneTwoForm_apply, Matrix.cons_val] at h0 h1 h2
    ext i; fin_cases i <;> simp <;> linarith
  exact ⟨hleft, fun y hy ↦ hleft y fun x ↦ (isSymm_lorentzOneTwoForm.eq y x).trans (hy x)⟩

private theorem sigPos_and_sigNeg_lorentzOneTwoForm :
    sigPos lorentzOneTwoForm.toQuadraticMap = 1 ∧
      sigNeg lorentzOneTwoForm.toQuadraticMap = 2 := by
  let _ : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  have hQnd : lorentzOneTwoForm.toQuadraticMap.Nondegenerate :=
    nondegenerate_lorentzOneTwoForm.toQuadraticMap
      (LinearMap.ext₂ fun x y ↦ isSymm_lorentzOneTwoForm.eq y x)
  have hsum := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate lorentzOneTwoForm.toQuadraticMap
    hQnd
  rw [Module.finrank_fin_fun] at hsum
  let fp : Fin 1 → Fin 3 → ℝ := ![![1, 0, 0]]
  have hfp_ortho : lorentzOneTwoForm.iIsOrtho fp :=
    LinearMap.BilinForm.iIsOrtho_def.mpr fun i j hij ↦ (hij (Subsingleton.elim i j)).elim
  have hle_pos := lorentzOneTwoForm.card_le_sigPos_toQuadraticMap_of_iIsOrtho hfp_ortho
    fun i ↦ by fin_cases i; simp [fp]
  let fn : Fin 2 → Fin 3 → ℝ := ![![0, 1, 0], ![0, 0, 1]]
  have hfn_ortho : lorentzOneTwoForm.iIsOrtho fn :=
    LinearMap.BilinForm.iIsOrtho_def.mpr fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | simp [fn]
  have hle_neg := lorentzOneTwoForm.card_le_sigNeg_toQuadraticMap_of_iIsOrtho hfn_ortho
    fun i ↦ by fin_cases i <;> simp [fn]
  rw [Fintype.card_fin] at hle_pos hle_neg; omega

/-- The positive index of inertia of `lorentzOneTwoForm` is `1`. -/
@[simp]
theorem sigPos_lorentzOneTwoForm : sigPos lorentzOneTwoForm.toQuadraticMap = 1 :=
  sigPos_and_sigNeg_lorentzOneTwoForm.1

/-- The negative index of inertia of `lorentzOneTwoForm` is `2`. -/
@[simp]
theorem sigNeg_lorentzOneTwoForm : sigNeg lorentzOneTwoForm.toQuadraticMap = 2 :=
  sigPos_and_sigNeg_lorentzOneTwoForm.2

/-- Continuous linear equivalence on `Fin 3 → ℝ` scaling coordinates by `2`. -/
noncomputable def doubleScaleEquivFinThree : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ) :=
  ContinuousLinearEquiv.smulLeft (Units.mk0 (2 : ℝ) two_ne_zero)

theorem doubleScaleEquivFinThree_def :
    doubleScaleEquivFinThree =
      ContinuousLinearEquiv.smulLeft (Units.mk0 (2 : ℝ) two_ne_zero) := by rfl

@[simp, grind =]
theorem doubleScaleEquivFinThree_apply (x : Fin 3 → ℝ) : doubleScaleEquivFinThree x = (2 : ℝ) • x :=
  by rfl

@[simp, grind =]
theorem doubleScaleEquivFinThree_symm_apply (x : Fin 3 → ℝ) :
    doubleScaleEquivFinThree.symm x = (2⁻¹ : ℝ) • x := by rfl

/-- Even full `ℤ`-lattice `(2ℤ)^3 ≤ (Fin 3 → ℝ)`, pulled back from `ℤ^3` along `2⁻¹ • ·`. -/
noncomputable def lorentzOneTwoEvenLattice : Submodule ℤ (Fin 3 → ℝ) :=
  ZLattice.comap ℝ (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 3))))
    doubleScaleEquivFinThree.symm.toLinearMap

theorem lorentzOneTwoEvenLattice_def :
    lorentzOneTwoEvenLattice =
      ZLattice.comap ℝ (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 3))))
        doubleScaleEquivFinThree.symm.toLinearMap := by rfl

@[simp, grind =]
theorem mem_lorentzOneTwoEvenLattice_iff {x : Fin 3 → ℝ} :
    x ∈ lorentzOneTwoEvenLattice ↔ ∀ i : Fin 3, ∃ m : ℤ, x i = 2 * (m : ℝ) := by
  rw [lorentzOneTwoEvenLattice_def, ← SetLike.mem_coe, ZLattice.coe_comap, Set.mem_preimage,
    SetLike.mem_coe, (Pi.basisFun ℝ (Fin 3)).mem_span_iff_repr_mem ℤ]
  refine forall_congr' fun i ↦ ?_
  simp only [Pi.basisFun_repr, ContinuousLinearEquiv.coe_toLinearEquiv, LinearEquiv.coe_coe,
    doubleScaleEquivFinThree_symm_apply, Pi.smul_apply, smul_eq_mul, Set.mem_range,
    algebraMap_int_eq, eq_intCast]
  exact ⟨fun ⟨m, hm⟩ ↦ ⟨m, by linarith⟩, fun ⟨m, hm⟩ ↦ ⟨m, by linarith⟩⟩

/-- `lorentzOneTwoEvenLattice` carries the discrete topology. -/
instance instDiscreteTopologyLorentzOneTwoEvenLattice :
    DiscreteTopology lorentzOneTwoEvenLattice := by
  rw [lorentzOneTwoEvenLattice_def]; infer_instance

/-- `lorentzOneTwoEvenLattice` is a full `ℤ`-lattice in `Fin 3 → ℝ`. -/
instance instIsZLatticeLorentzOneTwoEvenLattice : IsZLattice ℝ lorentzOneTwoEvenLattice where
  span_top := by rw [lorentzOneTwoEvenLattice_def]; exact IsZLattice.span_top

/-- Every vector in `lorentzOneTwoEvenLattice` has even integer self-pairing under
`lorentzOneTwoForm`. -/
theorem exists_even_lorentzOneTwoEvenLattice {x : Fin 3 → ℝ} (hx : x ∈ lorentzOneTwoEvenLattice) :
    ∃ m : ℤ, lorentzOneTwoForm x x = 2 * m := by
  rw [mem_lorentzOneTwoEvenLattice_iff] at hx
  obtain ⟨m0, hm0⟩ := hx 0; obtain ⟨m1, hm1⟩ := hx 1; obtain ⟨m2, hm2⟩ := hx 2
  refine ⟨2 * (m0 ^ 2 - m1 ^ 2 - m2 ^ 2), ?_⟩
  simp only [lorentzOneTwoForm_apply, hm0, hm1, hm2]; push_cast; ring

/-- `lorentzOneTwoEvenLattice` is integral (`L ≤ B.dualSubmodule L`) under `lorentzOneTwoForm`. -/
theorem lorentzOneTwoEvenLattice_le_dualSubmodule :
    lorentzOneTwoEvenLattice ≤ lorentzOneTwoForm.dualSubmodule lorentzOneTwoEvenLattice := by
  intro x hx y hy
  rw [mem_lorentzOneTwoEvenLattice_iff] at hx hy
  obtain ⟨m0, hm0⟩ := hx 0; obtain ⟨m1, hm1⟩ := hx 1; obtain ⟨m2, hm2⟩ := hx 2
  obtain ⟨n0, hn0⟩ := hy 0; obtain ⟨n1, hn1⟩ := hy 1; obtain ⟨n2, hn2⟩ := hy 2
  refine Submodule.mem_one.mpr ⟨4 * (m0 * n0 - m1 * n1 - m2 * n2), ?_⟩
  simp only [lorentzOneTwoForm_apply, hm0, hm1, hm2, hn0, hn1, hn2, algebraMap_int_eq, eq_intCast]
  push_cast; ring

/-- `0` lies in the dual lattice `lorentzOneTwoForm.dualSubmodule lorentzOneTwoEvenLattice`. -/
theorem zero_mem_dualSubmodule_lorentzOneTwoEvenLattice :
    (0 : Fin 3 → ℝ) ∈ lorentzOneTwoForm.dualSubmodule lorentzOneTwoEvenLattice :=
  Submodule.zero_mem _

end LorentzOneTwoLattice

/-! ### 3. Intended-domain `N = 3` strictly-negative triangle and discrepancy checks -/

section StrictNegTriangleVerification

private theorem forall_zmod_three {P : ZMod 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2)
    (j : ZMod 3) : P j := by
  fin_cases j; exacts [h0, h1, h2]

private theorem univ_zmod_three : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide

private theorem sum_zmod_three (f : ZMod 3 → ℝ) :
    (∑ j : ZMod 3, f j) = f 0 + f 1 + f 2 := by
  rw [univ_zmod_three, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]; ring

private theorem zmod_three_step :
    (0 : ZMod 3) + 1 = 1 ∧ (1 : ZMod 3) + 1 = 2 ∧ (2 : ZMod 3) + 1 = 0 ∧
      (0 : ZMod 3) - 1 = 2 ∧ (1 : ZMod 3) - 1 = 0 ∧ (2 : ZMod 3) - 1 = 1 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Strictly negative cyclic 3-tuple `![0, 2, 0]`, `![0, -2, 4]`, `![0, -2, -4]` in
`lorentzOneTwoEvenLattice` satisfying `(I.1)`–`(I.3)` and `PairwiseNonParallel`. -/
def lorentzStrictNegTriangle (j : ZMod 3) : Fin 3 → ℝ :=
  if j = 0 then ![0, 2, 0] else if j = 1 then ![0, -2, 4] else ![0, -2, -4]

theorem lorentzStrictNegTriangle_def (j : ZMod 3) :
    lorentzStrictNegTriangle j =
      if j = 0 then ![0, 2, 0] else if j = 1 then ![0, -2, 4] else ![0, -2, -4] := by rfl

@[simp] theorem lorentzStrictNegTriangle_zero : lorentzStrictNegTriangle 0 = ![0, 2, 0] := by rfl
@[simp] theorem lorentzStrictNegTriangle_one : lorentzStrictNegTriangle 1 = ![0, -2, 4] := by
  rw [lorentzStrictNegTriangle_def, ite_eq_right (by decide), ite_eq_left rfl]
@[simp] theorem lorentzStrictNegTriangle_two : lorentzStrictNegTriangle 2 = ![0, -2, -4] := by
  rw [lorentzStrictNegTriangle_def, ite_eq_right (by decide), ite_eq_right (by decide)]

/-- Regular negative lattice vector `![0, 2, 2] ∈ lorentzOneTwoEvenLattice`. -/
def lorentzStrictNegBaseVec : Fin 3 → ℝ := ![0, 2, 2]

theorem lorentzStrictNegBaseVec_def : lorentzStrictNegBaseVec = ![0, 2, 2] := by rfl

/-- `lorentzStrictNegTriangle` and `lorentzStrictNegBaseVec` jointly inhabit all hypotheses of
`summable_norm_indefThetaTerm` on the signature-`(1, 2)` even integral lattice
`lorentzOneTwoEvenLattice`. -/
theorem lorentzStrictNegTriangle_properties :
    (∀ j : ZMod 3, lorentzStrictNegTriangle j ∈ lorentzOneTwoEvenLattice) ∧
      (∀ j : ZMod 3, lorentzOneTwoForm (lorentzStrictNegTriangle j)
        (lorentzStrictNegTriangle j) < 0) ∧
      PairwiseNonParallel lorentzStrictNegTriangle ∧
      NoThreeConsecutiveNull lorentzOneTwoForm lorentzStrictNegTriangle ∧
      IncidenceOne lorentzOneTwoForm lorentzStrictNegTriangle ∧
      IncidenceTwo lorentzOneTwoForm lorentzStrictNegTriangle ∧
      IncidenceThree lorentzOneTwoForm lorentzStrictNegTriangle ∧
      lorentzStrictNegBaseVec ∈ negCone lorentzOneTwoForm ∧
      lorentzStrictNegBaseVec ∈ regSet lorentzOneTwoForm lorentzStrictNegTriangle ∧
      ∀ τ : UpperHalfPlane,
        Summable fun l : lorentzOneTwoEvenLattice ↦
          ‖indefThetaTerm lorentzOneTwoForm lorentzStrictNegTriangle lorentzStrictNegBaseVec
            (0 + (l : Fin 3 → ℝ)) τ‖ := by
  obtain ⟨h01, h11, h21, h0m, h1m, h2m⟩ := zmod_three_step
  have hmem : ∀ j : ZMod 3, lorentzStrictNegTriangle j ∈ lorentzOneTwoEvenLattice := by
    refine forall_zmod_three ?_ ?_ ?_
    · rw [mem_lorentzOneTwoEvenLattice_iff]; intro i; fin_cases i
      exacts [⟨0, by simp⟩, ⟨1, by simp⟩, ⟨0, by simp⟩]
    · rw [mem_lorentzOneTwoEvenLattice_iff]; intro i; fin_cases i
      exacts [⟨0, by simp⟩, ⟨-1, by simp⟩, ⟨2, by simp; norm_num⟩]
    · rw [mem_lorentzOneTwoEvenLattice_iff]; intro i; fin_cases i
      exacts [⟨0, by simp⟩, ⟨-1, by simp⟩, ⟨-2, by simp; norm_num⟩]
  have hneg : ∀ j : ZMod 3,
      lorentzOneTwoForm (lorentzStrictNegTriangle j) (lorentzStrictNegTriangle j) < 0 := by
    refine forall_zmod_three ?_ ?_ ?_ <;> norm_num
  have hpnp : PairwiseNonParallel lorentzStrictNegTriangle := by
    rw [pairwiseNonParallel_def]
    refine forall_zmod_three ?_ ?_ ?_ <;> refine forall_zmod_three ?_ ?_ ?_
    all_goals intro hij; try exact (hij rfl).elim
    all_goals
      rintro ⟨c, hc⟩
      have h1 := congrFun hc 1; have h2 := congrFun hc 2
      simp only [lorentzStrictNegTriangle_zero, lorentzStrictNegTriangle_one,
        lorentzStrictNegTriangle_two, Pi.smul_apply, smul_eq_mul, Matrix.cons_val] at h1 h2
      linarith
  have hno3 : NoThreeConsecutiveNull lorentzOneTwoForm lorentzStrictNegTriangle := by
    rw [noThreeConsecutiveNull_def]
    exact fun j ⟨_, h0, _⟩ ↦ (hneg j).ne h0
  have hI1 : IncidenceOne lorentzOneTwoForm lorentzStrictNegTriangle :=
    incidenceOne_iff.mpr fun j ↦ (hneg j).le
  have hI2 : IncidenceTwo lorentzOneTwoForm lorentzStrictNegTriangle := by
    rw [incidenceTwo_def]; refine forall_zmod_three ?_ ?_ ?_
    · rw [h01]; norm_num
    · rw [h11]; norm_num
    · rw [h21]; norm_num
  have hI3 : IncidenceThree lorentzOneTwoForm lorentzStrictNegTriangle := by
    rw [incidenceThree_def]; refine forall_zmod_three ?_ ?_ ?_
    · rw [h0m, h01]; norm_num
    · rw [h1m, h11]; norm_num
    · rw [h2m, h21]; norm_num
  have hv_neg : lorentzStrictNegBaseVec ∈ negCone lorentzOneTwoForm := by
    rw [mem_negCone_iff, lorentzStrictNegBaseVec_def]; norm_num
  have hv_reg : lorentzStrictNegBaseVec ∈ regSet lorentzOneTwoForm lorentzStrictNegTriangle := by
    rw [mem_regSet_iff]; refine forall_zmod_three ?_ ?_ ?_ <;>
      simp [lorentzStrictNegBaseVec_def] <;> norm_num
  exact ⟨hmem, hneg, hpnp, hno3, hI1, hI2, hI3, hv_neg, hv_reg, fun τ ↦
    summable_norm_indefThetaTerm isSymm_lorentzOneTwoForm nondegenerate_lorentzOneTwoForm
      sigNeg_lorentzOneTwoForm hneg hI2 hI3 hv_neg lorentzOneTwoEvenLattice 0 τ⟩

/-- On the strictly negative 3-gon `lorentzStrictNegTriangle`, the winding constant on
`negCone lorentzOneTwoForm` equals `-1` (non-zero, confirming Funke–Kudla's `N = 3` observation). -/
theorem windingSum_lorentzStrictNegTriangle_eq_neg_one :
    windingSum lorentzOneTwoForm lorentzStrictNegTriangle lorentzStrictNegBaseVec = -1 := by
  obtain ⟨h01, h11, h21, -, -, -⟩ := zmod_three_step
  rw [windingSum_def, sum_zmod_three, h01, h11, h21]
  have hb0 : lorentzOneTwoForm lorentzStrictNegBaseVec (lorentzStrictNegTriangle 0) = -4 := by
    simp [lorentzStrictNegBaseVec_def]; norm_num
  have hb1 : lorentzOneTwoForm lorentzStrictNegBaseVec (lorentzStrictNegTriangle 1) = -4 := by
    simp [lorentzStrictNegBaseVec_def]; norm_num
  have hb2 : lorentzOneTwoForm lorentzStrictNegBaseVec (lorentzStrictNegTriangle 2) = 12 := by
    simp [lorentzStrictNegBaseVec_def]; norm_num
  rw [hb0, hb1, hb2, Real.sign_of_neg (by norm_num : (-4 : ℝ) < 0),
    Real.sign_of_pos (by norm_num : (0 : ℝ) < 12)]; norm_num

/-- On `lorentzStrictNegTriangle` and `v = lorentzStrictNegBaseVec ∈ negCone ∩ regSet`:
(1) `crossingCount = 2` and `windingSum = -1 = 3 - 2 * 2 ≠ 3 - 4 * 2`;
(2) at `j = 0`, `0 ≤ B v (C 0) * B v (C 1)` yet `polygonSegment` misses `v^\perp`;
(3) at `j = 1`, `B v (C 1) * B v (C 2) < 0` yet `polygonSegment` intersects `v^\perp`. -/
theorem crossingCount_lorentzStrictNegTriangle_discrepancy :
    crossingCount lorentzOneTwoForm lorentzStrictNegTriangle lorentzStrictNegBaseVec = 2 ∧
      windingSum lorentzOneTwoForm lorentzStrictNegTriangle lorentzStrictNegBaseVec ≠
        (3 : ℝ) - 4 *
          (crossingCount lorentzOneTwoForm lorentzStrictNegTriangle lorentzStrictNegBaseVec : ℝ) ∧
      (0 ≤ lorentzOneTwoForm lorentzStrictNegBaseVec (lorentzStrictNegTriangle 0) *
          lorentzOneTwoForm lorentzStrictNegBaseVec (lorentzStrictNegTriangle (0 + 1)) ∧
        ∀ s ∈ Set.Icc (0 : ℝ) 1,
          lorentzOneTwoForm lorentzStrictNegBaseVec
            (polygonSegment lorentzStrictNegTriangle 0 s) ≠ 0) ∧
      (lorentzOneTwoForm lorentzStrictNegBaseVec (lorentzStrictNegTriangle 1) *
          lorentzOneTwoForm lorentzStrictNegBaseVec (lorentzStrictNegTriangle (1 + 1)) < 0 ∧
        ∃ s ∈ Set.Icc (0 : ℝ) 1,
          lorentzOneTwoForm lorentzStrictNegBaseVec
            (polygonSegment lorentzStrictNegTriangle 1 s) = 0) := by
  obtain ⟨-, -, -, -, -, -, -, -, hv_reg, -⟩ := lorentzStrictNegTriangle_properties
  have hw := windingSum_eq_sub_two_mul_crossingCount hv_reg
  rw [windingSum_lorentzStrictNegTriangle_eq_neg_one] at hw
  push_cast at hw
  have hrc : (crossingCount lorentzOneTwoForm lorentzStrictNegTriangle
      lorentzStrictNegBaseVec : ℝ) = 2 := by linarith
  have hr : crossingCount lorentzOneTwoForm lorentzStrictNegTriangle lorentzStrictNegBaseVec = 2 :=
    by exact_mod_cast hrc
  have h01_pos : 0 < lorentzOneTwoForm lorentzStrictNegBaseVec (lorentzStrictNegTriangle 0) *
      lorentzOneTwoForm lorentzStrictNegBaseVec (lorentzStrictNegTriangle (0 + 1)) := by
    change 0 < lorentzOneTwoForm lorentzStrictNegBaseVec (lorentzStrictNegTriangle 0) *
      lorentzOneTwoForm lorentzStrictNegBaseVec (lorentzStrictNegTriangle 1)
    simp [lorentzStrictNegBaseVec_def]; norm_num
  have h12_neg : lorentzOneTwoForm lorentzStrictNegBaseVec (lorentzStrictNegTriangle 1) *
      lorentzOneTwoForm lorentzStrictNegBaseVec (lorentzStrictNegTriangle (1 + 1)) < 0 := by
    change lorentzOneTwoForm lorentzStrictNegBaseVec (lorentzStrictNegTriangle 1) *
      lorentzOneTwoForm lorentzStrictNegBaseVec (lorentzStrictNegTriangle 2) < 0
    simp [lorentzStrictNegBaseVec_def]; norm_num
  refine ⟨hr, ?_, ⟨h01_pos.le,
      (forall_mem_Icc_bilin_polygonSegment_ne_zero_iff _ _ _ 0).mp h01_pos⟩,
    ⟨h12_neg, (exists_mem_Icc_bilin_polygonSegment_eq_zero_iff _ _ _ 1).mp h12_neg.le⟩⟩
  rw [windingSum_lorentzStrictNegTriangle_eq_neg_one, hr]; norm_num

/-- Under the inverted nome `q = e^{-2 \pi i \tau}` (`q^{(x,x)/2} = e^{-\pi i B(x,x) \tau}`), the
indefinite theta summands for `lorentzStrictNegTriangle` over `lorentzOneTwoEvenLattice` fail to be
summable at every `τ : UpperHalfPlane`. -/
theorem not_summable_inverted_nome_lorentzStrictNegTriangle (τ : UpperHalfPlane) :
    ¬ Summable fun l : lorentzOneTwoEvenLattice ↦
      (indefThetaKernel lorentzOneTwoForm lorentzStrictNegTriangle lorentzStrictNegBaseVec
          (0 + (l : Fin 3 → ℝ)) : ℂ) *
        Complex.exp (-Real.pi * Complex.I *
          (lorentzOneTwoForm (0 + (l : Fin 3 → ℝ)) (0 + (l : Fin 3 → ℝ)) : ℂ) * (τ : ℂ)) := by
  intro hf
  let g : ℕ → lorentzOneTwoEvenLattice := fun k ↦
    ⟨![2 * ((k : ℝ) + 1), 0, 0], mem_lorentzOneTwoEvenLattice_iff.mpr fun i ↦ by
      fin_cases i
      exacts [⟨(k : ℤ) + 1, by simp⟩, ⟨0, by simp⟩, ⟨0, by simp⟩]⟩
  have hg_inj : Function.Injective g := fun k₁ k₂ h ↦ by
    have h0 := congrFun (congrArg Subtype.val h) 0
    simp only [g, Matrix.cons_val] at h0
    have hk : (k₁ : ℝ) = (k₂ : ℝ) := by linarith
    exact Nat.cast_inj.mp hk
  have htend := (hf.comp_injective hg_inj).norm.tendsto_atTop_zero
  have hge (k : ℕ) : 1 ≤ ‖(indefThetaKernel lorentzOneTwoForm lorentzStrictNegTriangle
      lorentzStrictNegBaseVec (0 + ((g k : lorentzOneTwoEvenLattice) : Fin 3 → ℝ)) : ℂ) *
      Complex.exp (-Real.pi * Complex.I *
        (lorentzOneTwoForm (0 + ((g k : lorentzOneTwoEvenLattice) : Fin 3 → ℝ))
          (0 + ((g k : lorentzOneTwoEvenLattice) : Fin 3 → ℝ)) : ℂ) * (τ : ℂ))‖ := by
    simp only [zero_add]
    have hwg : windingSum lorentzOneTwoForm lorentzStrictNegTriangle (g k : Fin 3 → ℝ) = 0 := by
      rw [windingSum_def, sum_zmod_three]
      have h0 : lorentzOneTwoForm (g k : Fin 3 → ℝ) (lorentzStrictNegTriangle 0) = 0 := by simp [g]
      have h1 : lorentzOneTwoForm (g k : Fin 3 → ℝ) (lorentzStrictNegTriangle 1) = 0 := by simp [g]
      have h2 : lorentzOneTwoForm (g k : Fin 3 → ℝ) (lorentzStrictNegTriangle 2) = 0 := by simp [g]
      rw [h0, h1, h2, Real.sign_zero]; norm_num
    have hker : indefThetaKernel lorentzOneTwoForm lorentzStrictNegTriangle
        lorentzStrictNegBaseVec (g k : Fin 3 → ℝ) = 1 := by
      rw [indefThetaKernel_def, hwg, windingSum_lorentzStrictNegTriangle_eq_neg_one]; norm_num
    have hBpos : 0 ≤ lorentzOneTwoForm (g k : Fin 3 → ℝ) (g k : Fin 3 → ℝ) := by
      simp only [g, lorentzOneTwoForm_apply, Matrix.cons_val]
      nlinarith [sq_nonneg ((k : ℝ) + 1)]
    have hre : 0 ≤ ((-Real.pi : ℂ) * Complex.I *
        (lorentzOneTwoForm (g k : Fin 3 → ℝ) (g k : Fin 3 → ℝ) : ℂ) * (τ : ℂ)).re := by
      have hval : ((-Real.pi : ℂ) * Complex.I *
          (lorentzOneTwoForm (g k : Fin 3 → ℝ) (g k : Fin 3 → ℝ) : ℂ) * (τ : ℂ)).re =
          Real.pi * τ.im * lorentzOneTwoForm (g k : Fin 3 → ℝ) (g k : Fin 3 → ℝ) := by
        simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, UpperHalfPlane.coe_im]
        ring
      rw [hval]
      exact mul_nonneg (mul_pos Real.pi_pos τ.im_pos).le hBpos
    rw [hker, Complex.ofReal_one, one_mul, Complex.norm_exp]
    exact Real.one_le_exp hre
  obtain ⟨k, hk⟩ := ((tendsto_order.mp htend).2 1 zero_lt_one).exists
  dsimp only [Function.comp_apply] at hk
  linarith [hge k]

end StrictNegTriangleVerification

end Papers.arxiv_2302_14761
