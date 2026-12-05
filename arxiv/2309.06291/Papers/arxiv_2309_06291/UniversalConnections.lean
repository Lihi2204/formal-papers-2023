module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nilay Duruk Mutlubas, Igor Leite Freire,
   "Existence and uniqueness of periodic pseudospherical surfaces emanating from Cauchy
   problems", arXiv:2309.06291v1, https://arxiv.org/abs/2309.06291v1, DOI:
   https://doi.org/10.1098/rspa.2023.0670. Original paper copyright (c) 2023-2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_06291.PseudosphericalForms

import PaperLib.Analysis.ODE.ParametricLinear
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Topology
import TauCeti.Analysis.Calculus.DifferentialForm.Basic
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.Prod

/-!
# Universal Connection Forms and Local Pseudospherical Surface Realization

Formalizes Section 5 (`\label{5.0.4}`–`\label{5.0.16}`, `main.tex:1020-1114`) of Mutlubas–Freire
(`arXiv:2309.06291`): equivalence between `MovingFrame.IsSurfaceFrameFormsOn` on the universal
connection ansatz and the Codazzi–Mainardi + Gauss ODE system `(5.0.7)`–`(5.0.9)`, first integral
`(5.0.10)`, closed-form `C^∞` solutions `(5.0.11)`–`(5.0.13)` for `μ = 0` (with counterexamples for
printed `(5.0.13)` and `main.tex:1053`), scalar ODE reduction `(5.0.14)`–`(5.0.16)` with sharp
coefficient non-vanishing for `μ ≠ 0`, unconditional local `C^∞` existence for all `μ ∈ ℝ`, and
local `C²` Bonnet pseudospherical surface immersions (`ParametricSurface.gaussCurvature = -1`).

## Main declarations

- `Papers.«arxiv-2309.06291».universalConnForm13`, `Papers.«arxiv-2309.06291».universalConnForm23`,
  `Papers.«arxiv-2309.06291».SatisfiesUniversalSystemAt`,
  `Papers.«arxiv-2309.06291».SatisfiesUniversalSystemOn`,
  `Papers.«arxiv-2309.06291».isSurfaceFrameFormsOn_universal_iff`.
- `Papers.«arxiv-2309.06291».exists_universal_first_integral`,
  `Papers.«arxiv-2309.06291».muZeroPhi1`, `Papers.«arxiv-2309.06291».muZeroPhi2`,
  `Papers.«arxiv-2309.06291».muZeroPhi3`,
  `Papers.«arxiv-2309.06291».satisfiesUniversalSystemOn_muZero`,
  `Papers.«arxiv-2309.06291».muNeZeroOdeResidual`,
  `Papers.«arxiv-2309.06291».muNeZeroOdeCoeff_ne_zero`,
  `Papers.«arxiv-2309.06291».satisfiesUniversalSystemOn_of_muNeZeroOde`.
- `Papers.«arxiv-2309.06291».exists_local_universal_connection_functions`,
  `Papers.«arxiv-2309.06291».exists_local_novikov_pseudospherical_surface`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2309.06291`):
Section 5, `\label{5.0.4}`, `\label{5.0.6}`–`\label{5.0.16}`, and `\label{thm1.1}` (Part P3).

## Formalization notes

1. Equation `(5.0.13)` (`main.tex:1085`) prints `β² e^{2 m₁ x} - 1` instead of `β² e^{4 m₁ x} - 1`
   in `c(x, t)`; refuted by `erratum_printed_muZero_coeffC_counterexample`.
2. In `main.tex:1053`, `(5.0.6)` and `(5.0.9)` allow `φ₂ = 0` when `φ₁ φ₃ = -1`
   (`erratum_universal_b_zero_counterexample`); `φ₂ ≠ 0` holds iff `φ₁ φ₃ ≠ -1`.
3. In `main.tex:1107`, non-vanishing of `muNeZeroOdeCoeff` requires `β² e^{4z} ≠ (1 + μ²)²`
   (`muNeZeroOdeCoeff_ne_zero`, `erratum_muNeZeroOdeCoeff_vanishes_at_critical_beta`), which holds
   identically when `β = 0`.
-/

public section

noncomputable section

namespace Papers.arxiv_2309_06291

open ContinuousAlternatingMap Filter Function MovingFrame Set
open intervalIntegral
open scoped ContDiff Matrix RealInnerProductSpace Topology

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "Ω¹" => (ℝ × ℝ) → (ℝ × ℝ) [⋀^Fin 1]→L[ℝ] ℝ
local notation "Λ¹" => (ℝ × ℝ) [⋀^Fin 1]→L[ℝ] ℝ
local notation "Λ²" => (ℝ × ℝ) [⋀^Fin 2]→L[ℝ] ℝ

/-! ### Universal connection ansatz and Codazzi–Mainardi + Gauss ODE equivalence -/

/-- First universal normal connection one-form `ω₁₃ = φ₁(m₁ x) ω₁ + φ₂(m₁ x) ω₂` (`(5.0.4)`). -/
def universalConnForm13 (m₁ : ℝ) (φ₁ φ₂ : ℝ → ℝ) (ω₁ ω₂ : Ω¹) : Ω¹ :=
  (fun p : ℝ × ℝ ↦ φ₁ (m₁ * p.1)) • ω₁ + (fun p : ℝ × ℝ ↦ φ₂ (m₁ * p.1)) • ω₂
theorem universalConnForm13_def (m₁ : ℝ) (φ₁ φ₂ : ℝ → ℝ) (ω₁ ω₂ : Ω¹) :
    universalConnForm13 m₁ φ₁ φ₂ ω₁ ω₂ =
      (fun p : ℝ × ℝ ↦ φ₁ (m₁ * p.1)) • ω₁ + (fun p : ℝ × ℝ ↦ φ₂ (m₁ * p.1)) • ω₂ := by rfl
@[simp] theorem universalConnForm13_apply (m₁ : ℝ) (φ₁ φ₂ : ℝ → ℝ) (ω₁ ω₂ : Ω¹) (p : ℝ × ℝ) :
    universalConnForm13 m₁ φ₁ φ₂ ω₁ ω₂ p = φ₁ (m₁ * p.1) • ω₁ p + φ₂ (m₁ * p.1) • ω₂ p := by rfl

/-- Second universal normal connection one-form `ω₂₃ = φ₂(m₁ x) ω₁ + φ₃(m₁ x) ω₂` (`(5.0.4)`). -/
def universalConnForm23 (m₁ : ℝ) (φ₂ φ₃ : ℝ → ℝ) (ω₁ ω₂ : Ω¹) : Ω¹ :=
  (fun p : ℝ × ℝ ↦ φ₂ (m₁ * p.1)) • ω₁ + (fun p : ℝ × ℝ ↦ φ₃ (m₁ * p.1)) • ω₂
theorem universalConnForm23_def (m₁ : ℝ) (φ₂ φ₃ : ℝ → ℝ) (ω₁ ω₂ : Ω¹) :
    universalConnForm23 m₁ φ₂ φ₃ ω₁ ω₂ =
      (fun p : ℝ × ℝ ↦ φ₂ (m₁ * p.1)) • ω₁ + (fun p : ℝ × ℝ ↦ φ₃ (m₁ * p.1)) • ω₂ := by rfl
@[simp] theorem universalConnForm23_apply (m₁ : ℝ) (φ₂ φ₃ : ℝ → ℝ) (ω₁ ω₂ : Ω¹) (p : ℝ × ℝ) :
    universalConnForm23 m₁ φ₂ φ₃ ω₁ ω₂ p = φ₂ (m₁ * p.1) • ω₁ p + φ₃ (m₁ * p.1) • ω₂ p := by rfl

/-- Pointwise Codazzi–Mainardi and Gauss ODE-algebraic system `(5.0.7)`–`(5.0.9)` at `z ∈ ℝ`. -/
def SatisfiesUniversalSystemAt (μ : ℝ) (φ₁ φ₂ φ₃ : ℝ → ℝ) (z : ℝ) : Prop :=
  deriv φ₁ z + μ * deriv φ₂ z - φ₁ z - 2 * μ * φ₂ z + φ₃ z = 0 ∧
    deriv φ₂ z + μ * deriv φ₃ z + μ * φ₁ z - 2 * φ₂ z - μ * φ₃ z = 0 ∧
    φ₁ z * φ₃ z - φ₂ z ^ 2 = -1
theorem satisfiesUniversalSystemAt_def (μ : ℝ) (φ₁ φ₂ φ₃ : ℝ → ℝ) (z : ℝ) :
    SatisfiesUniversalSystemAt μ φ₁ φ₂ φ₃ z ↔
      deriv φ₁ z + μ * deriv φ₂ z - φ₁ z - 2 * μ * φ₂ z + φ₃ z = 0 ∧
        deriv φ₂ z + μ * deriv φ₃ z + μ * φ₁ z - 2 * φ₂ z - μ * φ₃ z = 0 ∧
        φ₁ z * φ₃ z - φ₂ z ^ 2 = -1 := by rfl
@[simp] theorem satisfiesUniversalSystemAt_iff {μ : ℝ} {φ₁ φ₂ φ₃ : ℝ → ℝ} {z : ℝ} :
    SatisfiesUniversalSystemAt μ φ₁ φ₂ φ₃ z ↔
      deriv φ₁ z + μ * deriv φ₂ z - φ₁ z - 2 * μ * φ₂ z + φ₃ z = 0 ∧
        deriv φ₂ z + μ * deriv φ₃ z + μ * φ₁ z - 2 * φ₂ z - μ * φ₃ z = 0 ∧
        φ₁ z * φ₃ z - φ₂ z ^ 2 = -1 := by rfl

/-- Domain-wise Codazzi–Mainardi and Gauss ODE-algebraic system `(5.0.7)`–`(5.0.9)` on `I ⊆ ℝ`. -/
def SatisfiesUniversalSystemOn (I : Set ℝ) (μ : ℝ) (φ₁ φ₂ φ₃ : ℝ → ℝ) : Prop :=
  ∀ z ∈ I, SatisfiesUniversalSystemAt μ φ₁ φ₂ φ₃ z
theorem satisfiesUniversalSystemOn_def (I : Set ℝ) (μ : ℝ) (φ₁ φ₂ φ₃ : ℝ → ℝ) :
    SatisfiesUniversalSystemOn I μ φ₁ φ₂ φ₃ ↔ ∀ z ∈ I, SatisfiesUniversalSystemAt μ φ₁ φ₂ φ₃ z :=
  by rfl
@[simp] theorem satisfiesUniversalSystemOn_iff {I : Set ℝ} {μ : ℝ} {φ₁ φ₂ φ₃ : ℝ → ℝ} :
    SatisfiesUniversalSystemOn I μ φ₁ φ₂ φ₃ ↔ ∀ z ∈ I, SatisfiesUniversalSystemAt μ φ₁ φ₂ φ₃ z :=
  by rfl

private lemma extDeriv_xScalar_smul (m₁ : ℝ) {φ : ℝ → ℝ} {α : Ω¹} {p : ℝ × ℝ}
    (hφ : DifferentiableAt ℝ φ (m₁ * p.1)) (hα : DifferentiableAt ℝ α p) :
    extDeriv ((fun q : ℝ × ℝ ↦ φ (m₁ * q.1)) • α) p =
      deriv φ (m₁ * p.1) • ((m₁ • Prod.realPlaneDx p).wedge (α p)) +
        φ (m₁ * p.1) • extDeriv α p := by
  obtain ⟨hP, hQ⟩ := differentiableAt_planeOneForm_iff.mp hα
  have hg : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ φ (m₁ * q.1)) p :=
    hφ.comp p (differentiableAt_fst.const_mul m₁)
  have hsmul_eq : (fun q : ℝ × ℝ ↦ φ (m₁ * q.1)) • α =
      planeOneForm (fun q ↦ φ (m₁ * q.1) * coeffDx α q)
        (fun q ↦ φ (m₁ * q.1) * coeffDy α q) := by funext q; rw [planeOneForm_eq_iff]; simp
  rw [hsmul_eq, extDeriv_planeOneForm_of_differentiableAt (hg.fun_mul hP) (hg.fun_mul hQ),
    extDeriv_eq_smul_realPlaneDx_wedge_realPlaneDy hα, wedge_smul_left,
    wedge_eq_smul_realPlaneDx_wedge_realPlaneDy Prod.realPlaneDx α p]
  have hx_φ : HasDerivAt (fun x ↦ φ (m₁ * x)) (deriv φ (m₁ * p.1) * m₁) p.1 :=
    (hφ.hasDerivAt.comp p.1 ((hasDerivAt_id' p.1).const_mul m₁)).congr_deriv (by ring)
  have hx_Q := TauCeti.hasDerivAt_slice_left (s := p.1) (b := p.2) hQ
  have ht_P := TauCeti.hasDerivAt_slice_right (a := p.1) (t := p.2) hP
  rw [(hx_φ.fun_mul hx_Q).deriv, (ht_P.const_mul (φ (m₁ * p.1))).deriv, ← hx_Q.deriv, ← ht_P.deriv,
    smul_smul, smul_smul, smul_smul, ← add_smul]; congr 1
  simp only [coeffDx_realPlaneDx, coeffDy_realPlaneDx]; ring

/-- **Equivalence between extrinsic Cartan surface equations and the universal ODE system
(`\label{5.0.4}`, `\label{5.0.7}`–`\label{5.0.9}`).** -/
theorem isSurfaceFrameFormsOn_universal_iff {V : Set (ℝ × ℝ)} (hV : IsOpen V) {u : ℝ × ℝ → ℝ}
    (hu : IsC31On V u) (hsol : ∀ p ∈ V, novikovResidual u p = 0) {m₁ μ ε : ℝ}
    (hm₁ : m₁ ∈ ({-2, 1} : Set ℝ)) (hε : ε ∈ ({-1, 1} : Set ℝ))
    (hcof : IsCoframeOn V (novikovOmega1 m₁ u) (novikovOmega2 m₁ μ ε u))
    {φ₁ φ₂ φ₃ : ℝ → ℝ} (hφ₁ : ∀ p ∈ V, DifferentiableAt ℝ φ₁ (m₁ * p.1))
    (hφ₂ : ∀ p ∈ V, DifferentiableAt ℝ φ₂ (m₁ * p.1))
    (hφ₃ : ∀ p ∈ V, DifferentiableAt ℝ φ₃ (m₁ * p.1)) :
    let ω₁ := novikovOmega1 m₁ u; let ω₂ := novikovOmega2 m₁ μ ε u; let ω₃ := novikovOmega3 m₁ μ ε u
    IsSurfaceFrameFormsOn V ω₁ ω₂ ω₃ (universalConnForm13 m₁ φ₁ φ₂ ω₁ ω₂)
        (universalConnForm23 m₁ φ₂ φ₃ ω₁ ω₂) ↔
      ∀ p ∈ V, SatisfiesUniversalSystemAt μ φ₁ φ₂ φ₃ (m₁ * p.1) := by
  intro ω₁ ω₂ ω₃
  have htriad : IsPseudosphericalTriadOn V ω₁ ω₂ ω₃ :=
    (isPseudosphericalTriadOn_novikov_iff hV hu hm₁ hε).2.mpr hsol
  rcases contDiffOn_novikovForms hu m₁ μ ε with ⟨hc1, hc2, _⟩
  let s := ε * Real.sqrt (1 + μ ^ 2)
  have hsinv_ne : s⁻¹ ≠ 0 := inv_ne_zero (mul_ne_zero (by rcases hε with rfl | rfl <;> norm_num)
    (ne_of_gt (Real.sqrt_pos_of_pos (by positivity))))
  rw [isSurfaceFrameFormsOn_iff]; refine forall₂_congr fun p hp ↦ ?_
  let z := m₁ * p.1; let W : Λ² := (ω₁ p).wedge (ω₂ p); have hW_ne : W ≠ 0 := hcof p hp
  have hd1 := (hc1.differentiableOn one_ne_zero p hp).differentiableAt (hV.mem_nhds hp)
  have hd2 := (hc2.differentiableOn one_ne_zero p hp).differentiableAt (hV.mem_nhds hp)
  rcases htriad p hp with ⟨ht1, ht2, ht3⟩
  rcases novikov_coframe_decomp (m₁ := m₁) (μ := μ) hε u p with ⟨hdx_eq, hω3_raw⟩
  have hω3_eq : ω₃ p = s⁻¹ • (ω₁ p + μ • ω₂ p) := hω3_raw
  have hd1_W : extDeriv ω₁ p = s⁻¹ • W := by
    rw [ht1, hω3_eq, wedge_smul_left, wedge_add_left, wedge_smul_left, wedge_self_one, smul_zero,
      add_zero]
  have hd2_W : extDeriv ω₂ p = (μ * s⁻¹) • W := by
    rw [ht2, hω3_eq, wedge_smul_right, wedge_add_right, wedge_smul_right, wedge_self_one,
      zero_add, smul_smul, mul_comm]
  have hdx_w1 : (m₁ • Prod.realPlaneDx p).wedge (ω₁ p) = (-s⁻¹) • W := by
    rw [hdx_eq, wedge_smul_left, wedge_add_left, wedge_neg_left, wedge_smul_left, wedge_self_one,
      smul_zero, neg_zero, zero_add, wedge_comm_one_one (ω₂ p) (ω₁ p), smul_neg, neg_smul]
  have hdx_w2 : (m₁ • Prod.realPlaneDx p).wedge (ω₂ p) = (-(μ * s⁻¹)) • W := by
    rw [hdx_eq, wedge_smul_left, wedge_add_left, wedge_neg_left, wedge_smul_left, wedge_self_one,
      add_zero, smul_neg, smul_smul, mul_comm, neg_smul]
  have hsymm : (ω₁ p).wedge (universalConnForm13 m₁ φ₁ φ₂ ω₁ ω₂ p) +
      (ω₂ p).wedge (universalConnForm23 m₁ φ₂ φ₃ ω₁ ω₂ p) = 0 := by
    simp only [universalConnForm13_apply, universalConnForm23_apply, wedge_add_right,
      wedge_smul_right, wedge_self_one, smul_zero, zero_add, add_zero,
      wedge_comm_one_one (ω₂ p) (ω₁ p), smul_neg, add_neg_cancel]
  have hgauss_w : (universalConnForm13 m₁ φ₁ φ₂ ω₁ ω₂ p).wedge
      (universalConnForm23 m₁ φ₂ φ₃ ω₁ ω₂ p) = (φ₁ z * φ₃ z - φ₂ z ^ 2) • W := by
    simp only [universalConnForm13_apply, universalConnForm23_apply, wedge_add_left,
      wedge_add_right, wedge_smul_left, wedge_smul_right, wedge_self_one,
      wedge_comm_one_one (ω₂ p) (ω₁ p), smul_zero, add_zero, zero_add, smul_neg, smul_smul]
    ext v; simp [W]; ring
  have hsmul_d (φ : ℝ → ℝ) (hφ : DifferentiableAt ℝ φ z) (α : Ω¹) (hd : DifferentiableAt ℝ α p) :
      DifferentiableAt ℝ ((fun q : ℝ × ℝ ↦ φ (m₁ * q.1)) • α) p :=
    (hφ.comp p (differentiableAt_fst.const_mul m₁)).smul hd
  have hd_lin (φa φb : ℝ → ℝ) (ha : DifferentiableAt ℝ φa z) (hb : DifferentiableAt ℝ φb z) :
      extDeriv ((fun q : ℝ × ℝ ↦ φa (m₁ * q.1)) • ω₁ + (fun q : ℝ × ℝ ↦ φb (m₁ * q.1)) • ω₂) p =
        (s⁻¹ * (-deriv φa z + φa z - μ * deriv φb z + μ * φb z)) • W := by
    rw [extDeriv_add (hsmul_d φa ha ω₁ hd1) (hsmul_d φb hb ω₂ hd2),
      extDeriv_xScalar_smul m₁ ha hd1, extDeriv_xScalar_smul m₁ hb hd2,
      hdx_w1, hdx_w2, hd1_W, hd2_W]; ext v; simp [z]; ring
  have hd13 : extDeriv (universalConnForm13 m₁ φ₁ φ₂ ω₁ ω₂) p =
      (s⁻¹ * (-deriv φ₁ z + φ₁ z - μ * deriv φ₂ z + μ * φ₂ z)) • W := by
    rw [universalConnForm13_def]; exact hd_lin φ₁ φ₂ (hφ₁ p hp) (hφ₂ p hp)
  have hd23 : extDeriv (universalConnForm23 m₁ φ₂ φ₃ ω₁ ω₂) p =
      (s⁻¹ * (-deriv φ₂ z + φ₂ z - μ * deriv φ₃ z + μ * φ₃ z)) • W := by
    rw [universalConnForm23_def]; exact hd_lin φ₂ φ₃ (hφ₂ p hp) (hφ₃ p hp)
  have hw3_23 : (ω₃ p).wedge (universalConnForm23 m₁ φ₂ φ₃ ω₁ ω₂ p) =
      (s⁻¹ * (φ₃ z - μ * φ₂ z)) • W := by
    rw [hω3_eq, universalConnForm23_apply]
    simp only [wedge_smul_left, wedge_add_left, wedge_add_right, wedge_smul_right, wedge_self_one,
      wedge_comm_one_one (ω₂ p) (ω₁ p), smul_zero, add_zero, zero_add, smul_neg, smul_smul]
    ext v; simp [W, z]; ring
  have hw3_13 : (-ω₃ p).wedge (universalConnForm13 m₁ φ₁ φ₂ ω₁ ω₂ p) =
      (s⁻¹ * (μ * φ₁ z - φ₂ z)) • W := by
    rw [wedge_neg_left, hω3_eq, universalConnForm13_apply]
    simp only [wedge_smul_left, wedge_add_left, wedge_add_right, wedge_smul_right, wedge_self_one,
      wedge_comm_one_one (ω₂ p) (ω₁ p), smul_zero, add_zero, zero_add, smul_neg, smul_smul]
    ext v; simp [W, z]; ring
  have h1_ok : extDeriv ω₁ p = (ω₂ p).wedge (-ω₃ p) := by rwa [wedge_neg_right_eq_wedge_comm]
  have hsmul_eq {a b : ℝ} : a • W = b • W ↔ a = b := by
    rw [← sub_eq_zero, ← sub_smul, smul_eq_zero_iff_left hW_ne, sub_eq_zero]
  rw [satisfiesUniversalSystemAt_iff]
  simp only [h1_ok, ht2, hsymm, ht3, hgauss_w, ← neg_smul, hd13, hw3_23, hd23, hw3_13, true_and]
  rw [show (ω₁ p).wedge (ω₂ p) = (1 : ℝ) • W from (one_smul ℝ W).symm, hsmul_eq, hsmul_eq, hsmul_eq]
  exact ⟨fun ⟨hg, hc1', hc2'⟩ ↦ ⟨by linarith [mul_left_cancel₀ hsinv_ne hc1'],
      by linarith [mul_left_cancel₀ hsinv_ne hc2'], by linarith⟩,
    fun ⟨hc1', hc2', hg⟩ ↦ ⟨by linarith, congrArg (s⁻¹ * ·) (by linarith),
      congrArg (s⁻¹ * ·) (by linarith)⟩⟩

/-- Under `φ₁ z * φ₃ z - φ₂ z² = -1` (`\label{5.0.9}`), `φ₂ z ≠ 0 ↔ φ₁ z * φ₃ z ≠ -1`, and
`1 < φ₂ z²` implies `φ₁ z * φ₃ z ≠ 0 ∧ φ₂ z ≠ 0`. -/
theorem universal_nonvanishing_iff {φ₁ φ₂ φ₃ : ℝ → ℝ} {z : ℝ}
    (hg : φ₁ z * φ₃ z - φ₂ z ^ 2 = -1) :
    (φ₂ z ≠ 0 ↔ φ₁ z * φ₃ z ≠ -1) ∧ (1 < φ₂ z ^ 2 → φ₁ z * φ₃ z ≠ 0 ∧ φ₂ z ≠ 0) :=
  ⟨⟨fun h h1 ↦ h (sq_eq_zero_iff.mp (by linarith)), fun h h0 ↦ h (by rw [h0] at hg; linarith)⟩,
    fun hgt ↦ ⟨by linarith, fun h0 ↦ by rw [h0] at hgt; norm_num at hgt⟩⟩

/-- **Erratum counterexample for `main.tex:1053`.** At `μ = 0`, `φ₁(z) = √(2 e^{2z} - 1)`,
`φ₂(z) = 0`, `φ₃(z) = -1 / √(2 e^{2z} - 1)` on `(0, ∞)` satisfy `(5.0.6)`–`(5.0.9)`
with `φ₂ = 0`. -/
theorem erratum_universal_b_zero_counterexample :
    let φ₁ : ℝ → ℝ := fun z ↦ Real.sqrt (2 * Real.exp (2 * z) - 1)
    let φ₂ : ℝ → ℝ := fun _ ↦ 0
    let φ₃ : ℝ → ℝ := fun z ↦ -1 / Real.sqrt (2 * Real.exp (2 * z) - 1)
    ContDiffOn ℝ ∞ φ₁ (Ioi 0) ∧ ContDiffOn ℝ ∞ φ₂ (Ioi 0) ∧ ContDiffOn ℝ ∞ φ₃ (Ioi 0) ∧
      SatisfiesUniversalSystemOn (Ioi 0) 0 φ₁ φ₂ φ₃ ∧
      ∀ z ∈ Ioi (0 : ℝ), φ₁ z * φ₃ z ≠ 0 ∧ φ₂ z = 0 := by
  intro φ₁ φ₂ φ₃
  have hrad_pos : ∀ z ∈ Ioi (0 : ℝ), 0 < 2 * Real.exp (2 * z) - 1 := fun z (hz : 0 < z) ↦ by
    linarith [Real.one_lt_exp_iff.mpr (show (0 : ℝ) < 2 * z by linarith)]
  have hsqrt_ne : ∀ z ∈ Ioi (0 : ℝ), Real.sqrt (2 * Real.exp (2 * z) - 1) ≠ 0 :=
    fun z hz ↦ ne_of_gt (Real.sqrt_pos_of_pos (hrad_pos z hz))
  have hrad_c : ContDiff ℝ ∞ (fun z : ℝ ↦ 2 * Real.exp (2 * z) - 1) :=
    ((contDiff_const (c := 2)).mul
      (Real.contDiff_exp.comp ((contDiff_const (c := 2)).mul contDiff_id))).sub
        (contDiff_const (c := 1))
  have hc1 : ContDiffOn ℝ ∞ φ₁ (Ioi 0) :=
    hrad_c.contDiffOn.sqrt fun z hz ↦ ne_of_gt (hrad_pos z hz)
  rw [satisfiesUniversalSystemOn_iff]
  refine ⟨hc1, contDiffOn_const, (contDiffOn_const (c := -1)).div hc1 hsqrt_ne,
    fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · have hpos := hrad_pos z hz; have hs_ne := hsqrt_ne z hz
    have hd_rad : HasDerivAt (fun w ↦ 2 * Real.exp (2 * w) - 1) (4 * Real.exp (2 * z)) z := by
      convert ((((hasDerivAt_id' z).const_mul 2).exp).const_mul 2).sub_const 1 using 1; ring
    have hd1 : deriv φ₁ z = 2 * Real.exp (2 * z) / Real.sqrt (2 * Real.exp (2 * z) - 1) := by
      rw [(hd_rad.sqrt (ne_of_gt hpos)).deriv]; ring
    rw [satisfiesUniversalSystemAt_iff, hd1]; refine ⟨?_, by simp [φ₂], ?_⟩
    · dsimp [φ₁, φ₂, φ₃]; set R := Real.sqrt (2 * Real.exp (2 * z) - 1)
      have hR2 : R ^ 2 = 2 * Real.exp (2 * z) - 1 := Real.sq_sqrt hpos.le
      field_simp [show R ≠ 0 from hs_ne]; rw [hR2]; ring
    · dsimp [φ₁, φ₂, φ₃]; field_simp [hs_ne]; ring
  · refine ⟨?_, rfl⟩; have hs_ne := hsqrt_ne z hz
    rw [show φ₁ z * φ₃ z = -1 by dsimp [φ₁, φ₃]; field_simp [hs_ne]]; norm_num

/-! ### First integral `(5.0.10)` and closed-form `μ = 0` family `(5.0.11)`–`(5.0.13)` -/

/-- First-integral combination `L(z) = -μ φ₁'(z) + (1 + μ²) φ₂(z) - μ² φ₂'(z)` (`(5.0.10)`). -/
def universalFirstIntegralExpr (μ : ℝ) (φ₁ φ₂ : ℝ → ℝ) (z : ℝ) : ℝ :=
  -μ * deriv φ₁ z + (1 + μ ^ 2) * φ₂ z - μ ^ 2 * deriv φ₂ z
@[simp] theorem universalFirstIntegralExpr_apply (μ : ℝ) (φ₁ φ₂ : ℝ → ℝ) (z : ℝ) :
    universalFirstIntegralExpr μ φ₁ φ₂ z =
      -μ * deriv φ₁ z + (1 + μ ^ 2) * φ₂ z - μ ^ 2 * deriv φ₂ z := by rfl

/-- **First-integral theorem (`\label{5.0.10}`).** On connected open `I ⊆ ℝ`, `C²`/`C¹` solutions of
`(5.0.7)`–`(5.0.8)` satisfy `μ φ₁'(z) = (1 + μ²) φ₂(z) - μ² φ₂'(z) - β e^{2z}` for some `β ∈ ℝ`. -/
theorem exists_universal_first_integral {I : Set ℝ} (hI_open : IsOpen I) (hI_conn : IsConnected I)
    {μ : ℝ} {φ₁ φ₂ φ₃ : ℝ → ℝ} (hφ₁ : ContDiffOn ℝ 2 φ₁ I) (hφ₂ : ContDiffOn ℝ 2 φ₂ I)
    (hφ₃ : ContDiffOn ℝ 1 φ₃ I)
    (hcm1 : ∀ z ∈ I, deriv φ₁ z + μ * deriv φ₂ z - φ₁ z - 2 * μ * φ₂ z + φ₃ z = 0)
    (hcm2 : ∀ z ∈ I, deriv φ₂ z + μ * deriv φ₃ z + μ * φ₁ z - 2 * φ₂ z - μ * φ₃ z = 0) :
    ∃ β : ℝ, ∀ z ∈ I,
      μ * deriv φ₁ z = (1 + μ ^ 2) * φ₂ z - μ ^ 2 * deriv φ₂ z - β * Real.exp (2 * z) := by
  let L := universalFirstIntegralExpr μ φ₁ φ₂
  have hdφ₁_c1 := hφ₁.deriv_of_isOpen hI_open (m := 1) le_rfl
  have hdφ₂_c1 := hφ₂.deriv_of_isOpen hI_open (m := 1) le_rfl
  have hL_deriv : ∀ z ∈ I, HasDerivAt L (2 * L z) z := by
    intro z hz; have hnhds := hI_open.mem_nhds hz
    have hd1 := ((hφ₁.differentiableOn (by norm_num) z hz).differentiableAt hnhds).hasDerivAt
    have hd2 := ((hφ₂.differentiableOn (by norm_num) z hz).differentiableAt hnhds).hasDerivAt
    have hd3 := ((hφ₃.differentiableOn one_ne_zero z hz).differentiableAt hnhds).hasDerivAt
    have hdd1 := ((hdφ₁_c1.differentiableOn one_ne_zero z hz).differentiableAt hnhds).hasDerivAt
    have hdd2 := ((hdφ₂_c1.differentiableOn one_ne_zero z hz).differentiableAt hnhds).hasDerivAt
    have hev_φ₃ : φ₃ =ᶠ[𝓝 z] fun w ↦ φ₁ w + 2 * μ * φ₂ w - deriv φ₁ w - μ * deriv φ₂ w := by
      filter_upwards [hnhds] with w hw; linarith [hcm1 w hw]
    have hd3_eq : deriv φ₃ z =
        deriv φ₁ z + 2 * μ * deriv φ₂ z - deriv (deriv φ₁) z - μ * deriv (deriv φ₂) z :=
      hd3.unique ((((hd1.fun_add (hd2.const_mul (2 * μ))).fun_sub hdd1).fun_sub
        (hdd2.const_mul μ)).congr_of_eventuallyEq hev_φ₃)
    refine (((hdd1.const_mul (-μ)).fun_add (hd2.const_mul (1 + μ ^ 2))).fun_sub
      (hdd2.const_mul (μ ^ 2))).congr_deriv ?_
    dsimp [L, universalFirstIntegralExpr]
    linear_combination hcm2 z hz + μ * hcm1 z hz - μ * hd3_eq
  let g : ℝ → ℝ := fun z ↦ Real.exp (-2 * z) * L z
  have hg_deriv : ∀ z ∈ I, HasDerivAt g 0 z := fun z hz ↦ by
    have hexp : HasDerivAt (fun w ↦ Real.exp (-2 * w)) (-2 * Real.exp (-2 * z)) z := by
      convert ((hasDerivAt_id' z).const_mul (-2)).exp using 1; ring
    convert hexp.fun_mul (hL_deriv z hz) using 1; ring
  obtain ⟨z₀, hz₀⟩ := hI_conn.nonempty; refine ⟨g z₀, fun z hz ↦ ?_⟩
  have hconst := hI_open.is_const_of_deriv_eq_zero hI_conn.isPreconnected
    (fun w hw ↦ (hg_deriv w hw).differentiableAt.differentiableWithinAt)
    (fun w hw ↦ (hg_deriv w hw).deriv) hz hz₀
  have hmul : g z * Real.exp (2 * z) = g z₀ * Real.exp (2 * z) := congrArg (· * Real.exp (2 * z))
    hconst
  have hexp1 : g z * Real.exp (2 * z) = L z := by
    dsimp [g]; rw [mul_right_comm, ← Real.exp_add]; simp
  rw [hexp1] at hmul; dsimp [L, universalFirstIntegralExpr] at hmul; linarith

/-- Positivity domain `{z ∈ ℝ | γ e^{2z} - β² e^{4z} - 1 > 0}` for `μ = 0` (`\label{5.0.12}`). -/
def muZeroLocus (β γ : ℝ) : Set ℝ :=
  {z : ℝ | 0 < γ * Real.exp (2 * z) - β ^ 2 * Real.exp (4 * z) - 1}
@[simp] theorem mem_muZeroLocus_iff {β γ z : ℝ} :
    z ∈ muZeroLocus β γ ↔ 0 < γ * Real.exp (2 * z) - β ^ 2 * Real.exp (4 * z) - 1 := by rfl

/-- Openness of `muZeroLocus β γ`. -/
theorem isOpen_muZeroLocus (β γ : ℝ) : IsOpen (muZeroLocus β γ) :=
  isOpen_lt continuous_const
    ((((Real.continuous_exp.comp (continuous_const.mul continuous_id)).const_mul γ).sub
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).const_mul (β ^ 2))).sub
      continuous_const)

/-- Closed-form `φ₁(z) = δ √(γ e^{2z} - β² e^{4z} - 1)` for `μ = 0` (`\label{5.0.12}`). -/
def muZeroPhi1 (β γ δ : ℝ) (z : ℝ) : ℝ :=
  δ * Real.sqrt (γ * Real.exp (2 * z) - β ^ 2 * Real.exp (4 * z) - 1)
@[simp] theorem muZeroPhi1_apply (β γ δ z : ℝ) :
    muZeroPhi1 β γ δ z = δ * Real.sqrt (γ * Real.exp (2 * z) - β ^ 2 * Real.exp (4 * z) - 1) := by
  rfl

/-- Closed-form `φ₂(z) = β e^{2z}` for `μ = 0` (`\label{5.0.13}`). -/
def muZeroPhi2 (β : ℝ) (z : ℝ) : ℝ := β * Real.exp (2 * z)
@[simp] theorem muZeroPhi2_apply (β z : ℝ) : muZeroPhi2 β z = β * Real.exp (2 * z) := by rfl

/-- Repaired closed-form `φ₃(z) = δ (β² e^{4z} - 1) / √(γ e^{2z} - β² e^{4z} - 1)` for `μ = 0`
(`\label{5.0.11}`, `\label{5.0.13}` repaired). -/
def muZeroPhi3 (β γ δ : ℝ) (z : ℝ) : ℝ :=
  δ * (β ^ 2 * Real.exp (4 * z) - 1) /
    Real.sqrt (γ * Real.exp (2 * z) - β ^ 2 * Real.exp (4 * z) - 1)
@[simp] theorem muZeroPhi3_apply (β γ δ z : ℝ) :
    muZeroPhi3 β γ δ z = δ * (β ^ 2 * Real.exp (4 * z) - 1) /
      Real.sqrt (γ * Real.exp (2 * z) - β ^ 2 * Real.exp (4 * z) - 1) := by rfl

/-- **`C^∞` regularity and solution verification for `μ = 0`
(`\label{5.0.11}`–`\label{5.0.13}`).** -/
theorem satisfiesUniversalSystemOn_muZero (β γ : ℝ) {δ : ℝ} (hδ : δ ∈ ({-1, 1} : Set ℝ)) :
    ContDiffOn ℝ ∞ (muZeroPhi1 β γ δ) (muZeroLocus β γ) ∧
      ContDiffOn ℝ ∞ (muZeroPhi2 β) (muZeroLocus β γ) ∧
      ContDiffOn ℝ ∞ (muZeroPhi3 β γ δ) (muZeroLocus β γ) ∧
      (∀ z ∈ muZeroLocus β γ,
        muZeroPhi3 β γ δ z = muZeroPhi1 β γ δ z - deriv (muZeroPhi1 β γ δ) z) ∧
      SatisfiesUniversalSystemOn (muZeroLocus β γ) 0
        (muZeroPhi1 β γ δ) (muZeroPhi2 β) (muZeroPhi3 β γ δ) ∧
      ∀ z ∈ muZeroLocus β γ, β ^ 2 * Real.exp (4 * z) ≠ 1 → β ≠ 0 →
        muZeroPhi1 β γ δ z * muZeroPhi3 β γ δ z ≠ 0 ∧ muZeroPhi2 β z ≠ 0 := by
  have hδ2 : δ ^ 2 = 1 := by rcases hδ with rfl | rfl <;> norm_num
  have hrad_c : ContDiff ℝ ∞ (fun z : ℝ ↦ γ * Real.exp (2 * z) - β ^ 2 * Real.exp (4 * z) - 1) :=
    (((contDiff_const (c := γ)).mul
      (Real.contDiff_exp.comp ((contDiff_const (c := 2)).mul contDiff_id))).sub
        ((contDiff_const (c := β ^ 2)).mul
          (Real.contDiff_exp.comp ((contDiff_const (c := 4)).mul contDiff_id)))).sub
      (contDiff_const (c := 1))
  have hsqrt_c : ContDiffOn ℝ ∞
      (fun z ↦ Real.sqrt (γ * Real.exp (2 * z) - β ^ 2 * Real.exp (4 * z) - 1))
      (muZeroLocus β γ) := hrad_c.contDiffOn.sqrt fun _ (hz : 0 < _) ↦ ne_of_gt hz
  have hsqrt_ne : ∀ z ∈ muZeroLocus β γ,
      Real.sqrt (γ * Real.exp (2 * z) - β ^ 2 * Real.exp (4 * z) - 1) ≠ 0 :=
    fun _ (hz : 0 < _) ↦ ne_of_gt (Real.sqrt_pos_of_pos hz)
  have hc1 : ContDiffOn ℝ ∞ (muZeroPhi1 β γ δ) (muZeroLocus β γ) :=
    (contDiffOn_const (c := δ)).mul hsqrt_c
  have hc2 : ContDiffOn ℝ ∞ (muZeroPhi2 β) (muZeroLocus β γ) :=
    ((contDiff_const (c := β)).mul
      (Real.contDiff_exp.comp ((contDiff_const (c := 2)).mul contDiff_id))).contDiffOn
  have hnum_c : ContDiff ℝ ∞ (fun z : ℝ ↦ δ * (β ^ 2 * Real.exp (4 * z) - 1)) :=
    (contDiff_const (c := δ)).mul (((contDiff_const (c := β ^ 2)).mul
      (Real.contDiff_exp.comp ((contDiff_const (c := 4)).mul contDiff_id))).sub
        (contDiff_const (c := 1)))
  have hc3 : ContDiffOn ℝ ∞ (muZeroPhi3 β γ δ) (muZeroLocus β γ) :=
    hnum_c.contDiffOn.div hsqrt_c hsqrt_ne
  have hmul_id : ∀ z ∈ muZeroLocus β γ,
      muZeroPhi1 β γ δ z * muZeroPhi3 β γ δ z = β ^ 2 * Real.exp (4 * z) - 1 := by
    intro z hz; dsimp [muZeroPhi1, muZeroPhi3]
    set R := Real.sqrt (γ * Real.exp (2 * z) - β ^ 2 * Real.exp (4 * z) - 1)
    have hR_ne : R ≠ 0 := hsqrt_ne z hz
    field_simp [hR_ne]; linear_combination (β ^ 2 * Real.exp (4 * z) - 1) * hδ2
  have hrel11 : ∀ z ∈ muZeroLocus β γ,
      muZeroPhi3 β γ δ z = muZeroPhi1 β γ δ z - deriv (muZeroPhi1 β γ δ) z := by
    intro z (hz : 0 < _)
    have hd_rad : HasDerivAt (fun w ↦ γ * Real.exp (2 * w) - β ^ 2 * Real.exp (4 * w) - 1)
        (2 * γ * Real.exp (2 * z) - 4 * β ^ 2 * Real.exp (4 * z)) z := by
      convert (((((hasDerivAt_id' z).const_mul 2).exp).const_mul γ).fun_sub
        ((((hasDerivAt_id' z).const_mul 4).exp).const_mul (β ^ 2))).sub_const 1 using 1; ring
    have hd1 : deriv (muZeroPhi1 β γ δ) z =
        δ * (γ * Real.exp (2 * z) - 2 * β ^ 2 * Real.exp (4 * z)) /
          Real.sqrt (γ * Real.exp (2 * z) - β ^ 2 * Real.exp (4 * z) - 1) := by
      rw [show muZeroPhi1 β γ δ = fun w ↦
          δ * Real.sqrt (γ * Real.exp (2 * w) - β ^ 2 * Real.exp (4 * w) - 1) from rfl,
        ((hd_rad.sqrt (ne_of_gt hz)).const_mul δ).deriv]
      set R := Real.sqrt (γ * Real.exp (2 * z) - β ^ 2 * Real.exp (4 * z) - 1)
      field_simp [show R ≠ 0 from hsqrt_ne z hz]; ring
    rw [hd1]; dsimp [muZeroPhi1, muZeroPhi3]
    set R := Real.sqrt (γ * Real.exp (2 * z) - β ^ 2 * Real.exp (4 * z) - 1)
    have hR2 : R ^ 2 = γ * Real.exp (2 * z) - β ^ 2 * Real.exp (4 * z) - 1 := Real.sq_sqrt hz.le
    field_simp [show R ≠ 0 from hsqrt_ne z hz]; rw [hR2]; ring_nf
  rw [satisfiesUniversalSystemOn_iff]
  refine ⟨hc1, hc2, hc3, hrel11, fun z hz ↦ ?_, fun z hz hne1 hb ↦ ?_⟩
  · have hd2 : deriv (muZeroPhi2 β) z = 2 * β * Real.exp (2 * z) := by
      rw [show muZeroPhi2 β = fun w ↦ β * Real.exp (2 * w) from rfl]
      exact (by convert (((hasDerivAt_id' z).const_mul 2).exp).const_mul β using 1; ring :
        HasDerivAt _ _ z).deriv
    rw [satisfiesUniversalSystemAt_iff, hd2]
    refine ⟨by linarith [hrel11 z hz], by dsimp [muZeroPhi2]; ring, ?_⟩
    rw [hmul_id z hz]; dsimp [muZeroPhi2]
    have hexp4 : Real.exp (2 * z) ^ 2 = Real.exp (4 * z) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    linear_combination -β ^ 2 * hexp4
  · exact ⟨by rw [hmul_id z hz]; exact sub_ne_zero.mpr hne1, mul_ne_zero hb (Real.exp_ne_zero _)⟩

/-- **Erratum counterexample for printed `(5.0.13)`.** At `m₁ = 1, β = 1, γ = 10, δ = 1, x = 1/2`,
the printed numerator `β² e^{2 m₁ x} - 1` violates `a c - b² = -1` inside `muZeroLocus 1 10`. -/
theorem erratum_printed_muZero_coeffC_counterexample :
    let z : ℝ := 1 / 2
    let a : ℝ := muZeroPhi1 1 10 1 z; let b : ℝ := muZeroPhi2 1 z
    let cPrinted : ℝ := (1 ^ 2 * Real.exp (2 * z) - 1) /
      Real.sqrt (10 * Real.exp (2 * z) - 1 ^ 2 * Real.exp (4 * z) - 1)
    z ∈ muZeroLocus 1 10 ∧ a * cPrinted - b ^ 2 ≠ -1 := by
  intro z a b cPrinted
  have he_gt2 : 2 < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
  have he_lt4 : Real.exp 1 < 4 := by
    have h1 : (1 / 2 : ℝ) < Real.exp (-1 / 2) := by
      linarith [Real.add_one_lt_exp (show (-1 / 2 : ℝ) ≠ 0 by norm_num)]
    have h2 : Real.exp (1 / 2) * Real.exp (-1 / 2) = 1 := by rw [← Real.exp_add]; norm_num
    have h4 : Real.exp 1 = Real.exp (1 / 2) * Real.exp (1 / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    nlinarith [Real.exp_pos (1 / 2)]
  have hz2 : 2 * z = 1 := by dsimp [z]; ring
  have hz4 : 4 * z = 2 := by dsimp [z]; ring
  have hexp2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [sq, ← Real.exp_add]; congr 1; ring
  have hpos : 0 < 10 * Real.exp (2 * z) - 1 ^ 2 * Real.exp (4 * z) - 1 := by
    rw [hz2, hz4, hexp2]; nlinarith
  refine ⟨hpos, ?_⟩
  have hcalc : a * cPrinted - b ^ 2 = Real.exp 1 - 1 - Real.exp 1 ^ 2 := by
    dsimp [a, b, cPrinted, muZeroPhi1, muZeroPhi2]
    set R := Real.sqrt (10 * Real.exp (2 * z) - 1 ^ 2 * Real.exp (4 * z) - 1)
    field_simp [show R ≠ 0 from ne_of_gt (Real.sqrt_pos_of_pos hpos)]; rw [hz2]
  rw [hcalc]; intro heq; nlinarith

/-! ### Case `μ ≠ 0` reduction `(5.0.14)`–`(5.0.16)` and coefficient non-vanishing -/

/-- Auxiliary difference `φ(z) = ((μ² - 1) / μ) φ₂(z) + (β / μ) e^{2z}` (`\label{5.0.14}`). -/
def muNeZeroPhi (μ β : ℝ) (φ₂ : ℝ → ℝ) (z : ℝ) : ℝ :=
  ((μ ^ 2 - 1) / μ) * φ₂ z + (β / μ) * Real.exp (2 * z)
@[simp] theorem muNeZeroPhi_apply (μ β : ℝ) (φ₂ : ℝ → ℝ) (z : ℝ) :
    muNeZeroPhi μ β φ₂ z = ((μ ^ 2 - 1) / μ) * φ₂ z + (β / μ) * Real.exp (2 * z) := by rfl

/-- Quadratic discriminant `Δ(z) = φ(z)² - 4 (1 - φ₂(z)²)` (`\label{5.0.15}`). -/
def muNeZeroDiscr (μ β : ℝ) (φ₂ : ℝ → ℝ) (z : ℝ) : ℝ :=
  muNeZeroPhi μ β φ₂ z ^ 2 - 4 * (1 - φ₂ z ^ 2)
@[simp] theorem muNeZeroDiscr_apply (μ β : ℝ) (φ₂ : ℝ → ℝ) (z : ℝ) :
    muNeZeroDiscr μ β φ₂ z = muNeZeroPhi μ β φ₂ z ^ 2 - 4 * (1 - φ₂ z ^ 2) := by rfl

/-- Quadratic root `φ₁(z) = (-φ(z) + δ √Δ(z)) / 2` (`\label{5.0.15}`, `δ ∈ {-1, 1}`). -/
def muNeZeroPhi1 (μ β δ : ℝ) (φ₂ : ℝ → ℝ) (z : ℝ) : ℝ :=
  (-muNeZeroPhi μ β φ₂ z + δ * Real.sqrt (muNeZeroDiscr μ β φ₂ z)) / 2
@[simp] theorem muNeZeroPhi1_apply (μ β δ : ℝ) (φ₂ : ℝ → ℝ) (z : ℝ) :
    muNeZeroPhi1 μ β δ φ₂ z =
      (-muNeZeroPhi μ β φ₂ z + δ * Real.sqrt (muNeZeroDiscr μ β φ₂ z)) / 2 := by rfl

/-- Companion function `φ₃(z) = φ₁(z) + φ(z)` (`\label{5.0.14}`). -/
def muNeZeroPhi3 (μ β δ : ℝ) (φ₂ : ℝ → ℝ) (z : ℝ) : ℝ :=
  muNeZeroPhi1 μ β δ φ₂ z + muNeZeroPhi μ β φ₂ z
@[simp] theorem muNeZeroPhi3_apply (μ β δ : ℝ) (φ₂ : ℝ → ℝ) (z : ℝ) :
    muNeZeroPhi3 μ β δ φ₂ z = muNeZeroPhi1 μ β δ φ₂ z + muNeZeroPhi μ β φ₂ z := by rfl

/-- Leading coefficient `(1 + μ²) √Δ + δ (μ² - 1) φ + 4 δ μ φ₂` of `φ₂'` in `(5.0.16)`. -/
def muNeZeroOdeCoeff (μ β δ : ℝ) (φ₂ : ℝ → ℝ) (z : ℝ) : ℝ :=
  (1 + μ ^ 2) * Real.sqrt (muNeZeroDiscr μ β φ₂ z) +
    δ * (μ ^ 2 - 1) * muNeZeroPhi μ β φ₂ z + 4 * δ * μ * φ₂ z
@[simp] theorem muNeZeroOdeCoeff_apply (μ β δ : ℝ) (φ₂ : ℝ → ℝ) (z : ℝ) :
    muNeZeroOdeCoeff μ β δ φ₂ z = (1 + μ ^ 2) * Real.sqrt (muNeZeroDiscr μ β φ₂ z) +
      δ * (μ ^ 2 - 1) * muNeZeroPhi μ β φ₂ z + 4 * δ * μ * φ₂ z := by rfl

/-- Scalar ODE residual `(5.0.16)` for `φ₂`. -/
def muNeZeroOdeResidual (μ β δ : ℝ) (φ₂ : ℝ → ℝ) (z : ℝ) : ℝ :=
  muNeZeroOdeCoeff μ β δ φ₂ z * deriv φ₂ z -
    2 * (1 + μ ^ 2) * Real.sqrt (muNeZeroDiscr μ β φ₂ z) * φ₂ z +
    2 * δ * β * Real.exp (2 * z) * muNeZeroPhi μ β φ₂ z
@[simp] theorem muNeZeroOdeResidual_apply (μ β δ : ℝ) (φ₂ : ℝ → ℝ) (z : ℝ) :
    muNeZeroOdeResidual μ β δ φ₂ z = muNeZeroOdeCoeff μ β δ φ₂ z * deriv φ₂ z -
      2 * (1 + μ ^ 2) * Real.sqrt (muNeZeroDiscr μ β φ₂ z) * φ₂ z +
      2 * δ * β * Real.exp (2 * z) * muNeZeroPhi μ β φ₂ z := by rfl

/-- **Non-vanishing of `muNeZeroOdeCoeff` (`main.tex:1107`).** For `μ ≠ 0`, `δ ∈ {-1, 1}`, and
`0 ≤ Δ(z)`, `muNeZeroOdeCoeff μ β δ φ₂ z ≠ 0` whenever `β² e^{4z} ≠ (1 + μ²)²`. -/
theorem muNeZeroOdeCoeff_ne_zero {μ β δ : ℝ} (hμ : μ ≠ 0) (hδ : δ ∈ ({-1, 1} : Set ℝ))
    {φ₂ : ℝ → ℝ} {z : ℝ} (hΔ : 0 ≤ muNeZeroDiscr μ β φ₂ z)
    (hβ : β ^ 2 * Real.exp (4 * z) ≠ (1 + μ ^ 2) ^ 2) :
    muNeZeroOdeCoeff μ β δ φ₂ z ≠ 0 := by
  have hδ2 : δ ^ 2 = 1 := by rcases hδ with rfl | rfl <;> norm_num
  have hμ_phi : μ * muNeZeroPhi μ β φ₂ z - (μ ^ 2 - 1) * φ₂ z = β * Real.exp (2 * z) := by
    dsimp [muNeZeroPhi]; field_simp [hμ]; ring
  have hexp4 : Real.exp (2 * z) ^ 2 = Real.exp (4 * z) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have hdiff_sq : (μ * muNeZeroPhi μ β φ₂ z - (μ ^ 2 - 1) * φ₂ z) ^ 2 = β ^ 2 * Real.exp (4 * z) :=
    by rw [hμ_phi, mul_pow, hexp4]
  have hprod : muNeZeroOdeCoeff μ β δ φ₂ z * muNeZeroOdeCoeff μ β (-δ) φ₂ z =
      4 * (β ^ 2 * Real.exp (4 * z) - (1 + μ ^ 2) ^ 2) := by
    rw [muNeZeroOdeCoeff_apply, muNeZeroOdeCoeff_apply]
    set R := Real.sqrt (muNeZeroDiscr μ β φ₂ z)
    have hR2 : R ^ 2 = muNeZeroPhi μ β φ₂ z ^ 2 - 4 * (1 - φ₂ z ^ 2) := Real.sq_sqrt hΔ
    linear_combination (1 + μ ^ 2) ^ 2 * hR2 -
      ((μ ^ 2 - 1) * muNeZeroPhi μ β φ₂ z + 4 * μ * φ₂ z) ^ 2 * hδ2 + 4 * hdiff_sq
  intro h0; rw [h0, zero_mul] at hprod; exact hβ (sub_eq_zero.mp (by linarith))

/-- **Sharpness counterexample for `main.tex:1107`.** At `β² e^{4z} = (1 + μ²)²` (`μ = 1, β = 2,
z = 0, φ₂(0) = 2, δ = -1`), `Δ(0) = 16 > 0` and `φ₁ φ₃ - φ₂² = -1`, yet `muNeZeroOdeCoeff = 0`. -/
theorem erratum_muNeZeroOdeCoeff_vanishes_at_critical_beta :
    0 < muNeZeroDiscr 1 2 (fun _ ↦ 2) 0 ∧
      muNeZeroPhi1 1 2 (-1) (fun _ ↦ 2) 0 * muNeZeroPhi3 1 2 (-1) (fun _ ↦ 2) 0 - 2 ^ 2 = -1 ∧
      muNeZeroOdeCoeff 1 2 (-1) (fun _ ↦ 2) 0 = 0 := by
  have hΔ : muNeZeroDiscr 1 2 (fun _ ↦ 2) 0 = 16 := by
    dsimp [muNeZeroDiscr, muNeZeroPhi]; norm_num
  have hsqrt : Real.sqrt 16 = 4 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨by rw [hΔ]; norm_num, ?_, ?_⟩ <;>
    (dsimp [muNeZeroPhi3, muNeZeroPhi1, muNeZeroOdeCoeff]; rw [hΔ, hsqrt];
      dsimp [muNeZeroPhi]; norm_num)

/-- **Reconstruction of `(φ₁, φ₂, φ₃)` from the scalar `μ ≠ 0` ODE
(`\label{5.0.14}`–`(5.0.16)`).** -/
theorem satisfiesUniversalSystemOn_of_muNeZeroOde {I : Set ℝ} (hI_open : IsOpen I) {μ β δ : ℝ}
    (hμ : μ ≠ 0) (hδ : δ ∈ ({-1, 1} : Set ℝ)) {φ₂ : ℝ → ℝ} (hφ₂ : ContDiffOn ℝ ∞ φ₂ I)
    (hΔ_pos : ∀ z ∈ I, 0 < muNeZeroDiscr μ β φ₂ z)
    (hode : ∀ z ∈ I, muNeZeroOdeResidual μ β δ φ₂ z = 0) :
    ContDiffOn ℝ ∞ (muNeZeroPhi1 μ β δ φ₂) I ∧
      ContDiffOn ℝ ∞ (muNeZeroPhi3 μ β δ φ₂) I ∧
      SatisfiesUniversalSystemOn I μ (muNeZeroPhi1 μ β δ φ₂) φ₂ (muNeZeroPhi3 μ β δ φ₂) ∧
      ∀ z ∈ I, muNeZeroPhi1 μ β δ φ₂ z * muNeZeroPhi3 μ β δ φ₂ z = φ₂ z ^ 2 - 1 := by
  have hδ2 : δ ^ 2 = 1 := by rcases hδ with rfl | rfl <;> norm_num
  have hphi_c : ContDiffOn ℝ ∞ (muNeZeroPhi μ β φ₂) I :=
    ((contDiffOn_const (c := (μ ^ 2 - 1) / μ)).mul hφ₂).add
      (((contDiff_const (c := β / μ)).mul
        (Real.contDiff_exp.comp ((contDiff_const (c := 2)).mul contDiff_id))).contDiffOn)
  have hΔ_c : ContDiffOn ℝ ∞ (muNeZeroDiscr μ β φ₂) I :=
    (hphi_c.pow 2).sub ((contDiffOn_const (c := 4)).mul
      ((contDiffOn_const (c := 1)).sub (hφ₂.pow 2)))
  have hsqrt_c : ContDiffOn ℝ ∞ (fun z ↦ Real.sqrt (muNeZeroDiscr μ β φ₂ z)) I :=
    hΔ_c.sqrt fun z hz ↦ ne_of_gt (hΔ_pos z hz)
  have hc1 : ContDiffOn ℝ ∞ (muNeZeroPhi1 μ β δ φ₂) I :=
    (hphi_c.neg.add ((contDiffOn_const (c := δ)).mul hsqrt_c)).div_const 2
  have hc3 : ContDiffOn ℝ ∞ (muNeZeroPhi3 μ β δ φ₂) I := hc1.add hphi_c
  have hprod : ∀ z ∈ I, muNeZeroPhi1 μ β δ φ₂ z * muNeZeroPhi3 μ β δ φ₂ z = φ₂ z ^ 2 - 1 := by
    intro z hz; have hsq := Real.sq_sqrt (hΔ_pos z hz).le
    dsimp [muNeZeroPhi3, muNeZeroPhi1]
    rw [show ((-muNeZeroPhi μ β φ₂ z + δ * Real.sqrt (muNeZeroDiscr μ β φ₂ z)) / 2) *
        ((-muNeZeroPhi μ β φ₂ z + δ * Real.sqrt (muNeZeroDiscr μ β φ₂ z)) / 2 +
          muNeZeroPhi μ β φ₂ z) =
        (δ ^ 2 * Real.sqrt (muNeZeroDiscr μ β φ₂ z) ^ 2 - muNeZeroPhi μ β φ₂ z ^ 2) / 4 by ring,
      hδ2, one_mul, hsq]; dsimp [muNeZeroDiscr]; ring
  rw [satisfiesUniversalSystemOn_iff]; refine ⟨hc1, hc3, fun z hz ↦ ?_, hprod⟩
  have hnhds := hI_open.mem_nhds hz; have hΔz := hΔ_pos z hz
  have hs_ne : Real.sqrt (muNeZeroDiscr μ β φ₂ z) ≠ 0 := ne_of_gt (Real.sqrt_pos_of_pos hΔz)
  have hd_φ₂ := ((hφ₂.differentiableOn (by simp) z hz).differentiableAt hnhds).hasDerivAt
  have hd_phi : HasDerivAt (muNeZeroPhi μ β φ₂)
      (((μ ^ 2 - 1) / μ) * deriv φ₂ z + 2 * (β / μ) * Real.exp (2 * z)) z := by
    rw [show muNeZeroPhi μ β φ₂ = fun w ↦ ((μ ^ 2 - 1) / μ) * φ₂ w + (β / μ) * Real.exp (2 * w)
      from rfl]
    convert (hd_φ₂.const_mul ((μ ^ 2 - 1) / μ)).fun_add
      ((((hasDerivAt_id' z).const_mul 2).exp).const_mul (β / μ)) using 1; ring
  have hd_Δ : HasDerivAt (muNeZeroDiscr μ β φ₂)
      (2 * muNeZeroPhi μ β φ₂ z * (((μ ^ 2 - 1) / μ) * deriv φ₂ z +
        2 * (β / μ) * Real.exp (2 * z)) + 8 * φ₂ z * deriv φ₂ z) z := by
    have hsub : HasDerivAt (fun w ↦ 4 * (1 - φ₂ w ^ 2)) (-8 * φ₂ z * deriv φ₂ z) z := by
      convert ((hasDerivAt_const z (1 : ℝ)).fun_sub (hd_φ₂.pow 2)).const_mul 4 using 1; ring
    rw [show muNeZeroDiscr μ β φ₂ = fun w ↦ muNeZeroPhi μ β φ₂ w ^ 2 - 4 * (1 - φ₂ w ^ 2)
      from rfl]
    convert (hd_phi.pow 2).fun_sub hsub using 1; ring
  have hd_φ₁ : deriv (muNeZeroPhi1 μ β δ φ₂) z =
      (-(((μ ^ 2 - 1) / μ) * deriv φ₂ z + 2 * (β / μ) * Real.exp (2 * z)) +
        δ * ((2 * muNeZeroPhi μ β φ₂ z *
          (((μ ^ 2 - 1) / μ) * deriv φ₂ z + 2 * (β / μ) * Real.exp (2 * z)) +
            8 * φ₂ z * deriv φ₂ z) / (2 * Real.sqrt (muNeZeroDiscr μ β φ₂ z)))) / 2 := by
    rw [show muNeZeroPhi1 μ β δ φ₂ = fun w ↦
        (-muNeZeroPhi μ β φ₂ w + δ * Real.sqrt (muNeZeroDiscr μ β φ₂ w)) / 2 from rfl]
    exact ((hd_phi.fun_neg.fun_add ((hd_Δ.sqrt (ne_of_gt hΔz)).const_mul δ)).div_const 2).deriv
  have hd_φ₃ : deriv (muNeZeroPhi3 μ β δ φ₂) z = deriv (muNeZeroPhi1 μ β δ φ₂) z +
      (((μ ^ 2 - 1) / μ) * deriv φ₂ z + 2 * (β / μ) * Real.exp (2 * z)) := by
    rw [show muNeZeroPhi3 μ β δ φ₂ = fun w ↦
        muNeZeroPhi1 μ β δ φ₂ w + muNeZeroPhi μ β φ₂ w from rfl]
    exact ((((hc1.differentiableOn (by simp) z hz).differentiableAt hnhds).hasDerivAt).fun_add
      hd_phi).deriv
  have h10_scaled : 2 * Real.sqrt (muNeZeroDiscr μ β φ₂ z) *
      (μ * deriv (muNeZeroPhi1 μ β δ φ₂) z -
        ((1 + μ ^ 2) * φ₂ z - μ ^ 2 * deriv φ₂ z - β * Real.exp (2 * z))) =
      muNeZeroOdeResidual μ β δ φ₂ z := by
    rw [hd_φ₁, muNeZeroOdeResidual_apply, muNeZeroOdeCoeff_apply]
    set R := Real.sqrt (muNeZeroDiscr μ β φ₂ z); field_simp [hμ, show R ≠ 0 from hs_ne]; ring
  have h10 : μ * deriv (muNeZeroPhi1 μ β δ φ₂) z =
      (1 + μ ^ 2) * φ₂ z - μ ^ 2 * deriv φ₂ z - β * Real.exp (2 * z) := by
    rw [hode z hz] at h10_scaled
    linarith [(mul_eq_zero.mp h10_scaled).resolve_left (mul_ne_zero two_ne_zero hs_ne)]
  rw [satisfiesUniversalSystemAt_iff]; refine ⟨?_, ?_, by linarith [hprod z hz]⟩
  · have hm0 : μ * (deriv (muNeZeroPhi1 μ β δ φ₂) z + μ * deriv φ₂ z - muNeZeroPhi1 μ β δ φ₂ z -
        2 * μ * φ₂ z + muNeZeroPhi3 μ β δ φ₂ z) = 0 := by
      dsimp [muNeZeroPhi3, muNeZeroPhi]
      have h1 : μ * (((μ ^ 2 - 1) / μ) * φ₂ z + (β / μ) * Real.exp (2 * z)) =
          (μ ^ 2 - 1) * φ₂ z + β * Real.exp (2 * z) := by field_simp [hμ]
      linear_combination h10 + h1
    exact (mul_eq_zero.mp hm0).resolve_left hμ
  · rw [hd_φ₃]; dsimp [muNeZeroPhi3, muNeZeroPhi]
    have h1 : μ * (((μ ^ 2 - 1) / μ) * deriv φ₂ z + 2 * (β / μ) * Real.exp (2 * z)) =
        (μ ^ 2 - 1) * deriv φ₂ z + 2 * β * Real.exp (2 * z) := by field_simp [hμ]
    have h2 : μ * (((μ ^ 2 - 1) / μ) * φ₂ z + (β / μ) * Real.exp (2 * z)) =
        (μ ^ 2 - 1) * φ₂ z + β * Real.exp (2 * z) := by field_simp [hμ]
    linear_combination h10 + h1 - h2

/-! ### Unconditional local `C^∞` universal connection existence and Bonnet realization -/

private lemma hasDerivAt_intervalIntegral_Ioo {a b x₀ x : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Ioo a b)) (hx₀ : x₀ ∈ Ioo a b) (hx : x ∈ Ioo a b) :
    HasDerivAt (fun u ↦ ∫ y in x₀..u, f y) (f x) x := by
  let c : ℝ := (a + min x₀ x) / 2; let d : ℝ := (max x₀ x + b) / 2
  have hc_lt : c < min x₀ x := by dsimp [c]; linarith [lt_min hx₀.1 hx.1]
  have hd_gt : max x₀ x < d := by dsimp [d]; linarith [max_lt hx₀.2 hx.2]
  have hcd : c ≤ d := le_of_lt (hc_lt.trans (min_le_max.trans_lt hd_gt))
  have hsub : Icc c d ⊆ Ioo a b := fun y hy ↦
    ⟨lt_of_lt_of_le (by dsimp [c]; linarith [lt_min hx₀.1 hx.1]) hy.1,
      lt_of_le_of_lt hy.2 (by dsimp [d]; linarith [max_lt hx₀.2 hx.2])⟩
  have hx_mem : x ∈ Ioo c d :=
    ⟨lt_of_lt_of_le hc_lt (min_le_right _ _), lt_of_le_of_lt (le_max_right _ _) hd_gt⟩
  have hx₀_mem : x₀ ∈ Icc c d := ⟨(hc_lt.trans_le (min_le_left _ _)).le,
    ((le_max_left _ _).trans_lt hd_gt).le⟩
  have hd_ext := ((TauCeti.continuous_extendIcc_of_continuousOn hcd (hf.mono hsub))
    |>.integral_hasStrictDerivAt x₀ x).hasDerivAt
  rw [TauCeti.extendIcc_of_mem hcd f (Ioo_subset_Icc_self hx_mem)] at hd_ext
  refine hd_ext.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hx_mem] with u hu
  exact intervalIntegral.integral_congr fun y hy ↦ (TauCeti.extendIcc_of_mem hcd f
    ((convex_Icc c d).ordConnected.uIcc_subset hx₀_mem (Ioo_subset_Icc_self hu) hy)).symm

/-- **Local `C^∞` existence of universal connection functions for all `μ ∈ ℝ`.** Around every
`z₀ ∈ ℝ`, there exist an open connected interval `I ∋ z₀` and `C^∞` functions `φ₁, φ₂, φ₃` on `I`
satisfying `SatisfiesUniversalSystemOn I μ φ₁ φ₂ φ₃`, `φ₁ z * φ₃ z ≠ 0`, and `φ₂ z ≠ 0`. -/
theorem exists_local_universal_connection_functions (μ z₀ : ℝ) :
    ∃ I : Set ℝ, IsOpen I ∧ IsConnected I ∧ z₀ ∈ I ∧
      ∃ φ₁ φ₂ φ₃ : ℝ → ℝ, ContDiffOn ℝ ∞ φ₁ I ∧ ContDiffOn ℝ ∞ φ₂ I ∧ ContDiffOn ℝ ∞ φ₃ I ∧
        SatisfiesUniversalSystemOn I μ φ₁ φ₂ φ₃ ∧ ∀ z ∈ I, φ₁ z * φ₃ z ≠ 0 ∧ φ₂ z ≠ 0 := by
  by_cases hμ : μ = 0
  · subst hμ; let β : ℝ := 2 * Real.exp (-2 * z₀); let γ : ℝ := 7 * Real.exp (-2 * z₀)
    let S : Set ℝ := muZeroLocus β γ ∩ {z | 1 < β ^ 2 * Real.exp (4 * z)}
    have hS_open : IsOpen S := (isOpen_muZeroLocus β γ).inter (isOpen_lt continuous_const
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).const_mul (β ^ 2)))
    have hexp2 : Real.exp (-2 * z₀) * Real.exp (2 * z₀) = 1 := by rw [← Real.exp_add]; simp
    have hexp4 : β ^ 2 * Real.exp (4 * z₀) = 4 := by
      dsimp [β]; rw [mul_pow, mul_assoc, sq (Real.exp (-2 * z₀)), mul_assoc, ← Real.exp_add,
        ← Real.exp_add]; ring_nf; norm_num
    have hz₀_S : z₀ ∈ S := by
      refine ⟨?_, ?_⟩
      · change 0 < γ * Real.exp (2 * z₀) - β ^ 2 * Real.exp (4 * z₀) - 1
        rw [show γ * Real.exp (2 * z₀) = 7 by dsimp [γ]; rw [mul_assoc, hexp2, mul_one], hexp4]
        norm_num
      · change 1 < β ^ 2 * Real.exp (4 * z₀); rw [hexp4]; norm_num
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (hS_open.mem_nhds hz₀_S)
    let I := Metric.ball z₀ r; have hz₀_I : z₀ ∈ I := Metric.mem_ball_self hr_pos
    rcases satisfiesUniversalSystemOn_muZero β γ (δ := 1) (by simp) with
      ⟨hc1, hc2, hc3, _, hsys, hne⟩
    exact ⟨I, Metric.isOpen_ball, (convex_ball z₀ r).isConnected ⟨z₀, hz₀_I⟩, hz₀_I,
      muZeroPhi1 β γ 1, muZeroPhi2 β, muZeroPhi3 β γ 1,
      hc1.mono fun _ hz ↦ (hr_sub hz).1, hc2.mono fun _ hz ↦ (hr_sub hz).1,
      hc3.mono fun _ hz ↦ (hr_sub hz).1,
      satisfiesUniversalSystemOn_iff.mpr fun z hz ↦
        satisfiesUniversalSystemOn_iff.mp hsys z (hr_sub hz).1,
      fun z hz ↦ hne z (hr_sub hz).1 (ne_of_gt (hr_sub hz).2)
        (mul_ne_zero two_ne_zero (Real.exp_ne_zero _))⟩
  · let Y : Set ℝ := Ioo 1 3; have h2Y : (2 : ℝ) ∈ Y := ⟨by norm_num, by norm_num⟩
    let Δy : ℝ → ℝ := fun y ↦ (((μ ^ 2 - 1) / μ) * y) ^ 2 - 4 * (1 - y ^ 2)
    have hΔy_eq : ∀ y, Δy y = muNeZeroDiscr μ 0 id y := fun y ↦ by simp [Δy]
    have hΔy_pos : ∀ y ∈ Y, 0 < Δy y := fun y ⟨hy1, _⟩ ↦ by
      dsimp [Δy]; nlinarith [sq_nonneg (((μ ^ 2 - 1) / μ) * y)]
    let Dy : ℝ → ℝ := fun y ↦ muNeZeroOdeCoeff μ 0 1 id y
    let Ny : ℝ → ℝ := fun y ↦ 2 * (1 + μ ^ 2) * Real.sqrt (Δy y) * y
    let g : ℝ → ℝ := fun y ↦ Dy y / Ny y
    have hDy_ne : ∀ y ∈ Y, Dy y ≠ 0 := fun y hy ↦
      muNeZeroOdeCoeff_ne_zero hμ (by simp) (by rw [← hΔy_eq]; exact (hΔy_pos y hy).le)
        (by have hpos : 0 < (1 + μ ^ 2) ^ 2 := by positivity
            exact ne_of_lt (by simpa using hpos))
    have hNy_ne : ∀ y ∈ Y, Ny y ≠ 0 := fun y hy ↦ mul_ne_zero
      (mul_ne_zero (by positivity) (ne_of_gt (Real.sqrt_pos_of_pos (hΔy_pos y hy))))
      (by linarith [hy.1])
    have hg_ne : ∀ y ∈ Y, g y ≠ 0 := fun y hy ↦ div_ne_zero (hDy_ne y hy) (hNy_ne y hy)
    have hΔ_c : ContDiff ℝ ∞ Δy :=
      (((contDiff_const (c := (μ ^ 2 - 1) / μ)).mul contDiff_id).pow 2).sub
        ((contDiff_const (c := 4)).mul ((contDiff_const (c := 1)).sub (contDiff_id.pow 2)))
    have hsqrt_c : ContDiffOn ℝ ∞ (fun y ↦ Real.sqrt (Δy y)) Y :=
      hΔ_c.contDiffOn.sqrt fun y hy ↦ ne_of_gt (hΔy_pos y hy)
    have hDy_c : ContDiffOn ℝ ∞ Dy Y :=
      ((((contDiffOn_const (c := 1 + μ ^ 2)).mul hsqrt_c).add
        ((contDiffOn_const (c := 1 * (μ ^ 2 - 1))).mul
          ((contDiffOn_const (c := (μ ^ 2 - 1) / μ)).mul contDiff_id.contDiffOn))).add
            ((contDiffOn_const (c := 4 * 1 * μ)).mul contDiff_id.contDiffOn)).congr
        fun y _ ↦ by simp [Dy, hΔy_eq, mul_assoc]
    have hg_c : ContDiffOn ℝ ∞ g Y :=
      hDy_c.div (((contDiffOn_const (c := 2 * (1 + μ ^ 2))).mul hsqrt_c).mul
        contDiff_id.contDiffOn) hNy_ne
    let H : ℝ → ℝ := fun y ↦ z₀ + ∫ u in (2 : ℝ)..y, g u
    have hH2 : H 2 = z₀ := by simp [H]
    have hH_deriv : ∀ y ∈ Y, HasDerivAt H (g y) y := fun y hy ↦ by
      dsimp [H]; convert (hasDerivAt_const y z₀).fun_add
        (hasDerivAt_intervalIntegral_Ioo hg_c.continuousOn h2Y hy) using 1; ring
    have hH_smooth : ContDiffOn ℝ ∞ H Y := by
      rw [← ENat.coe_top_add_one, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
      exact ⟨fun y hy ↦ (hH_deriv y hy).differentiableAt.differentiableWithinAt, by simp,
        hg_c.congr fun y hy ↦ (hH_deriv y hy).deriv⟩
    have hH2_at : ContDiffAt ℝ ∞ H 2 := hH_smooth.contDiffAt (isOpen_Ioo.mem_nhds h2Y)
    have hH2_fderiv := (hH_deriv 2 h2Y).hasFDerivAt_equiv (hg_ne 2 h2Y)
    let e := hH2_at.toOpenPartialHomeomorph H hH2_fderiv (by simp)
    have he_coe : (e : ℝ → ℝ) = H := hH2_at.toOpenPartialHomeomorph_coe hH2_fderiv (by simp)
    have h2_src : (2 : ℝ) ∈ e.source := hH2_at.mem_toOpenPartialHomeomorph_source hH2_fderiv
      (by simp)
    have hz₀_tgt : z₀ ∈ e.target := by
      rw [← hH2]; exact hH2_at.image_mem_toOpenPartialHomeomorph_target hH2_fderiv (by simp)
    have hz₀_pre : z₀ ∈ e.target ∩ e.symm ⁻¹' Y := by
      refine ⟨hz₀_tgt, ?_⟩; rw [mem_preimage, ← hH2, ← he_coe, e.left_inv h2_src]; exact h2Y
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp
      ((e.isOpen_inter_preimage_symm isOpen_Ioo).mem_nhds hz₀_pre)
    let I := Metric.ball z₀ r; have hz₀_I : z₀ ∈ I := Metric.mem_ball_self hr_pos
    let φ₂ : ℝ → ℝ := e.symm
    have hφ₂_Y : ∀ z ∈ I, φ₂ z ∈ Y := fun z hz ↦ (hr_sub hz).2
    have hH_inv : ∀ z ∈ I, H (φ₂ z) = z := fun z hz ↦ by
      rw [← he_coe]; exact e.right_inv (hr_sub hz).1
    have hφ₂_at : ∀ z ∈ I, ContDiffAt ℝ ∞ φ₂ z := fun z hz ↦
      e.contDiffAt_symm_deriv (hg_ne (φ₂ z) (hφ₂_Y z hz)) (hr_sub hz).1
        (by rw [he_coe]; exact hH_deriv (φ₂ z) (hφ₂_Y z hz))
        (by rw [he_coe]; exact hH_smooth.contDiffAt (isOpen_Ioo.mem_nhds (hφ₂_Y z hz)))
    have hφ₂_c : ContDiffOn ℝ ∞ φ₂ I := fun z hz ↦ (hφ₂_at z hz).contDiffWithinAt
    have hΔ_comp : ∀ z, muNeZeroDiscr μ 0 φ₂ z = Δy (φ₂ z) := fun z ↦ by simp [Δy]
    have hode : ∀ z ∈ I, muNeZeroOdeResidual μ 0 1 φ₂ z = 0 := by
      intro z hz; have hyY := hφ₂_Y z hz
      have hd_comp : HasDerivAt (fun w ↦ H (φ₂ w)) (g (φ₂ z) * deriv φ₂ z) z :=
        (hH_deriv (φ₂ z) hyY).comp z ((hφ₂_at z hz).differentiableAt (by simp)).hasDerivAt
      have hev_id : (fun w ↦ H (φ₂ w)) =ᶠ[𝓝 z] fun w ↦ w := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw using hH_inv w hw
      have hg_mul := hd_comp.unique ((hasDerivAt_id' z).congr_of_eventuallyEq hev_id)
      have hN := hNy_ne (φ₂ z) hyY; dsimp [g] at hg_mul
      have hDN : Dy (φ₂ z) * deriv φ₂ z = Ny (φ₂ z) := by
        calc Dy (φ₂ z) * deriv φ₂ z = (Dy (φ₂ z) / Ny (φ₂ z) * deriv φ₂ z) * Ny (φ₂ z) := by
              field_simp [hN]
          _ = Ny (φ₂ z) := by rw [hg_mul, one_mul]
      simp only [muNeZeroOdeResidual_apply,
        show muNeZeroOdeCoeff μ 0 1 φ₂ z = Dy (φ₂ z) by simp [Dy],
        show 2 * (1 + μ ^ 2) * Real.sqrt (muNeZeroDiscr μ 0 φ₂ z) * φ₂ z = Ny (φ₂ z) by
          simp [Ny, Δy], mul_zero, zero_mul, add_zero]
      linarith
    rcases satisfiesUniversalSystemOn_of_muNeZeroOde Metric.isOpen_ball hμ (by simp) hφ₂_c
      (fun z hz ↦ by rw [hΔ_comp]; exact hΔy_pos (φ₂ z) (hφ₂_Y z hz)) hode with
      ⟨hc1, hc3, hsys, hprod⟩
    refine ⟨I, Metric.isOpen_ball, (convex_ball z₀ r).isConnected ⟨z₀, hz₀_I⟩, hz₀_I,
      muNeZeroPhi1 μ 0 1 φ₂, φ₂, muNeZeroPhi3 μ 0 1 φ₂, hc1, hφ₂_c, hc3, hsys, fun z hz ↦ ?_⟩
    have hy1 : 1 < φ₂ z := (hφ₂_Y z hz).1
    exact ⟨by rw [hprod z hz]; nlinarith, by linarith⟩

/-- **Local universal connection forms and Bonnet pseudospherical surface realization
(`\label{thm1.1}`, Part P3).** Around every generic point `p₀ ∈ U` (`ω₁ ∧ ω₂ ≠ 0`) of a `C^{3,1}`
Novikov solution, there exist local `C^∞` connection coefficients `a, b, c` on an open `V ⊆ U`
satisfying `IsSurfaceFrameFormsOn V` and a `C²` surface immersion `σ` on an open connected `W ⊆ V`
around `p₀` with Gaussian curvature `-1`. -/
theorem exists_local_novikov_pseudospherical_surface {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {u : ℝ × ℝ → ℝ} (hu : IsC31On U u) (hsol : ∀ p ∈ U, novikovResidual u p = 0)
    {m₁ μ ε : ℝ} (hm₁ : m₁ ∈ ({-2, 1} : Set ℝ)) (hε : ε ∈ ({-1, 1} : Set ℝ))
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ U)
    (hw₀ : (novikovOmega1 m₁ u p₀).wedge (novikovOmega2 m₁ μ ε u p₀) ≠ 0) :
    let ω₁ := novikovOmega1 m₁ u; let ω₂ := novikovOmega2 m₁ μ ε u; let ω₃ := novikovOmega3 m₁ μ ε u
    ∃ V ⊆ U, IsOpen V ∧ p₀ ∈ V ∧
      ∃ a b c : ℝ × ℝ → ℝ, ContDiffOn ℝ ∞ a V ∧ ContDiffOn ℝ ∞ b V ∧ ContDiffOn ℝ ∞ c V ∧
        (∀ p ∈ V, a p * c p ≠ 0 ∧ b p ≠ 0) ∧ IsCoframeOn V ω₁ ω₂ ∧
        IsSurfaceFrameFormsOn V ω₁ ω₂ ω₃ (a • ω₁ + b • ω₂) (b • ω₁ + c • ω₂) ∧
        ∃ W ⊆ V, IsOpen W ∧ IsConnected W ∧ p₀ ∈ W ∧
          ∃ σ e₁ e₂ e₃ : ℝ × ℝ → ℝ³,
            RealizesSurfaceFrameOn W σ e₁ e₂ e₃ ω₁ ω₂ ω₃ (a • ω₁ + b • ω₂) (b • ω₁ + c • ω₂) ∧
            ∀ p ∈ W, ParametricSurface.gaussCurvature (σ ∘ planeEquivEuclidean.symm)
              (planeEquivEuclidean p) = -1 := by
  intro ω₁ ω₂ ω₃
  rcases contDiffOn_novikovForms hu m₁ μ ε with ⟨hc1, hc2, hc3⟩
  have hdet_cont : ContinuousOn (fun p ↦
      coeffDx ω₁ p * coeffDy ω₂ p - coeffDy ω₁ p * coeffDx ω₂ p) U :=
    ((contDiffOn_planeOneForm_iff.mp hc1).1.continuousOn.mul
      (contDiffOn_planeOneForm_iff.mp hc2).2.continuousOn).sub
      ((contDiffOn_planeOneForm_iff.mp hc1).2.continuousOn.mul
        (contDiffOn_planeOneForm_iff.mp hc2).1.continuousOn)
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem (hU.mem_nhds hp₀)
    ((hdet_cont.continuousAt (hU.mem_nhds hp₀)).eventually_ne
      ((wedge_ne_zero_iff_det_ne_zero ω₁ ω₂ p₀).mp hw₀)))
  obtain ⟨I, hI_open, _, hz₀_I, φ₁, φ₂, φ₃, hφ₁, hφ₂, hφ₃, hsys, hne⟩ :=
    exists_local_universal_connection_functions μ (m₁ * p₀.1)
  let V : Set (ℝ × ℝ) := Metric.ball p₀ r₀ ∩ {p | m₁ * p.1 ∈ I}
  have hV_open : IsOpen V := Metric.isOpen_ball.inter
    (hI_open.preimage (continuous_const.mul continuous_fst))
  have hp₀_V : p₀ ∈ V := ⟨Metric.mem_ball_self hr₀_pos, hz₀_I⟩
  have hV_U : V ⊆ U := fun p hp ↦ (hr₀ hp.1).1
  have hcof_V : IsCoframeOn V ω₁ ω₂ := fun p hp ↦
    (wedge_ne_zero_iff_det_ne_zero ω₁ ω₂ p).mpr (hr₀ hp.1).2
  have hproj_c : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ m₁ * p.1) :=
    (contDiff_const (c := m₁)).mul contDiff_fst
  let a : ℝ × ℝ → ℝ := fun p ↦ φ₁ (m₁ * p.1)
  let b : ℝ × ℝ → ℝ := fun p ↦ φ₂ (m₁ * p.1)
  let c : ℝ × ℝ → ℝ := fun p ↦ φ₃ (m₁ * p.1)
  have ha_c : ContDiffOn ℝ ∞ a V := hφ₁.comp hproj_c.contDiffOn fun _ hp ↦ hp.2
  have hb_c : ContDiffOn ℝ ∞ b V := hφ₂.comp hproj_c.contDiffOn fun _ hp ↦ hp.2
  have hc_c : ContDiffOn ℝ ∞ c V := hφ₃.comp hproj_c.contDiffOn fun _ hp ↦ hp.2
  have hsurf_V : IsSurfaceFrameFormsOn V ω₁ ω₂ ω₃ (a • ω₁ + b • ω₂) (b • ω₁ + c • ω₂) := by
    rw [← universalConnForm13_def, ← universalConnForm23_def]
    exact (isSurfaceFrameFormsOn_universal_iff hV_open (hu.mono hV_U) (fun p hp ↦ hsol p (hV_U hp))
      hm₁ hε hcof_V
      (fun p hp ↦ (hφ₁.differentiableOn (by simp) _ hp.2).differentiableAt (hI_open.mem_nhds hp.2))
      (fun p hp ↦ (hφ₂.differentiableOn (by simp) _ hp.2).differentiableAt (hI_open.mem_nhds hp.2))
      (fun p hp ↦ (hφ₃.differentiableOn (by simp) _ hp.2).differentiableAt
        (hI_open.mem_nhds hp.2))).mpr fun p hp ↦ satisfiesUniversalSystemOn_iff.mp hsys _ hp.2
  have hω₁_V := hc1.mono hV_U; have hω₂_V := hc2.mono hV_U; have hω₃_V := hc3.mono hV_U
  have hω₁₃_V : ContDiffOn ℝ 1 (a • ω₁ + b • ω₂) V :=
    ((ha_c.of_le (by simp)).smul hω₁_V).add ((hb_c.of_le (by simp)).smul hω₂_V)
  have hω₂₃_V : ContDiffOn ℝ 1 (b • ω₁ + c • ω₂) V :=
    ((hb_c.of_le (by simp)).smul hω₁_V).add ((hc_c.of_le (by simp)).smul hω₂_V)
  obtain ⟨δ, hδ, σ, e₁, e₂, e₃, hWV, hreal⟩ :=
    exists_realizesSurfaceFrameOn_of_isSurfaceFrameFormsOn hV_open hω₁_V hω₂_V hω₃_V hω₁₃_V hω₂₃_V
      hcof_V hsurf_V hp₀_V
  let W := Ioo (p₀.1 - δ) (p₀.1 + δ) ×ˢ Ioo (p₀.2 - δ) (p₀.2 + δ)
  have hW_open : IsOpen W := isOpen_Ioo.prod isOpen_Ioo
  have hp₀_W : p₀ ∈ W := ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have htriad_U : IsPseudosphericalTriadOn U ω₁ ω₂ ω₃ :=
    (isPseudosphericalTriadOn_novikov_iff hU hu hm₁ hε).2.mpr hsol
  refine ⟨V, hV_U, hV_open, hp₀_V, a, b, c, ha_c, hb_c, hc_c,
    fun p hp ↦ hne (m₁ * p.1) hp.2, hcof_V, hsurf_V,
    W, hWV, hW_open, ⟨⟨p₀, hp₀_W⟩, isPreconnected_Ioo.prod isPreconnected_Ioo⟩, hp₀_W,
    σ, e₁, e₂, e₃, hreal, fun p hp ↦ ?_⟩
  have hnhdsW := hW_open.mem_nhds hp; have hpV := hWV hp; have hnhdsV := hV_open.mem_nhds hpV
  exact gaussCurvature_eq_of_adaptedFrame hW_open (K := fun _ ↦ -1) hp hreal.1
    ((hreal.2.1.differentiableOn one_ne_zero p hp).differentiableAt hnhdsW)
    ((hreal.2.2.1.differentiableOn one_ne_zero p hp).differentiableAt hnhdsW)
    ((hω₁_V.differentiableOn one_ne_zero p hpV).differentiableAt hnhdsV)
    ((hω₂_V.differentiableOn one_ne_zero p hpV).differentiableAt hnhdsV)
    (hreal.2.2.2.2.2.1 p hp) (fun q hq ↦ hreal.2.2.2.2.2.2.1 q hq)
    (fun v ↦ ⟨(hreal.2.2.2.2.2.2.2 p hp v).2.1, (hreal.2.2.2.2.2.2.2 p hp v).2.2⟩)
    (hcof_V p hpV) (hsurf_V p hpV).2.2.2.1 (by simpa using (htriad_U p (hV_U hpV)).2.2)

end Papers.arxiv_2309_06291

end
