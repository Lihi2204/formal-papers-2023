module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian J. Eckhardt, Patrick Kappl, Anna
   Kauch, Karsten Held, "A functional-analysis derivation of the parquet equation",
   arXiv:2305.16050 (v2), https://arxiv.org/abs/2305.16050, DOI:
   https://doi.org/10.21468/SciPostPhys.15.5.203. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2305_16050.Defs
public import Papers.arxiv_2305_16050.SecondLegendre
public import Papers.arxiv_2305_16050.Phi4Integral
public import Papers.arxiv_2305_16050.GaussianModel
public import Papers.arxiv_2305_16050.GaussianWick
public import Papers.arxiv_2305_16050.GaussianQuarticVar
public import Papers.arxiv_2305_16050.CoupledSmoothness
public import Papers.arxiv_2305_16050.PerturbativeW
public import Papers.arxiv_2305_16050.PerturbativeGreens
public import Papers.arxiv_2305_16050.CoupledLegendre

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.MeasureTheory.Measure.SymmetricMatrix.PosDef

/-!
# Second-Order Coupled Luttinger–Ward Expansion

First- and second-order coupling (`ε`) derivatives at `ε = 0` of the coupled Luttinger–Ward
functional `Lambda2IntCoupled`, matching the perturbative `O(V₄)` and `O(V₄²)` expansions
around the Gaussian model in Appendix C (`sec:appendix_concreteExample`) and Fig. 1 of
`Paper.tex`:

* First order (`2 ≤ k`): `d/dε |_{ε=0} Λ₂^{int}(ε, G₁, G₂)` equals the Gaussian expectation of
  `Φ₄` evaluated at the Legendre-inverted bare source `invHatGrad (phi4FreeEnergy N 0) _ (G₁, G₂)`,
  yielding the connected tree, 2-leg tadpole, and double-bubble diagrams (`1/24`, `1/4`, `1/8`),
  which collapse to `(1/8) ∑ V₄ G₂ G₂` at `G₁ = 0`.
* Second order at `G₁ = 0` (`3 ≤ k`): differentiating the envelope identity
  `d/dε Λ₂^{int}(ε, 0, H₂) = (∂_ε W_k)(ε, 0, V₂(ε))` along the `G₁ = 0` inverse curve `z(ε)`
  combines `(1/8) triple-bubble + (1/24) watermelon` from `W_k` with the 1-loop tadpole
  self-energy response `d(G₀)/dε|_{ε=0} = -(1/2) G₂ G₂ V₄ G₂` to cancel the triple-bubble
  diagram, leaving solely the `1/48` watermelon vacuum diagram in
  `(1/2) d²/dε² |_{ε=0} Λ₂^{int}(ε, 0, H₂)`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2305_16050.phi4Expect_quartic_invHatGrad_gaussian`.
* `Papers.arxiv_2305_16050.eventuallyEq_deriv_coupling_Lambda2IntCoupled_poly`,
  `Papers.arxiv_2305_16050.deriv_coupling_Lambda2IntCoupled_zero`,
  `Papers.arxiv_2305_16050.deriv_coupling_Lambda2IntCoupled_zero_v1_zero`.
* `Papers.arxiv_2305_16050.half_deriv2_coupling_Lambda2IntCoupled_zero_v1_zero_nhd`,
  `Papers.arxiv_2305_16050.half_deriv2_coupling_Lambda2IntCoupled_zero_v1_zero`,
  `Papers.arxiv_2305_16050.deriv2_coupling_Lambda2IntCoupled_zero_v1_zero`.

## Source correspondence

Formalizes the first- and second-order Luttinger–Ward coupling expansion in Appendix C
(`sec:appendix_concreteExample`) and Fig. 1 (`fig:DiagramsForW`) of
`Paper.tex` (arXiv:2305.16050v2).
-/

public section

noncomputable section

open Filter Matrix Metric Set Topology
open scoped RealInnerProductSpace ContDiff

namespace Papers.arxiv_2305_16050

/-! ### 1. Matrix Helpers and First-Order Coupled Luttinger–Ward Derivative -/

section FirstOrderCoupledLegendre

variable {p : ℕ}

private lemma matrix_posDef_inv_inv {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosDef) :
    A⁻¹⁻¹ = A :=
  Matrix.inv_eq_left_inv (Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA.det_pos.ne'))

private lemma toEuclideanLin_mul_apply (A B : Matrix (Fin p) (Fin p) ℝ) (v : FieldSpace p) :
    (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) := by
  ext i
  simp only [← Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply_apply,
    Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma toEuclideanLin_one_apply (v : FieldSpace p) :
    (1 : Matrix (Fin p) (Fin p) ℝ).toEuclideanLin v = v := by
  ext i
  simp only [← Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply_apply,
    Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Exact Gaussian quartic expectation evaluated at the Gaussian Legendre inverse
`invHatGrad (phi4FreeEnergy N 0) (posDefNegDomain p) y` in terms of `(G₁, G₂) = y`. -/
theorem phi4Expect_quartic_invHatGrad_gaussian {N : ℝ} (hN : 0 < N)
    {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ} (hV₄ : IsSymm4Tensor V₄)
    {y : ParamSpace p} (hy : (y.2 : Matrix (Fin p) (Fin p) ℝ).PosDef) :
    phi4Expect 0 (invHatGrad (phi4FreeEnergy N 0) (posDefNegDomain p) y) (phi4Quartic V₄) =
      phi4Quartic V₄ y.1 +
        (1 / 4 : ℝ) * ∑ a : Fin p, ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p,
          V₄ a b c d * y.1 a * y.1 b * (y.2 : Matrix (Fin p) (Fin p) ℝ) c d +
        (1 / 8 : ℝ) * ∑ a : Fin p, ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p,
          V₄ a b c d * (y.2 : Matrix (Fin p) (Fin p) ℝ) a b *
            (y.2 : Matrix (Fin p) (Fin p) ℝ) c d := by
  obtain ⟨_, hinv⟩ := paramHatGrad_gaussian_surj hN y.1 y.2 hy
  have hy_pair : (y.1, y.2) = y := Prod.ext rfl rfl
  rw [hy_pair] at hinv
  let z : ParamSpace p := invHatGrad (phi4FreeEnergy N 0) (posDefNegDomain p) y
  have hz_eq : z =
      (WithLp.toLp 2 ((y.2 : Matrix (Fin p) (Fin p) ℝ)⁻¹ *ᵥ y.1.ofLp),
        -TauCeti.symmetricInv y.2) := hinv
  have hz_dom : z ∈ posDefNegDomain p := by
    rw [hz_eq, mem_posDefNegDomain_iff]
    simpa [TauCeti.coe_symmetricInv] using hy.inv
  have hG₀ : (-(z.2 : Matrix (Fin p) (Fin p) ℝ))⁻¹ = (y.2 : Matrix (Fin p) (Fin p) ℝ) := by
    simp [hz_eq, TauCeti.coe_symmetricInv, matrix_posDef_inv_inv hy]
  have hz1 : z.1 = (y.2 : Matrix (Fin p) (Fin p) ℝ)⁻¹.toEuclideanLin y.1 := by
    rw [hz_eq]; rfl
  have hμ : (-(z.2 : Matrix (Fin p) (Fin p) ℝ))⁻¹.toEuclideanLin z.1 = y.1 := by
    rw [hG₀, hz1, ← toEuclideanLin_mul_apply,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hy.det_pos.ne'), toEuclideanLin_one_apply]
  have hgauss := phi4Expect_quartic_gaussian hV₄ hz_dom
  dsimp only at hgauss
  rwa [hμ, hG₀] at hgauss

/-- Neighborhood polynomial formula for the first `ε`-derivative of `Lambda2IntCoupled` at
`ε = 0` (`2 ≤ k`). -/
theorem eventuallyEq_deriv_coupling_Lambda2IntCoupled_poly {k : ℕ} (hk : 2 ≤ k) {N : ℝ}
    (hN : 0 < N) {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ} (hV₄ : IsSymm4Tensor V₄)
    {y₀ : ParamSpace p} (hy₀ : (y₀.2 : Matrix (Fin p) (Fin p) ℝ).PosDef) :
    ∀ᶠ y in 𝓝 y₀,
      deriv (fun t : ℝ ↦ Lambda2IntCoupled k N V₄ y₀ (t, y)) 0 =
        phi4Quartic V₄ y.1 +
          (1 / 4 : ℝ) * ∑ a : Fin p, ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p,
            V₄ a b c d * y.1 a * y.1 b * (y.2 : Matrix (Fin p) (Fin p) ℝ) c d +
          (1 / 8 : ℝ) * ∑ a : Fin p, ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p,
            V₄ a b c d * (y.2 : Matrix (Fin p) (Fin p) ℝ) a b *
              (y.2 : Matrix (Fin p) (Fin p) ℝ) c d := by
  have hpd : ∀ᶠ y : ParamSpace p in 𝓝 y₀, (y.2 : Matrix (Fin p) (Fin p) ℝ).PosDef :=
    ((TauCeti.isOpen_posDefMatrix p).preimage continuous_snd).mem_nhds hy₀
  filter_upwards [eventuallyEq_deriv_coupling_Lambda2IntCoupled hk hN V₄ hy₀, hpd] with y heq hy
  rw [heq, phi4Expect_quartic_invHatGrad_gaussian hN hV₄ hy]

/-- Pointwise first `ε`-derivative of `Lambda2IntCoupled` at `(0, y₀)` (`2 ≤ k`). -/
theorem deriv_coupling_Lambda2IntCoupled_zero {k : ℕ} (hk : 2 ≤ k) {N : ℝ} (hN : 0 < N)
    {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ} (hV₄ : IsSymm4Tensor V₄)
    {y₀ : ParamSpace p} (hy₀ : (y₀.2 : Matrix (Fin p) (Fin p) ℝ).PosDef) :
    deriv (fun t : ℝ ↦ Lambda2IntCoupled k N V₄ y₀ (t, y₀)) 0 =
      phi4Quartic V₄ y₀.1 +
        (1 / 4 : ℝ) * ∑ a : Fin p, ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p,
          V₄ a b c d * y₀.1 a * y₀.1 b * (y₀.2 : Matrix (Fin p) (Fin p) ℝ) c d +
        (1 / 8 : ℝ) * ∑ a : Fin p, ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p,
          V₄ a b c d * (y₀.2 : Matrix (Fin p) (Fin p) ℝ) a b *
            (y₀.2 : Matrix (Fin p) (Fin p) ℝ) c d :=
  (eventuallyEq_deriv_coupling_Lambda2IntCoupled_poly hk hN hV₄ hy₀).self_of_nhds

/-- Centered (`G₁ = 0`) first `ε`-derivative of `Lambda2IntCoupled` at `(0, (0, G₂))` (`2 ≤ k`),
leaving only the `(1/8) ∑ V₄ G₂ G₂` double-bubble diagram. -/
theorem deriv_coupling_Lambda2IntCoupled_zero_v1_zero {k : ℕ} (hk : 2 ≤ k) {N : ℝ} (hN : 0 < N)
    {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ} (hV₄ : IsSymm4Tensor V₄)
    {G₂ : SymMat p} (hG₂ : (G₂ : Matrix (Fin p) (Fin p) ℝ).PosDef) :
    deriv (fun ε : ℝ ↦ Lambda2IntCoupled k N V₄ (0, G₂) (ε, (0, G₂))) 0 =
      (1 / 8 : ℝ) * ∑ a : Fin p, ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p,
        V₄ a b c d * (G₂ : Matrix (Fin p) (Fin p) ℝ) a b *
          (G₂ : Matrix (Fin p) (Fin p) ℝ) c d := by
  rw [deriv_coupling_Lambda2IntCoupled_zero hk hN hV₄
    (show (((0 : FieldSpace p), G₂).2 : Matrix (Fin p) (Fin p) ℝ).PosDef from hG₂)]
  simp [phi4Quartic_def]

end FirstOrderCoupledLegendre

/-! ### 2. Second-Order Coupled Luttinger–Ward Derivative at `G₁ = 0` -/

section SecondOrderCoupledLegendre

variable {p : ℕ}

private def symEntryCLM (p : ℕ) (c d : Fin p) : SymMat p →L[ℝ] ℝ :=
  { toFun := fun M ↦ (M : Matrix (Fin p) (Fin p) ℝ) c d
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl
    cont := selfAdjoint.continuous_coe_apply c d }

private lemma symEntryCLM_apply (M : SymMat p) (c d : Fin p) :
    symEntryCLM p c d M = (M : Matrix (Fin p) (Fin p) ℝ) c d := rfl

private lemma invG_differentiableAt {V₂ : SymMat p}
    (hV₂ : ((0 : FieldSpace p), V₂) ∈ posDefNegDomain p) (a b : Fin p) :
    DifferentiableAt ℝ (fun M : SymMat p ↦ invG M a b) V₂ := by
  have hdet : ((-V₂ : SymMat p) : Matrix (Fin p) (Fin p) ℝ).det ≠ 0 := by
    simpa [NegMemClass.coe_neg] using ((mem_posDefNegDomain_iff (0, V₂)).mp hV₂).det_pos.ne'
  have hinv_cd : ContDiffAt ℝ 1 (fun M : SymMat p ↦ TauCeti.symmetricInv (-M)) V₂ :=
    (contDiffAt_symmetricInv hdet).comp V₂ contDiffAt_id.neg
  have hfull : ContDiffAt ℝ 1 (fun M : SymMat p ↦ invG M a b) V₂ := by
    have heq : (fun M : SymMat p ↦ invG M a b) =
        fun M ↦ symEntryCLM p a b (TauCeti.symmetricInv (-M)) := by
      ext M
      simp [invG_def, symEntryCLM_apply, TauCeti.coe_symmetricInv, NegMemClass.coe_neg]
    rw [heq]
    exact (symEntryCLM p a b).contDiff.contDiffAt.comp V₂ hinv_cd
  exact hfull.differentiableAt one_ne_zero

private lemma sum_swap_middle4 {α : Type*} [AddCommMonoid α]
    (f : Fin p → Fin p → Fin p → Fin p → α) :
    ∑ c : Fin p, ∑ d : Fin p, ∑ e : Fin p, ∑ f' : Fin p, f c d e f' =
      ∑ e : Fin p, ∑ f' : Fin p, ∑ c : Fin p, ∑ d : Fin p, f c d e f' := by
  calc ∑ c : Fin p, ∑ d : Fin p, ∑ e : Fin p, ∑ f' : Fin p, f c d e f'
      = ∑ c : Fin p, ∑ e : Fin p, ∑ d : Fin p, ∑ f' : Fin p, f c d e f' :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ c : Fin p, ∑ e : Fin p, ∑ f' : Fin p, ∑ d : Fin p, f c d e f' :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ e : Fin p, ∑ c : Fin p, ∑ f' : Fin p, ∑ d : Fin p, f c d e f' := Finset.sum_comm
    _ = ∑ e : Fin p, ∑ f' : Fin p, ∑ c : Fin p, ∑ d : Fin p, f c d e f' :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

private lemma fderiv_quartic_invG_apply {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ}
    (hV₄ : IsSymm4Tensor V₄) {V₂ : SymMat p}
    (hV₂ : ((0 : FieldSpace p), V₂) ∈ posDefNegDomain p) (ΔV₂ : SymMat p) :
    fderiv ℝ (fun M : SymMat p ↦ (1 / 8 : ℝ) * sum4V V₄ (fun a b c d ↦ invG M a b * invG M c d))
        V₂ ΔV₂ =
      (1 / 4 : ℝ) * ∑ a : Fin p, ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p,
        V₄ a b c d * fderiv ℝ (fun M : SymMat p ↦ invG M a b) V₂ ΔV₂ * invG V₂ c d := by
  have hd (a b : Fin p) : DifferentiableAt ℝ (fun M : SymMat p ↦ invG M a b) V₂ :=
    invG_differentiableAt hV₂ a b
  have hsum_d : DifferentiableAt ℝ
      (fun M : SymMat p ↦ sum4V V₄ (fun a b c d ↦ invG M a b * invG M c d)) V₂ := by
    simp only [sum4V_def]
    exact DifferentiableAt.fun_sum fun a _ ↦ DifferentiableAt.fun_sum fun b _ ↦
      DifferentiableAt.fun_sum fun c _ ↦ DifferentiableAt.fun_sum fun d _ ↦
        ((hd a b).mul (hd c d)).const_mul _
  have hfd_sum :
      HasFDerivAt (fun M : SymMat p ↦ sum4V V₄ (fun a b c d ↦ invG M a b * invG M c d))
        (∑ a : Fin p, ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p,
          V₄ a b c d • (invG V₂ a b • fderiv ℝ (fun M : SymMat p ↦ invG M c d) V₂ +
            invG V₂ c d • fderiv ℝ (fun M : SymMat p ↦ invG M a b) V₂)) V₂ := by
    have heq : (fun M : SymMat p ↦ sum4V V₄ (fun a b c d ↦ invG M a b * invG M c d)) =
        fun M ↦ ∑ a : Fin p, ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p,
          V₄ a b c d * (invG M a b * invG M c d) :=
      funext fun M ↦ sum4V_def V₄ (fun a b c d ↦ invG M a b * invG M c d)
    rw [heq]
    refine HasFDerivAt.fun_sum fun a _ ↦ HasFDerivAt.fun_sum fun b _ ↦
      HasFDerivAt.fun_sum fun c _ ↦ HasFDerivAt.fun_sum fun d _ ↦ ?_
    have hmul : HasFDerivAt (fun M : SymMat p ↦ invG M a b * invG M c d)
        (invG V₂ a b • fderiv ℝ (fun M : SymMat p ↦ invG M c d) V₂ +
          invG V₂ c d • fderiv ℝ (fun M : SymMat p ↦ invG M a b) V₂) V₂ :=
      (hd a b).hasFDerivAt.mul (hd c d).hasFDerivAt
    simpa [smul_eq_mul] using hmul.const_mul (V₄ a b c d)
  have hfull : fderiv ℝ
      (fun M : SymMat p ↦ (1 / 8 : ℝ) * sum4V V₄ (fun a b c d ↦ invG M a b * invG M c d)) V₂ =
      (1 / 8 : ℝ) • ∑ a : Fin p, ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p,
        V₄ a b c d • (invG V₂ a b • fderiv ℝ (fun M : SymMat p ↦ invG M c d) V₂ +
          invG V₂ c d • fderiv ℝ (fun M : SymMat p ↦ invG M a b) V₂) :=
    (hfd_sum.const_mul (1 / 8 : ℝ)).fderiv
  rw [hfull]
  simp only [smul_apply, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply,
    add_apply, smul_eq_mul]
  let dG (a b : Fin p) : ℝ := fderiv ℝ (fun M : SymMat p ↦ invG M a b) V₂ ΔV₂
  have hsplit :
      (∑ a : Fin p, ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p,
          V₄ a b c d * (invG V₂ a b * dG c d + invG V₂ c d * dG a b)) =
        sum4V V₄ (fun a b c d ↦ invG V₂ a b * dG c d) +
          sum4V V₄ (fun a b c d ↦ invG V₂ c d * dG a b) := by
    rw [← sum4V_add, sum4V_def]
  have hswap : sum4V V₄ (fun a b c d ↦ invG V₂ a b * dG c d) =
      sum4V V₄ (fun a b c d ↦ invG V₂ c d * dG a b) :=
    (sum4V_congr fun _ _ _ _ ↦ by ring).trans
      (sum4V_swap_pairs hV₄ (fun a b c d ↦ invG V₂ c d * dG a b))
  rw [hsplit, hswap, sum4V_def]
  calc (1 / 8 : ℝ) * (∑ a : Fin p, ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p,
          V₄ a b c d * (invG V₂ c d * dG a b) +
        ∑ a : Fin p, ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p,
          V₄ a b c d * (invG V₂ c d * dG a b))
      = (1 / 4 : ℝ) * ∑ a : Fin p, ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p,
          V₄ a b c d * (invG V₂ c d * dG a b) := by ring
    _ = _ := by
        refine congrArg ((1 / 4 : ℝ) * ·) ?_
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma deriv_invG_along_curve {k : ℕ} (hk : 3 ≤ k) {N : ℝ} (hN : 0 < N)
    {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ} (hV₄ : IsSymm4Tensor V₄)
    {H₂ : SymMat p} {z : ℝ → ParamSpace p} (hz_diff : DifferentiableAt ℝ z 0)
    (hz0_fst : (z 0).1 = 0) (hz0_dom : (0, z 0) ∈ coupledPosDomain k N V₄)
    (hdz0_fst : (deriv z 0).1 = 0)
    (hG₀ : (-(z 0).2 : Matrix (Fin p) (Fin p) ℝ)⁻¹ = (H₂ : Matrix (Fin p) (Fin p) ℝ))
    (hcurve : ∀ᶠ ε in 𝓝 (0 : ℝ),
      (ε, z ε) ∈ coupledPosDomain k N V₄ ∧
      coupledGradMap k N V₄ (ε, z ε) = alphaOfBeta ((0 : FieldSpace p), H₂))
    (a b : Fin p) :
    fderiv ℝ (fun M : SymMat p ↦ invG M a b) (z 0).2 (deriv z 0).2 =
      -(1 / 2 : ℝ) * ∑ c : Fin p, ∑ d : Fin p, ∑ e : Fin p, ∑ f : Fin p,
        (H₂ : Matrix (Fin p) (Fin p) ℝ) a c * (H₂ : Matrix (Fin p) (Fin p) ℝ) b d *
          V₄ c d e f * (H₂ : Matrix (Fin p) (Fin p) ℝ) e f := by
  let ΔV₂ : SymMat p := (deriv z 0).2
  have hdz0 : deriv z 0 = ((0 : FieldSpace p), ΔV₂) := Prod.ext hdz0_fst rfl
  have hz0_eq : z 0 = ((0 : FieldSpace p), (z 0).2) := Prod.ext hz0_fst rfl
  have hz0_snd_mem : ((0 : FieldSpace p), (z 0).2) ∈ posDefNegDomain p := by
    rw [← hz0_eq]
    exact ((mem_coupledPosDomain_iff k N V₄ (0, z 0)).mp hz0_dom).1
  let F₂ : ℝ × ParamSpace p → ℝ :=
    fun u ↦ paramG2 (fun w ↦ phi4CoupledFreeEnergy k N V₄ (u.1, w)) u.2 a b
  have hF2_cd : ContDiffOn ℝ (k - 2 : ℕ) F₂ (coupledPosDomain k N V₄) := by
    obtain ⟨m, hm⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    have hW : ContDiffOn ℝ (m + 2 : ℕ) (phi4CoupledFreeEnergy k N V₄)
        (coupledPosDomain k N V₄) := by
      rw [← hm]
      exact contDiffOn_phi4CoupledFreeEnergy k N V₄
    simpa [F₂, hm] using contDiffOn_slice_paramG2 (isOpen_coupledPosDomain k N V₄) hW a b
  have hF2_diff : DifferentiableAt ℝ F₂ (0, z 0) :=
    (hF2_cd.contDiffAt ((isOpen_coupledPosDomain k N V₄).mem_nhds hz0_dom)).differentiableAt
      (by exact_mod_cast (by omega : k - 2 ≠ 0))
  have hpair_d : HasDerivAt (fun ε : ℝ ↦ (ε, z ε)) ((1 : ℝ), deriv z 0) (0 : ℝ) :=
    (hasDerivAt_id (0 : ℝ)).prodMk hz_diff.hasDerivAt
  have hcomp_d : HasDerivAt (fun ε : ℝ ↦ F₂ (ε, z ε))
      (fderiv ℝ F₂ (0, z 0) ((1 : ℝ), deriv z 0)) (0 : ℝ) := by
    simpa only [Function.comp_def] using hF2_diff.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hpair_d
  have hF2_const : (fun ε : ℝ ↦ F₂ (ε, z ε)) =ᶠ[𝓝 (0 : ℝ)]
      fun _ ↦ (H₂ : Matrix (Fin p) (Fin p) ℝ) a b := by
    filter_upwards [hcurve] with ε hε
    let Wε : ParamSpace p → ℝ := fun w ↦ phi4CoupledFreeEnergy k N V₄ (ε, w)
    have hWε_cd : ContDiffAt ℝ 2 Wε (z ε) :=
      (((contDiffOn_phi4CoupledFreeEnergy k N V₄).of_le
        (by exact_mod_cast (by omega : 2 ≤ k))).contDiffAt
        ((isOpen_coupledPosDomain k N V₄).mem_nhds hε.1)).comp (z ε)
        ((contDiffAt_const (c := ε)).prodMk contDiffAt_id)
    have hsch := hasSchwinger2Rel_phi4CoupledFreeEnergy (by omega : 2 ≤ k) N V₄ ε
    have hgrad_eq : paramGrad Wε (z ε) = alphaOfBeta ((0 : FieldSpace p), H₂) := by
      simpa [Wε, coupledGradMap_def] using hε.2
    have hhat : paramHatGrad Wε (z ε) = ((0 : FieldSpace p), H₂) := by
      rw [← betaOfAlpha_paramGrad hsch hε.1 hWε_cd, hgrad_eq, betaOfAlpha_alphaOfBeta]
    have hsnd := paramHatGrad_snd_apply hWε_cd a b
    rw [hhat] at hsnd
    exact hsnd.symm
  have hzero_deriv : fderiv ℝ F₂ (0, z 0) ((1 : ℝ), deriv z 0) = 0 := by
    rw [← hcomp_d.deriv, hF2_const.deriv_eq, deriv_const]
  have hsplit_dir : ((1 : ℝ), deriv z 0) =
      ((1 : ℝ), (0 : ParamSpace p)) + ((0 : ℝ), ((0 : FieldSpace p), ΔV₂)) := by
    rw [hdz0]; ext <;> simp
  rw [hsplit_dir, map_add] at hzero_deriv
  have hleft : fderiv ℝ F₂ (0, z 0) ((1 : ℝ), (0 : ParamSpace p)) =
      (1 / 2 : ℝ) * ∑ c : Fin p, ∑ d : Fin p, ∑ e : Fin p, ∑ f : Fin p,
        (H₂ : Matrix (Fin p) (Fin p) ℝ) a c * (H₂ : Matrix (Fin p) (Fin p) ℝ) b d *
          V₄ c d e f * (H₂ : Matrix (Fin p) (Fin p) ℝ) e f := by
    have hline : HasDerivAt (fun ε : ℝ ↦ (ε, z 0)) ((1 : ℝ), (0 : ParamSpace p)) (0 : ℝ) :=
      (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (z 0))
    have hd : deriv (fun ε : ℝ ↦ F₂ (ε, z 0)) (0 : ℝ) =
        fderiv ℝ F₂ (0, z 0) ((1 : ℝ), (0 : ParamSpace p)) := by
      simpa only [Function.comp_def] using
        (hF2_diff.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hline).deriv
    rw [← hd, show (fun ε : ℝ ↦ F₂ (ε, z 0)) =
        fun ε ↦ paramG2 (fun w ↦ phi4CoupledFreeEnergy k N V₄ (ε, w)) (0, (z 0).2) a b by
      ext ε; simp only [F₂]; rw [← hz0_eq]]
    simpa [hG₀] using deriv_coupling_paramG2_zero_v1_zero hk hN hV₄ hz0_snd_mem a b
  let ι : SymMat p → ℝ × ParamSpace p := fun M ↦ ((0 : ℝ), ((0 : FieldSpace p), M))
  let Lι : SymMat p →L[ℝ] (ℝ × ParamSpace p) :=
    (0 : SymMat p →L[ℝ] ℝ).prod
      ((0 : SymMat p →L[ℝ] FieldSpace p).prod (ContinuousLinearMap.id ℝ (SymMat p)))
  have hι_fd : HasFDerivAt ι Lι (z 0).2 :=
    (hasFDerivAt_const (0 : ℝ) (z 0).2).prodMk
      ((hasFDerivAt_const (0 : FieldSpace p) (z 0).2).prodMk (hasFDerivAt_id (z 0).2))
  have hι_z0 : ι (z 0).2 = (0, z 0) := by simp [ι, ← hz0_eq]
  have hLι_dir : Lι ΔV₂ = ((0 : ℝ), ((0 : FieldSpace p), ΔV₂)) := by ext <;> simp [Lι]
  have hcomp_ι : HasFDerivAt (F₂ ∘ ι) ((fderiv ℝ F₂ (0, z 0)).comp Lι) (z 0).2 := by
    have hF' : HasFDerivAt F₂ (fderiv ℝ F₂ (0, z 0)) (ι (z 0).2) := by
      rw [hι_z0]; exact hF2_diff.hasFDerivAt
    exact hF'.comp (z 0).2 hι_fd
  have hev_invG : (F₂ ∘ ι) =ᶠ[𝓝 (z 0).2] fun M : SymMat p ↦ invG M a b := by
    have hop : IsOpen {M : SymMat p | ((0 : FieldSpace p), M) ∈ posDefNegDomain p} :=
      (isOpen_posDefNegDomain p).preimage (continuous_const.prodMk continuous_id)
    filter_upwards [hop.mem_nhds hz0_snd_mem] with M hM
    simp only [Function.comp_apply, F₂, ι]
    rw [show (fun w : ParamSpace p ↦ phi4CoupledFreeEnergy k N V₄ (0, w)) = phi4FreeEnergy N 0 from
      funext fun w ↦ phi4CoupledFreeEnergy_zero_coupling k N V₄ w,
      paramG2_def, partial1_partial1_phi4FreeEnergy_gaussian hN hM a b, invG_def]
  have hright : fderiv ℝ F₂ (0, z 0) ((0 : ℝ), ((0 : FieldSpace p), ΔV₂)) =
      fderiv ℝ (fun M : SymMat p ↦ invG M a b) (z 0).2 ΔV₂ := by
    rw [← hLι_dir, ← ContinuousLinearMap.comp_apply, ← hcomp_ι.fderiv, hev_invG.fderiv_eq]
  dsimp only [ΔV₂] at hright
  rw [hleft, hright, add_comm] at hzero_deriv
  exact (eq_neg_iff_add_eq_zero.mpr hzero_deriv).trans (neg_mul _ _).symm

/-- Neighborhood second `ε`-derivative of `Lambda2IntCoupled` at `(0, H₂)` (`3 ≤ k`), showing
exact cancellation of the triple-bubble diagram to leave only the `(1/48)` watermelon diagram. -/
theorem half_deriv2_coupling_Lambda2IntCoupled_zero_v1_zero_nhd {k : ℕ} (hk : 3 ≤ k) {N : ℝ}
    (hN : 0 < N) {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ} (hV₄ : IsSymm4Tensor V₄)
    {G₂ : SymMat p} (hG₂ : (G₂ : Matrix (Fin p) (Fin p) ℝ).PosDef) :
    ∀ᶠ H₂ in 𝓝 G₂,
      (1 / 2 : ℝ) * deriv (fun s : ℝ ↦
        deriv (fun ε : ℝ ↦ Lambda2IntCoupled k N V₄ (0, G₂) (ε, (0, H₂))) s) 0 =
        (1 / 48 : ℝ) * ∑ a : Fin p, ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p,
          ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
            V₄ a b c d * (H₂ : Matrix (Fin p) (Fin p) ℝ) a e *
              (H₂ : Matrix (Fin p) (Fin p) ℝ) b f * (H₂ : Matrix (Fin p) (Fin p) ℝ) c g *
              (H₂ : Matrix (Fin p) (Fin p) ℝ) d h * V₄ e f g h := by
  obtain ⟨V', hV'_open, hV'_mem, hV'_dom, hV'_sol, hV'_pd, hinv_cd, _, hderiv, hzero⟩ :=
    exists_open_nhd_Lambda2IntCoupled (by omega : 2 ≤ k) hN V₄
      (show (((0 : FieldSpace p), G₂).2 : Matrix (Fin p) (Fin p) ℝ).PosDef from hG₂)
  obtain ⟨_, _, _, _, W', hW'_open, hW'_mem, _, _, _, _, _, _, _, _, hW'_v1⟩ :=
    exists_ball_and_nhd_Lambda2IntCoupled_eq (by omega : 2 ≤ k) hN V₄ hG₂
  have hevH : ∀ᶠ H₂ : SymMat p in 𝓝 G₂, ((0 : ℝ), ((0 : FieldSpace p), H₂)) ∈ V' ∩ W' :=
    (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousAt.eventually
      ((hV'_open.inter hW'_open).mem_nhds ⟨hV'_mem, hW'_mem⟩)
  filter_upwards [hevH] with H₂ hH₂
  let y : ParamSpace p := ((0 : FieldSpace p), H₂)
  let z : ℝ → ParamSpace p := fun ε ↦ coupledInvHatGrad k N V₄ (0, G₂) (ε, y)
  have hH₂_pd : (H₂ : Matrix (Fin p) (Fin p) ℝ).PosDef := hV'_pd (0, y) hH₂.1
  have hε_nhd : ∀ᶠ ε in 𝓝 (0 : ℝ), (ε, y) ∈ V' ∩ W' :=
    (continuous_id.prodMk continuous_const).continuousAt.eventually
      ((hV'_open.inter hW'_open).mem_nhds hH₂)
  have hz0_eq : z 0 = invHatGrad (phi4FreeEnergy N 0) (posDefNegDomain p) y := (hzero hH₂.1).1
  have hz0_dom : (0, z 0) ∈ coupledPosDomain k N V₄ := hV'_dom (0, y) hH₂.1
  have hz0_posDef : z 0 ∈ posDefNegDomain p :=
    ((mem_coupledPosDomain_iff k N V₄ (0, z 0)).mp hz0_dom).1
  have hz0_inv_eq : z 0 =
      (WithLp.toLp 2 ((H₂ : Matrix (Fin p) (Fin p) ℝ)⁻¹ *ᵥ (0 : FieldSpace p).ofLp),
        -TauCeti.symmetricInv H₂) := by
    rw [hz0_eq]
    exact (paramHatGrad_gaussian_surj hN (0 : FieldSpace p) H₂ hH₂_pd).2
  have hz0_fst : (z 0).1 = 0 := by rw [hz0_inv_eq]; simp
  have hz0_pair : z 0 = ((0 : FieldSpace p), (z 0).2) := Prod.ext hz0_fst rfl
  have hz0_snd_mem : ((0 : FieldSpace p), (z 0).2) ∈ posDefNegDomain p := hz0_pair ▸ hz0_posDef
  have hG₀ : (-(z 0).2 : Matrix (Fin p) (Fin p) ℝ)⁻¹ = (H₂ : Matrix (Fin p) (Fin p) ℝ) := by
    simp [hz0_inv_eq, TauCeti.coe_symmetricInv, matrix_posDef_inv_inv hH₂_pd]
  have hz_cd : ContDiffAt ℝ ((k - 1 : ℕ) : ℕ∞ω) z 0 :=
    (hinv_cd.contDiffAt (hV'_open.mem_nhds hH₂.1)).comp 0
      ((contDiff_id.prodMk contDiff_const).contDiffAt)
  have hz_diff : DifferentiableAt ℝ z 0 :=
    hz_cd.differentiableAt (by exact_mod_cast (by omega : k - 1 ≠ 0))
  have hz_fst_zero : (fun ε : ℝ ↦ (z ε).1) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ (0 : FieldSpace p) :=
    hε_nhd.mono fun ε hε ↦ hW'_v1 (ε, y) hε.2 rfl
  have hdz0_fst : (deriv z 0).1 = 0 := by
    have hf : HasDerivAt (fun ε : ℝ ↦ (z ε).1) (deriv z 0).1 (0 : ℝ) :=
      (ContinuousLinearMap.fst ℝ (FieldSpace p) (SymMat p)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        hz_diff.hasDerivAt
    exact (hf.congr_of_eventuallyEq hz_fst_zero.symm).unique (hasDerivAt_const 0 _)
  let ΔV₂ : SymMat p := (deriv z 0).2
  have hdz0 : deriv z 0 = ((0 : FieldSpace p), ΔV₂) := Prod.ext hdz0_fst rfl
  let g : ℝ × ParamSpace p → ℝ :=
    fun u ↦ fderiv ℝ (phi4CoupledFreeEnergy k N V₄) u ((1 : ℝ), (0 : ParamSpace p))
  have hg_cd : ContDiffOn ℝ ((k - 1 : ℕ) : ℕ∞ω) g (coupledPosDomain k N V₄) := by
    obtain ⟨m, hm⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have hW : ContDiffOn ℝ (m + 1 : ℕ) (phi4CoupledFreeEnergy k N V₄)
        (coupledPosDomain k N V₄) := by
      rw [← hm]; exact contDiffOn_phi4CoupledFreeEnergy k N V₄
    simpa [g, hm] using contDiffOn_fderiv_dir (isOpen_coupledPosDomain k N V₄) hW
      ((1 : ℝ), (0 : ParamSpace p))
  have hg_diff : DifferentiableAt ℝ g (0, z 0) :=
    (hg_cd.contDiffAt ((isOpen_coupledPosDomain k N V₄).mem_nhds hz0_dom)).differentiableAt
      (by exact_mod_cast (by omega : k - 1 ≠ 0))
  have hev_deriv :
      (fun ε : ℝ ↦ deriv (fun t : ℝ ↦ Lambda2IntCoupled k N V₄ (0, G₂) (t, y)) ε) =ᶠ[𝓝 0]
        fun ε ↦ g (ε, z ε) :=
    hε_nhd.mono fun ε hε ↦ hderiv (ε, y) hε.1
  have hpair_d : HasDerivAt (fun ε : ℝ ↦ (ε, z ε)) ((1 : ℝ), deriv z 0) (0 : ℝ) :=
    (hasDerivAt_id (0 : ℝ)).prodMk hz_diff.hasDerivAt
  have hcomp_d : deriv (fun ε : ℝ ↦ g (ε, z ε)) (0 : ℝ) =
      fderiv ℝ g (0, z 0) ((1 : ℝ), deriv z 0) := by
    simpa only [Function.comp_def] using
      (hg_diff.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hpair_d).deriv
  have hd2_eq : deriv (fun s : ℝ ↦
      deriv (fun ε : ℝ ↦ Lambda2IntCoupled k N V₄ (0, G₂) (ε, (0, H₂))) s) 0 =
      fderiv ℝ g (0, z 0) ((1 : ℝ), (0 : ParamSpace p)) +
        fderiv ℝ g (0, z 0) ((0 : ℝ), ((0 : FieldSpace p), ΔV₂)) := by
    rw [hev_deriv.deriv_eq, hcomp_d,
      show ((1 : ℝ), deriv z 0) =
        ((1 : ℝ), (0 : ParamSpace p)) + ((0 : ℝ), ((0 : FieldSpace p), ΔV₂)) by
        rw [hdz0]; ext <;> simp,
      map_add]
  have hg_dir1 : fderiv ℝ g (0, z 0) ((1 : ℝ), (0 : ParamSpace p)) =
      2 * ((1 / 16 : ℝ) * ∑ a : Fin p, ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p,
          ∑ e : Fin p, ∑ f : Fin p, ∑ g' : Fin p, ∑ h : Fin p,
            V₄ a b e f * (H₂ : Matrix (Fin p) (Fin p) ℝ) e f *
              (H₂ : Matrix (Fin p) (Fin p) ℝ) a c * (H₂ : Matrix (Fin p) (Fin p) ℝ) b d *
              V₄ c d g' h * (H₂ : Matrix (Fin p) (Fin p) ℝ) g' h +
        (1 / 48 : ℝ) * ∑ a : Fin p, ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p,
          ∑ e : Fin p, ∑ f : Fin p, ∑ g' : Fin p, ∑ h : Fin p,
            V₄ a b c d * (H₂ : Matrix (Fin p) (Fin p) ℝ) a e *
              (H₂ : Matrix (Fin p) (Fin p) ℝ) b f * (H₂ : Matrix (Fin p) (Fin p) ℝ) c g' *
              (H₂ : Matrix (Fin p) (Fin p) ℝ) d h * V₄ e f g' h) := by
    have hline : HasDerivAt (fun ε : ℝ ↦ (ε, z 0)) ((1 : ℝ), (0 : ParamSpace p)) (0 : ℝ) :=
      (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (z 0))
    have hd_line : deriv (fun ε : ℝ ↦ g (ε, z 0)) (0 : ℝ) =
        fderiv ℝ g (0, z 0) ((1 : ℝ), (0 : ParamSpace p)) := by
      simpa only [Function.comp_def] using
        (hg_diff.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hline).deriv
    have hev_g : (fun ε : ℝ ↦ g (ε, z 0)) =ᶠ[𝓝 (0 : ℝ)]
        fun ε ↦ deriv (fun t : ℝ ↦ phi4CoupledFreeEnergy k N V₄ (t, z 0)) ε := by
      have hop : IsOpen {ε : ℝ | (ε, z 0) ∈ coupledPosDomain k N V₄} :=
        (isOpen_coupledPosDomain k N V₄).preimage (continuous_id.prodMk continuous_const)
      filter_upwards [hop.mem_nhds hz0_dom] with ε hε
      have hWd : DifferentiableAt ℝ (phi4CoupledFreeEnergy k N V₄) (ε, z 0) :=
        ((contDiffOn_phi4CoupledFreeEnergy k N V₄).contDiffAt
          ((isOpen_coupledPosDomain k N V₄).mem_nhds hε)).differentiableAt
          (by exact_mod_cast (by omega : k ≠ 0))
      exact (deriv_slice_eq_fderiv hWd).symm
    rw [← hd_line, hev_g.deriv_eq]
    have h2 := deriv2_coupling_phi4CoupledFreeEnergy_zero_v1_zero (by omega : 2 ≤ k) hN hV₄
      hz0_snd_mem
    dsimp only at h2
    have h2' := congrArg (2 * ·) h2
    rwa [← hz0_pair, hG₀, ← mul_assoc,
      show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_mul] at h2'
  let ι : SymMat p → ℝ × ParamSpace p := fun M ↦ ((0 : ℝ), ((0 : FieldSpace p), M))
  let Lι : SymMat p →L[ℝ] (ℝ × ParamSpace p) :=
    (0 : SymMat p →L[ℝ] ℝ).prod
      ((0 : SymMat p →L[ℝ] FieldSpace p).prod (ContinuousLinearMap.id ℝ (SymMat p)))
  have hι_fd : HasFDerivAt ι Lι (z 0).2 :=
    (hasFDerivAt_const (0 : ℝ) (z 0).2).prodMk
      ((hasFDerivAt_const (0 : FieldSpace p) (z 0).2).prodMk (hasFDerivAt_id (z 0).2))
  have hι_z0 : ι (z 0).2 = (0, z 0) := by simp [ι, ← hz0_pair]
  have hLι_dir : Lι ΔV₂ = ((0 : ℝ), ((0 : FieldSpace p), ΔV₂)) := by ext <;> simp [Lι]
  have hcomp_ι : HasFDerivAt (g ∘ ι) ((fderiv ℝ g (0, z 0)).comp Lι) (z 0).2 := by
    have hg' : HasFDerivAt g (fderiv ℝ g (0, z 0)) (ι (z 0).2) := by
      rw [hι_z0]; exact hg_diff.hasFDerivAt
    exact hg'.comp (z 0).2 hι_fd
  have hev_g_ι : (g ∘ ι) =ᶠ[𝓝 (z 0).2]
      fun M : SymMat p ↦ (1 / 8 : ℝ) * sum4V V₄ (fun a b c d ↦ invG M a b * invG M c d) := by
    have hop : IsOpen {M : SymMat p | ((0 : FieldSpace p), M) ∈ posDefNegDomain p} :=
      (isOpen_posDefNegDomain p).preimage (continuous_const.prodMk continuous_id)
    filter_upwards [hop.mem_nhds hz0_snd_mem] with M hM
    simp only [Function.comp_apply, g, ι]
    have hWd :
        DifferentiableAt ℝ (phi4CoupledFreeEnergy k N V₄) ((0 : ℝ), ((0 : FieldSpace p), M)) :=
      ((contDiffOn_phi4CoupledFreeEnergy k N V₄).contDiffAt
        ((isOpen_coupledPosDomain k N V₄).mem_nhds
          (coupledPosDomain_slice_mem hN V₄ hM))).differentiableAt
        (by exact_mod_cast (by omega : k ≠ 0))
    rw [← deriv_slice_eq_fderiv hWd,
      deriv_coupling_phi4CoupledFreeEnergy_zero (by omega : 1 ≤ k) hN V₄ hM,
      phi4Expect_quartic_zero hM hV₄]
  have hg_dir2 : fderiv ℝ g (0, z 0) ((0 : ℝ), ((0 : FieldSpace p), ΔV₂)) =
      -(1 / 8 : ℝ) * ∑ a : Fin p, ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p,
        ∑ e : Fin p, ∑ f : Fin p, ∑ g' : Fin p, ∑ h : Fin p,
          V₄ a b e f * (H₂ : Matrix (Fin p) (Fin p) ℝ) e f *
            (H₂ : Matrix (Fin p) (Fin p) ℝ) a c * (H₂ : Matrix (Fin p) (Fin p) ℝ) b d *
            V₄ c d g' h * (H₂ : Matrix (Fin p) (Fin p) ℝ) g' h := by
    rw [← hLι_dir, ← ContinuousLinearMap.comp_apply, ← hcomp_ι.fderiv, hev_g_ι.fderiv_eq,
      fderiv_quartic_invG_apply hV₄ hz0_snd_mem ΔV₂]
    have hcurve : ∀ᶠ ε in 𝓝 (0 : ℝ),
        (ε, z ε) ∈ coupledPosDomain k N V₄ ∧
        coupledGradMap k N V₄ (ε, z ε) = alphaOfBeta ((0 : FieldSpace p), H₂) :=
      hε_nhd.mono fun ε hε ↦ ⟨hV'_dom (ε, y) hε.1, hV'_sol (ε, y) hε.1⟩
    have hd_inv (a b : Fin p) : fderiv ℝ (fun M : SymMat p ↦ invG M a b) (z 0).2 ΔV₂ =
        -(1 / 2 : ℝ) * ∑ e : Fin p, ∑ f : Fin p, ∑ g' : Fin p, ∑ h : Fin p,
          (H₂ : Matrix (Fin p) (Fin p) ℝ) a e * (H₂ : Matrix (Fin p) (Fin p) ℝ) b f *
            V₄ e f g' h * (H₂ : Matrix (Fin p) (Fin p) ℝ) g' h :=
      deriv_invG_along_curve hk hN hV₄ hz_diff hz0_fst hz0_dom hdz0_fst hG₀ hcurve a b
    have hinv_H : invG (z 0).2 = (H₂ : Matrix (Fin p) (Fin p) ℝ) := by rw [invG_def, hG₀]
    simp_rw [hd_inv, hinv_H]
    let S (a b : Fin p) : ℝ :=
      ∑ e : Fin p, ∑ f : Fin p, ∑ g' : Fin p, ∑ h : Fin p,
        (H₂ : Matrix (Fin p) (Fin p) ℝ) a e * (H₂ : Matrix (Fin p) (Fin p) ℝ) b f *
          V₄ e f g' h * (H₂ : Matrix (Fin p) (Fin p) ℝ) g' h
    calc (1 / 4 : ℝ) * ∑ a : Fin p, ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p,
          V₄ a b c d * (-(1 / 2 : ℝ) * S a b) * (H₂ : Matrix (Fin p) (Fin p) ℝ) c d
        = (1 / 4 : ℝ) * ∑ a : Fin p, ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p,
            (-(1 / 2 : ℝ)) * (V₄ a b c d * (H₂ : Matrix (Fin p) (Fin p) ℝ) c d * S a b) := by
          refine congrArg ((1 / 4 : ℝ) * ·) ?_
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = -(1 / 8 : ℝ) * ∑ a : Fin p, ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p,
            V₄ a b c d * (H₂ : Matrix (Fin p) (Fin p) ℝ) c d * S a b := by
          simp_rw [← Finset.mul_sum]; ring
      _ = -(1 / 8 : ℝ) * ∑ a : Fin p, ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p,
            ∑ e : Fin p, ∑ f : Fin p, ∑ g' : Fin p, ∑ h : Fin p,
              V₄ a b c d * (H₂ : Matrix (Fin p) (Fin p) ℝ) c d *
                (H₂ : Matrix (Fin p) (Fin p) ℝ) a e * (H₂ : Matrix (Fin p) (Fin p) ℝ) b f *
                V₄ e f g' h * (H₂ : Matrix (Fin p) (Fin p) ℝ) g' h := by
          refine congrArg (-(1 / 8 : ℝ) * ·) ?_
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
            Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
          dsimp only [S]
          simp_rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = _ := by
          refine congrArg (-(1 / 8 : ℝ) * ·) ?_
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
          rw [sum_swap_middle4 (fun c d e f ↦
            ∑ g' : Fin p, ∑ h : Fin p,
              V₄ a b c d * (H₂ : Matrix (Fin p) (Fin p) ℝ) c d *
                (H₂ : Matrix (Fin p) (Fin p) ℝ) a e * (H₂ : Matrix (Fin p) (Fin p) ℝ) b f *
                V₄ e f g' h * (H₂ : Matrix (Fin p) (Fin p) ℝ) g' h)]
  set T : ℝ := ∑ a : Fin p, ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p,
    ∑ e : Fin p, ∑ f : Fin p, ∑ g' : Fin p, ∑ h : Fin p,
      V₄ a b e f * (H₂ : Matrix (Fin p) (Fin p) ℝ) e f *
        (H₂ : Matrix (Fin p) (Fin p) ℝ) a c * (H₂ : Matrix (Fin p) (Fin p) ℝ) b d *
        V₄ c d g' h * (H₂ : Matrix (Fin p) (Fin p) ℝ) g' h
  set W : ℝ := ∑ a : Fin p, ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p,
    ∑ e : Fin p, ∑ f : Fin p, ∑ g' : Fin p, ∑ h : Fin p,
      V₄ a b c d * (H₂ : Matrix (Fin p) (Fin p) ℝ) a e *
        (H₂ : Matrix (Fin p) (Fin p) ℝ) b f * (H₂ : Matrix (Fin p) (Fin p) ℝ) c g' *
        (H₂ : Matrix (Fin p) (Fin p) ℝ) d h * V₄ e f g' h
  rw [hd2_eq, hg_dir1, hg_dir2]
  change (1 / 2 : ℝ) * (2 * ((1 / 16 : ℝ) * T + (1 / 48 : ℝ) * W) + -(1 / 8 : ℝ) * T) =
    (1 / 48 : ℝ) * W
  ring

/-- Pointwise centered (`G₁ = 0`) second `ε`-derivative `(1/2) d²/dε² |_{ε=0} Λ₂^{int}`
(`3 ≤ k`), leaving solely the `(1/48)` watermelon diagram. -/
theorem half_deriv2_coupling_Lambda2IntCoupled_zero_v1_zero {k : ℕ} (hk : 3 ≤ k) {N : ℝ}
    (hN : 0 < N) {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ} (hV₄ : IsSymm4Tensor V₄)
    {G₂ : SymMat p} (hG₂ : (G₂ : Matrix (Fin p) (Fin p) ℝ).PosDef) :
    (1 / 2 : ℝ) * deriv (fun s : ℝ ↦
        deriv (fun ε : ℝ ↦ Lambda2IntCoupled k N V₄ (0, G₂) (ε, (0, G₂))) s) 0 =
      (1 / 48 : ℝ) * ∑ a : Fin p, ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p,
        ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
          V₄ a b c d * (G₂ : Matrix (Fin p) (Fin p) ℝ) a e *
            (G₂ : Matrix (Fin p) (Fin p) ℝ) b f * (G₂ : Matrix (Fin p) (Fin p) ℝ) c g *
            (G₂ : Matrix (Fin p) (Fin p) ℝ) d h * V₄ e f g h :=
  (half_deriv2_coupling_Lambda2IntCoupled_zero_v1_zero_nhd hk hN hV₄ hG₂).self_of_nhds

/-- Exact centered (`G₁ = 0`) second `ε`-derivative `d²/dε² |_{ε=0} Λ₂^{int}` (`3 ≤ k`),
without the `1/2` Taylor factor (`1/24` watermelon diagram). -/
theorem deriv2_coupling_Lambda2IntCoupled_zero_v1_zero {k : ℕ} (hk : 3 ≤ k) {N : ℝ} (hN : 0 < N)
    {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ} (hV₄ : IsSymm4Tensor V₄)
    {G₂ : SymMat p} (hG₂ : (G₂ : Matrix (Fin p) (Fin p) ℝ).PosDef) :
    deriv (fun s : ℝ ↦
        deriv (fun ε : ℝ ↦ Lambda2IntCoupled k N V₄ (0, G₂) (ε, (0, G₂))) s) 0 =
      (1 / 24 : ℝ) * ∑ a : Fin p, ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p,
        ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
          V₄ a b c d * (G₂ : Matrix (Fin p) (Fin p) ℝ) a e *
            (G₂ : Matrix (Fin p) (Fin p) ℝ) b f * (G₂ : Matrix (Fin p) (Fin p) ℝ) c g *
            (G₂ : Matrix (Fin p) (Fin p) ℝ) d h * V₄ e f g h := by
  have h := congrArg (2 * ·) (half_deriv2_coupling_Lambda2IntCoupled_zero_v1_zero hk hN hV₄ hG₂)
  rwa [← mul_assoc, ← mul_assoc, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_mul,
    show (2 : ℝ) * (1 / 48 : ℝ) = 1 / 24 by norm_num] at h

end SecondOrderCoupledLegendre

end Papers.arxiv_2305_16050
