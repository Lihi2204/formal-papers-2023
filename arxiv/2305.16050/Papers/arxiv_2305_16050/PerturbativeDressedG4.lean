module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian J. Eckhardt, Patrick Kappl, Anna
   Kauch, Karsten Held, "A functional-analysis derivation of the parquet equation",
   arXiv:2305.16050 (v1), https://arxiv.org/abs/2305.16050, DOI:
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
public import Papers.arxiv_2305_16050.CoupledSmoothness
public import Papers.arxiv_2305_16050.PerturbativeW
public import Papers.arxiv_2305_16050.PerturbativeGreens
public import Papers.arxiv_2305_16050.PerturbativeGreensSecondOrder

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Dressed Second-Order Connected 4-Point Function (`G₄` up to `O(V₄²)`)

Formalizes the dressed-leg second-order expansion of `G₄` in Appendix C (`Fig. 10`, `Fig. 11`,
`Fig. 12` / `fig:g4-second-order`) for the `C^k`-regularized interacting $\Phi^4$ model.
Replacing the four bare propagators `G₀` in the first-order diagram `ε V₄ G₀^4` with full
dressed propagators `G₂(ε)` exactly cancels the four external-leg 1-loop tadpole insertions in
`half_deriv2_coupling_paramG4_zero`, leaving `(1 / 2) * (s + t + u)` at second order in `V₄`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2305_16050.dressedFirstOrderG4`: first-order quartic vertex dressed by four
  full propagators `G₂(ε)`.
* `Papers.arxiv_2305_16050.deriv_coupling_dressedFirstOrderG4_zero`: matches
  `deriv_coupling_paramG4_zero` at first order in `ε`.
* `Papers.arxiv_2305_16050.half_deriv2_coupling_dressedFirstOrderG4_zero`: equals half the sum
  of the four external-leg 1-loop tadpoles.
* `Papers.arxiv_2305_16050.half_deriv2_coupling_paramG4_dressed_eq`,
  `Papers.arxiv_2305_16050.deriv2_coupling_paramG4_dressed_eq`: subtracting `dressedFirstOrderG4`
  leaves `(1 / 2) * (s + t + u)` (resp. `s + t + u`), verifying `Fig. 12`.

## Source correspondence

Formalizes `Fig. 12` (`fig:g4-second-order`) and the surrounding discussion in Appendix C
(`sec:appendix_concreteExample`, `Paper.tex:922-953`) of `Paper.tex`
(`arXiv:2305.16050v1`).
-/

public section

noncomputable section

open Filter Matrix Metric Set Topology
open scoped ContDiff

namespace Papers.arxiv_2305_16050

section DressedG4

variable {p : ℕ}

/-- First-order bare quartic vertex dressed with four full connected two-point Green's functions
`G₂(ε)` at `(ε, (0, V₂))`. -/
def dressedFirstOrderG4 (k : ℕ) (N : ℝ) (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ)
    (V₂ : SymMat p) (ε : ℝ) (a b c d : Fin p) : ℝ :=
  let G₂ := fun x y ↦ paramG2 (fun w ↦ phi4CoupledFreeEnergy k N V₄ (ε, w)) (0, V₂) x y
  ε * ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
    V₄ e f g h * G₂ a e * G₂ b f * G₂ c g * G₂ d h

theorem dressedFirstOrderG4_def (k : ℕ) (N : ℝ) (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ)
    (V₂ : SymMat p) (ε : ℝ) (a b c d : Fin p) :
    dressedFirstOrderG4 k N V₄ V₂ ε a b c d =
      let G₂ := fun x y ↦ paramG2 (fun w ↦ phi4CoupledFreeEnergy k N V₄ (ε, w)) (0, V₂) x y
      ε * ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
        V₄ e f g h * G₂ a e * G₂ b f * G₂ c g * G₂ d h := by
  rfl

private lemma deriv2_mul_id_of_contDiff {f : ℝ → ℝ} (hf : ContDiffAt ℝ 2 f 0) :
    deriv (fun s : ℝ ↦ deriv (fun ε : ℝ ↦ ε * f ε) s) 0 = 2 * deriv f 0 := by
  have hcd1 : ContDiffAt ℝ 1 f 0 := hf.of_le (by norm_num)
  have hev_diff : ∀ᶠ s in 𝓝 (0 : ℝ), DifferentiableAt ℝ f s :=
    (hcd1.eventually (by simp)).mono fun _ hs ↦ hs.differentiableAt one_ne_zero
  have hev_deriv : (fun s : ℝ ↦ deriv (fun ε : ℝ ↦ ε * f ε) s) =ᶠ[𝓝 0]
      fun s ↦ f s + s * deriv f s := by
    filter_upwards [hev_diff] with s hs
    have hmul : HasDerivAt (fun ε : ℝ ↦ ε * f ε) (1 * f s + s * deriv f s) s :=
      (hasDerivAt_id s).mul hs.hasDerivAt
    rw [hmul.deriv, one_mul]
  have hf_diff0 : DifferentiableAt ℝ f 0 := hf.differentiableAt (by norm_num)
  have hdf_diff0 : DifferentiableAt ℝ (deriv f) 0 := by
    have h1 : ContDiffAt ℝ 1 (deriv f) 0 := by
      have hfd := (hf.fderiv_right (m := 1) (by norm_num)).clm_apply
        (contDiffAt_const (c := (1 : ℝ)))
      refine hfd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)
      rfl
    exact h1.differentiableAt one_ne_zero
  have hsum : HasDerivAt (fun s ↦ f s + s * deriv f s)
      (deriv f 0 + (1 * deriv f 0 + 0 * deriv (deriv f) 0)) 0 :=
    hf_diff0.hasDerivAt.add ((hasDerivAt_id 0).mul hdf_diff0.hasDerivAt)
  rw [hev_deriv.deriv_eq, hsum.deriv]
  ring

private lemma contDiffAt_slice_paramG2 {k : ℕ} (hk : 4 ≤ k) {N : ℝ} (hN : 0 < N)
    (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ) {V₂ : SymMat p}
    (hV₂ : ((0 : FieldSpace p), V₂) ∈ posDefNegDomain p) (x y : Fin p) :
    ContDiffAt ℝ 2 (fun ε : ℝ ↦
      paramG2 (fun w ↦ phi4CoupledFreeEnergy k N V₄ (ε, w)) (0, V₂) x y) 0 := by
  have hF : ContDiffOn ℝ ((2 + 2 : ℕ) : ℕ∞ω) (phi4CoupledFreeEnergy k N V₄)
      (coupledPosDomain k N V₄) :=
    (contDiffOn_phi4CoupledFreeEnergy k N V₄).of_le (by exact_mod_cast hk)
  have hG2 := contDiffOn_slice_paramG2 (isOpen_coupledPosDomain k N V₄) hF x y
  have hmem : ((0 : ℝ), ((0 : FieldSpace p), V₂)) ∈ coupledPosDomain k N V₄ :=
    coupledPosDomain_slice_mem hN V₄ hV₂
  have hcd := hG2.contDiffAt ((isOpen_coupledPosDomain k N V₄).mem_nhds hmem)
  exact hcd.comp 0 (contDiff_id.prodMk contDiff_const).contDiffAt

private lemma paramG2_coupled_zero {k : ℕ} {N : ℝ} (hN : 0 < N)
    (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ) {V₂ : SymMat p}
    (hV₂ : ((0 : FieldSpace p), V₂) ∈ posDefNegDomain p) (x y : Fin p) :
    paramG2 (fun w ↦ phi4CoupledFreeEnergy k N V₄ (0, w)) (0, V₂) x y =
      (-(V₂ : Matrix (Fin p) (Fin p) ℝ))⁻¹ x y := by
  have hev : (fun w : ParamSpace p ↦ phi4CoupledFreeEnergy k N V₄ (0, w)) =
      phi4FreeEnergy N 0 := funext (phi4CoupledFreeEnergy_zero_coupling k N V₄)
  rw [hev, paramG2_def, partial1_partial1_phi4FreeEnergy_gaussian hN hV₂ x y]

private lemma sum4_g2_deriv_leg (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ)
    (G₀ : Matrix (Fin p) (Fin p) ℝ) (d2 : Fin p → Fin p → ℝ)
    (hd2 : ∀ x y, d2 x y = (1 / 2 : ℝ) * ∑ j : Fin p, ∑ k' : Fin p, ∑ l : Fin p, ∑ m : Fin p,
      G₀ x j * G₀ y k' * V₄ j k' l m * G₀ l m)
    (x₁ x₂ x₃ x₄ : Fin p) :
    (∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
        V₄ e f g h * G₀ x₁ e * G₀ x₂ f * G₀ x₃ g * d2 x₄ h) =
      (1 / 2 : ℝ) * ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
        ∑ j : Fin p, ∑ k' : Fin p, ∑ l : Fin p, ∑ m : Fin p,
          V₄ e f g h * V₄ j k' l m * G₀ h k' * G₀ l m * G₀ x₁ e * G₀ x₂ f * G₀ x₃ g * G₀ x₄ j := by
  simp_rw [hd2, mul_assoc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun f _ ↦
    Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun h _ ↦
    Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k' _ ↦
    Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun m _ ↦ by ring

private lemma deriv_dressedFactor_zero {k : ℕ} (hk : 4 ≤ k) {N : ℝ} (hN : 0 < N)
    {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ} (hV₄ : IsSymm4Tensor V₄)
    {V₂ : SymMat p} (hV₂ : ((0 : FieldSpace p), V₂) ∈ posDefNegDomain p)
    (a b c d : Fin p) :
    let G₀ := (-(V₂ : Matrix (Fin p) (Fin p) ℝ))⁻¹
    deriv (fun ε : ℝ ↦ ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
        V₄ e f g h *
          paramG2 (fun w ↦ phi4CoupledFreeEnergy k N V₄ (ε, w)) (0, V₂) a e *
          paramG2 (fun w ↦ phi4CoupledFreeEnergy k N V₄ (ε, w)) (0, V₂) b f *
          paramG2 (fun w ↦ phi4CoupledFreeEnergy k N V₄ (ε, w)) (0, V₂) c g *
          paramG2 (fun w ↦ phi4CoupledFreeEnergy k N V₄ (ε, w)) (0, V₂) d h) 0 =
      (1 / 2 : ℝ) * (∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
            ∑ j : Fin p, ∑ k' : Fin p, ∑ l : Fin p, ∑ m : Fin p,
              V₄ e f g h * V₄ j k' l m * G₀ h k' * G₀ l m * G₀ a e * G₀ b f * G₀ c g * G₀ d j +
          ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
            ∑ j : Fin p, ∑ k' : Fin p, ∑ l : Fin p, ∑ m : Fin p,
              V₄ e f g h * V₄ j k' l m * G₀ h k' * G₀ l m * G₀ a e * G₀ b f * G₀ d g * G₀ c j +
          ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
            ∑ j : Fin p, ∑ k' : Fin p, ∑ l : Fin p, ∑ m : Fin p,
              V₄ e f g h * V₄ j k' l m * G₀ h k' * G₀ l m * G₀ a e * G₀ c f * G₀ d g * G₀ b j +
          ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
            ∑ j : Fin p, ∑ k' : Fin p, ∑ l : Fin p, ∑ m : Fin p,
              V₄ e f g h * V₄ j k' l m * G₀ h k' * G₀ l m * G₀ b e * G₀ c f * G₀ d g * G₀ a j) := by
  intro G₀
  let g2 : Fin p → Fin p → ℝ → ℝ := fun x y ε ↦
    paramG2 (fun w ↦ phi4CoupledFreeEnergy k N V₄ (ε, w)) (0, V₂) x y
  have hd : ∀ x y, DifferentiableAt ℝ (g2 x y) 0 := fun x y ↦
    (contDiffAt_slice_paramG2 hk hN V₄ hV₂ x y).differentiableAt (by norm_num)
  have hg0 (x y : Fin p) : g2 x y 0 = G₀ x y := paramG2_coupled_zero hN V₄ hV₂ x y
  have hg' (x y : Fin p) : deriv (g2 x y) 0 =
      (1 / 2 : ℝ) * ∑ j : Fin p, ∑ k' : Fin p, ∑ l : Fin p, ∑ m : Fin p,
        G₀ x j * G₀ y k' * V₄ j k' l m * G₀ l m :=
    deriv_coupling_paramG2_zero_v1_zero (by omega) hN hV₄ hV₂ x y
  have hterm (e f g h : Fin p) :
      HasDerivAt (fun ε ↦ V₄ e f g h * g2 a e ε * g2 b f ε * g2 c g ε * g2 d h ε)
        (V₄ e f g h * deriv (g2 a e) 0 * G₀ b f * G₀ c g * G₀ d h +
          V₄ e f g h * G₀ a e * deriv (g2 b f) 0 * G₀ c g * G₀ d h +
          V₄ e f g h * G₀ a e * G₀ b f * deriv (g2 c g) 0 * G₀ d h +
          V₄ e f g h * G₀ a e * G₀ b f * G₀ c g * deriv (g2 d h) 0) 0 := by
    have h1 := ((hd a e).hasDerivAt.const_mul (V₄ e f g h)).fun_mul (hd b f).hasDerivAt
    have h2 := h1.fun_mul (hd c g).hasDerivAt
    have h3 := h2.fun_mul (hd d h).hasDerivAt
    refine h3.congr_deriv ?_
    simp only [hg0]; ring
  have hsum : HasDerivAt (fun ε ↦ ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
        V₄ e f g h * g2 a e ε * g2 b f ε * g2 c g ε * g2 d h ε)
      (∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
        (V₄ e f g h * deriv (g2 a e) 0 * G₀ b f * G₀ c g * G₀ d h +
          V₄ e f g h * G₀ a e * deriv (g2 b f) 0 * G₀ c g * G₀ d h +
          V₄ e f g h * G₀ a e * G₀ b f * deriv (g2 c g) 0 * G₀ d h +
          V₄ e f g h * G₀ a e * G₀ b f * G₀ c g * deriv (g2 d h) 0)) 0 :=
    HasDerivAt.fun_sum fun e _ ↦ HasDerivAt.fun_sum fun f _ ↦
      HasDerivAt.fun_sum fun g _ ↦ HasDerivAt.fun_sum fun h _ ↦ hterm e f g h
  rw [hsum.deriv]
  simp_rw [Finset.sum_add_distrib]
  have hleg_d := sum4_g2_deriv_leg V₄ G₀ (fun x y ↦ deriv (g2 x y) 0) hg' a b c d
  have hsw_c : (∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
        V₄ e f g h * G₀ a e * G₀ b f * deriv (g2 c g) 0 * G₀ d h) =
      ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
        V₄ e f g h * G₀ a e * G₀ b f * G₀ d g * deriv (g2 c h) 0 := by
    refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun f _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun h _ ↦ by
      rw [hV₄.swap23 e f g h]; ring
  have hleg_c := hsw_c.trans (sum4_g2_deriv_leg V₄ G₀ (fun x y ↦ deriv (g2 x y) 0) hg' a b d c)
  have hsw_b : (∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
        V₄ e f g h * G₀ a e * deriv (g2 b f) 0 * G₀ c g * G₀ d h) =
      ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
        V₄ e f g h * G₀ a e * G₀ c f * G₀ d g * deriv (g2 b h) 0 := by
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun h _ ↦ by
      rw [hV₄.swap12 e f h g, hV₄.swap23 e f g h]; ring
  have hleg_b := hsw_b.trans (sum4_g2_deriv_leg V₄ G₀ (fun x y ↦ deriv (g2 x y) 0) hg' a c d b)
  have hsw_a : (∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
        V₄ e f g h * deriv (g2 a e) 0 * G₀ b f * G₀ c g * G₀ d h) =
      ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
        V₄ e f g h * G₀ b e * G₀ c f * G₀ d g * deriv (g2 a h) 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun h _ ↦ by
      rw [← hV₄.swap01 h e f g, ← hV₄.swap12 e h f g, ← hV₄.swap23 e f h g]; ring
  have hleg_a := hsw_a.trans (sum4_g2_deriv_leg V₄ G₀ (fun x y ↦ deriv (g2 x y) 0) hg' b c d a)
  rw [hleg_a, hleg_b, hleg_c, hleg_d]
  ring

/-- First-order `ε`-derivative of `dressedFirstOrderG4` at `ε = 0` matches
`deriv_coupling_paramG4_zero`. -/
theorem deriv_coupling_dressedFirstOrderG4_zero {k : ℕ} (hk : 4 ≤ k) {N : ℝ} (hN : 0 < N)
    (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ) {V₂ : SymMat p}
    (hV₂ : ((0 : FieldSpace p), V₂) ∈ posDefNegDomain p) (a b c d : Fin p) :
    let G₀ := (-(V₂ : Matrix (Fin p) (Fin p) ℝ))⁻¹
    deriv (dressedFirstOrderG4 k N V₄ V₂ · a b c d) 0 =
      ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
        V₄ e f g h * G₀ a e * G₀ b f * G₀ c g * G₀ d h := by
  intro G₀
  let f : ℝ → ℝ := fun ε ↦ ∑ e : Fin p, ∑ f' : Fin p, ∑ g : Fin p, ∑ h : Fin p,
    V₄ e f' g h *
      paramG2 (fun w ↦ phi4CoupledFreeEnergy k N V₄ (ε, w)) (0, V₂) a e *
      paramG2 (fun w ↦ phi4CoupledFreeEnergy k N V₄ (ε, w)) (0, V₂) b f' *
      paramG2 (fun w ↦ phi4CoupledFreeEnergy k N V₄ (ε, w)) (0, V₂) c g *
      paramG2 (fun w ↦ phi4CoupledFreeEnergy k N V₄ (ε, w)) (0, V₂) d h
  have hf_diff : DifferentiableAt ℝ f 0 :=
    DifferentiableAt.fun_sum fun e _ ↦ DifferentiableAt.fun_sum fun f' _ ↦
      DifferentiableAt.fun_sum fun g _ ↦ DifferentiableAt.fun_sum fun h _ ↦
      ((((contDiffAt_slice_paramG2 hk hN V₄ hV₂ a e).differentiableAt
          (by norm_num)).const_mul _).fun_mul
        ((contDiffAt_slice_paramG2 hk hN V₄ hV₂ b f').differentiableAt (by norm_num))).fun_mul
        ((contDiffAt_slice_paramG2 hk hN V₄ hV₂ c g).differentiableAt (by norm_num)) |>.fun_mul
        ((contDiffAt_slice_paramG2 hk hN V₄ hV₂ d h).differentiableAt (by norm_num))
  have hm : deriv (fun ε ↦ ε * f ε) 0 = 1 * f 0 + 0 * deriv f 0 :=
    ((hasDerivAt_id (0 : ℝ)).fun_mul hf_diff.hasDerivAt).deriv
  have hf0 : f 0 = ∑ e : Fin p, ∑ f' : Fin p, ∑ g : Fin p, ∑ h : Fin p,
      V₄ e f' g h * G₀ a e * G₀ b f' * G₀ c g * G₀ d h := by
    simp only [f, paramG2_coupled_zero hN V₄ hV₂]; rfl
  change deriv (fun ε ↦ ε * f ε) 0 = _
  rw [hm, one_mul, zero_mul, add_zero, hf0]

/-- Exact `(1 / 2) * d²/dε² |_{ε=0}` of `dressedFirstOrderG4`: absorbs precisely the four
external-leg 1-loop tadpoles appearing in `half_deriv2_coupling_paramG4_zero`. -/
theorem half_deriv2_coupling_dressedFirstOrderG4_zero {k : ℕ} (hk : 4 ≤ k) {N : ℝ} (hN : 0 < N)
    {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ} (hV₄ : IsSymm4Tensor V₄)
    {V₂ : SymMat p} (hV₂ : ((0 : FieldSpace p), V₂) ∈ posDefNegDomain p) (a b c d : Fin p) :
    let G₀ := (-(V₂ : Matrix (Fin p) (Fin p) ℝ))⁻¹
    (1 / 2 : ℝ) * deriv (fun s : ℝ ↦ deriv (dressedFirstOrderG4 k N V₄ V₂ · a b c d) s) 0 =
      (1 / 2 : ℝ) * (∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
            ∑ j : Fin p, ∑ k' : Fin p, ∑ l : Fin p, ∑ m : Fin p,
              V₄ e f g h * V₄ j k' l m * G₀ h k' * G₀ l m * G₀ a e * G₀ b f * G₀ c g * G₀ d j +
          ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
            ∑ j : Fin p, ∑ k' : Fin p, ∑ l : Fin p, ∑ m : Fin p,
              V₄ e f g h * V₄ j k' l m * G₀ h k' * G₀ l m * G₀ a e * G₀ b f * G₀ d g * G₀ c j +
          ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
            ∑ j : Fin p, ∑ k' : Fin p, ∑ l : Fin p, ∑ m : Fin p,
              V₄ e f g h * V₄ j k' l m * G₀ h k' * G₀ l m * G₀ a e * G₀ c f * G₀ d g * G₀ b j +
          ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
            ∑ j : Fin p, ∑ k' : Fin p, ∑ l : Fin p, ∑ m : Fin p,
              V₄ e f g h * V₄ j k' l m * G₀ h k' * G₀ l m * G₀ b e * G₀ c f * G₀ d g * G₀ a j) := by
  let f : ℝ → ℝ := fun ε ↦ ∑ e : Fin p, ∑ f' : Fin p, ∑ g : Fin p, ∑ h : Fin p,
    V₄ e f' g h *
      paramG2 (fun w ↦ phi4CoupledFreeEnergy k N V₄ (ε, w)) (0, V₂) a e *
      paramG2 (fun w ↦ phi4CoupledFreeEnergy k N V₄ (ε, w)) (0, V₂) b f' *
      paramG2 (fun w ↦ phi4CoupledFreeEnergy k N V₄ (ε, w)) (0, V₂) c g *
      paramG2 (fun w ↦ phi4CoupledFreeEnergy k N V₄ (ε, w)) (0, V₂) d h
  have hf_cd : ContDiffAt ℝ 2 f 0 :=
    ContDiffAt.sum fun e _ ↦ ContDiffAt.sum fun f' _ ↦
      ContDiffAt.sum fun g _ ↦ ContDiffAt.sum fun h _ ↦
      ((((contDiffAt_slice_paramG2 hk hN V₄ hV₂ a e).mul contDiffAt_const).mul
        (contDiffAt_slice_paramG2 hk hN V₄ hV₂ b f')).mul
        (contDiffAt_slice_paramG2 hk hN V₄ hV₂ c g)).mul
        (contDiffAt_slice_paramG2 hk hN V₄ hV₂ d h) |>.congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun _ ↦ by dsimp only; ring)
  have h2 := deriv2_mul_id_of_contDiff hf_cd
  have h1 := deriv_dressedFactor_zero hk hN hV₄ hV₂ a b c d
  change (1 / 2 : ℝ) * deriv (fun s : ℝ ↦ deriv (fun ε : ℝ ↦ ε * f ε) s) 0 = _
  rw [h2, h1]; ring

/-- Dressed second-order Taylor coefficient of `G₄` (`Fig. 12`, `fig:g4-second-order`):
subtracting the dressed first-order diagram `dressedFirstOrderG4` leaves precisely
`(1 / 2) * (s + t + u)` at second order in `V₄` (`6 ≤ k`). -/
theorem half_deriv2_coupling_paramG4_dressed_eq {k : ℕ} (hk : 6 ≤ k) {N : ℝ} (hN : 0 < N)
    {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ} (hV₄ : IsSymm4Tensor V₄)
    {V₂ : SymMat p} (hV₂ : ((0 : FieldSpace p), V₂) ∈ posDefNegDomain p) (a b c d : Fin p) :
    let G₀ := (-(V₂ : Matrix (Fin p) (Fin p) ℝ))⁻¹
    (1 / 2 : ℝ) * deriv (fun s : ℝ ↦ deriv (fun ε : ℝ ↦
        paramG4 (fun w ↦ phi4CoupledFreeEnergy k N V₄ (ε, w)) (0, V₂) a b c d -
          dressedFirstOrderG4 k N V₄ V₂ ε a b c d) s) 0 =
      (1 / 2 : ℝ) * (∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
            ∑ j : Fin p, ∑ k' : Fin p, ∑ l : Fin p, ∑ m : Fin p,
              V₄ e f g h * V₄ j k' l m * G₀ a e * G₀ b f * G₀ g j * G₀ h k' * G₀ c l * G₀ d m +
          ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
            ∑ j : Fin p, ∑ k' : Fin p, ∑ l : Fin p, ∑ m : Fin p,
              V₄ e f g h * V₄ j k' l m * G₀ a e * G₀ c f * G₀ g j * G₀ h k' * G₀ b l * G₀ d m +
          ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
            ∑ j : Fin p, ∑ k' : Fin p, ∑ l : Fin p, ∑ m : Fin p,
              V₄ e f g h * V₄ j k' l m * G₀ a e * G₀ d f * G₀ g j * G₀ h k' * G₀ b l * G₀ c m) := by
  have hk4 : 4 ≤ k := by omega
  have hF6 : ContDiffOn ℝ ((2 + 4 : ℕ) : ℕ∞ω) (phi4CoupledFreeEnergy k N V₄)
      (coupledPosDomain k N V₄) :=
    (contDiffOn_phi4CoupledFreeEnergy k N V₄).of_le (by exact_mod_cast hk)
  have hmem : ((0 : ℝ), ((0 : FieldSpace p), V₂)) ∈ coupledPosDomain k N V₄ :=
    coupledPosDomain_slice_mem hN V₄ hV₂
  have hG4_cd : ContDiffAt ℝ 2 (fun ε : ℝ ↦
      paramG4 (fun w ↦ phi4CoupledFreeEnergy k N V₄ (ε, w)) (0, V₂) a b c d) 0 :=
    ((contDiffOn_slice_paramG4 (isOpen_coupledPosDomain k N V₄) hF6 a b c d).contDiffAt
      ((isOpen_coupledPosDomain k N V₄).mem_nhds hmem)).comp 0
      (contDiff_id.prodMk contDiff_const).contDiffAt
  have hD_cd : ContDiffAt ℝ 2 (dressedFirstOrderG4 k N V₄ V₂ · a b c d) 0 := by
    have hfac : ContDiffAt ℝ 2 (fun ε : ℝ ↦ ∑ e : Fin p, ∑ f' : Fin p, ∑ g : Fin p, ∑ h : Fin p,
        V₄ e f' g h *
          paramG2 (fun w ↦ phi4CoupledFreeEnergy k N V₄ (ε, w)) (0, V₂) a e *
          paramG2 (fun w ↦ phi4CoupledFreeEnergy k N V₄ (ε, w)) (0, V₂) b f' *
          paramG2 (fun w ↦ phi4CoupledFreeEnergy k N V₄ (ε, w)) (0, V₂) c g *
          paramG2 (fun w ↦ phi4CoupledFreeEnergy k N V₄ (ε, w)) (0, V₂) d h) 0 :=
      ContDiffAt.sum fun e _ ↦ ContDiffAt.sum fun f' _ ↦
        ContDiffAt.sum fun g _ ↦ ContDiffAt.sum fun h _ ↦
        ((((contDiffAt_slice_paramG2 hk4 hN V₄ hV₂ a e).mul contDiffAt_const).mul
          (contDiffAt_slice_paramG2 hk4 hN V₄ hV₂ b f')).mul
          (contDiffAt_slice_paramG2 hk4 hN V₄ hV₂ c g)).mul
          (contDiffAt_slice_paramG2 hk4 hN V₄ hV₂ d h) |>.congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun _ ↦ by dsimp only; ring)
    exact contDiffAt_id.mul hfac
  have hev_diff1 : ∀ᶠ s in 𝓝 (0 : ℝ),
      DifferentiableAt ℝ (fun ε ↦ paramG4 (fun w ↦ phi4CoupledFreeEnergy k N V₄ (ε, w))
        (0, V₂) a b c d) s ∧
      DifferentiableAt ℝ (dressedFirstOrderG4 k N V₄ V₂ · a b c d) s :=
    (((hG4_cd.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).eventually (by simp)).mono fun _ hs ↦
      hs.differentiableAt one_ne_zero).and
      (((hD_cd.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).eventually (by simp)).mono fun _ hs ↦
        hs.differentiableAt one_ne_zero)
  have hev_sub : (fun s : ℝ ↦ deriv (fun ε : ℝ ↦
        paramG4 (fun w ↦ phi4CoupledFreeEnergy k N V₄ (ε, w)) (0, V₂) a b c d -
          dressedFirstOrderG4 k N V₄ V₂ ε a b c d) s) =ᶠ[𝓝 0]
      fun s ↦ deriv (fun ε : ℝ ↦
          paramG4 (fun w ↦ phi4CoupledFreeEnergy k N V₄ (ε, w)) (0, V₂) a b c d) s -
        deriv (dressedFirstOrderG4 k N V₄ V₂ · a b c d) s := by
    filter_upwards [hev_diff1] with s hs
    exact (hs.1.hasDerivAt.fun_sub hs.2.hasDerivAt).deriv
  have hG4_d1 : DifferentiableAt ℝ (fun s : ℝ ↦ deriv (fun ε ↦
      paramG4 (fun w ↦ phi4CoupledFreeEnergy k N V₄ (ε, w)) (0, V₂) a b c d) s) 0 := by
    have hfd := (hG4_cd.fderiv_right (m := 1) (by norm_num)).clm_apply
      (contDiffAt_const (c := (1 : ℝ)))
    have heq : (fun s : ℝ ↦ deriv (fun ε ↦ paramG4 (fun w ↦ phi4CoupledFreeEnergy k N V₄ (ε, w))
        (0, V₂) a b c d) s) = fun s ↦ fderiv ℝ (fun ε ↦
        paramG4 (fun w ↦ phi4CoupledFreeEnergy k N V₄ (ε, w)) (0, V₂) a b c d) s 1 :=
      funext fun _ ↦ rfl
    rw [heq]; exact hfd.differentiableAt one_ne_zero
  have hD_d1 : DifferentiableAt ℝ (fun s : ℝ ↦ deriv (dressedFirstOrderG4 k N V₄ V₂ · a b c d) s)
      0 := by
    have hfd := (hD_cd.fderiv_right (m := 1) (by norm_num)).clm_apply
      (contDiffAt_const (c := (1 : ℝ)))
    have heq : (fun s : ℝ ↦ deriv (dressedFirstOrderG4 k N V₄ V₂ · a b c d) s) =
        fun s ↦ fderiv ℝ (dressedFirstOrderG4 k N V₄ V₂ · a b c d) s 1 :=
      funext fun _ ↦ rfl
    rw [heq]; exact hfd.differentiableAt one_ne_zero
  rw [hev_sub.deriv_eq, (hG4_d1.hasDerivAt.fun_sub hD_d1.hasDerivAt).deriv, mul_sub,
    half_deriv2_coupling_paramG4_zero hk hN hV₄ hV₂ a b c d,
    half_deriv2_coupling_dressedFirstOrderG4_zero hk4 hN hV₄ hV₂ a b c d]
  ring

/-- Second-order coupling derivative identity `d²/dε² |_{ε=0} (G₄ - dressedFirstOrderG4) =
s + t + u` (`6 ≤ k`, `Fig. 12`). -/
theorem deriv2_coupling_paramG4_dressed_eq {k : ℕ} (hk : 6 ≤ k) {N : ℝ} (hN : 0 < N)
    {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ} (hV₄ : IsSymm4Tensor V₄)
    {V₂ : SymMat p} (hV₂ : ((0 : FieldSpace p), V₂) ∈ posDefNegDomain p) (a b c d : Fin p) :
    let G₀ := (-(V₂ : Matrix (Fin p) (Fin p) ℝ))⁻¹
    deriv (fun s : ℝ ↦ deriv (fun ε : ℝ ↦
        paramG4 (fun w ↦ phi4CoupledFreeEnergy k N V₄ (ε, w)) (0, V₂) a b c d -
          dressedFirstOrderG4 k N V₄ V₂ ε a b c d) s) 0 =
      (∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
            ∑ j : Fin p, ∑ k' : Fin p, ∑ l : Fin p, ∑ m : Fin p,
              V₄ e f g h * V₄ j k' l m * G₀ a e * G₀ b f * G₀ g j * G₀ h k' * G₀ c l * G₀ d m +
          ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
            ∑ j : Fin p, ∑ k' : Fin p, ∑ l : Fin p, ∑ m : Fin p,
              V₄ e f g h * V₄ j k' l m * G₀ a e * G₀ c f * G₀ g j * G₀ h k' * G₀ b l * G₀ d m +
          ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
            ∑ j : Fin p, ∑ k' : Fin p, ∑ l : Fin p, ∑ m : Fin p,
              V₄ e f g h * V₄ j k' l m * G₀ a e * G₀ d f * G₀ g j * G₀ h k' * G₀ b l * G₀ c m) := by
  have h := half_deriv2_coupling_paramG4_dressed_eq hk hN hV₄ hV₂ a b c d
  linarith

end DressedG4

end Papers.arxiv_2305_16050
