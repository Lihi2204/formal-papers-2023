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
public import Papers.arxiv_2305_16050.CoupledSmoothness
public import Papers.arxiv_2305_16050.CoupledLegendre
public import Papers.arxiv_2305_16050.CoupledLegendreSecondOrder

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import TauCeti.MeasureTheory.Measure.SymmetricMatrix.PosDef

/-!
# Perturbative Luttinger–Ward Derivatives and Parquet Vertices

Perturbative `O(V₄)` and `O(V₄²)` coupling (`ε`) expansion of the partial derivatives of the
coupled Luttinger–Ward functional `Lambda2IntCoupled` at `ε = 0`, verifying the diagrammatic
expansions in Appendix C (`sec:appendix_concreteExample`, `Fig. 13`–`Fig. 15`, `Fig. 17`) and
repaired `Eq. (47)` of `Paper.tex`:

* Zero coupling (`ε = 0`, `2 ≤ k`): vanishing of `∂₂ Λ₂^{int}`, `∂₂² Λ₂^{int}`, and
  `∂₁⁴ Λ₂^{int}`.
* First order (`O(V₄)`): `d/dε|_{ε=0} ∂₂^{ab} ∂₂^{cd} Λ₂^{int} = (1 / 4) V₄ a b c d`
  (`3 ≤ k`, `Fig. 14` and repaired `Eq. (47)`) and
  `d/dε|_{ε=0} ∂₁^e ∂₁^f ∂₁^g ∂₁^h Λ₂^{int} = V₄ e f g h` (`5 ≤ k`, `Fig. 17`).
* Second order (`O(V₄²)` at `G₁ = 0`, `4 ≤ k`, `Fig. 15`): exact evaluation of
  `(1 / 2) d²/dε²|_{ε=0} ∂₂^{ab} ∂₂^{cd} Λ₂^{int}` on the watermelon diagram.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2305_16050.partial2_congr_zero_fst`,
  `Papers.arxiv_2305_16050.partial2_partial2_congr_zero_fst`,
  `Papers.arxiv_2305_16050.deriv_slice_partial2_partial2_comm`,
  `Papers.arxiv_2305_16050.deriv2_slice_partial2_partial2_comm`,
  `Papers.arxiv_2305_16050.deriv_slice_partial1_four_comm`,
  `Papers.arxiv_2305_16050.deriv2_slice_partial1_four_comm`.
* `Papers.arxiv_2305_16050.partial2_Lambda2IntCoupled_zero`,
  `Papers.arxiv_2305_16050.partial2_partial2_Lambda2IntCoupled_zero`,
  `Papers.arxiv_2305_16050.partial1_four_Lambda2IntCoupled_zero`.
* `Papers.arxiv_2305_16050.deriv_coupling_partial2_partial2_Lambda2IntCoupled_zero`,
  `Papers.arxiv_2305_16050.deriv_coupling_partial1_four_Lambda2IntCoupled_zero`.
* `Papers.arxiv_2305_16050.half_deriv2_coupling_partial2_partial2_Lambda2IntCoupled_zero`,
  `Papers.arxiv_2305_16050.deriv2_coupling_partial2_partial2_Lambda2IntCoupled_zero`.

## Source correspondence

Formalizes Appendix C (`sec:appendix_concreteExample`, `Fig. 13`–`Fig. 15`, `Fig. 17`, and the
repaired factor `1 / 4` in `Eq. (47)`) of `Paper.tex`
(arXiv:2305.16050v2).
-/

public section

noncomputable section

open Filter Matrix Metric Set Topology
open scoped ContDiff

namespace Papers.arxiv_2305_16050

/-! ### 1. Slice Congruence and Higher-Order Commutation Helpers -/

section SliceCongrAndComm

variable {p : ℕ}

/-- Congruence of `partial2` at `(0, G₂)` from equality on the `V₁ = 0` slice `H₂ ↦ (0, H₂)`. -/
theorem partial2_congr_zero_fst {F G : ParamSpace p → ℝ} {G₂ : SymMat p}
    (hF : DifferentiableAt ℝ F (0, G₂)) (hG : DifferentiableAt ℝ G (0, G₂))
    (hev : (fun H₂ : SymMat p ↦ F (0, H₂)) =ᶠ[𝓝 G₂] fun H₂ ↦ G (0, H₂))
    (a b : Fin p) :
    partial2 F a b (0, G₂) = partial2 G a b (0, G₂) := by
  let ι₂ : SymMat p → ParamSpace p := fun H₂ ↦ (0, H₂)
  let Lι₂ : SymMat p →L[ℝ] ParamSpace p := ContinuousLinearMap.inr ℝ (FieldSpace p) (SymMat p)
  have hι₂ : HasFDerivAt ι₂ Lι₂ G₂ :=
    (hasFDerivAt_const (0 : FieldSpace p) G₂).prodMk (hasFDerivAt_id G₂)
  have hcF : HasFDerivAt (fun H₂ ↦ F (0, H₂)) ((fderiv ℝ F (0, G₂)).comp Lι₂) G₂ :=
    hF.hasFDerivAt.comp G₂ hι₂
  have hcG : HasFDerivAt (fun H₂ ↦ G (0, H₂)) ((fderiv ℝ G (0, G₂)).comp Lι₂) G₂ :=
    hG.hasFDerivAt.comp G₂ hι₂
  have heq : fderiv ℝ (fun H₂ ↦ F (0, H₂)) G₂ = fderiv ℝ (fun H₂ ↦ G (0, H₂)) G₂ := hev.fderiv_eq
  rw [hcF.fderiv, hcG.fderiv] at heq
  have happ := DFunLike.congr_fun heq (symBasisMat a b)
  simpa [partial2_def, Lι₂] using happ

/-- Local congruence of `partial2 (partial2 · c d) a b` from neighborhood equality. -/
theorem partial2_partial2_congr_of_eventuallyEq {F G : ParamSpace p → ℝ} {y : ParamSpace p}
    (hev : F =ᶠ[𝓝 y] G) (a b c d : Fin p) :
    partial2 (partial2 F c d) a b y = partial2 (partial2 G c d) a b y :=
  partial2_congr_of_eventuallyEq
    (hev.eventuallyEq_nhds.mono fun _ hw ↦ partial2_congr_of_eventuallyEq hw c d) a b

/-- Local congruence of fourfold `partial1` from neighborhood equality. -/
theorem partial1_four_congr_of_eventuallyEq {F G : ParamSpace p → ℝ} {y : ParamSpace p}
    (hev : F =ᶠ[𝓝 y] G) (e f g h : Fin p) :
    partial1 (partial1 (partial1 (partial1 F e) f) g) h y =
      partial1 (partial1 (partial1 (partial1 G e) f) g) h y :=
  partial1_congr_of_eventuallyEq (hev.eventuallyEq_nhds.mono fun _ hw₁ ↦
    partial1_congr_of_eventuallyEq (hw₁.eventuallyEq_nhds.mono fun _ hw₂ ↦
      partial1_congr_of_eventuallyEq (hw₂.eventuallyEq_nhds.mono fun _ hw₃ ↦
        partial1_congr_of_eventuallyEq hw₃ e) f) g) h

/-- Congruence of `partial2 (partial2 · c d) a b` at `(0, G₂)` from slice equality around `G₂`. -/
theorem partial2_partial2_congr_zero_fst {F G : ParamSpace p → ℝ} {G₂ : SymMat p}
    (hF : ContDiffAt ℝ 2 F (0, G₂)) (hG : ContDiffAt ℝ 2 G (0, G₂))
    (hev : (fun H₂ : SymMat p ↦ F (0, H₂)) =ᶠ[𝓝 G₂] fun H₂ ↦ G (0, H₂))
    (a b c d : Fin p) :
    partial2 (partial2 F c d) a b (0, G₂) = partial2 (partial2 G c d) a b (0, G₂) := by
  have hcont : Continuous fun H₂ : SymMat p ↦ ((0 : FieldSpace p), H₂) :=
    continuous_const.prodMk continuous_id
  have hF_nhd : ∀ᶠ H₂ in 𝓝 G₂, ContDiffAt ℝ 2 F (0, H₂) :=
    hcont.continuousAt.eventually (hF.eventually (by simp))
  have hG_nhd : ∀ᶠ H₂ in 𝓝 G₂, ContDiffAt ℝ 2 G (0, H₂) :=
    hcont.continuousAt.eventually (hG.eventually (by simp))
  have hev_p2 : (fun H₂ : SymMat p ↦ partial2 F c d (0, H₂)) =ᶠ[𝓝 G₂]
      fun H₂ ↦ partial2 G c d (0, H₂) := by
    filter_upwards [hF_nhd, hG_nhd, hev.eventuallyEq_nhds] with H₂ hFH₂ hGH₂ hevH₂
    exact partial2_congr_zero_fst (hFH₂.differentiableAt (by norm_num))
      (hGH₂.differentiableAt (by norm_num)) hevH₂ c d
  have hFd1 : DifferentiableAt ℝ (partial2 F c d) (0, G₂) :=
    (contDiffAt_partial2 (m := 1) hF c d).differentiableAt one_ne_zero
  have hGd1 : DifferentiableAt ℝ (partial2 G c d) (0, G₂) :=
    (contDiffAt_partial2 (m := 1) hG c d).differentiableAt one_ne_zero
  exact partial2_congr_zero_fst hFd1 hGd1 hev_p2 a b

/-- Joint `C^m` smoothness of `(ε, z) ↦ partial2 (partial2 (fun w ↦ F (ε, w)) c d) a b z`. -/
theorem contDiffOn_slice_partial2_partial2 {F : ℝ × ParamSpace p → ℝ}
    {D : Set (ℝ × ParamSpace p)} (hD : IsOpen D) {m : ℕ}
    (hF : ContDiffOn ℝ (m + 2 : ℕ) F D) (a b c d : Fin p) :
    ContDiffOn ℝ (m : ℕ)
      (fun u : ℝ × ParamSpace p ↦ partial2 (partial2 (fun w ↦ F (u.1, w)) c d) a b u.2) D := by
  have h1 : ContDiffOn ℝ (m + 1 : ℕ)
      (fun u : ℝ × ParamSpace p ↦ partial2 (fun w ↦ F (u.1, w)) c d u.2) D :=
    contDiffOn_slice_partial2 hD (by simpa [add_assoc] using hF) c d
  exact contDiffOn_slice_partial2 hD h1 a b

/-- Commutation of first `ε`-derivative with `partial2 (partial2 · c d) a b`. -/
theorem deriv_slice_partial2_partial2_comm {F : ℝ × ParamSpace p → ℝ}
    {D : Set (ℝ × ParamSpace p)} (hD : IsOpen D) (hF : ContDiffOn ℝ 3 F D)
    {ε : ℝ} {z : ParamSpace p} (hu : (ε, z) ∈ D) (a b c d : Fin p) :
    deriv (fun t : ℝ ↦ partial2 (partial2 (fun w ↦ F (t, w)) c d) a b z) ε =
      partial2 (partial2 (fun w : ParamSpace p ↦ deriv (fun t ↦ F (t, w)) ε) c d) a b z := by
  have hF1 : ContDiffOn ℝ (1 + 1 : ℕ)
      (fun u : ℝ × ParamSpace p ↦ partial2 (fun w ↦ F (u.1, w)) c d u.2) D :=
    contDiffOn_slice_partial2 hD (by simpa using hF) c d
  have h1 := deriv_slice_partial2_comm hD hF1 hu a b
  refine h1.trans (partial2_congr_of_eventuallyEq ?_ a b)
  have hopen : IsOpen ((fun w : ParamSpace p ↦ (ε, w)) ⁻¹' D) :=
    hD.preimage (continuous_const.prodMk continuous_id)
  filter_upwards [hopen.mem_nhds hu] with w hw
  exact deriv_slice_partial2_comm hD (hF.of_le (by norm_num)) hw c d

/-- Commutation of second `ε`-derivative with `partial2 (partial2 · c d) a b`. -/
theorem deriv2_slice_partial2_partial2_comm {F : ℝ × ParamSpace p → ℝ}
    {D : Set (ℝ × ParamSpace p)} (hD : IsOpen D) (hF : ContDiffOn ℝ 4 F D)
    {ε : ℝ} {z : ParamSpace p} (hu : (ε, z) ∈ D) (a b c d : Fin p) :
    deriv (fun s : ℝ ↦
        deriv (fun t ↦ partial2 (partial2 (fun w ↦ F (t, w)) c d) a b z) s) ε =
      partial2 (partial2
        (fun w : ParamSpace p ↦ deriv (fun s ↦ deriv (fun t ↦ F (t, w)) s) ε) c d) a b z := by
  have hF_d : ContDiffOn ℝ (2 + 1 : ℕ)
      (fun u : ℝ × ParamSpace p ↦ deriv (fun t ↦ F (t, u.2)) u.1) D :=
    contDiffOn_slice_deriv hD (by simpa using hF)
  have hopen_t : IsOpen ((fun t : ℝ ↦ (t, z)) ⁻¹' D) :=
    hD.preimage (continuous_id.prodMk continuous_const)
  have hev : (fun s : ℝ ↦
      deriv (fun t ↦ partial2 (partial2 (fun w ↦ F (t, w)) c d) a b z) s) =ᶠ[𝓝 ε]
      fun s ↦ partial2 (partial2 (fun w ↦ deriv (fun t ↦ F (t, w)) s) c d) a b z := by
    filter_upwards [hopen_t.mem_nhds hu] with s hs
    exact deriv_slice_partial2_partial2_comm hD (hF.of_le (by norm_num)) hs a b c d
  rw [hev.deriv_eq]
  exact deriv_slice_partial2_partial2_comm hD hF_d hu a b c d

/-- Joint `C^m` smoothness of fourfold `partial1` slice. -/
theorem contDiffOn_slice_partial1_four {F : ℝ × ParamSpace p → ℝ}
    {D : Set (ℝ × ParamSpace p)} (hD : IsOpen D) {m : ℕ}
    (hF : ContDiffOn ℝ (m + 4 : ℕ) F D) (e f g h : Fin p) :
    ContDiffOn ℝ (m : ℕ) (fun u : ℝ × ParamSpace p ↦
      partial1 (partial1 (partial1 (partial1 (fun w ↦ F (u.1, w)) e) f) g) h u.2) D := by
  simpa only [paramG4_def, paramG3_def, paramG2_def, paramG1_def] using
    contDiffOn_slice_paramG4 hD hF e f g h

/-- Commutation of first `ε`-derivative with fourfold `partial1`. -/
theorem deriv_slice_partial1_four_comm {F : ℝ × ParamSpace p → ℝ}
    {D : Set (ℝ × ParamSpace p)} (hD : IsOpen D) (hF : ContDiffOn ℝ 5 F D)
    {ε : ℝ} {z : ParamSpace p} (hu : (ε, z) ∈ D) (e f g h : Fin p) :
    deriv (fun t : ℝ ↦
        partial1 (partial1 (partial1 (partial1 (fun w ↦ F (t, w)) e) f) g) h z) ε =
      partial1 (partial1 (partial1 (partial1
        (fun w : ParamSpace p ↦ deriv (fun t ↦ F (t, w)) ε) e) f) g) h z := by
  simpa only [paramG4_def, paramG3_def, paramG2_def, paramG1_def] using
    deriv_slice_paramG4_comm hD hF hu e f g h

/-- Commutation of second `ε`-derivative with fourfold `partial1`. -/
theorem deriv2_slice_partial1_four_comm {F : ℝ × ParamSpace p → ℝ}
    {D : Set (ℝ × ParamSpace p)} (hD : IsOpen D) (hF : ContDiffOn ℝ 6 F D)
    {ε : ℝ} {z : ParamSpace p} (hu : (ε, z) ∈ D) (e f g h : Fin p) :
    deriv (fun s : ℝ ↦ deriv (fun t ↦
        partial1 (partial1 (partial1 (partial1 (fun w ↦ F (t, w)) e) f) g) h z) s) ε =
      partial1 (partial1 (partial1 (partial1 (fun w : ParamSpace p ↦
        deriv (fun s ↦ deriv (fun t ↦ F (t, w)) s) ε) e) f) g) h z := by
  simpa only [paramG4_def, paramG3_def, paramG2_def, paramG1_def] using
    deriv2_slice_paramG4_comm hD hF hu e f g h

end SliceCongrAndComm

/-! ### 2. Zero-Coupling Vanishing of Luttinger–Ward Derivatives (`2 ≤ k`) -/

section ZeroCouplingVanishing

variable {p : ℕ}

private lemma Lambda2IntCoupled_zero_eventually_const {k : ℕ} (hk : 2 ≤ k) {N : ℝ}
    (hN : 0 < N) (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ) {y₀ : ParamSpace p}
    (hy₀ : (y₀.2 : Matrix (Fin p) (Fin p) ℝ).PosDef) :
    (fun y : ParamSpace p ↦ Lambda2IntCoupled k N V₄ y₀ (0, y)) =ᶠ[𝓝 y₀]
      fun _ ↦ Real.log (N * (2 * Real.pi) ^ ((p : ℝ) / 2)) + (p : ℝ) / 2 := by
  obtain ⟨V', hV'_open, hV'_mem, _, _, hV'_pd, _, _, _, hzero⟩ :=
    exists_open_nhd_Lambda2IntCoupled hk hN V₄ hy₀
  have hev : ∀ᶠ y : ParamSpace p in 𝓝 y₀, ((0 : ℝ), y) ∈ V' :=
    (continuous_const.prodMk continuous_id).continuousAt.eventually (hV'_open.mem_nhds hV'_mem)
  filter_upwards [hev] with y hy
  rw [(hzero hy).2, Lambda2Int_gaussian hN y.1 y.2 (hV'_pd (0, y) hy)]

/-- First `G₂`-derivative of `Λ₂^{int}` vanishes at `ε = 0` (`2 ≤ k`, `Fig. 13`). -/
theorem partial2_Lambda2IntCoupled_zero {k : ℕ} (hk : 2 ≤ k) {N : ℝ} (hN : 0 < N)
    (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ) {y₀ : ParamSpace p}
    (hy₀ : (y₀.2 : Matrix (Fin p) (Fin p) ℝ).PosDef) (a b : Fin p) :
    partial2 (fun y ↦ Lambda2IntCoupled k N V₄ y₀ (0, y)) a b y₀ = 0 := by
  rw [partial2_congr_of_eventuallyEq (Lambda2IntCoupled_zero_eventually_const hk hN V₄ hy₀) a b,
    partial2_const]

/-- Second `G₂`-derivative of `Λ₂^{int}` vanishes at `ε = 0` (`2 ≤ k`, `Fig. 13`). -/
theorem partial2_partial2_Lambda2IntCoupled_zero {k : ℕ} (hk : 2 ≤ k) {N : ℝ} (hN : 0 < N)
    (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ) {y₀ : ParamSpace p}
    (hy₀ : (y₀.2 : Matrix (Fin p) (Fin p) ℝ).PosDef) (a b c d : Fin p) :
    partial2 (partial2 (fun y ↦ Lambda2IntCoupled k N V₄ y₀ (0, y)) c d) a b y₀ = 0 := by
  rw [partial2_partial2_congr_of_eventuallyEq
      (Lambda2IntCoupled_zero_eventually_const hk hN V₄ hy₀) a b c d]
  have h1 : partial2 (fun _ : ParamSpace p ↦
      Real.log (N * (2 * Real.pi) ^ ((p : ℝ) / 2)) + (p : ℝ) / 2) c d = fun _ ↦ (0 : ℝ) :=
    funext (partial2_const _ c d)
  rw [h1, partial2_const]

/-- Fourth `G₁`-derivative of `Λ₂^{int}` vanishes at `ε = 0` (`2 ≤ k`, `Fig. 13`). -/
theorem partial1_four_Lambda2IntCoupled_zero {k : ℕ} (hk : 2 ≤ k) {N : ℝ} (hN : 0 < N)
    (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ) {y₀ : ParamSpace p}
    (hy₀ : (y₀.2 : Matrix (Fin p) (Fin p) ℝ).PosDef) (e f g h : Fin p) :
    partial1 (partial1 (partial1 (partial1
      (fun y ↦ Lambda2IntCoupled k N V₄ y₀ (0, y)) e) f) g) h y₀ = 0 := by
  rw [partial1_four_congr_of_eventuallyEq
      (Lambda2IntCoupled_zero_eventually_const hk hN V₄ hy₀) e f g h]
  have h1 : partial1 (fun _ : ParamSpace p ↦
      Real.log (N * (2 * Real.pi) ^ ((p : ℝ) / 2)) + (p : ℝ) / 2) e = fun _ ↦ (0 : ℝ) :=
    funext (partial1_const _ e)
  have h2 (i : Fin p) : partial1 (fun _ : ParamSpace p ↦ (0 : ℝ)) i = fun _ ↦ (0 : ℝ) :=
    funext (partial1_const 0 i)
  rw [h1, h2 f, h2 g, partial1_const]

end ZeroCouplingVanishing

/-! ### 3. First-Order Derivatives of `Λ₂^{int}` (`3 ≤ k`, `5 ≤ k`) -/

section FirstOrderLuttingerWard

variable {p : ℕ}

private lemma differentiable_phi4Quartic_field (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ) :
    Differentiable ℝ (phi4Quartic V₄) := by
  have hcoord (i : Fin p) : Differentiable ℝ (fun x : FieldSpace p ↦ x i) :=
    (EuclideanSpace.proj i : FieldSpace p →L[ℝ] ℝ).differentiable
  have heq : phi4Quartic V₄ = fun x ↦ (1 / 24 : ℝ) *
      ∑ a : Fin p, ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p,
        V₄ a b c d * (x a * x b * x c * x d) := by
    ext x; rw [phi4Quartic_def]; congr 1
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [heq]
  exact Differentiable.const_mul (Differentiable.fun_sum fun a _ ↦
    Differentiable.fun_sum fun b _ ↦ Differentiable.fun_sum fun c _ ↦
      Differentiable.fun_sum fun d _ ↦ Differentiable.const_mul
        ((((hcoord a).fun_mul (hcoord b)).fun_mul (hcoord c)).fun_mul (hcoord d)) _) _

private lemma differentiable_tadpoleQuad (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ) :
    Differentiable ℝ (fun y : ParamSpace p ↦
      (1 / 4 : ℝ) * ∑ a : Fin p, ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p,
        V₄ a b c d * y.1 a * y.1 b * (y.2 : Matrix (Fin p) (Fin p) ℝ) c d) :=
  Differentiable.const_mul (Differentiable.fun_sum fun a _ ↦
    Differentiable.fun_sum fun b _ ↦ Differentiable.fun_sum fun c _ ↦
      Differentiable.fun_sum fun d _ ↦
        (((differentiable_coord1 a).const_mul _).fun_mul (differentiable_coord1 b)).fun_mul
          (differentiable_coord2 c d)) _

private lemma differentiable_doubleBubble (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ) :
    Differentiable ℝ (fun y : ParamSpace p ↦
      (1 / 8 : ℝ) * ∑ a : Fin p, ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p,
        V₄ a b c d * (y.2 : Matrix (Fin p) (Fin p) ℝ) a b *
          (y.2 : Matrix (Fin p) (Fin p) ℝ) c d) :=
  Differentiable.const_mul (Differentiable.fun_sum fun a _ ↦
    Differentiable.fun_sum fun b _ ↦ Differentiable.fun_sum fun c _ ↦
      Differentiable.fun_sum fun d _ ↦
        ((differentiable_coord2 a b).const_mul _).fun_mul (differentiable_coord2 c d)) _

private lemma partial2_fst_eq_zero {f : FieldSpace p → ℝ} {y : ParamSpace p}
    (hf : DifferentiableAt ℝ f y.1) (c d : Fin p) :
    partial2 (fun w : ParamSpace p ↦ f w.1) c d y = 0 := by
  have hcomp : HasFDerivAt (fun w : ParamSpace p ↦ f w.1)
      ((fderiv ℝ f y.1).comp (ContinuousLinearMap.fst ℝ (FieldSpace p) (SymMat p))) y :=
    hf.hasFDerivAt.comp y (ContinuousLinearMap.fst ℝ (FieldSpace p) (SymMat p)).hasFDerivAt
  rw [partial2_def, hcomp.fderiv]
  simp

private lemma partial1_snd_eq_zero {g : SymMat p → ℝ} {y : ParamSpace p}
    (hg : DifferentiableAt ℝ g y.2) (a : Fin p) :
    partial1 (fun w : ParamSpace p ↦ g w.2) a y = 0 := by
  have hcomp : HasFDerivAt (fun w : ParamSpace p ↦ g w.2)
      ((fderiv ℝ g y.2).comp (ContinuousLinearMap.snd ℝ (FieldSpace p) (SymMat p))) y :=
    hg.hasFDerivAt.comp y (ContinuousLinearMap.snd ℝ (FieldSpace p) (SymMat p)).hasFDerivAt
  rw [partial1_def, hcomp.fderiv]
  simp

private lemma partial2_sum4 {ι : Type*} [Fintype ι] (F : ι → ι → ι → ι → ParamSpace p → ℝ)
    {y : ParamSpace p} (hF : ∀ i j k l, DifferentiableAt ℝ (F i j k l) y) (a b : Fin p) :
    partial2 (fun w ↦ ∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι, F i j k l w) a b y =
      ∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι, partial2 (F i j k l) a b y := by
  rw [partial2_sum _ _ fun i _ ↦ DifferentiableAt.fun_sum fun j _ ↦
    DifferentiableAt.fun_sum fun k _ ↦ DifferentiableAt.fun_sum fun l _ ↦ hF i j k l]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [partial2_sum _ _ fun j _ ↦ DifferentiableAt.fun_sum fun k _ ↦
    DifferentiableAt.fun_sum fun l _ ↦ hF i j k l]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [partial2_sum _ _ fun k _ ↦ DifferentiableAt.fun_sum fun l _ ↦ hF i j k l]
  exact Finset.sum_congr rfl fun k _ ↦ partial2_sum _ _ (fun l _ ↦ hF i j k l) a b

private lemma partial1_sum4 {ι : Type*} [Fintype ι] (F : ι → ι → ι → ι → ParamSpace p → ℝ)
    {y : ParamSpace p} (hF : ∀ i j k l, DifferentiableAt ℝ (F i j k l) y) (a : Fin p) :
    partial1 (fun w ↦ ∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι, F i j k l w) a y =
      ∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι, partial1 (F i j k l) a y := by
  rw [partial1_sum _ _ fun i _ ↦ DifferentiableAt.fun_sum fun j _ ↦
    DifferentiableAt.fun_sum fun k _ ↦ DifferentiableAt.fun_sum fun l _ ↦ hF i j k l]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [partial1_sum _ _ fun j _ ↦ DifferentiableAt.fun_sum fun k _ ↦
    DifferentiableAt.fun_sum fun l _ ↦ hF i j k l]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [partial1_sum _ _ fun k _ ↦ DifferentiableAt.fun_sum fun l _ ↦ hF i j k l]
  exact Finset.sum_congr rfl fun k _ ↦ partial1_sum _ _ (fun l _ ↦ hF i j k l) a

private lemma sum2_symm_delta {f : Fin p → Fin p → ℝ} (hf : ∀ i j, f i j = f j i)
    (a b : Fin p) :
    (∑ i : Fin p, ∑ j : Fin p, f i j * ((1 / 2 : ℝ) *
      ((if i = a ∧ j = b then 1 else 0) + (if i = b ∧ j = a then 1 else 0)))) = f a b := by
  simp only [mul_add, Finset.sum_add_distrib]
  have h1 : (∑ i : Fin p, ∑ j : Fin p,
      f i j * ((1 / 2 : ℝ) * (if i = a ∧ j = b then 1 else 0))) = (1 / 2 : ℝ) * f a b := by
    rw [Finset.sum_eq_single a (fun i _ hi ↦ Finset.sum_eq_zero fun j _ ↦ by simp [hi])
      (fun ha ↦ absurd (Finset.mem_univ a) ha),
      Finset.sum_eq_single b (fun j _ hj ↦ by simp [hj])
      (fun hb ↦ absurd (Finset.mem_univ b) hb)]
    simp [mul_comm]
  have h2 : (∑ i : Fin p, ∑ j : Fin p,
      f i j * ((1 / 2 : ℝ) * (if i = b ∧ j = a then 1 else 0))) = (1 / 2 : ℝ) * f b a := by
    rw [Finset.sum_eq_single b (fun i _ hi ↦ Finset.sum_eq_zero fun j _ ↦ by simp [hi])
      (fun hb ↦ absurd (Finset.mem_univ b) hb),
      Finset.sum_eq_single a (fun j _ hj ↦ by simp [hj])
      (fun ha ↦ absurd (Finset.mem_univ a) ha)]
    simp [mul_comm]
  rw [h1, h2, hf b a]; ring

private lemma partial2_tadpoleQuad (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ)
    (c d : Fin p) (y : ParamSpace p) :
    partial2 (fun w : ParamSpace p ↦
        (1 / 4 : ℝ) * ∑ i : Fin p, ∑ j : Fin p, ∑ k : Fin p, ∑ l : Fin p,
          V₄ i j k l * w.1 i * w.1 j * (w.2 : Matrix (Fin p) (Fin p) ℝ) k l) c d y =
      (1 / 4 : ℝ) * ∑ i : Fin p, ∑ j : Fin p, ∑ k : Fin p, ∑ l : Fin p,
        V₄ i j k l * y.1 i * y.1 j *
          ((1 / 2 : ℝ) * ((if k = c ∧ l = d then 1 else 0) +
            (if k = d ∧ l = c then 1 else 0))) := by
  rw [partial2_const_mul, partial2_sum4 _ fun i j k l ↦
    (((differentiable_coord1 i).const_mul _).fun_mul (differentiable_coord1 j)).fun_mul
      (differentiable_coord2 k l) y]
  refine congrArg ((1 / 4 : ℝ) * ·) ?_
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  have hd12 : DifferentiableAt ℝ (fun w : ParamSpace p ↦ V₄ i j k l * w.1 i * w.1 j) y :=
    (((differentiable_coord1 i).const_mul _).fun_mul (differentiable_coord1 j)) y
  rw [partial2_mul hd12 ((differentiable_coord2 k l) y),
    show partial2 (fun w : ParamSpace p ↦ V₄ i j k l * w.1 i * w.1 j) c d y = 0 from by
      rw [show (fun w : ParamSpace p ↦ V₄ i j k l * w.1 i * w.1 j) =
          fun w ↦ (V₄ i j k l * w.1 i) * w.1 j from rfl,
        partial2_mul ((differentiable_coord1 i).const_mul _ y) ((differentiable_coord1 j) y),
        partial2_const_mul, partial2_coord1, partial2_coord1]; ring,
    zero_mul, zero_add, partial2_coord2]

private lemma partial2_doubleBubble {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ}
    (hV₄ : IsSymm4Tensor V₄) (c d : Fin p) (y : ParamSpace p) :
    partial2 (fun w : ParamSpace p ↦
        (1 / 8 : ℝ) * ∑ i : Fin p, ∑ j : Fin p, ∑ k : Fin p, ∑ l : Fin p,
          V₄ i j k l * (w.2 : Matrix (Fin p) (Fin p) ℝ) i j *
            (w.2 : Matrix (Fin p) (Fin p) ℝ) k l) c d y =
      (1 / 4 : ℝ) * ∑ i : Fin p, ∑ j : Fin p,
        V₄ c d i j * (y.2 : Matrix (Fin p) (Fin p) ℝ) i j := by
  rw [partial2_const_mul, partial2_sum4 _ fun i j k l ↦
    ((differentiable_coord2 i j).const_mul _).fun_mul (differentiable_coord2 k l) y]
  have hterm (i j k l : Fin p) :
      partial2 (fun w : ParamSpace p ↦ V₄ i j k l *
          (w.2 : Matrix (Fin p) (Fin p) ℝ) i j * (w.2 : Matrix (Fin p) (Fin p) ℝ) k l) c d y =
        V₄ i j k l * ((1 / 2 : ℝ) * ((if i = c ∧ j = d then 1 else 0) +
            (if i = d ∧ j = c then 1 else 0))) * (y.2 : Matrix (Fin p) (Fin p) ℝ) k l +
          V₄ i j k l * (y.2 : Matrix (Fin p) (Fin p) ℝ) i j * ((1 / 2 : ℝ) *
            ((if k = c ∧ l = d then 1 else 0) + (if k = d ∧ l = c then 1 else 0))) := by
    have hmul : (fun w : ParamSpace p ↦ V₄ i j k l * (w.2 : Matrix (Fin p) (Fin p) ℝ) i j *
          (w.2 : Matrix (Fin p) (Fin p) ℝ) k l) =
        fun w ↦ (V₄ i j k l * (w.2 : Matrix (Fin p) (Fin p) ℝ) i j) *
          (w.2 : Matrix (Fin p) (Fin p) ℝ) k l := rfl
    rw [hmul, partial2_mul ((differentiable_coord2 i j).const_mul _ y)
      ((differentiable_coord2 k l) y), partial2_const_mul, partial2_coord2, partial2_coord2]
  simp_rw [hterm, Finset.sum_add_distrib]
  have hleft : (∑ i : Fin p, ∑ j : Fin p, ∑ k : Fin p, ∑ l : Fin p,
      V₄ i j k l * ((1 / 2 : ℝ) * ((if i = c ∧ j = d then 1 else 0) +
        (if i = d ∧ j = c then 1 else 0))) * (y.2 : Matrix (Fin p) (Fin p) ℝ) k l) =
      ∑ k : Fin p, ∑ l : Fin p, V₄ c d k l * (y.2 : Matrix (Fin p) (Fin p) ℝ) k l := by
    have hswap : (∑ i : Fin p, ∑ j : Fin p, ∑ k : Fin p, ∑ l : Fin p,
        V₄ i j k l * ((1 / 2 : ℝ) * ((if i = c ∧ j = d then 1 else 0) +
          (if i = d ∧ j = c then 1 else 0))) * (y.2 : Matrix (Fin p) (Fin p) ℝ) k l) =
        ∑ k : Fin p, ∑ l : Fin p, ∑ i : Fin p, ∑ j : Fin p,
          (V₄ i j k l * (y.2 : Matrix (Fin p) (Fin p) ℝ) k l) * ((1 / 2 : ℝ) *
            ((if i = c ∧ j = d then 1 else 0) + (if i = d ∧ j = c then 1 else 0))) := by
      have h1 : ∀ a : Fin p → Fin p → Fin p → Fin p → ℝ,
          (∑ i : Fin p, ∑ j : Fin p, ∑ k : Fin p, ∑ l : Fin p, a i j k l) =
            ∑ k : Fin p, ∑ l : Fin p, ∑ i : Fin p, ∑ j : Fin p, a i j k l := fun a ↦ by
        calc (∑ i, ∑ j, ∑ k, ∑ l, a i j k l)
            = ∑ i, ∑ k, ∑ j, ∑ l, a i j k l := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = ∑ i, ∑ k, ∑ l, ∑ j, a i j k l :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = ∑ k, ∑ i, ∑ l, ∑ j, a i j k l := Finset.sum_comm
          _ = ∑ k, ∑ l, ∑ i, ∑ j, a i j k l := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      rw [h1]
      exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hswap]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    exact sum2_symm_delta (fun i j ↦ by rw [hV₄.swap01 i j k l]) c d
  have hright : (∑ i : Fin p, ∑ j : Fin p, ∑ k : Fin p, ∑ l : Fin p,
      V₄ i j k l * (y.2 : Matrix (Fin p) (Fin p) ℝ) i j * ((1 / 2 : ℝ) *
        ((if k = c ∧ l = d then 1 else 0) + (if k = d ∧ l = c then 1 else 0)))) =
      ∑ i : Fin p, ∑ j : Fin p, V₄ c d i j * (y.2 : Matrix (Fin p) (Fin p) ℝ) i j := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have heq := sum2_symm_delta (f := fun k l ↦ V₄ i j k l *
      (y.2 : Matrix (Fin p) (Fin p) ℝ) i j) (fun k l ↦ by rw [hV₄.swap23 i j k l]) c d
    have hswap_ij : V₄ i j c d = V₄ c d i j := by
      rw [← hV₄.swap12 i j c d, ← hV₄.swap01 i c j d, ← hV₄.swap23 c i j d,
        ← hV₄.swap12 c i d j, hV₄.swap01 d c i j]
    calc (∑ k : Fin p, ∑ l : Fin p,
          V₄ i j k l * (y.2 : Matrix (Fin p) (Fin p) ℝ) i j * ((1 / 2 : ℝ) *
            ((if k = c ∧ l = d then 1 else 0) + (if k = d ∧ l = c then 1 else 0))))
        = (∑ k : Fin p, ∑ l : Fin p, (V₄ i j k l * (y.2 : Matrix (Fin p) (Fin p) ℝ) i j) *
            ((1 / 2 : ℝ) * ((if k = c ∧ l = d then 1 else 0) +
              (if k = d ∧ l = c then 1 else 0)))) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = V₄ i j c d * (y.2 : Matrix (Fin p) (Fin p) ℝ) i j := heq
      _ = V₄ c d i j * (y.2 : Matrix (Fin p) (Fin p) ℝ) i j := by rw [hswap_ij]
  rw [hleft, hright]
  ring

/-- First-order `ε`-derivative of `∂₂^{ab} ∂₂^{cd} Λ₂^{int}` at `ε = 0` (`3 ≤ k`, `Fig. 14` and
repaired `Eq. (47)` with factor `1 / 4`). -/
theorem deriv_coupling_partial2_partial2_Lambda2IntCoupled_zero {k : ℕ} (hk : 3 ≤ k) {N : ℝ}
    (hN : 0 < N) {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ} (hV₄ : IsSymm4Tensor V₄)
    {y₀ : ParamSpace p} (hy₀ : (y₀.2 : Matrix (Fin p) (Fin p) ℝ).PosDef)
    (a b c d : Fin p) :
    deriv (fun ε : ℝ ↦
        partial2 (partial2 (fun y ↦ Lambda2IntCoupled k N V₄ y₀ (ε, y)) c d) a b y₀) 0 =
      (1 / 4 : ℝ) * V₄ a b c d := by
  obtain ⟨V', hV'_open, hV'_mem, _, _, _, _, hint_cd, _, _⟩ :=
    exists_open_nhd_Lambda2IntCoupled (by omega : 2 ≤ k) hN V₄ hy₀
  have hcomm := deriv_slice_partial2_partial2_comm hV'_open
    (hint_cd.of_le (by exact_mod_cast hk)) hV'_mem a b c d
  have hpoly := eventuallyEq_deriv_coupling_Lambda2IntCoupled_poly (by omega : 2 ≤ k) hN hV₄ hy₀
  rw [hcomm, partial2_partial2_congr_of_eventuallyEq hpoly a b c d]
  have hdQ : Differentiable ℝ (fun y : ParamSpace p ↦ phi4Quartic V₄ y.1) :=
    (differentiable_phi4Quartic_field V₄).comp differentiable_fst
  have hev1 : partial2 (fun y : ParamSpace p ↦
        phi4Quartic V₄ y.1 +
          (1 / 4 : ℝ) * ∑ i : Fin p, ∑ j : Fin p, ∑ k' : Fin p, ∑ l : Fin p,
            V₄ i j k' l * y.1 i * y.1 j * (y.2 : Matrix (Fin p) (Fin p) ℝ) k' l +
          (1 / 8 : ℝ) * ∑ i : Fin p, ∑ j : Fin p, ∑ k' : Fin p, ∑ l : Fin p,
            V₄ i j k' l * (y.2 : Matrix (Fin p) (Fin p) ℝ) i j *
              (y.2 : Matrix (Fin p) (Fin p) ℝ) k' l) c d =
      fun y ↦
        (1 / 4 : ℝ) * ∑ i : Fin p, ∑ j : Fin p, ∑ k' : Fin p, ∑ l : Fin p,
          V₄ i j k' l * y.1 i * y.1 j * ((1 / 2 : ℝ) *
            ((if k' = c ∧ l = d then 1 else 0) + (if k' = d ∧ l = c then 1 else 0))) +
        (1 / 4 : ℝ) * ∑ i : Fin p, ∑ j : Fin p,
          V₄ c d i j * (y.2 : Matrix (Fin p) (Fin p) ℝ) i j := by
    ext y
    rw [partial2_add (F := fun w : ParamSpace p ↦ phi4Quartic V₄ w.1 +
          (1 / 4 : ℝ) * ∑ i : Fin p, ∑ j : Fin p, ∑ k' : Fin p, ∑ l : Fin p,
            V₄ i j k' l * w.1 i * w.1 j * (w.2 : Matrix (Fin p) (Fin p) ℝ) k' l)
        ((hdQ y).add (differentiable_tadpoleQuad V₄ y)) (differentiable_doubleBubble V₄ y),
      partial2_add (F := fun w : ParamSpace p ↦ phi4Quartic V₄ w.1)
        (hdQ y) (differentiable_tadpoleQuad V₄ y),
      partial2_fst_eq_zero (differentiable_phi4Quartic_field V₄ y.1) c d,
      zero_add, partial2_tadpoleQuad, partial2_doubleBubble hV₄]
  rw [hev1]
  have hdT1 : DifferentiableAt ℝ (fun y : ParamSpace p ↦
      (1 / 4 : ℝ) * ∑ i : Fin p, ∑ j : Fin p, ∑ k' : Fin p, ∑ l : Fin p,
        V₄ i j k' l * y.1 i * y.1 j * ((1 / 2 : ℝ) *
          ((if k' = c ∧ l = d then 1 else 0) + (if k' = d ∧ l = c then 1 else 0)))) y₀ :=
    (Differentiable.const_mul (Differentiable.fun_sum fun i _ ↦
      Differentiable.fun_sum fun j _ ↦ Differentiable.fun_sum fun k' _ ↦
        Differentiable.fun_sum fun l _ ↦
          ((((differentiable_coord1 i).const_mul _).fun_mul
            (differentiable_coord1 j)).mul_const _)) _) y₀
  have hdB1 : DifferentiableAt ℝ (fun y : ParamSpace p ↦
      (1 / 4 : ℝ) * ∑ i : Fin p, ∑ j : Fin p,
        V₄ c d i j * (y.2 : Matrix (Fin p) (Fin p) ℝ) i j) y₀ :=
    (Differentiable.const_mul (Differentiable.fun_sum fun i _ ↦
      Differentiable.fun_sum fun j _ ↦ (differentiable_coord2 i j).const_mul _) _) y₀
  have hdT1_field : DifferentiableAt ℝ (fun x : FieldSpace p ↦
      (1 / 4 : ℝ) * ∑ i : Fin p, ∑ j : Fin p, ∑ k' : Fin p, ∑ l : Fin p,
        V₄ i j k' l * x i * x j * ((1 / 2 : ℝ) *
          ((if k' = c ∧ l = d then 1 else 0) + (if k' = d ∧ l = c then 1 else 0)))) y₀.1 := by
    have hcoord (i : Fin p) : Differentiable ℝ (fun x : FieldSpace p ↦ x i) :=
      (EuclideanSpace.proj i : FieldSpace p →L[ℝ] ℝ).differentiable
    exact (Differentiable.const_mul (Differentiable.fun_sum fun i _ ↦
      Differentiable.fun_sum fun j _ ↦ Differentiable.fun_sum fun k' _ ↦
        Differentiable.fun_sum fun l _ ↦
          (((hcoord i).const_mul _).fun_mul (hcoord j)).mul_const _) _) y₀.1
  rw [partial2_add hdT1 hdB1, partial2_fst_eq_zero hdT1_field a b, zero_add]
  rw [partial2_const_mul, partial2_sum _ _ fun i _ ↦ DifferentiableAt.fun_sum fun j _ ↦
    ((differentiable_coord2 i j).const_mul _) y₀]
  have hinner : (∑ i : Fin p, partial2 (fun y ↦
      ∑ j : Fin p, V₄ c d i j * (y.2 : Matrix (Fin p) (Fin p) ℝ) i j) a b y₀) =
      ∑ i : Fin p, ∑ j : Fin p, V₄ c d i j * ((1 / 2 : ℝ) *
        ((if i = a ∧ j = b then 1 else 0) + (if i = b ∧ j = a then 1 else 0))) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [partial2_sum _ _ fun j _ ↦ ((differentiable_coord2 i j).const_mul _) y₀]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [partial2_const_mul, partial2_coord2]
  rw [hinner, sum2_symm_delta (fun i j ↦ by rw [hV₄.swap23 c d i j]) a b]
  have hswap : V₄ c d a b = V₄ a b c d := by
    rw [← hV₄.swap12 c d a b, ← hV₄.swap01 c a d b, ← hV₄.swap23 a c d b,
      ← hV₄.swap12 a c b d, hV₄.swap01 b a c d]
  rw [hswap]

private lemma partial1_coord_prod4 {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ}
    (hV₄ : IsSymm4Tensor V₄) (e : Fin p) (y : ParamSpace p) :
    partial1 (fun w : ParamSpace p ↦ phi4Quartic V₄ w.1) e y =
      (1 / 6 : ℝ) * ∑ i : Fin p, ∑ j : Fin p, ∑ k : Fin p,
        V₄ e i j k * y.1 i * y.1 j * y.1 k := by
  have heq : (fun w : ParamSpace p ↦ phi4Quartic V₄ w.1) =
      fun w ↦ (1 / 24 : ℝ) * ∑ i : Fin p, ∑ j : Fin p, ∑ k : Fin p, ∑ l : Fin p,
        V₄ i j k l * (w.1 i * w.1 j * w.1 k * w.1 l) := by
    ext w; rw [phi4Quartic_def]; congr 1
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [heq, partial1_const_mul, partial1_sum4 _ fun i j k l ↦
    ((((differentiable_coord1 i).fun_mul (differentiable_coord1 j)).fun_mul
      (differentiable_coord1 k)).fun_mul (differentiable_coord1 l)).const_mul _ y]
  have hterm (i j k l : Fin p) :
      partial1 (fun w : ParamSpace p ↦ V₄ i j k l * (w.1 i * w.1 j * w.1 k * w.1 l)) e y =
        V₄ i j k l *
          ((if i = e then 1 else 0) * y.1 j * y.1 k * y.1 l +
           y.1 i * (if j = e then 1 else 0) * y.1 k * y.1 l +
           y.1 i * y.1 j * (if k = e then 1 else 0) * y.1 l +
           y.1 i * y.1 j * y.1 k * (if l = e then 1 else 0)) := by
    rw [partial1_const_mul,
      partial1_mul ((((differentiable_coord1 i).fun_mul (differentiable_coord1 j)).fun_mul
        (differentiable_coord1 k)) y) ((differentiable_coord1 l) y),
      partial1_mul (((differentiable_coord1 i).fun_mul (differentiable_coord1 j)) y)
        ((differentiable_coord1 k) y),
      partial1_mul ((differentiable_coord1 i) y) ((differentiable_coord1 j) y)]
    simp only [partial1_coord1]
    ring
  simp_rw [hterm]
  have hs : (∑ i : Fin p, ∑ j : Fin p, ∑ k : Fin p, ∑ l : Fin p, V₄ i j k l *
      ((if i = e then 1 else 0) * y.1 j * y.1 k * y.1 l +
       y.1 i * (if j = e then 1 else 0) * y.1 k * y.1 l +
       y.1 i * y.1 j * (if k = e then 1 else 0) * y.1 l +
       y.1 i * y.1 j * y.1 k * (if l = e then 1 else 0))) =
      4 * ∑ i : Fin p, ∑ j : Fin p, ∑ k : Fin p, V₄ e i j k * y.1 i * y.1 j * y.1 k := by
    have h1 : (∑ i : Fin p, ∑ j : Fin p, ∑ k : Fin p, ∑ l : Fin p,
        V₄ i j k l * ((if i = e then 1 else 0) * y.1 j * y.1 k * y.1 l)) =
        ∑ i : Fin p, ∑ j : Fin p, ∑ k : Fin p, V₄ e i j k * y.1 i * y.1 j * y.1 k := by
      rw [Finset.sum_eq_single e (fun i _ hi ↦ by simp [hi])
        (fun he ↦ absurd (Finset.mem_univ e) he)]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦
        Finset.sum_congr rfl fun l _ ↦ by simp; ring
    have h2 : (∑ i : Fin p, ∑ j : Fin p, ∑ k : Fin p, ∑ l : Fin p,
        V₄ i j k l * (y.1 i * (if j = e then 1 else 0) * y.1 k * y.1 l)) =
        ∑ i : Fin p, ∑ j : Fin p, ∑ k : Fin p, V₄ e i j k * y.1 i * y.1 j * y.1 k := by
      rw [Finset.sum_comm, Finset.sum_eq_single e (fun j _ hj ↦ by simp [hj])
        (fun he ↦ absurd (Finset.mem_univ e) he)]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦
        Finset.sum_congr rfl fun l _ ↦ by simp [hV₄.swap01]; ring
    have h3 : (∑ i : Fin p, ∑ j : Fin p, ∑ k : Fin p, ∑ l : Fin p,
        V₄ i j k l * (y.1 i * y.1 j * (if k = e then 1 else 0) * y.1 l)) =
        ∑ i : Fin p, ∑ j : Fin p, ∑ k : Fin p, V₄ e i j k * y.1 i * y.1 j * y.1 k := by
      calc (∑ i, ∑ j, ∑ k, ∑ l, V₄ i j k l * (y.1 i * y.1 j * (if k = e then 1 else 0) * y.1 l))
          = ∑ i, ∑ k, ∑ j, ∑ l,
              V₄ i j k l * (y.1 i * y.1 j * (if k = e then 1 else 0) * y.1 l) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ k, ∑ i, ∑ j, ∑ l,
              V₄ i j k l * (y.1 i * y.1 j * (if k = e then 1 else 0) * y.1 l) := Finset.sum_comm
        _ = ∑ i, ∑ j, ∑ l, V₄ e i j l * y.1 i * y.1 j * y.1 l := by
            rw [Finset.sum_eq_single e (fun k _ hk ↦ by simp [hk])
              (fun he ↦ absurd (Finset.mem_univ e) he)]
            exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
              Finset.sum_congr rfl fun l _ ↦ by simp [hV₄.swap12, hV₄.swap01]; ring
    have h4 : (∑ i : Fin p, ∑ j : Fin p, ∑ k : Fin p, ∑ l : Fin p,
        V₄ i j k l * (y.1 i * y.1 j * y.1 k * (if l = e then 1 else 0))) =
        ∑ i : Fin p, ∑ j : Fin p, ∑ k : Fin p, V₄ e i j k * y.1 i * y.1 j * y.1 k := by
      have hswap : ∀ f : Fin p → Fin p → Fin p → Fin p → ℝ,
          (∑ i, ∑ j, ∑ k, ∑ l, f i j k l) = ∑ l, ∑ i, ∑ j, ∑ k, f i j k l := fun f ↦ by
        calc (∑ i, ∑ j, ∑ k, ∑ l, f i j k l)
            = ∑ i, ∑ j, ∑ l, ∑ k, f i j k l :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = ∑ i, ∑ l, ∑ j, ∑ k, f i j k l :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = ∑ l, ∑ i, ∑ j, ∑ k, f i j k l := Finset.sum_comm
      rw [hswap, Finset.sum_eq_single e (fun l _ hl ↦ by simp [hl])
        (fun he ↦ absurd (Finset.mem_univ e) he)]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [↓reduceIte, mul_one]
      have hs1 : V₄ i j k e = V₄ i j e k := (hV₄.swap23 i j k e).symm
      have hs2 : V₄ i j e k = V₄ i e j k := (hV₄.swap12 i j e k).symm
      have hs3 : V₄ i e j k = V₄ e i j k := (hV₄.swap01 i e j k).symm
      rw [hs1, hs2, hs3]
      ring
    simp_rw [mul_add, Finset.sum_add_distrib, h1, h2, h3, h4]
    ring
  rw [hs]; ring

private lemma partial1_tadpoleQuad {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ}
    (hV₄ : IsSymm4Tensor V₄) (e : Fin p) (y : ParamSpace p) :
    partial1 (fun w : ParamSpace p ↦
        (1 / 4 : ℝ) * ∑ i : Fin p, ∑ j : Fin p, ∑ k : Fin p, ∑ l : Fin p,
          V₄ i j k l * w.1 i * w.1 j * (w.2 : Matrix (Fin p) (Fin p) ℝ) k l) e y =
      (1 / 2 : ℝ) * ∑ j : Fin p, ∑ k : Fin p, ∑ l : Fin p,
        V₄ e j k l * y.1 j * (y.2 : Matrix (Fin p) (Fin p) ℝ) k l := by
  rw [partial1_const_mul, partial1_sum4 _ fun i j k l ↦
    (((differentiable_coord1 i).const_mul _).fun_mul (differentiable_coord1 j)).fun_mul
      (differentiable_coord2 k l) y]
  have hterm (i j k l : Fin p) :
      partial1 (fun w : ParamSpace p ↦
          V₄ i j k l * w.1 i * w.1 j * (w.2 : Matrix (Fin p) (Fin p) ℝ) k l) e y =
        V₄ i j k l * ((if i = e then 1 else 0) * y.1 j + y.1 i * (if j = e then 1 else 0)) *
          (y.2 : Matrix (Fin p) (Fin p) ℝ) k l := by
    have hd12 : DifferentiableAt ℝ (fun w : ParamSpace p ↦ V₄ i j k l * w.1 i * w.1 j) y :=
      (((differentiable_coord1 i).const_mul _).fun_mul (differentiable_coord1 j)) y
    rw [partial1_mul hd12 ((differentiable_coord2 k l) y), partial1_coord2, mul_zero, add_zero,
      show (fun w : ParamSpace p ↦ V₄ i j k l * w.1 i * w.1 j) =
        fun w ↦ (V₄ i j k l * w.1 i) * w.1 j from rfl,
      partial1_mul ((differentiable_coord1 i).const_mul _ y) ((differentiable_coord1 j) y),
      partial1_const_mul, partial1_coord1, partial1_coord1]
    ring
  simp_rw [hterm, mul_add, add_mul, Finset.sum_add_distrib]
  have h1 : (∑ i : Fin p, ∑ j : Fin p, ∑ k : Fin p, ∑ l : Fin p,
      V₄ i j k l * ((if i = e then 1 else 0) * y.1 j) * (y.2 : Matrix (Fin p) (Fin p) ℝ) k l) =
      ∑ j : Fin p, ∑ k : Fin p, ∑ l : Fin p,
        V₄ e j k l * y.1 j * (y.2 : Matrix (Fin p) (Fin p) ℝ) k l := by
    rw [Finset.sum_eq_single e (fun i _ hi ↦ by simp [hi])
      (fun he ↦ absurd (Finset.mem_univ e) he)]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦
      Finset.sum_congr rfl fun l _ ↦ by simp
  have h2 : (∑ i : Fin p, ∑ j : Fin p, ∑ k : Fin p, ∑ l : Fin p,
      V₄ i j k l * (y.1 i * (if j = e then 1 else 0)) * (y.2 : Matrix (Fin p) (Fin p) ℝ) k l) =
      ∑ j : Fin p, ∑ k : Fin p, ∑ l : Fin p,
        V₄ e j k l * y.1 j * (y.2 : Matrix (Fin p) (Fin p) ℝ) k l := by
    rw [Finset.sum_comm, Finset.sum_eq_single e (fun j _ hj ↦ by simp [hj])
      (fun he ↦ absurd (Finset.mem_univ e) he)]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦
      Finset.sum_congr rfl fun l _ ↦ by simp [hV₄.swap01]
  rw [h1, h2]; ring

private lemma partial1_cubic_fst (f : Fin p → Fin p → Fin p → ℝ) (hf01 : ∀ i j k, f j i k = f i j k)
    (hf12 : ∀ i j k, f i k j = f i j k) (g : Fin p) (y : ParamSpace p) :
    partial1 (fun w : ParamSpace p ↦
        ∑ i : Fin p, ∑ j : Fin p, ∑ k : Fin p, f i j k * w.1 i * w.1 j * w.1 k) g y =
      3 * ∑ j : Fin p, ∑ k : Fin p, f g j k * y.1 j * y.1 k := by
  have hd (i j k : Fin p) : DifferentiableAt ℝ
      (fun w : ParamSpace p ↦ f i j k * w.1 i * w.1 j * w.1 k) y :=
    ((((differentiable_coord1 i).const_mul _).fun_mul (differentiable_coord1 j)).fun_mul
      (differentiable_coord1 k)) y
  rw [partial1_sum _ _ fun i _ ↦ DifferentiableAt.fun_sum fun j _ ↦
    DifferentiableAt.fun_sum fun k _ ↦ hd i j k]
  have hp : ∀ i : Fin p, partial1 (fun w : ParamSpace p ↦
      ∑ j : Fin p, ∑ k : Fin p, f i j k * w.1 i * w.1 j * w.1 k) g y =
      ∑ j : Fin p, ∑ k : Fin p, f i j k *
        ((if i = g then 1 else 0) * y.1 j * y.1 k +
         y.1 i * (if j = g then 1 else 0) * y.1 k +
         y.1 i * y.1 j * (if k = g then 1 else 0)) := fun i ↦ by
    rw [partial1_sum _ _ fun j _ ↦ DifferentiableAt.fun_sum fun k _ ↦ hd i j k]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [partial1_sum _ _ fun k _ ↦ hd i j k]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [partial1_mul (((differentiable_coord1 i).const_mul _).fun_mul
        (differentiable_coord1 j) y) ((differentiable_coord1 k) y),
      show (fun w : ParamSpace p ↦ f i j k * w.1 i * w.1 j) =
        fun w ↦ (f i j k * w.1 i) * w.1 j from rfl,
      partial1_mul ((differentiable_coord1 i).const_mul _ y) ((differentiable_coord1 j) y),
      partial1_const_mul, partial1_coord1, partial1_coord1, partial1_coord1]
    ring
  simp_rw [hp, mul_add, Finset.sum_add_distrib]
  have h1 : (∑ i : Fin p, ∑ j : Fin p, ∑ k : Fin p,
      f i j k * ((if i = g then 1 else 0) * y.1 j * y.1 k)) =
      ∑ j : Fin p, ∑ k : Fin p, f g j k * y.1 j * y.1 k := by
    rw [Finset.sum_eq_single g (fun i _ hi ↦ by simp [hi])
      (fun hg ↦ absurd (Finset.mem_univ g) hg)]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by simp; ring
  have h2 : (∑ i : Fin p, ∑ j : Fin p, ∑ k : Fin p,
      f i j k * (y.1 i * (if j = g then 1 else 0) * y.1 k)) =
      ∑ j : Fin p, ∑ k : Fin p, f g j k * y.1 j * y.1 k := by
    rw [Finset.sum_comm, Finset.sum_eq_single g (fun j _ hj ↦ by simp [hj])
      (fun hg ↦ absurd (Finset.mem_univ g) hg)]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by
      simp [hf01]; ring
  have h3 : (∑ i : Fin p, ∑ j : Fin p, ∑ k : Fin p,
      f i j k * (y.1 i * y.1 j * (if k = g then 1 else 0))) =
      ∑ j : Fin p, ∑ k : Fin p, f g j k * y.1 j * y.1 k := by
    calc (∑ i, ∑ j, ∑ k, f i j k * (y.1 i * y.1 j * (if k = g then 1 else 0)))
        = ∑ i, ∑ k, ∑ j, f i j k * (y.1 i * y.1 j * (if k = g then 1 else 0)) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ k, ∑ i, ∑ j, f i j k * (y.1 i * y.1 j * (if k = g then 1 else 0)) := Finset.sum_comm
      _ = ∑ i, ∑ j, f g i j * y.1 i * y.1 j := by
          rw [Finset.sum_eq_single g (fun k _ hk ↦ by simp [hk])
            (fun hg ↦ absurd (Finset.mem_univ g) hg)]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [↓reduceIte, mul_one]
          have hs1 : f i j g = f i g j := hf12 i g j
          have hs2 : f i g j = f g i j := hf01 g i j
          rw [hs1, hs2]
          ring
  rw [h1, h2, h3]; ring

/-- First-order `ε`-derivative of `∂₁^e ∂₁^f ∂₁^g ∂₁^h Λ₂^{int}` at `ε = 0`
(`5 ≤ k`, `Fig. 17`). -/
theorem deriv_coupling_partial1_four_Lambda2IntCoupled_zero {k : ℕ} (hk : 5 ≤ k) {N : ℝ}
    (hN : 0 < N) {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ} (hV₄ : IsSymm4Tensor V₄)
    {y₀ : ParamSpace p} (hy₀ : (y₀.2 : Matrix (Fin p) (Fin p) ℝ).PosDef)
    (e f g h : Fin p) :
    deriv (fun ε : ℝ ↦ partial1 (partial1 (partial1 (partial1
        (fun y ↦ Lambda2IntCoupled k N V₄ y₀ (ε, y)) e) f) g) h y₀) 0 =
      V₄ e f g h := by
  obtain ⟨V', hV'_open, hV'_mem, _, _, _, _, hint_cd, _, _⟩ :=
    exists_open_nhd_Lambda2IntCoupled (by omega : 2 ≤ k) hN V₄ hy₀
  have hcomm := deriv_slice_partial1_four_comm hV'_open
    (hint_cd.of_le (by exact_mod_cast hk)) hV'_mem e f g h
  have hpoly := eventuallyEq_deriv_coupling_Lambda2IntCoupled_poly (by omega : 2 ≤ k) hN hV₄ hy₀
  rw [hcomm, partial1_four_congr_of_eventuallyEq hpoly e f g h]
  have hdQ : Differentiable ℝ (fun y : ParamSpace p ↦ phi4Quartic V₄ y.1) :=
    (differentiable_phi4Quartic_field V₄).comp differentiable_fst
  have hdB : Differentiable ℝ (fun y : ParamSpace p ↦
      (1 / 8 : ℝ) * ∑ a : Fin p, ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p,
        V₄ a b c d * (y.2 : Matrix (Fin p) (Fin p) ℝ) a b *
          (y.2 : Matrix (Fin p) (Fin p) ℝ) c d) := differentiable_doubleBubble V₄
  have hdB_snd (y : ParamSpace p) :
      partial1 (fun w : ParamSpace p ↦
        (1 / 8 : ℝ) * ∑ a : Fin p, ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p,
          V₄ a b c d * (w.2 : Matrix (Fin p) (Fin p) ℝ) a b *
            (w.2 : Matrix (Fin p) (Fin p) ℝ) c d) e y = 0 := by
    let g2 : SymMat p → ℝ := fun M ↦
      (1 / 8 : ℝ) * ∑ a : Fin p, ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p,
        V₄ a b c d * (M : Matrix (Fin p) (Fin p) ℝ) a b * (M : Matrix (Fin p) (Fin p) ℝ) c d
    have hg2 : DifferentiableAt ℝ g2 y.2 := by
      have hcoord (a b : Fin p) : Differentiable ℝ (fun M : SymMat p ↦
          (M : Matrix (Fin p) (Fin p) ℝ) a b) :=
        ({ toFun := fun M ↦ (M : Matrix (Fin p) (Fin p) ℝ) a b
           map_add' := fun _ _ ↦ rfl
           map_smul' := fun _ _ ↦ rfl
           cont := selfAdjoint.continuous_coe_apply a b } : SymMat p →L[ℝ] ℝ).differentiable
      exact (Differentiable.const_mul (Differentiable.fun_sum fun a _ ↦
        Differentiable.fun_sum fun b _ ↦ Differentiable.fun_sum fun c _ ↦
          Differentiable.fun_sum fun d _ ↦
            ((hcoord a b).const_mul _).fun_mul (hcoord c d)) _) y.2
    exact partial1_snd_eq_zero hg2 e
  have he1 : partial1 (fun w : ParamSpace p ↦
        phi4Quartic V₄ w.1 +
          (1 / 4 : ℝ) * ∑ a : Fin p, ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p,
            V₄ a b c d * w.1 a * w.1 b * (w.2 : Matrix (Fin p) (Fin p) ℝ) c d +
          (1 / 8 : ℝ) * ∑ a : Fin p, ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p,
            V₄ a b c d * (w.2 : Matrix (Fin p) (Fin p) ℝ) a b *
              (w.2 : Matrix (Fin p) (Fin p) ℝ) c d) e =
      fun w ↦
        (1 / 6 : ℝ) * ∑ i : Fin p, ∑ j : Fin p, ∑ k' : Fin p,
            V₄ e i j k' * w.1 i * w.1 j * w.1 k' +
          (1 / 2 : ℝ) * ∑ j : Fin p, ∑ k' : Fin p, ∑ l : Fin p,
            V₄ e j k' l * w.1 j * (w.2 : Matrix (Fin p) (Fin p) ℝ) k' l := by
    ext w
    rw [partial1_add (F := fun u : ParamSpace p ↦ phi4Quartic V₄ u.1 +
          (1 / 4 : ℝ) * ∑ a : Fin p, ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p,
            V₄ a b c d * u.1 a * u.1 b * (u.2 : Matrix (Fin p) (Fin p) ℝ) c d)
        ((hdQ w).add (differentiable_tadpoleQuad V₄ w)) (hdB w),
      partial1_add (F := fun u : ParamSpace p ↦ phi4Quartic V₄ u.1)
        (hdQ w) (differentiable_tadpoleQuad V₄ w),
      hdB_snd w, add_zero, partial1_coord_prod4 hV₄, partial1_tadpoleQuad hV₄]
  rw [he1]
  have hdC1 : Differentiable ℝ (fun w : ParamSpace p ↦
      (1 / 6 : ℝ) * ∑ i : Fin p, ∑ j : Fin p, ∑ k' : Fin p,
        V₄ e i j k' * w.1 i * w.1 j * w.1 k') :=
    Differentiable.const_mul (Differentiable.fun_sum fun i _ ↦
      Differentiable.fun_sum fun j _ ↦ Differentiable.fun_sum fun k' _ ↦
        ((((differentiable_coord1 i).const_mul _).fun_mul (differentiable_coord1 j)).fun_mul
          (differentiable_coord1 k'))) _
  have hdL1 : Differentiable ℝ (fun w : ParamSpace p ↦
      (1 / 2 : ℝ) * ∑ j : Fin p, ∑ k' : Fin p, ∑ l : Fin p,
        V₄ e j k' l * w.1 j * (w.2 : Matrix (Fin p) (Fin p) ℝ) k' l) :=
    Differentiable.const_mul (Differentiable.fun_sum fun j _ ↦
      Differentiable.fun_sum fun k' _ ↦ Differentiable.fun_sum fun l _ ↦
        ((differentiable_coord1 j).const_mul _).fun_mul (differentiable_coord2 k' l)) _
  have he2 : partial1 (fun w : ParamSpace p ↦
        (1 / 6 : ℝ) * ∑ i : Fin p, ∑ j : Fin p, ∑ k' : Fin p,
            V₄ e i j k' * w.1 i * w.1 j * w.1 k' +
          (1 / 2 : ℝ) * ∑ j : Fin p, ∑ k' : Fin p, ∑ l : Fin p,
            V₄ e j k' l * w.1 j * (w.2 : Matrix (Fin p) (Fin p) ℝ) k' l) f =
      fun w ↦
        (1 / 2 : ℝ) * ∑ j : Fin p, ∑ k' : Fin p, V₄ e f j k' * w.1 j * w.1 k' +
          (1 / 2 : ℝ) * ∑ k' : Fin p, ∑ l : Fin p,
            V₄ e f k' l * (w.2 : Matrix (Fin p) (Fin p) ℝ) k' l := by
    ext w
    rw [partial1_add (hdC1 w) (hdL1 w), partial1_const_mul,
      partial1_cubic_fst (V₄ e) (fun i j k' ↦ hV₄.swap12 e i j k')
        (fun i j k' ↦ hV₄.swap23 e i j k') f w,
      partial1_const_mul, partial1_sum _ _ fun j _ ↦ DifferentiableAt.fun_sum fun k' _ ↦
        DifferentiableAt.fun_sum fun l _ ↦
          (((differentiable_coord1 j).const_mul _).fun_mul (differentiable_coord2 k' l)) w]
    have hlin : (∑ j : Fin p, partial1 (fun w ↦ ∑ k' : Fin p, ∑ l : Fin p,
        V₄ e j k' l * w.1 j * (w.2 : Matrix (Fin p) (Fin p) ℝ) k' l) f w) =
        ∑ k' : Fin p, ∑ l : Fin p, V₄ e f k' l * (w.2 : Matrix (Fin p) (Fin p) ℝ) k' l := by
      have hpj (j : Fin p) : partial1 (fun w ↦ ∑ k' : Fin p, ∑ l : Fin p,
          V₄ e j k' l * w.1 j * (w.2 : Matrix (Fin p) (Fin p) ℝ) k' l) f w =
          ∑ k' : Fin p, ∑ l : Fin p,
            V₄ e j k' l * (if j = f then 1 else 0) * (w.2 : Matrix (Fin p) (Fin p) ℝ) k' l := by
        rw [partial1_sum _ _ fun k' _ ↦ DifferentiableAt.fun_sum fun l _ ↦
          (((differentiable_coord1 j).const_mul _).fun_mul (differentiable_coord2 k' l)) w]
        refine Finset.sum_congr rfl fun k' _ ↦ ?_
        rw [partial1_sum _ _ fun l _ ↦
          (((differentiable_coord1 j).const_mul _).fun_mul (differentiable_coord2 k' l)) w]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [partial1_mul ((differentiable_coord1 j).const_mul _ w) ((differentiable_coord2 k' l) w),
          partial1_coord2, mul_zero, add_zero, partial1_const_mul, partial1_coord1]
      simp_rw [hpj]
      rw [Finset.sum_eq_single f (fun j _ hj ↦ by simp [hj])
        (fun hf ↦ absurd (Finset.mem_univ f) hf)]
      simp
    rw [hlin]; ring
  rw [he2]
  have hdQ2 : Differentiable ℝ (fun w : ParamSpace p ↦
      (1 / 2 : ℝ) * ∑ j : Fin p, ∑ k' : Fin p, V₄ e f j k' * w.1 j * w.1 k') :=
    Differentiable.const_mul (Differentiable.fun_sum fun j _ ↦
      Differentiable.fun_sum fun k' _ ↦
        ((differentiable_coord1 j).const_mul _).fun_mul (differentiable_coord1 k')) _
  have hdC2 (w : ParamSpace p) :
      partial1 (fun u : ParamSpace p ↦ (1 / 2 : ℝ) * ∑ k' : Fin p, ∑ l : Fin p,
        V₄ e f k' l * (u.2 : Matrix (Fin p) (Fin p) ℝ) k' l) g w = 0 := by
    let g3 : SymMat p → ℝ := fun M ↦
      (1 / 2 : ℝ) * ∑ k' : Fin p, ∑ l : Fin p, V₄ e f k' l * (M : Matrix (Fin p) (Fin p) ℝ) k' l
    have hg3 : DifferentiableAt ℝ g3 w.2 := by
      have hcoord (a b : Fin p) : Differentiable ℝ (fun M : SymMat p ↦
          (M : Matrix (Fin p) (Fin p) ℝ) a b) :=
        ({ toFun := fun M ↦ (M : Matrix (Fin p) (Fin p) ℝ) a b
           map_add' := fun _ _ ↦ rfl
           map_smul' := fun _ _ ↦ rfl
           cont := selfAdjoint.continuous_coe_apply a b } : SymMat p →L[ℝ] ℝ).differentiable
      exact (Differentiable.const_mul (Differentiable.fun_sum fun k' _ ↦
        Differentiable.fun_sum fun l _ ↦ (hcoord k' l).const_mul _) _) w.2
    exact partial1_snd_eq_zero hg3 g
  have he3 : partial1 (fun w : ParamSpace p ↦
        (1 / 2 : ℝ) * ∑ j : Fin p, ∑ k' : Fin p, V₄ e f j k' * w.1 j * w.1 k' +
          (1 / 2 : ℝ) * ∑ k' : Fin p, ∑ l : Fin p,
            V₄ e f k' l * (w.2 : Matrix (Fin p) (Fin p) ℝ) k' l) g =
      fun w ↦ ∑ k' : Fin p, V₄ e f g k' * w.1 k' := by
    ext w
    have hdC2' : DifferentiableAt ℝ (fun u : ParamSpace p ↦ (1 / 2 : ℝ) *
        ∑ k' : Fin p, ∑ l : Fin p, V₄ e f k' l * (u.2 : Matrix (Fin p) (Fin p) ℝ) k' l) w :=
      (Differentiable.const_mul (Differentiable.fun_sum fun k' _ ↦
        Differentiable.fun_sum fun l _ ↦ (differentiable_coord2 k' l).const_mul _) _) w
    rw [partial1_add (hdQ2 w) hdC2', hdC2 w, add_zero, partial1_const_mul,
      partial1_sum _ _ fun j _ ↦ DifferentiableAt.fun_sum fun k' _ ↦
        (((differentiable_coord1 j).const_mul _).fun_mul (differentiable_coord1 k')) w]
    have hpj (j : Fin p) : partial1 (fun u : ParamSpace p ↦
        ∑ k' : Fin p, V₄ e f j k' * u.1 j * u.1 k') g w =
        ∑ k' : Fin p, V₄ e f j k' * ((if j = g then 1 else 0) * w.1 k' +
          w.1 j * (if k' = g then 1 else 0)) := by
      rw [partial1_sum _ _ fun k' _ ↦
        (((differentiable_coord1 j).const_mul _).fun_mul (differentiable_coord1 k')) w]
      refine Finset.sum_congr rfl fun k' _ ↦ ?_
      rw [partial1_mul ((differentiable_coord1 j).const_mul _ w) ((differentiable_coord1 k') w),
        partial1_const_mul, partial1_coord1, partial1_coord1]
      ring
    simp_rw [hpj, mul_add, Finset.sum_add_distrib]
    have h1 : (∑ j : Fin p, ∑ k' : Fin p, V₄ e f j k' * ((if j = g then 1 else 0) * w.1 k')) =
        ∑ k' : Fin p, V₄ e f g k' * w.1 k' := by
      rw [Finset.sum_eq_single g (fun j _ hj ↦ by simp [hj])
        (fun hg ↦ absurd (Finset.mem_univ g) hg)]
      exact Finset.sum_congr rfl fun k' _ ↦ by simp
    have h2 : (∑ j : Fin p, ∑ k' : Fin p, V₄ e f j k' * (w.1 j * (if k' = g then 1 else 0))) =
        ∑ k' : Fin p, V₄ e f g k' * w.1 k' := by
      rw [Finset.sum_comm, Finset.sum_eq_single g (fun k' _ hk' ↦ by simp [hk'])
        (fun hg ↦ absurd (Finset.mem_univ g) hg)]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [hV₄.swap23]
    rw [h1, h2]; ring
  rw [he3, partial1_sum _ _ fun k' _ ↦ ((differentiable_coord1 k').const_mul _) y₀]
  simp_rw [partial1_const_mul, partial1_coord1]
  rw [Finset.sum_eq_single h (fun k' _ hk' ↦ by simp [hk'])
    (fun hh ↦ absurd (Finset.mem_univ h) hh)]
  simp

end FirstOrderLuttingerWard

/-! ### 4. Second-Order `∂₂² Λ₂^{int}` (`4 ≤ k`, `Fig. 15`) -/

section SecondOrderWatermelon

variable {p : ℕ}

private def symEntryL (p : ℕ) (e f : Fin p) : ParamSpace p →L[ℝ] ℝ :=
  { toFun := fun z ↦ (z.2 : Matrix (Fin p) (Fin p) ℝ) e f
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl
    cont := (selfAdjoint.continuous_coe_apply e f).comp continuous_snd }

private lemma IsSymm4Tensor.swap02 {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ}
    (h : IsSymm4Tensor V₄) (a b c d : Fin p) : V₄ c b a d = V₄ a b c d := by
  rw [h.swap01 b c a d, ← h.swap12 b c a d, h.swap01 a b c d]

private lemma IsSymm4Tensor.swap13 {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ}
    (h : IsSymm4Tensor V₄) (a b c d : Fin p) : V₄ a d c b = V₄ a b c d := by
  rw [h.swap12 a c d b, h.swap23 a c b d, h.swap12 a b c d]

private lemma IsSymm4Tensor.swap03 {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ}
    (h : IsSymm4Tensor V₄) (a b c d : Fin p) : V₄ d b c a = V₄ a b c d := by
  rw [h.swap01 b d c a, h.swap13 b a c d, h.swap01 a b c d]

private lemma partial2_mul_const {F : ParamSpace p → ℝ} {z : ParamSpace p}
    (c : ℝ) (a b : Fin p) :
    partial2 (fun w ↦ F w * c) a b z = partial2 F a b z * c := by
  simpa [mul_comm] using partial2_const_mul c F a b z

private lemma sum2_delta (f : Fin p → Fin p → ℝ) (c d : Fin p) :
    (∑ i : Fin p, ∑ j : Fin p, f i j * ((1 / 2 : ℝ) *
      ((if i = c ∧ j = d then 1 else 0) + (if i = d ∧ j = c then 1 else 0)))) =
      (1 / 2 : ℝ) * (f c d + f d c) := by
  simp only [mul_add, Finset.sum_add_distrib]
  have h1 : (∑ i : Fin p, ∑ j : Fin p,
      f i j * ((1 / 2 : ℝ) * (if i = c ∧ j = d then 1 else 0))) = (1 / 2 : ℝ) * f c d := by
    rw [Finset.sum_eq_single c (fun i _ hi ↦ Finset.sum_eq_zero fun j _ ↦ by simp [hi])
      (fun hc ↦ absurd (Finset.mem_univ c) hc),
      Finset.sum_eq_single d (fun j _ hj ↦ by simp [hj])
      (fun hd ↦ absurd (Finset.mem_univ d) hd)]
    simp [mul_comm]
  have h2 : (∑ i : Fin p, ∑ j : Fin p,
      f i j * ((1 / 2 : ℝ) * (if i = d ∧ j = c then 1 else 0))) = (1 / 2 : ℝ) * f d c := by
    rw [Finset.sum_eq_single d (fun i _ hi ↦ Finset.sum_eq_zero fun j _ ↦ by simp [hi])
      (fun hd ↦ absurd (Finset.mem_univ d) hd),
      Finset.sum_eq_single c (fun j _ hj ↦ by simp [hj])
      (fun hc ↦ absurd (Finset.mem_univ c) hc)]
    simp [mul_comm]
  rw [h1, h2]

private lemma sum4_swap01 {α : Type*} [AddCommMonoid α] (F : Fin p → Fin p → Fin p → Fin p → α) :
    (∑ a : Fin p, ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p, F a b c d) =
      ∑ a : Fin p, ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p, F b a c d :=
  Finset.sum_comm

private lemma sum4_swap12 {α : Type*} [AddCommMonoid α] (F : Fin p → Fin p → Fin p → Fin p → α) :
    (∑ a : Fin p, ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p, F a b c d) =
      ∑ a : Fin p, ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p, F a c b d :=
  Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

private lemma sum4_swap23 {α : Type*} [AddCommMonoid α] (F : Fin p → Fin p → Fin p → Fin p → α) :
    (∑ a : Fin p, ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p, F a b c d) =
      ∑ a : Fin p, ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p, F a b d c :=
  Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

private lemma sum4_swap02 {α : Type*} [AddCommMonoid α] (F : Fin p → Fin p → Fin p → Fin p → α) :
    (∑ a : Fin p, ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p, F a b c d) =
      ∑ a : Fin p, ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p, F c b a d := by
  rw [sum4_swap01, sum4_swap12, sum4_swap01]

private lemma sum4_swap03 {α : Type*} [AddCommMonoid α] (F : Fin p → Fin p → Fin p → Fin p → α) :
    (∑ a : Fin p, ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p, F a b c d) =
      ∑ a : Fin p, ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p, F d b c a := by
  rw [sum4_swap02, sum4_swap23, sum4_swap02]

private lemma sum3_swap01 {α : Type*} [AddCommMonoid α] (F : Fin p → Fin p → Fin p → α) :
    (∑ a : Fin p, ∑ b : Fin p, ∑ c : Fin p, F a b c) =
      ∑ a : Fin p, ∑ b : Fin p, ∑ c : Fin p, F b a c :=
  Finset.sum_comm

private lemma sum3_swap02 {α : Type*} [AddCommMonoid α] (F : Fin p → Fin p → Fin p → α) :
    (∑ a : Fin p, ∑ b : Fin p, ∑ c : Fin p, F a b c) =
      ∑ a : Fin p, ∑ b : Fin p, ∑ c : Fin p, F c b a := by
  calc (∑ a, ∑ b, ∑ c, F a b c)
      = ∑ a, ∑ c, ∑ b, F a b c := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, F a b c := Finset.sum_comm
    _ = ∑ c, ∑ b, ∑ a, F a b c := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

private lemma sum_push3 {α : Type*} [AddCommMonoid α] (F : Fin p → Fin p → Fin p → Fin p → α) :
    (∑ a : Fin p, ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p, F a b c d) =
      ∑ d : Fin p, ∑ a : Fin p, ∑ b : Fin p, ∑ c : Fin p, F a b c d := by
  calc (∑ a, ∑ b, ∑ c, ∑ d, F a b c d)
      = ∑ a, ∑ b, ∑ d, ∑ c, F a b c d :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ a, ∑ d, ∑ b, ∑ c, F a b c d := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ d, ∑ a, ∑ b, ∑ c, F a b c d := Finset.sum_comm

private lemma sum3_swap {α : Type*} [AddCommMonoid α]
    (F : Fin p → Fin p → Fin p → Fin p → Fin p → Fin p → α) :
    (∑ a : Fin p, ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p, ∑ e : Fin p, ∑ f : Fin p,
        F a b c d e f) =
      ∑ d : Fin p, ∑ e : Fin p, ∑ f : Fin p, ∑ a : Fin p, ∑ b : Fin p, ∑ c : Fin p,
        F a b c d e f := by
  calc (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f, F a b c d e f)
      = ∑ d, ∑ a, ∑ b, ∑ c, ∑ e, ∑ f, F a b c d e f :=
        sum_push3 (fun a b c d ↦ ∑ e, ∑ f, F a b c d e f)
    _ = ∑ d, ∑ e, ∑ a, ∑ b, ∑ c, ∑ f, F a b c d e f :=
        Finset.sum_congr rfl fun d _ ↦ sum_push3 (fun a b c e ↦ ∑ f, F a b c d e f)
    _ = ∑ d, ∑ e, ∑ f, ∑ a, ∑ b, ∑ c, F a b c d e f :=
        Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun e _ ↦
          sum_push3 (fun a b c f ↦ F a b c d e f)

private lemma sum2_swap2 {α : Type*} [AddCommMonoid α]
    (F : Fin p → Fin p → Fin p → Fin p → α) :
    (∑ a : Fin p, ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p, F a b c d) =
      ∑ c : Fin p, ∑ d : Fin p, ∑ a : Fin p, ∑ b : Fin p, F a b c d := by
  calc (∑ a, ∑ b, ∑ c, ∑ d, F a b c d)
      = ∑ a, ∑ c, ∑ b, ∑ d, F a b c d := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ a, ∑ c, ∑ d, ∑ b, F a b c d :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ d, ∑ b, F a b c d := Finset.sum_comm
    _ = ∑ c, ∑ d, ∑ a, ∑ b, F a b c d := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

private lemma partial2_sum3 {ι : Type*} [Fintype ι] (F : ι → ι → ι → ParamSpace p → ℝ)
    {y : ParamSpace p} (hF : ∀ i j k, DifferentiableAt ℝ (F i j k) y) (a b : Fin p) :
    partial2 (fun w ↦ ∑ i : ι, ∑ j : ι, ∑ k : ι, F i j k w) a b y =
      ∑ i : ι, ∑ j : ι, ∑ k : ι, partial2 (F i j k) a b y := by
  rw [partial2_sum _ _ fun i _ ↦ DifferentiableAt.fun_sum fun j _ ↦
    DifferentiableAt.fun_sum fun k _ ↦ hF i j k]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [partial2_sum _ _ fun j _ ↦ DifferentiableAt.fun_sum fun k _ ↦ hF i j k]
  exact Finset.sum_congr rfl fun j _ ↦ partial2_sum _ _ (fun k _ ↦ hF i j k) a b

private def watermelonTerm (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ) (y : ParamSpace p) : ℝ :=
  (1 / 48 : ℝ) * ∑ e₁ : Fin p, ∑ e₂ : Fin p, ∑ e₃ : Fin p, ∑ e₄ : Fin p,
    ∑ f₁ : Fin p, ∑ f₂ : Fin p, ∑ f₃ : Fin p, ∑ f₄ : Fin p,
      V₄ e₁ e₂ e₃ e₄ * (y.2 : Matrix (Fin p) (Fin p) ℝ) e₁ f₁ *
        (y.2 : Matrix (Fin p) (Fin p) ℝ) e₂ f₂ * (y.2 : Matrix (Fin p) (Fin p) ℝ) e₃ f₃ *
        (y.2 : Matrix (Fin p) (Fin p) ℝ) e₄ f₄ * V₄ f₁ f₂ f₃ f₄

private lemma contDiffAt_watermelonTerm (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ)
    (z : ParamSpace p) :
    ContDiffAt ℝ 2 (watermelonTerm V₄) z := by
  have hc (e f : Fin p) : ContDiff ℝ 2 (symEntryL p e f) := (symEntryL p e f).contDiff
  have hcd : ContDiff ℝ 2 (watermelonTerm V₄) :=
    contDiff_const.mul (ContDiff.sum fun e₁ _ ↦ ContDiff.sum fun e₂ _ ↦
      ContDiff.sum fun e₃ _ ↦ ContDiff.sum fun e₄ _ ↦ ContDiff.sum fun f₁ _ ↦
        ContDiff.sum fun f₂ _ ↦ ContDiff.sum fun f₃ _ ↦ ContDiff.sum fun f₄ _ ↦
          (((((contDiff_const.mul (hc e₁ f₁)).mul (hc e₂ f₂)).mul (hc e₃ f₃)).mul
            (hc e₄ f₄)).mul contDiff_const))
  exact hcd.contDiffAt

private lemma watermelon_slot1_collapse (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ)
    (c d : Fin p) (y : ParamSpace p) :
    (∑ e₁ : Fin p, ∑ e₂ : Fin p, ∑ e₃ : Fin p, ∑ e₄ : Fin p,
      ∑ f₁ : Fin p, ∑ f₂ : Fin p, ∑ f₃ : Fin p, ∑ f₄ : Fin p,
        V₄ e₁ e₂ e₃ e₄ * V₄ f₁ f₂ f₃ f₄ *
          (((1 / 2 : ℝ) * ((if e₁ = c ∧ f₁ = d then 1 else 0) +
              (if e₁ = d ∧ f₁ = c then 1 else 0))) *
            (y.2 : Matrix (Fin p) (Fin p) ℝ) e₂ f₂ *
            (y.2 : Matrix (Fin p) (Fin p) ℝ) e₃ f₃ *
            (y.2 : Matrix (Fin p) (Fin p) ℝ) e₄ f₄)) =
      ∑ e₂ : Fin p, ∑ e₃ : Fin p, ∑ e₄ : Fin p,
        ∑ f₂ : Fin p, ∑ f₃ : Fin p, ∑ f₄ : Fin p,
          V₄ c e₂ e₃ e₄ * V₄ d f₂ f₃ f₄ *
            (y.2 : Matrix (Fin p) (Fin p) ℝ) e₂ f₂ *
            (y.2 : Matrix (Fin p) (Fin p) ℝ) e₃ f₃ *
            (y.2 : Matrix (Fin p) (Fin p) ℝ) e₄ f₄ := by
  let S (x z : Fin p) : ℝ :=
    ∑ e₂ : Fin p, ∑ e₃ : Fin p, ∑ e₄ : Fin p, ∑ f₂ : Fin p, ∑ f₃ : Fin p, ∑ f₄ : Fin p,
      V₄ x e₂ e₃ e₄ * V₄ z f₂ f₃ f₄ * (y.2 : Matrix (Fin p) (Fin p) ℝ) e₂ f₂ *
        (y.2 : Matrix (Fin p) (Fin p) ℝ) e₃ f₃ * (y.2 : Matrix (Fin p) (Fin p) ℝ) e₄ f₄
  have hpush : (∑ e₁ : Fin p, ∑ e₂ : Fin p, ∑ e₃ : Fin p, ∑ e₄ : Fin p,
      ∑ f₁ : Fin p, ∑ f₂ : Fin p, ∑ f₃ : Fin p, ∑ f₄ : Fin p,
        V₄ e₁ e₂ e₃ e₄ * V₄ f₁ f₂ f₃ f₄ *
          (((1 / 2 : ℝ) * ((if e₁ = c ∧ f₁ = d then 1 else 0) +
              (if e₁ = d ∧ f₁ = c then 1 else 0))) *
            (y.2 : Matrix (Fin p) (Fin p) ℝ) e₂ f₂ *
            (y.2 : Matrix (Fin p) (Fin p) ℝ) e₃ f₃ *
            (y.2 : Matrix (Fin p) (Fin p) ℝ) e₄ f₄)) =
      ∑ e₁ : Fin p, ∑ f₁ : Fin p, S e₁ f₁ * ((1 / 2 : ℝ) *
        ((if e₁ = c ∧ f₁ = d then 1 else 0) + (if e₁ = d ∧ f₁ = c then 1 else 0))) := by
    refine Finset.sum_congr rfl fun e₁ _ ↦ ?_
    rw [sum_push3 (fun e₂ e₃ e₄ f₁ ↦ ∑ f₂ : Fin p, ∑ f₃ : Fin p, ∑ f₄ : Fin p,
      V₄ e₁ e₂ e₃ e₄ * V₄ f₁ f₂ f₃ f₄ * (((1 / 2 : ℝ) * ((if e₁ = c ∧ f₁ = d then 1 else 0) +
        (if e₁ = d ∧ f₁ = c then 1 else 0))) * (y.2 : Matrix (Fin p) (Fin p) ℝ) e₂ f₂ *
        (y.2 : Matrix (Fin p) (Fin p) ℝ) e₃ f₃ * (y.2 : Matrix (Fin p) (Fin p) ℝ) e₄ f₄))]
    refine Finset.sum_congr rfl fun f₁ _ ↦ ?_
    dsimp only [S]
    simp_rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hsym : S d c = S c d := by
    dsimp only [S]
    rw [sum3_swap]
    refine Finset.sum_congr rfl fun f₂ _ ↦ Finset.sum_congr rfl fun f₃ _ ↦
      Finset.sum_congr rfl fun f₄ _ ↦ Finset.sum_congr rfl fun e₂ _ ↦
        Finset.sum_congr rfl fun e₃ _ ↦ Finset.sum_congr rfl fun e₄ _ ↦ ?_
    rw [selfAdjoint.coe_apply_comm y.2 e₂ f₂, selfAdjoint.coe_apply_comm y.2 e₃ f₃,
      selfAdjoint.coe_apply_comm y.2 e₄ f₄]
    ring
  rw [hpush, sum2_delta, hsym]
  dsimp only [S]; ring

private lemma partial2_watermelonTerm {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ}
    (hV₄ : IsSymm4Tensor V₄) (c d : Fin p) (y : ParamSpace p) :
    partial2 (watermelonTerm V₄) c d y =
      (1 / 12 : ℝ) * ∑ e₂ : Fin p, ∑ e₃ : Fin p, ∑ e₄ : Fin p,
        ∑ f₂ : Fin p, ∑ f₃ : Fin p, ∑ f₄ : Fin p,
          V₄ c e₂ e₃ e₄ * V₄ d f₂ f₃ f₄ *
            (y.2 : Matrix (Fin p) (Fin p) ℝ) e₂ f₂ *
            (y.2 : Matrix (Fin p) (Fin p) ℝ) e₃ f₃ *
            (y.2 : Matrix (Fin p) (Fin p) ℝ) e₄ f₄ := by
  let G (w : ParamSpace p) (i j : Fin p) : ℝ := (w.2 : Matrix (Fin p) (Fin p) ℝ) i j
  have hd (e₁ e₂ e₃ e₄ f₁ f₂ f₃ f₄ : Fin p) : DifferentiableAt ℝ (fun w : ParamSpace p ↦
      V₄ e₁ e₂ e₃ e₄ * G w e₁ f₁ * G w e₂ f₂ * G w e₃ f₃ * G w e₄ f₄ * V₄ f₁ f₂ f₃ f₄) y :=
    ((((((differentiable_coord2 e₁ f₁).const_mul _).fun_mul
      (differentiable_coord2 e₂ f₂)).fun_mul (differentiable_coord2 e₃ f₃)).fun_mul
      (differentiable_coord2 e₄ f₄)).mul_const _) y
  change partial2 (fun w ↦ (1 / 48 : ℝ) *
    ∑ e₁ : Fin p, ∑ e₂ : Fin p, ∑ e₃ : Fin p, ∑ e₄ : Fin p,
      ∑ f₁ : Fin p, ∑ f₂ : Fin p, ∑ f₃ : Fin p, ∑ f₄ : Fin p,
        V₄ e₁ e₂ e₃ e₄ * G w e₁ f₁ * G w e₂ f₂ * G w e₃ f₃ * G w e₄ f₄ * V₄ f₁ f₂ f₃ f₄) c d y = _
  rw [partial2_const_mul, partial2_sum4 _ fun e₁ e₂ e₃ e₄ ↦
    DifferentiableAt.fun_sum fun f₁ _ ↦ DifferentiableAt.fun_sum fun f₂ _ ↦
      DifferentiableAt.fun_sum fun f₃ _ ↦ DifferentiableAt.fun_sum fun f₄ _ ↦
        hd e₁ e₂ e₃ e₄ f₁ f₂ f₃ f₄]
  have hinner : (∑ e₁ : Fin p, ∑ e₂ : Fin p, ∑ e₃ : Fin p, ∑ e₄ : Fin p,
      partial2 (fun w ↦ ∑ f₁ : Fin p, ∑ f₂ : Fin p, ∑ f₃ : Fin p, ∑ f₄ : Fin p,
        V₄ e₁ e₂ e₃ e₄ * G w e₁ f₁ * G w e₂ f₂ * G w e₃ f₃ * G w e₄ f₄ * V₄ f₁ f₂ f₃ f₄)
        c d y) =
      ∑ e₁ : Fin p, ∑ e₂ : Fin p, ∑ e₃ : Fin p, ∑ e₄ : Fin p,
        ∑ f₁ : Fin p, ∑ f₂ : Fin p, ∑ f₃ : Fin p, ∑ f₄ : Fin p,
          partial2 (fun w ↦ V₄ e₁ e₂ e₃ e₄ * G w e₁ f₁ * G w e₂ f₂ * G w e₃ f₃ * G w e₄ f₄ *
            V₄ f₁ f₂ f₃ f₄) c d y :=
    Finset.sum_congr rfl fun e₁ _ ↦ Finset.sum_congr rfl fun e₂ _ ↦
      Finset.sum_congr rfl fun e₃ _ ↦ Finset.sum_congr rfl fun e₄ _ ↦
        partial2_sum4 _ (fun f₁ f₂ f₃ f₄ ↦ hd e₁ e₂ e₃ e₄ f₁ f₂ f₃ f₄) c d
  let δ (i j : Fin p) : ℝ :=
    (1 / 2 : ℝ) * ((if i = c ∧ j = d then 1 else 0) + (if i = d ∧ j = c then 1 else 0))
  have hterm (e₁ e₂ e₃ e₄ f₁ f₂ f₃ f₄ : Fin p) :
      partial2 (fun w ↦ V₄ e₁ e₂ e₃ e₄ * G w e₁ f₁ * G w e₂ f₂ * G w e₃ f₃ * G w e₄ f₄ *
          V₄ f₁ f₂ f₃ f₄) c d y =
        (V₄ e₁ e₂ e₃ e₄ * V₄ f₁ f₂ f₃ f₄) * (δ e₁ f₁ * G y e₂ f₂ * G y e₃ f₃ * G y e₄ f₄) +
        (V₄ e₁ e₂ e₃ e₄ * V₄ f₁ f₂ f₃ f₄) * (G y e₁ f₁ * δ e₂ f₂ * G y e₃ f₃ * G y e₄ f₄) +
        (V₄ e₁ e₂ e₃ e₄ * V₄ f₁ f₂ f₃ f₄) * (G y e₁ f₁ * G y e₂ f₂ * δ e₃ f₃ * G y e₄ f₄) +
        (V₄ e₁ e₂ e₃ e₄ * V₄ f₁ f₂ f₃ f₄) * (G y e₁ f₁ * G y e₂ f₂ * G y e₃ f₃ * δ e₄ f₄) := by
    rw [partial2_mul_const _ c d,
      partial2_mul ((((differentiable_coord2 e₁ f₁).const_mul _).fun_mul
          (differentiable_coord2 e₂ f₂)).fun_mul (differentiable_coord2 e₃ f₃) y)
        ((differentiable_coord2 e₄ f₄) y),
      partial2_mul (((differentiable_coord2 e₁ f₁).const_mul _).fun_mul
          (differentiable_coord2 e₂ f₂) y) ((differentiable_coord2 e₃ f₃) y),
      partial2_mul ((differentiable_coord2 e₁ f₁).const_mul _ y) ((differentiable_coord2 e₂ f₂) y),
      partial2_const_mul]
    simp only [G, δ, partial2_coord2]
    ring
  rw [hinner]
  simp_rw [hterm, Finset.sum_add_distrib]
  have h1 := watermelon_slot1_collapse V₄ c d y
  have h2 : (∑ e₁ : Fin p, ∑ e₂ : Fin p, ∑ e₃ : Fin p, ∑ e₄ : Fin p,
      ∑ f₁ : Fin p, ∑ f₂ : Fin p, ∑ f₃ : Fin p, ∑ f₄ : Fin p,
        (V₄ e₁ e₂ e₃ e₄ * V₄ f₁ f₂ f₃ f₄) * (G y e₁ f₁ * δ e₂ f₂ * G y e₃ f₃ * G y e₄ f₄)) =
      ∑ e₂ : Fin p, ∑ e₃ : Fin p, ∑ e₄ : Fin p,
        ∑ f₂ : Fin p, ∑ f₃ : Fin p, ∑ f₄ : Fin p,
          V₄ c e₂ e₃ e₄ * V₄ d f₂ f₃ f₄ * G y e₂ f₂ * G y e₃ f₃ * G y e₄ f₄ := by
    rw [sum4_swap01]
    refine (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ sum4_swap01 _).trans ?_
    have heq2 : ∀ e₁ e₂ e₃ e₄ f₁ f₂ f₃ f₄ : Fin p,
        (V₄ e₂ e₁ e₃ e₄ * V₄ f₂ f₁ f₃ f₄) * (G y e₂ f₂ * δ e₁ f₁ * G y e₃ f₃ * G y e₄ f₄) =
          (V₄ e₁ e₂ e₃ e₄ * V₄ f₁ f₂ f₃ f₄) * (δ e₁ f₁ * G y e₂ f₂ * G y e₃ f₃ * G y e₄ f₄) :=
      fun e₁ e₂ e₃ e₄ f₁ f₂ f₃ f₄ ↦ by
        rw [hV₄.swap01 e₁ e₂ e₃ e₄, hV₄.swap01 f₁ f₂ f₃ f₄]; ring
    simp_rw [heq2]
    exact h1
  have h3 : (∑ e₁ : Fin p, ∑ e₂ : Fin p, ∑ e₃ : Fin p, ∑ e₄ : Fin p,
      ∑ f₁ : Fin p, ∑ f₂ : Fin p, ∑ f₃ : Fin p, ∑ f₄ : Fin p,
        (V₄ e₁ e₂ e₃ e₄ * V₄ f₁ f₂ f₃ f₄) * (G y e₁ f₁ * G y e₂ f₂ * δ e₃ f₃ * G y e₄ f₄)) =
      ∑ e₂ : Fin p, ∑ e₃ : Fin p, ∑ e₄ : Fin p,
        ∑ f₂ : Fin p, ∑ f₃ : Fin p, ∑ f₄ : Fin p,
          V₄ c e₂ e₃ e₄ * V₄ d f₂ f₃ f₄ * G y e₂ f₂ * G y e₃ f₃ * G y e₄ f₄ := by
    rw [sum4_swap02]
    refine (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ sum4_swap02 _).trans ?_
    have heq3 : ∀ e₁ e₂ e₃ e₄ f₁ f₂ f₃ f₄ : Fin p,
        (V₄ e₃ e₂ e₁ e₄ * V₄ f₃ f₂ f₁ f₄) * (G y e₃ f₃ * G y e₂ f₂ * δ e₁ f₁ * G y e₄ f₄) =
          (V₄ e₁ e₂ e₃ e₄ * V₄ f₁ f₂ f₃ f₄) * (δ e₁ f₁ * G y e₂ f₂ * G y e₃ f₃ * G y e₄ f₄) :=
      fun e₁ e₂ e₃ e₄ f₁ f₂ f₃ f₄ ↦ by
        rw [hV₄.swap02 e₁ e₂ e₃ e₄, hV₄.swap02 f₁ f₂ f₃ f₄]; ring
    simp_rw [heq3]
    exact h1
  have h4 : (∑ e₁ : Fin p, ∑ e₂ : Fin p, ∑ e₃ : Fin p, ∑ e₄ : Fin p,
      ∑ f₁ : Fin p, ∑ f₂ : Fin p, ∑ f₃ : Fin p, ∑ f₄ : Fin p,
        (V₄ e₁ e₂ e₃ e₄ * V₄ f₁ f₂ f₃ f₄) * (G y e₁ f₁ * G y e₂ f₂ * G y e₃ f₃ * δ e₄ f₄)) =
      ∑ e₂ : Fin p, ∑ e₃ : Fin p, ∑ e₄ : Fin p,
        ∑ f₂ : Fin p, ∑ f₃ : Fin p, ∑ f₄ : Fin p,
          V₄ c e₂ e₃ e₄ * V₄ d f₂ f₃ f₄ * G y e₂ f₂ * G y e₃ f₃ * G y e₄ f₄ := by
    rw [sum4_swap03]
    refine (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ sum4_swap03 _).trans ?_
    have heq4 : ∀ e₁ e₂ e₃ e₄ f₁ f₂ f₃ f₄ : Fin p,
        (V₄ e₄ e₂ e₃ e₁ * V₄ f₄ f₂ f₃ f₁) * (G y e₄ f₄ * G y e₂ f₂ * G y e₃ f₃ * δ e₁ f₁) =
          (V₄ e₁ e₂ e₃ e₄ * V₄ f₁ f₂ f₃ f₄) * (δ e₁ f₁ * G y e₂ f₂ * G y e₃ f₃ * G y e₄ f₄) :=
      fun e₁ e₂ e₃ e₄ f₁ f₂ f₃ f₄ ↦ by
        rw [hV₄.swap03 e₁ e₂ e₃ e₄, hV₄.swap03 f₁ f₂ f₃ f₄]; ring
    simp_rw [heq4]
    exact h1
  rw [h1, h2, h3, h4]
  dsimp only [G]; ring

private lemma partial2_partial2_watermelonTerm {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ}
    (hV₄ : IsSymm4Tensor V₄) (a b c d : Fin p) (y : ParamSpace p) :
    partial2 (partial2 (watermelonTerm V₄) c d) a b y =
      (1 / 8 : ℝ) * (∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
          V₄ a c e f * V₄ b d g h *
            (y.2 : Matrix (Fin p) (Fin p) ℝ) e g *
            (y.2 : Matrix (Fin p) (Fin p) ℝ) f h +
        ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
          V₄ a d e f * V₄ b c g h *
            (y.2 : Matrix (Fin p) (Fin p) ℝ) e g *
            (y.2 : Matrix (Fin p) (Fin p) ℝ) f h) := by
  let G (w : ParamSpace p) (i j : Fin p) : ℝ := (w.2 : Matrix (Fin p) (Fin p) ℝ) i j
  have hd (e₂ e₃ e₄ f₂ f₃ f₄ : Fin p) : DifferentiableAt ℝ (fun w : ParamSpace p ↦
      V₄ c e₂ e₃ e₄ * V₄ d f₂ f₃ f₄ * G w e₂ f₂ * G w e₃ f₃ * G w e₄ f₄) y :=
    (((((differentiable_coord2 e₂ f₂).const_mul _).fun_mul
      (differentiable_coord2 e₃ f₃)).fun_mul (differentiable_coord2 e₄ f₄))) y
  have heq : partial2 (watermelonTerm V₄) c d = fun w ↦
      (1 / 12 : ℝ) * ∑ e₂ : Fin p, ∑ e₃ : Fin p, ∑ e₄ : Fin p,
        ∑ f₂ : Fin p, ∑ f₃ : Fin p, ∑ f₄ : Fin p,
          V₄ c e₂ e₃ e₄ * V₄ d f₂ f₃ f₄ * G w e₂ f₂ * G w e₃ f₃ * G w e₄ f₄ :=
    funext fun w ↦ partial2_watermelonTerm hV₄ c d w
  rw [heq, partial2_const_mul, partial2_sum3 _ fun e₂ e₃ e₄ ↦
    DifferentiableAt.fun_sum fun f₂ _ ↦ DifferentiableAt.fun_sum fun f₃ _ ↦
      DifferentiableAt.fun_sum fun f₄ _ ↦ hd e₂ e₃ e₄ f₂ f₃ f₄]
  have hinner : (∑ e₂ : Fin p, ∑ e₃ : Fin p, ∑ e₄ : Fin p,
      partial2 (fun w ↦ ∑ f₂ : Fin p, ∑ f₃ : Fin p, ∑ f₄ : Fin p,
        V₄ c e₂ e₃ e₄ * V₄ d f₂ f₃ f₄ * G w e₂ f₂ * G w e₃ f₃ * G w e₄ f₄) a b y) =
      ∑ e₂ : Fin p, ∑ e₃ : Fin p, ∑ e₄ : Fin p,
        ∑ f₂ : Fin p, ∑ f₃ : Fin p, ∑ f₄ : Fin p,
          partial2 (fun w ↦ V₄ c e₂ e₃ e₄ * V₄ d f₂ f₃ f₄ * G w e₂ f₂ * G w e₃ f₃ * G w e₄ f₄)
            a b y :=
    Finset.sum_congr rfl fun e₂ _ ↦ Finset.sum_congr rfl fun e₃ _ ↦
      Finset.sum_congr rfl fun e₄ _ ↦ partial2_sum3 _ (fun f₂ f₃ f₄ ↦ hd e₂ e₃ e₄ f₂ f₃ f₄) a b
  let δ (i j : Fin p) : ℝ :=
    (1 / 2 : ℝ) * ((if i = a ∧ j = b then 1 else 0) + (if i = b ∧ j = a then 1 else 0))
  have hterm (e₂ e₃ e₄ f₂ f₃ f₄ : Fin p) :
      partial2 (fun w ↦ V₄ c e₂ e₃ e₄ * V₄ d f₂ f₃ f₄ * G w e₂ f₂ * G w e₃ f₃ * G w e₄ f₄)
          a b y =
        (V₄ c e₂ e₃ e₄ * V₄ d f₂ f₃ f₄) * (δ e₂ f₂ * G y e₃ f₃ * G y e₄ f₄) +
        (V₄ c e₂ e₃ e₄ * V₄ d f₂ f₃ f₄) * (G y e₂ f₂ * δ e₃ f₃ * G y e₄ f₄) +
        (V₄ c e₂ e₃ e₄ * V₄ d f₂ f₃ f₄) * (G y e₂ f₂ * G y e₃ f₃ * δ e₄ f₄) := by
    rw [partial2_mul ((((differentiable_coord2 e₂ f₂).const_mul _).fun_mul
          (differentiable_coord2 e₃ f₃)) y) ((differentiable_coord2 e₄ f₄) y),
      partial2_mul ((differentiable_coord2 e₂ f₂).const_mul _ y) ((differentiable_coord2 e₃ f₃) y),
      partial2_const_mul]
    simp only [G, δ, partial2_coord2]
    ring
  rw [hinner]
  simp_rw [hterm, Finset.sum_add_distrib]
  let T (x z : Fin p) : ℝ :=
    ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
      V₄ c x e f * V₄ d z g h * G y e g * G y f h
  have hbase : (∑ e₂ : Fin p, ∑ e₃ : Fin p, ∑ e₄ : Fin p,
      ∑ f₂ : Fin p, ∑ f₃ : Fin p, ∑ f₄ : Fin p,
        (V₄ c e₂ e₃ e₄ * V₄ d f₂ f₃ f₄) * (δ e₂ f₂ * G y e₃ f₃ * G y e₄ f₄)) =
      (1 / 2 : ℝ) * (T a b + T b a) := by
    have hpush : (∑ e₂ : Fin p, ∑ e₃ : Fin p, ∑ e₄ : Fin p,
        ∑ f₂ : Fin p, ∑ f₃ : Fin p, ∑ f₄ : Fin p,
          (V₄ c e₂ e₃ e₄ * V₄ d f₂ f₃ f₄) * (δ e₂ f₂ * G y e₃ f₃ * G y e₄ f₄)) =
        ∑ e₂ : Fin p, ∑ f₂ : Fin p, T e₂ f₂ * δ e₂ f₂ := by
      refine Finset.sum_congr rfl fun e₂ _ ↦ ?_
      rw [show (∑ e₃ : Fin p, ∑ e₄ : Fin p, ∑ f₂ : Fin p, ∑ f₃ : Fin p, ∑ f₄ : Fin p,
            (V₄ c e₂ e₃ e₄ * V₄ d f₂ f₃ f₄) * (δ e₂ f₂ * G y e₃ f₃ * G y e₄ f₄)) =
          ∑ f₂ : Fin p, ∑ e₃ : Fin p, ∑ e₄ : Fin p, ∑ f₃ : Fin p, ∑ f₄ : Fin p,
            (V₄ c e₂ e₃ e₄ * V₄ d f₂ f₃ f₄) * (δ e₂ f₂ * G y e₃ f₃ * G y e₄ f₄) by
        calc (∑ e₃, ∑ e₄, ∑ f₂, ∑ f₃, ∑ f₄, _)
            = ∑ e₃, ∑ f₂, ∑ e₄, ∑ f₃, ∑ f₄, _ := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = ∑ f₂, ∑ e₃, ∑ e₄, ∑ f₃, ∑ f₄, _ := Finset.sum_comm]
      refine Finset.sum_congr rfl fun f₂ _ ↦ ?_
      dsimp only [T]
      simp_rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hpush]
    exact sum2_delta T a b
  have hmid : (∑ e₂ : Fin p, ∑ e₃ : Fin p, ∑ e₄ : Fin p,
      ∑ f₂ : Fin p, ∑ f₃ : Fin p, ∑ f₄ : Fin p,
        (V₄ c e₂ e₃ e₄ * V₄ d f₂ f₃ f₄) * (G y e₂ f₂ * δ e₃ f₃ * G y e₄ f₄)) =
      (1 / 2 : ℝ) * (T a b + T b a) := by
    rw [sum3_swap01]
    refine (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ sum3_swap01 _).trans ?_
    have heq : ∀ e₂ e₃ e₄ f₂ f₃ f₄ : Fin p,
        (V₄ c e₃ e₂ e₄ * V₄ d f₃ f₂ f₄) * (G y e₃ f₃ * δ e₂ f₂ * G y e₄ f₄) =
          (V₄ c e₂ e₃ e₄ * V₄ d f₂ f₃ f₄) * (δ e₂ f₂ * G y e₃ f₃ * G y e₄ f₄) :=
      fun e₂ e₃ e₄ f₂ f₃ f₄ ↦ by rw [hV₄.swap12 c e₂ e₃ e₄, hV₄.swap12 d f₂ f₃ f₄]; ring
    simp_rw [heq]
    exact hbase
  have hlast : (∑ e₂ : Fin p, ∑ e₃ : Fin p, ∑ e₄ : Fin p,
      ∑ f₂ : Fin p, ∑ f₃ : Fin p, ∑ f₄ : Fin p,
        (V₄ c e₂ e₃ e₄ * V₄ d f₂ f₃ f₄) * (G y e₂ f₂ * G y e₃ f₃ * δ e₄ f₄)) =
      (1 / 2 : ℝ) * (T a b + T b a) := by
    rw [sum3_swap02]
    refine (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ sum3_swap02 _).trans ?_
    have heq : ∀ e₂ e₃ e₄ f₂ f₃ f₄ : Fin p,
        (V₄ c e₄ e₃ e₂ * V₄ d f₄ f₃ f₂) * (G y e₄ f₄ * G y e₃ f₃ * δ e₂ f₂) =
          (V₄ c e₂ e₃ e₄ * V₄ d f₂ f₃ f₄) * (δ e₂ f₂ * G y e₃ f₃ * G y e₄ f₄) :=
      fun e₂ e₃ e₄ f₂ f₃ f₄ ↦ by rw [hV₄.swap13 c e₂ e₃ e₄, hV₄.swap13 d f₂ f₃ f₄]; ring
    simp_rw [heq]
    exact hbase
  have hTab : T a b = ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
      V₄ a c e f * V₄ b d g h * G y e g * G y f h := by
    dsimp only [T]
    exact Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun f _ ↦
      Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun h _ ↦ by
        rw [hV₄.swap01 a c e f, hV₄.swap01 b d g h]
  have hTba : T b a = ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
      V₄ a d e f * V₄ b c g h * G y e g * G y f h := by
    dsimp only [T]
    rw [sum2_swap2]
    exact Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun h _ ↦
      Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun f _ ↦ by
        dsimp only [G]
        rw [hV₄.swap01 b c e f, hV₄.swap01 a d g h, selfAdjoint.coe_apply_comm y.2 e g,
          selfAdjoint.coe_apply_comm y.2 f h]
        ring
  rw [hbase, hmid, hlast, hTab, hTba]
  dsimp only [G]; ring

/-- Half of the second-order `ε`-derivative of `∂₂^{ab} ∂₂^{cd} Λ₂^{int}` at `ε = 0` and
`G₁ = 0` (`4 ≤ k`, `Fig. 15`). -/
theorem half_deriv2_coupling_partial2_partial2_Lambda2IntCoupled_zero {k : ℕ} (hk : 4 ≤ k)
    {N : ℝ} (hN : 0 < N) {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ} (hV₄ : IsSymm4Tensor V₄)
    {G₂ : SymMat p} (hG₂ : (G₂ : Matrix (Fin p) (Fin p) ℝ).PosDef) (a b c d : Fin p) :
    (1 / 2 : ℝ) * deriv (fun s : ℝ ↦ deriv (fun ε : ℝ ↦
        partial2 (partial2 (fun y ↦ Lambda2IntCoupled k N V₄ (0, G₂) (ε, y)) c d) a b
          (0, G₂)) s) 0 =
      (1 / 8 : ℝ) * (∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
          V₄ a c e f * V₄ b d g h *
            (G₂ : Matrix (Fin p) (Fin p) ℝ) e g * (G₂ : Matrix (Fin p) (Fin p) ℝ) f h +
        ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
          V₄ a d e f * V₄ b c g h *
            (G₂ : Matrix (Fin p) (Fin p) ℝ) e g * (G₂ : Matrix (Fin p) (Fin p) ℝ) f h) := by
  obtain ⟨V', hV'_open, hV'_mem, _, _, _, _, hint_cd, _, _⟩ :=
    exists_open_nhd_Lambda2IntCoupled (by omega : 2 ≤ k) hN V₄
      (show (((0 : FieldSpace p), G₂).2 : Matrix (Fin p) (Fin p) ℝ).PosDef from hG₂)
  have hW4 : ContDiffOn ℝ (4 : ℕ) (Lambda2IntCoupled k N V₄ (0, G₂)) V' :=
    hint_cd.of_le (by exact_mod_cast hk)
  have hcomm := deriv2_slice_partial2_partial2_comm hV'_open hW4 hV'_mem a b c d
  have hD1 : ContDiffOn ℝ (2 + 1 : ℕ)
      (fun u : ℝ × ParamSpace p ↦
        deriv (fun t : ℝ ↦ Lambda2IntCoupled k N V₄ (0, G₂) (t, u.2)) u.1) V' :=
    contDiffOn_slice_deriv hV'_open (by simpa using hW4)
  have hD2 : ContDiffOn ℝ (2 : ℕ)
      (fun u : ℝ × ParamSpace p ↦
        deriv (fun s : ℝ ↦
          deriv (fun t : ℝ ↦ Lambda2IntCoupled k N V₄ (0, G₂) (t, u.2)) s) u.1) V' :=
    contDiffOn_slice_deriv hV'_open hD1
  let g : ParamSpace p → ℝ := fun y ↦
    deriv (fun s : ℝ ↦ deriv (fun t : ℝ ↦ Lambda2IntCoupled k N V₄ (0, G₂) (t, y)) s) 0
  let F : ParamSpace p → ℝ := fun y ↦ (1 / 2 : ℝ) * g y
  have hg_cd : ContDiffAt ℝ 2 g (0, G₂) :=
    (hD2.contDiffAt (hV'_open.mem_nhds hV'_mem)).comp (0, G₂)
      (contDiff_const.prodMk contDiff_id).contDiffAt
  have hF_cd : ContDiffAt ℝ 2 F (0, G₂) := contDiffAt_const.mul hg_cd
  have hF_pull : (1 / 2 : ℝ) * partial2 (partial2 g c d) a b (0, G₂) =
      partial2 (partial2 F c d) a b (0, G₂) := by
    have hp1 : partial2 F c d = fun y ↦ (1 / 2 : ℝ) * partial2 g c d y :=
      funext fun y ↦ partial2_const_mul (1 / 2 : ℝ) g c d y
    rw [hp1, partial2_const_mul]
  have hev := half_deriv2_coupling_Lambda2IntCoupled_zero_v1_zero_nhd (by omega : 3 ≤ k) hN hV₄ hG₂
  have hcongr := partial2_partial2_congr_zero_fst hF_cd (contDiffAt_watermelonTerm V₄ (0, G₂))
    hev a b c d
  rw [hcomm, hF_pull, hcongr, partial2_partial2_watermelonTerm hV₄ a b c d]

/-- Second-order `ε`-derivative of `∂₂^{ab} ∂₂^{cd} Λ₂^{int}` at `ε = 0` and `G₁ = 0`
(`4 ≤ k`, `Fig. 15`, without the `1 / 2` Taylor factor). -/
theorem deriv2_coupling_partial2_partial2_Lambda2IntCoupled_zero {k : ℕ} (hk : 4 ≤ k) {N : ℝ}
    (hN : 0 < N) {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ} (hV₄ : IsSymm4Tensor V₄)
    {G₂ : SymMat p} (hG₂ : (G₂ : Matrix (Fin p) (Fin p) ℝ).PosDef) (a b c d : Fin p) :
    deriv (fun s : ℝ ↦ deriv (fun ε : ℝ ↦
        partial2 (partial2 (fun y ↦ Lambda2IntCoupled k N V₄ (0, G₂) (ε, y)) c d) a b
          (0, G₂)) s) 0 =
      (1 / 4 : ℝ) * (∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
          V₄ a c e f * V₄ b d g h *
            (G₂ : Matrix (Fin p) (Fin p) ℝ) e g * (G₂ : Matrix (Fin p) (Fin p) ℝ) f h +
        ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
          V₄ a d e f * V₄ b c g h *
            (G₂ : Matrix (Fin p) (Fin p) ℝ) e g * (G₂ : Matrix (Fin p) (Fin p) ℝ) f h) := by
  have h := congrArg (2 * ·)
    (half_deriv2_coupling_partial2_partial2_Lambda2IntCoupled_zero hk hN hV₄ hG₂ a b c d)
  rwa [← mul_assoc, ← mul_assoc, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_mul,
    show (2 : ℝ) * (1 / 8 : ℝ) = 1 / 4 by norm_num] at h

end SecondOrderWatermelon

end Papers.arxiv_2305_16050
