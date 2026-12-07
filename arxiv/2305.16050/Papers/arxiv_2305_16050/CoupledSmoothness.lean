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

public import Papers.arxiv_2305_16050.Defs
public import Papers.arxiv_2305_16050.SecondLegendre

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Joint Smoothness and Derivative Commutation on `ℝ × ParamSpace p`

Joint `C^m` smoothness and commutation of parameter/coupling (`ε`) derivatives with bare-parameter
(`V₁`, `V₂`) partial derivatives and connected Green's functions (`paramG1`–`paramG4`) for
`C^m`-regularized functionals on `ℝ × ParamSpace p`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2305_16050.deriv_slice_eq_fderiv`,
  `Papers.arxiv_2305_16050.partial1_slice_eq_fderiv`,
  `Papers.arxiv_2305_16050.partial2_slice_eq_fderiv`.
* `Papers.arxiv_2305_16050.contDiffOn_slice_deriv`,
  `Papers.arxiv_2305_16050.contDiffOn_slice_partial1`,
  `Papers.arxiv_2305_16050.contDiffOn_slice_partial2`,
  `Papers.arxiv_2305_16050.contDiffOn_slice_paramG1` ..
  `Papers.arxiv_2305_16050.contDiffOn_slice_paramG4`.
* `Papers.arxiv_2305_16050.deriv_slice_partial1_comm`,
  `Papers.arxiv_2305_16050.deriv_slice_partial2_comm`,
  `Papers.arxiv_2305_16050.deriv_slice_paramG1_comm` ..
  `Papers.arxiv_2305_16050.deriv_slice_paramG4_comm`,
  `Papers.arxiv_2305_16050.deriv2_slice_paramG1_comm`,
  `Papers.arxiv_2305_16050.deriv2_slice_paramG2_comm`,
  `Papers.arxiv_2305_16050.deriv2_slice_paramG4_comm`.

## Source correspondence

Supports the perturbative `O(V₄²)` coupling-parameter differentiation in Fig. 1
(`fig:DiagramsForW`) and Appendix C (`sec:appendix_concreteExample`) of
`Paper.tex` (arXiv:2305.16050v2).
-/

public section

noncomputable section

open Filter Matrix Metric Set Topology
open scoped RealInnerProductSpace ContDiff

namespace Papers.arxiv_2305_16050

section SmoothCoupledCommutation

variable {p : ℕ}

private def unitCoupling (p : ℕ) : ℝ × ParamSpace p := ((1 : ℝ), (0 : ParamSpace p))
private def unitV1 (a : Fin p) : ℝ × ParamSpace p := ((0 : ℝ), (eVec a, (0 : SymMat p)))
private def unitV2 (a b : Fin p) : ℝ × ParamSpace p :=
  ((0 : ℝ), ((0 : FieldSpace p), symBasisMat a b))

private lemma hasDerivAt_pair_left (ε : ℝ) (z : ParamSpace p) :
    HasDerivAt (fun t : ℝ ↦ (t, z)) ((1 : ℝ), (0 : ParamSpace p)) ε :=
  (hasDerivAt_id ε).prodMk (hasDerivAt_const ε z)

private lemma hasFDerivAt_pair_right (ε : ℝ) (z : ParamSpace p) :
    HasFDerivAt (fun w : ParamSpace p ↦ (ε, w))
      (ContinuousLinearMap.inr ℝ ℝ (ParamSpace p)) z :=
  (hasFDerivAt_const ε z).prodMk (hasFDerivAt_id z)

theorem deriv_slice_eq_fderiv {F : ℝ × ParamSpace p → ℝ} {ε : ℝ} {z : ParamSpace p}
    (hF : DifferentiableAt ℝ F (ε, z)) :
    deriv (fun t : ℝ ↦ F (t, z)) ε = fderiv ℝ F (ε, z) ((1 : ℝ), (0 : ParamSpace p)) :=
  (hF.hasFDerivAt.comp_hasDerivAt ε (hasDerivAt_pair_left ε z)).deriv

theorem partial1_slice_eq_fderiv {F : ℝ × ParamSpace p → ℝ} {ε : ℝ} {z : ParamSpace p}
    (hF : DifferentiableAt ℝ F (ε, z)) (a : Fin p) :
    partial1 (fun w : ParamSpace p ↦ F (ε, w)) a z =
      fderiv ℝ F (ε, z) ((0 : ℝ), (eVec a, (0 : SymMat p))) := by
  have hc := (hF.hasFDerivAt.comp z (hasFDerivAt_pair_right ε z)).fderiv
  rw [partial1_def]
  change fderiv ℝ (F ∘ fun w : ParamSpace p ↦ (ε, w)) z (eVec a, 0) = _
  rw [hc]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]

theorem partial2_slice_eq_fderiv {F : ℝ × ParamSpace p → ℝ} {ε : ℝ} {z : ParamSpace p}
    (hF : DifferentiableAt ℝ F (ε, z)) (a b : Fin p) :
    partial2 (fun w : ParamSpace p ↦ F (ε, w)) a b z =
      fderiv ℝ F (ε, z) ((0 : ℝ), ((0 : FieldSpace p), symBasisMat a b)) := by
  have hc := (hF.hasFDerivAt.comp z (hasFDerivAt_pair_right ε z)).fderiv
  rw [partial2_def]
  change fderiv ℝ (F ∘ fun w : ParamSpace p ↦ (ε, w)) z (0, symBasisMat a b) = _
  rw [hc]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]

theorem contDiffOn_fderiv_dir {F : ℝ × ParamSpace p → ℝ} {D : Set (ℝ × ParamSpace p)}
    (hD : IsOpen D) {m : ℕ} (hF : ContDiffOn ℝ (m + 1 : ℕ) F D)
    (v : ℝ × ParamSpace p) :
    ContDiffOn ℝ (m : ℕ) (fun u : ℝ × ParamSpace p ↦ fderiv ℝ F u v) D := fun _ hu ↦
  (((hF.contDiffAt (hD.mem_nhds hu)).fderiv_right (by norm_cast)).clm_apply
    contDiffAt_const).contDiffWithinAt

private lemma fderiv_dir_comm {F : ℝ × ParamSpace p → ℝ} {u : ℝ × ParamSpace p}
    (hF : ContDiffAt ℝ 2 F u) (v₁ v₂ : ℝ × ParamSpace p) :
    fderiv ℝ (fun x ↦ fderiv ℝ F x v₁) u v₂ = fderiv ℝ (fun x ↦ fderiv ℝ F x v₂) u v₁ := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ F) u :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h1 : HasFDerivAt (fun x ↦ fderiv ℝ F x v₁)
      ((fderiv ℝ (fderiv ℝ F) u).flip v₁) u := by
    simpa using hfd.hasFDerivAt.clm_apply (hasFDerivAt_const v₁ u)
  have h2 : HasFDerivAt (fun x ↦ fderiv ℝ F x v₂)
      ((fderiv ℝ (fderiv ℝ F) u).flip v₂) u := by
    simpa using hfd.hasFDerivAt.clm_apply (hasFDerivAt_const v₂ u)
  have h1' : fderiv ℝ (fun x ↦ fderiv ℝ F x v₁) u v₂ =
      ((fderiv ℝ (fderiv ℝ F) u) v₂) v₁ := by rw [h1.fderiv]; rfl
  have h2' : fderiv ℝ (fun x ↦ fderiv ℝ F x v₂) u v₁ =
      ((fderiv ℝ (fderiv ℝ F) u) v₁) v₂ := by rw [h2.fderiv]; rfl
  rw [h1', h2']
  exact hF.isSymmSndFDerivAt (by simp) v₂ v₁

theorem contDiffOn_slice_deriv {F : ℝ × ParamSpace p → ℝ} {D : Set (ℝ × ParamSpace p)}
    (hD : IsOpen D) {m : ℕ} (hF : ContDiffOn ℝ (m + 1 : ℕ) F D) :
    ContDiffOn ℝ (m : ℕ) (fun u : ℝ × ParamSpace p ↦ deriv (fun t ↦ F (t, u.2)) u.1) D := by
  refine (contDiffOn_fderiv_dir hD hF (unitCoupling p)).congr fun u hu ↦ ?_
  exact deriv_slice_eq_fderiv ((hF.contDiffAt (hD.mem_nhds hu)).differentiableAt (by positivity))

theorem contDiffOn_slice_partial1 {F : ℝ × ParamSpace p → ℝ} {D : Set (ℝ × ParamSpace p)}
    (hD : IsOpen D) {m : ℕ} (hF : ContDiffOn ℝ (m + 1 : ℕ) F D) (a : Fin p) :
    ContDiffOn ℝ (m : ℕ) (fun u : ℝ × ParamSpace p ↦ partial1 (fun w ↦ F (u.1, w)) a u.2)
      D := by
  refine (contDiffOn_fderiv_dir hD hF (unitV1 a)).congr fun u hu ↦ ?_
  exact partial1_slice_eq_fderiv
    ((hF.contDiffAt (hD.mem_nhds hu)).differentiableAt (by positivity)) a

theorem contDiffOn_slice_partial2 {F : ℝ × ParamSpace p → ℝ} {D : Set (ℝ × ParamSpace p)}
    (hD : IsOpen D) {m : ℕ} (hF : ContDiffOn ℝ (m + 1 : ℕ) F D) (a b : Fin p) :
    ContDiffOn ℝ (m : ℕ) (fun u : ℝ × ParamSpace p ↦ partial2 (fun w ↦ F (u.1, w)) a b u.2)
      D := by
  refine (contDiffOn_fderiv_dir hD hF (unitV2 a b)).congr fun u hu ↦ ?_
  exact partial2_slice_eq_fderiv
    ((hF.contDiffAt (hD.mem_nhds hu)).differentiableAt (by positivity)) a b

theorem contDiffOn_slice_paramG1 {F : ℝ × ParamSpace p → ℝ} {D : Set (ℝ × ParamSpace p)}
    (hD : IsOpen D) {m : ℕ} (hF : ContDiffOn ℝ (m + 1 : ℕ) F D) (a : Fin p) :
    ContDiffOn ℝ (m : ℕ) (fun u : ℝ × ParamSpace p ↦ paramG1 (fun w ↦ F (u.1, w)) u.2 a) D :=
  (contDiffOn_slice_partial1 hD hF a).congr fun u _ ↦ paramG1_def _ u.2 a

theorem contDiffOn_slice_paramG2 {F : ℝ × ParamSpace p → ℝ} {D : Set (ℝ × ParamSpace p)}
    (hD : IsOpen D) {m : ℕ} (hF : ContDiffOn ℝ (m + 2 : ℕ) F D) (a b : Fin p) :
    ContDiffOn ℝ (m : ℕ) (fun u : ℝ × ParamSpace p ↦ paramG2 (fun w ↦ F (u.1, w)) u.2 a b)
      D := by
  have h1 : ContDiffOn ℝ (m + 1 : ℕ)
      (fun u : ℝ × ParamSpace p ↦ partial1 (fun w ↦ F (u.1, w)) a u.2) D :=
    contDiffOn_slice_partial1 hD (by simpa [add_assoc] using hF) a
  exact (contDiffOn_slice_partial1 hD h1 b).congr fun u _ ↦ by rw [paramG2_def]

theorem contDiffOn_slice_paramG3 {F : ℝ × ParamSpace p → ℝ} {D : Set (ℝ × ParamSpace p)}
    (hD : IsOpen D) {m : ℕ} (hF : ContDiffOn ℝ (m + 3 : ℕ) F D) (a b c : Fin p) :
    ContDiffOn ℝ (m : ℕ) (fun u : ℝ × ParamSpace p ↦ paramG3 (fun w ↦ F (u.1, w)) u.2 a b c)
      D := by
  have h2 : ContDiffOn ℝ (m + 1 : ℕ)
      (fun u : ℝ × ParamSpace p ↦ paramG2 (fun w ↦ F (u.1, w)) u.2 a b) D :=
    contDiffOn_slice_paramG2 hD (by simpa [add_assoc] using hF) a b
  exact (contDiffOn_slice_partial1 hD h2 c).congr fun u _ ↦ by rw [paramG3_def]

theorem contDiffOn_slice_paramG4 {F : ℝ × ParamSpace p → ℝ} {D : Set (ℝ × ParamSpace p)}
    (hD : IsOpen D) {m : ℕ} (hF : ContDiffOn ℝ (m + 4 : ℕ) F D) (a b c d : Fin p) :
    ContDiffOn ℝ (m : ℕ)
      (fun u : ℝ × ParamSpace p ↦ paramG4 (fun w ↦ F (u.1, w)) u.2 a b c d) D := by
  have h3 : ContDiffOn ℝ (m + 1 : ℕ)
      (fun u : ℝ × ParamSpace p ↦ paramG3 (fun w ↦ F (u.1, w)) u.2 a b c) D :=
    contDiffOn_slice_paramG3 hD (by simpa [add_assoc] using hF) a b c
  exact (contDiffOn_slice_partial1 hD h3 d).congr fun u _ ↦ by rw [paramG4_def]

theorem deriv_slice_partial1_comm {F : ℝ × ParamSpace p → ℝ} {D : Set (ℝ × ParamSpace p)}
    (hD : IsOpen D) (hF : ContDiffOn ℝ 2 F D) {ε : ℝ} {z : ParamSpace p} (hu : (ε, z) ∈ D)
    (a : Fin p) :
    deriv (fun t : ℝ ↦ partial1 (fun w ↦ F (t, w)) a z) ε =
      partial1 (fun w : ParamSpace p ↦ deriv (fun t ↦ F (t, w)) ε) a z := by
  have hF1 : ContDiffOn ℝ (1 + 1 : ℕ) F D := by simpa using hF
  have hA : (fun u : ℝ × ParamSpace p ↦ partial1 (fun w ↦ F (u.1, w)) a u.2) =ᶠ[𝓝 (ε, z)]
      fun u ↦ fderiv ℝ F u (unitV1 a) :=
    Filter.eventually_of_mem (hD.mem_nhds hu) fun u h ↦
      partial1_slice_eq_fderiv ((hF.contDiffAt (hD.mem_nhds h)).differentiableAt (by norm_num)) a
  have hB : (fun u : ℝ × ParamSpace p ↦ deriv (fun t ↦ F (t, u.2)) u.1) =ᶠ[𝓝 (ε, z)]
      fun u ↦ fderiv ℝ F u (unitCoupling p) :=
    Filter.eventually_of_mem (hD.mem_nhds hu) fun u h ↦
      deriv_slice_eq_fderiv ((hF.contDiffAt (hD.mem_nhds h)).differentiableAt (by norm_num))
  have hdA : DifferentiableAt ℝ (fun u ↦ fderiv ℝ F u (unitV1 a)) (ε, z) :=
    ((contDiffOn_fderiv_dir hD hF1 (unitV1 a)).contDiffAt (hD.mem_nhds hu)).differentiableAt
      one_ne_zero
  have hdB : DifferentiableAt ℝ (fun u ↦ fderiv ℝ F u (unitCoupling p)) (ε, z) :=
    ((contDiffOn_fderiv_dir hD hF1 (unitCoupling p)).contDiffAt (hD.mem_nhds hu)).differentiableAt
      one_ne_zero
  have hL : deriv (fun t : ℝ ↦ partial1 (fun w ↦ F (t, w)) a z) ε =
      fderiv ℝ (fun u ↦ fderiv ℝ F u (unitV1 a)) (ε, z) (unitCoupling p) := by
    have hs := deriv_slice_eq_fderiv (ε := ε) (z := z) (hdA.congr_of_eventuallyEq hA)
    rwa [hA.fderiv_eq] at hs
  have hR : partial1 (fun w : ParamSpace p ↦ deriv (fun t ↦ F (t, w)) ε) a z =
      fderiv ℝ (fun u ↦ fderiv ℝ F u (unitCoupling p)) (ε, z) (unitV1 a) := by
    have hs := partial1_slice_eq_fderiv (ε := ε) (z := z) (hdB.congr_of_eventuallyEq hB) a
    rwa [hB.fderiv_eq] at hs
  rw [hL, hR]
  exact fderiv_dir_comm (hF.contDiffAt (hD.mem_nhds hu)) (unitV1 a) (unitCoupling p)

theorem deriv_slice_partial2_comm {F : ℝ × ParamSpace p → ℝ} {D : Set (ℝ × ParamSpace p)}
    (hD : IsOpen D) (hF : ContDiffOn ℝ 2 F D) {ε : ℝ} {z : ParamSpace p} (hu : (ε, z) ∈ D)
    (a b : Fin p) :
    deriv (fun t : ℝ ↦ partial2 (fun w ↦ F (t, w)) a b z) ε =
      partial2 (fun w : ParamSpace p ↦ deriv (fun t ↦ F (t, w)) ε) a b z := by
  have hF1 : ContDiffOn ℝ (1 + 1 : ℕ) F D := by simpa using hF
  have hA : (fun u : ℝ × ParamSpace p ↦ partial2 (fun w ↦ F (u.1, w)) a b u.2) =ᶠ[𝓝 (ε, z)]
      fun u ↦ fderiv ℝ F u (unitV2 a b) :=
    Filter.eventually_of_mem (hD.mem_nhds hu) fun u h ↦
      partial2_slice_eq_fderiv ((hF.contDiffAt (hD.mem_nhds h)).differentiableAt (by norm_num))
        a b
  have hB : (fun u : ℝ × ParamSpace p ↦ deriv (fun t ↦ F (t, u.2)) u.1) =ᶠ[𝓝 (ε, z)]
      fun u ↦ fderiv ℝ F u (unitCoupling p) :=
    Filter.eventually_of_mem (hD.mem_nhds hu) fun u h ↦
      deriv_slice_eq_fderiv ((hF.contDiffAt (hD.mem_nhds h)).differentiableAt (by norm_num))
  have hdA : DifferentiableAt ℝ (fun u ↦ fderiv ℝ F u (unitV2 a b)) (ε, z) :=
    ((contDiffOn_fderiv_dir hD hF1 (unitV2 a b)).contDiffAt (hD.mem_nhds hu)).differentiableAt
      one_ne_zero
  have hdB : DifferentiableAt ℝ (fun u ↦ fderiv ℝ F u (unitCoupling p)) (ε, z) :=
    ((contDiffOn_fderiv_dir hD hF1 (unitCoupling p)).contDiffAt (hD.mem_nhds hu)).differentiableAt
      one_ne_zero
  have hL : deriv (fun t : ℝ ↦ partial2 (fun w ↦ F (t, w)) a b z) ε =
      fderiv ℝ (fun u ↦ fderiv ℝ F u (unitV2 a b)) (ε, z) (unitCoupling p) := by
    have hs := deriv_slice_eq_fderiv (ε := ε) (z := z) (hdA.congr_of_eventuallyEq hA)
    rwa [hA.fderiv_eq] at hs
  have hR : partial2 (fun w : ParamSpace p ↦ deriv (fun t ↦ F (t, w)) ε) a b z =
      fderiv ℝ (fun u ↦ fderiv ℝ F u (unitCoupling p)) (ε, z) (unitV2 a b) := by
    have hs := partial2_slice_eq_fderiv (ε := ε) (z := z) (hdB.congr_of_eventuallyEq hB) a b
    rwa [hB.fderiv_eq] at hs
  rw [hL, hR]
  exact fderiv_dir_comm (hF.contDiffAt (hD.mem_nhds hu)) (unitV2 a b) (unitCoupling p)

theorem deriv_slice_paramG1_comm {F : ℝ × ParamSpace p → ℝ} {D : Set (ℝ × ParamSpace p)}
    (hD : IsOpen D) (hF : ContDiffOn ℝ 2 F D) {ε : ℝ} {z : ParamSpace p} (hu : (ε, z) ∈ D)
    (a : Fin p) :
    deriv (fun t : ℝ ↦ paramG1 (fun w ↦ F (t, w)) z a) ε =
      paramG1 (fun w : ParamSpace p ↦ deriv (fun t ↦ F (t, w)) ε) z a := by
  simp only [paramG1_def]
  exact deriv_slice_partial1_comm hD hF hu a

theorem deriv_slice_paramG2_comm {F : ℝ × ParamSpace p → ℝ} {D : Set (ℝ × ParamSpace p)}
    (hD : IsOpen D) (hF : ContDiffOn ℝ 3 F D) {ε : ℝ} {z : ParamSpace p} (hu : (ε, z) ∈ D)
    (a b : Fin p) :
    deriv (fun t : ℝ ↦ paramG2 (fun w ↦ F (t, w)) z a b) ε =
      paramG2 (fun w : ParamSpace p ↦ deriv (fun t ↦ F (t, w)) ε) z a b := by
  simp only [paramG2_def]
  have hF1 : ContDiffOn ℝ (1 + 1 : ℕ)
      (fun u : ℝ × ParamSpace p ↦ partial1 (fun w ↦ F (u.1, w)) a u.2) D :=
    contDiffOn_slice_partial1 hD (by simpa using hF) a
  have h1 := deriv_slice_partial1_comm hD hF1 hu b
  refine h1.trans (partial1_congr_of_eventuallyEq ?_ b)
  have hopen : IsOpen ((fun w : ParamSpace p ↦ (ε, w)) ⁻¹' D) :=
    hD.preimage (continuous_const.prodMk continuous_id)
  filter_upwards [hopen.mem_nhds hu] with w hw
  exact deriv_slice_partial1_comm hD (hF.of_le (by norm_num)) hw a

theorem deriv_slice_paramG3_comm {F : ℝ × ParamSpace p → ℝ} {D : Set (ℝ × ParamSpace p)}
    (hD : IsOpen D) (hF : ContDiffOn ℝ 4 F D) {ε : ℝ} {z : ParamSpace p} (hu : (ε, z) ∈ D)
    (a b c : Fin p) :
    deriv (fun t : ℝ ↦ paramG3 (fun w ↦ F (t, w)) z a b c) ε =
      paramG3 (fun w : ParamSpace p ↦ deriv (fun t ↦ F (t, w)) ε) z a b c := by
  simp only [paramG3_def]
  have hF2 : ContDiffOn ℝ (1 + 1 : ℕ)
      (fun u : ℝ × ParamSpace p ↦ paramG2 (fun w ↦ F (u.1, w)) u.2 a b) D :=
    contDiffOn_slice_paramG2 hD (by simpa using hF) a b
  have h1 := deriv_slice_partial1_comm hD hF2 hu c
  refine h1.trans (partial1_congr_of_eventuallyEq ?_ c)
  have hopen : IsOpen ((fun w : ParamSpace p ↦ (ε, w)) ⁻¹' D) :=
    hD.preimage (continuous_const.prodMk continuous_id)
  filter_upwards [hopen.mem_nhds hu] with w hw
  exact deriv_slice_paramG2_comm hD (hF.of_le (by norm_num)) hw a b

theorem deriv_slice_paramG4_comm {F : ℝ × ParamSpace p → ℝ} {D : Set (ℝ × ParamSpace p)}
    (hD : IsOpen D) (hF : ContDiffOn ℝ 5 F D) {ε : ℝ} {z : ParamSpace p} (hu : (ε, z) ∈ D)
    (a b c d : Fin p) :
    deriv (fun t : ℝ ↦ paramG4 (fun w ↦ F (t, w)) z a b c d) ε =
      paramG4 (fun w : ParamSpace p ↦ deriv (fun t ↦ F (t, w)) ε) z a b c d := by
  simp only [paramG4_def]
  have hF3 : ContDiffOn ℝ (1 + 1 : ℕ)
      (fun u : ℝ × ParamSpace p ↦ paramG3 (fun w ↦ F (u.1, w)) u.2 a b c) D :=
    contDiffOn_slice_paramG3 hD (by simpa using hF) a b c
  have h1 := deriv_slice_partial1_comm hD hF3 hu d
  refine h1.trans (partial1_congr_of_eventuallyEq ?_ d)
  have hopen : IsOpen ((fun w : ParamSpace p ↦ (ε, w)) ⁻¹' D) :=
    hD.preimage (continuous_const.prodMk continuous_id)
  filter_upwards [hopen.mem_nhds hu] with w hw
  exact deriv_slice_paramG3_comm hD (hF.of_le (by norm_num)) hw a b c

theorem deriv2_slice_paramG1_comm {F : ℝ × ParamSpace p → ℝ} {D : Set (ℝ × ParamSpace p)}
    (hD : IsOpen D) (hF : ContDiffOn ℝ 3 F D) {ε : ℝ} {z : ParamSpace p} (hu : (ε, z) ∈ D)
    (a : Fin p) :
    deriv (fun s : ℝ ↦ deriv (fun t ↦ paramG1 (fun w ↦ F (t, w)) z a) s) ε =
      paramG1 (fun w : ParamSpace p ↦ deriv (fun s ↦ deriv (fun t ↦ F (t, w)) s) ε) z a := by
  have hF_d : ContDiffOn ℝ (1 + 1 : ℕ)
      (fun u : ℝ × ParamSpace p ↦ deriv (fun t ↦ F (t, u.2)) u.1) D :=
    contDiffOn_slice_deriv hD (by simpa using hF)
  have hopen_t : IsOpen ((fun t : ℝ ↦ (t, z)) ⁻¹' D) :=
    hD.preimage (continuous_id.prodMk continuous_const)
  have hev : (fun s : ℝ ↦ deriv (fun t ↦ paramG1 (fun w ↦ F (t, w)) z a) s) =ᶠ[𝓝 ε]
      fun s ↦ paramG1 (fun w ↦ deriv (fun t ↦ F (t, w)) s) z a := by
    filter_upwards [hopen_t.mem_nhds hu] with s hs
    exact deriv_slice_paramG1_comm hD (hF.of_le (by norm_num)) hs a
  rw [hev.deriv_eq]
  exact deriv_slice_paramG1_comm hD hF_d hu a

theorem deriv2_slice_paramG2_comm {F : ℝ × ParamSpace p → ℝ} {D : Set (ℝ × ParamSpace p)}
    (hD : IsOpen D) (hF : ContDiffOn ℝ 4 F D) {ε : ℝ} {z : ParamSpace p} (hu : (ε, z) ∈ D)
    (a b : Fin p) :
    deriv (fun s : ℝ ↦ deriv (fun t ↦ paramG2 (fun w ↦ F (t, w)) z a b) s) ε =
      paramG2 (fun w : ParamSpace p ↦ deriv (fun s ↦ deriv (fun t ↦ F (t, w)) s) ε) z a b := by
  have hF_d : ContDiffOn ℝ (2 + 1 : ℕ)
      (fun u : ℝ × ParamSpace p ↦ deriv (fun t ↦ F (t, u.2)) u.1) D :=
    contDiffOn_slice_deriv hD (by simpa using hF)
  have hopen_t : IsOpen ((fun t : ℝ ↦ (t, z)) ⁻¹' D) :=
    hD.preimage (continuous_id.prodMk continuous_const)
  have hev : (fun s : ℝ ↦ deriv (fun t ↦ paramG2 (fun w ↦ F (t, w)) z a b) s) =ᶠ[𝓝 ε]
      fun s ↦ paramG2 (fun w ↦ deriv (fun t ↦ F (t, w)) s) z a b := by
    filter_upwards [hopen_t.mem_nhds hu] with s hs
    exact deriv_slice_paramG2_comm hD (hF.of_le (by norm_num)) hs a b
  rw [hev.deriv_eq]
  exact deriv_slice_paramG2_comm hD hF_d hu a b

theorem deriv2_slice_paramG4_comm {F : ℝ × ParamSpace p → ℝ} {D : Set (ℝ × ParamSpace p)}
    (hD : IsOpen D) (hF : ContDiffOn ℝ 6 F D) {ε : ℝ} {z : ParamSpace p} (hu : (ε, z) ∈ D)
    (a b c d : Fin p) :
    deriv (fun s : ℝ ↦ deriv (fun t ↦ paramG4 (fun w ↦ F (t, w)) z a b c d) s) ε =
      paramG4 (fun w : ParamSpace p ↦ deriv (fun s ↦ deriv (fun t ↦ F (t, w)) s) ε)
        z a b c d := by
  have hF_d : ContDiffOn ℝ (4 + 1 : ℕ)
      (fun u : ℝ × ParamSpace p ↦ deriv (fun t ↦ F (t, u.2)) u.1) D :=
    contDiffOn_slice_deriv hD (by simpa using hF)
  have hopen_t : IsOpen ((fun t : ℝ ↦ (t, z)) ⁻¹' D) :=
    hD.preimage (continuous_id.prodMk continuous_const)
  have hev : (fun s : ℝ ↦ deriv (fun t ↦ paramG4 (fun w ↦ F (t, w)) z a b c d) s) =ᶠ[𝓝 ε]
      fun s ↦ paramG4 (fun w ↦ deriv (fun t ↦ F (t, w)) s) z a b c d := by
    filter_upwards [hopen_t.mem_nhds hu] with s hs
    exact deriv_slice_paramG4_comm hD (hF.of_le (by norm_num)) hs a b c d
  rw [hev.deriv_eq]
  exact deriv_slice_paramG4_comm hD hF_d hu a b c d

end SmoothCoupledCommutation

end Papers.arxiv_2305_16050
