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
public import Papers.arxiv_2305_16050.Phi4Integral
public import Papers.arxiv_2305_16050.GaussianModel
public import Papers.arxiv_2305_16050.GaussianWick
public import Papers.arxiv_2305_16050.GaussianQuarticVar
public import Papers.arxiv_2305_16050.CoupledSmoothness
public import Papers.arxiv_2305_16050.PerturbativeW
public import Papers.arxiv_2305_16050.PerturbativeGreens

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Second-Order Perturbative Expansion of Connected Green's Functions

Second-order coupling (`ε`) derivatives at `ε = 0` and `V₁ = 0` of `G₂` and `G₄` for the
`C^k`-regularized interacting $\Phi^4$ free energy `phi4CoupledFreeEnergy k N V₄`, verifying
Appendix C (`Fig. 9`, `Fig. 11`, `Fig. 12`) bare-leg contributions.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2305_16050.half_deriv2_coupling_paramG2_zero_v1_zero`,
  `Papers.arxiv_2305_16050.deriv2_coupling_paramG2_zero_v1_zero`: second-order `G₂` expansion.
* `Papers.arxiv_2305_16050.half_deriv2_coupling_paramG4_zero`,
  `Papers.arxiv_2305_16050.deriv2_coupling_paramG4_zero`: bare-leg second-order `G₄` expansion.

## Source correspondence

Formalizes Appendix C (`sec:appendix_concreteExample`, `Fig. 9`, `Fig. 11`, `Fig. 12`,
`Paper.tex:909-953`) of `Paper.tex` (arXiv:2305.16050v2).
-/

public section

noncomputable section

open Filter Matrix MeasureTheory Metric Set Topology
open scoped RealInnerProductSpace ContDiff

namespace Papers.arxiv_2305_16050

section HomogPolyHelpers

variable {p : ℕ}

private structure IsHomogPoly (d : ℕ) (g : FieldSpace p → ℝ) : Prop where
  cd : ContDiff ℝ ∞ g
  homog : ∀ t : ℝ, t ≠ 0 → ∀ u : FieldSpace p, g (t • u) = t ^ d * g u

private lemma isHomogPoly_const (c : ℝ) :
    IsHomogPoly 0 (fun _ : FieldSpace p ↦ c) :=
  ⟨contDiff_const, fun _ _ _ ↦ by simp⟩

private lemma isHomogPoly_mu (G₀ : Matrix (Fin p) (Fin p) ℝ) (c : Fin p) :
    IsHomogPoly 1 (fun u : FieldSpace p ↦ (G₀.toEuclideanLin u) c) := by
  let L : FieldSpace p →L[ℝ] ℝ :=
    (EuclideanSpace.proj c).comp (Matrix.toEuclideanCLM (𝕜 := ℝ) G₀)
  have hL : (fun u : FieldSpace p ↦ (G₀.toEuclideanLin u) c) = L := by
    ext u; simp [L, Matrix.toEuclideanCLM_apply]
  have hLa (v : FieldSpace p) : (G₀.toEuclideanLin v) c = L v := congrFun hL v
  refine ⟨by rw [hL]; exact L.contDiff, fun t _ u ↦ ?_⟩
  rw [hLa (t • u), hLa u, map_smul, smul_eq_mul, pow_one]

private lemma IsHomogPoly.add {d : ℕ} {f g : FieldSpace p → ℝ}
    (hf : IsHomogPoly d f) (hg : IsHomogPoly d g) :
    IsHomogPoly d (fun u ↦ f u + g u) :=
  ⟨hf.cd.add hg.cd, fun t ht u ↦ by rw [hf.homog t ht u, hg.homog t ht u, mul_add]⟩

private lemma IsHomogPoly.const_mul {d : ℕ} {f : FieldSpace p → ℝ}
    (hf : IsHomogPoly d f) (c : ℝ) :
    IsHomogPoly d (fun u ↦ c * f u) :=
  ⟨ContDiff.mul contDiff_const hf.cd, fun t ht u ↦ by rw [hf.homog t ht u]; ring⟩

private lemma IsHomogPoly.mul {d₁ d₂ : ℕ} {f g : FieldSpace p → ℝ}
    (hf : IsHomogPoly d₁ f) (hg : IsHomogPoly d₂ g) :
    IsHomogPoly (d₁ + d₂) (fun u ↦ f u * g u) :=
  ⟨hf.cd.mul hg.cd, fun t ht u ↦ by rw [hf.homog t ht u, hg.homog t ht u, pow_add]; ring⟩

private lemma isHomogPoly_sum {ι : Type*} (s : Finset ι) (d : ℕ) (f : ι → FieldSpace p → ℝ)
    (hf : ∀ i ∈ s, IsHomogPoly d (f i)) :
    IsHomogPoly d (fun u ↦ ∑ i ∈ s, f i u) :=
  ⟨ContDiff.sum fun i hi ↦ (hf i hi).cd, fun t ht u ↦ by
    simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i hi ↦ (hf i hi).homog t ht u⟩

private lemma isHomogPoly_sum8 (d : ℕ)
    (f : Fin p → Fin p → Fin p → Fin p → Fin p → Fin p → Fin p → Fin p → FieldSpace p → ℝ)
    (hf : ∀ i₁ i₂ i₃ i₄ i₅ i₆ i₇ i₈, IsHomogPoly d (f i₁ i₂ i₃ i₄ i₅ i₆ i₇ i₈)) :
    IsHomogPoly d (fun u ↦ ∑ i₁ : Fin p, ∑ i₂ : Fin p, ∑ i₃ : Fin p, ∑ i₄ : Fin p,
      ∑ i₅ : Fin p, ∑ i₆ : Fin p, ∑ i₇ : Fin p, ∑ i₈ : Fin p,
      f i₁ i₂ i₃ i₄ i₅ i₆ i₇ i₈ u) :=
  isHomogPoly_sum _ d _ fun i₁ _ ↦ isHomogPoly_sum _ d _ fun i₂ _ ↦
    isHomogPoly_sum _ d _ fun i₃ _ ↦ isHomogPoly_sum _ d _ fun i₄ _ ↦
    isHomogPoly_sum _ d _ fun i₅ _ ↦ isHomogPoly_sum _ d _ fun i₆ _ ↦
    isHomogPoly_sum _ d _ fun i₇ _ ↦ isHomogPoly_sum _ d _ fun i₈ _ ↦
    hf i₁ i₂ i₃ i₄ i₅ i₆ i₇ i₈

private lemma isHomogPoly_dE {d : ℕ} {g : FieldSpace p → ℝ}
    (hg : IsHomogPoly (d + 1) g) (a : Fin p) : IsHomogPoly d (dE g a) := by
  refine ⟨contDiff_iff_contDiffAt.mpr fun x ↦ contDiffAt_dE_top hg.cd.contDiffAt a, fun t ht u ↦ ?_⟩
  have h1 : HasFDerivAt (fun v : FieldSpace p ↦ g (t • v))
      ((fderiv ℝ g (t • u)).comp (t • ContinuousLinearMap.id ℝ (FieldSpace p))) u :=
    (hg.cd.differentiable (by simp) (t • u)).hasFDerivAt.comp u ((hasFDerivAt_id u).const_smul t)
  have h2 : HasFDerivAt (fun v : FieldSpace p ↦ t ^ (d + 1) * g v)
      (t ^ (d + 1) • fderiv ℝ g u) u :=
    (hg.cd.differentiable (by simp) u).hasFDerivAt.const_mul (t ^ (d + 1))
  have heq : (fun v : FieldSpace p ↦ g (t • v)) = fun v ↦ t ^ (d + 1) * g v :=
    funext (hg.homog t ht)
  rw [heq] at h1
  have hf := h1.unique h2
  have happ := congrArg (fun L : FieldSpace p →L[ℝ] ℝ ↦ L (eVec a)) hf
  simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
    smul_eq_mul, map_smul] at happ
  rw [dE_def, dE_def]
  rw [pow_succ', mul_assoc] at happ
  exact mul_left_cancel₀ ht happ

private lemma isHomogPoly_zero_at_zero {d : ℕ} (hd : 1 ≤ d) {g : FieldSpace p → ℝ}
    (hg : IsHomogPoly d g) : g 0 = 0 := by
  have h := hg.homog 2 (by norm_num) 0
  rw [smul_zero] at h
  have hpow : (2 : ℝ) ^ d ≠ 1 := (one_lt_pow₀ (by norm_num) (by omega)).ne'
  exact eq_zero_of_mul_eq_self_left hpow h.symm

private lemma isHomogPoly_deg0_const {g : FieldSpace p → ℝ} (hg : IsHomogPoly 0 g)
    (u : FieldSpace p) : g u = g 0 := by
  have htend0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) := by
    simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have htend : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ • u) atTop (𝓝 ((0 : ℝ) • u)) :=
    htend0.smul_const u
  rw [zero_smul] at htend
  have hlim : Tendsto (fun n : ℕ ↦ g (((n : ℝ) + 1)⁻¹ • u)) atTop (𝓝 (g 0)) :=
    hg.cd.continuous.continuousAt.tendsto.comp htend
  have hconst : (fun n : ℕ ↦ g (((n : ℝ) + 1)⁻¹ • u)) = fun _ ↦ g u := funext fun n ↦ by
    have hne : ((n : ℝ) + 1)⁻¹ ≠ 0 := inv_ne_zero (by positivity)
    rw [hg.homog _ hne u, pow_zero, one_mul]
  rw [hconst] at hlim
  exact tendsto_const_nhds_iff.mp hlim

private lemma dE_homogPoly_deg0 {g : FieldSpace p → ℝ} (hg : IsHomogPoly 0 g)
    (a : Fin p) (u : FieldSpace p) : dE g a u = 0 := by
  have hconst : g = fun _ ↦ g 0 := funext (isHomogPoly_deg0_const hg)
  rw [hconst, dE_const_field]

private lemma dE2_zero_of_homogPoly_ge3 {d : ℕ} (hd : 3 ≤ d) {g : FieldSpace p → ℝ}
    (hg : IsHomogPoly d g) (a b : Fin p) : dE (dE g a) b 0 = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 3 := ⟨d - 3, by omega⟩
  exact isHomogPoly_zero_at_zero (by omega)
    (isHomogPoly_dE (isHomogPoly_dE hg a) b)

private lemma dE2_zero_of_homogPoly_deg0 {g : FieldSpace p → ℝ} (hg : IsHomogPoly 0 g)
    (a b : Fin p) (w₁ : FieldSpace p) : dE (dE g a) b w₁ = 0 := by
  have heq : dE g a = fun _ ↦ 0 := funext (dE_homogPoly_deg0 hg a)
  rw [heq, dE_const_field]

private lemma dE4_zero_of_homogPoly_ge5 {d : ℕ} (hd : 5 ≤ d) {g : FieldSpace p → ℝ}
    (hg : IsHomogPoly d g) (a b c e : Fin p) : dE (dE (dE (dE g a) b) c) e 0 = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 5 := ⟨d - 5, by omega⟩
  exact isHomogPoly_zero_at_zero (by omega)
    (isHomogPoly_dE (isHomogPoly_dE (isHomogPoly_dE (isHomogPoly_dE hg a) b) c) e)

private lemma dE4_zero_of_homogPoly_deg2 {g : FieldSpace p → ℝ} (hg : IsHomogPoly 2 g)
    (a b c e : Fin p) (w₁ : FieldSpace p) : dE (dE (dE (dE g a) b) c) e w₁ = 0 := by
  have h0 : IsHomogPoly 0 (dE (dE g a) b) := isHomogPoly_dE (isHomogPoly_dE hg a) b
  have heq : dE (dE (dE g a) b) c = fun _ ↦ 0 := funext (dE_homogPoly_deg0 h0 c)
  rw [heq, dE_const_field]

private lemma dE4_zero_of_homogPoly_deg0 {g : FieldSpace p → ℝ} (hg : IsHomogPoly 0 g)
    (a b c e : Fin p) (w₁ : FieldSpace p) : dE (dE (dE (dE g a) b) c) e w₁ = 0 := by
  have heq1 : dE g a = fun _ ↦ 0 := funext (dE_homogPoly_deg0 hg a)
  have heq2 : dE (dE g a) b = fun _ ↦ 0 := funext fun u ↦ by rw [heq1, dE_const_field]
  have heq3 : dE (dE (dE g a) b) c = fun _ ↦ 0 := funext fun u ↦ by rw [heq2, dE_const_field]
  rw [heq3, dE_const_field]

private lemma dE_add_cd {f g : FieldSpace p → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (a : Fin p) (w₁ : FieldSpace p) :
    dE (fun u ↦ f u + g u) a w₁ = dE f a w₁ + dE g a w₁ :=
  dE_add (hf.differentiable (by simp) w₁) (hg.differentiable (by simp) w₁) a

private lemma dE2_add_cd {f g : FieldSpace p → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (a b : Fin p) (w₁ : FieldSpace p) :
    dE (dE (fun u ↦ f u + g u) a) b w₁ = dE (dE f a) b w₁ + dE (dE g a) b w₁ := by
  have h1 : dE (fun u ↦ f u + g u) a = fun u ↦ dE f a u + dE g a u :=
    funext (dE_add_cd hf hg a)
  rw [h1]
  exact dE_add_cd (contDiff_iff_contDiffAt.mpr fun x ↦ contDiffAt_dE_top hf.contDiffAt a)
    (contDiff_iff_contDiffAt.mpr fun x ↦ contDiffAt_dE_top hg.contDiffAt a) b w₁

private lemma dE3_add_cd {f g : FieldSpace p → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (a b c : Fin p) (w₁ : FieldSpace p) :
    dE (dE (dE (fun u ↦ f u + g u) a) b) c w₁ =
      dE (dE (dE f a) b) c w₁ + dE (dE (dE g a) b) c w₁ := by
  have hf1 : ContDiff ℝ ∞ (dE f a) :=
    contDiff_iff_contDiffAt.mpr fun x ↦ contDiffAt_dE_top hf.contDiffAt a
  have hg1 : ContDiff ℝ ∞ (dE g a) :=
    contDiff_iff_contDiffAt.mpr fun x ↦ contDiffAt_dE_top hg.contDiffAt a
  have hf2 : ContDiff ℝ ∞ (dE (dE f a) b) :=
    contDiff_iff_contDiffAt.mpr fun x ↦ contDiffAt_dE_top hf1.contDiffAt b
  have hg2 : ContDiff ℝ ∞ (dE (dE g a) b) :=
    contDiff_iff_contDiffAt.mpr fun x ↦ contDiffAt_dE_top hg1.contDiffAt b
  have h12 : dE (dE (fun u ↦ f u + g u) a) b = fun u ↦ dE (dE f a) b u + dE (dE g a) b u :=
    funext (dE2_add_cd hf hg a b)
  rw [h12]
  exact dE_add_cd hf2 hg2 c w₁

private lemma dE4_add_cd {f g : FieldSpace p → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (a b c e : Fin p) (w₁ : FieldSpace p) :
    dE (dE (dE (dE (fun u ↦ f u + g u) a) b) c) e w₁ =
      dE (dE (dE (dE f a) b) c) e w₁ + dE (dE (dE (dE g a) b) c) e w₁ := by
  have hf1 : ContDiff ℝ ∞ (dE f a) :=
    contDiff_iff_contDiffAt.mpr fun x ↦ contDiffAt_dE_top hf.contDiffAt a
  have hg1 : ContDiff ℝ ∞ (dE g a) :=
    contDiff_iff_contDiffAt.mpr fun x ↦ contDiffAt_dE_top hg.contDiffAt a
  have hf2 : ContDiff ℝ ∞ (dE (dE f a) b) :=
    contDiff_iff_contDiffAt.mpr fun x ↦ contDiffAt_dE_top hf1.contDiffAt b
  have hg2 : ContDiff ℝ ∞ (dE (dE g a) b) :=
    contDiff_iff_contDiffAt.mpr fun x ↦ contDiffAt_dE_top hg1.contDiffAt b
  have h12 : dE (dE (fun u ↦ f u + g u) a) b = fun u ↦ dE (dE f a) b u + dE (dE g a) b u :=
    funext (dE2_add_cd hf hg a b)
  rw [h12]
  exact dE2_add_cd hf2 hg2 c e w₁

private lemma dE2_const_mul_cd (c : ℝ) {f : FieldSpace p → ℝ} (a b : Fin p) (w₁ : FieldSpace p) :
    dE (dE (fun u ↦ c * f u) a) b w₁ = c * dE (dE f a) b w₁ := by
  have heq : dE (fun u ↦ c * f u) a = fun u ↦ c * dE f a u := funext fun u ↦ dE_const_mul c f a u
  rw [heq]; exact dE_const_mul c (dE f a) b w₁

private lemma dE3_const_mul_cd (r : ℝ) {f : FieldSpace p → ℝ} (a b c : Fin p)
    (w₁ : FieldSpace p) :
    dE (dE (dE (fun u ↦ r * f u) a) b) c w₁ = r * dE (dE (dE f a) b) c w₁ := by
  have h12 : dE (dE (fun u ↦ r * f u) a) b = fun u ↦ r * dE (dE f a) b u :=
    funext (dE2_const_mul_cd r a b)
  rw [h12]; exact dE_const_mul r (dE (dE f a) b) c w₁

private lemma dE4_const_mul_cd (c : ℝ) {f : FieldSpace p → ℝ} (a b c₁ d₁ : Fin p)
    (w₁ : FieldSpace p) :
    dE (dE (dE (dE (fun u ↦ c * f u) a) b) c₁) d₁ w₁ =
      c * dE (dE (dE (dE f a) b) c₁) d₁ w₁ := by
  have h12 : dE (dE (fun u ↦ c * f u) a) b = fun u ↦ c * dE (dE f a) b u :=
    funext (dE2_const_mul_cd c a b)
  rw [h12]; exact dE2_const_mul_cd c c₁ d₁ w₁

private lemma dE2_sum_field {ι : Type*} (s : Finset ι) (f : ι → FieldSpace p → ℝ)
    (hf : ∀ i ∈ s, ContDiff ℝ ∞ (f i)) (a b : Fin p) (w₁ : FieldSpace p) :
    dE (dE (fun u ↦ ∑ i ∈ s, f i u) a) b w₁ = ∑ i ∈ s, dE (dE (f i) a) b w₁ := by
  have hd1 : dE (fun u ↦ ∑ i ∈ s, f i u) a = fun u ↦ ∑ i ∈ s, dE (f i) a u :=
    funext fun u ↦ dE_sum_field s f (fun i hi ↦ (hf i hi).differentiable (by simp)) a u
  rw [hd1]
  exact dE_sum_field s (fun i u ↦ dE (f i) a u) (fun i hi ↦
    (contDiff_iff_contDiffAt.mpr fun x ↦ contDiffAt_dE_top (hf i hi).contDiffAt a).differentiable
      (by simp)) b w₁

private lemma dE4_sum_field {ι : Type*} (s : Finset ι) (f : ι → FieldSpace p → ℝ)
    (hf : ∀ i ∈ s, ContDiff ℝ ∞ (f i)) (a b c e : Fin p) (w₁ : FieldSpace p) :
    dE (dE (dE (dE (fun u ↦ ∑ i ∈ s, f i u) a) b) c) e w₁ =
      ∑ i ∈ s, dE (dE (dE (dE (f i) a) b) c) e w₁ := by
  have hd1 : ∀ i ∈ s, ContDiff ℝ ∞ (dE (f i) a) := fun i hi ↦
    contDiff_iff_contDiffAt.mpr fun x ↦ contDiffAt_dE_top (hf i hi).contDiffAt a
  have hd2 : ∀ i ∈ s, ContDiff ℝ ∞ (dE (dE (f i) a) b) := fun i hi ↦
    contDiff_iff_contDiffAt.mpr fun x ↦ contDiffAt_dE_top (hd1 i hi).contDiffAt b
  have h12 : dE (dE (fun u ↦ ∑ i ∈ s, f i u) a) b = fun u ↦ ∑ i ∈ s, dE (dE (f i) a) b u :=
    funext fun u ↦ dE2_sum_field s f hf a b u
  rw [h12]
  exact dE2_sum_field s (fun i u ↦ dE (dE (f i) a) b u) hd2 c e w₁

end HomogPolyHelpers

section SecondOrderG2

variable {p : ℕ}

private lemma dE2_mu2 {G₀ : Matrix (Fin p) (Fin p) ℝ} (hG₀ : G₀.IsSymm)
    (i j a b : Fin p) (w₁ : FieldSpace p) :
    dE (dE (fun u ↦ (G₀.toEuclideanLin u) i * (G₀.toEuclideanLin u) j) a) b w₁ =
      G₀ a i * G₀ b j + G₀ b i * G₀ a j := by
  have h1 : dE (fun u ↦ (G₀.toEuclideanLin u) i * (G₀.toEuclideanLin u) j) a =
      fun u ↦ G₀ a i * (G₀.toEuclideanLin u) j + (G₀.toEuclideanLin u) i * G₀ a j :=
    funext (dE_mu2 hG₀ i j a)
  rw [h1, dE_add ((differentiable_mu G₀ j).const_mul (G₀ a i) w₁)
      ((differentiable_mu G₀ i).mul_const (G₀ a j) w₁),
    dE_const_mul, dE_mu_symm' hG₀ j b w₁]
  have hr : dE (fun u ↦ (G₀.toEuclideanLin u) i * G₀ a j) b w₁ = G₀ b i * G₀ a j := by
    rw [show (fun u : FieldSpace p ↦ (G₀.toEuclideanLin u) i * G₀ a j) =
        fun u ↦ G₀ a j * (G₀.toEuclideanLin u) i from funext fun _ ↦ mul_comm _ _,
      dE_const_mul, dE_mu_symm' hG₀ i b w₁, mul_comm]
  rw [hr]

private lemma dE2_quadSymm (G₀ : Matrix (Fin p) (Fin p) ℝ) (hG₀ : G₀.IsSymm)
    (C : Fin p → Fin p → ℝ) (hC : ∀ i j, C j i = C i j) (a b : Fin p) (w₁ : FieldSpace p) :
    dE (dE (fun u ↦ ∑ i : Fin p, ∑ j : Fin p,
        C i j * ((G₀.toEuclideanLin u) i * (G₀.toEuclideanLin u) j)) a) b w₁ =
      2 * ∑ i : Fin p, ∑ j : Fin p, C i j * G₀ a i * G₀ b j := by
  have hp (i j : Fin p) : ContDiff ℝ ∞
      (fun u : FieldSpace p ↦ C i j * ((G₀.toEuclideanLin u) i * (G₀.toEuclideanLin u) j)) :=
    (((isHomogPoly_mu G₀ i).mul (isHomogPoly_mu G₀ j)).const_mul (C i j)).cd
  rw [dE2_sum_field Finset.univ _ (fun i _ ↦ ContDiff.sum fun j _ ↦ hp i j)]
  have hsum : (∑ i : Fin p, dE (dE (fun u ↦ ∑ j : Fin p,
        C i j * ((G₀.toEuclideanLin u) i * (G₀.toEuclideanLin u) j)) a) b w₁) =
      ∑ i : Fin p, ∑ j : Fin p, C i j * (G₀ a i * G₀ b j + G₀ b i * G₀ a j) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [dE2_sum_field Finset.univ _ (fun j _ ↦ hp i j)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [dE2_const_mul_cd (C i j) a b w₁, dE2_mu2 hG₀ i j a b w₁]
  rw [hsum]
  have hsplit : (∑ i : Fin p, ∑ j : Fin p, C i j * (G₀ a i * G₀ b j + G₀ b i * G₀ a j)) =
      (∑ i : Fin p, ∑ j : Fin p, C i j * G₀ a i * G₀ b j) +
        (∑ i : Fin p, ∑ j : Fin p, C i j * G₀ b i * G₀ a j) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hswap : (∑ i : Fin p, ∑ j : Fin p, C i j * G₀ b i * G₀ a j) =
      ∑ i : Fin p, ∑ j : Fin p, C i j * G₀ a i * G₀ b j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hC j i]; ring
  rw [hsplit, hswap]; ring

private lemma sum3_pull3' {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (f : α → β → γ → ℝ) :
    (∑ a : α, ∑ b : β, ∑ c : γ, f a b c) = ∑ c : γ, ∑ a : α, ∑ b : β, f a b c := by
  have h1 : (∑ a : α, ∑ b : β, ∑ c : γ, f a b c) = ∑ a : α, ∑ c : γ, ∑ b : β, f a b c :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  exact h1.trans Finset.sum_comm

private lemma tad_factor {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ} (hV₄ : IsSymm4Tensor V₄)
    (G₀ : Matrix (Fin p) (Fin p) ℝ) (i j : Fin p) :
    (∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
        V₄ i b c d * V₄ j f g h * G₀ b c * G₀ d f * G₀ g h) =
      ∑ d : Fin p, ∑ f : Fin p,
        (∑ b : Fin p, ∑ c : Fin p, V₄ i d b c * G₀ b c) *
          G₀ d f *
          (∑ g : Fin p, ∑ h : Fin p, V₄ j f g h * G₀ g h) := by
  have hpull1 :
      (∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
          V₄ i b c d * V₄ j f g h * G₀ b c * G₀ d f * G₀ g h) =
        ∑ d : Fin p, ∑ b : Fin p, ∑ c : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
          V₄ i d b c * V₄ j f g h * G₀ b c * G₀ d f * G₀ g h := by
    rw [sum3_pull3' (fun b c d ↦ ∑ f, ∑ g, ∑ h, V₄ i b c d * V₄ j f g h * G₀ b c * G₀ d f * G₀ g h)]
    refine Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun f _ ↦
      Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun h _ ↦ ?_
    rw [← hV₄.swap23 i b c d, hV₄.swap12 i d b c]
  rw [hpull1]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [sum3_pull3' (fun b c f ↦ ∑ g, ∑ h, V₄ i d b c * V₄ j f g h * G₀ b c * G₀ d f * G₀ g h)]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  simp_rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦
    Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun h _ ↦ by ring

private lemma symm_T4_coeff {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ} (hV₄ : IsSymm4Tensor V₄)
    {G₀ : Matrix (Fin p) (Fin p) ℝ} (hG₀ : G₀.IsSymm) (i j : Fin p) :
    (∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
        V₄ j b c d * V₄ i f g h * G₀ b c * G₀ d f * G₀ g h) =
      ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
        V₄ i b c d * V₄ j f g h * G₀ b c * G₀ d f * G₀ g h := by
  rw [tad_factor hV₄ G₀ j i, tad_factor hV₄ G₀ i j, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun f _ ↦ ?_
  rw [hG₀.apply d f]; ring

private lemma symm_T5_coeff {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ} (hV₄ : IsSymm4Tensor V₄)
    (G₀ : Matrix (Fin p) (Fin p) ℝ) (i j : Fin p) :
    (∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
        V₄ j i c d * V₄ b f g h * G₀ c b * G₀ d f * G₀ g h) =
      ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
        V₄ i j c d * V₄ b f g h * G₀ c b * G₀ d f * G₀ g h := by
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦
    Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun f _ ↦
    Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun h _ ↦ ?_
  rw [hV₄.swap01 i j c d]

private lemma sum_pull_outer3 {α : Type*} [AddCommMonoid α]
    (ψ : Fin p → Fin p → Fin p → Fin p → α) :
    (∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p, ∑ f : Fin p, ψ b c d f) =
      ∑ f : Fin p, ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p, ψ b c d f := by
  have h1 : (∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p, ∑ f : Fin p, ψ b c d f) =
      ∑ b : Fin p, ∑ f : Fin p, ∑ c : Fin p, ∑ d : Fin p, ψ b c d f := by
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have h2 : (∑ c : Fin p, ∑ d : Fin p, ∑ f : Fin p, ψ b c d f) =
        ∑ c : Fin p, ∑ f : Fin p, ∑ d : Fin p, ψ b c d f :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    exact h2.trans Finset.sum_comm
  exact h1.trans Finset.sum_comm

private lemma sum3_swap3 {α : Type*} [AddCommMonoid α]
    (φ : Fin p → Fin p → Fin p → Fin p → Fin p → Fin p → α) :
    (∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
        φ b c d f g h) =
      ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p, ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p,
        φ b c d f g h := by
  rw [sum_pull_outer3 (fun b c d f ↦ ∑ g, ∑ h, φ b c d f g h)]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [sum_pull_outer3 (fun b c d g ↦ ∑ h, φ b c d f g h)]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  exact sum_pull_outer3 (fun b c d h ↦ φ b c d f g h)

private lemma symm_T6_coeff (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ)
    {G₀ : Matrix (Fin p) (Fin p) ℝ} (hG₀ : G₀.IsSymm) (i j : Fin p) :
    (∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
        V₄ j b c d * V₄ i f g h * G₀ b f * G₀ c g * G₀ d h) =
      ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
        V₄ i b c d * V₄ j f g h * G₀ b f * G₀ c g * G₀ d h := by
  rw [sum3_swap3 (fun b c d f g h ↦ V₄ j b c d * V₄ i f g h * G₀ b f * G₀ c g * G₀ d h)]
  refine Finset.sum_congr rfl fun f _ ↦ Finset.sum_congr rfl fun g _ ↦
    Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun b _ ↦
    Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
  rw [hG₀.apply f b, hG₀.apply g c, hG₀.apply h d]; ring

private def g2C4 (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ) (G₀ : Matrix (Fin p) (Fin p) ℝ)
    (i j : Fin p) : ℝ :=
  ∑ b', ∑ c', ∑ d', ∑ f', ∑ g', ∑ h',
    V₄ i b' c' d' * V₄ j f' g' h' * G₀ b' c' * G₀ d' f' * G₀ g' h'

private def g2C5 (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ) (G₀ : Matrix (Fin p) (Fin p) ℝ)
    (i j : Fin p) : ℝ :=
  ∑ b', ∑ c', ∑ d', ∑ f', ∑ g', ∑ h',
    V₄ i j c' d' * V₄ b' f' g' h' * G₀ c' b' * G₀ d' f' * G₀ g' h'

private def g2C6 (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ) (G₀ : Matrix (Fin p) (Fin p) ℝ)
    (i j : Fin p) : ℝ :=
  ∑ b', ∑ c', ∑ d', ∑ f', ∑ g', ∑ h',
    V₄ i b' c' d' * V₄ j f' g' h' * G₀ b' f' * G₀ c' g' * G₀ d' h'

private lemma sum_quad_mul_eq (C : Fin p → Fin p → ℝ)
    (K : Fin p → Fin p → Fin p → Fin p → Fin p → Fin p → Fin p → Fin p → ℝ)
    (hC : ∀ i j, C i j = ∑ x₁, ∑ x₂, ∑ x₃, ∑ x₄, ∑ x₅, ∑ x₆, K i j x₁ x₂ x₃ x₄ x₅ x₆)
    (G₀ : Matrix (Fin p) (Fin p) ℝ) (u : FieldSpace p) :
    (∑ i : Fin p, ∑ j : Fin p, C i j * ((G₀.toEuclideanLin u) i * (G₀.toEuclideanLin u) j)) =
      ∑ i : Fin p, ∑ j : Fin p, ∑ x₁ : Fin p, ∑ x₂ : Fin p, ∑ x₃ : Fin p, ∑ x₄ : Fin p,
        ∑ x₅ : Fin p, ∑ x₆ : Fin p,
          K i j x₁ x₂ x₃ x₄ x₅ x₆ * (G₀.toEuclideanLin u) i * (G₀.toEuclideanLin u) j := by
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hC i j]
  simp_rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma sum_quad_outer_mul_eq (C : Fin p → Fin p → ℝ)
    (K : Fin p → Fin p → Fin p → Fin p → Fin p → Fin p → Fin p → Fin p → ℝ)
    (hC : ∀ i j, C i j = ∑ x₁, ∑ x₂, ∑ x₃, ∑ x₄, ∑ x₅, ∑ x₆, K i j x₁ x₂ x₃ x₄ x₅ x₆)
    (G₀ : Matrix (Fin p) (Fin p) ℝ) (a b : Fin p) :
    (∑ i : Fin p, ∑ j : Fin p, C i j * G₀ a i * G₀ b j) =
      ∑ i : Fin p, ∑ j : Fin p, ∑ x₁ : Fin p, ∑ x₂ : Fin p, ∑ x₃ : Fin p, ∑ x₄ : Fin p,
        ∑ x₅ : Fin p, ∑ x₆ : Fin p, K i j x₁ x₂ x₃ x₄ x₅ x₆ * G₀ a i * G₀ b j := by
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hC i j]
  simp_rw [Finset.sum_mul]

private lemma dE2_halfVar_poly {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ} (hV₄ : IsSymm4Tensor V₄)
    {G₀ : Matrix (Fin p) (Fin p) ℝ} (hG₀ : G₀.IsSymm) (c78 : ℝ) (a b : Fin p) :
    let F1 : FieldSpace p → ℝ := fun u ↦ (1 / 72 : ℝ) *
      ∑ x₁, ∑ x₂, ∑ x₃, ∑ x₄, ∑ x₅, ∑ x₆, ∑ x₇, ∑ x₈,
        V₄ x₁ x₂ x₃ x₄ * V₄ x₅ x₆ x₇ x₈ * (G₀.toEuclideanLin u) x₁ *
          (G₀.toEuclideanLin u) x₂ * (G₀.toEuclideanLin u) x₃ *
          (G₀.toEuclideanLin u) x₅ * (G₀.toEuclideanLin u) x₆ *
          (G₀.toEuclideanLin u) x₇ * G₀ x₄ x₈
    let F2 : FieldSpace p → ℝ := fun u ↦ (1 / 16 : ℝ) *
      ∑ x₁, ∑ x₂, ∑ x₃, ∑ x₄, ∑ x₅, ∑ x₆, ∑ x₇, ∑ x₈,
        V₄ x₁ x₂ x₃ x₄ * V₄ x₅ x₆ x₇ x₈ * (G₀.toEuclideanLin u) x₁ *
          (G₀.toEuclideanLin u) x₂ * (G₀.toEuclideanLin u) x₅ *
          (G₀.toEuclideanLin u) x₆ * G₀ x₃ x₇ * G₀ x₄ x₈
    let F3 : FieldSpace p → ℝ := fun u ↦ (1 / 12 : ℝ) *
      ∑ x₁, ∑ x₂, ∑ x₃, ∑ x₄, ∑ x₅, ∑ x₆, ∑ x₇, ∑ x₈,
        V₄ x₁ x₂ x₃ x₄ * V₄ x₅ x₆ x₇ x₈ * (G₀.toEuclideanLin u) x₁ *
          (G₀.toEuclideanLin u) x₂ * (G₀.toEuclideanLin u) x₃ *
          (G₀.toEuclideanLin u) x₅ * G₀ x₄ x₆ * G₀ x₇ x₈
    let F4 : FieldSpace p → ℝ := fun u ↦ (1 / 8 : ℝ) *
      ∑ i, ∑ j, g2C4 V₄ G₀ i j * ((G₀.toEuclideanLin u) i * (G₀.toEuclideanLin u) j)
    let F5 : FieldSpace p → ℝ := fun u ↦ (1 / 8 : ℝ) *
      ∑ i, ∑ j, g2C5 V₄ G₀ i j * ((G₀.toEuclideanLin u) i * (G₀.toEuclideanLin u) j)
    let F6 : FieldSpace p → ℝ := fun u ↦ (1 / 12 : ℝ) *
      ∑ i, ∑ j, g2C6 V₄ G₀ i j * ((G₀.toEuclideanLin u) i * (G₀.toEuclideanLin u) j)
    dE (dE (fun u₁ ↦ 2 * (F1 u₁ + F2 u₁ + F3 u₁ + F4 u₁ + F5 u₁ + F6 u₁ + c78)) a) b 0 =
      (1 / 2 : ℝ) * ∑ i : Fin p, ∑ j : Fin p, g2C4 V₄ G₀ i j * G₀ a i * G₀ b j +
        (1 / 2 : ℝ) * ∑ i : Fin p, ∑ j : Fin p, g2C5 V₄ G₀ i j * G₀ a i * G₀ b j +
        (1 / 3 : ℝ) * ∑ i : Fin p, ∑ j : Fin p, g2C6 V₄ G₀ i j * G₀ a i * G₀ b j := by
  intro F1 F2 F3 F4 F5 F6
  have hP1 : IsHomogPoly 6 F1 := (isHomogPoly_sum8 6 _ fun x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ ↦ by
    have h := ((((((isHomogPoly_mu G₀ x₁).mul (isHomogPoly_mu G₀ x₂)).mul
      (isHomogPoly_mu G₀ x₃)).mul (isHomogPoly_mu G₀ x₅)).mul
      (isHomogPoly_mu G₀ x₆)).mul (isHomogPoly_mu G₀ x₇)).const_mul
      (V₄ x₁ x₂ x₃ x₄ * V₄ x₅ x₆ x₇ x₈ * G₀ x₄ x₈)
    simpa [mul_assoc, mul_left_comm, mul_comm] using h).const_mul (1 / 72 : ℝ)
  have hP2 : IsHomogPoly 4 F2 := (isHomogPoly_sum8 4 _ fun x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ ↦ by
    have h := ((((isHomogPoly_mu G₀ x₁).mul (isHomogPoly_mu G₀ x₂)).mul
      (isHomogPoly_mu G₀ x₅)).mul (isHomogPoly_mu G₀ x₆)).const_mul
      (V₄ x₁ x₂ x₃ x₄ * V₄ x₅ x₆ x₇ x₈ * G₀ x₃ x₇ * G₀ x₄ x₈)
    simpa [mul_assoc, mul_left_comm, mul_comm] using h).const_mul (1 / 16 : ℝ)
  have hP3 : IsHomogPoly 4 F3 := (isHomogPoly_sum8 4 _ fun x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ ↦ by
    have h := ((((isHomogPoly_mu G₀ x₁).mul (isHomogPoly_mu G₀ x₂)).mul
      (isHomogPoly_mu G₀ x₃)).mul (isHomogPoly_mu G₀ x₅)).const_mul
      (V₄ x₁ x₂ x₃ x₄ * V₄ x₅ x₆ x₇ x₈ * G₀ x₄ x₆ * G₀ x₇ x₈)
    simpa [mul_assoc, mul_left_comm, mul_comm] using h).const_mul (1 / 12 : ℝ)
  have hPq (C : Fin p → Fin p → ℝ) : IsHomogPoly 2
      (fun u ↦ ∑ i, ∑ j, C i j * ((G₀.toEuclideanLin u) i * (G₀.toEuclideanLin u) j)) :=
    isHomogPoly_sum _ 2 _ fun i _ ↦ isHomogPoly_sum _ 2 _ fun j _ ↦
      ((isHomogPoly_mu G₀ i).mul (isHomogPoly_mu G₀ j)).const_mul (C i j)
  have hP4 : IsHomogPoly 2 F4 := (hPq (g2C4 V₄ G₀)).const_mul (1 / 8 : ℝ)
  have hP5 : IsHomogPoly 2 F5 := (hPq (g2C5 V₄ G₀)).const_mul (1 / 8 : ℝ)
  have hP6 : IsHomogPoly 2 F6 := (hPq (g2C6 V₄ G₀)).const_mul (1 / 12 : ℝ)
  have hP78 : IsHomogPoly 0 (fun _ : FieldSpace p ↦ c78) := isHomogPoly_const c78
  rw [dE2_const_mul_cd,
    dE2_add_cd (((((hP1.cd.add hP2.cd).add hP3.cd).add hP4.cd).add hP5.cd).add hP6.cd) hP78.cd,
    dE2_add_cd ((((hP1.cd.add hP2.cd).add hP3.cd).add hP4.cd).add hP5.cd) hP6.cd,
    dE2_add_cd (((hP1.cd.add hP2.cd).add hP3.cd).add hP4.cd) hP5.cd,
    dE2_add_cd ((hP1.cd.add hP2.cd).add hP3.cd) hP4.cd,
    dE2_add_cd (hP1.cd.add hP2.cd) hP3.cd,
    dE2_add_cd hP1.cd hP2.cd,
    dE2_zero_of_homogPoly_ge3 (by norm_num) hP1 a b,
    dE2_zero_of_homogPoly_ge3 (by norm_num) hP2 a b,
    dE2_zero_of_homogPoly_ge3 (by norm_num) hP3 a b,
    dE2_zero_of_homogPoly_deg0 hP78 a b 0]
  simp only [zero_add, add_zero, F4, F5, F6, dE2_const_mul_cd]
  rw [dE2_quadSymm G₀ hG₀ (g2C4 V₄ G₀) (symm_T4_coeff hV₄ hG₀) a b 0,
    dE2_quadSymm G₀ hG₀ (g2C5 V₄ G₀) (symm_T5_coeff hV₄ G₀) a b 0,
    dE2_quadSymm G₀ hG₀ (g2C6 V₄ G₀) (symm_T6_coeff V₄ hG₀) a b 0]
  ring

private lemma dE2_halfVar_v1_zero {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ}
    (hV₄ : IsSymm4Tensor V₄) {V₂ : SymMat p}
    (hV₂ : ((0 : FieldSpace p), V₂) ∈ posDefNegDomain p) (a b : Fin p) :
    let G₀ := (-(V₂ : Matrix (Fin p) (Fin p) ℝ))⁻¹
    dE (dE (fun u₁ ↦ phi4Expect 0 (u₁, V₂) (fun x ↦ phi4Quartic V₄ x ^ 2) -
        (phi4Expect 0 (u₁, V₂) (phi4Quartic V₄)) ^ 2) a) b 0 =
      (1 / 2 : ℝ) * ∑ i : Fin p, ∑ j : Fin p, g2C4 V₄ G₀ i j * G₀ a i * G₀ b j +
        (1 / 2 : ℝ) * ∑ i : Fin p, ∑ j : Fin p, g2C5 V₄ G₀ i j * G₀ a i * G₀ b j +
        (1 / 3 : ℝ) * ∑ i : Fin p, ∑ j : Fin p, g2C6 V₄ G₀ i j * G₀ a i * G₀ b j := by
  intro G₀
  have hG₀ : G₀.IsSymm := invG_isSymm hV₂
  let c78 : ℝ :=
    (1 / 16 : ℝ) * ∑ x₁, ∑ x₂, ∑ x₃, ∑ x₄, ∑ x₅, ∑ x₆, ∑ x₇, ∑ x₈,
        V₄ x₁ x₂ x₅ x₆ * G₀ x₅ x₆ * G₀ x₁ x₃ * G₀ x₂ x₄ * V₄ x₃ x₄ x₇ x₈ * G₀ x₇ x₈ +
      (1 / 48 : ℝ) * ∑ x₁, ∑ x₂, ∑ x₃, ∑ x₄, ∑ x₅, ∑ x₆, ∑ x₇, ∑ x₈,
        V₄ x₁ x₂ x₃ x₄ * G₀ x₁ x₅ * G₀ x₂ x₆ * G₀ x₃ x₇ * G₀ x₄ x₈ * V₄ x₅ x₆ x₇ x₈
  have heq : (fun u₁ : FieldSpace p ↦ phi4Expect 0 (u₁, V₂) (fun x ↦ phi4Quartic V₄ x ^ 2) -
      (phi4Expect 0 (u₁, V₂) (phi4Quartic V₄)) ^ 2) =
      fun u₁ ↦ 2 * (
        (1 / 72 : ℝ) * ∑ x₁, ∑ x₂, ∑ x₃, ∑ x₄, ∑ x₅, ∑ x₆, ∑ x₇, ∑ x₈,
          V₄ x₁ x₂ x₃ x₄ * V₄ x₅ x₆ x₇ x₈ * (G₀.toEuclideanLin u₁) x₁ *
            (G₀.toEuclideanLin u₁) x₂ * (G₀.toEuclideanLin u₁) x₃ *
            (G₀.toEuclideanLin u₁) x₅ * (G₀.toEuclideanLin u₁) x₆ *
            (G₀.toEuclideanLin u₁) x₇ * G₀ x₄ x₈ +
        (1 / 16 : ℝ) * ∑ x₁, ∑ x₂, ∑ x₃, ∑ x₄, ∑ x₅, ∑ x₆, ∑ x₇, ∑ x₈,
          V₄ x₁ x₂ x₃ x₄ * V₄ x₅ x₆ x₇ x₈ * (G₀.toEuclideanLin u₁) x₁ *
            (G₀.toEuclideanLin u₁) x₂ * (G₀.toEuclideanLin u₁) x₅ *
            (G₀.toEuclideanLin u₁) x₆ * G₀ x₃ x₇ * G₀ x₄ x₈ +
        (1 / 12 : ℝ) * ∑ x₁, ∑ x₂, ∑ x₃, ∑ x₄, ∑ x₅, ∑ x₆, ∑ x₇, ∑ x₈,
          V₄ x₁ x₂ x₃ x₄ * V₄ x₅ x₆ x₇ x₈ * (G₀.toEuclideanLin u₁) x₁ *
            (G₀.toEuclideanLin u₁) x₂ * (G₀.toEuclideanLin u₁) x₃ *
            (G₀.toEuclideanLin u₁) x₅ * G₀ x₄ x₆ * G₀ x₇ x₈ +
        (1 / 8 : ℝ) * ∑ i, ∑ j, g2C4 V₄ G₀ i j *
          ((G₀.toEuclideanLin u₁) i * (G₀.toEuclideanLin u₁) j) +
        (1 / 8 : ℝ) * ∑ i, ∑ j, g2C5 V₄ G₀ i j *
          ((G₀.toEuclideanLin u₁) i * (G₀.toEuclideanLin u₁) j) +
        (1 / 12 : ℝ) * ∑ i, ∑ j, g2C6 V₄ G₀ i j *
          ((G₀.toEuclideanLin u₁) i * (G₀.toEuclideanLin u₁) j) + c78) := by
    ext u₁
    have hw : (u₁, V₂) ∈ posDefNegDomain p :=
      (mem_posDefNegDomain_iff (u₁, V₂)).mpr ((mem_posDefNegDomain_iff (0, V₂)).mp hV₂)
    have hhalf := halfVar_phi4Quartic_gaussian hV₄ hw
    rw [sum_quad_mul_eq (g2C4 V₄ G₀) _ (fun _ _ ↦ rfl) G₀ u₁,
      sum_quad_mul_eq (g2C5 V₄ G₀) _ (fun _ _ ↦ rfl) G₀ u₁,
      sum_quad_mul_eq (g2C6 V₄ G₀) _ (fun _ _ ↦ rfl) G₀ u₁]
    dsimp only [c78]
    linarith [hhalf]
  rw [heq]
  exact dE2_halfVar_poly hV₄ hG₀ c78 a b

/-- Exact second-order coupling derivative `(1 / 2) * d²/dε² |_{ε=0} G₂^{ab}` at `V₁ = 0` (`4 ≤ k`):
`(1/4)` double-tadpole + `(1/4)` tadpole-on-tadpole + `(1/6)` sunset. -/
theorem half_deriv2_coupling_paramG2_zero_v1_zero {k : ℕ} (hk : 4 ≤ k) {N : ℝ} (hN : 0 < N)
    {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ} (hV₄ : IsSymm4Tensor V₄)
    {V₂ : SymMat p} (hV₂ : ((0 : FieldSpace p), V₂) ∈ posDefNegDomain p) (a b : Fin p) :
    let G₀ := (-(V₂ : Matrix (Fin p) (Fin p) ℝ))⁻¹
    (1 / 2 : ℝ) * deriv (fun s : ℝ ↦ deriv (fun ε : ℝ ↦
        paramG2 (fun w ↦ phi4CoupledFreeEnergy k N V₄ (ε, w)) (0, V₂) a b) s) 0 =
      (1 / 4 : ℝ) * ∑ i : Fin p, ∑ j : Fin p, ∑ b' : Fin p, ∑ c' : Fin p,
          ∑ d' : Fin p, ∑ f' : Fin p, ∑ g' : Fin p, ∑ h' : Fin p,
            V₄ i b' c' d' * V₄ j f' g' h' * G₀ b' c' * G₀ d' f' * G₀ g' h' * G₀ a i * G₀ b j +
        (1 / 4 : ℝ) * ∑ i : Fin p, ∑ j : Fin p, ∑ b' : Fin p, ∑ c' : Fin p,
          ∑ d' : Fin p, ∑ f' : Fin p, ∑ g' : Fin p, ∑ h' : Fin p,
            V₄ i j c' d' * V₄ b' f' g' h' * G₀ c' b' * G₀ d' f' * G₀ g' h' * G₀ a i * G₀ b j +
        (1 / 6 : ℝ) * ∑ i : Fin p, ∑ j : Fin p, ∑ b' : Fin p, ∑ c' : Fin p,
          ∑ d' : Fin p, ∑ f' : Fin p, ∑ g' : Fin p, ∑ h' : Fin p,
            V₄ i b' c' d' * V₄ j f' g' h' * G₀ b' f' * G₀ c' g' * G₀ d' h' * G₀ a i * G₀ b j := by
  intro G₀
  have hk2 : 2 ≤ k := by omega
  have hcomm := deriv2_slice_paramG2_comm (isOpen_coupledPosDomain k N V₄)
    ((contDiffOn_phi4CoupledFreeEnergy k N V₄).of_le (by exact_mod_cast hk))
    (coupledPosDomain_slice_mem hN V₄ hV₂) a b
  have hev : (fun w ↦ deriv (fun s : ℝ ↦
      deriv (fun t : ℝ ↦ phi4CoupledFreeEnergy k N V₄ (t, w)) s) 0) =ᶠ[𝓝 ((0 : FieldSpace p), V₂)]
      fun w ↦ phi4Expect 0 w (fun x ↦ phi4Quartic V₄ x ^ 2) -
        (phi4Expect 0 w (phi4Quartic V₄)) ^ 2 := by
    filter_upwards [(isOpen_posDefNegDomain p).mem_nhds hV₂] with w hw
    exact deriv2_coupling_phi4CoupledFreeEnergy_zero hk2 hN V₄ hw
  rw [hcomm, paramG2_congr_of_eventuallyEq hev a b,
    paramG2_slice_of_paramSpace ((contDiffOn_phi4Expect_quartic_var V₄).of_le (by simp)) hV₂ a b 0,
    dE2_halfVar_v1_zero hV₄ hV₂ a b,
    sum_quad_outer_mul_eq (g2C4 V₄ G₀) _ (fun _ _ ↦ rfl) G₀ a b,
    sum_quad_outer_mul_eq (g2C5 V₄ G₀) _ (fun _ _ ↦ rfl) G₀ a b,
    sum_quad_outer_mul_eq (g2C6 V₄ G₀) _ (fun _ _ ↦ rfl) G₀ a b]
  ring

/-- Exact second-order coupling derivative `d²/dε² |_{ε=0} G₂^{ab}` at `V₁ = 0` (`4 ≤ k`). -/
theorem deriv2_coupling_paramG2_zero_v1_zero {k : ℕ} (hk : 4 ≤ k) {N : ℝ} (hN : 0 < N)
    {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ} (hV₄ : IsSymm4Tensor V₄)
    {V₂ : SymMat p} (hV₂ : ((0 : FieldSpace p), V₂) ∈ posDefNegDomain p) (a b : Fin p) :
    let G₀ := (-(V₂ : Matrix (Fin p) (Fin p) ℝ))⁻¹
    deriv (fun s : ℝ ↦ deriv (fun ε : ℝ ↦
        paramG2 (fun w ↦ phi4CoupledFreeEnergy k N V₄ (ε, w)) (0, V₂) a b) s) 0 =
      (1 / 2 : ℝ) * ∑ i : Fin p, ∑ j : Fin p, ∑ b' : Fin p, ∑ c' : Fin p,
          ∑ d' : Fin p, ∑ f' : Fin p, ∑ g' : Fin p, ∑ h' : Fin p,
            V₄ i b' c' d' * V₄ j f' g' h' * G₀ b' c' * G₀ d' f' * G₀ g' h' * G₀ a i * G₀ b j +
        (1 / 2 : ℝ) * ∑ i : Fin p, ∑ j : Fin p, ∑ b' : Fin p, ∑ c' : Fin p,
          ∑ d' : Fin p, ∑ f' : Fin p, ∑ g' : Fin p, ∑ h' : Fin p,
            V₄ i j c' d' * V₄ b' f' g' h' * G₀ c' b' * G₀ d' f' * G₀ g' h' * G₀ a i * G₀ b j +
        (1 / 3 : ℝ) * ∑ i : Fin p, ∑ j : Fin p, ∑ b' : Fin p, ∑ c' : Fin p,
          ∑ d' : Fin p, ∑ f' : Fin p, ∑ g' : Fin p, ∑ h' : Fin p,
            V₄ i b' c' d' * V₄ j f' g' h' * G₀ b' f' * G₀ c' g' * G₀ d' h' * G₀ a i * G₀ b j := by
  have h := half_deriv2_coupling_paramG2_zero_v1_zero hk hN hV₄ hV₂ a b
  linarith

end SecondOrderG2

section FourthDerivMonomials

variable {p : ℕ}

private def sym3Mul (G₀ : Matrix (Fin p) (Fin p) ℝ) (b c d i₁ i₂ i₃ : Fin p) : ℝ :=
  G₀ b i₁ * (G₀ c i₂ * G₀ d i₃ + G₀ d i₂ * G₀ c i₃) +
    G₀ b i₂ * (G₀ c i₁ * G₀ d i₃ + G₀ d i₁ * G₀ c i₃) +
    G₀ b i₃ * (G₀ c i₁ * G₀ d i₂ + G₀ d i₁ * G₀ c i₂)

private def sym4Mul (G₀ : Matrix (Fin p) (Fin p) ℝ) (a b c d i₁ i₂ i₃ i₄ : Fin p) : ℝ :=
  G₀ a i₁ * sym3Mul G₀ b c d i₂ i₃ i₄ +
    G₀ a i₂ * sym3Mul G₀ b c d i₁ i₃ i₄ +
    G₀ a i₃ * sym3Mul G₀ b c d i₁ i₂ i₄ +
    G₀ a i₄ * sym3Mul G₀ b c d i₁ i₂ i₃

private lemma dE3_mu3 {G₀ : Matrix (Fin p) (Fin p) ℝ} (hG₀ : G₀.IsSymm)
    (i₁ i₂ i₃ b c d : Fin p) (w₁ : FieldSpace p) :
    dE (dE (dE (fun u ↦ (G₀.toEuclideanLin u) i₁ *
        (G₀.toEuclideanLin u) i₂ * (G₀.toEuclideanLin u) i₃) b) c) d w₁ =
      sym3Mul G₀ b c d i₁ i₂ i₃ := by
  have hp (x y : Fin p) : IsHomogPoly 2
      (fun u : FieldSpace p ↦ (G₀.toEuclideanLin u) x * (G₀.toEuclideanLin u) y) :=
    (isHomogPoly_mu G₀ x).mul (isHomogPoly_mu G₀ y)
  have h1 : dE (fun u ↦ (G₀.toEuclideanLin u) i₁ * (G₀.toEuclideanLin u) i₂ *
        (G₀.toEuclideanLin u) i₃) b =
      fun u ↦ G₀ b i₁ * ((G₀.toEuclideanLin u) i₂ * (G₀.toEuclideanLin u) i₃) +
        G₀ b i₂ * ((G₀.toEuclideanLin u) i₁ * (G₀.toEuclideanLin u) i₃) +
        G₀ b i₃ * ((G₀.toEuclideanLin u) i₁ * (G₀.toEuclideanLin u) i₂) := by
    ext u; rw [dE_mu3 hG₀ i₁ i₂ i₃ b u]; ring
  rw [h1, dE2_add_cd (((hp i₂ i₃).const_mul _).cd.add ((hp i₁ i₃).const_mul _).cd)
      ((hp i₁ i₂).const_mul _).cd,
    dE2_add_cd ((hp i₂ i₃).const_mul _).cd ((hp i₁ i₃).const_mul _).cd,
    dE2_const_mul_cd, dE2_const_mul_cd, dE2_const_mul_cd,
    dE2_mu2 hG₀ i₂ i₃ c d w₁, dE2_mu2 hG₀ i₁ i₃ c d w₁, dE2_mu2 hG₀ i₁ i₂ c d w₁]
  rfl

private lemma dE4_mu4 {G₀ : Matrix (Fin p) (Fin p) ℝ} (hG₀ : G₀.IsSymm)
    (i₁ i₂ i₃ i₄ a b c d : Fin p) (w₁ : FieldSpace p) :
    dE (dE (dE (dE (fun u ↦ (G₀.toEuclideanLin u) i₁ * (G₀.toEuclideanLin u) i₂ *
        (G₀.toEuclideanLin u) i₃ * (G₀.toEuclideanLin u) i₄) a) b) c) d w₁ =
      sym4Mul G₀ a b c d i₁ i₂ i₃ i₄ := by
  have hp (x y z : Fin p) : IsHomogPoly 3 (fun u : FieldSpace p ↦
      (G₀.toEuclideanLin u) x * (G₀.toEuclideanLin u) y * (G₀.toEuclideanLin u) z) :=
    ((isHomogPoly_mu G₀ x).mul (isHomogPoly_mu G₀ y)).mul (isHomogPoly_mu G₀ z)
  have h1 : dE (fun u ↦ (G₀.toEuclideanLin u) i₁ * (G₀.toEuclideanLin u) i₂ *
        (G₀.toEuclideanLin u) i₃ * (G₀.toEuclideanLin u) i₄) a =
      fun u ↦ G₀ a i₁ * ((G₀.toEuclideanLin u) i₂ *
          (G₀.toEuclideanLin u) i₃ * (G₀.toEuclideanLin u) i₄) +
        G₀ a i₂ * ((G₀.toEuclideanLin u) i₁ *
          (G₀.toEuclideanLin u) i₃ * (G₀.toEuclideanLin u) i₄) +
        G₀ a i₃ * ((G₀.toEuclideanLin u) i₁ *
          (G₀.toEuclideanLin u) i₂ * (G₀.toEuclideanLin u) i₄) +
        G₀ a i₄ * ((G₀.toEuclideanLin u) i₁ *
          (G₀.toEuclideanLin u) i₂ * (G₀.toEuclideanLin u) i₃) := by
    ext u; rw [dE_mu4 hG₀ i₁ i₂ i₃ i₄ a u]; ring
  rw [h1, dE3_add_cd ((((hp i₂ i₃ i₄).const_mul _).cd.add ((hp i₁ i₃ i₄).const_mul _).cd).add
      ((hp i₁ i₂ i₄).const_mul _).cd) ((hp i₁ i₂ i₃).const_mul _).cd,
    dE3_add_cd (((hp i₂ i₃ i₄).const_mul _).cd.add ((hp i₁ i₃ i₄).const_mul _).cd)
      ((hp i₁ i₂ i₄).const_mul _).cd,
    dE3_add_cd ((hp i₂ i₃ i₄).const_mul _).cd ((hp i₁ i₃ i₄).const_mul _).cd,
    dE3_const_mul_cd, dE3_const_mul_cd, dE3_const_mul_cd, dE3_const_mul_cd,
    dE3_mu3 hG₀ i₂ i₃ i₄ b c d w₁, dE3_mu3 hG₀ i₁ i₃ i₄ b c d w₁,
    dE3_mu3 hG₀ i₁ i₂ i₄ b c d w₁, dE3_mu3 hG₀ i₁ i₂ i₃ b c d w₁]
  rfl

private lemma dE4_sum4_mu4 {G₀ : Matrix (Fin p) (Fin p) ℝ} (hG₀ : G₀.IsSymm)
    (W : Fin p → Fin p → Fin p → Fin p → ℝ) (a b c d : Fin p) (w₁ : FieldSpace p) :
    dE (dE (dE (dE (fun u ↦ ∑ i₁ : Fin p, ∑ i₂ : Fin p, ∑ i₃ : Fin p, ∑ i₄ : Fin p,
        W i₁ i₂ i₃ i₄ * ((G₀.toEuclideanLin u) i₁ * (G₀.toEuclideanLin u) i₂ *
          (G₀.toEuclideanLin u) i₃ * (G₀.toEuclideanLin u) i₄)) a) b) c) d w₁ =
      ∑ i₁ : Fin p, ∑ i₂ : Fin p, ∑ i₃ : Fin p, ∑ i₄ : Fin p,
        W i₁ i₂ i₃ i₄ * sym4Mul G₀ a b c d i₁ i₂ i₃ i₄ := by
  have hp (i₁ i₂ i₃ i₄ : Fin p) : ContDiff ℝ ∞ (fun u : FieldSpace p ↦
      W i₁ i₂ i₃ i₄ * ((G₀.toEuclideanLin u) i₁ * (G₀.toEuclideanLin u) i₂ *
        (G₀.toEuclideanLin u) i₃ * (G₀.toEuclideanLin u) i₄)) :=
    ((((isHomogPoly_mu G₀ i₁).mul (isHomogPoly_mu G₀ i₂)).mul (isHomogPoly_mu G₀ i₃)).mul
      (isHomogPoly_mu G₀ i₄) |>.const_mul _).cd
  rw [dE4_sum_field Finset.univ _ (fun i₁ _ ↦ ContDiff.sum fun i₂ _ ↦ ContDiff.sum fun i₃ _ ↦
    ContDiff.sum fun i₄ _ ↦ hp i₁ i₂ i₃ i₄)]
  refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
  rw [dE4_sum_field Finset.univ _ (fun i₂ _ ↦ ContDiff.sum fun i₃ _ ↦
    ContDiff.sum fun i₄ _ ↦ hp i₁ i₂ i₃ i₄)]
  refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
  rw [dE4_sum_field Finset.univ _ (fun i₃ _ ↦ ContDiff.sum fun i₄ _ ↦ hp i₁ i₂ i₃ i₄)]
  refine Finset.sum_congr rfl fun i₃ _ ↦ ?_
  rw [dE4_sum_field Finset.univ _ (fun i₄ _ ↦ hp i₁ i₂ i₃ i₄)]
  refine Finset.sum_congr rfl fun i₄ _ ↦ ?_
  rw [dE4_const_mul_cd, dE4_mu4 hG₀ i₁ i₂ i₃ i₄ a b c d w₁]

end FourthDerivMonomials

section SecondOrderG4

variable {p : ℕ}

private lemma sum4_swap22' {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (f : α → β → γ → δ → ℝ) :
    (∑ a : α, ∑ b : β, ∑ c : γ, ∑ d : δ, f a b c d) =
      ∑ c : γ, ∑ d : δ, ∑ a : α, ∑ b : β, f a b c d := by
  have h1 : (∑ a : α, ∑ b : β, ∑ c : γ, ∑ d : δ, f a b c d) =
      ∑ c : γ, ∑ a : α, ∑ b : β, ∑ d : δ, f a b c d :=
    sum3_pull3' fun a b c ↦ ∑ d : δ, f a b c d
  exact h1.trans (Finset.sum_congr rfl fun _ _ ↦ sum3_pull3' _)

private def pair2Contr (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ) (G₀ : Matrix (Fin p) (Fin p) ℝ)
    (e f j k : Fin p) : ℝ :=
  ∑ g : Fin p, ∑ h : Fin p, ∑ l : Fin p, ∑ m : Fin p,
    V₄ e f g h * V₄ j k l m * G₀ g l * G₀ h m

private lemma pair2Contr_swap01 {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ} (hV₄ : IsSymm4Tensor V₄)
    (G₀ : Matrix (Fin p) (Fin p) ℝ) (e f j k : Fin p) :
    pair2Contr V₄ G₀ f e j k = pair2Contr V₄ G₀ e f j k := by
  refine Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun h _ ↦
    Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
  rw [hV₄.swap01 e f g h]

private lemma pair2Contr_swap23 {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ} (hV₄ : IsSymm4Tensor V₄)
    (G₀ : Matrix (Fin p) (Fin p) ℝ) (e f j k : Fin p) :
    pair2Contr V₄ G₀ e f k j = pair2Contr V₄ G₀ e f j k := by
  refine Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun h _ ↦
    Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
  rw [hV₄.swap01 j k l m]

private lemma pair2Contr_swap_pairs (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ)
    {G₀ : Matrix (Fin p) (Fin p) ℝ} (hG₀ : G₀.IsSymm) (e f j k : Fin p) :
    pair2Contr V₄ G₀ j k e f = pair2Contr V₄ G₀ e f j k := by
  unfold pair2Contr
  rw [sum4_swap22' (fun g h l m ↦ V₄ j k g h * V₄ e f l m * G₀ g l * G₀ h m)]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun m _ ↦
    Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun h _ ↦ ?_
  rw [hG₀.apply g l, hG₀.apply h m]; ring

private def channelBubble (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ) (G₀ : Matrix (Fin p) (Fin p) ℝ)
    (x₁ x₂ x₃ x₄ : Fin p) : ℝ :=
  ∑ e : Fin p, ∑ f : Fin p, ∑ j : Fin p, ∑ k : Fin p,
    pair2Contr V₄ G₀ e f j k * G₀ x₁ e * G₀ x₂ f * G₀ x₃ j * G₀ x₄ k

private lemma channelBubble_swap12 {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ}
    (hV₄ : IsSymm4Tensor V₄) (G₀ : Matrix (Fin p) (Fin p) ℝ) (x₁ x₂ x₃ x₄ : Fin p) :
    channelBubble V₄ G₀ x₂ x₁ x₃ x₄ = channelBubble V₄ G₀ x₁ x₂ x₃ x₄ := by
  unfold channelBubble
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ ↦ Finset.sum_congr rfl fun e _ ↦
    Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [pair2Contr_swap01 hV₄ G₀ f e j k]; ring

private lemma channelBubble_swap34 {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ}
    (hV₄ : IsSymm4Tensor V₄) (G₀ : Matrix (Fin p) (Fin p) ℝ) (x₁ x₂ x₃ x₄ : Fin p) :
    channelBubble V₄ G₀ x₁ x₂ x₄ x₃ = channelBubble V₄ G₀ x₁ x₂ x₃ x₄ := by
  unfold channelBubble
  refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun f _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [pair2Contr_swap23 hV₄ G₀ e f k j]; ring

private lemma channelBubble_swap_pairs (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ)
    {G₀ : Matrix (Fin p) (Fin p) ℝ} (hG₀ : G₀.IsSymm) (x₁ x₂ x₃ x₄ : Fin p) :
    channelBubble V₄ G₀ x₃ x₄ x₁ x₂ = channelBubble V₄ G₀ x₁ x₂ x₃ x₄ := by
  unfold channelBubble
  rw [sum4_swap22' (fun e f j k ↦ pair2Contr V₄ G₀ e f j k * G₀ x₃ e * G₀ x₄ f * G₀ x₁ j * G₀ x₂ k)]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦
    Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun f _ ↦ ?_
  rw [pair2Contr_swap_pairs V₄ hG₀ e f j k]; ring

private lemma sum4_pair2Contr_sym4 {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ}
    (hV₄ : IsSymm4Tensor V₄) {G₀ : Matrix (Fin p) (Fin p) ℝ} (hG₀ : G₀.IsSymm)
    (a b c d : Fin p) :
    (∑ e : Fin p, ∑ f : Fin p, ∑ j : Fin p, ∑ k : Fin p,
        pair2Contr V₄ G₀ e f j k * sym4Mul G₀ a b c d e f j k) =
      8 * channelBubble V₄ G₀ a b c d +
        8 * channelBubble V₄ G₀ a c b d +
        8 * channelBubble V₄ G₀ a d b c := by
  have hexp (e f j k : Fin p) : pair2Contr V₄ G₀ e f j k * sym4Mul G₀ a b c d e f j k =
      ((pair2Contr V₄ G₀ e f j k * G₀ a e * G₀ b f * G₀ c j * G₀ d k +
          pair2Contr V₄ G₀ e f j k * G₀ a e * G₀ b f * G₀ d j * G₀ c k) +
        (pair2Contr V₄ G₀ e f j k * G₀ a e * G₀ c f * G₀ b j * G₀ d k +
          pair2Contr V₄ G₀ e f j k * G₀ a e * G₀ c f * G₀ d j * G₀ b k) +
        (pair2Contr V₄ G₀ e f j k * G₀ a e * G₀ d f * G₀ b j * G₀ c k +
          pair2Contr V₄ G₀ e f j k * G₀ a e * G₀ d f * G₀ c j * G₀ b k)) +
      ((pair2Contr V₄ G₀ e f j k * G₀ b e * G₀ a f * G₀ c j * G₀ d k +
          pair2Contr V₄ G₀ e f j k * G₀ b e * G₀ a f * G₀ d j * G₀ c k) +
        (pair2Contr V₄ G₀ e f j k * G₀ c e * G₀ a f * G₀ b j * G₀ d k +
          pair2Contr V₄ G₀ e f j k * G₀ c e * G₀ a f * G₀ d j * G₀ b k) +
        (pair2Contr V₄ G₀ e f j k * G₀ d e * G₀ a f * G₀ b j * G₀ c k +
          pair2Contr V₄ G₀ e f j k * G₀ d e * G₀ a f * G₀ c j * G₀ b k)) +
      ((pair2Contr V₄ G₀ e f j k * G₀ b e * G₀ c f * G₀ a j * G₀ d k +
          pair2Contr V₄ G₀ e f j k * G₀ b e * G₀ d f * G₀ a j * G₀ c k) +
        (pair2Contr V₄ G₀ e f j k * G₀ c e * G₀ b f * G₀ a j * G₀ d k +
          pair2Contr V₄ G₀ e f j k * G₀ c e * G₀ d f * G₀ a j * G₀ b k) +
        (pair2Contr V₄ G₀ e f j k * G₀ d e * G₀ b f * G₀ a j * G₀ c k +
          pair2Contr V₄ G₀ e f j k * G₀ d e * G₀ c f * G₀ a j * G₀ b k)) +
      ((pair2Contr V₄ G₀ e f j k * G₀ b e * G₀ c f * G₀ d j * G₀ a k +
          pair2Contr V₄ G₀ e f j k * G₀ b e * G₀ d f * G₀ c j * G₀ a k) +
        (pair2Contr V₄ G₀ e f j k * G₀ c e * G₀ b f * G₀ d j * G₀ a k +
          pair2Contr V₄ G₀ e f j k * G₀ c e * G₀ d f * G₀ b j * G₀ a k) +
        (pair2Contr V₄ G₀ e f j k * G₀ d e * G₀ b f * G₀ c j * G₀ a k +
          pair2Contr V₄ G₀ e f j k * G₀ d e * G₀ c f * G₀ b j * G₀ a k)) := by
    simp only [sym4Mul, sym3Mul]; ring
  simp_rw [hexp, Finset.sum_add_distrib]
  change ((channelBubble V₄ G₀ a b c d + channelBubble V₄ G₀ a b d c) +
      (channelBubble V₄ G₀ a c b d + channelBubble V₄ G₀ a c d b) +
      (channelBubble V₄ G₀ a d b c + channelBubble V₄ G₀ a d c b)) +
    ((channelBubble V₄ G₀ b a c d + channelBubble V₄ G₀ b a d c) +
      (channelBubble V₄ G₀ c a b d + channelBubble V₄ G₀ c a d b) +
      (channelBubble V₄ G₀ d a b c + channelBubble V₄ G₀ d a c b)) +
    ((channelBubble V₄ G₀ b c a d + channelBubble V₄ G₀ b d a c) +
      (channelBubble V₄ G₀ c b a d + channelBubble V₄ G₀ c d a b) +
      (channelBubble V₄ G₀ d b a c + channelBubble V₄ G₀ d c a b)) +
    ((channelBubble V₄ G₀ b c d a + channelBubble V₄ G₀ b d c a) +
      (channelBubble V₄ G₀ c b d a + channelBubble V₄ G₀ c d b a) +
      (channelBubble V₄ G₀ d b c a + channelBubble V₄ G₀ d c b a)) = _
  have h1 : channelBubble V₄ G₀ a b d c = channelBubble V₄ G₀ a b c d :=
    channelBubble_swap34 hV₄ G₀ a b c d
  have h2 : channelBubble V₄ G₀ a c d b = channelBubble V₄ G₀ a c b d :=
    channelBubble_swap34 hV₄ G₀ a c b d
  have h3 : channelBubble V₄ G₀ a d c b = channelBubble V₄ G₀ a d b c :=
    channelBubble_swap34 hV₄ G₀ a d b c
  have h4 : channelBubble V₄ G₀ b a c d = channelBubble V₄ G₀ a b c d :=
    channelBubble_swap12 hV₄ G₀ a b c d
  have h5 : channelBubble V₄ G₀ b a d c = channelBubble V₄ G₀ a b c d :=
    (channelBubble_swap34 hV₄ G₀ b a c d).trans h4
  have h6 : channelBubble V₄ G₀ c a b d = channelBubble V₄ G₀ a c b d :=
    channelBubble_swap12 hV₄ G₀ a c b d
  have h7 : channelBubble V₄ G₀ c a d b = channelBubble V₄ G₀ a c b d :=
    (channelBubble_swap34 hV₄ G₀ c a b d).trans h6
  have h8 : channelBubble V₄ G₀ d a b c = channelBubble V₄ G₀ a d b c :=
    channelBubble_swap12 hV₄ G₀ a d b c
  have h9 : channelBubble V₄ G₀ d a c b = channelBubble V₄ G₀ a d b c :=
    (channelBubble_swap34 hV₄ G₀ d a b c).trans h8
  have h10 : channelBubble V₄ G₀ b c a d = channelBubble V₄ G₀ a d b c :=
    channelBubble_swap_pairs V₄ hG₀ a d b c
  have h11 : channelBubble V₄ G₀ b d a c = channelBubble V₄ G₀ a c b d :=
    channelBubble_swap_pairs V₄ hG₀ a c b d
  have h12 : channelBubble V₄ G₀ c b a d = channelBubble V₄ G₀ a d b c :=
    (channelBubble_swap12 hV₄ G₀ b c a d).trans h10
  have h13 : channelBubble V₄ G₀ c d a b = channelBubble V₄ G₀ a b c d :=
    channelBubble_swap_pairs V₄ hG₀ a b c d
  have h14 : channelBubble V₄ G₀ d b a c = channelBubble V₄ G₀ a c b d :=
    (channelBubble_swap12 hV₄ G₀ b d a c).trans h11
  have h15 : channelBubble V₄ G₀ d c a b = channelBubble V₄ G₀ a b c d :=
    (channelBubble_swap12 hV₄ G₀ c d a b).trans h13
  have h16 : channelBubble V₄ G₀ b c d a = channelBubble V₄ G₀ a d b c :=
    (channelBubble_swap34 hV₄ G₀ b c a d).trans h10
  have h17 : channelBubble V₄ G₀ b d c a = channelBubble V₄ G₀ a c b d :=
    (channelBubble_swap34 hV₄ G₀ b d a c).trans h11
  have h18 : channelBubble V₄ G₀ c b d a = channelBubble V₄ G₀ a d b c :=
    (channelBubble_swap12 hV₄ G₀ b c d a).trans h16
  have h19 : channelBubble V₄ G₀ c d b a = channelBubble V₄ G₀ a b c d :=
    (channelBubble_swap34 hV₄ G₀ c d a b).trans h13
  have h20 : channelBubble V₄ G₀ d b c a = channelBubble V₄ G₀ a c b d :=
    (channelBubble_swap12 hV₄ G₀ b d c a).trans h17
  have h21 : channelBubble V₄ G₀ d c b a = channelBubble V₄ G₀ a b c d :=
    (channelBubble_swap12 hV₄ G₀ c d b a).trans h19
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
    h16, h17, h18, h19, h20, h21]
  ring

private def tadContr (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ) (G₀ : Matrix (Fin p) (Fin p) ℝ)
    (e f g j : Fin p) : ℝ :=
  ∑ h : Fin p, ∑ k : Fin p, ∑ l : Fin p, ∑ m : Fin p,
    V₄ e f g h * V₄ j k l m * G₀ h k * G₀ l m

private lemma tadContr_swap01 {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ} (hV₄ : IsSymm4Tensor V₄)
    (G₀ : Matrix (Fin p) (Fin p) ℝ) (e f g j : Fin p) :
    tadContr V₄ G₀ f e g j = tadContr V₄ G₀ e f g j := by
  refine Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun k _ ↦
    Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
  rw [hV₄.swap01 e f g h]

private lemma tadContr_swap12 {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ} (hV₄ : IsSymm4Tensor V₄)
    (G₀ : Matrix (Fin p) (Fin p) ℝ) (e f g j : Fin p) :
    tadContr V₄ G₀ e g f j = tadContr V₄ G₀ e f g j := by
  refine Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun k _ ↦
    Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
  rw [hV₄.swap12 e f g h]

private def extLegTad (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ) (G₀ : Matrix (Fin p) (Fin p) ℝ)
    (x₁ x₂ x₃ x₄ : Fin p) : ℝ :=
  ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ j : Fin p,
    tadContr V₄ G₀ e f g j * G₀ x₁ e * G₀ x₂ f * G₀ x₃ g * G₀ x₄ j

private lemma extLegTad_swap12 {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ}
    (hV₄ : IsSymm4Tensor V₄) (G₀ : Matrix (Fin p) (Fin p) ℝ) (x₁ x₂ x₃ x₄ : Fin p) :
    extLegTad V₄ G₀ x₂ x₁ x₃ x₄ = extLegTad V₄ G₀ x₁ x₂ x₃ x₄ := by
  unfold extLegTad
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ ↦ Finset.sum_congr rfl fun e _ ↦
    Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [tadContr_swap01 hV₄ G₀ f e g j]; ring

private lemma extLegTad_swap23 {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ}
    (hV₄ : IsSymm4Tensor V₄) (G₀ : Matrix (Fin p) (Fin p) ℝ) (x₁ x₂ x₃ x₄ : Fin p) :
    extLegTad V₄ G₀ x₁ x₃ x₂ x₄ = extLegTad V₄ G₀ x₁ x₂ x₃ x₄ := by
  unfold extLegTad
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun f _ ↦
    Finset.sum_congr rfl fun j _ ↦ ?_
  rw [tadContr_swap12 hV₄ G₀ e g f j]; ring

private lemma extLegTad_swap13 {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ}
    (hV₄ : IsSymm4Tensor V₄) (G₀ : Matrix (Fin p) (Fin p) ℝ) (x₁ x₂ x₃ x₄ : Fin p) :
    extLegTad V₄ G₀ x₃ x₂ x₁ x₄ = extLegTad V₄ G₀ x₁ x₂ x₃ x₄ := by
  rw [extLegTad_swap12 hV₄, extLegTad_swap23 hV₄, extLegTad_swap12 hV₄]

private lemma sum4_tadContr_sym4 {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ}
    (hV₄ : IsSymm4Tensor V₄) (G₀ : Matrix (Fin p) (Fin p) ℝ) (a b c d : Fin p) :
    (∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ j : Fin p,
        tadContr V₄ G₀ e f g j * sym4Mul G₀ a b c d e f g j) =
      6 * (extLegTad V₄ G₀ a b c d + extLegTad V₄ G₀ a b d c +
        extLegTad V₄ G₀ a c d b + extLegTad V₄ G₀ b c d a) := by
  have hexp (e f g j : Fin p) : tadContr V₄ G₀ e f g j * sym4Mul G₀ a b c d e f g j =
      ((tadContr V₄ G₀ e f g j * G₀ a e * G₀ b f * G₀ c g * G₀ d j +
          tadContr V₄ G₀ e f g j * G₀ a e * G₀ b f * G₀ d g * G₀ c j) +
        (tadContr V₄ G₀ e f g j * G₀ a e * G₀ c f * G₀ b g * G₀ d j +
          tadContr V₄ G₀ e f g j * G₀ a e * G₀ c f * G₀ d g * G₀ b j) +
        (tadContr V₄ G₀ e f g j * G₀ a e * G₀ d f * G₀ b g * G₀ c j +
          tadContr V₄ G₀ e f g j * G₀ a e * G₀ d f * G₀ c g * G₀ b j)) +
      ((tadContr V₄ G₀ e f g j * G₀ b e * G₀ a f * G₀ c g * G₀ d j +
          tadContr V₄ G₀ e f g j * G₀ b e * G₀ a f * G₀ d g * G₀ c j) +
        (tadContr V₄ G₀ e f g j * G₀ c e * G₀ a f * G₀ b g * G₀ d j +
          tadContr V₄ G₀ e f g j * G₀ c e * G₀ a f * G₀ d g * G₀ b j) +
        (tadContr V₄ G₀ e f g j * G₀ d e * G₀ a f * G₀ b g * G₀ c j +
          tadContr V₄ G₀ e f g j * G₀ d e * G₀ a f * G₀ c g * G₀ b j)) +
      ((tadContr V₄ G₀ e f g j * G₀ b e * G₀ c f * G₀ a g * G₀ d j +
          tadContr V₄ G₀ e f g j * G₀ b e * G₀ d f * G₀ a g * G₀ c j) +
        (tadContr V₄ G₀ e f g j * G₀ c e * G₀ b f * G₀ a g * G₀ d j +
          tadContr V₄ G₀ e f g j * G₀ c e * G₀ d f * G₀ a g * G₀ b j) +
        (tadContr V₄ G₀ e f g j * G₀ d e * G₀ b f * G₀ a g * G₀ c j +
          tadContr V₄ G₀ e f g j * G₀ d e * G₀ c f * G₀ a g * G₀ b j)) +
      ((tadContr V₄ G₀ e f g j * G₀ b e * G₀ c f * G₀ d g * G₀ a j +
          tadContr V₄ G₀ e f g j * G₀ b e * G₀ d f * G₀ c g * G₀ a j) +
        (tadContr V₄ G₀ e f g j * G₀ c e * G₀ b f * G₀ d g * G₀ a j +
          tadContr V₄ G₀ e f g j * G₀ c e * G₀ d f * G₀ b g * G₀ a j) +
        (tadContr V₄ G₀ e f g j * G₀ d e * G₀ b f * G₀ c g * G₀ a j +
          tadContr V₄ G₀ e f g j * G₀ d e * G₀ c f * G₀ b g * G₀ a j)) := by
    simp only [sym4Mul, sym3Mul]; ring
  simp_rw [hexp, Finset.sum_add_distrib]
  change ((extLegTad V₄ G₀ a b c d + extLegTad V₄ G₀ a b d c) +
      (extLegTad V₄ G₀ a c b d + extLegTad V₄ G₀ a c d b) +
      (extLegTad V₄ G₀ a d b c + extLegTad V₄ G₀ a d c b)) +
    ((extLegTad V₄ G₀ b a c d + extLegTad V₄ G₀ b a d c) +
      (extLegTad V₄ G₀ c a b d + extLegTad V₄ G₀ c a d b) +
      (extLegTad V₄ G₀ d a b c + extLegTad V₄ G₀ d a c b)) +
    ((extLegTad V₄ G₀ b c a d + extLegTad V₄ G₀ b d a c) +
      (extLegTad V₄ G₀ c b a d + extLegTad V₄ G₀ c d a b) +
      (extLegTad V₄ G₀ d b a c + extLegTad V₄ G₀ d c a b)) +
    ((extLegTad V₄ G₀ b c d a + extLegTad V₄ G₀ b d c a) +
      (extLegTad V₄ G₀ c b d a + extLegTad V₄ G₀ c d b a) +
      (extLegTad V₄ G₀ d b c a + extLegTad V₄ G₀ d c b a)) = _
  have h1 : extLegTad V₄ G₀ a c b d = extLegTad V₄ G₀ a b c d := extLegTad_swap23 hV₄ G₀ a b c d
  have h2 : extLegTad V₄ G₀ a d b c = extLegTad V₄ G₀ a b d c := extLegTad_swap23 hV₄ G₀ a b d c
  have h3 : extLegTad V₄ G₀ a d c b = extLegTad V₄ G₀ a c d b := extLegTad_swap23 hV₄ G₀ a c d b
  have h4 : extLegTad V₄ G₀ b a c d = extLegTad V₄ G₀ a b c d := extLegTad_swap12 hV₄ G₀ a b c d
  have h5 : extLegTad V₄ G₀ b a d c = extLegTad V₄ G₀ a b d c := extLegTad_swap12 hV₄ G₀ a b d c
  have h6 : extLegTad V₄ G₀ c a b d = extLegTad V₄ G₀ a b c d :=
    (extLegTad_swap12 hV₄ G₀ a c b d).trans h1
  have h7 : extLegTad V₄ G₀ c a d b = extLegTad V₄ G₀ a c d b := extLegTad_swap12 hV₄ G₀ a c d b
  have h8 : extLegTad V₄ G₀ d a b c = extLegTad V₄ G₀ a b d c :=
    (extLegTad_swap12 hV₄ G₀ a d b c).trans h2
  have h9 : extLegTad V₄ G₀ d a c b = extLegTad V₄ G₀ a c d b :=
    (extLegTad_swap12 hV₄ G₀ a d c b).trans h3
  have h10 : extLegTad V₄ G₀ b c a d = extLegTad V₄ G₀ a b c d :=
    (extLegTad_swap23 hV₄ G₀ b a c d).trans h4
  have h11 : extLegTad V₄ G₀ b d a c = extLegTad V₄ G₀ a b d c :=
    (extLegTad_swap23 hV₄ G₀ b a d c).trans h5
  have h12 : extLegTad V₄ G₀ c b a d = extLegTad V₄ G₀ a b c d :=
    extLegTad_swap13 hV₄ G₀ a b c d
  have h13 : extLegTad V₄ G₀ c d a b = extLegTad V₄ G₀ a c d b :=
    (extLegTad_swap23 hV₄ G₀ c a d b).trans h7
  have h14 : extLegTad V₄ G₀ d b a c = extLegTad V₄ G₀ a b d c :=
    extLegTad_swap13 hV₄ G₀ a b d c
  have h15 : extLegTad V₄ G₀ d c a b = extLegTad V₄ G₀ a c d b :=
    extLegTad_swap13 hV₄ G₀ a c d b
  have h16 : extLegTad V₄ G₀ b d c a = extLegTad V₄ G₀ b c d a := extLegTad_swap23 hV₄ G₀ b c d a
  have h17 : extLegTad V₄ G₀ c b d a = extLegTad V₄ G₀ b c d a := extLegTad_swap12 hV₄ G₀ b c d a
  have h18 : extLegTad V₄ G₀ c d b a = extLegTad V₄ G₀ b c d a :=
    (extLegTad_swap23 hV₄ G₀ c b d a).trans h17
  have h19 : extLegTad V₄ G₀ d b c a = extLegTad V₄ G₀ b c d a :=
    (extLegTad_swap12 hV₄ G₀ b d c a).trans h16
  have h20 : extLegTad V₄ G₀ d c b a = extLegTad V₄ G₀ b c d a :=
    extLegTad_swap13 hV₄ G₀ b c d a
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20]
  ring

private lemma sum4_pair2Contr_mul_eq (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ)
    (G₀ : Matrix (Fin p) (Fin p) ℝ) (u : FieldSpace p) :
    (∑ e, ∑ f, ∑ j, ∑ k, pair2Contr V₄ G₀ e f j k *
        ((G₀.toEuclideanLin u) e * (G₀.toEuclideanLin u) f *
          (G₀.toEuclideanLin u) j * (G₀.toEuclideanLin u) k)) =
      ∑ e, ∑ f, ∑ g, ∑ h, ∑ j, ∑ k, ∑ l, ∑ m,
        V₄ e f g h * V₄ j k l m * (G₀.toEuclideanLin u) e * (G₀.toEuclideanLin u) f *
          (G₀.toEuclideanLin u) j * (G₀.toEuclideanLin u) k * G₀ g l * G₀ h m := by
  have hpull :
      (∑ e, ∑ f, ∑ g, ∑ h, ∑ j, ∑ k, ∑ l, ∑ m,
          V₄ e f g h * V₄ j k l m * (G₀.toEuclideanLin u) e * (G₀.toEuclideanLin u) f *
            (G₀.toEuclideanLin u) j * (G₀.toEuclideanLin u) k * G₀ g l * G₀ h m) =
        ∑ e, ∑ f, ∑ j, ∑ k, ∑ g, ∑ h, ∑ l, ∑ m,
          V₄ e f g h * V₄ j k l m * (G₀.toEuclideanLin u) e * (G₀.toEuclideanLin u) f *
            (G₀.toEuclideanLin u) j * (G₀.toEuclideanLin u) k * G₀ g l * G₀ h m :=
    Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun f _ ↦
      sum4_swap22' fun g h j k ↦ ∑ l, ∑ m,
        V₄ e f g h * V₄ j k l m * (G₀.toEuclideanLin u) e * (G₀.toEuclideanLin u) f *
          (G₀.toEuclideanLin u) j * (G₀.toEuclideanLin u) k * G₀ g l * G₀ h m
  rw [hpull]
  refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun f _ ↦
    Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [pair2Contr, Finset.sum_mul]
  exact Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun h _ ↦
    Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun m _ ↦ by ring

private lemma sum4_tadContr_mul_eq (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ)
    (G₀ : Matrix (Fin p) (Fin p) ℝ) (u : FieldSpace p) :
    (∑ e, ∑ f, ∑ g, ∑ j, tadContr V₄ G₀ e f g j *
        ((G₀.toEuclideanLin u) e * (G₀.toEuclideanLin u) f *
          (G₀.toEuclideanLin u) g * (G₀.toEuclideanLin u) j)) =
      ∑ e, ∑ f, ∑ g, ∑ h, ∑ j, ∑ k, ∑ l, ∑ m,
        V₄ e f g h * V₄ j k l m * (G₀.toEuclideanLin u) e * (G₀.toEuclideanLin u) f *
          (G₀.toEuclideanLin u) g * (G₀.toEuclideanLin u) j * G₀ h k * G₀ l m := by
  have hpull :
      (∑ e, ∑ f, ∑ g, ∑ h, ∑ j, ∑ k, ∑ l, ∑ m,
          V₄ e f g h * V₄ j k l m * (G₀.toEuclideanLin u) e * (G₀.toEuclideanLin u) f *
            (G₀.toEuclideanLin u) g * (G₀.toEuclideanLin u) j * G₀ h k * G₀ l m) =
        ∑ e, ∑ f, ∑ g, ∑ j, ∑ h, ∑ k, ∑ l, ∑ m,
          V₄ e f g h * V₄ j k l m * (G₀.toEuclideanLin u) e * (G₀.toEuclideanLin u) f *
            (G₀.toEuclideanLin u) g * (G₀.toEuclideanLin u) j * G₀ h k * G₀ l m :=
    Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun f _ ↦
      Finset.sum_congr rfl fun g _ ↦ Finset.sum_comm
  rw [hpull]
  refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun f _ ↦
    Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [tadContr, Finset.sum_mul]
  exact Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun k _ ↦
    Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun m _ ↦ by ring

private lemma dE4_halfVar_poly {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ} (hV₄ : IsSymm4Tensor V₄)
    {G₀ : Matrix (Fin p) (Fin p) ℝ} (hG₀ : G₀.IsSymm) (c78 : ℝ) (a b c d : Fin p) :
    let F1 : FieldSpace p → ℝ := fun u ↦ (1 / 72 : ℝ) *
      ∑ x₁, ∑ x₂, ∑ x₃, ∑ x₄, ∑ x₅, ∑ x₆, ∑ x₇, ∑ x₈,
        V₄ x₁ x₂ x₃ x₄ * V₄ x₅ x₆ x₇ x₈ * (G₀.toEuclideanLin u) x₁ *
          (G₀.toEuclideanLin u) x₂ * (G₀.toEuclideanLin u) x₃ *
          (G₀.toEuclideanLin u) x₅ * (G₀.toEuclideanLin u) x₆ *
          (G₀.toEuclideanLin u) x₇ * G₀ x₄ x₈
    let F2 : FieldSpace p → ℝ := fun u ↦ (1 / 16 : ℝ) *
      ∑ e, ∑ f, ∑ j, ∑ k, pair2Contr V₄ G₀ e f j k *
        ((G₀.toEuclideanLin u) e * (G₀.toEuclideanLin u) f *
          (G₀.toEuclideanLin u) j * (G₀.toEuclideanLin u) k)
    let F3 : FieldSpace p → ℝ := fun u ↦ (1 / 12 : ℝ) *
      ∑ e, ∑ f, ∑ g, ∑ j, tadContr V₄ G₀ e f g j *
        ((G₀.toEuclideanLin u) e * (G₀.toEuclideanLin u) f *
          (G₀.toEuclideanLin u) g * (G₀.toEuclideanLin u) j)
    let F4 : FieldSpace p → ℝ := fun u ↦ (1 / 8 : ℝ) *
      ∑ x₁, ∑ x₅, ∑ x₂, ∑ x₃, ∑ x₄, ∑ x₆, ∑ x₇, ∑ x₈,
        V₄ x₁ x₂ x₃ x₄ * V₄ x₅ x₆ x₇ x₈ * G₀ x₂ x₃ * G₀ x₄ x₆ * G₀ x₇ x₈ *
          (G₀.toEuclideanLin u) x₁ * (G₀.toEuclideanLin u) x₅
    let F5 : FieldSpace p → ℝ := fun u ↦ (1 / 8 : ℝ) *
      ∑ x₁, ∑ x₅, ∑ x₂, ∑ x₃, ∑ x₄, ∑ x₆, ∑ x₇, ∑ x₈,
        V₄ x₁ x₅ x₃ x₄ * V₄ x₂ x₆ x₇ x₈ * G₀ x₃ x₂ * G₀ x₄ x₆ * G₀ x₇ x₈ *
          (G₀.toEuclideanLin u) x₁ * (G₀.toEuclideanLin u) x₅
    let F6 : FieldSpace p → ℝ := fun u ↦ (1 / 12 : ℝ) *
      ∑ x₁, ∑ x₅, ∑ x₂, ∑ x₃, ∑ x₄, ∑ x₆, ∑ x₇, ∑ x₈,
        V₄ x₁ x₂ x₃ x₄ * V₄ x₅ x₆ x₇ x₈ * G₀ x₂ x₆ * G₀ x₃ x₇ * G₀ x₄ x₈ *
          (G₀.toEuclideanLin u) x₁ * (G₀.toEuclideanLin u) x₅
    dE (dE (dE (dE (fun u₁ ↦ 2 * (F1 u₁ + F2 u₁ + F3 u₁ + F4 u₁ + F5 u₁ + F6 u₁ + c78)) a) b) c)
        d 0 =
      extLegTad V₄ G₀ a b c d + extLegTad V₄ G₀ a b d c +
        extLegTad V₄ G₀ a c d b + extLegTad V₄ G₀ b c d a +
        (channelBubble V₄ G₀ a b c d + channelBubble V₄ G₀ a c b d +
          channelBubble V₄ G₀ a d b c) := by
  intro F1 F2 F3 F4 F5 F6
  have hP1 : IsHomogPoly 6 F1 := (isHomogPoly_sum8 6 _ fun x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ ↦ by
    have h := ((((((isHomogPoly_mu G₀ x₁).mul (isHomogPoly_mu G₀ x₂)).mul
      (isHomogPoly_mu G₀ x₃)).mul (isHomogPoly_mu G₀ x₅)).mul
      (isHomogPoly_mu G₀ x₆)).mul (isHomogPoly_mu G₀ x₇)).const_mul
      (V₄ x₁ x₂ x₃ x₄ * V₄ x₅ x₆ x₇ x₈ * G₀ x₄ x₈)
    simpa [mul_assoc, mul_left_comm, mul_comm] using h).const_mul (1 / 72 : ℝ)
  have hP4d (W : Fin p → Fin p → Fin p → Fin p → ℝ) :
      IsHomogPoly 4 (fun u ↦ ∑ i₁, ∑ i₂, ∑ i₃, ∑ i₄, W i₁ i₂ i₃ i₄ *
        ((G₀.toEuclideanLin u) i₁ * (G₀.toEuclideanLin u) i₂ *
          (G₀.toEuclideanLin u) i₃ * (G₀.toEuclideanLin u) i₄)) :=
    isHomogPoly_sum _ 4 _ fun i₁ _ ↦ isHomogPoly_sum _ 4 _ fun i₂ _ ↦
      isHomogPoly_sum _ 4 _ fun i₃ _ ↦ isHomogPoly_sum _ 4 _ fun i₄ _ ↦
        ((((isHomogPoly_mu G₀ i₁).mul (isHomogPoly_mu G₀ i₂)).mul (isHomogPoly_mu G₀ i₃)).mul
          (isHomogPoly_mu G₀ i₄)).const_mul _
  have hP2 : IsHomogPoly 4 F2 := (hP4d (pair2Contr V₄ G₀)).const_mul (1 / 16 : ℝ)
  have hP3 : IsHomogPoly 4 F3 := (hP4d (tadContr V₄ G₀)).const_mul (1 / 12 : ℝ)
  have hP4 : IsHomogPoly 2 F4 := (isHomogPoly_sum8 2 _ fun x₁ x₅ x₂ x₃ x₄ x₆ x₇ x₈ ↦ by
    have h := ((isHomogPoly_mu G₀ x₁).mul (isHomogPoly_mu G₀ x₅)).const_mul
      (V₄ x₁ x₂ x₃ x₄ * V₄ x₅ x₆ x₇ x₈ * G₀ x₂ x₃ * G₀ x₄ x₆ * G₀ x₇ x₈)
    simpa [mul_assoc, mul_left_comm, mul_comm] using h).const_mul (1 / 8 : ℝ)
  have hP5 : IsHomogPoly 2 F5 := (isHomogPoly_sum8 2 _ fun x₁ x₅ x₂ x₃ x₄ x₆ x₇ x₈ ↦ by
    have h := ((isHomogPoly_mu G₀ x₁).mul (isHomogPoly_mu G₀ x₅)).const_mul
      (V₄ x₁ x₅ x₃ x₄ * V₄ x₂ x₆ x₇ x₈ * G₀ x₃ x₂ * G₀ x₄ x₆ * G₀ x₇ x₈)
    simpa [mul_assoc, mul_left_comm, mul_comm] using h).const_mul (1 / 8 : ℝ)
  have hP6 : IsHomogPoly 2 F6 := (isHomogPoly_sum8 2 _ fun x₁ x₅ x₂ x₃ x₄ x₆ x₇ x₈ ↦ by
    have h := ((isHomogPoly_mu G₀ x₁).mul (isHomogPoly_mu G₀ x₅)).const_mul
      (V₄ x₁ x₂ x₃ x₄ * V₄ x₅ x₆ x₇ x₈ * G₀ x₂ x₆ * G₀ x₃ x₇ * G₀ x₄ x₈)
    simpa [mul_assoc, mul_left_comm, mul_comm] using h).const_mul (1 / 12 : ℝ)
  have hP78 : IsHomogPoly 0 (fun _ : FieldSpace p ↦ c78) := isHomogPoly_const c78
  rw [dE4_const_mul_cd,
    dE4_add_cd (((((hP1.cd.add hP2.cd).add hP3.cd).add hP4.cd).add hP5.cd).add hP6.cd) hP78.cd,
    dE4_add_cd ((((hP1.cd.add hP2.cd).add hP3.cd).add hP4.cd).add hP5.cd) hP6.cd,
    dE4_add_cd (((hP1.cd.add hP2.cd).add hP3.cd).add hP4.cd) hP5.cd,
    dE4_add_cd ((hP1.cd.add hP2.cd).add hP3.cd) hP4.cd,
    dE4_add_cd (hP1.cd.add hP2.cd) hP3.cd,
    dE4_add_cd hP1.cd hP2.cd,
    dE4_zero_of_homogPoly_ge5 (by norm_num) hP1 a b c d,
    dE4_zero_of_homogPoly_deg2 hP4 a b c d 0,
    dE4_zero_of_homogPoly_deg2 hP5 a b c d 0,
    dE4_zero_of_homogPoly_deg2 hP6 a b c d 0,
    dE4_zero_of_homogPoly_deg0 hP78 a b c d 0]
  simp only [zero_add, add_zero, F2, F3, dE4_const_mul_cd,
    dE4_sum4_mu4 hG₀ (pair2Contr V₄ G₀), dE4_sum4_mu4 hG₀ (tadContr V₄ G₀),
    sum4_pair2Contr_sym4 hV₄ hG₀ a b c d, sum4_tadContr_sym4 hV₄ G₀ a b c d]
  ring

private lemma dE4_halfVar_v1_zero {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ}
    (hV₄ : IsSymm4Tensor V₄) {V₂ : SymMat p}
    (hV₂ : ((0 : FieldSpace p), V₂) ∈ posDefNegDomain p) (a b c d : Fin p) :
    let G₀ := (-(V₂ : Matrix (Fin p) (Fin p) ℝ))⁻¹
    dE (dE (dE (dE (fun u₁ ↦ phi4Expect 0 (u₁, V₂) (fun x ↦ phi4Quartic V₄ x ^ 2) -
        (phi4Expect 0 (u₁, V₂) (phi4Quartic V₄)) ^ 2) a) b) c) d 0 =
      extLegTad V₄ G₀ a b c d + extLegTad V₄ G₀ a b d c +
        extLegTad V₄ G₀ a c d b + extLegTad V₄ G₀ b c d a +
        (channelBubble V₄ G₀ a b c d + channelBubble V₄ G₀ a c b d +
          channelBubble V₄ G₀ a d b c) := by
  intro G₀
  have hG₀ : G₀.IsSymm := invG_isSymm hV₂
  let c78 : ℝ :=
    (1 / 16 : ℝ) * ∑ x₁, ∑ x₂, ∑ x₃, ∑ x₄, ∑ x₅, ∑ x₆, ∑ x₇, ∑ x₈,
        V₄ x₁ x₂ x₅ x₆ * G₀ x₅ x₆ * G₀ x₁ x₃ * G₀ x₂ x₄ * V₄ x₃ x₄ x₇ x₈ * G₀ x₇ x₈ +
      (1 / 48 : ℝ) * ∑ x₁, ∑ x₂, ∑ x₃, ∑ x₄, ∑ x₅, ∑ x₆, ∑ x₇, ∑ x₈,
        V₄ x₁ x₂ x₃ x₄ * G₀ x₁ x₅ * G₀ x₂ x₆ * G₀ x₃ x₇ * G₀ x₄ x₈ * V₄ x₅ x₆ x₇ x₈
  have heq : (fun u₁ : FieldSpace p ↦ phi4Expect 0 (u₁, V₂) (fun x ↦ phi4Quartic V₄ x ^ 2) -
      (phi4Expect 0 (u₁, V₂) (phi4Quartic V₄)) ^ 2) =
      fun u₁ ↦ 2 * (
        (1 / 72 : ℝ) * ∑ x₁, ∑ x₂, ∑ x₃, ∑ x₄, ∑ x₅, ∑ x₆, ∑ x₇, ∑ x₈,
          V₄ x₁ x₂ x₃ x₄ * V₄ x₅ x₆ x₇ x₈ * (G₀.toEuclideanLin u₁) x₁ *
            (G₀.toEuclideanLin u₁) x₂ * (G₀.toEuclideanLin u₁) x₃ *
            (G₀.toEuclideanLin u₁) x₅ * (G₀.toEuclideanLin u₁) x₆ *
            (G₀.toEuclideanLin u₁) x₇ * G₀ x₄ x₈ +
        (1 / 16 : ℝ) * ∑ e, ∑ f, ∑ j, ∑ k, pair2Contr V₄ G₀ e f j k *
          ((G₀.toEuclideanLin u₁) e * (G₀.toEuclideanLin u₁) f *
            (G₀.toEuclideanLin u₁) j * (G₀.toEuclideanLin u₁) k) +
        (1 / 12 : ℝ) * ∑ e, ∑ f, ∑ g, ∑ j, tadContr V₄ G₀ e f g j *
          ((G₀.toEuclideanLin u₁) e * (G₀.toEuclideanLin u₁) f *
            (G₀.toEuclideanLin u₁) g * (G₀.toEuclideanLin u₁) j) +
        (1 / 8 : ℝ) * ∑ x₁, ∑ x₅, ∑ x₂, ∑ x₃, ∑ x₄, ∑ x₆, ∑ x₇, ∑ x₈,
          V₄ x₁ x₂ x₃ x₄ * V₄ x₅ x₆ x₇ x₈ * G₀ x₂ x₃ * G₀ x₄ x₆ * G₀ x₇ x₈ *
            (G₀.toEuclideanLin u₁) x₁ * (G₀.toEuclideanLin u₁) x₅ +
        (1 / 8 : ℝ) * ∑ x₁, ∑ x₅, ∑ x₂, ∑ x₃, ∑ x₄, ∑ x₆, ∑ x₇, ∑ x₈,
          V₄ x₁ x₅ x₃ x₄ * V₄ x₂ x₆ x₇ x₈ * G₀ x₃ x₂ * G₀ x₄ x₆ * G₀ x₇ x₈ *
            (G₀.toEuclideanLin u₁) x₁ * (G₀.toEuclideanLin u₁) x₅ +
        (1 / 12 : ℝ) * ∑ x₁, ∑ x₅, ∑ x₂, ∑ x₃, ∑ x₄, ∑ x₆, ∑ x₇, ∑ x₈,
          V₄ x₁ x₂ x₃ x₄ * V₄ x₅ x₆ x₇ x₈ * G₀ x₂ x₆ * G₀ x₃ x₇ * G₀ x₄ x₈ *
            (G₀.toEuclideanLin u₁) x₁ * (G₀.toEuclideanLin u₁) x₅ + c78) := by
    ext u₁
    have hw : (u₁, V₂) ∈ posDefNegDomain p :=
      (mem_posDefNegDomain_iff (u₁, V₂)).mpr ((mem_posDefNegDomain_iff (0, V₂)).mp hV₂)
    have hhalf := halfVar_phi4Quartic_gaussian hV₄ hw
    rw [sum4_pair2Contr_mul_eq V₄ G₀ u₁, sum4_tadContr_mul_eq V₄ G₀ u₁]
    dsimp only [c78]
    linarith [hhalf]
  rw [heq]
  exact dE4_halfVar_poly hV₄ hG₀ c78 a b c d

/-- Bare-leg second-order coupling derivative `(1 / 2) * d²/dε² |_{ε=0} G₄^{abcd}` at `V₁ = 0`
(`6 ≤ k`), giving the four external-leg 1-loop tadpole insertions plus `(1/2) * (s + t + u)`. -/
theorem half_deriv2_coupling_paramG4_zero {k : ℕ} (hk : 6 ≤ k) {N : ℝ} (hN : 0 < N)
    {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ} (hV₄ : IsSymm4Tensor V₄)
    {V₂ : SymMat p} (hV₂ : ((0 : FieldSpace p), V₂) ∈ posDefNegDomain p) (a b c d : Fin p) :
    let G₀ := (-(V₂ : Matrix (Fin p) (Fin p) ℝ))⁻¹
    (1 / 2 : ℝ) * deriv (fun s : ℝ ↦ deriv (fun ε : ℝ ↦
        paramG4 (fun w ↦ phi4CoupledFreeEnergy k N V₄ (ε, w)) (0, V₂) a b c d) s) 0 =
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
              V₄ e f g h * V₄ j k' l m * G₀ h k' * G₀ l m * G₀ b e * G₀ c f * G₀ d g * G₀ a j) +
        (1 / 2 : ℝ) * (∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
            ∑ j : Fin p, ∑ k' : Fin p, ∑ l : Fin p, ∑ m : Fin p,
              V₄ e f g h * V₄ j k' l m * G₀ a e * G₀ b f * G₀ g j * G₀ h k' * G₀ c l * G₀ d m +
          ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
            ∑ j : Fin p, ∑ k' : Fin p, ∑ l : Fin p, ∑ m : Fin p,
              V₄ e f g h * V₄ j k' l m * G₀ a e * G₀ c f * G₀ g j * G₀ h k' * G₀ b l * G₀ d m +
          ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
            ∑ j : Fin p, ∑ k' : Fin p, ∑ l : Fin p, ∑ m : Fin p,
              V₄ e f g h * V₄ j k' l m * G₀ a e * G₀ d f * G₀ g j * G₀ h k' * G₀ b l * G₀ c m) := by
  intro G₀
  have hk2 : 2 ≤ k := by omega
  have hcomm := deriv2_slice_paramG4_comm (isOpen_coupledPosDomain k N V₄)
    ((contDiffOn_phi4CoupledFreeEnergy k N V₄).of_le (by exact_mod_cast hk))
    (coupledPosDomain_slice_mem hN V₄ hV₂) a b c d
  have hev : (fun w ↦ deriv (fun s : ℝ ↦
      deriv (fun t : ℝ ↦ phi4CoupledFreeEnergy k N V₄ (t, w)) s) 0) =ᶠ[𝓝 ((0 : FieldSpace p), V₂)]
      fun w ↦ phi4Expect 0 w (fun x ↦ phi4Quartic V₄ x ^ 2) -
        (phi4Expect 0 w (phi4Quartic V₄)) ^ 2 := by
    filter_upwards [(isOpen_posDefNegDomain p).mem_nhds hV₂] with w hw
    exact deriv2_coupling_phi4CoupledFreeEnergy_zero hk2 hN V₄ hw
  rw [hcomm, paramG4_congr_of_eventuallyEq hev a b c d,
    paramG4_slice_of_paramSpace ((contDiffOn_phi4Expect_quartic_var V₄).of_le (by simp))
      hV₂ a b c d 0,
    dE4_halfVar_v1_zero hV₄ hV₂ a b c d]
  have hbub (x₁ x₂ x₃ x₄ : Fin p) : channelBubble V₄ G₀ x₁ x₂ x₃ x₄ =
      ∑ e, ∑ f, ∑ g, ∑ h, ∑ j, ∑ k', ∑ l, ∑ m,
        V₄ e f g h * V₄ j k' l m * G₀ x₁ e * G₀ x₂ f *
          G₀ g j * G₀ h k' * G₀ x₃ l * G₀ x₄ m := by
    simp only [channelBubble, pair2Contr, Finset.sum_mul]
    refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun f _ ↦ ?_
    have hswap :
        (∑ j, ∑ k', ∑ g, ∑ h, ∑ l, ∑ m,
            V₄ e f g h * V₄ j k' l m * G₀ g l * G₀ h m *
              G₀ x₁ e * G₀ x₂ f * G₀ x₃ j * G₀ x₄ k') =
          ∑ g, ∑ h, ∑ j, ∑ k', ∑ l, ∑ m,
            V₄ e f g h * V₄ j k' l m * G₀ g l * G₀ h m *
              G₀ x₁ e * G₀ x₂ f * G₀ x₃ j * G₀ x₄ k' :=
      sum4_swap22' fun j k' g h ↦ ∑ l, ∑ m,
        V₄ e f g h * V₄ j k' l m * G₀ g l * G₀ h m * G₀ x₁ e * G₀ x₂ f * G₀ x₃ j * G₀ x₄ k'
    rw [hswap]
    refine Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun h _ ↦ ?_
    rw [sum4_swap22' (fun j k' l m ↦ V₄ e f g h * V₄ j k' l m * G₀ g l * G₀ h m *
      G₀ x₁ e * G₀ x₂ f * G₀ x₃ j * G₀ x₄ k')]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun m _ ↦
      Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k' _ ↦ ?_
    rw [← hV₄.swap12 j k' l m, ← hV₄.swap01 j l k' m, ← hV₄.swap23 l j k' m,
      ← hV₄.swap12 l j m k']
    ring
  have htad (x₁ x₂ x₃ x₄ : Fin p) : extLegTad V₄ G₀ x₁ x₂ x₃ x₄ =
      ∑ e, ∑ f, ∑ g, ∑ h, ∑ j, ∑ k', ∑ l, ∑ m,
        V₄ e f g h * V₄ j k' l m * G₀ h k' * G₀ l m *
          G₀ x₁ e * G₀ x₂ f * G₀ x₃ g * G₀ x₄ j := by
    simp only [extLegTad, tadContr, Finset.sum_mul]
    refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun f _ ↦
      Finset.sum_congr rfl fun g _ ↦ Finset.sum_comm.trans (Finset.sum_congr rfl fun h _ ↦ ?_)
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k' _ ↦
      Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun m _ ↦ by ring
  rw [htad a b c d, htad a b d c, htad a c d b, htad b c d a,
    hbub a b c d, hbub a c b d, hbub a d b c]
  ring

/-- Second-order coupling derivative `d²/dε² |_{ε=0} G₄^{abcd}` at `V₁ = 0` (`6 ≤ k`), equal to
twice the bare-leg expansion `half_deriv2_coupling_paramG4_zero`. -/
theorem deriv2_coupling_paramG4_zero {k : ℕ} (hk : 6 ≤ k) {N : ℝ} (hN : 0 < N)
    {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ} (hV₄ : IsSymm4Tensor V₄)
    {V₂ : SymMat p} (hV₂ : ((0 : FieldSpace p), V₂) ∈ posDefNegDomain p) (a b c d : Fin p) :
    let G₀ := (-(V₂ : Matrix (Fin p) (Fin p) ℝ))⁻¹
    deriv (fun s : ℝ ↦ deriv (fun ε : ℝ ↦
        paramG4 (fun w ↦ phi4CoupledFreeEnergy k N V₄ (ε, w)) (0, V₂) a b c d) s) 0 =
      (∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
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
              V₄ e f g h * V₄ j k' l m * G₀ h k' * G₀ l m * G₀ b e * G₀ c f * G₀ d g * G₀ a j) +
        (∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
            ∑ j : Fin p, ∑ k' : Fin p, ∑ l : Fin p, ∑ m : Fin p,
              V₄ e f g h * V₄ j k' l m * G₀ a e * G₀ b f * G₀ g j * G₀ h k' * G₀ c l * G₀ d m +
          ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
            ∑ j : Fin p, ∑ k' : Fin p, ∑ l : Fin p, ∑ m : Fin p,
              V₄ e f g h * V₄ j k' l m * G₀ a e * G₀ c f * G₀ g j * G₀ h k' * G₀ b l * G₀ d m +
          ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
            ∑ j : Fin p, ∑ k' : Fin p, ∑ l : Fin p, ∑ m : Fin p,
              V₄ e f g h * V₄ j k' l m * G₀ a e * G₀ d f * G₀ g j * G₀ h k' * G₀ b l * G₀ c m) := by
  have h := half_deriv2_coupling_paramG4_zero hk hN hV₄ hV₂ a b c d
  linarith

end SecondOrderG4

end Papers.arxiv_2305_16050
