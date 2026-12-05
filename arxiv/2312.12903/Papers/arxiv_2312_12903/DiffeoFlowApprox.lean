module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yifei Duan, Yongqiang Cai, "A Minimal
   Control Family of Dynamical Systems for Universal Approximation", arXiv:2312.12903 (v1),
   https://arxiv.org/abs/2312.12903. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_12903.Defs
public import Papers.arxiv_2312_12903.CandidateFlows
public import Papers.arxiv_2312_12903.OdeSplitting

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.BumpFunction.DerivativeApproximation
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic

/-!
# Flow-Map Approximation of Orientation-Preserving Diffeomorphisms

Formalization of Proposition 3 and Theorem 1 from Yifei Duan and Yongqiang Cai, *A Minimal
Control Family of
Dynamical Systems for Universal Approximation* (`arXiv:2312.12903v1`, Sections 2.2–2.3 and 3.3).

## Main declarations

* `isLipschitz_span_of_isLipschitz`: the linear span of a globally Lipschitz control family
  consists of globally Lipschitz vector fields.
* `exists_nonneg_linComb_of_mem_span`: every element in the linear span of a symmetric control
  family is a finite nonnegative linear combination of elements of the family.
* `hasCUAP_flowHypothesisSpace_of_dense`: Proposition 3 (`root.tex:193-197`), proving under
  standard Lean axioms that $\mathcal{H}(\mathcal{F})$
  has the $C(\Omega)$-UAP for $\mathrm{Diff}_0(\mathbb{R}^d)$ whenever $\mathcal{F}$ is globally
  Lipschitz and dense in $C(\mathcal{K}, \mathbb{R}^d)$ on compact sets.
* `hasCUAP_flowHypothesisSpace_of_dense_span`: Theorem 1 (`root.tex:204-211` and
  `root.tex:626-629`), proving that $\mathcal{H}(\mathcal{F})$ has
  the $C(\Omega)$-UAP for $\mathrm{Diff}_0(\mathbb{R}^d)$ whenever $\mathcal{F}$ is symmetric,
  globally Lipschitz, and $\mathrm{span}(\mathcal{F})$ is dense in $C(\mathcal{K}, \mathbb{R}^d)$
  on compact sets.

## Source correspondence

* `root.tex` (`arXiv:2312.12903v1`):
  - Proposition 3 (`root.tex:193-197`):
    `hasCUAP_flowHypothesisSpace_of_dense`.
  - Theorem 1 (`root.tex:204-211` and `root.tex:626-629`):
    `hasCUAP_flowHypothesisSpace_of_dense_span`.

## Formalization Notes

None in this module.
-/

public section

open Set Filter Topology Metric MeasureTheory TauCeti
open scoped Manifold ContDiff NNReal ENNReal

namespace Papers.arxiv_2312_12903

/-! ### Linear Span of Symmetric Lipschitz Control Families -/

/-- The linear span of a globally Lipschitz control family consists of globally Lipschitz maps. -/
theorem isLipschitz_span_of_isLipschitz {d : ℕ} {F : ControlFamily d} (hFLip : F.IsLipschitz) :
    ControlFamily.IsLipschitz (Submodule.span ℝ F : Set (Vec d → Vec d)) := by
  rw [ControlFamily.isLipschitz_iff] at hFLip ⊢
  intro g hg
  change g ∈ Submodule.span ℝ F at hg
  induction hg using Submodule.span_induction with
  | mem f hf => exact hFLip f hf
  | zero => exact isGloballyLipschitz_iff.mpr ⟨0, LipschitzWith.const 0⟩
  | add f₁ f₂ _ _ ih₁ ih₂ =>
    obtain ⟨K₁, hK₁⟩ := isGloballyLipschitz_iff.mp ih₁
    obtain ⟨K₂, hK₂⟩ := isGloballyLipschitz_iff.mp ih₂
    exact isGloballyLipschitz_iff.mpr ⟨K₁ + K₂, hK₁.add hK₂⟩
  | smul c f _ ih =>
    obtain ⟨K, hK⟩ := isGloballyLipschitz_iff.mp ih
    refine isGloballyLipschitz_iff.mpr ⟨‖c‖₊ * K, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
    rw [dist_eq_norm, dist_eq_norm, Pi.smul_apply, Pi.smul_apply, ← smul_sub, norm_smul,
      NNReal.coe_mul, coe_nnNorm, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using hK.dist_le_mul x y)
      (norm_nonneg c)

/-- Every element in the linear span of a symmetric control family is a finite linear combination
of elements of the family with nonnegative coefficients. -/
theorem exists_nonneg_linComb_of_mem_span {d : ℕ} {F : ControlFamily d} (hFSymm : F.IsSymmetric)
    {g : Vec d → Vec d} (hg : g ∈ Submodule.span ℝ F) :
    ∃ (m : ℕ) (f : Fin m → Vec d → Vec d) (a : Fin m → ℝ),
      (∀ i, f i ∈ F) ∧ (∀ i, 0 ≤ a i) ∧ g = fun x ↦ ∑ i, a i • f i x := by
  rw [ControlFamily.isSymmetric_iff] at hFSymm
  induction hg using Submodule.span_induction with
  | mem f hf =>
    exact ⟨1, fun _ ↦ f, fun _ ↦ 1, fun _ ↦ hf, fun _ ↦ zero_le_one, by ext x; simp⟩
  | zero =>
    exact ⟨0, Fin.elim0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, by ext x; simp⟩
  | add g₁ g₂ _ _ ih₁ ih₂ =>
    obtain ⟨m₁, f₁, a₁, hf₁, ha₁, hg₁⟩ := ih₁
    obtain ⟨m₂, f₂, a₂, hf₂, ha₂, hg₂⟩ := ih₂
    refine ⟨m₁ + m₂, Fin.append f₁ f₂, Fin.append a₁ a₂, ?_, ?_, ?_⟩
    · intro i
      refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i
      · simpa using hf₁ i₁
      · simpa using hf₂ i₂
    · intro i
      refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i
      · simpa using ha₁ i₁
      · simpa using ha₂ i₂
    · ext x
      simp [hg₁, hg₂, Fin.sum_univ_add]
  | smul c g _ ih =>
    obtain ⟨m, f, a, hf, ha, hg⟩ := ih
    rcases le_total 0 c with hc | hc
    · refine ⟨m, f, fun i ↦ c * a i, hf, fun i ↦ mul_nonneg hc (ha i), ?_⟩
      ext x
      simp [hg, Finset.smul_sum, mul_smul]
    · refine ⟨m, fun i ↦ -f i, fun i ↦ (-c) * a i, fun i ↦ hFSymm (f i) (hf i),
        fun i ↦ mul_nonneg (neg_nonneg.mpr hc) (ha i), ?_⟩
      ext x
      simp [hg, Finset.smul_sum, mul_smul, neg_smul]

/-! ### List Composition and Matrix Helpers -/

private lemma composeList_append {α : Type*} (l₁ l₂ : List (α → α)) (x : α) :
    composeList (l₁ ++ l₂) x = composeList l₁ (composeList l₂ x) := by
  induction l₁ with
  | nil => simp [composeList_nil]
  | cons f tl ih => simp [composeList_cons, ih]

private lemma composeList_mem_flowHypothesisSpace {d : ℕ} {F : ControlFamily d}
    (hs : List (Vec d → Vec d)) (hmem : ∀ g ∈ hs, g ∈ flowHypothesisSpace F) :
    composeList hs ∈ flowHypothesisSpace F := by
  induction hs with
  | nil =>
    have hnil : composeList ([] : List (Vec d → Vec d)) = id := funext composeList_nil
    rw [hnil]
    exact id_mem_flowHypothesisSpace F
  | cons g tl ih =>
    have hcomp : composeList (g :: tl) = g ∘ composeList tl :=
      funext (composeList_cons g tl)
    rw [hcomp]
    exact comp_mem_flowHypothesisSpace (hmem g List.mem_cons_self)
      (ih fun h hh ↦ hmem h (List.mem_cons_of_mem g hh))

theorem mem_flowHypothesisSpace_iff_exists_composeList {d : ℕ}
    {F : ControlFamily d} {h : Vec d → Vec d} :
    h ∈ flowHypothesisSpace F ↔
      ∃ (steps : List (Vec d → Vec d)),
        (∀ φ ∈ steps, ∃ (f : Vec d → Vec d) (_ : f ∈ F)
          (hfLip : IsGloballyLipschitz f) (τ : ℝ), 0 ≤ τ ∧ φ = flowMap f hfLip τ) ∧
        h = composeList steps := by
  constructor
  · intro hh
    rw [mem_flowHypothesisSpace_iff] at hh
    induction hh with
    | id => exact ⟨[], by simp, funext fun x ↦ by simp⟩
    | @step f_s g_s hfF hfLip τ_s hτ _ ih =>
      obtain ⟨steps, hsteps, hcomp⟩ := ih
      refine ⟨flowMap f_s hfLip τ_s :: steps, ?_, funext fun x ↦ ?_⟩
      · intro φ hφ
        rcases List.mem_cons.mp hφ with rfl | hφ
        · exact ⟨f_s, hfF, hfLip, τ_s, hτ, rfl⟩
        · exact hsteps φ hφ
      · simp [hcomp]
  · rintro ⟨steps, hsteps, rfl⟩
    refine composeList_mem_flowHypothesisSpace steps fun φ hφ ↦ ?_
    obtain ⟨f, hfF, hfLip, τ, hτ, rfl⟩ := hsteps φ hφ
    exact flowMap_mem_flowHypothesisSpace hfF hfLip hτ

private lemma approx_composeList_in_flowHypothesisSpace {d : ℕ} {F : ControlFamily d}
    (steps : List (Vec d → Vec d))
    (happrox : ∀ φ ∈ steps, Continuous φ ∧
      ∀ (K' : Set (Vec d)), IsCompact K' → ∀ δ > 0,
        ∃ ψ ∈ flowHypothesisSpace F, ∀ x ∈ K', ‖φ x - ψ x‖ ≤ δ)
    {K : Set (Vec d)} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ h ∈ flowHypothesisSpace F, ∀ x ∈ K, ‖composeList steps x - h x‖ ≤ ε := by
  let tagged := steps.map (fun φ ↦ (φ, (Set.univ : Set (Vec d))))
  have hsteps : ∀ p ∈ tagged, IsOpen p.2 ∧ ContinuousOn p.1 p.2 ∧
      ∀ K' : Set (Vec d), IsCompact K' → K' ⊆ p.2 →
        ∀ δ > 0, ∃ g ∈ flowHypothesisSpace F, ∀ x ∈ K', ‖p.1 x - g x‖ ≤ δ := by
    intro p hp
    rw [List.mem_map] at hp
    obtain ⟨φ, hφ, rfl⟩ := hp
    obtain ⟨hcont, hφ_app⟩ := happrox φ hφ
    exact ⟨isOpen_univ, hcont.continuousOn, fun K' hK' _ δ hδ ↦ hφ_app K' hK' δ hδ⟩
  have hmaps : ∀ (pre suf : List ((Vec d → Vec d) × Set (Vec d)))
      (p : (Vec d → Vec d) × Set (Vec d)),
      tagged = pre ++ p :: suf → MapsTo (composeList (suf.map Prod.fst)) K p.2 := by
    intro pre suf p hsplit x _
    have hp : p ∈ tagged := by
      rw [hsplit]
      simp
    rw [List.mem_map] at hp
    obtain ⟨φ, _, rfl⟩ := hp
    exact Set.mem_univ _
  obtain ⟨approx, _, hmem_approx, herr⟩ :=
    composition_approximation (flowHypothesisSpace F) tagged hsteps K hK hmaps ε hε
  refine ⟨composeList approx, composeList_mem_flowHypothesisSpace approx hmem_approx, ?_⟩
  have hmap : tagged.map Prod.fst = steps := by
    simp [tagged, Function.comp_def]
  simpa [hmap] using herr

private noncomputable def matrixOfCLM {d : ℕ} (L : Vec d →L[ℝ] Vec d) :
    Matrix (Fin d) (Fin d) ℝ :=
  LinearMap.toMatrix (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin d) ℝ).toBasis (L : Vec d →ₗ[ℝ] Vec d)

private lemma affineVecMap_matrixOfCLM {d : ℕ} (L : Vec d →L[ℝ] Vec d) (x : Vec d) :
    affineVecMap (matrixOfCLM L) 0 x = L x := by
  let b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  have hsum : ∑ j : Fin d, x j • b j = x := by
    have h1 := b.sum_repr x
    simpa [b] using h1
  ext i
  have hcoord : (L x) i = ∑ j : Fin d, x j * L (b j) i := by
    conv_lhs => rw [← hsum]
    rw [map_sum]
    simp [Finset.sum_apply]
  rw [affineVecMap_apply, hcoord]
  simp only [PiLp.zero_apply, add_zero]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [matrixOfCLM, b, LinearMap.toMatrix_apply, mul_comm]

private lemma det_matrixOfCLM {d : ℕ} (L : Vec d →L[ℝ] Vec d) :
    (matrixOfCLM L).det = L.det := by
  simp [matrixOfCLM]

/-! ### Step A: Smooth Bi-Lipschitz Approximation of Diffeomorphisms -/

/-- Any $C^1$ diffeomorphism of $\mathbb{R}^d$ is uniformly bi-Lipschitz on every closed ball. -/
private lemma diffZero_bilip_on_closedBall {d : ℕ} {n : ℕ∞ω} (hn : 1 ≤ n)
    {Φ : Vec d ≃ₘ^n⟮𝓘(ℝ, Vec d), 𝓘(ℝ, Vec d)⟯ Vec d} (R : ℝ) :
    ∃ c₁ : ℝ, 0 < c₁ ∧
      ∀ x ∈ Metric.closedBall (0 : Vec d) R, ∀ y ∈ Metric.closedBall (0 : Vec d) R,
        c₁ * ‖x - y‖ ≤ ‖Φ x - Φ y‖ := by
  have hΦsymm_c1 : ContDiff ℝ 1 Φ.symm :=
    (contMDiff_iff_contDiff.mp Φ.symm.contMDiff).of_le (by exact_mod_cast hn)
  have hΦsymm_diff : Differentiable ℝ (Φ.symm : Vec d → Vec d) :=
    hΦsymm_c1.differentiable one_ne_zero
  have hK_img : IsCompact ((Φ : Vec d → Vec d) '' Metric.closedBall (0 : Vec d) R) :=
    (isCompact_closedBall (0 : Vec d) R).image Φ.continuous
  obtain ⟨R₀, hR₀⟩ := hK_img.isBounded.subset_closedBall (0 : Vec d)
  let R' := max R₀ 0
  have hK_sub : (Φ : Vec d → Vec d) '' Metric.closedBall (0 : Vec d) R ⊆
      Metric.closedBall (0 : Vec d) R' :=
    hR₀.trans (Metric.closedBall_subset_closedBall (le_max_left R₀ 0))
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Vec d) R').exists_bound_of_continuousOn
    (hΦsymm_c1.continuous_fderiv one_ne_zero).norm.continuousOn
  let M₀ := max M 0
  refine ⟨(M₀ + 1)⁻¹, inv_pos.mpr (by positivity), fun x hx y hy ↦ ?_⟩
  have hΦx : Φ x ∈ Metric.closedBall (0 : Vec d) R' := hK_sub (mem_image_of_mem _ hx)
  have hΦy : Φ y ∈ Metric.closedBall (0 : Vec d) R' := hK_sub (mem_image_of_mem _ hy)
  have hbound : ∀ z ∈ Metric.closedBall (0 : Vec d) R',
      ‖fderiv ℝ (Φ.symm : Vec d → Vec d) z‖ ≤ M₀ := by
    intro z hz
    have h1 : ‖‖fderiv ℝ (Φ.symm : Vec d → Vec d) z‖‖ ≤ M := hM z hz
    rw [Real.norm_of_nonneg (norm_nonneg _)] at h1
    exact h1.trans (le_max_left M 0)
  have hlip := (convex_closedBall (0 : Vec d) R').norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ hΦsymm_diff.differentiableAt) hbound hΦy hΦx
  have hxy : ‖x - y‖ ≤ (M₀ + 1) * ‖Φ x - Φ y‖ := by
    have hleft : Φ.symm (Φ x) = x := Φ.left_inv x
    have hright : Φ.symm (Φ y) = y := Φ.left_inv y
    conv_lhs => rw [← hleft, ← hright]
    have hnn : 0 ≤ ‖Φ x - Φ y‖ := norm_nonneg _
    nlinarith [le_max_right M 0]
  rw [inv_mul_le_iff₀ (by positivity)]
  exact hxy

/-- Every $\Phi \in \mathrm{Diff}_0(\mathbb{R}^d)$ ($1 \le n$) can be approximated in $C^1$ on
$\overline{B}(0, R)$ by a $C^\infty$ map $g : \mathbb{R}^d \to \mathbb{R}^d$ that is uniformly
bi-Lipschitz on $\overline{B}(0, R)$ and satisfies $\det(Dg(0)) > 0$. -/
private lemma exists_smooth_approx_diffZero {d : ℕ} {n : ℕ∞ω} (hn : 1 ≤ n)
    {Φ : Vec d ≃ₘ^n⟮𝓘(ℝ, Vec d), 𝓘(ℝ, Vec d)⟯ Vec d} (hΦ : Φ ∈ DiffZero d n)
    {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) :
    ∃ (g : Vec d → Vec d) (c₂ : ℝ),
      0 < c₂ ∧
      ContDiff ℝ ∞ g ∧
      (∀ x ∈ Metric.closedBall (0 : Vec d) R, ‖Φ x - g x‖ ≤ ε) ∧
      (∀ x ∈ Metric.closedBall (0 : Vec d) R, ∀ y ∈ Metric.closedBall (0 : Vec d) R,
        c₂ * ‖x - y‖ ≤ ‖g x - g y‖) ∧
      0 < (fderiv ℝ g 0).det := by
  obtain ⟨c₁, hc₁, hΦ_bilip⟩ := diffZero_bilip_on_closedBall hn (Φ := Φ) R
  have hΦ_c1 : ContDiff ℝ 1 (Φ : Vec d → Vec d) :=
    (contMDiff_iff_contDiff.mp Φ.contMDiff).of_le (by exact_mod_cast hn)
  let B := Metric.closedBall (0 : Vec d) R
  have hB_comp : IsCompact B := isCompact_closedBall (0 : Vec d) R
  obtain ⟨g_seq, _, _, _, hg_smooth, hg_lim⟩ :=
    hΦ_c1.contDiffOn.exists_contDiff_hasCompactSupport_tendstoUniformlyOn_iteratedFDeriv
      isOpen_univ hB_comp (subset_univ B)
  have h0_lim : TendstoUniformlyOn g_seq (Φ : Vec d → Vec d) atTop B := by
    have hg0 := hg_lim 0 (by simp)
    rw [Metric.tendstoUniformlyOn_iff] at hg0 ⊢
    intro δ hδ
    filter_upwards [hg0 δ hδ] with m hm x hx
    have h0 := hm x hx
    rw [dist_eq_norm] at h0 ⊢
    refine lt_of_le_of_lt ?_ h0
    have hv := (iteratedFDeriv ℝ 0 (Φ : Vec d → Vec d) x -
      iteratedFDeriv ℝ 0 (g_seq m) x).le_opNorm 0
    have hev : (iteratedFDeriv ℝ 0 (Φ : Vec d → Vec d) x -
        iteratedFDeriv ℝ 0 (g_seq m) x) 0 = Φ x - g_seq m x := by
      simp [iteratedFDeriv_zero_apply]
    rw [hev] at hv
    simpa [Fin.prod_univ_zero] using hv
  have h1_lim : TendstoUniformlyOn (fun m ↦ fderiv ℝ (g_seq m))
      (fderiv ℝ (Φ : Vec d → Vec d)) atTop B := by
    have hg1 := hg_lim 1 (by simp)
    rw [Metric.tendstoUniformlyOn_iff] at hg1 ⊢
    intro δ hδ
    filter_upwards [hg1 δ hδ] with m hm x hx
    have h1 := hm x hx
    rw [dist_eq_norm] at h1 ⊢
    refine lt_of_le_of_lt ?_ h1
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
    have hv := (iteratedFDeriv ℝ 1 (Φ : Vec d → Vec d) x -
      iteratedFDeriv ℝ 1 (g_seq m) x).le_opNorm ![v]
    have hev : (iteratedFDeriv ℝ 1 (Φ : Vec d → Vec d) x -
        iteratedFDeriv ℝ 1 (g_seq m) x) ![v] =
        (fderiv ℝ Φ x - fderiv ℝ (g_seq m) x) v := by
      simp [iteratedFDeriv_one_apply]
    rw [hev] at hv
    simpa [Fin.prod_univ_one] using hv
  have hev0 : ∀ᶠ m in atTop, ∀ x ∈ B, ‖Φ x - g_seq m x‖ ≤ ε := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp h0_lim ε hε] with m hm x hx
    exact le_of_lt (by simpa [dist_eq_norm] using hm x hx)
  have hev1 : ∀ᶠ m in atTop, ∀ x ∈ B, ‖fderiv ℝ (g_seq m) x - fderiv ℝ Φ x‖ ≤ c₁ / 2 := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp h1_lim (c₁ / 2) (half_pos hc₁)] with m hm x hx
    exact le_of_lt (by simpa [dist_comm, dist_eq_norm] using hm x hx)
  have hdet_tendsto : Tendsto (fun m ↦ (fderiv ℝ (g_seq m) 0).det) atTop
      (𝓝 (fderiv ℝ (Φ : Vec d → Vec d) 0).det) := by
    have h0_mem : (0 : Vec d) ∈ B := Metric.mem_closedBall_self hR.le
    have hf0 : Tendsto (fun m ↦ fderiv ℝ (g_seq m) 0) atTop (𝓝 (fderiv ℝ Φ 0)) :=
      h1_lim.tendsto_at h0_mem
    exact (ContinuousLinearMap.continuous_det.tendsto _).comp hf0
  have hev_det : ∀ᶠ m in atTop, 0 < (fderiv ℝ (g_seq m) 0).det :=
    (tendsto_order.mp hdet_tendsto).1 0 ((mem_diffZero_iff.mp hΦ) 0)
  obtain ⟨m, hm0, hm1, hmdet⟩ := (hev0.and (hev1.and hev_det)).exists
  let g := g_seq m
  refine ⟨g, c₁ / 2, half_pos hc₁, (hg_smooth m).1, hm0, fun x hx y hy ↦ ?_, hmdet⟩
  have hdiff_sub : ∀ z ∈ B, DifferentiableAt ℝ (fun w ↦ g w - Φ w) z := fun z _ ↦
    ((hg_smooth m).1.differentiable (by simp)).differentiableAt.sub
      (hΦ_c1.differentiable one_ne_zero).differentiableAt
  have hbound_sub : ∀ z ∈ B, ‖fderiv ℝ (fun w ↦ g w - Φ w) z‖ ≤ c₁ / 2 := by
    intro z hz
    have hfd : fderiv ℝ (fun w ↦ g w - Φ w) z = fderiv ℝ g z - fderiv ℝ Φ z :=
      fderiv_sub ((hg_smooth m).1.differentiable (by simp)).differentiableAt
        (hΦ_c1.differentiable one_ne_zero).differentiableAt
    rw [hfd]
    exact hm1 z hz
  have hmvt := (convex_closedBall (0 : Vec d) R).norm_image_sub_le_of_norm_fderiv_le
    hdiff_sub hbound_sub hy hx
  have htri : ‖Φ x - Φ y‖ ≤ ‖g x - g y‖ + ‖(g x - Φ x) - (g y - Φ y)‖ := by
    have heq : Φ x - Φ y = (g x - g y) - ((g x - Φ x) - (g y - Φ y)) := by abel
    rw [heq]
    exact norm_sub_le _ _
  linarith [hΦ_bilip x hx y hy]

/-! ### Step B: Radial Zooming-In Isotopy -/

/-- Radial zooming-in isotopy $\Psi(t, x) = \int_0^1 Dg(s t x) x \, ds$ connecting the linear map
$Dg(0)$ at $t = 0$ to $x \mapsto g(x) - g(0)$ at $t = 1$. -/
private noncomputable def radialIsotopy {d : ℕ} (g : Vec d → Vec d) (t : ℝ) (x : Vec d) : Vec d :=
  ∫ s in Set.Ioc (0 : ℝ) 1, fderiv ℝ g ((s * t) • x) x

private lemma radialIsotopy_eq_intervalIntegral {d : ℕ} (g : Vec d → Vec d) (t : ℝ) (x : Vec d) :
    radialIsotopy g t x = ∫ s in (0 : ℝ)..1, fderiv ℝ g ((s * t) • x) x :=
  (intervalIntegral.integral_of_le zero_le_one).symm

private lemma radialIsotopy_zero {d : ℕ} (g : Vec d → Vec d) (x : Vec d) :
    radialIsotopy g 0 x = fderiv ℝ g 0 x := by
  rw [radialIsotopy_eq_intervalIntegral]
  simp [intervalIntegral.integral_const]

private lemma radialIsotopy_of_ne_zero {d : ℕ} {g : Vec d → Vec d} (hg : ContDiff ℝ ∞ g)
    {t : ℝ} (ht : t ≠ 0) (x : Vec d) :
    radialIsotopy g t x = t⁻¹ • (g (t • x) - g 0) := by
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s ↦ g ((s * t) • x)) (t • fderiv ℝ g ((s * t) • x) x) s := by
    intro s _
    have h1 : HasDerivAt (fun s : ℝ ↦ (s * t) • x) (t • x) s := by
      simpa using ((hasDerivAt_id s).mul_const t).smul_const x
    have h2 : HasDerivAt (fun s : ℝ ↦ g ((s * t) • x))
        (fderiv ℝ g ((s * t) • x) (t • x)) s :=
      ((hg.differentiable (by simp)).differentiableAt.hasFDerivAt).comp_hasDerivAt s h1
    simpa only [map_smul] using h2
  have hint : IntervalIntegrable (fun s : ℝ ↦ t • fderiv ℝ g ((s * t) • x) x) volume 0 1 := by
    refine Continuous.intervalIntegrable ?_ 0 1
    have hfd_cont : Continuous (fderiv ℝ g) := hg.continuous_fderiv (by simp)
    have harg_cont : Continuous (fun s : ℝ ↦ (s * t) • x) :=
      (continuous_id.mul continuous_const).smul continuous_const
    exact Continuous.const_smul ((hfd_cont.comp harg_cont).clm_apply continuous_const) t
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [intervalIntegral.integral_smul, ← radialIsotopy_eq_intervalIntegral] at hftc
  simp only [one_mul, zero_mul, zero_smul] at hftc
  rw [← hftc, inv_smul_smul₀ ht]

private lemma radialIsotopy_one {d : ℕ} {g : Vec d → Vec d} (hg : ContDiff ℝ ∞ g) (x : Vec d) :
    radialIsotopy g 1 x = g x - g 0 := by
  rw [radialIsotopy_of_ne_zero hg one_ne_zero]
  simp

private lemma contDiff_radialIsotopy {d : ℕ} {g : Vec d → Vec d} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun p : ℝ × Vec d ↦ radialIsotopy g p.1 p.2) := by
  let μ : Measure (Set.Icc (0 : ℝ) 1) := volume.comap Subtype.val
  let w : Set.Icc (0 : ℝ) 1 → ℝ := fun _ ↦ 1
  have hw : Integrable w μ := by
    have h1 : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Icc (0 : ℝ) 1) volume :=
      integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne)
    exact (integrableOn_iff_comap_subtypeVal measurableSet_Icc).mp h1
  let F : (ℝ × Vec d) × ℝ → Vec d :=
    fun q ↦ fderiv ℝ g ((q.2 * q.1.1) • q.1.2) q.1.2
  have hF : ContDiff ℝ ∞ F := by
    have hfd : ContDiff ℝ ∞ (fderiv ℝ g) := hg.fderiv_right (by simp)
    have harg : ContDiff ℝ ∞ (fun q : (ℝ × Vec d) × ℝ ↦ (q.2 * q.1.1) • q.1.2) :=
      (contDiff_snd.mul (contDiff_fst.comp contDiff_fst)).smul (contDiff_snd.comp contDiff_fst)
    exact (hfd.comp harg).clm_apply (contDiff_snd.comp contDiff_fst)
  have hcd := TauCeti.contDiffOn_integral_smul_of_contDiffOn (μ := μ) hw continuous_subtype_val
    isOpen_univ hF.contDiffOn (U := Set.univ) (fun _ _ _ ↦ trivial)
  rw [← contDiffOn_univ]
  refine hcd.congr fun p _ ↦ ?_
  have hsub : (∫ y : Set.Icc (0 : ℝ) 1, F (p, y.1) ∂μ) =
      ∫ s in Set.Icc (0 : ℝ) 1, F (p, s) :=
    MeasureTheory.integral_subtype_comap measurableSet_Icc (fun s ↦ F (p, s))
  rw [radialIsotopy, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  simpa [w, F] using hsub.symm

private lemma radialIsotopy_bilip {d : ℕ} {g : Vec d → Vec d} (hg : ContDiff ℝ ∞ g)
    {R c₂ : ℝ} (hR : 0 < R) (hc₂ : 0 < c₂)
    (hg_bilip : ∀ x ∈ Metric.closedBall (0 : Vec d) R, ∀ y ∈ Metric.closedBall (0 : Vec d) R,
      c₂ * ‖x - y‖ ≤ ‖g x - g y‖)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    {x y : Vec d} (hx : x ∈ Metric.closedBall (0 : Vec d) R)
    (hy : y ∈ Metric.closedBall (0 : Vec d) R) :
    c₂ * ‖x - y‖ ≤ ‖radialIsotopy g t x - radialIsotopy g t y‖ := by
  rcases eq_or_ne t 0 with rfl | ht0
  · rw [radialIsotopy_zero, radialIsotopy_zero, ← map_sub]
    set v := x - y
    by_cases hv : v = 0
    · simp [hv]
    · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have hderiv : HasFDerivAt g (fderiv ℝ g 0) ((0 : ℝ) • v) := by
        rw [zero_smul]
        exact (hg.differentiable (by simp)).differentiableAt.hasFDerivAt
      have hderiv_line : HasDerivAt (fun r : ℝ ↦ g (r • v)) (fderiv ℝ g 0 v) 0 := by
        have h1 : HasDerivAt (fun r : ℝ ↦ r • v) v 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
        have h2 := hderiv.comp_hasDerivAt 0 h1
        simpa [Function.comp_def] using h2
      have hlim : Tendsto (fun r : ℝ ↦ r⁻¹ * ‖g (r • v) - g 0‖) (𝓝[>] 0)
          (𝓝 ‖fderiv ℝ g 0 v‖) := by
        have h1 : Tendsto (fun r : ℝ ↦ r⁻¹ • (g (r • v) - g 0)) (𝓝[>] 0)
            (𝓝 (fderiv ℝ g 0 v)) := by
          simpa [slope_def_field] using hderiv_line.tendsto_slope_zero_right
        have h2 : Tendsto (fun r : ℝ ↦ ‖r⁻¹ • (g (r • v) - g 0)‖) (𝓝[>] 0)
            (𝓝 ‖fderiv ℝ g 0 v‖) := h1.norm
        refine h2.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
      have hev : ∀ᶠ r : ℝ in 𝓝[>] 0, c₂ * ‖v‖ ≤ r⁻¹ * ‖g (r • v) - g 0‖ := by
        filter_upwards [Ioo_mem_nhdsGT (div_pos hR hv_pos)] with r hr
        have hr_ball : r • v ∈ Metric.closedBall (0 : Vec d) R := by
          rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hr.1.le]
          exact (mul_lt_mul_of_pos_right hr.2 hv_pos).le.trans_eq (div_mul_cancel₀ R hv_pos.ne')
        have h0_ball : (0 : Vec d) ∈ Metric.closedBall (0 : Vec d) R :=
          Metric.mem_closedBall_self hR.le
        have hb := hg_bilip (r • v) hr_ball 0 h0_ball
        rw [sub_zero, norm_smul, Real.norm_of_nonneg hr.1.le] at hb
        calc c₂ * ‖v‖ = r⁻¹ * (c₂ * (r * ‖v‖)) := by field_simp [hr.1.ne']
          _ ≤ r⁻¹ * ‖g (r • v) - g 0‖ :=
              mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hr.1.le)
      exact tendsto_le_of_eventuallyLE tendsto_const_nhds hlim hev
  · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
    have htx : t • x ∈ Metric.closedBall (0 : Vec d) R := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg ht_pos.le]
      rw [Metric.mem_closedBall, dist_zero_right] at hx
      nlinarith [ht.2, norm_nonneg x]
    have hty : t • y ∈ Metric.closedBall (0 : Vec d) R := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg ht_pos.le]
      rw [Metric.mem_closedBall, dist_zero_right] at hy
      nlinarith [ht.2, norm_nonneg y]
    rw [radialIsotopy_of_ne_zero hg ht0, radialIsotopy_of_ne_zero hg ht0, ← smul_sub,
      norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht_pos.le)]
    have hsub : (g (t • x) - g 0) - (g (t • y) - g 0) = g (t • x) - g (t • y) := by abel
    rw [hsub]
    have hb := hg_bilip (t • x) htx (t • y) hty
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg ht_pos.le] at hb
    calc c₂ * ‖x - y‖ = t⁻¹ * (c₂ * (t * ‖x - y‖)) := by field_simp [ht0]
      _ ≤ t⁻¹ * ‖g (t • x) - g (t • y)‖ :=
          mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr ht_pos.le)

/-! ### Step C: Time-Discretized Globally Lipschitz Flows -/

private lemma norm_flowMap_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {v : E → E} {K : ℝ≥0} (hv : LipschitzWith K v)
    (hf : IsGloballyLipschitz v) (y : E) {t : ℝ} (ht : 0 ≤ t) :
    ‖flowMap v hf t y - y‖ ≤ ‖v y‖ * t * Real.exp ((K : ℝ) * t) := by
  have hflow_cont : Continuous (fun u : ℝ ↦ flowMap v hf u y) :=
    continuous_iff_continuousAt.mpr fun u ↦ (hasDerivAt_flowMap v hf y u).continuousAt
  have hgr := dist_le_of_approx_trajectories_ODE (v := fun _ ↦ v) (εf := 0) (εg := ‖v y‖)
    (fun _ ↦ hv)
    hflow_cont.continuousOn (fun u _ ↦ (hasDerivAt_flowMap v hf y u).hasDerivWithinAt)
    (fun u _ ↦ by rw [dist_self]) continuousOn_const
    (fun u _ ↦ (hasDerivAt_const u y).hasDerivWithinAt)
    (fun u _ ↦ by rw [dist_eq_norm, zero_sub, norm_neg])
    (by rw [flowMap_zero, dist_self]) t ⟨ht, le_rfl⟩
  rw [dist_eq_norm, sub_zero, zero_add] at hgr
  by_cases hK : (K : ℝ) = 0
  · rw [hK, gronwallBound_K0] at hgr
    dsimp only at hgr
    rw [hK, zero_mul, Real.exp_zero, mul_one]
    linarith
  · rw [gronwallBound_of_K_ne_0 hK] at hgr
    dsimp only at hgr
    have hK_pos : 0 < (K : ℝ) := lt_of_le_of_ne (NNReal.coe_nonneg K) (Ne.symm hK)
    have hexp_sub : Real.exp ((K : ℝ) * t) - 1 ≤ (K : ℝ) * t * Real.exp ((K : ℝ) * t) := by
      have h1 : -((K : ℝ) * t) + 1 ≤ Real.exp (-((K : ℝ) * t)) :=
        Real.add_one_le_exp (-((K : ℝ) * t))
      have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg ((K : ℝ) * t))
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h2
      linarith
    have hdiv : ‖v y‖ / (K : ℝ) * (Real.exp ((K : ℝ) * t) - 1) ≤
        ‖v y‖ * t * Real.exp ((K : ℝ) * t) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hK_pos]
      calc ‖v y‖ * (Real.exp ((K : ℝ) * t) - 1)
          ≤ ‖v y‖ * ((K : ℝ) * t * Real.exp ((K : ℝ) * t)) :=
            mul_le_mul_of_nonneg_left hexp_sub (norm_nonneg _)
        _ = ‖v y‖ * t * Real.exp ((K : ℝ) * t) * (K : ℝ) := by ring
    linarith

private noncomputable def isotopyTimeDerivUncurry {d : ℕ} (Ψ : ℝ → Vec d → Vec d)
    (p : ℝ × Vec d) : Vec d :=
  fderiv ℝ (fun q : ℝ × Vec d ↦ Ψ q.1 q.2) p (1, 0)

private noncomputable def isotopyTimeDeriv {d : ℕ} (Ψ : ℝ → Vec d → Vec d)
    (t : ℝ) (x : Vec d) : Vec d :=
  isotopyTimeDerivUncurry Ψ (t, x)

private lemma hasDerivAt_isotopy {d : ℕ} {Ψ : ℝ → Vec d → Vec d}
    (hΨ : ContDiff ℝ ∞ (fun p : ℝ × Vec d ↦ Ψ p.1 p.2)) (x : Vec d) (t : ℝ) :
    HasDerivAt (fun s ↦ Ψ s x) (isotopyTimeDeriv Ψ t x) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ (s, x)) ((1 : ℝ), (0 : Vec d)) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  exact ((hΨ.differentiable (by simp)).differentiableAt.hasFDerivAt).comp_hasDerivAt t h1

private lemma contDiff_isotopyTimeDerivUncurry {d : ℕ} {Ψ : ℝ → Vec d → Vec d}
    (hΨ : ContDiff ℝ ∞ (fun p : ℝ × Vec d ↦ Ψ p.1 p.2)) :
    ContDiff ℝ ∞ (isotopyTimeDerivUncurry Ψ) :=
  (hΨ.fderiv_right (by simp)).clm_apply contDiff_const

private lemma exists_isotopyTimeDeriv_bounds {d : ℕ} {Ψ : ℝ → Vec d → Vec d}
    (hΨ : ContDiff ℝ ∞ (fun p : ℝ × Vec d ↦ Ψ p.1 p.2)) (R : ℝ) :
    ∃ M₀ L₀ : ℝ, 0 ≤ M₀ ∧ 0 ≤ L₀ ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ Metric.closedBall (0 : Vec d) R,
        ‖isotopyTimeDeriv Ψ t x‖ ≤ M₀) ∧
      (∀ t₁ ∈ Set.Icc (0 : ℝ) 1, ∀ t₂ ∈ Set.Icc (0 : ℝ) 1,
        ∀ x₁ ∈ Metric.closedBall (0 : Vec d) R, ∀ x₂ ∈ Metric.closedBall (0 : Vec d) R,
        ‖isotopyTimeDeriv Ψ t₁ x₁ - isotopyTimeDeriv Ψ t₂ x₂‖ ≤
          L₀ * (|t₁ - t₂| + ‖x₁ - x₂‖)) := by
  have hS_comp : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : Vec d) R) :=
    isCompact_Icc.prod (isCompact_closedBall (0 : Vec d) R)
  have htd_smooth : ContDiff ℝ ∞ (isotopyTimeDerivUncurry Ψ) :=
    contDiff_isotopyTimeDerivUncurry hΨ
  have hfd_cont : Continuous (fderiv ℝ (isotopyTimeDerivUncurry Ψ)) :=
    (htd_smooth.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).continuous
  obtain ⟨M, hM⟩ := hS_comp.exists_bound_of_continuousOn htd_smooth.continuous.norm.continuousOn
  obtain ⟨L, hL⟩ := hS_comp.exists_bound_of_continuousOn hfd_cont.norm.continuousOn
  refine ⟨max M 0, max L 0, le_max_right M 0, le_max_right L 0, ?_, ?_⟩
  · intro t ht x hx
    have h1 := hM (t, x) ⟨ht, hx⟩
    rw [Real.norm_of_nonneg (norm_nonneg _)] at h1
    exact h1.trans (le_max_left M 0)
  · intro t₁ ht₁ t₂ ht₂ x₁ hx₁ x₂ hx₂
    have hL_nn : 0 ≤ max L 0 := le_max_right L 0
    have hbound : ∀ p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : Vec d) R,
        ‖fderiv ℝ (isotopyTimeDerivUncurry Ψ) p‖ ≤ max L 0 := by
      intro p hp
      have h1 := hL p hp
      rw [Real.norm_of_nonneg (norm_nonneg _)] at h1
      exact h1.trans (le_max_left L 0)
    have ht_diff : ∀ s : ℝ,
        DifferentiableAt ℝ (fun t ↦ isotopyTimeDerivUncurry Ψ (t, x₁)) s := fun s ↦
      (htd_smooth.differentiable (by simp)).differentiableAt.comp s
        (differentiableAt_id.prodMk (differentiableAt_const x₁))
    have ht_bound : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        ‖fderiv ℝ (fun t ↦ isotopyTimeDerivUncurry Ψ (t, x₁)) s‖ ≤ max L 0 := by
      intro s hs
      have hcomp_fd : fderiv ℝ (fun t ↦ isotopyTimeDerivUncurry Ψ (t, x₁)) s =
          (fderiv ℝ (isotopyTimeDerivUncurry Ψ) (s, x₁)).comp
            (ContinuousLinearMap.id ℝ ℝ |>.prod 0) := by
        have h1 := (htd_smooth.differentiable (by simp)).differentiableAt (x := (s, x₁)).hasFDerivAt
        have h2 : HasFDerivAt (fun t : ℝ ↦ (t, x₁))
            (ContinuousLinearMap.id ℝ ℝ |>.prod 0) s :=
          (hasFDerivAt_id s).prodMk (hasFDerivAt_const x₁ s)
        exact (h1.comp s h2).fderiv
      rw [hcomp_fd]
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      have hpair : ‖(ContinuousLinearMap.id ℝ ℝ |>.prod (0 : ℝ →L[ℝ] Vec d))‖ ≤ 1 := by
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun r ↦ ?_
        simp [Prod.norm_def]
      calc ‖fderiv ℝ (isotopyTimeDerivUncurry Ψ) (s, x₁)‖ *
              ‖(ContinuousLinearMap.id ℝ ℝ |>.prod (0 : ℝ →L[ℝ] Vec d))‖
          ≤ max L 0 * 1 := mul_le_mul (hbound (s, x₁) ⟨hs, hx₁⟩) hpair (norm_nonneg _) hL_nn
        _ = max L 0 := mul_one _
    have hx_diff : ∀ y : Vec d,
        DifferentiableAt ℝ (fun x ↦ isotopyTimeDerivUncurry Ψ (t₂, x)) y := fun y ↦
      (htd_smooth.differentiable (by simp)).differentiableAt.comp y
        ((differentiableAt_const t₂).prodMk differentiableAt_id)
    have hx_bound : ∀ y ∈ Metric.closedBall (0 : Vec d) R,
        ‖fderiv ℝ (fun x ↦ isotopyTimeDerivUncurry Ψ (t₂, x)) y‖ ≤ max L 0 := by
      intro y hy
      have hcomp_fd : fderiv ℝ (fun x ↦ isotopyTimeDerivUncurry Ψ (t₂, x)) y =
          (fderiv ℝ (isotopyTimeDerivUncurry Ψ) (t₂, y)).comp
            ((0 : Vec d →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ (Vec d))) := by
        have h1 := (htd_smooth.differentiable (by simp)).differentiableAt (x := (t₂, y)).hasFDerivAt
        have h2 : HasFDerivAt (fun x : Vec d ↦ (t₂, x))
            ((0 : Vec d →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ (Vec d))) y :=
          (hasFDerivAt_const t₂ y).prodMk (hasFDerivAt_id y)
        exact (h1.comp y h2).fderiv
      rw [hcomp_fd]
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      have hpair : ‖((0 : Vec d →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ (Vec d)))‖ ≤ 1 := by
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
        simp [Prod.norm_def]
      calc ‖fderiv ℝ (isotopyTimeDerivUncurry Ψ) (t₂, y)‖ *
              ‖((0 : Vec d →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ (Vec d)))‖
          ≤ max L 0 * 1 := mul_le_mul (hbound (t₂, y) ⟨ht₂, hy⟩) hpair (norm_nonneg _) hL_nn
        _ = max L 0 := mul_one _
    have hmvt_t := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_fderiv_le
      (fun s _ ↦ ht_diff s) ht_bound ht₂ ht₁
    have hmvt_x := (convex_closedBall (0 : Vec d) R).norm_image_sub_le_of_norm_fderiv_le
      (fun y _ ↦ hx_diff y) hx_bound hx₂ hx₁
    rw [Real.norm_eq_abs] at hmvt_t
    have htri : ‖isotopyTimeDeriv Ψ t₁ x₁ - isotopyTimeDeriv Ψ t₂ x₂‖ ≤
        ‖isotopyTimeDeriv Ψ t₁ x₁ - isotopyTimeDeriv Ψ t₂ x₁‖ +
        ‖isotopyTimeDeriv Ψ t₂ x₁ - isotopyTimeDeriv Ψ t₂ x₂‖ := by
      rw [← sub_add_sub_cancel (isotopyTimeDeriv Ψ t₁ x₁) (isotopyTimeDeriv Ψ t₂ x₁)]
      exact norm_add_le _ _
    calc ‖isotopyTimeDeriv Ψ t₁ x₁ - isotopyTimeDeriv Ψ t₂ x₂‖
        ≤ max L 0 * |t₁ - t₂| + max L 0 * ‖x₁ - x₂‖ := htri.trans (add_le_add hmvt_t hmvt_x)
      _ = max L 0 * (|t₁ - t₂| + ‖x₁ - x₂‖) := by ring

/-- Extend the instantaneous velocity field $y \mapsto \partial_t \Psi(t, \Psi(t, \cdot)^{-1}(y))$
from $\Psi(t, \overline{B}(0, R))$ to a globally $L_{\mathrm{ext}}$-Lipschitz vector field on
$\mathbb{R}^d$ via `LipschitzOnWith.extend_finite_dimension`. -/
private lemma exists_extended_velField {d : ℕ} {Ψ : ℝ → Vec d → Vec d}
    {R c₂ L₀ : ℝ} (hc₂ : 0 < c₂) (hL₀ : 0 ≤ L₀)
    (hΨ_bilip : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∀ x ∈ Metric.closedBall (0 : Vec d) R, ∀ y ∈ Metric.closedBall (0 : Vec d) R,
        c₂ * ‖x - y‖ ≤ ‖Ψ t x - Ψ t y‖)
    (htd_lip : ∀ t₁ ∈ Set.Icc (0 : ℝ) 1, ∀ t₂ ∈ Set.Icc (0 : ℝ) 1,
      ∀ x₁ ∈ Metric.closedBall (0 : Vec d) R, ∀ x₂ ∈ Metric.closedBall (0 : Vec d) R,
        ‖isotopyTimeDeriv Ψ t₁ x₁ - isotopyTimeDeriv Ψ t₂ x₂‖ ≤
          L₀ * (|t₁ - t₂| + ‖x₁ - x₂‖))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    let K_u : ℝ≥0 := ⟨L₀ / c₂, div_nonneg hL₀ hc₂.le⟩
    ∃ v : Vec d → Vec d,
      LipschitzWith (lipschitzExtensionConstant (Vec d) * K_u) v ∧
      ∀ x ∈ Metric.closedBall (0 : Vec d) R, v (Ψ t x) = isotopyTimeDeriv Ψ t x := by
  classical
  intro K_u
  let B := Metric.closedBall (0 : Vec d) R
  let S_t := (Ψ t) '' B
  let u : Vec d → Vec d := fun y ↦
    if h : ∃ x ∈ B, Ψ t x = y then isotopyTimeDeriv Ψ t h.choose else 0
  have hu_eq : ∀ x ∈ B, u (Ψ t x) = isotopyTimeDeriv Ψ t x := by
    intro x hx
    have hex : ∃ z ∈ B, Ψ t z = Ψ t x := ⟨x, hx, rfl⟩
    simp only [u, hex, ↓reduceDIte]
    congr 1
    have hch := hex.choose_spec
    have hb := hΨ_bilip t ht hex.choose hch.1 x hx
    rw [hch.2, sub_self, norm_zero] at hb
    have hnorm0 : ‖hex.choose - x‖ = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right hb hc₂) (norm_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
  have hu_lip : LipschitzOnWith K_u u S_t := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩
    rw [hu_eq x₁ hx₁, hu_eq x₂ hx₂, dist_eq_norm, dist_eq_norm]
    have h1 := htd_lip t ht t ht x₁ hx₁ x₂ hx₂
    rw [sub_self, abs_zero, zero_add] at h1
    have h2 := hΨ_bilip t ht x₁ hx₁ x₂ hx₂
    change ‖isotopyTimeDeriv Ψ t x₁ - isotopyTimeDeriv Ψ t x₂‖ ≤
      (L₀ / c₂) * ‖Ψ t x₁ - Ψ t x₂‖
    rw [div_mul_eq_mul_div, le_div_iff₀ hc₂]
    nlinarith
  obtain ⟨v, hv_lip, hv_ext⟩ := hu_lip.extend_finite_dimension
  refine ⟨v, hv_lip, fun x hx ↦ ?_⟩
  rw [← hv_ext (mem_image_of_mem _ hx), hu_eq x hx]

private def natIterateList {α : Type*} (step : ℕ → α → α) : ℕ → List (α → α)
  | 0 => []
  | k + 1 => step k :: natIterateList step k

@[simp]
private lemma natIterateList_zero {α : Type*} (step : ℕ → α → α) :
    natIterateList step 0 = [] := rfl

@[simp]
private lemma natIterateList_succ {α : Type*} (step : ℕ → α → α) (k : ℕ) :
    natIterateList step (k + 1) = step k :: natIterateList step k := rfl

/-- Approximate $\Psi(1, \cdot)$ on $\overline{B}(0, R)$ by a finite composition of autonomous
globally Lipschitz flows applied to $\Psi(0, \cdot)$. -/
private lemma exists_discretized_flows_approx_isotopy {d : ℕ} {Ψ : ℝ → Vec d → Vec d}
    (hΨ : ContDiff ℝ ∞ (fun p : ℝ × Vec d ↦ Ψ p.1 p.2))
    {R c₂ δ : ℝ} (hc₂ : 0 < c₂) (hδ : 0 < δ)
    (hΨ_bilip : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∀ x ∈ Metric.closedBall (0 : Vec d) R, ∀ y ∈ Metric.closedBall (0 : Vec d) R,
        c₂ * ‖x - y‖ ≤ ‖Ψ t x - Ψ t y‖) :
    ∃ (steps : List (Vec d → Vec d)),
      (∀ φ ∈ steps, ∃ (w : Vec d → Vec d) (hw : IsGloballyLipschitz w) (τ : ℝ),
        0 ≤ τ ∧ φ = flowMap w hw τ) ∧
      ∀ x ∈ Metric.closedBall (0 : Vec d) R,
        ‖Ψ 1 x - composeList steps (Ψ 0 x)‖ ≤ δ := by
  obtain ⟨M₀, L₀, hM₀, hL₀, htd_bound, htd_lip⟩ := exists_isotopyTimeDeriv_bounds hΨ R
  let K_u : ℝ≥0 := ⟨L₀ / c₂, div_nonneg hL₀ hc₂.le⟩
  let L_ext : ℝ≥0 := lipschitzExtensionConstant (Vec d) * K_u
  have hvel : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ v : Vec d → Vec d,
      LipschitzWith L_ext v ∧
      ∀ x ∈ Metric.closedBall (0 : Vec d) R, v (Ψ t x) = isotopyTimeDeriv Ψ t x :=
    fun t ht ↦ exists_extended_velField hc₂ hL₀ hΨ_bilip htd_lip ht
  choose v hv_lip hv_eq using hvel
  let C_loc : ℝ := L₀ + (L_ext : ℝ) * M₀ * Real.exp (L_ext : ℝ)
  have hC_loc_nn : 0 ≤ C_loc := by positivity
  let C_glob : ℝ := Real.exp (L_ext : ℝ) * C_loc
  have hC_glob_nn : 0 ≤ C_glob := by positivity
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (C_glob / δ)
  let N : ℕ := max N₀ 1
  have hN_pos : (0 : ℝ) < (N : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_max_right N₀ 1))
  let Δt : ℝ := 1 / (N : ℝ)
  have hΔt_pos : 0 < Δt := one_div_pos.mpr hN_pos
  have hΔt_le_one : Δt ≤ 1 := by
    rw [div_le_one hN_pos]
    exact_mod_cast le_max_right N₀ 1
  have ht_mem : ∀ k ≤ N, ((k : ℝ) * Δt) ∈ Set.Icc (0 : ℝ) 1 := by
    intro k hk
    refine ⟨mul_nonneg (Nat.cast_nonneg k) hΔt_pos.le, ?_⟩
    have hk_le : (k : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hk
    calc (k : ℝ) * Δt ≤ (N : ℝ) * Δt := mul_le_mul_of_nonneg_right hk_le hΔt_pos.le
      _ = 1 := mul_one_div_cancel hN_pos.ne'
  let v_step : ℕ → Vec d → Vec d := fun k ↦
    if hk : k ≤ N then v ((k : ℝ) * Δt) (ht_mem k hk) else id
  have hv_step_eq_def : ∀ k (hk : k ≤ N), v_step k = v ((k : ℝ) * Δt) (ht_mem k hk) := by
    intro k hk
    simp [v_step, hk]
  have hv_step_lip : ∀ k ≤ N, LipschitzWith L_ext (v_step k) := by
    intro k hk
    rw [hv_step_eq_def k hk]
    exact hv_lip _ (ht_mem k hk)
  have hv_step_glip : ∀ k ≤ N, IsGloballyLipschitz (v_step k) :=
    fun k hk ↦ isGloballyLipschitz_iff.mpr ⟨L_ext, hv_step_lip k hk⟩
  have hv_step_eq : ∀ k ≤ N, ∀ x ∈ Metric.closedBall (0 : Vec d) R,
      v_step k (Ψ ((k : ℝ) * Δt) x) = isotopyTimeDeriv Ψ ((k : ℝ) * Δt) x := by
    intro k hk x hx
    rw [hv_step_eq_def k hk]
    exact hv_eq _ (ht_mem k hk) x hx
  let φ_step : ℕ → Vec d → Vec d := fun k ↦
    if hk : k ≤ N then flowMap (v_step k) (hv_step_glip k hk) Δt else id
  have hφ_step_eq_def : ∀ k (hk : k ≤ N),
      φ_step k = flowMap (v_step k) (hv_step_glip k hk) Δt := by
    intro k hk
    simp [φ_step, hk]
  have hone_step : ∀ k < N, ∀ x ∈ Metric.closedBall (0 : Vec d) R,
      ‖Ψ (((k + 1 : ℕ) : ℝ) * Δt) x - φ_step k (Ψ ((k : ℝ) * Δt) x)‖ ≤ C_loc * Δt ^ 2 := by
    intro k hkN x hx
    have hk : k ≤ N := le_of_lt hkN
    have hk1 : k + 1 ≤ N := hkN
    let t_k := (k : ℝ) * Δt
    let t_k1 := ((k + 1 : ℕ) : ℝ) * Δt
    have ht_eq : t_k1 = t_k + Δt := by
      simp only [t_k, t_k1, Nat.cast_add, Nat.cast_one]
      ring
    have htk_le : t_k ≤ t_k1 := by linarith
    have htd_x_cont : Continuous (fun s : ℝ ↦ isotopyTimeDeriv Ψ s x) :=
      (contDiff_isotopyTimeDerivUncurry hΨ).continuous.comp
        (continuous_id.prodMk (continuous_const : Continuous fun _ : ℝ ↦ x))
    have hftc : Ψ t_k1 x - Ψ t_k x = ∫ s in t_k..t_k1, isotopyTimeDeriv Ψ s x :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ ↦ hasDerivAt_isotopy hΨ x s)
        (htd_x_cont.intervalIntegrable t_k t_k1)).symm
    rw [hφ_step_eq_def k hk, flowMap_eq_add_integral]
    have hshift : (∫ τ in (0 : ℝ)..Δt,
        v_step k (flowMap (v_step k) (hv_step_glip k hk) τ (Ψ t_k x))) =
        ∫ s in t_k..t_k1,
          v_step k (flowMap (v_step k) (hv_step_glip k hk) (s - t_k) (Ψ t_k x)) := by
      have hcomp := intervalIntegral.integral_comp_sub_right
        (fun τ ↦ v_step k (flowMap (v_step k) (hv_step_glip k hk) τ (Ψ t_k x))) t_k
        (a := t_k) (b := t_k1)
      simpa [sub_self, ht_eq] using hcomp.symm
    have hsub_int : Ψ t_k1 x -
        (Ψ t_k x + ∫ τ in (0 : ℝ)..Δt,
          v_step k (flowMap (v_step k) (hv_step_glip k hk) τ (Ψ t_k x))) =
        ∫ s in t_k..t_k1, (isotopyTimeDeriv Ψ s x -
          v_step k (flowMap (v_step k) (hv_step_glip k hk) (s - t_k) (Ψ t_k x))) := by
      rw [hshift, ← sub_sub, hftc]
      refine (intervalIntegral.integral_sub ?_ ?_).symm
      · exact htd_x_cont.intervalIntegrable t_k t_k1
      · refine Continuous.intervalIntegrable ?_ t_k t_k1
        have hflow_cont : Continuous (fun τ : ℝ ↦
            flowMap (v_step k) (hv_step_glip k hk) τ (Ψ t_k x)) :=
          continuous_iff_continuousAt.mpr fun τ ↦
            (hasDerivAt_flowMap (v_step k) (hv_step_glip k hk) (Ψ t_k x) τ).continuousAt
        exact (hv_step_lip k hk).continuous.comp
          (hflow_cont.comp (continuous_id.sub continuous_const))
    rw [hsub_int]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := C_loc * Δt)
      fun s hs ↦ ?_).trans ?_
    · rw [Set.uIoc_of_le htk_le] at hs
      have hs_mem : s ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨(ht_mem k hk).1.trans hs.1.le, hs.2.trans (ht_mem (k + 1) hk1).2⟩
      have h1 : ‖isotopyTimeDeriv Ψ s x - isotopyTimeDeriv Ψ t_k x‖ ≤ L₀ * Δt := by
        have hb := htd_lip s hs_mem t_k (ht_mem k hk) x hx x hx
        rw [sub_self, norm_zero, add_zero, abs_of_nonneg (by linarith [hs.1])] at hb
        exact hb.trans (mul_le_mul_of_nonneg_left (by linarith [hs.2, ht_eq]) hL₀)
      let τ := s - t_k
      have hτ_nn : 0 ≤ τ := by simp [τ]; linarith [hs.1]
      have hτ_le : τ ≤ Δt := by simp [τ]; linarith [hs.2, ht_eq]
      have hflow_disp : ‖flowMap (v_step k) (hv_step_glip k hk) τ (Ψ t_k x) - Ψ t_k x‖ ≤
          M₀ * Δt * Real.exp (L_ext : ℝ) := by
        have h_est := norm_flowMap_sub_le (hv_step_lip k hk) (hv_step_glip k hk) (Ψ t_k x) hτ_nn
        have hv0 : ‖v_step k (Ψ t_k x)‖ ≤ M₀ := by
          rw [hv_step_eq k hk x hx]
          exact htd_bound t_k (ht_mem k hk) x hx
        have hexp : Real.exp ((L_ext : ℝ) * τ) ≤ Real.exp (L_ext : ℝ) := by
          refine Real.exp_le_exp.mpr ?_
          nlinarith [NNReal.coe_nonneg L_ext, hτ_le, hΔt_le_one]
        calc ‖flowMap (v_step k) (hv_step_glip k hk) τ (Ψ t_k x) - Ψ t_k x‖
            ≤ ‖v_step k (Ψ t_k x)‖ * τ * Real.exp ((L_ext : ℝ) * τ) := h_est
          _ ≤ M₀ * Δt * Real.exp (L_ext : ℝ) := by
              have hmu : ‖v_step k (Ψ t_k x)‖ * τ ≤ M₀ * Δt :=
                mul_le_mul hv0 hτ_le hτ_nn hM₀
              exact mul_le_mul hmu hexp (Real.exp_nonneg _) (mul_nonneg hM₀ hΔt_pos.le)
      have h2 : ‖isotopyTimeDeriv Ψ t_k x -
          v_step k (flowMap (v_step k) (hv_step_glip k hk) τ (Ψ t_k x))‖ ≤
          (L_ext : ℝ) * M₀ * Real.exp (L_ext : ℝ) * Δt := by
        rw [← hv_step_eq k hk x hx]
        have hlip2 := (hv_step_lip k hk).dist_le_mul (Ψ t_k x)
          (flowMap (v_step k) (hv_step_glip k hk) τ (Ψ t_k x))
        rw [dist_eq_norm, dist_eq_norm, norm_sub_rev (Ψ t_k x)] at hlip2
        calc ‖v_step k (Ψ t_k x) -
              v_step k (flowMap (v_step k) (hv_step_glip k hk) τ (Ψ t_k x))‖
            ≤ (L_ext : ℝ) *
                ‖flowMap (v_step k) (hv_step_glip k hk) τ (Ψ t_k x) - Ψ t_k x‖ := hlip2
          _ ≤ (L_ext : ℝ) * (M₀ * Δt * Real.exp (L_ext : ℝ)) :=
              mul_le_mul_of_nonneg_left hflow_disp (NNReal.coe_nonneg L_ext)
          _ = (L_ext : ℝ) * M₀ * Real.exp (L_ext : ℝ) * Δt := by ring
      have htri : ‖isotopyTimeDeriv Ψ s x -
          v_step k (flowMap (v_step k) (hv_step_glip k hk) τ (Ψ t_k x))‖ ≤
          ‖isotopyTimeDeriv Ψ s x - isotopyTimeDeriv Ψ t_k x‖ +
          ‖isotopyTimeDeriv Ψ t_k x -
            v_step k (flowMap (v_step k) (hv_step_glip k hk) τ (Ψ t_k x))‖ := by
        rw [← sub_add_sub_cancel (isotopyTimeDeriv Ψ s x) (isotopyTimeDeriv Ψ t_k x)]
        exact norm_add_le _ _
      calc ‖isotopyTimeDeriv Ψ s x -
            v_step k (flowMap (v_step k) (hv_step_glip k hk) τ (Ψ t_k x))‖
          ≤ L₀ * Δt + (L_ext : ℝ) * M₀ * Real.exp (L_ext : ℝ) * Δt := htri.trans (add_le_add h1 h2)
        _ = C_loc * Δt := by simp only [C_loc]; ring
    · rw [abs_of_nonneg (by linarith), ht_eq]
      ring_nf
      exact le_rfl
  have hprefix_err : ∀ k ≤ N, ∀ x ∈ Metric.closedBall (0 : Vec d) R,
      ‖Ψ ((k : ℝ) * Δt) x - composeList (natIterateList φ_step k) (Ψ 0 x)‖ ≤
        (k : ℝ) * Real.exp ((L_ext : ℝ) * ((k : ℝ) * Δt)) * C_loc * Δt ^ 2 := by
    intro k hk x hx
    induction k with
    | zero => simp
    | succ k ih =>
      have hk_lt : k < N := hk
      have hk_le : k ≤ N := le_of_lt hk_lt
      simp only [natIterateList_succ, composeList_cons]
      have h1 := hone_step k hk_lt x hx
      have hlip_φ : LipschitzWith (Real.exp ((L_ext : ℝ) * Δt)).toNNReal (φ_step k) := by
        rw [hφ_step_eq_def k hk_le]
        have h := lipschitzWith_flowMap (f := v_step k)
          (hv_step_glip k hk_le) (hv_step_lip k hk_le) Δt
        rwa [abs_of_pos hΔt_pos] at h
      have h2 : ‖φ_step k (Ψ ((k : ℝ) * Δt) x) -
          φ_step k (composeList (natIterateList φ_step k) (Ψ 0 x))‖ ≤
          Real.exp ((L_ext : ℝ) * Δt) *
            ‖Ψ ((k : ℝ) * Δt) x - composeList (natIterateList φ_step k) (Ψ 0 x)‖ := by
        have hd := hlip_φ.dist_le_mul (Ψ ((k : ℝ) * Δt) x)
          (composeList (natIterateList φ_step k) (Ψ 0 x))
        rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (Real.exp_nonneg _)] at hd
        exact hd
      have htri : ‖Ψ (((k + 1 : ℕ) : ℝ) * Δt) x -
          φ_step k (composeList (natIterateList φ_step k) (Ψ 0 x))‖ ≤
          ‖Ψ (((k + 1 : ℕ) : ℝ) * Δt) x - φ_step k (Ψ ((k : ℝ) * Δt) x)‖ +
          ‖φ_step k (Ψ ((k : ℝ) * Δt) x) -
            φ_step k (composeList (natIterateList φ_step k) (Ψ 0 x))‖ := by
        rw [← sub_add_sub_cancel (Ψ (((k + 1 : ℕ) : ℝ) * Δt) x)
          (φ_step k (Ψ ((k : ℝ) * Δt) x))]
        exact norm_add_le _ _
      have hexp_prod : Real.exp ((L_ext : ℝ) * Δt) *
          Real.exp ((L_ext : ℝ) * ((k : ℝ) * Δt)) =
          Real.exp ((L_ext : ℝ) * (((k + 1 : ℕ) : ℝ) * Δt)) := by
        rw [← Real.exp_add]
        congr 1
        simp only [Nat.cast_add, Nat.cast_one]
        ring
      have hexp_ge_one : 1 ≤ Real.exp ((L_ext : ℝ) * (((k + 1 : ℕ) : ℝ) * Δt)) :=
        Real.one_le_exp (by positivity)
      have h1_le : C_loc * Δt ^ 2 ≤
          Real.exp ((L_ext : ℝ) * (((k + 1 : ℕ) : ℝ) * Δt)) * C_loc * Δt ^ 2 := by
        have hmul := le_mul_of_one_le_left (by positivity : 0 ≤ C_loc * Δt ^ 2) hexp_ge_one
        linarith
      calc ‖Ψ (((k + 1 : ℕ) : ℝ) * Δt) x -
            φ_step k (composeList (natIterateList φ_step k) (Ψ 0 x))‖
          ≤ C_loc * Δt ^ 2 + Real.exp ((L_ext : ℝ) * Δt) *
              ((k : ℝ) * Real.exp ((L_ext : ℝ) * ((k : ℝ) * Δt)) * C_loc * Δt ^ 2) :=
            htri.trans (add_le_add h1 (h2.trans (mul_le_mul_of_nonneg_left (ih hk_le)
              (Real.exp_nonneg _))))
        _ = C_loc * Δt ^ 2 + (k : ℝ) *
              (Real.exp ((L_ext : ℝ) * Δt) * Real.exp ((L_ext : ℝ) * ((k : ℝ) * Δt))) *
              C_loc * Δt ^ 2 := by ring
        _ = C_loc * Δt ^ 2 + (k : ℝ) *
              Real.exp ((L_ext : ℝ) * (((k + 1 : ℕ) : ℝ) * Δt)) * C_loc * Δt ^ 2 := by
            rw [hexp_prod]
        _ ≤ Real.exp ((L_ext : ℝ) * (((k + 1 : ℕ) : ℝ) * Δt)) * C_loc * Δt ^ 2 +
              (k : ℝ) * Real.exp ((L_ext : ℝ) * (((k + 1 : ℕ) : ℝ) * Δt)) * C_loc * Δt ^ 2 :=
            add_le_add h1_le le_rfl
        _ = ((k + 1 : ℕ) : ℝ) * Real.exp ((L_ext : ℝ) * (((k + 1 : ℕ) : ℝ) * Δt)) *
              C_loc * Δt ^ 2 := by
            simp only [Nat.cast_add, Nat.cast_one]
            ring
  refine ⟨natIterateList φ_step N, ?_, fun x hx ↦ ?_⟩
  · have hmem : ∀ m ≤ N, ∀ φ ∈ natIterateList φ_step m,
        ∃ (w : Vec d → Vec d) (hw : IsGloballyLipschitz w) (τ : ℝ),
          0 ≤ τ ∧ φ = flowMap w hw τ := by
      intro m hm
      induction m with
      | zero => simp
      | succ m ih =>
        intro φ hφ
        simp only [natIterateList_succ, List.mem_cons] at hφ
        rcases hφ with rfl | hφ
        · have hm' : m ≤ N := le_of_lt hm
          exact ⟨v_step m, hv_step_glip m hm', Δt, hΔt_pos.le, hφ_step_eq_def m hm'⟩
        · exact ih (le_of_lt hm) φ hφ
    exact hmem N le_rfl
  · have hN_mul : (N : ℝ) * Δt = 1 := mul_one_div_cancel hN_pos.ne'
    have h1 := hprefix_err N le_rfl x hx
    rw [hN_mul, mul_one] at h1
    have hbound : (N : ℝ) * Real.exp (L_ext : ℝ) * C_loc * Δt ^ 2 ≤ δ := by
      have hN_gt : C_glob / δ < (N : ℝ) :=
        hN₀.trans_le (Nat.cast_le.mpr (le_max_left N₀ 1))
      have h_eq : (N : ℝ) * Real.exp (L_ext : ℝ) * C_loc * Δt ^ 2 = C_glob / (N : ℝ) := by
        simp only [C_glob, Δt]
        field_simp [hN_pos.ne']
      rw [h_eq, div_le_iff₀ hN_pos]
      have h2 : C_glob < (N : ℝ) * δ := (div_lt_iff₀ hδ).mp hN_gt
      linarith
    exact h1.trans hbound

/-! ### Step D: Proposition 3 and Theorem 1 -/

/-- Any autonomous flow map of a globally Lipschitz vector field is uniformly approximable on
compact sets by elements of $\mathcal{H}(\mathcal{F})$ whenever $\mathcal{F}$ is dense in
$C(\mathcal{K}, \mathbb{R}^d)$ for every compact $\mathcal{K}$. -/
private lemma flowMap_approx_of_dense {d : ℕ} {F : ControlFamily d} (hFLip : F.IsLipschitz)
    (hF_dense : ∀ (K : Set (Vec d)), IsCompact K → ∀ (g : Vec d → Vec d), ContinuousOn g K →
      ∀ δ > 0, ∃ f ∈ F, ∀ x ∈ K, ‖g x - f x‖ ≤ δ)
    {w : Vec d → Vec d} (hw : IsGloballyLipschitz w) {τ : ℝ} (hτ : 0 ≤ τ)
    {K : Set (Vec d)} (hK : IsCompact K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ψ ∈ flowHypothesisSpace F, ∀ x ∈ K, ‖flowMap w hw τ x - ψ x‖ ≤ δ := by
  have hFLip' : ∀ f ∈ F, IsGloballyLipschitz f := ControlFamily.isLipschitz_iff.mp hFLip
  obtain ⟨f₀, hf₀F, _⟩ := hF_dense ∅ isCompact_empty id continuousOn_id 1 zero_lt_one
  rcases eq_or_lt_of_le hτ with rfl | hτ_pos
  · refine ⟨flowMap f₀ (hFLip' f₀ hf₀F) 0,
      flowMap_mem_flowHypothesisSpace hf₀F (hFLip' f₀ hf₀F) le_rfl, fun x _ ↦ ?_⟩
    simp [flowMap_zero, hδ.le]
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨id, id_mem_flowHypothesisSpace F, fun _ hx ↦ hx.elim⟩
  obtain ⟨L_nn, hL_nn⟩ := isGloballyLipschitz_iff.mp hw
  let L : ℝ := (L_nn : ℝ)
  have hL : 0 ≤ L := NNReal.coe_nonneg L_nn
  obtain ⟨V, hV⟩ := hK.exists_bound_of_continuousOn hL_nn.continuous.norm.continuousOn
  let V₀ := max V 0
  have hV₀ : ∀ x ∈ K, ‖w x‖ ≤ V₀ := by
    intro x hx
    have h1 := hV x hx
    rw [Real.norm_of_nonneg (norm_nonneg _)] at h1
    exact h1.trans (le_max_left V 0)
  let R_enl := (V₀ + 1) * τ * Real.exp (L * τ)
  have hR_enl_pos : 0 < R_enl := by positivity
  let K_enl : Set (Vec d) :=
    (fun p : Vec d × Vec d ↦ p.1 + R_enl • p.2) '' (K ×ˢ Metric.closedBall (0 : Vec d) 1)
  have hK_enl_comp : IsCompact K_enl :=
    (hK.prod (isCompact_closedBall 0 1)).image
      (continuous_fst.add (continuous_snd.const_smul R_enl))
  let η := min (1 / 2 : ℝ) (δ / (τ * Real.exp (L * τ)))
  have hη_pos : 0 < η := lt_min (by norm_num) (div_pos hδ (by positivity))
  obtain ⟨f, hfF, hf_close⟩ :=
    hF_dense K_enl hK_enl_comp w hL_nn.continuous.continuousOn η hη_pos
  let hfLip : IsGloballyLipschitz f := hFLip' f hfF
  refine ⟨flowMap f hfLip τ, flowMap_mem_flowHypothesisSpace hfF hfLip hτ_pos.le, fun x hx ↦ ?_⟩
  have hmem_enl : ∀ y : Vec d, ‖y - x‖ ≤ R_enl → y ∈ K_enl := by
    intro y hy
    refine ⟨(x, R_enl⁻¹ • (y - x)), ⟨hx, ?_⟩, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hR_enl_pos.le)]
      calc R_enl⁻¹ * ‖y - x‖ ≤ R_enl⁻¹ * R_enl :=
            mul_le_mul_of_nonneg_left hy (inv_nonneg.mpr hR_enl_pos.le)
        _ = 1 := inv_mul_cancel₀ hR_enl_pos.ne'
    · dsimp only
      rw [smul_smul, mul_inv_cancel₀ hR_enl_pos.ne', one_smul, add_sub_cancel]
  have hw_traj : ∀ s ∈ Set.Icc (0 : ℝ) τ, ‖flowMap w hw s x - x‖ ≤ V₀ * τ * Real.exp (L * τ) := by
    intro s hs
    calc ‖flowMap w hw s x - x‖
        ≤ ‖w x‖ * s * Real.exp (L * s) := norm_flowMap_sub_le hL_nn hw x hs.1
      _ ≤ V₀ * τ * Real.exp (L * τ) := by
          have h1 : ‖w x‖ * s ≤ V₀ * τ := mul_le_mul (hV₀ x hx) hs.2 hs.1 (le_max_right V 0)
          have h2 : Real.exp (L * s) ≤ Real.exp (L * τ) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 hL)
          exact mul_le_mul h1 h2 (Real.exp_nonneg _) (mul_nonneg (le_max_right V 0) hτ_pos.le)
  have hgr_on : ∀ r ∈ Set.Icc (0 : ℝ) τ,
      (∀ s ∈ Set.Ico (0 : ℝ) r, flowMap f hfLip s x ∈ K_enl) →
      ∀ s ∈ Set.Icc (0 : ℝ) r, ‖flowMap w hw s x - flowMap f hfLip s x‖ ≤
        η * τ * Real.exp (L * τ) := by
    intro r hr hstay s hs
    have hcont_w : Continuous (fun u : ℝ ↦ flowMap w hw u x) :=
      continuous_iff_continuousAt.mpr fun u ↦ (hasDerivAt_flowMap w hw x u).continuousAt
    have hcont_f : Continuous (fun u : ℝ ↦ flowMap f hfLip u x) :=
      continuous_iff_continuousAt.mpr fun u ↦ (hasDerivAt_flowMap f hfLip x u).continuousAt
    have hgr := dist_le_of_approx_trajectories_ODE_of_mem
      (v := fun _ ↦ w) (s := fun _ ↦ K_enl) (εf := 0) (εg := η)
      (fun _ _ ↦ hL_nn.lipschitzOnWith)
      hcont_w.continuousOn (fun u _ ↦ (hasDerivAt_flowMap w hw x u).hasDerivWithinAt)
      (fun u _ ↦ by rw [dist_self])
      (fun u hu ↦ hmem_enl _ ((hw_traj u ⟨hu.1, hu.2.le.trans hr.2⟩).trans (by
        have hpos : 0 ≤ τ * Real.exp (L * τ) := by positivity
        nlinarith)))
      hcont_f.continuousOn (fun u _ ↦ (hasDerivAt_flowMap f hfLip x u).hasDerivWithinAt)
      (fun u hu ↦ by
        rw [dist_eq_norm, norm_sub_rev]
        exact hf_close _ (hstay u hu))
      hstay (by rw [flowMap_zero, flowMap_zero, dist_self]) s hs
    rw [dist_eq_norm, sub_zero, zero_add] at hgr
    by_cases hL0 : (L_nn : ℝ) = 0
    · rw [hL0, gronwallBound_K0] at hgr
      dsimp only at hgr
      change ‖flowMap w hw s x - flowMap f hfLip s x‖ ≤ η * τ * Real.exp ((L_nn : ℝ) * τ)
      rw [hL0, zero_mul, Real.exp_zero, mul_one]
      have hs_τ : s ≤ τ := hs.2.trans hr.2
      nlinarith [hη_pos]
    · rw [gronwallBound_of_K_ne_0 hL0] at hgr
      dsimp only at hgr
      have hL0' : L ≠ 0 := hL0
      have hL_pos : 0 < L := lt_of_le_of_ne hL (Ne.symm hL0')
      have hs_τ : s ≤ τ := hs.2.trans hr.2
      have hexp_sub : Real.exp (L * s) - 1 ≤ L * s * Real.exp (L * s) := by
        have h1 : -(L * s) + 1 ≤ Real.exp (-(L * s)) := Real.add_one_le_exp (-(L * s))
        have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg (L * s))
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h2
        linarith
      have hdiv : η / L * (Real.exp (L * s) - 1) ≤ η * τ * Real.exp (L * τ) := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hL_pos]
        calc η * (Real.exp (L * s) - 1)
            ≤ η * (L * s * Real.exp (L * s)) := mul_le_mul_of_nonneg_left hexp_sub hη_pos.le
          _ ≤ η * (L * τ * Real.exp (L * τ)) := by
              refine mul_le_mul_of_nonneg_left ?_ hη_pos.le
              have h1 : L * s ≤ L * τ := mul_le_mul_of_nonneg_left hs_τ hL
              have h2 : Real.exp (L * s) ≤ Real.exp (L * τ) := Real.exp_le_exp.mpr h1
              exact mul_le_mul h1 h2 (Real.exp_nonneg _) (mul_nonneg hL hτ_pos.le)
          _ = η * τ * Real.exp (L * τ) * L := by ring
      change ‖flowMap w hw s x - flowMap f hfLip s x‖ ≤
        0 * Real.exp (L * s) + η / L * (Real.exp (L * s) - 1) at hgr
      linarith
  let T : Set (Set.Icc (0 : ℝ) τ) :=
    { u | ‖flowMap f hfLip u.1 x - x‖ ≤ R_enl }
  have hT_closed : IsClosed T := by
    have hcont_f : Continuous (fun u : Set.Icc (0 : ℝ) τ ↦ ‖flowMap f hfLip u.1 x - x‖) :=
      ((continuous_iff_continuousAt.mpr fun u ↦
        (hasDerivAt_flowMap f hfLip x u).continuousAt).comp continuous_subtype_val |>.sub
        continuous_const).norm
    exact isClosed_le hcont_f continuous_const
  have hT_open : IsOpen T := by
    rw [isOpen_iff_mem_nhds]
    intro u hu
    have hstrict : ‖flowMap f hfLip u.1 x - x‖ < R_enl := by
      have hstay_u : ∀ s ∈ Set.Ico (0 : ℝ) u.1, flowMap f hfLip s x ∈ K_enl := by
        intro s hs
        refine hmem_enl _ ?_
        by_contra hnot
        push Not at hnot
        let E_set : Set ℝ := { r | r ∈ Set.Icc (0 : ℝ) u.1 ∧ R_enl ≤ ‖flowMap f hfLip r x - x‖ }
        have hs_mem : s ∈ E_set := ⟨⟨hs.1, hs.2.le⟩, hnot.le⟩
        have hE_ne : E_set.Nonempty := ⟨s, hs_mem⟩
        have hE_bdd : BddBelow E_set := ⟨0, fun _ hr ↦ hr.1.1⟩
        let r₀ := sInf E_set
        have hr₀_mem : r₀ ∈ Set.Icc (0 : ℝ) u.1 :=
          ⟨le_csInf (s := E_set) hE_ne fun _ hr ↦ hr.1.1,
            (csInf_le (s := E_set) hE_bdd hs_mem).trans hs.2.le⟩
        have hcont_norm : Continuous (fun r : ℝ ↦ ‖flowMap f hfLip r x - x‖) :=
          ((continuous_iff_continuousAt.mpr fun r ↦
            (hasDerivAt_flowMap f hfLip x r).continuousAt).sub continuous_const).norm
        have hE_closed : IsClosed E_set :=
          isClosed_Icc.inter (isClosed_le continuous_const hcont_norm)
        have hr₀_in : r₀ ∈ E_set := hE_closed.csInf_mem hE_ne hE_bdd
        have hbefore : ∀ r ∈ Set.Ico (0 : ℝ) r₀, flowMap f hfLip r x ∈ K_enl := by
          intro r hr
          refine hmem_enl _ ?_
          by_contra hge
          push Not at hge
          have hmem_r : r ∈ E_set := ⟨⟨hr.1, hr.2.le.trans hr₀_mem.2⟩, hge.le⟩
          exact not_lt.mpr (csInf_le (s := E_set) hE_bdd hmem_r) hr.2
        have herr_r₀ := hgr_on r₀ ⟨hr₀_mem.1, hr₀_mem.2.trans u.2.2⟩ hbefore r₀
          ⟨hr₀_mem.1, le_rfl⟩
        have hw_r₀ := hw_traj r₀ ⟨hr₀_mem.1, hr₀_mem.2.trans u.2.2⟩
        have htri_r₀ : ‖flowMap f hfLip r₀ x - x‖ ≤
            ‖flowMap w hw r₀ x - flowMap f hfLip r₀ x‖ + ‖flowMap w hw r₀ x - x‖ := by
          rw [norm_sub_rev (flowMap w hw r₀ x) (flowMap f hfLip r₀ x),
            ← sub_add_sub_cancel (flowMap f hfLip r₀ x) (flowMap w hw r₀ x) x]
          exact norm_add_le _ _
        have hlt_r₀ : ‖flowMap f hfLip r₀ x - x‖ < R_enl := by
          have h1 : η * τ * Real.exp (L * τ) ≤ (1 / 2 : ℝ) * τ * Real.exp (L * τ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (min_le_left _ _) hτ_pos.le) (Real.exp_nonneg _)
          have hhalf_pos : 0 < (1 / 2 : ℝ) * τ * Real.exp (L * τ) := by positivity
          have hR_eq : R_enl = V₀ * τ * Real.exp (L * τ) +
              (1 / 2 : ℝ) * τ * Real.exp (L * τ) + (1 / 2 : ℝ) * τ * Real.exp (L * τ) := by
            dsimp only [R_enl]
            ring
          linarith
        exact not_lt.mpr hr₀_in.2 hlt_r₀
      have herr_u := hgr_on u.1 u.2 hstay_u u.1 ⟨u.2.1, le_rfl⟩
      have hw_u := hw_traj u.1 u.2
      have htri_u : ‖flowMap f hfLip u.1 x - x‖ ≤
          ‖flowMap w hw u.1 x - flowMap f hfLip u.1 x‖ + ‖flowMap w hw u.1 x - x‖ := by
        rw [norm_sub_rev (flowMap w hw u.1 x) (flowMap f hfLip u.1 x),
          ← sub_add_sub_cancel (flowMap f hfLip u.1 x) (flowMap w hw u.1 x) x]
        exact norm_add_le _ _
      have h1 : η * τ * Real.exp (L * τ) ≤ (1 / 2 : ℝ) * τ * Real.exp (L * τ) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (min_le_left _ _) hτ_pos.le) (Real.exp_nonneg _)
      have hhalf_pos : 0 < (1 / 2 : ℝ) * τ * Real.exp (L * τ) := by positivity
      have hR_eq : R_enl = V₀ * τ * Real.exp (L * τ) +
          (1 / 2 : ℝ) * τ * Real.exp (L * τ) + (1 / 2 : ℝ) * τ * Real.exp (L * τ) := by
        dsimp only [R_enl]
        ring
      linarith
    have hcont_f : Continuous (fun v : Set.Icc (0 : ℝ) τ ↦ ‖flowMap f hfLip v.1 x - x‖) :=
      ((continuous_iff_continuousAt.mpr fun v ↦
        (hasDerivAt_flowMap f hfLip x v).continuousAt).comp continuous_subtype_val |>.sub
        continuous_const).norm
    exact Filter.mem_of_superset (isOpen_lt hcont_f continuous_const |>.mem_nhds hstrict)
      fun _ hv ↦ le_of_lt hv
  have hT_univ : T = Set.univ := by
    have : ConnectedSpace (Set.Icc (0 : ℝ) τ) :=
      Subtype.connectedSpace ⟨⟨0, ⟨le_rfl, hτ_pos.le⟩⟩, isPreconnected_Icc⟩
    have h0_mem : (⟨0, ⟨le_rfl, hτ_pos.le⟩⟩ : Set.Icc (0 : ℝ) τ) ∈ T := by
      simp [T, flowMap_zero, hR_enl_pos.le]
    exact IsClopen.eq_univ ⟨hT_closed, hT_open⟩ ⟨_, h0_mem⟩
  have hstay_all : ∀ s ∈ Set.Ico (0 : ℝ) τ, flowMap f hfLip s x ∈ K_enl := by
    intro s hs
    have hs_mem : (⟨s, ⟨hs.1, hs.2.le⟩⟩ : Set.Icc (0 : ℝ) τ) ∈ T := by
      rw [hT_univ]
      exact Set.mem_univ _
    exact hmem_enl _ hs_mem
  have herr_final := hgr_on τ ⟨hτ_pos.le, le_rfl⟩ hstay_all τ ⟨hτ_pos.le, le_rfl⟩
  have hη_eps : η * τ * Real.exp (L * τ) ≤ δ := by
    have h1 : η ≤ δ / (τ * Real.exp (L * τ)) := min_le_right _ _
    have h2 : 0 < τ * Real.exp (L * τ) := by positivity
    calc η * τ * Real.exp (L * τ) = η * (τ * Real.exp (L * τ)) := by ring
      _ ≤ (δ / (τ * Real.exp (L * τ))) * (τ * Real.exp (L * τ)) :=
          mul_le_mul_of_nonneg_right h1 h2.le
      _ = δ := div_mul_cancel₀ δ h2.ne'
  exact herr_final.trans hη_eps

/-- **Proposition 3** (`root.tex:193-197`): if a globally Lipschitz
control family $\mathcal{F}$ is dense in $C(\mathcal{K}, \mathbb{R}^d)$ for every compact
$\mathcal{K} \subset \mathbb{R}^d$, then $\mathcal{H}(\mathcal{F})$ has the $C(\Omega)$-UAP for
$\mathrm{Diff}_0(\mathbb{R}^d)$. -/
theorem hasCUAP_flowHypothesisSpace_of_dense {d : ℕ} {n : ℕ∞ω} (hn : 1 ≤ n)
    {Ω : Set (Vec d)} (hΩ : IsCompact Ω) {F : ControlFamily d} (hFLip : F.IsLipschitz)
    (hF_dense : ∀ (K : Set (Vec d)), IsCompact K → ∀ (g : Vec d → Vec d), ContinuousOn g K →
      ∀ δ > 0, ∃ f ∈ F, ∀ x ∈ K, ‖g x - f x‖ ≤ δ) :
    HasCUAP Ω (diffZeroFunSet d n) (flowHypothesisSpace F) := by
  rw [hasCUAP_iff]
  intro g₀ hg₀ ε hε
  obtain ⟨Φ, hΦ, rfl⟩ := mem_diffZeroFunSet_iff.mp hg₀
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨id, id_mem_flowHypothesisSpace F, fun x _ ↦ ?_⟩
    have h0 : (Φ : Vec 0 → Vec 0) x - id x = 0 := Subsingleton.elim _ _
    rw [h0, supVecNorm_zero]
    exact hε.le
  obtain ⟨R₀, hR₀⟩ := hΩ.isBounded.subset_closedBall (0 : Vec d)
  let R := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
  have hΩ_sub : Ω ⊆ Metric.closedBall (0 : Vec d) R :=
    hR₀.trans (Metric.closedBall_subset_closedBall (le_max_left R₀ 1))
  obtain ⟨g, c₂, hc₂, hg_smooth, hg_close, hg_bilip, hg_det0⟩ :=
    exists_smooth_approx_diffZero hn hΦ hR_pos (by linarith : 0 < ε / 4)
  let Ψ : ℝ → Vec d → Vec d := radialIsotopy g
  have hΨ_smooth : ContDiff ℝ ∞ (fun p : ℝ × Vec d ↦ Ψ p.1 p.2) :=
    contDiff_radialIsotopy hg_smooth
  have hΨ_bilip : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∀ x ∈ Metric.closedBall (0 : Vec d) R, ∀ y ∈ Metric.closedBall (0 : Vec d) R,
        c₂ * ‖x - y‖ ≤ ‖Ψ t x - Ψ t y‖ :=
    fun t ht x hx y hy ↦ radialIsotopy_bilip hg_smooth hR_pos hc₂ hg_bilip ht hx hy
  obtain ⟨discSteps, hdisc_mem, hdisc_err⟩ :=
    exists_discretized_flows_approx_isotopy hΨ_smooth hc₂ (by linarith : 0 < ε / 4) hΨ_bilip
  let W₀ : Matrix (Fin d) (Fin d) ℝ := matrixOfCLM (fderiv ℝ g 0)
  have hW₀_det : 0 < W₀.det := by
    rw [det_matrixOfCLM]
    exact hg_det0
  have hlin_mem : affineVecMap W₀ 0 ∈ flowHypothesisSpace (linearControlFamily d) :=
    affine_mem_flowHypothesisSpace_linear hW₀_det 0
  have hshift_det : (0 : ℝ) < (1 : Matrix (Fin d) (Fin d) ℝ).det := by simp
  have hshift_mem : affineVecMap 1 (g 0) ∈ flowHypothesisSpace (linearControlFamily d) :=
    affine_mem_flowHypothesisSpace_linear hshift_det (g 0)
  obtain ⟨linSteps, hlinSteps_mem, hlin_eq⟩ :=
    mem_flowHypothesisSpace_iff_exists_composeList.mp hlin_mem
  obtain ⟨shiftSteps, hshiftSteps_mem, hshift_eq⟩ :=
    mem_flowHypothesisSpace_iff_exists_composeList.mp hshift_mem
  let allSteps : List (Vec d → Vec d) := shiftSteps ++ discSteps ++ linSteps
  have hall_approx : ∀ φ ∈ allSteps, Continuous φ ∧
      ∀ (K' : Set (Vec d)), IsCompact K' → ∀ δ > 0,
        ∃ ψ ∈ flowHypothesisSpace F, ∀ x ∈ K', ‖φ x - ψ x‖ ≤ δ := by
    intro φ hφ
    have hflow_case : ∃ (w : Vec d → Vec d) (hw : IsGloballyLipschitz w) (τ : ℝ),
        0 ≤ τ ∧ φ = flowMap w hw τ := by
      simp only [allSteps, List.mem_append] at hφ
      rcases hφ with (hφ | hφ) | hφ
      · obtain ⟨f, _, hfLip, τ, hτ, rfl⟩ := hshiftSteps_mem φ hφ
        exact ⟨f, hfLip, τ, hτ, rfl⟩
      · exact hdisc_mem φ hφ
      · obtain ⟨f, _, hfLip, τ, hτ, rfl⟩ := hlinSteps_mem φ hφ
        exact ⟨f, hfLip, τ, hτ, rfl⟩
    obtain ⟨w, hw, τ, hτ, rfl⟩ := hflow_case
    obtain ⟨L_nn, hL_nn⟩ := isGloballyLipschitz_iff.mp hw
    refine ⟨(lipschitzWith_flowMap hw hL_nn τ).continuous, fun K' hK' δ hδ ↦ ?_⟩
    exact flowMap_approx_of_dense hFLip hF_dense hw hτ hK' hδ
  obtain ⟨h, hhF, hh_err⟩ :=
    approx_composeList_in_flowHypothesisSpace allSteps hall_approx hΩ (by linarith : 0 < ε / 4)
  refine ⟨h, hhF, fun x hx ↦ ?_⟩
  have hxR : x ∈ Metric.closedBall (0 : Vec d) R := hΩ_sub hx
  have hshift_apply : ∀ y : Vec d, affineVecMap 1 (g 0) y = y + g 0 := by
    intro y
    ext i
    simp [affineVecMap_apply, Matrix.one_apply]
  have hcomp_eq : composeList allSteps x =
      composeList discSteps (Ψ 0 x) + g 0 := by
    simp only [allSteps, composeList_append]
    rw [← hlin_eq, ← hshift_eq, hshift_apply, affineVecMap_matrixOfCLM, ← radialIsotopy_zero g x]
  have hg_split : g x = Ψ 1 x + g 0 := by
    have h1 := radialIsotopy_one hg_smooth x
    simp only [Ψ]
    rw [h1, sub_add_cancel]
  have h1 : ‖Φ x - g x‖ ≤ ε / 4 := hg_close x hxR
  have h2 : ‖g x - composeList allSteps x‖ ≤ ε / 4 := by
    rw [hg_split, hcomp_eq, add_sub_add_right_eq_sub]
    exact hdisc_err x hxR
  have h3 : ‖composeList allSteps x - h x‖ ≤ ε / 4 := hh_err x hx
  have htot : ‖Φ x - h x‖ ≤ ε := by
    have htri : ‖Φ x - h x‖ ≤
        ‖Φ x - g x‖ + ‖g x - composeList allSteps x‖ + ‖composeList allSteps x - h x‖ := by
      calc ‖Φ x - h x‖
          ≤ ‖Φ x - composeList allSteps x‖ + ‖composeList allSteps x - h x‖ := by
            rw [← sub_add_sub_cancel (Φ x) (composeList allSteps x) (h x)]
            exact norm_add_le _ _
        _ ≤ (‖Φ x - g x‖ + ‖g x - composeList allSteps x‖) +
              ‖composeList allSteps x - h x‖ := by
            refine add_le_add ?_ le_rfl
            rw [← sub_add_sub_cancel (Φ x) (g x) (composeList allSteps x)]
            exact norm_add_le _ _
    linarith
  exact (supVecNorm_le_norm _).trans htot

/-- **Theorem 1** (`root.tex:204-211` and `root.tex:626-629`):
if $\mathcal{F}$ is a symmetric globally Lipschitz control family whose linear span is dense in
$C(\mathcal{K}, \mathbb{R}^d)$ for every compact $\mathcal{K} \subset \mathbb{R}^d$, then
$\mathcal{H}(\mathcal{F})$ has the $C(\Omega)$-UAP for $\mathrm{Diff}_0(\mathbb{R}^d)$. -/
theorem hasCUAP_flowHypothesisSpace_of_dense_span {d : ℕ} {n : ℕ∞ω} (hn : 1 ≤ n)
    {Ω : Set (Vec d)} (hΩ : IsCompact Ω) {F : ControlFamily d} (hFLip : F.IsLipschitz)
    (hFSymm : F.IsSymmetric)
    (hSpan_dense : ∀ (K : Set (Vec d)), IsCompact K → ∀ (g : Vec d → Vec d), ContinuousOn g K →
      ∀ δ > 0, ∃ f ∈ (Submodule.span ℝ F : Set (Vec d → Vec d)), ∀ x ∈ K, ‖g x - f x‖ ≤ δ) :
    HasCUAP Ω (diffZeroFunSet d n) (flowHypothesisSpace F) := by
  let G : ControlFamily d := (Submodule.span ℝ F : Set (Vec d → Vec d))
  have hGLip : G.IsLipschitz := isLipschitz_span_of_isLipschitz hFLip
  have hGUAP : HasCUAP Ω (diffZeroFunSet d n) (flowHypothesisSpace G) :=
    hasCUAP_flowHypothesisSpace_of_dense hn hΩ hGLip hSpan_dense
  rw [hasCUAP_iff_euclid] at hGUAP ⊢
  intro Φ hΦ ε hε
  obtain ⟨hSpan, hhSpan_mem, hhSpan_err⟩ := hGUAP Φ hΦ (ε / 2) (half_pos hε)
  obtain ⟨steps, hsteps_mem, rfl⟩ :=
    mem_flowHypothesisSpace_iff_exists_composeList.mp hhSpan_mem
  have happrox : ∀ φ ∈ steps, Continuous φ ∧
      ∀ (K' : Set (Vec d)), IsCompact K' → ∀ δ > 0,
        ∃ ψ ∈ flowHypothesisSpace F, ∀ x ∈ K', ‖φ x - ψ x‖ ≤ δ := by
    intro φ hφ
    obtain ⟨g, hgG, hgLip, τ, hτ, rfl⟩ := hsteps_mem φ hφ
    obtain ⟨L_nn, hL_nn⟩ := isGloballyLipschitz_iff.mp hgLip
    refine ⟨(lipschitzWith_flowMap hgLip hL_nn τ).continuous, fun K' hK' δ hδ ↦ ?_⟩
    obtain ⟨m, f, a, hfF, ha, hg_eq⟩ := exists_nonneg_linComb_of_mem_span hFSymm hgG
    obtain ⟨ψ, hψ_mem, hψ_err⟩ := flow_sum_approx hFLip m f hfF a ha hτ hK' hδ
    subst hg_eq
    refine ⟨ψ, hψ_mem, fun x hx ↦ ?_⟩
    rw [flowMap_congr_proof hgLip _ τ x]
    exact hψ_err x hx
  obtain ⟨h, hhF, hh_err⟩ :=
    approx_composeList_in_flowHypothesisSpace steps happrox hΩ (half_pos hε)
  refine ⟨h, hhF, fun x hx ↦ ?_⟩
  rw [← sub_add_sub_cancel (Φ x) (composeList steps x) (h x)]
  exact (norm_add_le _ _).trans
    ((add_le_add (hhSpan_err x hx) (hh_err x hx)).trans_eq (add_halves ε))

end Papers.arxiv_2312_12903
