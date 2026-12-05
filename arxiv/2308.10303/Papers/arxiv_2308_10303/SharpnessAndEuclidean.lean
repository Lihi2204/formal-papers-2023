module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaushik Mohanta, Jagmohan Tyagi, "Improved
   Hardy inequalities on Riemannian Manifolds", arXiv:2308.10303,
   https://arxiv.org/abs/2308.10303v1, DOI: https://doi.org/10.1080/17476933.2023.2247998.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_10303.HardyInequalities
public import TauCeti.Analysis.Sobolev.W1p.Zero
import PaperLib.Geometry.Riemannian.BallAnnulusBounds
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Sharpness Characterization, Euclidean Bridge, and `TauCeti.W1p0` Closure

This module formalizes:

* **Corollary 3** (`\label{cor1}`, `main.tex:228-231`) and the **Sharpness Remark**
  (`main.tex:233-235`): non-sharpness of `(|p - 1 + β| / p)^p` whenever a positive multiple
  `V = c * (|∇ ρ|^p / |ρ|^p)` (`c > 0`) admits a positive remainder subsolution, and the exact
  iff characterization of sharpness.
* **Euclidean bridge and open-domain Green's formula**: identification of the manifold gradient,
  `p`-gradient field, divergence integration by parts on open subsets `Ω ⊆ ℝ^N`, and Riemannian
  volume on `EuclideanSpace ℝ (Fin N)` with their standard Euclidean counterparts.
* **`TauCeti.W1p0` closure**: density closure of Theorems 1 and 2 from `𝓓(Ω, ℝ)` to
  `TauCeti.W1p0 volume Ω (ENNReal.ofReal p)` whenever `ρ^α` is bounded above on `Ω` (in particular
  for `α = 0`).
-/

public section

noncomputable section

namespace Papers.arxiv_2308_10303

open Bundle FiberBundle Filter MeasureTheory Riemannian.Tensor Set TauCeti TauCeti.Manifold
open scoped ContDiff Distributions ENNReal Manifold Topology

/-- Scoped continuous-Riemannian-bundle instance on Euclidean space `ℝ^N`, obtained from
`IsContMDiffRiemannianBundle.vectorSpace`. -/
scoped instance instIsContinuousRiemannianBundleEuclidean (N : ℕ) :
    IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin N))
      (fun x : EuclideanSpace ℝ (Fin N) ↦ TangentSpace (𝓡 N) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓡 N) (n := ω)

/-! ### Corollary 3 (`\label{cor1}`, `main.tex:228-231`) and Remark (`main.tex:233-235`) -/

section Sharpness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [LindelofSpace M] [MeasurableSpace M] [BorelSpace M]

variable (I) in
/-- A real constant `K` is valid in the weighted Hardy inequality on `(Ω, ρ, p, α)` if
`K ∫_Ω (|u|^p |∇ ρ|^p / |ρ|^p) ρ^α dV_g ≤ ∫_Ω |∇ u|^p ρ^α dV_g` for every `u ∈ C_c^1(Ω)`. -/
def HardyConstantValid (Ω : Set M) (p α : ℝ) (ρ : M → ℝ) (K : ℝ) : Prop :=
  ∀ u : M → ℝ, IsCc1On I Ω u →
    K * ∫ x in Ω, (|u x| ^ p * ‖mgradient I ρ x‖ ^ p / |ρ x| ^ p) * ρ x ^ α
        ∂riemannianVolume I M ≤
      ∫ x in Ω, ‖mgradient I u x‖ ^ p * ρ x ^ α ∂riemannianVolume I M

variable (I) in
theorem hardyConstantValid_def (Ω : Set M) (p α : ℝ) (ρ : M → ℝ) (K : ℝ) :
    HardyConstantValid I Ω p α ρ K =
      (∀ u : M → ℝ, IsCc1On I Ω u →
        K * ∫ x in Ω, (|u x| ^ p * ‖mgradient I ρ x‖ ^ p / |ρ x| ^ p) * ρ x ^ α
            ∂riemannianVolume I M ≤
          ∫ x in Ω, ‖mgradient I u x‖ ^ p * ρ x ^ α ∂riemannianVolume I M) := by
  rfl

variable (I) in
@[simp]
theorem hardyConstantValid_iff (Ω : Set M) (p α : ℝ) (ρ : M → ℝ) (K : ℝ) :
    HardyConstantValid I Ω p α ρ K ↔
      ∀ u : M → ℝ, IsCc1On I Ω u →
        K * ∫ x in Ω, (|u x| ^ p * ‖mgradient I ρ x‖ ^ p / |ρ x| ^ p) * ρ x ^ α
            ∂riemannianVolume I M ≤
          ∫ x in Ω, ‖mgradient I u x‖ ^ p * ρ x ^ α ∂riemannianVolume I M := by
  rfl

variable (I) in
/-- The Hardy constant `hardyBestCoeff p β = (|p - 1 + β| / p)^p` is **sharp** on `(Ω, ρ, p, α)`
if it is valid and no strictly larger constant `K` is valid. -/
def IsSharpHardyConstant (Ω : Set M) (p α β : ℝ) (ρ : M → ℝ) : Prop :=
  HardyConstantValid I Ω p α ρ (hardyBestCoeff p β) ∧
    ∀ K : ℝ, HardyConstantValid I Ω p α ρ K → K ≤ hardyBestCoeff p β

variable (I) in
theorem isSharpHardyConstant_def (Ω : Set M) (p α β : ℝ) (ρ : M → ℝ) :
    IsSharpHardyConstant I Ω p α β ρ =
      (HardyConstantValid I Ω p α ρ (hardyBestCoeff p β) ∧
        ∀ K : ℝ, HardyConstantValid I Ω p α ρ K → K ≤ hardyBestCoeff p β) := by
  rfl

variable (I) in
@[simp]
theorem isSharpHardyConstant_iff (Ω : Set M) (p α β : ℝ) (ρ : M → ℝ) :
    IsSharpHardyConstant I Ω p α β ρ ↔
      HardyConstantValid I Ω p α ρ (hardyBestCoeff p β) ∧
        ∀ K : ℝ, HardyConstantValid I Ω p α ρ K → K ≤ hardyBestCoeff p β := by
  rfl

/-- **Corollary 3 (improved constant)** (`\label{cor1}`, `main.tex:228-231`, repaired `V`):
if `V(x) = c * (|∇ ρ(x)|_g^p / |ρ(x)|^p)` admits a positive `C^1` remainder subsolution `φ`, then
the Hardy constant increases from `hardyBestCoeff p β` to `hardyBestCoeff p β + c`. -/
theorem corollary3_hardy_constant_improved {Ω : Set M} (hΩ : IsOpen Ω) {p α β c : ℝ}
    (hp : 1 < p) {ρ φ : M → ℝ}
    (hρ : ContMDiffOn I 𝓘(ℝ) 1 ρ Ω) (hρ_pos : ∀ x ∈ Ω, 0 < ρ x)
    (hφ : ContMDiffOn I 𝓘(ℝ) 1 φ Ω) (hφ_pos : ∀ x ∈ Ω, 0 < φ x)
    (hsup : WeakSuperharmonicWeight I Ω p α β ρ)
    (hsub : p < 2 → WeakSubquadraticWeight I Ω p α β ρ)
    (hode : WeakRemainderSubsolution I Ω p α β ρ
      (fun x ↦ c * (‖mgradient I ρ x‖ ^ p / |ρ x| ^ p)) φ) :
    HardyConstantValid I Ω p α ρ (hardyBestCoeff p β + c) := by
  intro u hu
  have hthm := theorem2_improved_hardy_cc1 hΩ hp hρ hρ_pos hφ hφ_pos hsup hsub hode hu
  have hrem : ∫ x in Ω, (c * (‖mgradient I ρ x‖ ^ p / |ρ x| ^ p)) * |u x| ^ p * ρ x ^ α
        ∂riemannianVolume I M =
      c * ∫ x in Ω, (|u x| ^ p * ‖mgradient I ρ x‖ ^ p / |ρ x| ^ p) * ρ x ^ α
        ∂riemannianVolume I M := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun hΩ.measurableSet fun x _ ↦ by ring
  rw [hrem, ← add_mul] at hthm
  exact hthm

/-- **Corollary 3** (`\label{cor1}`, `main.tex:228-231`, repaired `V = c |∇ ρ|^p / |ρ|^p`,
`c > 0`): existence of a positive remainder subsolution for `V = c * (|∇ ρ|_g^p / |ρ|^p)` with
`c > 0` implies that `(|p - 1 + β| / p)^p` is **not** sharp. -/
theorem corollary3_not_sharp_of_remainder_subsolution {Ω : Set M} (hΩ : IsOpen Ω) {p α β c : ℝ}
    (hp : 1 < p) (hc : 0 < c) {ρ φ : M → ℝ}
    (hρ : ContMDiffOn I 𝓘(ℝ) 1 ρ Ω) (hρ_pos : ∀ x ∈ Ω, 0 < ρ x)
    (hφ : ContMDiffOn I 𝓘(ℝ) 1 φ Ω) (hφ_pos : ∀ x ∈ Ω, 0 < φ x)
    (hsup : WeakSuperharmonicWeight I Ω p α β ρ)
    (hsub : p < 2 → WeakSubquadraticWeight I Ω p α β ρ)
    (hode : WeakRemainderSubsolution I Ω p α β ρ
      (fun x ↦ c * (‖mgradient I ρ x‖ ^ p / |ρ x| ^ p)) φ) :
    ¬ IsSharpHardyConstant I Ω p α β ρ := by
  intro hsharp
  have hval := corollary3_hardy_constant_improved hΩ hp hρ hρ_pos hφ hφ_pos hsup hsub hode
  have hle := hsharp.2 (hardyBestCoeff p β + c) hval
  linarith

/-- Contrapositive form of **Corollary 3** (`main.tex:228`): if `(|p - 1 + β| / p)^p` is sharp,
then for every `c > 0` there is no positive `C^1` solution `φ` to `\eqref{ode-weak}` with
`V = c * (|∇ ρ|_g^p / |ρ|^p)`. -/
theorem corollary3_no_remainder_subsolution_of_sharp {Ω : Set M} (hΩ : IsOpen Ω) {p α β c : ℝ}
    (hp : 1 < p) (hc : 0 < c) {ρ : M → ℝ}
    (hρ : ContMDiffOn I 𝓘(ℝ) 1 ρ Ω) (hρ_pos : ∀ x ∈ Ω, 0 < ρ x)
    (hsup : WeakSuperharmonicWeight I Ω p α β ρ)
    (hsub : p < 2 → WeakSubquadraticWeight I Ω p α β ρ)
    (hsharp : IsSharpHardyConstant I Ω p α β ρ) :
    ¬ ∃ φ : M → ℝ, ContMDiffOn I 𝓘(ℝ) 1 φ Ω ∧ (∀ x ∈ Ω, 0 < φ x) ∧
      WeakRemainderSubsolution I Ω p α β ρ
        (fun x ↦ c * (‖mgradient I ρ x‖ ^ p / |ρ x| ^ p)) φ := by
  rintro ⟨φ, hφ, hφ_pos, hode⟩
  exact corollary3_not_sharp_of_remainder_subsolution hΩ hp hc hρ hρ_pos hφ hφ_pos
    hsup hsub hode hsharp

/-- **Remark on sharpness** (`main.tex:233-235`, repaired `V = c |∇ ρ|^p / |ρ|^p`):
when `hardyBestCoeff p β` is valid, it is sharp if and only if no strictly positive multiple
`V = c * (|∇ ρ|_g^p / |ρ|^p)` (`c > 0`) can be added to the right-hand side of
`\eqref{eq-hardy}`. -/
theorem remark_sharp_iff_no_positive_multiple {Ω : Set M} {p α β : ℝ} {ρ : M → ℝ}
    (hvalid : HardyConstantValid I Ω p α ρ (hardyBestCoeff p β)) :
    IsSharpHardyConstant I Ω p α β ρ ↔
      ¬ ∃ c : ℝ, 0 < c ∧
        ∀ u : M → ℝ, IsCc1On I Ω u →
          hardyBestCoeff p β *
              ∫ x in Ω, (|u x| ^ p * ‖mgradient I ρ x‖ ^ p / |ρ x| ^ p) * ρ x ^ α
                ∂riemannianVolume I M +
            c * ∫ x in Ω, (|u x| ^ p * ‖mgradient I ρ x‖ ^ p / |ρ x| ^ p) * ρ x ^ α
                ∂riemannianVolume I M ≤
            ∫ x in Ω, ‖mgradient I u x‖ ^ p * ρ x ^ α ∂riemannianVolume I M := by
  constructor
  · rintro hsharp ⟨c, hc, hadd⟩
    have hval : HardyConstantValid I Ω p α ρ (hardyBestCoeff p β + c) := by
      intro u hu; rw [add_mul]; exact hadd u hu
    linarith [hsharp.2 (hardyBestCoeff p β + c) hval]
  · intro hno
    refine ⟨hvalid, fun K hK ↦ ?_⟩
    by_contra hgt
    push Not at hgt
    refine hno ⟨K - hardyBestCoeff p β, sub_pos.mpr hgt, fun u hu ↦ ?_⟩
    rw [← add_mul, add_sub_cancel]
    exact hK u hu

end Sharpness

/-! ### Euclidean Riemannian Bridge, Open-Domain Green's Formula, and `TauCeti.W1p0` Closure -/

section EuclideanBridge

variable {N : ℕ}

/-- On `EuclideanSpace ℝ (Fin N)`, `IsCc1On (𝓡 N) Ω f` is equivalent to Euclidean `ContDiff ℝ 1`,
compact support, and topological support contained in `Ω`. -/
theorem isCc1On_euclidean_iff (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (f : EuclideanSpace ℝ (Fin N) → ℝ) :
    IsCc1On (𝓡 N) Ω f ↔ ContDiff ℝ 1 f ∧ HasCompactSupport f ∧ tsupport f ⊆ Ω := by
  simp only [isCc1On_iff, contMDiff_iff_contDiff]

/-- Every smooth test function `φ : 𝓓(Ω, ℝ)` on an open subset `Ω ⊆ ℝ^N` belongs to
`IsCc1On (𝓡 N) Ω`. -/
theorem isCc1On_of_testFunction {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin N))}
    (φ : 𝓓(Ω, ℝ)) : IsCc1On (𝓡 N) (Ω : Set (EuclideanSpace ℝ (Fin N))) (φ : _ → ℝ) :=
  (isCc1On_euclidean_iff _ _).2
    ⟨(φ.contDiff).of_le (by simp), φ.hasCompactSupport, φ.tsupport_subset⟩

/-- On `EuclideanSpace ℝ (Fin N)`, the manifold gradient agrees with `gradient`. -/
theorem mgradient_euclidean_eq_gradient (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    mgradient (𝓡 N) f x = gradient f x :=
  mgradient_eq_gradient f x

/-- On `EuclideanSpace ℝ (Fin N)`, the Riemannian norm of `mgradient` equals `‖gradient f x‖`. -/
theorem norm_mgradient_euclidean (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    ‖mgradient (𝓡 N) f x‖ = ‖gradient f x‖ := by
  rw [mgradient_euclidean_eq_gradient]
  exact norm_tangentSpace_vectorSpace

/-- On `EuclideanSpace ℝ (Fin N)`, `inner ℝ (mgradient (𝓡 N) f x) (mgradient (𝓡 N) g x)` equals
the Euclidean inner product `inner ℝ (gradient f x) (gradient g x)`. -/
theorem inner_mgradient_euclidean (f g : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    inner ℝ (mgradient (𝓡 N) f x) (mgradient (𝓡 N) g x) =
      inner ℝ (gradient f x) (gradient g x) := by
  rw [mgradient_euclidean_eq_gradient, mgradient_euclidean_eq_gradient]
  exact inner_tangentSpace_vectorSpace _ _

/-- On `EuclideanSpace ℝ (Fin N)`, `pGradientField` agrees with the Euclidean vector field
`‖gradient f x‖ ^ (p - 2) • gradient f x`. -/
theorem pGradientField_euclidean_eq (p : ℝ) (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    pGradientField (𝓡 N) p f x = ‖gradient f x‖ ^ (p - 2) • gradient f x := by
  rw [pGradientField_apply, norm_mgradient_euclidean, mgradient_euclidean_eq_gradient]
  rfl

/-- Green's / divergence integration-by-parts formula on an open domain `Ω ⊆ ℝ^N` for a vector
field `Z` that is `C^1` only on `Ω` (not necessarily smooth outside `Ω`) and `ξ ∈ C_c^1(Ω)`. -/
theorem greens_formula_euclidean_on_open {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω)
    {ξ : EuclideanSpace ℝ (Fin N) → ℝ} (hξ : IsCc1On (𝓡 N) Ω ξ)
    {Z : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} (hZ : ContDiffOn ℝ 1 Z Ω) :
    ∫ x in Ω, inner ℝ (gradient ξ x) (Z x) ∂volume =
      -∫ x in Ω, ξ x * divergence (𝓡 N) (fun y ↦ (Z y : TangentSpace (𝓡 N) y)) x ∂volume := by
  have hξ_cd : ContDiff ℝ 1 ξ := ((isCc1On_euclidean_iff Ω ξ).1 hξ).1
  let Z' : (x : EuclideanSpace ℝ (Fin N)) → TangentSpace (𝓡 N) x := fun x ↦ Z x
  let W : (x : EuclideanSpace ℝ (Fin N)) → TangentSpace (𝓡 N) x := ξ • Z'
  have hW_cd : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin N) ↦ ξ x • Z x) := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ Ω
    · exact hξ_cd.contDiffAt.smul (hZ.contDiffAt (hΩ.mem_nhds hx))
    · have hnot : x ∉ tsupport ξ := fun h ↦ hx (hξ.tsupport_subset h)
      have hev : (fun y ↦ ξ y • Z y) =ᶠ[𝓝 x] 0 := Filter.eventually_of_mem
        ((isClosed_tsupport ξ).isOpen_compl.mem_nhds hnot) fun y hy ↦ by
          simp [image_eq_zero_of_notMem_tsupport hy]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hW_md : ContMDiff (𝓡 N) (𝓡 N).tangent 1 (T% W) := by
    have hpair : ContMDiff (𝓡 N) (𝓡 N).tangent 1 (fun x ↦ (x, ξ x • Z x)) :=
      contMDiff_id.prodMk (contMDiff_iff_contDiff.mpr hW_cd)
    rw [chartedSpaceSelf_prod] at hpair
    exact contMDiff_tangentBundleModelSpaceHomeomorph_symm.comp hpair
  have hW_cs : HasCompactSupport (β := EuclideanSpace ℝ (Fin N)) W := by
    refine hξ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) (closure_minimal
      (fun x hx ↦ ?_) (isClosed_tsupport ξ))
    by_contra hnot
    exact hx (by change ξ x • Z x = 0; rw [image_eq_zero_of_notMem_tsupport hnot, zero_smul])
  have hdiv0 := integral_divergence_eq_zero (I := 𝓡 N) hW_md hW_cs
  rw [riemannianVolume_euclideanSpace] at hdiv0
  have hdiv_pt : ∀ x ∈ Ω, divergence (𝓡 N) W x =
      ξ x * divergence (𝓡 N) Z' x + inner ℝ (gradient ξ x) (Z x) := by
    intro x hx
    have hξd : MDifferentiableAt (𝓡 N) 𝓘(ℝ) ξ x := (hξ.contMDiff x).mdifferentiableAt one_ne_zero
    have hZd : MDifferentiableAt (𝓡 N) (𝓡 N).tangent (T% Z') x := by
      have hpair : ContMDiffAt (𝓡 N) (𝓡 N).tangent 1 (fun y ↦ (y, Z y)) x :=
        contMDiffAt_id.prodMk (contMDiffAt_iff_contDiffAt.mpr (hZ.contDiffAt (hΩ.mem_nhds hx)))
      rw [chartedSpaceSelf_prod] at hpair
      exact (contMDiff_tangentBundleModelSpaceHomeomorph_symm.contMDiffAt.comp x
        hpair).mdifferentiableAt one_ne_zero
    have h1 := divergence_smul_eq_add_inner_mgradient (I := 𝓡 N) ξ Z' x hξd hZd
    rw [show W = ξ • Z' from rfl, h1, inner_tangentSpace_vectorSpace,
      mgradient_euclidean_eq_gradient]
    rfl
  have hdiv_out : ∀ x, x ∉ tsupport ξ → divergence (𝓡 N) W x = 0 := by
    intro x hx
    refine divergence_eq_zero_of_notMem_tsupport (𝓡 N) fun hmem ↦ hx ?_
    have hsub : tsupport (α := EuclideanSpace ℝ (Fin N)) W ⊆ tsupport ξ :=
      closure_minimal (fun y hy ↦ by
        by_contra hny
        exact hy (by change ξ y • Z y = 0; rw [image_eq_zero_of_notMem_tsupport hny, zero_smul]))
        (isClosed_tsupport ξ)
    exact hsub hmem
  have hdiv_cont : ContinuousOn (fun x ↦ divergence (𝓡 N) Z' x) Ω := by
    intro x hx
    let trCLM : (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) →ₗ[ℝ] ℝ :=
      (LinearMap.trace ℝ (EuclideanSpace ℝ (Fin N))).comp (ContinuousLinearMap.coeLM ℝ)
    have hev : (fun y ↦ divergence (𝓡 N) Z' y) =ᶠ[𝓝 x] fun y ↦ trCLM (fderiv ℝ Z y) := by
      filter_upwards [hΩ.mem_nhds hx] with y hy
      exact divergence_eq_trace_fderiv_model_space (F := EuclideanSpace ℝ (Fin N))
        ((hZ.contDiffAt (hΩ.mem_nhds hy)).differentiableAt one_ne_zero)
    refine ContinuousAt.continuousWithinAt ?_
    refine ContinuousAt.congr ?_ hev.symm
    have htr_cont : Continuous trCLM := LinearMap.continuous_of_finiteDimensional trCLM
    have hfderiv_cont : ContinuousAt (fderiv ℝ Z) x :=
      (hZ.contDiffAt (hΩ.mem_nhds hx)).continuousAt_fderiv one_ne_zero
    exact htr_cont.continuousAt.comp hfderiv_cont
  have hint1 : IntegrableOn (fun x ↦ ξ x * divergence (𝓡 N) Z' x) Ω volume := by
    have h := integrableOn_of_isCc1On_of_continuousAt (I := 𝓡 N) hξ
      (fun x hx ↦ hξ_cd.continuous.continuousAt.mul (hdiv_cont.continuousAt (hΩ.mem_nhds hx)))
      (fun x hx ↦ by simp [image_eq_zero_of_notMem_tsupport hx])
    rwa [riemannianVolume_euclideanSpace] at h
  have hint2 : IntegrableOn (fun x ↦ inner ℝ (gradient ξ x) (Z x)) Ω volume := by
    have h := integrableOn_of_isCc1On_of_continuousAt (I := 𝓡 N) hξ
      (fun x hx ↦ (hξ_cd.continuous_gradient one_ne_zero).continuousAt.inner
        ((hZ.contDiffAt (hΩ.mem_nhds hx)).continuousAt))
      (fun x hx ↦ by
        have hev : ξ =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := Filter.eventually_of_mem
          ((isClosed_tsupport ξ).isOpen_compl.mem_nhds hx) fun y hy ↦
          image_eq_zero_of_notMem_tsupport hy
        have h0g : gradient ξ x = 0 := by rw [gradient, hev.fderiv_eq, fderiv_const_apply]; simp
        simp [h0g])
    rwa [riemannianVolume_euclideanSpace] at h
  have hset : ∫ x in Ω, divergence (𝓡 N) W x ∂volume = 0 := by
    have h := setIntegral_eq_integral_of_isCc1On (I := 𝓡 N) hξ hdiv_out
    rw [riemannianVolume_euclideanSpace] at h
    rw [h, hdiv0]
  rw [setIntegral_congr_fun hΩ.measurableSet hdiv_pt, integral_add hint1 hint2] at hset
  linarith

/-- For any `u ∈ W^{1,p}_0(Ω)` on an open subset `Ω ⊆ ℝ^N` (`1 < p`), there exists a sequence of
test functions `φ_n ∈ 𝓓(Ω, ℝ)` such that `φ_n → W1p.value u` a.e. on `Ω` and
`∇ φ_n → W1p.gradient u` in `L^p(Ω)`. -/
private theorem exists_testFunction_seq_w1p0
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin N))} {p : ℝ} (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)]
    (u : W1p0 (volume : Measure (EuclideanSpace ℝ (Fin N))) Ω (ENNReal.ofReal p)) :
    ∃ φ : ℕ → 𝓓(Ω, ℝ),
      (∀ᵐ x ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))),
        Tendsto (fun n ↦ (φ n : EuclideanSpace ℝ (Fin N) → ℝ) x) atTop
          (𝓝 (W1p.value (u : W1p volume Ω (ENNReal.ofReal p)) x))) ∧
      Tendsto (fun n ↦ eLpNorm
          (fun x ↦ gradient (φ n : EuclideanSpace ℝ (Fin N) → ℝ) x -
            W1p.gradient (u : W1p volume Ω (ENNReal.ofReal p)) x)
          (ENNReal.ofReal p) (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))
        atTop (𝓝 0) := by
  set q : ℝ≥0∞ := ENNReal.ofReal p
  set μ := (volume : Measure (EuclideanSpace ℝ (Fin N))).restrict (Ω : Set _)
  have hp0 : 0 < p := by linarith
  have hq0 : q ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hqtop : q ≠ ⊤ := ENNReal.ofReal_ne_top
  have hmem : (u : W1p volume Ω q) ∈ closure (Set.range (W1p.ofTestFunctionₗ volume Ω q)) := by
    rw [← coe_w1p0Submodule]; exact u.2
  rw [Metric.mem_closure_iff] at hmem
  have hseq : ∀ n : ℕ, ∃ ψ : 𝓓(Ω, ℝ),
      dist (u : W1p volume Ω q) (W1p.ofTestFunctionₗ volume Ω q ψ) < (1 : ℝ) / (n + 1) := by
    intro n
    rcases hmem (1 / (n + 1)) (by positivity) with ⟨y, ⟨ψ, rfl⟩, hdist⟩
    exact ⟨ψ, hdist⟩
  choose ψ hψ using hseq
  have htend : Tendsto (fun n ↦ W1p.ofTestFunctionₗ volume Ω q (ψ n)) atTop
      (𝓝 (u : W1p volume Ω q)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    rcases exists_nat_one_div_lt hε with ⟨K, hK⟩
    refine ⟨K, fun n hn ↦ ?_⟩
    rw [dist_comm]
    refine (hψ n).trans (lt_of_le_of_lt ?_ hK)
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
  have hval_tend : Tendsto (fun n ↦ W1p.value (W1p.ofTestFunctionₗ volume Ω q (ψ n))) atTop
      (𝓝 (W1p.value (u : W1p volume Ω q))) := by
    simpa only [Function.comp_def, W1p.valueL_apply] using
      (W1p.valueL (mu := volume) (Omega := Ω) (p := q)).continuous.continuousAt.tendsto.comp htend
  have hgrad_tend : Tendsto (fun n ↦ W1p.gradient (W1p.ofTestFunctionₗ volume Ω q (ψ n))) atTop
      (𝓝 (W1p.gradient (u : W1p volume Ω q))) := by
    simpa only [Function.comp_def, W1p.gradientL_apply] using
      (W1p.gradientL (mu := volume) (Omega := Ω) (p := q)).continuous.continuousAt.tendsto.comp
        htend
  have hval_eLp : Tendsto
      (fun n ↦ eLpNorm (fun x ↦ (ψ n : _ → ℝ) x - W1p.value (u : W1p volume Ω q) x) q μ)
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun n ↦ eLpNorm
        (fun x ↦ W1p.value (W1p.ofTestFunctionₗ volume Ω q (ψ n)) x -
          W1p.value (u : W1p volume Ω q) x) q μ) atTop (𝓝 0) := by
      have hdist : Tendsto (fun n ↦
          dist (W1p.value (W1p.ofTestFunctionₗ volume Ω q (ψ n)))
            (W1p.value (u : W1p volume Ω q))) atTop (𝓝 0) :=
        tendsto_iff_dist_tendsto_zero.mp hval_tend
      have hconv : Tendsto (fun n ↦ ENNReal.ofReal
          (dist (W1p.value (W1p.ofTestFunctionₗ volume Ω q (ψ n)))
            (W1p.value (u : W1p volume Ω q)))) atTop (𝓝 0) := by
        simpa only [Function.comp_def, ENNReal.ofReal_zero] using
          (ENNReal.continuous_ofReal.tendsto 0).comp hdist
      refine hconv.congr fun n ↦ ?_
      rw [← Lp.edist_dist, Lp.edist_def]
      rfl
    refine h1.congr fun n ↦ eLpNorm_congr_ae ?_
    filter_upwards [W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := Ω) (p := q) (ψ n)]
      with x hx
    rw [hx]
  have htim : TendstoInMeasure μ (fun n ↦ (ψ n : _ → ℝ)) atTop
      (W1p.value (u : W1p volume Ω q)) :=
    tendstoInMeasure_of_tendsto_eLpNorm_of_ne_top hq0 hqtop hval_eLp
  rcases htim.exists_seq_tendsto_ae with ⟨ns, hns_mono, hns_ae⟩
  refine ⟨fun k ↦ ψ (ns k), hns_ae, ?_⟩
  have hgrad_sub : Tendsto (fun k ↦
      dist (W1p.gradient (W1p.ofTestFunctionₗ volume Ω q (ψ (ns k))))
        (W1p.gradient (u : W1p volume Ω q))) atTop (𝓝 0) :=
    (tendsto_iff_dist_tendsto_zero.mp hgrad_tend).comp hns_mono.tendsto_atTop
  have hgrad_ofReal : Tendsto (fun k ↦ ENNReal.ofReal
      (dist (W1p.gradient (W1p.ofTestFunctionₗ volume Ω q (ψ (ns k))))
        (W1p.gradient (u : W1p volume Ω q)))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp hgrad_sub
  refine hgrad_ofReal.congr fun k ↦ ?_
  rw [← Lp.edist_dist, Lp.edist_def]
  refine eLpNorm_congr_ae ?_
  have hgk := gradientTestFunctionLp_apply_ae (mu := volume) (Omega := Ω) q (ψ (ns k))
  rw [← W1p.gradient_ofTestFunctionₗ (mu := volume) (Omega := Ω) (p := q)] at hgk
  filter_upwards [hgk] with x hx
  simp only [Pi.sub_apply]
  rw [hx]

/-- Weighted `L^p` gradient convergence from unweighted `L^p` convergence when `ρ^α ≤ M` on `Ω`. -/
private theorem tendsto_weighted_grad_lintegral_of_eLpNorm_sub
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω) {p α M : ℝ} (hp : 1 < p) (hM : 0 ≤ M)
    {ρ : EuclideanSpace ℝ (Fin N) → ℝ} (hρ_meas : Measurable ρ)
    (hρ_pos : ∀ x ∈ Ω, 0 < ρ x) (hρ_bdd : ∀ x ∈ Ω, ρ x ^ α ≤ M)
    {g_n : ℕ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hg_n : ∀ n, AEStronglyMeasurable (g_n n) (volume.restrict Ω))
    (hg : AEStronglyMeasurable g (volume.restrict Ω))
    (hfin : eLpNorm g (ENNReal.ofReal p) (volume.restrict Ω) ≠ ⊤)
    (htend : Tendsto (fun n ↦ eLpNorm (fun x ↦ g_n n x - g x) (ENNReal.ofReal p)
      (volume.restrict Ω)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫⁻ x in Ω, ENNReal.ofReal (‖g_n n x‖ ^ p * ρ x ^ α) ∂volume) atTop
      (𝓝 (∫⁻ x in Ω, ENNReal.ofReal (‖g x‖ ^ p * ρ x ^ α) ∂volume)) := by
  set μ := (volume : Measure (EuclideanSpace ℝ (Fin N))).restrict Ω
  set q : ℝ≥0∞ := ENNReal.ofReal p
  have hp0 : 0 < p := by linarith
  have hq0 : q ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hqtop : q ≠ ⊤ := ENNReal.ofReal_ne_top
  have hq1 : 1 ≤ q := by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp.le
  have hqtoReal : q.toReal = p := ENNReal.toReal_ofReal hp0.le
  let w : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ ρ x ^ (α / p)
  have hw_meas : Measurable w := hρ_meas.pow_const (α / p)
  have hw_nonneg : ∀ x ∈ Ω, 0 ≤ w x := fun x hx ↦ Real.rpow_nonneg (hρ_pos x hx).le _
  have hw_bdd : ∀ x ∈ Ω, w x ≤ M ^ (1 / p) := fun x hx ↦ by
    have h1 : w x = (ρ x ^ α) ^ (1 / p) := by
      simp only [w, ← Real.rpow_mul (hρ_pos x hx).le, mul_one_div]
    rw [h1]
    exact Real.rpow_le_rpow (Real.rpow_nonneg (hρ_pos x hx).le _) (hρ_bdd x hx) (by positivity)
  have heq_lint : ∀ h : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N),
      AEStronglyMeasurable h μ →
      eLpNorm (fun x ↦ w x • h x) q μ ^ p =
        ∫⁻ x in Ω, ENNReal.ofReal (‖h x‖ ^ p * ρ x ^ α) ∂volume := by
    intro h hh
    have hwh : AEStronglyMeasurable (fun x ↦ w x • h x) μ := hw_meas.aestronglyMeasurable.smul hh
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hqtop hwh,
      hqtoReal, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
    refine setLIntegral_congr_fun hΩ.measurableSet fun x hx ↦ ?_
    have hρx := hρ_pos x hx
    rw [eNorm_smul, Real.eNorm_eq_ofReal (hw_nonneg x hx),
      ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
      ENNReal.ofReal_rpow_of_nonneg (hw_nonneg x hx) hp0.le,
      show w x ^ p = ρ x ^ α by
        simp only [w, ← Real.rpow_mul hρx.le, div_mul_cancel₀ _ hp0.ne'],
      ← ofReal_norm,
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hρx.le _), mul_comm]
  have hsub_zero : Tendsto (fun n ↦ eLpNorm (fun x ↦ w x • g_n n x - w x • g x) q μ)
      atTop (𝓝 0) := by
    have hbound : ∀ n, eLpNorm (fun x ↦ w x • g_n n x - w x • g x) q μ ≤
        ENNReal.ofReal (M ^ (1 / p)) * eLpNorm (fun x ↦ g_n n x - g x) q μ := by
      intro n
      have hsmul : eLpNorm (M ^ (1 / p) • fun x ↦ g_n n x - g x) q μ =
          ENNReal.ofReal (M ^ (1 / p)) * eLpNorm (fun x ↦ g_n n x - g x) q μ := by
        rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal (Real.rpow_nonneg hM _)]
      rw [← hsmul]
      refine eLpNorm_mono_ae
        ((hw_meas.aestronglyMeasurable.smul (hg_n n)).sub (hw_meas.aestronglyMeasurable.smul hg))
        ?_
      filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
      simp only [Pi.smul_apply]
      rw [← smul_sub, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (hw_nonneg x hx), abs_of_nonneg (Real.rpow_nonneg hM _)]
      exact mul_le_mul_of_nonneg_right (hw_bdd x hx) (norm_nonneg _)
    have htop0 : Tendsto (fun n ↦
        ENNReal.ofReal (M ^ (1 / p)) * eLpNorm (fun x ↦ g_n n x - g x) q μ) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        ENNReal.Tendsto.const_mul htend (Or.inr ENNReal.ofReal_ne_top)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htop0
      (fun _ ↦ zero_le) hbound
  have hwg_fin : eLpNorm (fun x ↦ w x • g x) q μ ≠ ⊤ := by
    refine ne_top_of_le_ne_top
      (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := M ^ (1 / p))) hfin) ?_
    have hsmul : eLpNorm (M ^ (1 / p) • g) q μ =
        ENNReal.ofReal (M ^ (1 / p)) * eLpNorm g q μ := by
      rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal (Real.rpow_nonneg hM _)]
    rw [← hsmul]
    refine eLpNorm_mono_ae (hw_meas.aestronglyMeasurable.smul hg) ?_
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
    simp only [Pi.smul_apply]
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (hw_nonneg x hx), abs_of_nonneg (Real.rpow_nonneg hM _)]
    exact mul_le_mul_of_nonneg_right (hw_bdd x hx) (norm_nonneg _)
  have hnorm_tend : Tendsto (fun n ↦ eLpNorm (fun x ↦ w x • g_n n x) q μ) atTop
      (𝓝 (eLpNorm (fun x ↦ w x • g x) q μ)) := by
    have hle1 : ∀ n, eLpNorm (fun x ↦ w x • g_n n x) q μ ≤
        eLpNorm (fun x ↦ w x • g x) q μ + eLpNorm (fun x ↦ w x • g_n n x - w x • g x) q μ := by
      intro n
      have heq : (fun x ↦ w x • g_n n x) =
          (fun x ↦ w x • g x) + (fun x ↦ w x • g_n n x - w x • g x) := by
        ext x; simp
      rw [heq]
      exact eLpNorm_add_le hq1
    have hle2 : ∀ n, eLpNorm (fun x ↦ w x • g x) q μ ≤
        eLpNorm (fun x ↦ w x • g_n n x) q μ +
          eLpNorm (fun x ↦ w x • g_n n x - w x • g x) q μ := by
      intro n
      have heq : (fun x ↦ w x • g x) =
          (fun x ↦ w x • g_n n x) + -(fun x ↦ w x • g_n n x - w x • g x) := by
        ext x; simp
      rw [heq]
      refine (eLpNorm_add_le hq1).trans ?_
      rw [eLpNorm_neg]
    have hupper : Tendsto (fun n ↦ eLpNorm (fun x ↦ w x • g x) q μ +
        eLpNorm (fun x ↦ w x • g_n n x - w x • g x) q μ) atTop
        (𝓝 (eLpNorm (fun x ↦ w x • g x) q μ)) := by
      simpa only [add_zero] using tendsto_const_nhds.add hsub_zero
    have hlower : Tendsto (fun n ↦ eLpNorm (fun x ↦ w x • g x) q μ -
        eLpNorm (fun x ↦ w x • g_n n x - w x • g x) q μ) atTop
        (𝓝 (eLpNorm (fun x ↦ w x • g x) q μ)) := by
      simpa only [tsub_zero] using
        ENNReal.Tendsto.sub tendsto_const_nhds hsub_zero (Or.inl hwg_fin)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlower hupper
      (fun n ↦ tsub_le_iff_right.mpr (hle2 n)) hle1
  have hpow : Tendsto (fun n ↦ eLpNorm (fun x ↦ w x • g_n n x) q μ ^ p) atTop
      (𝓝 (eLpNorm (fun x ↦ w x • g x) q μ ^ p)) :=
    (ENNReal.continuous_rpow_const.tendsto _).comp hnorm_tend
  rw [heq_lint g hg] at hpow
  exact hpow.congr fun n ↦ heq_lint (g_n n) (hg_n n)

/-- **Theorem 1 on `TauCeti.W1p0`** (`\label{hardy1}`, `main.tex:162-174`): density closure on
Euclidean space `ℝ^N` for all `u ∈ W^{1,p}_0(Ω)` when `ρ^α` is bounded above on `Ω` (in particular
for `α = 0`). -/
theorem theorem1_hardy_w1p0_of_bdd_weight
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin N))} {p α β M : ℝ}
    (hp : 1 < p) (hM : 0 ≤ M) [Fact (1 ≤ ENNReal.ofReal p)]
    {ρ : EuclideanSpace ℝ (Fin N) → ℝ} (hρ : ContDiffOn ℝ 1 ρ (Ω : Set _))
    (hρ_meas : Measurable ρ) (hρ_pos : ∀ x ∈ (Ω : Set _), 0 < ρ x)
    (hρ_bdd : ∀ x ∈ (Ω : Set _), ρ x ^ α ≤ M)
    (hsup : WeakSuperharmonicWeight (𝓡 N) (Ω : Set _) p α β ρ)
    (u : W1p0 (volume : Measure (EuclideanSpace ℝ (Fin N))) Ω (ENNReal.ofReal p)) :
    ENNReal.ofReal (hardyBestCoeff p β) *
      ∫⁻ x in (Ω : Set _),
        ENNReal.ofReal ((|W1p.value (u : W1p volume Ω (ENNReal.ofReal p)) x| ^ p *
          ‖gradient ρ x‖ ^ p / ρ x ^ p) * ρ x ^ α) ∂volume ≤
      ∫⁻ x in (Ω : Set _),
        ENNReal.ofReal (‖W1p.gradient (u : W1p volume Ω (ENNReal.ofReal p)) x‖ ^ p *
          ρ x ^ α) ∂volume := by
  rcases exists_testFunction_seq_w1p0 hp u with ⟨φ, hφ_ae, hφ_grad⟩
  have hρm : ContMDiffOn (𝓡 N) 𝓘(ℝ) 1 ρ (Ω : Set _) := contMDiffOn_iff_contDiffOn.mpr hρ
  have hgtend := tendsto_weighted_grad_lintegral_of_eLpNorm_sub Ω.isOpen hp hM hρ_meas hρ_pos
    hρ_bdd (fun n ↦ (((φ n).contDiff : ContDiff ℝ (⊤ : ℕ∞) _).continuous_gradient
      (by simp)).aestronglyMeasurable)
    (Lp.aestronglyMeasurable _) (Lp.eLpNorm_ne_top _) hφ_grad
  have happrox := theorem1_hardy_inequality_lintegral_of_approx (I := 𝓡 N) Ω.isOpen hp hρm hρ_pos
    hsup (fun n ↦ (φ n : _ → ℝ)) (fun n ↦ isCc1On_of_testFunction (φ n))
    (by rwa [riemannianVolume_euclideanSpace])
    (by
      rw [riemannianVolume_euclideanSpace]
      refine hgtend.congr fun n ↦
        setLIntegral_congr_fun Ω.isOpen.measurableSet fun x _ ↦ ?_
      rw [norm_mgradient_euclidean])
  rw [riemannianVolume_euclideanSpace] at happrox
  refine le_trans (mul_le_mul_of_nonneg_left (le_of_eq ?_) zero_le) happrox
  exact setLIntegral_congr_fun Ω.isOpen.measurableSet fun x _ ↦ by rw [norm_mgradient_euclidean]

/-- **Theorem 2 on `TauCeti.W1p0`** (`\label{main}`, `main.tex:175-198`): density closure on
Euclidean space `ℝ^N` for all `u ∈ W^{1,p}_0(Ω)` when `ρ^α` is bounded above on `Ω` (in particular
for `α = 0`). -/
theorem theorem2_improved_hardy_w1p0_of_bdd_weight
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin N))} {p α β M : ℝ}
    (hp : 1 < p) (hM : 0 ≤ M) [Fact (1 ≤ ENNReal.ofReal p)]
    {ρ V φ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hρ : ContDiffOn ℝ 1 ρ (Ω : Set _)) (hρ_meas : Measurable ρ)
    (hρ_pos : ∀ x ∈ (Ω : Set _), 0 < ρ x) (hρ_bdd : ∀ x ∈ (Ω : Set _), ρ x ^ α ≤ M)
    (hφ : ContDiffOn ℝ 1 φ (Ω : Set _)) (hφ_pos : ∀ x ∈ (Ω : Set _), 0 < φ x)
    (hV_nonneg : ∀ x ∈ (Ω : Set _), 0 ≤ V x) (hV_cont : ∀ x ∈ (Ω : Set _), ContinuousAt V x)
    (hsup : WeakSuperharmonicWeight (𝓡 N) (Ω : Set _) p α β ρ)
    (hsub : p < 2 → WeakSubquadraticWeight (𝓡 N) (Ω : Set _) p α β ρ)
    (hode : WeakRemainderSubsolution (𝓡 N) (Ω : Set _) p α β ρ V φ)
    (u : W1p0 (volume : Measure (EuclideanSpace ℝ (Fin N))) Ω (ENNReal.ofReal p)) :
    ENNReal.ofReal (hardyBestCoeff p β) *
        ∫⁻ x in (Ω : Set _),
          ENNReal.ofReal ((|W1p.value (u : W1p volume Ω (ENNReal.ofReal p)) x| ^ p *
            ‖gradient ρ x‖ ^ p / |ρ x| ^ p) * ρ x ^ α) ∂volume +
      ∫⁻ x in (Ω : Set _),
        ENNReal.ofReal (V x * |W1p.value (u : W1p volume Ω (ENNReal.ofReal p)) x| ^ p *
          ρ x ^ α) ∂volume ≤
      ∫⁻ x in (Ω : Set _),
        ENNReal.ofReal (‖W1p.gradient (u : W1p volume Ω (ENNReal.ofReal p)) x‖ ^ p *
          ρ x ^ α) ∂volume := by
  rcases exists_testFunction_seq_w1p0 hp u with ⟨ψ, hψ_ae, hψ_grad⟩
  have hρm : ContMDiffOn (𝓡 N) 𝓘(ℝ) 1 ρ (Ω : Set _) := contMDiffOn_iff_contDiffOn.mpr hρ
  have hφm : ContMDiffOn (𝓡 N) 𝓘(ℝ) 1 φ (Ω : Set _) := contMDiffOn_iff_contDiffOn.mpr hφ
  have hgtend := tendsto_weighted_grad_lintegral_of_eLpNorm_sub Ω.isOpen hp hM hρ_meas hρ_pos
    hρ_bdd (fun n ↦ (((ψ n).contDiff : ContDiff ℝ (⊤ : ℕ∞) _).continuous_gradient
      (by simp)).aestronglyMeasurable)
    (Lp.aestronglyMeasurable _) (Lp.eLpNorm_ne_top _) hψ_grad
  have happrox := theorem2_improved_hardy_lintegral_of_approx (I := 𝓡 N) Ω.isOpen hp hρm hρ_pos
    hφm hφ_pos hV_nonneg hV_cont hsup hsub hode (fun n ↦ (ψ n : _ → ℝ))
    (fun n ↦ isCc1On_of_testFunction (ψ n))
    (by rwa [riemannianVolume_euclideanSpace])
    (by
      rw [riemannianVolume_euclideanSpace]
      refine hgtend.congr fun n ↦
        setLIntegral_congr_fun Ω.isOpen.measurableSet fun x _ ↦ ?_
      rw [norm_mgradient_euclidean])
  rw [riemannianVolume_euclideanSpace] at happrox
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left (le_of_eq ?_) zero_le) le_rfl) happrox
  exact setLIntegral_congr_fun Ω.isOpen.measurableSet fun x _ ↦ by rw [norm_mgradient_euclidean]

end EuclideanBridge

end Papers.arxiv_2308_10303
