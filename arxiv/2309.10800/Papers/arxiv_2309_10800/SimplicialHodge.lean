module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nhat A. Nghiem, Xianfeng David Gu,
   Tzu-Chieh Wei, "Quantum Algorithm for Estimating Betti Numbers Using Cohomology Approach",
   arXiv:2309.10800, https://arxiv.org/abs/2309.10800. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.AlgebraicTopology.SimplicialComplex.ChainComplex
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.OrderedChainComplex
public import TauCeti.AlgebraicTopology.Singular.BettiNumber
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Discrete Hodge Theory, Simplicial Cohomology, and Algorithm 1

This module formalizes the discrete cohomological framework underlying
arXiv:2309.10800 ("Quantum Algorithm for Estimating Betti Numbers Using Cohomology Approach"):

- **Abstract finite-dimensional discrete Hodge theory** (discrete counterpart of
  `theorem: hodgedecompo`, `main.tex:1153-1166`, and `theorem: dualharmonicderham`,
  `main.tex:1171-1177`): for any finite-dimensional real inner-product spaces `V₀, V₁, V₂` with
  linear maps `dPrev : V₀ →ₗ[ℝ] V₁` and `dCurr : V₁ →ₗ[ℝ] V₂` satisfying `dCurr ∘ₗ dPrev = 0`,
  the Hodge Laplacian `Δ = dPrev ∘ dPrev* + dCurr* ∘ dCurr` yields the pairwise-orthogonal
  decomposition `V₁ = im(dPrev) ⊕ im(dCurr*) ⊕ ker(Δ)`, the harmonic characterization
  `ker(Δ) = ker(dCurr) ∩ ker(dPrev*)`, and the canonical linear isomorphism
  `ker(Δ) ≃ₗ[ℝ] ker(dCurr) ⧸ im(dPrev)`.
- **Exact pseudoinverse harmonic projection & Algorithm 1 soundness** (`alg: bettinumber`,
  `main.tex:274-287`, Eqns. `602`, `619`, `646`, `661`, `672`): we prove that the Hodge
  projection `P_H = id - P_{coexact} - P_{exact}` factors through the Moore–Penrose
  pseudoinverses of `dCurr ∘ dCurr*` and `dPrev* ∘ dPrev` (the well-posed analogue of
  `P A⁻¹ C` and `Q K⁻¹ D` even when `dCurr ∘ dCurr*` and `dPrev* ∘ dPrev` are singular), and
  that `rank(P_H ∘ W) = dim(ker Δ)` for every invertible linear map `W`.
- **Simplicial chains, cochains, combinatorial Laplacian, Dirac operator, and Betti numbers**
  (`def: chaingroup`, `main.tex:1027-1036`; `theorem: dualsimderham`, `main.tex:1179-1185`;
  Dirac operator `main.tex:479-485`): on any finite `AbstractSimplicialComplex` with linearly
  ordered vertices, we define real cochains `Ω^r(K)`, exterior derivative `d^r`, and prove
  `dim H^r_Δ(K) = TauCeti.bettiNumber ℝ (TauCeti.Realization K) r` unconditionally for all `r`.
- **Refutation of Algorithm 2 Step 7** (`alg: quantumbettinumber`, `main.tex:697`): restricting
  `ℍ = P_H W` to its top-left `Γ × Γ` submatrix `ℍ_Γ` does not in general preserve rank `β_r`,
  even when `Γ ≥ β_r > 0` and `W = I`.
-/

public section

namespace Papers.arxiv_2309_10800

noncomputable section

section AbstractDiscreteHodge

variable {V₀ V₁ V₂ : Type*}
  [NormedAddCommGroup V₀] [InnerProductSpace ℝ V₀] [FiniteDimensional ℝ V₀]
  [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] [FiniteDimensional ℝ V₁]
  [NormedAddCommGroup V₂] [InnerProductSpace ℝ V₂] [FiniteDimensional ℝ V₂]

/-- The discrete Hodge Laplacian `Δ = dPrev ∘ dPrev* + dCurr* ∘ dCurr` on a finite-dimensional
real cochain degree `V₁`. -/
def discreteHodgeLaplacian (dPrev : V₀ →ₗ[ℝ] V₁) (dCurr : V₁ →ₗ[ℝ] V₂) : V₁ →ₗ[ℝ] V₁ :=
  dPrev ∘ₗ LinearMap.adjoint dPrev + LinearMap.adjoint dCurr ∘ₗ dCurr

/-- The discrete harmonic subspace `H_Δ = ker(Δ)` (`main.tex:1156`). -/
def discreteHarmonicSubspace (dPrev : V₀ →ₗ[ℝ] V₁) (dCurr : V₁ →ₗ[ℝ] V₂) : Submodule ℝ V₁ :=
  LinearMap.ker (discreteHodgeLaplacian dPrev dCurr)

/-- If `dCurr ∘ₗ dPrev = 0`, then the adjoint codifferentials satisfy `δ² = 0` (`main.tex:1207`). -/
private lemma codiff_comp_codiff {dPrev : V₀ →ₗ[ℝ] V₁} {dCurr : V₁ →ₗ[ℝ] V₂}
    (hd : dCurr ∘ₗ dPrev = 0) :
    LinearMap.adjoint dPrev ∘ₗ LinearMap.adjoint dCurr = 0 := by
  rw [← LinearMap.adjoint_comp, hd, map_zero]

/-- The discrete Hodge Laplacian is self-adjoint (symmetric). -/
theorem discreteHodgeLaplacian_isSymmetric (dPrev : V₀ →ₗ[ℝ] V₁) (dCurr : V₁ →ₗ[ℝ] V₂) :
    (discreteHodgeLaplacian dPrev dCurr).IsSymmetric := by
  intro x y
  simp only [discreteHodgeLaplacian, LinearMap.add_apply, LinearMap.comp_apply,
    inner_add_left, inner_add_right]
  rw [← LinearMap.adjoint_inner_right dPrev, LinearMap.adjoint_inner_left dPrev]
  rw [LinearMap.adjoint_inner_left dCurr, ← LinearMap.adjoint_inner_right dCurr]

/-- Quadratic form of the discrete Hodge Laplacian:
`⟪Δ ω, ω⟫ = ‖dPrev* ω‖² + ‖dCurr ω‖²`. -/
theorem inner_discreteHodgeLaplacian_self (dPrev : V₀ →ₗ[ℝ] V₁) (dCurr : V₁ →ₗ[ℝ] V₂)
    (ω : V₁) :
    inner ℝ (discreteHodgeLaplacian dPrev dCurr ω) ω =
      ‖LinearMap.adjoint dPrev ω‖ ^ 2 + ‖dCurr ω‖ ^ 2 := by
  simp only [discreteHodgeLaplacian, LinearMap.add_apply, LinearMap.comp_apply,
    inner_add_left]
  rw [← LinearMap.adjoint_inner_right dPrev, LinearMap.adjoint_inner_left dCurr]
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

/-- A discrete form is harmonic iff it is both closed (`dCurr ω = 0`) and coclosed
(`dPrev* ω = 0`) (`main.tex:1166`). -/
theorem mem_discreteHarmonicSubspace_iff (dPrev : V₀ →ₗ[ℝ] V₁) (dCurr : V₁ →ₗ[ℝ] V₂)
    (ω : V₁) :
    ω ∈ discreteHarmonicSubspace dPrev dCurr ↔
      dCurr ω = 0 ∧ LinearMap.adjoint dPrev ω = 0 := by
  constructor
  · intro hω
    have hinner : inner ℝ (discreteHodgeLaplacian dPrev dCurr ω) ω = 0 := by
      rw [LinearMap.mem_ker.mp hω, inner_zero_left]
    rw [inner_discreteHodgeLaplacian_self] at hinner
    have h1 : ‖LinearMap.adjoint dPrev ω‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖dCurr ω‖]
    have h2 : ‖dCurr ω‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖LinearMap.adjoint dPrev ω‖]
    exact ⟨norm_eq_zero.mp (sq_eq_zero_iff.mp h2), norm_eq_zero.mp (sq_eq_zero_iff.mp h1)⟩
  · rintro ⟨h1, h2⟩
    simp only [discreteHarmonicSubspace, LinearMap.mem_ker, discreteHodgeLaplacian,
      LinearMap.add_apply, LinearMap.comp_apply, h1, h2, map_zero, add_zero]

omit [FiniteDimensional ℝ V₀] in
/-- Exact and coexact subspaces are orthogonal whenever `dCurr ∘ₗ dPrev = 0`. -/
theorem exact_orthogonal_coexact {dPrev : V₀ →ₗ[ℝ] V₁} {dCurr : V₁ →ₗ[ℝ] V₂}
    (hd : dCurr ∘ₗ dPrev = 0) (η : V₀) (Ω : V₂) :
    inner ℝ (dPrev η) (LinearMap.adjoint dCurr Ω) = 0 := by
  rw [LinearMap.adjoint_inner_right]
  have h0 : dCurr (dPrev η) = 0 := by
    have := LinearMap.congr_fun hd η
    simpa only [LinearMap.comp_apply, LinearMap.zero_apply] using this
  rw [h0, inner_zero_left]

/-- Exact forms are orthogonal to harmonic forms. -/
theorem exact_orthogonal_harmonic (dPrev : V₀ →ₗ[ℝ] V₁) (dCurr : V₁ →ₗ[ℝ] V₂)
    (η : V₀) {h : V₁} (hh : h ∈ discreteHarmonicSubspace dPrev dCurr) :
    inner ℝ (dPrev η) h = 0 := by
  rw [← LinearMap.adjoint_inner_right, (mem_discreteHarmonicSubspace_iff dPrev dCurr h).mp hh |>.2,
    inner_zero_right]

/-- Coexact forms are orthogonal to harmonic forms. -/
theorem coexact_orthogonal_harmonic (dPrev : V₀ →ₗ[ℝ] V₁) (dCurr : V₁ →ₗ[ℝ] V₂)
    (Ω : V₂) {h : V₁} (hh : h ∈ discreteHarmonicSubspace dPrev dCurr) :
    inner ℝ (LinearMap.adjoint dCurr Ω) h = 0 := by
  rw [LinearMap.adjoint_inner_left, (mem_discreteHarmonicSubspace_iff dPrev dCurr h).mp hh |>.1,
    inner_zero_right]

/-- The orthogonal complement of the image of `A` is the kernel of `A*`. -/
theorem range_orthogonal_eq_ker_adjoint (A : V₀ →ₗ[ℝ] V₁) :
    (LinearMap.range A)ᗮ = LinearMap.ker (LinearMap.adjoint A) := by
  ext x
  simp only [Submodule.mem_orthogonal, LinearMap.mem_range, LinearMap.mem_ker]
  constructor
  · intro hx
    apply ext_inner_right ℝ
    intro y
    rw [LinearMap.adjoint_inner_left, inner_zero_left, real_inner_comm]
    exact hx (A y) ⟨y, rfl⟩
  · rintro hx _ ⟨y, rfl⟩
    rw [← LinearMap.adjoint_inner_right, hx, inner_zero_right]

/-- The orthogonal complement of `im(dPrev) ⊔ im(dCurr*)` is precisely the harmonic subspace. -/
theorem exact_sup_coexact_orthogonal_eq_harmonic (dPrev : V₀ →ₗ[ℝ] V₁) (dCurr : V₁ →ₗ[ℝ] V₂) :
    (LinearMap.range dPrev ⊔ LinearMap.range (LinearMap.adjoint dCurr))ᗮ =
      discreteHarmonicSubspace dPrev dCurr := by
  have horth_sup : ∀ (U V : Submodule ℝ V₁), (U ⊔ V)ᗮ = Uᗮ ⊓ Vᗮ := fun U V => by
    ext x
    simp only [Submodule.mem_orthogonal, Submodule.mem_inf]
    constructor
    · intro hx
      exact ⟨fun u hu => hx u (Submodule.mem_sup_left hu),
        fun v hv => hx v (Submodule.mem_sup_right hv)⟩
    · rintro ⟨hu, hv⟩ w hw
      rcases Submodule.mem_sup.mp hw with ⟨u, hu', v, hv', rfl⟩
      rw [inner_add_left, hu u hu', hv v hv', add_zero]
  ext ω
  rw [horth_sup, Submodule.mem_inf, range_orthogonal_eq_ker_adjoint,
    range_orthogonal_eq_ker_adjoint, LinearMap.adjoint_adjoint,
    mem_discreteHarmonicSubspace_iff, LinearMap.mem_ker, LinearMap.mem_ker, and_comm]

/-- **Discrete Hodge Decomposition** (`theorem: hodgedecompo`, `main.tex:1153-1166`):
`V₁ = im(dPrev) ⊔ im(dCurr*) ⊔ H_Δ`, with all three summands pairwise orthogonal and disjoint. -/
theorem discrete_hodge_decomposition {dPrev : V₀ →ₗ[ℝ] V₁} {dCurr : V₁ →ₗ[ℝ] V₂}
    (hd : dCurr ∘ₗ dPrev = 0) :
    LinearMap.range dPrev ⊔ LinearMap.range (LinearMap.adjoint dCurr) ⊔
        discreteHarmonicSubspace dPrev dCurr = ⊤ ∧
      Disjoint (LinearMap.range dPrev) (LinearMap.range (LinearMap.adjoint dCurr)) ∧
      Disjoint (LinearMap.range dPrev ⊔ LinearMap.range (LinearMap.adjoint dCurr))
        (discreteHarmonicSubspace dPrev dCurr) := by
  set U := LinearMap.range dPrev ⊔ LinearMap.range (LinearMap.adjoint dCurr)
  have hU : Uᗮ = discreteHarmonicSubspace dPrev dCurr :=
    exact_sup_coexact_orthogonal_eq_harmonic dPrev dCurr
  refine ⟨?_, ?_, ?_⟩
  · rw [← hU]
    exact Submodule.sup_orthogonal_of_hasOrthogonalProjection
  · rw [Submodule.disjoint_def]
    rintro x ⟨η, rfl⟩ ⟨Ω, hΩ⟩
    have h0 : inner ℝ (dPrev η) (dPrev η) = 0 := by
      calc
        inner ℝ (dPrev η) (dPrev η) = inner ℝ (dPrev η) (LinearMap.adjoint dCurr Ω) := by rw [hΩ]
        _ = 0 := exact_orthogonal_coexact hd η Ω
    exact inner_self_eq_zero.mp h0
  · rw [← hU]
    exact U.isCompl_orthogonal.disjoint

/-- **Elementwise Discrete Hodge Decomposition with Uniqueness** (`main.tex:1161-1166`):
every `ω ∈ V₁` decomposes as `ω = dPrev η + dCurr* Ω + h` with `h ∈ H_Δ`, and the three
components `(dPrev η, dCurr* Ω, h)` are uniquely determined. -/
theorem discrete_hodge_decomposition_elem {dPrev : V₀ →ₗ[ℝ] V₁} {dCurr : V₁ →ₗ[ℝ] V₂}
    (hd : dCurr ∘ₗ dPrev = 0) (ω : V₁) :
    ∃ (η : V₀) (Ω : V₂) (h : V₁),
      h ∈ discreteHarmonicSubspace dPrev dCurr ∧
      ω = dPrev η + LinearMap.adjoint dCurr Ω + h := by
  have htop := (discrete_hodge_decomposition hd).1
  have hmem : ω ∈ LinearMap.range dPrev ⊔ LinearMap.range (LinearMap.adjoint dCurr) ⊔
      discreteHarmonicSubspace dPrev dCurr := by
    rw [htop]; trivial
  rcases Submodule.mem_sup.mp hmem with ⟨u, hu, h, hh, rfl⟩
  rcases Submodule.mem_sup.mp hu with ⟨x, ⟨η, rfl⟩, y, ⟨Ω, rfl⟩, rfl⟩
  exact ⟨η, Ω, h, hh, rfl⟩

/-- Uniqueness of the exact, coexact, and harmonic components in the discrete Hodge
decomposition. -/
theorem discrete_hodge_components_unique {dPrev : V₀ →ₗ[ℝ] V₁} {dCurr : V₁ →ₗ[ℝ] V₂}
    (hd : dCurr ∘ₗ dPrev = 0)
    {η₁ η₂ : V₀} {Ω₁ Ω₂ : V₂} {h₁ h₂ : V₁}
    (hh₁ : h₁ ∈ discreteHarmonicSubspace dPrev dCurr)
    (hh₂ : h₂ ∈ discreteHarmonicSubspace dPrev dCurr)
    (heq : dPrev η₁ + LinearMap.adjoint dCurr Ω₁ + h₁ =
      dPrev η₂ + LinearMap.adjoint dCurr Ω₂ + h₂) :
    dPrev η₁ = dPrev η₂ ∧ LinearMap.adjoint dCurr Ω₁ = LinearMap.adjoint dCurr Ω₂ ∧ h₁ = h₂ := by
  have hdiff : dPrev (η₁ - η₂) + LinearMap.adjoint dCurr (Ω₁ - Ω₂) + (h₁ - h₂) = 0 := by
    simp only [map_sub]
    calc
      dPrev η₁ - dPrev η₂ + (LinearMap.adjoint dCurr Ω₁ - LinearMap.adjoint dCurr Ω₂) + (h₁ - h₂)
          = (dPrev η₁ + LinearMap.adjoint dCurr Ω₁ + h₁) -
            (dPrev η₂ + LinearMap.adjoint dCurr Ω₂ + h₂) := by abel
      _ = 0 := sub_eq_zero.mpr heq
  have hh : h₁ - h₂ ∈ discreteHarmonicSubspace dPrev dCurr := Submodule.sub_mem _ hh₁ hh₂
  have horth1 : inner ℝ (dPrev (η₁ - η₂)) (dPrev (η₁ - η₂)) = 0 := by
    have h0 : inner ℝ (dPrev (η₁ - η₂))
        (dPrev (η₁ - η₂) + LinearMap.adjoint dCurr (Ω₁ - Ω₂) + (h₁ - h₂)) = 0 := by
      rw [hdiff, inner_zero_right]
    simp only [inner_add_right, exact_orthogonal_coexact hd, exact_orthogonal_harmonic dPrev dCurr
      _ hh, add_zero] at h0
    exact h0
  have horth2 : inner ℝ (LinearMap.adjoint dCurr (Ω₁ - Ω₂))
      (LinearMap.adjoint dCurr (Ω₁ - Ω₂)) = 0 := by
    have h0 : inner ℝ (LinearMap.adjoint dCurr (Ω₁ - Ω₂))
        (dPrev (η₁ - η₂) + LinearMap.adjoint dCurr (Ω₁ - Ω₂) + (h₁ - h₂)) = 0 := by
      rw [hdiff, inner_zero_right]
    have hsym : inner ℝ (LinearMap.adjoint dCurr (Ω₁ - Ω₂)) (dPrev (η₁ - η₂)) = 0 := by
      rw [real_inner_comm]
      exact exact_orthogonal_coexact hd _ _
    simp only [inner_add_right, hsym, coexact_orthogonal_harmonic dPrev dCurr _ hh,
      zero_add, add_zero] at h0
    exact h0
  have h1 : dPrev (η₁ - η₂) = 0 := inner_self_eq_zero.mp horth1
  have h2 : LinearMap.adjoint dCurr (Ω₁ - Ω₂) = 0 := inner_self_eq_zero.mp horth2
  have h3 : h₁ - h₂ = 0 := by
    rw [h1, h2, zero_add, zero_add] at hdiff
    exact hdiff
  exact ⟨sub_eq_zero.mp (by rwa [← map_sub]), sub_eq_zero.mp (by rwa [← map_sub]),
    sub_eq_zero.mp h3⟩

/-- **Discrete Hodge Isomorphism** (`theorem: dualharmonicderham`, `main.tex:1171-1177`):
the canonical map sending a harmonic form `h ∈ H_Δ` to its cohomology class
`[h] ∈ ker(dCurr) ⧸ im(dPrev)` is a linear equivalence. -/
def discreteHodgeCohomologyEquiv {dPrev : V₀ →ₗ[ℝ] V₁} {dCurr : V₁ →ₗ[ℝ] V₂}
    (hd : dCurr ∘ₗ dPrev = 0) :
    discreteHarmonicSubspace dPrev dCurr ≃ₗ[ℝ]
      (LinearMap.ker dCurr ⧸ (LinearMap.range dPrev).comap (LinearMap.ker dCurr).subtype) := by
  set B := (LinearMap.range dPrev).comap (LinearMap.ker dCurr).subtype
  have hle : discreteHarmonicSubspace dPrev dCurr ≤ LinearMap.ker dCurr := fun x hx =>
    (mem_discreteHarmonicSubspace_iff dPrev dCurr x).mp hx |>.1
  let f : discreteHarmonicSubspace dPrev dCurr →ₗ[ℝ] (LinearMap.ker dCurr ⧸ B) :=
    B.mkQ.comp (Submodule.inclusion hle)
  refine LinearEquiv.ofBijective f ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    rintro ⟨h, hh⟩ h0
    have hmem : (⟨h, hle hh⟩ : LinearMap.ker dCurr) ∈ B := (Submodule.Quotient.mk_eq_zero B).mp h0
    rcases hmem with ⟨η, hη⟩
    have heq : dPrev η + LinearMap.adjoint dCurr 0 + 0 =
        dPrev 0 + LinearMap.adjoint dCurr 0 + h := by
      simp [hη]
    have hzero := (discrete_hodge_components_unique hd (Submodule.zero_mem _) hh heq).2.2
    exact Subtype.ext hzero.symm
  · intro q
    obtain ⟨⟨ω, hω⟩, rfl⟩ := Submodule.Quotient.mk_surjective B q
    obtain ⟨η, Ω, h, hh, hdecomp⟩ := discrete_hodge_decomposition_elem hd ω
    have hΩ : LinearMap.adjoint dCurr Ω = 0 := by
      have hdω : dCurr ω = 0 := LinearMap.mem_ker.mp hω
      have hd0 : dCurr (dPrev η) = 0 := by
        simpa only [LinearMap.comp_apply, LinearMap.zero_apply] using LinearMap.congr_fun hd η
      have hdh : dCurr h = 0 := (mem_discreteHarmonicSubspace_iff dPrev dCurr h).mp hh |>.1
      have hdΩ : dCurr (LinearMap.adjoint dCurr Ω) = 0 := by
        rw [hdecomp, map_add, map_add, hd0, hdh, zero_add, add_zero] at hdω
        exact hdω
      have hsq : inner ℝ (LinearMap.adjoint dCurr Ω) (LinearMap.adjoint dCurr Ω) = 0 := by
        rw [LinearMap.adjoint_inner_right, hdΩ, inner_zero_left]
      exact inner_self_eq_zero.mp hsq
    refine ⟨⟨h, hh⟩, ?_⟩
    change Submodule.Quotient.mk (p := B) (⟨h, hle hh⟩ : LinearMap.ker dCurr) =
      Submodule.Quotient.mk (p := B) (⟨ω, hω⟩ : LinearMap.ker dCurr)
    rw [Submodule.Quotient.eq]
    change h - ω ∈ LinearMap.range dPrev
    refine ⟨-η, ?_⟩
    rw [hdecomp, hΩ, add_zero, map_neg]
    abel

/-- Applying `dCurr` to `ω = dPrev η + dCurr* Ω + h` isolates the coexact equation
`dCurr ω = (dCurr ∘ dCurr*) Ω` (`main.tex:602`, `1213`). -/
theorem coexact_equation_of_hodge {dPrev : V₀ →ₗ[ℝ] V₁} {dCurr : V₁ →ₗ[ℝ] V₂}
    (hd : dCurr ∘ₗ dPrev = 0) {ω h : V₁} {η : V₀} {Ω : V₂}
    (hh : h ∈ discreteHarmonicSubspace dPrev dCurr)
    (hdecomp : ω = dPrev η + LinearMap.adjoint dCurr Ω + h) :
    dCurr ω = (dCurr ∘ₗ LinearMap.adjoint dCurr) Ω := by
  have hd0 : dCurr (dPrev η) = 0 := by
    simpa only [LinearMap.comp_apply, LinearMap.zero_apply] using LinearMap.congr_fun hd η
  have hdh : dCurr h = 0 := (mem_discreteHarmonicSubspace_iff dPrev dCurr h).mp hh |>.1
  rw [hdecomp, map_add, map_add, hd0, hdh, zero_add, add_zero, LinearMap.comp_apply]

/-- Applying `dPrev*` to `ω = dPrev η + dCurr* Ω + h` isolates the exact equation
`dPrev* ω = (dPrev* ∘ dPrev) η` (`main.tex:646`, `1394`). -/
theorem exact_equation_of_hodge {dPrev : V₀ →ₗ[ℝ] V₁} {dCurr : V₁ →ₗ[ℝ] V₂}
    (hd : dCurr ∘ₗ dPrev = 0) {ω h : V₁} {η : V₀} {Ω : V₂}
    (hh : h ∈ discreteHarmonicSubspace dPrev dCurr)
    (hdecomp : ω = dPrev η + LinearMap.adjoint dCurr Ω + h) :
    LinearMap.adjoint dPrev ω = (LinearMap.adjoint dPrev ∘ₗ dPrev) η := by
  have hδ0 : LinearMap.adjoint dPrev (LinearMap.adjoint dCurr Ω) = 0 := by
    simpa only [LinearMap.comp_apply, LinearMap.zero_apply] using
      LinearMap.congr_fun (codiff_comp_codiff hd) Ω
  have hδh : LinearMap.adjoint dPrev h = 0 :=
    (mem_discreteHarmonicSubspace_iff dPrev dCurr h).mp hh |>.2
  rw [hdecomp, map_add, map_add, hδ0, hδh, add_zero, add_zero, LinearMap.comp_apply]

/-- For any finite-dimensional linear map `A : V →ₗ[ℝ] W`, there exists a linear map
`A⁺ : W →ₗ[ℝ] W` (the Moore–Penrose pseudoinverse of `A ∘ A*`) such that
`A* ∘ A⁺ ∘ A` equals the orthogonal projection onto `im(A*)`. -/
theorem exists_pseudoinverse_proj (A : V₁ →ₗ[ℝ] V₂) :
    ∃ A_pinv : V₂ →ₗ[ℝ] V₂,
      LinearMap.adjoint A ∘ₗ A_pinv ∘ₗ A =
        ((LinearMap.range (LinearMap.adjoint A)).starProjection : V₁ →ₗ[ℝ] V₁) := by
  set R := LinearMap.range A
  have hAA_maps : ∀ y ∈ R, (A ∘ₗ LinearMap.adjoint A) y ∈ R := fun y _ =>
    ⟨LinearMap.adjoint A y, rfl⟩
  let T : R →ₗ[ℝ] R := LinearMap.restrict (A ∘ₗ LinearMap.adjoint A) hAA_maps
  have hT_inj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨y, hy⟩ hTy
    have h0 : A (LinearMap.adjoint A y) = 0 := congrArg Subtype.val hTy
    have hker : LinearMap.adjoint A y = 0 := by
      have hsq : inner ℝ (LinearMap.adjoint A y) (LinearMap.adjoint A y) = 0 := by
        rw [LinearMap.adjoint_inner_right, h0, inner_zero_left]
      exact inner_self_eq_zero.mp hsq
    have horth : y ∈ Rᗮ := by
      rw [range_orthogonal_eq_ker_adjoint]
      exact hker
    have hy0 : y = 0 := Submodule.disjoint_def.mp R.isCompl_orthogonal.disjoint y hy horth
    exact Subtype.ext hy0
  let e : R ≃ₗ[ℝ] R := LinearEquiv.ofInjectiveEndo T hT_inj
  let A_pinv : V₂ →ₗ[ℝ] V₂ :=
    R.subtype.comp (e.symm.toLinearMap.comp (R.orthogonalProjectionOnto.toLinearMap))
  refine ⟨A_pinv, ?_⟩
  ext ω
  simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe]
  set p := (LinearMap.range (LinearMap.adjoint A)).starProjection ω
  have hdecomp : ω = p + (LinearMap.range (LinearMap.adjoint A))ᗮ.starProjection ω := by
    symm
    exact Submodule.starProjection_add_starProjection_orthogonal ω
  have hkerA : A ((LinearMap.range (LinearMap.adjoint A))ᗮ.starProjection ω) = 0 := by
    set w := (LinearMap.range (LinearMap.adjoint A))ᗮ.starProjection ω
    have hmem : w ∈ (LinearMap.range (LinearMap.adjoint A))ᗮ :=
      Submodule.starProjection_apply_mem _ ω
    rw [range_orthogonal_eq_ker_adjoint, LinearMap.adjoint_adjoint] at hmem
    exact hmem
  have hAp : A ω = A p := by
    conv_lhs => rw [hdecomp, map_add, hkerA, add_zero]
  have hp_mem : p ∈ LinearMap.range (LinearMap.adjoint A) :=
    Submodule.starProjection_apply_mem _ ω
  rcases hp_mem with ⟨z, hz⟩
  set zR : R := R.orthogonalProjectionOnto z
  have hkerZ : LinearMap.adjoint A (Rᗮ.starProjection z) = 0 := by
    set w := Rᗮ.starProjection z
    have hmem : w ∈ Rᗮ := Submodule.starProjection_apply_mem Rᗮ z
    rw [range_orthogonal_eq_ker_adjoint] at hmem
    exact hmem
  have hz_eq : z = zR.1 + Rᗮ.starProjection z := by
    symm
    exact Submodule.starProjection_add_starProjection_orthogonal z
  have hAz : A (LinearMap.adjoint A z) = A (LinearMap.adjoint A zR.1) := by
    conv_lhs => rw [hz_eq, map_add, hkerZ, add_zero]
  have hAp_eq : R.orthogonalProjectionOnto (A ω) = e zR := by
    apply Subtype.ext
    change (R.starProjection (A ω)) = A (LinearMap.adjoint A zR.1)
    rw [Submodule.starProjection_eq_self_iff.mpr (show A ω ∈ R from ⟨ω, rfl⟩), hAp, ← hz, hAz]
  have hpinv : A_pinv (A ω) = zR.1 := by
    change (e.symm (R.orthogonalProjectionOnto (A ω)) : V₂) = zR.1
    rw [hAp_eq, LinearEquiv.symm_apply_apply]
  rw [hpinv, ← hz]
  conv_rhs => rw [hz_eq, map_add, hkerZ, add_zero]

/-- **Exact Pseudoinverse Harmonic Projection** (well-posed formulation of Eqns. `619`, `661`,
`672`, handling singular `A = dCurr ∘ dCurr*` and `K = dPrev* ∘ dPrev`):
the orthogonal projection onto `H_Δ` equals `id - dCurr* ∘ A⁺ ∘ dCurr - dPrev ∘ K⁺ ∘ dPrev*`. -/
theorem exists_pseudoinverse_harmonic_projection {dPrev : V₀ →ₗ[ℝ] V₁} {dCurr : V₁ →ₗ[ℝ] V₂}
    (hd : dCurr ∘ₗ dPrev = 0) :
    ∃ (A_pinv : V₂ →ₗ[ℝ] V₂) (K_pinv : V₀ →ₗ[ℝ] V₀),
      ((discreteHarmonicSubspace dPrev dCurr).starProjection : V₁ →ₗ[ℝ] V₁) =
        LinearMap.id - LinearMap.adjoint dCurr ∘ₗ A_pinv ∘ₗ dCurr -
          dPrev ∘ₗ K_pinv ∘ₗ LinearMap.adjoint dPrev := by
  have hproj_zero : ∀ (U : Submodule ℝ V₁) (x : V₁), (∀ u ∈ U, inner ℝ u x = 0) →
      U.starProjection x = 0 := fun U x hx => by
    have hmem : U.starProjection x ∈ U := Submodule.starProjection_apply_mem U x
    have hsub : x - U.starProjection x ∈ Uᗮ := Submodule.sub_starProjection_mem_orthogonal x
    have h0 : inner ℝ (U.starProjection x) (U.starProjection x) = 0 := by
      have h1 : inner ℝ (U.starProjection x) x = 0 := hx _ hmem
      have h2 : inner ℝ (U.starProjection x) (x - U.starProjection x) = 0 := hsub _ hmem
      rw [inner_sub_right] at h2
      linarith
    exact inner_self_eq_zero.mp h0
  obtain ⟨A_pinv, hA⟩ := exists_pseudoinverse_proj dCurr
  obtain ⟨K_pinv, hK⟩ := exists_pseudoinverse_proj (LinearMap.adjoint dPrev)
  rw [LinearMap.adjoint_adjoint] at hK
  refine ⟨A_pinv, K_pinv, ?_⟩
  ext ω
  simp only [LinearMap.sub_apply, LinearMap.id_apply, ContinuousLinearMap.coe_coe]
  rw [show (LinearMap.adjoint dCurr ∘ₗ A_pinv ∘ₗ dCurr) ω =
      (LinearMap.range (LinearMap.adjoint dCurr)).starProjection ω from
    LinearMap.congr_fun hA ω]
  rw [show (dPrev ∘ₗ K_pinv ∘ₗ LinearMap.adjoint dPrev) ω =
      (LinearMap.range dPrev).starProjection ω from LinearMap.congr_fun hK ω]
  obtain ⟨η, Ω, h, hh, hdecomp⟩ := discrete_hodge_decomposition_elem hd ω
  have h1 : (LinearMap.range dPrev).starProjection ω = dPrev η := by
    rw [hdecomp, map_add, map_add]
    have ha : (LinearMap.range dPrev).starProjection (dPrev η) = dPrev η :=
      Submodule.starProjection_eq_self_iff.mpr ⟨η, rfl⟩
    have hb : (LinearMap.range dPrev).starProjection (LinearMap.adjoint dCurr Ω) = 0 :=
      hproj_zero _ _ fun y ⟨η', hη'⟩ => by rw [← hη']; exact exact_orthogonal_coexact hd η' Ω
    have hc : (LinearMap.range dPrev).starProjection h = 0 :=
      hproj_zero _ _ fun y ⟨η', hη'⟩ => by
        rw [← hη']; exact exact_orthogonal_harmonic dPrev dCurr η' hh
    rw [ha, hb, hc, add_zero, add_zero]
  have h2 : (LinearMap.range (LinearMap.adjoint dCurr)).starProjection ω =
      LinearMap.adjoint dCurr Ω := by
    rw [hdecomp, map_add, map_add]
    have ha : (LinearMap.range (LinearMap.adjoint dCurr)).starProjection (dPrev η) = 0 :=
      hproj_zero _ _ fun y ⟨Ω', hΩ'⟩ => by
        rw [← hΩ', real_inner_comm]; exact exact_orthogonal_coexact hd η Ω'
    have hb : (LinearMap.range (LinearMap.adjoint dCurr)).starProjection
        (LinearMap.adjoint dCurr Ω) = LinearMap.adjoint dCurr Ω :=
      Submodule.starProjection_eq_self_iff.mpr ⟨Ω, rfl⟩
    have hc : (LinearMap.range (LinearMap.adjoint dCurr)).starProjection h = 0 :=
      hproj_zero _ _ fun y ⟨Ω', hΩ'⟩ => by
        rw [← hΩ']; exact coexact_orthogonal_harmonic dPrev dCurr Ω' hh
    rw [ha, hb, hc, zero_add, add_zero]
  have h3 : (discreteHarmonicSubspace dPrev dCurr).starProjection ω = h := by
    rw [hdecomp, map_add, map_add]
    have ha : (discreteHarmonicSubspace dPrev dCurr).starProjection (dPrev η) = 0 :=
      hproj_zero _ _ fun y hy => by
        rw [real_inner_comm]; exact exact_orthogonal_harmonic dPrev dCurr η hy
    have hb : (discreteHarmonicSubspace dPrev dCurr).starProjection
        (LinearMap.adjoint dCurr Ω) = 0 :=
      hproj_zero _ _ fun y hy => by
        rw [real_inner_comm]; exact coexact_orthogonal_harmonic dPrev dCurr Ω hy
    have hc : (discreteHarmonicSubspace dPrev dCurr).starProjection h = h :=
      Submodule.starProjection_eq_self_iff.mpr hh
    rw [ha, hb, hc, zero_add, zero_add]
  rw [h1, h2, h3, hdecomp]
  abel

/-- **Soundness of Classical Algorithm 1** (`alg: bettinumber`, `main.tex:274-287`):
applying the harmonic projection to the columns of any invertible operator `W : V₁ ≃ₗ[ℝ] V₁`
yields a linear operator whose rank equals `dim(H_Δ)`. -/
theorem algorithm1_rank_eq_finrank_harmonic (dPrev : V₀ →ₗ[ℝ] V₁) (dCurr : V₁ →ₗ[ℝ] V₂)
    (W : V₁ ≃ₗ[ℝ] V₁) :
    Module.finrank ℝ
        (LinearMap.range (((discreteHarmonicSubspace dPrev dCurr).starProjection : V₁ →ₗ[ℝ] V₁) ∘ₗ
          W.toLinearMap)) =
      Module.finrank ℝ (discreteHarmonicSubspace dPrev dCurr) := by
  have hrange :
      LinearMap.range (((discreteHarmonicSubspace dPrev dCurr).starProjection : V₁ →ₗ[ℝ] V₁) ∘ₗ
        W.toLinearMap) = discreteHarmonicSubspace dPrev dCurr := by
    rw [LinearMap.range_comp, LinearEquiv.range, Submodule.map_top]
    ext x
    simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe]
    constructor
    · rintro ⟨y, rfl⟩
      exact Submodule.starProjection_apply_mem _ y
    · intro hx
      exact ⟨x, Submodule.starProjection_eq_self_iff.mpr hx⟩
  rw [hrange]

/-- **Combinatorial Dirac operator** (`main.tex:479-485`) acting on `V₀ × V₁ × V₂`:
`𝒟 (x, y, z) = (bPrev y, bPrev* x + bCurr z, bCurr* y)`. -/
def diracOperator (bPrev : V₁ →ₗ[ℝ] V₀) (bCurr : V₂ →ₗ[ℝ] V₁) :
    (V₀ × V₁ × V₂) →ₗ[ℝ] (V₀ × V₁ × V₂) where
  toFun p := (bPrev p.2.1, LinearMap.adjoint bPrev p.1 + bCurr p.2.2,
    LinearMap.adjoint bCurr p.2.1)
  map_add' p q := by ext <;> simp [map_add, add_assoc, add_left_comm, add_comm]
  map_smul' c p := by ext <;> simp [map_smul]

/-- The square of the combinatorial Dirac operator is block-diagonal with middle block equal to
the combinatorial Laplacian `bPrev* ∘ bPrev + bCurr ∘ bCurr*`. -/
theorem diracOperator_sq {bPrev : V₁ →ₗ[ℝ] V₀} {bCurr : V₂ →ₗ[ℝ] V₁}
    (hb : bPrev ∘ₗ bCurr = 0) (p : V₀ × V₁ × V₂) :
    diracOperator bPrev bCurr (diracOperator bPrev bCurr p) =
      (bPrev (LinearMap.adjoint bPrev p.1),
       (LinearMap.adjoint bPrev ∘ₗ bPrev + bCurr ∘ₗ LinearMap.adjoint bCurr) p.2.1,
       LinearMap.adjoint bCurr (bCurr p.2.2)) := by
  have h1 : bPrev (bCurr p.2.2) = 0 := by
    simpa only [LinearMap.comp_apply, LinearMap.zero_apply] using LinearMap.congr_fun hb p.2.2
  have h2 : LinearMap.adjoint bCurr (LinearMap.adjoint bPrev p.1) = 0 := by
    simpa only [LinearMap.comp_apply, LinearMap.zero_apply] using
      LinearMap.congr_fun (codiff_comp_codiff hb) p.1
  simp only [diracOperator, LinearMap.coe_mk, AddHom.coe_mk, map_add, h1, h2, add_zero, zero_add,
    LinearMap.add_apply, LinearMap.comp_apply]

/-- Restricted to the middle degree `V₁` (embedded as `y ↦ (0, y, 0)`), the kernel of the Dirac
operator coincides with the kernel of the combinatorial Laplacian `bPrev* ∘ bPrev + bCurr ∘ bCurr*`.
-/
theorem mem_ker_diracOperator_middle_iff (bPrev : V₁ →ₗ[ℝ] V₀) (bCurr : V₂ →ₗ[ℝ] V₁) (y : V₁) :
    diracOperator bPrev bCurr (0, y, 0) = 0 ↔
      y ∈ discreteHarmonicSubspace bCurr bPrev := by
  rw [mem_discreteHarmonicSubspace_iff]
  simp only [diracOperator, LinearMap.coe_mk, AddHom.coe_mk, map_zero, add_zero, Prod.mk_eq_zero,
    true_and]

end AbstractDiscreteHodge

section SimplicialCohomologyAndBetti

variable {ι : Type} [LinearOrder ι] (K : AbstractSimplicialComplex ι)

/-- The finite type of `r`-simplices `S_r^K` of a finite abstract simplicial complex `K`
(`main.tex:142`, `1031`). -/
abbrev SimplexSet (r : ℕ) := AbstractSimplicialComplex.RealizationCell K r

/-- The real `r`-cochain (discrete `r`-form) space `Ω^r(K) = ℝ^{S_r^K}` equipped with the
Euclidean inner product (`main.tex:212`, `1147`). -/
abbrev SimplicialCochain (r : ℕ) := EuclideanSpace ℝ (SimplexSet K r)

/-- The discrete exterior derivative (simplicial coboundary) `d^r : Ω^r(K) →ₗ[ℝ] Ω^{r+1}(K)`,
defined by `(d^r ω)(σ) = ∑_{j=0}^{r+1} (-1)^j ω(∂_j σ) = ω(∂ σ)` (`main.tex:1220`, `1475`). -/
def simplicialCoboundary (r : ℕ) :
    SimplicialCochain K r →ₗ[ℝ] SimplicialCochain K (r + 1) where
  toFun ω := WithLp.toLp 2 fun c : SimplexSet K (r + 1) =>
    ∑ j : Fin (r + 2), (-1 : ℝ) ^ (j : ℕ) * ω.ofLp (c.face j)
  map_add' ω₁ ω₂ := by
    ext c
    simp only [PiLp.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' a ω := by
    ext c
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring

/-- Coordinate evaluation of the simplicial coboundary `d^r`. -/
@[simp]
theorem simplicialCoboundary_apply (r : ℕ) (ω : SimplicialCochain K r)
    (c : SimplexSet K (r + 1)) :
    (simplicialCoboundary K r ω).ofLp c =
      ∑ j : Fin (r + 2), (-1 : ℝ) ^ (j : ℕ) * ω.ofLp (c.face j) := by
  rfl

/-- Pairing between `r`-cochains and `TauCeti.OrderedSimplicialChain K ℝ r`:
`simplicialCoboundary` is the exact dual/transpose of `TauCeti.OrderedSimplicialChain.boundary`. -/
theorem simplicialCoboundary_pairing (r : ℕ)
    [Fintype (SimplexSet K r)] [Fintype (SimplexSet K (r + 1))]
    (ω : SimplicialCochain K r)
    (x : TauCeti.OrderedSimplicialChain K ℝ (r + 1)) :
    ∑ c : SimplexSet K (r + 1), x c * (simplicialCoboundary K r ω).ofLp c =
      ∑ d : SimplexSet K r, (TauCeti.OrderedSimplicialChain.boundary (K := K) ℝ r x) d *
        ω.ofLp d := by
  classical
  have hsingle : ∀ (c : SimplexSet K (r + 1)) (a : ℝ),
      ∑ c' : SimplexSet K (r + 1), (Finsupp.single c a) c' *
          (simplicialCoboundary K r ω).ofLp c' =
        ∑ d : SimplexSet K r, (TauCeti.OrderedSimplicialChain.boundary (K := K) ℝ r
          (Finsupp.single c a)) d * ω.ofLp d := by
    intro c a
    rw [Finset.sum_eq_single c]
    · simp only [Finsupp.single_eq_same, simplicialCoboundary_apply,
        TauCeti.OrderedSimplicialChain.boundary_single, Finsupp.finsetSum_apply,
        Finsupp.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_eq_single (c.face j)]
      · simp only [Finsupp.single_eq_same]
        ring
      · intro d _ hd
        rw [Finsupp.single_eq_of_ne hd, mul_zero, zero_mul]
      · simp
    · intro c' _ hc'
      rw [Finsupp.single_eq_of_ne hc', zero_mul]
    · simp
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    simp only [Finsupp.coe_add, Pi.add_apply, add_mul, Finset.sum_add_distrib, map_add, hf, hg]
  | single c a => exact hsingle c a

/-- Nilpotency of the simplicial coboundary: `d^{r+1} ∘ d^r = 0` (`main.tex:1205`). -/
theorem simplicialCoboundary_comp_simplicialCoboundary [Finite ι] (r : ℕ) :
    simplicialCoboundary K (r + 1) ∘ₗ simplicialCoboundary K r = 0 := by
  classical
  have : Fintype (SimplexSet K r) := Fintype.ofFinite _
  have : Fintype (SimplexSet K (r + 1)) := Fintype.ofFinite _
  have : Fintype (SimplexSet K (r + 2)) := Fintype.ofFinite _
  ext ω c
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, PiLp.zero_apply]
  have h1 := simplicialCoboundary_pairing K (r + 1) (simplicialCoboundary K r ω)
    (Finsupp.single c 1)
  have h2 := simplicialCoboundary_pairing K r ω
    (TauCeti.OrderedSimplicialChain.boundary (K := K) ℝ (r + 1) (Finsupp.single c 1))
  have hbb : TauCeti.OrderedSimplicialChain.boundary (K := K) ℝ r
      (TauCeti.OrderedSimplicialChain.boundary (K := K) ℝ (r + 1) (Finsupp.single c 1)) = 0 := by
    have h0 := LinearMap.congr_fun
      (TauCeti.OrderedSimplicialChain.boundary_boundary (K := K) ℝ r) (Finsupp.single c 1)
    simpa only [LinearMap.comp_apply, LinearMap.zero_apply] using h0
  rw [hbb] at h2
  simp only [Finsupp.coe_zero, Pi.zero_apply, zero_mul, Finset.sum_const_zero] at h2
  rw [h2] at h1
  rw [Finset.sum_eq_single c] at h1
  · simpa only [Finsupp.single_eq_same, one_mul] using h1
  · intro c' _ hc'
    rw [Finsupp.single_eq_of_ne hc', zero_mul]
  · simp

/-- The `r`-th discrete harmonic space `H^r_Δ(K)` of a finite simplicial complex `K`
(`main.tex:212`, `1156`). -/
def simplicialHarmonicSpace [Finite ι] : (r : ℕ) → Submodule ℝ (SimplicialCochain K r)
  | 0 =>
    let _ : Fintype (SimplexSet K 0) := Fintype.ofFinite _
    let _ : Fintype (SimplexSet K 1) := Fintype.ofFinite _
    discreteHarmonicSubspace (0 : EuclideanSpace ℝ Empty →ₗ[ℝ] SimplicialCochain K 0)
      (simplicialCoboundary K 0)
  | k + 1 =>
    let _ : Fintype (SimplexSet K k) := Fintype.ofFinite _
    let _ : Fintype (SimplexSet K (k + 1)) := Fintype.ofFinite _
    let _ : Fintype (SimplexSet K (k + 2)) := Fintype.ofFinite _
    discreteHarmonicSubspace (simplicialCoboundary K k) (simplicialCoboundary K (k + 1))

/-- A `0`-cochain is discrete harmonic iff its coboundary vanishes (`d⁰ ω = 0`). -/
theorem mem_simplicialHarmonicSpace_zero_iff [Finite ι] (ω : SimplicialCochain K 0) :
    ω ∈ simplicialHarmonicSpace K 0 ↔ simplicialCoboundary K 0 ω = 0 := by
  let _ : Fintype (SimplexSet K 0) := Fintype.ofFinite _
  let _ : Fintype (SimplexSet K 1) := Fintype.ofFinite _
  change ω ∈ discreteHarmonicSubspace
    (0 : EuclideanSpace ℝ Empty →ₗ[ℝ] SimplicialCochain K 0) (simplicialCoboundary K 0) ↔ _
  rw [mem_discreteHarmonicSubspace_iff]
  simp

private def chainEquivCochain (r : ℕ) [Fintype (SimplexSet K r)] :
    TauCeti.OrderedSimplicialChain K ℝ r ≃ₗ[ℝ] SimplicialCochain K r :=
  (Finsupp.linearEquivFunOnFinite ℝ ℝ (SimplexSet K r)).trans
    (WithLp.linearEquiv 2 ℝ (SimplexSet K r → ℝ)).symm

private lemma boundary_adjoint_eq_coboundary (r : ℕ)
    [Fintype (SimplexSet K r)] [Fintype (SimplexSet K (r + 1))] :
    LinearMap.adjoint
      (((chainEquivCochain K r).toLinearMap ∘ₗ
        TauCeti.OrderedSimplicialChain.boundary (K := K) ℝ r) ∘ₗ
        (chainEquivCochain K (r + 1)).symm.toLinearMap) =
      simplicialCoboundary K r := by
  apply LinearMap.ext_iff.mpr
  intro ω
  apply ext_inner_left ℝ
  intro v
  rw [LinearMap.adjoint_inner_right]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, PiLp.inner_apply,
    RCLike.inner_apply, conj_trivial]
  set x := (chainEquivCochain K (r + 1)).symm v
  have hv : ∀ c, v.ofLp c = x c := fun c => by
    simp [x, chainEquivCochain]
  have h1 : ∀ d, ((chainEquivCochain K r)
      (TauCeti.OrderedSimplicialChain.boundary (K := K) ℝ r x)).ofLp d =
      (TauCeti.OrderedSimplicialChain.boundary (K := K) ℝ r x) d := fun d => rfl
  simp_rw [h1, hv]
  have hp := simplicialCoboundary_pairing K r ω x
  simpa only [mul_comm] using hp.symm

private lemma finrank_range_adjoint_eq {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (A : E →ₗ[ℝ] F) :
    Module.finrank ℝ (LinearMap.range (LinearMap.adjoint A)) =
      Module.finrank ℝ (LinearMap.range A) := by
  have h1 := LinearMap.finrank_range_add_finrank_ker A
  have h2 := LinearMap.finrank_range_add_finrank_ker (LinearMap.adjoint A)
  have h3 : Module.finrank ℝ (LinearMap.range A) +
      Module.finrank ℝ (LinearMap.range A)ᗮ = Module.finrank ℝ F :=
    Submodule.finrank_add_finrank_orthogonal (LinearMap.range A)
  rw [range_orthogonal_eq_ker_adjoint] at h3
  omega

private lemma finrank_range_coboundary_eq_boundary [Finite ι] (r : ℕ) :
    Module.finrank ℝ (LinearMap.range (simplicialCoboundary K r)) =
      Module.finrank ℝ
        (LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := K) ℝ r)) := by
  have : Fintype (SimplexSet K r) := Fintype.ofFinite _
  have : Fintype (SimplexSet K (r + 1)) := Fintype.ofFinite _
  rw [← boundary_adjoint_eq_coboundary K r, finrank_range_adjoint_eq]
  have h1 : LinearMap.range
      (((chainEquivCochain K r).toLinearMap ∘ₗ
        TauCeti.OrderedSimplicialChain.boundary (K := K) ℝ r) ∘ₗ
        (chainEquivCochain K (r + 1)).symm.toLinearMap) =
      (LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := K) ℝ r)).map
        (chainEquivCochain K r).toLinearMap := by
    rw [LinearMap.range_comp, LinearEquiv.range, Submodule.map_top, LinearMap.range_comp]
  rw [h1]
  exact (LinearEquiv.finrank_map_eq (chainEquivCochain K r) _).trans rfl

private lemma finrank_harmonic_formula {V₀ V₁ V₂ : Type*}
    [NormedAddCommGroup V₀] [InnerProductSpace ℝ V₀] [FiniteDimensional ℝ V₀]
    [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] [FiniteDimensional ℝ V₁]
    [NormedAddCommGroup V₂] [InnerProductSpace ℝ V₂] [FiniteDimensional ℝ V₂]
    {dPrev : V₀ →ₗ[ℝ] V₁} {dCurr : V₁ →ₗ[ℝ] V₂} (hd : dCurr ∘ₗ dPrev = 0) :
    Module.finrank ℝ (discreteHarmonicSubspace dPrev dCurr) +
      Module.finrank ℝ (LinearMap.range dPrev) +
      Module.finrank ℝ (LinearMap.range dCurr) = Module.finrank ℝ V₁ := by
  obtain ⟨htop, hdisj1, hdisj2⟩ := discrete_hodge_decomposition hd
  have hsum1 := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range dPrev ⊔ LinearMap.range (LinearMap.adjoint dCurr))
    (discreteHarmonicSubspace dPrev dCurr)
  rw [htop, hdisj2.eq_bot, finrank_top, finrank_bot, add_zero] at hsum1
  have hsum2 := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range dPrev) (LinearMap.range (LinearMap.adjoint dCurr))
  rw [hdisj1.eq_bot, finrank_bot, add_zero] at hsum2
  rw [finrank_range_adjoint_eq] at hsum2
  omega

private lemma finrank_shortComplex_moduleCat_homology
    (S : CategoryTheory.ShortComplex (ModuleCat ℝ)) [FiniteDimensional ℝ S.X₂] :
    Module.finrank ℝ S.homology + Module.finrank ℝ (LinearMap.range S.f.hom) +
      Module.finrank ℝ (LinearMap.range S.g.hom) = Module.finrank ℝ S.X₂ := by
  have hdim : Module.finrank ℝ S.homology =
      Module.finrank ℝ (LinearMap.ker S.g.hom ⧸ LinearMap.range S.moduleCatToCycles) :=
    (S.moduleCatHomologyIso).toLinearEquiv.finrank_eq
  have hquot := Submodule.finrank_quotient_add_finrank (LinearMap.range S.moduleCatToCycles)
  have hmap : (LinearMap.range S.moduleCatToCycles).map (LinearMap.ker S.g.hom).subtype =
      LinearMap.range S.f.hom := by
    ext x
    simp [CategoryTheory.ShortComplex.moduleCatToCycles]
  have hrange_eq : Module.finrank ℝ (LinearMap.range S.moduleCatToCycles) =
      Module.finrank ℝ (LinearMap.range S.f.hom) := by
    rw [← hmap]
    exact (Submodule.equivMapOfInjective (LinearMap.ker S.g.hom).subtype
      (Submodule.injective_subtype _) _).finrank_eq
  have hrn := LinearMap.finrank_range_add_finrank_ker S.g.hom
  omega

private lemma finrank_range_orderedSimplicialChainComplex_d (n : ℕ) :
    Module.finrank ℝ
        (LinearMap.range ((TauCeti.orderedSimplicialChainComplex K ℝ).d (n + 1) n).hom) =
      Module.finrank ℝ
        (LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := K) ℝ n)) := by
  let e1 : (TauCeti.orderedSimplicialChainComplex K ℝ).X (n + 1) ≃ₗ[ℝ]
      TauCeti.OrderedSimplicialChain K ℝ (n + 1) :=
    (CategoryTheory.eqToIso
      (TauCeti.orderedSimplicialChainComplex_X (K := K) ℝ (n + 1))).toLinearEquiv
  let e2 : TauCeti.OrderedSimplicialChain K ℝ n ≃ₗ[ℝ]
      (TauCeti.orderedSimplicialChainComplex K ℝ).X n :=
    (CategoryTheory.eqToIso
      (TauCeti.orderedSimplicialChainComplex_X (K := K) ℝ n).symm).toLinearEquiv
  have hcomp : ((TauCeti.orderedSimplicialChainComplex K ℝ).d (n + 1) n).hom =
      e2.toLinearMap ∘ₗ TauCeti.OrderedSimplicialChain.boundary (K := K) ℝ n ∘ₗ
        e1.toLinearMap := by
    rw [TauCeti.orderedSimplicialChainComplex_d (K := K) ℝ n]
    ext x
    rfl
  rw [hcomp, LinearMap.range_comp, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top]
  exact LinearEquiv.finrank_map_eq e2 _

private lemma finrank_orderedSimplicialHomology_zero [Fintype (SimplexSet K 0)] :
    Module.finrank ℝ ((TauCeti.orderedSimplicialChainComplex K ℝ).homology 0) +
      Module.finrank ℝ
        (LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := K) ℝ 0)) =
      Fintype.card (SimplexSet K 0) := by
  let C := TauCeti.orderedSimplicialChainComplex K ℝ
  let S := C.sc' 1 0 0
  have eX2 : S.X₂ ≃ₗ[ℝ] SimplicialCochain K 0 :=
    (CategoryTheory.eqToIso
      (TauCeti.orderedSimplicialChainComplex_X (K := K) ℝ 0)).toLinearEquiv.trans
      (chainEquivCochain K 0)
  have : FiniteDimensional ℝ S.X₂ := eX2.symm.finiteDimensional
  have hsc := finrank_shortComplex_moduleCat_homology S
  have hiso : C.homology 0 ≅ S.homology :=
    C.homologyIsoSc' 1 0 0 (by simp) (by simp)
  have hdim_hom : Module.finrank ℝ (C.homology 0) = Module.finrank ℝ S.homology :=
    hiso.toLinearEquiv.finrank_eq
  have hg_zero : S.g = 0 := C.shape 0 0 (by simp [ComplexShape.down_Rel])
  have hg_range : Module.finrank ℝ (LinearMap.range S.g.hom) = 0 := by
    rw [hg_zero]
    change Module.finrank ℝ (LinearMap.range (0 : S.X₂ →ₗ[ℝ] S.X₃)) = 0
    rw [LinearMap.range_zero, finrank_bot]
  have hf_range : Module.finrank ℝ (LinearMap.range S.f.hom) =
      Module.finrank ℝ
        (LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := K) ℝ 0)) :=
    finrank_range_orderedSimplicialChainComplex_d K 0
  have hX2_dim : Module.finrank ℝ S.X₂ = Fintype.card (SimplexSet K 0) := by
    rw [eX2.finrank_eq, finrank_euclideanSpace]
  rw [hdim_hom]
  omega

private lemma finrank_orderedSimplicialHomology_succ (k : ℕ)
    [Fintype (SimplexSet K (k + 1))] :
    Module.finrank ℝ ((TauCeti.orderedSimplicialChainComplex K ℝ).homology (k + 1)) +
      Module.finrank ℝ
        (LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := K) ℝ k)) +
      Module.finrank ℝ
        (LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := K) ℝ (k + 1))) =
      Fintype.card (SimplexSet K (k + 1)) := by
  let C := TauCeti.orderedSimplicialChainComplex K ℝ
  let S := C.sc' (k + 2) (k + 1) k
  have eX2 : S.X₂ ≃ₗ[ℝ] SimplicialCochain K (k + 1) :=
    (CategoryTheory.eqToIso
      (TauCeti.orderedSimplicialChainComplex_X (K := K) ℝ (k + 1))).toLinearEquiv.trans
      (chainEquivCochain K (k + 1))
  have : FiniteDimensional ℝ S.X₂ := eX2.symm.finiteDimensional
  have hsc := finrank_shortComplex_moduleCat_homology S
  have hiso : C.homology (k + 1) ≅ S.homology :=
    C.homologyIsoSc' (k + 2) (k + 1) k (by simp) (by simp)
  have hdim_hom : Module.finrank ℝ (C.homology (k + 1)) = Module.finrank ℝ S.homology :=
    hiso.toLinearEquiv.finrank_eq
  have hf_range : Module.finrank ℝ (LinearMap.range S.f.hom) =
      Module.finrank ℝ
        (LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := K) ℝ (k + 1))) :=
    finrank_range_orderedSimplicialChainComplex_d K (k + 1)
  have hg_range : Module.finrank ℝ (LinearMap.range S.g.hom) =
      Module.finrank ℝ
        (LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := K) ℝ k)) :=
    finrank_range_orderedSimplicialChainComplex_d K k
  have hX2_dim : Module.finrank ℝ S.X₂ = Fintype.card (SimplexSet K (k + 1)) := by
    rw [eX2.finrank_eq, finrank_euclideanSpace]
  rw [hdim_hom]
  omega

/-- **Discrete Harmonic Dimension Equals Singular Betti Number**
(`theorem: dualharmonicderham`, `theorem: dualsimderham`, `main.tex:214`, `1171-1192`):
for every finite simplicial complex `K` with linearly ordered vertices and every degree `r : ℕ`,
the dimension of the discrete harmonic `r`-form space equals `TauCeti.bettiNumber ℝ |K| r`. -/
theorem finrank_simplicialHarmonicSpace_eq_bettiNumber [Finite ι] (r : ℕ) :
    Module.finrank ℝ (simplicialHarmonicSpace K r) =
      TauCeti.bettiNumber ℝ (AbstractSimplicialComplex.Realization K) r := by
  have hiso :=
    (TauCeti.orderedSimplicialHomologyIsoSingularHomology (K := K) (R := ℝ) r).toLinearEquiv
  rw [TauCeti.bettiNumber_def, ← hiso.finrank_eq]
  cases r with
  | zero =>
    let _ : Fintype (SimplexSet K 0) := Fintype.ofFinite _
    let _ : Fintype (SimplexSet K 1) := Fintype.ofFinite _
    have hH := finrank_harmonic_formula
      (dPrev := (0 : EuclideanSpace ℝ Empty →ₗ[ℝ] SimplicialCochain K 0))
      (dCurr := simplicialCoboundary K 0) (by simp)
    rw [LinearMap.range_zero, finrank_bot, add_zero, finrank_euclideanSpace,
      finrank_range_coboundary_eq_boundary K 0] at hH
    have hB := finrank_orderedSimplicialHomology_zero K
    have heq : simplicialHarmonicSpace K 0 =
        discreteHarmonicSubspace (0 : EuclideanSpace ℝ Empty →ₗ[ℝ] SimplicialCochain K 0)
          (simplicialCoboundary K 0) := rfl
    rw [heq]
    omega
  | succ k =>
    let _ : Fintype (SimplexSet K k) := Fintype.ofFinite _
    let _ : Fintype (SimplexSet K (k + 1)) := Fintype.ofFinite _
    let _ : Fintype (SimplexSet K (k + 2)) := Fintype.ofFinite _
    have hH := finrank_harmonic_formula
      (dPrev := simplicialCoboundary K k)
      (dCurr := simplicialCoboundary K (k + 1))
      (simplicialCoboundary_comp_simplicialCoboundary K k)
    rw [finrank_euclideanSpace, finrank_range_coboundary_eq_boundary K k,
      finrank_range_coboundary_eq_boundary K (k + 1)] at hH
    have hB := finrank_orderedSimplicialHomology_succ K k
    have heq : simplicialHarmonicSpace K (k + 1) =
        discreteHarmonicSubspace (simplicialCoboundary K k) (simplicialCoboundary K (k + 1)) := rfl
    rw [heq]
    omega

/-- **Euler–Poincaré Formula for 2-Dimensional Simplicial Complexes**:
when `K` has no `3`-simplices, `β₀ - β₁ + β₂ = |S₀| - |S₁| + |S₂|`. -/
theorem euler_poincare_dim2 [Fintype (SimplexSet K 0)] [Fintype (SimplexSet K 1)]
    [Fintype (SimplexSet K 2)] (h3 : IsEmpty (SimplexSet K 3)) :
    (TauCeti.bettiNumber ℝ (AbstractSimplicialComplex.Realization K) 0 : ℤ) -
        (TauCeti.bettiNumber ℝ (AbstractSimplicialComplex.Realization K) 1 : ℤ) +
        (TauCeti.bettiNumber ℝ (AbstractSimplicialComplex.Realization K) 2 : ℤ) =
      (Fintype.card (SimplexSet K 0) : ℤ) - (Fintype.card (SimplexSet K 1) : ℤ) +
        (Fintype.card (SimplexSet K 2) : ℤ) := by
  have hb0 : TauCeti.bettiNumber ℝ (AbstractSimplicialComplex.Realization K) 0 =
      Module.finrank ℝ ((TauCeti.orderedSimplicialChainComplex K ℝ).homology 0) := by
    rw [TauCeti.bettiNumber_def,
      ← (TauCeti.orderedSimplicialHomologyIsoSingularHomology (K := K) (R := ℝ)
        0).toLinearEquiv.finrank_eq]
  have hb1 : TauCeti.bettiNumber ℝ (AbstractSimplicialComplex.Realization K) 1 =
      Module.finrank ℝ ((TauCeti.orderedSimplicialChainComplex K ℝ).homology 1) := by
    rw [TauCeti.bettiNumber_def,
      ← (TauCeti.orderedSimplicialHomologyIsoSingularHomology (K := K) (R := ℝ)
        1).toLinearEquiv.finrank_eq]
  have hb2 : TauCeti.bettiNumber ℝ (AbstractSimplicialComplex.Realization K) 2 =
      Module.finrank ℝ ((TauCeti.orderedSimplicialChainComplex K ℝ).homology 2) := by
    rw [TauCeti.bettiNumber_def,
      ← (TauCeti.orderedSimplicialHomologyIsoSingularHomology (K := K) (R := ℝ)
        2).toLinearEquiv.finrank_eq]
  have h0 := finrank_orderedSimplicialHomology_zero K
  have h1 := finrank_orderedSimplicialHomology_succ K 0
  have h2 := finrank_orderedSimplicialHomology_succ K 1
  dsimp only [Nat.reduceAdd] at h1 h2
  have hbd2 : Module.finrank ℝ
      (LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := K) ℝ 2)) = 0 := by
    have hsub : Subsingleton (TauCeti.OrderedSimplicialChain K ℝ 3) := inferInstance
    have hzero : TauCeti.OrderedSimplicialChain.boundary (K := K) ℝ 2 = 0 := by
      apply LinearMap.ext
      intro x
      rw [Subsingleton.eq_zero x, map_zero, LinearMap.zero_apply]
    rw [hzero, LinearMap.range_zero, finrank_bot]
  rw [hbd2, add_zero] at h2
  rw [hb0, hb1, hb2]
  omega

/-- Direct formula for `β₂` on a 2-dimensional complex: `β₂ = dim ker(∂₂)`. -/
theorem bettiNumber_two_eq_finrank_ker_boundary [Finite (SimplexSet K 2)]
    (h3 : IsEmpty (SimplexSet K 3)) :
    TauCeti.bettiNumber ℝ (AbstractSimplicialComplex.Realization K) 2 =
      Module.finrank ℝ
        (LinearMap.ker (TauCeti.OrderedSimplicialChain.boundary (K := K) ℝ 1)) := by
  have : Fintype (SimplexSet K 2) := Fintype.ofFinite _
  have hb2 : TauCeti.bettiNumber ℝ (AbstractSimplicialComplex.Realization K) 2 =
      Module.finrank ℝ ((TauCeti.orderedSimplicialChainComplex K ℝ).homology 2) := by
    rw [TauCeti.bettiNumber_def,
      ← (TauCeti.orderedSimplicialHomologyIsoSingularHomology (K := K) (R := ℝ)
        2).toLinearEquiv.finrank_eq]
  have h2 := finrank_orderedSimplicialHomology_succ K 1
  dsimp only [Nat.reduceAdd] at h2
  have hbd2 : Module.finrank ℝ
      (LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := K) ℝ 2)) = 0 := by
    have hsub : Subsingleton (TauCeti.OrderedSimplicialChain K ℝ 3) := inferInstance
    have hzero : TauCeti.OrderedSimplicialChain.boundary (K := K) ℝ 2 = 0 := by
      apply LinearMap.ext
      intro x
      rw [Subsingleton.eq_zero x, map_zero, LinearMap.zero_apply]
    rw [hzero, LinearMap.range_zero, finrank_bot]
  rw [hbd2, add_zero] at h2
  have hrn := LinearMap.finrank_range_add_finrank_ker
    (TauCeti.OrderedSimplicialChain.boundary (K := K) ℝ 1)
  have hdom : Module.finrank ℝ (TauCeti.OrderedSimplicialChain K ℝ 2) =
      Fintype.card (SimplexSet K 2) := by
    rw [(chainEquivCochain K 2).finrank_eq, finrank_euclideanSpace]
  rw [show Module.finrank ℝ (TauCeti.OrderedSimplicialChain K ℝ (1 + 1)) =
      Fintype.card (SimplexSet K 2) from hdom] at hrn
  rw [hb2]
  omega

end SimplicialCohomologyAndBetti

section Algorithm2Step7Refutation

open scoped Matrix

/-- **Refutation of Algorithm 2 Step 7** (`alg: quantumbettinumber`, `main.tex:697`):
taking the top-left `Γ × Γ` submatrix `ℍ_Γ` of `ℍ = P_{H_Δ} W` does not in general preserve
`rank(ℍ) = β`, even when `W = 1` (unitary) and `Γ ≥ β > 0`. Here on `ℝ²` with harmonic subspace
`span {e₁}` (`β = 1`) and `Γ = 1`, `rank(ℍ) = 1` whereas the top-left `1 × 1` submatrix `ℍ₁` is
`0`, so `rank(ℍ₁) = 0 ≠ 1`. -/
theorem algorithm2_step7_topLeft_submatrix_rank_counterexample :
    ∃ (H : Matrix (Fin 2) (Fin 2) ℝ),
      H * H = H ∧ Hᵀ = H ∧ H.rank = 1 ∧
      (H.submatrix (Fin.castLE (by decide : 1 ≤ 2)) (Fin.castLE (by decide : 1 ≤ 2))).rank = 0 := by
  let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j =>
    if i = 1 ∧ j = 1 then 1 else 0
  refine ⟨H, ?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [H, Matrix.mul_apply]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [H]
  · have hrange : LinearMap.range (Matrix.mulVecLin H) =
        Submodule.span ℝ {Pi.single (1 : Fin 2) (1 : ℝ)} := by
      ext v
      simp only [LinearMap.mem_range, Submodule.mem_span_singleton]
      constructor
      · rintro ⟨x, rfl⟩
        refine ⟨x 1, ?_⟩
        ext i
        fin_cases i <;> simp [H, Matrix.mulVec, dotProduct]
      · rintro ⟨a, rfl⟩
        refine ⟨fun i => if i = 1 then a else 0, ?_⟩
        ext i
        fin_cases i <;> simp [H, Matrix.mulVec, dotProduct]
    rw [Matrix.rank, hrange, finrank_span_singleton]
    intro h0
    have := congrFun h0 1
    simp at this
  · have hsub :
        H.submatrix (Fin.castLE (by decide : 1 ≤ 2)) (Fin.castLE (by decide : 1 ≤ 2)) = 0 := by
      ext i j
      fin_cases i; fin_cases j
      simp [H]
    rw [hsub, Matrix.rank_zero]

/-- Universal-negation form of the Algorithm 2 Step 7 refutation: top-left `Γ × Γ` truncation does
not preserve the rank of symmetric idempotent (harmonic projection) matrices of rank `≤ Γ`. -/
theorem not_algorithm2_step7_topLeft_submatrix_preserves_rank :
    ¬ (∀ (H : Matrix (Fin 2) (Fin 2) ℝ),
        H * H = H → Hᵀ = H → H.rank = 1 →
        (H.submatrix (Fin.castLE (by decide : 1 ≤ 2))
          (Fin.castLE (by decide : 1 ≤ 2))).rank = H.rank) := by
  intro hall
  obtain ⟨H, h1, h2, h3, h4⟩ := algorithm2_step7_topLeft_submatrix_rank_counterexample
  have := hall H h1 h2 h3
  omega

end Algorithm2Step7Refutation

end

end Papers.arxiv_2309_10800
