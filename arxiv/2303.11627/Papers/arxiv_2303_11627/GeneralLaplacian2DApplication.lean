module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maksim V. Kukushkin, "Schatten-von Neumann
   classes with more subtle asymptotics than one of the power type", arXiv:2303.11627v1,
   https://arxiv.org/abs/2303.11627. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.MeasureTheory.Function.L2Space
public import PaperLib.Analysis.Spectral.DirichletWeylBounds
public import Papers.arxiv_2303_11627.ExamplesAndErrata
public import TauCeti.MeasureTheory.Function.Lp.Basic

import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Diagonal
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Isometry
import TauCeti.Analysis.PDE.WeakLaplacian

/-!
# Section 3.4 General-Domain 2D Dirichlet Operator `L := a₂Δ + a₀` (`μ = 1`)

Formalizes the Section 3.4 two-dimensional Dirichlet differential operator `L := a₂Δ + a₀`
(`main.tex` lines 656--659, `μ = 1`) on an arbitrary nonempty bounded open domain
$\Omega \subset \mathbb{E}^2$ (in particular every nonempty smooth bounded domain) from
M. V. Kukushkin, *Schatten-von Neumann classes with more subtle asymptotics than one of the power
type* (`arXiv:2303.11627v1`), under standard Lean axioms on canonical `Mathlib`, `TauCeti`, and
`PaperLib` carriers.

## Main declarations

- `HGenLap2`, `genLap2Basis`, `genLap2EigVal`, `genLap2EigFunW1`, `genLap2_weyl_bounds`:
  complexified complete orthonormal $H^1_0(\Omega)$ Dirichlet eigenbasis of $L^2(\Omega)$ and
  two-sided Courant–Hilbert Weyl bounds $e_1 (k + 1) \le \lambda_k(-\Delta_\Omega) \le
  e_2 (k + 1)$ (`DirichletLaplacian.exists_laplacian_hilbertBasis_courantHilbert_bounds`).
- `MGenLap2`, `dense_MGenLap2`, `genLap2OpOnCore`, `genLap2OpOnCore_distributional`,
  `genLap2Nullspace_trivial`, `genLap2_dense_range`: dense Dirichlet core, explicit differential
  operator $L = a_2 \Delta + a_0$ verified against smooth test functions $\varphi \in
  C_c^\infty(\Omega)$, trivial adjoint nullspace $\mathrm{N}(L^\ast) = \{0\}$, and dense range
  $\overline{\mathrm{R}(L)} = L^2(\Omega)$ under sectorial coefficient hypotheses
  (`-a₂ ∈ closedSector θ \ {0}`, `a₀ ∈ closedSector θ`).
- `genLap2EmbedOp`, `genLap2FormOp`, `genLap2_satisfies_H1_H2`,
  `genLap2_theorem1_and_subtle_order`, `genLap2_unitBall_witness`: verification of `(H1)`/`(H2)`,
  Theorem 1 membership $R_L \in \mathfrak{S}^\star_1$, subtle $\varphi(L)$ order (`logPowDeriv`
  decay), and an explicit non-vacuity witness on the open unit disk `Metric.ball 0 1`.
-/

open scoped ContDiff Distributions InnerProductSpace NNReal ENNReal ComplexStarModule
open Bornology Filter Laplacian MeasureTheory Set TauCeti TauCeti.PDE TopologicalSpace Topology

namespace Papers.arxiv_2303_11627

public section

/-! ### 1. Private Hilbert-basis diagonal transport helpers -/

private theorem gen_dense_span_hilbertBasis {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (b : HilbertBasis ι ℂ H) :
    Dense (Submodule.span ℂ (Set.range b) : Set H) := fun y ↦ by
  change y ∈ (Submodule.span ℂ (Set.range b)).topologicalClosure
  rw [b.dense_span]
  trivial

private theorem gen_span_coeff_support_finite {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (b : HilbertBasis ι ℂ H) (h_or : Orthonormal ℂ b)
    {f : H} (hf : f ∈ Submodule.span ℂ (Set.range b)) :
    (Function.support (fun i : ι ↦ ⟪b i, f⟫_ℂ)).Finite := by
  classical
  refine Submodule.span_induction
    (p := fun v _ ↦ (Function.support (fun i : ι ↦ ⟪b i, v⟫_ℂ)).Finite)
    (?_) (?_) (?_) (?_) hf
  · rintro _ ⟨j, rfl⟩
    refine (Set.finite_singleton j).subset fun i hi ↦ ?_
    simp only [Function.mem_support, ne_eq, Set.mem_singleton_iff] at hi ⊢
    by_contra hij
    exact hi ((orthonormal_iff_ite.mp h_or i j).trans (by simp [hij]))
  · simp
  · intro u v _ _ hu hv
    exact (hu.union hv).subset fun i hi ↦ by
      simp only [Function.mem_support, inner_add_right, ne_eq] at hi ⊢
      rcases eq_or_ne ⟪b i, u⟫_ℂ 0 with hu0 | hu0
      · right; intro hv0; exact hi (by simp [hu0, hv0])
      · exact Or.inl hu0
  · intro c u _ hu
    exact hu.subset fun i hi ↦ by
      simp only [Function.mem_support, inner_smul_right, ne_eq] at hi ⊢
      exact right_ne_zero_of_mul hi

private theorem gen_mem_span_range_basis_iff_finSupp {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (b : HilbertBasis ℕ ℂ E) (x : E) :
    x ∈ Submodule.span ℂ (Set.range b) ↔ b.repr x ∈ finSuppSubmodule := by
  rw [mem_finSuppSubmodule_iff]
  have hsupp : Function.support (b.repr x : ℕ → ℂ) =
      Function.support (fun i : ℕ ↦ ⟪b i, x⟫_ℂ) := by
    ext i; simp [b.repr_apply_apply]
  constructor
  · intro hx; rw [hsupp]; exact gen_span_coeff_support_finite b b.orthonormal hx
  · intro hx
    have hsum : ∑ i ∈ hx.toFinset, b.repr x i • b i = x := by
      have hs : HasSum (fun i : ℕ ↦ b.repr x i • b i)
          (∑ i ∈ hx.toFinset, b.repr x i • b i) :=
        hasSum_sum_of_ne_finset_zero fun i hi ↦ by
          have h0 : b.repr x i = 0 := by by_contra h; exact hi (hx.mem_toFinset.mpr h)
          simp [h0]
      exact ((b.hasSum_repr x).unique hs).symm
    rw [← hsum]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

private theorem gen_isCompactOperator_conj {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (b : HilbertBasis ℕ ℂ E)
    {T : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2} (hT : IsCompactOperator T) :
    IsCompactOperator (b.repr.symm.toLinearIsometry.toContinuousLinearMap ∘L
      T ∘L b.repr.toLinearIsometry.toContinuousLinearMap) := by
  have hTc : IsCompact (closure (T '' Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℂ) 2) 1)) :=
    (isCompactOperator_iff_isCompact_closure_image_closedBall T.toLinearMap zero_lt_one).mp hT
  refine (isCompactOperator_iff_isCompact_closure_image_closedBall
    ((b.repr.symm.toLinearIsometry.toContinuousLinearMap ∘L
      T ∘L b.repr.toLinearIsometry.toContinuousLinearMap).toLinearMap) zero_lt_one).mpr ?_
  set Φ := b.repr.symm.toLinearIsometry.toContinuousLinearMap
  have heq : (Φ ∘L T ∘L b.repr.toLinearIsometry.toContinuousLinearMap) ''
      Metric.closedBall (0 : E) 1 =
      Φ '' (T '' Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℂ) 2) 1) := by
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨T (b.repr x), ⟨b.repr x, by simpa using hx, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨b.repr.symm z, by simpa using hz, by simp [Φ]⟩
  change IsCompact (closure ((Φ ∘L T ∘L b.repr.toLinearIsometry.toContinuousLinearMap) ''
    Metric.closedBall (0 : E) 1))
  rw [heq]
  have hsub : closure (Φ '' (T '' Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℂ) 2) 1)) ⊆
      Φ '' closure (T '' Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℂ) 2) 1) :=
    closure_minimal (Set.image_mono subset_closure) (hTc.image Φ.continuous).isClosed
  exact (hTc.image Φ.continuous).of_isClosed_subset isClosed_closure hsub

private theorem gen_isCompactEmbedding_conj {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (b : HilbertBasis ℕ ℂ E) {φv : ℕ → ℂ} (hφ_pos : ∀ n, 0 < ‖φv n‖)
    (hφ_tend : Tendsto (fun n ↦ ‖φv n‖) atTop atTop) :
    IsCompactEmbedding (b.repr.symm.toLinearIsometry.toContinuousLinearMap ∘L
      diagWeightOp φv hφ_tend ∘L b.repr.toLinearIsometry.toContinuousLinearMap) := by
  obtain ⟨hinj, hdense, hcomp⟩ :=
    isCompactEmbedding_iff.mp (isCompactEmbedding_diagWeightOp hφ_pos hφ_tend)
  refine isCompactEmbedding_iff.mpr ⟨fun f g hfg ↦ b.repr.injective (hinj (b.repr.symm.injective
    hfg)), fun y ↦ ?_, gen_isCompactOperator_conj b hcomp⟩
  rw [Metric.mem_closure_iff]; intro ε hε
  obtain ⟨z, ⟨w, hw⟩, hdist⟩ := Metric.mem_closure_iff.mp (hdense (b.repr y)) ε hε
  refine ⟨b.repr.symm z, ⟨b.repr.symm w, ?_⟩, ?_⟩
  · change b.repr.symm (diagWeightOp φv hφ_tend (b.repr (b.repr.symm w))) = b.repr.symm z
    rw [b.repr.apply_symm_apply, hw]
  · rw [← b.repr.dist_map, b.repr.apply_symm_apply]
    exact hdist

private theorem gen_satisfiesH2_of_repr_diag {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (b : HilbertBasis ℕ ℂ E) {φv : ℕ → ℂ} {ψ : ℝ} (hψ0 : 0 ≤ ψ)
    (hψ : ψ < Real.pi / 2) (hsec : ∀ n, φv n ∈ Complex.closedSector ψ)
    (hφ_pos : ∀ n, 0 < ‖φv n‖) (hφ_tend : Tendsto (fun n ↦ ‖φv n‖) atTop atTop)
    {ι : E →L[ℂ] E} (hι_eq : ι = b.repr.symm.toLinearIsometry.toContinuousLinearMap ∘L
      diagWeightOp φv hφ_tend ∘L b.repr.toLinearIsometry.toContinuousLinearMap)
    {M : Submodule ℂ E} (hM_eq : M = Submodule.span ℂ (Set.range b))
    (L : M →ₗ[ℂ] E) (hL_eq : ∀ (f : M),
      b.repr (L f) = diagWeightedOp φv ⟨b.repr f.1,
        (gen_mem_span_range_basis_iff_finSupp b f.1).mp (hM_eq ▸ f.2)⟩) :
    SatisfiesH2 ι L 1 (Real.cos ψ) := by
  obtain ⟨hC1, hC2, hbd, hcoer⟩ :=
    satisfiesH2_iff.mp (satisfiesH2_diagWeightedOp hψ0 hψ hsec hφ_pos hφ_tend)
  refine satisfiesH2_iff.mpr ⟨hC1, hC2, fun f g ↦ ?_, fun f ↦ ?_⟩
  · let f' : finSuppSubmodule := ⟨b.repr f.1,
      (gen_mem_span_range_basis_iff_finSupp b f.1).mp (hM_eq ▸ f.2)⟩
    let g' : finSuppSubmodule := ⟨b.repr g.1,
      (gen_mem_span_range_basis_iff_finSupp b g.1).mp (hM_eq ▸ g.2)⟩
    have hιg : b.repr (ι g.1) = diagWeightOp φv hφ_tend g'.1 := by rw [hι_eq]; simp [g']
    rw [← b.repr.inner_map_map, hιg, hL_eq f, ← b.repr.norm_map f.1, ← b.repr.norm_map g.1]
    exact hbd f' g'
  · let f' : finSuppSubmodule := ⟨b.repr f.1,
      (gen_mem_span_range_basis_iff_finSupp b f.1).mp (hM_eq ▸ f.2)⟩
    have hιf : b.repr (ι f.1) = diagWeightOp φv hφ_tend f'.1 := by rw [hι_eq]; simp [f']
    rw [← b.repr.inner_map_map, hιf, hL_eq f, ← b.repr.norm_map f.1]
    exact hcoer f'

/-! ### 2. Complexification of real $L^2(\Omega)$ Dirichlet eigenbases -/

section GeneralDirichletLaplacian2D

/-- Ambient Hilbert space $L^2(\Omega; \mathbb{C})$ on an open domain
$\Omega \subseteq \mathbb{E}^2$. -/
abbrev HGenLap2 (Ω : Opens (EuclideanSpace ℝ (Fin 2))) : Type :=
  MeasureTheory.Lp ℂ 2 (MeasureTheory.volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))

private noncomputable def genLap2RealBasis {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :
    HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))) :=
  Classical.choose
    (DirichletLaplacian.exists_laplacian_hilbertBasis_courantHilbert_bounds hΩ_ne hΩ_bdd)

/-- Non-decreasing Dirichlet Laplacian eigenvalues $\lambda_k(-\Delta_\Omega) > 0$ on a nonempty
bounded open domain $\Omega \subseteq \mathbb{E}^2$. -/
noncomputable def genLap2EigVal {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2)))) : ℕ → ℝ :=
  Classical.choose (Classical.choose_spec
    (DirichletLaplacian.exists_laplacian_hilbertBasis_courantHilbert_bounds hΩ_ne hΩ_bdd))

/-- Weak $H^1_0(\Omega)$ Dirichlet Laplacian eigenfunctions corresponding to
`genLap2EigVal`. -/
noncomputable def genLap2EigFunW1 {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :
    ℕ → W1p0 (volume : Measure (EuclideanSpace ℝ (Fin 2))) Ω 2 :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec
    (DirichletLaplacian.exists_laplacian_hilbertBasis_courantHilbert_bounds hΩ_ne hΩ_bdd)))

private theorem genLap2_spec {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :
    ∃ (e₁ e₂ : ℝ),
      0 < genLap2EigVal hΩ_ne hΩ_bdd 0 ∧
      Monotone (genLap2EigVal hΩ_ne hΩ_bdd) ∧
      Tendsto (genLap2EigVal hΩ_ne hΩ_bdd) atTop atTop ∧
      0 < e₁ ∧ 0 < e₂ ∧
      (∀ k, W1p.value (genLap2EigFunW1 hΩ_ne hΩ_bdd k : W1p volume Ω 2) =
        genLap2RealBasis hΩ_ne hΩ_bdd k) ∧
      (∀ (k : ℕ) (v : W1p0 volume Ω 2),
        energyFormH1 (fun _ ↦ 1) 0 0
            (genLap2EigFunW1 hΩ_ne hΩ_bdd k : W1p volume Ω 2) (v : W1p volume Ω 2) =
          genLap2EigVal hΩ_ne hΩ_bdd k *
            ⟪genLap2RealBasis hΩ_ne hΩ_bdd k, W1p.value (v : W1p volume Ω 2)⟫_ℝ) ∧
      (∀ n : ℕ,
        dirichletVariationalEigenvalue Ω (n + 1) = genLap2EigVal hΩ_ne hΩ_bdd n ∧
        e₁ * (n + 1 : ℝ) ≤ genLap2EigVal hΩ_ne hΩ_bdd n ∧
        genLap2EigVal hΩ_ne hΩ_bdd n ≤ e₂ * (n + 1 : ℝ)) := by
  have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (DirichletLaplacian.exists_laplacian_hilbertBasis_courantHilbert_bounds hΩ_ne hΩ_bdd)))
  obtain ⟨e₁, e₂, h0, hmono, htend, he₁, he₂, hval, heig, hweyl⟩ := hspec
  exact ⟨e₁, e₂, h0, hmono, htend, he₁, he₂, hval, heig, fun n ↦ by
    have h := hweyl n
    norm_num at h
    exact h⟩

/-- Global two-sided 2D Courant–Hilbert Weyl bounds
$e_1 (k + 1) \le \lambda_k(-\Delta_\Omega) \le e_2 (k + 1)$ on any nonempty bounded open
domain $\Omega \subseteq \mathbb{E}^2$ (`main.tex` line 658). -/
theorem genLap2_weyl_bounds {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :
    ∃ e₁ > 0, ∃ e₂ > 0, ∀ k : ℕ,
      e₁ * (k + 1 : ℝ) ≤ genLap2EigVal hΩ_ne hΩ_bdd k ∧
      genLap2EigVal hΩ_ne hΩ_bdd k ≤ e₂ * (k + 1 : ℝ) := by
  obtain ⟨e₁, e₂, _, _, _, he₁, he₂, _, _, hweyl⟩ := genLap2_spec hΩ_ne hΩ_bdd
  exact ⟨e₁, he₁, e₂, he₂, fun k ↦ ⟨(hweyl k).2.1, (hweyl k).2.2⟩⟩

/-- Variational identification of `genLap2EigVal` with
`TauCeti.PDE.dirichletVariationalEigenvalue`. -/
theorem genLap2EigVal_eq {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2)))) (n : ℕ) :
    genLap2EigVal hΩ_ne hΩ_bdd n = dirichletVariationalEigenvalue Ω (n + 1) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hweyl⟩ := genLap2_spec hΩ_ne hΩ_bdd
  exact (hweyl n).1.symm

/-- Strict positivity of `genLap2EigVal`. -/
theorem genLap2EigVal_pos {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2)))) (k : ℕ) :
    0 < genLap2EigVal hΩ_ne hΩ_bdd k := by
  obtain ⟨e₁, he₁, _, _, hweyl⟩ := genLap2_weyl_bounds hΩ_ne hΩ_bdd
  exact lt_of_lt_of_le (by positivity) (hweyl k).1

/-- Monotonicity of `genLap2EigVal`. -/
theorem genLap2EigVal_mono {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :
    Monotone (genLap2EigVal hΩ_ne hΩ_bdd) := by
  obtain ⟨_, _, _, hmono, _⟩ := genLap2_spec hΩ_ne hΩ_bdd
  exact hmono

private theorem inner_ofRealLI_eq {α : Type*} {m : MeasurableSpace α} {μ : Measure α}
    (u v : Lp ℝ 2 μ) :
    ⟪Lp.ofRealLI ℂ 2 μ u, Lp.ofRealLI ℂ 2 μ v⟫_ℂ = (⟪u, v⟫_ℝ : ℂ) := by
  rw [L2.inner_def, L2.inner_def]
  have h1 : (fun a ↦ ⟪(Lp.ofRealLI ℂ 2 μ u) a, (Lp.ofRealLI ℂ 2 μ v) a⟫_ℂ) =ᵐ[μ]
      fun a ↦ ((⟪u a, v a⟫_ℝ : ℝ) : ℂ) := by
    filter_upwards [Lp.coeFn_ofRealLI (𝕜 := ℂ) (p := 2) (μ := μ) u,
      Lp.coeFn_ofRealLI (𝕜 := ℂ) (p := 2) (μ := μ) v] with a ha hb
    rw [ha, hb, RCLike.inner_apply, RCLike.inner_apply]
    simp [mul_comm]
  rw [integral_congr_ae h1]
  exact integral_ofReal

private theorem inner_ofRealLI_re_im {α : Type*} {m : MeasurableSpace α} {μ : Measure α}
    (u : Lp ℝ 2 μ) (g : Lp ℂ 2 μ) :
    (⟪Lp.ofRealLI ℂ 2 μ u, g⟫_ℂ).re = ⟪u, Lp.reCLM ℂ 2 μ g⟫_ℝ ∧
    (⟪Lp.ofRealLI ℂ 2 μ u, g⟫_ℂ).im = ⟪u, Lp.imCLM ℂ 2 μ g⟫_ℝ := by
  have h1 : ⟪Lp.ofRealLI ℂ 2 μ u, g⟫_ℂ =
      (⟪u, Lp.reCLM ℂ 2 μ g⟫_ℝ : ℂ) +
        Complex.I * (⟪u, Lp.imCLM ℂ 2 μ g⟫_ℝ : ℂ) := by
    conv_lhs => rw [← Lp.ofRealLI_reCLM_add_I_smul_imCLM (𝕜 := ℂ) (p := 2) (μ := μ) g]
    change ⟪Lp.ofRealLI ℂ 2 μ u,
        Lp.ofRealLI ℂ 2 μ (Lp.reCLM ℂ 2 μ g) +
          Complex.I • Lp.ofRealLI ℂ 2 μ (Lp.imCLM ℂ 2 μ g)⟫_ℂ = _
    rw [inner_add_right, inner_smul_right, inner_ofRealLI_eq, inner_ofRealLI_eq]
  rw [h1]
  simp

private theorem orthonormal_genLap2ComplexVec {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :
    Orthonormal ℂ (fun k : ℕ ↦
      Lp.ofRealLI ℂ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))
        (genLap2RealBasis hΩ_ne hΩ_bdd k)) := by
  rw [orthonormal_iff_ite]
  intro j k
  rw [inner_ofRealLI_eq, orthonormal_iff_ite.mp (genLap2RealBasis hΩ_ne hΩ_bdd).orthonormal j k]
  split_ifs <;> simp

private theorem orthogonal_genLap2ComplexVec_eq_zero {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2)))) {g : HGenLap2 Ω}
    (hg : ∀ k : ℕ,
      ⟪Lp.ofRealLI ℂ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))
          (genLap2RealBasis hΩ_ne hΩ_bdd k), g⟫_ℂ = 0) :
    g = 0 := by
  set μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))
  set b := genLap2RealBasis hΩ_ne hΩ_bdd
  have hre : Lp.reCLM ℂ 2 μ g = 0 := by
    refine b.repr.injective ?_
    ext k
    rw [b.repr_apply_apply, map_zero]
    have hk := (inner_ofRealLI_re_im (b k) g).1
    rw [hg k, Complex.zero_re] at hk
    exact hk.symm
  have him : Lp.imCLM ℂ 2 μ g = 0 := by
    refine b.repr.injective ?_
    ext k
    rw [b.repr_apply_apply, map_zero]
    have hk := (inner_ofRealLI_re_im (b k) g).2
    rw [hg k, Complex.zero_im] at hk
    exact hk.symm
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_reCLM (𝕜 := ℂ) (p := 2) (μ := μ) g,
    Lp.coeFn_imCLM (𝕜 := ℂ) (p := 2) (μ := μ) g,
    hre ▸ Lp.coeFn_zero ℝ 2 μ,
    him ▸ Lp.coeFn_zero ℝ 2 μ,
    Lp.coeFn_zero ℂ 2 μ] with x h1 h2 h3 h4 h5
  rw [h5]
  apply Complex.ext
  · change (g x).re = (0 : ℂ).re
    simp only [RCLike.re_to_complex] at h1
    simpa [← h1] using h3
  · change (g x).im = (0 : ℂ).im
    simp only [RCLike.im_to_complex] at h2
    simpa [← h2] using h4

/-- Complete orthonormal complex Dirichlet eigenbasis `{e_k}` of $L^2(\Omega; \mathbb{C})$ on
any nonempty bounded open domain $\Omega \subseteq \mathbb{E}^2$. -/
noncomputable def genLap2Basis {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :
    HilbertBasis ℕ ℂ (HGenLap2 Ω) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_genLap2ComplexVec hΩ_ne hΩ_bdd) <|
    (Submodule.eq_bot_iff _).mpr fun _ hf ↦ orthogonal_genLap2ComplexVec_eq_zero hΩ_ne hΩ_bdd
      fun k ↦ (Submodule.mem_orthogonal _ _).mp hf _ (Submodule.subset_span ⟨k, rfl⟩)

private theorem genLap2Basis_apply {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2)))) (k : ℕ) :
    genLap2Basis hΩ_ne hΩ_bdd k =
      Lp.ofRealLI ℂ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))
        (genLap2RealBasis hΩ_ne hΩ_bdd k) := by
  rw [genLap2Basis, HilbertBasis.coe_mkOfOrthogonalEqBot]

/-- Complexified identification of weak $H^1_0(\Omega)$ eigenfunctions with `genLap2Basis`. -/
theorem genLap2EigFunW1_eq {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2)))) (k : ℕ) :
    Lp.ofRealLI ℂ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))
        (W1p.value (genLap2EigFunW1 hΩ_ne hΩ_bdd k : W1p volume Ω 2)) =
      genLap2Basis hΩ_ne hΩ_bdd k := by
  obtain ⟨_, _, _, _, _, _, _, hval, _, _⟩ := genLap2_spec hΩ_ne hΩ_bdd
  rw [genLap2Basis_apply, hval k]

/-- Dense Dirichlet core $\mathfrak{M}_\Omega = \mathrm{span}\{e_k\} \subseteq L^2(\Omega)$
of finite linear combinations of $H^1_0(\Omega)$ Dirichlet eigenfunctions. -/
noncomputable def MGenLap2 {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :
    Submodule ℂ (HGenLap2 Ω) :=
  Submodule.span ℂ (Set.range (genLap2Basis hΩ_ne hΩ_bdd))

/-- Unfolding lemma for `MGenLap2`. -/
theorem MGenLap2_def {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :
    MGenLap2 hΩ_ne hΩ_bdd = Submodule.span ℂ (Set.range (genLap2Basis hΩ_ne hΩ_bdd)) := by rfl

/-- Density of `MGenLap2` in $L^2(\Omega; \mathbb{C})$. -/
theorem dense_MGenLap2 {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :
    Dense (MGenLap2 hΩ_ne hΩ_bdd : Set (HGenLap2 Ω)) :=
  gen_dense_span_hilbertBasis (genLap2Basis hΩ_ne hΩ_bdd)

/-! ### 3. General-domain operator `L := a₂Δ + a₀`, distributional PDE, and `(H1)`/`(H2)` -/

/-- Spectral eigenvalues $\mu_k(a_2, a_0) = -a_2 \lambda_k(-\Delta_\Omega) + a_0$ of
$L := a_2 \Delta + a_0$ on $\Omega$. -/
noncomputable def genLap2Eig {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2)))) (a₂ a₀ : ℂ) (k : ℕ) : ℂ :=
  -a₂ * (genLap2EigVal hΩ_ne hΩ_bdd k : ℂ) + a₀

/-- Unfolding lemma for `genLap2Eig`. -/
theorem genLap2Eig_def {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2)))) (a₂ a₀ : ℂ) (k : ℕ) :
    genLap2Eig hΩ_ne hΩ_bdd a₂ a₀ k = -a₂ * (genLap2EigVal hΩ_ne hΩ_bdd k : ℂ) + a₀ := by rfl

private theorem genLap2_coeff_finSupport {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (f : MGenLap2 hΩ_ne hΩ_bdd) :
    (Function.support (fun k : ℕ ↦ ⟪genLap2Basis hΩ_ne hΩ_bdd k, f.1⟫_ℂ)).Finite :=
  gen_span_coeff_support_finite (genLap2Basis hΩ_ne hΩ_bdd)
    (genLap2Basis hΩ_ne hΩ_bdd).orthonormal f.2

private noncomputable def genFinSuppDiagMap (w : ℕ → ℂ) :
    finSuppSubmodule →ₗ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 where
  toFun f := ⟨fun n ↦ w n * f.1 n, memℓp_gen (by
    have hf : (Function.support f.1).Finite := mem_finSuppSubmodule_iff.mp f.2
    exact summable_of_ne_finset_zero (s := hf.toFinset) fun n hn ↦ by
      have h0 : f.1 n = 0 := by by_contra h; exact hn (hf.mem_toFinset.mpr h)
      simp [h0])⟩
  map_add' f g := by ext n; change w n * (f.1 n + g.1 n) = w n * f.1 n + w n * g.1 n; ring
  map_smul' c f := by ext n; change w n * (c * f.1 n) = c * (w n * f.1 n); ring

/-- The Dirichlet differential operator $L := a_2 \Delta + a_0$ acting on `MGenLap2 ⊆ L²(Ω)`
(`main.tex` lines 656--659). -/
noncomputable def genLap2OpOnCore {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2)))) (a₂ a₀ : ℂ) :
    MGenLap2 hΩ_ne hΩ_bdd →ₗ[ℂ] HGenLap2 Ω where
  toFun f :=
    (genLap2Basis hΩ_ne hΩ_bdd).repr.symm
      (genFinSuppDiagMap (genLap2Eig hΩ_ne hΩ_bdd a₂ a₀)
        ⟨(genLap2Basis hΩ_ne hΩ_bdd).repr f.1,
          (gen_mem_span_range_basis_iff_finSupp (genLap2Basis hΩ_ne hΩ_bdd) f.1).mp f.2⟩)
  map_add' f g := by
    have hsub :
        (⟨(genLap2Basis hΩ_ne hΩ_bdd).repr (f + g).1,
          (gen_mem_span_range_basis_iff_finSupp (genLap2Basis hΩ_ne hΩ_bdd) (f + g).1).mp
            (f + g).2⟩ : finSuppSubmodule) =
        ⟨(genLap2Basis hΩ_ne hΩ_bdd).repr f.1,
          (gen_mem_span_range_basis_iff_finSupp (genLap2Basis hΩ_ne hΩ_bdd) f.1).mp f.2⟩ +
        ⟨(genLap2Basis hΩ_ne hΩ_bdd).repr g.1,
          (gen_mem_span_range_basis_iff_finSupp (genLap2Basis hΩ_ne hΩ_bdd) g.1).mp g.2⟩ :=
      Subtype.ext (map_add _ f.1 g.1)
    rw [hsub, map_add, map_add]
  map_smul' c f := by
    have hsub :
        (⟨(genLap2Basis hΩ_ne hΩ_bdd).repr (c • f).1,
          (gen_mem_span_range_basis_iff_finSupp (genLap2Basis hΩ_ne hΩ_bdd) (c • f).1).mp
            (c • f).2⟩ : finSuppSubmodule) =
        c • ⟨(genLap2Basis hΩ_ne hΩ_bdd).repr f.1,
          (gen_mem_span_range_basis_iff_finSupp (genLap2Basis hΩ_ne hΩ_bdd) f.1).mp f.2⟩ :=
      Subtype.ext (map_smul _ c f.1)
    rw [RingHom.id_apply, hsub, map_smul, map_smul]

/-- Basis-coordinate evaluation of `genLap2OpOnCore`. -/
theorem genLap2OpOnCore_apply {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (a₂ a₀ : ℂ) (f : MGenLap2 hΩ_ne hΩ_bdd) (k : ℕ) :
    ⟪genLap2Basis hΩ_ne hΩ_bdd k, genLap2OpOnCore hΩ_ne hΩ_bdd a₂ a₀ f⟫_ℂ =
      genLap2Eig hΩ_ne hΩ_bdd a₂ a₀ k * ⟪genLap2Basis hΩ_ne hΩ_bdd k, f.1⟫_ℂ := by
  rw [← (genLap2Basis hΩ_ne hΩ_bdd).repr_apply_apply]
  dsimp [genLap2OpOnCore]
  rw [(genLap2Basis hΩ_ne hΩ_bdd).repr.apply_symm_apply]
  change genLap2Eig hΩ_ne hΩ_bdd a₂ a₀ k * (genLap2Basis hΩ_ne hΩ_bdd).repr f.1 k = _
  rw [(genLap2Basis hΩ_ne hΩ_bdd).repr_apply_apply]

private theorem genLap2OpOnCore_repr {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (a₂ a₀ : ℂ) (f : MGenLap2 hΩ_ne hΩ_bdd) (k : ℕ) :
    ⟪genLap2Basis hΩ_ne hΩ_bdd k, genLap2OpOnCore hΩ_ne hΩ_bdd a₂ a₀ f⟫_ℂ =
      genLap2Eig hΩ_ne hΩ_bdd a₂ a₀ k * ⟪genLap2Basis hΩ_ne hΩ_bdd k, f.1⟫_ℂ :=
  genLap2OpOnCore_apply hΩ_ne hΩ_bdd a₂ a₀ f k

/-- Eigenbasis action of `genLap2OpOnCore`: $L e_k = (-a_2 \lambda_k(-\Delta_\Omega) + a_0) e_k$. -/
theorem genLap2OpOnCore_basis {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (a₂ a₀ : ℂ) (k : ℕ) (hk : genLap2Basis hΩ_ne hΩ_bdd k ∈ MGenLap2 hΩ_ne hΩ_bdd) :
    genLap2OpOnCore hΩ_ne hΩ_bdd a₂ a₀ ⟨genLap2Basis hΩ_ne hΩ_bdd k, hk⟩ =
      genLap2Eig hΩ_ne hΩ_bdd a₂ a₀ k • genLap2Basis hΩ_ne hΩ_bdd k := by
  refine (genLap2Basis hΩ_ne hΩ_bdd).repr.injective ?_
  ext j
  rw [(genLap2Basis hΩ_ne hΩ_bdd).repr_apply_apply,
    (genLap2Basis hΩ_ne hΩ_bdd).repr_apply_apply,
    inner_smul_right, genLap2OpOnCore_repr,
    orthonormal_iff_ite.mp (genLap2Basis hΩ_ne hΩ_bdd).orthonormal j k]
  by_cases hjk : j = k
  · subst hjk; simp
  · simp [hjk]

private theorem genLap2RealBasis_distributional {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (k : ℕ) (φ : 𝓓(Ω, ℝ)) :
    -∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
        Δ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x * genLap2RealBasis hΩ_ne hΩ_bdd k x =
      genLap2EigVal hΩ_ne hΩ_bdd k *
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
          genLap2RealBasis hΩ_ne hΩ_bdd k x * φ x := by
  obtain ⟨_, _, _, _, _, _, _, hval, heig, _⟩ := genLap2_spec hΩ_ne hΩ_bdd
  have hweak : IsWeakSolutionDirichlet (fun _ ↦ 1) 0 0
      (genLap2EigVal hΩ_ne hΩ_bdd k • genLap2RealBasis hΩ_ne hΩ_bdd k)
      (genLap2EigFunW1 hΩ_ne hΩ_bdd k) := by
    rw [isWeakSolutionDirichlet_iff_inner]
    intro v
    rw [heig k v, inner_smul_left, real_inner_comm]
    simp
  have hdist := (isWeakSolutionDirichlet_one_zero_zero_iff_forall_neg_setIntegral_laplacian_mul_eq
    (genLap2EigVal hΩ_ne hΩ_bdd k • genLap2RealBasis hΩ_ne hΩ_bdd k)
    (genLap2EigFunW1 hΩ_ne hΩ_bdd k)).mp hweak φ
  rw [hval k] at hdist
  have hrhs : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      (genLap2EigVal hΩ_ne hΩ_bdd k • genLap2RealBasis hΩ_ne hΩ_bdd k) x * φ x =
      genLap2EigVal hΩ_ne hΩ_bdd k * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
        genLap2RealBasis hΩ_ne hΩ_bdd k x * φ x := by
    have hae : (fun x ↦ (genLap2EigVal hΩ_ne hΩ_bdd k • genLap2RealBasis hΩ_ne hΩ_bdd k) x *
        φ x) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))]
        fun x ↦ genLap2EigVal hΩ_ne hΩ_bdd k * (genLap2RealBasis hΩ_ne hΩ_bdd k x * φ x) := by
      filter_upwards [Lp.coeFn_smul (genLap2EigVal hΩ_ne hΩ_bdd k)
        (genLap2RealBasis hΩ_ne hΩ_bdd k)] with x hx
      rw [hx, Pi.smul_apply, smul_eq_mul, mul_assoc]
    rw [integral_congr_ae hae, integral_const_mul]
  exact hdist.trans hrhs

private theorem integrableOn_testFun_mul_lp {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    {ψ : EuclideanSpace ℝ (Fin 2) → ℂ} (hψ_cont : Continuous ψ)
    (hψ_bdd : ∃ C : ℝ, ∀ x, ‖ψ x‖ ≤ C) (g : HGenLap2 Ω) :
    IntegrableOn (fun x ↦ ψ x * g x) (Ω : Set (EuclideanSpace ℝ (Fin 2))) := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
    ⟨by simpa using hΩ_bdd.measure_lt_top⟩
  have hg1 : Integrable (fun x ↦ g x) (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
    (Lp.memLp g).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  obtain ⟨C, hC⟩ := hψ_bdd
  exact hg1.bdd_mul hψ_cont.aestronglyMeasurable (ae_of_all _ hC)

/-- **Distributional PDE verification**: for every $f \in \mathfrak{M}_\Omega$ and every
smooth compactly supported test function $\varphi \in C_c^\infty(\Omega)$, `genLap2OpOnCore a₂ a₀`
satisfies the exact distributional differential equation
$\int_\Omega (a_2 \Delta \varphi + a_0 \varphi) f = \int_\Omega \varphi (L f)$. -/
theorem genLap2OpOnCore_distributional {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (a₂ a₀ : ℂ) (f : MGenLap2 hΩ_ne hΩ_bdd) (φ : 𝓓(Ω, ℝ)) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
        (a₂ * (Δ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x : ℂ) + a₀ * (φ x : ℂ)) * f.1 x =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
        (φ x : ℂ) * genLap2OpOnCore hΩ_ne hΩ_bdd a₂ a₀ f x := by
  set μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))
  set b := genLap2Basis hΩ_ne hΩ_bdd
  have hφ_cd : ContDiff ℝ ∞ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) := φ.contDiff
  have hφ_cs : HasCompactSupport (φ : EuclideanSpace ℝ (Fin 2) → ℝ) := φ.hasCompactSupport
  have hφ_bdd : ∃ C : ℝ, ∀ x, ‖((φ x : ℝ) : ℂ)‖ ≤ C := by
    obtain ⟨C, hC⟩ := hφ_cd.continuous.bounded_above_of_compact_support hφ_cs
    exact ⟨C, fun x ↦ by simpa using hC x⟩
  have hlap_cont : Continuous (Δ (φ : EuclideanSpace ℝ (Fin 2) → ℝ)) :=
    (hφ_cd.of_le (by simp)).continuous_laplacian
  have hlap_cs : HasCompactSupport (Δ (φ : EuclideanSpace ℝ (Fin 2) → ℝ)) := hφ_cs.laplacian
  have hlap_bdd : ∃ C : ℝ, ∀ x, ‖((Δ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x : ℝ) : ℂ)‖ ≤ C := by
    obtain ⟨C, hC⟩ := hlap_cont.bounded_above_of_compact_support hlap_cs
    exact ⟨C, fun x ↦ by simpa using hC x⟩
  have hcomb_cont : Continuous (fun x ↦
      a₂ * (Δ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x : ℂ) + a₀ * (φ x : ℂ)) :=
    (continuous_const.mul (Complex.continuous_ofReal.comp hlap_cont)).add
      (continuous_const.mul (Complex.continuous_ofReal.comp hφ_cd.continuous))
  have hcomb_bdd : ∃ C : ℝ, ∀ x,
      ‖a₂ * (Δ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x : ℂ) + a₀ * (φ x : ℂ)‖ ≤ C := by
    obtain ⟨C₁, hC₁⟩ := hlap_bdd
    obtain ⟨C₂, hC₂⟩ := hφ_bdd
    exact ⟨‖a₂‖ * C₁ + ‖a₀‖ * C₂, fun x ↦ (norm_add_le _ _).trans (by
      rw [norm_mul, norm_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (hC₁ x) (norm_nonneg _))
        (mul_le_mul_of_nonneg_left (hC₂ x) (norm_nonneg _)))⟩
  have hk_mem (k : ℕ) : b k ∈ MGenLap2 hΩ_ne hΩ_bdd :=
    MGenLap2_def hΩ_ne hΩ_bdd ▸ Submodule.subset_span ⟨k, rfl⟩
  have hbasis_eq : ∀ k : ℕ,
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
          (a₂ * (Δ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x : ℂ) + a₀ * (φ x : ℂ)) * b k x =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
          (φ x : ℂ) * genLap2OpOnCore hΩ_ne hΩ_bdd a₂ a₀ ⟨b k, hk_mem k⟩ x := fun k ↦ by
    have hk_ae : (b k : EuclideanSpace ℝ (Fin 2) → ℂ) =ᵐ[μ]
        fun x ↦ (genLap2RealBasis hΩ_ne hΩ_bdd k x : ℂ) := by
      rw [genLap2Basis_apply]
      exact Lp.coeFn_ofRealLI (𝕜 := ℂ) (p := 2) (μ := μ) _
    rw [genLap2OpOnCore_basis]
    have hlop_ae : ((genLap2Eig hΩ_ne hΩ_bdd a₂ a₀ k • b k : HGenLap2 Ω) :
          EuclideanSpace ℝ (Fin 2) → ℂ) =ᵐ[μ]
        fun x ↦ genLap2Eig hΩ_ne hΩ_bdd a₂ a₀ k * (genLap2RealBasis hΩ_ne hΩ_bdd k x : ℂ) := by
      filter_upwards [Lp.coeFn_smul (genLap2Eig hΩ_ne hΩ_bdd a₂ a₀ k) (b k), hk_ae] with x hx1 hx2
      rw [hx1, Pi.smul_apply, smul_eq_mul, hx2]
    have hL_ae : (fun x ↦ (a₂ * (Δ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x : ℂ) +
          a₀ * (φ x : ℂ)) * b k x) =ᵐ[μ]
        fun x ↦ a₂ * (((Δ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x *
            genLap2RealBasis hΩ_ne hΩ_bdd k x : ℝ) : ℂ)) +
          a₀ * (((genLap2RealBasis hΩ_ne hΩ_bdd k x * φ x : ℝ) : ℂ)) := by
      filter_upwards [hk_ae] with x hx
      rw [hx]
      push_cast
      ring
    have hR_ae : (fun x ↦ (φ x : ℂ) *
          (genLap2Eig hΩ_ne hΩ_bdd a₂ a₀ k • b k : HGenLap2 Ω) x) =ᵐ[μ]
        fun x ↦ genLap2Eig hΩ_ne hΩ_bdd a₂ a₀ k *
          (((genLap2RealBasis hΩ_ne hΩ_bdd k x * φ x : ℝ) : ℂ)) := by
      filter_upwards [hlop_ae] with x hx
      rw [hx]
      push_cast
      ring
    have hi1 : Integrable (fun x ↦
        a₂ * (((Δ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x *
          genLap2RealBasis hΩ_ne hΩ_bdd k x : ℝ) : ℂ))) μ := by
      have hint := (integrableOn_testFun_mul_lp hΩ_bdd
        (Complex.continuous_ofReal.comp hlap_cont) hlap_bdd (b k)).const_mul a₂
      refine hint.congr (by
        filter_upwards [hk_ae] with x hx
        dsimp only [Function.comp_apply]
        rw [hx, ← Complex.ofReal_mul])
    have hi2 : Integrable (fun x ↦
        a₀ * (((genLap2RealBasis hΩ_ne hΩ_bdd k x * φ x : ℝ) : ℂ))) μ := by
      have hint := (integrableOn_testFun_mul_lp hΩ_bdd
        (Complex.continuous_ofReal.comp hφ_cd.continuous) hφ_bdd (b k)).const_mul a₀
      refine hint.congr (by
        filter_upwards [hk_ae] with x hx
        dsimp only [Function.comp_apply]
        rw [hx, ← Complex.ofReal_mul, mul_comm (φ x)])
    rw [integral_congr_ae hL_ae, integral_add hi1 hi2, integral_const_mul, integral_const_mul,
      integral_complex_ofReal, integral_complex_ofReal]
    rw [integral_congr_ae hR_ae, integral_const_mul, integral_complex_ofReal]
    have hdist := genLap2RealBasis_distributional hΩ_ne hΩ_bdd k φ
    have hlap_int : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
          Δ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x * genLap2RealBasis hΩ_ne hΩ_bdd k x =
        -(genLap2EigVal hΩ_ne hΩ_bdd k *
          ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
            genLap2RealBasis hΩ_ne hΩ_bdd k x * φ x) := by
      linarith
    rw [hlap_int, genLap2Eig_def]
    push_cast
    ring
  have hsupp := genLap2_coeff_finSupport hΩ_ne hΩ_bdd f
  let s := hsupp.toFinset
  have hf_sum : f.1 = ∑ k ∈ s, ⟪b k, f.1⟫_ℂ • b k := by
    have hs : HasSum (fun k : ℕ ↦ ⟪b k, f.1⟫_ℂ • b k) (∑ k ∈ s, ⟪b k, f.1⟫_ℂ • b k) :=
      hasSum_sum_of_ne_finset_zero fun k hk ↦ by
        have h0 : ⟪b k, f.1⟫_ℂ = 0 := by
          by_contra h
          exact hk (hsupp.mem_toFinset.mpr h)
        simp [h0]
    have hrep := b.hasSum_repr f.1
    simp_rw [b.repr_apply_apply] at hrep
    exact hrep.unique hs
  have hLf_sum : genLap2OpOnCore hΩ_ne hΩ_bdd a₂ a₀ f =
      ∑ k ∈ s, ⟪b k, f.1⟫_ℂ • genLap2OpOnCore hΩ_ne hΩ_bdd a₂ a₀ ⟨b k, hk_mem k⟩ := by
    have hf_sub : f = ∑ k ∈ s, ⟪b k, f.1⟫_ℂ • (⟨b k, hk_mem k⟩ : MGenLap2 hΩ_ne hΩ_bdd) := by
      ext1
      rw [Submodule.coe_sum]
      simp_rw [SetLike.val_smul]
      exact hf_sum
    conv_lhs => rw [hf_sub]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ map_smul _ _ _
  have hLHS_ae : (fun x ↦ (a₂ * (Δ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x : ℂ) +
        a₀ * (φ x : ℂ)) * f.1 x) =ᵐ[μ]
      fun x ↦ ∑ k ∈ s, ⟪b k, f.1⟫_ℂ * ((a₂ * (Δ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x : ℂ) +
        a₀ * (φ x : ℂ)) * b k x) := by
    have hsum_coe : (f.1 : EuclideanSpace ℝ (Fin 2) → ℂ) =ᵐ[μ]
        fun x ↦ ∑ k ∈ s, ⟪b k, f.1⟫_ℂ * b k x := by
      have h0 : (f.1 : EuclideanSpace ℝ (Fin 2) → ℂ) =ᵐ[μ]
          ((∑ k ∈ s, ⟪b k, f.1⟫_ℂ • b k : HGenLap2 Ω) : EuclideanSpace ℝ (Fin 2) → ℂ) := by
        conv_lhs => rw [hf_sum]
      have h1 : ((∑ k ∈ s, ⟪b k, f.1⟫_ℂ • b k : HGenLap2 Ω) :
            EuclideanSpace ℝ (Fin 2) → ℂ) =ᵐ[μ]
          fun x ↦ ∑ k ∈ s, ⟪b k, f.1⟫_ℂ * b k x := by
        induction s using Finset.induction with
        | empty =>
          simp only [Finset.sum_empty]
          filter_upwards [Lp.coeFn_zero ℂ 2 μ] with x hx
          simp only [hx, Pi.zero_apply]
        | @insert k s' hks ih =>
          rw [Finset.sum_insert hks]
          filter_upwards [Lp.coeFn_add (⟪b k, f.1⟫_ℂ • b k) (∑ j ∈ s', ⟪b j, f.1⟫_ℂ • b j),
            Lp.coeFn_smul ⟪b k, f.1⟫_ℂ (b k), ih] with x ha hs hi
          rw [ha, Pi.add_apply, hs, Pi.smul_apply, smul_eq_mul, hi, Finset.sum_insert hks]
      exact h0.trans h1
    filter_upwards [hsum_coe] with x hx
    rw [hx, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hRHS_ae : (fun x ↦ (φ x : ℂ) * genLap2OpOnCore hΩ_ne hΩ_bdd a₂ a₀ f x) =ᵐ[μ]
      fun x ↦ ∑ k ∈ s, ⟪b k, f.1⟫_ℂ *
        ((φ x : ℂ) * genLap2OpOnCore hΩ_ne hΩ_bdd a₂ a₀ ⟨b k, hk_mem k⟩ x) := by
    have hsum_coe : (genLap2OpOnCore hΩ_ne hΩ_bdd a₂ a₀ f :
          EuclideanSpace ℝ (Fin 2) → ℂ) =ᵐ[μ]
        fun x ↦ ∑ k ∈ s, ⟪b k, f.1⟫_ℂ *
          genLap2OpOnCore hΩ_ne hΩ_bdd a₂ a₀ ⟨b k, hk_mem k⟩ x := by
      have h0 : (genLap2OpOnCore hΩ_ne hΩ_bdd a₂ a₀ f : EuclideanSpace ℝ (Fin 2) → ℂ) =ᵐ[μ]
          ((∑ k ∈ s, ⟪b k, f.1⟫_ℂ •
              genLap2OpOnCore hΩ_ne hΩ_bdd a₂ a₀ ⟨b k, hk_mem k⟩ : HGenLap2 Ω) :
            EuclideanSpace ℝ (Fin 2) → ℂ) := by
        rw [hLf_sum]
      have h1 : ((∑ k ∈ s, ⟪b k, f.1⟫_ℂ •
            genLap2OpOnCore hΩ_ne hΩ_bdd a₂ a₀ ⟨b k, hk_mem k⟩ : HGenLap2 Ω) :
            EuclideanSpace ℝ (Fin 2) → ℂ) =ᵐ[μ]
          fun x ↦ ∑ k ∈ s, ⟪b k, f.1⟫_ℂ *
            genLap2OpOnCore hΩ_ne hΩ_bdd a₂ a₀ ⟨b k, hk_mem k⟩ x := by
        induction s using Finset.induction with
        | empty =>
          simp only [Finset.sum_empty]
          filter_upwards [Lp.coeFn_zero ℂ 2 μ] with x hx
          simp only [hx, Pi.zero_apply]
        | @insert k s' hks ih =>
          rw [Finset.sum_insert hks]
          filter_upwards [Lp.coeFn_add
              (⟪b k, f.1⟫_ℂ • genLap2OpOnCore hΩ_ne hΩ_bdd a₂ a₀ ⟨b k, hk_mem k⟩)
              (∑ j ∈ s', ⟪b j, f.1⟫_ℂ • genLap2OpOnCore hΩ_ne hΩ_bdd a₂ a₀ ⟨b j, hk_mem j⟩),
            Lp.coeFn_smul ⟪b k, f.1⟫_ℂ
              (genLap2OpOnCore hΩ_ne hΩ_bdd a₂ a₀ ⟨b k, hk_mem k⟩),
            ih] with x ha hs hi
          rw [ha, Pi.add_apply, hs, Pi.smul_apply, smul_eq_mul, hi, Finset.sum_insert hks]
      exact h0.trans h1
    filter_upwards [hsum_coe] with x hx
    rw [hx, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [integral_congr_ae hLHS_ae, integral_congr_ae hRHS_ae]
  conv_lhs =>
    rw [integral_finsetSum s fun k _ ↦
      (integrableOn_testFun_mul_lp hΩ_bdd hcomb_cont hcomb_bdd (b k)).const_mul _]
  conv_rhs =>
    rw [integral_finsetSum s (μ := μ) fun k _ ↦ by
      simpa using (integrableOn_testFun_mul_lp hΩ_bdd
        (Complex.continuous_ofReal.comp hφ_cd.continuous) hφ_bdd _).const_mul _]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_const_mul, integral_const_mul, hbasis_eq k]

private theorem genLap2Eig_props {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    {a₂ a₀ : ℂ} {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ < Real.pi / 2)
    (ha₂_ne : -a₂ ≠ 0) (ha₂ : -a₂ ∈ Complex.closedSector θ) (ha₀ : a₀ ∈ Complex.closedSector θ) :
    ∃ c₁ > 0, ∃ c₂ > 0,
      (∀ k : ℕ, genLap2Eig hΩ_ne hΩ_bdd a₂ a₀ k ∈ Complex.closedSector θ) ∧
      (∀ k : ℕ, 0 < ‖genLap2Eig hΩ_ne hΩ_bdd a₂ a₀ k‖) ∧
      Tendsto (fun k : ℕ ↦ ‖genLap2Eig hΩ_ne hΩ_bdd a₂ a₀ k‖) atTop atTop ∧
      (∀ k : ℕ, c₁ * (k + 1 : ℝ) ≤ (genLap2Eig hΩ_ne hΩ_bdd a₂ a₀ k).re ∧
        ‖genLap2Eig hΩ_ne hΩ_bdd a₂ a₀ k‖ ≤ c₂ * (k + 1 : ℝ)) := by
  obtain ⟨e₁, he₁, e₂, he₂, hweyl⟩ := genLap2_weyl_bounds hΩ_ne hΩ_bdd
  have h2 := (mem_closedSector_iff_tan hθ0 hθ).mp ha₂
  have h0 := (mem_closedSector_iff_tan hθ0 hθ).mp ha₀
  have hre_pos : 0 < (-a₂).re := by
    rcases eq_or_lt_of_le h2.1 with h | h
    · exact absurd (Complex.ext h.symm (abs_nonpos_iff.mp (by simpa [← h] using h2.2))) ha₂_ne
    · exact h
  have ha₂_norm : 0 < ‖a₂‖ := norm_pos_iff.mpr (neg_ne_zero.mp ha₂_ne)
  refine ⟨(-a₂).re * e₁, mul_pos hre_pos he₁, e₂ * ‖a₂‖ + ‖a₀‖,
    add_pos_of_pos_of_nonneg (mul_pos he₂ ha₂_norm) (norm_nonneg a₀), ?_, ?_, ?_, ?_⟩
  · intro k
    rw [mem_closedSector_iff_tan hθ0 hθ, genLap2Eig_def, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    simp only [mul_zero, sub_zero, zero_add]
    have hlam : 0 ≤ genLap2EigVal hΩ_ne hΩ_bdd k :=
      (mul_pos he₁ (by positivity : (0 : ℝ) < k + 1)).le.trans (hweyl k).1
    refine ⟨add_nonneg (mul_nonneg h2.1 hlam) h0.1, ?_⟩
    calc |(-a₂).im * genLap2EigVal hΩ_ne hΩ_bdd k + a₀.im|
        ≤ |(-a₂).im * genLap2EigVal hΩ_ne hΩ_bdd k| + |a₀.im| := abs_add_le _ _
      _ = |(-a₂).im| * genLap2EigVal hΩ_ne hΩ_bdd k + |a₀.im| := by
          rw [abs_mul, abs_of_nonneg hlam]
      _ ≤ Real.tan θ * (-a₂).re * genLap2EigVal hΩ_ne hΩ_bdd k + Real.tan θ * a₀.re :=
          add_le_add (mul_le_mul_of_nonneg_right h2.2 hlam) h0.2
      _ = Real.tan θ * ((-a₂).re * genLap2EigVal hΩ_ne hΩ_bdd k + a₀.re) := by ring
  · intro k
    have hk : (-a₂).re * e₁ * (k + 1 : ℝ) ≤ (genLap2Eig hΩ_ne hΩ_bdd a₂ a₀ k).re := by
      rw [genLap2Eig_def, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero]
      have h1 := mul_le_mul_of_nonneg_left (hweyl k).1 hre_pos.le
      linarith [h0.1]
    exact lt_of_lt_of_le (by positivity)
      (hk.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _)))
  · refine tendsto_atTop_mono (fun k ↦ (?_ : (-a₂).re * e₁ * (k + 1 : ℝ) ≤
        ‖genLap2Eig hΩ_ne hΩ_bdd a₂ a₀ k‖)) ?_
    · have hk : (-a₂).re * e₁ * (k + 1 : ℝ) ≤ (genLap2Eig hΩ_ne hΩ_bdd a₂ a₀ k).re := by
        rw [genLap2Eig_def, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          mul_zero, sub_zero]
        have h1 := mul_le_mul_of_nonneg_left (hweyl k).1 hre_pos.le
        linarith [h0.1]
      exact hk.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
    · exact (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop
        (mul_pos hre_pos he₁)
  · intro k
    have hre_ge : ((-a₂).re * e₁) * (k + 1 : ℝ) ≤ (genLap2Eig hΩ_ne hΩ_bdd a₂ a₀ k).re := by
      rw [genLap2Eig_def, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero]
      have h1 := mul_le_mul_of_nonneg_left (hweyl k).1 hre_pos.le
      linarith [h0.1]
    have hlam_nn : 0 ≤ genLap2EigVal hΩ_ne hΩ_bdd k :=
      (mul_pos he₁ (by positivity : (0 : ℝ) < k + 1)).le.trans (hweyl k).1
    have hnorm_le : ‖genLap2Eig hΩ_ne hΩ_bdd a₂ a₀ k‖ ≤ (e₂ * ‖a₂‖ + ‖a₀‖) * (k + 1 : ℝ) := by
      rw [genLap2Eig_def]
      calc ‖-a₂ * (genLap2EigVal hΩ_ne hΩ_bdd k : ℂ) + a₀‖
          ≤ ‖-a₂ * (genLap2EigVal hΩ_ne hΩ_bdd k : ℂ)‖ + ‖a₀‖ := norm_add_le _ _
        _ = ‖a₂‖ * genLap2EigVal hΩ_ne hΩ_bdd k + ‖a₀‖ := by
            rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hlam_nn]
        _ ≤ ‖a₂‖ * (e₂ * (k + 1 : ℝ)) + ‖a₀‖ * (k + 1 : ℝ) := by
            gcongr
            · exact (hweyl k).2
            · exact le_mul_of_one_le_right (norm_nonneg a₀) (by linarith)
        _ = (e₂ * ‖a₂‖ + ‖a₀‖) * (k + 1 : ℝ) := by ring
    exact ⟨hre_ge, hnorm_le⟩

private theorem genLap2Eig_tendsto {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    {a₂ a₀ : ℂ} {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ < Real.pi / 2)
    (ha₂_ne : -a₂ ≠ 0) (ha₂ : -a₂ ∈ Complex.closedSector θ) (ha₀ : a₀ ∈ Complex.closedSector θ) :
    Tendsto (fun k : ℕ ↦ ‖genLap2Eig hΩ_ne hΩ_bdd a₂ a₀ k‖) atTop atTop := by
  obtain ⟨_, _, _, _, _, _, htend, _⟩ := genLap2Eig_props hΩ_ne hΩ_bdd hθ0 hθ ha₂_ne ha₂ ha₀
  exact htend

/-- Under sectorial coefficient hypotheses `-a₂ ∈ closedSector θ \ {0}` and
`a₀ ∈ closedSector θ` (`0 ≤ θ < π/2`), the adjoint nullspace of $L = a_2 \Delta + a_0$ on any
nonempty bounded open domain $\Omega \subseteq \mathbb{E}^2$ is trivial:
$\mathrm{N}(L^\ast) = \{0\}$ (`main.tex` line 658). -/
theorem genLap2Nullspace_trivial {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    {a₂ a₀ : ℂ} {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ < Real.pi / 2)
    (ha₂_ne : -a₂ ≠ 0) (ha₂ : -a₂ ∈ Complex.closedSector θ) (ha₀ : a₀ ∈ Complex.closedSector θ)
    {g : HGenLap2 Ω} (hg : ∀ f : MGenLap2 hΩ_ne hΩ_bdd,
      ⟪g, genLap2OpOnCore hΩ_ne hΩ_bdd a₂ a₀ f⟫_ℂ = 0) : g = 0 := by
  obtain ⟨_, _, _, _, _, hpos, _, _⟩ := genLap2Eig_props hΩ_ne hΩ_bdd hθ0 hθ ha₂_ne ha₂ ha₀
  have hzero : ∀ k : ℕ, ⟪genLap2Basis hΩ_ne hΩ_bdd k, g⟫_ℂ = 0 := fun k ↦ by
    have hk_mem : genLap2Basis hΩ_ne hΩ_bdd k ∈ MGenLap2 hΩ_ne hΩ_bdd :=
      MGenLap2_def hΩ_ne hΩ_bdd ▸ Submodule.subset_span ⟨k, rfl⟩
    have h0 := hg ⟨genLap2Basis hΩ_ne hΩ_bdd k, hk_mem⟩
    rw [genLap2OpOnCore_basis hΩ_ne hΩ_bdd a₂ a₀ k hk_mem, inner_smul_right] at h0
    have hne : genLap2Eig hΩ_ne hΩ_bdd a₂ a₀ k ≠ 0 := norm_pos_iff.mp (hpos k)
    have hgk : ⟪g, genLap2Basis hΩ_ne hΩ_bdd k⟫_ℂ = 0 := (mul_eq_zero.mp h0).resolve_left hne
    rw [← inner_conj_symm, hgk, map_zero]
  exact (genLap2Basis hΩ_ne hΩ_bdd).repr.injective (by
    ext k; rw [(genLap2Basis hΩ_ne hΩ_bdd).repr_apply_apply, hzero k, map_zero]; rfl)

/-- Under sectorial coefficient hypotheses `-a₂ ∈ closedSector θ \ {0}` and
`a₀ ∈ closedSector θ` (`0 ≤ θ < π/2`), the range of $L = a_2 \Delta + a_0$ on `MGenLap2`
is dense in $L^2(\Omega; \mathbb{C})$: $\overline{\mathrm{R}(L)} = L^2(\Omega)$
(`main.tex` line 658). -/
theorem genLap2_dense_range {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    {a₂ a₀ : ℂ} {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ < Real.pi / 2)
    (ha₂_ne : -a₂ ≠ 0) (ha₂ : -a₂ ∈ Complex.closedSector θ) (ha₀ : a₀ ∈ Complex.closedSector θ) :
    Dense (LinearMap.range (genLap2OpOnCore hΩ_ne hΩ_bdd a₂ a₀) : Set (HGenLap2 Ω)) := by
  obtain ⟨_, _, _, _, _, hpos, _, _⟩ := genLap2Eig_props hΩ_ne hΩ_bdd hθ0 hθ ha₂_ne ha₂ ha₀
  have hsub : (MGenLap2 hΩ_ne hΩ_bdd : Set (HGenLap2 Ω)) ⊆
      (LinearMap.range (genLap2OpOnCore hΩ_ne hΩ_bdd a₂ a₀) : Set (HGenLap2 Ω)) := by
    intro x hx
    rw [MGenLap2_def] at hx
    change x ∈ LinearMap.range (genLap2OpOnCore hΩ_ne hΩ_bdd a₂ a₀)
    have hle : Submodule.span ℂ (Set.range (genLap2Basis hΩ_ne hΩ_bdd)) ≤
        LinearMap.range (genLap2OpOnCore hΩ_ne hΩ_bdd a₂ a₀) := by
      rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      have hk_mem : genLap2Basis hΩ_ne hΩ_bdd k ∈ MGenLap2 hΩ_ne hΩ_bdd :=
        MGenLap2_def hΩ_ne hΩ_bdd ▸ Submodule.subset_span ⟨k, rfl⟩
      have hne : genLap2Eig hΩ_ne hΩ_bdd a₂ a₀ k ≠ 0 := norm_pos_iff.mp (hpos k)
      refine ⟨(genLap2Eig hΩ_ne hΩ_bdd a₂ a₀ k)⁻¹ • ⟨genLap2Basis hΩ_ne hΩ_bdd k, hk_mem⟩, ?_⟩
      rw [map_smul, genLap2OpOnCore_basis hΩ_ne hΩ_bdd a₂ a₀ k hk_mem, smul_smul,
        inv_mul_cancel₀ hne, one_smul]
    exact hle hx
  exact (dense_MGenLap2 hΩ_ne hΩ_bdd).mono hsub

/-- Compact embedding $\mathfrak{H}_+ \subset\subset L^2(\Omega)$ for $L := a_2 \Delta + a_0$
on a general nonempty bounded open domain $\Omega \subseteq \mathbb{E}^2$. -/
noncomputable def genLap2EmbedOp {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    {a₂ a₀ : ℂ} {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ < Real.pi / 2)
    (ha₂_ne : -a₂ ≠ 0) (ha₂ : -a₂ ∈ Complex.closedSector θ) (ha₀ : a₀ ∈ Complex.closedSector θ) :
    HGenLap2 Ω →L[ℂ] HGenLap2 Ω :=
  (genLap2Basis hΩ_ne hΩ_bdd).repr.symm.toLinearIsometry.toContinuousLinearMap ∘L
    diagWeightOp (genLap2Eig hΩ_ne hΩ_bdd a₂ a₀)
      (genLap2Eig_tendsto hΩ_ne hΩ_bdd hθ0 hθ ha₂_ne ha₂ ha₀) ∘L
    (genLap2Basis hΩ_ne hΩ_bdd).repr.toLinearIsometry.toContinuousLinearMap

/-- Basis-coordinate evaluation of `genLap2EmbedOp`. -/
theorem genLap2EmbedOp_apply {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    {a₂ a₀ : ℂ} {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ < Real.pi / 2)
    (ha₂_ne : -a₂ ≠ 0) (ha₂ : -a₂ ∈ Complex.closedSector θ) (ha₀ : a₀ ∈ Complex.closedSector θ)
    (x : HGenLap2 Ω) (k : ℕ) :
    (genLap2Basis hΩ_ne hΩ_bdd).repr
        (genLap2EmbedOp hΩ_ne hΩ_bdd hθ0 hθ ha₂_ne ha₂ ha₀ x) k =
      ((‖genLap2Eig hΩ_ne hΩ_bdd a₂ a₀ k‖ ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        (genLap2Basis hΩ_ne hΩ_bdd).repr x k := by
  dsimp [genLap2EmbedOp]
  change (genLap2Basis hΩ_ne hΩ_bdd).repr ((genLap2Basis hΩ_ne hΩ_bdd).repr.symm
    (diagWeightOp (genLap2Eig hΩ_ne hΩ_bdd a₂ a₀)
      (genLap2Eig_tendsto hΩ_ne hΩ_bdd hθ0 hθ ha₂_ne ha₂ ha₀)
      ((genLap2Basis hΩ_ne hΩ_bdd).repr x))) k = _
  rw [(genLap2Basis hΩ_ne hΩ_bdd).repr.apply_symm_apply, diagWeightOp_apply]

/-- `genLap2EmbedOp` maps `MGenLap2` into itself. -/
theorem genLap2EmbedOp_mem {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (a₂ a₀ : ℂ) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ < Real.pi / 2)
    (ha₂_ne : -a₂ ≠ 0) (ha₂ : -a₂ ∈ Complex.closedSector θ) (ha₀ : a₀ ∈ Complex.closedSector θ)
    (f : MGenLap2 hΩ_ne hΩ_bdd) :
    genLap2EmbedOp hΩ_ne hΩ_bdd hθ0 hθ ha₂_ne ha₂ ha₀ f.1 ∈ MGenLap2 hΩ_ne hΩ_bdd := by
  have hmem : ∀ u : HGenLap2 Ω,
      u ∈ Submodule.span ℂ (Set.range (genLap2Basis hΩ_ne hΩ_bdd)) →
      u ∈ MGenLap2 hΩ_ne hΩ_bdd := fun u hu ↦ by
    rw [MGenLap2_def]; exact hu
  refine hmem _ ?_
  rw [gen_mem_span_range_basis_iff_finSupp]
  have hf_fin := (gen_mem_span_range_basis_iff_finSupp (genLap2Basis hΩ_ne hΩ_bdd) f.1).mp f.2
  rw [mem_finSuppSubmodule_iff] at hf_fin ⊢
  refine hf_fin.subset fun k hk ↦ ?_
  simp only [Function.mem_support, ne_eq] at hk ⊢
  intro hfk; apply hk
  rw [genLap2EmbedOp_apply, hfk, mul_zero]

/-- Densely defined differential operator $L := a_2 \Delta + a_0$ transported to
`MGenLap2 →ₗ[ℂ] HGenLap2 Ω` via `genLap2FormOp f = genLap2OpOnCore a₂ a₀ (genLap2EmbedOp f)`. -/
noncomputable def genLap2FormOp {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    {a₂ a₀ : ℂ} {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ < Real.pi / 2)
    (ha₂_ne : -a₂ ≠ 0) (ha₂ : -a₂ ∈ Complex.closedSector θ) (ha₀ : a₀ ∈ Complex.closedSector θ) :
    MGenLap2 hΩ_ne hΩ_bdd →ₗ[ℂ] HGenLap2 Ω where
  toFun f := genLap2OpOnCore hΩ_ne hΩ_bdd a₂ a₀
    ⟨genLap2EmbedOp hΩ_ne hΩ_bdd hθ0 hθ ha₂_ne ha₂ ha₀ f.1,
      genLap2EmbedOp_mem hΩ_ne hΩ_bdd a₂ a₀ hθ0 hθ ha₂_ne ha₂ ha₀ f⟩
  map_add' f g := by
    have h := (genLap2OpOnCore hΩ_ne hΩ_bdd a₂ a₀).map_add
      ⟨genLap2EmbedOp hΩ_ne hΩ_bdd hθ0 hθ ha₂_ne ha₂ ha₀ f.1,
        genLap2EmbedOp_mem hΩ_ne hΩ_bdd a₂ a₀ hθ0 hθ ha₂_ne ha₂ ha₀ f⟩
      ⟨genLap2EmbedOp hΩ_ne hΩ_bdd hθ0 hθ ha₂_ne ha₂ ha₀ g.1,
        genLap2EmbedOp_mem hΩ_ne hΩ_bdd a₂ a₀ hθ0 hθ ha₂_ne ha₂ ha₀ g⟩
    convert h using 2; ext1
    exact map_add (genLap2EmbedOp hΩ_ne hΩ_bdd hθ0 hθ ha₂_ne ha₂ ha₀) f.1 g.1
  map_smul' c f := by
    have h := (genLap2OpOnCore hΩ_ne hΩ_bdd a₂ a₀).map_smul c
      ⟨genLap2EmbedOp hΩ_ne hΩ_bdd hθ0 hθ ha₂_ne ha₂ ha₀ f.1,
        genLap2EmbedOp_mem hΩ_ne hΩ_bdd a₂ a₀ hθ0 hθ ha₂_ne ha₂ ha₀ f⟩
    convert h using 2; ext1
    exact map_smul (genLap2EmbedOp hΩ_ne hΩ_bdd hθ0 hθ ha₂_ne ha₂ ha₀) c f.1

/-- Action of `genLap2FormOp` via `genLap2OpOnCore` and `genLap2EmbedOp`. -/
theorem genLap2FormOp_apply {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    {a₂ a₀ : ℂ} {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ < Real.pi / 2)
    (ha₂_ne : -a₂ ≠ 0) (ha₂ : -a₂ ∈ Complex.closedSector θ) (ha₀ : a₀ ∈ Complex.closedSector θ)
    (f : MGenLap2 hΩ_ne hΩ_bdd) :
    genLap2FormOp hΩ_ne hΩ_bdd hθ0 hθ ha₂_ne ha₂ ha₀ f =
      genLap2OpOnCore hΩ_ne hΩ_bdd a₂ a₀
        ⟨genLap2EmbedOp hΩ_ne hΩ_bdd hθ0 hθ ha₂_ne ha₂ ha₀ f.1,
          genLap2EmbedOp_mem hΩ_ne hΩ_bdd a₂ a₀ hθ0 hθ ha₂_ne ha₂ ha₀ f⟩ := by rfl

/-- Verification of `(H1)` and `(H2)` for $L := a_2 \Delta + a_0$ on $L^2(\Omega)$
(`main.tex` lines 656--659). -/
theorem genLap2_satisfies_H1_H2 {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    {a₂ a₀ : ℂ} {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ < Real.pi / 2)
    (ha₂_ne : -a₂ ≠ 0) (ha₂ : -a₂ ∈ Complex.closedSector θ) (ha₀ : a₀ ∈ Complex.closedSector θ) :
    IsCompactEmbedding (genLap2EmbedOp hΩ_ne hΩ_bdd hθ0 hθ ha₂_ne ha₂ ha₀) ∧
      SatisfiesH2 (genLap2EmbedOp hΩ_ne hΩ_bdd hθ0 hθ ha₂_ne ha₂ ha₀)
        (genLap2FormOp hΩ_ne hΩ_bdd hθ0 hθ ha₂_ne ha₂ ha₀) 1 (Real.cos θ) := by
  obtain ⟨_, _, _, _, hsec, hpos, htend, _⟩ :=
    genLap2Eig_props hΩ_ne hΩ_bdd hθ0 hθ ha₂_ne ha₂ ha₀
  refine ⟨gen_isCompactEmbedding_conj (genLap2Basis hΩ_ne hΩ_bdd) hpos htend,
    gen_satisfiesH2_of_repr_diag (genLap2Basis hΩ_ne hΩ_bdd) hθ0 hθ hsec hpos htend rfl rfl
      (genLap2FormOp hΩ_ne hΩ_bdd hθ0 hθ ha₂_ne ha₂ ha₀) fun f ↦ ?_⟩
  ext k
  rw [(genLap2Basis hΩ_ne hΩ_bdd).repr_apply_apply]
  change ⟪genLap2Basis hΩ_ne hΩ_bdd k,
      genLap2OpOnCore hΩ_ne hΩ_bdd a₂ a₀
        ⟨genLap2EmbedOp hΩ_ne hΩ_bdd hθ0 hθ ha₂_ne ha₂ ha₀ f.1,
          genLap2EmbedOp_mem hΩ_ne hΩ_bdd a₂ a₀ hθ0 hθ ha₂_ne ha₂ ha₀ f⟩⟫_ℂ =
    diagWeightedOp (genLap2Eig hΩ_ne hΩ_bdd a₂ a₀)
      ⟨(genLap2Basis hΩ_ne hΩ_bdd).repr f.1, _⟩ k
  rw [genLap2OpOnCore_repr, diagWeightedOp_apply (genLap2Eig hΩ_ne hΩ_bdd a₂ a₀) htend,
    ← (genLap2Basis hΩ_ne hΩ_bdd).repr_apply_apply]
  have hrepr : (genLap2Basis hΩ_ne hΩ_bdd).repr
      (genLap2EmbedOp hΩ_ne hΩ_bdd hθ0 hθ ha₂_ne ha₂ ha₀ f.1) =
      diagWeightOp (genLap2Eig hΩ_ne hΩ_bdd a₂ a₀) htend
        ((genLap2Basis hΩ_ne hΩ_bdd).repr f.1) := by
    ext k
    rw [genLap2EmbedOp_apply, diagWeightOp_apply]
  rw [hrepr]

/-- **Section 3.4 general-domain 2D Laplacian application (`main.tex` lines 656--659, `μ = 1`)**:
for any nonempty bounded open domain $\Omega \subseteq \mathbb{E}^2$ (in particular any nonempty
smooth bounded domain), any sectorial coefficients $-a_2 \in \mathfrak{L}_0(\theta) \setminus \{0\}$
and $a_0 \in \mathfrak{L}_0(\theta)$ ($0 \le \theta < \pi/2$), and any $\kappa \in (0, 1)$ with
$\kappa\theta < \pi/2$, the form-theoretic inverse $R_L$ of $L := a_2 \Delta + a_0$ on $L^2(\Omega)$
belongs to the quasi-trace class $\mathfrak{S}^\star_1$ via Theorem 1
(`theorem1_memSchattenStar_of_twoSided`), and $\varphi(L) = \psi^\kappa(L)$ ($\xi = 1$) satisfies
$D_1(L) \subseteq D_1(\varphi)$ and
`logPowDeriv κ (phiFun 1 κ (genLap2Eig ... k)).re = o((k + 1)^{-κ})`. -/
theorem genLap2_theorem1_and_subtle_order {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    {a₂ a₀ : ℂ} {θ κ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ < Real.pi / 2)
    (ha₂_ne : -a₂ ≠ 0) (ha₂ : -a₂ ∈ Complex.closedSector θ) (ha₀ : a₀ ∈ Complex.closedSector θ)
    (hκ0 : 0 < κ) (hκ1 : κ < 1) (hκθ : 1 * κ * θ < Real.pi / 2) :
    let ι := genLap2EmbedOp hΩ_ne hΩ_bdd hθ0 hθ ha₂_ne ha₂ ha₀
    let L := genLap2FormOp hΩ_ne hΩ_bdd hθ0 hθ ha₂_ne ha₂ ha₀
    let hH2 := (genLap2_satisfies_H1_H2 hΩ_ne hΩ_bdd hθ0 hθ ha₂_ne ha₂ ha₀).2
    MemSchattenStar 1 (sectorialFormInv ι (dense_MGenLap2 hΩ_ne hΩ_bdd) L hH2) ∧
    (∀ f : lp (fun _ : ℕ ↦ ℂ) 2,
      Summable (fun n : ℕ ↦ ‖genLap2Eig hΩ_ne hΩ_bdd a₂ a₀ n * f n‖ ^ 2) →
        Summable (fun n : ℕ ↦ ‖phiFun 1 κ (genLap2Eig hΩ_ne hΩ_bdd a₂ a₀ n) * f n‖ ^ 2)) ∧
    ((fun n : ℕ ↦ logPowDeriv κ (phiFun 1 κ (genLap2Eig hΩ_ne hΩ_bdd a₂ a₀ n)).re) =o[atTop]
      (fun n : ℕ ↦ (n + 1 : ℝ) ^ (-κ))) := by
  intro ι L hH2
  have hH1 := (genLap2_satisfies_H1_H2 hΩ_ne hΩ_bdd hθ0 hθ ha₂_ne ha₂ ha₀).1
  obtain ⟨c₁, hc₁, c₂, hc₂, hsec, hpos, htend, hbd⟩ :=
    genLap2Eig_props hΩ_ne hΩ_bdd hθ0 hθ ha₂_ne ha₂ ha₀
  have hnorm_bd : ∀ k : ℕ, c₁ * (k + 1 : ℝ) ^ (1 / (1 : ℝ)) ≤
        ‖genLap2Eig hΩ_ne hΩ_bdd a₂ a₀ k‖ ∧
      ‖genLap2Eig hΩ_ne hΩ_bdd a₂ a₀ k‖ ≤ c₂ * (k + 1 : ℝ) ^ (1 / (1 : ℝ)) := fun k ↦ by
    rw [div_one, Real.rpow_one]
    exact ⟨(hbd k).1.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _)), (hbd k).2⟩
  have hord := subtle_normal_restriction_order (ξ := 1) (θ := θ) (κ := κ)
    (c₁ := c₁) (c₂ := c₂) zero_lt_one le_rfl hθ0 hθ hκ0 hκ1 hκθ hc₁ hc₂ hsec hnorm_bd
  let w₀ : ℕ → ℝ≥0 := fun k ↦ ⟨(k + 1 : ℝ) ^ (-(1 / 2 : ℝ)), by positivity⟩
  have hw₀_anti : Antitone w₀ := fun m n hmn ↦ NNReal.coe_le_coe.mp <|
    Real.rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
      (by norm_num)
  let d₀ := lp.ofAntitone ℂ hw₀_anti
  let D₀ := lp.diagonalCLM (p := 2) d₀
  let d₁ := diagWeightSeq (genLap2Eig hΩ_ne hΩ_bdd a₂ a₀) htend
  let D₁ := lp.diagonalCLM (p := 2) d₁
  have hm₁_bd : ∀ k : ℕ, ‖((‖genLap2Eig hΩ_ne hΩ_bdd a₂ a₀ k‖ ^ (-(1 / 2 : ℝ)) *
      (k + 1 : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ)‖ ≤ c₁ ^ (-(1 / 2 : ℝ)) := fun k ↦ by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hlo : c₁ * (k + 1 : ℝ) ≤ ‖genLap2Eig hΩ_ne hΩ_bdd a₂ a₀ k‖ := by
      simpa using (hnorm_bd k).1
    have hinv := Real.rpow_le_rpow_of_nonpos (by positivity) hlo (by norm_num : -(1 / 2 : ℝ) ≤ 0)
    rw [Real.mul_rpow hc₁.le (by positivity)] at hinv
    have hmul : (k + 1 : ℝ) ^ (-(1 / 2 : ℝ)) * (k + 1 : ℝ) ^ (1 / 2 : ℝ) = 1 := by
      rw [← Real.rpow_add (by positivity)]; norm_num
    calc ‖genLap2Eig hΩ_ne hΩ_bdd a₂ a₀ k‖ ^ (-(1 / 2 : ℝ)) * (k + 1 : ℝ) ^ (1 / 2 : ℝ)
        ≤ (c₁ ^ (-(1 / 2 : ℝ)) * (k + 1 : ℝ) ^ (-(1 / 2 : ℝ))) *
            (k + 1 : ℝ) ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_right hinv (by positivity)
      _ = c₁ ^ (-(1 / 2 : ℝ)) := by rw [mul_assoc, hmul, mul_one]
  let m₁ : lp (fun _ : ℕ ↦ ℂ) ∞ := ⟨_, memℓp_infty ⟨c₁ ^ (-(1 / 2 : ℝ)), by
    rintro _ ⟨k, rfl⟩; exact hm₁_bd k⟩⟩
  have hm₂_bd : ∀ k : ℕ, ‖((‖genLap2Eig hΩ_ne hΩ_bdd a₂ a₀ k‖ ^ (1 / 2 : ℝ) *
      (k + 1 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)‖ ≤ c₂ ^ (1 / 2 : ℝ) := fun k ↦ by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hhi : ‖genLap2Eig hΩ_ne hΩ_bdd a₂ a₀ k‖ ≤ c₂ * (k + 1 : ℝ) := by
      simpa using (hnorm_bd k).2
    have hpow := Real.rpow_le_rpow (norm_nonneg _) hhi (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [Real.mul_rpow hc₂.le (by positivity)] at hpow
    have hmul : (k + 1 : ℝ) ^ (1 / 2 : ℝ) * (k + 1 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 := by
      rw [← Real.rpow_add (by positivity)]; norm_num
    calc ‖genLap2Eig hΩ_ne hΩ_bdd a₂ a₀ k‖ ^ (1 / 2 : ℝ) * (k + 1 : ℝ) ^ (-(1 / 2 : ℝ))
        ≤ (c₂ ^ (1 / 2 : ℝ) * (k + 1 : ℝ) ^ (1 / 2 : ℝ)) *
            (k + 1 : ℝ) ^ (-(1 / 2 : ℝ)) := mul_le_mul_of_nonneg_right hpow (by positivity)
      _ = c₂ ^ (1 / 2 : ℝ) := by rw [mul_assoc, hmul, mul_one]
  let m₂ : lp (fun _ : ℕ ↦ ℂ) ∞ := ⟨_, memℓp_infty ⟨c₂ ^ (1 / 2 : ℝ), by
    rintro _ ⟨k, rfl⟩; exact hm₂_bd k⟩⟩
  have hmul_lp (a b : lp (fun _ : ℕ ↦ ℂ) ∞) (k : ℕ) : (a * b) k = a k * b k := rfl
  have hd₀_app (k : ℕ) : d₀ k = (((k + 1 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) :=
    lp.ofAntitone_apply ℂ hw₀_anti k
  have hd₁_app (k : ℕ) :
      d₁ k = ((‖genLap2Eig hΩ_ne hΩ_bdd a₂ a₀ k‖ ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) :=
    diagWeightSeq_apply _ _ k
  have hm₁_app (k : ℕ) : m₁ k = ((‖genLap2Eig hΩ_ne hΩ_bdd a₂ a₀ k‖ ^ (-(1 / 2 : ℝ)) *
      (k + 1 : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) := rfl
  have hm₂_app (k : ℕ) : m₂ k = ((‖genLap2Eig hΩ_ne hΩ_bdd a₂ a₀ k‖ ^ (1 / 2 : ℝ) *
      (k + 1 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := rfl
  have hm₁_mul : m₁ * d₀ = d₁ := lp.ext <| funext fun k ↦ by
    rw [hmul_lp, hm₁_app, hd₀_app, hd₁_app, ← Complex.ofReal_mul, mul_assoc,
      ← Real.rpow_add (by positivity)]
    norm_num
  have hm₂_mul : m₂ * d₁ = d₀ := lp.ext <| funext fun k ↦ by
    rw [hmul_lp, hm₂_app, hd₁_app, hd₀_app, ← Complex.ofReal_mul, mul_right_comm,
      ← Real.rpow_add (hpos k)]
    norm_num
  have hD₁_eq : D₁ = (lp.diagonalCLM (p := 2) m₁).comp D₀ := by
    rw [← lp.diagonalCLM_mul, hm₁_mul]
  have hD₀_eq : D₀ = (lp.diagonalCLM (p := 2) m₂).comp D₁ := by
    rw [← lp.diagonalCLM_mul, hm₂_mul]
  have hD₁_eq_w : diagWeightOp (genLap2Eig hΩ_ne hΩ_bdd a₂ a₀) htend = D₁ :=
    ContinuousLinearMap.ext fun x ↦ lp.ext <| funext fun k ↦ by
      rw [diagWeightOp_apply, lp.diagonalCLM_apply, diagWeightSeq_apply]
  have hι_sv : ∀ n : ℕ, (ι.singularValue n : ℝ) = (D₁.singularValue n : ℝ) := fun n ↦ by
    have hι_eq : ι = (genLap2Basis hΩ_ne hΩ_bdd).repr.symm.toLinearIsometry.toContinuousLinearMap ∘L
        D₁ ∘L (genLap2Basis hΩ_ne hΩ_bdd).repr.toLinearIsometry.toContinuousLinearMap := by
      rw [← hD₁_eq_w]; rfl
    rw [hι_eq, ContinuousLinearMap.singularValue_comp_linearIsometryEquiv D₁
      (genLap2Basis hΩ_ne hΩ_bdd).repr (genLap2Basis hΩ_ne hΩ_bdd).repr.symm]
  have hD₀_sv (n : ℕ) : (D₀.singularValue n : ℝ) = (n + 1 : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [lp.singularValue_diagonalCLM_ofAntitone hw₀_anti n]; rfl
  have hm₁_norm : ‖lp.diagonalCLM (p := 2) m₁‖ ≤ c₁ ^ (-(1 / 2 : ℝ)) :=
    (lp.norm_diagonalCLM m₁).le.trans (lp.norm_le_of_forall_le (by positivity) hm₁_bd)
  have hm₂_norm : ‖lp.diagonalCLM (p := 2) m₂‖ ≤ c₂ ^ (1 / 2 : ℝ) :=
    (lp.norm_diagonalCLM m₂).le.trans (lp.norm_le_of_forall_le (by positivity) hm₂_bd)
  have hRH_bd : ∃ r₁ > 0, ∃ r₂ > 0, ∀ n : ℕ,
      r₁ * (n + 1 : ℝ) ^ (-(1 : ℝ)) ≤
        ((realFormInv ι (dense_MGenLap2 hΩ_ne hΩ_bdd) L hH2).singularValue n : ℝ) ∧
      ((realFormInv ι (dense_MGenLap2 hΩ_ne hΩ_bdd) L hH2).singularValue n : ℝ) ≤
        r₂ * (n + 1 : ℝ) ^ (-(1 : ℝ)) := by
    refine ⟨1⁻¹ * c₂⁻¹, by positivity, (Real.cos θ)⁻¹ * c₁⁻¹, by
      have hcos := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hθ0], hθ⟩
      positivity, fun n ↦ ?_⟩
    obtain ⟨hlo_r, hhi_r⟩ :=
      singularValue_realFormInv_equiv hH1 (dense_MGenLap2 hΩ_ne hΩ_bdd) hH2 n
    have hD₁_ub : (ι.singularValue n : ℝ) ≤ c₁ ^ (-(1 / 2 : ℝ)) *
        (n + 1 : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [hι_sv n, hD₁_eq]
      have h1 : (((lp.diagonalCLM (p := 2) m₁).comp D₀).singularValue n : ℝ) ≤
          ‖lp.diagonalCLM (p := 2) m₁‖ * (D₀.singularValue n : ℝ) := by
        exact_mod_cast ContinuousLinearMap.singularValue_comp_le_left _ D₀ n
      exact h1.trans ((mul_le_mul_of_nonneg_right hm₁_norm (D₀.singularValue n).coe_nonneg).trans_eq
        (by rw [hD₀_sv n]))
    have hD₁_lb : c₂ ^ (-(1 / 2 : ℝ)) * (n + 1 : ℝ) ^ (-(1 / 2 : ℝ)) ≤
        (ι.singularValue n : ℝ) := by
      have h1 : (D₀.singularValue n : ℝ) ≤
          ‖lp.diagonalCLM (p := 2) m₂‖ * (D₁.singularValue n : ℝ) := by
        rw [hD₀_eq]
        exact_mod_cast ContinuousLinearMap.singularValue_comp_le_left _ D₁ n
      have h2 : (n + 1 : ℝ) ^ (-(1 / 2 : ℝ)) ≤
          c₂ ^ (1 / 2 : ℝ) * (ι.singularValue n : ℝ) := by
        rw [hι_sv n, ← hD₀_sv n]
        exact h1.trans (mul_le_mul_of_nonneg_right hm₂_norm (D₁.singularValue n).coe_nonneg)
      rw [show c₂ ^ (-(1 / 2 : ℝ)) = (c₂ ^ (1 / 2 : ℝ))⁻¹ from Real.rpow_neg hc₂.le _]
      exact (inv_mul_le_iff₀ (Real.rpow_pos_of_pos hc₂ _)).mpr h2
    have hsq_eq : ((n + 1 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = (n + 1 : ℝ) ^ (-(1 : ℝ)) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]; norm_num
    have hsq_c2 : (c₂ ^ (-(1 / 2 : ℝ))) ^ 2 = c₂⁻¹ := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hc₂.le]
      norm_num; exact Real.rpow_neg_one _
    have hsq_c1 : (c₁ ^ (-(1 / 2 : ℝ))) ^ 2 = c₁⁻¹ := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hc₁.le]
      norm_num; exact Real.rpow_neg_one _
    constructor
    · calc (1⁻¹ * c₂⁻¹) * (n + 1 : ℝ) ^ (-(1 : ℝ))
          = 1⁻¹ * ((c₂ ^ (-(1 / 2 : ℝ)) * (n + 1 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2) := by
            rw [mul_pow, hsq_c2, hsq_eq, mul_assoc]
        _ ≤ 1⁻¹ * (ι.singularValue n : ℝ) ^ 2 := by gcongr
        _ ≤ ((realFormInv ι (dense_MGenLap2 hΩ_ne hΩ_bdd) L hH2).singularValue n : ℝ) := hlo_r
    · calc ((realFormInv ι (dense_MGenLap2 hΩ_ne hΩ_bdd) L hH2).singularValue n : ℝ)
          ≤ (Real.cos θ)⁻¹ * (ι.singularValue n : ℝ) ^ 2 := hhi_r
        _ ≤ (Real.cos θ)⁻¹ * ((c₁ ^ (-(1 / 2 : ℝ)) * (n + 1 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2) := by
            have hcos := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hθ0], hθ⟩
            gcongr
        _ = ((Real.cos θ)⁻¹ * c₁⁻¹) * (n + 1 : ℝ) ^ (-(1 : ℝ)) := by
            rw [mul_pow, hsq_c1, hsq_eq]; ring
  have hT1 := theorem1_memSchattenStar_of_twoSided hH1 (dense_MGenLap2 hΩ_ne hΩ_bdd)
    hH2 zero_lt_one hRH_bd
  rw [div_one] at hT1
  exact ⟨hT1, hord.1, hord.2.1⟩

/-- Concrete non-vacuity witness instantiating `genLap2_theorem1_and_subtle_order` and
`genLap2Nullspace_trivial` on the non-rectangular smooth bounded unit disk
$\Omega = B(0, 1) \subset \mathbb{E}^2$ with non-real sectorial coefficients
$a_2 = -(1 + i)$ and $a_0 = 1$ ($\theta = \pi/4$, $\kappa = 1/2$). -/
theorem genLap2_unitBall_witness :
    let Ω : Opens (EuclideanSpace ℝ (Fin 2)) :=
      ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    let hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty :=
      Metric.nonempty_ball.mpr zero_lt_one
    let hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))) :=
      Metric.isBounded_ball
    let a₂ : ℂ := -(1 + Complex.I)
    let a₀ : ℂ := 1
    let θ : ℝ := Real.pi / 4
    let κ : ℝ := 1 / 2
    0 ≤ θ ∧ θ < Real.pi / 2 ∧ -a₂ ≠ 0 ∧
      -a₂ ∈ Complex.closedSector θ ∧ a₀ ∈ Complex.closedSector θ ∧
      0 < κ ∧ κ < 1 ∧ 1 * κ * θ < Real.pi / 2 ∧
      ∃ (hθ0 : 0 ≤ θ) (hθ : θ < Real.pi / 2) (ha₂_ne : -a₂ ≠ 0)
        (ha₂ : -a₂ ∈ Complex.closedSector θ) (ha₀ : a₀ ∈ Complex.closedSector θ),
        (∀ g : HGenLap2 Ω,
          (∀ f : MGenLap2 hΩ_ne hΩ_bdd,
            ⟪g, genLap2OpOnCore hΩ_ne hΩ_bdd a₂ a₀ f⟫_ℂ = 0) → g = 0) ∧
        Dense (LinearMap.range (genLap2OpOnCore hΩ_ne hΩ_bdd a₂ a₀) : Set (HGenLap2 Ω)) ∧
        (let ι := genLap2EmbedOp hΩ_ne hΩ_bdd hθ0 hθ ha₂_ne ha₂ ha₀
         let L := genLap2FormOp hΩ_ne hΩ_bdd hθ0 hθ ha₂_ne ha₂ ha₀
         let hH2 := (genLap2_satisfies_H1_H2 hΩ_ne hΩ_bdd hθ0 hθ ha₂_ne ha₂ ha₀).2
         MemSchattenStar 1 (sectorialFormInv ι (dense_MGenLap2 hΩ_ne hΩ_bdd) L hH2) ∧
         ((fun n : ℕ ↦ logPowDeriv κ (phiFun 1 κ (genLap2Eig hΩ_ne hΩ_bdd a₂ a₀ n)).re) =o[atTop]
           (fun n : ℕ ↦ (n + 1 : ℝ) ^ (-κ)))) := by
  intro Ω hΩ_ne hΩ_bdd a₂ a₀ θ κ
  have hθ0 : 0 ≤ θ := by dsimp [θ]; positivity
  have hθ : θ < Real.pi / 2 := by dsimp [θ]; linarith [Real.pi_pos]
  have ha₂_ne : -a₂ ≠ 0 := by
    dsimp [a₂]; rw [neg_neg]; intro h
    have := congrArg Complex.re h; simp at this
  have ha₂ : -a₂ ∈ Complex.closedSector θ := by
    rw [mem_closedSector_iff_tan hθ0 hθ]
    dsimp [a₂, θ]; rw [neg_neg]; simp [Real.tan_pi_div_four]
  have ha₀ : a₀ ∈ Complex.closedSector θ := by
    rw [mem_closedSector_iff_tan hθ0 hθ]
    dsimp [a₀, θ]; simp [Real.tan_pi_div_four]
  have hκ0 : (0 : ℝ) < κ := by dsimp [κ]; norm_num
  have hκ1 : κ < 1 := by dsimp [κ]; norm_num
  have hκθ : 1 * κ * θ < Real.pi / 2 := by dsimp [κ, θ]; linarith [Real.pi_pos]
  refine ⟨hθ0, hθ, ha₂_ne, ha₂, ha₀, hκ0, hκ1, hκθ,
    hθ0, hθ, ha₂_ne, ha₂, ha₀,
    fun g hg ↦ genLap2Nullspace_trivial hΩ_ne hΩ_bdd hθ0 hθ ha₂_ne ha₂ ha₀ hg,
    genLap2_dense_range hΩ_ne hΩ_bdd hθ0 hθ ha₂_ne ha₂ ha₀, ?_⟩
  have hmain := genLap2_theorem1_and_subtle_order hΩ_ne hΩ_bdd hθ0 hθ ha₂_ne ha₂ ha₀
    hκ0 hκ1 hκθ
  exact ⟨hmain.1, hmain.2.2⟩

end GeneralDirichletLaplacian2D

end

end Papers.arxiv_2303_11627
