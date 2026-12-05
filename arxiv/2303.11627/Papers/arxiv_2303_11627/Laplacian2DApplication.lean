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
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.L2Space
public import Papers.arxiv_2303_11627.AbelLidskii
public import Papers.arxiv_2303_11627.ExamplesAndErrata
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Map
import TauCeti.Analysis.InnerProductSpace.L2.Product
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Diagonal
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Isometry
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv

/-!
# Section 3.4 Two-Dimensional Dirichlet Operator `L := a₂Δ + a₀` (`μ = 1`)

Formalizes the concrete 2D Dirichlet differential operator `L := a₂Δ + a₀` on
$\Omega = (0, \pi) \times (0, \pi) \subset \mathbb{E}^2$ (`main.tex` lines 656--659, `μ = 1`)
from M. V. Kukushkin, *Schatten-von Neumann classes with more subtle asymptotics than one of the
power type* (`arXiv:2303.11627v1`), under standard Lean axioms on canonical `Mathlib`, `TauCeti`,
and `PaperLib` carriers.

## Main declarations

- `rectDomain2`, `H_Lap2`, `dirichletSin2D`, `dirichletSin2D_boundary_and_laplacian`: 2D square
  domain, $L^2(\Omega)$, and Dirichlet sine eigenfunctions solving $-\Delta e_{m,n} = \lambda_{m,n}
  e_{m,n}$.
- `dirichletSin2DBasis`, `lap2PairEquiv`, `lapEig2D_mono`, `lapEig2D_weyl_bounds`: complete
  orthonormal basis of $L^2(\Omega)$ ordered by non-decreasing Dirichlet eigenvalue with exact
  2D Weyl law $k + 1 \le \lambda_k(-\Delta) \le 8(k + 1)$.
- `M_Lap2`, `dense_M_Lap2`, `lap2OpOnCore`, `lap2OpOnCore_ae_eq`, `lap2Nullspace_trivial`:
  explicit differential operator $L = a_2 \Delta + a_0$ on the smooth core $\mathfrak{M}_\Delta$
  and proof that $\mathrm{N}(L^\ast) = \{0\}$ under sectorial coefficient hypotheses
  (`-a₂ ∈ closedSector θ \ {0}`, `a₀ ∈ closedSector θ`).
- `lap2EmbedOp`, `lap2FormOp`, `lap2_satisfies_H1_H2`, `lap2_theorem1_and_subtle_order`:
  verification of `(H1)` and `(H2)`, Theorem 1 membership $R_L \in \mathfrak{S}^\star_1$, and
  subtle $\varphi(L)$ order (`logPowDeriv` decay).
- `erratum_L658_laplacian_nullspace`: counterexample showing $\mathrm{N}(L^\ast) \ne \{0\}$ for
  constant coefficients $a_2 = 1 \ne 0$, $a_0 = 2$ when $-a_0/a_2$ hits a Dirichlet eigenvalue.
-/

open scoped InnerProductSpace NNReal ENNReal ComplexStarModule
open Filter Laplacian MeasureTheory Set Topology

namespace Papers.arxiv_2303_11627

public section

private theorem dense_span_hilbertBasis {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (b : HilbertBasis ι ℂ H) :
    Dense (Submodule.span ℂ (Set.range b) : Set H) := fun y ↦ by
  change y ∈ (Submodule.span ℂ (Set.range b)).topologicalClosure
  rw [b.dense_span]
  trivial

private theorem span_coeff_support_finite {ι H : Type*} [NormedAddCommGroup H]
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

private theorem mem_span_range_basis_iff_finSupp {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (b : HilbertBasis ℕ ℂ E) (x : E) :
    x ∈ Submodule.span ℂ (Set.range b) ↔ b.repr x ∈ finSuppSubmodule := by
  rw [mem_finSuppSubmodule_iff]
  have hsupp : Function.support (b.repr x : ℕ → ℂ) =
      Function.support (fun i : ℕ ↦ ⟪b i, x⟫_ℂ) := by
    ext i; simp [b.repr_apply_apply]
  constructor
  · intro hx; rw [hsupp]; exact span_coeff_support_finite b b.orthonormal hx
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

private theorem isCompactOperator_conj {E : Type*} [NormedAddCommGroup E]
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

private theorem isCompactEmbedding_conj {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (b : HilbertBasis ℕ ℂ E) {φv : ℕ → ℂ} (hφ_pos : ∀ n, 0 < ‖φv n‖)
    (hφ_tend : Tendsto (fun n ↦ ‖φv n‖) atTop atTop) :
    IsCompactEmbedding (b.repr.symm.toLinearIsometry.toContinuousLinearMap ∘L
      diagWeightOp φv hφ_tend ∘L b.repr.toLinearIsometry.toContinuousLinearMap) := by
  obtain ⟨hinj, hdense, hcomp⟩ :=
    isCompactEmbedding_iff.mp (isCompactEmbedding_diagWeightOp hφ_pos hφ_tend)
  refine isCompactEmbedding_iff.mpr ⟨fun f g hfg ↦ b.repr.injective (hinj (b.repr.symm.injective
    hfg)), fun y ↦ ?_, isCompactOperator_conj b hcomp⟩
  rw [Metric.mem_closure_iff]; intro ε hε
  obtain ⟨z, ⟨w, hw⟩, hdist⟩ := Metric.mem_closure_iff.mp (hdense (b.repr y)) ε hε
  refine ⟨b.repr.symm z, ⟨b.repr.symm w, ?_⟩, ?_⟩
  · change b.repr.symm (diagWeightOp φv hφ_tend (b.repr (b.repr.symm w))) = b.repr.symm z
    rw [b.repr.apply_symm_apply, hw]
  · rw [← b.repr.dist_map, b.repr.apply_symm_apply]
    exact hdist

private theorem satisfiesH2_of_repr_diag {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (b : HilbertBasis ℕ ℂ E) {φv : ℕ → ℂ} {ψ : ℝ} (hψ0 : 0 ≤ ψ)
    (hψ : ψ < Real.pi / 2) (hsec : ∀ n, φv n ∈ Complex.closedSector ψ)
    (hφ_pos : ∀ n, 0 < ‖φv n‖) (hφ_tend : Tendsto (fun n ↦ ‖φv n‖) atTop atTop)
    {ι : E →L[ℂ] E} (hι_eq : ι = b.repr.symm.toLinearIsometry.toContinuousLinearMap ∘L
      diagWeightOp φv hφ_tend ∘L b.repr.toLinearIsometry.toContinuousLinearMap)
    {M : Submodule ℂ E} (hM_eq : M = Submodule.span ℂ (Set.range b))
    (L : M →ₗ[ℂ] E) (hL_eq : ∀ (f : M),
      b.repr (L f) = diagWeightedOp φv ⟨b.repr f.1,
        (mem_span_range_basis_iff_finSupp b f.1).mp (hM_eq ▸ f.2)⟩) :
    SatisfiesH2 ι L 1 (Real.cos ψ) := by
  obtain ⟨hC1, hC2, hbd, hcoer⟩ :=
    satisfiesH2_iff.mp (satisfiesH2_diagWeightedOp hψ0 hψ hsec hφ_pos hφ_tend)
  refine satisfiesH2_iff.mpr ⟨hC1, hC2, fun f g ↦ ?_, fun f ↦ ?_⟩
  · let f' : finSuppSubmodule := ⟨b.repr f.1,
      (mem_span_range_basis_iff_finSupp b f.1).mp (hM_eq ▸ f.2)⟩
    let g' : finSuppSubmodule := ⟨b.repr g.1,
      (mem_span_range_basis_iff_finSupp b g.1).mp (hM_eq ▸ g.2)⟩
    have hιg : b.repr (ι g.1) = diagWeightOp φv hφ_tend g'.1 := by rw [hι_eq]; simp [g']
    rw [← b.repr.inner_map_map, hιg, hL_eq f, ← b.repr.norm_map f.1, ← b.repr.norm_map g.1]
    exact hbd f' g'
  · let f' : finSuppSubmodule := ⟨b.repr f.1,
      (mem_span_range_basis_iff_finSupp b f.1).mp (hM_eq ▸ f.2)⟩
    have hιf : b.repr (ι f.1) = diagWeightOp φv hφ_tend f'.1 := by rw [hι_eq]; simp [f']
    rw [← b.repr.inner_map_map, hιf, hL_eq f, ← b.repr.norm_map f.1]
    exact hcoer f'

section DirichletLaplacian2D

/-- Open square domain $\Omega = (0, \pi) \times (0, \pi) \subset \mathbb{E}^2$. -/
def rectDomain2 : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Ioo 0 Real.pi ∧ x 1 ∈ Ioo 0 Real.pi}

/-- Unfolding lemma for `rectDomain2`. -/
theorem mem_rectDomain2_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ rectDomain2 ↔ x 0 ∈ Ioo 0 Real.pi ∧ x 1 ∈ Ioo 0 Real.pi := by rfl

/-- Ambient Hilbert space $L^2(\Omega)$ for the 2D Dirichlet operator $L := a_2 \Delta + a_0$. -/
abbrev H_Lap2 : Type :=
  MeasureTheory.Lp ℂ 2 (MeasureTheory.volume.restrict rectDomain2)

/-- Orthonormal 2D Dirichlet sine eigenfunctions $e_{m,n}(x) = e_m(x_0) e_n(x_1)$ on $\Omega$. -/
noncomputable def dirichletSin2D (m n : ℕ) (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  dirichletSin m (x 0) * dirichletSin n (x 1)

/-- Natural-valued eigenvalues $(m + 1)^2 + (n + 1)^2$ of $-\Delta$ on $(0, \pi)^2$. -/
def lapEig2DNat (p : ℕ × ℕ) : ℕ := (p.1 + 1) ^ 2 + (p.2 + 1) ^ 2

/-- Real-valued eigenvalues $\lambda_{m,n} = (m + 1)^2 + (n + 1)^2$ of $-\Delta$ on $\Omega$. -/
def lapEig2D (p : ℕ × ℕ) : ℝ := (lapEig2DNat p : ℝ)

private theorem contDiff_dirichletSin (m : ℕ) : ContDiff ℝ 2 (dirichletSin m) := by
  rw [show dirichletSin m = fun t : ℝ ↦
      Complex.ofRealCLM (Real.sqrt (2 / Real.pi) * Real.sin ((m + 1 : ℝ) * t)) from
    funext fun t ↦ dirichletSin_def m t]
  exact Complex.ofRealCLM.contDiff.comp
    (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)))

private theorem contDiff_dirichletSin2D (m n : ℕ) : ContDiff ℝ 2 (dirichletSin2D m n) :=
  ((contDiff_dirichletSin m).comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).mul
    ((contDiff_dirichletSin n).comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff)

private theorem dirichletSin_hasDerivAt' (m : ℕ) (t : ℝ) :
    HasDerivAt (dirichletSin m)
      ((Real.sqrt (2 / Real.pi) * (m + 1 : ℝ) * Real.cos ((m + 1 : ℝ) * t) : ℝ) : ℂ) t := by
  rw [show dirichletSin m = fun y : ℝ ↦
      ((Real.sqrt (2 / Real.pi) * Real.sin ((m + 1 : ℝ) * y) : ℝ) : ℂ) from
    funext fun y ↦ dirichletSin_def m y]
  exact (((Real.hasDerivAt_sin ((m + 1 : ℝ) * t)).comp t
    (by simpa using (hasDerivAt_id t).const_mul (m + 1 : ℝ))).const_mul
    (Real.sqrt (2 / Real.pi))).congr_deriv (by ring) |>.ofReal_comp

private theorem deriv_dirichletSin_hasDerivAt' (m : ℕ) (t : ℝ) :
    HasDerivAt (deriv (dirichletSin m))
      (-(((m + 1 : ℝ) ^ 2 : ℝ) : ℂ) * dirichletSin m t) t := by
  rw [show deriv (dirichletSin m) = fun y : ℝ ↦
      ((Real.sqrt (2 / Real.pi) * (m + 1 : ℝ) * Real.cos ((m + 1 : ℝ) * y) : ℝ) : ℂ) from
    funext fun y ↦ (dirichletSin_hasDerivAt' m y).deriv]
  have hr := (((Real.hasDerivAt_cos ((m + 1 : ℝ) * t)).comp t
    (by simpa using (hasDerivAt_id t).const_mul (m + 1 : ℝ))).const_mul
    (Real.sqrt (2 / Real.pi) * (m + 1 : ℝ))).ofReal_comp
  refine hr.congr_deriv ?_; rw [dirichletSin_def]; push_cast; ring

/-- Boundary vanishing, $C^2$-regularity, and Laplacian eigenfunction identity
$-\Delta e_{m,n} = ((m + 1)^2 + (n + 1)^2) e_{m,n}$ on $\mathbb{E}^2$ (`main.tex` line 657). -/
theorem dirichletSin2D_boundary_and_laplacian (m n : ℕ) :
    (∀ x : EuclideanSpace ℝ (Fin 2),
      x 0 = 0 ∨ x 0 = Real.pi ∨ x 1 = 0 ∨ x 1 = Real.pi → dirichletSin2D m n x = 0) ∧
      ContDiff ℝ 2 (dirichletSin2D m n) ∧
      ∀ x : EuclideanSpace ℝ (Fin 2),
        -Δ (dirichletSin2D m n) x = (lapEig2D (m, n) : ℂ) * dirichletSin2D m n x := by
  refine ⟨fun x hx ↦ ?_, contDiff_dirichletSin2D m n, fun x ↦ ?_⟩
  · have hm := dirichletSin_boundary_and_ode m; have hn := dirichletSin_boundary_and_ode n
    rcases hx with h | h | h | h
    · simp [dirichletSin2D, h, hm.1]
    · simp [dirichletSin2D, h, hm.2.1]
    · simp [dirichletSin2D, h, hn.1]
    · simp [dirichletSin2D, h, hn.2.1]
  · let u := dirichletSin m; let v := dirichletSin n
    let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
    let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
    have hfd_u (z : EuclideanSpace ℝ (Fin 2)) :
        HasFDerivAt (fun y ↦ u (y 0))
          (ContinuousLinearMap.toSpanSingleton ℝ (deriv u (z 0)) ∘L p0) z :=
      ((dirichletSin_hasDerivAt' m (z 0)).deriv ▸
        (dirichletSin_hasDerivAt' m (z 0))).hasFDerivAt.comp z p0.hasFDerivAt
    have hfd_v (z : EuclideanSpace ℝ (Fin 2)) :
        HasFDerivAt (fun y ↦ v (y 1))
          (ContinuousLinearMap.toSpanSingleton ℝ (deriv v (z 1)) ∘L p1) z :=
      ((dirichletSin_hasDerivAt' n (z 1)).deriv ▸
        (dirichletSin_hasDerivAt' n (z 1))).hasFDerivAt.comp z p1.hasFDerivAt
    have hfderiv_uv (z : EuclideanSpace ℝ (Fin 2)) :
        fderiv ℝ (dirichletSin2D m n) z =
          u (z 0) • (ContinuousLinearMap.toSpanSingleton ℝ (deriv v (z 1)) ∘L p1) +
            v (z 1) • (ContinuousLinearMap.toSpanSingleton ℝ (deriv u (z 0)) ∘L p0) :=
      ((hfd_u z).mul (hfd_v z)).fderiv
    let b := EuclideanSpace.basisFun (Fin 2) ℝ
    have hdiff2 : DifferentiableAt ℝ (fderiv ℝ (dirichletSin2D m n)) x :=
      ((contDiff_dirichletSin2D m n).fderiv_right (m := 1) le_rfl).differentiable
        (by decide) x
    rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hdiff2, Fin.sum_univ_two]
    have hb00 : p0 (b 0) = 1 := by simp [p0, b, EuclideanSpace.basisFun_apply]
    have hb10 : p1 (b 0) = 0 := by simp [p1, b, EuclideanSpace.basisFun_apply]
    have hb01 : p0 (b 1) = 0 := by simp [p0, b, EuclideanSpace.basisFun_apply]
    have hb11 : p1 (b 1) = 1 := by simp [p1, b, EuclideanSpace.basisFun_apply]
    have hdir0 : (fun y ↦ fderiv ℝ (dirichletSin2D m n) y (b 0)) =
        fun y ↦ v (y 1) * deriv u (y 0) := funext fun y ↦ by
      rw [hfderiv_uv y]; simp [hb00, hb10, mul_comm]
    have hdir1 : (fun y ↦ fderiv ℝ (dirichletSin2D m n) y (b 1)) =
        fun y ↦ u (y 0) * deriv v (y 1) := funext fun y ↦ by
      rw [hfderiv_uv y]; simp [hb01, hb11, mul_comm]
    have hfd_du (z : EuclideanSpace ℝ (Fin 2)) :
        HasFDerivAt (fun y ↦ deriv u (y 0))
          (ContinuousLinearMap.toSpanSingleton ℝ
            (-(((m + 1 : ℝ) ^ 2 : ℝ) : ℂ) * u (z 0)) ∘L p0) z := by
      change HasFDerivAt ((deriv (dirichletSin m)) ∘ p0) _ z
      exact (deriv_dirichletSin_hasDerivAt' m (z 0)).hasFDerivAt.comp z p0.hasFDerivAt
    have hfd_dv (z : EuclideanSpace ℝ (Fin 2)) :
        HasFDerivAt (fun y ↦ deriv v (y 1))
          (ContinuousLinearMap.toSpanSingleton ℝ
            (-(((n + 1 : ℝ) ^ 2 : ℝ) : ℂ) * v (z 1)) ∘L p1) z := by
      change HasFDerivAt ((deriv (dirichletSin n)) ∘ p1) _ z
      exact (deriv_dirichletSin_hasDerivAt' n (z 1)).hasFDerivAt.comp z p1.hasFDerivAt
    have hterm0 : fderiv ℝ (fun y ↦ fderiv ℝ (dirichletSin2D m n) y (b 0)) x (b 0) =
        v (x 1) * (-(((m + 1 : ℝ) ^ 2 : ℝ) : ℂ) * u (x 0)) := by
      have hf := ((hfd_v x).mul (hfd_du x)).fderiv
      rw [hdir0]; change (fderiv ℝ ((fun y ↦ v (y 1)) * (fun y ↦ deriv u (y 0))) x) (b 0) = _
      rw [hf]; simp [hb00, hb10, mul_comm]
    have hterm1 : fderiv ℝ (fun y ↦ fderiv ℝ (dirichletSin2D m n) y (b 1)) x (b 1) =
        u (x 0) * (-(((n + 1 : ℝ) ^ 2 : ℝ) : ℂ) * v (x 1)) := by
      have hf := ((hfd_u x).mul (hfd_dv x)).fderiv
      rw [hdir1]; change (fderiv ℝ ((fun y ↦ u (y 0)) * (fun y ↦ deriv v (y 1))) x) (b 1) = _
      rw [hf]; simp [hb01, hb11, mul_comm]
    rw [hterm0, hterm1]
    change -(v (x 1) * (-(((m + 1 : ℝ) ^ 2 : ℝ) : ℂ) * u (x 0)) +
        u (x 0) * (-(((n + 1 : ℝ) ^ 2 : ℝ) : ℂ) * v (x 1))) =
      ((lapEig2D (m, n) : ℝ) : ℂ) * (u (x 0) * v (x 1))
    rw [lapEig2D, lapEig2DNat]; push_cast; ring

private noncomputable def e2D : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

private theorem hmp_e2D : MeasurePreserving e2D (volume.restrict rectDomain2)
    ((volume.restrict (Ioo (0 : ℝ) Real.pi)).prod (volume.restrict (Ioo (0 : ℝ) Real.pi))) := by
  have h1 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)
  have h2 : MeasurePreserving MeasurableEquiv.finTwoArrow
      (volume : Measure (Fin 2 → ℝ)) (volume.prod volume) :=
    MeasureTheory.measurePreserving_finTwoArrow (volume : Measure ℝ)
  rw [Measure.prod_restrict]
  exact (h2.comp h1).restrict_preimage_emb e2D.measurableEmbedding
    (Ioo (0 : ℝ) Real.pi ×ˢ Ioo (0 : ℝ) Real.pi)

private theorem isFiniteMeasure_rectDomain2 : IsFiniteMeasure (volume.restrict rectDomain2) := by
  refine ⟨?_⟩; rw [Measure.restrict_apply_univ]
  have h1 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)
  have h2 : MeasurePreserving MeasurableEquiv.finTwoArrow
      (volume : Measure (Fin 2 → ℝ)) (volume.prod volume) :=
    MeasureTheory.measurePreserving_finTwoArrow (volume : Measure ℝ)
  have hmeas : MeasurableSet (Ioo (0 : ℝ) Real.pi ×ˢ Ioo (0 : ℝ) Real.pi) :=
    measurableSet_Ioo.prod measurableSet_Ioo
  calc volume rectDomain2 = volume (e2D ⁻¹' (Ioo 0 Real.pi ×ˢ Ioo 0 Real.pi)) := rfl
    _ = (volume.prod volume) (Ioo 0 Real.pi ×ˢ Ioo 0 Real.pi) :=
        (h2.comp h1).measure_preimage hmeas.nullMeasurableSet
    _ = volume (Ioo (0 : ℝ) Real.pi) * volume (Ioo (0 : ℝ) Real.pi) := Measure.prod_prod _ _
    _ < ⊤ := by
        rw [Real.volume_Ioo]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

private theorem memLp_dirichletSin2D (m n : ℕ) :
    MemLp (dirichletSin2D m n) 2 (volume.restrict rectDomain2) := by
  have := isFiniteMeasure_rectDomain2
  refine MemLp.of_bound (contDiff_dirichletSin2D m n).continuous.aestronglyMeasurable
    (Real.sqrt (2 / Real.pi) * Real.sqrt (2 / Real.pi)) (ae_of_all _ fun x ↦ ?_)
  rw [dirichletSin2D, norm_mul, dirichletSin_def, dirichletSin_def,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul (mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.abs_sin_le_one _))
    (mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.abs_sin_le_one _))
    (by positivity) (Real.sqrt_nonneg _)

/-- The 2D Dirichlet eigenfunction $e_{m,n}$ regarded as an element of `H_Lap2`. -/
noncomputable def dirichletSin2DLp (m n : ℕ) : H_Lap2 :=
  (memLp_dirichletSin2D m n).toLp (dirichletSin2D m n)

private theorem coeFn_dirichletSin2DLp (m n : ℕ) :
    (dirichletSin2DLp m n : EuclideanSpace ℝ (Fin 2) → ℂ) =ᵐ[volume.restrict rectDomain2]
      dirichletSin2D m n :=
  MemLp.coeFn_toLp (memLp_dirichletSin2D m n)

private noncomputable def lap2ProdEquiv :
    Lp ℂ 2 ((volume.restrict (Ioo (0 : ℝ) Real.pi)).prod
      (volume.restrict (Ioo (0 : ℝ) Real.pi))) ≃ₗᵢ[ℂ] H_Lap2 :=
  Lp.compMeasurePreservingₗᵢEquiv ℂ hmp_e2D (hmp_e2D.symm e2D) (ae_of_all _ e2D.apply_symm_apply)

/-- Complete orthonormal `HilbertBasis` of $L^2((0, \pi)^2)$ formed by `{dirichletSin2DLp m n}`. -/
noncomputable def dirichletSin2DBasis : HilbertBasis (ℕ × ℕ) ℂ H_Lap2 :=
  (HilbertBasis.prod dirichletSinBasis dirichletSinBasis).mapₗᵢ lap2ProdEquiv

private theorem dirichletSin2DBasis_eq (p : ℕ × ℕ) :
    dirichletSin2DBasis p = dirichletSin2DLp p.1 p.2 := by
  have hp := HilbertBasis.coeFn_prod dirichletSinBasis dirichletSinBasis p
  rw [coe_dirichletSinBasis] at hp
  have h1 := (Measure.quasiMeasurePreserving_fst (μ := volume.restrict (Ioo (0 : ℝ) Real.pi))
    (ν := volume.restrict (Ioo (0 : ℝ) Real.pi))).ae (coeFn_dirichletSinLp p.1)
  have h2 := (Measure.quasiMeasurePreserving_snd (μ := volume.restrict (Ioo (0 : ℝ) Real.pi))
    (ν := volume.restrict (Ioo (0 : ℝ) Real.pi))).ae (coeFn_dirichletSinLp p.2)
  have hae_prod :
      ((HilbertBasis.prod dirichletSinBasis dirichletSinBasis p : ℝ × ℝ → ℂ)) =ᵐ[
        (volume.restrict (Ioo (0 : ℝ) Real.pi)).prod (volume.restrict (Ioo (0 : ℝ) Real.pi))]
        fun q : ℝ × ℝ ↦ dirichletSin p.1 q.1 * dirichletSin p.2 q.2 := by
    filter_upwards [hp, h1, h2] with q hq hq1 hq2; exact hq.trans (by rw [hq1, hq2])
  have hae_comp := Lp.coeFn_compMeasurePreservingₗᵢEquiv (𝕜 := ℂ) hmp_e2D (hmp_e2D.symm e2D)
    (ae_of_all _ e2D.apply_symm_apply) (HilbertBasis.prod dirichletSinBasis dirichletSinBasis p)
  have hae_pull := hmp_e2D.quasiMeasurePreserving.ae hae_prod
  refine Lp.ext ?_
  filter_upwards [hae_comp, hae_pull, coeFn_dirichletSin2DLp p.1 p.2] with x hx1 hx2 hx3
  have hmap : dirichletSin2DBasis p =
      lap2ProdEquiv (HilbertBasis.prod dirichletSinBasis dirichletSinBasis p) :=
    HilbertBasis.mapₗᵢ_apply _ _ _
  rw [hmap]; exact hx1.trans (hx2.trans hx3.symm)

private def pairLt (p q : ℕ × ℕ) : Prop :=
  lapEig2DNat p < lapEig2DNat q ∨ (lapEig2DNat p = lapEig2DNat q ∧ p.1 < q.1)

private instance : DecidableRel pairLt := fun p q ↦ by unfold pairLt; infer_instance

private theorem pairLt_irrefl (p : ℕ × ℕ) : ¬ pairLt p p := by rintro (h | ⟨_, h⟩) <;> omega

private theorem pairLt_trans {p q r : ℕ × ℕ} (h1 : pairLt p q) (h2 : pairLt q r) :
    pairLt p r := by
  rcases h1 with h1 | ⟨e1, h1⟩ <;> rcases h2 with h2 | ⟨e2, h2⟩
  · exact Or.inl (lt_trans h1 h2)
  · exact Or.inl (e2 ▸ h1)
  · exact Or.inl (e1 ▸ h2)
  · exact Or.inr ⟨e1.trans e2, lt_trans h1 h2⟩

private theorem pairLt_trichotomy (p q : ℕ × ℕ) : pairLt p q ∨ p = q ∨ pairLt q p := by
  by_cases hlt : lapEig2DNat p < lapEig2DNat q
  · exact Or.inl (Or.inl hlt)
  · by_cases hgt : lapEig2DNat q < lapEig2DNat p
    · exact Or.inr (Or.inr (Or.inl hgt))
    · have heq : lapEig2DNat p = lapEig2DNat q := by omega
      by_cases h1 : p.1 < q.1
      · exact Or.inl (Or.inr ⟨heq, h1⟩)
      · by_cases h2 : q.1 < p.1
        · exact Or.inr (Or.inr (Or.inr ⟨heq.symm, h2⟩))
        · have heq1 : p.1 = q.1 := by omega
          have hsq : (p.2 + 1) ^ 2 = (q.2 + 1) ^ 2 := by
            have := heq; unfold lapEig2DNat at this; rw [heq1] at this; omega
          exact Or.inr (Or.inl (Prod.ext heq1 (by nlinarith)))

private def box2D (R : ℕ) : Finset (ℕ × ℕ) := Finset.range (R + 1) ×ˢ Finset.range (R + 1)

private theorem mem_box2D_of_eig_le {p : ℕ × ℕ} {R : ℕ} (h : lapEig2DNat p ≤ R) :
    p ∈ box2D R := by
  simp only [box2D, Finset.mem_product, Finset.mem_range]
  have h1 : p.1 + 1 ≤ (p.1 + 1) ^ 2 := by nlinarith
  have h2 : p.2 + 1 ≤ (p.2 + 1) ^ 2 := by nlinarith
  unfold lapEig2DNat at h; exact ⟨by omega, by omega⟩

private def rankPair (p : ℕ × ℕ) : ℕ :=
  ((box2D (lapEig2DNat p)).filter (fun q ↦ pairLt q p)).card

private theorem rankPair_strictMono {p q : ℕ × ℕ} (h : pairLt p q) :
    rankPair p < rankPair q := by
  have hpq : lapEig2DNat p ≤ lapEig2DNat q := by rcases h with h | ⟨h, _⟩ <;> omega
  refine Finset.card_lt_card ⟨fun r hr ↦ ?_, fun hsub ↦ ?_⟩
  · simp only [Finset.mem_filter] at hr ⊢
    refine ⟨mem_box2D_of_eig_le ?_, pairLt_trans hr.2 h⟩
    have hrp : lapEig2DNat r ≤ lapEig2DNat p := by rcases hr.2 with h1 | ⟨h1, _⟩ <;> omega
    exact hrp.trans hpq
  · have hp_mem : p ∈ (box2D (lapEig2DNat q)).filter (fun r ↦ pairLt r q) :=
      Finset.mem_filter.mpr ⟨mem_box2D_of_eig_le hpq, h⟩
    exact pairLt_irrefl p (Finset.mem_filter.mp (hsub hp_mem)).2

private theorem rankPair_inj : Function.Injective rankPair := fun p q heq ↦ by
  rcases pairLt_trichotomy p q with h | h | h
  · exact absurd heq (rankPair_strictMono h).ne
  · exact h
  · exact absurd heq.symm (rankPair_strictMono h).ne

private theorem rankPair_surj : Function.Surjective rankPair := by
  intro k; induction k with
  | zero =>
    refine ⟨(0, 0), ?_⟩
    rw [rankPair, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro q _ (h | ⟨_, h⟩)
    · have h1 : 1 ≤ (q.1 + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have h2 : 1 ≤ (q.2 + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
      change (q.1 + 1) ^ 2 + (q.2 + 1) ^ 2 < 2 at h; omega
    · omega
  | succ k ih =>
    obtain ⟨p, rfl⟩ := ih
    let M : ℕ := lapEig2DNat p + 2 * p.1 + 3
    let S : Finset (ℕ × ℕ) := (box2D M).filter (fun q ↦ pairLt p q)
    have hsq1 : (p.1 + 1 + 1) ^ 2 = (p.1 + 1) ^ 2 + 2 * p.1 + 3 := by ring
    have hp1_lt : pairLt p (p.1 + 1, p.2) := Or.inl (by
      change (p.1 + 1) ^ 2 + (p.2 + 1) ^ 2 < (p.1 + 1 + 1) ^ 2 + (p.2 + 1) ^ 2
      rw [hsq1]; omega)
    have hp1_S : (p.1 + 1, p.2) ∈ S := Finset.mem_filter.mpr ⟨mem_box2D_of_eig_le (by
      change (p.1 + 1 + 1) ^ 2 + (p.2 + 1) ^ 2 ≤ M
      dsimp only [M, lapEig2DNat]; rw [hsq1]; omega), hp1_lt⟩
    obtain ⟨q, hqS, hq_min⟩ := S.exists_min_image rankPair ⟨(p.1 + 1, p.2), hp1_S⟩
    have hq_gt : pairLt p q := (Finset.mem_filter.mp hqS).2
    have hq_leM : lapEig2DNat q ≤ M := by
      by_contra hlt; push Not at hlt
      have hp1_q : pairLt (p.1 + 1, p.2) q := Or.inl (by
        change (p.1 + 1 + 1) ^ 2 + (p.2 + 1) ^ 2 < lapEig2DNat q
        have hm : M < lapEig2DNat q := hlt
        dsimp only [M, lapEig2DNat] at hm ⊢; rw [hsq1]; omega)
      exact absurd (hq_min (p.1 + 1, p.2) hp1_S) (not_le.mpr (rankPair_strictMono hp1_q))
    have hset : (box2D (lapEig2DNat q)).filter (fun r ↦ pairLt r q) =
        insert p ((box2D (lapEig2DNat p)).filter (fun r ↦ pairLt r p)) := by
      ext r; simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨_, hrq⟩
        rcases pairLt_trichotomy r p with hrp | rfl | hpr
        · exact Or.inr ⟨mem_box2D_of_eig_le (by rcases hrp with h | ⟨h, _⟩ <;> omega), hrp⟩
        · exact Or.inl rfl
        · have hr_le : lapEig2DNat r ≤ M :=
            (by rcases hrq with h | ⟨h, _⟩ <;> omega : lapEig2DNat r ≤ lapEig2DNat q).trans hq_leM
          exact absurd (hq_min r (Finset.mem_filter.mpr ⟨mem_box2D_of_eig_le hr_le, hpr⟩))
            (not_le.mpr (rankPair_strictMono hrq))
      · rintro (rfl | ⟨_, hrp⟩)
        · exact ⟨mem_box2D_of_eig_le (by rcases hq_gt with h | ⟨h, _⟩ <;> omega), hq_gt⟩
        · have hrq := pairLt_trans hrp hq_gt
          exact ⟨mem_box2D_of_eig_le (by rcases hrq with h | ⟨h, _⟩ <;> omega), hrq⟩
    refine ⟨q, ?_⟩
    rw [rankPair, hset, Finset.card_insert_of_notMem]
    · rfl
    · simp [pairLt_irrefl]

/-- Ordering equivalence $\mathbb{N} \simeq \mathbb{N} \times \mathbb{N}$ by non-decreasing 2D
Dirichlet eigenvalue $(m + 1)^2 + (n + 1)^2$. -/
noncomputable def lap2PairEquiv : ℕ ≃ ℕ × ℕ :=
  (Equiv.ofBijective rankPair ⟨rankPair_inj, rankPair_surj⟩).symm

private theorem rankPair_lap2PairEquiv (k : ℕ) : rankPair (lap2PairEquiv k) = k :=
  (Equiv.ofBijective rankPair ⟨rankPair_inj, rankPair_surj⟩).apply_symm_apply k

/-- Monotonicity of the ordered 2D Dirichlet Laplacian eigenvalues. -/
theorem lapEig2D_mono : Monotone (fun k : ℕ ↦ lapEig2D (lap2PairEquiv k)) := by
  intro k l hkl; dsimp only; rw [lapEig2D, lapEig2D, Nat.cast_le]
  by_contra hlt; push Not at hlt
  have h1 := rankPair_strictMono (Or.inl hlt)
  rw [rankPair_lap2PairEquiv, rankPair_lap2PairEquiv] at h1; omega

/-- Exact 2D Weyl bounds $(k + 1) \le \lambda_k(-\Delta) \le 8(k + 1)$ (`μ = 1`, `main.tex:658`). -/
theorem lapEig2D_weyl_bounds (k : ℕ) :
    (k + 1 : ℝ) ≤ lapEig2D (lap2PairEquiv k) ∧ lapEig2D (lap2PairEquiv k) ≤ 8 * (k + 1) := by
  rw [lapEig2D]; set E := lapEig2DNat (lap2PairEquiv k)
  have hlb : k + 1 ≤ E := by
    let box := Finset.range (Nat.sqrt E) ×ˢ Finset.range (Nat.sqrt E)
    have himg : (Finset.range (k + 1)).image lap2PairEquiv ⊆ box := fun q hq ↦ by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hq
      have hj_le : lapEig2DNat (lap2PairEquiv j) ≤ E := by
        have hmono : lapEig2D (lap2PairEquiv j) ≤ lapEig2D (lap2PairEquiv k) :=
          lapEig2D_mono (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
        rw [lapEig2D, lapEig2D, Nat.cast_le] at hmono; exact hmono
      have h1 : (lap2PairEquiv j).1 + 1 ≤ Nat.sqrt E :=
        Nat.le_sqrt.mpr (by unfold lapEig2DNat at hj_le; nlinarith)
      have h2 : (lap2PairEquiv j).2 + 1 ≤ Nat.sqrt E :=
        Nat.le_sqrt.mpr (by unfold lapEig2DNat at hj_le; nlinarith)
      simp only [box, Finset.mem_product, Finset.mem_range]; omega
    calc k + 1 = (Finset.range (k + 1)).card := (Finset.card_range _).symm
      _ = ((Finset.range (k + 1)).image lap2PairEquiv).card :=
          (Finset.card_image_of_injective _ lap2PairEquiv.injective).symm
      _ ≤ box.card := Finset.card_le_card himg
      _ = Nat.sqrt E ^ 2 := by simp [box, sq]
      _ ≤ E := Nat.sqrt_le' E
  have hub : E ≤ 8 * (k + 1) := by
    let s : ℕ := Nat.sqrt (k + 1) + 1
    have hs_gt : k + 1 < s ^ 2 := by
      by_contra hle; push Not at hle
      have := Nat.le_sqrt.mpr (by simpa [sq] using hle); omega
    let boxS := Finset.range s ×ˢ Finset.range s
    have hE_le : E ≤ 2 * s ^ 2 := by
      by_contra hlt; push Not at hlt
      have himg : boxS.image rankPair ⊆ Finset.range k := fun r hr ↦ by
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hr
        simp only [boxS, Finset.mem_product, Finset.mem_range] at hq
        have hqE : lapEig2DNat q ≤ 2 * s ^ 2 := by unfold lapEig2DNat; nlinarith
        have hlt_k := rankPair_strictMono (Or.inl (hqE.trans_lt hlt))
        rw [rankPair_lap2PairEquiv] at hlt_k; exact Finset.mem_range.mpr hlt_k
      have hcard := (Finset.card_image_of_injective boxS rankPair_inj).symm.trans_le
        ((Finset.card_le_card himg).trans_eq (Finset.card_range k))
      simp only [boxS, Finset.card_product, Finset.card_range, ← sq] at hcard; omega
    have hsqrt_pos : 1 ≤ Nat.sqrt (k + 1) := Nat.le_sqrt.mpr (by omega)
    have hs_le : s ≤ 2 * Nat.sqrt (k + 1) := by omega
    have hs_sq : s ^ 2 ≤ 4 * (k + 1) := calc
      s ^ 2 ≤ (2 * Nat.sqrt (k + 1)) ^ 2 := Nat.pow_le_pow_left hs_le 2
      _ = 4 * Nat.sqrt (k + 1) ^ 2 := by ring
      _ ≤ 4 * (k + 1) := Nat.mul_le_mul_left 4 (Nat.sqrt_le' (k + 1))
    omega
  exact ⟨by exact_mod_cast hlb, by exact_mod_cast hub⟩

/-- Ordered 2D Dirichlet Hilbert basis indexed by `ℕ` via `lap2PairEquiv`. -/
noncomputable def dirichletSin2DNatBasis : HilbertBasis ℕ ℂ H_Lap2 :=
  HilbertBasis.mkOfOrthogonalEqBot
    (orthonormal_iff_ite.mpr fun i j ↦
      (orthonormal_iff_ite.mp dirichletSin2DBasis.orthonormal
        (lap2PairEquiv i) (lap2PairEquiv j)).trans (by simp)) <| by
    rw [Submodule.eq_bot_iff]; intro y hy
    refine dirichletSin2DBasis.repr.injective (by
      ext p
      rw [dirichletSin2DBasis.repr_apply_apply, map_zero]
      have hp_mem : dirichletSin2DBasis p ∈
          Submodule.span ℂ (Set.range fun k ↦ dirichletSin2DBasis (lap2PairEquiv k)) :=
        Submodule.subset_span ⟨lap2PairEquiv.symm p, by
          dsimp only; rw [lap2PairEquiv.apply_symm_apply]⟩
      exact (Submodule.mem_orthogonal _ _).mp hy _ hp_mem)

private theorem dirichletSin2DNatBasis_apply (k : ℕ) :
    dirichletSin2DNatBasis k = dirichletSin2DLp (lap2PairEquiv k).1 (lap2PairEquiv k).2 := by
  unfold dirichletSin2DNatBasis
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
  exact dirichletSin2DBasis_eq _

/-- Smooth boundary-vanishing dense core $\mathfrak{M}_{\Delta} = \mathrm{span}\{e_{m,n}\}
\subseteq L^2((0, \pi)^2)$. -/
noncomputable def M_Lap2 : Submodule ℂ H_Lap2 :=
  Submodule.span ℂ (Set.range fun p : ℕ × ℕ ↦ dirichletSin2DLp p.1 p.2)

private theorem M_Lap2_eq_span_basis :
    M_Lap2 = Submodule.span ℂ (Set.range dirichletSin2DNatBasis) := by
  unfold M_Lap2; congr 1; ext v; constructor
  · rintro ⟨p, rfl⟩
    refine ⟨lap2PairEquiv.symm p, ?_⟩
    rw [dirichletSin2DNatBasis_apply, lap2PairEquiv.apply_symm_apply]
  · rintro ⟨k, rfl⟩; exact ⟨lap2PairEquiv k, (dirichletSin2DNatBasis_apply k).symm⟩

/-- Density of `M_Lap2` in $L^2((0, \pi)^2)$. -/
theorem dense_M_Lap2 : Dense (M_Lap2 : Set H_Lap2) := by
  rw [M_Lap2_eq_span_basis]; exact dense_span_hilbertBasis dirichletSin2DNatBasis

/-- Canonical smooth representative of $f \in \mathfrak{M}_\Delta$ on $\mathbb{E}^2$. -/
noncomputable def lap2SmoothRep (f : M_Lap2) (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  ∑' k : ℕ, ⟪dirichletSin2DNatBasis k, f.1⟫_ℂ *
    dirichletSin2D (lap2PairEquiv k).1 (lap2PairEquiv k).2 x

private theorem lap2SmoothRep_finSupport (f : M_Lap2) :
    (Function.support (fun k : ℕ ↦ ⟪dirichletSin2DNatBasis k, f.1⟫_ℂ)).Finite :=
  span_coeff_support_finite dirichletSin2DNatBasis dirichletSin2DNatBasis.orthonormal
    (M_Lap2_eq_span_basis ▸ f.2)

private theorem lap2SmoothRep_summable (f : M_Lap2) (x : EuclideanSpace ℝ (Fin 2)) :
    Summable (fun k : ℕ ↦ ⟪dirichletSin2DNatBasis k, f.1⟫_ℂ *
      dirichletSin2D (lap2PairEquiv k).1 (lap2PairEquiv k).2 x) :=
  summable_of_ne_finset_zero (s := (lap2SmoothRep_finSupport f).toFinset) fun k hk ↦ by
    have h0 : ⟪dirichletSin2DNatBasis k, f.1⟫_ℂ = 0 := by
      by_contra h; exact hk ((lap2SmoothRep_finSupport f).mem_toFinset.mpr h)
    simp [h0]

private theorem lap2SmoothRep_eq_finset_sum (f : M_Lap2) :
    (lap2SmoothRep f : EuclideanSpace ℝ (Fin 2) → ℂ) = fun x ↦
      ∑ k ∈ (lap2SmoothRep_finSupport f).toFinset, ⟪dirichletSin2DNatBasis k, f.1⟫_ℂ *
        dirichletSin2D (lap2PairEquiv k).1 (lap2PairEquiv k).2 x := funext fun x ↦ by
  refine tsum_eq_sum fun k hk ↦ ?_
  have h0 : ⟪dirichletSin2DNatBasis k, f.1⟫_ℂ = 0 := by
    by_contra h; exact hk ((lap2SmoothRep_finSupport f).mem_toFinset.mpr h)
  simp [h0]

private theorem laplacian_sum_dirichletSin2D (s : Finset ℕ) (c : ℕ → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    Δ (fun y : EuclideanSpace ℝ (Fin 2) ↦
        ∑ j ∈ s, c j * dirichletSin2D (lap2PairEquiv j).1 (lap2PairEquiv j).2 y) x =
      ∑ j ∈ s, (-(lapEig2D (lap2PairEquiv j) : ℂ) * c j) *
        dirichletSin2D (lap2PairEquiv j).1 (lap2PairEquiv j).2 x := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    change (Δ (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℂ))) x = 0
    rw [InnerProductSpace.laplacian_const]; rfl
  | @insert j s hj ih =>
    have hadd_fn : (fun y : EuclideanSpace ℝ (Fin 2) ↦
        ∑ i ∈ insert j s, c i * dirichletSin2D (lap2PairEquiv i).1 (lap2PairEquiv i).2 y) =
        c j • dirichletSin2D (lap2PairEquiv j).1 (lap2PairEquiv j).2 +
        (fun y ↦ ∑ i ∈ s, c i * dirichletSin2D (lap2PairEquiv i).1 (lap2PairEquiv i).2 y) := by
      ext y; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_insert hj]
    have hc1 : ContDiffAt ℝ 2
        (c j • dirichletSin2D (lap2PairEquiv j).1 (lap2PairEquiv j).2) x :=
      (contDiff_const.mul (contDiff_dirichletSin2D _ _)).contDiffAt
    have hc2 : ContDiffAt ℝ 2 (fun y ↦ ∑ i ∈ s, c i *
        dirichletSin2D (lap2PairEquiv i).1 (lap2PairEquiv i).2 y) x :=
      (ContDiff.sum fun i _ ↦ contDiff_const.mul (contDiff_dirichletSin2D _ _)).contDiffAt
    rw [hadd_fn, hc1.laplacian_add hc2,
      InnerProductSpace.laplacian_smul _ (contDiff_dirichletSin2D _ _).contDiffAt, ih,
      Finset.sum_insert hj, smul_eq_mul]
    have hl := (dirichletSin2D_boundary_and_laplacian (lap2PairEquiv j).1
      (lap2PairEquiv j).2).2.2 x
    have hneg : Δ (dirichletSin2D (lap2PairEquiv j).1 (lap2PairEquiv j).2) x =
        -((lapEig2D (lap2PairEquiv j) : ℝ) : ℂ) *
          dirichletSin2D (lap2PairEquiv j).1 (lap2PairEquiv j).2 x := by linear_combination -hl
    rw [hneg]; ring

private theorem sum_smul_dirichletSin2D_coeFn (s : Finset ℕ) (c : ℕ → ℂ) :
    ((∑ j ∈ s, c j • dirichletSin2DNatBasis j : H_Lap2) : EuclideanSpace ℝ (Fin 2) → ℂ) =ᵐ[
      volume.restrict rectDomain2] fun x ↦
        ∑ j ∈ s, c j * dirichletSin2D (lap2PairEquiv j).1 (lap2PairEquiv j).2 x := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume.restrict rectDomain2)] with x hx
    exact hx
  | @insert j s hj ih =>
    have hsum_ins : (∑ i ∈ insert j s, c i • dirichletSin2DNatBasis i) =
        c j • dirichletSin2DNatBasis j + ∑ i ∈ s, c i • dirichletSin2DNatBasis i :=
      Finset.sum_insert hj
    rw [hsum_ins]
    filter_upwards [ih, Lp.coeFn_add (c j • dirichletSin2DNatBasis j) _,
      Lp.coeFn_smul (c j) (dirichletSin2DNatBasis j),
      dirichletSin2DNatBasis_apply j ▸ coeFn_dirichletSin2DLp _ _] with x hx hadd hsmul hbasis
    rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, hbasis, hx, Finset.sum_insert hj]

private theorem lap2SmoothRep_contDiff (f : M_Lap2) : ContDiff ℝ 2 (lap2SmoothRep f) := by
  rw [lap2SmoothRep_eq_finset_sum f]
  exact ContDiff.sum fun k _ ↦
    contDiff_const.mul (contDiff_dirichletSin2D (lap2PairEquiv k).1 (lap2PairEquiv k).2)

private theorem memLp_lap2SmoothRep (f : M_Lap2) :
    MemLp (lap2SmoothRep f) 2 (volume.restrict rectDomain2) := by
  rw [lap2SmoothRep_eq_finset_sum f]
  exact MeasureTheory.memLp_finsetSum _ fun k _ ↦ (memLp_dirichletSin2D _ _).const_mul _

private theorem memLp_laplacian_lap2SmoothRep (f : M_Lap2) :
    MemLp (Δ (lap2SmoothRep f)) 2 (volume.restrict rectDomain2) := by
  have heq : Δ (lap2SmoothRep f) = fun x ↦
      ∑ k ∈ (lap2SmoothRep_finSupport f).toFinset,
        (-(lapEig2D (lap2PairEquiv k) : ℂ) * ⟪dirichletSin2DNatBasis k, f.1⟫_ℂ) *
          dirichletSin2D (lap2PairEquiv k).1 (lap2PairEquiv k).2 x := by
    ext x; rw [lap2SmoothRep_eq_finset_sum f]; exact laplacian_sum_dirichletSin2D _ _ x
  rw [heq]; exact MeasureTheory.memLp_finsetSum _ fun k _ ↦ (memLp_dirichletSin2D _ _).const_mul _

/-- Differential operator $L := a_2 \Delta + a_0$ acting on `M_Lap2 ⊆ L²((0, π)²)`
(`main.tex` line 657). -/
noncomputable def lap2OpOnCore (a₂ a₀ : ℂ) : M_Lap2 →ₗ[ℂ] H_Lap2 where
  toFun f := a₂ • ((memLp_laplacian_lap2SmoothRep f).toLp (Δ (lap2SmoothRep f))) + a₀ • f.1
  map_add' f g := by
    have hadd_fn : lap2SmoothRep (f + g) = lap2SmoothRep f + lap2SmoothRep g := funext fun x ↦ by
      change (∑' k : ℕ, ⟪dirichletSin2DNatBasis k, f.1 + g.1⟫_ℂ *
          dirichletSin2D (lap2PairEquiv k).1 (lap2PairEquiv k).2 x) =
        (∑' k : ℕ, ⟪dirichletSin2DNatBasis k, f.1⟫_ℂ *
          dirichletSin2D (lap2PairEquiv k).1 (lap2PairEquiv k).2 x) +
        (∑' k : ℕ, ⟪dirichletSin2DNatBasis k, g.1⟫_ℂ *
          dirichletSin2D (lap2PairEquiv k).1 (lap2PairEquiv k).2 x)
      rw [← (lap2SmoothRep_summable f x).tsum_add (lap2SmoothRep_summable g x)]
      exact tsum_congr fun k ↦ by rw [inner_add_right, add_mul]
    have hto : (memLp_laplacian_lap2SmoothRep (f + g)).toLp (Δ (lap2SmoothRep (f + g))) =
        (memLp_laplacian_lap2SmoothRep f).toLp (Δ (lap2SmoothRep f)) +
        (memLp_laplacian_lap2SmoothRep g).toLp (Δ (lap2SmoothRep g)) := by
      refine Lp.ext ?_
      filter_upwards [MemLp.coeFn_toLp (memLp_laplacian_lap2SmoothRep (f + g)),
        Lp.coeFn_add ((memLp_laplacian_lap2SmoothRep f).toLp (Δ (lap2SmoothRep f)))
          ((memLp_laplacian_lap2SmoothRep g).toLp (Δ (lap2SmoothRep g))),
        MemLp.coeFn_toLp (memLp_laplacian_lap2SmoothRep f),
        MemLp.coeFn_toLp (memLp_laplacian_lap2SmoothRep g)] with x h1 h3 h4 h5
      rw [h1, hadd_fn, (lap2SmoothRep_contDiff f).contDiffAt.laplacian_add
        (lap2SmoothRep_contDiff g).contDiffAt, h3, Pi.add_apply, h4, h5]
    rw [hto]; change _ = (a₂ • _ + a₀ • f.1) + (a₂ • _ + a₀ • g.1); rw [Submodule.coe_add]
    simp only [smul_add]; abel
  map_smul' c f := by
    have hsmul_fn : lap2SmoothRep (c • f) = c • lap2SmoothRep f := funext fun x ↦ by
      change (∑' k : ℕ, ⟪dirichletSin2DNatBasis k, c • f.1⟫_ℂ *
          dirichletSin2D (lap2PairEquiv k).1 (lap2PairEquiv k).2 x) =
        c * (∑' k : ℕ, ⟪dirichletSin2DNatBasis k, f.1⟫_ℂ *
          dirichletSin2D (lap2PairEquiv k).1 (lap2PairEquiv k).2 x)
      rw [← tsum_mul_left]
      exact tsum_congr fun k ↦ by rw [inner_smul_right, mul_assoc]
    have hto : (memLp_laplacian_lap2SmoothRep (c • f)).toLp (Δ (lap2SmoothRep (c • f))) =
        c • (memLp_laplacian_lap2SmoothRep f).toLp (Δ (lap2SmoothRep f)) := by
      refine Lp.ext ?_
      filter_upwards [MemLp.coeFn_toLp (memLp_laplacian_lap2SmoothRep (c • f)),
        Lp.coeFn_smul c ((memLp_laplacian_lap2SmoothRep f).toLp (Δ (lap2SmoothRep f))),
        MemLp.coeFn_toLp (memLp_laplacian_lap2SmoothRep f)] with x h1 h3 h4
      rw [h1, hsmul_fn, InnerProductSpace.laplacian_smul c (lap2SmoothRep_contDiff f).contDiffAt,
        smul_eq_mul, h3, Pi.smul_apply, smul_eq_mul, h4]
    rw [hto]; change _ = c • (a₂ • _ + a₀ • f.1); rw [Submodule.coe_smul]
    simp only [smul_add, smul_smul]; ring_nf

/-- A.e. differential formula `(lap2OpOnCore a₂ a₀ f) x = a₂ Δf(x) + a₀ f(x)`. -/
theorem lap2OpOnCore_ae_eq (a₂ a₀ : ℂ) (f : M_Lap2) :
    (lap2OpOnCore a₂ a₀ f : EuclideanSpace ℝ (Fin 2) → ℂ) =ᵐ[volume.restrict rectDomain2]
      fun x ↦ a₂ * Δ (lap2SmoothRep f) x + a₀ * lap2SmoothRep f x := by
  let s := (lap2SmoothRep_finSupport f).toFinset
  have hf_sum : f.1 = ∑ k ∈ s, ⟪dirichletSin2DNatBasis k, f.1⟫_ℂ • dirichletSin2DNatBasis k := by
    have hs : HasSum (fun k : ℕ ↦ dirichletSin2DNatBasis.repr f.1 k • dirichletSin2DNatBasis k)
        (∑ k ∈ s, ⟪dirichletSin2DNatBasis k, f.1⟫_ℂ • dirichletSin2DNatBasis k) := by
      simp_rw [← dirichletSin2DNatBasis.repr_apply_apply]
      exact hasSum_sum_of_ne_finset_zero fun k hk ↦ by
        have h0 : ⟪dirichletSin2DNatBasis k, f.1⟫_ℂ = 0 := by
          by_contra h; exact hk ((lap2SmoothRep_finSupport f).mem_toFinset.mpr h)
        rw [dirichletSin2DNatBasis.repr_apply_apply, h0, zero_smul]
    exact (dirichletSin2DNatBasis.hasSum_repr f.1).unique hs
  have hf_ae : (f.1 : EuclideanSpace ℝ (Fin 2) → ℂ) =ᵐ[volume.restrict rectDomain2]
      lap2SmoothRep f := by
    rw [hf_sum, lap2SmoothRep_eq_finset_sum f]
    exact sum_smul_dirichletSin2D_coeFn s _
  filter_upwards [Lp.coeFn_add
      (a₂ • (memLp_laplacian_lap2SmoothRep f).toLp (Δ (lap2SmoothRep f))) (a₀ • f.1),
    Lp.coeFn_smul a₂ ((memLp_laplacian_lap2SmoothRep f).toLp (Δ (lap2SmoothRep f))),
    Lp.coeFn_smul a₀ f.1, MemLp.coeFn_toLp (memLp_laplacian_lap2SmoothRep f), hf_ae]
    with x h1 h2 h3 h4 h5
  rw [lap2OpOnCore, LinearMap.coe_mk, AddHom.coe_mk, h1, Pi.add_apply, h2, h3, Pi.smul_apply,
    Pi.smul_apply, smul_eq_mul, smul_eq_mul, h4, h5]

private theorem lap2OpOnCore_repr (a₂ a₀ : ℂ) (f : M_Lap2) (k : ℕ) :
    ⟪dirichletSin2DNatBasis k, lap2OpOnCore a₂ a₀ f⟫_ℂ =
      (-a₂ * (lapEig2D (lap2PairEquiv k) : ℂ) + a₀) * ⟪dirichletSin2DNatBasis k, f.1⟫_ℂ := by
  let s := (lap2SmoothRep_finSupport f).toFinset
  have hlap_eq : (memLp_laplacian_lap2SmoothRep f).toLp (Δ (lap2SmoothRep f)) =
      ∑ j ∈ s, (-(lapEig2D (lap2PairEquiv j) : ℂ) * ⟪dirichletSin2DNatBasis j, f.1⟫_ℂ) •
        dirichletSin2DNatBasis j := by
    refine Lp.ext ((MemLp.coeFn_toLp _).trans ?_)
    have hae := (sum_smul_dirichletSin2D_coeFn s
      (fun j ↦ -(lapEig2D (lap2PairEquiv j) : ℂ) * ⟪dirichletSin2DNatBasis j, f.1⟫_ℂ)).symm
    have hae1 : Δ (lap2SmoothRep f) =ᵐ[volume.restrict rectDomain2] fun x ↦
        ∑ j ∈ s, (-(lapEig2D (lap2PairEquiv j) : ℂ) * ⟪dirichletSin2DNatBasis j, f.1⟫_ℂ) *
          dirichletSin2D (lap2PairEquiv j).1 (lap2PairEquiv j).2 x :=
      ae_of_all _ fun x ↦ by
        rw [lap2SmoothRep_eq_finset_sum f]; exact laplacian_sum_dirichletSin2D _ _ x
    exact hae1.trans hae
  change ⟪dirichletSin2DNatBasis k,
      a₂ • (memLp_laplacian_lap2SmoothRep f).toLp (Δ (lap2SmoothRep f)) + a₀ • f.1⟫_ℂ = _
  rw [inner_add_right, inner_smul_right, inner_smul_right, hlap_eq, inner_sum]
  simp only [inner_smul_right, orthonormal_iff_ite.mp dirichletSin2DNatBasis.orthonormal,
    mul_ite, mul_one, mul_zero]
  by_cases hk : k ∈ s
  · rw [Finset.sum_eq_single k (fun j _ hjk ↦ by simp [Ne.symm hjk]) (fun h ↦ absurd hk h)]
    simp only [↓reduceIte]; ring
  · rw [Finset.sum_eq_zero fun j hj ↦ by
      have hjk : k ≠ j := fun h ↦ hk (h ▸ hj)
      simp [hjk]]
    have h0 : ⟪dirichletSin2DNatBasis k, f.1⟫_ℂ = 0 := by
      by_contra h; exact hk ((lap2SmoothRep_finSupport f).mem_toFinset.mpr h)
    simp [h0]

/-- Spectral eigenvalues $\mu_k(a_2, a_0) = -a_2 \lambda_k(-\Delta) + a_0$ of
`lap2OpOnCore a₂ a₀`. -/
noncomputable def lap2Eig (a₂ a₀ : ℂ) (k : ℕ) : ℂ :=
  -a₂ * (lapEig2D (lap2PairEquiv k) : ℂ) + a₀

private theorem lap2OpOnCore_basis (a₂ a₀ : ℂ) (k : ℕ)
    (hk : dirichletSin2DNatBasis k ∈ M_Lap2) :
    lap2OpOnCore a₂ a₀ ⟨dirichletSin2DNatBasis k, hk⟩ =
      lap2Eig a₂ a₀ k • dirichletSin2DNatBasis k := by
  refine dirichletSin2DNatBasis.repr.injective ?_
  ext j
  rw [dirichletSin2DNatBasis.repr_apply_apply, lap2OpOnCore_repr,
    orthonormal_iff_ite.mp dirichletSin2DNatBasis.orthonormal j k, map_smul, lp.coeFn_smul,
    Pi.smul_apply, smul_eq_mul, dirichletSin2DNatBasis.repr_apply_apply,
    orthonormal_iff_ite.mp dirichletSin2DNatBasis.orthonormal j k]
  by_cases hjk : j = k
  · subst hjk; simp [lap2Eig]
  · simp [hjk]

private theorem lap2Eig_props {a₂ a₀ : ℂ} {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ < Real.pi / 2)
    (ha₂_ne : -a₂ ≠ 0) (ha₂ : -a₂ ∈ Complex.closedSector θ) (ha₀ : a₀ ∈ Complex.closedSector θ) :
    (∀ k : ℕ, lap2Eig a₂ a₀ k ∈ Complex.closedSector θ) ∧
    (∀ k : ℕ, 0 < ‖lap2Eig a₂ a₀ k‖) ∧
    Tendsto (fun k : ℕ ↦ ‖lap2Eig a₂ a₀ k‖) atTop atTop ∧
    (∀ k : ℕ, (-a₂).re * (k + 1 : ℝ) ≤ (lap2Eig a₂ a₀ k).re ∧
      ‖lap2Eig a₂ a₀ k‖ ≤ (8 * ‖a₂‖ + ‖a₀‖) * (k + 1 : ℝ)) := by
  have h2 := (mem_closedSector_iff_tan hθ0 hθ).mp ha₂
  have h0 := (mem_closedSector_iff_tan hθ0 hθ).mp ha₀
  have hre_pos : 0 < (-a₂).re := by
    rcases eq_or_lt_of_le h2.1 with h | h
    · exact absurd (Complex.ext h.symm (abs_nonpos_iff.mp (by simpa [← h] using h2.2))) ha₂_ne
    · exact h
  have hsec : ∀ k : ℕ, lap2Eig a₂ a₀ k ∈ Complex.closedSector θ := fun k ↦ by
    rw [mem_closedSector_iff_tan hθ0 hθ, lap2Eig, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    simp only [mul_zero, sub_zero, zero_add]
    have hlam : 0 ≤ lapEig2D (lap2PairEquiv k) := (by positivity : (0 : ℝ) < k + 1).trans_le
      (lapEig2D_weyl_bounds k).1 |>.le
    refine ⟨add_nonneg (mul_nonneg h2.1 hlam) h0.1, ?_⟩
    calc |(-a₂).im * lapEig2D (lap2PairEquiv k) + a₀.im|
        ≤ |(-a₂).im * lapEig2D (lap2PairEquiv k)| + |a₀.im| := abs_add_le _ _
      _ = |(-a₂).im| * lapEig2D (lap2PairEquiv k) + |a₀.im| := by
          rw [abs_mul, abs_of_nonneg hlam]
      _ ≤ Real.tan θ * (-a₂).re * lapEig2D (lap2PairEquiv k) + Real.tan θ * a₀.re :=
          add_le_add (mul_le_mul_of_nonneg_right h2.2 hlam) h0.2
      _ = Real.tan θ * ((-a₂).re * lapEig2D (lap2PairEquiv k) + a₀.re) := by ring
  have hbd : ∀ k : ℕ, (-a₂).re * (k + 1 : ℝ) ≤ (lap2Eig a₂ a₀ k).re ∧
      ‖lap2Eig a₂ a₀ k‖ ≤ (8 * ‖a₂‖ + ‖a₀‖) * (k + 1 : ℝ) := fun k ↦ by
    obtain ⟨hlo, hhi⟩ := lapEig2D_weyl_bounds k
    have hre_ge : (-a₂).re * (k + 1 : ℝ) ≤ (lap2Eig a₂ a₀ k).re := by
      rw [lap2Eig, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
        sub_zero]
      linarith [mul_le_mul_of_nonneg_left hlo hre_pos.le, h0.1]
    have hnorm_le : ‖lap2Eig a₂ a₀ k‖ ≤ (8 * ‖a₂‖ + ‖a₀‖) * (k + 1 : ℝ) := by
      rw [lap2Eig]
      have hlam_nn : 0 ≤ lapEig2D (lap2PairEquiv k) := (by positivity : (0 : ℝ) < k + 1).trans_le
        hlo |>.le
      calc ‖-a₂ * (lapEig2D (lap2PairEquiv k) : ℂ) + a₀‖
          ≤ ‖-a₂ * (lapEig2D (lap2PairEquiv k) : ℂ)‖ + ‖a₀‖ := norm_add_le _ _
        _ = ‖a₂‖ * lapEig2D (lap2PairEquiv k) + ‖a₀‖ := by
            rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hlam_nn]
        _ ≤ ‖a₂‖ * (8 * (k + 1 : ℝ)) + ‖a₀‖ * (k + 1 : ℝ) := by
            gcongr; exact le_mul_of_one_le_right (norm_nonneg a₀) (by linarith)
        _ = (8 * ‖a₂‖ + ‖a₀‖) * (k + 1 : ℝ) := by ring
    exact ⟨hre_ge, hnorm_le⟩
  refine ⟨hsec, fun k ↦ lt_of_lt_of_le (by positivity)
      ((hbd k).1.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))), ?_, hbd⟩
  refine tendsto_atTop_mono (fun k ↦ (hbd k).1.trans ((le_abs_self _).trans
    (Complex.abs_re_le_norm _))) ?_
  exact (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop hre_pos

/-- Under sectorial coefficient hypotheses `-a₂ ∈ closedSector θ \ {0}` and
`a₀ ∈ closedSector θ` (`0 ≤ θ < π/2`), the adjoint nullspace of $L = a_2\Delta + a_0$ is trivial:
$\mathrm{N}(L^\ast) = \{0\}$ (`main.tex` line 658). -/
theorem lap2Nullspace_trivial {a₂ a₀ : ℂ} {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ < Real.pi / 2)
    (ha₂_ne : -a₂ ≠ 0) (ha₂ : -a₂ ∈ Complex.closedSector θ) (ha₀ : a₀ ∈ Complex.closedSector θ)
    {g : H_Lap2} (hg : ∀ f : M_Lap2, ⟪g, lap2OpOnCore a₂ a₀ f⟫_ℂ = 0) : g = 0 := by
  have hpos := (lap2Eig_props hθ0 hθ ha₂_ne ha₂ ha₀).2.1
  have hzero : ∀ k : ℕ, ⟪dirichletSin2DNatBasis k, g⟫_ℂ = 0 := fun k ↦ by
    have hk_mem : dirichletSin2DNatBasis k ∈ M_Lap2 :=
      M_Lap2_eq_span_basis ▸ Submodule.subset_span ⟨k, rfl⟩
    have h0 := hg ⟨dirichletSin2DNatBasis k, hk_mem⟩
    rw [lap2OpOnCore_basis a₂ a₀ k hk_mem, inner_smul_right] at h0
    have hne : lap2Eig a₂ a₀ k ≠ 0 := norm_pos_iff.mp (hpos k)
    have hgk : ⟪g, dirichletSin2DNatBasis k⟫_ℂ = 0 := (mul_eq_zero.mp h0).resolve_left hne
    rw [← inner_conj_symm, hgk, map_zero]
  exact dirichletSin2DNatBasis.repr.injective (by
    ext k; rw [dirichletSin2DNatBasis.repr_apply_apply, hzero k, map_zero]; rfl)

/-- Compact embedding $\mathfrak{H}_+ \subset\subset L^2((0, \pi)^2)$ for $L := a_2\Delta + a_0$. -/
noncomputable def lap2EmbedOp {a₂ a₀ : ℂ} {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ < Real.pi / 2)
    (ha₂_ne : -a₂ ≠ 0) (ha₂ : -a₂ ∈ Complex.closedSector θ) (ha₀ : a₀ ∈ Complex.closedSector θ) :
    H_Lap2 →L[ℂ] H_Lap2 :=
  dirichletSin2DNatBasis.repr.symm.toLinearIsometry.toContinuousLinearMap ∘L
    diagWeightOp (lap2Eig a₂ a₀) (lap2Eig_props hθ0 hθ ha₂_ne ha₂ ha₀).2.2.1 ∘L
    dirichletSin2DNatBasis.repr.toLinearIsometry.toContinuousLinearMap

private theorem lap2EmbedOp_mem (a₂ a₀ : ℂ) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ < Real.pi / 2)
    (ha₂_ne : -a₂ ≠ 0) (ha₂ : -a₂ ∈ Complex.closedSector θ) (ha₀ : a₀ ∈ Complex.closedSector θ)
    (f : M_Lap2) : lap2EmbedOp hθ0 hθ ha₂_ne ha₂ ha₀ f.1 ∈ M_Lap2 := by
  have hmem : lap2EmbedOp hθ0 hθ ha₂_ne ha₂ ha₀ f.1 ∈
      Submodule.span ℂ (Set.range dirichletSin2DNatBasis) := by
    rw [mem_span_range_basis_iff_finSupp]
    have hf_fin := (mem_span_range_basis_iff_finSupp dirichletSin2DNatBasis f.1).mp
      ((SetLike.ext_iff.mp M_Lap2_eq_span_basis f.1).mp f.2)
    rw [mem_finSuppSubmodule_iff] at hf_fin ⊢
    refine hf_fin.subset fun k hk ↦ ?_
    simp only [Function.mem_support, ne_eq] at hk ⊢
    intro hfk; apply hk
    rw [lap2EmbedOp]; simp [diagWeightOp_apply, hfk]
  exact (SetLike.ext_iff.mp M_Lap2_eq_span_basis _).mpr hmem

/-- Densely defined differential operator `L := a₂Δ + a₀` transported to `M_Lap2 →ₗ[ℂ] H_Lap2`
by `lap2FormOp f = lap2OpOnCore a₂ a₀ (lap2EmbedOp f)`. -/
noncomputable def lap2FormOp {a₂ a₀ : ℂ} {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ < Real.pi / 2)
    (ha₂_ne : -a₂ ≠ 0) (ha₂ : -a₂ ∈ Complex.closedSector θ) (ha₀ : a₀ ∈ Complex.closedSector θ) :
    M_Lap2 →ₗ[ℂ] H_Lap2 where
  toFun f := lap2OpOnCore a₂ a₀ ⟨lap2EmbedOp hθ0 hθ ha₂_ne ha₂ ha₀ f.1,
    lap2EmbedOp_mem a₂ a₀ hθ0 hθ ha₂_ne ha₂ ha₀ f⟩
  map_add' f g := by
    have h := (lap2OpOnCore a₂ a₀).map_add
      ⟨lap2EmbedOp hθ0 hθ ha₂_ne ha₂ ha₀ f.1, lap2EmbedOp_mem a₂ a₀ hθ0 hθ ha₂_ne ha₂ ha₀ f⟩
      ⟨lap2EmbedOp hθ0 hθ ha₂_ne ha₂ ha₀ g.1, lap2EmbedOp_mem a₂ a₀ hθ0 hθ ha₂_ne ha₂ ha₀ g⟩
    convert h using 2; ext1; exact map_add (lap2EmbedOp hθ0 hθ ha₂_ne ha₂ ha₀) f.1 g.1
  map_smul' c f := by
    have h := (lap2OpOnCore a₂ a₀).map_smul c
      ⟨lap2EmbedOp hθ0 hθ ha₂_ne ha₂ ha₀ f.1, lap2EmbedOp_mem a₂ a₀ hθ0 hθ ha₂_ne ha₂ ha₀ f⟩
    convert h using 2; ext1; exact map_smul (lap2EmbedOp hθ0 hθ ha₂_ne ha₂ ha₀) c f.1

/-- Verification of `(H1)` and `(H2)` for $L := a_2 \Delta + a_0$ on $L^2((0, \pi)^2)$
(`main.tex` lines 656--659). -/
theorem lap2_satisfies_H1_H2 {a₂ a₀ : ℂ} {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ < Real.pi / 2)
    (ha₂_ne : -a₂ ≠ 0) (ha₂ : -a₂ ∈ Complex.closedSector θ) (ha₀ : a₀ ∈ Complex.closedSector θ) :
    IsCompactEmbedding (lap2EmbedOp hθ0 hθ ha₂_ne ha₂ ha₀) ∧
      SatisfiesH2 (lap2EmbedOp hθ0 hθ ha₂_ne ha₂ ha₀) (lap2FormOp hθ0 hθ ha₂_ne ha₂ ha₀)
        1 (Real.cos θ) := by
  have hp := lap2Eig_props hθ0 hθ ha₂_ne ha₂ ha₀
  refine ⟨isCompactEmbedding_conj dirichletSin2DNatBasis hp.2.1 hp.2.2.1,
    satisfiesH2_of_repr_diag dirichletSin2DNatBasis hθ0 hθ hp.1 hp.2.1 hp.2.2.1 rfl
      M_Lap2_eq_span_basis (lap2FormOp hθ0 hθ ha₂_ne ha₂ ha₀) fun f ↦ ?_⟩
  ext k
  rw [dirichletSin2DNatBasis.repr_apply_apply]
  change ⟪dirichletSin2DNatBasis k,
      lap2OpOnCore a₂ a₀ ⟨lap2EmbedOp hθ0 hθ ha₂_ne ha₂ ha₀ f.1,
        lap2EmbedOp_mem a₂ a₀ hθ0 hθ ha₂_ne ha₂ ha₀ f⟩⟫_ℂ =
    diagWeightedOp (lap2Eig a₂ a₀) ⟨dirichletSin2DNatBasis.repr f.1, _⟩ k
  rw [lap2OpOnCore_repr, diagWeightedOp_apply (lap2Eig a₂ a₀) hp.2.2.1,
    ← dirichletSin2DNatBasis.repr_apply_apply]
  have hrepr : dirichletSin2DNatBasis.repr (lap2EmbedOp hθ0 hθ ha₂_ne ha₂ ha₀ f.1) =
      diagWeightOp (lap2Eig a₂ a₀) hp.2.2.1 (dirichletSin2DNatBasis.repr f.1) := by
    rw [lap2EmbedOp]; simp
  rw [hrepr]; rfl

/-- **Section 3.4 2D Laplacian application (`main.tex` lines 656--659, `μ = 1`)**:
the form-theoretic inverse $R_L$ of $L := a_2 \Delta + a_0$ on $L^2((0, \pi)^2)$ belongs to the
quasi-trace class $\mathfrak{S}^\star_1$ via Theorem 1 (`theorem1_memSchattenStar_of_twoSided`),
and for every $\kappa \in (0, 1)$, $\varphi(L) = \psi^\kappa(L)$ ($\xi = 1$) satisfies $D_1(L)
\subseteq D_1(\varphi)$ and `logPowDeriv κ (phiFun 1 κ (lap2Eig a₂ a₀ k)).re = o((k + 1)^{-κ})`. -/
theorem lap2_theorem1_and_subtle_order {a₂ a₀ : ℂ} {θ κ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ : θ < Real.pi / 2) (ha₂_ne : -a₂ ≠ 0) (ha₂ : -a₂ ∈ Complex.closedSector θ)
    (ha₀ : a₀ ∈ Complex.closedSector θ) (hκ0 : 0 < κ) (hκ1 : κ < 1)
    (hκθ : 1 * κ * θ < Real.pi / 2) :
    let ι := lap2EmbedOp hθ0 hθ ha₂_ne ha₂ ha₀
    let L := lap2FormOp hθ0 hθ ha₂_ne ha₂ ha₀
    let hH2 := (lap2_satisfies_H1_H2 hθ0 hθ ha₂_ne ha₂ ha₀).2
    MemSchattenStar 1 (sectorialFormInv ι dense_M_Lap2 L hH2) ∧
    (∀ f : lp (fun _ : ℕ ↦ ℂ) 2,
      Summable (fun n : ℕ ↦ ‖lap2Eig a₂ a₀ n * f n‖ ^ 2) →
        Summable (fun n : ℕ ↦ ‖phiFun 1 κ (lap2Eig a₂ a₀ n) * f n‖ ^ 2)) ∧
    ((fun n : ℕ ↦ logPowDeriv κ (phiFun 1 κ (lap2Eig a₂ a₀ n)).re) =o[atTop]
      (fun n : ℕ ↦ (n + 1 : ℝ) ^ (-κ))) := by
  intro ι L hH2
  have hH1 := (lap2_satisfies_H1_H2 hθ0 hθ ha₂_ne ha₂ ha₀).1
  have hp := lap2Eig_props hθ0 hθ ha₂_ne ha₂ ha₀
  have hre_pos : 0 < (-a₂).re := by
    rcases eq_or_lt_of_le ((mem_closedSector_iff_tan hθ0 hθ).mp ha₂).1 with h | h
    · have him : (-a₂).im = 0 := abs_nonpos_iff.mp (by
        simpa [← h] using ((mem_closedSector_iff_tan hθ0 hθ).mp ha₂).2)
      exact absurd (Complex.ext h.symm him) ha₂_ne
    · exact h
  have hnorm_bd : ∀ k : ℕ, (-a₂).re * (k + 1 : ℝ) ^ (1 / (1 : ℝ)) ≤ ‖lap2Eig a₂ a₀ k‖ ∧
      ‖lap2Eig a₂ a₀ k‖ ≤ (8 * ‖a₂‖ + ‖a₀‖) * (k + 1 : ℝ) ^ (1 / (1 : ℝ)) := fun k ↦ by
    rw [div_one, Real.rpow_one]
    exact ⟨(hp.2.2.2 k).1.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _)),
      (hp.2.2.2 k).2⟩
  have ha₂_norm_pos : 0 < ‖a₂‖ := norm_pos_iff.mpr (neg_ne_zero.mp ha₂_ne)
  have hc_hi : 0 < 8 * ‖a₂‖ + ‖a₀‖ := by positivity
  have hord := subtle_normal_restriction_order (ξ := 1) (θ := θ) (κ := κ)
    (c₁ := (-a₂).re) (c₂ := 8 * ‖a₂‖ + ‖a₀‖)
    zero_lt_one le_rfl hθ0 hθ hκ0 hκ1 hκθ hre_pos hc_hi hp.1 hnorm_bd
  let w₀ : ℕ → ℝ≥0 := fun k ↦ ⟨(k + 1 : ℝ) ^ (-(1 / 2 : ℝ)), by positivity⟩
  have hw₀_anti : Antitone w₀ := fun m n hmn ↦ NNReal.coe_le_coe.mp <|
    Real.rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
      (by norm_num)
  let d₀ := lp.ofAntitone ℂ hw₀_anti
  let D₀ := lp.diagonalCLM (p := 2) d₀
  let d₁ := diagWeightSeq (lap2Eig a₂ a₀) hp.2.2.1
  let D₁ := lp.diagonalCLM (p := 2) d₁
  have hm₁_bd : ∀ k : ℕ, ‖((‖lap2Eig a₂ a₀ k‖ ^ (-(1 / 2 : ℝ)) *
      (k + 1 : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ)‖ ≤ (-a₂).re ^ (-(1 / 2 : ℝ)) := fun k ↦ by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hlo : (-a₂).re * (k + 1 : ℝ) ≤ ‖lap2Eig a₂ a₀ k‖ := by simpa using (hnorm_bd k).1
    have hinv := Real.rpow_le_rpow_of_nonpos (by positivity) hlo (by norm_num : -(1 / 2 : ℝ) ≤ 0)
    rw [Real.mul_rpow hre_pos.le (by positivity)] at hinv
    have hmul : (k + 1 : ℝ) ^ (-(1 / 2 : ℝ)) * (k + 1 : ℝ) ^ (1 / 2 : ℝ) = 1 := by
      rw [← Real.rpow_add (by positivity)]; norm_num
    calc ‖lap2Eig a₂ a₀ k‖ ^ (-(1 / 2 : ℝ)) * (k + 1 : ℝ) ^ (1 / 2 : ℝ)
        ≤ ((-a₂).re ^ (-(1 / 2 : ℝ)) * (k + 1 : ℝ) ^ (-(1 / 2 : ℝ))) *
            (k + 1 : ℝ) ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_right hinv (by positivity)
      _ = (-a₂).re ^ (-(1 / 2 : ℝ)) := by rw [mul_assoc, hmul, mul_one]
  let m₁ : lp (fun _ : ℕ ↦ ℂ) ∞ := ⟨_, memℓp_infty ⟨(-a₂).re ^ (-(1 / 2 : ℝ)), by
    rintro _ ⟨k, rfl⟩; exact hm₁_bd k⟩⟩
  have hm₂_bd : ∀ k : ℕ, ‖((‖lap2Eig a₂ a₀ k‖ ^ (1 / 2 : ℝ) *
      (k + 1 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)‖ ≤ (8 * ‖a₂‖ + ‖a₀‖) ^ (1 / 2 : ℝ) := fun k ↦ by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hhi : ‖lap2Eig a₂ a₀ k‖ ≤ (8 * ‖a₂‖ + ‖a₀‖) * (k + 1 : ℝ) := by
      simpa using (hnorm_bd k).2
    have hpow := Real.rpow_le_rpow (norm_nonneg _) hhi (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [Real.mul_rpow hc_hi.le (by positivity)] at hpow
    have hmul : (k + 1 : ℝ) ^ (1 / 2 : ℝ) * (k + 1 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 := by
      rw [← Real.rpow_add (by positivity)]; norm_num
    calc ‖lap2Eig a₂ a₀ k‖ ^ (1 / 2 : ℝ) * (k + 1 : ℝ) ^ (-(1 / 2 : ℝ))
        ≤ ((8 * ‖a₂‖ + ‖a₀‖) ^ (1 / 2 : ℝ) * (k + 1 : ℝ) ^ (1 / 2 : ℝ)) *
            (k + 1 : ℝ) ^ (-(1 / 2 : ℝ)) := mul_le_mul_of_nonneg_right hpow (by positivity)
      _ = (8 * ‖a₂‖ + ‖a₀‖) ^ (1 / 2 : ℝ) := by rw [mul_assoc, hmul, mul_one]
  let m₂ : lp (fun _ : ℕ ↦ ℂ) ∞ := ⟨_, memℓp_infty ⟨(8 * ‖a₂‖ + ‖a₀‖) ^ (1 / 2 : ℝ), by
    rintro _ ⟨k, rfl⟩; exact hm₂_bd k⟩⟩
  have hmul_lp (a b : lp (fun _ : ℕ ↦ ℂ) ∞) (k : ℕ) : (a * b) k = a k * b k := rfl
  have hd₀_app (k : ℕ) : d₀ k = (((k + 1 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) :=
    lp.ofAntitone_apply ℂ hw₀_anti k
  have hd₁_app (k : ℕ) : d₁ k = ((‖lap2Eig a₂ a₀ k‖ ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) :=
    diagWeightSeq_apply _ _ k
  have hm₁_app (k : ℕ) :
      m₁ k = ((‖lap2Eig a₂ a₀ k‖ ^ (-(1 / 2 : ℝ)) * (k + 1 : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) := rfl
  have hm₂_app (k : ℕ) :
      m₂ k = ((‖lap2Eig a₂ a₀ k‖ ^ (1 / 2 : ℝ) * (k + 1 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := rfl
  have hm₁_mul : m₁ * d₀ = d₁ := lp.ext <| funext fun k ↦ by
    rw [hmul_lp, hm₁_app, hd₀_app, hd₁_app, ← Complex.ofReal_mul, mul_assoc,
      ← Real.rpow_add (by positivity)]
    norm_num
  have hm₂_mul : m₂ * d₁ = d₀ := lp.ext <| funext fun k ↦ by
    rw [hmul_lp, hm₂_app, hd₁_app, hd₀_app, ← Complex.ofReal_mul, mul_right_comm,
      ← Real.rpow_add (hp.2.1 k)]
    norm_num
  have hD₁_eq : D₁ = (lp.diagonalCLM (p := 2) m₁).comp D₀ := by
    rw [← lp.diagonalCLM_mul, hm₁_mul]
  have hD₀_eq : D₀ = (lp.diagonalCLM (p := 2) m₂).comp D₁ := by
    rw [← lp.diagonalCLM_mul, hm₂_mul]
  have hD₁_eq_w : diagWeightOp (lap2Eig a₂ a₀) (lap2Eig_props hθ0 hθ ha₂_ne ha₂ ha₀).2.2.1 =
      D₁ := ContinuousLinearMap.ext fun x ↦ lp.ext <| funext fun k ↦ by
    rw [diagWeightOp_apply, lp.diagonalCLM_apply, diagWeightSeq_apply]
  have hι_sv : ∀ n : ℕ, (ι.singularValue n : ℝ) = (D₁.singularValue n : ℝ) := fun n ↦ by
    have hι_eq : ι = dirichletSin2DNatBasis.repr.symm.toLinearIsometry.toContinuousLinearMap ∘L
        D₁ ∘L dirichletSin2DNatBasis.repr.toLinearIsometry.toContinuousLinearMap := by
      rw [← hD₁_eq_w]; rfl
    rw [hι_eq, ContinuousLinearMap.singularValue_comp_linearIsometryEquiv D₁
      dirichletSin2DNatBasis.repr dirichletSin2DNatBasis.repr.symm]
  have hD₀_sv (n : ℕ) : (D₀.singularValue n : ℝ) = (n + 1 : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [lp.singularValue_diagonalCLM_ofAntitone hw₀_anti n]; rfl
  have hm₁_norm : ‖lp.diagonalCLM (p := 2) m₁‖ ≤ (-a₂).re ^ (-(1 / 2 : ℝ)) :=
    (lp.norm_diagonalCLM m₁).le.trans (lp.norm_le_of_forall_le (by positivity) hm₁_bd)
  have hm₂_norm : ‖lp.diagonalCLM (p := 2) m₂‖ ≤ (8 * ‖a₂‖ + ‖a₀‖) ^ (1 / 2 : ℝ) :=
    (lp.norm_diagonalCLM m₂).le.trans (lp.norm_le_of_forall_le (by positivity) hm₂_bd)
  have hRH_bd : ∃ c₁ > 0, ∃ c₂ > 0, ∀ n : ℕ,
      c₁ * (n + 1 : ℝ) ^ (-(1 : ℝ)) ≤
        ((realFormInv ι dense_M_Lap2 L hH2).singularValue n : ℝ) ∧
      ((realFormInv ι dense_M_Lap2 L hH2).singularValue n : ℝ) ≤
        c₂ * (n + 1 : ℝ) ^ (-(1 : ℝ)) := by
    refine ⟨1⁻¹ * (8 * ‖a₂‖ + ‖a₀‖)⁻¹, by positivity, (Real.cos θ)⁻¹ * (-a₂).re⁻¹, by
      have hcos := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hθ0], hθ⟩
      positivity, fun n ↦ ?_⟩
    obtain ⟨hlo_r, hhi_r⟩ := singularValue_realFormInv_equiv hH1 dense_M_Lap2 hH2 n
    have hD₁_ub : (ι.singularValue n : ℝ) ≤ (-a₂).re ^ (-(1 / 2 : ℝ)) *
        (n + 1 : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [hι_sv n, hD₁_eq]
      have h1 : (((lp.diagonalCLM (p := 2) m₁).comp D₀).singularValue n : ℝ) ≤
          ‖lp.diagonalCLM (p := 2) m₁‖ * (D₀.singularValue n : ℝ) := by
        exact_mod_cast ContinuousLinearMap.singularValue_comp_le_left _ D₀ n
      exact h1.trans ((mul_le_mul_of_nonneg_right hm₁_norm (D₀.singularValue n).coe_nonneg).trans_eq
        (by rw [hD₀_sv n]))
    have hD₁_lb : (8 * ‖a₂‖ + ‖a₀‖) ^ (-(1 / 2 : ℝ)) * (n + 1 : ℝ) ^ (-(1 / 2 : ℝ)) ≤
        (ι.singularValue n : ℝ) := by
      have h1 : (D₀.singularValue n : ℝ) ≤
          ‖lp.diagonalCLM (p := 2) m₂‖ * (D₁.singularValue n : ℝ) := by
        rw [hD₀_eq]
        exact_mod_cast ContinuousLinearMap.singularValue_comp_le_left _ D₁ n
      have h2 : (n + 1 : ℝ) ^ (-(1 / 2 : ℝ)) ≤
          (8 * ‖a₂‖ + ‖a₀‖) ^ (1 / 2 : ℝ) * (ι.singularValue n : ℝ) := by
        rw [hι_sv n, ← hD₀_sv n]
        exact h1.trans (mul_le_mul_of_nonneg_right hm₂_norm (D₁.singularValue n).coe_nonneg)
      rw [show (8 * ‖a₂‖ + ‖a₀‖) ^ (-(1 / 2 : ℝ)) = ((8 * ‖a₂‖ + ‖a₀‖) ^ (1 / 2 : ℝ))⁻¹ from
        Real.rpow_neg hc_hi.le _]
      exact (inv_mul_le_iff₀ (Real.rpow_pos_of_pos hc_hi _)).mpr h2
    have hsq_eq : ((n + 1 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = (n + 1 : ℝ) ^ (-(1 : ℝ)) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]; norm_num
    have hsq_c1 : ((8 * ‖a₂‖ + ‖a₀‖) ^ (-(1 / 2 : ℝ))) ^ 2 = (8 * ‖a₂‖ + ‖a₀‖)⁻¹ := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hc_hi.le]
      norm_num; exact Real.rpow_neg_one _
    have hsq_c2 : ((-a₂).re ^ (-(1 / 2 : ℝ))) ^ 2 = (-a₂).re⁻¹ := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hre_pos.le,
        show -(1 / 2 : ℝ) * (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one]
    constructor
    · calc (1⁻¹ * (8 * ‖a₂‖ + ‖a₀‖)⁻¹) * (n + 1 : ℝ) ^ (-(1 : ℝ))
          = 1⁻¹ * (((8 * ‖a₂‖ + ‖a₀‖) ^ (-(1 / 2 : ℝ)) * (n + 1 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2) := by
            rw [mul_pow, hsq_c1, hsq_eq, mul_assoc]
        _ ≤ 1⁻¹ * (ι.singularValue n : ℝ) ^ 2 := by gcongr
        _ ≤ ((realFormInv ι dense_M_Lap2 L hH2).singularValue n : ℝ) := hlo_r
    · calc ((realFormInv ι dense_M_Lap2 L hH2).singularValue n : ℝ)
          ≤ (Real.cos θ)⁻¹ * (ι.singularValue n : ℝ) ^ 2 := hhi_r
        _ ≤ (Real.cos θ)⁻¹ * (((-a₂).re ^ (-(1 / 2 : ℝ)) *
              (n + 1 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2) := by
            have hcos := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hθ0], hθ⟩
            gcongr
        _ = ((Real.cos θ)⁻¹ * (-a₂).re⁻¹) * (n + 1 : ℝ) ^ (-(1 : ℝ)) := by
            rw [mul_pow, hsq_c2, hsq_eq]; ring
  have hT1 := theorem1_memSchattenStar_of_twoSided hH1 dense_M_Lap2 hH2 zero_lt_one hRH_bd
  rw [div_one] at hT1
  exact ⟨hT1, hord.1, hord.2.1⟩

/-- **Erratum counterexample for `main.tex` line 658 (`N(L*) = 0`)**:
for constant complex coefficients $a_2 = 1 \ne 0$ and $a_0 = 2$ (where $-a_0/a_2 = -2$ equals a
Dirichlet eigenvalue of $\Delta$, i.e. $2$ is a Dirichlet eigenvalue of $-\Delta$), the nonzero
Dirichlet eigenfunction $e_{0,0} \in L^2((0, \pi)^2)$ vanishes on all four edges of $(0, \pi)^2$,
solves $\overline{a_2}\Delta e_{0,0} + \overline{a_0} e_{0,0} = 0$, and is orthogonal to the
entire range of $L = \Delta + 2$ on the dense core `M_Lap2` (so $\mathrm{N}(L^\ast) \ne \{0\}$). -/
theorem erratum_L658_laplacian_nullspace :
    let a₂ : ℂ := 1
    let a₀ : ℂ := 2
    a₂ ≠ 0 ∧ dirichletSin2DLp 0 0 ≠ 0 ∧
      (∀ x : EuclideanSpace ℝ (Fin 2),
        x 0 = 0 ∨ x 0 = Real.pi ∨ x 1 = 0 ∨ x 1 = Real.pi → dirichletSin2D 0 0 x = 0) ∧
      (∀ x : EuclideanSpace ℝ (Fin 2),
        starRingEnd ℂ a₂ * Δ (dirichletSin2D 0 0) x +
          starRingEnd ℂ a₀ * dirichletSin2D 0 0 x = 0) ∧
      (∀ f : M_Lap2, ⟪dirichletSin2DLp 0 0, lap2OpOnCore a₂ a₀ f⟫_ℂ = 0) := by
  intro a₂ a₀
  have hne0 : dirichletSin2DLp 0 0 ≠ 0 := fun h0 ↦ by
    have hnorm : ‖dirichletSin2DLp 0 0‖ = 1 := by
      have hb : dirichletSin2DLp 0 0 = dirichletSin2DBasis (0, 0) :=
        (dirichletSin2DBasis_eq (0, 0)).symm
      rw [hb]; exact dirichletSin2DBasis.orthonormal.1 (0, 0)
    rw [h0, norm_zero] at hnorm; norm_num at hnorm
  have hbd := dirichletSin2D_boundary_and_laplacian 0 0
  have hpde : ∀ x : EuclideanSpace ℝ (Fin 2),
      starRingEnd ℂ a₂ * Δ (dirichletSin2D 0 0) x +
        starRingEnd ℂ a₀ * dirichletSin2D 0 0 x = 0 := by
    intro x
    have hx := hbd.2.2 x
    rw [lapEig2D, lapEig2DNat] at hx; norm_num at hx
    have hlap : Δ (dirichletSin2D 0 0) x = -((2 : ℝ) : ℂ) * dirichletSin2D 0 0 x := by
      push_cast at hx ⊢; linear_combination -hx
    have h1 : starRingEnd ℂ a₂ = 1 := map_one _
    have h2 : starRingEnd ℂ a₀ = 2 := map_ofNat _ 2
    rw [h1, h2, hlap]; push_cast; ring
  have hl0 : lap2PairEquiv 0 = (0, 0) := by
    have hr0 : rankPair (0, 0) = 0 := by
      rw [rankPair, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro q _ (h | ⟨_, h⟩)
      · have h1 : 1 ≤ (q.1 + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
        have h2 : 1 ≤ (q.2 + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
        change (q.1 + 1) ^ 2 + (q.2 + 1) ^ 2 < 2 at h; omega
      · omega
    change (Equiv.ofBijective rankPair ⟨rankPair_inj, rankPair_surj⟩).symm 0 = (0, 0)
    rw [← hr0]
    exact (Equiv.ofBijective rankPair ⟨rankPair_inj, rankPair_surj⟩).symm_apply_apply (0, 0)
  refine ⟨one_ne_zero, hne0, hbd.1, hpde, fun f ↦ ?_⟩
  have h00 : dirichletSin2DLp 0 0 = dirichletSin2DNatBasis 0 := by
    rw [dirichletSin2DNatBasis_apply, hl0]
  have hlam0 : lapEig2D (lap2PairEquiv 0) = 2 := by
    rw [hl0, lapEig2D, lapEig2DNat]; norm_num
  rw [h00, lap2OpOnCore_repr, hlam0]
  dsimp only [a₂, a₀]; push_cast; ring

end DirichletLaplacian2D

end

end Papers.arxiv_2303_11627
