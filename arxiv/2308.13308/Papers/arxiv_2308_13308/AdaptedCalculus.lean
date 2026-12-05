module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christos Savvopoulos, Panayiotis Stavrinos,
   "Anisotropic Conformal Dark Gravity on the Lorentz Tangent Bundle Spacetime",
   arXiv:2308.13308 (v1), https://arxiv.org/abs/2308.13308, DOI:
   https://doi.org/10.1103/PhysRevD.108.044048. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_13308.Defs

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
import TauCeti.Analysis.Calculus.ContDiff.Differentiable

/-!
# Adapted Tangent-Bundle Differential Calculus and Inverse Metric Derivatives

Proves the inverse-metric Christoffel derivative identity `∂_ρ γ^{μλ}`, exponential and
logarithmic chain rules, linearity and Leibniz rules for `horizPartial`, `vertPartial`, and
`adaptedDeriv`, and the adapted horizontal commutator identity
`δ_σ (δ_ρ φ) - δ_ρ (δ_σ φ) = -∑ c, R^c_{ρσ} ∂̄_c φ`.

## Main declarations

* `partialDeriv_metricInv_eq_christoffel`.
* `horizPartial_eq_fderiv`, `vertPartial_eq_fderiv`, `adaptedDeriv_eq_fderiv`.
* `horizPartial_exp`, `vertPartial_exp`, `adaptedDeriv_exp`, `vertPartial_log`.
* `horizPartial_sub`, `vertPartial_sub`, `horizPartial_sum_mul`, `vertPartial_sum_mul`.
* `adaptedDeriv_conformalMetricMatrix`, `vertPartial_conformalMetricMatrix`.
* `differentiableAt_horizPartial`, `differentiableAt_vertPartial`, `adaptedDeriv_comm_sub`.

## Source correspondence

* `apssamp.tex` (Sec. 2): adapted horizontal frame derivations `δ_μ`, inverse metric
  derivative identities, and commutator `δ_{[σ} δ_{ρ]} φ` appearing in curvature expansions.
-/

public section

noncomputable section

namespace Papers.arxiv_2308_13308

open Filter Matrix Set Topology
open scoped ContDiff

section InverseMetricDeriv

variable {n : ℕ}

private lemma differentiableAt_det_of_entries
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : E → Matrix (Fin n) (Fin n) ℝ} {x : E}
    (hM : ∀ i j : Fin n, DifferentiableAt ℝ (fun z ↦ M z i j) x) :
    DifferentiableAt ℝ (fun z ↦ (M z).det) x := by
  have hprod (σ : Equiv.Perm (Fin n)) :
      DifferentiableAt ℝ (fun z ↦ ∏ i : Fin n, M z (σ i) i) x := by
    suffices ∀ s : Finset (Fin n), DifferentiableAt ℝ (fun z ↦ ∏ i ∈ s, M z (σ i) i) x from
      this Finset.univ
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      have heq : (fun z ↦ ∏ i ∈ insert a s, M z (σ i) i) =
          fun z ↦ M z (σ a) a * ∏ i ∈ s, M z (σ i) i := by
        ext z; rw [Finset.prod_insert ha]
      rw [heq]
      exact (hM (σ a) a).mul ih
  have hfun : (fun z ↦ (M z).det) =
      fun z ↦ ∑ σ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin n, M z (σ i) i := by
    ext z
    simp only [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Units.smul_def, zsmul_eq_mul]
  rw [hfun]
  exact DifferentiableAt.fun_sum fun σ _ ↦ (hprod σ).const_mul _

/-- Derivative of the inverse metric matrix in terms of `baseChristoffel`:
`∂_ρ γ^{μλ} = -∑ κ, (γ^μ_{κρ} γ^{κλ} + γ^λ_{κρ} γ^{μκ})`. -/
theorem partialDeriv_metricInv_eq_christoffel
    {γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hγ : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ γ z)
    (hsymm : ∀ᶠ z in 𝓝 x, (γ z).toBilinForm.IsSymm) (hnd : (γ x).toBilinForm.Nondegenerate)
    (mu lam rho : Fin n) :
    FinslerGeometry.partialDeriv (fun z ↦ metricInv γ z mu lam) x rho =
      -∑ kap : Fin n,
        (baseChristoffel γ x mu rho kap * metricInv γ x kap lam +
          baseChristoffel γ x lam rho kap * metricInv γ x mu kap) := by
  have hmat_diff : ∀ i j : Fin n, DifferentiableAt ℝ (fun z ↦ metricMatrix γ z i j) x :=
    fun i j ↦ by
      have hfun : (fun z ↦ metricMatrix γ z i j) =
          fun z ↦ γ z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
        ext z; simp [metricMatrix_apply]
      rw [hfun]
      exact (hγ.self_of_nhds.clm_apply (differentiableAt_const _)).clm_apply
        (differentiableAt_const _)
  have hdet_diff : DifferentiableAt ℝ (fun z ↦ (metricMatrix γ z).det) x :=
    differentiableAt_det_of_entries hmat_diff
  have hdet_ne : (metricMatrix γ x).det ≠ 0 := (isUnit_det_metricMatrix hnd).ne_zero
  have hdet_nhds : ∀ᶠ z in 𝓝 x, (metricMatrix γ z).det ≠ 0 :=
    hdet_diff.continuousAt.eventually_ne hdet_ne
  have hnd_nhds : ∀ᶠ z in 𝓝 x, (γ z).toBilinForm.Nondegenerate := by
    refine hdet_nhds.mono fun z hz ↦ ?_
    rw [metricMatrix_eq_toMatrix₂] at hz
    exact (LinearMap.nondegenerate_iff_det_ne_zero
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis).mpr hz
  have hadj_diff : ∀ i j : Fin n,
      DifferentiableAt ℝ (fun z ↦ (metricMatrix γ z).adjugate i j) x := fun i j ↦ by
    have hfun : (fun z ↦ (metricMatrix γ z).adjugate i j) =
        fun z ↦ ((metricMatrix γ z).updateRow j (Pi.single i (1 : ℝ))).det := by
      ext z; simp [Matrix.adjugate_apply]
    rw [hfun]
    refine differentiableAt_det_of_entries fun a b ↦ ?_
    by_cases ha : a = j
    · subst ha; simp [Matrix.updateRow_self, differentiableAt_const]
    · simp only [Matrix.updateRow_ne ha]; exact hmat_diff a b
  have hinv_entry : ∀ i j : Fin n, DifferentiableAt ℝ (fun z ↦ metricInv γ z i j) x :=
    fun i j ↦ by
      have heq : (fun z ↦ metricInv γ z i j) =ᶠ[𝓝 x]
          fun z ↦ (metricMatrix γ z).det⁻¹ * (metricMatrix γ z).adjugate i j := by
        refine hdet_nhds.mono fun z hz ↦ ?_
        have hinv : (metricMatrix γ z)⁻¹ = (metricMatrix γ z).det⁻¹ • (metricMatrix γ z).adjugate :=
          Matrix.inv_eq_left_inv
            (by rw [smul_mul_assoc, Matrix.adjugate_mul, smul_smul, inv_mul_cancel₀ hz, one_smul])
        have hij := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M i j) hinv
        simpa [metricInv_def, Matrix.smul_apply, smul_eq_mul] using hij
      exact ((hdet_diff.inv hdet_ne).mul (hadj_diff i j)).congr_of_eventuallyEq heq
  have hprod (nu : Fin n) :
      (fun z ↦ ∑ k : Fin n, metricInv γ z mu k * metricMatrix γ z k nu) =ᶠ[𝓝 x]
        fun _ ↦ (if mu = nu then (1 : ℝ) else 0) :=
    hnd_nhds.mono fun z hz ↦ sum_metricInv_mul_metricMatrix hz mu nu
  have hderiv_zero (nu : Fin n) :
      FinslerGeometry.partialDeriv
          (fun z ↦ ∑ k : Fin n, metricInv γ z mu k * metricMatrix γ z k nu) x rho = 0 := by
    rw [FinslerGeometry.partialDeriv_apply, (hprod nu).fderiv_eq, fderiv_const_apply]; rfl
  have hleibniz (nu : Fin n) :
      FinslerGeometry.partialDeriv
          (fun z ↦ ∑ k : Fin n, metricInv γ z mu k * metricMatrix γ z k nu) x rho =
        ∑ k : Fin n,
          (FinslerGeometry.partialDeriv (fun z ↦ metricInv γ z mu k) x rho *
              metricMatrix γ x k nu +
            metricInv γ x mu k *
              FinslerGeometry.partialDeriv (fun z ↦ metricMatrix γ z k nu) x rho) := by
    rw [FinslerGeometry.partialDeriv_apply]
    have hdsum : HasFDerivAt
        (fun z ↦ ∑ k : Fin n, metricInv γ z mu k * metricMatrix γ z k nu)
        (∑ k : Fin n,
          (metricInv γ x mu k • fderiv ℝ (fun z ↦ metricMatrix γ z k nu) x +
            metricMatrix γ x k nu • fderiv ℝ (fun z ↦ metricInv γ z mu k) x)) x :=
      HasFDerivAt.fun_sum fun k _ ↦ (hinv_entry mu k).hasFDerivAt.mul (hmat_diff k nu).hasFDerivAt
    rw [hdsum.fderiv]
    simp only [FunLike.coe_sum, Finset.sum_apply, add_apply, smul_apply, smul_eq_mul,
      FinslerGeometry.partialDeriv_apply]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hstep1 :
      ∑ nu : Fin n,
        (∑ k : Fin n,
          FinslerGeometry.partialDeriv (fun z ↦ metricInv γ z mu k) x rho *
            metricMatrix γ x k nu) * metricInv γ x nu lam =
      -∑ nu : Fin n,
        (∑ k : Fin n,
          metricInv γ x mu k *
            FinslerGeometry.partialDeriv (fun z ↦ metricMatrix γ z k nu) x rho) *
          metricInv γ x nu lam := by
    have h0 : ∑ nu : Fin n,
        (∑ k : Fin n,
          (FinslerGeometry.partialDeriv (fun z ↦ metricInv γ z mu k) x rho *
              metricMatrix γ x k nu +
            metricInv γ x mu k *
              FinslerGeometry.partialDeriv (fun z ↦ metricMatrix γ z k nu) x rho)) *
          metricInv γ x nu lam = 0 := by
      refine Finset.sum_eq_zero fun nu _ ↦ ?_
      rw [← hleibniz nu, hderiv_zero nu, zero_mul]
    simp only [Finset.sum_add_distrib, add_mul] at h0
    linarith
  have hLHS :
      ∑ nu : Fin n,
        (∑ k : Fin n,
          FinslerGeometry.partialDeriv (fun z ↦ metricInv γ z mu k) x rho *
            metricMatrix γ x k nu) * metricInv γ x nu lam =
        FinslerGeometry.partialDeriv (fun z ↦ metricInv γ z mu lam) x rho := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [mul_assoc, ← Finset.mul_sum, sum_metricMatrix_mul_metricInv hnd, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hLHS] at hstep1
  rw [hstep1]
  congr 1
  calc ∑ nu : Fin n,
        (∑ k : Fin n,
          metricInv γ x mu k *
            FinslerGeometry.partialDeriv (fun z ↦ metricMatrix γ z k nu) x rho) *
          metricInv γ x nu lam
      = ∑ nu : Fin n, ∑ k : Fin n,
          metricInv γ x mu k *
            (∑ alpha : Fin n,
              (baseChristoffel γ x alpha rho k * metricMatrix γ x alpha nu +
                baseChristoffel γ x alpha rho nu * metricMatrix γ x k alpha)) *
            metricInv γ x nu lam := by
        refine Finset.sum_congr rfl fun nu _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [partialDeriv_metricMatrix_eq_christoffel hγ.self_of_nhds hsymm hnd k nu rho]
    _ = ∑ kap : Fin n,
        (baseChristoffel γ x mu rho kap * metricInv γ x kap lam +
          baseChristoffel γ x lam rho kap * metricInv γ x mu kap) := by
        have hpart1 :
            ∑ nu : Fin n, ∑ k : Fin n, ∑ alpha : Fin n,
              metricInv γ x mu k * (baseChristoffel γ x alpha rho k * metricMatrix γ x alpha nu) *
                metricInv γ x nu lam =
              ∑ k : Fin n, baseChristoffel γ x lam rho k * metricInv γ x mu k := by
          calc ∑ nu : Fin n, ∑ k : Fin n, ∑ alpha : Fin n,
                metricInv γ x mu k * (baseChristoffel γ x alpha rho k * metricMatrix γ x alpha nu) *
                  metricInv γ x nu lam
              = ∑ k : Fin n, ∑ alpha : Fin n,
                  metricInv γ x mu k * baseChristoffel γ x alpha rho k *
                    (∑ nu : Fin n, metricMatrix γ x alpha nu * metricInv γ x nu lam) := by
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun k _ ↦ ?_
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun alpha _ ↦ ?_
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun nu _ ↦ by ring
            _ = ∑ k : Fin n, baseChristoffel γ x lam rho k * metricInv γ x mu k := by
                  refine Finset.sum_congr rfl fun k _ ↦ ?_
                  simp only [sum_metricMatrix_mul_metricInv hnd, mul_ite, mul_one, mul_zero,
                    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
                  ring
        have hpart2 :
            ∑ nu : Fin n, ∑ k : Fin n, ∑ alpha : Fin n,
              metricInv γ x mu k * (baseChristoffel γ x alpha rho nu * metricMatrix γ x k alpha) *
                metricInv γ x nu lam =
              ∑ nu : Fin n, baseChristoffel γ x mu rho nu * metricInv γ x nu lam := by
          have hswap :
              ∑ nu : Fin n, ∑ k : Fin n, ∑ alpha : Fin n,
                metricInv γ x mu k * (baseChristoffel γ x alpha rho nu * metricMatrix γ x k alpha) *
                  metricInv γ x nu lam =
                ∑ nu : Fin n, ∑ alpha : Fin n,
                  (∑ k : Fin n, metricInv γ x mu k * metricMatrix γ x k alpha) *
                    (baseChristoffel γ x alpha rho nu * metricInv γ x nu lam) := by
            refine Finset.sum_congr rfl fun nu _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun alpha _ ↦ ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ ↦ by ring
          rw [hswap]
          refine Finset.sum_congr rfl fun nu _ ↦ ?_
          simp only [sum_metricInv_mul_metricMatrix hnd, ite_mul, one_mul, zero_mul,
            Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        simp_rw [Finset.mul_sum, Finset.sum_mul, mul_add, add_mul, Finset.sum_add_distrib]
        rw [hpart1, hpart2]
        ring

end InverseMetricDeriv

section DerivCalculus

variable {n : ℕ}

private lemma hasFDerivAt_pair_left {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {ψ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → G}
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)} (hψ : DifferentiableAt ℝ ψ p) :
    HasFDerivAt (fun z ↦ ψ (z, p.2))
      ((fderiv ℝ ψ p).comp (ContinuousLinearMap.inl ℝ _ _)) p.1 := by
  have hp : HasFDerivAt ψ (fderiv ℝ ψ p) (p.1, p.2) := by simpa [Prod.mk.eta] using hψ.hasFDerivAt
  exact hp.comp p.1 (((hasFDerivAt_id p.1).prodMk (hasFDerivAt_const p.2 p.1)).congr_fderiv
    (ContinuousLinearMap.ext fun _ ↦ rfl))

private lemma hasFDerivAt_pair_right {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {ψ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → G}
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)} (hψ : DifferentiableAt ℝ ψ p) :
    HasFDerivAt (fun w ↦ ψ (p.1, w))
      ((fderiv ℝ ψ p).comp (ContinuousLinearMap.inr ℝ _ _)) p.2 := by
  have hp : HasFDerivAt ψ (fderiv ℝ ψ p) (p.1, p.2) := by simpa [Prod.mk.eta] using hψ.hasFDerivAt
  exact hp.comp p.2 (((hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)).congr_fderiv
    (ContinuousLinearMap.ext fun _ ↦ rfl))

private lemma differentiableAt_pair_left
    {ψ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)} (hψ : DifferentiableAt ℝ ψ p) :
    DifferentiableAt ℝ (fun z ↦ ψ (z, p.2)) p.1 :=
  (hasFDerivAt_pair_left hψ).differentiableAt

private lemma differentiableAt_pair_right
    {ψ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)} (hψ : DifferentiableAt ℝ ψ p) :
    DifferentiableAt ℝ (fun w ↦ ψ (p.1, w)) p.2 :=
  (hasFDerivAt_pair_right hψ).differentiableAt

/-- Expressing `horizPartial φ μ p` as `fderiv ℝ φ p (e_μ, 0)`. -/
theorem horizPartial_eq_fderiv
    {φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)} (hφ : DifferentiableAt ℝ φ p)
    (mu : Fin n) :
    horizPartial φ mu p = fderiv ℝ φ p (EuclideanSpace.single mu 1, 0) := by
  rw [horizPartial_apply, (hasFDerivAt_pair_left hφ).fderiv]; rfl

/-- Expressing `vertPartial φ a p` as `fderiv ℝ φ p (0, e_a)`. -/
theorem vertPartial_eq_fderiv
    {φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)} (hφ : DifferentiableAt ℝ φ p)
    (a : Fin n) :
    vertPartial φ a p = fderiv ℝ φ p (0, EuclideanSpace.single a 1) := by
  rw [vertPartial_apply, (hasFDerivAt_pair_right hφ).fderiv]; rfl

/-- Expressing `adaptedDeriv N φ μ p` in terms of `fderiv ℝ φ p`. -/
theorem adaptedDeriv_eq_fderiv
    (N : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ)
    {φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)} (hφ : DifferentiableAt ℝ φ p)
    (mu : Fin n) :
    adaptedDeriv N φ mu p =
      fderiv ℝ φ p (EuclideanSpace.single mu 1, 0) -
        ∑ c : Fin n, N p c mu * fderiv ℝ φ p (0, EuclideanSpace.single c 1) := by
  rw [adaptedDeriv_def, horizPartial_eq_fderiv hφ]
  congr 1
  exact Finset.sum_congr rfl fun c _ ↦ by rw [vertPartial_eq_fderiv hφ]

/-- Chain rule for `horizPartial (Real.exp ∘ f)`. -/
theorem horizPartial_exp
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hf : DifferentiableAt ℝ f p) (mu : Fin n) :
    horizPartial (fun q ↦ Real.exp (f q)) mu p = Real.exp (f p) * horizPartial f mu p := by
  have hd := differentiableAt_pair_left hf
  rw [horizPartial_apply, horizPartial_apply]
  change fderiv ℝ (Real.exp ∘ fun z ↦ f (z, p.2)) p.1 (EuclideanSpace.single mu 1) = _
  rw [((Real.hasDerivAt_exp (f (p.1, p.2))).comp_hasFDerivAt p.1 hd.hasFDerivAt).fderiv]
  simp only [smul_apply, smul_eq_mul]

/-- Chain rule for `vertPartial (Real.exp ∘ f)`. -/
theorem vertPartial_exp
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hf : DifferentiableAt ℝ f p) (a : Fin n) :
    vertPartial (fun q ↦ Real.exp (f q)) a p = Real.exp (f p) * vertPartial f a p := by
  have hd := differentiableAt_pair_right hf
  rw [vertPartial_apply, vertPartial_apply]
  change fderiv ℝ (Real.exp ∘ fun w ↦ f (p.1, w)) p.2 (EuclideanSpace.single a 1) = _
  rw [((Real.hasDerivAt_exp (f (p.1, p.2))).comp_hasFDerivAt p.2 hd.hasFDerivAt).fderiv]
  simp only [smul_apply, smul_eq_mul]

/-- Chain rule for `adaptedDeriv N (Real.exp ∘ f)`. -/
theorem adaptedDeriv_exp
    (N : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ)
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hf : DifferentiableAt ℝ f p) (mu : Fin n) :
    adaptedDeriv N (fun q ↦ Real.exp (f q)) mu p = Real.exp (f p) * adaptedDeriv N f mu p := by
  rw [adaptedDeriv_def, adaptedDeriv_def, horizPartial_exp hf, mul_sub]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [vertPartial_exp hf]; ring

/-- Chain rule for `vertPartial (Real.log ∘ σ)`. -/
theorem vertPartial_log
    {σ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hσ : DifferentiableAt ℝ σ p) (hσ_ne : σ p ≠ 0) (a : Fin n) :
    vertPartial (fun q ↦ Real.log (σ q)) a p = vertPartial σ a p / σ p := by
  have hd := differentiableAt_pair_right hσ
  rw [vertPartial_apply, vertPartial_apply]
  change fderiv ℝ (Real.log ∘ fun w ↦ σ (p.1, w)) p.2 (EuclideanSpace.single a 1) = _
  rw [((Real.hasDerivAt_log hσ_ne).comp_hasFDerivAt p.2 hd.hasFDerivAt).fderiv]
  simp only [smul_apply, smul_eq_mul]
  ring

/-- Subtraction rule for `horizPartial`. -/
theorem horizPartial_sub {f g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hf : DifferentiableAt ℝ (fun z ↦ f (z, p.2)) p.1)
    (hg : DifferentiableAt ℝ (fun z ↦ g (z, p.2)) p.1) (mu : Fin n) :
    horizPartial (fun q ↦ f q - g q) mu p = horizPartial f mu p - horizPartial g mu p := by
  simp only [horizPartial_apply]
  rw [(hf.hasFDerivAt.fun_sub hg.hasFDerivAt).fderiv, sub_apply]

/-- Subtraction rule for `vertPartial`. -/
theorem vertPartial_sub {f g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hf : DifferentiableAt ℝ (fun w ↦ f (p.1, w)) p.2)
    (hg : DifferentiableAt ℝ (fun w ↦ g (p.1, w)) p.2) (a : Fin n) :
    vertPartial (fun q ↦ f q - g q) a p = vertPartial f a p - vertPartial g a p := by
  simp only [vertPartial_apply]
  rw [(hf.hasFDerivAt.fun_sub hg.hasFDerivAt).fderiv, sub_apply]

/-- Leibniz rule for a finite sum of products under `horizPartial`. -/
theorem horizPartial_sum_mul
    {a b : Fin n → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (ha : ∀ c, DifferentiableAt ℝ (fun z ↦ a c (z, p.2)) p.1)
    (hb : ∀ c, DifferentiableAt ℝ (fun z ↦ b c (z, p.2)) p.1) (mu : Fin n) :
    horizPartial (fun q ↦ ∑ c : Fin n, a c q * b c q) mu p =
      ∑ c : Fin n, (horizPartial (a c) mu p * b c p + a c p * horizPartial (b c) mu p) := by
  rw [horizPartial_apply]
  have hd : HasFDerivAt (fun z ↦ ∑ c : Fin n, a c (z, p.2) * b c (z, p.2))
      (∑ c : Fin n, (a c p • fderiv ℝ (fun z ↦ b c (z, p.2)) p.1 +
        b c p • fderiv ℝ (fun z ↦ a c (z, p.2)) p.1)) p.1 :=
    HasFDerivAt.fun_sum fun c _ ↦ (ha c).hasFDerivAt.mul (hb c).hasFDerivAt
  rw [hd.fderiv]
  simp only [FunLike.coe_sum, Finset.sum_apply, add_apply, smul_apply, smul_eq_mul,
    horizPartial_apply]
  refine Finset.sum_congr rfl fun c _ ↦ by ring

/-- Leibniz rule for a finite sum of products under `vertPartial`. -/
theorem vertPartial_sum_mul
    {a b : Fin n → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (ha : ∀ c, DifferentiableAt ℝ (fun w ↦ a c (p.1, w)) p.2)
    (hb : ∀ c, DifferentiableAt ℝ (fun w ↦ b c (p.1, w)) p.2) (d : Fin n) :
    vertPartial (fun q ↦ ∑ c : Fin n, a c q * b c q) d p =
      ∑ c : Fin n, (vertPartial (a c) d p * b c p + a c p * vertPartial (b c) d p) := by
  rw [vertPartial_apply]
  have hd : HasFDerivAt (fun w ↦ ∑ c : Fin n, a c (p.1, w) * b c (p.1, w))
      (∑ c : Fin n, (a c p • fderiv ℝ (fun w ↦ b c (p.1, w)) p.2 +
        b c p • fderiv ℝ (fun w ↦ a c (p.1, w)) p.2)) p.2 :=
    HasFDerivAt.fun_sum fun c _ ↦ (ha c).hasFDerivAt.mul (hb c).hasFDerivAt
  rw [hd.fderiv]
  simp only [FunLike.coe_sum, Finset.sum_apply, add_apply, smul_apply, smul_eq_mul,
    vertPartial_apply]
  refine Finset.sum_congr rfl fun c _ ↦ by ring

/-- Adapted horizontal derivative of the conformal metric block `g_{μν} = e^f γ_{μν}`. -/
theorem adaptedDeriv_conformalMetricMatrix
    {γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    (N : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ)
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hγ : DifferentiableAt ℝ γ p.1) (hf : DifferentiableAt ℝ f p) (mu nu rho : Fin n) :
    adaptedDeriv N (fun q ↦ conformalMetricMatrix γ f q mu nu) rho p =
      Real.exp (f p) * adaptedDeriv N f rho p * metricMatrix γ p.1 mu nu +
        Real.exp (f p) * FinslerGeometry.partialDeriv (fun z ↦ metricMatrix γ z mu nu) p.1 rho := by
  have hexp_l : DifferentiableAt ℝ (fun z ↦ Real.exp (f (z, p.2))) p.1 :=
    (differentiableAt_pair_left hf).exp
  have hexp_r : DifferentiableAt ℝ (fun w ↦ Real.exp (f (p.1, w))) p.2 :=
    (differentiableAt_pair_right hf).exp
  have hγ_l : DifferentiableAt ℝ (fun z ↦ metricMatrix γ z mu nu) p.1 := by
    have hfun : (fun z ↦ metricMatrix γ z mu nu) =
        fun z ↦ γ z (EuclideanSpace.single mu 1) (EuclideanSpace.single nu 1) := by
      ext z; simp [metricMatrix_apply]
    rw [hfun]
    exact (hγ.clm_apply (differentiableAt_const _)).clm_apply (differentiableAt_const _)
  have hH_prod : horizPartial (fun q ↦ conformalMetricMatrix γ f q mu nu) rho p =
      Real.exp (f p) * horizPartial f rho p * metricMatrix γ p.1 mu nu +
        Real.exp (f p) * FinslerGeometry.partialDeriv (fun z ↦ metricMatrix γ z mu nu) p.1 rho := by
    rw [horizPartial_apply]
    have hd := hexp_l.hasFDerivAt.mul hγ_l.hasFDerivAt
    have hfun : (fun z ↦ conformalMetricMatrix γ f (z, p.2) mu nu) =
        (fun z ↦ Real.exp (f (z, p.2))) * fun z ↦ metricMatrix γ z mu nu := by
      ext z; simp [conformalMetricMatrix_apply]
    rw [hfun, hd.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul]
    have h1 := horizPartial_exp hf rho
    rw [horizPartial_apply] at h1
    rw [h1, FinslerGeometry.partialDeriv_apply]
    ring
  have hV_prod (c : Fin n) : vertPartial (fun q ↦ conformalMetricMatrix γ f q mu nu) c p =
      Real.exp (f p) * vertPartial f c p * metricMatrix γ p.1 mu nu := by
    rw [vertPartial_apply]
    have hd := hexp_r.hasFDerivAt.mul_const (metricMatrix γ p.1 mu nu)
    have hfun : (fun w ↦ conformalMetricMatrix γ f (p.1, w) mu nu) =
        fun w ↦ Real.exp (f (p.1, w)) * metricMatrix γ p.1 mu nu := by
      ext w; simp [conformalMetricMatrix_apply]
    rw [hfun, hd.fderiv]
    simp only [smul_apply, smul_eq_mul]
    have h1 := vertPartial_exp hf c
    rw [vertPartial_apply] at h1
    rw [h1]; ring
  rw [adaptedDeriv_def, hH_prod]
  simp_rw [hV_prod]
  rw [adaptedDeriv_def]
  have hs :
      ∑ c : Fin n, N p c rho * (Real.exp (f p) * vertPartial f c p * metricMatrix γ p.1 mu nu) =
        Real.exp (f p) * metricMatrix γ p.1 mu nu * ∑ c : Fin n, N p c rho * vertPartial f c p := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ ↦ by ring
  rw [hs]; ring

/-- Vertical partial derivative of the conformal metric block `g_{ab} = e^f γ_{ab}`. -/
theorem vertPartial_conformalMetricMatrix
    (γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hf : DifferentiableAt ℝ f p) (a b d : Fin n) :
    vertPartial (fun q ↦ conformalMetricMatrix γ f q a b) d p =
      Real.exp (f p) * vertPartial f d p * metricMatrix γ p.1 a b := by
  have hexp_r := (differentiableAt_pair_right hf).exp
  rw [vertPartial_apply]
  have hd := hexp_r.hasFDerivAt.mul_const (metricMatrix γ p.1 a b)
  have hfun : (fun w ↦ conformalMetricMatrix γ f (p.1, w) a b) =
      fun w ↦ Real.exp (f (p.1, w)) * metricMatrix γ p.1 a b := by
    ext w; simp [conformalMetricMatrix_apply]
  rw [hfun, hd.fderiv]
  simp only [smul_apply, smul_eq_mul]
  have h1 := vertPartial_exp hf d
  rw [vertPartial_apply] at h1
  rw [h1]; ring

private lemma horizPartial_horizPartial_eq_sndFDeriv
    {φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hφ : ContDiffAt ℝ 2 φ p) (rho sigma : Fin n) :
    horizPartial (horizPartial φ rho) sigma p =
      fderiv ℝ (fderiv ℝ φ) p (EuclideanSpace.single sigma 1, 0)
        (EuclideanSpace.single rho 1, 0) := by
  have hφ_nhds : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ φ q :=
    hφ.eventually_differentiableAt one_le_two
  have hφ_left : ∀ᶠ z in 𝓝 p.1, DifferentiableAt ℝ φ (z, p.2) :=
    (continuousAt_id.prodMk continuousAt_const).eventually
      (by simpa [Prod.mk.eta] using hφ_nhds)
  have heq : (fun z ↦ horizPartial φ rho (z, p.2)) =ᶠ[𝓝 p.1]
      fun z ↦ fderiv ℝ φ (z, p.2) (EuclideanSpace.single rho 1, 0) :=
    hφ_left.mono fun z hz ↦ horizPartial_eq_fderiv hz rho
  have hd_fd : DifferentiableAt ℝ (fderiv ℝ φ) p :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hfd_comp := (hasFDerivAt_pair_left hd_fd).clm_apply
    (hasFDerivAt_const (EuclideanSpace.single rho 1, 0) p.1)
  rw [horizPartial_apply, heq.fderiv_eq, hfd_comp.fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply, zero_apply,
    ContinuousLinearMap.flip_apply, map_zero, zero_add]
  rfl

private lemma vertPartial_horizPartial_eq_sndFDeriv
    {φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hφ : ContDiffAt ℝ 2 φ p) (rho a : Fin n) :
    vertPartial (horizPartial φ rho) a p =
      fderiv ℝ (fderiv ℝ φ) p (0, EuclideanSpace.single a 1)
        (EuclideanSpace.single rho 1, 0) := by
  have hφ_nhds : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ φ q :=
    hφ.eventually_differentiableAt one_le_two
  have hφ_right : ∀ᶠ w in 𝓝 p.2, DifferentiableAt ℝ φ (p.1, w) :=
    (continuousAt_const.prodMk continuousAt_id).eventually
      (by simpa [Prod.mk.eta] using hφ_nhds)
  have heq : (fun w ↦ horizPartial φ rho (p.1, w)) =ᶠ[𝓝 p.2]
      fun w ↦ fderiv ℝ φ (p.1, w) (EuclideanSpace.single rho 1, 0) :=
    hφ_right.mono fun w hw ↦ horizPartial_eq_fderiv hw rho
  have hd_fd : DifferentiableAt ℝ (fderiv ℝ φ) p :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hfd_comp := (hasFDerivAt_pair_right hd_fd).clm_apply
    (hasFDerivAt_const (EuclideanSpace.single rho 1, 0) p.2)
  rw [vertPartial_apply, heq.fderiv_eq, hfd_comp.fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply, zero_apply,
    ContinuousLinearMap.flip_apply, map_zero, zero_add]
  rfl

private lemma horizPartial_vertPartial_eq_sndFDeriv
    {φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hφ : ContDiffAt ℝ 2 φ p) (a sigma : Fin n) :
    horizPartial (vertPartial φ a) sigma p =
      fderiv ℝ (fderiv ℝ φ) p (EuclideanSpace.single sigma 1, 0)
        (0, EuclideanSpace.single a 1) := by
  have hφ_nhds : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ φ q :=
    hφ.eventually_differentiableAt one_le_two
  have hφ_left : ∀ᶠ z in 𝓝 p.1, DifferentiableAt ℝ φ (z, p.2) :=
    (continuousAt_id.prodMk continuousAt_const).eventually
      (by simpa [Prod.mk.eta] using hφ_nhds)
  have heq : (fun z ↦ vertPartial φ a (z, p.2)) =ᶠ[𝓝 p.1]
      fun z ↦ fderiv ℝ φ (z, p.2) (0, EuclideanSpace.single a 1) :=
    hφ_left.mono fun z hz ↦ vertPartial_eq_fderiv hz a
  have hd_fd : DifferentiableAt ℝ (fderiv ℝ φ) p :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hfd_comp := (hasFDerivAt_pair_left hd_fd).clm_apply
    (hasFDerivAt_const (0, EuclideanSpace.single a 1) p.1)
  rw [horizPartial_apply, heq.fderiv_eq, hfd_comp.fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply, zero_apply,
    ContinuousLinearMap.flip_apply, map_zero, zero_add]
  rfl

private lemma vertPartial_vertPartial_eq_sndFDeriv
    {φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hφ : ContDiffAt ℝ 2 φ p) (a b : Fin n) :
    vertPartial (vertPartial φ a) b p =
      fderiv ℝ (fderiv ℝ φ) p (0, EuclideanSpace.single b 1)
        (0, EuclideanSpace.single a 1) := by
  have hφ_nhds : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ φ q :=
    hφ.eventually_differentiableAt one_le_two
  have hφ_right : ∀ᶠ w in 𝓝 p.2, DifferentiableAt ℝ φ (p.1, w) :=
    (continuousAt_const.prodMk continuousAt_id).eventually
      (by simpa [Prod.mk.eta] using hφ_nhds)
  have heq : (fun w ↦ vertPartial φ a (p.1, w)) =ᶠ[𝓝 p.2]
      fun w ↦ fderiv ℝ φ (p.1, w) (0, EuclideanSpace.single a 1) :=
    hφ_right.mono fun w hw ↦ vertPartial_eq_fderiv hw a
  have hd_fd : DifferentiableAt ℝ (fderiv ℝ φ) p :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hfd_comp := (hasFDerivAt_pair_right hd_fd).clm_apply
    (hasFDerivAt_const (0, EuclideanSpace.single a 1) p.2)
  rw [vertPartial_apply, heq.fderiv_eq, hfd_comp.fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply, zero_apply,
    ContinuousLinearMap.flip_apply, map_zero, zero_add]
  rfl

/-- Differentiability of `horizPartial φ μ` at `p` when `φ` is `C²` at `p`. -/
theorem differentiableAt_horizPartial
    {φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hφ : ContDiffAt ℝ 2 φ p) (mu : Fin n) :
    DifferentiableAt ℝ (horizPartial φ mu) p := by
  have hφ_nhds : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ φ q :=
    hφ.eventually_differentiableAt one_le_two
  have heq : horizPartial φ mu =ᶠ[𝓝 p] fun q ↦ fderiv ℝ φ q (EuclideanSpace.single mu 1, 0) :=
    hφ_nhds.mono fun q hq ↦ horizPartial_eq_fderiv hq mu
  have hd_fd : DifferentiableAt ℝ (fderiv ℝ φ) p :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  exact (hd_fd.clm_apply (differentiableAt_const _)).congr_of_eventuallyEq heq

/-- Differentiability of `vertPartial φ a` at `p` when `φ` is `C²` at `p`. -/
theorem differentiableAt_vertPartial
    {φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hφ : ContDiffAt ℝ 2 φ p) (a : Fin n) :
    DifferentiableAt ℝ (vertPartial φ a) p := by
  have hφ_nhds : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ φ q :=
    hφ.eventually_differentiableAt one_le_two
  have heq : vertPartial φ a =ᶠ[𝓝 p] fun q ↦ fderiv ℝ φ q (0, EuclideanSpace.single a 1) :=
    hφ_nhds.mono fun q hq ↦ vertPartial_eq_fderiv hq a
  have hd_fd : DifferentiableAt ℝ (fderiv ℝ φ) p :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  exact (hd_fd.clm_apply (differentiableAt_const _)).congr_of_eventuallyEq heq

/-- Commutator of adapted horizontal derivatives:
`δ_σ (δ_ρ φ) - δ_ρ (δ_σ φ) = -∑ c, R^c_{ρσ} ∂̄_c φ`. -/
theorem adaptedDeriv_comm_sub
    (N : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ)
    {φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hφ : ContDiffAt ℝ 2 φ p)
    (hN : ∀ c k, DifferentiableAt ℝ (fun q ↦ N q c k) p)
    (rho sigma : Fin n) :
    adaptedDeriv N (adaptedDeriv N φ rho) sigma p -
        adaptedDeriv N (adaptedDeriv N φ sigma) rho p =
      -∑ c : Fin n, nonlinIntegrability N p c rho sigma * vertPartial φ c p := by
  have hN_l : ∀ c k, DifferentiableAt ℝ (fun z ↦ N (z, p.2) c k) p.1 :=
    fun c k ↦ differentiableAt_pair_left (hN c k)
  have hN_r : ∀ c k, DifferentiableAt ℝ (fun w ↦ N (p.1, w) c k) p.2 :=
    fun c k ↦ differentiableAt_pair_right (hN c k)
  have hH_l : ∀ k, DifferentiableAt ℝ (fun z ↦ horizPartial φ k (z, p.2)) p.1 :=
    fun k ↦ differentiableAt_pair_left (differentiableAt_horizPartial hφ k)
  have hH_r : ∀ k, DifferentiableAt ℝ (fun w ↦ horizPartial φ k (p.1, w)) p.2 :=
    fun k ↦ differentiableAt_pair_right (differentiableAt_horizPartial hφ k)
  have hV_l : ∀ c, DifferentiableAt ℝ (fun z ↦ vertPartial φ c (z, p.2)) p.1 :=
    fun c ↦ differentiableAt_pair_left (differentiableAt_vertPartial hφ c)
  have hV_r : ∀ c, DifferentiableAt ℝ (fun w ↦ vertPartial φ c (p.1, w)) p.2 :=
    fun c ↦ differentiableAt_pair_right (differentiableAt_vertPartial hφ c)
  have hsum_l (k : Fin n) :
      DifferentiableAt ℝ (fun z ↦ ∑ c : Fin n, N (z, p.2) c k * vertPartial φ c (z, p.2)) p.1 :=
    DifferentiableAt.fun_sum fun c _ ↦ (hN_l c k).mul (hV_l c)
  have hsum_r (k : Fin n) :
      DifferentiableAt ℝ (fun w ↦ ∑ c : Fin n, N (p.1, w) c k * vertPartial φ c (p.1, w)) p.2 :=
    DifferentiableAt.fun_sum fun c _ ↦ (hN_r c k).mul (hV_r c)
  have hexpand (r s : Fin n) :
      adaptedDeriv N (adaptedDeriv N φ r) s p =
        horizPartial (horizPartial φ r) s p -
          ∑ c : Fin n, (horizPartial (fun q ↦ N q c r) s p * vertPartial φ c p +
            N p c r * horizPartial (vertPartial φ c) s p) -
          ∑ d : Fin n, N p d s * (vertPartial (horizPartial φ r) d p -
            ∑ c : Fin n, (vertPartial (fun q ↦ N q c r) d p * vertPartial φ c p +
              N p c r * vertPartial (vertPartial φ c) d p)) := by
    rw [adaptedDeriv_def]
    have h1 : horizPartial (adaptedDeriv N φ r) s p =
        horizPartial (horizPartial φ r) s p -
          ∑ c : Fin n, (horizPartial (fun q ↦ N q c r) s p * vertPartial φ c p +
            N p c r * horizPartial (vertPartial φ c) s p) := by
      have hfun : adaptedDeriv N φ r = fun q ↦ horizPartial φ r q -
          ∑ c : Fin n, N q c r * vertPartial φ c q := by ext q; exact adaptedDeriv_def N φ r q
      rw [hfun, horizPartial_sub (hH_l r) (hsum_l r) s,
        horizPartial_sum_mul (fun c ↦ hN_l c r) hV_l s]
    have h2 : ∀ d : Fin n, vertPartial (adaptedDeriv N φ r) d p =
        vertPartial (horizPartial φ r) d p -
          ∑ c : Fin n, (vertPartial (fun q ↦ N q c r) d p * vertPartial φ c p +
            N p c r * vertPartial (vertPartial φ c) d p) := fun d ↦ by
      have hfun : adaptedDeriv N φ r = fun q ↦ horizPartial φ r q -
          ∑ c : Fin n, N q c r * vertPartial φ c q := by ext q; exact adaptedDeriv_def N φ r q
      rw [hfun, vertPartial_sub (hH_r r) (hsum_r r) d,
        vertPartial_sum_mul (fun c ↦ hN_r c r) hV_r d]
    rw [h1]
    congr 1
    exact Finset.sum_congr rfl fun d _ ↦ by rw [h2 d]
  rw [hexpand rho sigma, hexpand sigma rho]
  have hsymm := (hφ.isSymmSndFDerivAt (by simp)).eq
  have h_hh : horizPartial (horizPartial φ rho) sigma p =
      horizPartial (horizPartial φ sigma) rho p := by
    rw [horizPartial_horizPartial_eq_sndFDeriv hφ, horizPartial_horizPartial_eq_sndFDeriv hφ, hsymm]
  have h_mix (r s c : Fin n) :
      horizPartial (vertPartial φ c) s p = vertPartial (horizPartial φ s) c p := by
    rw [horizPartial_vertPartial_eq_sndFDeriv hφ, vertPartial_horizPartial_eq_sndFDeriv hφ, hsymm]
  have h_vv (c d : Fin n) :
      vertPartial (vertPartial φ c) d p = vertPartial (vertPartial φ d) c p := by
    rw [vertPartial_vertPartial_eq_sndFDeriv hφ, vertPartial_vertPartial_eq_sndFDeriv hφ, hsymm]
  have h_nl_expand (c : Fin n) :
      nonlinIntegrability N p c rho sigma =
        (horizPartial (fun q ↦ N q c rho) sigma p -
          ∑ d : Fin n, N p d sigma * vertPartial (fun q ↦ N q c rho) d p) -
        (horizPartial (fun q ↦ N q c sigma) rho p -
          ∑ d : Fin n, N p d rho * vertPartial (fun q ↦ N q c sigma) d p) := by
    simp only [nonlinIntegrability_def, adaptedDeriv_def]
  simp_rw [h_nl_expand, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
  have h_double_N :
      ∑ d : Fin n, N p d sigma * (vertPartial (horizPartial φ rho) d p -
        ∑ c : Fin n, (vertPartial (fun q ↦ N q c rho) d p * vertPartial φ c p +
          N p c rho * vertPartial (vertPartial φ c) d p)) -
      ∑ d : Fin n, N p d rho * (vertPartial (horizPartial φ sigma) d p -
        ∑ c : Fin n, (vertPartial (fun q ↦ N q c sigma) d p * vertPartial φ c p +
          N p c sigma * vertPartial (vertPartial φ c) d p)) =
      (∑ d : Fin n, N p d sigma * vertPartial (horizPartial φ rho) d p -
        ∑ d : Fin n, N p d rho * vertPartial (horizPartial φ sigma) d p) -
      (∑ c : Fin n, ∑ d : Fin n, N p d sigma * vertPartial (fun q ↦ N q c rho) d p *
          vertPartial φ c p -
        ∑ c : Fin n, ∑ d : Fin n, N p d rho * vertPartial (fun q ↦ N q c sigma) d p *
          vertPartial φ c p) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, mul_add, Finset.sum_add_distrib]
    have hvv_eq :
        ∑ d : Fin n, ∑ c : Fin n, N p d sigma * (N p c rho * vertPartial (vertPartial φ c) d p) =
          ∑ d : Fin n, ∑ c : Fin n,
            N p d rho * (N p c sigma * vertPartial (vertPartial φ c) d p) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
      rw [h_vv c d]; ring
    have hsw1 :
        ∑ d : Fin n, ∑ c : Fin n,
            N p d sigma * (vertPartial (fun q ↦ N q c rho) d p * vertPartial φ c p) =
          ∑ c : Fin n, ∑ d : Fin n,
            N p d sigma * vertPartial (fun q ↦ N q c rho) d p * vertPartial φ c p := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ by ring
    have hsw2 :
        ∑ d : Fin n, ∑ c : Fin n,
            N p d rho * (vertPartial (fun q ↦ N q c sigma) d p * vertPartial φ c p) =
          ∑ c : Fin n, ∑ d : Fin n,
            N p d rho * vertPartial (fun q ↦ N q c sigma) d p * vertPartial φ c p := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ by ring
    rw [hvv_eq, hsw1, hsw2]
    ring
  have h_mix_cancel :
      ∑ c : Fin n, (horizPartial (fun q ↦ N q c rho) sigma p * vertPartial φ c p +
          N p c rho * horizPartial (vertPartial φ c) sigma p) -
        ∑ c : Fin n, (horizPartial (fun q ↦ N q c sigma) rho p * vertPartial φ c p +
          N p c sigma * horizPartial (vertPartial φ c) rho p) =
      (∑ c : Fin n, horizPartial (fun q ↦ N q c rho) sigma p * vertPartial φ c p -
        ∑ c : Fin n, horizPartial (fun q ↦ N q c sigma) rho p * vertPartial φ c p) +
      (∑ d : Fin n, N p d rho * vertPartial (horizPartial φ sigma) d p -
        ∑ d : Fin n, N p d sigma * vertPartial (horizPartial φ rho) d p) := by
    simp_rw [Finset.sum_add_distrib]
    have h1 : ∑ c : Fin n, N p c rho * horizPartial (vertPartial φ c) sigma p =
        ∑ d : Fin n, N p d rho * vertPartial (horizPartial φ sigma) d p :=
      Finset.sum_congr rfl fun c _ ↦ by rw [h_mix rho sigma c]
    have h2 : ∑ c : Fin n, N p c sigma * horizPartial (vertPartial φ c) rho p =
        ∑ d : Fin n, N p d sigma * vertPartial (horizPartial φ rho) d p :=
      Finset.sum_congr rfl fun c _ ↦ by rw [h_mix sigma rho c]
    rw [h1, h2]
    ring
  rw [h_hh]
  linarith [h_double_N, h_mix_cancel]

end DerivCalculus

end Papers.arxiv_2308_13308
