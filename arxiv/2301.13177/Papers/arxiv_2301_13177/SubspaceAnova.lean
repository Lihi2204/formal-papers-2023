module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kumar Harsha, Michael Gnewuch, Marcin Wnuk,
   "Infinite-Variate $L^2$-Approximation with Nested Subspace Sampling", arXiv:2301.13177,
   https://arxiv.org/abs/2301.13177, DOI: https://doi.org/10.1007/978-3-031-59762-6_16. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2301_13177.SubspaceRKHS

import Mathlib.MeasureTheory.Integral.Pi

/-!
# Finite-Subspace ANOVA Orthogonality and $L^2$ Embeddings

This module formalizes the coordinatewise zero-integral property of finite-variate ANOVA subspaces
(`re:ANOVA` (2) on $H_{\mathbf{u}}$), the measure-preserving restriction embeddings from
$L^2(D^{\mathbf{u}}, \rho^{\mathbf{u}})$ to $L^2(D^{\mathbf{w}}, \rho^{\mathbf{w}})$ for
$\mathbf{u} \subseteq \mathbf{w}$ and to $L^2(D^{\mathbb{N}^+}, \rho^{\mathbb{N}})$, and the
mutual $L^2$-orthogonality of distinct subspaces $H_{\mathbf{u}}$ and $H_{\mathbf{v}}$
(`eq:anova_finite` in `arXiv:2301.13177`, Sections 2.1 and 3).

## Main declarations

- `Papers.«arxiv-2301.13177».subspace_anova_integral_coord_eq_zero`: coordinatewise zero integral
  on $H_{\mathbf{u}}$ for an ANOVA kernel (`re:ANOVA` (2)).
- `Papers.«arxiv-2301.13177».subspaceLiftL2`, `infLiftL2`: isometric embeddings of
  $L^2(D^{\mathbf{u}}, \rho^{\mathbf{u}})$ into $L^2(D^{\mathbf{w}}, \rho^{\mathbf{w}})$ and
  $L^2(D^{\mathbb{N}^+}, \rho^{\mathbb{N}})$.
- `Papers.«arxiv-2301.13177».anova_finite_inner_eq_zero`, `anova_inf_inner_eq_zero`:
  orthogonality of distinct ANOVA subspaces (`eq:anova_finite`).

## Source correspondence

- `HGW_L2_Approx_MCQMC2022_rev1.tex`, Section 2.1
  (`\label{re:ANOVA}` (2)) and Section 3 (`\label{eq:anova_finite}`).

-/

public noncomputable section

open scoped ENNReal InnerProductSpace NNReal RealInnerProductSpace
open Filter MeasureTheory

namespace Papers.arxiv_2301_13177

/-! ### Coordinatewise ANOVA Vanishing on Finite Subspaces (`re:ANOVA` (2)) -/

section CoordZero

variable {D : Type*} [MeasurableSpace D] {ρ : Measure D}
  {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [CompleteSpace H₁] [RKHS ℝ H₁ D ℝ]

private lemma measurable_update_coord {ι : Type*} [DecidableEq ι] (x : ι → D) (i₀ : ι) :
    Measurable (fun y : D ↦ Function.update x i₀ y) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  by_cases hi : i = i₀
  · subst hi; simp only [Function.update_self]; exact measurable_id
  · simp [Function.update_of_ne hi, measurable_const]

theorem integrable_eval_subspace_update [IsProbabilityMeasure ρ]
    (hk : IsUnivariateKernel ρ H₁) (u : Finset ℕ+) (i₀ : u) (f : SubspaceRKHS H₁ u)
    (x : u → D) :
    Integrable (fun y : D ↦ f (Function.update x i₀ y)) ρ := by
  let C : ℝ := ∏ i ∈ Finset.univ.erase i₀, univKernel H₁ (x i) (x i)
  have hC_nn : 0 ≤ C := Finset.prod_nonneg fun i _ ↦ by
    rw [univKernel_def]
    exact scalarKernel_diag_nonneg (H := H₁) (x i)
  have hdom : Integrable (fun y : D ↦ ‖f‖ * Real.sqrt C * (1 + univKernel H₁ y y)) ρ :=
    ((integrable_const (1 : ℝ)).add hk.integrable_diag).const_mul (‖f‖ * Real.sqrt C)
  have hmeas : AEStronglyMeasurable (fun y : D ↦ f (Function.update x i₀ y)) ρ :=
    ((measurable_eval_subspace hk u f).comp (measurable_update_coord x i₀)).aestronglyMeasurable
  refine hdom.mono' hmeas (Filter.Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs]
  have habs : |f (Function.update x i₀ y)| ≤
      ‖f‖ * Real.sqrt (prodKernel H₁ u (Function.update x i₀ y) (Function.update x i₀ y)) := by
    simpa only [scalarKernel_subspaceRKHS] using abs_apply_le f (Function.update x i₀ y)
  have hker : prodKernel H₁ u (Function.update x i₀ y) (Function.update x i₀ y) =
      univKernel H₁ y y * C := by
    rw [prodKernel_def, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀), Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  have hy_nn : 0 ≤ univKernel H₁ y y := by
    rw [univKernel_def]
    exact scalarKernel_diag_nonneg (H := H₁) y
  have hsqrt_le : Real.sqrt (univKernel H₁ y y) ≤ 1 + univKernel H₁ y y :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  calc
    |f (Function.update x i₀ y)|
      ≤ ‖f‖ * Real.sqrt (univKernel H₁ y y * C) := by rwa [hker] at habs
    _ = ‖f‖ * (Real.sqrt (univKernel H₁ y y) * Real.sqrt C) := by rw [Real.sqrt_mul hy_nn]
    _ = ‖f‖ * Real.sqrt C * Real.sqrt (univKernel H₁ y y) := by ring
    _ ≤ ‖f‖ * Real.sqrt C * (1 + univKernel H₁ y y) := by gcongr

/-- Remark `re:ANOVA` (2) for finite subspaces: if $k$ is an ANOVA kernel and $i_0 \in \mathbf{u}$,
then integrating $f \in H_{\mathbf{u}}$ over coordinate $x_{i_0}$ gives $0$. -/
theorem subspace_anova_integral_coord_eq_zero [IsProbabilityMeasure ρ]
    (hk : IsUnivariateKernel ρ H₁) (ha : IsAnovaKernel ρ H₁) (u : Finset ℕ+) (i₀ : u)
    (f : SubspaceRKHS H₁ u) (x : u → D) :
    ∫ y : D, f (Function.update x i₀ y) ∂ρ = 0 := by
  let C : ℝ := ∏ i ∈ Finset.univ.erase i₀, univKernel H₁ (x i) (x i)
  have hC_nn : 0 ≤ C := Finset.prod_nonneg fun i _ ↦ by
    rw [univKernel_def]
    exact scalarKernel_diag_nonneg (H := H₁) (x i)
  have hker : ∀ y : D, prodKernel H₁ u (Function.update x i₀ y) (Function.update x i₀ y) =
      univKernel H₁ y y * C := fun y ↦ by
    rw [prodKernel_def, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀), Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  let ell : SubspaceRKHS H₁ u →L[ℝ] ℝ :=
    LinearMap.mkContinuous
      { toFun := fun g ↦ ∫ y : D, g (Function.update x i₀ y) ∂ρ
        map_add' := fun g₁ g₂ ↦ by
          rw [← integral_add (integrable_eval_subspace_update hk u i₀ g₁ x)
            (integrable_eval_subspace_update hk u i₀ g₂ x)]
          refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
          simp
        map_smul' := fun c g ↦ by
          rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
          refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
          simp }
      (Real.sqrt C * ∫ y : D, (1 + univKernel H₁ y y) ∂ρ)
      fun g ↦ by
        have hdom_int : Integrable (fun y : D ↦ ‖g‖ * Real.sqrt C * (1 + univKernel H₁ y y)) ρ :=
          ((integrable_const (1 : ℝ)).add hk.integrable_diag).const_mul (‖g‖ * Real.sqrt C)
        calc
          ‖∫ y : D, g (Function.update x i₀ y) ∂ρ‖
            ≤ ∫ y : D, ‖g (Function.update x i₀ y)‖ ∂ρ := norm_integral_le_integral_norm _
          _ ≤ ∫ y : D, ‖g‖ * Real.sqrt C * (1 + univKernel H₁ y y) ∂ρ := by
              refine integral_mono (integrable_eval_subspace_update hk u i₀ g x).norm hdom_int
                fun y ↦ ?_
              rw [Real.norm_eq_abs]
              have habs : |g (Function.update x i₀ y)| ≤
                  ‖g‖ * Real.sqrt
                    (prodKernel H₁ u (Function.update x i₀ y) (Function.update x i₀ y)) := by
                simpa only [scalarKernel_subspaceRKHS] using
                  abs_apply_le g (Function.update x i₀ y)
              have hy_nn : 0 ≤ univKernel H₁ y y := by
                rw [univKernel_def]
                exact scalarKernel_diag_nonneg (H := H₁) y
              have hsqrt_le : Real.sqrt (univKernel H₁ y y) ≤ 1 + univKernel H₁ y y :=
                Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
              calc
                |g (Function.update x i₀ y)|
                  ≤ ‖g‖ * Real.sqrt (univKernel H₁ y y * C) := by rwa [hker y] at habs
                _ = ‖g‖ * Real.sqrt C * Real.sqrt (univKernel H₁ y y) := by
                    rw [Real.sqrt_mul hy_nn]; ring
                _ ≤ ‖g‖ * Real.sqrt C * (1 + univKernel H₁ y y) := by gcongr
          _ = ‖g‖ * Real.sqrt C * ∫ y : D, (1 + univKernel H₁ y y) ∂ρ :=
              integral_const_mul _ _
          _ = Real.sqrt C * (∫ y : D, (1 + univKernel H₁ y y) ∂ρ) * ‖g‖ := by ring
  have hbasis : ∀ j : u → ℕ+, ell (prodEtaBasis hk u j) = 0 := fun j ↦ by
    change ∫ y : D, prodEtaBasis hk u j (Function.update x i₀ y) ∂ρ = 0
    have hprod : (fun y : D ↦ prodEtaBasis hk u j (Function.update x i₀ y)) =
        fun y : D ↦ univEigfun hk (j i₀) y *
          ∏ i ∈ Finset.univ.erase i₀, univEigfun hk (j i) (x i) := by
      ext y
      rw [prodEtaBasis_apply_eval, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀),
        Function.update_self]
      congr 1
      exact Finset.prod_congr rfl fun i hi ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    rw [hprod, integral_mul_const,
      (anovaKernel_iff_forall_integral_zero hk).mp ha (univEigfun hk (j i₀)), zero_mul]
  have hmem : f ∈ LinearMap.ker (ell : SubspaceRKHS H₁ u →ₗ[ℝ] ℝ) := by
    have hsub : Submodule.span ℝ (Set.range (prodEtaBasis hk u)) ≤
        LinearMap.ker (ell : SubspaceRKHS H₁ u →ₗ[ℝ] ℝ) := by
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact hbasis j
    have hclosed : IsClosed (LinearMap.ker (ell : SubspaceRKHS H₁ u →ₗ[ℝ] ℝ) :
        Set (SubspaceRKHS H₁ u)) :=
      isClosed_singleton.preimage ell.continuous
    have htop := Submodule.topologicalClosure_minimal _ hsub hclosed
    rw [(prodEtaBasis hk u).dense_span] at htop
    exact htop trivial
  exact hmem

end CoordZero

/-! ### Measure-Preserving Subspace Projections and $L^2$ Embeddings -/

section L2Embeddings

variable {D : Type*} [MeasurableSpace D]

theorem measurable_finsetRestrict₂ {u w : Finset ℕ+} (h : u ⊆ w) :
    Measurable (Finset.restrict₂ (π := fun _ : ℕ+ ↦ D) h) :=
  measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (⟨i.1, h i.2⟩ : w)

theorem measurable_finsetRestrict (u : Finset ℕ+) :
    Measurable (u.restrict : (ℕ+ → D) → (u → D)) :=
  measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1

/-- Canonical infinite product probability measure $\rho^{\mathbb{N}}$ on $D^{\mathbb{N}^+}$. -/
abbrev infMeasure (ρ : Measure D) : Measure (ℕ+ → D) :=
  Measure.infinitePi fun _ : ℕ+ ↦ ρ

theorem infMeasure_def (ρ : Measure D) :
    infMeasure ρ = Measure.infinitePi fun _ : ℕ+ ↦ ρ :=
  rfl

theorem isProbabilityMeasure_infMeasure (ρ : Measure D) [IsProbabilityMeasure ρ] :
    IsProbabilityMeasure (infMeasure ρ) :=
  inferInstance

theorem measurePreserving_finsetRestrict (ρ : Measure D) [IsProbabilityMeasure ρ]
    (u : Finset ℕ+) :
    MeasurePreserving (u.restrict : (ℕ+ → D) → (u → D)) (infMeasure ρ) (prodMeasure ρ u) where
  measurable := measurable_finsetRestrict u
  map_eq := by
    rw [infMeasure_def, prodMeasure_def]
    exact Measure.infinitePi_map_restrict (μ := fun _ : ℕ+ ↦ ρ) (I := u)

theorem measurePreserving_finsetRestrict₂ (ρ : Measure D) [IsProbabilityMeasure ρ]
    {u w : Finset ℕ+} (h : u ⊆ w) :
    MeasurePreserving (Finset.restrict₂ (π := fun _ : ℕ+ ↦ D) h)
      (prodMeasure ρ w) (prodMeasure ρ u) where
  measurable := measurable_finsetRestrict₂ h
  map_eq := by
    have hcomp : Finset.restrict₂ (π := fun _ : ℕ+ ↦ D) h ∘
        (w.restrict : (ℕ+ → D) → (w → D)) = (u.restrict : (ℕ+ → D) → (u → D)) := by
      ext x i
      rfl
    rw [prodMeasure_def, prodMeasure_def,
      ← Measure.infinitePi_map_restrict (μ := fun _ : ℕ+ ↦ ρ) (I := w),
      Measure.map_map (measurable_finsetRestrict₂ h) (measurable_finsetRestrict w),
      hcomp, Measure.infinitePi_map_restrict]

/-- Canonical isometric embedding $L^2(D^{\mathbf{u}}, \rho^{\mathbf{u}}) \to
L^2(D^{\mathbf{w}}, \rho^{\mathbf{w}})$ for $\mathbf{u} \subseteq \mathbf{w}$. -/
def subspaceLiftL2 (ρ : Measure D) [IsProbabilityMeasure ρ] {u w : Finset ℕ+} (h : u ⊆ w) :
    Lp ℝ 2 (prodMeasure ρ u) →ₗᵢ[ℝ] Lp ℝ 2 (prodMeasure ρ w) :=
  Lp.compMeasurePreservingₗᵢ ℝ (Finset.restrict₂ (π := fun _ : ℕ+ ↦ D) h)
    (measurePreserving_finsetRestrict₂ ρ h)

theorem subspaceLiftL2_ae_eq (ρ : Measure D) [IsProbabilityMeasure ρ] {u w : Finset ℕ+}
    (h : u ⊆ w) (g : Lp ℝ 2 (prodMeasure ρ u)) :
    subspaceLiftL2 ρ h g =ᵐ[prodMeasure ρ w]
      fun x : w → D ↦ g (Finset.restrict₂ (π := fun _ : ℕ+ ↦ D) h x) := by
  unfold subspaceLiftL2
  exact Lp.coeFn_compMeasurePreserving g (measurePreserving_finsetRestrict₂ ρ h)

/-- Canonical isometric embedding $L^2(D^{\mathbf{u}}, \rho^{\mathbf{u}}) \to
L^2(D^{\mathbb{N}^+}, \rho^{\mathbb{N}})$. -/
def infLiftL2 (ρ : Measure D) [IsProbabilityMeasure ρ] (u : Finset ℕ+) :
    Lp ℝ 2 (prodMeasure ρ u) →ₗᵢ[ℝ] Lp ℝ 2 (infMeasure ρ) :=
  Lp.compMeasurePreservingₗᵢ ℝ (u.restrict : (ℕ+ → D) → (u → D))
    (measurePreserving_finsetRestrict ρ u)

theorem infLiftL2_ae_eq (ρ : Measure D) [IsProbabilityMeasure ρ] (u : Finset ℕ+)
    (g : Lp ℝ 2 (prodMeasure ρ u)) :
    infLiftL2 ρ u g =ᵐ[infMeasure ρ] fun x : ℕ+ → D ↦ g (u.restrict x) := by
  unfold infLiftL2
  exact Lp.coeFn_compMeasurePreserving g (measurePreserving_finsetRestrict ρ u)

theorem infLiftL2_subspaceLiftL2 (ρ : Measure D) [IsProbabilityMeasure ρ] {u w : Finset ℕ+}
    (h : u ⊆ w) (g : Lp ℝ 2 (prodMeasure ρ u)) :
    infLiftL2 ρ w (subspaceLiftL2 ρ h g) = infLiftL2 ρ u g := by
  have hcomp : Finset.restrict₂ (π := fun _ : ℕ+ ↦ D) h ∘
      (w.restrict : (ℕ+ → D) → (w → D)) = (u.restrict : (ℕ+ → D) → (u → D)) := by
    ext x i
    rfl
  refine Lp.ext ?_
  have hae1 := infLiftL2_ae_eq ρ w (subspaceLiftL2 ρ h g)
  have hae2 := (measurePreserving_finsetRestrict ρ w).quasiMeasurePreserving.ae
    (subspaceLiftL2_ae_eq ρ h g)
  have hae3 := infLiftL2_ae_eq ρ u g
  filter_upwards [hae1, hae2, hae3] with x hx1 hx2 hx3
  rw [hx1, hx2, hx3]
  rfl

end L2Embeddings

/-! ### Mutual Orthogonality of Distinct ANOVA Subspaces (`eq:anova_finite`) -/

section AnovaOrtho

variable {D : Type*} [MeasurableSpace D] {ρ : Measure D}
  {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [CompleteSpace H₁] [RKHS ℝ H₁ D ℝ]

theorem inner_subspaceLiftL2_subspaceSolOp [IsProbabilityMeasure ρ]
    (hk : IsUnivariateKernel ρ H₁) {u v : Finset ℕ+} (f : SubspaceRKHS H₁ u)
    (g : SubspaceRKHS H₁ v) :
    ⟪subspaceLiftL2 ρ (Finset.subset_union_left (s₁ := u) (s₂ := v)) (subspaceSolOp hk u f),
      subspaceLiftL2 ρ (Finset.subset_union_right (s₁ := u) (s₂ := v)) (subspaceSolOp hk v g)⟫ =
      ∫ x : ↥(u ∪ v) → D,
        f (Finset.restrict₂ (π := fun _ : ℕ+ ↦ D)
            (Finset.subset_union_left (s₁ := u) (s₂ := v)) x) *
          g (Finset.restrict₂ (π := fun _ : ℕ+ ↦ D)
            (Finset.subset_union_right (s₁ := u) (s₂ := v)) x)
        ∂(prodMeasure ρ (u ∪ v)) := by
  have h₁ : u ⊆ u ∪ v := Finset.subset_union_left
  have h₂ : v ⊆ u ∪ v := Finset.subset_union_right
  have hf_ae : subspaceLiftL2 ρ h₁ (subspaceSolOp hk u f) =ᵐ[prodMeasure ρ (u ∪ v)]
      fun x : ↥(u ∪ v) → D ↦ f (Finset.restrict₂ (π := fun _ : ℕ+ ↦ D) h₁ x) := by
    have hae1 := subspaceLiftL2_ae_eq ρ h₁ (subspaceSolOp hk u f)
    have hae2 := (measurePreserving_finsetRestrict₂ ρ h₁).quasiMeasurePreserving.ae
      (subspaceSolOp_ae_eq hk u f)
    filter_upwards [hae1, hae2] with x hx1 hx2
    exact hx1.trans hx2
  have hg_ae : subspaceLiftL2 ρ h₂ (subspaceSolOp hk v g) =ᵐ[prodMeasure ρ (u ∪ v)]
      fun x : ↥(u ∪ v) → D ↦ g (Finset.restrict₂ (π := fun _ : ℕ+ ↦ D) h₂ x) := by
    have hae1 := subspaceLiftL2_ae_eq ρ h₂ (subspaceSolOp hk v g)
    have hae2 := (measurePreserving_finsetRestrict₂ ρ h₂).quasiMeasurePreserving.ae
      (subspaceSolOp_ae_eq hk v g)
    filter_upwards [hae1, hae2] with x hx1 hx2
    exact hx1.trans hx2
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf_ae, hg_ae] with x hx hy
  simp [hx, hy, mul_comm]

private lemma inner_subspaceLiftL2_prodEtaBasis_eq_zero [IsProbabilityMeasure ρ]
    (hk : IsUnivariateKernel ρ H₁) (ha : IsAnovaKernel ρ H₁) {u v : Finset ℕ+}
    (huv : u ≠ v) (j₁ : u → ℕ+) (j₂ : v → ℕ+) :
    ⟪subspaceLiftL2 ρ (Finset.subset_union_left (s₁ := u) (s₂ := v))
        (subspaceSolOp hk u (prodEtaBasis hk u j₁)),
      subspaceLiftL2 ρ (Finset.subset_union_right (s₁ := u) (s₂ := v))
        (subspaceSolOp hk v (prodEtaBasis hk v j₂))⟫ = 0 := by
  classical
  rw [inner_subspaceLiftL2_subspaceSolOp]
  let factor : ↥(u ∪ v) → D → ℝ := fun k y ↦
    (if hk₁ : k.1 ∈ u then univEigfun hk (j₁ ⟨k.1, hk₁⟩) y else 1) *
      (if hk₂ : k.1 ∈ v then univEigfun hk (j₂ ⟨k.1, hk₂⟩) y else 1)
  have h₁ : u ⊆ u ∪ v := Finset.subset_union_left
  have h₂ : v ⊆ u ∪ v := Finset.subset_union_right
  have heq : (fun x : ↥(u ∪ v) → D ↦
      prodEtaBasis hk u j₁ (Finset.restrict₂ (π := fun _ : ℕ+ ↦ D) h₁ x) *
        prodEtaBasis hk v j₂ (Finset.restrict₂ (π := fun _ : ℕ+ ↦ D) h₂ x)) =
      fun x : ↥(u ∪ v) → D ↦ ∏ k : ↥(u ∪ v), factor k (x k) := by
    ext x
    rw [prodEtaBasis_apply_eval, prodEtaBasis_apply_eval]
    have hleft :
        (∏ i : u, univEigfun hk (j₁ i) (Finset.restrict₂ (π := fun _ : ℕ+ ↦ D) h₁ x i)) =
        ∏ k : ↥(u ∪ v), if hk₁ : k.1 ∈ u then univEigfun hk (j₁ ⟨k.1, hk₁⟩) (x k) else 1 := by
      let s₁ : Finset ↥(u ∪ v) :=
        Finset.univ.image (fun i : u ↦ (⟨i.1, h₁ i.2⟩ : ↥(u ∪ v)))
      have hinj : Function.Injective (fun i : u ↦ (⟨i.1, h₁ i.2⟩ : ↥(u ∪ v))) :=
        fun a₁ a₂ h ↦ Subtype.ext (congrArg (fun z : ↥(u ∪ v) ↦ z.1) h)
      rw [← Finset.prod_subset (Finset.subset_univ s₁)]
      · rw [Finset.prod_image (fun a _ b _ h ↦ hinj h)]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        simp [i.2]
      · intro k _ hnk
        have hnotin : k.1 ∉ u := fun hku ↦
          hnk (Finset.mem_image.mpr ⟨⟨k.1, hku⟩, Finset.mem_univ _, rfl⟩)
        exact dite_eq_right_iff.mpr fun hku ↦ absurd hku hnotin
    have hright :
        (∏ i : v, univEigfun hk (j₂ i) (Finset.restrict₂ (π := fun _ : ℕ+ ↦ D) h₂ x i)) =
        ∏ k : ↥(u ∪ v), if hk₂ : k.1 ∈ v then univEigfun hk (j₂ ⟨k.1, hk₂⟩) (x k) else 1 := by
      let s₂ : Finset ↥(u ∪ v) :=
        Finset.univ.image (fun i : v ↦ (⟨i.1, h₂ i.2⟩ : ↥(u ∪ v)))
      have hinj : Function.Injective (fun i : v ↦ (⟨i.1, h₂ i.2⟩ : ↥(u ∪ v))) :=
        fun a₁ a₂ h ↦ Subtype.ext (congrArg (fun z : ↥(u ∪ v) ↦ z.1) h)
      rw [← Finset.prod_subset (Finset.subset_univ s₂)]
      · rw [Finset.prod_image (fun a _ b _ h ↦ hinj h)]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        simp [i.2]
      · intro k _ hnk
        have hnotin : k.1 ∉ v := fun hkv ↦
          hnk (Finset.mem_image.mpr ⟨⟨k.1, hkv⟩, Finset.mem_univ _, rfl⟩)
        exact dite_eq_right_iff.mpr fun hkv ↦ absurd hkv hnotin
    rw [hleft, hright, ← Finset.prod_mul_distrib]
  rw [heq, prodMeasure_def, integral_fintype_prod_eq_prod (fun k y ↦ factor k y)]
  have hdiff : (∃ a ∈ u, a ∉ v) ∨ ∃ b ∈ v, b ∉ u := by
    by_contra! hnot
    exact huv (Finset.Subset.antisymm hnot.1 hnot.2)
  rcases hdiff with ⟨a, hau, hav⟩ | ⟨b, hbv, hbu⟩
  · refine Finset.prod_eq_zero (Finset.mem_univ (⟨a, h₁ hau⟩ : ↥(u ∪ v))) ?_
    have hfa : (fun y : D ↦ factor ⟨a, h₁ hau⟩ y) =
        fun y : D ↦ univEigfun hk (j₁ ⟨a, hau⟩) y := by
      ext y
      simp [factor, hau, hav]
    rw [hfa]
    exact (anovaKernel_iff_forall_integral_zero hk).mp ha (univEigfun hk (j₁ ⟨a, hau⟩))
  · refine Finset.prod_eq_zero (Finset.mem_univ (⟨b, h₂ hbv⟩ : ↥(u ∪ v))) ?_
    have hfb : (fun y : D ↦ factor ⟨b, h₂ hbv⟩ y) =
        fun y : D ↦ univEigfun hk (j₂ ⟨b, hbv⟩) y := by
      ext y
      simp [factor, hbu, hbv]
    rw [hfb]
    exact (anovaKernel_iff_forall_integral_zero hk).mp ha (univEigfun hk (j₂ ⟨b, hbv⟩))

/-- Equation `eq:anova_finite`: in the ANOVA setting, functions from $H_{\mathbf{u}}$ and
$H_{\mathbf{v}}$ with $\mathbf{u} \neq \mathbf{v}$ are orthogonal in
$L^2(D^{\mathbf{u} \cup \mathbf{v}}, \rho^{\mathbf{u} \cup \mathbf{v}})$. -/
theorem anova_finite_inner_eq_zero [IsProbabilityMeasure ρ]
    (hk : IsUnivariateKernel ρ H₁) (ha : IsAnovaKernel ρ H₁) {u v : Finset ℕ+}
    (huv : u ≠ v) (f : SubspaceRKHS H₁ u) (g : SubspaceRKHS H₁ v) :
    ⟪subspaceLiftL2 ρ (Finset.subset_union_left (s₁ := u) (s₂ := v)) (subspaceSolOp hk u f),
      subspaceLiftL2 ρ (Finset.subset_union_right (s₁ := u) (s₂ := v)) (subspaceSolOp hk v g)⟫ =
      0 := by
  let L : SubspaceRKHS H₁ u →L[ℝ] Lp ℝ 2 (prodMeasure ρ (u ∪ v)) :=
    (subspaceLiftL2 ρ (Finset.subset_union_left (s₁ := u) (s₂ := v))).toContinuousLinearMap.comp
      (subspaceSolOp hk u)
  let R : SubspaceRKHS H₁ v →L[ℝ] Lp ℝ 2 (prodMeasure ρ (u ∪ v)) :=
    (subspaceLiftL2 ρ (Finset.subset_union_right (s₁ := u) (s₂ := v))).toContinuousLinearMap.comp
      (subspaceSolOp hk v)
  have hstep1 : ∀ j₂ : v → ℕ+, ∀ f' : SubspaceRKHS H₁ u,
      ⟪L f', R (prodEtaBasis hk v j₂)⟫ = 0 := fun j₂ f' ↦ by
    let ell₁ : SubspaceRKHS H₁ u →L[ℝ] ℝ := (innerSL ℝ (R (prodEtaBasis hk v j₂))).comp L
    have hell₁ : ∀ x, ell₁ x = ⟪L x, R (prodEtaBasis hk v j₂)⟫ := fun x ↦ by
      simp [ell₁, innerSL_apply_apply, real_inner_comm]
    have hbasis : ∀ j₁ : u → ℕ+, ell₁ (prodEtaBasis hk u j₁) = 0 := fun j₁ ↦ by
      rw [hell₁]
      exact inner_subspaceLiftL2_prodEtaBasis_eq_zero hk ha huv j₁ j₂
    have hmem : f' ∈ LinearMap.ker (ell₁ : SubspaceRKHS H₁ u →ₗ[ℝ] ℝ) := by
      have hsub : Submodule.span ℝ (Set.range (prodEtaBasis hk u)) ≤
          LinearMap.ker (ell₁ : SubspaceRKHS H₁ u →ₗ[ℝ] ℝ) := by
        rw [Submodule.span_le]
        rintro _ ⟨j₁, rfl⟩
        exact hbasis j₁
      have hclosed : IsClosed (LinearMap.ker (ell₁ : SubspaceRKHS H₁ u →ₗ[ℝ] ℝ) :
          Set (SubspaceRKHS H₁ u)) :=
        isClosed_singleton.preimage ell₁.continuous
      have htop := Submodule.topologicalClosure_minimal _ hsub hclosed
      rw [(prodEtaBasis hk u).dense_span] at htop
      exact htop trivial
    rw [← hell₁ f']
    exact hmem
  let ell₂ : SubspaceRKHS H₁ v →L[ℝ] ℝ := (innerSL ℝ (L f)).comp R
  have hell₂ : ∀ y, ell₂ y = ⟪L f, R y⟫ := fun y ↦ by
    simp [ell₂, innerSL_apply_apply]
  have hmem : g ∈ LinearMap.ker (ell₂ : SubspaceRKHS H₁ v →ₗ[ℝ] ℝ) := by
    have hsub : Submodule.span ℝ (Set.range (prodEtaBasis hk v)) ≤
        LinearMap.ker (ell₂ : SubspaceRKHS H₁ v →ₗ[ℝ] ℝ) := by
      rw [Submodule.span_le]
      rintro _ ⟨j₂, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hell₂]
      exact hstep1 j₂ f
    have hclosed : IsClosed (LinearMap.ker (ell₂ : SubspaceRKHS H₁ v →ₗ[ℝ] ℝ) :
        Set (SubspaceRKHS H₁ v)) :=
      isClosed_singleton.preimage ell₂.continuous
    have htop := Submodule.topologicalClosure_minimal _ hsub hclosed
    rw [(prodEtaBasis hk v).dense_span] at htop
    exact htop trivial
  have hzero : ell₂ g = 0 := hmem
  rw [hell₂] at hzero
  exact hzero

theorem integral_subspace_mul_eq_zero_of_ne [IsProbabilityMeasure ρ]
    (hk : IsUnivariateKernel ρ H₁) (ha : IsAnovaKernel ρ H₁) {u v : Finset ℕ+}
    (huv : u ≠ v) (f : SubspaceRKHS H₁ u) (g : SubspaceRKHS H₁ v) :
    ∫ x : ↥(u ∪ v) → D,
      f (Finset.restrict₂ (π := fun _ : ℕ+ ↦ D) (Finset.subset_union_left (s₁ := u) (s₂ := v)) x) *
        g (Finset.restrict₂ (π := fun _ : ℕ+ ↦ D)
          (Finset.subset_union_right (s₁ := u) (s₂ := v)) x)
      ∂(prodMeasure ρ (u ∪ v)) = 0 := by
  rw [← inner_subspaceLiftL2_subspaceSolOp hk f g]
  exact anova_finite_inner_eq_zero hk ha huv f g

theorem anova_inf_inner_eq_zero [IsProbabilityMeasure ρ]
    (hk : IsUnivariateKernel ρ H₁) (ha : IsAnovaKernel ρ H₁) {u v : Finset ℕ+}
    (huv : u ≠ v) (f : SubspaceRKHS H₁ u) (g : SubspaceRKHS H₁ v) :
    ⟪infLiftL2 ρ u (subspaceSolOp hk u f), infLiftL2 ρ v (subspaceSolOp hk v g)⟫ = 0 := by
  rw [← infLiftL2_subspaceLiftL2 ρ (Finset.subset_union_left (s₁ := u) (s₂ := v)),
    ← infLiftL2_subspaceLiftL2 ρ (Finset.subset_union_right (s₁ := u) (s₂ := v)),
    (infLiftL2 ρ (u ∪ v)).inner_map_map]
  exact anova_finite_inner_eq_zero hk ha huv f g

end AnovaOrtho

end Papers.arxiv_2301_13177
